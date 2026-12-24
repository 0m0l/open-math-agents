import OMAStatements.S_oeis_a243901

/- References:
Zhi-Wei Sun, OEIS A243901, 2014, https://oeis.org/A243901
Hao Pan and Zhi-Wei Sun, Consecutive primes and Legendre symbols, Theorem 1.3 and Example 1.5, 2019, https://arxiv.org/abs/1406.5951
William D. Banks, Tristan Freiberg and Caroline L. Turnage-Butterbaugh, Consecutive primes in tuples, 2015, https://arxiv.org/abs/1311.7003
James Maynard, Small gaps between primes, 2015, https://arxiv.org/abs/1311.4600
OpenAI, LargePrimeGaps.bombieriVinogradov, 2026, https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6
Lean adaptations from proofs/oeis-a068232.lean, including its Maynard and Bombieri–Vinogradov formalization, and proofs/Green47.green_47.variants.finite_exceptions.R1.H1.lean.
-/

-- Problem: A243901: Positive integers n such that p{n+i} is a quadratic residue modulo p{n+j} for any distinct i and j among 0, 1, ..., 6.
-- Upstream: formal-conjectures statements/oeis-a243901.lean:0 (declaration OMA.S_oeis_a243901.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

alias Qa:=mul_le_mul_of_nonneg_left
alias Qb:=mul_le_mul_of_nonneg_right
alias Qc:=Finset.mem_filter
alias Qd:=Finset.sum_le_sum
alias Qe:=mul_nonneg
alias Qf:=Nat.cast_nonneg
alias Qg:=abs_nonneg
alias Qh:=div_le_div_of_nonneg_right
alias Qi:=abs_of_nonneg
alias Qj:=Nat.cast_pos
alias Qk:=sq_nonneg
alias Ql:=Finset.mem_range
alias Qm:=if_neg
alias Qn:=Nat.mem_divisors
alias Qo:=Finset.mem_image
alias Qp:=Real.rpow_nonneg
alias Qq:=zero_le_one
alias Qr:=Nat.totient_pos
alias Qs:=norm_add_le
alias Qt:=div_le_div_of_nonneg_left
alias Qu:=abs_of_pos
alias Qv:=one_le_mul_of_one_le_of_one_le
alias Qw:=Nat.pos_of_ne_zero
alias Qx:=Complex.norm_cpow_eq_rpow_re_of_pos
alias Qy:=Nat.lt_floor_add_one
alias Qz:=Real.rpow_pos_of_pos
alias Q0:=Finset.mem_sigma
alias Q1:=Real.log_le_log
alias Q2:=if_pos
alias Q3:=div_nonneg
alias Q4:=Real.sqrt_nonneg
alias Q5:=Finset.mem_erase
alias Q6:=Nat.floor_le
alias Q7:=Complex.continuous_re
alias Q8:=pow_nonneg
alias Q9:=Finset.mem_map
alias QA:=mul_le_of_le_one_right
alias QB:=Finset.sum_nonneg
alias QC:=Finset.mul_sum
alias QD:=Nat.cast_le
alias QE:=Nat.cast_ne_zero
alias QF:=norm_sum_le
alias QG:=Finset.disjoint_left
alias QH:=Finset.nonempty_iff_ne_empty
alias QI:=ArithmeticFunction.mul_apply
alias QJ:=Function.update_of_ne
alias QK:=Real.rpow_le_rpow_of_nonpos
alias QL:=norm_sub_le
alias QM:=Real.log_nonneg
alias QN:=sub_nonneg
alias QO:=Complex.re_le_norm
alias QP:=Finset.prod_nonneg
alias QQ:=Finset.mul_prod_erase
alias QR:=Nat.floor_mono
alias QS:=Nat.le_of_dvd
alias QT:=Finset.mem_powerset
alias QU:=Finset.filter_subset
alias QV:=Convex.norm_image_sub_le_of_norm_deriv_le
alias QW:=Complex.abs_im_le_norm
alias QX:=NNReal.coe_le_coe
alias QY:=one_div_pos
alias QZ:=inv_nonneg
alias Za:=Nat.add_le_add_right
alias Zb:=Fintype.prod_sum
alias Zc:=Finset.mem_insert_of_mem
alias Zd:=Nat.div_le_self
alias Ze:=Finset.sum_comm
alias Zf:=Finset.prod_filter
alias Zg:=tendsto_const_nhds
alias Zh:=Finset.abs_sum_le_sum_abs
alias Zi:=Finset.prod_eq_zero
alias Zj:=norm_pos_iff
alias Zk:=abs_le
alias Zl:=Nat.one_le_iff_ne_zero
alias Zm:=Nat.le_mul_of_pos_left
alias Zn:=Finset.mem_insert
alias Zo:=Nat.pos_of_dvd_of_pos
alias Zp:=Nat.le_div_iff_mul_le
alias Zq:=div_le_one
alias Zr:=Finset.eq_of_subset_of_card_le
alias Zs:=Finset.sum_range_succ
alias Zt:=Finset.mem_insert_self
alias Zu:=Nat.mul_le_mul_left
alias Zv:=Finset.sum_le_sum_of_subset_of_nonneg
alias Zw:=Finset.sum_image
alias Zx:=div_mul_eq_mul_div
alias Zy:=add_nonneg
alias Zz:=Nat.div_mul_cancel
alias Z0:=Nat.ModEq.add_left_cancel'
alias Z1:=Finset.sum_mul
alias Z2:=Finset.prod_pos
alias Z3:=Finset.mem_product
alias Z4:=Finset.card_le_one
alias Z5:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
alias Z6:=Real.rpow_def_of_pos
alias Z7:=Nat.eq_of_mul_eq_mul_left
alias Z8:=Fin.sum_univ_eq_sum_range
alias Z9:=lt_mem_nhds
alias ZA:=Nat.mul_pos
alias ZB:=ArithmeticFunction.pmul_apply
alias ZC:=one_div_le_one_div_of_le
alias ZD:=Nat.card_eq_fintype_card
alias ZE:=harmonic_le_one_add_log
alias ZF:=Nat.nth_mem_of_infinite
alias ZG:=Nat.le_floor_iff
alias ZH:=Nat.le_add_right
alias ZI:=Finset.mem_of_mem_erase
alias ZJ:=Finset.image_subset_iff
alias ZK:=norm_sub_rev
alias ZL:=harmonic_pos
alias ZM:=abs_sub_le
alias ZN:=Nat.cast_pow
alias ZO:=Nat.Coprime.prod_right
alias ZP:=Finset.sum_sub_distrib
alias ZQ:=Real.exp_le_exp
alias ZR:=Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
alias ZS:=Finset.card_pos
alias ZT:=mul_le_of_le_one_left
alias ZU:=Finset.mem_of_mem_filter
alias ZV:=dvd_mul_of_dvd_right
alias ZW:=Real.pi_pos
alias ZX:=Finset.sum_erase_add
alias ZY:=dvd_mul_of_dvd_left
alias ZZ:=Units.val_injective
alias Xa:=Nat.ceil_lt_add_one
alias Xb:=Nat.add_left_cancel
alias Xc:=Nat.coprime_primes
alias Xd:=Complex.norm_le_abs_re_add_abs_im
alias Xe:=closure_ball
alias Xf:=Real.sqrt_le_left
alias Xg:=Nat.zero_lt_of_lt
alias Xh:=Nat.floor_eq_zero
alias Xi:=Nat.add_sub_of_le
alias Xj:=Classical.not_forall
alias Xk:=Finset.sum_singleton
alias Xl:=PiLp.inner_apply
alias Xm:=Nat.count_eq_card_filter_range
alias Xn:=Finset.sum_sigma
alias Xo:=Finset.mem_sdiff
alias Xp:=Finset.card_image_of_injective
alias Xq:=sub_ne_zero
alias Xr:=Nat.Prime.not_coprime_iff_dvd
alias Xs:=Finset.card_union_of_disjoint
alias Xt:=summable_geometric_of_lt_one
alias Xu:=Nat.le_ceil
alias Xv:=inv_pos
alias Xw:=Nat.ModEq.add_right_cancel'
alias Xx:=Finset.sum_insert
alias Xy:=Finset.singleton_subset_iff
alias Xz:=summable_of_ne_finset_zero
alias X0:=Real.log_le_sub_one_of_pos
alias X1:=Nat.sub_le
alias X2:=Nat.le_floor
alias X3:=Nat.div_add_mod
alias X4:=Finset.prod_one_add
alias X5:=Finset.prod_map
alias X6:=Finset.inter_subset_right
alias X7:=sq_pos_of_pos
alias X8:=Finset.le_sup
alias X9:=Finset.inter_subset_left
alias XA:=decide_eq_false_iff_not
alias XB:=Nat.le_succ
alias XC:=LSeries.term_of_ne_zero
alias XD:=norm_tsum_le_tsum_norm
alias XE:=abs_sub_comm
alias XF:=Real.summable_nat_rpow
alias XG:=Nat.mul_comm
alias XH:=Nat.floor_lt
alias XI:=Nat.cast_sum
alias XJ:=Finset.mem_union_right
alias XK:=Finset.dvd_prod_of_mem
alias XL:=Finset.mem_union_left
alias XM:=Finset.card_filter_le
alias XN:=tsum_eq_sum
alias XO:=pow_le_pow_of_le_one
alias XP:=Nat.zero_le
alias XQ:=Nat.pow_le_pow_right
alias XR:=Nat.mul_le_mul_right
alias XS:=Nat.div_pos
alias XT:=Fintype.card_pos_iff
alias XU:=Finset.single_le_sum
alias XV:=Finset.powerset_univ
alias XW:=Finset.mem_singleton
alias XX:=Finset.map_injective
alias XY:=Filter.Eventually.of_forall
alias XZ:=Complex.cpow_neg_one
alias Wa:=jacobiSym.mod_left'
alias Wb:=Real.norm_of_nonneg
alias Wc:=Real.add_one_le_exp
alias Wd:=Nat.pow_le_pow_left
alias We:=Nat.mul_div_cancel'
alias Wf:=Nat.div_le_div_left
alias Wg:=Nat.add_le_add_left
alias Wh:=MulChar.star_apply'
alias Wi:=MulChar.map_nonunit
alias Wj:=Finset.subset_empty
alias Wk:=Finset.prod_subtype
alias Wl:=Finset.erase_insert
alias Wm:=Finset.card_eq_zero
alias Wn:=one_div_mul_eq_div
alias Wo:=div_lt_one
alias Wp:=abs_of_neg
alias Wq:=Nat.mod_lt
alias Wr:=Nat.log_mono_right
alias Ws:=Fintype.sum_prod_type'
alias Wt:=Finset.sum_subtype
alias Wu:=Finset.prod_eq_one
alias Wv:=Finset.one_le_prod
alias Ww:=div_div
alias Wx:=dif_pos
alias Wy:=ZMod.inv_coe_unit
alias Wz:=Real.rpow_neg_one
alias W0:=Nat.succ_le_of_lt
alias W1:=Nat.dvd_prime_pow
alias W2:=Nat.dvd_factorial
alias W3:=NNReal.coe_nonneg
alias W4:=Function.comp_def
alias W5:=Fintype.sum_sigma
alias W6:=Finset.sum_sigma'
alias W7:=continuous_const
alias W8:=Finset.sum_union
alias W9:=Finset.sum_nbij'
alias WA:=Finset.prod_comm
namespace OAI.LargePrimeGaps
section
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
abbrev ComplexChar:=DirichletCharacter ℂ
open ArithmeticFunction (LSeriesSummable_mul LSeries_mul' abs_moebius_le_one intCoe_apply mul_zeta_apply natCoe_apply pmul_apply pmul_comm vonMangoldt_nonneg vonMangoldt_sum zeta_apply_ne)
open Complex (I_im I_re abs_im_le_norm add_im cpow_add cpow_one mul_conj mul_im mul_re norm_conj norm_real ofReal_div ofReal_im ofReal_mul ofReal_re ofReal_sub ofReal_sum one_im re_le_norm real_smul sub_re)
open DirichletCharacter (IsPrimitive LFunction LFunction_apply_one_ne_zero LFunction_eq_LSeries LFunction_modOne_eq LFunction_ne_zero_of_one_le_re card_eq_totient_of_hasEnoughRootsOfUnity changeLevel changeLevel_primitiveCharacter conductor conductor_changeLevel conductor_inv conductor_one differentiable_LFunctionTrivChar₁ isMultiplicative_toArithmeticFunction sum_char_inv_mul_char_eq zetaMul zetaMul_nonneg)
open Fin (sum_univ_eq_sum_range)
open Finset (card_univ filter_subset sum_add_distrib sum_bij sum_comm sum_div sum_eq_zero sum_filter sum_image sum_subset sum_union)
open Fintype (card)
open Function (Injective update_of_ne)
open Metric (ball closedBall mem_closedBall sphere)
open NNReal (mk)
open Nat (Coprime cast_nonneg cast_one floor_natCast le_ceil le_of_dvd le_succ zero_le)
open Real (log_le_log log_nonneg log_pos log_pow mul_rpow norm_eq_abs one_le_rpow rpow_add rpow_def_of_pos rpow_le_rpow rpow_mul rpow_mul_natCast rpow_natCast rpow_neg rpow_nonneg rpow_one rpow_pos_of_pos rpow_zero sq_sqrt sqrt sqrt_eq_rpow sqrt_le_sqrt sqrt_mul sqrt_nonneg)
open Set (InjOn uIcc_of_le)
open ZMod (dft isUnit_iff_coprime stdAddChar)
open Finset renaming Icc → finIcc
open Finset renaming Ioc → finIoc
open Finset renaming Ico → finIco
open Finset renaming mem_filter → filter_mem
open Finset renaming sum_congr → sum_eq
open Finset renaming sum_le_sum_of_subset_of_nonneg → sum_le_of_subset
open Real renaming rpow_le_rpow_of_exponent_le → rpow_mono_exp
open Real renaming log → rlog
open DirichletCharacter renaming LFunctionTrivChar → principalL
open DirichletCharacter renaming LFunctionTrivChar₁ → principalL₁
open DirichletCharacter renaming differentiable_LFunction → diffL
open Complex renaming ofReal_natCast → ofReal_nat
-- OrthantIntegrals
section
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
def divisorMultiplicity (k n:ℕ):ℕ:=(ArithmeticFunction.zeta^k) n
theorem divisorMultiplicity_succ (k n:ℕ) :
   divisorMultiplicity (k+1) n=∑ d∈n.divisors,divisorMultiplicity k d:=by
 simp only [divisorMultiplicity,pow_succ,mul_zeta_apply]
theorem reciprocal_divisor_sum_le (f:ℕ → ℝ) (hf:∀ n,0≤ f n) (Q:ℕ) :
   (∑ q∈finIcc 1 Q,(∑ d∈q.divisors,f d)/(q:ℝ)) ≤
     (∑ d∈finIcc 1 Q,f d/(d:ℝ))*(harmonic Q:ℝ):=by
 classical
 let s:=(finIcc 1 Q).sigma λ q↦ q.divisors
 let t:=(finIcc 1 Q) ×ˢ (finIcc 1 Q)
 let e:(a:ℕ) × ℕ → ℕ × ℕ:=fun x=>(x.2,x.1/x.2)
 have q3:∀ x∈s,e x∈t:=by
   rintro ⟨q,d⟩ hx
   obtain ⟨hq,hd⟩:=Q0.mp hx
   obtain ⟨h5,h4⟩:=Finset.mem_Icc.mp hq
   obtain ⟨e7,n1⟩:=Qn.mp hd
   have m2:0 < d:=Zo e7 h5
   have m7:d≤ q:=QS h5 e7
   have m8:0 < q/d:=XS m7 m2
   exact Z3.mpr ⟨Finset.mem_Icc.mpr ⟨m2,m7.trans h4⟩,
     Finset.mem_Icc.mpr ⟨m8,(Zd q d).trans h4⟩⟩
 have q4:InjOn e s:=by
   rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
   obtain ⟨hq,hd⟩:=Q0.mp hx
   obtain ⟨w2,n6⟩:=Q0.mp hy
   have dw:d=d':=congrArg Prod.fst he
   have b8:q/d=q'/d':=congrArg Prod.snd he
   have e7:d∣q:=(Qn.mp hd).1
   have z7:d'∣q':=(Qn.mp n6).1
   have oq:q=q':=by
     rw [<- Zz e7,<- Zz z7,b8,dw]
   subst d'
   subst q'
   rfl
 have a8:(∑ q∈finIcc 1 Q,(∑ d∈q.divisors,f d)/(q:ℝ)) =
     ∑ x∈s,f (e x).1/(e x).1/(e x).2:=by
   dsimp only [s]
   rw [Xn]
   apply sum_eq rfl
   intro q hq
   rw [sum_div]
   apply sum_eq rfl
   intro d hd
   have e7:=(Qn.mp hd).1
   dsimp only [e]
   rw [Ww,<- Nat.cast_mul,We e7]
 rw [a8]
 calc
   _=∑ x∈s.image e,f x.1/(x.1:ℝ)/(x.2:ℝ):=by
     rw [Zw q4]
   _≤∑ x∈t,f x.1/(x.1:ℝ)/(x.2:ℝ):=
     sum_le_of_subset (ZJ.mpr q3)
       (λ x _ _↦ Q3 (Q3 (hf _) (Qf _)) (Qf _))
   _=_:=by
     simp only [t,Finset.sum_product,div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum,
       harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
     rw [Ze]
theorem sum_divisorMultiplicity_reciprocal_le (k Q:ℕ) :
   (∑ q∈finIcc 1 Q,(divisorMultiplicity k q:ℝ)/(q:ℝ)) ≤
     (harmonic Q:ℝ)^k:=by
 induction k with
 | zero=>
   by_cases hQ:Q=0
   · subst Q; simp
   · have et:1≤ Q:=Zl.mpr hQ
     simp [divisorMultiplicity,ArithmeticFunction.one_apply,ite_div,et]
 | succ k ih=>
   have h:=reciprocal_divisor_sum_le (λ n↦ (divisorMultiplicity k n:ℝ))
     (λ n↦ Qf _) Q
   simp only [divisorMultiplicity_succ,XI] at ⊢
   apply h.trans
   rw [pow_succ]
   exact Qb ih (by
     simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
     exact QB λ _ _↦ QZ.mpr (Qf _))
noncomputable def residueSlice (f:ℕ → ℝ) (L U q c:ℕ):ℝ:=
 ∑ n∈(finIoc L U).filter (λ n↦ n % q=c),f n
noncomputable def residuePrefix (f:ℕ → ℝ) (Y q c:ℕ):ℝ:=
 residueSlice f 0 Y q c
end
-- MangoldtBounds
section
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable def endpointError (x:ℝ) (q:ℕ):NNReal:=
 (Finset.range q).sup λ c↦ if Coprime c q then
   mk (|residuePrefix Λ ⌊x⌋₊ q c-x/q.totient|)
     (Qg _) else 0
theorem endpointClassError_le (X:ℕ) {q c:ℕ} (hc:c < q) (a2:Coprime c q) :
   |residuePrefix Λ X q c-(X:ℝ)/q.totient| ≤
     (endpointError X q:ℝ):=by
 have h:=X8 (f:=fun c=>if Coprime c q then
   mk (|residuePrefix Λ ⌊(X:ℝ)⌋₊ q c -
     (X:ℝ)/q.totient|) (Qg _) else 0) (Ql.mpr hc)
 have hr:=QX.mpr h
 simpa only [Q2 a2,NNReal.coe_mk,floor_natCast,endpointError] using hr
def BombieriVinogradov:Prop:=
 ∀ A:ℝ,0 < A → ∃ b:ℝ,0 < b ∧ ∃ M:ℝ,0 < M ∧ ∃ x₀:ℝ,1 < x₀ ∧
   ∀ x:ℝ,x₀≤ x →
     (∑ q∈finIcc 1 ⌊x^(1/2:ℝ)*(rlog x)^(-b)⌋₊,
       (endpointError x q:ℝ))≤ M*x*(rlog x)^(-A)
theorem harmonic_le_twice_log {Q X:ℕ} (m4:Q≤ X) (hL:1≤ rlog (X:ℝ)) :
   (harmonic Q:ℝ)≤2*rlog (X:ℝ):=by
 have g3:(harmonic Q:ℝ)≤(harmonic X:ℝ):=by
   simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
   exact sum_le_of_subset (Finset.range_mono m4) (by intros; positivity)
 have hh:=ZE X
 linarith
end
section
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
-- CharacterErrors
section
noncomputable def primeCharPrefix (x:ℝ) {q:ℕ} (χ:ComplexChar q):ℂ:=
 ∑ n∈finIoc 0 ⌊x⌋₊,χ (n:ZMod q)*(Λ n:ℂ)
noncomputable def primeCharError (x:ℝ) {q:ℕ} (χ:ComplexChar q):ℂ:=
 primeCharPrefix x χ-if χ=1 then (x:ℂ) else 0
theorem character_prefix_orthogonality (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (a2:Coprime c q) :
   ∑ χ:ComplexChar q,χ (c:ZMod q)⁻¹*primeCharPrefix x χ=
     (q.totient:ℂ)*(residuePrefix Λ ⌊x⌋₊ q c:ℂ):=by
 classical
 have:NeZero q:=⟨ne_of_gt hq⟩
 have hu:IsUnit (c:ZMod q):=(isUnit_iff_coprime c q).mpr a2
 have he (n:ℕ):(c:ZMod q)=(n:ZMod q) ↔ n%q=c:=by
   rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hc]
   exact eq_comm
 unfold primeCharPrefix
 simp_rw [Finset.mul_sum,<-mul_assoc]
 rw [Ze]
 simp_rw [<-Finset.sum_mul,sum_char_inv_mul_char_eq ℂ hu,he]
 simp only [residuePrefix,residueSlice,ofReal_sum,sum_filter,Finset.mul_sum]
 apply sum_eq rfl
 intro n _
 split_ifs <;> simp
theorem character_error_orthogonality (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (a2:Coprime c q) :
   ∑ χ:ComplexChar q,χ (c:ZMod q)⁻¹*primeCharError x χ=
     (q.totient:ℂ)*((residuePrefix Λ ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ):=by
 classical
 have:NeZero q:=⟨ne_of_gt hq⟩
 have hu:IsUnit (c:ZMod q):=(isUnit_iff_coprime c q).mpr a2
 have fn:IsUnit (c:ZMod q)⁻¹:=by
   obtain ⟨u,hu⟩:=hu
   rw [<-hu,Wy]
   exact (u⁻¹).isUnit
 have ht:(q.totient:ℂ)≠0:=by exact_mod_cast ne_of_gt (Qr.mpr hq)
 simp only [primeCharError,mul_sub,ZP]
 rw [character_prefix_orthogonality x hq hc a2]
 simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,MulChar.one_apply fn,one_mul]
 push_cast
 field_simp
theorem endpointClassError_le_character_sum (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (a2:Coprime c q) :
   |residuePrefix Λ ⌊x⌋₊ q c-x/q.totient|≤
     (∑ χ:ComplexChar q,‖primeCharError x χ‖)/(q.totient:ℝ):=by
 have h7:(0:ℝ)<q.totient:=by exact_mod_cast Qr.mpr hq
 apply (le_div_iff₀ h7).mpr
 have hh:=character_error_orthogonality x hq hc a2
 calc
   _=‖(q.totient:ℂ)*((residuePrefix Λ ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ)‖:=by
     rw [norm_mul,Complex.norm_natCast,norm_real,norm_eq_abs,mul_comm]
   _=‖∑ χ:ComplexChar q,χ (c:ZMod q)⁻¹*primeCharError x χ‖:=congrArg norm hh.symm
   _≤∑ χ:ComplexChar q,‖χ (c:ZMod q)⁻¹*primeCharError x χ‖:=QF _ _
   _≤_:=by
     apply Qd
     intro χ _
     rw [norm_mul]
     exact ZT (norm_nonneg _) (χ.norm_le_one _)
noncomputable def characterMeanError (x:ℝ) (q:ℕ):ℝ:=
 (∑ χ:ComplexChar q,‖primeCharError x χ‖)/(q.totient:ℝ)
theorem characterMeanError_nonneg (x:ℝ) (q:ℕ):0≤characterMeanError x q:=by
 unfold characterMeanError
 positivity
theorem endpointError_le_characterMeanError (x:ℝ) {q:ℕ} (hq:0<q) :
   (endpointError x q:ℝ)≤characterMeanError x q:=by
 change (endpointError x q:ℝ)≤(⟨characterMeanError x q,characterMeanError_nonneg x q⟩:NNReal)
 apply QX.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with a2
 · exact QX.mp (endpointClassError_le_character_sum x hq (Ql.mp hc) a2)
 · exact bot_le
theorem vonMangoldt_noncoprime_sum_le (X:ℕ) {q:ℕ} (hq:0<q) :
   (∑ n∈(finIoc 0 X).filter (λ n↦ ¬Coprime n q),
     Λ n)≤(Nat.log 2 X:ℝ)*rlog q:=by
 classical
 let S:=(finIoc 0 X).filter (λ n↦ ¬Coprime n q ∧ Λ n≠0)
 have he:(∑ n∈(finIoc 0 X).filter (λ n↦ ¬Coprime n q),
     Λ n)=∑ n∈S,Λ n:=by
   simp only [S,sum_filter]
   apply sum_eq rfl
   intro n _
   by_cases a2:Coprime n q <;> by_cases hn:Λ n=0 <;> simp [a2,hn]
 rw [he]
 have b0:S⊆(q^(Nat.log   2 X)).divisors:=by
   intro n hn
   obtain ⟨da,pk,ph⟩:=Qc.mp hn
   obtain ⟨p,k,hp,_hk,z0⟩:=ArithmeticFunction.vonMangoldt_ne_zero_iff.mp ph
   have a6:p.Prime:=Nat.prime_iff.mpr hp
   have ql:p∣q:=by
     by_contra hd
     have hc:=(a6.coprime_iff_not_dvd).mpr hd
     exact pk (z0 ▸ hc.pow_left k)
   have px:k≤Nat.log 2 X:=by
     apply Nat.le_log_of_pow_le (by norm_num:1<2)
     calc
       2^k≤p^k:=Wd a6.two_le k
       _=n:=z0
       _≤ X:=(Finset.mem_Ioc.mp da).2
   apply Qn.mpr
   refine ⟨?_,pow_ne_zero _ (ne_of_gt hq)⟩
   rw [<-z0]
   exact (pow_dvd_pow_of_dvd ql k).trans (pow_dvd_pow q px)
 calc
   _≤∑ n∈(q^(Nat.log 2 X)).divisors,Λ n:=
     sum_le_of_subset b0 (λ _ _ _↦ vonMangoldt_nonneg)
   _=rlog ((q^(Nat.log 2 X):ℕ):ℝ):=vonMangoldt_sum
   _=_:=by rw [ZN,log_pow]
theorem primitiveCharacter_eq_one_iff {q:ℕ} (hq:0<q) (χ:ComplexChar q) :
   χ.primitiveCharacter=1 ↔ χ=1:=by
 have:NeZero q:=⟨ne_of_gt hq⟩
 constructor
 · intro h
   rw [<-changeLevel_primitiveCharacter χ,h,DirichletCharacter.changeLevel_one]
 · rintro rfl
   exact DirichletCharacter.primitiveCharacter_one
theorem primeCharPrefix_primitive_difference (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:ComplexChar q) :
   ‖primeCharPrefix x χ-primeCharPrefix x χ.primitiveCharacter‖≤
     (Nat.log 2 ⌊x⌋₊:ℝ)*rlog q:=by
 have ft (n:ℕ) (hn:Coprime n q) :
     χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q):=by
   simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
 have a9 (n:ℕ) (hn:¬Coprime n q):χ (n:ZMod q)=0:=
   χ.map_nonunit (λ h↦ hn ((isUnit_iff_coprime n q).mp h))
 calc
   _=‖∑ n∈finIoc 0 ⌊x⌋₊,(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
       (Λ n:ℂ)‖:=by
     congr 1
     simp only [primeCharPrefix,sub_mul,ZP]
   _≤∑ n∈finIoc 0 ⌊x⌋₊,‖(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
       (Λ n:ℂ)‖:=QF _ _
   _≤∑ n∈(finIoc 0 ⌊x⌋₊).filter (λ n↦ ¬Coprime n q),Λ n:=by
     rw [sum_filter]
     apply Qd
     intro n _
     by_cases hn:Coprime n q
     · simp [hn,ft n hn]
     · simp only [Q2 hn,a9 n hn,zero_sub,norm_mul,norm_neg,norm_real,norm_eq_abs,
         Qi vonMangoldt_nonneg]
       exact ZT vonMangoldt_nonneg
         (χ.primitiveCharacter.norm_le_one _)
   _≤_:=vonMangoldt_noncoprime_sum_le _ hq
theorem primeCharError_primitive_difference (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:ComplexChar q) :
   ‖primeCharError x χ-primeCharError x χ.primitiveCharacter‖≤
     (Nat.log 2 ⌊x⌋₊:ℝ)*rlog q:=by
 have he:primeCharError x χ-primeCharError x χ.primitiveCharacter=
     primeCharPrefix x χ-primeCharPrefix x χ.primitiveCharacter:=by
   simp only [primeCharError,primitiveCharacter_eq_one_iff hq χ]
   ring
 rw [he]
 exact primeCharPrefix_primitive_difference x hq χ
theorem primeCharError_le_primitive (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:ComplexChar q) :
   ‖primeCharError x χ‖≤‖primeCharError x χ.primitiveCharacter‖+
     (Nat.log 2 ⌊x⌋₊:ℝ)*rlog q:=by
 have hn:=Qs (primeCharError x χ.primitiveCharacter)
   (primeCharError x χ-primeCharError x χ.primitiveCharacter)
 rw [add_sub_cancel] at hn
 exact hn.trans (add_le_add_right (primeCharError_primitive_difference x hq χ) _)
theorem characterMeanError_le_primitive_average (x:ℝ) {q:ℕ} (hq:0<q) :
   characterMeanError x q≤
     (∑ χ:ComplexChar q,‖primeCharError x χ.primitiveCharacter‖)/(q.totient:ℝ)+
     (Nat.log 2 ⌊x⌋₊:ℝ)*rlog q:=by
 have:NeZero q:=⟨ne_of_gt hq⟩
 have h7:(0:ℝ)<q.totient:=by exact_mod_cast Qr.mpr hq
 have b9:card (ComplexChar q)=q.totient:=by
   simpa only [ZD] using
     card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
 unfold characterMeanError
 calc
   _≤(∑ χ:ComplexChar q,(‖primeCharError x χ.primitiveCharacter‖+
       (Nat.log 2 ⌊x⌋₊:ℝ)*rlog q))/(q.totient:ℝ):=
     Qh (Qd (λ χ _↦ primeCharError_le_primitive x hq χ)) h7.le
   _=_:=by
     rw [sum_add_distrib,Finset.sum_const,card_univ,b9,nsmul_eq_mul,add_div]
     congr 1
     exact mul_div_cancel_left₀ _ h7.ne'
noncomputable def primitiveError (x:ℝ) (d:ℕ):ℝ:=
 ∑ χ∈(Finset.univ:Finset (ComplexChar d)).filter IsPrimitive,
   ‖primeCharError x χ‖
theorem primitiveError_nonneg (x:ℝ) (d:ℕ):0≤primitiveError x d:=by
 unfold primitiveError
 positivity
theorem induced_primitive_sum_le (x:ℝ) {q:ℕ} (hq:0<q) :
   (∑ χ:ComplexChar q,‖primeCharError x χ.primitiveCharacter‖)≤
     ∑ d∈q.divisors,primitiveError x d:=by
 classical
 let i:ComplexChar q → Sigma (ComplexChar):=
   λ χ↦ ⟨χ.conductor,χ.primitiveCharacter⟩
 let lift:Sigma (ComplexChar) → ComplexChar q:=
   λ p↦ if h:p.1∣q then changeLevel h p.2 else 1
 have m0 (χ:ComplexChar q):lift (i χ)=χ:=by
   dsimp [lift,i]
   rw [Wx χ.conductor_dvd_level,changeLevel_primitiveCharacter]
 have hi:Injective i:=by
   intro χ ψ h
   simpa only [m0] using congrArg lift h
 let S:=q.divisors.sigma (λ d↦
   (Finset.univ:Finset (ComplexChar d)).filter IsPrimitive)
 have b0:Finset.univ.image i⊆S:=by
   intro p hp
   obtain ⟨χ,_,rfl⟩:=Qo.mp hp
   exact Q0.mpr ⟨Qn.mpr ⟨χ.conductor_dvd_level,ne_of_gt hq⟩,
     Qc.mpr ⟨Finset.mem_univ _,χ.primitiveCharacter_isPrimitive⟩⟩
 calc
   _=∑ p∈Finset.univ.image i,‖primeCharError x p.2‖:=by
     rw [Zw (λ _ _ _ _ h↦ hi h)]
   _≤∑ p∈S,‖primeCharError x p.2‖:=
     sum_le_of_subset b0 (λ _ _ _↦ norm_nonneg _)
   _=_:=by rw [Xn]; rfl
theorem endpointError_le_primitive_conductors (x:ℝ) {q:ℕ} (hq:0<q) :
   (endpointError x q:ℝ)≤(∑ d∈q.divisors,primitiveError x d)/(q.totient:ℝ)+
     (Nat.log 2 ⌊x⌋₊:ℝ)*rlog q:=by
 apply (endpointError_le_characterMeanError x hq).trans
 apply (characterMeanError_le_primitive_average x hq).trans
 exact add_le_add_left (Qh (induced_primitive_sum_le x hq) (Qf _)) _
theorem nat_le_card_divisors_mul_totient (q:ℕ):q≤q.divisors.card*q.totient:=by
 calc
   q=∑ d∈q.divisors,d.totient:=(Nat.sum_totient q).symm
   _≤∑ _d∈q.divisors,q.totient:=by
     apply Qd
     intro d hd
     exact QS (Qr.mpr (Qw (Qn.mp hd).2))
       (Nat.totient_dvd_of_dvd (Qn.mp hd).1)
   _=_:=by simp
theorem divisorMultiplicity_two (q:ℕ):divisorMultiplicity 2 q=q.divisors.card:=by
 rw [show 2=1+1 from rfl,divisorMultiplicity_succ]
 calc
   _=∑ _d∈q.divisors,1:=by
     apply sum_eq rfl
     intro d hd
     simp [divisorMultiplicity,zeta_apply_ne
       (Zo (Qn.mp hd).1 (Qw (Qn.mp hd).2)).ne']
   _=_:=by simp
theorem sum_totient_reciprocal_le (Q:ℕ) :
   (∑ q∈finIcc 1 Q,(1:ℝ)/(q.totient:ℝ))≤(harmonic Q:ℝ)^2:=by
 apply le_trans (Qd (g:=fun q=>(divisorMultiplicity 2 q:ℝ)/(q:ℝ)) ?_)
   (sum_divisorMultiplicity_reciprocal_le 2 Q)
 intro q hq
 have n1:(0:ℝ)<q:=by exact_mod_cast (Finset.mem_Icc.mp hq).1
 have hp:(0:ℝ)<q.totient:=by exact_mod_cast Qr.mpr (Finset.mem_Icc.mp hq).1
 rw [divisorMultiplicity_two,div_le_div_iff₀ hp n1,one_mul]
 exact_mod_cast nat_le_card_divisors_mul_totient q
theorem reciprocal_totient_divisor_sum_le (f:ℕ → ℝ) (hf:∀ n,0≤ f n) (Q:ℕ) :
   (∑ q∈finIcc 1 Q,(∑ d∈q.divisors,f d)/(q.totient:ℝ)) ≤
     (∑ d∈finIcc 1 Q,f d/(d.totient:ℝ))*(harmonic Q:ℝ)^2:=by
 classical
 let s:=(finIcc 1 Q).sigma λ q↦ q.divisors
 let t:=(finIcc 1 Q) ×ˢ (finIcc 1 Q)
 let e:(a:ℕ) × ℕ → ℕ × ℕ:=fun x=>(x.2,x.1/x.2)
 have q3:∀ x∈s,e x∈t:=by
   rintro ⟨q,d⟩ hx
   obtain ⟨hq,hd⟩:=Q0.mp hx
   obtain ⟨h5,h4⟩:=Finset.mem_Icc.mp hq
   obtain ⟨e7,n1⟩:=Qn.mp hd
   have m2:0 < d:=Zo e7 h5
   have m7:d≤ q:=QS h5 e7
   have m8:0 < q/d:=XS m7 m2
   exact Z3.mpr ⟨Finset.mem_Icc.mpr ⟨m2,m7.trans h4⟩,
     Finset.mem_Icc.mpr ⟨m8,(Zd q d).trans h4⟩⟩
 have q4:InjOn e s:=by
   rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
   obtain ⟨hq,hd⟩:=Q0.mp hx
   obtain ⟨w2,n6⟩:=Q0.mp hy
   have dw:d=d':=congrArg Prod.fst he
   have b8:q/d=q'/d':=congrArg Prod.snd he
   have e7:d∣q:=(Qn.mp hd).1
   have z7:d'∣q':=(Qn.mp n6).1
   have oq:q=q':=by
     rw [<- Zz e7,<- Zz z7,b8,dw]
   subst d'
   subst q'
   rfl
 have a8:(∑ q∈finIcc 1 Q,(∑ d∈q.divisors,f d)/(q.totient:ℝ)) ≤
     ∑ x∈s,f (e x).1/(e x).1.totient/(e x).2.totient:=by
   dsimp only [s]
   rw [Xn]
   apply Qd
   intro q hq
   rw [sum_div]
   apply Qd
   intro d hd
   have e7:=(Qn.mp hd).1
   have n1:0<q:=(Finset.mem_Icc.mp hq).1
   have m2:0<d:=Zo e7 n1
   have pz:0<q/d:=XS (QS n1 e7) m2
   have ht:(d.totient:ℝ)*(q/d).totient≤q.totient:=by
     have hh:=Nat.totient_super_multiplicative d (q/d)
     rw [We e7] at hh
     exact_mod_cast hh
   dsimp only [e]
   rw [Ww]
   exact Qt (hf d) (mul_pos
     (by exact_mod_cast Qr.mpr m2) (by exact_mod_cast Qr.mpr pz)) ht
 apply a8.trans
 calc
   _=∑ x∈s.image e,f x.1/(x.1.totient:ℝ)/(x.2.totient:ℝ):=by
     rw [Zw q4]
   _≤∑ x∈t,f x.1/(x.1.totient:ℝ)/(x.2.totient:ℝ):=
     sum_le_of_subset (ZJ.mpr q3)
       (λ x _ _↦ Q3 (Q3 (hf _) (Qf _)) (Qf _))
   _=(∑ d∈finIcc 1 Q,f d/(d.totient:ℝ))*(∑ k∈finIcc 1 Q,(1:ℝ)/k.totient):=by
     simp only [t,Finset.sum_product,div_eq_mul_inv,one_mul,Finset.sum_mul,Finset.mul_sum]
     rw [Ze]
   _≤_:=Qa (sum_totient_reciprocal_le Q)
     (QB (λ _ _↦ Q3 (hf _) (Qf _)))
theorem endpointErrors_le_primitive_weighted_sum (x:ℝ) (Q:ℕ) :
   (∑ q∈finIcc 1 Q,(endpointError x q:ℝ))≤
     (∑ d∈finIcc 1 Q,primitiveError x d/(d.totient:ℝ))*(harmonic Q:ℝ)^2+
     (Q:ℝ)*(Nat.log 2 ⌊x⌋₊:ℝ)*rlog Q:=by
 calc
   _≤∑ q∈finIcc 1 Q,((∑ d∈q.divisors,primitiveError x d)/(q.totient:ℝ)+
       (Nat.log 2 ⌊x⌋₊:ℝ)*rlog q):=
     Qd (λ q hq↦ endpointError_le_primitive_conductors x (Finset.mem_Icc.mp hq).1)
   _=(∑ q∈finIcc 1 Q,(∑ d∈q.divisors,primitiveError x d)/(q.totient:ℝ))+
       ∑ q∈finIcc 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*rlog q:=sum_add_distrib
   _≤_:=by
     apply add_le_add (reciprocal_totient_divisor_sum_le _ (primitiveError_nonneg x) Q)
     calc
       _≤∑ _q∈finIcc 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*rlog Q:=by
         apply Qd
         intro q hq
         exact Qa (Q1
           (by exact_mod_cast (Finset.mem_Icc.mp hq).1) (by exact_mod_cast (Finset.mem_Icc.mp hq).2))
           (Qf _)
       _=_:=by simp [mul_assoc]
noncomputable def cutoff (T:ℕ) (f:ArithmeticFunction ℝ):ArithmeticFunction ℝ:=
 ⟨λ n↦ if n≤T then f n else 0,by simp⟩
@[simp] theorem arithmeticCutoff_apply (T n:ℕ) (f:ArithmeticFunction ℝ) :
   cutoff T f n=if n≤T then f n else 0:=rfl
theorem vaughan_identity (U V:ℕ) :
   Λ =
     cutoff U Λ+
     cutoff V (μ:ArithmeticFunction ℝ)*ArithmeticFunction.log-
     cutoff V (μ:ArithmeticFunction ℝ)*
       cutoff U Λ*(ArithmeticFunction.zeta:ArithmeticFunction ℝ)+
     ((μ:ArithmeticFunction ℝ)-cutoff V μ)*
       (Λ-cutoff U Λ)*
       (ArithmeticFunction.zeta:ArithmeticFunction ℝ):=by
 rw [<-ArithmeticFunction.vonMangoldt_mul_zeta]
 have pq:(μ:ArithmeticFunction ℝ)*ArithmeticFunction.zeta=1:=
   ArithmeticFunction.coe_moebius_mul_coe_zeta
 linear_combination
   (cutoff U Λ-Λ)*pq
noncomputable def typeIICoeff (U:ℕ):ArithmeticFunction ℝ:=
 (Λ-cutoff U Λ)*
   (ArithmeticFunction.zeta:ArithmeticFunction ℝ)
theorem typeIICoeff_eq (U n:ℕ) :
   typeIICoeff U n=
     ∑ d∈n.divisors,if U<d then Λ d else 0:=by
 rw [typeIICoeff,ArithmeticFunction.coe_mul_zeta_apply]
 apply sum_eq rfl
 intro d _
 change Λ d-(if d≤U then Λ d else 0)=_
 by_cases hd:d≤U
 · simp [hd,not_lt_of_ge hd]
 · simp [hd,lt_of_not_ge hd]
theorem typeIICoeff_nonneg (U n:ℕ) :
   0≤typeIICoeff U n:=by
 rw [typeIICoeff_eq]
 exact QB (λ _ _↦ by split_ifs <;> positivity)
theorem typeIICoeff_le_log (U n:ℕ) :
   typeIICoeff U n≤rlog n:=by
 rw [typeIICoeff_eq,<-vonMangoldt_sum]
 apply Qd
 intro d _
 split_ifs
 · rfl
 · exact vonMangoldt_nonneg
theorem typeIICoeff_zero_of_le {U n:ℕ} (hn:n≤U) :
   typeIICoeff U n=0:=by
 rw [typeIICoeff_eq]
 apply sum_eq_zero
 intro d hd
 have m7:=QS (Qw (Qn.mp hd).2)
   (Qn.mp hd).1
 exact Qm (by omega)
end
-- AdditiveSieve
section
open scoped ComplexConjugate
theorem symmetric_kernel_quadratic_le {ι:Type*} (s:Finset ι) (a:ι→ ℝ)
   (w:ι→ ι→ ℝ) (hw:∀ i∈s,∀ j∈s,0≤w i j)
   (hs:∀ i∈s,∀ j∈s,w i j=w j i) :
   (∑ i∈s,∑ j∈s,a i*a j*w i j)≤∑ i∈s,a i^2*(∑ j∈s,w i j):=by
 have hh:(∑ i∈s,∑ j∈s,a i*a j*w i j)≤
     ∑ i∈s,∑ j∈s,(a i^2*w i j+a j^2*w i j)/2:=by
   apply Qd
   intro i hi
   apply Qd
   intro j hj
   have h:=Qe (Qk (a i-a j)) (hw i hi j hj)
   nlinarith
 have fo:(∑ i∈s,∑ j∈s,a j^2*w i j)=(∑ i∈s,∑ j∈s,a i^2*w i j):=by
   rw [Ze]
   apply sum_eq rfl
   intro i hi
   apply sum_eq rfl
   intro j hj
   rw [hs j hj i hi]
 calc
   _≤_:=hh
   _=_:=by
     simp_rw [<-sum_div,sum_add_distrib]
     rw [fo]
     simp only [Finset.mul_sum]
     ring
theorem norm_sum_smul_sq_le_gram {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   (s:Finset ι) (v:ι→ E) (c:ι→ ℂ) :
   ‖∑ i∈s,c i • v i‖^2≤∑ i∈s,‖c i‖^2*(∑ j∈s,‖inner ℂ (v i) (v j)‖):=by
 calc
   _=∑ i∈s,∑ j∈s,(conj (c i)*(c j*inner ℂ (v i) (v j))).re:=by
     rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
     simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,Finset.mul_sum,map_sum]
     rw [Ze]
     apply sum_eq rfl
     intro i _
     apply sum_eq rfl
     intro j _
     change (c j*(conj (c i)*inner ℂ (v i) (v j))).re=_
     congr 1
     ring
   _≤∑ i∈s,∑ j∈s,‖c i‖*‖c j‖*‖inner ℂ (v i) (v j)‖:=by
     apply Qd
     intro i _
     apply Qd
     intro j _
     simpa only [norm_mul,norm_conj,mul_assoc] using
       QO (conj (c i)*(c j*inner ℂ (v i) (v j)))
   _≤_:=symmetric_kernel_quadratic_le s (λ i↦ ‖c i‖)
     (λ i j↦ ‖inner ℂ (v i) (v j)‖) (λ _ _ _ _↦ norm_nonneg _)
     (λ i _ j _↦ by rw [<-inner_conj_symm,norm_conj])
theorem gram_large_sieve {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   (s:Finset ι) (v:ι→ E) {B:ℝ} (hB:0≤B)
   (fu:∀ i∈s,(∑ j∈s,‖inner ℂ (v i) (v j)‖)≤B) (x:E) :
   (∑ i∈s,‖inner ℂ (v i) x‖^2)≤B*‖x‖^2:=by
 let c:ι→ ℂ:=fun i=>inner ℂ (v i) x
 let y:E:=∑ i∈s,c i • v i
 let A:ℝ:=∑ i∈s,‖c i‖^2
 have hA:0≤A:=QB (λ _ _↦ Qk _)
 have hy:‖y‖^2≤B*A:=by
   apply (norm_sum_smul_sq_le_gram s v c).trans
   calc
     _≤∑ i∈s,‖c i‖^2*B:=Qd
       (λ i hi↦ Qa (fu i hi) (Qk _))
     _=B*A:=by rw [<-Finset.sum_mul,mul_comm]
 have e4:inner ℂ x y=(A:ℂ):=by
   simp only [y,inner_sum,inner_smul_right,A,ofReal_sum]
   apply sum_eq rfl
   intro i _
   change inner ℂ (v i) x*inner ℂ x (v i)=_
   rw [<-inner_conj_symm x (v i)]
   simpa only [Complex.normSq_eq_norm_sq,c] using mul_conj (inner ℂ (v i) x)
 have hn:=norm_inner_le_norm (𝕜:=ℂ) x y
 rw [e4,norm_real,norm_eq_abs,Qi hA] at hn
 have db:A^2≤‖x‖^2*‖y‖^2:=by
   nlinarith [norm_nonneg x,norm_nonneg y]
 have b2:=Qa hy (Qk ‖x‖)
 change A≤B*‖x‖^2
 by_cases jz:A=0
 · rw [jz]
   exact Qe hB (Qk _)
 · apply le_of_mul_le_mul_right (a:=A) ?_ (lt_of_le_of_ne hA (Ne.symm jz))
   calc
     A*A=A^2:=by ring
     _≤_:=db.trans b2
     _=(B*‖x‖^2)*A:=by ring
noncomputable def bvExp (x:ℝ):ℂ:=Complex.exp (Complex.I*(2*Real.pi*x:ℝ))
@[simp] theorem bvExp_zero:bvExp 0=1:=by simp [bvExp]
@[simp] theorem norm_bvExp (x:ℝ):‖bvExp x‖=1:=by simp [bvExp,Complex.norm_exp]
theorem bvExp_add (x y:ℝ):bvExp (x+y)=bvExp x*bvExp y:=by
 unfold bvExp
 rw [<-Complex.exp_add]
 congr 1
 push_cast
 ring
theorem conj_bvExp (x:ℝ):conj (bvExp x)=bvExp (-x):=by
 unfold bvExp
 rw [<-Complex.exp_conj]
 congr 1
 simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
 push_cast
 ring
theorem bvExp_nat_mul (n:ℕ) (x:ℝ):bvExp ((n:ℝ)*x)=bvExp x^n:=by
 unfold bvExp
 rw [<-Complex.exp_nat_mul]
 congr 1
 push_cast
 ring
theorem bvExp_sub_one_lower {x:ℝ} (hx:|x|≤1/2) :
   4*|x|≤‖bvExp x-1‖:=by
 rw [bvExp,Complex.norm_exp_I_mul_ofReal_sub_one]
 have hs:|Real.pi*x|≤Real.pi/2:=by
   rw [abs_mul,Qu ZW]
   nlinarith [ZW]
 have h:=Real.mul_abs_le_abs_sin hs
 rw [abs_mul,Qu ZW] at h
 have oz:Real.pi≠0:=ne_of_gt ZW
 have he:2/Real.pi*(Real.pi*|x|)=2*|x|:=by field_simp
 rw [he] at h
 have x0:2*Real.pi*x/2=Real.pi*x:=by ring
 rw [x0,norm_eq_abs,abs_mul,Qu (by norm_num:(0:ℝ)<2)]
 linarith
theorem exponential_sum_bound (N:ℕ) {x:ℝ} (hx:|x|≤1/2) (c9:x≠0) :
   ‖∑ n∈Finset.range N,bvExp ((n:ℝ)*x)‖≤1/(2*|x|):=by
 have ha:0 < |x|:=abs_pos.mpr c9
 have b6:=bvExp_sub_one_lower hx
 have hn:0<‖bvExp x-1‖:=lt_of_lt_of_le (by positivity:0<4*|x|) b6
 have he:=geom_sum_mul (bvExp x) N
 have a4:=congrArg norm he
 rw [norm_mul] at a4
 have hu:‖bvExp x^N-1‖≤2:=by
   calc
     _≤‖bvExp x^N‖+‖(1:ℂ)‖:=QL _ _
     _=2:=by simp [norm_pow]; norm_num
 have nz:‖∑ n∈Finset.range N,bvExp x^n‖*(4*|x|)≤2:=by
   exact (Qa b6 (norm_nonneg _)).trans (a4.trans_le hu)
 simp_rw [bvExp_nat_mul]
 apply (le_div_iff₀ (by positivity:(0:ℝ)<2*|x|)).mpr
 nlinarith
theorem reciprocal_sum_le_harmonic {ι:Type*} (s:Finset ι) (t:ι→ ℝ) (D:ℕ)
   (ht:∀ i∈s,1≤t i ∧ t i≤D)
   (b1:∀ i∈s,∀ j∈s,i≠j→ 1≤|t i-t j|) :
   (∑ i∈s,1/t i)≤(harmonic D:ℝ):=by
 classical
 let r:ι→ ℕ:=fun i=>⌊t i⌋₊
 have hr:∀ i∈s,r i∈finIcc 1 D:=by
   intro i hi
   exact Finset.mem_Icc.mpr ⟨X2 (by simpa using (ht i hi).1),
     Nat.floor_le_of_le (ht i hi).2⟩
 have e1:InjOn r s:=by
   intro i hi j hj he
   by_contra e0
   have h:=b1 i hi j hj e0
   have qf:=Q6 (le_trans (by norm_num:(0:ℝ)≤1) (ht i hi).1)
   have uv:=Q6 (le_trans (by norm_num:(0:ℝ)≤1) (ht j hj).1)
   have qe:=Qy (t i)
   have ut:=Qy (t j)
   change ⌊t i⌋₊=⌊t j⌋₊ at he
   rw [he] at qf qe
   rcases le_abs.mp h with h|h <;> linarith
 calc
   _≤∑ i∈s,1/(r i:ℝ):=by
     apply Qd
     intro i hi
     apply ZC
     · exact_mod_cast (Finset.mem_Icc.mp (hr i hi)).1
     · exact Q6 (le_trans (by norm_num:(0:ℝ)≤1) (ht i hi).1)
   _=∑ k∈s.image r,1/(k:ℝ):=(Zw (f:=fun k:ℕ=>(1:ℝ)/k) e1).symm
   _≤∑ k∈finIcc 1 D,1/(k:ℝ):=
     sum_le_of_subset (ZJ.mpr hr)
       (λ _ _ _↦ by positivity)
   _=_:=by simp [harmonic_eq_sum_Icc]
theorem reciprocal_sum_le_scaled_harmonic {ι:Type*} (s:Finset ι) (t:ι→ ℝ)
   {D:ℕ} (hD:0<D) (ht:∀ i∈s,1/(D:ℝ)≤t i ∧ t i≤1)
   (b1:∀ i∈s,∀ j∈s,i≠j→ 1/(D:ℝ)≤|t i-t j|) :
   (∑ i∈s,1/t i)≤(D:ℝ)*(harmonic D:ℝ):=by
 have m5:0<(D:ℝ):=by exact_mod_cast hD
 have hh:=reciprocal_sum_le_harmonic s (λ i↦ (D:ℝ)*t i) D
   (λ   i hi↦ ⟨by
     have h:=Qa (ht i hi).1 m5.le
     field_simp at h
     nlinarith,
     by nlinarith [(ht i hi).2]⟩)
   (λ   i hi j hj e0↦ by
     rw [<-mul_sub,abs_mul,Qu m5]
     have h:=(div_le_iff₀ m5).mp (b1 i hi j hj e0)
     nlinarith)
 have hm:=Qa hh m5.le
 rw [Finset.mul_sum] at hm
 calc
   _=∑ i∈s,(D:ℝ)*(1/((D:ℝ)*t i)):=by
     apply sum_eq rfl
     intro i _
     field_simp
   _≤_:=hm
@[simp] theorem bvExp_int (m:ℤ):bvExp m=1:=by
 unfold bvExp
 have he:Complex.I*((2*Real.pi*(m:ℝ):ℝ):ℂ)=(m:ℂ)*(2*Real.pi*Complex.I):=by
   push_cast
   ring
 rw [he,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
theorem bvExp_sub_int (x:ℝ) (m:ℤ):bvExp (x-m)=bvExp x:=by
 rw [sub_eq_add_neg,bvExp_add]
 have h:bvExp (-(m:ℝ))=1:=by simpa using bvExp_int (-m)
 rw [h,mul_one]
noncomputable def bvCentered (x:ℝ):ℝ:=x-(⌊x+1/2⌋:ℤ)
theorem abs_bvCentered_le (x:ℝ):|bvCentered x|≤1/2:=by
 have hl:=Int.floor_le (x+1/2)
 have hu:=Int.lt_floor_add_one (x+1/2)
 dsimp [bvCentered]
 exact Zk.mpr ⟨by linarith,by linarith⟩
theorem bvExp_centered (x:ℝ):bvExp (bvCentered x)=bvExp x:=bvExp_sub_int _ _
theorem exponential_sum_centered (N:ℕ) (x:ℝ) :
   (∑ n∈Finset.range N,bvExp ((n:ℝ)*bvCentered x))=
     ∑ n∈Finset.range N,bvExp ((n:ℝ)*x):=by
 simp_rw [bvExp_nat_mul,bvExp_centered]
theorem centered_difference_separated {ι:Type*} (s:Finset ι) (θ:ι→ ℝ) {D:ℕ}
   (b1:∀ i∈s,∀ j∈s,i≠j→ ∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (a:ℝ) {i j:ι} (hi:i∈s) (hj:j∈s) (e0:i≠j) :
   1/(D:ℝ)≤|bvCentered (θ i-a)-bvCentered (θ j-a)|:=by
 have h:=b1 i hi j hj e0 (⌊θ i-a+1/2⌋-⌊θ j-a+1/2⌋)
 dsimp [bvCentered]
 convert h using 2
 push_cast
 ring
theorem exponential_kernel_row_bound {ι:Type*} (s:Finset ι) (θ:ι→ ℝ)
   {D:ℕ} (hD:0<D)
   (b1:∀ i∈s,∀ j∈s,i≠j→ ∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈s) :
   (∑ j∈s,‖∑ n∈Finset.range N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
     (N:ℝ)+(D:ℝ)*(harmonic D:ℝ):=by
 classical
 let t:=s.erase i
 let r:=fun j=>bvCentered (θ j-θ i)
 have m5:0<(D:ℝ):=by exact_mod_cast hD
 have hr:∀ j∈t,1/(D:ℝ)≤|r j|:=by
   intro j hj
   rcases Q5.mp hj with ⟨az,qa⟩
   exact b1 j qa i hi az ⌊θ j-θ i+1/2⌋
 have hn:∀ j∈t,r j≠0:=by
   intro j hj qb
   have h:=hr j hj
   rw [qb,abs_zero] at h
   exact (not_le_of_gt (QY.mpr m5)) h
 have g1:∀ j∈t,∀ k∈t,j≠k→ 1/(D:ℝ)≤|r j-r k|:=by
   intro j hj k hk w9
   exact centered_difference_separated s θ b1 (θ i)
     (ZI hj) (ZI hk) w9
 have g4:∀ b:Bool,
     (∑ j∈t.filter (λ j↦ decide (0≤r j)=b),1/|r j|)≤(D:ℝ)*(harmonic D:ℝ):=by
   intro b
   apply reciprocal_sum_le_scaled_harmonic _ _ hD
   · intro j hj
     exact ⟨hr j ((Qc.mp hj).1),(abs_bvCentered_le _).trans (by norm_num)⟩
   · intro j hj k hk w9
     have h:=g1 j ((Qc.mp hj).1) k ((Qc.mp hk).1) w9
     have dl:=(Qc.mp hj).2
     have dk:=(Qc.mp hk).2
     cases b <;> simp only [XA,decide_eq_true_eq,not_le] at dl dk
     · simpa only [Wp dl,Wp dk,neg_sub_neg,XE] using h
     · simpa only [Qi dl,Qi dk] using h
 have tj:(∑ j∈t,1/|r j|)≤2*(D:ℝ)*(harmonic D:ℝ):=by
   have hp:=g4 true
   have hm:=g4 false
   simp only [decide_eq_true_eq,XA] at hp hm
   have he:=Finset.sum_filter_add_sum_filter_not t (λ j↦ 0≤r j) (λ j↦ 1/|r j|)
   linarith
 have tk:(∑   j∈t,‖∑ n∈Finset.range N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
     (D:ℝ)*(harmonic D:ℝ):=by
   calc
     _≤∑ j∈t,1/(2*|r j|):=by
       apply Qd
       intro j hj
       rw [<-exponential_sum_centered]
       exact exponential_sum_bound N (abs_bvCentered_le _) (hn j hj)
     _=(∑ j∈t,1/|r j|)/2:=by
       rw [sum_div]
       apply sum_eq rfl
       intro j _
       ring
     _≤_:=by linarith
 rw [<-ZX _ _ hi]
 have hd:‖∑ n∈Finset.range N,bvExp ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):=by simp
 rw [hd]
 linarith
noncomputable def bvExponentialVector (N:ℕ) (θ:ℝ):EuclideanSpace ℂ (Fin N):=
 WithLp.toLp 2 (λ n↦ bvExp (-((n:ℕ):ℝ)*θ))
theorem inner_bvExponentialVector (N:ℕ) (θ η:ℝ) :
   inner ℂ (bvExponentialVector N θ) (bvExponentialVector N η)=
     ∑ n∈Finset.range N,bvExp ((n:ℝ)*(θ-η)):=by
 simp only [Xl,RCLike.inner_apply,bvExponentialVector]
 simp_rw [mul_comm (bvExp _)]
 simp_rw [conj_bvExp,<-bvExp_add]
 have he:∀ n:Fin N,-(-((n:ℕ):ℝ)*θ)+(-((n:ℕ):ℝ)*η)=((n:ℕ):ℝ)*(θ-η):=by
   intro n
   ring
 simp_rw [he]
 exact sum_univ_eq_sum_range (λ n:ℕ↦ bvExp ((n:ℝ)*(θ-η))) N
theorem inner_bvExponentialVector_coefficients (N:ℕ) (θ:ℝ) (a:Fin N→ ℂ) :
   inner ℂ (bvExponentialVector N θ) (WithLp.toLp 2 a)=
     ∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*θ):=by
 simp only [Xl,RCLike.inner_apply,bvExponentialVector]
 apply sum_eq rfl
 intro n _
 rw [conj_bvExp]
 congr 2
 ring
theorem additive_large_sieve {ι:Type*} (s:Finset ι) (θ:ι→ ℝ)
   {D:ℕ} (hD:0<D)
   (b1:∀ i∈s,∀ j∈s,i≠j→ ∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) (a:Fin N→ ℂ) :
   (∑ i∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*θ i)‖^2)≤
     ((N:ℝ)+(D:ℝ)*(harmonic D:ℝ))*(∑ n:Fin N,‖a n‖^2):=by
 have hH:0≤(harmonic D:ℝ):=by
   rw [harmonic_eq_sum_Icc,Rat.cast_sum]
   exact QB (λ _ _↦ by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity)
 have hB:0≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):=by positivity
 have hr:∀ i∈s,(∑ j∈s,‖inner ℂ (bvExponentialVector N (θ i))
     (bvExponentialVector N (θ j))‖)≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):=by
   intro i hi
   simp_rw [inner_bvExponentialVector]
   have hh:=exponential_kernel_row_bound s (λ i↦ -θ i) hD
     (λ   j hj k hk w9 m↦ by
       have h:=b1 j hj k hk w9 (-m)
       have he:-θ j- -θ k-(m:ℝ)=-(θ j-θ k-(-m:ℤ)):=by
         push_cast
         ring
       rw [he,abs_neg]
       exact h) N hi
   convert hh using 1
   apply sum_eq rfl
   intro j _
   congr 1
   apply sum_eq rfl
   intro n _
   congr 1
   ring
 have h:=gram_large_sieve s (λ i↦ bvExponentialVector N (θ i)) hB hr (WithLp.toLp 2 a)
 simpa only [inner_bvExponentialVector_coefficients,EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp] using h
theorem rat_abs_lower (r:ℚ) (hr:r≠0):1/(r.den:ℝ)≤|(r:ℝ)|:=by
 have hn:r.num≠0:=fun h=>hr (Rat.zero_of_num_zero h)
 have ha:(1:ℝ)≤|(r.num:ℝ)|:=by
   exact_mod_cast Int.one_le_abs hn
 rw [Rat.cast_def,abs_div,Qu (by exact_mod_cast r.den_pos:(0:ℝ)<r.den)]
 exact Qh ha (Qf _)
theorem rational_frequency_separation {r t:ℚ} {Q:ℕ}
   (hr:0≤r ∧ r<1) (ht:0≤t ∧ t<1) (co:r≠t)
   (om:r.den≤Q) (oa:t.den≤Q) (m:ℤ) :
   1/((Q^2:ℕ):ℝ)≤|(r:ℝ)-(t:ℝ)-m|:=by
 have nx:r-t-(m:ℚ)≠0:=by
   intro he
   have dg:m=0:=by
     have d5:(-1:ℚ)<(m:ℚ):=by linarith [hr.1,ht.2]
     have v1:(m:ℚ)<1:=by linarith [ht.1,hr.2]
     have h1:(-1:ℤ) < m:=by exact_mod_cast d5
     have h2:m<1:=by exact_mod_cast v1
     omega
   simp only [dg,Int.cast_zero,sub_zero,sub_eq_zero] at he
   exact co he
 have hd:(r-t-(m:ℚ)).den≤Q^2:=by
   rw [Rat.sub_intCast_den]
   calc
     _≤ r.den*t.den:=QS (ZA r.den_pos t.den_pos) (Rat.sub_den_dvd _ _)
     _≤ Q*Q:=Nat.mul_le_mul om oa
     _=_:=by ring
 have hl:=rat_abs_lower (r-t-(m:ℚ)) nx
 push_cast at hl
 exact (ZC
   (by exact_mod_cast (r-t-(m:ℚ)).den_pos:(0:ℝ)<(r-t-(m:ℚ)).den)
   (by exact_mod_cast hd)).trans hl
theorem rational_additive_large_sieve (s:Finset ℚ) {Q:ℕ} (hQ:0<Q)
   (hs:∀ r∈s,0≤r ∧ r<1 ∧ r.den≤Q) (N:ℕ) (a:Fin N→ ℂ) :
   (∑ r∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(r:ℝ))‖^2)≤
     ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):=by
 have h:=additive_large_sieve s (λ r↦ (r:ℝ)) (pow_pos hQ 2)
   (λ   r hr t ht co m↦ rational_frequency_separation
     ⟨(hs r hr).1,(hs r hr).2.1⟩ ⟨(hs t ht).1,(hs t ht).2.1⟩ co
     (hs r hr).2.2 (hs t ht).2.2 m) N a
 simpa only [ZN] using h
end
-- MultiplicativeSieve
section
open scoped ComplexConjugate
theorem conj_stdAddChar {q:ℕ} [NeZero q] (a:ZMod q) :
   conj (stdAddChar a)=stdAddChar (-a):=by
 rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
 exact Circle.coe_inv_eq_conj (ZMod.toCircle a) |>.symm
theorem conj_gaussSum_eq_dft_inverse {q:ℕ} [NeZero q] (χ:ComplexChar q) :
   conj (gaussSum χ stdAddChar)=dft (χ⁻¹:ComplexChar q) 1:=by
 simp only [gaussSum,map_sum,map_mul,ZMod.dft_apply,smul_eq_mul,mul_one]
 apply sum_eq rfl
 intro a _
 rw [conj_stdAddChar]
 have h:conj (χ a)=(χ⁻¹) a:=Wh χ a
 rw [h,mul_comm]
theorem primitive_gauss_mul_conjugate {q:ℕ} [NeZero q] {χ:ComplexChar q}
   (hχ:χ.IsPrimitive) :
   gaussSum χ stdAddChar*conj (gaussSum χ stdAddChar)=(q:ℂ):=by
 have hf:dft χ=(λ k↦ χ⁻¹ (-k)*gaussSum χ stdAddChar):=by
   funext k
   exact hχ.fourierTransform_eq_inv_mul_gaussSum k
 have hh:=congrFun (ZMod.dft_dft χ) (-1)
 rw [hf,ZMod.dft_mul_const,ZMod.dft_comp_neg] at hh
 change dft (χ⁻¹:ComplexChar q) (-(-1))*gaussSum χ stdAddChar=_ at hh
 simp only [neg_neg,map_one,smul_eq_mul,mul_one] at hh
 rw [conj_gaussSum_eq_dft_inverse,mul_comm]
 exact hh
theorem primitive_gauss_norm_sq {q:ℕ} [NeZero q] {χ:ComplexChar q}
   (hχ:χ.IsPrimitive):‖gaussSum χ stdAddChar‖^2=(q:ℝ):=by
 have h:=primitive_gauss_mul_conjugate hχ
 rw [mul_conj,Complex.normSq_eq_norm_sq] at h
 exact_mod_cast h
noncomputable def characterUnitVector {q:ℕ} [NeZero q] (u:(ZMod q)ˣ) :
   EuclideanSpace ℂ (ComplexChar q):=WithLp.toLp 2 (λ χ↦ χ u)
theorem conj_character_unit {q:ℕ} [NeZero q] (χ:ComplexChar q) (u:(ZMod q)ˣ) :
   conj (χ u)=χ (u.val⁻¹):=by
 change star (χ (u:ZMod q))=_
 rw [Wh,MulChar.inv_apply,Ring.inverse_unit,Wy]
theorem inner_characterUnitVector {q:ℕ} [NeZero q] (u v:(ZMod q)ˣ) :
   inner ℂ (characterUnitVector u) (characterUnitVector v)=if u=v then (q.totient:ℂ) else 0:=by
 classical
 simp only [Xl,RCLike.inner_apply,characterUnitVector]
 simp_rw [conj_character_unit]
 have he:(∑ χ:ComplexChar q,χ v*χ (u.val⁻¹))=
     ∑ χ:ComplexChar q,χ (u.val⁻¹)*χ v:=by
   apply sum_eq rfl
   intro χ _
   rw [mul_comm]
 rw [he,sum_char_inv_mul_char_eq ℂ u.isUnit]
 simp only [Units.val_inj]
theorem character_transform_bound {q:ℕ} [NeZero q] (f:(ZMod q)ˣ→ ℂ) :
   (∑ χ:ComplexChar q,‖∑ u:(ZMod q)ˣ,f u*χ u‖^2)≤
     (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖f u‖^2):=by
 classical
 have hv:∀ u:(ZMod q)ˣ,(∑ v:(ZMod q)ˣ,
     ‖inner ℂ (characterUnitVector u) (characterUnitVector v)‖)=(q.totient:ℝ):=by
   intro u
   simp only [inner_characterUnitVector]
   simp_rw [apply_ite norm]
   simp
 have h:=norm_sum_smul_sq_le_gram Finset.univ (λ u:(ZMod q)ˣ↦ characterUnitVector u) f
 simp_rw [hv] at h
 rw [<-Finset.sum_mul,mul_comm] at h
 rw [EuclideanSpace.norm_sq_eq] at h
 simpa only [WithLp.ofLp_sum,WithLp.ofLp_smul,characterUnitVector,Finset.sum_apply,Pi.smul_apply,
   smul_eq_mul] using h
noncomputable def seqCharSum {q N:ℕ} (a:Fin N→ ℂ) (χ:ComplexChar q):ℂ:=
 ∑ n:Fin N,a n*χ ((n:ℕ):ZMod q)
noncomputable def fourierSum {q N:ℕ} [NeZero q] (a:Fin N→ ℂ) (u:ZMod q):ℂ:=
 ∑ n:Fin N,a n*stdAddChar (((n:ℕ):ZMod q)*u)
theorem primitive_inverse {q:ℕ} {χ:ComplexChar q} (hχ:χ.IsPrimitive) :
   (χ⁻¹).IsPrimitive:=by
 change (χ⁻¹).conductor=q
 rw [conductor_inv]
 exact hχ
theorem multiply_sum_units {q:ℕ} [NeZero q] (χ:ComplexChar q) (f:ZMod q→ ℂ) :
   (∑ x:ZMod q,χ x*f x)=∑ u:(ZMod q)ˣ,χ u*f u:=by
 symm
 apply Fintype.sum_of_injective Units.val ZZ
 · intro x hx
   have hu:¬IsUnit x:=by
     rintro ⟨u,rfl⟩
     exact hx ⟨u,rfl⟩
   rw [Wi _ hu,zero_mul]
 · intro u
   rfl
theorem primitive_character_gauss_expansion {q N:ℕ} [NeZero q]
   (a:Fin N→ ℂ) {χ:ComplexChar q} (hχ:χ.IsPrimitive) :
   gaussSum (χ⁻¹) stdAddChar*seqCharSum a χ=
     ∑ u:(ZMod q)ˣ,fourierSum (q:=q) a (u:ZMod q)*(χ⁻¹) u:=by
 have hg (n:Fin N):=gaussSum_mulShift_of_isPrimitive stdAddChar
   (primitive_inverse hχ) (((n:ℕ):ZMod q))
 simp only [inv_inv] at hg
 unfold seqCharSum
 rw [Finset.mul_sum]
 calc
   _=∑ n:Fin N,a n*gaussSum (χ⁻¹) (ZMod.stdAddChar.mulShift (((n:ℕ):ZMod q))):=by
     apply sum_eq rfl
     intro n _
     rw [hg]
     ring
   _=∑ x:ZMod q,(χ⁻¹) x*fourierSum a x:=by
     simp only [gaussSum,AddChar.mulShift_apply,Finset.mul_sum,fourierSum]
     rw [Ze]
     apply sum_eq rfl
     intro x _
     apply sum_eq rfl
     intro n _
     ring
   _=∑ u:(ZMod q)ˣ,(χ⁻¹) u*fourierSum (q:=q) a (u:ZMod q):=multiply_sum_units _ _
   _=_:=by
     apply sum_eq rfl
     intro u _
     rw [mul_comm]
theorem primitive_character_energy_le {q N:ℕ} [NeZero q] (a:Fin N→ ℂ) :
   (q:ℝ)/(q.totient:ℝ)*
       (∑ χ∈(Finset.univ:Finset (ComplexChar q)).filter (λ χ↦ χ.IsPrimitive),
         ‖seqCharSum a χ‖^2)≤
     ∑ u:(ZMod q)ˣ,‖fourierSum (q:=q) a (u:ZMod q)‖^2:=by
 classical
 have hφ:(0:ℝ)<q.totient:=by exact_mod_cast Qr.mpr (NeZero.pos q)
 have hs:(q:ℝ)*
       (∑ χ∈(Finset.univ:Finset (ComplexChar q)).filter (λ χ↦ χ.IsPrimitive),
         ‖seqCharSum a χ‖^2)≤
     (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖fourierSum (q:=q) a (u:ZMod q)‖^2):=by
   rw [Finset.mul_sum]
   calc
     _=∑ χ∈(Finset.univ:Finset (ComplexChar q)).filter (λ χ↦ χ.IsPrimitive),
         ‖∑ u:(ZMod q)ˣ,fourierSum (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2:=by
       apply sum_eq rfl
       intro χ hχ
       have hp:=(Qc.mp hχ).2
       have h:=congrArg (λ z:ℂ↦ ‖z‖^2) (primitive_character_gauss_expansion a hp)
       rwa [norm_mul,mul_pow,primitive_gauss_norm_sq (primitive_inverse hp)] at h
     _≤∑ χ:ComplexChar q,‖∑ u:(ZMod q)ˣ,fourierSum (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2:=
       sum_le_of_subset (QU _ _) (λ _ _ _↦ Qk _)
     _=∑ χ:ComplexChar q,‖∑ u:(ZMod q)ˣ,fourierSum (q:=q) a (u:ZMod q)*χ u‖^2:=by
       exact Fintype.sum_bijective (λ χ:ComplexChar q↦ χ⁻¹)
         inv_involutive.bijective _ _ (λ _↦ rfl)
     _≤_:=character_transform_bound _
 rw [Zx]
 exact (div_le_iff₀ hφ).mpr (by simpa only [mul_comm] using hs)
noncomputable def unitFrequency {q:ℕ} [NeZero q] (u:(ZMod q)ˣ):ℚ:=(u.val.val:ℚ)/q
theorem unitFrequency_den {q:ℕ} [NeZero q] (u:(ZMod q)ˣ):(unitFrequency u).den=q:=by
 have hc:Coprime u.val.val q:=(isUnit_iff_coprime _ _).mp
   (by simpa only [ZMod.natCast_zmod_val] using u.isUnit)
 have he:unitFrequency u=Rat.divInt (u.val.val:ℤ) (q:ℤ):=by
   rw [Rat.divInt_eq_div]
   simp only [unitFrequency,Int.cast_natCast]
 rw [he,Rat.den_divInt]
 simp only [Qm (Int.natCast_ne_zero.mpr (NeZero.ne q)),Int.natAbs_natCast,
   Int.gcd_natCast_natCast,hc.symm.gcd_eq_one,Nat.div_one]
theorem unitFrequency_bounds {q:ℕ} [NeZero q] (u:(ZMod q)ˣ) :
   0≤unitFrequency u ∧ unitFrequency u<1:=by
 have hq:(0:ℚ)<q:=by exact_mod_cast NeZero.pos q
 exact ⟨Q3 (Qf _) hq.le,(Wo hq).mpr (by exact_mod_cast ZMod.val_lt u.val)⟩
noncomputable def fareyFrequency {Q:ℕ} (x:Σ q:Fin Q,(ZMod (q.val+1))ˣ):ℚ:=unitFrequency x.2
theorem fareyFrequency_injective (Q:ℕ) :
   Injective (fareyFrequency (Q:=Q)):=by
 rintro ⟨q,u⟩ ⟨r,v⟩ he
 have hd:=congrArg Rat.den he
 simp only [fareyFrequency,unitFrequency_den] at hd
 have an:q=r:=Fin.ext (by omega)
 subst r
 have hv:u=v:=by
   apply ZZ
   apply ZMod.val_injective
   change (u.val.val:ℚ)/(q.val+1:ℕ)=(v.val.val:ℚ)/(q.val+1:ℕ) at he
   have hq:((q.val+1:ℕ):ℚ)≠0:=by positivity
   have i2:=(div_left_inj' hq).mp he
   exact_mod_cast i2
 subst v
 rfl
theorem fourierSum_eq_bvExp {q N:ℕ} [NeZero q] (a:Fin N→ ℂ) (u:(ZMod q)ˣ) :
   fourierSum (q:=q) a (u:ZMod q)=
     ∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(unitFrequency u:ℝ)):=by
 unfold fourierSum
 apply sum_eq rfl
 intro n _
 congr 1
 have he:(((n:ℕ)*u.val.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*(u:ZMod q):=by simp
 rw [<-he]
 have hh:=ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val.val:ℕ):ℤ)
 simp only [Int.cast_natCast] at hh
 rw [hh]
 unfold bvExp unitFrequency
 push_cast
 congr 1
 ring
theorem multiplicative_large_sieve (Q N:ℕ) (a:Fin N→ ℂ) :
   (∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
     (∑ χ∈(Finset.univ:Finset (ComplexChar (q.val+1))).filter (λ χ↦ χ.IsPrimitive),
       ‖seqCharSum a χ‖^2))≤
     ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):=by
 classical
 by_cases hQ:Q=0
 · subst Q
   simp only [Finset.univ_eq_empty,Finset.sum_empty,Nat.cast_zero,zero_pow (by decide:2≠0),
     zero_mul,add_zero]
   positivity
 have o4:0<Q:=Qw hQ
 let s:Finset ℚ:=Finset.univ.image (fareyFrequency (Q:=Q))
 have hs:∀ r∈s,0≤r ∧ r<1 ∧ r.den≤Q:=by
   intro r hr
   obtain ⟨⟨q,u⟩,_,rfl⟩:=Qo.mp hr
   exact ⟨(unitFrequency_bounds u).1,(unitFrequency_bounds u).2,by
     rw [fareyFrequency,unitFrequency_den]
     omega⟩
 calc
   _≤∑ q:Fin Q,∑ u:(ZMod (q.val+1))ˣ,‖fourierSum (q:=q.val+1) a (u:ZMod (q.val+1))‖^2:=
     Qd (λ _ _↦ primitive_character_energy_le a)
   _=∑ r∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(r:ℝ))‖^2:=by
     dsimp only [s]
     rw [Zw (fareyFrequency_injective Q).injOn,W5]
     apply sum_eq rfl
     intro q _
     apply sum_eq rfl
     intro u _
     rw [fourierSum_eq_bvExp]
     rfl
   _≤_:=rational_additive_large_sieve s o4 hs N a
theorem weighted_sum_mul_sq_le {ι:Type*} (s:Finset ι) (w f g:ι→ ℝ)
   (hw:∀ i∈s,0≤w i) :
   (∑ i∈s,w i*(f i*g i))^2≤(∑ i∈s,w i*f i^2)*(∑ i∈s,w i*g i^2):=by
 apply ZR
 · intro i hi
   exact Qe (hw i hi) (Qk _)
 · intro i hi
   exact Qe (hw i hi) (Qk _)
 · intro i _
   exact le_of_eq (by ring)
noncomputable def primitiveMean (Q:ℕ)
   (f:(q:Fin Q)→ ComplexChar (q.val+1)→ ℝ):ℝ:=
 ∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
   ∑ χ∈(Finset.univ:Finset (ComplexChar (q.val+1))).filter (λ χ↦ χ.IsPrimitive),f q χ
theorem primitiveMean_nonneg {Q:ℕ}
   (f:(q:Fin Q)→ ComplexChar (q.val+1)→ ℝ)
   (hf:∀ q χ,0≤f q χ):0≤primitiveMean Q f:=by
 apply QB
 intro q _
 exact Qe (by positivity) (QB (λ χ _↦ hf q χ))
theorem primitiveMean_cauchy {Q:ℕ}
   (f g:(q:Fin Q)→ ComplexChar (q.val+1)→ ℝ) :
   (primitiveMean Q (λ q χ↦ f q χ*g q χ))^2≤
     primitiveMean Q (λ q χ↦ f q χ^2)*
     primitiveMean Q (λ q χ↦ g q χ^2):=by
 classical
 let w:(Σ q:Fin Q,ComplexChar (q.val+1))→ ℝ:=fun x=>
   if x.2.IsPrimitive then ((x.1.val+1:ℕ):ℝ)/((x.1.val+1).totient:ℝ) else 0
 have hw (x:Σ q:Fin Q,ComplexChar (q.val+1)):0≤w x:=by
   dsimp [w]
   split <;> positivity
 have a8   (a:(q:Fin Q)→ ComplexChar (q.val+1)→ ℝ) :
     (∑ x:Σ q:Fin Q,ComplexChar (q.val+1),w x*a x.1 x.2)=
       primitiveMean Q a:=by
   rw [W5]
   unfold primitiveMean
   apply sum_eq rfl
   intro q _
   rw [Finset.mul_sum,sum_filter]
   apply sum_eq rfl
   intro χ _
   dsimp [w]
   split <;> simp_all
 have h:=weighted_sum_mul_sq_le Finset.univ w (λ x↦ f x.1 x.2) (λ x↦ g x.1 x.2)
   (λ x _↦ hw x)
 rw [<-a8 (λ q χ↦ f q χ*g q χ),<-a8 (λ q χ↦ f q χ^2),
   ← a8 (λ q χ↦ g q χ^2)]
 exact h
theorem bilinear_multiplicative_large_sieve (Q M N:ℕ) (a:Fin M→ ℂ) (b:Fin N→ ℂ) :
   (primitiveMean Q (λ _ χ↦ ‖seqCharSum a χ*seqCharSum b χ‖))^2≤
     (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
     (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):=by
 have h:=primitiveMean_cauchy (Q:=Q)
   (λ _ χ↦ ‖seqCharSum a χ‖) (λ _ χ↦ ‖seqCharSum b χ‖)
 simp only [norm_mul]
 exact h.trans (mul_le_mul (multiplicative_large_sieve Q M a) (multiplicative_large_sieve Q N b)
   (primitiveMean_nonneg _ (λ _ _↦ Qk _))
   ((primitiveMean_nonneg _ (λ _ _↦ Qk _)).trans (multiplicative_large_sieve Q M a)))
theorem exponential_kernel_offdiagonal_bound {ι:Type*} [DecidableEq ι] (s:Finset ι) (θ:ι→ ℝ)
   {D:ℕ} (hD:0<D)
   (b1:∀ i∈s,∀ j∈s,i≠j→ ∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈s) :
   (∑ j∈s.erase i,‖∑ n∈Finset.range N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
     (D:ℝ)*(harmonic D:ℝ):=by
 have h:=exponential_kernel_row_bound s θ hD b1 N hi
 rw [<-ZX _ _ hi] at h
 have hd:‖∑ n∈Finset.range N,bvExp ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):=by simp
 rw [hd] at h
 linarith
theorem residue_frequency_separation {q:ℕ} [NeZero q] {a b:ZMod q}
   (b5:a≠b) (m:ℤ) :
   1/(q:ℝ)≤|(a.val:ℝ)/q-(b.val:ℝ)/q-m|:=by
 have hz:(a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)≠0:=by
   intro he
   have h:=congrArg (λ t:ℤ↦ (t:ZMod q)) he
   simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul,ZMod.natCast_self,mul_zero,
     sub_zero,Int.cast_zero,ZMod.natCast_zmod_val] at h
   exact b5 (sub_eq_zero.mp h)
 have z2:(1:ℝ)≤|(((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℝ)|:=by
   exact_mod_cast Int.one_le_abs hz
 have hq:(0:ℝ)<q:=by exact_mod_cast NeZero.pos q
 have he:(a.val:ℝ)/q-(b.val:ℝ)/q-m=
     ((((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℤ):ℝ)/(q:ℝ):=by
   push_cast
   field_simp
 rw [he,abs_div,Qu hq]
 simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using
   Qh z2 hq.le
theorem fourierSum_one {q N:ℕ} [NeZero q] (u:ZMod q) :
   fourierSum (q:=q) (λ _:Fin N↦ 1) u=
     ∑ n∈Finset.range N,bvExp ((n:ℝ)*((u.val:ℝ)/q)):=by
 unfold fourierSum
 rw [<-sum_univ_eq_sum_range]
 apply sum_eq rfl
 intro n _
 rw [one_mul]
 have he:(((n:ℕ)*u.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*u:=by simp
 rw [<-he]
 have hh:=ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val:ℕ):ℤ)
 simp only [Int.cast_natCast] at hh
 rw [hh]
 unfold bvExp
 push_cast
 congr 1
 ring
theorem primitive_polya_vinogradov {q:ℕ} (hq:1<q) {χ:ComplexChar q}
   (hχ:χ.IsPrimitive) (N:ℕ) :
   ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤ sqrt q*(harmonic q:ℝ):=by
 classical
 let:NeZero q:=⟨by omega⟩
 let:Fact (1<q):=⟨hq⟩
 let θ:ZMod q→ ℝ:=fun x=>(x.val:ℝ)/q
 let f:ZMod q→ ℝ:=fun u=>‖∑ n∈Finset.range N,bvExp ((n:ℝ)*θ u)‖
 have hr:(∑ u∈(Finset.univ:Finset (ZMod q)).erase 0,f u)≤(q:ℝ)*(harmonic q:ℝ):=by
   have h:=exponential_kernel_offdiagonal_bound Finset.univ θ (by omega:0<q)
     (λ _ _ _ _ c1 m↦ residue_frequency_separation c1 m) N (Finset.mem_univ (0:ZMod q))
   simpa only [θ,ZMod.val_zero,Nat.cast_zero,zero_div,sub_zero,f] using h
 have hu:Finset.univ.image (λ u:(ZMod q)ˣ↦ (u:ZMod q))⊆(Finset.univ:Finset (ZMod q)).erase 0:=by
   intro x hx
   obtain ⟨u,_,rfl⟩:=Qo.mp hx
   exact Q5.mpr ⟨Units.ne_zero u,Finset.mem_univ _⟩
 have hg:=primitive_character_gauss_expansion (λ _:Fin N↦ 1) hχ
 have a4:‖gaussSum    (χ⁻¹) stdAddChar‖*
     ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤(q:ℝ)*(harmonic q:ℝ):=by
   calc
     _=‖∑ u:(ZMod q)ˣ,fourierSum (q:=q) (λ _:Fin N↦ 1) (u:ZMod q)*(χ⁻¹) u‖:=by
       simpa only [norm_mul,seqCharSum,one_mul] using congrArg norm hg
     _≤∑ u:(ZMod q)ˣ,‖fourierSum (q:=q) (λ _:Fin N↦ 1) (u:ZMod q)*(χ⁻¹) u‖:=QF _ _
     _≤∑ u:(ZMod q)ˣ,f (u:ZMod q):=by
       apply Qd
       intro u _
       rw [norm_mul,fourierSum_one]
       exact QA (norm_nonneg _) ((χ⁻¹).norm_le_one _)
     _=∑ x∈Finset.univ.image (λ u:(ZMod q)ˣ↦ (u:ZMod q)),f x:=by
       rw [Zw ZZ.injOn]
     _≤∑ x∈(Finset.univ:Finset (ZMod q)).erase 0,f x:=
       sum_le_of_subset hu (λ _ _ _↦ norm_nonneg _)
     _≤_:=hr
 have dp:‖gaussSum (χ⁻¹) stdAddChar‖=sqrt q:=by
   have hs:=primitive_gauss_norm_sq (primitive_inverse hχ)
   rw [<-hs,Real.sqrt_sq (norm_nonneg _)]
 rw [dp] at a4
 have k7:(sqrt (q:ℝ))^2=(q:ℝ):=sq_sqrt (Qf _)
 have d9:0<sqrt (q:ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast (show 0<q by omega))
 have he:(q:ℝ)*(harmonic q:ℝ)=sqrt q*(sqrt q*(harmonic q:ℝ)):=by
   calc
     _=(sqrt (q:ℝ))^2*(harmonic q:ℝ):=by rw [k7]
     _=_:=by ring
 rw [he] at a4
 exact (mul_le_mul_iff_right₀ d9).mp a4
end
-- VaughanIdentity
section
open scoped ComplexConjugate
theorem monotone_weighted_prefix_bound (g:ℕ→ ℂ) (w:ℕ→ ℝ) (hw:Monotone w)
   (o8:0≤w 0) {B:ℝ} (hB:0≤B) (N:ℕ)
   (hg:∀ n≤N,‖∑ i∈Finset.range n,g i‖≤B) :
   ‖∑ i∈Finset.range N,(w i:ℂ)*g i‖≤2*w (N-1)*B:=by
 have ai (n:ℕ):0≤w n:=o8.trans (hw (zero_le n))
 have hd (n:ℕ):0≤w (n+1)-w n:=QN.mpr (hw (by omega))
 have he:=Finset.sum_range_by_parts w g N
 simp only [real_smul] at he
 rw [he]
 calc
   _≤‖(w (N-1):ℂ)*(∑ i∈Finset.range N,g i)‖+
       ‖∑ i∈Finset.range (N-1),((w (i+1)-w i:ℝ):ℂ)*(∑ j∈Finset.range (i+1),g j)‖:=QL _ _
   _≤ w (N-1)*B+(∑ i∈Finset.range (N-1),(w (i+1)-w i)*B):=by
     apply add_le_add
     · rw [norm_mul,norm_real,norm_eq_abs,Qi (ai _)]
       exact Qa (hg N le_rfl) (ai _)
     · refine (QF _ _).trans (Qd ?_)
       intro i hi
       rw [norm_mul,norm_real,norm_eq_abs,Qi (hd _)]
       exact Qa (hg (i+1) (by have h:=Ql.mp hi; omega)) (hd _)
   _=w (N-1)*B+(w (N-1)-w 0)*B:=by
     rw [<-Finset.sum_mul,Finset.sum_range_sub]
   _≤_:=by nlinarith
theorem log_nat_monotone:Monotone (λ n:ℕ↦ rlog n):=by
 intro n m pm
 by_cases hn:n=0
 · subst n
   simp only [Nat.cast_zero,Real.log_zero]
   by_cases hm:m=0
   · simp [hm]
   · exact QM (by exact_mod_cast Zl.mpr hm)
 · exact Q1 (by exact_mod_cast Qw hn) (by exact_mod_cast pm)
theorem primitive_log_character_bound {q:ℕ} (hq:1<q) {χ:ComplexChar q}
   (hχ:χ.IsPrimitive) (N:ℕ) :
   ‖∑ n∈Finset.range N,(rlog n:ℂ)*χ (n:ZMod q)‖≤
     2*rlog N*(sqrt q*(harmonic q:ℝ)):=by
 have hH:0≤(harmonic q:ℝ):=by exact_mod_cast (ZL (by omega:q≠0)).le
 have hB:0≤ sqrt q*(harmonic q:ℝ):=Qe (Q4 _) hH
 have h:=monotone_weighted_prefix_bound (λ n↦ χ (n:ZMod q)) (λ n:ℕ↦ rlog n)
   log_nat_monotone (by simp) hB N (λ n _↦ by
     rw [<-sum_univ_eq_sum_range (λ i:ℕ↦ χ (i:ZMod q)) n]
     exact primitive_polya_vinogradov hq hχ n)
 exact h.trans (Qb
   (Qa (log_nat_monotone (X1 N 1)) (by norm_num)) hB)
theorem primitive_typeI_log_bound {q:ℕ} (hq:1<q) {χ:ComplexChar q}
   (hχ:χ.IsPrimitive) (X D:ℕ) (a:ℕ→ ℂ) :
   ‖∑ d∈finIcc 1 D,a d*χ (d:ZMod q)*
     (∑ n∈Finset.range (X/d+1),(rlog n:ℂ)*χ (n:ZMod q))‖≤
     (∑ d∈finIcc 1 D,‖a d‖)*
       (2*rlog (X+1:ℕ)*(sqrt q*(harmonic q:ℝ))):=by
 calc
   _≤∑ d∈finIcc 1 D,‖a d*χ (d:ZMod q)*
     (∑ n∈Finset.range (X/d+1),(rlog n:ℂ)*χ (n:ZMod q))‖:=QF _ _
   _≤∑ d∈finIcc 1 D,‖a d‖*(2*rlog (X+1:ℕ)*(sqrt q*(harmonic q:ℝ))):=by
     apply Qd
     intro d _
     rw [norm_mul,norm_mul]
     apply mul_le_mul
     · exact QA (norm_nonneg _) (χ.norm_le_one _)
     · exact (primitive_log_character_bound hq hχ _).trans
         (Qb
           (Qa (log_nat_monotone (Za (Zd X d) 1)) (by norm_num))
           (Qe (Q4 _) (by exact_mod_cast (ZL (by omega:q≠0)).le)))
     · exact norm_nonneg _
     · exact norm_nonneg _
   _=_:=by rw [Finset.sum_mul]
theorem primitive_typeI_bound {q:ℕ} (hq:1<q) {χ:ComplexChar q}
   (hχ:χ.IsPrimitive) (X D:ℕ) (a:ℕ→ ℂ) :
   ‖∑ d∈finIcc 1 D,a d*χ (d:ZMod q)*
     (∑ n∈Finset.range (X/d+1),χ (n:ZMod q))‖≤
     (∑ d∈finIcc 1 D,‖a d‖)*(sqrt q*(harmonic q:ℝ)):=by
 calc
   _≤∑ d∈finIcc 1 D,‖a d*χ (d:ZMod q)*
     (∑ n∈Finset.range (X/d+1),χ (n:ZMod q))‖:=QF _ _
   _≤∑ d∈finIcc 1 D,‖a d‖*(sqrt q*(harmonic q:ℝ)):=by
     apply Qd
     intro d _
     rw [norm_mul,norm_mul]
     apply mul_le_mul
     · exact QA (norm_nonneg _) (χ.norm_le_one _)
     · rw [<-sum_univ_eq_sum_range (λ i:ℕ↦ χ (i:ZMod q)) (X/d+1)]
       exact primitive_polya_vinogradov hq hχ (X/d+1)
     · exact norm_nonneg _
     · exact norm_nonneg _
   _=_:=by rw [Finset.sum_mul]
noncomputable def seqSize {N:ℕ} (a:Fin N→ ℂ):ℝ:=
 sqrt (∑ n:Fin N,‖a n‖^2)
theorem seqSize_nonneg {N:ℕ} (a:Fin N→ ℂ):0≤ seqSize a:=Q4 _
theorem seqSize_sq {N:ℕ} (a:Fin N→ ℂ) :
   seqSize a^2=∑ n:Fin N,‖a n‖^2:=sq_sqrt (QB (λ _ _↦ Qk _))
noncomputable def seqMask {N:ℕ} (p:Fin N→ Prop) (a:Fin N→ ℂ):Fin N→ ℂ:=
 λ n↦ if p n then a n else 0
theorem seqMask_size_le {N:ℕ} (p:Fin N→ Prop) (a:Fin N→ ℂ) :
   seqSize (seqMask p a)≤ seqSize a:=by
 apply sqrt_le_sqrt
 apply Qd
 intro n _
 dsimp [seqMask]
 split <;> simp
theorem seqMask_size_partition {N:ℕ} (p:Fin N→ Prop) (a:Fin N→ ℂ) :
   seqSize (seqMask p a)^2+seqSize (seqMask (λ n↦ ¬p n) a)^2=
     seqSize a^2:=by
 rw [seqSize_sq,seqSize_sq,seqSize_sq,<-sum_add_distrib]
 apply sum_eq rfl
 intro n _
 by_cases h:p n <;> simp [seqMask,h]
theorem seqMask_cauchy {M N:ℕ} (p:Fin M→ Prop) (r:Fin N→ Prop)
   (a:Fin M→ ℂ) (b:Fin N→ ℂ) :
   seqSize (seqMask p a)*seqSize (seqMask r b)+
     seqSize (seqMask (λ m↦ ¬p m) a)*seqSize (seqMask (λ n↦ ¬r n) b) ≤
     seqSize a*seqSize b:=by
 have h:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ:Finset Bool)
   (λ z↦ if z then seqSize (seqMask p a) else seqSize (seqMask (λ m↦ ¬p m) a))
   (λ z↦ if z then seqSize (seqMask r b) else seqSize (seqMask (λ n↦ ¬r n) b))
 simp at h
 rw [seqMask_size_partition,seqMask_size_partition,<-mul_pow] at h
 exact (sq_le_sq₀ (Zy (Qe (seqSize_nonneg _) (seqSize_nonneg _))
   (Qe (seqSize_nonneg _) (seqSize_nonneg _))) (Qe (seqSize_nonneg a) (seqSize_nonneg b))).mp h
noncomputable def bilinearConst (Q M N:ℕ):ℝ:=
 sqrt ((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*
   sqrt ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))
theorem bilinearConst_nonneg (Q M N:ℕ):0≤ bilinearConst Q M N:=by
 unfold bilinearConst
 positivity
theorem bilinear_primitive_mean_le (Q M N:ℕ) (a:Fin M→ ℂ) (b:Fin N→ ℂ) :
   primitiveMean Q (λ _ χ↦ ‖seqCharSum a χ*seqCharSum b χ‖) ≤
     bilinearConst Q M N*seqSize a*seqSize b:=by
 have h:=bilinear_multiplicative_large_sieve Q M N a b
 have hH:0≤(harmonic (Q^2):ℝ):=by
   by_cases hh:Q=0
   · simp [hh]
   · exact_mod_cast (ZL (pow_ne_zero 2 hh)).le
 have hM:0≤(M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):=by positivity
 have hN:0≤(N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):=by positivity
 have he:(bilinearConst Q M N*seqSize a*seqSize b)^2=
     (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
     (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):=by
   rw [mul_pow,mul_pow,seqSize_sq,seqSize_sq]
   unfold bilinearConst
   rw [mul_pow,sq_sqrt hM,sq_sqrt hN]
   ring
 rw [<-he] at h
 exact (sq_le_sq₀ (primitiveMean_nonneg _ (λ _ _↦ norm_nonneg _))
   (Qe         (Qe         (bilinearConst_nonneg _ _ _) (seqSize_nonneg _))
     (seqSize_nonneg _))).mp h
theorem primitiveMean_mono {Q:ℕ}
   {f g:(q:Fin Q)→ ComplexChar (q.val+1)→ ℝ}
   (h:∀ q χ,f q χ≤ g q χ):primitiveMean Q f≤ primitiveMean Q g:=by
 apply Qd
 intro q _
 exact Qa (Qd (λ χ _↦ h q χ)) (by positivity)
theorem primitiveMean_add {Q:ℕ}
   (f g:(q:Fin Q)→ ComplexChar (q.val+1)→ ℝ) :
   primitiveMean Q (λ q χ↦ f q χ+g q χ)=
     primitiveMean Q f+primitiveMean Q g:=by
 simp only [primitiveMean,sum_add_distrib,mul_add]
noncomputable def triangleSum {q M N:ℕ} (a:Fin M→ ℂ) (b:Fin N→ ℂ)
   (t:Fin M→ ℕ) (χ:ComplexChar q):ℂ:=
 ∑ m:Fin M,∑ n:Fin N,if n.val<t m then a m*b n*χ (m.val:ZMod q)*χ (n.val:ZMod q) else 0
theorem triangleSum_split {q M N:ℕ} (a:Fin M→ ℂ) (b:Fin N→ ℂ)
   (t:Fin M→ ℕ) (χ:ComplexChar q) (H:ℕ) :
   triangleSum a b t χ=
     triangleSum (seqMask (λ m↦ t m≤ H) a) (seqMask (λ n↦ n.val<H) b) t χ+
     seqCharSum (seqMask (λ m↦ ¬t m≤ H) a) χ*
       seqCharSum (seqMask (λ n↦ n.val<H) b) χ+
     triangleSum (seqMask (λ m↦ ¬t m≤ H) a) (seqMask (λ n↦ ¬n.val<H) b) t χ:=by
 unfold triangleSum seqCharSum
 rw [Finset.sum_mul]
 simp only [Finset.mul_sum,<-sum_add_distrib]
 apply sum_eq rfl
 intro m _
 apply sum_eq rfl
 intro n _
 by_cases hm:t m≤ H <;> by_cases hn:n.val<H <;> by_cases ht:n.val<t m <;>
   simp [seqMask,hm,hn,ht] <;> (try omega) ; ring
theorem triangleSum_single {q M N L:ℕ} (a:Fin M→ ℂ) (b:Fin N→ ℂ)
   (t:Fin M→ ℕ) (χ:ComplexChar q) (hb:∀ n,b n≠0→ n.val=L) :
   triangleSum a b t χ=
     seqCharSum (seqMask (λ m↦ L<t m) a) χ*seqCharSum b χ:=by
 unfold triangleSum seqCharSum
 rw [Finset.sum_mul]
 simp only [Finset.mul_sum]
 apply sum_eq rfl
 intro m _
 apply sum_eq rfl
 intro n _
 by_cases hn:b n=0
 · simp [hn,seqMask]
 · have he:=hb n hn
   by_cases ht:L<t m <;> simp [seqMask,he,ht] ; ring
theorem triangular_primitive_mean_dyadic (Q M N k L:ℕ) (a:Fin M→ ℂ) (b:Fin N→ ℂ)
   (t:Fin M→ ℕ) (hb:∀ n,b n≠0→ L≤ n.val ∧ n.val<L+2^k) :
   primitiveMean Q (λ _ χ↦ ‖triangleSum a b t χ‖) ≤
     ((k:ℝ)+1)*bilinearConst Q M N*seqSize a*seqSize b:=by
 induction k generalizing L a b with
 | zero=>
   have he (q:Fin Q) (χ:ComplexChar (q.val+1)):=
     triangleSum_single a b t χ (λ n hn↦ by have h:=hb n hn; simpa using (by omega:n.val=L))
   simp only [he,Nat.cast_zero,zero_add,one_mul]
   exact (bilinear_primitive_mean_le Q M N _ _).trans
     (Qb
       (Qa (seqMask_size_le _ _) (bilinearConst_nonneg _ _ _))
       (seqSize_nonneg _))
 | succ k ih=>
   let H:=L+2^k
   let p:Fin M→ Prop:=fun m=>t m≤ H
   let r:Fin N→ Prop:=fun n=>n.val<H
   let a₀:=seqMask p a
   let a₁:=seqMask (λ m↦ ¬p m) a
   let b₀:=seqMask r b
   let b₁:=seqMask (λ n↦ ¬r n) b
   have j8:∀ n,b₀ n≠0→ L≤ n.val ∧ n.val<L+2^k:=by
     intro n hn
     have d2:b n≠0 ∧ n.val<H:=by
       dsimp [b₀,seqMask,r] at hn
       split at hn <;> simp_all
     exact ⟨(hb n d2.1).1,d2.2⟩
   have g6:∀ n,b₁ n≠0→ H≤ n.val ∧ n.val<H+2^k:=by
     intro n hn
     have d2:b n≠0 ∧ ¬n.val<H:=by
       dsimp [b₁,seqMask,r] at hn
       split at hn <;> simp_all
     have h:=hb n d2.1
     simp only [pow_succ] at h
     dsimp [H]
     omega
   have f5:=primitiveMean_mono     (Q:=Q)
     (f:=fun _ χ=>‖triangleSum a b t χ‖)
     (g:=fun _ χ=>‖triangleSum a₀ b₀ t χ‖+
       ‖seqCharSum a₁ χ*seqCharSum b₀ χ‖+
       ‖triangleSum a₁ b₁ t χ‖) (λ _ χ↦ by
         rw [triangleSum_split a b t χ H]
         exact (Qs _ _).trans (add_le_add_left (Qs _ _) _))
   rw [primitiveMean_add,primitiveMean_add] at f5
   have h0:=ih L a₀ b₀ j8
   have h1:=ih H a₁ b₁ g6
   have hR:=bilinear_primitive_mean_le Q M N a₁ b₀
   have g1:=seqMask_cauchy p r a b
   have q8:seqSize a₁*seqSize b₀≤ seqSize a*seqSize b:=
     mul_le_mul (seqMask_size_le _ _) (seqMask_size_le _ _)
       (seqSize_nonneg _) (seqSize_nonneg _)
   have hC:=bilinearConst_nonneg Q M N
   have hk:0≤(k:ℝ)+1:=by positivity
   have hp:=Qa g1 (Qe hk hC)
   have hc:=Qa q8 hC
   change seqSize a₀*seqSize b₀+seqSize a₁*seqSize b₁≤_ at g1
   change ((k:ℝ)+1)*bilinearConst Q M N*
     (seqSize a₀*seqSize b₀+seqSize a₁*seqSize b₁)≤_ at hp
   push_cast
   nlinarith only [f5,h0,h1,hR,hp,hc]
theorem triangular_primitive_mean_le (Q M N k:ℕ) (hk:N≤2^k)
   (a:Fin M→ ℂ) (b:Fin N→ ℂ) (t:Fin M→ ℕ) :
   primitiveMean Q (λ _ χ↦ ‖triangleSum a b t χ‖) ≤
     ((k:ℝ)+1)*bilinearConst Q M N*seqSize a*seqSize b:=by
 apply triangular_primitive_mean_dyadic Q M N k 0 a b t
 intro n _
 exact ⟨zero_le _,by simpa only [zero_add] using n.isLt.trans_le hk⟩
theorem sum_divisorsAntidiagonal_hyperbola (X:ℕ) (F:ℕ→ ℕ→ ℂ) :
   (∑ n∈finIcc 1 X,∑ p∈n.divisorsAntidiagonal,F p.1 p.2)=
     ∑ d∈finIcc 1 X,∑ m∈finIcc 1 (X/d),F d m:=by
 rw [W6,W6]
 apply sum_bij (λ x _↦ (⟨x.2.1,x.2.2⟩:(d:ℕ)×ℕ))
 · rintro ⟨n,d,m⟩ hx
   obtain ⟨hn,x6⟩:=Q0.mp hx
   obtain ⟨n4,jf⟩:=Finset.mem_Icc.mp hn
   obtain ⟨x6,c7⟩:=Nat.mem_divisorsAntidiagonal.mp x6
   dsimp only at n4 jf x6 c7
   have hd:0 < d:=by
     by_contra hh
     have he:d=0:=by omega
     simp only [he,zero_mul] at x6
     omega
   have hm:0 < m:=by
     by_contra hh
     have he:m=0:=by omega
     simp only [he,mul_zero] at x6
     omega
   exact Q0.mpr ⟨Finset.mem_Icc.mpr ⟨hd,by nlinarith⟩,
     Finset.mem_Icc.mpr ⟨hm,(Zp hd).mpr (by nlinarith)⟩⟩
 · rintro ⟨n,d,m⟩ hx ⟨n',d',m'⟩ hy he
   have hv:(d,m)=(d',m'):=by simpa using congrArg (λ x:(d:ℕ)×ℕ↦ (x.1,x.2)) he
   have hd:d=d':=congrArg Prod.fst hv
   have hm:m=m':=congrArg Prod.snd hv
   have hn:d*m=n:=(Nat.mem_divisorsAntidiagonal.mp (Q0.mp hx).2).1
   have d2:d'*m'=n':=(Nat.mem_divisorsAntidiagonal.mp (Q0.mp hy).2).1
   subst d'; subst m'
   have j6:n=n':=hn.symm.trans d2
   cases j6; rfl
 · rintro ⟨d,m⟩ hy
   obtain ⟨hd,hm⟩:=Q0.mp hy
   obtain ⟨j7,vi⟩:=Finset.mem_Icc.mp hd
   obtain ⟨av,df⟩:=Finset.mem_Icc.mp hm
   refine ⟨⟨d*m,(d,m)⟩,?_,rfl⟩
   exact Q0.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith,
     by have h:m*d≤ X:=(Zp j7).mp df; nlinarith⟩,
     Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,by positivity⟩⟩
 · intro x _; rfl
noncomputable def charSum {q:ℕ} (X:ℕ) (f:ArithmeticFunction ℝ)
   (χ:ComplexChar q):ℂ:=
 ∑ n∈finIcc 1 X,(f n:ℂ)*χ (n:ZMod q)
theorem charSum_convolution {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:ComplexChar q) :
   charSum X (f*g) χ=
     ∑ d∈finIcc 1 X,(f d:ℂ)*χ (d:ZMod q)*
       (∑ m∈finIcc 1 (X/d),(g m:ℂ)*χ (m:ZMod q)):=by
 unfold charSum
 calc
   _=∑ n∈finIcc 1 X,∑ p∈n.divisorsAntidiagonal,
       (f p.1:ℂ)*χ (p.1:ZMod q)*((g p.2:ℂ)*χ (p.2:ZMod q)):=by
     apply sum_eq rfl
     intro n _
     rw [QI]
     push_cast
     rw [Finset.sum_mul]
     apply sum_eq rfl
     intro p hp
     have he:p.1*p.2=n:=(Nat.mem_divisorsAntidiagonal.mp hp).1
     rw [<-he,Nat.cast_mul,map_mul]
     ring
   _=_:=by
     rw [sum_divisorsAntidiagonal_hyperbola X (λ d m↦ (f d:ℂ)*χ (d:ZMod q)*((g m:ℂ)*χ (m:ZMod q)))]
     simp only [Finset.mul_sum,mul_assoc]
@[simp] theorem arithmeticCharacterSum_add {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:ComplexChar q) :
   charSum X (f+g) χ=charSum X f χ+charSum X g χ:=by
 simp [charSum,ArithmeticFunction.add_apply,add_mul,sum_add_distrib]
@[simp] theorem arithmeticCharacterSum_sub {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:ComplexChar q) :
   charSum X (f-g) χ=charSum X f χ-charSum X g χ:=by
 unfold charSum
 rw [<-ZP]
 apply sum_eq rfl
 intro n _
 change ((f n-g n:ℝ):ℂ)*χ (n:ZMod q)=_
 push_cast
 ring
theorem vaughan_character_identity {q:ℕ} (X U V:ℕ) (χ:ComplexChar q) :
   charSum X Λ χ=
     charSum X (cutoff U Λ) χ+
     charSum X (cutoff V μ*ArithmeticFunction.log) χ-
     charSum X (cutoff V μ*
       cutoff U Λ*ArithmeticFunction.zeta) χ+
     charSum X ((μ-cutoff V μ)*
       typeIICoeff U) χ:=by
 have h:=congrArg (λ f↦ charSum X f χ) (vaughan_identity U V)
 simpa only [arithmeticCharacterSum_add,arithmeticCharacterSum_sub,typeIICoeff,mul_assoc] using h
end
-- VaughanBounds
section
open scoped ComplexConjugate
theorem seqSize_le_of_norm_le {N:ℕ} (a:Fin N→ ℂ) {A:ℝ}
   (hA:0≤ A) (ha:∀ n,‖a n‖≤ A):seqSize a≤ sqrt N*A:=by
 have hh:seqSize a^2≤(N:ℝ)*A^2:=by
   rw [seqSize_sq]
   calc
     _≤∑ _n:Fin N,A^2:=Qd (λ n _↦ pow_le_pow_left₀ (norm_nonneg _) (ha n) 2)
     _=_:=by simp
 have hs:(sqrt (N:ℝ))^2=(N:ℝ):=sq_sqrt (Qf _)
 apply (sq_le_sq₀ (seqSize_nonneg _) (Qe (Q4 _) hA)).mp
 simpa only [mul_pow,hs] using hh
noncomputable def typeISeq (V M:ℕ):Fin M→ ℂ:=
 λ m↦ if V < m.val then (μ m.val:ℂ) else 0
noncomputable def typeIISeq (U N:ℕ):Fin N→ ℂ:=
 λ n↦ (typeIICoeff U n.val:ℂ)
theorem typeISeq_norm_le (V M:ℕ) (m:Fin M) :
   ‖typeISeq V M m‖≤1:=by
 unfold typeISeq
 split_ifs
 · rw [Complex.norm_intCast]
   exact_mod_cast (abs_moebius_le_one (n:=m.val))
 · simp
theorem typeISeq_size_le (V M:ℕ) :
   seqSize (typeISeq V M)≤ sqrt M:=by
 simpa only [mul_one] using seqSize_le_of_norm_le (typeISeq V M)
   Qq (typeISeq_norm_le V M)
theorem typeIISeq_norm_le (U N:ℕ) (n:Fin N) :
   ‖typeIISeq U N n‖≤ rlog N:=by
 rw [typeIISeq,norm_real,norm_eq_abs,
   Qi (typeIICoeff_nonneg _ _)]
 exact (typeIICoeff_le_log _ _).trans (log_nat_monotone n.isLt.le)
theorem typeIISeq_size_le (U N:ℕ) :
   seqSize (typeIISeq U N)≤ sqrt N*rlog N:=by
 apply seqSize_le_of_norm_le _ _ (typeIISeq_norm_le U N)
 simpa using log_nat_monotone (zero_le N)
theorem vaughan_typeII_block_mean (Q X U V M N k:ℕ) (hk:N≤2^k)
   (p:Fin M→ Prop) (r:Fin N→ Prop) :
   primitiveMean Q (λ _ χ↦ ‖triangleSum
     (seqMask p (typeISeq V M))
     (seqMask r (typeIISeq U N)) (λ m↦ X/m.val+1) χ‖) ≤
     ((k:ℝ)+1)*bilinearConst Q M N*sqrt M*(sqrt N*rlog N):=by
 have h:=triangular_primitive_mean_le Q M N k hk
   (seqMask p (typeISeq V M))
   (seqMask r (typeIISeq U N)) (λ m↦ X/m.val+1)
 apply h.trans
 have hC:0≤((k:ℝ)+1)*bilinearConst Q M N:=
   Qe (by positivity) (bilinearConst_nonneg _ _ _)
 apply mul_le_mul
 · exact Qa
     ((seqMask_size_le _ _).trans (typeISeq_size_le _ _)) hC
 · exact (seqMask_size_le _ _).trans (typeIISeq_size_le _ _)
 · exact seqSize_nonneg _
 · exact Qe hC (Q4 _)
theorem sum_Icc_one_eq_range_of_zero {E:Type*} [AddCommMonoid E]
   (F:ℕ→ E) (hF:F 0=0) (N:ℕ) :
   (∑ n∈finIcc 1 N,F n)=∑ n∈Finset.range (N+1),F n:=by
 apply sum_subset
 · intro n hn
   have h:=Finset.mem_Icc.mp hn
   exact Ql.mpr (by omega)
 · intro n hn d2
   have h:=Ql.mp hn
   have hh:¬(1≤ n ∧ n≤ N):=by simpa using d2
   have he:n=0:=by omega
   simpa [he] using hF
theorem sum_range_filter_prefix {E:Type*} [AddCommMonoid E]
   (F:ℕ→ E) {N K:ℕ} (hK:K≤ N) :
   (∑ n∈Finset.range (N+1),if n<K+1 then F n else 0)=
     ∑ n∈Finset.range (K+1),F n:=by
 rw [<-sum_filter]
 congr 1
 ext n
 simp only [filter_mem,Finset.mem_range]
 omega
theorem charSum_convolution_triangular {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:ComplexChar q) :
   charSum X (f*g) χ=
     triangleSum (λ m:Fin (X+1)↦ (f m.val:ℂ))
       (λ n:Fin (X+1)↦ (g n.val:ℂ)) (λ m↦ X/m.val+1) χ:=by
 rw [charSum_convolution]
 rw [sum_Icc_one_eq_range_of_zero (λ d↦ (f d:ℂ)*χ (d:ZMod q)*
   (∑ m∈finIcc 1 (X/d),(g m:ℂ)*χ (m:ZMod q))) (by simp)]
 have he:triangleSum (λ m:Fin (X+1)↦ (f m.val:ℂ))
     (λ n:Fin (X+1)↦ (g n.val:ℂ)) (λ m↦ X/m.val+1) χ=
     ∑ m∈Finset.range (X+1),∑ n∈Finset.range (X+1),
       if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0:=by
   unfold triangleSum
   trans ∑ m:Fin (X+1),∑ n∈Finset.range (X+1),
     if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
   · apply sum_eq rfl
     intro m _
     exact sum_univ_eq_sum_range (λ n:ℕ↦
       if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) _
   · exact sum_univ_eq_sum_range (λ m:ℕ↦ ∑ n∈Finset.range (X+1),
       if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
 rw [he]
 apply sum_eq rfl
 intro m _
 rw [sum_Icc_one_eq_range_of_zero (λ n↦ (g n:ℂ)*χ (n:ZMod q)) (by simp)]
 rw [<-sum_range_filter_prefix (λ n↦ (g n:ℂ)*χ (n:ZMod q)) (Zd X m)]
 rw [Finset.mul_sum]
 apply sum_eq rfl
 intro n _
 split_ifs <;> ring
theorem vaughan_typeII_exact {q:ℕ} (X U V:ℕ) (χ:ComplexChar q) :
   charSum X
     ((μ-cutoff V μ)*
       typeIICoeff U) χ=
     triangleSum (typeISeq V (X+1))
       (typeIISeq U (X+1)) (λ m↦ X/m.val+1) χ:=by
 rw [charSum_convolution_triangular]
 congr 1
 funext m
 change (((μ m.val:ℝ)-
   (if m.val≤ V then (μ m.val:ℝ) else 0):ℝ):ℂ)=_
 by_cases hm:m.val≤ V
 · simp [typeISeq,hm,not_lt_of_ge hm]
 · simp [typeISeq,hm,lt_of_not_ge hm]
noncomputable def arithmeticL1 (X:ℕ) (f:ArithmeticFunction ℝ):ℝ:=
 ∑ n∈finIcc 1 X,|f n|
theorem charSum_le_l1 {q:ℕ} (X:ℕ)
   (f:ArithmeticFunction ℝ) (χ:ComplexChar q) :
   ‖charSum X f χ‖≤ arithmeticL1 X f:=by
 apply (QF _ _).trans
 apply Qd
 intro n _
 rw [norm_mul,norm_real,norm_eq_abs]
 exact QA (Qg _) (χ.norm_le_one _)
theorem arithmeticL1_cutoff_le (X D:ℕ) (f:ArithmeticFunction ℝ) {A:ℝ}
   (hA:0≤ A) (hf:∀ n∈finIcc 1 D,|f n| ≤ A) :
   arithmeticL1 X (cutoff D f)≤(D:ℝ)*A:=by
 have he:arithmeticL1 X (cutoff D f)=
     ∑ n∈(finIcc 1 X).filter (λ n↦ n≤ D),|f n|:=by
   simp only [arithmeticL1,arithmeticCutoff_apply,sum_filter]
   apply sum_eq rfl
   intro n _
   split_ifs <;> simp
 rw [he]
 have hs:(finIcc 1 X).filter (λ n↦ n≤ D) ⊆ finIcc 1 D:=by
   intro n hn
   obtain ⟨hn,po⟩:=Qc.mp hn
   exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,po⟩
 calc
   _≤∑ _n∈(finIcc 1 X).filter (λ n↦ n≤ D),A:=
     Qd (λ n hn↦ hf n (hs hn))
   _=(((finIcc 1 X).filter (λ n↦ n≤ D)).card:ℝ)*A:=by simp
   _≤(D:ℝ)*A:=by
     apply Qb _ hA
     exact_mod_cast (by simpa using Finset.card_le_card hs)
theorem charSum_log_convolution_bound {q:ℕ} (hq:1 < q)
   {χ:ComplexChar q} (hχ:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction ℝ) :
   ‖charSum X (f*ArithmeticFunction.log) χ‖ ≤
     arithmeticL1 X f*(2*rlog (X+1:ℕ)*(sqrt q*(harmonic q:ℝ))):=by
 rw [charSum_convolution]
 have he (d:ℕ):(∑ n∈finIcc 1 (X/d),
     (ArithmeticFunction.log n:ℂ)*χ (n:ZMod q))=
     ∑ n∈Finset.range (X/d+1),(rlog n:ℂ)*χ (n:ZMod q):=by
   exact sum_Icc_one_eq_range_of_zero _ (by simp) _
 simp only [he]
 have h:=primitive_typeI_log_bound hq hχ X X (λ d↦ (f d:ℂ))
 simpa only [arithmeticL1,norm_real,norm_eq_abs] using h
theorem charSum_zeta_convolution_bound {q:ℕ} (hq:1 < q)
   {χ:ComplexChar q} (hχ:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction ℝ) :
   ‖charSum X (f*(ArithmeticFunction.zeta:ArithmeticFunction ℝ)) χ‖ ≤
     arithmeticL1 X f*(sqrt q*(harmonic q:ℝ)):=by
 rw [charSum_convolution]
 have he (d:ℕ):(∑ n∈finIcc 1 (X/d),
     ((ArithmeticFunction.zeta:ArithmeticFunction ℝ) n:ℂ)*χ (n:ZMod q))=
     ∑ n∈Finset.range (X/d+1),χ (n:ZMod q):=by
   trans ∑ n∈finIcc 1 (X/d),χ (n:ZMod q)
   · apply sum_eq rfl
     intro n hn
     have c7:n≠0:=by have h:=(Finset.mem_Icc.mp hn).1; omega
     simp [natCoe_apply,zeta_apply_ne c7]
   · exact sum_Icc_one_eq_range_of_zero _ (by simpa using χ.map_zero' (by omega)) _
 simp only [he]
 have h:=primitive_typeI_bound hq hχ X X (λ d↦ (f d:ℂ))
 simpa only [arithmeticL1,norm_real,norm_eq_abs] using h
theorem cutoff_mul_support (U V n:ℕ) (f g:ArithmeticFunction ℝ)
   (hn:U*V < n):(cutoff U f*cutoff V g) n=0:=by
 rw [QI]
 apply sum_eq_zero
 intro p hp
 have he:p.1*p.2=n:=(Nat.mem_divisorsAntidiagonal.mp hp).1
 by_cases h1:p.1≤ U
 · by_cases h2:p.2≤ V
   · have h:=Nat.mul_le_mul h1 h2
     omega
   · simp [arithmeticCutoff_apply,h2]
 · simp [arithmeticCutoff_apply,h1]
theorem vaughanShortCoefficient_abs_le (U V n:ℕ) :
   |(cutoff V (μ:ArithmeticFunction ℝ)*
     cutoff U Λ) n| ≤ rlog n:=by
 rw [QI]
 calc
   _≤∑ p∈n.divisorsAntidiagonal,
       |cutoff V (μ:ArithmeticFunction ℝ) p.1*
         cutoff U Λ p.2|:=Zh _ _
   _≤∑ p∈n.divisorsAntidiagonal,Λ p.2:=by
     apply Qd
     intro p _
     rw [abs_mul]
     have hm:|cutoff V (μ:ArithmeticFunction ℝ) p.1| ≤ 1:=by
       rw [arithmeticCutoff_apply]
       split_ifs
       · rw [intCoe_apply]
         exact_mod_cast (abs_moebius_le_one (n:=p.1))
       · simp
     have hl:|cutoff U Λ p.2| ≤
         Λ p.2:=by
       rw [arithmeticCutoff_apply]
       split_ifs
       · exact (Qi vonMangoldt_nonneg).le
       · simp
     exact (mul_le_mul hm hl (Qg _) Qq).trans_eq (one_mul _)
   _=_:=by
     rw [Nat.sum_divisorsAntidiagonal' (λ _ d↦ Λ d),
       vonMangoldt_sum]
theorem cutoff_eq_of_support (D:ℕ) (f:ArithmeticFunction ℝ)
   (hf:∀ n,D<n→ f n=0):cutoff D f=f:=by
 ext n
 by_cases hn:n≤ D
 · simp [arithmeticCutoff_apply,hn]
 · simp [arithmeticCutoff_apply,hn,hf n (lt_of_not_ge hn)]
theorem vonMangoldt_cutoff_l1 (X U:ℕ) :
   arithmeticL1 X (cutoff U Λ)≤(U:ℝ)*rlog U:=by
 apply arithmeticL1_cutoff_le
 · simpa using log_nat_monotone (zero_le U)
 · intro n hn
   rw [Qi vonMangoldt_nonneg]
   exact ArithmeticFunction.vonMangoldt_le_log.trans (log_nat_monotone (Finset.mem_Icc.mp hn).2)
theorem moebius_cutoff_l1 (X V:ℕ) :
   arithmeticL1 X (cutoff V (μ:ArithmeticFunction ℝ))≤ V:=by
 have h:=arithmeticL1_cutoff_le X V (μ:ArithmeticFunction ℝ)
   Qq          (λ   n _↦ by
     rw [intCoe_apply]
     exact_mod_cast (abs_moebius_le_one (n:=n)))
 simpa only [mul_one] using h
theorem vaughanShortCoefficient_l1 (X U V:ℕ) :
   arithmeticL1 X (cutoff V (μ:ArithmeticFunction ℝ)*
     cutoff U Λ)≤(V*U:ℕ)*rlog (V*U:ℕ):=by
 let f:=cutoff V (μ:ArithmeticFunction ℝ)*
   cutoff U Λ
 have he:cutoff (V*U) f=f:=
   cutoff_eq_of_support _ _ (λ n hn↦ cutoff_mul_support V U n _ _ hn)
 change arithmeticL1 X f≤_
 rw [<-he]
 apply arithmeticL1_cutoff_le
 · simpa using log_nat_monotone (zero_le (V*U))
 · intro n hn
   exact (vaughanShortCoefficient_abs_le U V n).trans (log_nat_monotone (Finset.mem_Icc.mp hn).2)
theorem primitive_vaughan_bound {q:ℕ} (hq:1 < q)
   {χ:ComplexChar q} (hχ:χ.IsPrimitive) (X U V:ℕ) :
   ‖charSum X Λ χ‖ ≤
     (U:ℝ)*rlog U+
     (V:ℝ)*(2*rlog (X+1:ℕ)*(sqrt q*(harmonic q:ℝ)))+
     ((V*U:ℕ)*rlog (V*U:ℕ))*(sqrt q*(harmonic q:ℝ))+
     ‖triangleSum (typeISeq V (X+1))
       (typeIISeq U (X+1)) (λ m↦ X/m.val+1) χ‖:=by
 have hH:0≤(harmonic q:ℝ):=by exact_mod_cast (ZL (by omega:q≠0)).le
 have hK:0≤ sqrt q*(harmonic q:ℝ):=Qe (Q4 _) hH
 have hL:0≤(2:ℝ)*rlog (X+1:ℕ)*(sqrt q*(harmonic q:ℝ)):=
   Qe (Qe (by norm_num) (QM (by exact_mod_cast (show 1≤ X+1 by omega)))) hK
 have h0:=(charSum_le_l1 X (cutoff U Λ) χ).trans
   (vonMangoldt_cutoff_l1 X U)
 have h1:=(charSum_log_convolution_bound hq hχ X
   (cutoff V (μ:ArithmeticFunction ℝ))).trans
     (Qb (moebius_cutoff_l1 X V) hL)
 have h2:=(charSum_zeta_convolution_bound hq hχ X
   (cutoff V (μ:ArithmeticFunction ℝ)*
     cutoff U Λ)).trans
     (Qb (vaughanShortCoefficient_l1 X U V) hK)
 rw [vaughan_character_identity,vaughan_typeII_exact]
 apply le_trans (Qs _ _)
 apply add_le_add _ le_rfl
 apply le_trans (QL _ _)
 apply add_le_add _ h2
 exact (Qs _ _).trans (add_le_add h0 h1)
noncomputable def hyperbolaBlock {q:ℕ} (X D E:ℕ)
   (a b:ℕ→ ℂ) (χ:ComplexChar q):ℂ:=
 ∑ m∈finIco D E,a m*χ (m:ZMod q)*
   (∑ n∈Finset.range (X/m+1),b n*χ (n:ZMod q))
theorem hyperbolaBlock_eq_triangle {q:ℕ} (X D E:ℕ) (hD:0 < D)
   (a b:ℕ→ ℂ) (χ:ComplexChar q) :
   hyperbolaBlock X D E a b χ=
     triangleSum (seqMask (λ m:Fin E↦ D≤ m.val) (λ m↦ a m.val))
       (λ n:Fin (X/D+1)↦ b n.val) (λ m↦ X/m.val+1) χ:=by
 classical
 have hf:(Finset.range E).filter (λ m↦ D≤ m)=finIco D E:=by
   ext m
   simp only [filter_mem,Finset.mem_range,Finset.mem_Ico]
   omega
 have he:triangleSum
     (seqMask (λ m:Fin E↦ D≤ m.val) (λ m↦ a m.val))
     (λ n:Fin (X/D+1)↦ b n.val) (λ m↦ X/m.val+1) χ=
     ∑ m∈Finset.range E,∑ n∈Finset.range (X/D+1),
       if n < X/m+1 then (if D≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0:=by
   unfold triangleSum seqMask
   trans ∑ m:Fin E,∑ n∈Finset.range (X/D+1),
     if n < X/m.val+1 then (if D≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
   · apply sum_eq rfl
     intro m _
     by_cases hm:D≤ m.val <;>
       simpa only [hm,ite_true,ite_false] using
         (sum_univ_eq_sum_range (λ n:ℕ↦
           if n < X/m.val+1 then (if D≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) (X/D+1))
   · exact sum_univ_eq_sum_range (λ m:ℕ↦ ∑ n∈Finset.range (X/D+1),
       if n < X/m+1 then (if D≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
 rw [he]
 unfold hyperbolaBlock
 rw [<-hf,sum_filter]
 apply sum_eq rfl
 intro m _
 by_cases hm:D≤ m
 · simp only [hm,ite_true]
   rw [<-sum_range_filter_prefix (λ n↦ b n*χ (n:ZMod q)) (Wf hm hD)]
   rw [Finset.mul_sum]
   apply sum_eq rfl
   intro n _
   split_ifs <;> ring
 · simp [hm]
theorem sum_Ico_one_pow_two {A:Type*} [AddCommMonoid A] (F:ℕ→ A) (k:ℕ) :
   (∑ m∈finIco 1 (2^k),F m)=
     ∑ j∈Finset.range k,∑ m∈finIco (2^j) (2^(j+1)),F m:=by
 induction k with
 | zero=>simp
 | succ k ih=>
   rw [Zs,<-ih,Finset.sum_Ico_consecutive]
   · exact one_le_pow₀ (by omega)
   · exact pow_le_pow_right₀ (by omega) (XB k)
theorem vaughan_hyperbolaBlock_mean (Q X U V D E k:ℕ) (hD:0 < D)
   (hk:X/D+1≤2^k) :
   primitiveMean Q (λ _ χ↦ ‖hyperbolaBlock X D E
     (λ m↦ if V < m then (μ m:ℂ) else 0)
     (λ n↦ (typeIICoeff U n:ℂ)) χ‖) ≤
     ((k:ℝ)+1)*bilinearConst Q E (X/D+1)*sqrt E*
       (sqrt ((X/D+1:ℕ):ℝ)*rlog ((X/D+1:ℕ):ℝ)):=by
 have h:=vaughan_typeII_block_mean Q X U V E (X/D+1) k hk
   (λ m↦ D≤ m.val) (λ _↦ True)
 have hr:seqMask (λ _:Fin (X/D+1)↦ True)
     (typeIISeq U (X/D+1))=typeIISeq U (X/D+1):=by
   funext n
   simp [seqMask]
 rw [hr] at h
 have he:(λ (_q:Fin Q) (χ:ComplexChar (_q.val+1))↦ ‖hyperbolaBlock X D E
     (λ m↦ if V < m then (μ m:ℂ) else 0)
     (λ n↦ (typeIICoeff U n:ℂ)) χ‖)=
     (λ   (_q:Fin Q) (χ:ComplexChar (_q.val+1))↦ ‖triangleSum
       (seqMask (λ m:Fin E↦ D≤ m.val) (typeISeq V E))
       (typeIISeq U (X/D+1)) (λ m↦ X/m.val+1) χ‖):=by
   funext q χ
   rw [hyperbolaBlock_eq_triangle X D E hD]
   rfl
 rw [he]
 exact h
theorem hyperbolaBlock_extend {q:ℕ} (X E:ℕ) (hE:X+1≤ E)
   (a b:ℕ→ ℂ) (hb:b 0=0) (χ:ComplexChar q) :
   hyperbolaBlock X 1 (X+1) a b χ=hyperbolaBlock X 1 E a b χ:=by
 unfold hyperbolaBlock
 apply sum_subset
 · intro m hm
   exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hm).1,
     ((Finset.mem_Ico.mp hm).2).trans_le hE⟩
 · intro m hm dh
   have hx:X < m:=by
     have h:=Finset.mem_Ico.mp hm
     have hh:¬(1≤ m ∧ m < X+1):=by simpa only [Finset.mem_Ico] using dh
     omega
   simp [Nat.div_eq_of_lt hx,hb]
theorem charSum_convolution_dyadic {q:ℕ} (X k:ℕ)
   (hk:X+1≤2^k) (f g:ArithmeticFunction ℝ) (χ:ComplexChar q) :
   charSum X (f*g) χ=
     ∑ j∈Finset.range k,hyperbolaBlock X (2^j) (2^(j+1))
       (λ m↦ (f m:ℂ)) (λ n↦ (g n:ℂ)) χ:=by
 rw [charSum_convolution]
 have he:(∑ m∈finIcc 1 X,(f m:ℂ)*χ (m:ZMod q)*
     ∑ n∈finIcc 1 (X/m),(g n:ℂ)*χ (n:ZMod q))=
     hyperbolaBlock X 1 (X+1) (λ m↦ (f m:ℂ)) (λ n↦ (g n:ℂ)) χ:=by
   unfold hyperbolaBlock
   rw [show finIco 1 (X+1)=finIcc 1 X by ext m; simp]
   apply sum_eq rfl
   intro m _
   rw [sum_Icc_one_eq_range_of_zero (λ n↦ (g n:ℂ)*χ (n:ZMod q)) (by simp)]
 rw [he,hyperbolaBlock_extend X (2^k) hk _ _ (by simp)]
 exact sum_Ico_one_pow_two _ k
theorem vaughan_typeII_dyadic {q:ℕ} (X U V k:ℕ) (hk:X+1≤2^k)
   (χ:ComplexChar q) :
   charSum X
     ((μ-cutoff V μ)*
       typeIICoeff U) χ=
     ∑ j∈Finset.range k,hyperbolaBlock X (2^j) (2^(j+1))
       (λ m↦ if V < m then (μ m:ℂ) else 0)
       (λ n↦ (typeIICoeff U n:ℂ)) χ:=by
 rw [charSum_convolution_dyadic X k hk]
 have hf:(λ m↦ (((μ-
       cutoff V μ):ArithmeticFunction ℝ) m:ℂ))=
     (λ m↦ if V < m then (μ m:ℂ) else 0):=by
   funext m
   change (((μ m:ℝ)-
     (if m≤ V then (μ m:ℝ) else 0):ℝ):ℂ)=_
   by_cases hm:m≤ V
   · simp [hm,not_lt_of_ge hm]
   · simp [hm,lt_of_not_ge hm]
 rw [hf]
end
-- DyadicMeans
section
open scoped ComplexConjugate
theorem primitiveMean_sum {ι:Type*} (Q:ℕ) (s:Finset ι)
   (f:ι→ (q:Fin Q)→ ComplexChar (q.val+1)→ ℝ) :
   primitiveMean Q (λ q χ↦ ∑ i∈s,f i q χ)=
     ∑ i∈s,primitiveMean Q (f i):=by
 induction s using Finset.cons_induction with
 | empty=>simp [primitiveMean]
 | cons a s ha ih=>
   simp only [Finset.sum_cons,primitiveMean_add,ih]
theorem vaughan_hyperbolaBlock_zero_left {q:ℕ} (X U V D E:ℕ)
   (hE:E≤ V+1) (χ:ComplexChar q) :
   hyperbolaBlock X D E
     (λ m↦ if V < m then (μ m:ℂ) else 0)
     (λ n↦ (typeIICoeff U n:ℂ)) χ=0:=by
 apply sum_eq_zero
 intro m hm
 have h:=Finset.mem_Ico.mp hm
 have hn:¬V < m:=by omega
 simp [hn]
theorem vaughan_hyperbolaBlock_zero_right {q:ℕ} (X U V D E:ℕ)
   (hD:0 < D) (hU:X/D≤ U) (χ:ComplexChar q) :
   hyperbolaBlock X D E
     (λ m↦ if V < m then (μ m:ℂ) else 0)
     (λ n↦ (typeIICoeff U n:ℂ)) χ=0:=by
 apply sum_eq_zero
 intro m hm
 have pt:D≤ m:=(Finset.mem_Ico.mp hm).1
 have uo:X/m≤ U:=(Wf pt hD).trans hU
 have hz:(∑ n∈Finset.range (X/m+1),(typeIICoeff U n:ℂ)*χ (n:ZMod q))=0:=by
   apply sum_eq_zero
   intro n hn
   have kl:n≤ U:=by have h:=Ql.mp hn; omega
   simp [typeIICoeff_zero_of_le kl]
 rw [hz,mul_zero]
theorem vaughan_typeII_active_dyadic {q:ℕ} (X U V k:ℕ) (hk:X+1≤2^k)
   (χ:ComplexChar q) :
   charSum X
     ((μ-cutoff V μ)*
       typeIICoeff U) χ=
     ∑ j∈(Finset.range k).filter (λ j↦ V+1 < 2^(j+1) ∧ U < X/2^j),
       hyperbolaBlock X (2^j) (2^(j+1))
         (λ m↦ if V < m then (μ m:ℂ) else 0)
         (λ n↦ (typeIICoeff U n:ℂ)) χ:=by
 rw [vaughan_typeII_dyadic X U V k hk]
 symm
 apply sum_subset (QU _ _)
 intro j hj s4
 have h9:¬(V+1 < 2^(j+1) ∧ U < X/2^j):=by
   simpa only [filter_mem,hj,true_and] using s4
 by_cases hl:V+1 < 2^(j+1)
 · exact vaughan_hyperbolaBlock_zero_right X U V (2^j) (2^(j+1))
     (pow_pos (by omega) _) (by omega) χ
 · exact vaughan_hyperbolaBlock_zero_left X U V (2^j) (2^(j+1)) (by omega) χ
theorem vaughan_typeII_active_mean (Q X U V k:ℕ) (hk:X+1≤2^k) :
   primitiveMean Q (λ _ χ↦ ‖charSum X
     ((μ-cutoff V μ)*
       typeIICoeff U) χ‖) ≤
     ∑ j∈(Finset.range k).filter (λ j↦ V+1 < 2^(j+1) ∧ U < X/2^j),
       ((k:ℝ)+1)*bilinearConst Q (2^(j+1)) (X/2^j+1)*
         sqrt ((2^(j+1):ℕ):ℝ)*
           (sqrt ((X/2^j+1:ℕ):ℝ)*rlog ((X/2^j+1:ℕ):ℝ)):=by
 have h:=primitiveMean_mono (Q:=Q)
   (f:=fun _ χ=>‖charSum X
     ((μ-cutoff V μ)*
       typeIICoeff U) χ‖)
   (g:=fun _ χ=>∑ j∈(Finset.range k).filter (λ j↦ V+1 < 2^(j+1) ∧ U < X/2^j),
     ‖hyperbolaBlock X (2^j) (2^(j+1))
       (λ m↦ if V < m then (μ m:ℂ) else 0)
       (λ   n↦ (typeIICoeff U n:ℂ)) χ‖) (λ   _ χ↦ by
         rw [vaughan_typeII_active_dyadic X U V k hk]
         exact QF _ _)
 rw [primitiveMean_sum] at h
 apply h.trans
 apply Qd
 intro j _
 exact vaughan_hyperbolaBlock_mean Q X U V (2^j) (2^(j+1)) k
   (pow_pos (by omega) _) ((Za (Zd _ _) 1).trans hk)
theorem sqrt_add_le_sqrt_add_sqrt {a b:ℝ} (ha:0≤ a) (hb:0≤ b) :
   sqrt (a+b)≤ sqrt a+sqrt b:=by
 apply (sq_le_sq₀ (Q4 _) (Zy (Q4 _) (Q4 _))).mp
 rw [sq_sqrt (Zy ha hb)]
 nlinarith [sq_sqrt ha,sq_sqrt hb,Q4 a,Q4 b]
theorem sqrt_bilinear_expansion {m n z:ℝ} (hm:0≤ m) (hn:0≤ n) (hz:0≤ z) :
   (sqrt (m+z)*sqrt (n+z))*sqrt m*sqrt n ≤
     m*n+sqrt z*(m*sqrt n+n*sqrt m)+z*sqrt m*sqrt n:=by
 have h:=mul_le_mul (sqrt_add_le_sqrt_add_sqrt hm hz) (sqrt_add_le_sqrt_add_sqrt hn hz)
   (Q4 _) (by positivity:0≤ sqrt m+sqrt z)
 calc
   _≤((sqrt m+sqrt z)*(sqrt n+sqrt z))*sqrt m*sqrt n:=
     Qb (Qb h (Q4 _)) (Q4 _)
   _=(sqrt m)^2*(sqrt n)^2+
       sqrt z*((sqrt m)^2*sqrt n+(sqrt n)^2*sqrt m)+
       (sqrt z)^2*sqrt m*sqrt n:=by ring
   _=_:=by rw [sq_sqrt hm,sq_sqrt hn,sq_sqrt hz]
theorem sqrt_product_le_twice {a b x:ℝ} (ha:0≤ a) (hb:0≤ b)
   (hx:0≤ x) (b5:a*b≤4*x) :
   sqrt a*sqrt b≤2*sqrt x:=by
 apply (sq_le_sq₀ (by positivity) (by positivity)).mp
 rw [mul_pow,mul_pow,sq_sqrt ha,sq_sqrt hb,sq_sqrt hx]
 norm_num
 exact b5
theorem sqrt_bilinear_hyperbolic_bound {m n x t z:ℝ}
   (hm:0≤ m) (hn:0≤ n) (hx:0≤ x) (ht:0 < t) (hz:0≤ z)
   (ar:m*n≤4*x) (dc:m*t≤4*x) (cx:n*t≤4*x) :
   (sqrt (m+z)*sqrt (n+z))*sqrt m*sqrt n ≤
     4*x+sqrt z*(8*x/sqrt t)+z*(2*sqrt x):=by
 have dd:=sqrt_product_le_twice hm hn hx ar
 have tm:=sqrt_product_le_twice hm ht.le hx dc
 have tl:=sqrt_product_le_twice hn ht.le hx cx
 have q8:(m*sqrt     n+n*sqrt m)*sqrt t≤8*x:=by
   calc
     _=(sqrt m*sqrt n)*
         (sqrt m*sqrt t+sqrt n*sqrt t):=by
       calc
         _=((sqrt m)^2*sqrt n+(sqrt n)^2*sqrt m)*sqrt t:=by
           rw [sq_sqrt hm,sq_sqrt hn]
         _=_:=by ring
     _≤(2*sqrt x)*(4*sqrt x):=
       mul_le_mul dd (by linarith) (by positivity) (by positivity)
     _=_:=by nlinarith [sq_sqrt hx]
 have hc:m*sqrt n+n*sqrt m≤8*x/sqrt t:=
   (le_div_iff₀ (Real.sqrt_pos.mpr ht)).mpr q8
 apply (sqrt_bilinear_expansion hm hn hz).trans
 simpa only [mul_assoc] using
   (add_le_add (add_le_add ar (Qa hc (Q4 _)))
     (Qa dd hz))
theorem vaughan_active_dimensions (X T j:ℕ)
   (m0:T+1 < 2^(j+1)) (k8:T < X/2^j) :
   (2^(j+1))*(X/2^j+1)≤4*X ∧
   (2^(j+1))*(T+1)≤4*X ∧ (X/2^j+1)*(T+1)≤4*X:=by
 have hD:0 < 2^j:=pow_pos (by omega) _
 have b2:(T+1)*2^j≤ X:=(Zp hD).mp (by omega)
 have hX:2^j≤ X:=by nlinarith
 have c8:=Nat.div_mul_le_self X (2^j)
 have a7:2^(j+1)=2*2^j:=by rw [pow_succ]; omega
 have bc:(2^(j+1))*(X/2^j+1)≤4*X:=by rw [a7]; nlinarith
 refine ⟨bc,?_,?_⟩
 · rw [a7]
   nlinarith
 · exact (Zu (X/2^j+1) m0.le).trans (by simpa only [XG] using bc)
noncomputable def vaughanBound (Q X T:ℕ):ℝ:=
 let z:ℝ:=(Q:ℝ)^2*(harmonic (Q^2):ℝ)
 4*(X:ℝ)+sqrt z*(8*(X:ℝ)/sqrt (T+1:ℕ))+z*(2*sqrt X)
theorem harmonic_real_nonneg (n:ℕ):0≤(harmonic n:ℝ):=by
 by_cases hn:n=0
 · simp [hn]
 · exact_mod_cast (ZL hn).le
theorem vaughanBound_nonneg (Q X T:ℕ):0≤ vaughanBound Q X T:=by
 have hh:=harmonic_real_nonneg (Q^2)
 unfold vaughanBound
 positivity
theorem vaughan_active_bilinear_bound (Q X T j:ℕ)
   (m0:T+1 < 2^(j+1)) (k8:T < X/2^j) :
   bilinearConst Q (2^(j+1)) (X/2^j+1)*
     sqrt ((2^(j+1):ℕ):ℝ)*sqrt ((X/2^j+1:ℕ):ℝ) ≤
       vaughanBound Q X T:=by
 obtain ⟨ar,dc,cx⟩:=vaughan_active_dimensions X T j m0 k8
 apply sqrt_bilinear_hyperbolic_bound (Qf _) (Qf _)
   (Qf _) (by positivity) (Qe (Qk _) (harmonic_real_nonneg _))
 · exact_mod_cast ar
 · exact_mod_cast dc
 · exact_mod_cast cx
theorem vaughan_typeII_equal_cutoff_mean (Q X T k:ℕ) (hk:X+1≤2^k) :
   primitiveMean Q (λ _ χ↦ ‖charSum X
     ((μ-cutoff T μ)*
       typeIICoeff T) χ‖) ≤
     (k:ℝ)*((k:ℝ)+1)*vaughanBound Q X T*rlog (X+1:ℕ):=by
 apply (vaughan_typeII_active_mean Q X T T k hk).trans
 let K:=((k:ℝ)+1)*vaughanBound Q X T*rlog (X+1:ℕ)
 have hK:0≤ K:=Qe
   (Qe         (by positivity) (vaughanBound_nonneg _ _ _))
     (QM (by exact_mod_cast (show 1≤ X+1 by omega)))
 apply le_trans (b:=∑ _j∈(Finset.range k).filter (λ j↦ T+1 < 2^(j+1) ∧ T < X/2^j),K)
 · apply Qd
   intro j hj
   obtain ⟨hl,hr⟩:=(Qc.mp hj).2
   have hb:=vaughan_active_bilinear_bound Q X T j hl hr
   have a5:rlog ((X/2^j+1:ℕ):ℝ)≤ rlog (X+1:ℕ):=
     log_nat_monotone (Za (Zd _ _) 1)
   have gh:0≤ rlog ((X/2^j+1:ℕ):ℝ):=
     QM (by exact_mod_cast (show 1≤ X/2^j+1 by omega))
   calc
     _=((k:ℝ)+1)*(bilinearConst Q (2^(j+1)) (X/2^j+1)*
         sqrt ((2^(j+1):ℕ):ℝ)*sqrt ((X/2^j+1:ℕ):ℝ))*
           rlog ((X/2^j+1:ℕ):ℝ):=by ring
     _≤ K:=mul_le_mul (Qa hb (by positivity)) a5 gh
       (Qe (by positivity) (vaughanBound_nonneg _ _ _))
 · rw [Finset.sum_const,nsmul_eq_mul]
   have hc:(((Finset.range k).filter (λ j↦ T+1 < 2^(j+1) ∧ T < X/2^j)).card:ℝ)≤ k:=by
     exact_mod_cast (XM (Finset.range k) _).trans_eq (Finset.card_range k)
   exact (Qb hc hK).trans_eq (by dsimp [K]; ring)
theorem primitiveMean_mono_primitive {Q:ℕ}
   {f g:(q:Fin Q)→ ComplexChar (q.val+1)→ ℝ}
   (h:∀ q χ,χ.IsPrimitive→ f q χ≤ g q χ) :
   primitiveMean Q f≤ primitiveMean Q g:=by
 apply Qd
 intro q _
 apply Qa _ (by positivity)
 apply Qd
 intro χ hχ
 exact h q χ (Qc.mp hχ).2
theorem primitiveMean_constant_le (Q:ℕ) {A:ℝ} (hA:0≤ A) :
   primitiveMean Q (λ _ _↦ A)≤(Q:ℝ)^2*A:=by
 classical
 calc
   _≤∑ _q:Fin Q,(Q:ℝ)*A:=by
     apply Qd
     intro q _
     let d:=q.val+1
     have hd:0 < d:=by dsimp [d]; omega
     let:NeZero d:=⟨by omega⟩
     have h7:0 < (d.totient:ℝ):=by exact_mod_cast Qr.mpr hd
     have b9:card (ComplexChar d)=d.totient:=by
       simpa only [ZD] using
         card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
     have z2:(((Finset.univ:Finset (ComplexChar d)).filter
         IsPrimitive).card:ℝ)≤ d.totient:=by
       exact_mod_cast (XM (Finset.univ:Finset (ComplexChar d)) _).trans_eq
         (by rw [card_univ,b9])
     change (d:ℝ)/d.totient*(∑ _χ∈(Finset.univ:Finset (ComplexChar d)).filter
       IsPrimitive,A)≤_
     rw [Finset.sum_const,nsmul_eq_mul]
     calc
       _≤(d:ℝ)/d.totient*((d.totient:ℝ)*A):=
         Qa (Qb z2 hA) (by positivity)
       _=(d:ℝ)*A:=by field_simp
       _≤(Q:ℝ)*A:=Qb (by exact_mod_cast (show d≤ Q by dsimp [d]; omega)) hA
   _=_:=by simp; ring
noncomputable def vaughanShortBound (Q X T:ℕ):ℝ:=
 let K:=sqrt Q*(1+rlog Q)
 (T:ℝ)*rlog T+(T:ℝ)*(2*rlog (X+1:ℕ)*K)+
   ((T*T:ℕ)*rlog (T*T:ℕ))*K
theorem log_nat_nonneg (n:ℕ):0≤ rlog (n:ℝ):=by
 simpa using log_nat_monotone (zero_le n)
theorem vaughanShortBound_nonneg (Q X T:ℕ):0≤ vaughanShortBound Q X T:=by
 have hQ:=log_nat_nonneg Q
 have hT:=log_nat_nonneg T
 have hX:=log_nat_nonneg (X+1)
 have vk:=log_nat_nonneg (T*T)
 unfold vaughanShortBound
 positivity
theorem polya_constant_le {q Q:ℕ} (h4:q≤ Q) :
   sqrt q*(harmonic q:ℝ)≤ sqrt Q*(1+rlog Q):=by
 apply mul_le_mul (sqrt_le_sqrt (by exact_mod_cast h4))
   ((ZE q).trans (add_le_add le_rfl (log_nat_monotone h4)))
   (harmonic_real_nonneg _) (Q4 _)
theorem primitive_vaughan_bound_uniform {q Q:ℕ} (hq:1 < q) (h4:q≤ Q)
   {χ:ComplexChar q} (hχ:χ.IsPrimitive) (X T:ℕ) :
   ‖charSum X Λ χ‖ ≤
     vaughanShortBound Q X T+
     ‖charSum X
       ((μ-cutoff T μ)*
         typeIICoeff T) χ‖:=by
 rw [vaughan_typeII_exact]
 apply (primitive_vaughan_bound hq hχ X T T).trans
 apply add_le_add_left
 unfold vaughanShortBound
 apply add_le_add
 · apply add_le_add_right
   exact Qa (Qa (polya_constant_le h4)
     (Qe (by norm_num) (log_nat_nonneg _))) (Qf _)
 · exact Qa (polya_constant_le h4)
     (Qe (Qf _) (log_nat_nonneg _))
theorem finite_vaughan_primitive_mean (Q X T k:ℕ) (hk:X+1≤2^k) :
   primitiveMean Q (λ q χ↦ if 1 < q.val+1 then
     ‖charSum X Λ χ‖ else 0) ≤
     (Q:ℝ)^2*vaughanShortBound Q X T+
       (k:ℝ)*((k:ℝ)+1)*vaughanBound Q X T*rlog (X+1:ℕ):=by
 have h:=primitiveMean_mono_primitive (Q:=Q)
   (f:=fun q χ=>if 1 < q.val+1 then ‖charSum X Λ χ‖ else 0)
   (g:=fun _ χ=>vaughanShortBound Q X T+
     ‖charSum X
       ((μ-cutoff T μ)*
         typeIICoeff T) χ‖) (λ q χ hχ↦ by
     by_cases hq:1 < q.val+1
     · rw [Q2 hq]
       exact primitive_vaughan_bound_uniform hq (by omega) hχ X T
     · rw [Qm hq]
       exact Zy (vaughanShortBound_nonneg _ _ _) (norm_nonneg _))
 rw [primitiveMean_add] at h
 exact h.trans (add_le_add (primitiveMean_constant_le _ (vaughanShortBound_nonneg _ _ _))
   (vaughan_typeII_equal_cutoff_mean Q X T k hk))
theorem primitive_ne_one {q:ℕ} (hq:1 < q) {χ:ComplexChar q}
   (hχ:χ.IsPrimitive):χ≠1:=by
 let:NeZero q:=⟨by omega⟩
 intro he
 have hc:=hχ
 rw [DirichletCharacter.isPrimitive_def,he,conductor_one] at hc
 omega
theorem primeCharPrefix_nat {q:ℕ} (X:ℕ) (χ:ComplexChar q) :
   primeCharPrefix (X:ℝ) χ=charSum X Λ χ:=by
 have he:finIoc 0 X=finIcc 1 X:=by ext n; simp; omega
 simp only [primeCharPrefix,charSum,floor_natCast,he,mul_comm]
theorem primitiveError_eq_vonMangoldt_sum (X:ℕ) {q:ℕ} (hq:1 < q) :
   primitiveError (X:ℝ) q=
     ∑ χ∈(Finset.univ:Finset (ComplexChar q)).filter IsPrimitive,
       ‖charSum X Λ χ‖:=by
 apply sum_eq rfl
 intro χ hχ
 rw [primeCharError,Qm (primitive_ne_one hq (Qc.mp hχ).2),
   sub_zero,primeCharPrefix_nat]
theorem sum_Icc_one_eq_sum_fin {A:Type*} [AddCommMonoid A] (F:ℕ→ A) (Q:ℕ) :
   (∑ d∈finIcc 1 Q,F d)=∑ q:Fin Q,F (q.val+1):=by
 classical
 apply sum_bij (λ d hd↦ (⟨d-1,by have h:=Finset.mem_Icc.mp hd; omega⟩:Fin Q))
 · intro d hd
   exact Finset.mem_univ _
 · intro a ha b hb he
   have hh:=congrArg Fin.val he
   have h1:=Finset.mem_Icc.mp ha
   have h2:=Finset.mem_Icc.mp hb
   dsimp at hh
   omega
 · intro q _
   refine ⟨q.val+1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
   apply Fin.ext
   simp
 · intro d hd
   have h:=Finset.mem_Icc.mp hd
   simp only [show d-1+1=d by omega]
theorem conductor_interval_error_le_vaughan (Q X T k R:ℕ) (hR:1≤ R)
   (hk:X+1≤2^k) :
   (R:ℝ)*(∑ d∈finIoc R Q,primitiveError (X:ℝ) d/(d.totient:ℝ)) ≤
     (Q:ℝ)^2*vaughanShortBound Q X T+
       (k:ℝ)*((k:ℝ)+1)*vaughanBound Q X T*rlog (X+1:ℕ):=by
 have hf:(finIcc 1 Q).filter (λ d↦ R < d)=finIoc R Q:=by
   ext d
   simp only [filter_mem,Finset.mem_Icc,Finset.mem_Ioc]
   omega
 have he:(∑ d∈finIoc R Q,primitiveError (X:ℝ) d/(d.totient:ℝ))=
     ∑ q:Fin Q,if R < q.val+1 then primitiveError (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ) else 0:=by
   rw [<-hf,sum_filter,sum_Icc_one_eq_sum_fin]
 rw [he,Finset.mul_sum]
 apply le_trans (b:=primitiveMean Q (λ q χ↦ if 1 < q.val+1 then
   ‖charSum X Λ χ‖ else 0))
 · apply Qd
   intro q _
   by_cases hq:R < q.val+1
   · have h5:1  < q.val+1:=by omega
     simp only [Q2 hq,Q2 h5]
     rw [<-primitiveError_eq_vonMangoldt_sum X h5]
     have uh:(R:ℝ)≤ q.val+1:=by exact_mod_cast hq.le
     calc
       _≤((q.val+1:ℕ):ℝ)*(primitiveError (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ)):=
         Qb                         (by exact_mod_cast hq.le)
           (Q3 (primitiveError_nonneg _ _) (Qf _))
       _=_:=by ring
   · simp only [Qm hq,mul_zero]
     apply Qe (by positivity)
     apply QB
     intro χ _
     split_ifs <;> positivity
 · exact finite_vaughan_primitive_mean Q X T k hk
theorem vaughanShortBound_mono {Q P:ℕ} (be:Q≤ P) (X T:ℕ) :
   vaughanShortBound Q X T≤ vaughanShortBound P X T:=by
 have hK:sqrt Q*(1+rlog Q)≤ sqrt P*(1+rlog P):=
   mul_le_mul (sqrt_le_sqrt (by exact_mod_cast be))
     (add_le_add le_rfl (log_nat_monotone be))
     (by have h:=log_nat_nonneg Q; positivity) (Q4 _)
 unfold vaughanShortBound
 exact add_le_add (add_le_add le_rfl
   (Qa                        (Qa                        hK
     (Qe (by norm_num) (log_nat_nonneg _))) (Qf _)))
   (Qa hK (Qe (Qf _) (log_nat_nonneg _)))
noncomputable def conductorBound (Q:ℕ):ℝ:=1+rlog (Q^2:ℕ)
theorem conductorBound_pos (Q:ℕ):0 < conductorBound Q:=by
 unfold conductorBound
 have h:=log_nat_nonneg (Q^2)
 linarith
theorem conductor_harmonic_le {q Q:ℕ} (h4:q≤ Q) :
   (harmonic (q^2):ℝ)≤ conductorBound Q:=by
 exact (ZE _).trans
   (add_le_add le_rfl (log_nat_monotone (Wd h4 2)))
noncomputable def highConductorBound (Q X T R k:ℕ):ℝ:=
 2*(Q:ℝ)*vaughanShortBound Q X T+
   ((k:ℝ)*((k:ℝ)+1)*rlog (X+1:ℕ))*
     (4*(X:ℝ)/(R:ℝ)+16*sqrt (conductorBound Q)*(X:ℝ)/sqrt (T+1:ℕ)+
       4*(Q:ℝ)*conductorBound Q*sqrt X)
theorem highConductorBound_nonneg (Q X T R k:ℕ) :
   0≤ highConductorBound Q X T R k:=by
 have hs:=vaughanShortBound_nonneg Q X T
 have hh:=(conductorBound_pos Q).le
 have hl:=log_nat_nonneg (X+1)
 unfold highConductorBound
 positivity
theorem vaughanBound_doubling (Q X T D:ℕ) (hD:1≤ D) (hQ:2*D≤ Q) :
   vaughanBound (2*D) X T≤(D:ℝ)*
     (4*(X:ℝ)/(D:ℝ)+16*sqrt (conductorBound Q)*(X:ℝ)/sqrt (T+1:ℕ)+
       4*(Q:ℝ)*conductorBound Q*sqrt X):=by
 let H:=conductorBound Q
 have hH:0≤ H:=(conductorBound_pos Q).le
 have m5:0 < (D:ℝ):=by exact_mod_cast (show 0 < D by omega)
 have sa:2*(D:ℝ)≤ Q:=by exact_mod_cast hQ
 have hz:((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ)≤((2*D:ℕ):ℝ)^2*H:=
   Qa (conductor_harmonic_le hQ) (Qk _)
 have hs:sqrt (((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ)) ≤
     ((2*D:ℕ):ℝ)*sqrt H:=by
   apply (sqrt_le_sqrt hz).trans_eq
   rw [sqrt_mul (Qk _),Real.sqrt_sq (Qf _)]
 have d1:(((2*D:ℕ):ℝ)^2*H)*(2*sqrt    X) ≤
     (D:ℝ)*(4*(Q:ℝ)*H*sqrt X):=by
   calc
     _=(2*(D:ℝ))*(4*(D:ℝ)*H*sqrt X):=by push_cast; ring
     _≤(Q:ℝ)*(4*(D:ℝ)*H*sqrt X):=
       Qb sa (by positivity)
     _=_:=by ring
 unfold vaughanBound
 calc
   _≤4*(X:ℝ)+(((2*D:ℕ):ℝ)*sqrt H)*(8*(X:ℝ)/sqrt (T+1:ℕ))+
       ((((2*D:ℕ):ℝ)^2*H)*(2*sqrt X)):=
     add_le_add (add_le_add le_rfl (Qb hs (by positivity)))
       (Qb hz (by positivity))
   _≤4*(X:ℝ)+(((2*D:ℕ):ℝ)*sqrt H)*(8*(X:ℝ)/sqrt (T+1:ℕ))+
       (D:ℝ)*(4*(Q:ℝ)*H*sqrt X):=add_le_add le_rfl d1
   _=_:=by
     change _=(D:ℝ)*(4*(X:ℝ)/(D:ℝ)+16*sqrt H*(X:ℝ)/sqrt (T+1:ℕ)+
       4*(Q:ℝ)*H*sqrt X)
     push_cast
     field_simp
     ring
end
-- ConductorBounds
section
open scoped ComplexConjugate
theorem conductor_doubling_error_le (Q X T k D:ℕ) (hD:1≤ D)
   (hQ:2*D≤ Q) (hk:X+1≤2^k) :
   (∑ d∈finIoc D (2*D),primitiveError (X:ℝ) d/(d.totient:ℝ)) ≤
     highConductorBound Q X T D k:=by
 have m5:0 < (D:ℝ):=by exact_mod_cast (show 0 < D by omega)
 have e7:((2*D:ℕ):ℝ)≤ Q:=by exact_mod_cast hQ
 have k7:(((2*D:ℕ):ℝ)^2)≤((2*D:ℕ):ℝ)*(Q:ℝ):=by
   nlinarith [show (0:ℝ)≤((2*D:ℕ):ℝ) from Qf _]
 have v7:(((2*D:ℕ):ℝ)^2)*vaughanShortBound     (2*D) X T ≤
     (D:ℝ)*(2*(Q:ℝ)*vaughanShortBound Q X T):=by
   calc
     _≤(((2*D:ℕ):ℝ)^2)*vaughanShortBound Q X T:=
       Qa (vaughanShortBound_mono hQ X T) (Qk _)
     _≤(((2*D:ℕ):ℝ)*(Q:ℝ))*vaughanShortBound Q X T:=
       Qb k7 (vaughanShortBound_nonneg _ _ _)
     _=_:=by push_cast; ring
 have eg:=vaughanBound_doubling Q X T D hD hQ
 have hC:0≤(k:ℝ)*((k:ℝ)+1)*rlog (X+1:ℕ):=by
   have h:=log_nat_nonneg (X+1)
   positivity
 have h:=(conductor_interval_error_le_vaughan (2*D) X T k D hD hk).trans
   (add_le_add v7 (by
     convert Qa eg hC using 1
     ring))
 apply (mul_le_mul_iff_right₀ m5).mp
 convert h using 1
 unfold highConductorBound
 ring
theorem highConductorBound_antitone_radius (Q X T k:ℕ) {R D:ℕ}
   (hR:1≤ R) (rv:R≤ D) :
   highConductorBound Q X T D k≤ highConductorBound Q X T R k:=by
 have c8:4*(X:ℝ)/(D:ℝ)≤4*(X:ℝ)/(R:ℝ):=
   Qt                        (by positivity) (by exact_mod_cast (show 0 < R by omega))
     (by exact_mod_cast rv)
 have hC:0≤(k:ℝ)*((k:ℝ)+1)*rlog (X+1:ℕ):=by
   have h:=log_nat_nonneg (X+1)
   positivity
 unfold highConductorBound
 exact add_le_add le_rfl (Qa
   (add_le_add (add_le_add c8 le_rfl) le_rfl) hC)
theorem sum_Ioc_dyadic {A:Type*} [AddCommMonoid A] (F:ℕ→ A) (r n:ℕ) :
   (∑ d∈finIoc (2^r) (2^(r+n)),F d)=
     ∑ j∈Finset.range n,∑ d∈finIoc (2^(r+j)) (2^(r+j+1)),F d:=by
 induction n with
 | zero=>simp
 | succ n ih=>
   rw [Zs,<-ih]
   exact (Finset.sum_Ioc_consecutive F (show 2^r≤2^(r+n) from
     pow_le_pow_right₀ (by omega) (by omega))
     (show 2^(r+n)≤2^(r+n+1) from pow_le_pow_right₀ (by omega) (by omega))).symm
theorem high_conductor_error_le (X T k r n:ℕ) (hk:X+1≤2^k) :
   (∑ d∈finIoc (2^r) (2^(r+n)),primitiveError (X:ℝ) d/(d.totient:ℝ)) ≤
     (n:ℝ)*highConductorBound (2^(r+n)) X T (2^r) k:=by
 rw [sum_Ioc_dyadic]
 calc
   _≤∑ _j∈Finset.range n,highConductorBound (2^(r+n)) X T (2^r) k:=by
     apply Qd
     intro j hj
     have uu:=Ql.mp hj
     have hD:1≤2^(r+j):=one_le_pow₀ (by omega)
     have a7:2^(r+j+1)=2*2^(r+j):=by rw [pow_succ]; omega
     rw [a7]
     apply (conductor_doubling_error_le (2^(r+n)) X T k (2^(r+j)) hD ?_ hk).trans
     · exact highConductorBound_antitone_radius _ _ _ _ (one_le_pow₀ (by omega))
         (pow_le_pow_right₀ (by omega) (by omega))
     · rw [<-a7]
       exact pow_le_pow_right₀ (by omega) (by omega)
   _=_:=by simp
theorem endpoint_errors_finite_vaughan_reduction (X T k r n:ℕ) (hk:X+1≤2^k) :
   (∑ q∈finIcc 1 (2^(r+n)),(endpointError (X:ℝ) q:ℝ)) ≤
     ((∑ d∈finIcc 1 (2^r),primitiveError (X:ℝ) d/(d.totient:ℝ))+
       (n:ℝ)*highConductorBound (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
     ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*rlog (2^(r+n):ℕ):=by
 have hR:2^r≤2^(r+n):=pow_le_pow_right₀ (by omega) (by omega)
 have ia:1≤2^r:=one_le_pow₀ (by omega)
 have he:finIcc 1 (2^(r+n))=finIcc 1 (2^r)∪finIoc (2^r) (2^(r+n)):=by
   ext d
   simp only [Finset.mem_Icc,Finset.mem_union,Finset.mem_Ioc]
   omega
 have hd:Disjoint (finIcc 1 (2^r)) (finIoc (2^r) (2^(r+n))):=by
   apply QG.mpr
   intro d h1 h2
   have vw:=Finset.mem_Icc.mp h1
   have vv:=Finset.mem_Ioc.mp h2
   omega
 have h:=endpointErrors_le_primitive_weighted_sum (X:ℝ) (2^(r+n))
 simp only [floor_natCast] at h
 apply h.trans
 rw [he,W8 hd]
 exact add_le_add (Qb
   (add_le_add le_rfl (high_conductor_error_le X T k r n hk)) (Qk _)) le_rfl
theorem endpoint_errors_finite_vaughan_reduction_of_le (X T k r n Q:ℕ)
   (hk:X+1≤2^k) (hQ:Q≤2^(r+n)) :
   (∑ q∈finIcc 1 Q,(endpointError (X:ℝ) q:ℝ)) ≤
     ((∑ d∈finIcc 1 (2^r),primitiveError (X:ℝ) d/(d.totient:ℝ))+
       (n:ℝ)*highConductorBound (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
     ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*rlog (2^(r+n):ℕ):=by
 apply le_trans ?_ (endpoint_errors_finite_vaughan_reduction X T k r n hk)
 apply sum_le_of_subset
 · intro q hq
   have h:=Finset.mem_Icc.mp hq
   exact Finset.mem_Icc.mpr ⟨h.1,h.2.trans hQ⟩
 · intro q _ _
   exact W3 _
theorem endpointError_le_floor (x:ℝ) (q:ℕ) :
   (endpointError x q:ℝ)≤(endpointError (⌊x⌋₊:ℝ) q:ℝ)+
     |x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):=by
 have hb:0≤(endpointError (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):=by
   positivity
 change (endpointError x q:ℝ) ≤
   ((⟨(endpointError (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ),hb⟩:NNReal):ℝ)
 apply QX.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with a2
 · apply QX.mp
   change |residuePrefix Λ ⌊x⌋₊ q c-x/q.totient| ≤ _
   calc
     _ ≤ |residuePrefix Λ ⌊x⌋₊ q c-(⌊x⌋₊:ℝ)/q.totient|+
         |(⌊x⌋₊:ℝ)/q.totient-x/q.totient|:=ZM _ _ _
     _≤(endpointError (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):=by
       apply add_le_add (endpointClassError_le ⌊x⌋₊ (Ql.mp hc) a2)
       rw [<-sub_div,abs_div,Qi (show (0:ℝ)≤ q.totient from Qf _),XE]
 · exact bot_le
theorem sum_endpointError_le_floor (x:ℝ) (Q:ℕ) :
   (∑ q∈finIcc 1 Q,(endpointError x q:ℝ)) ≤
     (∑ q∈finIcc 1 Q,(endpointError (⌊x⌋₊:ℝ) q:ℝ))+
       |x-(⌊x⌋₊:ℝ)| *(harmonic Q:ℝ)^2:=by
 apply (Qd (λ q _↦ endpointError_le_floor x q)).trans
 rw [sum_add_distrib]
 apply add_le_add le_rfl
 calc
   _ = |x-(⌊x⌋₊:ℝ)| *(∑ q∈finIcc 1 Q,(1:ℝ)/(q.totient:ℝ)):=by
     rw [Finset.mul_sum]
     apply sum_eq rfl
     intro q _
     ring
   _≤_:=Qa (sum_totient_reciprocal_le Q) (Qg _)
theorem sum_endpointError_le_floor_add_harmonic {x:ℝ} (hx:0≤ x) (Q:ℕ) :
   (∑ q∈finIcc 1 Q,(endpointError x q:ℝ)) ≤
     (∑ q∈finIcc 1 Q,(endpointError (⌊x⌋₊:ℝ) q:ℝ))+(harmonic Q:ℝ)^2:=by
 apply (sum_endpointError_le_floor x Q).trans
 apply add_le_add le_rfl
 have h1:0≤ x-(⌊x⌋₊:ℝ):=QN.mpr (Q6 hx)
 have h2:|x-(⌊x⌋₊:ℝ)| ≤ 1:=by
   rw [Qi h1]
   have h:=Qy x
   linarith
 simpa only [one_mul] using Qb h2 (Qk (harmonic Q:ℝ))
open Filter Topology
def SiegelWalfisz:Prop:=
 ∀ A B:ℝ,0 < A → 0 < B → ∃ M:ℝ,0 < M ∧ ∃ x₀:ℝ,1 < x₀ ∧
   ∀ x:ℝ,x₀≤ x → ∀ d:ℕ,0 < d → (d:ℝ)≤(rlog x)^B →
     ∀ χ:ComplexChar d,χ.IsPrimitive →
       ‖primeCharError x χ‖≤ M*x*(rlog x)^(-A)
theorem primitiveError_div_le {x M:ℝ} (hM:0≤ M) {d:ℕ} (hd:0 < d)
   (h:∀ χ:ComplexChar d,χ.IsPrimitive → ‖primeCharError x χ‖≤ M) :
   primitiveError x d/(d.totient:ℝ)≤ M:=by
 classical
 let:NeZero d:=⟨by omega⟩
 have h7:0 < (d.totient:ℝ):=by exact_mod_cast Qr.mpr hd
 have b9:card (ComplexChar d)=d.totient:=by
   simpa only [ZD] using
     card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
 apply (div_le_iff₀ h7).mpr
 calc
   _≤∑ _χ∈(Finset.univ:Finset (ComplexChar d)).filter
       IsPrimitive,M:=by
     exact Qd (λ χ hχ↦ h χ (Qc.mp hχ).2)
   _≤∑ _χ:ComplexChar d,M:=
     sum_le_of_subset (QU _ _) (λ _ _ _↦ hM)
   _=_:=by simp [b9,mul_comm]
theorem small_conductor_mass_le {x M:ℝ} (hM:0≤ M) (R:ℕ)
   (h:∀ d:ℕ,0 < d → d≤ R → ∀ χ:ComplexChar d,
     χ.IsPrimitive → ‖primeCharError x χ‖≤ M) :
   (∑ d∈finIcc 1 R,primitiveError x d/(d.totient:ℝ))≤(R:ℝ)*M:=by
 calc
   _≤∑ _d∈finIcc 1 R,M:=by
     apply Qd
     intro d hd
     obtain ⟨m2,ea⟩:=Finset.mem_Icc.mp hd
     exact primitiveError_div_le hM (by omega) (h d (by omega) ea)
   _=_:=by simp
noncomputable def dyadicExponent (x:ℝ):ℕ:=Nat.log 2 ⌊x⌋₊+1
theorem dyadicExponent_mono:Monotone dyadicExponent:=by
 intro x y e4
 exact Za (Wr (QR e4)) 1
theorem dyadicUpper_bounds {x:ℝ} (hx:1≤ x) :
   x < ((2^(dyadicExponent x):ℕ):ℝ) ∧ ((2^(dyadicExponent x):ℕ):ℝ)≤2*x:=by
 have hf:0 < ⌊x⌋₊:=Nat.floor_pos.mpr hx
 have d5:=Nat.lt_pow_succ_log_self (by norm_num:1 < 2) ⌊x⌋₊
 have v1:=Nat.pow_log_le_self 2 (by omega:⌊x⌋₊≠0)
 constructor
 · apply (Qy x).trans_le
   exact_mod_cast d5
 · unfold dyadicExponent
   rw [pow_succ]
   push_cast
   have hh:((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ)≤ x:=
     (by exact_mod_cast v1:((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ)≤⌊x⌋₊).trans
       (Q6 (by linarith))
   push_cast at hh
   nlinarith
theorem log_add_one_le_twice {X:ℕ} (hX:2≤ X) :
   rlog (X+1:ℕ)≤2*rlog (X:ℝ):=by
 have hx:(2:ℝ)≤ X:=by exact_mod_cast hX
 calc
   _≤ rlog ((X:ℝ)^2):=Q1 (by positivity) (by push_cast; nlinarith)
   _=_:=by rw [log_pow]; ring
theorem vaughanBinaryExponent_bounds {X:ℕ} (hX:2≤ X) (hL:1≤ rlog (X:ℝ)) :
   X+1≤2^(dyadicExponent (X+1:ℕ)) ∧
     (dyadicExponent (X+1:ℕ):ℝ)≤6*rlog (X:ℝ):=by
 constructor
 · exact_mod_cast (dyadicUpper_bounds (show (1:ℝ)≤(X+1:ℕ) by exact_mod_cast (by omega:1≤ X+1))).1.le
 · rw [dyadicExponent,floor_natCast]
   push_cast
   have hn:=Real.natLog_le_logb (X+1) 2
   have ur:(1:ℝ)/2≤ rlog 2:=by linarith [Real.log_two_gt_d9]
   have hd:rlog (X+1:ℕ)/rlog 2≤4*rlog (X:ℝ):=by
     apply (div_le_iff₀ (log_pos (by norm_num:(1:ℝ)<2))).mpr
     have h:=log_add_one_le_twice hX
     nlinarith
   norm_num only [Real.logb,Nat.cast_ofNat] at hn
   linarith
theorem vaughanShortBound_power_le {Q X T:ℕ} (hX:2≤ X)
   (hL:1≤ rlog (X:ℝ)) (m4:Q≤ X)
   (hQ:(Q:ℝ)≤4*(X:ℝ)^(1/2:ℝ))
   (hT:(T:ℝ)≤(X:ℝ)^(1/16:ℝ)) :
   vaughanShortBound Q X T≤32*(X:ℝ)^(3/8:ℝ)*(rlog (X:ℝ))^2:=by
 let x:ℝ:=X
 let L:ℝ:=rlog x
 have e5:1≤ x:=by dsimp [x]; exact_mod_cast (by omega:1≤ X)
 have hx:0 < x:=lt_of_lt_of_le zero_lt_one e5
 have c3:0≤ L:=by dsimp [L,x]; linarith
 have s0:(T:ℝ)≤ x:=hT.trans (by
   simpa only [rpow_one] using rpow_mono_exp e5
     (by norm_num:(1/16:ℝ)≤1))
 have ob:rlog (T:ℝ)≤ L:=log_nat_monotone (by change (T:ℝ)≤(X:ℝ) at s0; exact_mod_cast s0)
 have uj:rlog (Q:ℝ)≤ L:=log_nat_monotone m4
 have tg:rlog (X+1:ℕ)≤2*L:=log_add_one_le_twice hX
 have cp:sqrt Q≤2*x^(1/4:ℝ):=by
   apply (sqrt_le_sqrt hQ).trans_eq
   rw [sqrt_mul (by norm_num:(0:ℝ)≤4),sqrt_eq_rpow,
     sqrt_eq_rpow,<-rpow_mul hx.le]
   norm_num
 have hK:sqrt Q*(1+rlog Q)≤4*x^(1/4:ℝ)*L:=by
   calc
     _≤(2*x^(1/4:ℝ))*(2*L):=mul_le_mul cp (by dsimp [L,x] at *; linarith)
       (by have hh:=log_nat_nonneg Q; linarith) (by positivity)
     _=_:=by ring
 have ue:((T*T:ℕ):ℝ)≤ x^(1/8:ℝ):=by
   calc
     _=(T:ℝ)^2:=by push_cast; ring
     _≤(x^(1/16:ℝ))^2:=pow_le_pow_left₀ (Qf T) hT 2
     _=_:=by rw [<-rpow_natCast,<-rpow_mul hx.le]; norm_num
 have ti:rlog (T*T:ℕ)≤2*L:=by
   calc
     _=2*rlog (T:ℝ):=by rw [Nat.cast_mul,<-pow_two,log_pow]; norm_num
     _≤_:=by linarith
 have qk:x^(1/16:ℝ)≤ x^(3/8:ℝ):=
   rpow_mono_exp e5 (by norm_num)
 have vf:x^(5/16:ℝ)≤ x^(3/8:ℝ):=
   rpow_mono_exp e5 (by norm_num)
 have h1:(T:ℝ)*rlog T≤ x^(3/8:ℝ)*L^2:=by
   calc
     _≤ x^(3/8:ℝ)*L:=mul_le_mul (hT.trans qk) ob (log_nat_nonneg _) (by positivity)
     _≤_:=Qa (by dsimp [L,x] at *; nlinarith) (by positivity)
 have h2:(T:ℝ)*(2*rlog (X+1:ℕ)*(sqrt Q*(1+rlog Q))) ≤
     16*x^(3/8:ℝ)*L^2:=by
   calc
     _≤ x^(1/16:ℝ)*(2*(2*L)*(4*x^(1/4:ℝ)*L)):=by gcongr
     _=16*x^(5/16:ℝ)*L^2:=by
       rw [show (5/16:ℝ)=1/16+1/4 by norm_num,rpow_add hx]; ring
     _≤_:=by gcongr
 have h3:(((T*T:ℕ):ℝ)*rlog (T*T:ℕ))*(sqrt Q*(1+rlog Q)) ≤
     8*x^(3/8:ℝ)*L^2:=by
   calc
     _≤(x^(1/8:ℝ)*(2*L))*(4*x^(1/4:ℝ)*L):=by gcongr
     _=_:=by rw [show (3/8:ℝ)=1/8+1/4 by norm_num,rpow_add hx]; ring
 unfold vaughanShortBound
 dsimp only
 change _≤32*x^(3/8:ℝ)*L^2
 nlinarith [Qe (Qp hx.le (3/8:ℝ)) (Qk L)]
theorem conductorBound_le {Q X:ℕ} (hQ:Q≤ X)
   (hL:1≤ rlog (X:ℝ)) :
   conductorBound Q≤3*rlog (X:ℝ):=by
 unfold conductorBound
 rw [ZN,log_pow]
 have h:=log_nat_monotone hQ
 norm_num only [Nat.cast_ofNat]
 linarith
theorem sqrt_conductorBound_le {Q X:ℕ} (hQ:Q≤ X)
   (hL:1≤ rlog (X:ℝ)) :
   sqrt (conductorBound Q)≤2*rlog (X:ℝ):=by
 apply (sqrt_le_sqrt (conductorBound_le hQ hL)).trans
 apply (Xf (by linarith)).mpr
 nlinarith
theorem rpow_absorption {x L a b c:ℝ} (hx:0 < x) (hL:0 < L)
   (h:L^a≤ x^b):x^(1-b)*L^c≤ x*L^(c-a):=by
 calc
   _=(x^(1-b)*L^(c-a))*L^a:=by
     rw [mul_assoc,<-rpow_add hL,sub_add_cancel]
   _≤(x^(1-b)*L^(c-a))*x^b:=
     Qa h (by positivity)
   _=_:=by
     rw [mul_right_comm,<-rpow_add hx,sub_add_cancel,rpow_one]
theorem rpow_absorption_of_exponents {x L a b a' b' c:ℝ}
   (hx:1≤ x) (hL:1≤ L) (h:L^a≤ x^b) (ha:a'≤ a) (hb:b≤ b') :
   x^(1-b')*L^c≤ x*L^(c-a'):=
 rpow_absorption (lt_of_lt_of_le zero_lt_one hx) (lt_of_lt_of_le zero_lt_one hL)
   ((rpow_mono_exp hL ha).trans
     (h.trans (rpow_mono_exp hx hb)))
theorem eventually_log_rpow_le_rpow (a:ℝ) {s:ℝ} (hs:0 < s) :
   ∀ᶠ x:ℝ in atTop,(rlog x)^a≤ x^s:=by
 filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num:(0:ℝ)<1),
   eventually_ge_atTop (1:ℝ)] with x h hx
 simpa only [norm_eq_abs,Qi (Qp (QM hx) _),
   Qi (Qp (by linarith:0≤x) _),one_mul] using h
theorem highConductorBound_log_le {Q X T R k:ℕ} {A:ℝ}
   (hA:0 < A) (hX:2≤ X) (hL:1≤ rlog (X:ℝ)) (m4:Q≤ X)
   (hQ:(Q:ℝ)≤4*(X:ℝ)^(1/2:ℝ)*(rlog (X:ℝ))^(-A-10))
   (hR:(rlog (X:ℝ))^(A+10)≤(R:ℝ))
   (hk:(k:ℝ)≤6*rlog (X:ℝ))
   (hT:(T:ℝ)≤(X:ℝ)^(1/16:ℝ))
   (r1:(X:ℝ)^(1/32:ℝ)≤ sqrt (T+1:ℕ))
   (b7:(rlog (X:ℝ))^(A+10)≤(X:ℝ)^(1/32:ℝ)) :
   highConductorBound Q X T R k ≤
     8000*(X:ℝ)*(rlog (X:ℝ))^(-A-3):=by
 let x:ℝ:=X
 let L:ℝ:=rlog x
 have e5:1≤ x:=by dsimp [x]; exact_mod_cast (by omega:1≤ X)
 have hx:0 < x:=lt_of_lt_of_le zero_lt_one e5
 have b3:1≤ L:=hL
 have c3:0 < L:=lt_of_lt_of_le zero_lt_one b3
 have h9:L^(-A-10)≤1:=by
   simpa only [rpow_zero] using rpow_mono_exp b3
     (show -A-10≤0 by linarith)
 have es:(Q:ℝ)≤4*x^(1/2:ℝ):=by
   apply hQ.trans
   exact (Qa h9 (by positivity)).trans_eq (mul_one _)
 have kf:=vaughanShortBound_nonneg Q X T
 have mz:=(conductorBound_pos Q).le
 have v7:=vaughanShortBound_power_le hX hL m4 es hT
 have v6:x^(7/8:ℝ)*L^2≤ x*L^(-A-3):=by
   convert rpow_absorption_of_exponents (c:=2) e5 b3 b7
     (show A+5≤ A+10 by linarith) (show (1/32:ℝ)≤1/8 by norm_num) using 1 <;> norm_num
   all_goals ring_nf
   all_goals simp
 have fj:2*(Q:ℝ)*vaughanShortBound          Q X T≤256*x*L^(-A-3):=by
   calc
     _≤2*(4*x^(1/2:ℝ))*(32*x^(3/8:ℝ)*L^2):=by gcongr
     _=256*(x^(7/8:ℝ)*L^2):=by
       rw [show (7/8:ℝ)=1/2+3/8 by norm_num,rpow_add hx]; ring
     _≤_:=by nlinarith [v6]
 have f4:(k:ℝ)*((k:ℝ)+1)*rlog    (X+1:ℕ)≤84*L^3:=by
   calc
     _≤(6*L)*(7*L)*(2*L):=by
       gcongr
       · dsimp [L,x] at *; linarith
       · exact log_add_one_le_twice hX
     _=_:=by ring
 have ia:0 < (R:ℝ):=(Qz c3 _).trans_le hR
 have ra:4*x/(R:ℝ)≤4*x*L^(-A-6):=by
   calc
     _≤4*x/L^(A+10):=Qt (by positivity)
       (Qz c3 _) hR
     _=4*x*L^(-A-10):=by
       rw [show -A-10=-(A+10) by ring,rpow_neg c3.le,div_eq_mul_inv]
     _≤_:=Qa
       (rpow_mono_exp b3 (by linarith)) (by positivity)
 have gw:x^(31/32:ℝ)*L≤ x*L^(-A-6):=by
   convert rpow_absorption_of_exponents (c:=1) e5 b3 b7
     (show A+7≤ A+10 by linarith) (le_refl (1/32:ℝ)) using 1 <;> norm_num
   all_goals ring_nf
   all_goals simp
 have qz:16*sqrt  (conductorBound Q)*x/sqrt (T+1:ℕ) ≤
     32*x*L^(-A-6):=by
   calc
     _≤16*(2*L)*x/x^(1/32:ℝ):=by
       apply div_le_div₀ (by positivity) ?_ (Qz hx _) r1
       gcongr
       exact sqrt_conductorBound_le m4 hL
     _=32*(x^(31/32:ℝ)*L):=by
       rw [show (31/32:ℝ)=1-1/32 by norm_num,Real.rpow_sub hx,rpow_one]
       ring
     _≤_:=by nlinarith [gw]
 have qy:4*(Q:ℝ)*conductorBound  Q*sqrt X≤48*x*L^(-A-6):=by
   calc
     _≤4*(4*x^(1/2:ℝ)*L^(-A-10))*(3*L)*x^(1/2:ℝ):=by
       rw [sqrt_eq_rpow]
       gcongr
       exact conductorBound_le m4 hL
     _=48*x*L^(-A-9):=by
       rw [show -A-9=(-A-10)+1 by ring,rpow_add c3,rpow_one]
       have hh:x^(1/2:ℝ)*x^(1/2:ℝ)=x:=by rw [<-rpow_add hx]; norm_num
       calc
         _=48*(x^(1/2:ℝ)*x^(1/2:ℝ))*(L^(-A-10)*L):=by ring
         _=_:=by rw [hh]
     _≤_:=Qa
       (rpow_mono_exp b3 (by linarith)) (by positivity)
 have z9:=add_le_add (add_le_add ra qz) qy
 have p8:((k:ℝ)*((k:ℝ)+1)*rlog     (X+1:ℕ))*
     (4*x/(R:ℝ)+16*sqrt (conductorBound Q)*x/sqrt (T+1:ℕ)+
       4*(Q:ℝ)*conductorBound Q*sqrt X)≤7056*x*L^(-A-3):=by
   calc
     _≤(84*L^3)*(84*x*L^(-A-6)):=by
       apply mul_le_mul f4 (by linarith [z9]) (by positivity) (by positivity)
     _=_:=by
       rw [show -A-3=(-A-6)+3 by ring,rpow_add c3]
       norm_num
       ring
 unfold highConductorBound
 change _≤8000*x*L^(-A-3)
 nlinarith [mul_pos hx (Qz c3 (-A-3))]
end
-- LogParameters
section
open scoped ComplexConjugate
open Filter Topology
theorem exists_vaughan_log_parameters {A:ℝ} (hA:0 < A) {X:ℕ}
   (hX:16≤ X) (hL:2≤ rlog (X:ℝ))
   (b7:(rlog (X:ℝ))^(A+10)≤(X:ℝ)^(1/32:ℝ)) :
   ∃ T k r n:ℕ,
     X+1≤2^k ∧
     2*(X:ℝ)^(1/2:ℝ)*(rlog (X:ℝ))^(-A-10)≤((2^(r+n):ℕ):ℝ) ∧
     2^(r+n)≤ X ∧
     ((2^(r+n):ℕ):ℝ)≤4*(X:ℝ)^(1/2:ℝ)*(rlog (X:ℝ))^(-A-10) ∧
     (rlog (X:ℝ))^(A+10)≤((2^r:ℕ):ℝ) ∧
     ((2^r:ℕ):ℝ)≤2*(rlog (X:ℝ))^(A+10) ∧
     (n:ℝ)≤6*rlog (X:ℝ) ∧
     (k:ℝ)≤6*rlog (X:ℝ) ∧
     (T:ℝ)≤(X:ℝ)^(1/16:ℝ) ∧
     (X:ℝ)^(1/32:ℝ)≤ sqrt (T+1:ℕ):=by
 let x:ℝ:=X
 let L:ℝ:=rlog x
 let B:ℝ:=A+10
 let y:ℝ:=2*x^(1/2:ℝ)*L^(-B)
 let T:ℕ:=⌊x^(1/16:ℝ)⌋₊
 let k:ℕ:=dyadicExponent (X+1:ℕ)
 let r:ℕ:=dyadicExponent (L^B)
 let m:ℕ:=dyadicExponent y
 have th:(16:ℝ)≤ x:=by dsimp [x]; exact_mod_cast hX
 have e5:1≤ x:=by linarith
 have hx:0 < x:=by linarith
 have b3:1≤ L:=by dsimp [L,x]; linarith
 have c3:0 < L:=by linarith
 have hB:0 < B:=by dsimp [B]; linarith
 have ey:1≤ L^B:=one_le_rpow b3 hB.le
 have h9:L^(-B)≤1:=by
   simpa only [rpow_zero] using rpow_mono_exp b3 (neg_nonpos.mpr hB.le)
 have sn:L^B*L^B≤ x^(1/2:ℝ):=by
   calc
     _≤ x^(1/32:ℝ)*x^(1/32:ℝ):=mul_le_mul b7 b7 (by positivity) (by positivity)
     _=x^(1/16:ℝ):=by rw [<-rpow_add hx]; norm_num
     _≤_:=rpow_mono_exp e5 (by norm_num)
 have qj:-B = -A-10:=by dsimp [B]; ring
 have ch:y=2*(X:ℝ)^(1/2:ℝ)*(rlog (X:ℝ))^(-A-10):=by
   simp only [y,qj,L,x]
 have y3:L^B≤ y:=by
   have he:L^B*L^(-B)=1:=by rw [<-rpow_add c3]; simp
   calc
     _=(L^B*L^B)*L^(-B):=by rw [mul_assoc,he,mul_one]
     _≤ x^(1/2:ℝ)*L^(-B):=Qb sn (by positivity)
     _≤ y:=by dsimp [y]; nlinarith [Qe (Qp hx.le (1/2:ℝ)) (Qp c3.le (-B))]
 have it:1≤ y:=ey.trans y3
 have ok:r≤ m:=dyadicExponent_mono y3
 have p4:=dyadicUpper_bounds ey
 have k1:=dyadicUpper_bounds it
 have fq:4*x^(1/2:ℝ)≤ x:=by
   rw [<-sqrt_eq_rpow]
   have hs:sqrt x≤ x/4:=by
     apply (Xf (by positivity)).mpr
     nlinarith
   linarith
 have kc:2*y≤ x:=by
   calc
     _=4*x^(1/2:ℝ)*L^(-B):=by dsimp [y]; ring
     _≤4*x^(1/2:ℝ):=(Qa h9 (by positivity)).trans_eq (mul_one _)
     _≤_:=fq
 have df:2^m≤ X:=by
   have hh:((2^m:ℕ):ℝ)≤(X:ℝ):=k1.2.trans kc
   exact_mod_cast hh
 have kb:y≤(X+1:ℕ):=by
   have uc:0≤ y:=by positivity
   have ir:y≤ x:=by linarith
   push_cast
   change y≤ x+1
   linarith
 have ps:m≤ k:=dyadicExponent_mono kb
 have k2:=vaughanBinaryExponent_bounds (show 2≤ X by omega) (show 1≤ rlog (X:ℝ) by linarith)
 have y8:r+(m-r)=m:=Xi ok
 refine ⟨T,k,r,m-r,k2.1,?_,?_,?_,?_,?_,?_,k2.2,?_,?_⟩
 · rw [y8,<-ch]
   exact k1.1.le
 · simpa only [y8] using df
 · rw [y8]
   calc
     _≤2*y:=k1.2
     _=_:=by rw [ch]; ring
 · exact p4.1.le
 · exact p4.2
 · exact (by exact_mod_cast (X1 m r).trans ps:((m-r:ℕ):ℝ)≤ k).trans k2.2
 · exact Q6 (Qp hx.le _)
 · have ht:=(Qy (x^(1/16:ℝ))).le
   have hh:=sqrt_le_sqrt ht
   change sqrt (x^(1/16:ℝ))≤ sqrt ((T:ℝ)+1) at hh
   rw [sqrt_eq_rpow,<-rpow_mul hx.le] at hh
   norm_num at hh
   simpa only [Nat.cast_add,cast_one] using hh
theorem endpoint_errors_nat_log_bound {A M:ℝ} (hA:0 < A) (hM:0≤ M)
   {X Q:ℕ} (hX:16≤ X) (hL:2≤ rlog (X:ℝ))
   (b7:(rlog (X:ℝ))^(A+10)≤(X:ℝ)^(1/32:ℝ))
   (hQ:(Q:ℝ)≤2*(X:ℝ)^(1/2:ℝ)*(rlog (X:ℝ))^(-A-10))
   (b4:∀     d:ℕ,0 < d → (d:ℝ)≤(rlog (X:ℝ))^(A+11) →
     ∀ χ:ComplexChar d,χ.IsPrimitive →
       ‖primeCharError (X:ℝ) χ‖≤ M*(X:ℝ)*(rlog (X:ℝ))^(-2*A-14)) :
   (∑ q∈finIcc 1 Q,(endpointError (X:ℝ) q:ℝ)) ≤
     (8*M+192024)*(X:ℝ)*(rlog (X:ℝ))^(-A):=by
 obtain ⟨T,k,r,n,hk,ec,eu,hP,mo,er,hn,py,hT,r1⟩:=
   exists_vaughan_log_parameters hA hX hL b7
 let P:ℕ:=2^(r+n)
 let R:ℕ:=2^r
 let x:ℝ:=X
 let L:ℝ:=rlog x
 have e5:1≤ x:=by dsimp [x]; exact_mod_cast (by omega:1≤ X)
 have hx:0 < x:=lt_of_lt_of_le zero_lt_one e5
 have b3:1≤ L:=by dsimp [L,x]; linarith
 have c3:0 < L:=lt_of_lt_of_le zero_lt_one b3
 have be:Q≤ P:=by
   change Q≤2^(r+n)
   exact_mod_cast hQ.trans ec
 have hH:(harmonic P:ℝ)≤2*L:=harmonic_le_twice_log eu b3
 have bi:(harmonic P:ℝ)^2≤4*L^2:=by nlinarith [harmonic_real_nonneg P]
 have bo:(∑ d∈finIcc 1 R,primitiveError x d/(d.totient:ℝ)) ≤
     (R:ℝ)*(M*x*L^(-2*A-14)):=by
   apply small_conductor_mass_le (by positivity)
   intro d hd ea χ hχ
   apply b4 d hd ?_ χ hχ
   calc
     (d:ℝ)≤ R:=by exact_mod_cast ea
     _≤2*L^(A+10):=er
     _≤ L*L^(A+10):=Qb hL (by positivity)
     _=L^(A+11):=by rw [show A+11=1+(A+10) by ring,rpow_add c3 1 (A+10),rpow_one]
 have r3:(∑          d∈finIcc 1 R,primitiveError x d/(d.totient:ℝ)) *
     (harmonic P:ℝ)^2≤8*M*x*L^(-A):=by
   calc
     _≤(2*L^(A+10)*(M*x*L^(-2*A-14)))*(4*L^2):=by
       apply mul_le_mul (bo.trans (Qb er (by positivity))) bi
         (Qk _) (by positivity)
     _=8*M*x*L^(-A-2):=by
       conv_rhs=>rw [show -A-2=(A+10)+(-2*A-14)+2 by ring,
         rpow_add c3,rpow_add c3,Real.rpow_two]
       ring
     _≤_:=Qa
       (rpow_mono_exp b3 (by linarith)) (by positivity)
 have f8:=highConductorBound_log_le hA (show 2≤ X by omega) b3 eu
   hP mo py hT r1 b7
 have u3:((n:ℝ)*highConductorBound         P X T R k)*(harmonic P:ℝ)^2 ≤
     192000*x*L^(-A):=by
   calc
     _≤((6*L)*(8000*x*L^(-A-3)))*(4*L^2):=by
       apply mul_le_mul (mul_le_mul hn f8 (highConductorBound_nonneg _ _ _ _ _) (by positivity))
         bi (Qk _) (by positivity)
     _=_:=by
       conv_rhs=>rw [show -A=(-A-3)+1+2 by ring,rpow_add c3,rpow_add c3,
         rpow_one,Real.rpow_two]
       ring
 have td:(Nat.log 2 X:ℝ)≤6*L:=by
   have g3:Nat.log 2 X≤ dyadicExponent (X+1:ℕ):=by
     unfold dyadicExponent
     rw [floor_natCast]
     exact (Wr (XB X)).trans (XB _)
   exact (by exact_mod_cast g3:(Nat.log 2 X:ℝ)≤(dyadicExponent (X+1:ℕ):ℝ)).trans
     (vaughanBinaryExponent_bounds (show 2≤ X by omega) b3).2
 have tc:rlog (P:ℝ)≤ L:=log_nat_monotone eu
 have gp:(P:ℝ)*(Nat.log    2 X:ℝ)*rlog P≤24*x*L^(-A):=by
   calc
     _≤(4*x^(1/2:ℝ)*L^(-A-10))*(6*L)*L:=by
       gcongr
     _=24*x^(1/2:ℝ)*L^(-A-8):=by
       rw [show -A-8=(-A-10)+1+1 by ring,rpow_add c3,rpow_add c3,rpow_one]
       ring
     _≤_:=by
       have of:x^(1/2:ℝ)≤ x:=by
         simpa only [rpow_one] using (rpow_mono_exp e5
           (by norm_num:(1/2:ℝ)≤1))
       apply mul_le_mul (Qa of (by norm_num:(0:ℝ)≤24))
         (rpow_mono_exp b3 (by linarith)) (by positivity) (by positivity)
 have bw:=endpoint_errors_finite_vaughan_reduction_of_le X T k r n Q hk be
 apply bw.trans
 change ((∑ d∈finIcc 1 R,primitiveError x d/(d.totient:ℝ))+
   (n:ℝ)*highConductorBound P X T R k)*(harmonic P:ℝ)^2+
     (P:ℝ)*(Nat.log 2 X:ℝ)*rlog P≤(8*M+192024)*x*L^(-A)
 rw [add_mul]
 nlinarith [r3,u3,gp]
theorem endpoint_errors_real_log_bound {A M x:ℝ} (hA:0 < A) (hM:0≤ M)
   (hx:0≤ x) (hX:16≤⌊x⌋₊) (hL:2≤ rlog (⌊x⌋₊:ℝ))
   (b7:(rlog (⌊x⌋₊:ℝ))^(A+10)≤(⌊x⌋₊:ℝ)^(1/32:ℝ))
   (b4:∀     d:ℕ,0 < d → (d:ℝ)≤(rlog (⌊x⌋₊:ℝ))^(A+11) →
     ∀ χ:ComplexChar d,χ.IsPrimitive →
       ‖primeCharError (⌊x⌋₊:ℝ) χ‖≤ M*(⌊x⌋₊:ℝ)*(rlog (⌊x⌋₊:ℝ))^(-2*A-14)) :
   (∑ q∈finIcc 1 ⌊x^(1/2:ℝ)*(rlog x)^(-(A+10))⌋₊,(endpointError x q:ℝ)) ≤
     ((8*M+192028)*(2:ℝ)^A)*x*(rlog x)^(-A):=by
 let X:ℕ:=⌊x⌋₊
 let Q:ℕ:=⌊x^(1/2:ℝ)*(rlog x)^(-(A+10))⌋₊
 let L:ℝ:=rlog (X:ℝ)
 have tt:(16:ℝ)≤ X:=by
   change (16:ℝ)≤(⌊x⌋₊:ℝ)
   exact_mod_cast hX
 have rn:(1:ℝ)≤ X:=by linarith
 have d7:(0:ℝ) < X:=by linarith
 have e2:(X:ℝ)≤ x:=Q6 hx
 have gt:x < (X:ℝ)+1:=Qy x
 have b3:1≤ L:=by dsimp [L,X]; linarith
 have c3:0 < L:=by linarith
 have w6:L≤ rlog x:=Q1 d7 e2
 have pv:0 < rlog x:=c3.trans_le w6
 have pw:rlog x≤2*L:=
   calc
     _≤ rlog (X+1:ℕ):=Q1 (d7.trans_le e2) (by push_cast; linarith)
     _≤_:=log_add_one_le_twice (by omega)
 have i9:x^(1/2:ℝ)≤2*(X:ℝ)^(1/2:ℝ):=by
   rw [<-sqrt_eq_rpow,<-sqrt_eq_rpow]
   calc
     _≤ sqrt (4*(X:ℝ)):=sqrt_le_sqrt (by linarith)
     _=_:=by rw [sqrt_mul (by norm_num:(0:ℝ)≤4)]; norm_num
 have hQ:(Q:ℝ)≤2*(X:ℝ)^(1/2:ℝ)*L^(-A-10):=by
   calc
     _≤ x^(1/2:ℝ)*(rlog x)^(-(A+10)):=Q6 (by positivity)
     _≤(2*(X:ℝ)^(1/2:ℝ))*L^(-(A+10)):=mul_le_mul i9
       (QK c3 w6 (by linarith)) (by positivity) (by positivity)
     _=_:=by congr 1; congr 1; ring
 have h9:L^(-A-10)≤1:=by
   simpa only [rpow_zero] using rpow_mono_exp b3
     (show -A-10≤0 by linarith)
 have m4:Q≤  X:=by
   have t8:2*(X:ℝ)^(1/2:ℝ)≤ X:=by
     rw [<-sqrt_eq_rpow]
     have hs:sqrt (X:ℝ)≤(X:ℝ)/2:=by
       apply (Xf (by positivity)).mpr
       nlinarith
     linarith
   have qg:2*(X:ℝ)^(1/2:ℝ)*L^(-A-10)≤2*(X:ℝ)^(1/2:ℝ):=by
     simpa only [mul_one] using Qa h9
       (by positivity:0≤2*(X:ℝ)^(1/2:ℝ))
   have hh:(Q:ℝ)≤ X:=hQ.trans (qg.trans t8)
   exact_mod_cast hh
 have kp:=endpoint_errors_nat_log_bound hA hM hX hL b7 hQ b4
 have hH:(harmonic Q:ℝ)≤2*L:=harmonic_le_twice_log m4 b3
 have u5:L^2≤(X:ℝ)*L^(-A):=by
   convert rpow_absorption_of_exponents (c:=2) rn b3 b7
     (show A+2≤ A+10 by linarith) (show (1/32:ℝ)≤1 by norm_num) using 1 <;> norm_num
 have p0:(∑ q∈finIcc 1 Q,(endpointError x q:ℝ)) ≤
     (8*M+192028)*(X:ℝ)*L^(-A):=by
   have hh:=sum_endpointError_le_floor_add_harmonic hx Q
   have bi:(harmonic Q:ℝ)^2≤4*L^2:=by nlinarith [harmonic_real_nonneg Q]
   nlinarith [kp,hh,u5,bi]
 have jh:L^(-A)≤(2:ℝ)^A*(rlog        x)^(-A):=by
   calc
     _≤(rlog x/2)^(-A):=QK (by linarith)
       (by linarith) (by linarith)
     _=_:=by
       rw [Real.div_rpow (by linarith:0≤ rlog x) (by norm_num:(0:ℝ)≤2),
         rpow_neg (by norm_num:(0:ℝ)≤2),div_inv_eq_mul]
       ring
 apply p0.trans
 calc
   _≤(8*M+192028)*x*((2:ℝ)^A*(rlog x)^(-A)):=by gcongr
   _=_:=by ring
theorem bombieriVinogradov_of_siegelWalfisz (hs:SiegelWalfisz):BombieriVinogradov:=by
 intro A hA
 obtain ⟨M,hM,x₀,ah,rr⟩:=hs (2*A+14) (A+11) (by linarith) (by linarith)
 refine ⟨A+10,by linarith,(8*M+192028)*(2:ℝ)^A,by positivity,?_⟩
 have hf:Tendsto (λ x:ℝ↦ (⌊x⌋₊:ℝ)) atTop atTop:=
   tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
 have he:∀ᶠ x:ℝ in atTop,
     (∑ q∈finIcc 1 ⌊x^(1/2:ℝ)*(rlog x)^(-(A+10))⌋₊,(endpointError x q:ℝ)) ≤
       ((8*M+192028)*(2:ℝ)^A)*x*(rlog x)^(-A):=by
   filter_upwards [eventually_ge_atTop (0:ℝ),
     tendsto_nat_floor_atTop.eventually (eventually_ge_atTop (16:ℕ)),
     (Real.tendsto_log_atTop.comp hf).eventually_ge_atTop 2,
     hf.eventually_ge_atTop x₀,
     hf.eventually (eventually_log_rpow_le_rpow (A+10) (by norm_num:(0:ℝ)<1/32))]
     with x hx hX hL kd hp
   apply endpoint_errors_real_log_bound hA hM.le hx hX hL hp
   intro d hd qp χ hχ
   convert rr (⌊x⌋₊:ℝ) kd d hd qp χ hχ using 1
   congr 1
   congr 1
   ring
 obtain ⟨z,hz⟩:=eventually_atTop.mp he
 refine ⟨max z 2,by linarith [le_max_right z (2:ℝ)],?_⟩
 intro x hx
 exact hz x ((le_max_left z (2:ℝ)).trans hx)
open Complex Filter Topology
noncomputable def poleRemovedL {q:ℕ} [NeZero q] (χ:ComplexChar q):ℂ → ℂ:=
 if χ=1 then principalL₁ q else χ.LFunction
noncomputable def primeLogDerivativeRegular {q:ℕ} [NeZero q]
   (χ:ComplexChar q) (s:ℂ):ℂ:=
 -deriv (poleRemovedL χ) s/poleRemovedL χ s
theorem poleRemovedL_differentiable {q:ℕ} [NeZero q]
   (χ:ComplexChar q):Differentiable ℂ (poleRemovedL χ):=by
 unfold poleRemovedL
 split_ifs with hχ
 · exact differentiable_LFunctionTrivChar₁ q
 · exact diffL hχ
theorem poleRemovedL_ne_zero {q:ℕ} [NeZero q]
   (χ:ComplexChar q) {s:ℂ} (hs:1≤ s.re) :
   poleRemovedL χ s≠0:=by
 unfold poleRemovedL
 split_ifs with hχ
 · rcases eq_or_ne s 1 with rfl | c6
   · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
   · rw [principalL₁,QJ c6]
     refine mul_ne_zero (Xq.mpr c6) ?_
     exact LFunction_ne_zero_of_one_le_re 1 (.inr c6) hs
 · exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs
theorem primeLogDerivativeRegular_analyticAt {q:ℕ} [NeZero q]
   (χ:ComplexChar q) {s:ℂ} (hs:poleRemovedL χ s≠0) :
   AnalyticAt ℂ (primeLogDerivativeRegular χ) s:=by
 have h:=(poleRemovedL_differentiable χ).analyticAt s
 exact h.deriv.neg.div h hs
theorem primeLogDerivativeRegular_eq {q:ℕ} [NeZero q]
   (χ:ComplexChar q) {s:ℂ} (hs:1 < s.re) :
   primeLogDerivativeRegular χ s =
     LSeries (λ n:ℕ↦ χ (n:ZMod q)*(Λ n:ℂ)) s -
       (if χ=1 then 1/(s-1) else 0):=by
 have c6:s≠1:=by intro h; simp [h] at hs
 have hL:=DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
 change LSeries (λ n:ℕ↦ χ (n:ZMod q)*(Λ n:ℂ)) s =
   -deriv (LSeries (λ n:ℕ↦ χ (n:ZMod q))) s /
     LSeries (λ n:ℕ↦ χ (n:ZMod q)) s at hL
 rw [hL,<- LFunction_eq_LSeries χ hs,
   ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
 by_cases hχ:χ=1
 · subst χ
   have hn:=LFunction_ne_zero_of_one_le_re
     (1:ComplexChar q) (.inr c6) hs.le
   simp only [primeLogDerivativeRegular,poleRemovedL,↓reduceIte]
   rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q c6,
     principalL₁,QJ c6]
   change -((s-1)*deriv (LFunction (1:ComplexChar q)) s +
     LFunction (1:ComplexChar q) s) /
     ((s-1)*LFunction (1:ComplexChar q) s)=_
   field_simp
   ring
 · simp [primeLogDerivativeRegular,poleRemovedL,hχ]
end
-- DirichletGrowth
section
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
noncomputable def errorTail (A:ℝ → ℂ) (u:ℝ) (s:ℂ):ℂ:=
 ∫ t in Ioi u,A t*(t:ℂ)^(-(s+1))
lemma errorTail_integrable {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0≤ D)
   (hA:Measurable A) (a3:∀ t,u < t → ‖A t‖≤ D) {s:ℂ} (hs:0 < s.re) :
   IntegrableOn (λ t↦ A t*(t:ℂ)^(-(s+1))) (Ioi u):=by
 have hp:(-(s+1)).re < -1:=by simp only [neg_re,add_re,one_re]; linarith
 have hi:=(integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
 have hm:=(integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
 refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
 rw [norm_mul,norm_eq_abs,Qi (Qe hD (norm_nonneg _))]
 exact Qb (a3 t ht) (norm_nonneg _)
lemma errorTail_norm_le {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (_hD:0≤ D)
   (_hA:Measurable A) (a3:∀ t,u < t → ‖A t‖≤ D) {s:ℂ} (hs:0 < s.re) :
   ‖errorTail A u s‖≤ D*u^(-s.re)/s.re:=by
 have hi:=(integrableOn_Ioi_rpow_of_lt (by linarith:-s.re-1 < -1) hu).const_mul D
 calc
   _≤∫ t in Ioi u,D*t^(-s.re-1):=by
     apply norm_integral_le_of_norm_le hi
     filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
     rw [norm_mul,Qx (hu.trans ht)]
     simp only [neg_re,add_re,one_re,neg_add_rev]
     have he:-1 + -s.re = -s.re-1:=by ring
     rw [he]
     exact Qb (a3 t ht) (Qp (hu.trans ht).le _)
   _=_:=by
     rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith:-s.re-1 < -1) hu]
     ring_nf
lemma errorTail_eq_mellin {A:ℝ → ℂ} {u:ℝ} (hu:0≤ u) (s:ℂ) :
   errorTail A u s=mellin ((Ioi u).indicator A) (-s):=by
 rw [mellin]
 simp_rw [<-Set.indicator_smul]
 rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
 have he:Ioi u ∩ Ioi 0=Ioi u:=Set.inter_eq_left.mpr (λ t ht↦ hu.trans_lt ht)
 rw [he]
 unfold errorTail
 apply setIntegral_congr_fun measurableSet_Ioi
 intro t ht
 simp only [smul_eq_mul]
 rw [mul_comm]
 congr 2
 ring
lemma errorTail_differentiableAt {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0≤ D)
   (hA:Measurable A) (a3:∀ t,u < t → ‖A t‖≤ D) {s:ℂ} (hs:0 < s.re) :
   DifferentiableAt ℂ (errorTail A u) s:=by
 let B:=(Ioi u).indicator A
 have hm:Measurable B:=hA.indicator measurableSet_Ioi
 have hb:∀ t,‖B t‖≤ D:=by
   intro t
   by_cases ht:u < t
   · simpa [B,ht] using a3 t ht
   · simpa [B,ht] using hD
 have ku:LocallyIntegrableOn B (Ioi 0):=
   ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
     (.of_forall (λ t↦ (hb t).trans (le_abs_self D)))).locallyIntegrableOn _
 have ke:B =O[atTop] (λ t:ℝ↦ t^(-(0:ℝ))):=by
   refine isBigO_iff.mpr ⟨D,XY ?_⟩
   intro t
   simpa using hb t
 have mh:B =O[𝓝[>] 0] (λ t:ℝ↦ t^(-(-s.re-1))):=by
   refine isBigO_iff.mpr ⟨0,?_⟩
   filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
   simp [B,not_lt.mpr ht.le]
 have hd:=mellin_differentiableAt_of_isBigO_rpow ku ke
   (by simpa using hs:(-s).re < 0) mh (by simp:-s.re-1 < (-s).re)
 have he:errorTail A u=fun z=>mellin B (-z):=funext (errorTail_eq_mellin hu.le)
 rw [he]
 exact hd.comp s differentiableAt_id.neg
open Finset
lemma periodic_sum_norm_le {f:ℕ → ℂ} {q:ℕ} (hq:0 < q)
   (hp:∀ n,f (q+n)=f n) (hz:∑ n∈range q,f n=0)
   (hb:∀ n,‖f n‖≤1) (N:ℕ):‖∑ n∈range N,f n‖≤ q:=by
 induction N using Nat.strong_induction_on with
 | h N ih=>
   by_cases hN:N < q
   · calc
       _≤∑ n∈range N,‖f n‖:=QF _ _
       _≤∑ _n∈range N,(1:ℝ):=Qd (λ n _↦ hb n)
       _=N:=by simp
       _≤ q:=by exact_mod_cast hN.le
   · have he:q+(N-q)=N:=Xi (not_lt.mp hN)
     rw [<-he,sum_range_add,hz,zero_add]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
lemma char_sum_range_zero {q:ℕ} [NeZero q] {χ:ComplexChar q}
   (hχ:χ≠1):∑ n∈range q,χ (n:ZMod q)=0:=by
 rw [<-sum_univ_eq_sum_range]
 have he:=(ZMod.finEquiv q).toEquiv.sum_comp χ
 cases q with
 | zero=>exact (NeZero.ne 0 rfl).elim
 | succ q=>
   have hz:=he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
   change (∑ i:Fin (q+1),χ i)=0 at hz
   calc
     _=∑ i:Fin (q+1),χ (i:Fin (q+1)):=by
       apply sum_eq rfl
       intro i hi
       congr 1
       exact Fin.cast_val_eq_self i
     _=0:=hz
lemma char_sum_Icc_norm_le {q:ℕ} [NeZero q] {χ:ComplexChar q}
   (hχ:χ≠1) (N:ℕ):‖∑ n∈Icc 1 N,χ (n:ZMod q)‖≤ q+1:=by
 have hr:=periodic_sum_norm_le (NeZero.pos q)
   (f:=fun n=>χ (n:ZMod q)) (by intro n; simp)
   (char_sum_range_zero hχ) (λ n↦ χ.norm_le_one _) (N+1)
 have he:∑ n∈range (N+1),χ (n:ZMod q) =
     χ (0:ZMod q)+∑ n∈Icc 1 N,χ (n:ZMod q):=by
   rw [Nat.range_succ_eq_Icc_zero,<-Finset.insert_Icc_add_one_left_eq_Icc (zero_le N)]
   simp
 rw [he] at hr
 calc
   _=‖(χ (0:ZMod q)+∑ n∈Icc 1 N,χ (n:ZMod q))-χ 0‖:=by congr 1; ring
   _≤‖χ (0:ZMod q)+∑ n∈Icc 1 N,χ (n:ZMod q)‖+‖χ 0‖:=QL _ _
   _≤ q+1:=add_le_add hr (χ.norm_le_one _)
noncomputable def seriesError (f:ℕ → ℂ) (c:ℂ) (t:ℝ):ℂ:=
 (∑ n∈Icc 1 ⌊t⌋₊,f n)-c*t
lemma measurable_seriesError (f:ℕ → ℂ) (c:ℂ) :
   Measurable (seriesError f c):=by
 exact ((measurable_of_countable (λ N:ℕ↦ ∑ n∈Icc 1 N,f n)).comp
   Nat.measurable_floor).sub (measurable_const.mul Complex.continuous_ofReal.measurable)
noncomputable def regularSeries (f:ℕ → ℂ) (c:ℂ) (s:ℂ):ℂ:=
 c+s*errorTail (seriesError f c) 1 s
lemma regularSeries_differentiableAt {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0≤ D)
   (hb:∀ t,1 < t → ‖seriesError f c t‖≤ D) {s:ℂ} (hs:0 < s.re) :
   DifferentiableAt ℂ (regularSeries f c) s:=by
 exact (differentiableAt_const c).add (differentiableAt_id.mul
   (errorTail_differentiableAt zero_lt_one hD (measurable_seriesError f c) hb hs))
lemma regularSeries_eq_LSeries_sub {f:ℕ → ℂ} {c:ℂ} {D:ℝ}
   (hf:∀ n,‖f n‖≤1) (hD:0≤ D)
   (hb:∀ t,1 < t → ‖seriesError f c t‖≤ D) {s:ℂ} (hs:1 < s.re) :
   regularSeries f c s=LSeries f s-c/(s-1):=by
 have hO:(λ n↦ ∑ k∈Icc 1 n,‖f k‖) =O[atTop] (λ n↦ (n:ℝ)^(1:ℝ)):=by
   refine isBigO_iff.mpr ⟨1,.of_forall (λ n↦ ?_)⟩
   simp only [rpow_one,one_mul,norm_eq_abs]
   rw [Qi (sum_nonneg (λ _ _↦ norm_nonneg _))]
   calc
     _≤∑ _k∈Icc 1 n,(1:ℝ):=Qd (λ n _↦ hf n)
     _ ≤ |(n:ℝ)|:=by simp
 rw [LSeries_eq_mul_integral' f Qq hs hO]
 have dm:=errorTail_integrable zero_lt_one hD (measurable_seriesError f c) hb
   (zero_lt_one.trans hs)
 have hi:=integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one
 have he (t:ℝ) (ht:1 < t) :
     (∑ k∈Icc 1 ⌊t⌋₊,f k)*(t:ℂ)^(-(s+1)) =
     seriesError f c t*(t:ℂ)^(-(s+1))+c*(t:ℂ)^(-s):=by
   have k6:(t:ℂ)≠0:=by exact_mod_cast (zero_lt_one.trans ht).ne'
   have ak:(t:ℂ)*(t:ℂ)^(-(s+1))=(t:ℂ)^(-s):=by
     nth_rw 1 [<-cpow_one (t:ℂ)]
     rw [<-cpow_add _ _ k6]
     congr 1
     ring
   dsimp [seriesError]
   rw [sub_mul,mul_assoc c,ak]
   ring
 have i4:s-1≠0:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
 have hv:∫ t in Ioi (1:ℝ),(t:ℂ)^(-s)=1/(s-1):=by
   rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one]
   simp only [ofReal_one,one_cpow]
   have he:-s+1 = -(s-1):=by ring
   rw [he,neg_div_neg_eq]
 rw [setIntegral_congr_fun measurableSet_Ioi he,
   integral_add dm (hi.const_mul c),integral_const_mul,hv]
 dsimp [regularSeries,errorTail]
 field_simp [i4]
 ring
lemma sum_Icc_zero_eq {f:ℕ → ℂ} (hf:f 0=0) (N:ℕ) :
   ∑ k∈Icc 0 N,f k=∑ k∈Icc 1 N,f k:=by
 rw [<-Finset.insert_Icc_add_one_left_eq_Icc (zero_le N)]
 simp [hf]
lemma weighted_sum_abel {f:ℕ → ℂ} (hf:f 0=0) {N:ℕ} (hN:1≤ N)
   {s:ℂ} (hs:0 < s.re) :
   ∑ n∈Icc 1 N,f n*(n:ℂ)^(-s) =
     (∑ n∈Icc 1 N,f n)*(N:ℂ)^(-s) +
       s*∫ t in (1:ℝ)..N,(∑ n∈Icc 1 ⌊t⌋₊,f n)*(t:ℂ)^(-(s+1)):=by
 have g7:(1:ℝ)≤ N:=by exact_mod_cast hN
 have i4:s≠0:=Complex.ne_zero_of_re_pos hs
 have hd (t:ℝ) (ht:t∈Set.Icc 1 (N:ℝ)) :
     HasDerivAt (λ t:ℝ↦ (t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-(s+1))) t:=by
   rw [show -(s+1) = -s-1 by ring]
   exact hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le ht.1).ne') (neg_ne_zero.mpr i4)
 have gr:ContinuousOn (λ t:ℝ↦ (-s)*(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)):=by
   intro t ht
   exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
     (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt
 have hi:IntegrableOn (deriv (λ t:ℝ↦ (t:ℂ)^(-s))) (Set.Icc 1 (N:ℝ)):=
   gr.integrableOn_Icc.congr_fun (λ t ht↦ (hd t ht).deriv.symm) measurableSet_Icc
 have ha:=sum_mul_eq_sub_sub_integral_mul' f hN (λ t ht↦ (hd t (by simpa using ht)).differentiableAt) (by simpa using hi)
 have he:(insert 1 (finIoc 1 N):Finset ℕ)=finIcc 1 N:=by
   ext k
   simp only [Finset.mem_insert,Finset.mem_Ioc,Finset.mem_Icc]
   omega
 have hint:(∫ t in Set.Ioc (1:ℝ) (N:ℝ),
     deriv (λ t:ℝ↦ (t:ℂ)^(-s)) t*∑ k∈Icc 0 ⌊t⌋₊,f k) =
     (-s)*∫ t in (1:ℝ)..N,(∑ k∈Icc 1 ⌊t⌋₊,f k)*(t:ℂ)^(-(s+1)):=by
   rw [intervalIntegral.integral_of_le g7,<-integral_const_mul]
   apply setIntegral_congr_fun measurableSet_Ioc
   intro t ht
   dsimp only
   rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,sum_Icc_zero_eq hf]
   ring
 simp only [cast_one,ofReal_nat,Complex.ofReal_one] at ha
 rw [hint] at ha
 simp only [one_cpow,one_mul,sum_Icc_zero_eq hf,Finset.Icc_self,Xk] at ha
 conv_lhs=>rw [<-he,Xx (by simp)]
 simp only [cast_one,one_cpow,mul_one]
 simp_rw [mul_comm (f _) ((_:ℂ)^(-s))]
 rw [ha]
 ring
lemma cpow_sub_eq_mul_intervalIntegral {N:ℝ} (hN:1≤ N) (s:ℂ) :
   (N:ℂ)^(1-s)-1=(1-s)*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
 by_cases hs:s=1
 · subst s
   simp
 · have hn:(0:ℝ) ∉ Set.uIcc 1 N:=by rw [uIcc_of_le hN]; simp
   rw [integral_cpow (.inr ⟨by simpa using hs,hn⟩)]
   simp only [Complex.ofReal_one,one_cpow]
   have he:-s+1=1-s:=by ring
   rw [he]
   field_simp
lemma regularSeries_cutoff {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hf:f 0=0)
   (hD:0≤ D) (hb:∀ t,1 < t → ‖seriesError f c t‖≤ D)
   {N:ℕ} (hN:1≤ N) {s:ℂ} (hs:0 < s.re) :
   regularSeries f c s=(∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)) -
     seriesError f c N*(N:ℂ)^(-s) +
     s*errorTail (seriesError f c) N s -
     c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
 have g7:(1:ℝ)≤ N:=by exact_mod_cast hN
 have c7:(N:ℂ)≠0:=by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
 have hi:=errorTail_integrable zero_lt_one hD (measurable_seriesError f c) hb hs
 have d1:=intervalIntegral.integral_Ioi_sub_Ioi hi g7
 have hp:∀ t∈Set.Icc (1:ℝ) (N:ℝ),
     (t:ℂ)*(t:ℂ)^(-(s+1))=(t:ℂ)^(-s):=by
   intro t ht
   have k6:(t:ℂ)≠0:=by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
   nth_rw 1 [<-cpow_one (t:ℂ)]
   rw [<-cpow_add _ _ k6]
   congr 1
   ring
 have q0:IntervalIntegrable (λ t:ℝ↦ (t:ℂ)^(-s)) volume 1 N:=
   intervalIntegral.intervalIntegrable_cpow (.inr (by rw [uIcc_of_le g7]; simp))
 have dm:IntervalIntegrable (λ t:ℝ↦ seriesError f c t*(t:ℂ)^(-(s+1))) volume 1 N:=
   (intervalIntegrable_iff_integrableOn_Ioc_of_le g7).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
 have hint:(∫ t in (1:ℝ)..N,(∑ n∈Icc 1 ⌊t⌋₊,f n)*(t:ℂ)^(-(s+1))) =
     (∫ t in (1:ℝ)..N,seriesError f c t*(t:ℂ)^(-(s+1))) +
       c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
   rw [<-intervalIntegral.integral_const_mul,<-intervalIntegral.integral_add dm (q0.const_mul c)]
   apply intervalIntegral.integral_congr
   intro t ht
   rw [uIcc_of_le g7] at ht
   dsimp [seriesError]
   rw [sub_mul,mul_assoc c,hp t ht]
   ring
 have b5:=weighted_sum_abel hf hN hs
 rw [hint,<-d1] at b5
 have a7:(N:ℂ)*(N:ℂ)^(-s)=(N:ℂ)^(1-s):=by
   nth_rw 1 [<-cpow_one (N:ℂ)]
   rw [<-cpow_add _ _ c7]
   congr 1
 have hc:=cpow_sub_eq_mul_intervalIntegral g7 s
 simp only [ofReal_nat] at hc
 dsimp [regularSeries,errorTail]
 rw [b5]
 simp only [seriesError,floor_natCast,ofReal_nat]
 rw [sub_mul,mul_assoc c,a7,sub_eq_iff_eq_add.mp hc]
 ring
lemma sum_cpow_norm_le {f:ℕ → ℂ} (hf:∀ n,‖f n‖≤1) {ε:ℝ} (hε:0 < ε)
   {s:ℂ} (hs:1-ε≤ s.re) {N:ℕ} (_hN:1≤ N) :
   ‖∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)‖ ≤
     (∑' n:ℕ,(n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):=by
 have fp:Summable (λ n:ℕ↦ (n:ℝ)^(-1-ε)):=
   XF.mpr (by linarith)
 calc
   _≤∑ n∈Icc 1 N,‖f n*(n:ℂ)^(-s)‖:=QF _ _
   _≤∑ n∈Icc 1 N,(n:ℝ)^(-1-ε)*(N:ℝ)^(2*ε):=by
     apply Qd
     intro n hn
     have n4:(1:ℝ)≤ n:=by exact_mod_cast (mem_Icc.mp hn).1
     have pn:(n:ℝ)≤ N:=by exact_mod_cast (mem_Icc.mp hn).2
     have c7:=zero_lt_one.trans_le n4
     rw [norm_mul]
     have kq:(n:ℂ)=((n:ℝ):ℂ):=by simp
     rw [kq,Qx c7,Complex.neg_re]
     calc
       _≤(n:ℝ)^(-s.re):=by
         simpa using Qb (hf n) (Qp c7.le (-s.re))
       _≤(n:ℝ)^(-1+ε):=rpow_mono_exp n4 (by linarith)
       _=(n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε):=by rw [<-rpow_add c7]; congr 1; ring
       _≤_:=Qa (rpow_le_rpow c7.le pn (by positivity))
         (Qp c7.le _)
   _=(∑ n∈Icc 1 N,(n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):=by rw [Z1]
   _≤_:=Qb (fp.sum_le_tsum _ (λ n _↦ Qp n.cast_nonneg _))
     (Qp N.cast_nonneg _)
lemma norm_intervalIntegral_cpow_le {ε N:ℝ} (hε:0 < ε) (hN:1≤ N)
   {s:ℂ} (hs:1-ε≤ s.re) :
   ‖∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖≤ N^ε/ε:=by
 have hn:(0:ℝ) ∉ Set.uIcc 1 N:=by rw [uIcc_of_le hN]; simp
 calc
   _≤∫ t in (1:ℝ)..N,t^(-1+ε):=by
     apply intervalIntegral.norm_integral_le_of_norm_le hN
       (.of_forall (λ t ht↦ ?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
     rw [Qx (zero_lt_one.trans ht.1),Complex.neg_re]
     exact rpow_mono_exp ht.1.le (by linarith)
   _=(N^ε-1)/ε:=by
     rw [integral_rpow (.inl (by linarith:-1 < -1+ε))]
     have he:-1+ε+1=ε:=by ring
     simp [he]
   _≤_:=Qh (by linarith) hε.le
lemma regularSeries_norm_cutoff {f:ℕ → ℂ} {c:ℂ} {D ε:ℝ}
   (x4:f 0=0) (hf:∀ n,‖f n‖≤1) (hc:‖c‖≤1) (hD:0≤ D)
   (hb:∀ t,1≤ t → ‖seriesError f c t‖≤ D)
   (hε:0 < ε) (c0:ε≤1/2) {N:ℕ} (hN:1≤ N) {s:ℂ}
   (hs:1-ε≤ s.re) (vl:D*(1+‖s‖)≤ N) :
   ‖regularSeries f c s‖≤((∑' n:ℕ,(n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε):=by
 have g7:(1:ℝ)≤ N:=by exact_mod_cast hN
 have t0:=zero_lt_one.trans_le g7
 have i4:0 < s.re:=by linarith
 have g4:1/2≤ s.re:=by linarith
 have d1:=errorTail_norm_le t0 hD (measurable_seriesError f c)
   (λ t ht↦ hb t (g7.trans ht.le)) i4
 have x9:‖seriesError f c N*(N:ℂ)^(-s)‖≤ D*(N:ℝ)^(-s.re):=by
   rw [norm_mul,<-ofReal_nat N,Qx t0,Complex.neg_re]
   exact Qb (hb _ g7) (Qp t0.le _)
 have b4:‖seriesError     f c N*(N:ℂ)^(-s)‖ +
     ‖s*errorTail (seriesError f c) N s‖≤2*(N:ℝ)^ε:=by
   have ht:D*(N:ℝ)^(-s.re)/s.re≤2*D*(N:ℝ)^(-s.re):=by
     apply (div_le_iff₀ i4).mpr
     have hn:=Qp t0.le (-s.re)
     nlinarith [Qe hD hn,Qe (Qe hD hn) (QN.mpr g4)]
   have he:(N:ℝ)*(N:ℝ)^(-s.re)≤(N:ℝ)^ε:=by
     nth_rw 1 [<-rpow_one (N:ℝ)]
     rw [<-rpow_add t0]
     apply rpow_mono_exp g7
     linarith
   calc
     _≤ D*(N:ℝ)^(-s.re)+‖s‖*(2*D*(N:ℝ)^(-s.re)):=by
       nth_rw 2 [norm_mul]
       exact add_le_add x9 (Qa (d1.trans ht) (norm_nonneg s))
     _≤2*(N:ℝ)*(N:ℝ)^(-s.re):=by
       have i7:D+2*‖s‖*D≤2*(N:ℝ):=by nlinarith
       nlinarith [Qe (QN.mpr i7) (Qp t0.le (-s.re))]
     _≤_:=by nlinarith [he]
 have hi:‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖≤(N:ℝ)^ε/ε:=by
   rw [norm_mul]
   exact (Qb hc (norm_nonneg _)).trans (by
     simpa using norm_intervalIntegral_cpow_le hε g7 hs)
 have hp:(N:ℝ)^ε≤(N:ℝ)^(2*ε):=rpow_mono_exp g7 (by linarith)
 rw [regularSeries_cutoff x4 hD (λ t ht↦ hb t ht.le) hN i4]
 calc
   _≤‖∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)‖ +
       (‖seriesError f c N*(N:ℂ)^(-s)‖ +
       ‖s*errorTail (seriesError f c) N s‖) +
       ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=by
     calc
       _≤‖(∑ n∈Icc 1 N,f n*(n:ℂ)^(-s))-seriesError f c N*(N:ℂ)^(-s) +
            s*errorTail (seriesError f c) N s‖ +
            ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=QL _ _
       _≤(‖(∑ n∈Icc 1 N,f n*(n:ℂ)^(-s))-seriesError f c N*(N:ℂ)^(-s)‖ +
            ‖s*errorTail (seriesError f c) N s‖) +
            ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=add_le_add (Qs _ _) le_rfl
       _≤_:=by
         have d4:=QL (∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)) (seriesError f c N*(N:ℂ)^(-s))
         linarith
   _≤((∑' n:ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
     2*(N:ℝ)^ε+(N:ℝ)^ε/ε:=add_le_add (add_le_add (sum_cpow_norm_le hf hε hs hN) b4) hi
   _≤((∑' n:ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
     2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε:=by
       linarith [Qh hp hε.le]
   _=_:=by ring
lemma regularSeries_norm_small_power {ε:ℝ} (hε:0 < ε) (c0:ε≤1/2) :
   ∃ K:ℝ,0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
     f 0=0 → (∀ n,‖f n‖≤1) → ‖c‖≤1 → 0≤ D →
     (∀ t,1≤ t → ‖seriesError f c t‖≤ D) →
     ∀ s:ℂ,1-ε≤ s.re →
     ‖regularSeries f c s‖≤ K*((D+1)*(‖s‖+2))^(2*ε):=by
 let K₀:=(∑' n:ℕ,(n:ℝ)^(-1-ε))+2+1/ε
 have n9:0 < K₀:=by
   have ht:0≤∑' n:ℕ,(n:ℝ)^(-1-ε):=tsum_nonneg (λ n↦ Qp n.cast_nonneg _)
   dsimp [K₀]
   positivity
 refine ⟨K₀*2^(2*ε),by positivity,?_⟩
 intro f c D x4 hf hc hD hb s hs
 let B:=(D+1)*(‖s‖+2)
 have hB:1≤ B:=by dsimp [B]; nlinarith [norm_nonneg s]
 let N:=⌈B⌉₊
 have jx:B≤(N:ℝ):=Xu B
 have hN:1≤ N:=by exact_mod_cast (hB.trans jx)
 have sh:(N:ℝ)≤2*B:=by
   have:=Xa (zero_lt_one.trans_le hB).le
   change (N:ℝ) < B+1 at this
   linarith
 have m9:=regularSeries_norm_cutoff x4 hf hc hD hb hε c0 hN hs
   (show D*(1+‖s‖)≤(N:ℝ) from (by dsimp [B] at jx; nlinarith [norm_nonneg s]))
 calc
   _≤ K₀*(N:ℝ)^(2*ε):=m9
   _≤ K₀*(2*B)^(2*ε):=Qa
     (rpow_le_rpow N.cast_nonneg sh (by positivity)) n9.le
   _=_:=by rw [mul_rpow (by norm_num) (by linarith:0≤ B)]; ring
def posCoeffs (f:ℕ → ℂ) (n:ℕ):ℂ:=if n=0 then 0 else f n
lemma posCoeffs_zero (f:ℕ → ℂ):posCoeffs f 0=0:=by simp [posCoeffs]
lemma posCoeffs_norm_le {f:ℕ → ℂ} (hf:∀ n,‖f n‖≤1) (n:ℕ) :
   ‖posCoeffs f n‖≤1:=by
 by_cases hn:n=0 <;> simp [posCoeffs,hn,hf]
lemma sum_posCoeffs (f:ℕ → ℂ) (N:ℕ) :
   ∑ n∈Icc 1 N,posCoeffs f n=∑ n∈Icc 1 N,f n:=by
 apply sum_congr rfl
 intro n hn
 simp [posCoeffs,show n≠0 from Nat.ne_of_gt (mem_Icc.mp hn).1]
lemma LSeries_posCoeffs (f:ℕ → ℂ) (s:ℂ) :
   LSeries (posCoeffs f) s=LSeries f s:=by
 apply LSeries_congr
 intro n hn
 simp [posCoeffs,hn]
lemma discrepancy_character_bound {q:ℕ} [NeZero q] {χ:ComplexChar q}
   (hχ:χ≠1) (t:ℝ) :
   ‖seriesError (posCoeffs (λ n↦ χ (n:ZMod q))) 0 t‖≤ q+1:=by
 simpa [seriesError,sum_posCoeffs] using char_sum_Icc_norm_le hχ ⌊t⌋₊
lemma discrepancy_constant_bound {t:ℝ} (ht:1≤ t) :
   ‖seriesError (posCoeffs (λ _↦ 1)) 1 t‖≤1:=by
 simp only [seriesError,sum_posCoeffs,Finset.sum_const,nsmul_eq_mul,
   mul_one,Nat.card_Icc,Nat.add_sub_cancel,one_mul]
 rw [<-ofReal_nat,<-ofReal_sub,norm_real,norm_eq_abs]
 have k6:=(show (0:ℝ)≤ t by linarith)
 rw [abs_of_nonpos (sub_nonpos.mpr (Q6 k6))]
 have:=Qy t
 linarith
lemma regularSeries_character_eq {q:ℕ} [NeZero q] {χ:ComplexChar q}
   (hχ:χ≠1) {s:ℂ} (hs:0 < s.re) :
   regularSeries (posCoeffs (λ n↦ χ (n:ZMod q))) 0 s=χ.LFunction s:=by
 let f:=posCoeffs (λ n↦ χ (n:ZMod q))
 have g5:AnalyticOnNhd ℂ (regularSeries f 0) {s:ℂ | 0 < s.re}:=by
   apply DifferentiableOn.analyticOnNhd ?_ (Q7.isOpen_preimage _ isOpen_Ioi)
   intro s hs
   exact (regularSeries_differentiableAt (by positivity:(0:ℝ)≤ q+1)
     (λ t _↦ discrepancy_character_bound hχ t) hs).differentiableWithinAt
 have hL:AnalyticOnNhd ℂ χ.LFunction {s:ℂ | 0 < s.re}:=
   λ s _↦ (diffL hχ).analyticAt s
 have he:regularSeries f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction:=by
   filter_upwards [(Q7.tendsto (2:ℂ)).eventually (Z9 (by norm_num:(1:ℝ) < (2:ℂ).re))] with z hz
   rw [regularSeries_eq_LSeries_sub (posCoeffs_norm_le (λ n↦ χ.norm_le_one _))
     (by positivity:(0:ℝ)≤ q+1) (λ t _↦ discrepancy_character_bound hχ t) hz]
   simp only [zero_div,sub_zero]
   rw [LSeries_posCoeffs,LFunction_eq_LSeries χ hz]
 exact g5.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ)∈{s:ℂ | 0<s.re} by norm_num) he hs
lemma LFunction_norm_small_power {ε:ℝ} (hε:0 < ε) (c0:ε≤1/2) :
   ∃ K:ℝ,0 < K ∧ ∀ (q:ℕ) [NeZero q] (χ:ComplexChar q),χ≠1 →
     ∀ s:ℂ,1-ε≤ s.re →
     ‖χ.LFunction s‖≤ K*((q+2)*(‖s‖+2))^(2*ε):=by
 obtain ⟨K,hK,h⟩:=regularSeries_norm_small_power hε c0
 refine ⟨K,hK,λ q _ χ hχ s hs↦ ?_⟩
 have he:=h _ 0 (q+1) (posCoeffs_zero _) (posCoeffs_norm_le (λ n↦ χ.norm_le_one _))
   (by simp) (by positivity) (λ t _↦ discrepancy_character_bound hχ t) s hs
 rw [regularSeries_character_eq hχ (by linarith)] at he
 convert he using 1
 congr 3
 ring
lemma regularSeries_deriv_norm_small_power {ε:ℝ} (hε:0 < ε) (c0:ε≤1/2) :
   ∃ K:ℝ,0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
     f 0=0 → (∀ n,‖f n‖≤1) → ‖c‖≤1 → 0≤ D →
     (∀ t,1≤ t → ‖seriesError f c t‖≤ D) →
     ∀ s:ℂ,1-ε/2≤ s.re →
     ‖deriv (regularSeries f c) s‖≤ K*((D+1)*(‖s‖+2))^(2*ε):=by
 obtain ⟨K,hK,h⟩:=regularSeries_norm_small_power hε c0
 refine ⟨K*2^(2*ε)/(ε/2),by positivity,?_⟩
 intro f c D x4 hf hc hD hb s hs
 have ip:0 < ε/2:=by positivity
 have i5 (z:ℂ) (hz:dist z s≤ ε/2):1-ε≤ z.re:=by
   have hd:=QO (s-z)
   rw [sub_re,<-dist_eq_norm,dist_comm] at hd
   linarith
 have hd:DiffContOnCl ℂ (regularSeries f c) (ball s (ε/2)):=by
   apply DifferentiableOn.diffContOnCl
   rw [Xe _ ip.ne']
   intro z hz
   exact (regularSeries_differentiableAt hD (λ t ht↦ hb t ht.le) (by
     have:=i5 z (Metric.mem_closedBall.mp hz)
     linarith)).differentiableWithinAt
 have mi   (z:ℂ) (hz:z∈sphere s (ε/2)) :
     ‖regularSeries f c z‖≤ K*2^(2*ε)*((D+1)*(‖s‖+2))^(2*ε):=by
   have e3:=Metric.mem_sphere.mp hz
   have nn:=i5 z e3.le
   have a4:‖z‖+2≤2*(‖s‖+2):=by
     have:‖z‖≤ dist z s+‖s‖:=by simpa [dist_eq_norm] using Qs (z-s) s
     rw [e3] at this
     nlinarith [norm_nonneg s]
   calc
     _≤ K*((D+1)*(‖z‖+2))^(2*ε):=h f c D x4 hf hc hD hb z nn
     _≤ K*(2*((D+1)*(‖s‖+2)))^(2*ε):=Qa
       (rpow_le_rpow (by positivity) (by nlinarith) (by positivity)) hK.le
     _=_:=by rw [mul_rpow (by positivity) (by positivity)]; ring
 have q6:=Z5 ip hd mi
 convert q6 using 1
 ring
end
-- TaylorBounds
section
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
open Finset
open Complex Filter Topology Finset
lemma power_series_tail_bound {a:ℕ → ℝ} {M r z:ℝ} (_hM:0≤ M)
   (hr:0 < r) (hz:0≤ z) (u8:z < r)
   (hb:∀ n,|a n| ≤ M/r^n) (N:ℕ) :
   |∑' n:ℕ,a (n+N)*z^(n+N)| ≤ M*(z/r)^N/(1-z/r):=by
 have hρ:0≤ z/r:=Q3 hz hr.le
 have r6:z/r < 1:=(Wo hr).mpr u8
 have hg:=(Xt hρ r6).mul_left (M*(z/r)^N)
 have a3 (n:ℕ):‖a (n+N)*z^(n+N)‖≤(M*(z/r)^N)*(z/r)^n:=by
   rw [norm_eq_abs,abs_mul,Qi (Q8 hz _)]
   calc
     _≤(M/r^(n+N))*z^(n+N):=Qb (hb _) (Q8 hz _)
     _=M*(z/r)^(n+N):=by rw [div_pow]; ring
     _=_:=by rw [pow_add]; ring
 have hn:=hg.of_nonneg_of_le (λ n↦ norm_nonneg _) a3
 calc
   _=‖∑' n:ℕ,a (n+N)*z^(n+N)‖:=(norm_eq_abs _).symm
   _≤∑' n:ℕ,‖a (n+N)*z^(n+N)‖:=XD hn
   _≤∑' n:ℕ,(M*(z/r)^N)*(z/r)^n:=hn.tsum_le_tsum a3 hg
   _=_:=by rw [tsum_mul_left,tsum_geometric_of_lt_one hρ r6]; rfl
lemma residue_lower_bound_of_taylor {a:ℕ → ℝ} {R M r z:ℝ} {N:ℕ}
   (hM:0≤ M) (hr:0 < r) (hz:1 < z) (u8:z < r)
   (hb:∀ n,|a n| ≤ M/r^n) (r0:1-R≤ a 0)
   (ha:∀ n,-R≤ a n) (hN:1≤ N)
   (v0:(∑' n:ℕ,a n*z^n)≤ R/(z-1))
   (d1:M*(z/r)^N/(1-z/r)≤1/2) :
   (z-1)/2≤ R*z^N:=by
 have m1:∀ n,(if n=0 then 1 else (0:ℝ))-R*z^n≤ a n*z^n:=by
   intro n
   by_cases hn:n=0
   · simpa [hn] using r0
   · simp only [hn,↓reduceIte,zero_sub]
     nlinarith [Qb (ha n) (Q8 (zero_lt_one.trans hz).le n)]
 have a8:=Qd (s:=range N) (λ n _↦ m1 n)
 have a9:(∑ n∈range N,if n=0 then 1 else (0:ℝ))=1:=by
   simp [show 0 < N by omega]
 rw [sum_sub_distrib,a9,<-QC] at a8
 have p1:=power_series_tail_bound hM hr (zero_lt_one.trans hz).le u8 hb N
 have ht:-(1/2:ℝ)≤∑' n:ℕ,a (n+N)*z^(n+N):=by
   have:=(Zk.mp (p1.trans d1)).1
   linarith
 have hs:Summable (λ n:ℕ↦ a n*z^n):=by
   have hρ:0≤ z/r:=by positivity
   have r6:z/r < 1:=(Wo hr).mpr u8
   apply ((Xt hρ r6).mul_left M).of_norm_bounded
   intro n
   rw [norm_eq_abs,abs_mul,Qi (Q8 (zero_lt_one.trans hz).le _)]
   calc
     _≤(M/r^n)*z^n:=Qb (hb _) (Q8 (zero_lt_one.trans hz).le _)
     _=M*(z/r)^n:=by rw [Zx,div_pow]; ring
 have s6:=hs.sum_add_tsum_nat_add N
 have hm:1/2≤ R/(z-1)+R*(∑ n∈range N,z^n):=by linarith
 have d6:=geom_sum_mul z N
 have hv:=(le_div_iff₀ (sub_pos.mpr hz)).mp
   (show (1/2:ℝ)≤(R+R*(∑ n∈range N,z^n)*(z-1))/(z-1) from by
     rw [add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hz).ne']
     exact hm)
 have x0:R+R*(∑ n∈range N,z^n)*(z-1)=R*z^N:=by
   rw [mul_assoc R,d6]
   ring
 rw [x0] at hv
 linarith
noncomputable def signedCoeff (H:ℂ → ℂ) (n:ℕ):ℝ:=
 (((-1:ℂ)^n)*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re
lemma signedCoeff_hasSum {H:ℂ → ℂ} {r z:ℝ}
   (hf:DifferentiableOn ℂ H (ball 2 r)) (hz:|z| < r) :
   HasSum (λ n↦ signedCoeff H n*z^n) (H ((2-z:ℝ):ℂ)).re:=by
 have f0:((2-z:ℝ):ℂ)∈ball (2:ℂ) r:=by
   rw [Metric.mem_ball,dist_eq_norm]
   have he:((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ):=by push_cast; ring
   simpa [he,norm_real,norm_eq_abs] using hz
 have hs:=(Complex.hasSum_taylorSeries_on_ball hf f0).map Complex.reCLM Q7
 change HasSum (λ n↦ ((n.factorial:ℂ)⁻¹ *
   ((((2-z:ℝ):ℂ)-2)^n*iteratedDeriv n H 2)).re) (H ((2-z:ℝ):ℂ)).re at hs
 convert hs using 1
 funext n
 dsimp [signedCoeff]
 have he:((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ):=by push_cast; ring
 rw [he,show (-(z:ℂ))^n=(-1:ℂ)^n*(z:ℂ)^n by rw [<-mul_pow]; congr 1; ring]
 have e8:(n.factorial:ℂ)⁻¹*((-1:ℂ)^n*(z:ℂ)^n*iteratedDeriv n H 2) =
     ((-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2)*(z:ℂ)^n:=by ring
 rw [e8]
 simp only [<-Complex.ofReal_pow,mul_re,ofReal_re,ofReal_im,
   mul_zero,sub_zero]
lemma signedCoeff_norm_bound {H:ℂ → ℂ} {r M:ℝ} (hr:0 < r)
   (hf:DiffContOnCl ℂ H (ball 2 r))
   (hb:∀ s∈sphere 2 r,‖H s‖≤ M) (n:ℕ) :
   |signedCoeff H n| ≤ M/r^n:=by
 have q6:=Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
 have te:(n.factorial:ℝ)≠0:=by positivity
 calc
   _≤‖(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2‖:=Complex.abs_re_le_norm _
   _=(n.factorial:ℝ)⁻¹*‖iteratedDeriv n H 2‖:=by simp [norm_pow]
   _≤(n.factorial:ℝ)⁻¹*((n.factorial:ℝ)*M/r^n):=by gcongr
   _=_:=by field_simp
lemma signedCoeff_pole (R:ℝ) (n:ℕ) :
   signedCoeff (λ s:ℂ↦ (R:ℂ)/(s-1)) n=R:=by
 unfold signedCoeff
 simp only [div_eq_mul_inv,iteratedDeriv_const_mul_field]
 have hi:iteratedDeriv n (λ s:ℂ↦ (s-1)⁻¹) 2=(-1:ℂ)^n*n.factorial:=by
   rw [iteratedDeriv_eq_iterate]
   simpa only [one_mul,one_pow,show (2:ℂ)-1=1 by norm_num,one_zpow,mul_one] using
     congrFun (iter_deriv_inv_linear_sub n (1:ℂ) 1) 2
 rw [hi]
 have hf:(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
 have hp:(-1:ℂ)^n*(-1:ℂ)^n=1:=by rw [<-mul_pow]; simp
 have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*((R:ℂ)*((-1:ℂ)^n*n.factorial))=R:=by
   calc
     _=((-1:ℂ)^n*(-1:ℂ)^n)*(R:ℂ)*((n.factorial:ℂ)⁻¹*n.factorial):=by ring
     _=_:=by rw [hp,inv_mul_cancel₀ hf]; ring
 rw [he,ofReal_re]
lemma signedCoeff_sub {F G:ℂ → ℂ} (hF:AnalyticAt ℂ F 2)
   (hG:AnalyticAt ℂ G 2) (n:ℕ) :
   signedCoeff (λ s↦ F s-G s) n=signedCoeff F n-signedCoeff G n:=by
 unfold signedCoeff
 have hd:=iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
 change iteratedDeriv n (λ s↦ F s-G s) 2=_ at hd
 rw [hd,mul_sub,sub_re]
open scoped ComplexOrder in
lemma signedCoeff_LSeries_nonneg {a:ℕ → ℂ} (ha:∀ n,0≤ a n)
   (hc:LSeries.abscissaOfAbsConv a < (2:ℝ)) (n:ℕ) :
   0≤ signedCoeff (LSeries a) n:=by
 have h:=LSeries.iteratedDeriv_alternating ha hc n
 have hf:(0:ℝ)≤(n.factorial:ℝ)⁻¹:=by positivity
 have hr:=(Complex.nonneg_iff.mp h).1
 unfold signedCoeff
 have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n (LSeries a) 2 =
     (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*iteratedDeriv n (LSeries a) 2):=by ring
 rw [he]
 simpa using Qe hf hr
open scoped ComplexOrder in
lemma LSeries_two_re_ge_one {a:ℕ → ℂ} (ha:∀ n,0≤ a n)
   (y0:1≤ a 1) (hc:LSeries.abscissaOfAbsConv a < (2:ℝ)) :
   1≤(LSeries a 2).re:=by
 have hs:LSeriesSummable a 2:=LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
 have hl:=hs.le_tsum 1 (λ n _↦ LSeries.term_nonneg (ha n) 2)
 have f3:LSeries.term a 2 1=a 1:=by simp
 rw [f3] at hl
 exact (Complex.le_def.mp (y0.trans hl)).1
open scoped ComplexOrder in
lemma signedCoeff_regular_nonneg {H:ℂ → ℂ} {a:ℕ → ℂ} {R:ℝ}
   (ha:∀ n,0≤ a n) (y0:1≤ a 1)
   (hc:LSeries.abscissaOfAbsConv a < (2:ℝ))
   (he:H =ᶠ[𝓝 (2:ℂ)] λ s↦ LSeries a s-(R:ℂ)/(s-1)) :
   1-R≤(H 2).re ∧ ∀ n,-R≤ signedCoeff H n:=by
 have hL:AnalyticAt ℂ (LSeries a) 2:=LSeries_analyticOnNhd a 2 (by simpa using hc)
 have hP:AnalyticAt ℂ (λ s:ℂ↦ (R:ℂ)/(s-1)) 2:=
   analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
 constructor
 · rw [he.self_of_nhds]
   have h:=LSeries_two_re_ge_one ha y0 hc
   simp only [show (2:ℂ)-1=1 by norm_num,div_one,sub_re,ofReal_re]
   linarith
 · intro n
   unfold signedCoeff
   rw [he.iteratedDeriv_eq]
   change -R≤ signedCoeff (λ s↦ LSeries a s-(R:ℂ)/(s-1)) n
   rw [signedCoeff_sub hL hP,signedCoeff_pole]
   linarith [signedCoeff_LSeries_nonneg ha hc n]
lemma residue_polynomial_lower {a:ℕ → ℝ} {R A Q z ε:ℝ}
   (hA:0≤ A) (hQ:2≤ Q) (jt:12*A≤ Q)
   (hz:1 < z) (n0:z≤5/4) (ua:60*(z-1)≤ ε)
   (hb:∀ n,|a n| ≤ (A*Q^4)/(3/2)^n)
   (r0:1-R≤ a 0) (ha:∀ n,-R≤ a n)
   (hv:(∑' n:ℕ,a n*z^n)≤ R/(z-1)) :
   ((z-1)/(2*z))*Q^(-ε)≤ R:=by
 have i8:0 < Q:=by linarith
 have et:1≤ Q:=by linarith
 have gg:0 < rlog Q:=log_pos (by linarith)
 have r8:0 < z:=by linarith
 have gd:0 < rlog z:=log_pos hz
 let N:ℕ:=⌈60*rlog Q⌉₊
 have mq:60*rlog Q≤(N:ℝ):=Xu _
 have mr:(N:ℝ) < 60*rlog Q+1:=Xa (by positivity)
 have hN:1≤ N:=by
   have:0 < (N:ℝ):=lt_of_lt_of_le (by positivity) mq
   exact_mod_cast (show 1≤ N from Zl.mpr (by exact_mod_cast this.ne'))
 have hρ:0≤ z/(3/2):=by positivity
 have r6:z/(3/2)≤5/6:=by linarith
 have gc:rlog (5/6:ℝ) ≤ -(1/6:ℝ):=by
   have:=X0 (by norm_num:(0:ℝ) < 5/6)
   linarith
 have dy:(z/(3/2))^N≤     Q^(-10:ℝ):=by
   calc
     _≤(5/6:ℝ)^N:=pow_le_pow_left₀ hρ r6 N
     _=Real.exp (rlog (5/6:ℝ)*(N:ℝ)):=by
       rw [<-rpow_natCast,Z6 (by norm_num:(0:ℝ) < 5/6)]
     _≤ Real.exp (rlog Q*(-10)):=by
       apply ZQ.mpr
       have si:(0:ℝ)≤ N:=Qf N
       nlinarith [Qb gc si]
     _=_:=(Z6 i8 _).symm
 have d1:(A*Q^4)*(z/(3/2))^N/(1-z/(3/2))≤1/2:=by
   have b6:0 < 1-z/(3/2):=by linarith
   have a7:Q^4*Q^(-10:ℝ)≤   Q⁻¹:=by
     calc
       _=Q^(-6:ℝ):=by
         rw [<-rpow_natCast,<-rpow_add i8]
         norm_num
       _≤ Q^(-1:ℝ):=rpow_mono_exp et (by norm_num)
       _=Q⁻¹:=Wz Q
   have hp:(A*Q^4)*(z/(3/2))^N≤ A/Q:=by
     calc
       _≤(A*Q^4)*Q^(-10:ℝ):=Qa dy (by positivity)
       _≤ A*Q⁻¹:=by rw [mul_assoc]; exact Qa a7 hA
       _=_:=by rw [div_eq_mul_inv]
   have vu:A/Q≤1/12:=(div_le_iff₀ i8).mpr (by linarith)
   apply (div_le_iff₀ b6).mpr
   nlinarith
 have kh:=residue_lower_bound_of_taylor (by positivity:(0:ℝ)≤ A*Q^4)
   (by norm_num:(0:ℝ) < 3/2) hz (by linarith:z < 3/2) hb r0 ha hN hv d1
 have fl:z^N≤    z*Q^ε:=by
   have di:60*rlog z≤ ε:=by
     have:=X0 r8
     linarith
   calc
     _=Real.exp (rlog z*(N:ℝ)):=by rw [<-rpow_natCast,Z6 r8]
     _≤ Real.exp (rlog z+(rlog Q)*ε):=by
       apply ZQ.mpr
       have h1:=Qa mr.le gd.le
       have h2:=Qa di gg.le
       nlinarith
     _=_:=by rw [Real.exp_add,Real.exp_log r8,Z6 i8]
 have hR:0≤ R:=by
   by_contra! h
   have:=mul_neg_of_neg_of_pos h (pow_pos r8 N)
   linarith
 have ta:(z-1)/2≤ R*(z*Q^ε):=kh.trans (Qa fl hR)
 rw [rpow_neg i8.le,<-div_eq_mul_inv]
 apply (div_le_iff₀ (Qz i8 ε)).mpr
 apply (div_le_iff₀ (by positivity:(0:ℝ) < 2*z)).mpr
 nlinarith
open Complex Filter Topology Finset Set MeasureTheory
noncomputable def zetaRegular:ℂ → ℂ:=
 regularSeries (posCoeffs (λ _↦ 1)) 1
lemma zetaRegular_differentiableAt {s:ℂ} (hs:0 < s.re) :
   DifferentiableAt ℂ zetaRegular s:=
 regularSeries_differentiableAt Qq (λ _ ht↦ discrepancy_constant_bound ht.le) hs
lemma zetaRegular_eq_of_one_lt_re {s:ℂ} (hs:1 < s.re) :
   zetaRegular s=riemannZeta s-1/(s-1):=by
 rw [zetaRegular,regularSeries_eq_LSeries_sub (posCoeffs_norm_le (by simp))
   Qq (λ _ ht↦ discrepancy_constant_bound ht.le) hs,LSeries_posCoeffs]
 rw [show (λ _:ℕ↦ (1:ℂ))=1 from rfl,LSeries_one_eq_riemannZeta hs]
lemma poleRemovedZeta_eq {s:ℂ} (hs:0 < s.re) :
   principalL₁ 1 s=(s-1)*zetaRegular s+1:=by
 have hF:AnalyticOnNhd ℂ (principalL₁ 1) {s:ℂ | 0 < s.re}:=
   λ z _↦ (differentiable_LFunctionTrivChar₁ 1).analyticAt z
 have hG:AnalyticOnNhd ℂ (λ s:ℂ↦ (s-1)*zetaRegular s+1) {s:ℂ | 0 < s.re}:=by
   apply DifferentiableOn.analyticOnNhd ?_ (Q7.isOpen_preimage _ isOpen_Ioi)
   intro z hz
   exact (((differentiableAt_id.sub_const 1).mul (zetaRegular_differentiableAt hz)).add_const 1).differentiableWithinAt
 have he:principalL₁ 1 =ᶠ[𝓝 (2:ℂ)]
     λ s:ℂ↦ (s-1)*zetaRegular s+1:=by
   filter_upwards [(Q7.tendsto (2:ℂ)).eventually
     (Z9 (by norm_num:(1:ℝ) < (2:ℂ).re))] with z hz
   have n0:z≠1:=by intro h; simp [h] at hz
   rw [principalL₁,QJ n0,
     principalL,LFunction_modOne_eq,
     zetaRegular_eq_of_one_lt_re hz]
   field_simp
   ring
 exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ)∈{s:ℂ | 0 < s.re} by norm_num) he hs
lemma zetaRegular_eq {s:ℂ} (hs:0 < s.re) (c6:s≠1) :
   zetaRegular s=riemannZeta s-1/(s-1):=by
 have h:=poleRemovedZeta_eq hs
 rw [principalL₁,QJ c6,
   principalL,LFunction_modOne_eq] at h
 have hn:s-1≠0:=Xq.mpr c6
 apply (mul_left_cancel₀ hn)
 rw [mul_sub,mul_div_cancel₀ _ hn]
 linear_combination -h
lemma regularSeries_norm_simple {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0≤ D)
   (hb:∀ t,1 < t → ‖seriesError f c t‖≤ D) {s:ℂ} (hs:0 < s.re) :
   ‖regularSeries f c s‖≤‖c‖+‖s‖*D/s.re:=by
 have h:=errorTail_norm_le zero_lt_one hD (measurable_seriesError f c) hb hs
 simp only [Real.one_rpow,mul_one] at h
 calc
   _≤‖c‖+‖s*errorTail (seriesError f c) 1 s‖:=Qs _ _
   _≤‖c‖+‖s‖*(D/s.re):=by rw [norm_mul]; gcongr
   _=_:=by ring
lemma closedBall_two_re_norm {s:ℂ} (hs:s∈closedBall 2 (7/4:ℝ)) :
   (1/4:ℝ)≤ s.re ∧ ‖s‖≤4:=by
 have hd:=Metric.mem_closedBall.mp hs
 have hr:=QO ((2:ℂ)-s)
 rw [sub_re,<-dist_eq_norm,dist_comm] at hr
 have hn:‖s‖≤ dist s 2+‖(2:ℂ)‖:=by simpa [dist_eq_norm] using Qs (s-2) (2:ℂ)
 norm_num at hr hn
 constructor <;> linarith
lemma zetaRegular_norm_le_seventeen {s:ℂ} (hs:s∈closedBall 2 (7/4:ℝ)) :
   ‖zetaRegular s‖≤17:=by
 obtain ⟨i5,a4⟩:=closedBall_two_re_norm hs
 have hp:0 < s.re:=by linarith
 have h:=regularSeries_norm_simple Qq (λ _ ht↦ discrepancy_constant_bound ht.le) hp
 change ‖zetaRegular s‖≤_ at h
 norm_num at h
 have hq:‖s‖/s.re≤16:=(div_le_iff₀ hp).mpr (by linarith)
 linarith
lemma LFunction_norm_polynomial {q:ℕ} [NeZero q] {χ:ComplexChar q}
   (hχ:χ≠1) {s:ℂ} (hs:s∈closedBall 2 (7/4:ℝ)) :
   ‖χ.LFunction s‖≤16*((q:ℝ)+1):=by
 obtain ⟨i5,a4⟩:=closedBall_two_re_norm hs
 have hp:0 < s.re:=by linarith
 have hb:=regularSeries_norm_simple (by positivity:(0:ℝ)≤ q+1)
   (λ t _↦ discrepancy_character_bound hχ t) hp
 rw [regularSeries_character_eq hχ hp] at hb
 simp only [norm_zero,zero_add] at hb
 apply hb.trans
 apply (div_le_iff₀ hp).mpr
 nlinarith [Qf (α:=ℝ) q]
noncomputable def regularizedZetaProduct (P:ℂ → ℂ) (s:ℂ):ℂ:=
 zetaRegular s*P s+dslope P 1 s
lemma regularizedZetaProduct_differentiableOn {P:ℂ → ℂ}
   (hP:DifferentiableOn ℂ P {s:ℂ | 0 < s.re}) :
   DifferentiableOn ℂ (regularizedZetaProduct P) {s:ℂ | 0 < s.re}:=by
 have hs:{s:ℂ | 0 < s.re}∈𝓝 (1:ℂ):=
   (Q7.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
 have hd:=(Complex.differentiableOn_dslope hs).mpr hP
 have hz:DifferentiableOn ℂ zetaRegular {s:ℂ | 0 < s.re}:=
   λ s hs↦ (zetaRegular_differentiableAt hs).differentiableWithinAt
 exact (hz.mul hP).add hd
lemma regularizedZetaProduct_eq {P:ℂ → ℂ} {s:ℂ} (hs:0 < s.re) (c6:s≠1) :
   regularizedZetaProduct P s=riemannZeta s*P s-P 1/(s-1):=by
 rw [regularizedZetaProduct,zetaRegular_eq hs c6,dslope_of_ne P c6,slope_def_field]
 ring
lemma regularizedZetaProduct_bound {P:ℂ → ℂ} {B:ℝ}
   (hP:DifferentiableOn ℂ P {s:ℂ | 0 < s.re}) (_hB:0≤ B)
   (hb:∀ s∈closedBall (2:ℂ) (7/4:ℝ),‖P s‖≤ B) :
   DiffContOnCl ℂ (regularizedZetaProduct P) (ball 2 (3/2:ℝ)) ∧
     ∀ s∈closedBall (2:ℂ) (3/2:ℝ),‖regularizedZetaProduct P s‖≤21*B:=by
 have t6 (s:ℂ) (hs:s∈closedBall 2 (7/4:ℝ)):0 < s.re:=by
   have:=(closedBall_two_re_norm hs).1
   linarith
 have q6 (s:ℂ) (hs:s∈closedBall 2 (3/2:ℝ)):‖deriv P s‖≤4*B:=by
   have b0:closedBall s (1/4:ℝ) ⊆ closedBall (2:ℂ) (7/4:ℝ):=by
     intro z hz
     have e3:=dist_triangle z s (2:ℂ)
     have ub:=Metric.mem_closedBall.mp hz
     have v8:=Metric.mem_closedBall.mp hs
     apply Metric.mem_closedBall.mpr
     linarith
   have d3:DiffContOnCl ℂ P (ball s (1/4:ℝ)):=by
     apply DifferentiableOn.diffContOnCl
     rw [Xe _ (by norm_num:(1/4:ℝ)≠0)]
     exact hP.mono (λ z hz↦ t6 z (b0 hz))
   have h:=Z5 (by norm_num:(0:ℝ) < 1/4)
     d3 (λ z hz↦ hb z (b0 (Metric.sphere_subset_closedBall hz)))
   convert h using 1; ring
 have k0:(1:ℂ)∈closedBall (2:ℂ) (3/2:ℝ):=by
   norm_num [mem_closedBall,dist_eq_norm]
 have bz      (s:ℂ) (hs:s∈closedBall 2 (3/2:ℝ)):‖dslope P 1 s‖≤4*B:=by
   by_cases c6:s=1
   · subst s
     simpa only [dslope_same] using q6 1 k0
   · rw [dslope_of_ne P c6,slope_def_field,norm_div]
     have hd:=(convex_closedBall (2:ℂ) (3/2:ℝ)).norm_image_sub_le_of_norm_deriv_le
       (λ   z hz↦ (hP z (t6 z (Metric.closedBall_subset_closedBall (by norm_num) hz))).differentiableAt
         ((Q7.isOpen_preimage _ isOpen_Ioi).mem_nhds
           (t6 z (Metric.closedBall_subset_closedBall (by norm_num) hz)))) q6 k0 hs
     exact (div_le_iff₀ (Zj.mpr (Xq.mpr c6))).mpr hd
 constructor
 · apply DifferentiableOn.diffContOnCl
   rw [Xe _ (by norm_num:(3/2:ℝ)≠0)]
   exact (regularizedZetaProduct_differentiableOn hP).mono
     (λ z hz↦ t6 z (Metric.closedBall_subset_closedBall (by norm_num) hz))
 · intro s hs
   have v8:=Metric.closedBall_subset_closedBall (by norm_num:(3/2:ℝ)≤7/4) hs
   calc
     _≤‖zetaRegular s*P s‖+‖dslope P 1 s‖:=Qs _ _
     _≤17*B+4*B:=by rw [norm_mul]; gcongr; exact zetaRegular_norm_le_seventeen v8; exact hb s v8; exact bz s hs
     _=_:=by ring
open Complex Finset ArithmeticFunction
open scoped ComplexOrder
def PrimePowerEq (p:ℕ) (f g:ArithmeticFunction ℂ):Prop:=
 ∀ k:ℕ,f (p^k)=g (p^k)
lemma PrimePowerEq.refl (p:ℕ) (f:ArithmeticFunction ℂ):PrimePowerEq p f f:=fun _=>rfl
lemma PrimePowerEq.mul {p:ℕ} (hp:p.Prime) {f f' g g':ArithmeticFunction ℂ}
   (hf:PrimePowerEq p f f') (hg:PrimePowerEq p g g'):PrimePowerEq p (f*g) (f'*g'):=by
 intro k
 simp only [QI]
 apply sum_eq rfl
 intro x hx
 obtain ⟨i,hi,nq⟩:=(W1 hp).mp (Qn.mp
   (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
 obtain ⟨j,hj,np⟩:=(W1 hp).mp (Qn.mp
   (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
 rw [nq,np,hf,hg]
lemma primePower_zeta {p:ℕ} (hp:p.Prime) (k:ℕ) :
   (ArithmeticFunction.zeta:ArithmeticFunction ℂ) (p^k)=1:=by
 simp [hp.ne_zero]
lemma primePower_one {p:ℕ} (hp:p.Prime) (k:ℕ) :
   (1:ArithmeticFunction ℂ) (p^k)=(0:ℂ)^k:=by
 cases k with
 | zero=>simp
 | succ k=>
   have hn:p^(k+1)≠1:=by
     have h:1 < p^(k+1):=one_lt_pow₀ hp.one_lt (by omega)
     omega
   simp [hp.ne_one]
lemma primePower_character {q p:ℕ} (χ:ComplexChar q) (hp:p.Prime) (k:ℕ) :
   toArithmeticFunction (χ ·) (p^k)=χ (p:ZMod q)^k:=by
 simp [toArithmeticFunction,hp.ne_zero]
lemma arithmetic_convolution_nonneg {f g:ArithmeticFunction ℂ}
   (hf:∀ n,0≤ f n) (hg:∀ n,0≤ g n) (n:ℕ):0≤(f*g) n:=by
 rw [QI]
 exact QB (λ x _↦ Qe (hf x.1) (hg x.2))
noncomputable def biquadCoeffs {q r:ℕ}
   (χ:ComplexChar q) (ψ:ComplexChar r):ArithmeticFunction ℂ:=
 ArithmeticFunction.zeta*toArithmeticFunction (χ ·)*toArithmeticFunction (ψ ·) *
   (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))
lemma biquadCoeffs_multiplicative {q r:ℕ}
   (χ:ComplexChar q) (ψ:ComplexChar r) :
   (biquadCoeffs χ ψ).IsMultiplicative:=by
 exact ((isMultiplicative_zeta.natCast.mul (isMultiplicative_toArithmeticFunction χ)).mul
   (isMultiplicative_toArithmeticFunction ψ)).mul
   ((isMultiplicative_toArithmeticFunction χ).pmul (isMultiplicative_toArithmeticFunction ψ))
lemma biquadCoeffs_comm {q r:ℕ}
   (χ:ComplexChar q) (ψ:ComplexChar r) :
   biquadCoeffs χ ψ=biquadCoeffs ψ χ:=by
 unfold biquadCoeffs
 rw [pmul_comm]
 ring
lemma biquadratic_prime_zero {q r p:ℕ}
   (χ:ComplexChar q) (ψ:ComplexChar r) (hp:p.Prime)
   (hχ:χ (p:ZMod q)=0) :
   PrimePowerEq p (biquadCoeffs χ ψ) ψ.zetaMul:=by
 have hf:PrimePowerEq p (toArithmeticFunction (χ ·)) 1:=by
   intro k
   rw [primePower_character χ hp,hχ,primePower_one hp]
 have hh:PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))) 1:=by
   intro k
   rw [ZB,primePower_character χ hp,primePower_character ψ hp,
     hχ,<-mul_pow,zero_mul,primePower_one hp]
 have h:=((PrimePowerEq.refl p (ArithmeticFunction.zeta:ArithmeticFunction ℂ)).mul hp hf).mul hp
   (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
 simpa only [mul_one,biquadCoeffs,zetaMul] using h
lemma biquadratic_prime_one {q r p:ℕ}
   (χ:ComplexChar q) (ψ:ComplexChar r) (hp:p.Prime)
   (hχ:χ (p:ZMod q)=1) :
   PrimePowerEq p (biquadCoeffs χ ψ) (ψ.zetaMul*ψ.zetaMul):=by
 have hf:PrimePowerEq p (toArithmeticFunction (χ ·)) ArithmeticFunction.zeta:=by
   intro k
   rw [primePower_character χ hp,hχ,one_pow,primePower_zeta hp]
 have hh:PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
     (toArithmeticFunction (ψ ·)):=by
   intro k
   rw [ZB,primePower_character χ hp,hχ,one_pow,one_mul]
 have h:=((PrimePowerEq.refl p (ArithmeticFunction.zeta:ArithmeticFunction ℂ)).mul hp hf).mul hp
   (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
 have he:(ArithmeticFunction.zeta:ArithmeticFunction ℂ)*ArithmeticFunction.zeta*
     toArithmeticFunction (ψ ·)*toArithmeticFunction (ψ ·)=ψ.zetaMul*ψ.zetaMul:=by
   unfold zetaMul
   ring
 simpa only [he,biquadCoeffs] using h
lemma biquadratic_prime_neg_one {q r p:ℕ}
   (χ:ComplexChar q) (ψ:ComplexChar r) (hp:p.Prime)
   (hχ:χ (p:ZMod q) = -1) (hψ:ψ (p:ZMod r) = -1) :
   PrimePowerEq p (biquadCoeffs χ ψ) (χ.zetaMul*χ.zetaMul):=by
 have hg:PrimePowerEq p (toArithmeticFunction (ψ ·)) (toArithmeticFunction (χ ·)):=by
   intro k
   rw [primePower_character ψ hp,primePower_character χ hp,hχ,hψ]
 have hh:PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
     ArithmeticFunction.zeta:=by
   intro k
   rw [ZB,primePower_character χ hp,primePower_character ψ hp,
     hχ,hψ,<-mul_pow,neg_mul_neg,one_mul,one_pow,primePower_zeta hp]
 have h:=((PrimePowerEq.refl p (ArithmeticFunction.zeta:ArithmeticFunction ℂ)).mul hp
   (PrimePowerEq.refl p (toArithmeticFunction (χ ·)))).mul hp hg |>.mul hp hh
 have he:(ArithmeticFunction.zeta:ArithmeticFunction ℂ)*toArithmeticFunction (χ ·)*
     toArithmeticFunction (χ ·)*ArithmeticFunction.zeta=χ.zetaMul*χ.zetaMul:=by
   unfold zetaMul
   ring
 simpa only [he,biquadCoeffs] using h
lemma biquadCoeffs_nonneg {q r:ℕ} {χ:ComplexChar q}
   {ψ:ComplexChar r} (hχ:χ^2=1) (hψ:ψ^2=1) (n:ℕ) :
   0≤ biquadCoeffs χ ψ n:=by
 have hp (p:ℕ) (hp:p.Prime) (k:ℕ):0≤ biquadCoeffs χ ψ (p^k):=by
   rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (p:ZMod q) with h0|h1|hm
   · rw [biquadratic_prime_zero χ ψ hp h0 k]
     exact zetaMul_nonneg hψ _
   · rw [biquadratic_prime_one χ ψ hp h1 k]
     exact arithmetic_convolution_nonneg (zetaMul_nonneg hψ)
       (zetaMul_nonneg hψ) _
   · rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ (p:ZMod r) with h0|h1|dh
     · rw [biquadCoeffs_comm χ ψ,biquadratic_prime_zero ψ χ hp h0 k]
       exact zetaMul_nonneg hχ _
     · rw [biquadCoeffs_comm χ ψ,biquadratic_prime_one ψ χ hp h1 k]
       exact arithmetic_convolution_nonneg (zetaMul_nonneg hχ)
         (zetaMul_nonneg hχ) _
     · rw [biquadratic_prime_neg_one χ ψ hp hm dh k]
       exact arithmetic_convolution_nonneg (zetaMul_nonneg hχ)
         (zetaMul_nonneg hχ) _
 rcases eq_or_ne n 0 with rfl|hn
 · simp
 · simpa only [(biquadCoeffs_multiplicative χ ψ).multiplicative_factorization _ hn,
     Finsupp.prod,Nat.support_factorization] using
     QP (λ p a6↦ hp p (Nat.prime_of_mem_primeFactors a6) _)
end
end
-- SiegelBounds
section
section
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma quadratic_character_im {q:ℕ} {χ:ComplexChar q} (hχ:χ^2=1)
   (a:ZMod q):(χ a).im=0:=by
 rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h|h|h <;> simp [h]
lemma regularSeries_im_zero {f:ℕ → ℂ} {c:ℂ} {D:ℝ}
   (hf:∀ n,(f n).im=0) (hc:c.im=0) (hD:0≤ D)
   (hb:∀ t,1<t → ‖seriesError f c t‖≤ D) {x:ℝ} (hx:0<x) :
   (regularSeries f c x).im=0:=by
 have hi:=errorTail_integrable zero_lt_one hD (measurable_seriesError f c) hb
   (show 0<(x:ℂ).re from hx)
 have he:(errorTail (seriesError f c) 1 x).im=0:=by
   unfold errorTail
   change RCLike.im (∫ t in Ioi (1:ℝ),seriesError f c t*(t:ℂ)^(-((x:ℂ)+1)))=0
   rw [<-integral_im hi]
   apply integral_eq_zero_of_ae
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
   have hp:((t:ℂ)^(-((x:ℂ)+1))).im=0:=by
     rw [show -((x:ℂ)+1)= (-(x+1):ℝ) by push_cast; rfl,
       ← Complex.ofReal_cpow (by exact (zero_lt_one.trans ht).le:0≤t)]
     rfl
   change (seriesError f c t*(t:ℂ)^(-((x:ℂ)+1))).im=0
   rw [mul_im,hp,mul_zero,zero_add]
   have hz:(seriesError f c t).im=0:=by simp [seriesError,mul_im,hc,hf]
   rw [hz,zero_mul]
 simp [regularSeries,mul_im,hc,he]
lemma quadratic_LFunction_im {q:ℕ} [NeZero q] {χ:ComplexChar q}
   (hχ:χ≠1) (c4:χ^2=1) {x:ℝ} (hx:0<x):(χ.LFunction x).im=0:=by
 rw [<-regularSeries_character_eq hχ hx]
 apply regularSeries_im_zero _ (by simp) (by positivity:(0:ℝ)≤q+1)
   (λ t _↦ discrepancy_character_bound hχ t) hx
 intro n
 simp only [posCoeffs]
 split_ifs <;> simp [quadratic_character_im c4]
lemma LSeries_character_summable {q:ℕ} [NeZero q] (χ:ComplexChar q)
   {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (toArithmeticFunction (λ n:ℕ↦ χ (n:ZMod q))) s:=by
 apply (LSeriesSummable_congr _ (λ h↦ (χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
 exact ZMod.LSeriesSummable_of_one_lt_re χ hs
lemma LSeries_character_eq {q:ℕ} [NeZero q] (χ:ComplexChar q)
   {s:ℂ} (hs:1<s.re) :
   LSeries (toArithmeticFunction (λ n:ℕ↦ χ (n:ZMod q))) s=χ.LFunction s:=by
 rw [χ.LFunction_eq_LSeries hs]
 exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm
lemma LSeries_zeta_complex_eq {s:ℂ} (hs:1<s.re) :
   LSeries (ArithmeticFunction.zeta:ArithmeticFunction ℂ) s=riemannZeta s:=by
 rw [<-LSeries_one_eq_riemannZeta hs]
 apply LSeries_congr
 intro n hn
 simp [hn]
lemma LSeries_zetaMul_eq {q:ℕ} [NeZero q] (χ:ComplexChar q)
   {s:ℂ} (hs:1<s.re):LSeries χ.zetaMul s=riemannZeta s*χ.LFunction s:=by
 have hz:LSeriesSummable (ArithmeticFunction.zeta:ArithmeticFunction ℂ) s:=by
   apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
   intro n hn
   simp [hn]
 rw [zetaMul,LSeries_mul' hz
   (LSeries_character_summable χ hs),LSeries_character_eq χ hs,LSeries_zeta_complex_eq hs]
open scoped ComplexOrder in
lemma quadratic_LFunction_re_pos_of_one_lt {q:ℕ} [NeZero q]
   {χ:ComplexChar q} (c4:χ^2=1) {x:ℝ} (hx:1<x) :
   0<(χ.LFunction x).re:=by
 have hp:=LSeries.positive (zetaMul_nonneg c4)
   (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one)
   (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
     (λ s hs↦ χ.LSeriesSummable_zetaMul hs)) (show (1:EReal)<x by exact_mod_cast hx))
 rw [LSeries_zetaMul_eq χ hx] at hp
 have hr:=(Complex.pos_iff.mp hp).1
 rw [mul_re,riemannZeta_im_eq_zero_of_one_lt hx,zero_mul,sub_zero] at hr
 exact (mul_pos_iff.mp hr).resolve_right (λ h↦ (riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2
lemma quadratic_LFunction_re_pos_one {q:ℕ} [NeZero q] {χ:ComplexChar q}
   (hχ:χ≠1) (c4:χ^2=1):0<(χ.LFunction 1).re:=by
 have hc:Continuous (λ x:ℝ↦ (χ.LFunction x).re):=
   Q7.comp                    ((diffL hχ).continuous.comp
     Complex.continuous_ofReal)
 have hn:0≤(χ.LFunction 1).re:=by
   apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
     Tendsto (λ x:ℝ↦ (χ.LFunction x).re) (𝓝[>] 1) (𝓝 ((χ.LFunction 1).re)))
   filter_upwards [self_mem_nhdsWithin] with x hx
   exact (quadratic_LFunction_re_pos_of_one_lt c4 hx).le
 refine lt_of_le_of_ne hn ?_
 intro he
 apply LFunction_apply_one_ne_zero hχ
 apply Complex.ext
 · simpa using he.symm
 · simpa using quadratic_LFunction_im hχ c4 (x:=1) zero_lt_one
lemma quadratic_LFunction_re_pos_of_no_root {q:ℕ} [NeZero q]
   {χ:ComplexChar q} (hχ:χ≠1) (c4:χ^2=1)
   {β:ℝ} (hβ:0<β) (i3:β≤1)
   (hz:∀ x∈Set.Icc β 1,χ.LFunction x≠0):0<(χ.LFunction β).re:=by
 by_contra! hn
 have hc:Continuous (λ x:ℝ↦ (χ.LFunction x).re):=
   Q7.comp                    ((diffL hχ).continuous.comp
     Complex.continuous_ofReal)
 obtain ⟨x,hx,nr⟩:=intermediate_value_Icc i3 hc.continuousOn
   (show (0:ℝ)∈Set.Icc ((χ.LFunction β).re) ((χ.LFunction 1).re) from
     ⟨hn,(quadratic_LFunction_re_pos_one hχ c4).le⟩)
 apply hz x hx
 apply Complex.ext
 · simpa using nr
 · simpa using quadratic_LFunction_im hχ c4 (hβ.trans_le hx.1)
end
section
open Complex Finset ArithmeticFunction
noncomputable def charProduct {q r:ℕ} (χ:ComplexChar q)
   (ψ:ComplexChar r):ComplexChar (q*r):=
 χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)
lemma changeLevel_natCast {q m:ℕ} (χ:ComplexChar q) (cq:q∣m)
   {n:ℕ} (hn:n.Coprime m) :
   χ.changeLevel cq (n:ZMod m)=χ (n:ZMod q):=by
 have h:=χ.changeLevel_eq_cast_of_dvd cq (ZMod.unitOfCoprime n hn)
 simp only [ZMod.coe_unitOfCoprime] at h
 rw [ZMod.cast_natCast cq] at h
 exact h
lemma charProduct_apply {q r n:ℕ} (χ:ComplexChar q)
   (ψ:ComplexChar r):charProduct χ ψ (n:ZMod (q*r))=
     χ (n:ZMod q)*ψ (n:ZMod r):=by
 by_cases hn:n.Coprime (q*r)
 · simp only [charProduct,MulChar.mul_apply,changeLevel_natCast _ _ hn]
 · rw [Wi _ (by rwa [isUnit_iff_coprime])]
   by_cases hq:n.Coprime q
   · have hr:¬n.Coprime r:=fun hr=>hn (hq.mul_right hr)
     rw [ψ.map_nonunit (by rwa [isUnit_iff_coprime]),mul_zero]
   · rw [χ.map_nonunit (by rwa [isUnit_iff_coprime]),zero_mul]
lemma charProduct_quadratic {q r:ℕ} {χ:ComplexChar q}
   {ψ:ComplexChar r} (hχ:χ^2=1) (hψ:ψ^2=1) :
   (charProduct χ ψ)^2=1:=by
 simp [charProduct,mul_pow,<-map_pow,hχ,hψ]
lemma charProduct_ne_one_of_levels_ne {q r:ℕ} [NeZero q] [NeZero r]
   {χ:ComplexChar q} {ψ:ComplexChar r}
   (hχ:χ.IsPrimitive) (hψ:ψ.IsPrimitive) (o5:ψ^2=1) (an:q≠r) :
   charProduct χ ψ≠1:=by
 intro h
 have h2:(ψ.changeLevel (dvd_mul_left r q))^2=1:=by rw [<-map_pow,o5,map_one]
 have he:χ.changeLevel (dvd_mul_right q r)=ψ.changeLevel (dvd_mul_left r q):=by
   calc
     _=(χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q))*
         ψ.changeLevel (dvd_mul_left r q):=by rw [mul_assoc,<-pow_two,h2,mul_one]
     _=_:=by rw [show χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)=1 from h,one_mul]
 have hc:=congrArg conductor he
 rw [conductor_changeLevel,conductor_changeLevel,
   hχ,hψ] at hc
 exact an hc
lemma charProduct_toArithmeticFunction {q r:ℕ} (χ:ComplexChar q)
   (ψ:ComplexChar r) :
   toArithmeticFunction (charProduct χ ψ ·)=
     (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)):=by
 ext n
 by_cases hn:n=0
 · simp [hn]
 · rw [ZB]
   simp [toArithmeticFunction,hn,charProduct_apply]
end
section
open Complex Filter Topology Set MeasureTheory Finset
open scoped ComplexOrder in
lemma zeta_product_residue_lower {P:ℂ → ℂ} {a:ℕ → ℂ} {A B Q β ε:ℝ}
   (hP:DifferentiableOn ℂ P {s:ℂ | 0<s.re})
   (hB:0≤B) (hb:∀ s∈closedBall (2:ℂ) (7/4:ℝ),‖P s‖≤B)
   (hA:0≤A) (hQ:2≤Q) (jt:12*A≤Q) (sw:21*B≤A*Q^4)
   (hβ:3/4≤β) (i3:β<1) (r7:60*(1-β)≤ε)
   (ha:∀ n,0≤a n) (y0:1≤a 1) (rk:LSeries.abscissaOfAbsConv a≤1)
   (ri:∀ s:ℂ,1<s.re → LSeries a s=riemannZeta s*P s)
   (v0:(riemannZeta β*P β).re≤0) (t9:(P 1).im=0) :
   ((1-β)/(2*(2-β)))*Q^(-ε)≤(P 1).re:=by
 let H:=regularizedZetaProduct P
 have hR:P 1=((P 1).re:ℂ):=by apply Complex.ext <;> simp [t9]
 obtain ⟨hf,a3⟩:=regularizedZetaProduct_bound hP hB hb
 have he:H =ᶠ[𝓝 (2:ℂ)] λ s↦ LSeries a s-((P 1).re:ℂ)/(s-1):=by
   filter_upwards [(Q7.tendsto (2:ℂ)).eventually
     (Z9 (by norm_num:(1:ℝ)<(2:ℂ).re))] with s hs
   have c6:s≠1:=by intro h; simp [h] at hs
   rw [show H s=regularizedZetaProduct P s from rfl,regularizedZetaProduct_eq (by linarith) c6,
     ← ri s hs,hR]
   simp only [ofReal_re]
 have jo:LSeries.abscissaOfAbsConv a<(2:ℝ):=rk.trans_lt (by exact_mod_cast (show (1:ℝ)<2 by norm_num))
 obtain ⟨r0,jn⟩:=signedCoeff_regular_nonneg ha y0 jo he
 have hz:1<2-β:=by linarith
 have r8:0<2-β:=by linarith
 have u8:2-β<(3/2:ℝ):=by linarith
 have hv:(∑' n:ℕ,signedCoeff H n*(2-β)^n)≤(P 1).re/((2-β)-1):=by
   rw [(signedCoeff_hasSum hf.differentiableOn (by rwa [Qu r8])).tsum_eq]
   have cg:0<β:=by linarith
   have y5:(β:ℂ)≠1:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
   rw [show (2-(2-β):ℝ)=β by ring]
   change (regularizedZetaProduct P β).re≤_
   rw [regularizedZetaProduct_eq cg y5,sub_re,hR,
     ← Complex.ofReal_one,<-ofReal_sub,<-ofReal_div,ofReal_re]
   have x0:(P 1).re/(β-1) = -(P 1).re/((2-β)-1):=by
     rw [show β-1 = -((2-β)-1) by ring,div_neg,neg_div]
   simp only [Complex.ofReal_one,ofReal_re]
   rw [x0,neg_div,sub_neg_eq_add]
   exact add_le_of_nonpos_left v0
 have hn (n:ℕ):|signedCoeff H n|≤(A*Q^4)/(3/2)^n:=by
   apply (signedCoeff_norm_bound (by norm_num:(0:ℝ)<3/2) hf
     (λ s hs↦ (a3 s (Metric.sphere_subset_closedBall hs)).trans sw) n)
 have hr:=residue_polynomial_lower (ε:=ε) hA hQ jt hz (by linarith) (by linarith) hn
   (by simpa [signedCoeff] using r0) jn hv
 convert hr using 1
 congr 2
 ring
lemma zeta_re_neg_near_one {β:ℝ} (hβ:99/100≤β) (i3:β<1) :
   (riemannZeta β).re<0:=by
 have cg:0<β:=by linarith
 have y5:(β:ℂ)≠1:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
 have f0:(β:ℂ)∈closedBall 2 (7/4:ℝ):=by
   rw [mem_closedBall,dist_eq_norm,<-Complex.ofReal_ofNat,<-ofReal_sub,
     norm_real,norm_eq_abs,Wp (by linarith:β-2<0)]
   linarith
 have hb:=(QO (zetaRegular β)).trans (zetaRegular_norm_le_seventeen f0)
 rw [zetaRegular_eq cg y5,sub_re,<-Complex.ofReal_one,
   ← ofReal_sub,<-ofReal_div,ofReal_re] at hb
 have hd:1/(β-1)≤-100:=(div_le_iff_of_neg (by linarith:β-1<0)).mpr (by linarith)
 linarith
end
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma LSeries_zeta_complex_summable {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (ArithmeticFunction.zeta:ArithmeticFunction ℂ) s:=by
 apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
 intro n hn
 simp [hn]
lemma biquadCoeffs_summable {q r:ℕ} [NeZero q] [NeZero r]
   (χ:ComplexChar q) (ψ:ComplexChar r) {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (biquadCoeffs χ ψ) s:=by
 rw [biquadCoeffs,<-charProduct_toArithmeticFunction]
 exact LSeriesSummable_mul
   (LSeriesSummable_mul
     (LSeriesSummable_mul (LSeries_zeta_complex_summable hs) (LSeries_character_summable χ hs))
     (LSeries_character_summable ψ hs)) (LSeries_character_summable (charProduct χ ψ) hs)
lemma LSeries_biquadratic_eq {q r:ℕ} [NeZero q] [NeZero r]
   (χ:ComplexChar q) (ψ:ComplexChar r) {s:ℂ} (hs:1<s.re) :
   LSeries (biquadCoeffs χ ψ) s=
     riemannZeta s*(χ.LFunction s*ψ.LFunction s*(charProduct χ ψ).LFunction s):=by
 have hz:=LSeries_zeta_complex_summable hs
 have hχ:=LSeries_character_summable χ hs
 have hψ:=LSeries_character_summable ψ hs
 have hp:=LSeries_character_summable (charProduct χ ψ) hs
 rw [biquadCoeffs,<-charProduct_toArithmeticFunction,
   LSeries_mul' (LSeriesSummable_mul (LSeriesSummable_mul hz hχ) hψ) hp,
   LSeries_mul' (LSeriesSummable_mul hz hχ) hψ,
   LSeries_mul' hz hχ,LSeries_zeta_complex_eq hs,
   LSeries_character_eq χ hs,LSeries_character_eq ψ hs,
   LSeries_character_eq (charProduct χ ψ) hs]
 ring
lemma quadratic_residue_lower_of_no_root {q:ℕ} [NeZero q]
   {χ:ComplexChar q} (hχ:χ≠1) (c4:χ^2=1)
   {β ε:ℝ} (hβ:99/100≤β) (i3:β<1) (r7:60*(1-β)≤ε)
   (hq:(4032:ℝ)≤q+1) (hz:∀ x∈Set.Icc β 1,χ.LFunction x≠0) :
   ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:=by
 have hQ:(2:ℝ)≤q+1:=by linarith
 have a7:(q:ℝ)+1≤((q:ℝ)+1)^4:=le_self_pow₀ (by linarith) (by norm_num)
 have hv:(riemannZeta β*χ.LFunction β).re≤0:=by
   rw [mul_re,quadratic_LFunction_im hχ c4 (by linarith),mul_zero,sub_zero]
   exact mul_nonpos_of_nonpos_of_nonneg (zeta_re_neg_near_one hβ i3).le
     (quadratic_LFunction_re_pos_of_no_root hχ c4 (by linarith) i3.le hz).le
 apply le_trans _ (QO _)
 apply zeta_product_residue_lower (a:=χ.zetaMul) (A:=336) (B:=16*((q:ℝ)+1))
   (diffL hχ).differentiableOn (by positivity)
   (λ s hs↦ LFunction_norm_polynomial hχ hs) (by norm_num) hQ
   (by norm_num; exact hq) (by nlinarith) (by linarith) i3 r7
   (zetaMul_nonneg c4)
   (by simp only [χ.isMultiplicative_zetaMul.map_one,le_refl])
   (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (λ s hs↦ χ.LSeriesSummable_zetaMul hs))
   (λ s hs↦ LSeries_zetaMul_eq χ hs) hv
   (by simpa using quadratic_LFunction_im hχ c4 (x:=1) zero_lt_one)
lemma biquadratic_norm_bound {q r:ℕ} [NeZero q] [NeZero r]
   {χ:ComplexChar q} {ψ:ComplexChar r}
   (hχ:χ≠1) (hψ:ψ≠1) (hp:charProduct χ ψ≠1)
   {s:ℂ} (hs:s∈closedBall 2 (7/4:ℝ)) :
   ‖χ.LFunction s*ψ.LFunction s*(charProduct χ ψ).LFunction s‖≤
     16^3*((q:ℝ)+1)^2*((r:ℝ)+1)^2:=by
 have n1:(0:ℝ)≤q:=Qf q
 have oo:(0:ℝ)≤r:=Qf r
 have a6:=LFunction_norm_polynomial hp hs
 simp only [Nat.cast_mul] at a6
 calc
   _≤(16*((q:ℝ)+1))*(16*((r:ℝ)+1))*(16*((q:ℝ)*r+1)):=by
     simp only [norm_mul]
     gcongr
     · exact LFunction_norm_polynomial hχ hs
     · exact LFunction_norm_polynomial hψ hs
   _≤_:=by nlinarith [Qe n1 oo]
lemma biquadratic_residue_lower_of_root {q r:ℕ} [NeZero q] [NeZero r]
   {χ:ComplexChar q} {ψ:ComplexChar r}
   (hχ:χ≠1) (c4:χ^2=1) (hψ:ψ≠1) (o5:ψ^2=1)
   (hp:charProduct ψ χ≠1) {β ε:ℝ}
   (hβ:3/4≤β) (i3:β<1) (r7:60*(1-β)≤ε)
   (hq:(12*(21*16^3*((r:ℝ)+1)^2))≤q+1) (h5:(2:ℝ)≤q+1)
   (hz:ψ.LFunction β=0) :
   ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤
     ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(charProduct ψ χ).LFunction 1‖:=by
 let P:=fun s=>ψ.LFunction s*χ.LFunction s*(charProduct ψ χ).LFunction s
 have hd:Differentiable ℂ P:=
   ((diffL hψ).mul
     (diffL hχ)).mul
     (diffL hp)
 have a7:((q:ℝ)+1)^2≤((q:ℝ)+1)^4:=
   pow_le_pow_right₀ (by linarith) (by norm_num)
 have hb:∀ s∈closedBall (2:ℂ) (7/4:ℝ),
     ‖P s‖≤16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2:=fun s hs=>biquadratic_norm_bound hψ hχ hp hs
 have qc:(ψ.LFunction 1).im=0:=by simpa using quadratic_LFunction_im hψ o5 (x:=1) zero_lt_one
 have qd:(χ.LFunction 1).im=0:=by simpa using quadratic_LFunction_im hχ c4 (x:=1) zero_lt_one
 have q0:((charProduct ψ χ).LFunction 1).im=0:=by
   simpa using quadratic_LFunction_im hp (charProduct_quadratic o5 c4) (x:=1) zero_lt_one
 have t9:(P 1).im=0:=by simp [P,mul_im,qc,qd,q0]
 have hR:=zeta_product_residue_lower (P:=P) (a:=biquadCoeffs ψ χ)
   (A:=21*16^3*((r:ℝ)+1)^2) (B:=16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2)
   hd.differentiableOn (by positivity) hb (by positivity) h5 hq
   (by nlinarith [Qa a7 (by positivity:(0:ℝ)≤21*16^3*((r:ℝ)+1)^2)])
   hβ i3 r7 (biquadCoeffs_nonneg o5 c4)
   (by simp only [(biquadCoeffs_multiplicative ψ χ).map_one,le_refl])
   (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
     (λ s hs↦ biquadCoeffs_summable ψ χ hs))
   (λ s hs↦ LSeries_biquadratic_eq ψ χ hs) (by simp [P,hz]) t9
 have:=hR.trans (QO (P 1))
 simpa only [P,norm_mul] using this
lemma quadratic_siegel_eventual {ε:ℝ} (hε:0<ε) (c0:ε≤1) :
   ∃ c Q₀:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:ComplexChar q),
     χ.IsPrimitive → χ≠1 → χ^2=1 → Q₀≤(q:ℝ)+1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:=by
 classical
 let β₀:ℝ:=1-ε/240
 have iq:99/100≤β₀:=by dsimp [β₀]; linarith
 have ka:β₀<1:=by dsimp [β₀]; linarith
 by_cases bb:∃ r:ℕ,∃ ψ:ComplexChar (r+1),
     ψ.IsPrimitive ∧ ψ≠1 ∧ ψ^2=1 ∧ ∃ β∈Set.Icc β₀ 1,ψ.LFunction β=0
 · obtain ⟨r,ψ,ce,hψ,o5,β,ag,a9⟩:=bb
   have i3:β<1:=lt_of_le_of_ne ag.2 (by
     intro he
     apply LFunction_apply_one_ne_zero hψ
     simpa [he] using a9)
   have hβ:99/100≤β:=iq.trans ag.1
   have r7:60*(1-β)≤ε/2:=by dsimp [β₀] at ag; linarith [ag.1]
   obtain ⟨K,hK,j0⟩:=LFunction_norm_small_power (by linarith:0<ε/4)
     (by linarith:ε/4≤1/2)
   let D:ℝ:=3*((r:ℝ)+3)
   let U:ℝ:=‖ψ.LFunction 1‖*K*D^(ε/2)
   have hD:0<D:=by dsimp [D]; positivity
   have hU:0<U:=by
     exact mul_pos (mul_pos (Zj.mpr (LFunction_apply_one_ne_zero hψ)) hK)
       (Qz hD _)
   let c:ℝ:=(1-β)/(2*(2-β))/U
   have hc:0<c:=div_pos (div_pos (by linarith) (by linarith)) hU
   refine ⟨c,max (12*(21*16^3*(((r+1:ℕ):ℝ)+1)^2)) ((r:ℝ)+3),hc,?_⟩
   intro q _ χ o6 hχ c4 hq
   have h5:(2:ℝ)≤q+1:=by have:=(le_max_right _ _).trans hq; have:(0:ℝ)≤r:=Qf r; linarith
   have an:r+1≠q:=by
     have hr:=(le_max_right _ _).trans hq
     intro he
     rw [<-he] at hr
     push_cast at hr
     linarith
   have hp:charProduct ψ χ≠1:=
     charProduct_ne_one_of_levels_ne ce o6 c4 an
   have hl:=biquadratic_residue_lower_of_root hχ c4 hψ o5 hp
     (by linarith) i3 r7 ((le_max_left _ _).trans hq) h5 a9
   have hb:=j0 ((r+1)*q) (charProduct ψ χ) hp 1 (by simp; linarith)
   have i8:0<(q:ℝ)+1:=by positivity
   have he:2*(ε/4)=ε/2:=by ring
   rw [he] at hb
   have tf:(((r+1)*q:ℕ):ℝ)+2≤((r:ℝ)+3)*((q:ℝ)+1):=by push_cast; nlinarith [Qf (α:=ℝ) q,Qf (α:=ℝ) r]
   have n7:‖(charProduct  ψ χ).LFunction 1‖≤K*D^(ε/2)*((q:ℝ)+1)^(ε/2):=by
     apply hb.trans
     simp only [norm_one]
     calc
       K*(((((r+1)*q:ℕ):ℝ)+2)*(1+2))^(ε/2)≤ K*(D*((q:ℝ)+1))^(ε/2):=by
         apply Qa _ hK.le
         apply rpow_le_rpow (by positivity) _ (by linarith)
         dsimp [D]
         nlinarith
       _=_:=by rw [mul_rpow hD.le i8.le]; ring
   have cj:‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(charProduct ψ χ).LFunction 1‖≤
       U*((q:ℝ)+1)^(ε/2)*‖χ.LFunction 1‖:=by
     calc
       _≤‖ψ.LFunction 1‖*‖χ.LFunction 1‖*(K*D^(ε/2)*((q:ℝ)+1)^(ε/2)):=by gcongr
       _=_:=by dsimp [U]; ring
   have g8:=hl.trans cj
   have sb:0<((q:ℝ)+1)^(ε/2):=Qz i8 _
   have k4:((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)=((q:ℝ)+1)^(-(ε/2)):=by
     rw [<-rpow_add i8]; congr 1; ring
   have dt:U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2))     ≤
       U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):=by
     calc
       U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) =
           ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-(ε/2)):=by
         rw [mul_assoc c,k4]
         dsimp [c]
         field_simp
       _≤ U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):=by simpa only [mul_assoc,mul_left_comm,mul_comm] using g8
   exact (mul_le_mul_iff_left₀ sb).mp ((mul_le_mul_iff_right₀ hU).mp dt)
 · refine ⟨(1-β₀)/(2*(2-β₀)),4032,div_pos (by linarith) (by linarith),?_⟩
   intro q hq χ o6 hχ c4 fw
   apply quadratic_residue_lower_of_no_root hχ c4 iq ka
     (by dsimp [β₀]; linarith) fw
   intro x hx hz
   apply bb
   cases q with
   | zero=>exact (NeZero.ne 0 rfl).elim
   | succ q=>exact ⟨q,χ,o6,hχ,c4,x,hx,hz⟩
lemma finite_positive_lower {ι:Type*} (S:Finset ι) (f:ι → ℝ)
   (hf:∀ i∈S,0<f i):∃ c:ℝ,0<c ∧ ∀ i∈S,c≤f i:=by
 classical
 induction S using Finset.induction_on with
 | empty=>exact ⟨1,zero_lt_one,by simp⟩
 | @insert a S ha ih=>
   obtain ⟨c,hc,x8⟩:=ih (λ i hi↦ hf i (Zc hi))
   refine ⟨min c (f a),lt_min hc (hf a (Zt _ _)),?_⟩
   intro i hi
   rcases Zn.mp hi with rfl|hi
   · exact min_le_right _ _
   · exact (min_le_left _ _).trans (x8 i hi)
lemma LFunction_one_finite_lower (N:ℕ) :
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:ComplexChar q),
     q≤N → χ≠1 → c≤‖χ.LFunction 1‖:=by
 classical
 induction N with
 | zero=>exact ⟨1,zero_lt_one,λ q _ χ hq _↦ (NeZero.ne q (Nat.eq_zero_of_le_zero hq)).elim⟩
 | succ N ih=>
   obtain ⟨c,hc,x8⟩:=ih
   obtain ⟨d,hd,x7⟩:=finite_positive_lower
     ((Finset.univ:Finset (ComplexChar (N+1))).filter (·≠1))
     (λ   χ↦ ‖χ.LFunction 1‖) (λ   χ hχ↦
       Zj.mpr (LFunction_apply_one_ne_zero (Qc.mp hχ).2))
   refine ⟨min c d,lt_min hc hd,?_⟩
   intro q _ χ hq hχ
   rcases Nat.le_succ_iff_eq_or_le.mp hq with rfl|hq
   · exact (min_le_right _ _).trans (x7 χ (by simp [hχ]))
   · exact (min_le_left _ _).trans (x8 q χ hq hχ)
theorem quadratic_siegel {ε:ℝ} (hε:0<ε) (c0:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:ComplexChar q),
     χ.IsPrimitive → χ≠1 → χ^2=1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:=by
 obtain ⟨c,Q₀,hc,x8⟩:=quadratic_siegel_eventual hε c0
 obtain ⟨d,hd,x7⟩:=LFunction_one_finite_lower ⌈Q₀⌉₊
 refine ⟨min c d,lt_min hc hd,?_⟩
 intro q _ χ j2 hχ c4
 by_cases hq:Q₀≤(q:ℝ)+1
 · exact (Qb (min_le_left _ _) (Qp (by positivity) _)).trans
     (x8 q χ j2 hχ c4 hq)
 · have or:q≤⌈Q₀⌉₊:=by
     have:=Xu Q₀
     have:(q:ℝ)≤(⌈Q₀⌉₊:ℝ):=by linarith
     exact_mod_cast this
   have hp:((q:ℝ)+1)^(-ε)≤1:=Real.rpow_le_one_of_one_le_of_nonpos (by have:=Qf (α:=ℝ) q; linarith) (by linarith)
   exact (QA (le_of_lt (lt_min hc hd)) hp).trans
     ((min_le_right _ _).trans (x7 q χ or hχ))
end
-- ZeroFreeBounds
section
section
open Complex Filter Topology Set MeasureTheory Finset
lemma periodic_sum_norm_le_mul {f:ℕ → ℂ} {q:ℕ} {D:ℝ} (hq:0<q) (hD:0≤D)
   (hp:∀ n,f (q+n)=f n) (hz:∑ n∈range q,f n=0)
   (hb:∀ n,‖f n‖≤D) (N:ℕ):‖∑ n∈range N,f n‖≤q*D:=by
 induction N using Nat.strong_induction_on with
 | h N ih=>
   by_cases hN:N<q
   · calc
       _≤∑ n∈range N,‖f n‖:=QF _ _
       _≤∑ _n∈range N,D:=Qd (λ n _↦ hb n)
       _=N*D:=by simp
       _≤ q*D:=Qb (by exact_mod_cast hN.le) hD
   · have he:q+(N-q)=N:=Xi (not_lt.mp hN)
     rw [<-he,sum_range_add,hz,zero_add]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
noncomputable def characterMean {q:ℕ} (χ:ComplexChar q):ℂ:=
 (∑ n∈range q,χ (n:ZMod q))/(q:ℂ)
lemma characterMean_norm_le {q:ℕ} [NeZero q] (χ:ComplexChar q) :
   ‖characterMean χ‖≤1:=by
 rw [characterMean,norm_div,Complex.norm_natCast]
 apply (Zq (by exact_mod_cast NeZero.pos q:(0:ℝ)<q)).mpr
 calc
   _≤∑ n∈range q,‖χ (n:ZMod q)‖:=QF _ _
   _≤∑ _n∈range q,(1:ℝ):=Qd (λ n _↦ χ.norm_le_one _)
   _=q:=by simp
lemma characterMean_eq_zero {q:ℕ} [NeZero q] {χ:ComplexChar q} (hχ:χ≠1) :
   characterMean χ=0:=by simp [characterMean,char_sum_range_zero hχ]
lemma discrepancy_characterMean_bound {q:ℕ} [NeZero q] (χ:ComplexChar q)
   {t:ℝ} (ht:1≤t) :
   ‖seriesError (posCoeffs (λ n↦ χ (n:ZMod q))) (characterMean χ) t‖≤2*q+3:=by
 let c:=characterMean χ
 have hc:‖c‖≤1:=characterMean_norm_le χ
 have hb (n:ℕ):‖χ (n:ZMod q)-c‖≤2:=(QL _ _).trans (by linarith [χ.norm_le_one (n:ZMod q)])
 have hz:∑ n∈range q,(χ (n:ZMod q)-c)=0:=by
   rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
   dsimp [c,characterMean]
   have hq:(q:ℂ)≠0:=by exact_mod_cast NeZero.ne q
   field_simp
   ring
 have hr:=periodic_sum_norm_le_mul (NeZero.pos q) (by norm_num:(0:ℝ)≤2)
   (f:=fun n=>χ (n:ZMod q)-c) (by intro n; simp) hz hb (⌊t⌋₊+1)
 have he:∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c) =
     χ (0:ZMod q)-c+ ∑ n∈Icc 1 ⌊t⌋₊,(χ (n:ZMod q)-c):=by
   rw [Nat.range_succ_eq_Icc_zero,<-Finset.insert_Icc_add_one_left_eq_Icc (zero_le ⌊t⌋₊)]
   simp
   ring
 have k6:0≤t:=by linarith
 have e2:‖(⌊t⌋₊:ℂ)-(t:ℂ)‖≤1:=by
   rw [<-ofReal_nat,<-ofReal_sub,norm_real,norm_eq_abs,
     abs_of_nonpos (sub_nonpos.mpr (Q6 k6))]
   have:=Qy t
   linarith
 have b8:seriesError (posCoeffs (λ n↦ χ (n:ZMod q))) c t =
     (∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c))-(χ 0-c)+c*((⌊t⌋₊:ℂ)-(t:ℂ)):=by
   rw [he]
   simp only [seriesError,sum_posCoeffs,sum_sub_distrib,sum_const,Nat.card_Icc,
     Nat.add_sub_cancel,nsmul_eq_mul]
   ring
 rw [b8]
 calc
   _≤‖∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c)‖+‖χ 0-c‖+‖c*((⌊t⌋₊:ℂ)-(t:ℂ))‖:=
     (Qs _ _).trans (add_le_add (QL _ _) le_rfl)
   _≤(q:ℝ)*2+2+1:=by
     gcongr
     · simpa using hb 0
     · rw [norm_mul]; exact (mul_le_mul hc e2 (norm_nonneg _) Qq).trans_eq (by ring)
   _=_:=by ring
lemma LFunction_regularSeries_characterMean {q:ℕ} [NeZero q] (χ:ComplexChar q)
   {s:ℂ} (hs:1<s.re) :
   χ.LFunction s=regularSeries (posCoeffs (λ n↦ χ (n:ZMod q))) (characterMean χ) s+
     characterMean χ/(s-1):=by
 rw [regularSeries_eq_LSeries_sub (posCoeffs_norm_le (λ n↦ χ.norm_le_one _))
   (by positivity:(0:ℝ)≤2*q+3) (λ t ht↦ discrepancy_characterMean_bound χ ht.le) hs,
   sub_add_cancel,LSeries_posCoeffs,<-χ.LFunction_eq_LSeries hs]
lemma LFunction_deriv_norm_small_power {ε:ℝ} (hε:0<ε) (c0:ε≤1/2) :
   ∃ K:ℝ,0<K ∧ ∀ (q:ℕ) [NeZero q] (χ:ComplexChar q),χ≠1 →
     ∀ s:ℂ,1-ε/2≤ s.re → ‖deriv χ.LFunction s‖≤K*((q+2)*(‖s‖+2))^(2*ε):=by
 obtain ⟨K,hK,h⟩:=regularSeries_deriv_norm_small_power hε c0
 refine ⟨K,hK,?_⟩
 intro q _ χ hχ s hs
 have he:regularSeries (posCoeffs (λ n↦ χ (n:ZMod q))) 0 =ᶠ[𝓝 s] χ.LFunction:=by
   filter_upwards [(Q7.tendsto s).eventually (Z9 (by linarith:0<s.re))] with z hz
   exact regularSeries_character_eq hχ hz
 rw [<-he.deriv_eq]
 have hb:=h _ 0 (q+1) (posCoeffs_zero _) (posCoeffs_norm_le (λ n↦ χ.norm_le_one _))
   (by simp) (by positivity) (λ t _↦ discrepancy_character_bound hχ t) s hs
 convert hb using 1
 congr 3
 ring
noncomputable def regularL {q:ℕ} (χ:ComplexChar q):ℂ → ℂ:=
 regularSeries (posCoeffs (λ n↦ χ (n:ZMod q))) (characterMean χ)
lemma character_line_bounds {ε:ℝ} (hε:0<ε) (c0:ε≤1/2) :
   ∃ K:ℝ,1≤K ∧ ∀ (q:ℕ) [NeZero q] (χ:ComplexChar q) (t:ℝ),
     (∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖regularL χ s‖≤K*((q+2)*(|t|+2))^(2*ε)) ∧
     (χ≠1 → ∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖deriv χ.LFunction s‖≤K*((q+2)*(|t|+2))^(2*ε)):=by
 obtain ⟨K₀,n9,h₀⟩:=regularSeries_norm_small_power hε c0
 obtain ⟨K₁,fa,h₁⟩:=LFunction_deriv_norm_small_power hε c0
 let K:=1+K₀*8^(2*ε)+K₁*4^(2*ε)
 have j4:0≤K₀*8^(2*ε):=by positivity
 have uk:0≤K₁*4^(2*ε):=by positivity
 have hK:1≤K:=by dsimp [K]; linarith
 refine ⟨K,hK,?_⟩
 intro q _ χ t
 have hq:(0:ℝ)≤q:=Qf q
 have ht:0≤|t|:=Qg t
 have hp:0≤((q:ℝ)+2)*(|t|+2):=by positivity
 have he:0≤2*ε:=by positivity
 constructor
 · intro s hs hn
   have hb:=h₀ _ (characterMean χ) (2*q+3) (posCoeffs_zero _)
     (posCoeffs_norm_le (λ n↦ χ.norm_le_one _)) (characterMean_norm_le χ)
     (by positivity) (λ t ht↦ discrepancy_characterMean_bound χ ht) s (by linarith)
   change ‖regularL χ s‖≤_ at hb
   have n7:(2*q+3+1)*(‖s‖+2)≤8*(((q:ℝ)+2)*(|t|+2)):=by
     nlinarith [Qe (show (0:ℝ)≤2*q+4 by positivity) (QN.mpr hn)]
   calc
     _≤ K₀*((2*q+3+1)*(‖s‖+2))^(2*ε):=hb
     _≤ K₀*(8*(((q:ℝ)+2)*(|t|+2)))^(2*ε):=
       Qa (rpow_le_rpow (by positivity) n7 he) n9.le
     _=(K₀*8^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):=by rw [mul_rpow (by norm_num) hp]; ring
     _≤_:=by gcongr; dsimp [K]; linarith
 · intro hχ s hs hn
   have hb:=h₁ q χ hχ s (by linarith)
   have n7:(q+2)*(‖s‖+2)≤4*(((q:ℝ)+2)*(|t|+2)):=by
     nlinarith [Qe (show (0:ℝ)≤q+2 by positivity) (QN.mpr hn)]
   calc
     _≤ K₁*((q+2)*(‖s‖+2))^(2*ε):=hb
     _≤ K₁*(4*(((q:ℝ)+2)*(|t|+2)))^(2*ε):=
       Qa (rpow_le_rpow (by positivity) n7 he) fa.le
     _=(K₁*4^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):=by rw [mul_rpow (by norm_num) hp]; ring
     _≤_:=by gcongr; dsimp [K]; linarith
lemma line_growth_lipschitz {f:ℂ → ℂ} {t D:ℝ} (hf:Differentiable ℂ f)
   (hb:∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv f s‖≤D)
   {z w:ℂ} (hz:1≤ z.re) (hw:1≤ w.re)
   (nk:‖z‖+2≤4*(|t|+2)) (nv:‖w‖+2≤4*(|t|+2)) :
   ‖f z-f w‖≤D*‖z-w‖:=by
 let S:={s:ℂ | 1≤ s.re} ∩ closedBall 0 (4*(|t|+2)-2)
 have hS:Convex ℝ S:=(convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
 apply QV (s:=S) (λ z _↦ hf z) ?_ hS
     ⟨hw,by simp [mem_closedBall,dist_zero_right]; linarith⟩
     ⟨hz,by simp [mem_closedBall,dist_zero_right]; linarith⟩
 intro s hs
 exact hb s hs.1 (by have:=hs.2; simp only [mem_closedBall,dist_zero_right] at this; linarith)
end
lemma three_four_one_lower {a D E:ℝ} (ha:0≤a) (hD:1≤D) (hE:1≤E)
   (h:∀ δ:ℝ,0<δ → δ≤1 → 1≤(2*D/δ)^3*(a+D*δ)^4*E) :
   1/(256*D^6*E)≤a:=by
 have vr:0<D:=by linarith
 have vp:0<E:=by linarith
 let δ:=1/(256*D^7*E)
 have hδ:0<δ:=by dsimp [δ]; positivity
 have d8:δ≤1:=by
   have hp:(1:ℝ)≤D^7:=one_le_pow₀ hD
   have a6:(1:ℝ)≤D^7*E:=Qv hp hE
   dsimp [δ]
   apply (Zq (by positivity)).mpr
   linarith
 have he:1/(256*D^6*E)=D*δ:=by dsimp [δ]; field_simp
 rw [he]
 by_contra! jn
 have hb:a+D*δ≤2*D*δ:=by linarith
 have hh:=h δ hδ d8
 have hu:(2*D/δ)^3*(a+D*δ)^4*E≤(2*D/δ)^3*(2*D*δ)^4*E:=by gcongr
 have hv:(2*D/δ)^3*(2*D*δ)^4*E=1/2:=by dsimp [δ]; field_simp; norm_num
 rw [hv] at hu
 linarith
open Complex Filter Topology Finset
lemma line_sample_norm {δ t u:ℝ} (hδ:0≤δ) (d8:δ≤1) (hu:|u|≤2*|t|) :
   ‖(1:ℂ)+δ+I*u‖+2≤4*(|t|+2):=by
 have h:=Xd ((1:ℂ)+δ+I*u)
 simp only [Complex.add_re,Complex.one_re,ofReal_re,mul_re,I_re,
   I_im,ofReal_im,mul_zero,zero_mul,sub_self,add_zero,add_im,
   one_im,mul_im,one_mul,zero_add] at h
 rw [Qi (by linarith:(0:ℝ)≤1+δ)] at h
 linarith [Qg t]
lemma LFunction_norm_le_regular_add_pole {q:ℕ} [NeZero q] (χ:ComplexChar q)
   {s:ℂ} (hs:1<s.re) :
   ‖χ.LFunction s‖≤‖regularL χ s‖+1/‖s-1‖:=by
 rw [LFunction_regularSeries_characterMean χ hs]
 apply (Qs _ _).trans
 dsimp [regularL]
 apply add_le_add le_rfl
 rw [norm_div]
 exact Qh (characterMean_norm_le χ) (norm_nonneg _)
lemma regularL_eq_nonprincipal {q:ℕ} [NeZero q] {χ:ComplexChar q}
   (hχ:χ≠1) {s:ℂ} (hs:0<s.re):regularL χ s=χ.LFunction s:=by
 rw [regularL,characterMean_eq_zero hχ,regularSeries_character_eq hχ hs]
lemma nonprincipal_line_lower_aux {q:ℕ} [NeZero q] {χ:ComplexChar q}
   (hχ:χ≠1) {t c K P:ℝ} (hc:0<c) (_hc1:c≤1) (hK:1≤K) (hP:1≤P)
   (hr:∀ ψ:ComplexChar q,∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖regularL ψ s‖≤K*P)
   (hd:∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
   (cl:χ^2=1 → c/P≤‖χ.LFunction 1‖) :
   min (c/2) (1/(256*K^6*(K+K/c)))/P^8≤‖χ.LFunction (1+I*t)‖:=by
 have h6:0<K:=by linarith
 have s9:0<P:=by linarith
 have vc:0<K+K/c:=by positivity
 have bh:1≤K*P:=Qv hK hP
 have c7:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):=by
   simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl Qq (by linarith [Qg t])
 have n4:‖(1:ℂ)‖+2≤4*(|t|+2):=by norm_num; linarith [Qg t]
 by_cases b4:χ^2=1 ∧ |t|≤c/(2*K*P^2)
 · have d3:=line_growth_lipschitz (diffL hχ) hd
     (z:=1) (w:=1+I*t) (by simp) (by simp) n4 c7
   have a4:‖(1:ℂ)-(1+I*t)‖=|t|:=by
     rw [show (1:ℂ)-(1+I*t)=-(I*t) by ring,norm_neg,norm_mul,Complex.norm_I,one_mul,
       norm_real,norm_eq_abs]
   rw [a4] at d3
   have qm:‖χ.LFunction 1-χ.LFunction (1+I*t)‖≤c/(2*P):=by
     calc
       _≤ K*P*|t|:=d3
       _≤ K*P*(c/(2*K*P^2)):=Qa b4.2 (by positivity)
       _=_:=by field_simp
   have m6:c/(2*P)≤‖χ.LFunction (1+I*t)‖:=by
     have d4:=Qs (χ.LFunction 1-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
     rw [sub_add_cancel] at d4
     have he:c/P=2*(c/(2*P)):=by ring
     have kg:=cl b4.1
     rw [he] at kg
     linarith
   have ev:P≤P^8:=by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤8 by norm_num)
   calc
     _≤(c/2)/P^8:=Qh (min_le_left _ _) (by positivity)
     _≤(c/2)/P:=Qt (by positivity) s9 ev
     _=c/(2*P):=by ring
     _≤_:=m6
 · have sl:1/(256*(K*P)^6*((K+K/c)*P^2))≤‖χ.LFunction  (1+I*t)‖:=by
     apply three_four_one_lower (norm_nonneg _) bh
       (Qv (by linarith [div_pos h6 hc]) (one_le_pow₀ hP))
     intro δ hδ d8
     have uf:((1:ℂ)+δ+I*t).re=1+δ:=by simp
     have t7:((1:ℂ)+δ+2*I*t).re=1+δ:=by simp
     have p5:=line_sample_norm hδ.le d8 (t:=t) (u:=t) (by linarith [Qg t])
     have cw:‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2):=by
       simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
         line_sample_norm hδ.le d8 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
     have c3:‖principalL q (1+δ)‖≤2*(K*P)/δ:=by
       have hn:‖(1:ℂ)+δ‖+2≤4*(|t|+2):=by
         simpa using line_sample_norm hδ.le d8 (t:=t) (u:=0) (by simp)
       have f6:=hr (1:ComplexChar q) (1+δ) (by simp; linarith) hn
       have hp:=LFunction_norm_le_regular_add_pole (1:ComplexChar q)
         (s:=1+δ) (by simp; linarith)
       have b6:‖(1:ℂ)+δ-1‖=δ:=by simp [norm_real,norm_eq_abs,Qu hδ]
       rw [b6] at hp
       change ‖LFunction (1:ComplexChar q) (1+δ)‖≤_
       apply (hp.trans (add_le_add f6 le_rfl)).trans
       apply (le_div_iff₀ hδ).mpr
       have hd:(K*P)*δ≤K*P:=QA (by positivity) d8
       field_simp
       nlinarith
     have vm:‖χ.LFunction (1+δ+I*t)‖≤‖χ.LFunction (1+I*t)‖+(K*P)*δ:=by
       have hl:=line_growth_lipschitz (diffL hχ) hd
         (z:=1+δ+I*t) (w:=1+I*t) (by simp; linarith) (by simp) p5 c7
       have b6:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:=by
         rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,norm_real,norm_eq_abs,Qu hδ]
       rw [b6] at hl
       have ht:=Qs (χ.LFunction (1+δ+I*t)-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
       rw [sub_add_cancel] at ht
       linarith
     have so:‖(χ^2).LFunction  (1+δ+2*I*t)‖≤(K+K/c)*P^2:=by
       by_cases c4:χ^2=1
       · have ht:c/(2*K*P^2)< |t|:=lt_of_not_ge (λ ht↦ b4 ⟨c4,ht⟩)
         have k6:0< |t|:=(by positivity:0<c/(2*K*P^2)).trans ht
         have hp:=LFunction_norm_le_regular_add_pole (χ^2) (s:=1+δ+2*I*t) (by rw [t7]; linarith)
         have hn:2*|t|≤‖(1:ℂ)+δ+2*I*t-1‖:=by
           have h:=QW ((1:ℂ)+δ+2*I*t-1)
           simpa [abs_mul] using h
         have g5:1/‖(1:ℂ)+δ+2*I*t-1‖≤K*P^2/c:=by
           apply (Qt Qq (by positivity:0<2*|t|) hn).trans
           apply (div_le_iff₀ (by positivity:0<2*|t|)).mpr
           have p2:=(div_lt_iff₀ (by positivity:0<2*K*P^2)).mp ht
           rw [Zx]
           apply (le_div_iff₀ hc).mpr
           nlinarith
         have f6:=hr (χ^2) (1+δ+2*I*t) (by rw [t7]; linarith) cw
         have ew:P≤P^2:=by nlinarith
         have h:=hp.trans (add_le_add f6 g5)
         apply h.trans
         calc
           K*P+K*P^2/c≤ K*P^2+K*P^2/c:=add_le_add (Qa ew h6.le) le_rfl
           _=_:=by ring
       · have f6:=hr (χ^2) (1+δ+2*I*t) (by rw [t7]; linarith) cw
         rw [regularL_eq_nonprincipal c4 (by rw [t7]; linarith)] at f6
         have ew:P≤P^2:=by nlinarith
         exact f6.trans (by nlinarith [Qa ew h6.le,div_pos h6 hc])
     have b2:=χ.norm_LFunction_product_ge_one hδ t
     simp only [norm_mul,norm_pow] at b2
     exact b2.trans (by gcongr)
   calc
     _≤(1/(256*K^6*(K+K/c)))/P^8:=Qh (min_le_right _ _) (by positivity)
     _=1/(256*(K*P)^6*((K+K/c)*P^2)):=by field_simp
     _≤_:=sl
lemma nonprincipal_line_lower {ε:ℝ} (hε:0<ε) (c0:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:ComplexChar q),
     χ.IsPrimitive → χ≠1 → ∀ t:ℝ,
       c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (1+I*t)‖:=by
 obtain ⟨K,hK,j0⟩:=character_line_bounds (by linarith:0<ε/16) (by linarith:ε/16≤1/2)
 obtain ⟨c₀,eb,bp⟩:=quadratic_siegel (by linarith:0<ε/8) (by linarith:ε/8≤1)
 let c:=min c₀ 1
 have hc:0<c:=lt_min eb zero_lt_one
 have qs:c≤1:=min_le_right _ _
 let d:=min (c/2) (1/(256*K^6*(K+K/c)))
 have h6:0<K:=by linarith
 have hd:0<d:=by dsimp [d]; positivity
 refine ⟨d,hd,?_⟩
 intro q _ χ j2 hχ t
 let X:ℝ:=((q:ℝ)+2)*(|t|+2)
 let P:ℝ:=X^(ε/8)
 have hX:1≤X:=by dsimp [X]; nlinarith [Qf (α:=ℝ) q,Qg t]
 have d7:0<X:=by linarith
 have hP:1≤P:=one_le_rpow hX (by positivity)
 have he:2*(ε/16)=ε/8:=by ring
 have cl:χ^2=1  → c/P≤‖χ.LFunction 1‖:=by
   intro c4
   have hq:(q:ℝ)+1≤X:=by dsimp [X]; nlinarith [Qf (α:=ℝ) q,Qg t]
   calc
     c/P=c*X^(-(ε/8)):=by rw [rpow_neg d7.le]; rfl
     _≤ c₀*((q:ℝ)+1)^(-(ε/8)):=by
       apply mul_le_mul (min_le_left _ _) (QK (by positivity) hq (by linarith))
         (Qp d7.le _) eb.le
     _≤_:=bp q χ j2 hχ c4
 have hh:=nonprincipal_line_lower_aux hχ hc qs hK hP
   (λ ψ s hs hn↦ by simpa only [he] using (j0 q ψ t).1 s hs hn)
   (λ s hs hn↦ by simpa only [he] using (j0 q χ t).2 hχ s hs hn) cl
 have ev:P^8=X^ε:=by
   dsimp [P]
   rw [<-rpow_mul_natCast d7.le]
   congr 1
   norm_num
 change d/P^8≤_ at hh
 rw [ev] at hh
 change d*X^(-ε)≤_
 simpa only [rpow_neg d7.le,div_eq_mul_inv] using hh
lemma character_interior_lower {q:ℕ} [NeZero q] (χ:ComplexChar q)
   {t K P δ:ℝ} (hK:1≤K) (hP:1≤P) (hδ:0<δ) (d8:δ≤1)
   (hr:∀ ψ:ComplexChar q,∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖regularL ψ s‖≤K*P) :
   δ/(2*K*P)≤‖χ.LFunction (1+δ+I*t)‖:=by
 have bh:1≤K*P:=Qv hK hP
 have mw:0<K*P:=by linarith
 have hb (ψ:ComplexChar q) (u:ℝ) (hu:|u|≤2*|t|) :
     ‖ψ.LFunction (1+δ+I*u)‖≤2*K*P/δ:=by
   have hp:=LFunction_norm_le_regular_add_pole ψ (s:=1+δ+I*u) (by simp; linarith)
   have hn:δ≤‖(1:ℂ)+δ+I*u-1‖:=by
     simpa using QO ((1:ℂ)+δ+I*u-1)
   have f6:=hr ψ (1+δ+I*u) (by simp; linarith) (line_sample_norm hδ.le d8 hu)
   have g5:=Qt Qq hδ hn
   apply (hp.trans (add_le_add f6 g5)).trans
   apply (le_div_iff₀ hδ).mpr
   have hd:=QA mw.le d8
   have he:(K*P+1/δ)*δ=K*P*δ+1:=by field_simp
   rw [he]
   nlinarith
 have h0:‖principalL q (1+δ)‖≤2*K*P/δ:=by
   simpa using hb (1:ComplexChar q) 0 (by simp)
 have h2:‖(χ^2).LFunction (1+δ+2*I*t)‖≤2*K*P/δ:=by
   simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using hb (χ^2) (2*t) (by rw [abs_mul]; norm_num)
 have hh:=χ.norm_LFunction_product_ge_one hδ t
 simp only [norm_mul,norm_pow] at hh
 have hu:1≤(2*K*P/δ)^3*‖χ.LFunction (1+δ+I*t)‖^4*(2*K*P/δ):=hh.trans (by gcongr)
 have hp:(1:ℝ)^4≤((2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖)^4:=by convert hu using 1 <;> ring
 have hv:=le_of_pow_le_pow_left₀ (by norm_num:(4:ℕ)≠0) (by positivity) hp
 apply (div_le_iff₀ (by positivity:0<2*K*P)).mpr
 have he:(2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖=(‖χ.LFunction (1+δ+I*t)‖*(2*K*P))/δ:=by ring
 rw [he] at hv
 simpa only [one_mul] using (le_div_iff₀ hδ).mp hv
lemma nonprincipal_strip_lower_aux {q:ℕ} [NeZero q] {χ:ComplexChar q}
   (hχ:χ≠1) {t c K P δ:ℝ} (hc:0<c) (hK:1≤K) (hP:1≤P)
   (hδ:0≤δ) (d8:δ≤1)
   (hr:∀ ψ:ComplexChar q,∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖regularL ψ s‖≤K*P)
   (hd:∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
   (hl:c/P≤‖χ.LFunction (1+I*t)‖) :
   (c/(4*K^2))/P^3≤‖χ.LFunction (1+δ+I*t)‖:=by
 have h6:0<K:=by linarith
 have s9:0<P:=by linarith
 by_cases i0:δ≤c/(2*K*P^2)
 · have c7:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):=by
     simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl Qq (by linarith [Qg t])
   have p5:=line_sample_norm hδ d8 (t:=t) (u:=t) (by linarith [Qg t])
   have q5:=line_growth_lipschitz (diffL hχ) hd
     (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) c7 p5
   have a4:‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:=by
     rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,norm_real,norm_eq_abs,Qi hδ]
   rw [a4] at q5
   have x7:‖χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)‖≤c/(2*P):=by
     apply q5.trans
     calc
       K*P*δ≤ K*P*(c/(2*K*P^2)):=Qa i0 (by positivity)
       _=_:=by field_simp
   have d4:=Qs (χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)) (χ.LFunction (1+δ+I*t))
   rw [sub_add_cancel] at d4
   have ci:c/(2*P)≤‖χ.LFunction (1+δ+I*t)‖:=by
     have he:c/P=2*(c/(2*P)):=by ring
     rw [he] at hl
     linarith
   apply le_trans ?_ ci
   rw [Ww]
   apply Qt hc.le (by positivity)
   have r2:P≤P^3:=by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
   have ss:1≤K^2:=one_le_pow₀ hK
   nlinarith [Qa r2 (show (0:ℝ)≤4*K^2 by positivity)]
 · have cf:0<δ:=(by positivity:0<c/(2*K*P^2)).trans (lt_of_not_ge i0)
   apply le_trans ?_ (character_interior_lower χ hK hP cf d8 hr)
   calc
     (c/(4*K^2))/P^3=(c/(2*K*P^2))/(2*K*P):=by field_simp; norm_num
     _≤ δ/(2*K*P):=Qh (le_of_not_ge i0) (by positivity)
lemma nonprincipal_strip_lower {ε:ℝ} (hε:0<ε) (c0:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:ComplexChar q),
     χ.IsPrimitive → χ≠1 → ∀ σ t:ℝ,1≤σ → σ≤2 →
       c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (σ+I*t)‖:=by
 obtain ⟨K,hK,hg⟩:=character_line_bounds (by linarith:0<ε/6) (by linarith:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:=nonprincipal_line_lower (by linarith:0<ε/3) (by linarith:ε/3≤1)
 have h6:0<K:=by linarith
 refine ⟨c/(4*K^2),by positivity,?_⟩
 intro q _ χ j2 hχ σ t hσ c5
 let X:ℝ:=((q:ℝ)+2)*(|t|+2)
 let P:ℝ:=X^(ε/3)
 have hX:1≤X:=by dsimp [X]; nlinarith [Qf (α:=ℝ) q,Qg t]
 have d7:0<X:=by linarith
 have hP:1≤P:=one_le_rpow hX (by positivity)
 have he:2*(ε/6)=ε/3:=by ring
 have w7:c/P≤‖χ.LFunction (1+I*t)‖:=by
   have hh:=hl q χ j2 hχ t
   change c*X^(-(ε/3))≤_ at hh
   change c/X^(ε/3)≤_
   simpa only [rpow_neg d7.le,div_eq_mul_inv] using hh
 have hb:=nonprincipal_strip_lower_aux hχ hc hK hP (δ:=σ-1) (by linarith) (by linarith)
   (λ ψ s hs hn↦ by simpa only [he] using (hg q ψ t).1 s hs hn)
   (λ s hs hn↦ by simpa only [he] using (hg q χ t).2 hχ s hs hn) w7
 have r2:P^3=X^ε:=by dsimp [P]; rw [<-rpow_mul_natCast d7.le]; congr 1; norm_num
 rw [r2] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:=by push_cast; ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [rpow_neg d7.le,div_eq_mul_inv] using hb
end
-- PrincipalGrowth
section
open Complex Filter Topology
lemma zetaRegular_bounds {ε:ℝ} (hε:0 < ε) (c0:ε≤1/2) :
   ∃ K:ℝ,1≤ K ∧ ∀ s:ℂ,1-ε/2≤ s.re →
     ‖zetaRegular s‖≤ K*(‖s‖+2)^(2*ε) ∧
     ‖deriv zetaRegular s‖≤ K*(‖s‖+2)^(2*ε):=by
 obtain ⟨K₀,n9,h₀⟩:=regularSeries_norm_small_power hε c0
 obtain ⟨K₁,fa,h₁⟩:=regularSeries_deriv_norm_small_power hε c0
 let K:=1+(K₀+K₁)*2^(2*ε)
 have hK:1≤ K:=by dsimp [K]; linarith [show 0 < (K₀+K₁)*2^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro s hs
 have j8:=h₀ _ 1 1 (posCoeffs_zero _) (posCoeffs_norm_le (by simp))
   (by simp) Qq (λ t ht↦ discrepancy_constant_bound ht) s (by linarith)
 have g6:=h₁ _ 1 1 (posCoeffs_zero _) (posCoeffs_norm_le (by simp))
   (by simp) Qq (λ t ht↦ discrepancy_constant_bound ht) s hs
 change ‖zetaRegular s‖≤_ at j8
 change ‖deriv zetaRegular s‖≤_ at g6
 norm_num only [one_add_one_eq_two] at j8 g6
 rw [mul_rpow (by norm_num) (by positivity)] at j8 g6
 constructor
 · apply j8.trans
   have hc:K₀*2^(2*ε)≤ K:=by dsimp [K]; nlinarith [Qz (by norm_num:(0:ℝ)<2) (2*ε)]
   calc
     _=(K₀*2^(2*ε))*(‖s‖+2)^(2*ε):=by ring
     _≤_:=Qb hc (by positivity)
 · apply g6.trans
   have hc:K₁*2^(2*ε)≤ K:=by dsimp [K]; nlinarith [Qz (by norm_num:(0:ℝ)<2) (2*ε)]
   calc
     _=(K₁*2^(2*ε))*(‖s‖+2)^(2*ε):=by ring
     _≤_:=Qb hc (by positivity)
lemma zeta_deriv_eq_regular {s:ℂ} (hs:0 < s.re) (c6:s≠1) :
   deriv riemannZeta s=deriv zetaRegular s-1/(s-1)^2:=by
 have he:riemannZeta =ᶠ[𝓝 s] λ z↦ zetaRegular z+1/(z-1):=by
   filter_upwards [(Q7.tendsto s).eventually (Z9 hs),
     eventually_ne_nhds c6] with z hz n0
   rw [zetaRegular_eq hz n0,sub_add_cancel]
 rw [he.deriv_eq]
 have hd:=(hasDerivAt_const s (1:ℂ)).div ((hasDerivAt_id s).sub_const 1) (Xq.mpr c6)
 have hh:=(zetaRegular_differentiableAt hs).hasDerivAt.add hd
 simpa only [Pi.add_def,Pi.div_def,id_eq,zero_mul,one_mul,zero_sub,neg_div,sub_eq_add_neg,zero_add] using hh.deriv
lemma horizontal_lipschitz {f:ℂ → ℂ} {t D:ℝ}
   (hf:∀ s:ℂ,1≤ s.re → s.im=t → DifferentiableAt ℂ f s)
   (hb:∀ s:ℂ,1≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv f s‖≤ D)
   {z w:ℂ} (hz:1≤ z.re) (hw:1≤ w.re) (nj:z.im=t) (nu:w.im=t)
   (nk:‖z‖+2≤4*(|t|+2)) (nv:‖w‖+2≤4*(|t|+2)) :
   ‖f z-f w‖≤ D*‖z-w‖:=by
 let S:=({s:ℂ | 1≤ s.re} ∩ {s:ℂ | s.im=t}) ∩ closedBall 0 (4*(|t|+2)-2)
 have hi:Convex ℝ {s:ℂ | s.im=t}:=convex_hyperplane (.mk add_im Complex.smul_im) t
 have hS:Convex ℝ S:=((convex_halfSpace_re_ge 1).inter hi).inter (convex_closedBall 0 _)
 apply QV (s:=S) (λ z hz↦ hf z hz.1.1 hz.1.2) ?_ hS
   ⟨⟨hw,nu⟩,by simp [mem_closedBall,dist_zero_right]; linarith⟩
   ⟨⟨hz,nj⟩,by simp [mem_closedBall,dist_zero_right]; linarith⟩
 intro s hs
 exact hb s hs.1.1 hs.1.2 (by have:=hs.2; simp only [mem_closedBall,dist_zero_right] at this; linarith)
lemma zeta_high_line_bounds {ε:ℝ} (hε:0 < ε) (c0:ε≤1/2) :
   ∃ K:ℝ,1≤ K ∧ ∀ t:ℝ,1 ≤ |t| →
     (∀ ψ:ComplexChar 1,∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖regularL ψ s‖≤ K*(|t|+2)^(2*ε)) ∧
     (∀ s:ℂ,1≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) →
       ‖deriv riemannZeta s‖≤ K*(|t|+2)^(2*ε)):=by
 obtain ⟨K₀,n9,h₀⟩:=character_line_bounds hε c0
 obtain ⟨K₁,fa,h₁⟩:=zetaRegular_bounds hε c0
 let K:=K₀*3^(2*ε)+K₁*4^(2*ε)+1
 have ty:0 < K₀:=by linarith
 have tx:0 < K₁:=by linarith
 have hK:1≤ K:=by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity,show 0 < K₁*4^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro t ht
 have hP:1≤(|t|+2)^(2*ε):=one_le_rpow (by linarith [Qg t]) (by positivity)
 constructor
 · intro ψ s hs hn
   have hb:=(h₀ 1 ψ t).1 s hs hn
   norm_num only [cast_one,show (1:ℝ)+2=3 by norm_num] at hb
   rw [mul_rpow (by norm_num) (by positivity)] at hb
   apply hb.trans
   have hc:K₀*3^(2*ε)≤ K:=by dsimp [K]; linarith [show 0 < K₁*4^(2*ε) by positivity]
   convert Qb hc (by positivity:0≤(|t|+2)^(2*ε)) using 1
   ring
 · intro s hs f7 hn
   have c6:s≠1:=by intro h; simp [h] at f7; rw [<-f7] at ht; norm_num at ht
   have hd:=(h₁ s (by linarith)).2
   have b6:1≤‖s-1‖:=by
     have h:=QW (s-1)
     simp only [Complex.sub_im,one_im,sub_zero,f7] at h
     exact ht.trans h
   have g5:‖(1:ℂ)/(s-1)^2‖≤1:=by
     simp only [norm_div,norm_one,norm_pow]
     exact div_le_one_of_le₀ (one_le_pow₀ b6) (by positivity)
   rw [zeta_deriv_eq_regular (by linarith) c6]
   apply (QL _ _).trans
   have a4:=rpow_le_rpow (by positivity:0≤‖s‖+2) hn (by positivity:0≤2*ε)
   rw [mul_rpow (by norm_num) (by positivity)] at a4
   have hc:K₁*4^(2*ε)+1≤ K:=by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity]
   calc
     _≤ K₁*(‖s‖+2)^(2*ε)+1:=add_le_add hd g5
     _≤(K₁*4^(2*ε))*(|t|+2)^(2*ε)+(|t|+2)^(2*ε):=by nlinarith
     _=(K₁*4^(2*ε)+1)*(|t|+2)^(2*ε):=by ring
     _≤_:=Qb hc (by positivity)
lemma zeta_high_line_lower_aux {t K P:ℝ} (ht:1 ≤ |t|) (hK:1≤ K) (hP:1≤ P)
   (hr:∀ ψ:ComplexChar 1,∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖regularL ψ s‖≤ K*P)
   (hd:∀ s:ℂ,1≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv riemannZeta s‖≤ K*P) :
   (1/(512*K^7))/P^7≤‖riemannZeta (1+I*t)‖:=by
 have h6:0 < K:=by linarith
 have s9:0 < P:=by linarith
 have bh:1≤ K*P:=Qv hK hP
 have hh:1/(256*(K*P)^6*(2*K*P))≤‖riemannZeta (1+I*t)‖:=by
   apply three_four_one_lower (norm_nonneg _) bh (by linarith)
   intro δ hδ d8
   have c7:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):=by
     simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl Qq (by linarith [Qg t])
   have p5:=line_sample_norm hδ.le d8 (t:=t) (u:=t) (by linarith [Qg t])
   have c3:‖principalL 1 (1+δ)‖≤2*(K*P)/δ:=by
     have hn:‖(1:ℂ)+δ‖+2≤4*(|t|+2):=by
       simpa using line_sample_norm hδ.le d8 (t:=t) (u:=0) (by simp)
     have f6:=hr 1 (1+δ) (by simp; linarith) hn
     have hp:=LFunction_norm_le_regular_add_pole (1:ComplexChar 1)
       (s:=1+δ) (by simp; linarith)
     have b6:‖(1:ℂ)+δ-1‖=δ:=by simp [norm_real,norm_eq_abs,Qu hδ]
     rw [b6] at hp
     change ‖LFunction (1:ComplexChar 1) (1+δ)‖≤_
     apply (hp.trans (add_le_add f6 le_rfl)).trans
     apply (le_div_iff₀ hδ).mpr
     have hd:=QA (by positivity:0≤ K*P) d8
     field_simp
     nlinarith
   have b3:‖riemannZeta (1+δ+I*t)‖≤‖riemannZeta (1+I*t)‖+(K*P)*δ:=by
     have hf (s:ℂ) (_hs:1≤ s.re) (f7:s.im=t):DifferentiableAt ℂ riemannZeta s:=by
       apply differentiableAt_riemannZeta
       intro hs
       simp [hs] at f7
       rw [<-f7] at ht
       norm_num at ht
     have hl:=horizontal_lipschitz hf hd (z:=1+δ+I*t) (w:=1+I*t)
       (by simp; linarith) (by simp) (by simp) (by simp) p5 c7
     have b6:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:=by
       rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,norm_real,norm_eq_abs,Qu hδ]
     rw [b6] at hl
     have hh:=Qs (riemannZeta (1+δ+I*t)-riemannZeta (1+I*t)) (riemannZeta (1+I*t))
     rw [sub_add_cancel] at hh
     linarith
   have so:‖riemannZeta  (1+δ+2*I*t)‖≤2*K*P:=by
     have hn:‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2):=by
       simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
         line_sample_norm hδ.le d8 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
     have hp:=LFunction_norm_le_regular_add_pole (1:ComplexChar 1)
       (s:=1+δ+2*I*t) (by simp; linarith)
     rw [LFunction_modOne_eq] at hp
     have f6:=hr 1 (1+δ+2*I*t) (by simp; linarith) hn
     have b6:1≤‖(1:ℂ)+δ+2*I*t-1‖:=by
       have hb:=QW ((1:ℂ)+δ+2*I*t-1)
       simp [abs_mul] at hb
       linarith
     have g5:1/‖(1:ℂ)+δ+2*I*t-1‖≤1:=div_le_one_of_le₀ b6 (norm_nonneg _)
     linarith
   have b2:=(1:ComplexChar 1).norm_LFunction_product_ge_one hδ t
   simp only [one_pow,LFunction_modOne_eq,norm_mul,norm_pow] at b2
   have tw:‖riemannZeta (1+δ)‖≤2*(K*P)/δ:=by
     simpa only [principalL,LFunction_modOne_eq] using c3
   exact b2.trans (by gcongr)
 convert hh using 1
 field_simp
 ring
lemma zeta_high_line_lower {ε:ℝ} (hε:0 < ε) (c0:ε≤1) :
   ∃ c:ℝ,0 < c ∧ ∀ t:ℝ,1 ≤ |t| →
     c*(|t|+2)^(-ε)≤‖riemannZeta (1+I*t)‖:=by
 obtain ⟨K,hK,hg⟩:=zeta_high_line_bounds (by linarith:0 < ε/14) (by linarith:ε/14≤1/2)
 have h6:0 < K:=by linarith
 refine ⟨1/(512*K^7),by positivity,?_⟩
 intro t ht
 let P:ℝ:=(|t|+2)^(ε/7)
 have hP:1≤ P:=one_le_rpow (by linarith [Qg t]) (by positivity)
 have he:2*(ε/14)=ε/7:=by ring
 have hh:=zeta_high_line_lower_aux ht hK hP
   (λ ψ s hs hn↦ by simpa only [he] using (hg t ht).1 ψ s hs hn)
   (λ s hs f7 hn↦ by simpa only [he] using (hg t ht).2 s hs f7 hn)
 have sg:P^7=(|t|+2)^ε:=by
   dsimp [P]
   rw [<-rpow_mul_natCast (by positivity:0 ≤ |t|+2)]
   congr 1
   norm_num
 rw [sg] at hh
 simpa only [rpow_neg (by positivity:0 ≤ |t|+2),div_eq_mul_inv] using hh
lemma zeta_high_strip_lower_aux {t c K P δ:ℝ} (ht:1 ≤ |t|) (hc:0<c) (hK:1≤K) (hP:1≤P)
   (hδ:0≤δ) (d8:δ≤1)
   (hr:∀ ψ:ComplexChar 1,∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖regularL ψ s‖≤K*P)
   (hd:∀ s:ℂ,1≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv riemannZeta s‖≤K*P)
   (hl:c/P≤‖riemannZeta (1+I*t)‖) :
   (c/(4*K^2))/P^3≤‖riemannZeta (1+δ+I*t)‖:=by
 have h6:0<K:=by linarith
 have s9:0<P:=by linarith
 by_cases i0:δ≤c/(2*K*P^2)
 · have c7:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):=by
     simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl Qq (by linarith [Qg t])
   have p5:=line_sample_norm hδ d8 (t:=t) (u:=t) (by linarith [Qg t])
   have hf (s:ℂ) (_hs:1≤ s.re) (f7:s.im=t):DifferentiableAt ℂ riemannZeta s:=by
     apply differentiableAt_riemannZeta
     intro hs
     simp [hs] at f7
     rw [<-f7] at ht
     norm_num at ht
   have q5:=horizontal_lipschitz hf hd
     (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) (by simp) (by simp) c7 p5
   have a4:‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:=by
     rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,norm_real,norm_eq_abs,Qi hδ]
   rw [a4] at q5
   have x7:‖riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)‖≤c/(2*P):=by
     apply q5.trans
     calc
       K*P*δ≤ K*P*(c/(2*K*P^2)):=Qa i0 (by positivity)
       _=_:=by field_simp
   have d4:=Qs (riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)) (riemannZeta (1+δ+I*t))
   rw [sub_add_cancel] at d4
   have ci:c/(2*P)≤‖riemannZeta (1+δ+I*t)‖:=by
     have he:c/P=2*(c/(2*P)):=by ring
     rw [he] at hl
     linarith
   apply le_trans ?_ ci
   rw [Ww]
   apply Qt hc.le (by positivity)
   have r2:P≤P^3:=by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
   have ss:1≤K^2:=one_le_pow₀ hK
   nlinarith [Qa r2 (show (0:ℝ)≤4*K^2 by positivity)]
 · have cf:0<δ:=(by positivity:0<c/(2*K*P^2)).trans (lt_of_not_ge i0)
   have fc:=character_interior_lower (1:ComplexChar 1) hK hP cf d8 hr
   rw [LFunction_modOne_eq] at fc
   apply le_trans ?_ fc
   calc
     (c/(4*K^2))/P^3=(c/(2*K*P^2))/(2*K*P):=by field_simp; norm_num
     _≤ δ/(2*K*P):=Qh (le_of_not_ge i0) (by positivity)
lemma zeta_high_strip_lower {ε:ℝ} (hε:0<ε) (c0:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ σ t:ℝ,1≤σ → σ≤2 → 1 ≤ |t| →
       c*(|t|+2)^(-ε)≤‖riemannZeta (σ+I*t)‖:=by
 obtain ⟨K,hK,hg⟩:=zeta_high_line_bounds (by linarith:0<ε/6) (by linarith:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:=zeta_high_line_lower (by linarith:0<ε/3) (by linarith:ε/3≤1)
 have h6:0<K:=by linarith
 refine ⟨c/(4*K^2),by positivity,?_⟩
 intro σ t hσ c5 ht
 let X:ℝ:=(|t|+2)
 let P:ℝ:=X^(ε/3)
 have hX:1≤X:=by dsimp [X]; linarith [Qg t]
 have d7:0<X:=by linarith
 have hP:1≤P:=one_le_rpow hX (by positivity)
 have he:2*(ε/6)=ε/3:=by ring
 have w7:c/P≤‖riemannZeta (1+I*t)‖:=by
   have hh:=hl t ht
   change c*X^(-(ε/3))≤_ at hh
   change c/X^(ε/3)≤_
   simpa only [rpow_neg d7.le,div_eq_mul_inv] using hh
 have hb:=zeta_high_strip_lower_aux ht hc hK hP (δ:=σ-1) (by linarith) (by linarith)
   (λ ψ s hs hn↦ by simpa only [he] using (hg t ht).1 ψ s hs hn)
   (λ s hs f7 hn↦ by simpa only [he] using (hg t ht).2 s hs f7 hn) w7
 have r2:P^3=X^ε:=by dsimp [P]; rw [<-rpow_mul_natCast d7.le]; congr 1; norm_num
 rw [r2] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:=by push_cast; ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [rpow_neg d7.le,div_eq_mul_inv] using hb
lemma principal_deriv_eq_regular {s:ℂ} (hs:0 < s.re) :
   deriv (poleRemovedL (1:ComplexChar 1)) s=zetaRegular s+(s-1)*deriv zetaRegular s:=by
 have he:poleRemovedL (1:ComplexChar 1) =ᶠ[𝓝 s] (λ z↦ (z-1)*zetaRegular z+1):=by
   filter_upwards [(Q7.tendsto s).eventually (Z9 hs)] with z hz
   simpa only [poleRemovedL,ite_true] using poleRemovedZeta_eq hz
 have hh:=(((hasDerivAt_id s).sub_const 1).mul (zetaRegular_differentiableAt hs).hasDerivAt).add_const 1
 rw [he.deriv_eq]
 simpa only [id_eq,one_mul,Pi.mul_apply] using hh.deriv
lemma principal_deriv_growth {ε:ℝ} (hε:0 < ε) (c0:ε≤1) :
   ∃ K:ℝ,0 < K ∧ ∀ s:ℂ,1-ε/4≤ s.re →
     ‖deriv (poleRemovedL (1:ComplexChar 1)) s‖≤ K*(‖s‖+2)*(‖s‖+2)^ε:=by
 obtain ⟨K,hK,hb⟩:=zetaRegular_bounds (by linarith:0 < ε/2) (by linarith:ε/2≤1/2)
 have h6:0 < K:=by linarith
 refine ⟨K,h6,?_⟩
 intro s hs
 obtain ⟨hl,hd⟩:=hb s (by linarith)
 rw [show 2*(ε/2)=ε by ring] at hl hd
 rw [principal_deriv_eq_regular (by linarith)]
 have hn:‖s-1‖≤‖s‖+1:=by simpa using QL s 1
 calc
   _≤‖zetaRegular s‖+‖s-1‖*‖deriv zetaRegular s‖:=by
     apply (Qs _ _).trans_eq
     rw [norm_mul]
   _≤ K*(‖s‖+2)^ε+(‖s‖+1)*(K*(‖s‖+2)^ε):=by gcongr
   _=_:=by ring
lemma principal_strip_lower {ε:ℝ} (hε:0 < ε) (c0:ε≤1) :
   ∃ c:ℝ,0 < c ∧ ∀ σ t:ℝ,1≤ σ → σ≤2 →
     c*(|t|+2)/((|t|+2)^ε)≤‖poleRemovedL (1:ComplexChar 1) (σ+I*t)‖:=by
 obtain ⟨c₀,eb,hl⟩:=zeta_high_strip_lower hε c0
 let F:=poleRemovedL (1:ComplexChar 1)
 let S:Set ℂ:=(λ p:ℝ×ℝ↦ (p.1:ℂ)+I*p.2) '' (Set.Icc 1 2 ×ˢ Set.Icc (-1) 1)
 have hS:IsCompact S:=(isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
 have f0 (z:ℂ):z∈S ↔ 1≤ z.re ∧ z.re≤2 ∧ |z.im| ≤ 1:=by
   constructor
   · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
     simpa [Zk,and_assoc] using And.intro hu hv
   · rintro ⟨h₁,h₂,h₃⟩
     refine ⟨(z.re,z.im),⟨⟨h₁,h₂⟩,Zk.mp h₃⟩,?_⟩
     simpa only [mul_comm] using Complex.re_add_im z
 have hc:ContinuousOn (λ z↦ (F z)⁻¹) S:=by
   intro z hz
   exact (((poleRemovedL_differentiable 1).continuous.continuousAt).inv₀
     (poleRemovedL_ne_zero 1 ((f0 z).mp hz).1)).continuousWithinAt
 obtain ⟨M,hM⟩:=hS.exists_bound_of_continuousOn hc
 let D:=max M 1
 have hD:0 < D:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
 let c:=min (c₀/3) (1/(3*D))
 have hc:0 < c:=by dsimp [c]; positivity
 refine ⟨c,hc,?_⟩
 intro σ t hσ c5
 let z:ℂ:=(σ:ℂ)+I*t
 have hz:1≤ z.re:=by simpa [z] using hσ
 have hT:1 ≤ |t|+2:=by linarith [Qg t]
 have hP:1≤(|t|+2)^ε:=one_le_rpow hT hε.le
 by_cases ht:1 ≤ |t|
 · have n0:z≠1:=by intro hh; have hi:=congrArg Complex.im hh; simp [z] at hi; simp [hi] at ht; norm_num at ht
   have he:F z=(z-1)*riemannZeta z:=by
     simp only [F,poleRemovedL,ite_true,principalL₁,QJ n0,
       principalL,LFunction_modOne_eq]
   have a4:(|t|+2)/3≤‖z-1‖:=by
     have hi:=QW (z-1)
     simp [z] at hi
     linarith
   have g8:=hl σ t hσ c5 ht
   rw [rpow_neg (by positivity:0 ≤ |t|+2),<-div_eq_mul_inv] at g8
   change c*(|t|+2)/( |t|+2)^ε≤‖F z‖
   rw [he,norm_mul]
   calc
     _≤(c₀/3)*(|t|+2)/(|t|+2)^ε:=Qh
       (Qb (min_le_left _ _) (by positivity)) (by positivity)
     _=((|t|+2)/3)*(c₀/(|t|+2)^ε):=by ring
     _≤_:=mul_le_mul a4 g8 (by positivity) (norm_nonneg _)
 · have ak:|t| ≤ 1:=le_of_not_ge ht
   have nm:z∈S:=(f0 z).mpr ⟨hz,by simpa [z] using c5,by simpa [z] using ak⟩
   have hb:=(hM z nm).trans (le_max_left M 1)
   have hn:0 < ‖F z‖:=Zj.mpr (poleRemovedL_ne_zero 1 hz)
   rw [norm_inv,inv_eq_one_div] at hb
   have g8:1/D≤‖F z‖:=by
     apply (div_le_iff₀ hD).mpr
     have hh:=(div_le_iff₀ hn).mp hb
     nlinarith
   change c*(|t|+2)/(|t|+2)^ε≤‖F z‖
   apply le_trans ?_ g8
   calc
     _≤ c*(|t|+2):=div_le_self (by positivity) hP
     _≤(1/(3*D))*3:=mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
     _=1/D:=by ring
end
-- RieszBounds
section
open Complex Filter Topology
noncomputable def logRiesz (f:ℂ → ℂ) (s:ℂ):ℂ:=(-deriv f s/f s)/(s*(s+1))
lemma near_line_denominator {z w:ℂ} {r:ℝ} (hz:1≤ z.re) (hr:r≤1/4)
   (hw:w∈closedBall z r) :
   w≠0 ∧ w+1≠0 ∧ (|z.im|+2)^2≤16*‖w‖*‖w+1‖:=by
 have hd:‖w-z‖≤ r:=by simpa only [mem_closedBall,dist_eq_norm] using hw
 have i5:=QO (z-w)
 rw [sub_re,ZK] at i5
 have y6:3/4≤ w.re:=by linarith
 have o8:w≠0:=by intro h; simp [h] at y6; norm_num at y6
 have u9:w+1≠0:=by
   intro h
   have:=congrArg Complex.re h
   simp at this
   linarith
 have cz:3/4≤‖w‖:=y6.trans (QO w)
 have un:3/4≤‖w+1‖:=by
   have h:=QO (w+1)
   simp only [Complex.add_re,Complex.one_re] at h
   linarith
 have ha:|z.im| ≤ ‖w‖+r:=by
   have ht:=Qs (z-w) w
   rw [sub_add_cancel,ZK] at ht
   linarith [QW z]
 have hb:|z.im| ≤ ‖w+1‖+r:=by
   have ht:=Qs (z-w) (w+1)
   rw [show z-w+(w+1)=z+1 by ring,ZK] at ht
   have hi:=QW (z+1)
   simp only [add_im,one_im,add_zero] at hi
   linarith
 have y1:|z.im|+2≤4*‖w‖:=by linarith
 have n7:|z.im|+2≤4*‖w+1‖:=by linarith
 refine ⟨o8,u9,?_⟩
 have hp:=mul_le_mul y1 n7 (by positivity:0 ≤ |z.im|+2) (by positivity:0≤4*‖w‖)
 nlinarith
lemma logRiesz_local {f:ℂ → ℂ} {z:ℂ} {r m M:ℝ}
   (hr:0 < r) (s1:r≤1/4) (hm:0 < m) (hM:0≤ M) (hz:1≤ z.re)
   (hf:∀ w∈closedBall z r,AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z r,‖deriv f w‖≤ M)
   (hl:m≤‖f z‖) (bf:M*r≤ m/2) :
   (∀ w∈closedBall z r,f w≠0) ∧
     DiffContOnCl ℂ (logRiesz f) (ball z r) ∧
     ∀ w∈closedBall z r,‖logRiesz f w‖≤(32*M/m)/(|z.im|+2)^2:=by
 have f0:z∈closedBall z r:=Metric.mem_closedBall_self hr.le
 have d5 (w:ℂ) (hw:w∈closedBall z r):m/2≤‖f w‖:=by
   have hd:=QV
     (λ w hw↦ (hf w hw).differentiableAt) hb (convex_closedBall z r) hw f0
   have e3:‖z-w‖≤ r:=by simpa only [mem_closedBall,dist_eq_norm,ZK] using hw
   have n6:=hd.trans (Qa e3 hM)
   have ht:=Qs (f z-f w) (f w)
   rw [sub_add_cancel] at ht
   linarith
 have c1 (w:ℂ) (hw:w∈closedBall z r):f w≠0:=by
   exact Zj.mp ((by positivity:0 < m/2).trans_le (d5 w hw))
 refine ⟨c1,?_,?_⟩
 · apply DifferentiableOn.diffContOnCl
   rw [Xe _ hr.ne']
   intro w hw
   obtain ⟨o8,u9,_⟩:=near_line_denominator hz s1 hw
   exact (((hf w hw).deriv.neg.div (hf w hw) (c1 w hw)).div
     (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero o8 u9)).differentiableWithinAt
 · intro w hw
   obtain ⟨o8,u9,b6⟩:=near_line_denominator hz s1 hw
   have a4:0 < ‖w‖*‖w+1‖:=mul_pos (Zj.mpr o8) (Zj.mpr u9)
   have j8:‖deriv f w‖/‖f w‖≤2*M/m:=by
     apply (div_le_div₀ hM (hb w hw) (by positivity:0 < m/2) (d5 w hw)).trans_eq
     ring
   have g6:1/(‖w‖*‖w+1‖)≤16/(|z.im|+2)^2:=by
     apply (div_le_div_iff₀ a4 (by positivity)).mpr
     nlinarith
   simp only [logRiesz,norm_div,norm_neg,norm_mul]
   calc
     _=(‖deriv f w‖/‖f w‖)*(1/(‖w‖*‖w+1‖)):=by ring
     _ ≤ (2*M/m)*(16/(|z.im|+2)^2):=mul_le_mul j8 g6 (by positivity) (by positivity)
     _=_:=by ring
lemma logRiesz_iteratedDeriv_bound {f:ℂ → ℂ} {z:ℂ} {r m M:ℝ}
   (n:ℕ) (hr:0 < r) (s1:r≤1/4) (hm:0 < m) (hM:0≤ M) (hz:1≤ z.re)
   (hf:∀ w∈closedBall z r,AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z r,‖deriv f w‖≤ M)
   (hl:m≤‖f z‖) (bf:M*r≤ m/2) :
   ‖iteratedDeriv n (logRiesz f) z‖≤(n.factorial:ℝ)*((32*M/m)/(|z.im|+2)^2)/r^n:=by
 have hh:=logRiesz_local hr s1 hm hM hz hf hb hl bf
 exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hh.2.1
   (λ w hw↦ hh.2.2 w (Metric.sphere_subset_closedBall hw))
lemma logRiesz_power_bound {f:ℂ → ℂ} {z:ℂ} {P W c K d:ℝ} (n:ℕ)
   (hP:1≤ P) (hW:0 < W) (hc:0 < c) (hK:0 < K) (hd:0 < d)
   (j7:d≤1/4) (y4:K*d≤ c/2) (hz:1≤ z.re)
   (hf:∀ w∈closedBall z (d/P^2),AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z (d/P^2),‖deriv f w‖≤ K*W*P)
   (hl:c*W/P≤‖f z‖) :
   ‖iteratedDeriv n (logRiesz f) z‖ ≤
     ((n.factorial:ℝ)*(32*K/c)/d^n)*P^(2*n+2)/(|z.im|+2)^2:=by
 have s9:0 < P:=by linarith
 have s1:d/P^2≤1/4:=by
   apply (div_le_self hd.le (one_le_pow₀ hP)).trans j7
 have bf:(K*W*P)*(d/P^2)≤(c*W/P)/2:=by
   calc
     _=(K*d)*W/P:=by field_simp
     _≤(c/2)*W/P:=Qh (Qb y4 hW.le) s9.le
     _=_:=by ring
 have hh:=logRiesz_iteratedDeriv_bound n (by positivity:0 < d/P^2) s1
   (by positivity:0 < c*W/P) (by positivity:0≤ K*W*P) hz hf hb hl bf
 apply hh.trans_eq
 rw [div_pow,pow_add,pow_mul]
 field_simp
lemma near_strip_geometry {σ t d P η:ℝ} (hσ:1≤ σ) (c5:σ≤2)
   (hP:1≤ P) (hd:0≤ d) (j7:d≤1/4) (vg:d≤ η/4)
   {w:ℂ} (hw:w∈closedBall ((σ:ℂ)+I*t) (d/P^2)) :
   1-η/4≤ w.re ∧ ‖w‖+2≤3*(|t|+2):=by
 have hr:d/P^2≤ d:=div_le_self hd (one_le_pow₀ hP)
 have e3:‖w-((σ:ℂ)+I*t)‖≤ d/P^2:=by
   simpa only [mem_closedBall,dist_eq_norm] using hw
 have i5:=QO (((σ:ℂ)+I*t)-w)
 simp only [sub_re,Complex.add_re,ofReal_re,mul_re,
   I_re,I_im,ofReal_im,mul_zero,zero_mul,sub_self,add_zero,ZK] at i5
 have a4:=Qs (w-((σ:ℂ)+I*t)) ((σ:ℂ)+I*t)
 rw [sub_add_cancel] at a4
 have pg:=Xd ((σ:ℂ)+I*t)
 simp only [Complex.add_re,add_im,ofReal_re,ofReal_im,
   mul_re,mul_im,I_re,I_im,zero_mul,mul_zero,
   one_mul,sub_self,zero_add,add_zero,Qi (by linarith:0≤ σ)] at pg
 constructor <;> linarith [Qg t]
lemma nonprincipal_logRiesz_bound (n:ℕ) :
   ∃ D:ℝ,0 < D ∧ ∀ (q:ℕ) [NeZero q] (χ:ComplexChar q),
     χ.IsPrimitive → χ≠1 → ∀ σ t:ℝ,1≤ σ → σ≤2 →
       ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):=by
 let ε:ℝ:=1/(4*(n+1:ℕ))
 have hε:0 < ε:=by dsimp [ε]; positivity
 have c0:ε≤1:=by
   dsimp [ε]
   apply (Zq (by positivity:0 < 4*((n+1:ℕ):ℝ))).mpr
   have hn:(1:ℝ)≤(n+1:ℕ):=by exact_mod_cast (Nat.succ_pos n)
   linarith
 obtain ⟨c,hc,hl⟩:=nonprincipal_strip_lower hε c0
 obtain ⟨K₀,n9,hb⟩:=LFunction_deriv_norm_small_power (by linarith:0 < ε/2) (by linarith:ε/2≤1/2)
 let K:=K₀*3^ε
 have hK:0 < K:=by dsimp [K]; positivity
 let d:=min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0 < d:=by dsimp [d]; positivity
 have j7:d≤1/4:=(min_le_left _ _).trans (min_le_left _ _)
 have dx:d≤ ε/4:=(min_le_left _ _).trans (min_le_right _ _)
 have y4:K*d≤ c/2:=by
   have h:=min_le_right (min (1/4) (ε/4)) (c/(2*K))
   change d≤ c/(2*K) at h
   have hh:=Qa h hK.le
   have he:K*(c/(2*K))=c/2:=by field_simp
   rwa [he] at hh
 let D:=(n.factorial:ℝ)*(32*K/c)/d^n
 have hD:0 < D:=by dsimp [D]; positivity
 refine ⟨D,hD,?_⟩
 intro q _ χ j2 hχ σ t hσ c5
 let X:ℝ:=((q:ℝ)+2)*(|t|+2)
 let P:ℝ:=X^ε
 have hX:1≤ X:=by dsimp [X]; nlinarith [Qf (α:=ℝ) q,Qg t]
 have d7:0 < X:=by linarith
 have hP:1≤ P:=one_le_rpow hX hε.le
 have g8:c*1/P≤‖χ.LFunction (σ+I*t)‖:=by
   have h:=hl q χ j2 hχ σ t hσ c5
   change c*X^(-ε)≤_ at h
   simpa only [mul_one,rpow_neg d7.le,div_eq_mul_inv] using h
 have a3:∀ w∈closedBall ((σ:ℂ)+I*t) (d/P^2),‖deriv χ.LFunction w‖≤ K*1*P:=by
   intro w hw
   obtain ⟨i5,a4⟩:=near_strip_geometry hσ c5 hP hd.le j7 dx hw
   have h:=hb q χ hχ w (by linarith)
   rw [show 2*(ε/2)=ε by ring] at h
   have hn:((q:ℝ)+2)*(‖w‖+2)≤3*X:=by
     dsimp [X]
     nlinarith [Qe (show (0:ℝ)≤ q+2 by positivity) (QN.mpr a4)]
   calc
     _≤ K₀*((q+2)*(‖w‖+2))^ε:=h
     _≤ K₀*(3*X)^ε:=Qa (rpow_le_rpow (by positivity) hn hε.le) n9.le
     _=K*1*P:=by rw [mul_rpow (by norm_num) d7.le]; dsimp [K,P]; ring
 have hh:=logRiesz_power_bound n hP zero_lt_one hc hK hd j7 y4 (by simpa using hσ)
   (λ w _↦ (diffL hχ).analyticAt w) a3 g8
 have he:ε*(2*n+2:ℕ)=1/2:=by
   dsimp [ε]
   push_cast
   field_simp
   ring
 have a7:P^(2*n+2)=X^(1/2:ℝ):=by
   dsimp [P]
   rw [<-rpow_mul_natCast d7.le,he]
 simp only [add_im,ofReal_im,mul_im,I_re,I_im,
   zero_mul,one_mul,zero_add] at hh
 change ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖≤ D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [a7] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [mul_rpow (by positivity) (by positivity),rpow_neg (by positivity:0 ≤ |t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:=by
   rw [<-rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
   norm_num
 field_simp
 rw [<-ht]
end
-- MellinSmoothing
section
open Complex Real Set MeasureTheory Filter Topology
noncomputable def rieszKernel:ℝ → ℂ:=(Ioc 0 1).indicator (λ t↦ 1-(t:ℂ))
lemma hasMellin_rieszKernel {s:ℂ} (hs:0<s.re) :
   HasMellin rieszKernel s (1/(s*(s+1))):=by
 have h₀:=hasMellin_one_Ioc hs
 have h₁:=hasMellin_cpow_Ioc 1 (by simp; linarith:0<s.re+(1:ℂ).re)
 have hh:=hasMellin_sub h₀.1 h₁.1
 rw [h₀.2,h₁.2] at hh
 have he:(λ t:ℝ↦ (Ioc 0 1).indicator (λ _:ℝ↦ (1:ℂ)) t-
     (Ioc 0 1).indicator (λ t:ℝ↦ (t:ℂ)^(1:ℂ)) t)=rieszKernel:=by
   ext t
   by_cases ht:t∈Ioc (0:ℝ) 1 <;> simp [rieszKernel,ht]
 rw [he] at hh
 have i4:s≠0:=by intro h; simp [h] at hs
 have c6:s+1≠0:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
 have gm:1/s-1/(s+1)=1/(s*(s+1)):=by field_simp; ring
 rwa [gm] at hh
lemma rieszKernel_eq_max {x:ℝ} (hx:0<x):rieszKernel x=(max (1-x) 0:ℝ):=by
 by_cases e5:x≤1
 · simp [rieszKernel,Set.mem_Ioc,hx,e5]
 · simp [rieszKernel,Set.mem_Ioc,hx,e5,max_eq_right (by linarith:1-x≤(0:ℝ))]
lemma rieszKernel_continuousAt {x:ℝ} (hx:0<x):ContinuousAt rieszKernel x:=by
 have he:rieszKernel =ᶠ[𝓝 x] (λ x:ℝ↦ ((max (1-x) 0:ℝ):ℂ)):=by
   filter_upwards [Ioi_mem_nhds hx] with y hy
   exact rieszKernel_eq_max hy
 exact (show ContinuousAt (λ x:ℝ↦ ((max (1-x) 0:ℝ):ℂ)) x by fun_prop).congr he.symm
lemma rieszDenominator_bound {s:ℂ} (hs:1≤ s.re) :
   ‖1/(s*(s+1))‖≤2/(1+s.im^2):=by
 have ha:1≤‖s‖:=hs.trans (QO s)
 have hb:1≤‖s+1‖:=by have h:=QO (s+1); simp at h; linarith
 have rh:|s.im|≤‖s‖:=QW s
 have qw:|s.im|≤‖s+1‖:=by simpa using QW (s+1)
 have hp:1≤‖s‖*‖s+1‖:=Qv ha hb
 have oz:s.im^2≤‖s‖*‖s+1‖:=by
   simpa only [<-sq,sq_abs] using mul_le_mul rh qw (Qg _) (norm_nonneg _)
 rw [norm_div,norm_one,norm_mul]
 apply (div_le_div_iff₀ (by positivity:0<‖s‖*‖s+1‖) (by positivity:0<1+s.im^2)).mpr
 nlinarith
lemma rieszDenominator_verticalIntegrable {σ:ℝ} (hσ:1≤σ) :
   VerticalIntegrable (λ s:ℂ↦ 1/(s*(s+1))) σ:=by
 have c1 (t:ℝ):(σ:ℂ)+(t:ℂ)*I≠0:=by
   intro h
   have:=congrArg Complex.re h
   simp at this
   linarith
 have ko (t:ℝ):(σ:ℂ)+(t:ℂ)*I+1≠0:=by
   intro h
   have:=congrArg Complex.re h
   simp at this
   linarith
 have hm:Continuous (λ t:ℝ↦ 1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))):=by
   apply Continuous.div continuous_const (by fun_prop)
   intro t
   exact mul_ne_zero (c1 t) (ko t)
 apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
 filter_upwards [] with t
 have hb:=rieszDenominator_bound (s:=(σ:ℂ)+t*I) (by simpa using hσ)
 simpa only [add_im,ofReal_im,mul_im,I_re,mul_zero,
   ofReal_re,I_im,mul_one,add_zero,zero_add,div_eq_mul_inv] using hb
lemma rieszKernel_mellinInv {σ x:ℝ} (hσ:1≤σ) (hx:0<x) :
   mellinInv σ (λ s:ℂ↦ 1/(s*(s+1))) x=rieszKernel x:=by
 have il:(0:ℝ)<σ:=by linarith
 have hm (t:ℝ):mellin rieszKernel (σ+t*I)=1/((σ+t*I)*(σ+t*I+1)):=
   (hasMellin_rieszKernel (by simpa using il)).2
 have hF:VerticalIntegrable (mellin rieszKernel) σ:=by
   unfold VerticalIntegrable
   simp_rw [hm]
   exact rieszDenominator_verticalIntegrable hσ
 rw [<-mellinInv_mellin_eq σ rieszKernel hx (hasMellin_rieszKernel (by simpa using il)).1 hF
   (rieszKernel_continuousAt hx)]
 simp only [mellinInv,hm]
open Complex Filter Topology
lemma principal_logRiesz_bound (n:ℕ) :
   ∃ D:ℝ,0 < D ∧ ∀ σ t:ℝ,1≤ σ → σ≤2 →
       ‖iteratedDeriv n (logRiesz (poleRemovedL (1:ComplexChar 1))) (σ+I*t)‖ ≤
         D*(|t|+2)^(-(3/2:ℝ)):=by
 let ε:ℝ:=1/(4*(n+1:ℕ))
 have hε:0 < ε:=by dsimp [ε]; positivity
 have c0:ε≤1:=by
   dsimp [ε]
   apply (Zq (by positivity:0 < 4*((n+1:ℕ):ℝ))).mpr
   have hn:(1:ℝ)≤(n+1:ℕ):=by exact_mod_cast (Nat.succ_pos n)
   linarith
 obtain ⟨c,hc,hl⟩:=principal_strip_lower hε c0
 obtain ⟨K₀,n9,hb⟩:=principal_deriv_growth hε c0
 let K:=3*K₀*3^ε
 have hK:0 < K:=by dsimp [K]; positivity
 let d:=min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0 < d:=by dsimp [d]; positivity
 have j7:d≤1/4:=(min_le_left _ _).trans (min_le_left _ _)
 have dx:d≤ ε/4:=(min_le_left _ _).trans (min_le_right _ _)
 have y4:K*d≤ c/2:=by
   have h:=min_le_right (min (1/4) (ε/4)) (c/(2*K))
   change d≤ c/(2*K) at h
   have hh:=Qa h hK.le
   have he:K*(c/(2*K))=c/2:=by field_simp
   rwa [he] at hh
 let D:=(n.factorial:ℝ)*(32*K/c)/d^n
 have hD:0 < D:=by dsimp [D]; positivity
 refine ⟨D,hD,?_⟩
 intro σ t hσ c5
 let X:ℝ:=(|t|+2)
 let P:ℝ:=X^ε
 have hX:1≤ X:=by dsimp [X]; linarith [Qg t]
 have d7:0 < X:=by linarith
 have hP:1≤ P:=one_le_rpow hX hε.le
 have g8:c*(|t|+2)/P≤‖poleRemovedL (1:ComplexChar 1) (σ+I*t)‖:=hl σ t hσ c5
 have a3:∀ w∈closedBall ((σ:ℂ)+I*t) (d/P^2),
     ‖deriv (poleRemovedL (1:ComplexChar 1)) w‖≤ K*(|t|+2)*P:=by
   intro w hw
   obtain ⟨i5,a4⟩:=near_strip_geometry hσ c5 hP hd.le j7 dx hw
   have h:=hb w i5
   calc
     _≤ K₀*(‖w‖+2)*(‖w‖+2)^ε:=h
     _≤ K₀*(3*X)*(3*X)^ε:=by gcongr
     _=K*(|t|+2)*P:=by rw [mul_rpow (by norm_num) d7.le]; dsimp [K,P,X]; ring
 have hh:=logRiesz_power_bound n hP (by positivity:0 < |t|+2) hc hK hd j7 y4 (by simpa using hσ)
   (λ w _↦ (poleRemovedL_differentiable (1:ComplexChar 1)).analyticAt w) a3 g8
 have he:ε*(2*n+2:ℕ)=1/2:=by
   dsimp [ε]
   push_cast
   field_simp
   ring
 have a7:P^(2*n+2)=X^(1/2:ℝ):=by
   dsimp [P]
   rw [<-rpow_mul_natCast d7.le,he]
 simp only [add_im,ofReal_im,mul_im,I_re,I_im,
   zero_mul,one_mul,zero_add] at hh
 change ‖iteratedDeriv n (logRiesz (poleRemovedL (1:ComplexChar 1))) (σ+I*t)‖≤ D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [a7] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [rpow_neg (by positivity:0 ≤ |t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:=by
   rw [<-rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
   norm_num
 field_simp
 rw [<-ht]
lemma primitive_logRiesz_bound (n:ℕ) :
   ∃ D:ℝ,0 < D ∧ ∀ (q:ℕ) [NeZero q] (χ:ComplexChar q),
     χ.IsPrimitive → ∀ σ t:ℝ,1≤ σ → σ≤2 →
       ‖iteratedDeriv n (logRiesz (poleRemovedL χ)) (σ+I*t)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):=by
 obtain ⟨D₀,jw,h₀⟩:=nonprincipal_logRiesz_bound n
 obtain ⟨D₁,vq,h₁⟩:=principal_logRiesz_bound n
 refine ⟨max D₀ D₁,lt_of_lt_of_le jw (le_max_left _ _),?_⟩
 intro q _ χ j2 σ t hσ c5
 have hq:1≤((q:ℝ)+2)^(1/2:ℝ):=one_le_rpow (by linarith [Qf (α:=ℝ) q]) (by norm_num)
 by_cases hχ:χ=1
 · subst χ
   have h5:q=1:=by simpa [IsPrimitive,conductor_one] using j2.symm
   subst q
   have w2:1≤((1:ℝ)+2)^(1/2:ℝ):=by simpa only [cast_one] using hq
   have hb:=h₁ σ t hσ c5
   apply hb.trans
   have hc:D₁≤ max D₀ D₁*((1:ℝ)+2)^(1/2:ℝ):=by
     calc
       D₁≤ max D₀ D₁:=le_max_right _ _
       _≤_:=le_mul_of_one_le_right (le_trans jw.le (le_max_left _ _)) w2
   simpa only [cast_one] using Qb hc (by positivity:0≤(|t|+2)^(-(3/2:ℝ)))
 · have hb:=h₀ q χ j2 hχ σ t hσ c5
   simp only [poleRemovedL,hχ,ite_false]
   apply hb.trans
   exact Qb (Qb (le_max_left _ _) (by positivity)) (by positivity)
lemma logRiesz_poleRemoved_analyticAt {q:ℕ} [NeZero q] (χ:ComplexChar q)
   {s:ℂ} (hs:1≤ s.re):AnalyticAt ℂ (logRiesz (poleRemovedL χ)) s:=by
 have h₀:s≠0:=by intro h; simp [h] at hs; norm_num at hs
 have h₁:s+1≠0:=by
   intro h
   have hh:=congrArg Complex.re h
   simp at hh
   linarith
 exact (primeLogDerivativeRegular_analyticAt χ (poleRemovedL_ne_zero χ hs)).div
   (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero h₀ h₁)
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
lemma analyticAt_iteratedDeriv_local {f:ℂ → ℂ} {z:ℂ} (h:AnalyticAt ℂ f z) (n:ℕ) :
   AnalyticAt ℂ (iteratedDeriv n f) z:=by
 induction n with
 | zero=>simpa using h
 | succ n ih=>rw [iteratedDeriv_succ]; exact ih.deriv
lemma vertical_contDiff {f:ℂ → ℂ} {z a:ℂ}
   (hf:∀ t:ℝ,AnalyticAt ℂ f (z+a*t)) :
   ContDiff ℝ ⊤ (λ t:ℝ↦ f (z+a*t)):=by
 rw [contDiff_iff_contDiffAt]
 intro t
 have hr:ContDiffAt ℝ ⊤ (λ t:ℝ↦ (t:ℂ)) t:=Complex.ofRealCLM.contDiff.contDiffAt
 exact ((hf t).contDiffAt.restrict_scalars ℝ).comp t
   (contDiffAt_const.add (contDiffAt_const.mul hr))
lemma vertical_iteratedDeriv {f:ℂ → ℂ} {z a:ℂ}
   (hf:∀ t:ℝ,AnalyticAt ℂ f (z+a*t)) (n:ℕ) :
   iteratedDeriv n (λ t:ℝ↦ f (z+a*t)) =
     λ t:ℝ↦ a^n*iteratedDeriv n f (z+a*t):=by
 induction n with
 | zero=>ext t; simp
 | succ n ih=>
   rw [iteratedDeriv_succ,ih]
   funext t
   have ha:HasDerivAt (λ t:ℝ↦ z+a*t) a t:=by
     convert (((hasDerivAt_id (t:ℂ)).const_mul a).const_add z).comp_ofReal using 1 <;> simp
   have hd:=((analyticAt_iteratedDeriv_local (hf t) n).differentiableAt.hasDerivAt.comp t ha).const_mul (a^n)
   rw [iteratedDeriv_succ]
   simpa only [W4,pow_succ,mul_assoc,mul_comm,mul_left_comm] using hd.deriv
noncomputable def decayMajorant (t:ℝ):ℝ:=(1+|t|)^(-(3/2:ℝ))
lemma decayMajorant_integrable:Integrable decayMajorant:=by
 change Integrable (λ t:ℝ↦ (1+|t|)^(-(3/2:ℝ)))
 simpa only [norm_eq_abs] using
   (integrable_one_add_norm (E:=ℝ) (by norm_num:(Module.finrank ℝ ℝ:ℝ) < 3/2))
lemma integrable_of_decay_bound {g:ℝ → ℂ} {M:ℝ} (hg:Continuous g)
   (hb:∀ t,‖g t‖≤ M*decayMajorant t):Integrable g:=by
 exact (decayMajorant_integrable.const_mul M).mono' hg.aestronglyMeasurable (XY hb)
lemma integral_norm_le_of_decay_bound {g:ℝ → ℂ} {M:ℝ} (hg:Continuous g)
   (hb:∀ t,‖g t‖≤ M*decayMajorant t) :
   ∫ t,‖g t‖≤ M*(∫ t,decayMajorant t):=by
 rw [<-integral_const_mul]
 exact integral_mono (integrable_of_decay_bound hg hb).norm
   (decayMajorant_integrable.const_mul M) hb
lemma fourierInv_decay {g:ℝ → ℂ} (hg:ContDiff ℝ ⊤ g)
   (hi:∀ n:ℕ,Integrable (iteratedDeriv n g)) (n:ℕ) {M u:ℝ}
   (hb:(∫ t,‖iteratedDeriv n g t‖)≤ M) (hu:0 < |u|) :
   ‖𝓕⁻ g u‖≤ M/|u|^n:=by
 have he:=congrFun (Real.fourier_iteratedDeriv (N:=⊤) (hg.of_le le_top) (λ n _↦ hi n) (n:=n) (by simp)) (-u)
 have hn:=VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
   (innerₗ ℝ) (iteratedDeriv n g) (-u)
 change ‖𝓕 (iteratedDeriv n g) (-u)‖≤_ at hn
 have d2:=hn.trans hb
 rw [he,norm_smul,norm_pow] at d2
 have hc:‖(2:ℂ)*Real.pi*I*(-u)‖=2*Real.pi*|u|:=by
   simp [norm_real,norm_eq_abs,Qu ZW]
 simp only [Complex.ofReal_neg] at d2
 rw [hc] at d2
 rw [Real.fourierInv_eq_fourier_neg]
 apply (le_div_iff₀ (pow_pos hu n)).mpr
 have hπ:(1:ℝ)≤2*Real.pi:=by linarith [Real.pi_gt_three]
 have a7:|u|^n≤(2*Real.pi*|u|)^n:=by
   gcongr
   exact le_mul_of_one_le_left hu.le hπ
 nlinarith [Qb a7 (norm_nonneg (𝓕 g (-u)))]
open Complex Real Set MeasureTheory Filter Topology
lemma mellinInv_const_mul (σ:ℝ) (f:ℂ → ℂ) (a:ℂ) (x:ℝ) :
   mellinInv σ (λ s↦ a*f s) x=a*mellinInv σ f x:=by
 simp [mellinInv,smul_eq_mul,real_smul,mul_left_comm,integral_const_mul,mul_assoc]
lemma mellinInv_term_riesz {σ y:ℝ} (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (n:ℕ) :
   mellinInv σ (λ s↦ LSeries.term a s n/(s*(s+1))) y=
     if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y):=by
 by_cases hn:n=0
 · simp [hn,mellinInv]
 rw [Qm hn]
 have hi:=rieszKernel_mellinInv hσ (mul_pos (Qj.mpr (Qw hn)) hy)
 rw [<-hi]
 simp only [mellinInv,XC hn,smul_eq_mul,real_smul]
 rw [mul_left_comm (a n) ((1/(2*π):ℝ):ℂ)]
 congr 1
 rw [<-integral_const_mul]
 apply integral_congr_ae
 filter_upwards [] with t
 rw [ofReal_mul,Complex.mul_cpow_ofReal_nonneg (Qf n) hy.le]
 simp only [ofReal_nat,Complex.cpow_neg]
 ring
lemma riesz_inverse_integrand_norm {σ y:ℝ} (hy:0<y) (a:ℕ → ℂ) (n:ℕ) (t:ℝ) :
   ‖(y:ℂ)^(-((σ:ℂ)+t*I))*(LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖=
     (y^(-σ)*‖LSeries.term a (σ:ℂ) n‖)*‖1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))‖:=by
 simp only [norm_mul,norm_div,norm_one,Qx hy,
   Complex.neg_re,Complex.add_re,ofReal_re,mul_re,ofReal_im,
   I_re,I_im,mul_zero,zero_mul,sub_self,add_zero,LSeries.norm_term_eq]
 ring
lemma riesz_inverse_integrand_summable {σ y:ℝ} (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   (∀ n:ℕ,Integrable (λ t:ℝ↦ (y:ℂ)^(-((σ:ℂ)+t*I))*
       (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))) ∧
   Summable (λ n:ℕ↦ ∫ t:ℝ,‖(y:ℂ)^(-((σ:ℂ)+t*I))*
       (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):=by
 have hc (n:ℕ):Continuous (λ t:ℝ↦ (y:ℂ)^(-((σ:ℂ)+t*I))*
     (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))):=by
   have hz (t:ℝ):(σ:ℂ)+t*I≠0:=by
     intro hh; have:=congrArg Complex.re hh; simp at this; linarith
   have n0 (t:ℝ):(σ:ℂ)+t*I+1≠0:=by
     intro hh; have:=congrArg Complex.re hh; simp at this; linarith
   have hd:Continuous (λ t:ℝ↦ ((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)):=by fun_prop
   have he:Continuous (λ t:ℝ↦ -((σ:ℂ)+t*I)):=by fun_prop
   apply (he.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).mul
   apply Continuous.div _ hd (λ t↦ mul_ne_zero (hz t) (n0 t))
   by_cases hn:n=0
   · simpa [hn] using (continuous_const:Continuous (λ _t:ℝ↦ (0:ℂ)))
   · simp only [XC hn]
     apply W7.div
     · exact (show Continuous (λ t:ℝ↦ (σ:ℂ)+t*I) by fun_prop).const_cpow
         (.inl (QE.mpr hn))
     · intro t; exact Complex.cpow_ne_zero_iff.mpr (.inl (QE.mpr hn))
 have a4 (n:ℕ):Integrable (λ t:ℝ↦ ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
     (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):=by
   simp_rw [riesz_inverse_integrand_norm hy]
   exact (rieszDenominator_verticalIntegrable hσ).norm.const_mul _
 refine ⟨λ n↦ (integrable_norm_iff (hc n).aestronglyMeasurable).mp (a4 n),?_⟩
 simp_rw [riesz_inverse_integrand_norm hy,integral_const_mul]
 exact (ha.norm.mul_left (y^(-σ))).mul_right _
lemma mellinInv_LSeries_riesz {σ y:ℝ} (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   mellinInv σ (λ s↦ LSeries a s/(s*(s+1))) y=
     ∑' n:ℕ,if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y):=by
 obtain ⟨hi,hs⟩:=riesz_inverse_integrand_summable hσ hy a ha
 have he:=integral_tsum_of_summable_integral_norm hi hs
 simp only [mellinInv,smul_eq_mul,real_smul]
 simp only [LSeries,<-tsum_div_const,<-tsum_mul_left]
 rw [<-he,<-tsum_mul_left]
 apply tsum_congr
 intro n
 exact mellinInv_term_riesz hσ hy a n
noncomputable def rieszSum (a:ℕ → ℂ) (x:ℝ):ℂ:=
 ∑ n∈finIoc 0 ⌊x⌋₊,a n*(1-(n:ℂ)/(x:ℂ))
lemma rieszKernel_tsum_eq {x:ℝ} (hx:0<x) (a:ℕ → ℂ) :
   (∑' n:ℕ,if n=0 then 0 else a n*rieszKernel ((n:ℝ)*(1/x)))=rieszSum a x:=by
 classical
 rw [XN (s:=finIoc 0 ⌊x⌋₊)]
 · apply sum_eq rfl
   intro n hn
   obtain ⟨c7,n3⟩:=Finset.mem_Ioc.mp hn
   have kr:(0:ℝ)<n:=by exact_mod_cast c7
   have kj:(n:ℝ)≤x:=(ZG hx.le).mp n3
   have dg:0<(n:ℝ)*(1/x):=mul_pos kr (QY.mpr hx)
   have av:(n:ℝ)*(1/x)≤1:=by rw [mul_one_div]; exact (Zq hx).mpr kj
   rw [Qm (by omega:n≠0),rieszKernel,
     Set.indicator_of_mem (show (n:ℝ)*(1/x)∈Ioc (0:ℝ) 1 from ⟨dg,av⟩)]
   push_cast
   ring
 · intro n hn
   by_cases c7:n=0
   · simp [c7]
   have n3:x<(n:ℝ):=by
     have z3:¬n≤⌊x⌋₊:=by intro h; exact hn (Finset.mem_Ioc.mpr ⟨Qw c7,h⟩)
     exact lt_of_not_ge (λ h↦ z3 ((ZG hx.le).mpr h))
   have av:¬(n:ℝ)*(1/x)≤1:=by rw [mul_one_div]; exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using n3))
   rw [Qm c7,rieszKernel,
     Set.indicator_of_notMem (show (n:ℝ)*(1/x)∉Ioc (0:ℝ) 1 from λ h↦ av h.2),mul_zero]
lemma rieszSum_mellinInv {σ x:ℝ} (hσ:1≤σ) (hx:0<x)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   mellinInv σ (λ s↦ LSeries a s/(s*(s+1))) (1/x)=rieszSum a x:=by
 rw [mellinInv_LSeries_riesz hσ (QY.mpr hx) a ha,rieszKernel_tsum_eq hx]
open Complex Real Set MeasureTheory Filter Topology
noncomputable def poleRieszKernel (y:ℝ):ℂ:=
 (1/2:ℂ)*((y:ℂ)^(-1:ℂ)*rieszKernel y-rieszKernel y)
lemma hasMellin_poleRieszKernel {s:ℂ} (hs:1<s.re) :
   HasMellin poleRieszKernel s (1/((s-1)*s*(s+1))):=by
 have h₀:=hasMellin_rieszKernel (s:=s) (by linarith)
 have h₁:=hasMellin_rieszKernel (s:=s+(-1)) (by simp; linarith)
 have cm:MellinConvergent (λ t:ℝ↦ (t:ℂ)^(-1:ℂ) • rieszKernel t) s:=
   MellinConvergent.cpow_smul.mpr h₁.1
 have hm:=mellin_cpow_smul rieszKernel s (-1)
 have hh:=hasMellin_sub cm h₀.1
 rw [hm,h₁.2,h₀.2] at hh
 have g4:=hasMellin_const_smul hh.1 (1/2:ℂ)
 rw [hh.2] at g4
 have he:(1/2:ℂ) • (1/((s+-1)*(s+-1+1))-1/(s*(s+1)))=
     1/((s-1)*s*(s+1)):=by
   have i4:s≠0:=by intro h; simp [h] at hs; norm_num at hs
   have c6:s-1≠0:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
   have al:s+1≠0:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
   rw [show s+-1+1=s by ring,<-sub_eq_add_neg]
   simp only [smul_eq_mul]
   field_simp [i4,c6,al]
   ring
 rw [he] at g4
 change HasMellin (λ t:ℝ↦ (1/2:ℂ)*((t:ℂ)^(-1:ℂ)*rieszKernel t-rieszKernel t)) s _
 simpa only [smul_eq_mul] using g4
lemma poleRieszKernel_continuousAt {y:ℝ} (hy:0<y) :
   ContinuousAt poleRieszKernel y:=by
 apply continuousAt_const.mul
 apply ContinuousAt.sub _ (rieszKernel_continuousAt hy)
 apply ContinuousAt.mul _ (rieszKernel_continuousAt hy)
 simp only [XZ]
 have hr:ContinuousAt (λ t:ℝ↦ (t:ℂ)) y:=Complex.continuous_ofReal.continuousAt
 exact hr.inv₀ (Complex.ofReal_ne_zero.mpr hy.ne')
lemma poleRiesz_verticalIntegrable {σ:ℝ} (hσ:1<σ) :
   VerticalIntegrable (λ s:ℂ↦ 1/((s-1)*s*(s+1))) σ:=by
 have hn (t:ℝ):((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)≠0:=by
   apply mul_ne_zero
   · apply mul_ne_zero
     · intro h; have:=congrArg Complex.re h; simp at this; linarith
     · intro h; have:=congrArg Complex.re h; simp at this; linarith
   · intro h; have:=congrArg Complex.re h; simp at this; linarith
 have hc:Continuous (λ t:ℝ↦ 1/(((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))):=
   W7.div (by fun_prop) hn
 apply ((rieszDenominator_verticalIntegrable hσ.le).norm.const_mul (1/(σ-1))).mono'
   hc.aestronglyMeasurable
 filter_upwards [] with t
 rw [norm_div,norm_one,norm_mul,norm_mul]
 have hl:σ-1≤‖(σ:ℂ)+t*I-1‖:=by simpa using QO ((σ:ℂ)+t*I-1)
 have c7:0<‖(σ:ℂ)+t*I-1‖:=lt_of_lt_of_le (by linarith) hl
 have hh:1/‖(σ:ℂ)+t*I-1‖≤1/(σ-1):=ZC (by linarith) hl
 simpa only [norm_div,norm_one,norm_mul,div_eq_mul_inv,mul_inv_rev,norm_inv,mul_assoc,mul_comm,mul_left_comm,one_mul,mul_one]
   using Qb hh (norm_nonneg (1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))
lemma poleRiesz_mellinInv {σ y:ℝ} (hσ:1<σ) (hy:0<y) :
   mellinInv σ (λ s:ℂ↦ 1/((s-1)*s*(s+1))) y=poleRieszKernel y:=by
 have hm (t:ℝ):mellin poleRieszKernel (σ+t*I)=1/((σ+t*I-1)*(σ+t*I)*(σ+t*I+1)):=
   (hasMellin_poleRieszKernel (by simpa using hσ)).2
 have hf:VerticalIntegrable (mellin poleRieszKernel) σ:=by
   unfold VerticalIntegrable
   simp_rw [hm]
   exact poleRiesz_verticalIntegrable hσ
 rw [<-mellinInv_mellin_eq σ poleRieszKernel hy
   (hasMellin_poleRieszKernel (by simpa using hσ)).1 hf (poleRieszKernel_continuousAt hy)]
 simp only [mellinInv,hm]
lemma poleRieszKernel_inv {x:ℝ} (hx:1≤x) :
   poleRieszKernel (1/x)=((x/2-1+1/(2*x):ℝ):ℂ):=by
 have c9:0<x:=by linarith
 have hy:0<1/x:=QY.mpr c9
 have it:1/x≤1:=(Zq c9).mpr hx
 rw [poleRieszKernel,rieszKernel_eq_max hy,max_eq_left (by linarith:0≤1-1/x)]
 simp only [XZ,ofReal_div,Complex.ofReal_one,inv_div,div_one,
   ofReal_sub,Complex.ofReal_add,ofReal_mul,Complex.ofReal_ofNat]
 have hn:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr c9.ne'
 field_simp
 ring
lemma mellinInv_integrable {σ y:ℝ} (hy:0<y) {f:ℂ → ℂ}
   (hf:VerticalIntegrable f σ) :
   Integrable (λ t:ℝ↦ (y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)):=by
 have he:Continuous (λ t:ℝ↦ -((σ:ℂ)+t*I)):=by fun_prop
 have hc:=he.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
 apply (hf.norm.const_mul (y^(-σ))).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
 filter_upwards [] with t
 change ‖(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)‖≤ y^(-σ)*‖f ((σ:ℂ)+t*I)‖
 simp only [norm_mul,Qx hy,Complex.neg_re,
   Complex.add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,
   mul_zero,zero_mul,sub_self,add_zero,le_refl]
lemma mellinInv_add_of_verticalIntegrable {σ y:ℝ} (hy:0<y) {f g:ℂ → ℂ}
   (hf:VerticalIntegrable f σ) (hg:VerticalIntegrable g σ) :
   mellinInv σ (λ s↦ f s+g s) y=mellinInv σ f y+mellinInv σ g y:=by
 simp only [mellinInv,smul_eq_mul,real_smul,mul_add]
 rw [integral_add (mellinInv_integrable hy hf) (mellinInv_integrable hy hg),mul_add]
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
end
-- RieszDecay
section
open Complex Real Set MeasureTheory Filter Topology
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
noncomputable def logRieszVertical {q:ℕ} [NeZero q] (χ:ComplexChar q)
   (σ t:ℝ):ℂ:=logRiesz (poleRemovedL χ) (σ+2*π*t*I)
lemma logRieszVertical_contDiff {q:ℕ} [NeZero q] (χ:ComplexChar q)
   {σ:ℝ} (hσ:1≤σ):ContDiff ℝ ⊤ (logRieszVertical χ σ):=by
 have h:∀ t:ℝ,AnalyticAt ℂ (logRiesz (poleRemovedL χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):=by
   intro t
   apply logRiesz_poleRemoved_analyticAt
   simpa using hσ
 convert vertical_contDiff h using 1
 ext t
 dsimp [logRieszVertical]
 congr 1
 ring
lemma logRieszVertical_iteratedDeriv {q:ℕ} [NeZero q] (χ:ComplexChar q)
   {σ:ℝ} (hσ:1≤σ) (n:ℕ) (t:ℝ) :
   iteratedDeriv n (logRieszVertical χ σ) t=
     ((2:ℂ)*π*I)^n*iteratedDeriv n (logRiesz (poleRemovedL χ)) (σ+2*π*t*I):=by
 have h:∀ t:ℝ,AnalyticAt ℂ (logRiesz (poleRemovedL χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):=by
   intro t
   apply logRiesz_poleRemoved_analyticAt
   simpa using hσ
 have he:logRieszVertical χ σ=(λ t:ℝ↦ logRiesz (poleRemovedL χ) ((σ:ℂ)+(2*π*I)*(t:ℂ))):=by
   ext t
   dsimp [logRieszVertical]
   congr 1
   ring
 simpa only [he,mul_assoc,mul_comm,mul_left_comm] using congrFun (vertical_iteratedDeriv h n) t
lemma logRieszVertical_bound (n:ℕ) :
   ∃ D:ℝ,0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:ComplexChar q),χ.IsPrimitive →
     ∀ σ t:ℝ,1≤σ → σ≤2 →
       ‖iteratedDeriv n (logRieszVertical χ σ) t‖ ≤
         (D*((q:ℝ)+2)^(1/2:ℝ))*decayMajorant t:=by
 obtain ⟨D,hD,hb⟩:=primitive_logRiesz_bound n
 refine ⟨(2*π)^n*D,by positivity,?_⟩
 intro q _ χ hp σ t hσ c5
 have he:(σ:ℂ)+2*π*t*I=(σ:ℂ)+I*((2*π*t:ℝ):ℂ):=by push_cast; ring
 rw [logRieszVertical_iteratedDeriv χ hσ,norm_mul,norm_pow,he]
 have hc:‖(2:ℂ)*π*I‖=2*π:=by simp [Qu pi_pos]
 rw [hc]
 have ht:(|2*π*t|+2)^(-(3/2:ℝ))≤ decayMajorant t:=by
   dsimp [decayMajorant]
   apply QK (by positivity)
   · rw [abs_mul,abs_mul,Qu pi_pos]
     norm_num
     nlinarith [Qg t,pi_gt_three]
   · norm_num
 calc
   _≤(2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*(|2*π*t|+2)^(-(3/2:ℝ))):=
     Qa (hb q χ hp σ (2*π*t) hσ c5) (by positivity)
   _≤(2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*decayMajorant t):=by gcongr
   _=_:=by ring
lemma logRieszVertical_integrable {q:ℕ} [NeZero q] (χ:ComplexChar q)
   (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1≤σ) (c5:σ≤2) (n:ℕ) :
   Integrable (iteratedDeriv n (logRieszVertical χ σ)):=by
 obtain ⟨D,hD,hb⟩:=logRieszVertical_bound n
 exact integrable_of_decay_bound
   ((logRieszVertical_contDiff χ hσ).continuous_iteratedDeriv n (by simp))
   (hb q χ hp σ · hσ c5)
lemma logRiesz_mellinInv_bound (n:ℕ) :
   ∃ D:ℝ,0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:ComplexChar q),χ.IsPrimitive →
     ∀ σ x:ℝ,1≤σ → σ≤2 → 1<x →
       ‖mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(rlog x)^n:=by
 obtain ⟨D,hD,hb⟩:=logRieszVertical_bound n
 let J:ℝ:=∫ t,decayMajorant t
 refine ⟨D*(|J|+1),by dsimp [J]; positivity,?_⟩
 intro q _ χ hp σ x hσ c5 hx
 have c9:0<x:=by linarith
 have a5:0<rlog x:=log_pos hx
 have hi:=logRieszVertical_integrable χ hp hσ c5
 have hg:=logRieszVertical_contDiff χ hσ
 have n7:(∫ t,‖iteratedDeriv n (logRieszVertical χ σ) t‖)≤ D*((q:ℝ)+2)^(1/2:ℝ)*J:=
   integral_norm_le_of_decay_bound (hg.continuous_iteratedDeriv n (by simp)) (hb q χ hp σ · hσ c5)
 have hf:=fourierInv_decay hg hi n n7 (u:=rlog x) (by rwa [Qu a5])
 rw [mellinInv_eq_fourierInv σ _ (QY.mpr c9),norm_smul,
   Qx (QY.mpr c9)]
 have he:-(rlog (1/x))=rlog x:=by simp
 rw [he]
 change (1/x)^(-σ)*‖𝓕⁻ (logRieszVertical χ σ) (rlog x)‖≤_
 rw [one_div,Real.inv_rpow c9.le,<-rpow_neg c9.le,neg_neg]
 have hJ:J ≤ |J|+1:=by linarith [le_abs_self J]
 have u4:0≤ D*((q:ℝ)+2)^(1/2:ℝ):=by positivity
 calc
   _≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*J/|rlog x|^n):=Qa hf (by positivity)
   _≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*(|J|+1)/(rlog x)^n):=by
     rw [Qu a5]
     gcongr
   _=_:=by ring
open Complex Real Set MeasureTheory Filter Topology
noncomputable def primeCoeffs {q:ℕ} (χ:ComplexChar q) (n:ℕ):ℂ:=
 χ (n:ZMod q)*(Λ n:ℂ)
noncomputable def mainTerm {q:ℕ} (χ:ComplexChar q):ℂ:=by
 classical
 exact if χ=1 then 1 else 0
lemma mainTerm_norm_le {q:ℕ} (χ:ComplexChar q):‖mainTerm χ‖≤1:=by
 unfold mainTerm
 split_ifs <;> norm_num
lemma primeCoeffs_summable {q:ℕ} (χ:ComplexChar q) {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (primeCoeffs χ) s:=DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
lemma primeCoeffs_norm_le {q:ℕ} [NeZero q] (χ:ComplexChar q) (n:ℕ) :
   ‖primeCoeffs χ n‖≤rlog n:=by
 rw [primeCoeffs,norm_mul,norm_real,norm_eq_abs,
   Qi vonMangoldt_nonneg]
 exact (ZT vonMangoldt_nonneg (χ.norm_le_one _)).trans
   ArithmeticFunction.vonMangoldt_le_log
lemma primeRiesz_identity {q:ℕ} [NeZero q] (χ:ComplexChar q) {s:ℂ} (hs:1<s.re) :
   LSeries (primeCoeffs χ) s/(s*(s+1))=
     logRiesz (poleRemovedL χ) s+mainTerm χ*(1/((s-1)*s*(s+1))):=by
 have he:=primeLogDerivativeRegular_eq χ hs
 change primeLogDerivativeRegular χ s=LSeries (primeCoeffs χ) s-_ at he
 have a5:logRiesz (poleRemovedL χ) s=primeLogDerivativeRegular χ s/(s*(s+1)):=rfl
 have i4:s≠0:=by intro h; simp [h] at hs; norm_num at hs
 have c6:s-1≠0:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
 have al:s+1≠0:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
 rw [a5,he,mainTerm]
 split_ifs <;> field_simp <;> ring
lemma logRiesz_verticalIntegrable {q:ℕ} [NeZero q] (χ:ComplexChar q)
   (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1≤σ) (c5:σ≤2) :
   VerticalIntegrable (logRiesz (poleRemovedL χ)) σ:=by
 have hπ:(2*π:ℝ)≠0:=by positivity
 have hi:=(logRieszVertical_integrable χ hp hσ c5 0).comp_mul_left' (inv_ne_zero hπ)
 simp only [iteratedDeriv_zero] at hi
 have he:(λ t:ℝ↦ logRieszVertical χ σ ((2*π)⁻¹*t))=
     (λ t:ℝ↦ logRiesz (poleRemovedL χ) (σ+t*I)):=by
   ext t
   dsimp [logRieszVertical]
   congr 1
   push_cast
   field_simp
 rwa [he] at hi
lemma primeRiesz_mellinInv {q:ℕ} [NeZero q] (χ:ComplexChar q)
   (hp:χ.IsPrimitive) {σ x:ℝ} (hσ:1<σ) (c5:σ≤2) (hx:0<x) :
   mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)=
     rieszSum (primeCoeffs χ) x-mainTerm χ*poleRieszKernel (1/x):=by
 have he:rieszSum (primeCoeffs χ) x=
     mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+mainTerm χ*poleRieszKernel (1/x):=by
   rw [<-rieszSum_mellinInv hσ.le hx _ (primeCoeffs_summable χ (by simpa using hσ))]
   calc
     _=mellinInv σ (λ s↦ logRiesz (poleRemovedL χ) s+
         mainTerm χ*(1/((s-1)*s*(s+1)))) (1/x):=by
       unfold mellinInv
       congr 1
       apply integral_congr_ae
       filter_upwards [] with t
       rw [primeRiesz_identity χ (by simpa using hσ)]
     _=mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+
         mellinInv σ (λ s↦ mainTerm χ*(1/((s-1)*s*(s+1)))) (1/x):=
       mellinInv_add_of_verticalIntegrable (QY.mpr hx)
         (logRiesz_verticalIntegrable χ hp hσ.le c5) ((poleRiesz_verticalIntegrable hσ).const_mul _)
     _=_:=by rw [mellinInv_const_mul,poleRiesz_mellinInv hσ (QY.mpr hx)]
 linear_combination -he
lemma primeRiesz_error_bound (n:ℕ) :
   ∃ D:ℝ,0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:ComplexChar q),χ.IsPrimitive →
     ∀ σ x:ℝ,1<σ → σ≤2 → 1<x →
       ‖rieszSum (primeCoeffs χ) x-mainTerm χ*(x:ℂ)/2‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(rlog x)^n+1:=by
 obtain ⟨D,hD,hb⟩:=logRiesz_mellinInv_bound n
 refine ⟨D,hD,?_⟩
 intro q _ χ hp σ x hσ c5 hx
 have he:=primeRiesz_mellinInv χ hp hσ c5 (by linarith:0<x)
 rw [poleRieszKernel_inv hx.le] at he
 have i2:rieszSum (primeCoeffs χ) x-mainTerm χ*(x:ℂ)/2=
     mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+mainTerm χ*((-1+1/(2*x):ℝ):ℂ):=by
   push_cast at he ⊢
   linear_combination -he
 rw [i2]
 apply (Qs _ _).trans
 apply add_le_add (hb q χ hp σ x hσ.le c5 hx)
 rw [norm_mul,norm_real,norm_eq_abs]
 have ht:|-1+1/(2*x)|≤1:=by
   rw [Zk]
   have c9:0<x:=by linarith
   have k6:0≤1/(2*x):=by positivity
   have ak:1/(2*x)≤1:=(Zq (by positivity)).mpr (by linarith)
   constructor <;> linarith
 exact (mul_le_mul (mainTerm_norm_le χ) ht (Qg _) (by norm_num)).trans_eq (one_mul _)
open Complex Real Set MeasureTheory Filter Topology
noncomputable def weightedPrefix (a:ℕ → ℂ) (x:ℝ):ℂ:=
 ∑ n∈finIoc 0 ⌊x⌋₊,((x-(n:ℝ):ℝ):ℂ)*a n
lemma weightedPrefix_difference {x h:ℝ} (hh:0≤h) (a:ℕ → ℂ) :
   weightedPrefix a (x+h)-weightedPrefix a x=
     (h:ℂ)*(∑ n∈finIoc 0 ⌊x⌋₊,a n)+
     ∑ n∈finIoc ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n:=by
 classical
 have e2:⌊x⌋₊≤⌊x+h⌋₊:=QR (by linarith)
 have he:finIoc 0 ⌊x+h⌋₊=finIoc 0 ⌊x⌋₊ ∪ finIoc ⌊x⌋₊ ⌊x+h⌋₊:=by
   ext n
   simp only [Finset.mem_Ioc,Finset.mem_union]
   omega
 have hd:Disjoint (finIoc 0 ⌊x⌋₊) (finIoc ⌊x⌋₊ ⌊x+h⌋₊):=by
   rw [QG]
   intro n h₁ h₂
   simp only [Finset.mem_Ioc] at h₁ h₂
   omega
 unfold weightedPrefix
 rw [he,W8 hd]
 have hs:(∑ n∈finIoc 0 ⌊x⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n)=
     (h:ℂ)*(∑ n∈finIoc 0 ⌊x⌋₊,a n)+
     ∑ n∈finIoc 0 ⌊x⌋₊,((x-(n:ℝ):ℝ):ℂ)*a n:=by
   rw [Finset.mul_sum,<-sum_add_distrib]
   apply sum_eq rfl
   intro n _
   push_cast
   ring
 rw [hs]
 ring
lemma weightedPrefix_tail_bound {x h L:ℝ} (hx:0≤x) (hh:0≤h) (hL:0≤L)
   (a:ℕ → ℂ) (ha:∀ n∈finIoc ⌊x⌋₊ ⌊x+h⌋₊,‖a n‖≤L) :
   ‖∑ n∈finIoc ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n‖≤(h+1)*(h*L):=by
 have e2:⌊x⌋₊≤⌊x+h⌋₊:=QR (by linarith)
 have hn (n:ℕ) (hn:n∈finIoc ⌊x⌋₊ ⌊x+h⌋₊) :
     0≤x+h-(n:ℝ) ∧ x+h-(n:ℝ)≤h:=by
   obtain ⟨h₁,h₂⟩:=Finset.mem_Ioc.mp hn
   have d5:x<(n:ℝ):=by
     have d2:(⌊x⌋₊:ℝ)+1≤n:=by exact_mod_cast h₁
     linarith [Qy x]
   have v1:(n:ℝ)≤x+h:=(ZG (by linarith)).mp h₂
   constructor <;> linarith
 have hc:((finIoc ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)≤ h+1:=by
   rw [Nat.card_Ioc,Nat.cast_sub e2]
   have d5:=Qy x
   have v1:=Q6 (by linarith:0≤x+h)
   linarith
 calc
   _≤∑ n∈finIoc ⌊x⌋₊ ⌊x+h⌋₊,‖((x+h-(n:ℝ):ℝ):ℂ)*a n‖:=QF _ _
   _≤∑ _n∈finIoc ⌊x⌋₊ ⌊x+h⌋₊,h*L:=by
     apply Qd
     intro n d2
     rw [norm_mul,norm_real,norm_eq_abs,Qi (hn n d2).1]
     exact mul_le_mul (hn n d2).2 (ha n d2) (norm_nonneg _) hh
   _=((finIoc ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)*(h*L):=by simp
   _≤_:=Qb hc (Qe hh hL)
lemma prefix_unsmoothing {x h L:ℝ} (hx:0≤x) (hh:0<h) (hL:0≤L)
   (a:ℕ → ℂ) (δ:ℂ) (ha:∀ n∈finIoc ⌊x⌋₊ ⌊x+h⌋₊,‖a n‖≤L) :
   ‖(∑ n∈finIoc 0 ⌊x⌋₊,a n)-δ*(x:ℂ)‖ ≤
     (‖weightedPrefix a (x+h)-δ*((x+h:ℝ):ℂ)^2/2‖+
       ‖weightedPrefix a x-δ*(x:ℂ)^2/2‖)/h+(h+1)*L+‖δ‖*h/2:=by
 let T:=∑ n∈finIoc ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n
 let E (y:ℝ):=weightedPrefix a y-δ*(y:ℂ)^2/2
 have he:(h:ℂ)*((∑ n∈finIoc 0 ⌊x⌋₊,a n)-δ*(x:ℂ))=
     (E (x+h)-E x)-T+δ*(h:ℂ)^2/2:=by
   have hd:=weightedPrefix_difference (x:=x) hh.le a
   change weightedPrefix a (x+h)-weightedPrefix a x=_+T at hd
   dsimp [E]
   push_cast
   linear_combination -hd
 have hn:h*‖(∑ n∈finIoc 0 ⌊x⌋₊,a n)-δ*(x:ℂ)‖ ≤
     (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:=by
   calc
     _=‖(h:ℂ)*((∑ n∈finIoc 0 ⌊x⌋₊,a n)-δ*(x:ℂ))‖:=by
       rw [norm_mul,norm_real,norm_eq_abs,Qu hh]
     _=‖(E (x+h)-E x)-T+δ*(h:ℂ)^2/2‖:=congrArg norm he
     _≤‖E (x+h)-E x‖+‖T‖+‖δ*(h:ℂ)^2/2‖:=
       (Qs _ _).trans (add_le_add (QL _ _) le_rfl)
     _≤(‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:=by
       have hT:‖T‖≤(h+1)*(h*L):=weightedPrefix_tail_bound hx hh.le hL a ha
       have hδ:‖δ*(h:ℂ)^2/2‖=‖δ‖*h^2/2:=by
         simp [norm_pow,norm_real,norm_eq_abs,Qu hh]
       rw [hδ]
       exact add_le_add (add_le_add (QL _ _) hT) le_rfl
 have hd:h*((‖E (x+h)‖+‖E x‖)/h+(h+1)*L+‖δ‖*h/2)=
     (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:=by field_simp
 dsimp [E] at hn hd
 apply (mul_le_mul_iff_left₀ hh).mp
 rw [mul_comm _ h,mul_comm _ h,hd]
 exact hn
open Complex Real Set MeasureTheory Filter Topology
lemma weightedPrefix_eq_mul_rieszSum (a:ℕ → ℂ) {x:ℝ} (hx:0<x) :
   weightedPrefix a x=(x:ℂ)*rieszSum a x:=by
 unfold weightedPrefix rieszSum
 rw [Finset.mul_sum]
 apply sum_eq rfl
 intro n hn
 have c9:(x:ℂ)≠0:=by exact_mod_cast hx.ne'
 push_cast
 field_simp
lemma rpow_one_add_inv_log {x:ℝ} (hx:1<x) :
   x^(1+1/rlog x)=Real.exp 1*x:=by
 have c9:0<x:=by linarith
 have a5:rlog x≠0:=(log_pos hx).ne'
 rw [rpow_add c9,rpow_one,Z6 c9]
 rw [mul_one_div_cancel a5]
 ring
lemma primeWeighted_error_bound (a:ℝ) :
   ∃ D:ℝ,0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:ComplexChar q),χ.IsPrimitive →
     ∀ x:ℝ,1<x → 1≤rlog x →
       ‖weightedPrefix (primeCoeffs χ) x-mainTerm χ*(x:ℂ)^2/2‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^2*(rlog x)^(-a)+x:=by
 obtain ⟨D,hD,hb⟩:=primeRiesz_error_bound ⌈a⌉₊
 refine ⟨D*Real.exp 1,by positivity,?_⟩
 intro q _ χ hp x hx hL
 have c9:0<x:=by linarith
 have a5:0<rlog x:=log_pos hx
 have hσ:1<1+1/rlog x:=by linarith [QY.mpr a5]
 have c5:1+1/rlog x≤2:=by
   have:1/rlog x≤1:=(Zq a5).mpr hL
   linarith
 have he:weightedPrefix (primeCoeffs χ) x-mainTerm χ*(x:ℂ)^2/2=
     (x:ℂ)*(rieszSum (primeCoeffs χ) x-mainTerm χ*(x:ℂ)/2):=by
   rw [weightedPrefix_eq_mul_rieszSum _ c9]
   ring
 rw [he,norm_mul,norm_real,norm_eq_abs,Qu c9]
 calc
   _≤ x*(D*((q:ℝ)+2)^(1/2:ℝ)*x^(1+1/rlog x)/(rlog x)^⌈a⌉₊+1):=
     Qa (hb q χ hp _ x hσ c5 hx) c9.le
   _=D*Real.exp 1*((q:ℝ)+2)^(1/2:ℝ)*x^2*(rlog x)^(-(⌈a⌉₊:ℝ))+x:=by
     rw [rpow_one_add_inv_log hx,rpow_neg a5.le,rpow_natCast]
     ring
   _≤_:=by
     have hn:a≤(⌈a⌉₊:ℝ):=Xu a
     gcongr
end
-- Main
section
open Complex Real Set MeasureTheory Filter Topology
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
lemma primeCharError_log_bound (A B:ℝ) (hA:0<A) (hB:0<B) :
   ∃ M:ℝ,0<M ∧ ∀ (q:ℕ) [NeZero q] (χ:ComplexChar q),χ.IsPrimitive →
     ∀ x:ℝ,2≤x → 1≤rlog x → (rlog x)^(2*A+2)≤x →
       (q:ℝ)≤(rlog x)^B →
       ‖primeCharError x χ‖≤M*x*(rlog x)^(-A):=by
 obtain ⟨D,hD,hb⟩:=primeWeighted_error_bound (B+2*A+2)
 refine ⟨15*D+8,by positivity,?_⟩
 intro q _ χ hp x hx hL b7 hq
 let L:=rlog x
 let K:=A+2
 let a:=B+2*A+2
 let Q:=((q:ℝ)+2)^(1/2:ℝ)
 let h:=x/L^K
 have c9:0<x:=by linarith
 have e5:1<x:=by linarith
 have c3:0<L:=lt_of_lt_of_le zero_lt_one hL
 have hK:0<K:=by dsimp [K]; linarith
 have ha:0<a:=by dsimp [a]; linarith
 have je:0<L^K:=Qz c3 _
 have dn:0<h:=div_pos c9 je
 have su:1≤L^K:=one_le_rpow hL hK.le
 have vb:h≤x:=(div_le_self c9.le su)
 have sr:L^K≤x:=by
   apply (rpow_mono_exp hL (show K≤2*A+2 by dsimp [K]; linarith)).trans
   exact b7
 have vd:1≤h:=(le_div_iff₀ je).mpr (by simpa using sr)
 have ir:x≤x+h:=by linarith
 have hy:1<x+h:=by linarith
 have no:x+h≤2*x:=by linarith
 have y3:L≤rlog (x+h):=Q1 c9 ir
 have mv:1≤rlog (x+h):=hL.trans y3
 have ms:rlog (x+h)≤2*L:=by
   calc
     _≤ rlog (x^2):=Q1 (by linarith) (by nlinarith)
     _=_:=by rw [log_pow]; rfl
 have i8:0≤Q:=by dsimp [Q]; positivity
 have hQ:Q≤3*L^B:=by
   have ou:1≤(q:ℝ)+2:=by have:=Qf (α:=ℝ) q; linarith
   have tb:Q≤(q:ℝ)+2:=by
     simpa only [rpow_one] using
       rpow_mono_exp ou (show (1/2:ℝ)≤1 by norm_num)
   have ey:1≤L^B:=one_le_rpow hL hB.le
   linarith
 let E (y:ℝ):=‖weightedPrefix (primeCoeffs χ) y-mainTerm χ*(y:ℂ)^2/2‖
 have vo:E x≤D*Q*x^2*L^(-a)+x:=hb q χ hp x e5 hL
 have vn:E  (x+h)≤4*D*Q*x^2*L^(-a)+2*x:=by
   calc
     _≤ D*Q*(x+h)^2*(rlog (x+h))^(-a)+(x+h):=hb q χ hp (x+h) hy mv
     _≤ D*Q*(2*x)^2*L^(-a)+2*x:=by
       apply add_le_add _ no
       apply mul_le_mul _ (QK c3 y3 (neg_nonpos.mpr ha.le)) (by positivity) (by positivity)
       gcongr
     _=_:=by ring
 have i7 (n:ℕ) (hn:n∈finIoc ⌊x⌋₊ ⌊x+h⌋₊) :
     ‖primeCoeffs χ n‖≤2*L:=by
   have c7:0<(n:ℝ):=by exact_mod_cast (show 0<n by have:=(Finset.mem_Ioc.mp hn).1; omega)
   have n3:(n:ℝ)≤x+h:=(ZG (by linarith:0≤x+h)).mp (Finset.mem_Ioc.mp hn).2
   exact (primeCoeffs_norm_le χ n).trans ((Q1 c7 n3).trans ms)
 have b8:primeCharError x χ=
     (∑ n∈finIoc 0 ⌊x⌋₊,primeCoeffs χ n)-mainTerm χ*(x:ℂ):=by
   classical
   simp only [primeCharError,primeCharPrefix,primeCoeffs,mainTerm]
   split_ifs <;> simp
 rw [b8]
 have hu:=prefix_unsmoothing c9.le dn (show 0≤2*L by positivity)
   (primeCoeffs χ) (mainTerm χ) i7
 change _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖mainTerm χ‖*h/2 at hu
 have hδ:‖mainTerm χ‖*h/2≤h:=by
   have:=Qb (mainTerm_norm_le χ) dn.le
   linarith
 have d1:(h+1)*(2*L)≤4*h*L:=by nlinarith
 have z5:(E   (x+h)+E x)/h≤15*D*x*L^(-A)+3*x*L^(-A):=by
   calc
     _≤(5*D*Q*x^2*L^(-a)+3*x)/h:=by
       apply Qh _ dn.le
       linarith
     _≤(5*D*(3*L^B)*x^2*L^(-a)+3*x)/h:=by gcongr
     _=(15*D*L^B*x^2*L^(-a)+3*x)/h:=by ring
     _=15*D*x*L^(-A)+3*L^K:=by
       dsimp [h]
       rw [div_eq_mul_inv,inv_div]
       have hr:L^B*L^(-a)*L^K=L^(-A):=by
         rw [<-rpow_add c3,<-rpow_add c3]
         congr 1
         dsimp [a,K]
         ring
       field_simp
       linear_combination 15*D*x*hr
     _≤_:=by
       have ht:L^K≤x*L^(-A):=by
         calc
           _=L^(2*A+2)*L^(-A):=by rw [<-rpow_add c3]; congr 1; dsimp [K]; ring
           _≤_:=Qb b7 (by positivity)
       nlinarith [ht]
 have b4:h≤x*L^(-A):=by
   dsimp [h]
   rw [div_eq_mul_inv,<-rpow_neg c3.le]
   exact Qa
     (rpow_mono_exp hL (show -K≤-A by dsimp [K]; linarith)) c9.le
 have p1:4*h*L≤4*x*L^(-A):=by
   calc
     _=4*x*L^(1-K):=by
       dsimp [h]
       rw [div_eq_mul_inv,Real.rpow_sub c3,rpow_one]
       ring
     _≤_:=Qa
       (rpow_mono_exp hL (show 1-K≤-A by dsimp [K]; linarith)) (by positivity)
 calc
   _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖mainTerm χ‖*h/2:=hu
   _≤(15*D*x*L^(-A)+3*x*L^(-A))+4*x*L^(-A)+x*L^(-A):=
     add_le_add (add_le_add z5 (d1.trans p1)) (hδ.trans b4)
   _=_:=by ring
theorem siegelWalfisz:SiegelWalfisz:=by
 intro A B hA hB
 obtain ⟨M,hM,hb⟩:=primeCharError_log_bound A B hA hB
 have du:∀ᶠ x:ℝ in atTop,2≤x ∧ 1≤rlog x ∧ (rlog x)^(2*A+2)≤x:=by
   filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (Real.exp 1),
     eventually_log_rpow_le_rpow (2*A+2) (by norm_num:(0:ℝ)<1)] with x hx bb hp
   refine ⟨hx,?_,by simpa only [rpow_one] using hp⟩
   rw [<-Real.log_exp (1:ℝ)]
   exact Q1 (Real.exp_pos _) bb
 obtain ⟨x₀,ah⟩:=eventually_atTop.mp du
 refine ⟨M,hM,max x₀ 2,by have:=le_max_right x₀ (2:ℝ); linarith,?_⟩
 intro x hx d hd gn χ hχ
 let:NeZero d:=⟨ne_of_gt hd⟩
 obtain ⟨nt,a5,b7⟩:=ah x ((le_max_left _ _).trans hx)
 exact hb d χ hχ x nt a5 b7 gn
theorem bombieriVinogradov:BombieriVinogradov:=
 bombieriVinogradov_of_siegelWalfisz siegelWalfisz
end
end
end OAI.LargePrimeGaps

namespace MaynardH2
open Finset (abs_prod abs_sum_le_sum_abs card_le_card card_range card_univ erase_eq_of_notMem ext_iff filter_subset mem_Ioc mem_insert_self mem_of_mem_filter mem_range mem_union mem_univ mul_prod_erase mul_sum prod_congr prod_const prod_eq_zero prod_filter prod_insert prod_inv_distrib prod_le_prod prod_map prod_mul_distrib prod_nonneg prod_one_add prod_pos prod_pow subset_univ sum_add_distrib sum_comm sum_const sum_eq_single sum_eq_zero sum_filter sum_image sum_insert sum_le_sum sum_mul sum_mul_sum sum_nbij' sum_nonneg sum_range_succ sum_sub_distrib sum_subset sum_union)
open Fintype (card_coe card_fin sum_equiv sum_prod_type sum_prod_type')
open Function (Injective update update_of_ne update_self)
open Nat (cast_mul cast_nonneg cast_prod cast_sub ceil div_add_mod floor_le floor_mono le_ceil le_floor le_succ mod_lt primeFactors_prod)
open Real (exp log_le_log log_natCast_nonneg log_nonneg log_pos log_pow log_rpow norm_eq_abs rpow_add rpow_natCast rpow_nonneg rpow_one sqrt)
open Set (InjOn)
open Finset renaming Icc → finIcc
open Finset renaming Ioc → finIoc
open Finset renaming mem_filter → filter_mem
open Finset renaming sum_congr → sum_eq
open Finset renaming sum_le_sum_of_subset_of_nonneg → sum_le_of_subset
open Real renaming rpow_le_rpow_of_exponent_le → rpow_mono_exp
open Real renaming log → rlog

open scoped BigOperators

/-! ### Module 1:Discrete Variational Construction -/

private lemma harmonic_pow_two_ge (n:ℕ) :
   1+(n:ℝ)/2≤∑ j∈Finset.range (2^n),(1:ℝ)/((j+1:ℕ):ℝ):=by
 induction n with
 | zero=>simp
 | succ n ih=>
   have a7:2^(n+1)=2^n+2^n:=by ring
   rw [a7,Finset.sum_range_add]
   have d1:(1:ℝ)/2≤∑    j∈Finset.range (2^n),(1:ℝ)/((2^n+j+1:ℕ):ℝ):=by
     have f3:∀ j∈Finset.range (2^n),
         (1:ℝ)/(2*(2^n:ℝ))≤(1:ℝ)/((2^n+j+1:ℕ):ℝ):=by
       intro j hj
       have tq:j < 2^n:=Ql.mp hj
       have d9:(0:ℝ) < ((2^n+j+1:ℕ):ℝ):=by positivity
       rw [one_div_le_one_div (by positivity) d9]
       have c2:2^n+j+1≤2*2^n:=by omega
       exact_mod_cast c2
     calc (1:ℝ)/2
        =(2^n:ℝ)*((1:ℝ)/(2*(2^n:ℝ))):=by
             have c1:(2^n:ℝ)≠0:=by positivity
             field_simp
       _=∑ _j∈Finset.range (2^n),(1:ℝ)/(2*(2^n:ℝ)):=by
             simp [sum_const,nsmul_eq_mul]
       _≤∑ j∈Finset.range (2^n),(1:ℝ)/((2^n+j+1:ℕ):ℝ):=
             Qd f3
   have j1:((n+1:ℕ):ℝ)=(n:ℝ)+1:=by push_cast; ring
   rw [j1]
   linarith

private lemma sum_inv_sq_bounds (B:ℕ) (hB:1≤ B) :
   1≤∑ j∈Finset.range B,(1:ℝ)/((j+1:ℕ):ℝ)^2 ∧
   ∑ j∈Finset.range B,(1:ℝ)/((j+1:ℕ):ℝ)^2≤2-1/(B:ℝ):=by
 induction B with
 | zero=>omega
 | succ n ih=>
   cases n with
   | zero=>
     norm_num
   | succ m=>
     have hm:1≤ m+1:=by omega
     obtain ⟨d5,f8⟩:=ih hm
     rw [Zs]
     constructor
     · have j6:(0:ℝ)≤(1:ℝ)/((m+1+1:ℕ):ℝ)^2:=by positivity
       linarith
     · have t4:(1:ℝ)/((m+1+1:ℕ):ℝ)^2    ≤
           1/((m+1:ℕ):ℝ)-1/((m+1+1:ℕ):ℝ):=by
         have h1:(0:ℝ) < ((m+1:ℕ):ℝ):=by positivity
         have h2:(0:ℝ) < ((m+1+1:ℕ):ℝ):=by positivity
         have d3:1/((m+1:ℕ):ℝ)-1/((m+1+1:ℕ):ℝ) =
             1/(((m+1:ℕ):ℝ)*((m+1+1:ℕ):ℝ)):=by
           field_simp
           push_cast
           ring
         rw [d3,one_div_le_one_div (by positivity) (by positivity)]
         have c2:((m+1:ℕ):ℝ)≤((m+1+1:ℕ):ℝ):=by
           exact_mod_cast XB (m+1)
         nlinarith
       linarith

private lemma pi_sum_weight_factor {k L:ℕ} (hL:1≤ L) (m:Fin k)
   (w:Fin k → Fin L → ℝ) :
   ∑ a∈(Finset.univ:Finset (Fin k → Fin L)).filter (λ a↦ a m=⟨0,hL⟩),
     ∏ i∈Finset.univ.erase m,w i (a i) =
   ∏ i∈Finset.univ.erase m,∑ b:Fin L,w i b:=by
 let S:Finset (Fin k):=Finset.univ.erase m
 have b2:∏    i∈S,∑ b:Fin L,w i b =
     ∑ f∈(Finset.univ:Finset (Fin k → Fin L)).filter (λ f↦ f m=⟨0,hL⟩),
       ∏ i∈S,w i (f i):=by
   rw [Finset.prod_sum]
   symm
   refine W9
     (λ f↦ fun i _=>f i)
     (λ g↦ fun i=>if hi:i∈S then g i hi else ⟨0,hL⟩)
     ?_ ?_ ?_ ?_ ?_
   · intro f _
     exact Finset.mem_pi.mpr (λ i _↦ mem_univ (f i))
   · intro g _
     rw [filter_mem]
     exact ⟨mem_univ _,by simp [S]⟩
   · intro f hf
     rw [filter_mem] at hf
     funext i
     by_cases hi:i∈S
     · simp [hi]
     · have f7:i=m:=by
         by_contra c1
         exact hi (Q5.mpr ⟨c1,mem_univ i⟩)
       subst f7
       simp [hi,hf.2]
   · intro g _
     funext i hi
     simp [hi]
   · intro f _
     exact (Finset.prod_attach S (λ i↦ w i (f i))).symm
 exact b2.symm

private lemma maynard_weights_from_params (M_target:ℝ) (B k L:ℕ)
   (fh:4≤ B) (ji:k=4*B)
   (y2:8*max M_target 0+16 < ∑ j∈Finset.range B,(1:ℝ)/((j+1:ℕ):ℝ))
   (ex:L=ceil     (2*(k:ℝ) *
     ((∑ j∈Finset.range B,(1:ℝ)/((j+1:ℕ):ℝ)) /
      (∑ j∈Finset.range B,(1:ℝ)/((j+1:ℕ):ℝ)^2)))+B) :
   ∃ (_:1≤ k) (hL:1≤ L) (c:(Fin k → Fin L) → ℝ),
     (∀ a,0≤ c a) ∧
     (∀ a,L < ∑ i:Fin k,((a i).val+1) → c a=0) ∧
     0 < ∑ a:Fin k → Fin L,(c a)^2 ∧
     M_target*(∑ a:Fin k → Fin L,(c a)^2) <
       (1/(L:ℝ))*∑ m:Fin k,
         ∑ a∈(Finset.univ:Finset (Fin k → Fin L)).filter (λ a↦ a m=⟨0,hL⟩),
           (∑ b:Fin L,c (update a m b))^2:=by
 have jy:1≤ B:=by omega
 set S0:ℝ:=∑ j∈Finset.range B,(1:ℝ)/((j+1:ℕ):ℝ)^2 with cd
 set S1:ℝ:=∑ j∈Finset.range B,(1:ℝ)/((j+1:ℕ):ℝ) with cb
 have m3:=sum_inv_sq_bounds B jy
 have eo:1≤ S0:=m3.1
 have rs:S0 < 2:=by
   have d9:(0:ℝ) < 1/(B:ℝ):=by positivity
   linarith [m3.2]
 have mn:16 < S1:=by
   have:0≤ max M_target 0:=le_max_right _ _
   linarith
 set mu:ℝ:=S1/S0 with s3
 have nb:8 < mu:=by
   rw [s3,lt_div_iff₀ (by linarith)]
   linarith
 have s2:1≤ mu:=by linarith
 have w8:1≤ k:=by omega
 have ig:L=ceil (2*(k:ℝ)*mu)+B:=ex
 have ie:2*(k:ℝ)*mu≤((L-B:ℕ):ℝ):=by
   have b0:L-B=ceil (2*(k:ℝ)*mu):=by omega
   rw [b0]
   exact Xu _
 have nd:k      < L:=by
   have h1:(k:ℝ) < 2*(k:ℝ)*mu:=by
     have o1:(0:ℝ) < (k:ℝ):=by positivity
     nlinarith
   have h2:2*(k:ℝ)*mu≤(L:ℝ):=by
     calc 2*(k:ℝ)*mu≤(ceil (2*(k:ℝ)*mu):ℝ):=Xu _
       _≤(L:ℝ):=by
         have c2:ceil (2*(k:ℝ)*mu)≤ L:=by omega
         exact_mod_cast c2
   exact_mod_cast lt_of_lt_of_le h1 h2
 have b3:1≤ L:=by omega
 have vt:B≤ L:=by omega
 have ic:(L:ℝ)≤4*(k:ℝ)*mu:=by
   have gt:(ceil (2*(k:ℝ)*mu):ℝ) < 2*(k:ℝ)*mu+1:=
     Xa (by positivity)
   have sm:(L:ℝ)=(ceil (2*(k:ℝ)*mu):ℝ)+(B:ℝ):=by
     rw [ig]; push_cast; ring
   have ay:(k:ℝ)=4*(B:ℝ):=by rw [ji]; push_cast; ring
   have ik:(4:ℝ)≤(B:ℝ):=by exact_mod_cast fh
   nlinarith
 let g:Fin L → ℝ:=fun a=>if a.val < B then (1:ℝ)/((a.val+1:ℕ):ℝ) else 0
 have x2:∀ a,0≤ g a:=by
   intro a; dsimp [g]; split_ifs <;> positivity
 have e6:∑        b:Fin L,(g b)^2=S0:=by
   calc ∑ b:Fin L,(g b)^2
      =∑ j∈Finset.range L,if j < B then (1:ℝ)/((j+1:ℕ):ℝ)^2 else 0:=by
           rw [Z8 (λ j↦ (if j < B then (1:ℝ)/((j+1:ℕ):ℝ) else 0)^2) L]
           refine sum_eq rfl (λ j _↦ ?_)
           split_ifs <;> ring
     _=∑ j∈(Finset.range L).filter (· < B),(1:ℝ)/((j+1:ℕ):ℝ)^2:=by
           rw [sum_filter]
     _=S0:=by
           rw [cd]; congr 1; ext j; simp only [filter_mem,mem_range]; omega
 have x1:∑     b:Fin L,g b=S1:=by
   calc ∑ b:Fin L,g b
      =∑ j∈Finset.range L,if j < B then (1:ℝ)/((j+1:ℕ):ℝ) else 0:=
           Z8 (λ j↦ if j < B then (1:ℝ)/((j+1:ℕ):ℝ) else 0) L
     _=∑ j∈(Finset.range L).filter (· < B),(1:ℝ)/((j+1:ℕ):ℝ):=by
           rw [sum_filter]
     _=S1:=by
           rw [cb]; congr 1; ext j; simp only [filter_mem,mem_range]; omega
 have s5:∑      b:Fin L,((b.val+1:ℕ):ℝ)*(g b)^2=S1:=by
   have h1:∀ b:Fin L,((b.val+1:ℕ):ℝ)*(g b)^2=g b:=by
     intro b; dsimp [g]; split_ifs
     · have c1:((b.val+1:ℕ):ℝ)≠0:=by positivity
       field_simp
     · ring
   simp_rw [h1]
   exact x1
 have en:S0≠0:=by linarith
 have g0:S1=mu*S0:=by
   rw [s3,div_mul_cancel₀ _ en]
 have r4:∑          b:Fin L,(((b.val+1:ℕ):ℝ)-mu)*(g b)^2=0:=by
   have h1:∑ b:Fin L,(((b.val+1:ℕ):ℝ)-mu)*(g b)^2 =
       (∑ b:Fin L,((b.val+1:ℕ):ℝ)*(g b)^2) -
       mu*(∑ b:Fin L,(g b)^2):=by
     rw [QC,<- sum_sub_distrib]
     refine sum_eq rfl (λ b _↦ by ring)
   rw [h1,s5,e6,g0]
   ring
 have dr:∑     b:Fin L,(((b.val+1:ℕ):ℝ)-mu)^2*(g b)^2≤(B:ℝ):=by
   have h1:∑ b:Fin L,(((b.val+1:ℕ):ℝ)-mu)^2*(g b)^2 =
       (∑ b:Fin L,((b.val+1:ℕ):ℝ)^2*(g b)^2) -
       2*mu*(∑ b:Fin L,((b.val+1:ℕ):ℝ)*(g b)^2) +
       mu^2*(∑ b:Fin L,(g b)^2):=by
     simp_rw [QC,<- sum_sub_distrib,<- sum_add_distrib]
     refine sum_eq rfl (λ b _↦ by ring)
   have k7:∑  b:Fin L,((b.val+1:ℕ):ℝ)^2*(g b)^2=(B:ℝ):=by
     have f3:∀ b:Fin L,((b.val+1:ℕ):ℝ)^2*(g b)^2 =
         if b.val < B then (1:ℝ) else 0:=by
       intro b; dsimp [g]; split_ifs
       · have c1:((b.val+1:ℕ):ℝ)≠0:=by positivity
         field_simp
       · ring
     simp_rw [f3]
     rw [Z8 (λ j↦ if j < B then (1:ℝ) else 0) L]
     rw [<- sum_filter]
     have b8:(Finset.range L).filter (· < B)=Finset.range B:=by
       ext j; simp only [filter_mem,mem_range]; omega
     rw [b8]
     rw [sum_const,card_range,nsmul_eq_mul,mul_one]
   rw [h1,k7,s5,e6,g0]
   have j6:0≤ mu^2*S0:=Qe (Qk _) (by linarith)
   linarith
 let c:(Fin k → Fin L) → ℝ:=fun a=>
   if ∑ i:Fin k,((a i).val+1)≤ L then ∏ i:Fin k,g (a i) else 0
 refine ⟨w8,b3,c,?_,?_,?_,?_⟩
 · intro a; dsimp [c]; split_ifs
   · exact QP (λ i _↦ x2 (a i))
   · linarith
 · intro a ba
   dsimp [c]
   rw [Qm (not_le.mpr ba)]
 · let a0:Fin k → Fin L:=fun _=>⟨0,b3⟩
   have r0:c a0=1:=by
     dsimp [c,a0]
     have a8:∑ _i:Fin k,(0+1)=k:=by simp
     rw [a8,Q2 (by omega)]
     refine Wu (λ i _↦ ?_)
     dsimp [g]; rw [Q2 (by omega)]; norm_num
   have jj:(c a0)^2≤∑ a:Fin k → Fin L,(c a)^2:=
     XU (f:=fun a=>(c a)^2) (λ a _↦ Qk _) (mem_univ a0)
   rw [r0] at jj
   linarith
 · have ii:∑    a:Fin k → Fin L,(c a)^2≤ S0^k:=by
     calc ∑ a:Fin k → Fin L,(c a)^2
        ≤∑ a:Fin k → Fin L,∏ i:Fin k,(g (a i))^2:=by
             refine Qd (λ a _↦ ?_)
             dsimp [c]; split_ifs
             · rw [prod_pow]
             · rw [zero_pow (by norm_num:2≠0)]
               exact QP (λ i _↦ Qk _)
       _=∏ _i:Fin k,∑ b:Fin L,(g b)^2:=by
             rw [Zb]
       _=S0^k:=by
             simp [e6]
   have fb:∀     m:Fin k,
       (1/2:ℝ)*S1^2*S0^(k-1) ≤
       ∑ a∈(Finset.univ:Finset (Fin k → Fin L)).filter (λ a↦ a m=⟨0,b3⟩),
         (∑ b:Fin L,c (update a m b))^2:=by
     intro m
     let Um:Finset (Fin k → Fin L):=
       (Finset.univ:Finset (Fin k → Fin L)).filter (λ a↦ a m=⟨0,b3⟩)
     let Sm:Finset (Fin k):=Finset.univ.erase m
     have i1:Sm.card=k-1:=by simp [Sm]
     let W:(Fin k → Fin L) → ℝ:=fun a=>∏ i∈Sm,(g (a i))^2
     have n8:∀ a,0≤ W a:=fun a=>QP (λ i _↦ Qk _)
     have ej:∑ a∈Um,W a=S0^(k-1):=by
       calc ∑ a∈Um,W a
          =∏ _i∈Sm,∑ b:Fin L,(g b)^2:=pi_sum_weight_factor b3 m (λ _ b↦ (g b)^2)
         _=S0^(k-1):=by simp [e6,i1]
     let Y:(Fin k → Fin L) → ℕ:=fun a=>∑ i∈Sm,((a i).val+1)
     have o2:∀    a∈Um,Y a≤ L-B →
         (∑ b:Fin L,c (update a m b))^2=S1^2*W a:=by
       intro a _ vj
       have f3:∀    b:Fin L,c (update a m b) =
           g b*∏ i∈Sm,g (a i):=by
         intro b
         by_cases hb:b.val < B
         · have bl:∑ i:Fin k,((update a m b i).val+1)≤ L:=by
             rw [<- Finset.add_sum_erase _ _ (mem_univ m)]
             have b8:∑ i∈Sm,((update a m b i).val+1)=Y a:=by
               refine sum_eq rfl (λ i hi↦ ?_)
               have c1:i≠m:=(Q5.mp hi).1
               simp [QJ c1]
             simp only [update_self]
             rw [b8]
             omega
           dsimp [c]
           rw [Q2 bl,<- QQ _ _ (mem_univ m)]
           simp only [update_self]
           congr 1
           refine prod_congr rfl (λ i hi↦ ?_)
           have c1:i≠m:=(Q5.mp hi).1
           simp [QJ c1]
         · have jk:g b=0:=by dsimp [g]; rw [Qm hb]
           rw [jk,zero_mul]
           dsimp [c]
           split_ifs with c2
           · rw [<- QQ _ _ (mem_univ m)]
             simp [update_self,jk]
           · rfl
       simp_rw [f3]
       rw [<- Z1,x1,mul_pow,<- prod_pow]
     have aa:S1^2*∑       a∈Um.filter (λ a↦ Y a≤ L-B),W a ≤
         ∑ a∈Um,(∑ b:Fin L,c (update a m b))^2:=by
       rw [QC]
       calc ∑ a∈Um.filter (λ a↦ Y a≤ L-B),S1^2*W a
          =∑ a∈Um.filter (λ a↦ Y a≤ L-B),
               (∑ b:Fin L,c (update a m b))^2:=by
             refine sum_eq rfl (λ a ha↦ ?_)
             rw [filter_mem] at ha
             exact (o2 a ha.1 ha.2).symm
         _≤∑ a∈Um,(∑ b:Fin L,c (update a m b))^2:=
             sum_le_of_subset (QU _ _)
               (λ _ _ _↦ Qk _)
     have y7:∑       a∈Um,((Y a:ℝ)-((k-1:ℕ):ℝ)*mu)^2*W a ≤
         (k:ℝ)*(B:ℝ)*S0^(k-1):=by
       have u6:∀ a,(Y a:ℝ)-((k-1:ℕ):ℝ)*mu =
           ∑ i∈Sm,((((a i).val+1:ℕ):ℝ)-mu):=by
         intro a
         dsimp [Y]
         rw [XI,sum_sub_distrib,sum_const,nsmul_eq_mul,i1]
       simp_rw [u6,sq,sum_mul_sum,Z1]
       rw [Ze]
       have q1:∀     i∈Sm,
           ∑ a∈Um,∑ j∈Sm,
             ((((a i).val+1:ℕ):ℝ)-mu)*((((a j).val+1:ℕ):ℝ)-mu)*W a ≤
           (B:ℝ)*S0^(k-2):=by
         intro i hi
         rw [Ze]
         have g1:∀    j∈Sm,
             ∑ a∈Um,
               ((((a i).val+1:ℕ):ℝ)-mu)*((((a j).val+1:ℕ):ℝ)-mu)*W a =
             if j=i then
               (∑ b:Fin L,(((b.val+1:ℕ):ℝ)-mu)^2*(g b)^2)*S0^(k-2)
             else 0:=by
           intro j hj
           by_cases az:j=i
           · subst j
             rw [Q2 rfl]
             let w:Fin k → Fin L → ℝ:=fun r b=>
               if r=i then (((b.val+1:ℕ):ℝ)-mu)^2*(g b)^2 else (g b)^2
             have y9:∀ a,
                 ((((a i).val+1:ℕ):ℝ)-mu)*((((a i).val+1:ℕ):ℝ)-mu)*W a =
                 ∏ r∈Sm,w r (a r):=by
               intro a
               dsimp [W]
               rw [<- QQ Sm (λ r↦ (g (a r))^2) hi]
               rw [<- QQ Sm (λ r↦ w r (a r)) hi]
               have h1:w i (a i)=((((a i).val+1:ℕ):ℝ)-mu)^2*(g (a i))^2:=by
                 simp [w]
               have h2:∏ r∈Sm.erase i,w r (a r)=∏ r∈Sm.erase i,(g (a r))^2:=by
                 refine prod_congr rfl (λ r hr↦ ?_)
                 have c1:r≠i:=(Q5.mp hr).1
                 simp [w,c1]
               rw [h1,h2]; ring
             simp_rw [y9]
             rw [pi_sum_weight_factor b3 m w]
             rw [<- QQ Sm _ hi]
             have h1:∑ b:Fin L,w i b =
                 ∑ b:Fin L,(((b.val+1:ℕ):ℝ)-mu)^2*(g b)^2:=by
               simp only [w,↓reduceIte]
             have h2:∏ r∈Sm.erase i,∑ b:Fin L,w r b=S0^(k-2):=by
               have b8:∀ r∈Sm.erase i,∑ b:Fin L,w r b=S0:=by
                 intro r hr
                 have c1:r≠i:=(Q5.mp hr).1
                 simp only [w,c1,↓reduceIte,e6]
               rw [prod_congr rfl b8,prod_const]
               have ee:(Sm.erase i).card=k-2:=by
                 rw [Finset.card_erase_of_mem hi,i1]; omega
               rw [ee]
             rw [h1,h2]
           · rw [Qm     az]
             let w:Fin k → Fin L → ℝ:=fun r b=>
               if r=i ∨ r=j then (((b.val+1:ℕ):ℝ)-mu)*(g b)^2 else (g b)^2
             have y9:∀   a,
                 ((((a i).val+1:ℕ):ℝ)-mu)*((((a j).val+1:ℕ):ℝ)-mu)*W a =
                 ∏ r∈Sm,w r (a r):=by
               intro a
               dsimp [W]
               rw [<- QQ Sm (λ r↦ (g (a r))^2) hi]
               rw [<- QQ Sm (λ r↦ w r (a r)) hi]
               have s4:j∈Sm.erase i:=Q5.mpr ⟨az,hj⟩
               rw [<- QQ (Sm.erase i) (λ r↦ (g (a r))^2) s4]
               rw [<- QQ (Sm.erase i) (λ r↦ w r (a r)) s4]
               have h1:w i (a i)=((((a i).val+1:ℕ):ℝ)-mu)*(g (a i))^2:=by
                 simp [w]
               have h2:w j (a j)=((((a j).val+1:ℕ):ℝ)-mu)*(g (a j))^2:=by
                 simp [w]
               have h3:∏ r∈(Sm.erase i).erase j,w r (a r) =
                   ∏ r∈(Sm.erase i).erase j,(g (a r))^2:=by
                 refine prod_congr rfl (λ r hr↦ ?_)
                 have km:r≠j:=(Q5.mp hr).1
                 have kn:r≠i:=(Q5.mp (Q5.mp hr).2).1
                 simp [w,kn,km]
               rw [h1,h2,h3]; ring
             simp_rw [y9]
             rw [pi_sum_weight_factor b3 m w]
             refine Zi hi ?_
             simp only [w,true_or,↓reduceIte]
             exact r4
         rw [sum_eq rfl g1]
         simp only [Finset.sum_ite_eq',hi,↓reduceIte]
         exact Qb dr (Q8 (by linarith) _)
       calc ∑ i∈Sm,∑ a∈Um,∑ j∈Sm,
             ((((a i).val+1:ℕ):ℝ)-mu)*((((a j).val+1:ℕ):ℝ)-mu)*W a
          ≤∑ _i∈Sm,(B:ℝ)*S0^(k-2):=Qd q1
         _=((k-1:ℕ):ℝ)*((B:ℝ)*S0^(k-2)):=by
             rw [sum_const,i1,nsmul_eq_mul]
         _≤(k:ℝ)*((B:ℝ)*S0^(k-1)):=by
             have gl:((k-1:ℕ):ℝ)≤(k:ℝ):=by exact_mod_cast X1 k 1
             have bq:S0^(k-2)≤ S0^(k-1):=
               pow_le_pow_right₀ eo (by omega)
             have ff:(0:ℝ)≤(B:ℝ):=Qf B
             have ki:0≤ S0^(k-2):=Q8 (by linarith) (k-2)
             exact mul_le_mul gl (Qa bq ff)
               (Qe ff ki) (Qf k)
         _=(k:ℝ)*(B:ℝ)*S0^(k-1):=by ring
     have eh:∑   a∈Um.filter (λ a↦ ¬ Y a≤ L-B),W a≤(1/2:ℝ)*S0^(k-1):=by
       have o1:(0:ℝ) < (k:ℝ):=Qj.mpr w8
       have ik:(0:ℝ) < (B:ℝ):=Qj.mpr jy
       have p9:0 < (k:ℝ)*mu:=mul_pos o1 (by linarith)
       have bu:((k:ℝ)*mu)^2*∑      a∈Um.filter (λ a↦ ¬ Y a≤ L-B),W a ≤
           ∑ a∈Um,((Y a:ℝ)-((k-1:ℕ):ℝ)*mu)^2*W a:=by
         rw [QC]
         calc ∑ a∈Um.filter (λ a↦ ¬ Y a≤ L-B),((k:ℝ)*mu)^2*W a
            ≤∑ a∈Um.filter (λ a↦ ¬ Y a≤ L-B),
                 ((Y a:ℝ)-((k-1:ℕ):ℝ)*mu)^2*W a:=by
               refine Qd (λ a ha↦ ?_)
               rw [filter_mem] at ha
               have ts:((L-B:ℕ):ℝ) < (Y a:ℝ):=by exact_mod_cast not_le.mp ha.2
               have d3:(k:ℝ)*mu≤(Y a:ℝ)-((k-1:ℕ):ℝ)*mu:=by
                 have gk:((k-1:ℕ):ℝ)≤(k:ℝ):=by exact_mod_cast X1 k 1
                 have e8:((k-1:ℕ):ℝ)*mu≤(k:ℝ)*mu:=
                   Qb gk (by linarith)
                 linarith
               have k7:((k:ℝ)*mu)^2≤((Y a:ℝ)-((k-1:ℕ):ℝ)*mu)^2:=by
                 rw [sq,sq]
                 exact mul_self_le_mul_self (le_of_lt p9) d3
               exact Qb k7 (n8 a)
           _≤∑ a∈Um,((Y a:ℝ)-((k-1:ℕ):ℝ)*mu)^2*W a:=
               sum_le_of_subset (QU _ _)
                 (λ a _ _↦ Qe (Qk _) (n8 a))
       have gs:((k:ℝ)*mu)^2*∑ a∈Um.filter (λ a↦ ¬ Y a≤ L-B),W a ≤
           (k:ℝ)*(B:ℝ)*S0^(k-1):=bu.trans y7
       have ay:(k:ℝ)=4*(B:ℝ):=by rw [ji]; push_cast; ring
       have b6:(0:ℝ) < ((k:ℝ)*mu)^2:=X7 p9
       have kz:(k:ℝ)*(B:ℝ)≤(1/2:ℝ)*((k:ℝ)*mu)^2:=by
         have ks:1≤ mu^2:=by
           rw [sq]; exact Qv s2 s2
         have us:(k:ℝ)*(B:ℝ)=(1/4:ℝ)*(k:ℝ)^2:=by rw [ay]; ring
         have h1:(1/4:ℝ)*(k:ℝ)^2≤(1/2:ℝ)*(k:ℝ)^2:=by
           have:=Qk (k:ℝ); linarith
         have h2:(1/2:ℝ)*(k:ℝ)^2≤(1/2:ℝ)*((k:ℝ)*mu)^2:=by
           rw [mul_pow]
           have h3:(k:ℝ)^2*1≤(k:ℝ)^2*mu^2:=
             Qa ks (Qk _)
           linarith
         linarith
       have ed:((k:ℝ)*mu)^2*∑     a∈Um.filter (λ a↦ ¬ Y a≤ L-B),W a ≤
           ((k:ℝ)*mu)^2*((1/2:ℝ)*S0^(k-1)):=by
         calc ((k:ℝ)*mu)^2*∑ a∈Um.filter (λ a↦ ¬ Y a≤ L-B),W a
            ≤(k:ℝ)*(B:ℝ)*S0^(k-1):=gs
           _≤(1/2:ℝ)*((k:ℝ)*mu)^2*S0^(k-1):=
               Qb kz (Q8 (by linarith) _)
           _=((k:ℝ)*mu)^2*((1/2:ℝ)*S0^(k-1)):=by ring
       exact le_of_mul_le_mul_left ed b6
     have f5:∑ a∈Um.filter (λ a↦ Y a≤ L-B),W a +
         ∑ a∈Um.filter (λ a↦ ¬ Y a≤ L-B),W a=S0^(k-1):=by
       rw [Finset.sum_filter_add_sum_filter_not,ej]
     have z4:(1/2:ℝ)*S0^(k-1) ≤
         ∑ a∈Um.filter (λ a↦ Y a≤ L-B),W a:=by linarith
     calc (1/2:ℝ)*S1^2*S0^(k-1)
        =S1^2*((1/2:ℝ)*S0^(k-1)):=by ring
       _≤ S1^2*∑ a∈Um.filter (λ a↦ Y a≤ L-B),W a:=
           Qa z4 (Qk S1)
       _≤∑ a∈Um,(∑ b:Fin L,c (update a m b))^2:=aa
   have bm:(k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))      ≤
       ∑ m:Fin k,
         ∑ a∈(Finset.univ:Finset (Fin k → Fin L)).filter (λ a↦ a m=⟨0,b3⟩),
           (∑ b:Fin L,c (update a m b))^2:=by
     calc (k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))
        =∑ _m:Fin k,((1/2:ℝ)*S1^2*S0^(k-1)):=by
             rw [sum_const,card_univ,card_fin,nsmul_eq_mul]
       _≤_:=Qd (λ m _↦ fb m)
   have cc:S0^k=S0*S0^(k-1):=by
     conv_lhs=>rw [show k=(k-1)+1 by omega,pow_succ,mul_comm]
   have tv:M_target*(∑   a:Fin k → Fin L,(c a)^2)≤(max M_target 0)*S0^k:=by
     have mx:0≤∑ a:Fin k → Fin L,(c a)^2:=
       sum_nonneg (λ a _↦ Qk _)
     calc M_target*(∑ a:Fin k → Fin L,(c a)^2)
        ≤(max M_target 0)*(∑ a:Fin k → Fin L,(c a)^2):=
           Qb (le_max_left _ _) mx
       _≤(max M_target 0)*S0^k:=
           Qa ii (le_max_right _ _)
   have tn:(max   M_target 0)*S0^k <
       (1/(L:ℝ))*((k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))):=by
     have ib:(0:ℝ) < (L:ℝ):=Qj.mpr b3
     rw [Wn,lt_div_iff₀' ib]
     have el:0 < S0^(k-1):=pow_pos (by linarith) (k-1)
     have o1:(0:ℝ) < (k:ℝ):=Qj.mpr w8
     have u4:0 < (k:ℝ)*mu*S0*S0^(k-1):=
       mul_pos (mul_pos (mul_pos o1 (by linarith)) (by linarith)) el
     have ma:(L:ℝ)*((max   M_target 0)*S0^k) <
         (k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)):=by
       calc (L:ℝ)*((max M_target 0)*S0^k)
          ≤(4*(k:ℝ)*mu)*((max M_target 0)*S0^k):=
             Qb                         ic
               (Qe (le_max_right _ _) (Q8 (by linarith) k))
         _=((k:ℝ)*mu*S0*S0^(k-1))*(4*max M_target 0):=by
             rw [cc]; ring
         _ < ((k:ℝ)*mu*S0*S0^(k-1))*((1/2:ℝ)*S1):=
             mul_lt_mul_of_pos_left (by linarith) u4
         _=(k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)):=by
             rw [g0]; ring
     exact ma
   have tu:(1/(L:ℝ))*((k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)))   ≤
       (1/(L:ℝ))*∑ m:Fin k,
         ∑ a∈(Finset.univ:Finset (Fin k → Fin L)).filter (λ a↦ a m=⟨0,b3⟩),
           (∑ b:Fin L,c (update a m b))^2:=
     Qa bm (one_div_nonneg.mpr (Qf L))
   linarith

private lemma exists_maynard_weights (M_target:ℝ) :
   ∃ (k L:ℕ) (_:1≤ k) (hL:1≤ L) (c:(Fin k → Fin L) → ℝ),
     (∀ a,0≤ c a) ∧
     (∀ a,L < ∑ i:Fin k,((a i).val+1) → c a=0) ∧
     0 < ∑ a:Fin k → Fin L,(c a)^2 ∧
     M_target*(∑ a:Fin k → Fin L,(c a)^2) <
       (1/(L:ℝ))*∑ m:Fin k,
         ∑ a∈(Finset.univ:Finset (Fin k → Fin L)).filter (λ a↦ a m=⟨0,hL⟩),
           (∑ b:Fin L,c (update a m b))^2:=by
 let n:ℕ:=max 2 (ceil (16*max M_target 0+32))
 let B:ℕ:=2^n
 have db:2≤ n:=le_max_left _ _
 have fh:4≤ B:=by
   calc 4=2^2:=by norm_num
     _≤2^n:=XQ (by norm_num) db
 have y2:8*max     M_target 0+16 < ∑ j∈Finset.range B,(1:ℝ)/((j+1:ℕ):ℝ):=by
   have h1:=harmonic_pow_two_ge n
   have h2:16*max M_target 0+32≤(n:ℝ):=by
     calc 16*max M_target 0+32
        ≤(ceil (16*max M_target 0+32):ℝ):=Xu _
       _≤(n:ℝ):=by exact_mod_cast le_max_right 2 _
   linarith
 let k:ℕ:=4*B
 let L:ℕ:=ceil (2*(k:ℝ) *
   ((∑ j∈Finset.range B,(1:ℝ)/((j+1:ℕ):ℝ)) /
    (∑ j∈Finset.range B,(1:ℝ)/((j+1:ℕ):ℝ)^2)))+B
 obtain ⟨w8,b3,c,hc⟩:=maynard_weights_from_params M_target B k L fh rfl y2 rfl
 exact ⟨k,L,w8,b3,c,hc⟩

/-! ### Module 2:Harmonic convolution for the reciprocal totient weights -/

open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ArithmeticFunction

private noncomputable def reciprocal:ArithmeticFunction ℝ:=
 ⟨λ n↦ (n:ℝ)⁻¹,by simp⟩

private lemma reciprocal_mul (a b:ℕ) :
   reciprocal (a*b)=reciprocal a*reciprocal b:=by
 change ((↑(a*b):ℝ))⁻¹=(a:ℝ)⁻¹*(b:ℝ)⁻¹
 rw [cast_mul,mul_inv]

private lemma reciprocal_mult:reciprocal.IsMultiplicative:=
 ⟨by simp [reciprocal],λ {_ _} _↦ reciprocal_mul _ _⟩

private lemma reciprocal_pmul_convolution (f g:ArithmeticFunction ℝ) :
   (f*g).pmul reciprocal=f.pmul reciprocal*g.pmul reciprocal:=by
 ext n
 simp only [ZB,mul_apply,Z1]
 refine sum_eq rfl (λ x hx↦ ?_)
 rw [<- (Nat.mem_divisorsAntidiagonal.mp hx).1,reciprocal_mul]
 ring

private noncomputable def sqfreeTotient (W:ℕ):ArithmeticFunction ℝ:=by
 classical
 exact ⟨λ n↦ if Squarefree n ∧ n.Coprime W then ((n.totient:ℝ))⁻¹ else 0,by simp⟩

private lemma sqfreeTotient_mult (W:ℕ):(sqfreeTotient W).IsMultiplicative:=by
 classical
 refine ⟨by simp [sqfreeTotient],?_⟩
 intro a b b5
 change (if Squarefree (a*b) ∧ (a*b).Coprime W
     then (↑(a*b).totient:ℝ)⁻¹ else 0) =
   (if Squarefree a ∧ a.Coprime W then (↑a.totient:ℝ)⁻¹ else 0) *
   (if Squarefree b ∧ b.Coprime W then (↑b.totient:ℝ)⁻¹ else 0)
 have hc:(Squarefree (a*b) ∧ (a*b).Coprime W) ↔
     (Squarefree a ∧ a.Coprime W) ∧ (Squarefree b ∧ b.Coprime W):=by
   rw [Nat.squarefree_mul b5,Nat.coprime_mul_iff_left]
   tauto
 rw [Nat.totient_mul b5,cast_mul,mul_inv]
 by_cases ha:Squarefree a ∧ a.Coprime W
 · by_cases hb:Squarefree b ∧ b.Coprime W
   · rw [Q2 (hc.mpr ⟨ha,hb⟩),Q2 ha,Q2 hb]
   · rw [Qm (λ h↦ hb (hc.mp h).2),Q2 ha,Qm hb,mul_zero]
 · rw [Qm (λ h↦ ha (hc.mp h).1),Qm ha,zero_mul]

private noncomputable def totientCorr (W:ℕ):ArithmeticFunction ℝ:=
 ((μ:ArithmeticFunction ℝ).pmul reciprocal)*sqfreeTotient W

private lemma totientCorr_mult (W:ℕ):(totientCorr W).IsMultiplicative:=
 (isMultiplicative_moebius.intCast.pmul reciprocal_mult).mul (sqfreeTotient_mult W)

private lemma totientCorr_convolution (W:ℕ) :
   totientCorr W*reciprocal=sqfreeTotient W:=by
 have fm:(ζ:ArithmeticFunction ℝ).pmul reciprocal=reciprocal:=zeta_pmul _
 have k0:(1:ArithmeticFunction ℝ).pmul reciprocal=1:=by
   ext n
   rw [ZB]
   by_cases hn:n=1 <;> simp [hn,one_apply,reciprocal]
 have mb:(μ:ArithmeticFunction   ℝ).pmul reciprocal*reciprocal=1:=by
   calc
     _=(μ:ArithmeticFunction ℝ).pmul reciprocal*(ζ:ArithmeticFunction ℝ).pmul reciprocal:=by
       rw [fm]
     _=1:=by rw [<- reciprocal_pmul_convolution,coe_moebius_mul_coe_zeta,k0]
 rw [totientCorr,mul_right_comm,mb,one_mul]

private lemma convolution_prime_pow_succ (f g:ArithmeticFunction ℝ) {p:ℕ}
   (hp:p.Prime) (k:ℕ)
   (ds:f 1=1) (hf:∀ j:ℕ,2≤ j → f (p^j)=0) :
   (f*g) (p^(k+1))=g (p^(k+1))+f p*g (p^k):=by
 rw [mul_apply,Nat.sum_divisorsAntidiagonal (λ a b↦ f a*g b),Nat.sum_divisors_prime_pow hp,
   Finset.sum_range_succ',Finset.sum_range_succ']
 simp only [pow_zero,ds,one_mul,Nat.div_one,zero_add]
 have a9:∑ j∈Finset.range k,f (p^(j+1+1))*g (p^(k+1)/p^(j+1+1))=0:=by
   exact sum_eq_zero (λ j _↦ by rw [hf _ (by omega),zero_mul])
 rw [a9,zero_add,pow_one,pow_succ,Nat.mul_div_cancel _ hp.pos]
 ac_rfl

private lemma totientCorr_prime_pow_succ (W:ℕ) {p:ℕ} (hp:p.Prime) (k:ℕ) :
   totientCorr W (p^(k+1)) =
     sqfreeTotient W (p^(k+1))-reciprocal p*sqfreeTotient W (p^k):=by
 unfold totientCorr
 rw [convolution_prime_pow_succ _ _ hp k]
 · rw [ZB,intCoe_apply,moebius_apply_prime hp,Int.cast_neg,Int.cast_one]
   ring
 · rw [ZB]
   simp [reciprocal]
 · intro j hj
   rw [ZB,intCoe_apply,moebius_apply_prime_pow hp (by omega),Qm (by omega),
     Int.cast_zero,zero_mul]

private lemma sqfreeTotient_one (W:ℕ):sqfreeTotient W 1=1:=
 (sqfreeTotient_mult W).1

private lemma sqfreeTotient_prime (W:ℕ) {p:ℕ} (hp:p.Prime) :
   sqfreeTotient W p=if p∣W then 0 else ((p:ℝ)-1)⁻¹:=by
 classical
 unfold sqfreeTotient
 change (if Squarefree p ∧ p.Coprime W then (↑p.totient:ℝ)⁻¹ else 0)=_
 rw [Nat.totient_prime hp,cast_sub hp.one_le,Nat.cast_one]
 by_cases h:p∣W
 · simp only [Q2 h,Qm (λ hc:Squarefree p ∧ p.Coprime W↦
     (hp.coprime_iff_not_dvd.mp hc.2) h)]
 · rw [Qm h,Q2 ⟨hp.squarefree,hp.coprime_iff_not_dvd.mpr h⟩]

private lemma sqfreeTotient_prime_pow (W:ℕ) {p k:ℕ} (hp:p.Prime) (hk:2≤ k) :
   sqfreeTotient W (p^k)=0:=by
 have oi:¬ Squarefree (p^k):=by
   rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
   exact λ h↦ by omega
 simp [sqfreeTotient,oi]

private lemma totientCorr_prime (W:ℕ) {p:ℕ} (hp:p.Prime) :
   totientCorr W p =
     if p∣W then-(p:ℝ)⁻¹ else ((p:ℝ)*((p:ℝ)-1))⁻¹:=by
 have h:=totientCorr_prime_pow_succ W hp 0
 simp only [pow_zero,zero_add,pow_one] at h
 rw [h,sqfreeTotient_one,mul_one,sqfreeTotient_prime W hp]
 change (if p∣W then 0 else ((p:ℝ)-1)⁻¹)-(p:ℝ)⁻¹=_
 by_cases hd:p∣W
 · simp [hd]
 · rw [Qm hd,Qm hd]
   have a6:(2:ℝ)≤ p:=by exact_mod_cast hp.two_le
   have ha:(p:ℝ)≠0:=by linarith
   have hb:(p:ℝ)-1≠0:=by linarith
   field_simp
   ring

private lemma totientCorr_prime_sq (W:ℕ) {p:ℕ} (hp:p.Prime) :
   totientCorr W (p^2) =
     if p∣W then 0 else-((p:ℝ)*((p:ℝ)-1))⁻¹:=by
 rw [show (2:ℕ)=1+1 by rfl,totientCorr_prime_pow_succ W hp,
   sqfreeTotient_prime_pow W hp (by decide),pow_one,sqfreeTotient_prime W hp]
 change 0-(p:ℝ)⁻¹*(if p∣W then 0 else ((p:ℝ)-1)⁻¹)=_
 by_cases hd:p∣W <;> simp [hd,mul_comm]

private lemma totientCorr_prime_pow_ge_three (W:ℕ) {p k:ℕ}
   (hp:p.Prime) (hk:3≤ k):totientCorr W (p^k)=0:=by
 obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:k≠0)
 rw [totientCorr_prime_pow_succ W hp,sqfreeTotient_prime_pow W hp (by omega),
   sqfreeTotient_prime_pow W hp (by omega),mul_zero,sub_zero]

private lemma tsum_prime_pow_of_vanish {f:ℕ → ℝ} {p:ℕ}
   (hf:∀ k,3≤ k → f (p^k)=0) :
   Summable (λ k:ℕ↦ f (p^k)) ∧
   (∑' k:ℕ,f (p^k))=f 1+f p+f (p^2):=by
 have a9:∀ k ∉ Finset.range 3,f (p^k)=0:=
   λ k hk↦ hf k (by simpa using hk)
 refine ⟨Xz a9,?_⟩
 rw [XN a9]
 simp [Zs]

private lemma totientCorr_local_mass (W:ℕ) {p:ℕ} (hp:p.Prime) :
   (∑' k:ℕ,totientCorr W (p^k)) =
     if p∣W then 1-(p:ℝ)⁻¹ else 1:=by
 rw [(tsum_prime_pow_of_vanish (λ _ hk↦ totientCorr_prime_pow_ge_three W hp hk)).2,
   (totientCorr_mult W).1,totientCorr_prime W hp,totientCorr_prime_sq W hp]
 by_cases hd:p∣W <;> simp [hd,sub_eq_add_neg]

private lemma summable_of_local_mass_bound {f:ℕ → ℝ} (qh:f 0=0) (ds:f 1=1)
   (hf:∀ n,0≤ f n) (e8:∀ {m n},m.Coprime n → f (m*n)=f m*f n)
   {b:ℕ → ℝ} (hb:∀ n,0≤ b n) (qu:Summable b)
   (hs:∀ p:ℕ,p.Prime → Summable (λ k:ℕ↦ f (p^k)))
   (c2:∀ p:ℕ,p.Prime → (∑' k:ℕ,f (p^k))≤1+b p) :
   Summable f:=by
 classical
 refine summable_of_sum_range_le hf (c:=exp (∑' p,b p)) λ N↦ ?_
 obtain ⟨og,a8⟩:=EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
   ds  (λ {m n} h↦ e8   h) (λ {p} hp↦ by
     simpa only [norm_eq_abs,Qi (hf _)] using hs p hp) N
 have b0:Summable (λ n:N.smoothNumbers↦ f n):=og.of_norm
 let S:=(Finset.range N).erase 0
 let e:{n // n∈S} ↪ N.smoothNumbers:=
   ⟨λ   n↦ ⟨n,Nat.mem_smoothNumbers_of_lt
     (Qw (Q5.mp n.2).1)
     (Ql.mp (ZI n.2))⟩,
     λ _ _ h↦ Subtype.ext (congrArg (λ z:N.smoothNumbers↦ (z:ℕ)) h)⟩
 have hS:∑ n∈S,f n=∑ n∈S.attach.map e,f n:=by
   rw [Finset.sum_map]
   exact (Finset.sum_attach S f).symm
 have he:∑ n∈Finset.range N,f n=∑ n∈S,f n:=by
   change _=∑ n∈(Finset.range N).erase 0,f n
   by_cases hN:0∈Finset.range N
   · rw [<- ZX _ f hN,qh,add_zero]
   · rw [erase_eq_of_notMem hN]
 rw [he,hS]
 calc
   ∑ n∈S.attach.map e,f n≤∑' n:N.smoothNumbers,f n:=
     b0.sum_le_tsum _ (λ n _↦ hf n)
   _=∏ p∈N.primesBelow,∑' k:ℕ,f (p^k):=a8.tsum_eq
   _≤∏ p∈N.primesBelow,exp (b p):=by
     refine prod_le_prod (λ p _↦ tsum_nonneg (λ _↦ hf _)) (λ p hp↦ ?_)
     exact (c2 p (Nat.prime_of_mem_primesBelow hp)).trans (by simpa [add_comm] using Wc (b p))
   _=exp (∑ p∈N.primesBelow,b p):=by rw [Real.exp_sum]
   _≤ exp (∑' p,b p):=ZQ.mpr (qu.sum_le_tsum _ λ p _↦ hb p)

private noncomputable def weightedCorr (W n:ℕ):ℝ:=
 |totientCorr W n| * (n:ℝ)^(1/4:ℝ)

private lemma weightedCorr_nonneg (W n:ℕ):0≤ weightedCorr W n:=
 Qe (Qg _) (Qp (Qf n) _)

private lemma weightedCorr_one (W:ℕ):weightedCorr W 1=1:=by
 simp [weightedCorr,(totientCorr_mult W).1]

private lemma weightedCorr_mul (W:ℕ) {a b:ℕ} (h:a.Coprime b) :
   weightedCorr W (a*b)=weightedCorr W a*weightedCorr W b:=by
 rw [weightedCorr,weightedCorr,weightedCorr,
   (totientCorr_mult W).2 h,abs_mul,cast_mul,
   Real.mul_rpow (Qf a) (Qf b)]
 ring

private lemma weightedCorr_pow_ge_three (W:ℕ) {p k:ℕ} (hp:p.Prime) (hk:3≤ k) :
   weightedCorr W (p^k)=0:=by
 simp [weightedCorr,totientCorr_prime_pow_ge_three W hp hk]

private lemma weightedCorr_local_mass_le {W:ℕ} (hW:0 < W) {p:ℕ} (hp:p.Prime) :
   (∑' k:ℕ,weightedCorr W (p^k)) ≤
     1+max 4 (W:ℝ)*(p:ℝ)^(-3/2:ℝ):=by
 rw [(tsum_prime_pow_of_vanish (λ _ hk↦ weightedCorr_pow_ge_three W hp hk)).2,
   weightedCorr_one]
 have um:(2:ℝ)≤ p:=by exact_mod_cast hp.two_le
 have f2:(0:ℝ) < p:=by linarith
 have pf:(1:ℝ)≤ p:=by linarith
 have ha:(0:ℝ) < p-1:=by linarith
 have a7:(p:ℝ)^(1/4:ℝ)≤(p:ℝ)^(1/2:ℝ):=
   rpow_mono_exp pf (by norm_num)
 have k7:(((p^2:ℕ):ℝ))^(1/4:ℝ)=(p:ℝ)^(1/2:ℝ):=by
   rw [ZN,<- rpow_natCast,<- Real.rpow_mul f2.le]
   norm_num
 have j6:0≤(p:ℝ)^(-3/2:ℝ):=Qp f2.le _
 by_cases hd:p∣W
 · simp only [weightedCorr,totientCorr_prime W hp,totientCorr_prime_sq W hp,
     Q2 hd,abs_neg,Qu (Xv.mpr f2),abs_zero,zero_mul,add_zero]
   have w4:(p:ℝ)≤ W:=by exact_mod_cast QS hW hd
   have he:(p:ℝ)⁻¹*(p:ℝ)^(1/2:ℝ)=(p:ℝ)*(p:ℝ)^(-3/2:ℝ):=by
     conv_lhs=>rw [<- Wz,<- rpow_add f2]
     rw [show (-1:ℝ)+1/2=1 + -3/2 by norm_num,rpow_add f2,rpow_one]
   have h:=(Qa a7 (QZ.mpr f2.le)).trans
     (he.trans_le (Qb (w4.trans (le_max_right (4:ℝ) _)) j6))
   linarith
 · rw [show weightedCorr W p =
       ((p:ℝ)*((p:ℝ)-1))⁻¹*(p:ℝ)^(1/4:ℝ) by
     rw [weightedCorr,totientCorr_prime W hp,Qm hd,
       Qu (Xv.mpr (mul_pos f2 ha))]]
   rw [show weightedCorr W (p^2) =
       ((p:ℝ)*((p:ℝ)-1))⁻¹*(p:ℝ)^(1/2:ℝ) by
     rw [weightedCorr,totientCorr_prime_sq W hp,Qm hd,abs_neg,
       Qu (Xv.mpr (mul_pos f2 ha)),k7]]
   have b6:((p:ℝ)*((p:ℝ)-1))⁻¹≤2*((p:ℝ)^2)⁻¹:=by
     rw [inv_eq_one_div,inv_eq_one_div,mul_one_div,div_le_div_iff₀ (mul_pos f2 ha) (X7 f2)]
     nlinarith [Qe f2.le (show 0≤(p:ℝ)-2 by linarith)]
   have he:((p:ℝ)^2)⁻¹*(p:ℝ)^(1/2:ℝ)=(p:ℝ)^(-3/2:ℝ):=by
     rw [<- rpow_natCast,<- Real.rpow_neg f2.le,<- rpow_add f2]
     norm_num
   have key:=Qb b6 (Qp f2.le (1/2:ℝ))
   rw [mul_assoc,he] at key
   have b4:=Qa a7 (QZ.mpr (Qe f2.le ha.le))
   have tp:=Qb (le_max_left (4:ℝ) (W:ℝ)) j6
   linarith

private lemma weightedCorr_summable {W:ℕ} (hW:0 < W) :
   Summable (weightedCorr W):=by
 apply summable_of_local_mass_bound (by simp [weightedCorr]) (weightedCorr_one W)
   (weightedCorr_nonneg W) (λ h↦ weightedCorr_mul W h)
   (b:=fun p:ℕ=>max 4 (W:ℝ)*(p:ℝ)^(-3/2:ℝ))
 · exact λ n↦ Qe (le_trans (by norm_num) (le_max_left _ _))
     (Qp (Qf n) _)
 · exact (XF.mpr (by norm_num)).mul_left _
 · exact λ _ hp↦ (tsum_prime_pow_of_vanish
     (λ _ hk↦ weightedCorr_pow_ge_three W hp hk)).1
 · exact λ _ hp↦ weightedCorr_local_mass_le hW hp

private lemma totientCorr_norm_moment {W:ℕ} (hW:0 < W) :
   Summable (λ n:ℕ↦ |totientCorr W n| * (1+rlog n)):=by
 refine ((weightedCorr_summable hW).mul_left 5).of_nonneg_of_le
   (λ n↦ Qe (Qg _) (by linarith [log_natCast_nonneg n])) ?_
 intro n
 by_cases hn:n=0
 · subst n
   simp [weightedCorr]
 have n4:(1:ℝ)≤ n:=by exact_mod_cast Zl.mpr hn
 have hr:=rpow_mono_exp n4 (show (0:ℝ)≤1/4 by norm_num)
 rw [Real.rpow_zero] at hr
 have hl:=Real.log_natCast_le_rpow_div n (show (0:ℝ) < 1/4 by norm_num)
 unfold weightedCorr
 rw [mul_left_comm]
 exact Qa (by linarith) (Qg _)

private lemma totientCorr_norm_summable {W:ℕ} (hW:0 < W) :
   Summable (λ n:ℕ↦ ‖totientCorr W n‖):=by
 refine (totientCorr_norm_moment hW).of_nonneg_of_le (λ n↦ norm_nonneg _) (λ n↦ ?_)
 rw [norm_eq_abs]
 conv_lhs=>rw [<- mul_one |totientCorr W n|]
 exact Qa (by linarith [log_natCast_nonneg n]) (Qg _)

private lemma totient_prime_factor_product {W:ℕ} (hW:0 < W) :
   ∏ p∈W.primeFactors,(1-(p:ℝ)⁻¹)=(W.totient:ℝ)/W:=by
 have b2:(0:ℝ) < ∏ p∈W.primeFactors,(p:ℝ):=
   Z2 (λ p hp↦ Qj.mpr (Nat.pos_of_mem_primeFactors hp))
 have j1:(W.totient:ℝ)*(∏ p∈W.primeFactors,(p:ℝ)) =
     W*∏ p∈W.primeFactors,((p-1:ℕ):ℝ):=by
   rw [<- cast_prod,<- cast_prod,<- cast_mul,<- cast_mul,
     Nat.totient_mul_prod_primeFactors]
 calc
   ∏ p∈W.primeFactors,(1-(p:ℝ)⁻¹) =
       ∏ p∈W.primeFactors,((p-1:ℕ):ℝ)/(p:ℝ):=by
     refine prod_congr rfl (λ p hp↦ ?_)
     rw [cast_sub (Nat.prime_of_mem_primeFactors hp).one_le,Nat.cast_one]
     have f2:(p:ℝ)≠0:=QE.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
     field_simp
   _=(W.totient:ℝ)/W:=by
     rw [Finset.prod_div_distrib]
     exact (div_eq_div_iff b2.ne' (QE.mpr hW.ne')).mpr (by linarith only [j1])

open Filter
open scoped Topology

private lemma totientCorr_mass {W:ℕ} (hW:0 < W) :
   (∑' n:ℕ,totientCorr W n)=(W.totient:ℝ)/W:=by
 have ht:=(totientCorr_mult W).eulerProduct (totientCorr_norm_summable hW)
 have he:(λ N:ℕ↦ ∏ p∈N.primesBelow,∑' k:ℕ,totientCorr W (p^k))
     =ᶠ[atTop] (λ _↦ (W.totient:ℝ)/W):=by
   filter_upwards [eventually_gt_atTop W] with N hN
   rw [<- totient_prime_factor_product hW]
   have b0:W.primeFactors ⊆ N.primesBelow:=by
     intro p hp
     obtain ⟨n2,hd,_⟩:=Nat.mem_primeFactors.mp hp
     exact Nat.mem_primesBelow.mpr ⟨(QS hW hd).trans_lt hN,n2⟩
   calc
     ∏ p∈N.primesBelow,∑' k:ℕ,totientCorr W (p^k) =
         ∏ p∈W.primeFactors,∑' k:ℕ,totientCorr W (p^k):=by
       symm
       refine Finset.prod_subset b0 (λ p hp w4↦ ?_)
       have n2:=Nat.prime_of_mem_primesBelow hp
       rw [totientCorr_local_mass W n2,
         Qm (λ hd↦ w4 (Nat.mem_primeFactors.mpr ⟨n2,hd,hW.ne'⟩))]
     _=_:=prod_congr rfl (λ p hp↦ by
       obtain ⟨n2,hd,_⟩:=Nat.mem_primeFactors.mp hp
       rw [totientCorr_local_mass W n2,Q2 hd])
 exact tendsto_nhds_unique ht (Zg.congr' he.symm)

private lemma harmonic_reciprocal (N:ℕ) :
   ∑ n∈finIoc 0 N,reciprocal n=(harmonic N:ℝ):=by
 rw [harmonic_eq_sum_Icc]
 simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
 rfl

private lemma harmonic_div_log_error {x:ℝ} (hx:1≤ x) {n:ℕ} (hn:0 < n) :
   |(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)-rlog x| ≤ 1+rlog n:=by
 have d2:(0:ℝ) < n:=Qj.mpr hn
 by_cases h:1≤ x/(n:ℝ)
 · have d5:=log_le_harmonic_floor (x/(n:ℝ)) (by positivity)
   have f8:=harmonic_floor_le_one_add_log (x/(n:ℝ)) h
   rw [Real.log_div (show x≠0 by positivity) d2.ne'] at d5 f8
   rw [Zk]
   constructor <;> linarith [log_natCast_nonneg n]
 · have c8:x/(n:ℝ) < 1:=lt_of_not_ge h
   have e2:⌊x/(n:ℝ)⌋₊=0:=Xh.mpr c8
   have c2:x≤(n:ℝ):=by
     have:=(div_lt_iff₀ d2).mp c8
     linarith
   simp only [e2,harmonic_zero,Rat.cast_zero,zero_sub,abs_neg]
   rw [Qi (QM hx)]
   linarith [Q1 (by positivity:0 < x) c2]

private lemma sum_inv_totient_asymp {W:ℕ} (hW:0 < W) :
   ∃ C:ℝ,∀ x:ℝ,1≤ x →
     |(∑ d∈finIoc 0 ⌊x⌋₊,sqfreeTotient W d) -
       (W.totient:ℝ)/W*rlog x| ≤ C:=by
 let g:=totientCorr W
 have hg:=totientCorr_norm_moment hW
 refine ⟨∑' n:ℕ,|g n| * (1+rlog n),λ x hx↦ ?_⟩
 let F:ℕ → ℝ:=fun n=>g n*(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)
 have hz:∀ n ∉ finIoc 0 ⌊x⌋₊,F n=0:=by
   intro n hn
   by_cases w5:n=0
   · simp [F,g,w5]
   · have ba:⌊x⌋₊ < n:=by
       have:=Qw w5
       simp only [mem_Ioc] at hn
       omega
     have n5:=(XH (by positivity:0≤ x)).mp ba
     have c8:x/(n:ℝ) < 1:=by
       rw [div_lt_iff₀ (Qj.mpr (Qw w5)),one_mul]
       exact n5
     simp [F,Xh.mpr c8]
 have he:(∑ d∈finIoc 0 ⌊x⌋₊,sqfreeTotient W d)=∑' n,F n:=by
   rw [XN hz,<- totientCorr_convolution W,sum_Ioc_mul_eq_sum_sum]
   refine sum_eq rfl (λ n _↦ ?_)
   change _=g n*(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)
   rw [harmonic_reciprocal,Nat.floor_div_natCast]
 have a8:=(totientCorr_norm_summable hW).of_norm.mul_right (rlog x)
 rw [he,<- totientCorr_mass hW,<- tsum_mul_right]
 rw [<- (Xz hz).tsum_sub a8]
 have d0:∀ n:ℕ,
     ‖F n-g n*rlog x‖ ≤ |g n| * (1+rlog n):=by
   intro n
   rw [norm_eq_abs]
   change |g n*(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)-g n*rlog x| ≤ _
   rw [<- mul_sub,abs_mul]
   by_cases hn:n=0
   · simp [g,hn]
   exact Qa (harmonic_div_log_error hx (Qw hn)) (Qg _)
 have hn:=hg.of_nonneg_of_le (λ n↦ norm_nonneg _) d0
 rw [<- norm_eq_abs]
 exact (XD hn).trans (hn.tsum_le_tsum d0 hg)

/- ### Module 3:Uniform bounds for the local sieve factors -/

private lemma cast_div_lower_bound {N d:ℕ} (hd:0 < d) (qo:d≤ N) :
   (N:ℝ)/(d:ℝ)≤2*((N/d:ℕ):ℝ):=by
 have n6:(0:ℝ) < d:=Qj.mpr hd
 rw [div_le_iff₀ n6]
 have hq:1≤ N/d:=(Zp hd).mpr (by simpa using qo)
 have e7:d≤ N/d*d:=by simpa using XR d hq
 have e9:=Wq N hd
 have s6:=X3 N d
 have c2:N≤2*(N/d*d):=by
   rw [mul_comm d (N/d)] at s6
   omega
 exact_mod_cast (show N≤2*(N/d)*d by rwa [mul_assoc])

private lemma sum_prime_log_over_prime_le (N:ℕ) (hN:0 < N) :
   ∑ p∈(finIoc 0 N).filter Nat.Prime,rlog p/(p:ℝ)≤2*rlog N:=by
 classical
 have he:∑ d∈finIoc 0 N,vonMangoldt d*((N/d:ℕ):ℝ) =
     ∑ n∈finIoc 0 N,rlog n:=by
   rw [<- sum_Ioc_mul_zeta_eq_sum,vonMangoldt_mul_zeta]
   rfl
 have sj:(0:ℝ) < N:=Qj.mpr hN
 apply le_of_mul_le_mul_left (a:=(N:ℝ)) _ sj
 rw [QC]
 calc
   ∑ p∈(finIoc 0 N).filter Nat.Prime,(N:ℝ)*(rlog p/(p:ℝ)) ≤
       ∑ d∈finIoc 0 N,2*(vonMangoldt d*((N/d:ℕ):ℝ)):=by
     refine (Qd (λ p hp↦ ?_)).trans
       (sum_le_of_subset (QU _ _) (λ d _ _↦
         Qe (by norm_num) (Qe vonMangoldt_nonneg (Qf _))))
     obtain ⟨j5,a1⟩:=Qc.mp hp
     rw [<- mul_div_assoc,mul_comm (N:ℝ),mul_div_assoc,<- vonMangoldt_apply_prime a1]
     have h:=Qa
       (cast_div_lower_bound a1.pos (Finset.mem_Ioc.mp j5).2) (vonMangoldt_nonneg (n:=p))
     simpa only [mul_left_comm (vonMangoldt p) 2] using h
   _=2*∑ n∈finIoc 0 N,rlog n:=by rw [<- QC,he]
   _≤(N:ℝ)*(2*rlog N):=by
     have h:=Qd (s:=finIoc 0 N) (g:=fun _=>rlog N)
       (λ   n hn↦ Q1         (Qj.mpr           (Finset.mem_Ioc.mp hn).1)
         (QD.mpr (Finset.mem_Ioc.mp hn).2))
     simp only [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul] at h
     linarith

private lemma powerset_weighted_sum {ι:Type*} [DecidableEq ι] (S:Finset ι)
   (w L:ι → ℝ) (hw:∀ i∈S,0≤ w i) :
   ∑ t∈S.powerset,(∏ i∈t,w i)*(∑ i∈t,L i) =
     (∏ i∈S,(1+w i))*∑ i∈S,w i*L i/(1+w i):=by
 induction S using Finset.induction_on with
 | empty=>simp
 | insert a S ha ih=>
   rw [Finset.sum_powerset_insert ha,prod_insert ha,Xx ha]
   have mc:∀   t∈S.powerset,
       (∏ i∈insert a t,w i)*(∑ i∈insert a t,L i) =
         w a*((∏ i∈t,w i)*(∑ i∈t,L i))+w a*L a*(∏ i∈t,w i):=by
     intro t ht
     have hat:a ∉ t:=fun h=>ha (QT.mp ht h)
     rw [prod_insert hat,Xx hat]
     ring
   rw [sum_eq rfl mc,sum_add_distrib,<- QC,<- QC,
     ih (λ i hi↦ hw i (Zc hi)),<- X4]
   have hn:1+w a≠0:=by linarith [hw a (Zt a S)]
   have ca:(1+w a)*(w a*L a/(1+w a))=w a*L a:=by
     field_simp
   conv_rhs=>
     rw [mul_comm (1+w a) (∏ i∈S,(1+w i)),mul_assoc,mul_add,ca]
   ring

private lemma sqfreeTotient_prod_primes {W:ℕ} {s:Finset ℕ}
   (a1:∀ p∈s,p.Prime) (hW:∀ p∈s,¬ p∣W) :
   sqfreeTotient W (∏ p∈s,p)=∏ p∈s,((p:ℝ)-1)⁻¹:=by
 rw [(sqfreeTotient_mult W).map_prod_of_prime s a1]
 exact prod_congr rfl (λ p hp↦ by
   rw [sqfreeTotient_prime W (a1 p hp),Qm (hW p hp)])

private lemma sum_small_products_le {W:ℕ} {T:Finset ℕ}
   (hp:∀ p∈T,p.Prime) (hc:∀ p∈T,¬ p∣W) {x:ℝ} :
   ∑ s∈T.powerset.filter (λ s:Finset ℕ↦ (∏ p∈s,(p:ℝ))≤ x),
       ∏ p∈s,((p:ℝ)-1)⁻¹ ≤
     ∑ d∈finIoc 0 ⌊x⌋₊,sqfreeTotient W d:=by
 classical
 let S:=T.powerset.filter (λ s:Finset ℕ↦ (∏ p∈s,(p:ℝ))≤ x)
 let g:Finset ℕ → ℕ:=fun s=>∏ p∈s,p
 have a1:∀ s∈S,∀ p∈s,p.Prime:=
   λ s hs p k9↦ hp p (QT.mp (Qc.mp hs).1 k9)
 have hg:InjOn g S:=by
   intro s hs t ht he
   simpa only [g,primeFactors_prod (a1 s hs),primeFactors_prod (a1 t ht)]
     using congrArg Nat.primeFactors he
 have b0:S.image g ⊆ finIoc 0 ⌊x⌋₊:=by
   intro a ha
   rcases Qo.mp ha with ⟨s,hs,rfl⟩
   refine Finset.mem_Ioc.mpr ⟨Z2 (λ p hp↦ (a1 s hs p hp).pos),X2 ?_⟩
   rw [show g s=∏ p∈s,p from rfl,cast_prod]
   exact (Qc.mp hs).2
 calc
   _=∑ s∈S,sqfreeTotient W (g s):=by
     refine sum_eq rfl (λ s hs↦ ?_)
     exact (sqfreeTotient_prod_primes (a1 s hs) (λ p hp↦
       hc p (QT.mp (Qc.mp hs).1 hp))).symm
   _=∑ a∈S.image g,sqfreeTotient W a:=(Zw hg).symm
   _≤_:=sum_le_of_subset b0 (λ n _ _↦ by
     change 0≤ if Squarefree n ∧ n.Coprime W then (n.totient:ℝ)⁻¹ else 0
     split <;> positivity)

private lemma sifted_euler_product_le {W:ℕ} (hW:0 < W) :
   ∃ C:ℝ,∀ R:ℝ,2≤ R →
     ∏ p∈((finIoc 0 ⌊R⌋₊).filter λ p↦ p.Prime ∧ ¬ p∣W),
         (1+((p:ℝ)-1)⁻¹) ≤
       8*((W.totient:ℝ)/W)*rlog R+C:=by
 classical
 obtain ⟨C,hC⟩:=sum_inv_totient_asymp hW
 refine ⟨2*C,λ R hR↦ ?_⟩
 let T:=(finIoc 0 ⌊R⌋₊).filter λ p↦ p.Prime ∧ ¬ p∣W
 let w:ℕ → ℝ:=fun p=>((p:ℝ)-1)⁻¹
 let A:=∏ p∈T,(1+w p)
 let weight:Finset ℕ → ℝ:=fun s=>∏ p∈s,w p
 let value:Finset ℕ → ℝ:=fun s=>∏ p∈s,(p:ℝ)
 have hp:∀ p∈T,p.Prime:=fun p hp=>(Qc.mp hp).2.1
 have hc:∀ p∈T,¬ p∣W:=fun p hp=>(Qc.mp hp).2.2
 have hw:∀ p∈T,0≤ w p:=by
   intro p h
   have h':(2:ℝ)≤ p:=by exact_mod_cast (hp p h).two_le
   exact QZ.mpr (by linarith)
 have hA:0≤ A:=QP (λ p h↦ by linarith [hw p h])
 have na:∑ s∈T.powerset,weight s=A:=(X4 T).symm
 have hm:∑ s∈T.powerset,weight s*rlog (value s) =
     A*∑ p∈T,rlog p/(p:ℝ):=by
   calc
     _=∑ s∈T.powerset,weight s*(∑ p∈s,rlog p):=by
       refine sum_eq rfl (λ s hs↦ ?_)
       rw [Real.log_prod (λ p h↦ QE.mpr
         (hp p (QT.mp hs h)).ne_zero)]
     _=A*∑ p∈T,w p*rlog p/(1+w p):=
       powerset_weighted_sum T w (λ p↦ rlog p) hw
     _=_:=by
       congr 1
       refine sum_eq rfl (λ p h↦ ?_)
       have h2:(2:ℝ)≤ p:=by exact_mod_cast (hp p h).two_le
       change ((p:ℝ)-1)⁻¹*rlog p/(1+((p:ℝ)-1)⁻¹)=_
       have he:1+((p:ℝ)-1)⁻¹=p/((p:ℝ)-1):=by
         field_simp [show (p:ℝ)-1≠0 by linarith]
         ring
       rw [he]
       field_simp [show (p:ℝ)≠0 by linarith,show (p:ℝ)-1≠0 by linarith]
 have a5:0 < rlog R:=log_pos (by linarith)
 have w3:∑        p∈T,rlog p/(p:ℝ)≤2*rlog R:=by
   have ju:1≤⌊R⌋₊:=X2 (by norm_num; linarith)
   have hs:T ⊆ (finIoc 0 ⌊R⌋₊).filter Nat.Prime:=
     λ p h↦ Qc.mpr ⟨ZU p h,hp p h⟩
   exact (sum_le_of_subset hs (λ p _ _↦
     Q3 (log_natCast_nonneg p) (Qf _))).trans
     ((sum_prime_log_over_prime_le ⌊R⌋₊ ju).trans (Qa
       (Q1 (Qj.mpr ju) (Q6 (by linarith))) (by norm_num)))
 let bad:=T.powerset.filter (λ s↦ ¬ value s≤ R^4)
 have eh:∑   s∈bad,weight s≤ A/2:=by
   have hh:(4*rlog R)*∑ s∈bad,weight s≤ A*(2*rlog R):=by
     rw [QC]
     calc
       _≤∑ s∈bad,weight s*rlog (value s):=by
         refine Qd (λ s hs↦ ?_)
         obtain ⟨hS,n5⟩:=Qc.mp hs
         have kt:=lt_of_not_ge n5
         have a7:0 < R^(4:ℕ):=by positivity
         have c2:=Q1 a7 kt.le
         rw [log_pow] at c2
         rw [mul_comm (4*rlog R)]
         exact Qa c2
           (QP (λ p hp↦ hw p (QT.mp hS hp)))
       _≤∑ s∈T.powerset,weight s*rlog (value s):=by
         refine sum_le_of_subset (QU _ _) (λ s hs _↦ ?_)
         have ix:=QT.mp hs
         refine Qe (QP (λ p hp↦ hw p (ix hp))) (QM ?_)
         exact Wv (λ p h↦ by exact_mod_cast (hp p (ix h)).one_le)
       _≤_:=hm.trans_le (Qa w3 hA)
   apply le_of_mul_le_mul_left (a:=4*rlog R) _ (by positivity)
   calc _≤_:=hh
        _=_:=by ring
 have f5:(∑ s∈T.powerset.filter (λ s↦ value s≤ R^4),weight s) +
     (∑ s∈bad,weight s)=A:=by
   rw [show bad=T.powerset.filter (λ s↦ ¬ value s≤ R^4) from rfl,
     Finset.sum_filter_add_sum_filter_not,na]
 have a7:(1:ℝ)≤ R^(4:ℕ):=one_le_pow₀ (by linarith)
 have b4:=sum_small_products_le (W:=W) (x:=R^4) hp hc
 change (∑ s∈T.powerset.filter (λ s↦ value s≤ R^4),weight s)≤_ at b4
 have o0:=(Zk.mp (hC (R^(4:ℕ)) a7)).2
 rw [log_pow] at o0
 change A≤_
 linarith only [eh,f5,b4,o0]

/- ### Module 4:Comparing local sieve kernels -/

private lemma abs_prod_sub_prod_le {ι:Type*} (s:Finset ι) (f g:ι → ℝ) :
   |(∏ i∈s,f i)-∏ i∈s,g i| ≤
     (∏ i∈s,(|g i| + |f i-g i|))-∏ i∈s,|g i|:=by
 classical
 induction s using Finset.induction with
 | empty=>simp
 | insert a s ha ih=>
   rw [prod_insert ha,prod_insert ha,prod_insert ha,prod_insert ha]
   let D:=(∏ i∈s,(|g i| + |f i-g i|))-∏ i∈s,|g i|
   have hD:0≤ D:=(Qg _).trans ih
   have y1:|f a| ≤ |g a| + |f a-g a|:=by
     have h:=abs_add_le (g a) (f a-g a)
     rwa [show g a+(f a-g a)=f a by ring] at h
   have gu:f a*(∏ i∈s,f i)-g a*(∏ i∈s,g i) =
       f a*((∏ i∈s,f i)-∏ i∈s,g i)+(f a-g a)*(∏ i∈s,g i):=by ring
   rw [gu]
   calc
     _ ≤ |f a*((∏ i∈s,f i)-∏ i∈s,g i)| +
         |(f a-g a)*(∏ i∈s,g i)|:=abs_add_le _ _
     _≤(|g a| + |f a-g a|)*D + |f a-g a| * (∏ i∈s,|g i|):=by
       rw [abs_mul,abs_mul,abs_prod]
       exact add_le_add (mul_le_mul y1 ih (Qg _) (Zy (Qg _) (Qg _))) le_rfl
     _=_:=by unfold D; ring

private lemma prod_add_sub_prod_le {ι:Type*} (s:Finset ι) (b δ:ι → ℝ)
   (hb:∀ i∈s,1≤ b i) (hδ:∀ i∈s,0≤ δ i) :
   (∏ i∈s,(b i+δ i))-∏ i∈s,b i ≤
     (∏ i∈s,b i)*(exp (∑ i∈s,δ i)-1):=by
 apply sub_le_iff_le_add.mpr
 rw [mul_sub,mul_one,sub_add_cancel,Real.exp_sum,<- prod_mul_distrib]
 refine prod_le_prod (λ i hi↦ by linarith [hb i hi,hδ i hi]) (λ i hi↦ ?_)
 calc
   b i+δ i≤ b i*(1+δ i):=by nlinarith [Qe (QN.mpr (hb i hi)) (hδ i hi)]
   _≤ b i*exp (δ i):=Qa
     (by simpa [add_comm] using Wc (δ i)) (by linarith [hb i hi])

private lemma abs_sum_kernel_difference_le {ι:Type*} [Fintype ι] [DecidableEq ι]
   {α:ι → Type*} [∀ i,Fintype (α i)] (f g:∀ i,α i → ℝ)
   (w:(∀ i,α i) → ℝ) (C:ℝ) (bj:0≤ C) (hC:∀ a,|w a| ≤ C)
   (b δ:ι → ℝ) (hb:∀ i,b i=∑ a:α i,|g i a|)
   (hδ:∀ i,δ i=∑ a:α i,|f i a-g i a|) (g6:∀ i,1≤ b i) :
   |(∑ a:∀ i,α i,w a*∏ i,f i (a i)) -
     ∑ a:∀ i,α i,w a*∏ i,g i (a i)| ≤
     C*(∏ i,b i)*(exp (∑ i,δ i)-1):=by
 classical
 let u:(∀ i,α i) → ℝ:=fun a=>
   (∏ i,(|g i (a i)| + |f i (a i)-g i (a i)|))-∏ i,|g i (a i)|
 have hu:∀ a,|(∏ i,f i (a i))-∏ i,g i (a i)| ≤ u a:=
   λ a↦ abs_prod_sub_prod_le Finset.univ (λ i↦ f i (a i)) (λ i↦ g i (a i))
 have d1:∑ a:∀ i,α i,u a≤(∏ i,b i)*(exp (∑ i,δ i)-1):=by
   simp only [u,sum_sub_distrib]
   rw [<- Zb (λ i (a:α i)↦ |g i a| + |f i a-g i a|),
     ← Zb (λ i (a:α i)↦ |g i a|)]
   simp only [sum_add_distrib,<- hb,<- hδ]
   exact prod_add_sub_prod_le _ _ _ (λ i _↦ g6 i)
     (λ i _↦ hδ i ▸ sum_nonneg (λ _ _↦ Qg _))
 rw [<- sum_sub_distrib]
 calc
   _≤∑ a:∀ i,α i,|w a*(∏ i,f i (a i))-w a*(∏ i,g i (a i))|:=
     Zh _ _
   _≤∑ a:∀ i,α i,C*u a:=by
     refine Qd (λ a _↦ ?_)
     rw [<- mul_sub,abs_mul]
     exact mul_le_mul (hC a) (hu a) (Qg _) bj
   _≤_:=by rw [<- QC,mul_assoc]; exact Qa d1 bj

private lemma inv_square_tail_le (D n:ℕ) (hD:0 < D) :
   ∑ j∈Finset.range n,((D+j+1:ℕ):ℝ)⁻¹^2≤(D:ℝ)⁻¹:=by
 have bn:∑      j∈Finset.range n,((D+j+1:ℕ):ℝ)⁻¹^2 ≤
     (D:ℝ)⁻¹-((D+n:ℕ):ℝ)⁻¹:=by
   induction n with
   | zero=>simp
   | succ n ih=>
     rw [Zs]
     have ha:(0:ℝ) < ((D+n:ℕ):ℝ):=by positivity
     have hb:(0:ℝ) < ((D+n+1:ℕ):ℝ):=by positivity
     have he:((D+n:ℕ):ℝ)⁻¹-((D+n+1:ℕ):ℝ)⁻¹ =
         ((D+n:ℕ):ℝ)⁻¹*((D+n+1:ℕ):ℝ)⁻¹:=by
       field_simp
       push_cast
       ring
     have g3:((D+n+1:ℕ):ℝ)⁻¹≤((D+n:ℕ):ℝ)⁻¹:=
       inv_anti₀ ha (QD.mpr (XB _))
     have t4:=Qb g3 (QZ.mpr hb.le)
     rw [<- he,<- sq] at t4
     rw [show D+(n+1)=D+n+1 by omega]
     exact (add_le_add ih t4).trans_eq (by ring)
 exact bn.trans (sub_le_self _ (QZ.mpr (Qf _)))

private def sieveMask {ι:Type*} [DecidableEq ι] (m:Option ι) (a:Finset ι):Finset ι:=
 m.elim a (λ i↦ a.erase i)

private lemma sieveMask_subset {ι:Type*} [DecidableEq ι] (m:Option ι) (a:Finset ι) :
   sieveMask m a ⊆ a:=by
 cases m with
 | none=>exact Finset.Subset.rfl
 | some i=>exact Finset.erase_subset _ _

private noncomputable def sieveKernel {ι:Type*} [DecidableEq ι]
   (p:ℝ) (m:Option ι) (ab:Finset ι × Finset ι):ℝ:=
 if ab.1.card≤1 ∧ ab.2.card≤1 then
   let a:=sieveMask m ab.1
   let b:=sieveMask m ab.2
   let q:=m.elim p (λ _↦ p-1)
   ((p-1)⁻¹)^(ab.1.card+ab.2.card) *
     (1+(p^2*(a ∩ b).card-p*(a.card+b.card:ℕ))/q)
 else 0

private noncomputable def diagonal {ι:Type*} [DecidableEq ι]
   (w:ℝ) (m:Option ι) (ab:Finset ι × Finset ι):ℝ:=
 if sieveMask m ab.1=sieveMask m ab.2 then
   w^(ab.1.card+ab.2.card-(sieveMask m ab.1).card)
 else 0

private lemma sieveKernel_sub_diagonal_le {ι:Type*} [DecidableEq ι]
   {p:ℝ} (hp:3≤ p) (m:Option ι) (ab:Finset ι × Finset ι) :
   |sieveKernel p m ab-diagonal ((p-1)⁻¹) m ab| ≤
     2*(((p-1)⁻¹)^(2:ℕ)):=by
 obtain ⟨a,b⟩:=ab
 let w:=(p-1)⁻¹
 let a':=sieveMask m a
 let b':=sieveMask m b
 let q:=m.elim p (λ _↦ p-1)
 have hq:0 < q:=by cases m <;> dsimp [q] <;> linarith
 have r9:0 < w:=Xv.mpr (by linarith)
 have iv:w≤1:=inv_le_one_of_one_le₀ (by linarith)
 have ha:a'.card≤ a.card:=card_le_card (sieveMask_subset _ _)
 have hb:b'.card≤ b.card:=card_le_card (sieveMask_subset _ _)
 have uy:(a' ∩ b').card≤ a'.card:=card_le_card X9
 have ux:(a' ∩ b').card≤ b'.card:=card_le_card X6
 have g9:0≤ w^2:=Qk w
 change |(if a.card≤1 ∧ b.card≤1 then
     w^(a.card+b.card) *
       (1+(p^2*(a' ∩ b').card-p*(a'.card+b'.card:ℕ))/q)
     else 0) -
   (if a'=b' then w^(a.card+b.card-a'.card) else 0)| ≤ 2*w^2
 by_cases k5:a.card≤1 ∧ b.card≤1
 · rw [Q2     k5]
   obtain a9 | k0 | o9:a'.card+b'.card=0 ∨ a'.card+b'.card=1 ∨
       a'.card+b'.card=2:=by omega
   · have jm:a'.card=0:=by omega
     have j8:b'.card=0:=by omega
     have he:a'=b':=(Wm.mp jm).trans (Wm.mp j8).symm
     have hi:(a' ∩ b').card=0:=by omega
     rw [a9,hi,Q2 he,jm]
     simp only [Nat.cast_zero,mul_zero,sub_self,zero_div,add_zero,mul_one,Nat.sub_zero,abs_zero]
     linarith only [g9]
   · have hi:(a' ∩ b').card=0:=by omega
     have he:a'≠b':=by intro he; rw [he] at k0; omega
     simp only [k0,hi,Nat.cast_one,Nat.cast_zero,mul_zero,mul_one,zero_sub,
       Qm he,sub_zero,abs_mul,Qu (pow_pos r9 _)]
     have f4:|1    + -p/q| ≤ w:=by
       cases m with
       | none=>dsimp [q]; rw [neg_div,div_self (by linarith),add_neg_cancel,abs_zero]; exact r9.le
       | some i=>
         change |1 + -p/(p-1)| ≤ (p-1)⁻¹
         have b8:1 + -p/(p-1) =-(p-1)⁻¹:=by
           field_simp [show p-1≠0 by linarith]
           ring
         rw [b8,abs_neg,Qu r9]
     have k4:2≤ a.card+b.card+1:=by omega
     calc
       _≤ w^(a.card+b.card)*w:=Qa f4 (by positivity)
       _=w^(a.card+b.card+1):=(pow_succ _ _).symm
       _≤ w^2:=XO r9.le iv k4
       _≤_:=by linarith
   · have rb:a'.card=1:=by  omega
     have g6:b'.card=1:=by omega
     have b5:a.card+b.card=2:=by omega
     rw [o9,b5,rb]
     norm_num only [Nat.reduceSubDiff,pow_one,Nat.cast_ofNat]
     by_cases he:a'=b'
     · have hi:(a' ∩ b').card=1:=by rw [he,Finset.inter_self,g6]
       rw [Q2 he,hi,Nat.cast_one,mul_one]
       have nw:w^2*(p-1)=w:=by
         unfold w
         field_simp [show p-1≠0 by linarith]
       have b8:w^2*(1+(p^2-p*2)/q)-w =
           w^2*(1+(p^2-p*2)/q-(p-1)):=by
         rw [mul_sub,nw]
       rw [b8,abs_mul,Qi g9]
       have f4:|1+(p^2-p*2)/q-(p-1)|    ≤ 1:=by
         cases m with
         | none=>
           have b8:1+(p^2-p*2)/p-(p-1)=0:=by
             field_simp [show p≠0 by linarith]
             ring
           rw [show q=p by rfl,b8,abs_zero]; norm_num
         | some i=>
           have b8:1+(p^2-p*2)/(p-1)-(p-1)=(p-2)/(p-1):=by
             field_simp [show p-1≠0 by linarith]
             ring
           rw [show q=p-1 by rfl,b8,Qi (Q3 (by linarith) (by linarith))]
           exact (div_le_one₀ (by linarith)).mpr (by linarith)
       exact (Qa f4 g9).trans (by linarith)
     · have hi:(a' ∩ b').card=0:=by
         by_contra h
         have uw:(a' ∩ b').card=1:=by omega
         exact he ((Zr X9 (by omega :
           a'.card≤(a' ∩ b').card)).symm.trans
           (Zr                             X6                        (by omega :
             b'.card≤(a' ∩ b').card)))
       rw [Qm he,hi,Nat.cast_zero,mul_zero,zero_sub,sub_zero,abs_mul,Qi g9]
       have v9:1≤ p/q ∧ p/q≤3/2:=by
         have d5:q≤ p:=by cases m <;> dsimp [q] <;> linarith
         have f8:p≤3/2*q:=by cases m <;> dsimp [q] <;> linarith
         exact ⟨(le_div_iff₀ hq).mpr (by simpa using d5),(div_le_iff₀ hq).mpr f8⟩
       have f4:|1 + -(p*2)/q| ≤ 2:=by
         rw [neg_div,mul_comm p (2:ℝ),mul_div_assoc,Zk]
         constructor <;> linarith [v9.1,v9.2]
       simpa only [mul_comm (w^2)] using Qa f4 g9
 · rw [Qm k5]
   by_cases he:a'=b'
   · have k4:2≤ a.card+b.card-a'.card:=by
       rw [<- he] at hb
       omega
     rw [Q2 he,zero_sub,abs_neg,Qu (pow_pos r9 _)]
     exact (XO r9.le iv k4).trans (by linarith)
   · rw [Qm he,sub_zero,abs_zero]
     positivity

private lemma diagonal_nonneg {ι:Type*} [DecidableEq ι] {w:ℝ} (hw:0≤ w)
   (m:Option ι) (ab:Finset ι × Finset ι):0≤ diagonal w m ab:=by
 unfold diagonal
 split
 · exact Q8 hw _
 · exact le_rfl

private lemma sum_pow_card_finset {ι:Type*} [Fintype ι] [DecidableEq ι] (w:ℝ) :
   (∑ a:Finset ι,w^a.card)=(1+w)^Fintype.card ι:=by
 calc
   _=∑ a∈(Finset.univ:Finset ι).powerset,∏ _i∈a,w:=by
     simp only [XV,prod_const]
   _=∏ _i:ι,(1+w):=(X4 _).symm
   _=_:=by rw [prod_const,card_univ]

private lemma erased_eq_iff {ι:Type*} [DecidableEq ι] (i:ι) (a b:Finset ι) :
   b.erase i=a.erase i ↔ b=a.erase i ∨ b=insert i (a.erase i):=by
 constructor
 · intro h
   by_cases hi:i∈b
   · right
     rw [<- h,Finset.insert_erase hi]
   · left
     simpa only [erase_eq_of_notMem hi] using h
 · rintro (h | h)
   · rw [h,Finset.erase_idem]
   · rw [h,Wl (Finset.notMem_erase _ _)]

private lemma diagonal_inner {ι:Type*} [Fintype ι] [DecidableEq ι]
   (w:ℝ) (m:Option ι) (a:Finset ι) :
   (∑ b:Finset ι,diagonal w m (a,b)) =
     w^a.card*m.elim 1 (λ _↦ 1+w):=by
 classical
 cases m with
 | none=>
   simp only [Option.elim_none,mul_one]
   rw [sum_eq_single a]
   · simp [diagonal,sieveMask]
   · intro b _ hb
     exact Qm (Ne.symm hb)
   · simp
 | some i=>
   let a₀:=a.erase i
   let a₁:=insert i a₀
   have h₀:i ∉ a₀:=Finset.notMem_erase _ _
   have h₁:i∈a₁:=Zt _ _
   have c1:a₀≠a₁:=fun he=>h₀ (he.symm ▸ h₁)
   have qi:a₀.erase i=a₀:=erase_eq_of_notMem h₀
   have q2:a₁.erase i=a₀:=Wl h₀
   have b9:a₁.card=a₀.card+1:=Finset.card_insert_of_notMem h₀
   rw [<- sum_subset (s₁:={a₀,a₁}) (s₂:=Finset.univ) (subset_univ _)]
   · rw [Xx (by simpa using c1),Xk]
     change (if a₀=a₀.erase i then w^(a.card+a₀.card-a₀.card) else 0) +
       (if a₀=a₁.erase i then w^(a.card+a₁.card-a₀.card) else 0) =
       w^a.card*(1+w)
     rw [Q2 qi.symm,Q2 q2.symm,b9,
       show a.card+(a₀.card+1)-a₀.card=a.card+1 by omega,
       Nat.add_sub_cancel,pow_succ,mul_add,mul_one]
   · intro b _ hb
     apply Qm
     intro h
     have he:b.erase i=a.erase i:=h.symm
     exact hb (by simpa [a₀,a₁] using (erased_eq_iff i a b).mp he)

private lemma diagonal_mass {ι:Type*} [Fintype ι] [DecidableEq ι] {w:ℝ} (hw:0≤ w)
   (m:Option ι) :
   (∑ ab:Finset ι × Finset ι,|diagonal w m ab|) =
     (1+w)^(Fintype.card ι+m.elim 0 (λ _↦ 1)):=by
 simp only [Qi (diagonal_nonneg hw _ _),sum_prod_type,
   diagonal_inner,<- Z1,sum_pow_card_finset]
 cases m <;> simp [pow_succ]

private lemma sieveKernel_local_mass_bound {ι:Type*} [Fintype ι] [DecidableEq ι] {p:ℝ} (hp:3≤ p)
   (m:Option ι) :
   (∑ ab:Finset ι × Finset ι,|sieveKernel p m ab-diagonal ((p-1)⁻¹) m ab|) ≤
     2*((Fintype.card (Finset ι × Finset ι):ℕ):ℝ)*((p-1)⁻¹)^(2:ℕ):=by
 calc
   _≤∑ _ab:Finset ι × Finset ι,2*((p-1)⁻¹)^(2:ℕ):=
     Qd (λ ab _↦ sieveKernel_sub_diagonal_le hp m ab)
   _=_:=by rw [sum_const,card_univ,nsmul_eq_mul]; ring

private lemma sum_inv_square_Ioc_le (D N:ℕ) (hD:0 < D) :
   (∑ j∈finIoc D N,((j:ℝ)⁻¹)^2)≤(D:ℝ)⁻¹:=by
 have he:(∑ j∈finIoc D N,((j:ℝ)⁻¹)^2) =
     ∑ j∈Finset.range (N-D),(((D+j+1:ℕ):ℝ)⁻¹)^2:=by
   symm
   refine W9 (λ j↦ D+j+1) (λ j↦ j-(D+1)) ?_ ?_ ?_ ?_ ?_
   · intro j hj
     have s4:=Ql.mp hj
     exact Finset.mem_Ioc.mpr ⟨by omega,by omega⟩
   · intro j hj
     obtain ⟨hl,hu⟩:=Finset.mem_Ioc.mp hj
     exact Ql.mpr (by omega)
   · intro j _
     omega
   · intro j hj
     obtain ⟨hl,_⟩:=Finset.mem_Ioc.mp hj
     omega
   · intro _ _
     rfl
 rw [he]
 exact inv_square_tail_le D (N-D) hD

private noncomputable def siftPrimes (W:ℕ) (R:ℝ):Finset ℕ:=
 (finIoc 0 ⌊R⌋₊).filter (λ p↦ p.Prime ∧ ¬ p∣W)

private lemma siftPrimes_prime {W:ℕ} {R:ℝ} {p:ℕ} (hp:p∈siftPrimes W R) :
   p.Prime:=(Qc.mp hp).2.1

private lemma siftPrimes_not_dvd {W:ℕ} {R:ℝ} {p:ℕ} (hp:p∈siftPrimes W R) :
   ¬ p∣W:=(Qc.mp hp).2.2

private noncomputable def primeFactor (p:ℕ):ℝ:=((p:ℝ)-1)⁻¹

private lemma primeFactor_nonneg {p:ℕ} (hp:p.Prime):0≤ primeFactor p:=by
 have ov:(2:ℝ)≤ p:=by exact_mod_cast hp.two_le
 exact QZ.mpr (by linarith)

private lemma siftedPrime_square_tail {D W:ℕ} (hD:0 < D)
   (hW:∀ p≤ D,p.Prime → p∣W) (R:ℝ) :
   ∑ p∈siftPrimes W R,(primeFactor p)^2≤4/(D:ℝ):=by
 have b0:siftPrimes W R ⊆ finIoc D ⌊R⌋₊:=by
   intro p hp
   have a3:D < p:=lt_of_not_ge (λ h↦ siftPrimes_not_dvd hp (hW p h (siftPrimes_prime hp)))
   exact Finset.mem_Ioc.mpr ⟨a3,(Finset.mem_Ioc.mp (ZU p hp)).2⟩
 have d0:∀ p∈siftPrimes W R,(primeFactor p)^2≤4*((p:ℝ)⁻¹)^2:=by
   intro p hp
   have ov:(2:ℝ)≤ p:=by exact_mod_cast (siftPrimes_prime hp).two_le
   have j4:(0:ℝ) < p:=by linarith
   have c2:primeFactor p≤2*(p:ℝ)⁻¹:=by
     unfold primeFactor
     rw [inv_eq_one_div,inv_eq_one_div,mul_one_div,div_le_div_iff₀ (by linarith) j4,one_mul]
     linarith
   have hs:=pow_le_pow_left₀ (primeFactor_nonneg (siftPrimes_prime hp)) c2 2
   exact hs.trans_eq (by ring)
 calc
   _≤∑ p∈siftPrimes W R,4*((p:ℝ)⁻¹)^2:=Qd d0
   _≤∑ p∈finIoc D ⌊R⌋₊,4*((p:ℝ)⁻¹)^2:=
     sum_le_of_subset b0 (λ _ _ _↦ by positivity)
   _≤_:=by
     rw [<- QC,div_eq_mul_inv]
     exact Qa (sum_inv_square_Ioc_le D ⌊R⌋₊ hD) (by norm_num)

private lemma global_sieve_kernel_difference {ι:Type*} [Fintype ι] [DecidableEq ι]
   {D W:ℕ} (hD:2≤ D) (hW:∀ p≤ D,p.Prime → p∣W) (R:ℝ) (m:Option ι)
   (v:(siftPrimes W R → Finset ι × Finset ι) → ℝ) {C:ℝ} (hC:0≤ C)
   (hv:∀ a,|v a| ≤ C) :
   |(∑ a:siftPrimes W R → Finset ι × Finset ι,v a*∏ p:siftPrimes W R,sieveKernel p m (a p)) -
     ∑ a:siftPrimes W R → Finset ι × Finset ι,
       v a*∏ p:siftPrimes W R,diagonal (primeFactor p) m (a p)| ≤
   C*(∏ p∈siftPrimes W R,(1+primeFactor p))^(Fintype.card ι+m.elim 0 (λ _↦ 1)) *
     (exp (8*(Fintype.card (Finset ι × Finset ι):ℝ)/D)-1):=by
 classical
 let T:=siftPrimes W R
 let K:ℝ:=Fintype.card (Finset ι × Finset ι)
 let n:=Fintype.card ι+m.elim 0 (λ _↦ 1)
 let b:T → ℝ:=fun p=>(1+primeFactor p)^n
 let δ:T → ℝ:=fun p=>∑ ab:Finset ι × Finset ι,
   |sieveKernel (p:ℕ) m ab-diagonal (primeFactor p) m ab|
 have hb:∀ p:T,1≤ b p:=fun p=>one_le_pow₀
   (by linarith [primeFactor_nonneg (siftPrimes_prime p.2)])
 have h:=abs_sum_kernel_difference_le (ι:=T) (α:=fun _=>Finset ι × Finset ι)
   (λ p↦ sieveKernel (p:ℕ) m) (λ p↦ diagonal (primeFactor p) m)
   v C hC hv b δ (λ p↦ (diagonal_mass
     (primeFactor_nonneg (siftPrimes_prime p.2)) m).symm) (λ _↦ rfl) hb
 have hδ:∑ p:T,δ p≤8*K/(D:ℝ):=by
   calc
     _≤∑ p:T,(2*K)*(primeFactor p)^2:=by
       refine Qd (λ p _↦ ?_)
       have a1:=siftPrimes_prime p.2
       have z6:=siftPrimes_not_dvd p.2
       have ba:D < (p:ℕ):=lt_of_not_ge (λ he↦ z6 (hW p he a1))
       have pe:3≤(p:ℕ):=by omega
       exact sieveKernel_local_mass_bound (by exact_mod_cast pe) m
     _=2*K*∑ p∈T,(primeFactor p)^2:=by
       rw [<- QC]
       exact congrArg (λ x:ℝ↦ 2*K*x)
         (Wt T (λ _↦ Iff.rfl) (λ p↦ (primeFactor p)^2)).symm
     _≤2*K*(4/(D:ℝ)):=Qa
       (siftedPrime_square_tail (by omega) hW R) (Qe (by norm_num) (Qf _))
     _=_:=by ring
 have he:(∏ p:T,b p)=(∏ p∈T,(1+primeFactor p))^n:=by
   rw [<- prod_pow]
   exact (Wk T (λ _↦ Iff.rfl) (λ p↦ (1+primeFactor p)^n)).symm
 rw [he] at h
 exact h.trans (Qa
   (sub_le_sub_right (ZQ.mpr hδ) 1)
   (Qe         hC (Q8         (QP          (λ   p hp↦
     by linarith [primeFactor_nonneg (siftPrimes_prime hp)])) _)))

/- ### Affine progressions and the prime-count conclusion -/

private lemma exists_sifted_affine_progression {ι:Type*} [Fintype ι] [DecidableEq ι]
   (h:ι → ℕ) (hh:Injective h) {M b:ℕ} (hM:0 < M)
   (f9:∀ p,p.Prime → ∃ x,∀ i,¬ p∣M*x+b+h i) (D:ℕ) :
   ∃ W ν:ℕ,0 < W ∧ M∣W ∧ ν < W ∧ ν ≡ b [MOD M] ∧
     (∀ p≤ D,p.Prime → p∣W) ∧
     (∀ i,(ν+h i).Coprime W) ∧
     (∀ p,p.Prime → ¬ p∣W → Injective (λ i↦ h i % p)):=by
 classical
 let δ:ι × ι → ℕ:=fun ij=>if ij.1=ij.2 then 1 else Nat.dist (h ij.1) (h ij.2)
 let W:=M*(D.factorial*∏ ij:ι × ι,δ ij)
 have hδ:∀ ij,0 < δ ij:=by
   intro ij
   unfold δ
   split_ifs with hi
   · exact Nat.one_pos
   · exact Nat.dist_pos_of_ne (hh.ne hi)
 have hW:0 < W:=ZA hM (ZA (Nat.factorial_pos D)
   (Z2 (λ ij _↦ hδ ij)))
 have bg:M∣W:=dvd_mul_right _ _
 have w4:∀ p≤ D,p.Prime → p∣W:=by
   intro p hp a6
   exact ((a6.dvd_factorial.mpr hp).trans (dvd_mul_right _ _)).trans (dvd_mul_left _ _)
 let a:ℕ → ℕ:=fun p=>if hp:p.Prime then Classical.choose (f9 p hp) else 0
 have ha:∀ p,p.Prime → ∀ i,¬ p∣M*a p+b+h i:=by
   intro p hp i
   rw [show a p=Classical.choose (f9 p hp) by exact Wx hp]
   exact Classical.choose_spec (f9 p hp) i
 let z:=Nat.chineseRemainderOfFinset a id W.primeFactors
   (λ p hp↦ (Nat.prime_of_mem_primeFactors hp).ne_zero)
   (λ   p hp q hq ct↦ (Xc                 (Nat.prime_of_mem_primeFactors hp)
     (Nat.prime_of_mem_primeFactors hq)).mpr ct)
 let ν:=(M*(z:ℕ)+b) % W
 refine ⟨W,ν,hW,bg,Wq _ hW,?_,w4,?_,?_⟩
 · exact ((Nat.mod_modEq _ _).of_dvd bg).trans (Nat.modEq_modulus_mul_add_iff.mp (Nat.ModEq.refl _))
 · intro i
   by_contra hc
   obtain ⟨p,hp,c8,q7⟩:=Xr.mp hc
   have hz:(z:ℕ) ≡ a p [MOD p]:=z.2 p (Nat.mem_primeFactors.mpr ⟨hp,q7,hW.ne'⟩)
   have e9:ν+h i ≡ M*a p+b+h i [MOD p]:=
     (((Nat.mod_modEq _ _).of_dvd q7).add_right (h i)).trans
       (((hz.mul_left M).add_right b).add_right (h i))
   exact ha p hp i (Nat.modEq_zero_iff_dvd.mp (e9.symm.trans (Nat.modEq_zero_iff_dvd.mpr c8)))
 · intro p hp pl i j e0
   by_contra c1
   have e3:p∣Nat.dist (h i) (h j):=by
     obtain c2 | c2:=le_total (h i) (h j)
     · rw [Nat.dist_eq_sub_of_le c2]
       exact (Nat.modEq_iff_dvd' c2).mp e0
     · rw [Nat.dist_eq_sub_of_le_right c2]
       exact (Nat.modEq_iff_dvd' c2).mp (Eq.symm e0)
   have hd:δ (i,j)∣∏ ij:ι × ι,δ ij:=
     XK δ (mem_univ (i,j))
   have hv:δ (i,j)=Nat.dist (h i) (h j):=Qm c1
   exact pl (((hv ▸ e3:p∣δ (i,j)).trans hd).trans
     ((dvd_mul_left _ _).trans (dvd_mul_left _ _)))

private noncomputable def primeLog (n:ℕ):ℝ:=if n.Prime then rlog n else 0

private lemma primeLog_sum_le_card {ι:Type*} [Fintype ι] (n:ι → ℕ) {L:ℝ}
   (hL:∀ i,(n i).Prime → rlog (n i)≤ L) :
   ∑ i:ι,primeLog (n i) ≤
     (((Finset.univ:Finset ι).filter λ i↦ (n i).Prime).card:ℝ)*L:=by
 unfold primeLog
 rw [<- sum_filter]
 calc
   _≤∑ _i∈(Finset.univ:Finset ι).filter (λ i↦ (n i).Prime),L:=
     Qd (λ i hi↦ hL i (Qc.mp hi).2)
   _=_:=by rw [sum_const,nsmul_eq_mul]

private lemma exists_prime_count_of_moments {ι:Type*} [Fintype ι] (r:ℕ) (S:Finset ℕ)
   (f:ℕ → ι → ℕ) (u:ℕ → ℝ) {L:ℝ} (hL:0≤ L)
   (a5:∀ n∈S,∀ i,(f n i).Prime → rlog (f n i)≤ L)
   (h:(r:ℝ)*L*(∑ n∈S,u n^2) <
     ∑ n∈S,u n^2*∑ i:ι,primeLog (f n i)) :
   ∃ n∈S,r≤((Finset.univ:Finset ι).filter λ i↦ (f n i).Prime).card:=by
 by_contra! hn
 apply (not_le_of_gt h)
 rw [QC]
 refine Qd (λ n aq↦ ?_)
 have b9:(((Finset.univ:Finset ι).filter λ i↦ (f n i).Prime).card:ℝ)≤ r:=
   QD.mpr (hn n aq).le
 rw [mul_comm ((r:ℝ)*L)]
 exact Qa ((primeLog_sum_le_card (f n) (a5 n aq)).trans
   (Qb b9 hL)) (Qk _)

private lemma exists_affine_parameter {M b n N:ℕ} (h:M*N+b < n)
   (e9:n ≡ b [MOD M]) :
   ∃ x,N < x ∧ n=M*x+b:=by
 have qv:b≤ n:=by omega
 obtain ⟨x,hx⟩:=(Nat.modEq_iff_dvd' qv).mp e9.symm
 have n3:n=M*x+b:=by omega
 refine ⟨x,?_,n3⟩
 by_contra! c2
 exact (not_le_of_gt h) (n3 ▸ Za (Zu _ c2) _)

/- ### Logarithmic boxes for the discrete variational weights -/

private noncomputable def boxUpper {L:ℕ} (R:ℝ) (j:Fin L):ℝ:=
 R^(((j.val+1:ℕ):ℝ)/L)

private noncomputable def boxLower {L:ℕ} (R:ℝ) (j:Fin L):ℝ:=
 R^((j.val:ℝ)/L)

private noncomputable def logBox {L:ℕ} (R:ℝ) (j:Fin L):Finset ℕ:=
 finIoc (if j.val=0 then 0 else ⌊boxLower R j⌋₊) ⌊boxUpper R j⌋₊

private lemma boxLower_le_upper {L:ℕ} {R:ℝ} (hR:1≤ R) (j:Fin L) :
   boxLower R j≤ boxUpper R j:=by
 unfold boxLower boxUpper
 exact rpow_mono_exp hR (Qh
   (by exact_mod_cast XB j.val) (Qf L))

private lemma boxUpper_le_R {L:ℕ} {R:ℝ} (hR:1≤ R) (j:Fin L) :
   boxUpper R j≤ R:=by
 unfold boxUpper
 conv_rhs=>rw [<- rpow_one R]
 exact rpow_mono_exp hR ((div_le_one₀ (Qj.mpr
   (Xg j.isLt))).mpr (by exact_mod_cast W0 j.isLt))

private lemma logBox_subset {L:ℕ} {R:ℝ} (hR:1≤ R) (j:Fin L) :
   logBox R j ⊆ finIoc 0 ⌊R⌋₊:=by
 intro n hn
 obtain ⟨d5,f8⟩:=Finset.mem_Ioc.mp hn
 exact Finset.mem_Ioc.mpr ⟨(XP _).trans_lt d5,
   f8.trans (QR (boxUpper_le_R hR j))⟩

private lemma logBox_disjoint {L:ℕ} {R:ℝ} (hR:1≤ R) {i j:Fin L} (e0:i≠j) :
   Disjoint (logBox R i) (logBox R j):=by
 suffices H:∀ a b:Fin L,a < b → Disjoint (logBox R a) (logBox R b) by
   obtain h | h:=lt_or_gt_of_ne e0
   · exact H _ _ h
   · exact (H _ _ h).symm
 intro a b h
 have b5:a.val < b.val:=h
 have hb:b.val≠0:=by omega
 unfold logBox
 rw [Qm hb]
 apply Finset.Ioc_disjoint_Ioc_of_le
 apply QR
 exact rpow_mono_exp hR (Qh
   (by exact_mod_cast W0 b5) (Qf L))

private lemma logBox_product_le {ι:Type*} [Fintype ι] {L:ℕ} (hL:0 < L)
   {R:ℝ} (hR:1≤ R) {a:ι → Fin L} {n:ι → ℕ}
   (ha:∑ i,((a i).val+1)≤ L) (hn:∀ i,n i∈logBox R (a i)) :
   (∏ i,(n i:ℝ))≤ R:=by
 have s7:0 < R:=by linarith
 have k4:(∑ i,(((a i).val+1:ℕ):ℝ)/(L:ℝ))≤1:=by
   rw [<- Finset.sum_div,div_le_one₀ (Qj.mpr hL),<- XI]
   exact_mod_cast ha
 calc
   _≤∏ i,boxUpper R (a i):=by
     refine prod_le_prod (λ i _↦ Qf _) (λ i _↦ ?_)
     exact (QD.mpr (Finset.mem_Ioc.mp (hn i)).2).trans
       (Q6 (Qp s7.le _))
   _=R^(∑ i,(((a i).val+1:ℕ):ℝ)/(L:ℝ)):=(Real.rpow_sum_of_pos s7 _ _).symm
   _≤ R:=(rpow_mono_exp hR k4).trans_eq (rpow_one _)

private lemma logBox_mass_asymp {W:ℕ} (hW:0 < W) :
   ∃ C:ℝ,0≤ C ∧ ∀ {L:ℕ} (R:ℝ),1≤ R → ∀ j:Fin L,
     |(∑ d∈logBox R j,sqfreeTotient W d) -
       (W.totient:ℝ)/(W:ℝ)*rlog R/(L:ℝ)| ≤ C:=by
 obtain ⟨C,hC⟩:=sum_inv_totient_asymp hW
 have bj:0≤ C:=(Qg _).trans (hC 1 le_rfl)
 refine ⟨2*C,by linarith,λ {L} R hR j↦ ?_⟩
 have s7:0 < R:=by linarith
 have hL:(0:ℝ) < L:=Qj.mpr (Xg j.isLt)
 have d5:1≤ boxLower R j:=
   Real.one_le_rpow hR (Q3 (Qf _) hL.le)
 have f8:1≤ boxUpper R j:=d5.trans (boxLower_le_upper hR j)
 let f:ℝ → ℝ:=fun x=>∑ d∈finIoc 0 ⌊x⌋₊,sqfreeTotient W d
 let ρ:ℝ:=(W.totient:ℝ)/W
 have hh:|f (boxUpper R j)-ρ*rlog (boxUpper R j)| ≤ C:=hC _ f8
 have hl:|f (boxLower R j)-ρ*rlog (boxLower R j)| ≤ C:=hC _ d5
 have a5:rlog (boxUpper R j)-rlog (boxLower R j)=rlog R/(L:ℝ):=by
   unfold boxUpper boxLower
   rw [log_rpow s7,log_rpow s7,Nat.cast_add,Nat.cast_one]
   field_simp
   ring
 by_cases hj:j.val=0
 · have he:rlog (boxUpper R j)=rlog R/(L:ℝ):=by
     unfold boxUpper
     rw [log_rpow s7,hj]
     push_cast
     ring
   rw [logBox,Q2 hj]
   change |f (boxUpper R j)-ρ*rlog R/(L:ℝ)| ≤ _
   rw [mul_div_assoc,<- he]
   exact hh.trans (by linarith)
 · rw [logBox,Qm hj]
   have he:∑ d∈finIoc ⌊boxLower R j⌋₊ ⌊boxUpper R j⌋₊,sqfreeTotient W d =
       f (boxUpper R j)-f (boxLower R j):=by
     unfold f
     rw [<- Finset.Ioc_union_Ioc_eq_Ioc (XP _)
       (QR         (boxLower_le_upper hR j)),W8
         (Finset.Ioc_disjoint_Ioc_of_le le_rfl),add_sub_cancel_left]
   rw [he]
   change |f (boxUpper R j)-f (boxLower R j)-ρ*rlog R/(L:ℝ)| ≤ _
   rw [mul_div_assoc,<- a5,mul_sub]
   have i2:f (boxUpper R j)-f (boxLower R j) -
       (ρ*rlog (boxUpper R j)-ρ*rlog (boxLower R j)) =
       (f (boxUpper R j)-ρ*rlog (boxUpper R j)) -
       (f (boxLower R j)-ρ*rlog (boxLower R j)):=by ring
   rw [i2]
   have d4:=ZM (f (boxUpper R j)-ρ*rlog (boxUpper R j)) 0
     (f (boxLower R j)-ρ*rlog (boxLower R j))
   simp only [sub_zero,zero_sub,abs_neg] at d4
   exact d4.trans (by linarith only [hh,hl])

private def primeProd {T:Finset ℕ} (s:Finset T):ℕ:=
 ∏ p∈s,(p:ℕ)

private noncomputable def primeWeight {T:Finset ℕ} (s:Finset T):ℝ:=
 ∏ p∈s,primeFactor p

private lemma sum_sifted_subsets_eq (W:ℕ) (R:ℝ) (A:Finset ℕ)
   (hA:A ⊆ finIoc 0 ⌊R⌋₊) :
   (∑ s∈(Finset.univ:Finset (Finset (siftPrimes W R))).filter
     (λ   s↦ primeProd s∈A),primeWeight s) =
       ∑ n∈A,sqfreeTotient W n:=by
 classical
 let T:=siftPrimes W R
 let e:T ↪ ℕ:=⟨Subtype.val,Subtype.val_injective⟩
 let S:=(Finset.univ:Finset (Finset T)).filter (λ s↦ primeProd s∈A)
 have a1:∀ s:Finset T,∀ p∈s.map e,p.Prime:=by
   intro s p hp
   obtain ⟨p,_,rfl⟩:=Q9.mp hp
   exact siftPrimes_prime p.2
 have g2:∀ s:Finset T,∀ p∈s.map e,¬ p∣W:=by
   intro s p hp
   obtain ⟨p,_,rfl⟩:=Q9.mp hp
   exact siftPrimes_not_dvd p.2
 have m6 (s:Finset T):(∏ p∈s.map e,p)=primeProd s:=by
   rw [X5]; rfl
 have e1:Injective (primeProd (T:=T)):=by
   intro s t v4
   apply XX e
   rw [<- primeFactors_prod (a1 s),<- primeFactors_prod (a1 t),m6,m6,v4]
 have bk (s:Finset T):sqfreeTotient W (primeProd s)=primeWeight s:=by
   rw [<- m6 s,sqfreeTotient_prod_primes (a1 s) (g2 s),X5]
   rfl
 change (∑ s∈S,primeWeight s)=_
 calc
   _=∑ s∈S,sqfreeTotient W (primeProd s):=
     sum_eq rfl (λ s _↦ (bk s).symm)
   _=∑ n∈S.image primeProd,sqfreeTotient W n:=(Zw e1.injOn).symm
   _=_:=by
     refine sum_subset (λ n hn↦ ?_) (λ n hn aq↦ ?_)
     · obtain ⟨s,hs,rfl⟩:=Qo.mp hn
       exact (Qc.mp hs).2
     · by_contra c1
       have o2:Squarefree n ∧ n.Coprime W:=by
         by_contra h
         exact c1 (by simp [sqfreeTotient,h])
       have b0:n.primeFactors ⊆ T:=by
         intro p hp
         obtain ⟨a6,j5,w5⟩:=Nat.mem_primeFactors.mp hp
         exact Qc.mpr ⟨Finset.mem_Ioc.mpr ⟨a6.pos,
           (QS (Qw w5) j5).trans (Finset.mem_Ioc.mp (hA hn)).2⟩,
           a6,a6.coprime_iff_not_dvd.mp (o2.2.coprime_dvd_left j5)⟩
       let s:Finset T:=T.attach.filter (λ p↦ (p:ℕ)∈n.primeFactors)
       have hs:s.map e=n.primeFactors:=by
         ext p
         constructor
         · intro hx
           obtain ⟨p,hp,rfl⟩:=Q9.mp hx
           exact (Qc.mp hp).2
         · intro hp
           exact Q9.mpr ⟨⟨p,b0 hp⟩,Qc.mpr
             ⟨Finset.mem_attach _ _,hp⟩,rfl⟩
       have iw:primeProd s=n:=by
         rw [<- m6 s,hs,Nat.prod_primeFactors_of_squarefree o2.1]
       exact aq (Qo.mpr ⟨s,Qc.mpr
         ⟨mem_univ _,iw.symm ▸ hn⟩,iw⟩)

/- ### Reindexing the diagonal by coordinates -/

private def transposeSievePair {β ι:Type*} [Fintype β] [Fintype ι]
   [DecidableEq β] [DecidableEq ι] :
   (β → Finset ι × Finset ι) ≃ (ι → Finset β × Finset β) where
 toFun a i:=(Finset.univ.filter (λ p↦ i∈(a p).1),
   Finset.univ.filter (λ p↦ i∈(a p).2))
 invFun b p:=(Finset.univ.filter (λ i↦ p∈(b i).1),
   Finset.univ.filter (λ i↦ p∈(b i).2))
 left_inv a:=by
   funext p
   apply Prod.ext <;> ext i <;> simp
 right_inv a:=by
   funext i
   apply Prod.ext <;> ext p <;> simp

private noncomputable def diagCell {ι:Type*} [DecidableEq ι]
   (w:ℝ) (m:Option ι) (i:ι) (a b:Finset ι):ℝ:=
 if some i=m then
   (if i∈a then w else 1)*(if i∈b then w else 1)
 else if (i∈a ↔ i∈b) then (if i∈a then w else 1) else 0

private lemma sieveMask_mem {ι:Type*} [DecidableEq ι]
   (m:Option ι) (a:Finset ι) (i:ι) :
   i∈sieveMask m a ↔ some i≠m ∧ i∈a:=by
 cases m <;> simp [sieveMask]

private lemma diagonal_eq_cells {ι:Type*} [Fintype ι] [DecidableEq ι]
   (w:ℝ) (m:Option ι) (a b:Finset ι) :
   diagonal w m (a,b)=∏ i:ι,diagCell w m i a b:=by
 classical
 have he:sieveMask m a=sieveMask m b ↔
     ∀ i,some i≠m → (i∈a ↔ i∈b):=by
   rw [ext_iff]
   simp only [sieveMask_mem]
   constructor
   · intro h i hi
     simpa [hi] using h i
   · intro h i
     by_cases hi:some i=m
     · simp [hi]
     · simp [hi,h i hi]
 by_cases h:sieveMask m a=sieveMask m b
 · unfold diagonal
   rw [Q2 h]
   have d0:∀ i:ι,diagCell w m i a b =
       (if i∈a then w else 1)*(if some i=m ∧ i∈b then w else 1):=by
     intro i
     by_cases hi:some i=m
     · simp [diagCell,hi]
     · simp [diagCell,hi,(he.mp h) i hi]
   simp only [d0,prod_mul_distrib]
   rw [<- Zf,<- Zf]
   simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,prod_const]
   have b9:(Finset.univ.filter    (λ i:ι↦ some i=m ∧ i∈b)).card =
       b.card-(sieveMask m b).card:=by
     have b8:Finset.univ.filter (λ i:ι↦ some i=m ∧ i∈b) =
         b.filter (λ i↦ some i=m):=by ext i; simp [and_comm]
     rw [b8]
     have dv:b.filter (λ i↦ some i≠m)=sieveMask m b:=by
       ext i
       simp [sieveMask_mem,and_comm]
     have f5:=Finset.card_filter_add_card_filter_not
       (s:=b) (p:=fun i=>some i=m)
     rw [dv] at f5
     omega
   rw [b9,<- pow_add,<- h]
   have c2:(sieveMask m a).card≤ b.card:=h ▸ card_le_card (sieveMask_subset m b)
   congr 1
   omega
 · unfold diagonal
   rw [Qm h]
   obtain ⟨i,hn⟩:=Xj.mp (he.not.mp h)
   have hi:some i≠m:=fun hi=>hn (λ hh↦ (hh hi).elim)
   have b5:¬ (i∈a ↔ i∈b):=fun hh=>hn (λ _↦ hh)
   symm
   exact Zi (mem_univ i) (by simp [diagCell,hi,b5])

private noncomputable def coordDiag {β ι:Type*} [DecidableEq β] [DecidableEq ι]
   (w:β → ℝ) (m:Option ι) (i:ι) (st:Finset β × Finset β):ℝ:=
 if some i=m then (∏ p∈st.1,w p)*(∏ p∈st.2,w p)
 else if st.1=st.2 then ∏ p∈st.1,w p else 0

private lemma prod_diagonal_transpose {β ι:Type*} [Fintype β] [Fintype ι]
   [DecidableEq β] [DecidableEq ι] (w:β → ℝ) (m:Option ι)
   (a:β → Finset ι × Finset ι) :
   (∏ p:β,diagonal (w p) m (a p)) =
     ∏ i:ι,coordDiag w m i (transposeSievePair a i):=by
 classical
 have hc:(∏ p:β,diagonal (w p) m (a p)) =
     ∏ p:β,∏ i:ι,diagCell (w p) m i (a p).1 (a p).2:=by
   exact prod_congr rfl (λ p _↦ diagonal_eq_cells _ _ _ _)
 rw [hc,WA]
 refine prod_congr rfl (λ i _↦ ?_)
 let s:Finset β:=Finset.univ.filter (λ p↦ i∈(a p).1)
 let t:Finset β:=Finset.univ.filter (λ p↦ i∈(a p).2)
 change (∏ p:β,diagCell (w p) m i (a p).1 (a p).2) =
   coordDiag w m i (s,t)
 by_cases hi:some i=m
 · simp only [diagCell,coordDiag,Q2 hi,prod_mul_distrib]
   rw [<- Zf,<- Zf]
 · simp only [diagCell,coordDiag,Qm hi]
   have he:s=t ↔ ∀ p:β,i∈(a p).1 ↔ i∈(a p).2:=by
     rw [ext_iff]
     simp [s,t]
   by_cases h:s=t
   · rw [Q2 h]
     simp only [Q2 (he.mp h _)]
     rw [<- Zf]
   · rw [Qm h]
     obtain ⟨p,hp⟩:=Xj.mp (he.not.mp h)
     exact Zi (mem_univ p) (Qm hp)

private lemma sum_diagonal_transpose {β ι:Type*} [Fintype β] [Fintype ι]
   [DecidableEq β] [DecidableEq ι] (w:β → ℝ) (m:Option ι)
   (v:(ι → Finset β × Finset β) → ℝ) :
   (∑ a:β → Finset ι × Finset ι,v (transposeSievePair a)*∏ p:β,diagonal (w p) m (a p)) =
     ∑ b:ι → Finset β × Finset β,v b*∏ i:ι,coordDiag w m i (b i):=by
 apply sum_equiv transposeSievePair
 intro a
 rw [prod_diagonal_transpose]

/- ### Prime progression errors -/

private def residueRange (N q a:ℕ):Finset ℕ:=
 (Finset.range (N+1)).filter (λ n↦ n ≡ a [MOD q])

private lemma residueRange_card_bounds {N q a:ℕ} (hq:0 < q) :
   N/q≤(residueRange N q a).card ∧ (residueRange N q a).card≤ N/q+1:=by
 constructor
 · rw [<- card_range (N/q)]
   refine Finset.card_le_card_of_injOn (λ j↦ q*j+a % q) (λ j hj↦ ?_) ?_
   · change q*j+a % q∈residueRange N q a
     have s4:=Ql.mp hj
     have hm:=Wq a hq
     have e8:q*(j+1)≤ q*(N/q):=Zu q (by omega)
     have c2:=X3 N q
     refine Qc.mpr ⟨Ql.mpr ?_,?_⟩
     · rw [Nat.mul_succ] at e8
       omega
     · exact (Nat.modEq_modulus_mul_add_iff.mpr (Nat.mod_modEq _ _).symm).symm
   · intro i _ j _ h
     change q*i+a % q=q*j+a % q at h
     have e8:q*i=q*j:=by omega
     exact Z7 hq e8
 · rw [<- card_range (N/q+1)]
   refine Finset.card_le_card_of_injOn (λ n↦ n/q) (λ n hn↦ ?_) ?_
   · have d2:=Ql.mp (Qc.mp hn).1
     exact Ql.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
   · intro m hm n hn h
     change m/q=n/q at h
     have he:m % q=n % q:=
       (Qc.mp hm).2.trans (Qc.mp hn).2.symm
     rw [<- X3 m q,<- X3 n q,h,he]

private lemma residueRange_error {x:ℝ} (hx:0≤ x) {q a:ℕ} (hq:0 < q) :
   |((residueRange ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ)| ≤ 1:=by
 obtain ⟨hl,hu⟩:=residueRange_card_bounds (N:=⌊x⌋₊) (a:=a) hq
 have j6:0≤ x/(q:ℝ):=Q3 hx (Qf q)
 have hf:(⌊x⌋₊/q:ℕ)=⌊x/(q:ℝ)⌋₊:=(Nat.floor_div_natCast _ _).symm
 rw [hf] at hl hu
 have ui:(↑⌊x/(q:ℝ)⌋₊:ℝ)≤(residueRange ⌊x⌋₊ q a).card:=by exact_mod_cast hl
 have ug:((residueRange ⌊x⌋₊ q a).card:ℝ)≤↑⌊x/(q:ℝ)⌋₊+1:=by exact_mod_cast hu
 rw [Zk]
 constructor
 · linarith [Qy (x/(q:ℝ))]
 · linarith [Q6 j6]

private lemma residueInterval_error {x y:ℝ} (hx:0≤ x) (e4:x≤ y) {q a:ℕ} (hq:0 < q) :
   |(((finIoc ⌊x⌋₊ ⌊y⌋₊).filter (λ n↦ n ≡ a [MOD q])).card:ℝ) -
     (y-x)/(q:ℝ)| ≤ 2:=by
 have he:residueRange ⌊x⌋₊ q a ∪
     ((finIoc ⌊x⌋₊ ⌊y⌋₊).filter (λ n↦ n ≡ a [MOD q]))=residueRange ⌊y⌋₊ q a:=by
   ext n
   simp only [residueRange,mem_union,filter_mem,mem_range,mem_Ioc]
   have hh:=QR e4
   constructor
   · rintro (⟨h,hr⟩ | ⟨⟨_,h⟩,hr⟩)
     · exact ⟨by omega,hr⟩
     · exact ⟨by omega,hr⟩
   · rintro ⟨hn,hr⟩
     by_cases d2:n≤⌊x⌋₊
     · exact Or.inl ⟨by omega,hr⟩
     · exact Or.inr ⟨⟨by omega,by omega⟩,hr⟩
 have mf:Disjoint (residueRange ⌊x⌋₊ q a)
     ((finIoc ⌊x⌋₊ ⌊y⌋₊).filter (λ n↦ n ≡ a [MOD q])):=by
   refine QG.mpr (λ n hn d2↦ ?_)
   have hl:=Ql.mp (Qc.mp hn).1
   have hh:=(Finset.mem_Ioc.mp (Qc.mp d2).1).1
   omega
 have b8:=Xs mf
 rw [he] at b8
 have j1:=congrArg (λ n:ℕ↦ (n:ℝ)) b8
 push_cast at j1
 have d3:(((finIoc ⌊x⌋₊ ⌊y⌋₊).filter (λ n↦ n ≡ a [MOD q])).card:ℝ) -
     (y-x)/(q:ℝ) =
   (((residueRange ⌊y⌋₊ q a).card:ℝ)-y/(q:ℝ)) -
     (((residueRange ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ)):=by
   rw [sub_div]
   linarith only [j1]
 rw [d3]
 have d4:=ZM (((residueRange ⌊y⌋₊ q a).card:ℝ)-y/(q:ℝ)) 0
   (((residueRange ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ))
 simp only [sub_zero,zero_sub,abs_neg] at d4
 exact d4.trans (by
   have h:=add_le_add (residueRange_error (hx.trans e4) (a:=a) hq)
     (residueRange_error hx (a:=a) hq)
   norm_num at h ⊢
   exact h)

private noncomputable def thetaAP (x:ℝ) (q a:ℕ):ℝ:=
 ∑ p∈(Finset.range (⌊x⌋₊+1)).filter (λ p↦ p.Prime ∧ p ≡ a [MOD q]),rlog p

private noncomputable def apError (x:ℝ) (q a:ℕ):ℝ:=
 |thetaAP x q a-x/(q.totient:ℝ)|

private def coprimeResidues (q:ℕ):Finset ℕ:=
 (Finset.range (q+2)).filter (λ a↦ a.Coprime q)

private lemma coprimeResidues_nonempty (q:ℕ):(coprimeResidues q).Nonempty:=
 ⟨1,Qc.mpr ⟨Ql.mpr (by omega),Nat.coprime_one_left _⟩⟩

private noncomputable def maxAPError (x:ℝ) (q:ℕ):ℝ:=
 ((coprimeResidues q).image (apError x q)).max'
   ((coprimeResidues_nonempty q).image _)

private lemma exists_worst_progression_residue (x:ℝ) (q:ℕ) :
   ∃ a:ℕ,a.Coprime q ∧ maxAPError x q=apError x q a:=by
 have h:=Finset.max'_mem ((coprimeResidues q).image (apError x q))
   ((coprimeResidues_nonempty q).image _)
 obtain ⟨a,ha,he⟩:=Qo.mp h
 exact ⟨a,(Qc.mp ha).2,he.symm⟩

private lemma maxAPError_nonneg (x:ℝ) (q:ℕ):0≤ maxAPError x q:=by
 obtain ⟨a,-,ha⟩:=exists_worst_progression_residue x q
 exact ha ▸ Qg _

private lemma apError_le_worst {x:ℝ} {q a:ℕ} (hq:0 < q) (ha:a.Coprime q) :
   apError x q a≤ maxAPError x q:=by
 have a2:(a % q).Coprime q:=by
   change Nat.gcd (a % q) q=1
   rw [<- Nat.gcd_rec,Nat.gcd_comm]
   exact ha
 have gv:a % q∈coprimeResidues q:=
   Qc.mpr ⟨Ql.mpr ((Wq _ hq).trans (by omega)),a2⟩
 have he:apError x q (a % q)=apError x q a:=by
   unfold apError thetaAP
   have fs:((Finset.range (⌊x⌋₊+1)).filter (λ p↦ p.Prime ∧ p ≡ a % q [MOD q])) =
       (Finset.range (⌊x⌋₊+1)).filter (λ p↦ p.Prime ∧ p ≡ a [MOD q]):=by
     ext p
     simp only [filter_mem]
     change (_ ∧ _ ∧ p % q=(a % q) % q) ↔ (_ ∧ _ ∧ p % q=a % q)
     rw [Nat.mod_mod]
   rw [fs]
 rw [<- he]
 exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ gv)

private lemma apError_crude {x:ℝ} (hx:2≤ x) {q a:ℕ} (hq:0 < q)
   (w0:(q:ℝ)≤ x) :
   apError x q a≤(2*rlog x+1)*(x/(q.totient:ℝ)):=by
 have w2:(0:ℝ) < q:=Qj.mpr hq
 have hφ:(0:ℝ) < q.totient:=Qj.mpr (Qr.mpr hq)
 have a5:0≤ rlog x:=QM (by linarith)
 have d9:0≤ thetaAP x q a:=sum_nonneg (λ p _↦ log_natCast_nonneg p)
 have t5:=(Zk.mp (residueRange_error (by linarith:0≤ x) (a:=a) hq)).2
 have oe:((residueRange ⌊x⌋₊ q a).card:ℝ)≤2*(x/(q.totient:ℝ)):=by
   have h₁:1≤ x/(q:ℝ):=(le_div_iff₀ w2).mpr (by simpa using w0)
   have h₂:x/(q:ℝ)≤ x/(q.totient:ℝ):=
     Qt (by linarith) hφ (QD.mpr (Nat.totient_le q))
   linarith
 have ht:thetaAP x q a≤(2*(x/(q.totient:ℝ)))*rlog x:=by
   have b0:(Finset.range (⌊x⌋₊+1)).filter (λ p↦ p.Prime ∧ p ≡ a [MOD q]) ⊆
       residueRange ⌊x⌋₊ q a:=fun p hp=>
     Qc.mpr ⟨(Qc.mp hp).1,(Qc.mp hp).2.2⟩
   apply (sum_le_of_subset b0 (λ p _ _↦ log_natCast_nonneg p)).trans
   have f3:∀    p∈residueRange ⌊x⌋₊ q a,rlog p≤ rlog x:=by
     intro p hp
     by_cases j4:p=0
     · simpa [j4] using a5
     · have a6:=Ql.mp (Qc.mp hp).1
       exact Q1 (Qj.mpr (Qw j4))
         ((QD.mpr (Nat.le_of_lt_succ a6)).trans (Q6 (by linarith)))
   calc
     _≤∑ _p∈residueRange ⌊x⌋₊ q a,rlog x:=Qd f3
     _=((residueRange ⌊x⌋₊ q a).card:ℝ)*rlog x:=by simp [nsmul_eq_mul]
     _≤_:=Qb oe a5
 unfold apError
 rw [Zk]
 constructor <;> nlinarith only [d9,ht,Q3 (show 0≤ x by linarith) hφ.le,
   Qe (Q3 (show 0≤ x by linarith) hφ.le) a5]

private lemma maxAPError_crude {x:ℝ} (hx:2≤ x) {q:ℕ} (hq:0 < q)
   (w0:(q:ℝ)≤ x) :
   maxAPError x q≤(2*rlog x+1)*(x/(q.totient:ℝ)):=by
 obtain ⟨a,-,ha⟩:=exists_worst_progression_residue x q
 rw [ha]
 exact apError_crude hx hq w0

private def HasBombieriVinogradov:Prop:=
 ∀ A:ℝ,0 < A → ∃ B C:ℝ,∀ x:ℝ,2≤ x →
   ∀ a:ℕ → ℕ,(∀ q,(a q).Coprime q) →
     ∑ q∈finIcc 1 ⌊sqrt x/rlog x^B⌋₊,apError x q (a q)
      ≤ C*x/rlog x^A

private lemma sum_maxAPError {hbv:HasBombieriVinogradov} {A:ℝ} (hA:0 < A) :
   ∃ B C:ℝ,∀ x:ℝ,2≤ x → ∀ Q:ℕ,Q≤⌊sqrt x/rlog x^B⌋₊ →
     ∑ q∈finIcc 1 Q,maxAPError x q≤ C*x/rlog x^A:=by
 obtain ⟨B,C,h⟩:=hbv A hA
 refine ⟨B,C,λ x hx Q hQ↦ ?_⟩
 choose a ha he using (exists_worst_progression_residue x)
 have a8:=h x hx a ha
 calc
   _≤∑ q∈finIcc 1 ⌊sqrt x/rlog x^B⌋₊,maxAPError x q:=
     sum_le_of_subset
       (λ q hq↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq).1,(Finset.mem_Icc.mp hq).2.trans hQ⟩)
       (λ q _ _↦ maxAPError_nonneg x q)
   _≤_:=by simp_rw [he]; exact a8

private noncomputable def tupleBoxWeight {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (R:ℝ) (c:(ι → Fin L) → ℝ) (n:ι → ℕ):ℝ:=
 ∑ a:ι → Fin L,c a*∏ i:ι,(if n i∈logBox R (a i) then 1 else 0)

private lemma tupleBoxWeight_eq_sum_filter {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (R:ℝ) (c:(ι → Fin L) → ℝ) (n:ι → ℕ) :
   tupleBoxWeight R c n=∑ a∈Finset.univ.filter (λ a↦ ∀ i,n i∈logBox R (a i)),c a:=by
 classical
 unfold tupleBoxWeight
 rw [sum_filter]
 refine sum_eq rfl (λ a _↦ ?_)
 by_cases ha:∀ i,n i∈logBox R (a i)
 · simp [ha]
 · obtain ⟨i,hi⟩:=Xj.mp ha
   have he:(∏ j:ι,(if n j∈logBox R (a j) then (1:ℝ) else 0))=0:=
     Zi (mem_univ i) (Qm hi)
   rw [he,mul_zero]
   exact (Qm ha).symm

private lemma abs_tupleBoxWeight_le {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   {R:ℝ} (hR:1≤ R) (c:(ι → Fin L) → ℝ) {C:ℝ} (hC:0≤ C)
   (hc:∀ a,|c a| ≤ C) (n:ι → ℕ) :
   |tupleBoxWeight R c n| ≤ C:=by
 classical
 rw [tupleBoxWeight_eq_sum_filter]
 let S:Finset (ι → Fin L):=Finset.univ.filter (λ a↦ ∀ i,n i∈logBox R (a i))
 have b0:S.card≤1:=by
   apply Z4.mpr
   intro a ha b hb
   funext i
   by_contra hn
   exact QG.mp (logBox_disjoint hR hn) ((Qc.mp ha).2 i)
     ((Qc.mp hb).2 i)
 change |∑ a∈S,c a| ≤ C
 calc
   _≤∑ a∈S,|c a|:=Zh _ _
   _≤∑ _a∈S,C:=Qd (λ a _↦ hc a)
   _≤ C:=by
     rw [sum_const,nsmul_eq_mul]
     exact (Qb (by exact_mod_cast b0) hC).trans_eq (one_mul _)

private lemma tupleBoxWeight_support {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (hL:0 < L) {R:ℝ} (hR:1≤ R) (c:(ι → Fin L) → ℝ)
   (hc:∀ a,L < ∑ i,((a i).val+1) → c a=0) (n:ι → ℕ)
   (hn:R < ∏ i,(n i:ℝ)):tupleBoxWeight R c n=0:=by
 classical
 rw [tupleBoxWeight_eq_sum_filter]
 refine sum_eq_zero (λ a ha↦ ?_)
 apply hc
 by_contra! h
 exact (not_le_of_gt hn) (logBox_product_le hL hR h (Qc.mp ha).2)

private lemma integrate_two_product_weights {ι:Type*} [Fintype ι] [DecidableEq ι]
   {σ δ:Type*} [Fintype σ] [Fintype δ]
   (a b:(ι → σ) → ℝ) (f g:ι → σ → δ → ℝ) (K:ι → δ → ℝ) :
   ∑ z:ι → δ,
     (∑ x:ι → σ,a x*∏ i,f i (x i) (z i)) *
       (∑ y:ι → σ,b y*∏ i,g i (y i) (z i))*∏ i,K i (z i) =
     ∑ x:ι → σ,∑ y:ι → σ,a x*b y *
       ∏ i,∑ t:δ,f i (x i) t*g i (y i) t*K i t:=by
 calc
   _=∑ z:ι → δ,∑ x:ι → σ,∑ y:ι → σ,
       a x*b y*∏ i,(f i (x i) (z i)*g i (y i) (z i)*K i (z i)):=by
     refine sum_eq rfl (λ z _↦ ?_)
     rw [Z1,Z1]
     simp only [QC,Z1]
     refine sum_eq rfl (λ x _↦ sum_eq rfl (λ y _↦ ?_))
     simp only [prod_mul_distrib]
     ring
   _=_:=by
     rw [Ze]
     refine sum_eq rfl (λ x _↦ ?_)
     rw [Ze]
     refine sum_eq rfl (λ y _↦ ?_)
     rw [<- QC,<- Zb (λ i t↦ f i (x i) t*g i (y i) t*K i t)]

private noncomputable def boxMass {L:ℕ} (W:ℕ) (R:ℝ) (j:Fin L):ℝ:=
 ∑ n∈logBox R j,sqfreeTotient W n

private lemma sifted_box_mass {L W:ℕ} {R:ℝ} (hR:1≤ R) (j:Fin L) :
   (∑ s:Finset (siftPrimes W R),
     (if primeProd s∈logBox R j then 1 else 0)*primeWeight s) =
     boxMass W R j:=by
 simp only [ite_mul,one_mul,zero_mul]
 rw [<- sum_filter]
 exact sum_sifted_subsets_eq W R (logBox R j) (logBox_subset hR j)

private lemma coordDiag_box_integral {ι:Type*} [DecidableEq ι]
   {W L:ℕ} {R:ℝ} (hR:1≤ R) (m:Option ι) (i:ι) (a b:Fin L) :
   (∑ s:Finset (siftPrimes W R) × Finset (siftPrimes W R),
     (if primeProd s.1∈logBox R a then 1 else 0) *
       (if primeProd s.2∈logBox R b then 1 else 0) *
       coordDiag (λ p:siftPrimes W R↦ primeFactor p) m i s) =
     if some i=m then boxMass W R a*boxMass W R b
     else if a=b then boxMass W R a else 0:=by
 classical
 let T:=siftPrimes W R
 let f:Finset T → ℝ:=fun s=>if primeProd s∈logBox R a then 1 else 0
 let g:Finset T → ℝ:=fun s=>if primeProd s∈logBox R b then 1 else 0
 change (∑ s:Finset T × Finset T,f s.1*g s.2 *
   coordDiag (λ p:T↦ primeFactor p) m i s)=_
 rw [sum_prod_type]
 by_cases hi:some i=m
 · simp only [coordDiag,Q2 hi]
   have hp:∀ s t:Finset T,
       f s*g t*(primeWeight s*primeWeight t) =
       (f s*primeWeight s)*(g t*primeWeight t):=fun _ _=>by ring
   change (∑ s:Finset T,∑ t:Finset T,
     f s*g t*(primeWeight s*primeWeight t))=_
   simp_rw [hp]
   rw [<- sum_mul_sum,sifted_box_mass hR a,sifted_box_mass hR b]
 · simp only [coordDiag,Qm hi]
   have hs:∀ s:Finset T,
        (∑ t:Finset T,f s*g t*(if s=t then primeWeight s else 0)) =
          f s*g s*primeWeight s:=by
     intro s
     rw [sum_eq_single s]
     · rw [Q2 rfl]
     · intro t _ ht
       rw [Qm ht.symm,mul_zero]
     · simp
   change (∑ s:Finset T,∑ t:Finset T,
     f s*g t*(if s=t then primeWeight s else 0))=_
   simp_rw [hs]
   by_cases b5:a=b
   · subst b
     rw [Q2 rfl,<- sifted_box_mass hR a]
     refine sum_eq rfl (λ s _↦ ?_)
     change (if primeProd s∈logBox R a then (1:ℝ) else 0) *
         (if primeProd s∈logBox R a then (1:ℝ) else 0)*primeWeight s =
       (if primeProd s∈logBox R a then (1:ℝ) else 0)*primeWeight s
     split <;> simp
   · rw [Qm b5]
     refine sum_eq_zero (λ s _↦ ?_)
     by_cases ha:primeProd s∈logBox R a
     · have hb:primeProd s ∉ logBox R b:=fun hb=>
         QG.mp (logBox_disjoint hR b5) ha hb
       simp [f,g,ha,hb]
     · simp [f,g,ha]

private noncomputable def boxMoment {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (c:(ι → Fin L) → ℝ) (m:Option ι) (x:Fin L → ℝ):ℝ:=
 ∑ a:ι → Fin L,∑ b:ι → Fin L,c a*c b *
   ∏ i:ι,(if some i=m then x (a i)*x (b i) else if a i=b i then x (a i) else 0)

private lemma diagonal_eq_boxMoment {ι:Type*} [Fintype ι] [DecidableEq ι]
   {W L:ℕ} {R:ℝ} (hR:1≤ R) (c:(ι → Fin L) → ℝ) (m:Option ι) :
   (∑ z:siftPrimes W R → Finset ι × Finset ι,
     (let z':=transposeSievePair z
      tupleBoxWeight R c (λ i↦ primeProd (z' i).1) *
      tupleBoxWeight R c (λ i↦ primeProd (z' i).2)) *
        ∏ p:siftPrimes W R,diagonal (primeFactor p) m (z p)) =
     boxMoment c m (boxMass W R):=by
 rw [sum_diagonal_transpose (v:=fun z=>
   tupleBoxWeight R c (λ i↦ primeProd (z i).1) *
   tupleBoxWeight R c (λ i↦ primeProd (z i).2))]
 unfold tupleBoxWeight boxMoment
 let T:=siftPrimes W R
 rw [integrate_two_product_weights c c
   (λ _ j (s:Finset T × Finset T)↦ if primeProd s.1∈logBox R j then 1 else 0)
   (λ _ j (s:Finset T × Finset T)↦ if primeProd s.2∈logBox R j then 1 else 0)
   (λ i↦ coordDiag (λ p:T↦ primeFactor p) m i)]
 refine sum_eq rfl (λ a _↦ sum_eq rfl (λ b _↦ ?_))
 congr 1
 exact prod_congr rfl (λ i _↦ coordDiag_box_integral hR m i (a i) (b i))

private lemma modEq_prod_iff {ι:Type*} [DecidableEq ι] (S:Finset ι) (q:ι → ℕ)
   (a2:Set.Pairwise (S:Set ι) (λ i j↦ (q i).Coprime (q j))) (a b:ℕ) :
   a ≡ b [MOD ∏ i∈S,q i] ↔ ∀ i∈S,a ≡ b [MOD q i]:=by
 induction S using Finset.induction with
 | empty=>simp [Nat.ModEq,Nat.mod_one]
 | insert i S hi ih=>
   have b0:Set.Pairwise (S:Set ι) (λ i j↦ (q i).Coprime (q j)):=
     a2.mono (Finset.coe_subset.mpr (Finset.subset_insert i S))
   have gq:(q    i).Coprime (∏ j∈S,q j):=
     ZO                     (λ   j hj↦ a2 (Zt              i S)
       (Zc                       hj) (by
         intro h
         exact hi (h ▸ hj)))
   rw [prod_insert hi,<- Nat.modEq_and_modEq_iff_modEq_mul gq,ih b0]
   simp

private lemma exists_sieve_residue {W ν:ℕ} (hW:0 < W) (S:Finset ℕ)
   (hp:∀ p∈S,p.Prime) (g2:∀ p∈S,¬ p∣W) (a:ℕ → ℕ) :
   ∃ z:ℕ,(∀ n,n ≡ z [MOD W*(∏ p∈S,p)] ↔
     n ≡ ν [MOD W] ∧ ∀ p∈S,p∣n+a p):=by
 classical
 let L:=insert 0 S
 let q:ℕ → ℕ:=fun p=>if p=0 then W else p
 let r:ℕ → ℕ:=fun p=>if p=0 then ν else p*(a p+1)-a p
 have a9:0 ∉ S:=fun h=>(hp 0 h).ne_zero rfl
 have hq:∀ p∈L,q p≠0:=by
   intro p h
   rcases Zn.mp h with (rfl | h)
   · simpa [q] using hW.ne'
   · have j4:=(hp p h).ne_zero
     simpa [q,j4] using j4
 have a2:Set.Pairwise   (L:Set ℕ) (λ p s↦ (q p).Coprime (q s)):=by
   intro p ox s oh c1
   rcases Zn.mp ox with (rfl | k9) <;>
     rcases Zn.mp oh with (rfl | v5)
   · exact (c1 rfl).elim
   · simpa [q,(hp s v5).ne_zero] using ((hp s v5).coprime_iff_not_dvd.mpr (g2 s v5)).symm
   · simpa [q,(hp p k9).ne_zero] using (hp p k9).coprime_iff_not_dvd.mpr (g2 p k9)
   · simpa [q,(hp p k9).ne_zero,(hp s v5).ne_zero] using
       (Xc (hp p k9) (hp s v5)).mpr c1
 let z:=Nat.chineseRemainderOfFinset r q L hq a2
 refine ⟨z,λ n↦ ?_⟩
 have b2:∏ p∈L,q p=W*(∏ p∈S,p):=by
   rw [show L=insert 0 S from rfl,prod_insert a9]
   simp only [q,Q2 rfl]
   congr 1
   exact prod_congr rfl (λ p h↦ Qm (hp p h).ne_zero)
 rw [<- b2,modEq_prod_iff L q a2]
 have d0:(∀ p∈L,n ≡ (z:ℕ) [MOD q p]) ↔ ∀ p∈L,n ≡ r p [MOD q p]:=
   ⟨λ h p hp↦ (h p hp).trans (z.2 p hp),λ h p hp↦ (h p hp).trans (z.2 p hp).symm⟩
 rw [d0]
 have i9:∀ p∈S,(n ≡ r p [MOD q p]) ↔ p∣n+a p:=by
   intro p k9
   have pp:=hp p k9
   have c2:a p≤ p*(a p+1):=by
     have:=XR (a p+1) pp.one_le
     omega
   have c8:p∣r p+a p:=by
     rw [show r p=p*(a p+1)-a p from Qm pp.ne_zero,Nat.sub_add_cancel c2]
     exact dvd_mul_right _ _
   have hz:=Nat.modEq_zero_iff_dvd.mpr c8
   change (n ≡ r p [MOD if p=0 then W else p]) ↔ _
   rw [Qm pp.ne_zero,<- Nat.modEq_zero_iff_dvd]
   exact ⟨λ h↦ (h.add_right _).trans hz,
     λ h↦ Xw _ (h.trans hz.symm)⟩
 constructor
 · intro h
   refine ⟨?_,λ p hp↦ (i9 p hp).mp (h p (Zc hp))⟩
   simpa [q,r] using h 0 (Zt _ _)
 · rintro ⟨hn,hs⟩ p hp
   rcases Zn.mp hp with (rfl | hp)
   · simpa [q,r] using hn
   · exact (i9 p hp).mpr (hs p hp)

private lemma sieve_residue_shift_coprime {W ν:ℕ} (S:Finset ℕ)
   (hp:∀ p∈S,p.Prime) (hn:∀ p∈S,¬ p∣W) (a:ℕ → ℕ)
   {z c:ℕ} (hz:z ≡ ν [MOD W] ∧ ∀ p∈S,p∣z+a p)
   (hc:(ν+c).Coprime W)
   (b1:∀ p∈S,a p % p≠c % p) :
   (z+c).Coprime (W*∏ p∈S,p):=by
 apply (Nat.coprime_mul_iff_right).mpr
 constructor
 · by_contra h
   obtain ⟨p,n2,dz,q7⟩:=Xr.mp h
   have e9:=((hz.1.of_dvd q7).add_right c).symm.trans (Nat.modEq_zero_iff_dvd.mpr dz)
   exact n2.not_dvd_one (Nat.dvd_gcd (Nat.modEq_zero_iff_dvd.mp e9) q7 |>.trans (by
     rw [hc.gcd_eq_one]))
 · apply ZO
   intro p cv
   rw [Nat.coprime_comm,(hp p cv).coprime_iff_not_dvd]
   intro dz
   have h₁:=Nat.modEq_zero_iff_dvd.mpr (hz.2 p cv)
   have h₂:=Nat.modEq_zero_iff_dvd.mpr dz
   exact b1 p cv (Z0 z (h₁.trans h₂.symm))

private lemma thetaAP_interval {x y:ℝ} (hx:0≤ x) (e4:x≤ y)
   (q a c:ℕ) :
   (∑ n∈(finIoc ⌊x⌋₊ ⌊y⌋₊).filter (λ n↦ n ≡ a [MOD q]),primeLog (n+c)) =
     thetaAP (y+c) q (a+c)-thetaAP (x+c) q (a+c):=by
 classical
 let P:ℕ → Prop:=fun p=>p.Prime ∧ p ≡ a+c [MOD q]
 let I:=(finIoc (⌊x⌋₊+c) (⌊y⌋₊+c)).filter P
 let S:=((finIoc ⌊x⌋₊ ⌊y⌋₊).filter (λ n↦ n ≡ a [MOD q])).filter
   (λ n↦ (n+c).Prime)
 have he:(∑ n∈(finIoc ⌊x⌋₊ ⌊y⌋₊).filter (λ n↦ n ≡ a [MOD q]),primeLog (n+c)) =
     ∑ n∈S,rlog ((n+c:ℕ):ℝ):=by simp only [S,sum_filter,primeLog]
 rw [he]
 have mj:(∑   n∈S,rlog ((n+c:ℕ):ℝ))=∑ p∈I,rlog p:=by
   refine W9 (λ n↦ n+c) (λ p↦ p-c) ?_ ?_ ?_ ?_ ?_
   · intro n hn
     rcases Qc.mp hn with ⟨hn,a1⟩
     rcases Qc.mp hn with ⟨hn,ha⟩
     rcases Finset.mem_Ioc.mp hn with ⟨hl,hu⟩
     exact Qc.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,
       a1,ha.add_right c⟩
   · intro p hp
     obtain ⟨hi,a1,ha⟩:=Qc.mp hp
     obtain ⟨hl,hu⟩:=Finset.mem_Ioc.mp hi
     have jd:p-c+c=p:=by omega
     have e9:p-c ≡ a [MOD q]:=Xw c (jd.symm ▸ ha)
     exact Qc.mpr ⟨Qc.mpr
       ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,e9⟩,jd.symm ▸ a1⟩
   · intro n _
     omega
   · intro p hp
     have hl:=(Finset.mem_Ioc.mp (Qc.mp hp).1).1
     omega
   · intro _ _
     rfl
 rw [mj,thetaAP,thetaAP,Nat.floor_add_natCast hx,
   Nat.floor_add_natCast (hx.trans e4)]
 let B:=(Finset.range (⌊x⌋₊+c+1)).filter P
 let A:=(Finset.range (⌊y⌋₊+c+1)).filter P
 change _=(∑ p∈A,rlog p)-∑ p∈B,rlog p
 have ud:=QR e4
 have hu:B ∪ I=A:=by
   ext n
   simp only [B,I,A,mem_union,filter_mem,mem_range,mem_Ioc]
   constructor
   · rintro (⟨hl,hp⟩ | ⟨⟨_,hr⟩,hp⟩)
     · exact ⟨by omega,hp⟩
     · exact ⟨by omega,hp⟩
   · rintro ⟨hh,hp⟩
     by_cases h:n≤⌊x⌋₊+c
     · exact Or.inl ⟨by omega,hp⟩
     · exact Or.inr ⟨⟨by omega,by omega⟩,hp⟩
 have hd:Disjoint B I:=by
   apply QG.mpr
   intro p hp a6
   have hl:=Ql.mp (Qc.mp hp).1
   have hr:=(Finset.mem_Ioc.mp (Qc.mp a6).1).1
   omega
 rw [<- hu,W8 hd,add_sub_cancel_left]

private lemma primeResidueInterval_error {x y:ℝ} (hx:0≤ x) (e4:x≤ y)
   {q a c:ℕ} (hq:0 < q) (ha:(a+c).Coprime q) :
   |(∑ n∈(finIoc ⌊x⌋₊ ⌊y⌋₊).filter (λ n↦ n ≡ a [MOD q]),primeLog (n+c)) -
     (y-x)/(q.totient:ℝ)| ≤
     maxAPError (y+c) q+maxAPError (x+c) q:=by
 rw [thetaAP_interval hx e4]
 have he:thetaAP (y+c) q (a+c)-thetaAP (x+c) q (a+c) -
     (y-x)/(q.totient:ℝ) =
   (thetaAP (y+c) q (a+c)-(y+c)/(q.totient:ℝ)) -
   (thetaAP (x+c) q (a+c)-(x+c)/(q.totient:ℝ)):=by
   rw [sub_div,add_div,add_div]
   ring
 rw [he]
 have d4:=ZM
   (thetaAP (y+c) q (a+c)-(y+c)/(q.totient:ℝ)) 0
   (thetaAP (x+c) q (a+c)-(x+c)/(q.totient:ℝ))
 simp only [sub_zero,zero_sub,abs_neg] at d4
 exact d4.trans (add_le_add (apError_le_worst hq ha) (apError_le_worst hq ha))

/- ### Expanding the sieve weights into congruence conditions -/

private lemma card_le_one_cases {ι:Type*} [DecidableEq ι] {s:Finset ι} (h:s.card≤1) :
   s=∅ ∨ ∃ i,s={i}:=by
 rcases s.eq_empty_or_nonempty with he | ⟨i,hi⟩
 · exact Or.inl he
 · exact Or.inr ⟨i,Finset.Subset.antisymm (λ j hj↦ XW.mpr
     (Z4.mp h j hj i hi)) (Xy.mpr hi)⟩

private noncomputable def localCoeff {ι:Type*} [DecidableEq ι]
   (p:ℝ) (r d:Finset ι):ℝ:=
 if r.card≤1 ∧ d ⊆ r then ((p-1)⁻¹)^r.card*(-p)^d.card else 0

private noncomputable def pairMean {ι:Type*} [DecidableEq ι]
   (p:ℝ) (m:Option ι) (d e:Finset ι):ℝ:=
 if d ∪ e=∅ then 1
 else if (d ∪ e).card=1 ∧ sieveMask m (d ∪ e)=d ∪ e
   then (m.elim p (λ _↦ p-1))⁻¹ else 0

private lemma localCoeff_empty {ι:Type*} [Fintype ι] [DecidableEq ι]
   (p:ℝ) (f:Finset ι → ℝ) :
   (∑ d:Finset ι,localCoeff p ∅ d*f d)=f ∅:=by
 rw [sum_eq_single ∅]
 · simp [localCoeff]
 · intro d _ hd
   have hn:¬d ⊆ ∅:=fun h=>hd (Wj.mp h)
   simp [localCoeff,hn]
 · simp

private lemma localCoeff_singleton {ι:Type*} [Fintype ι] [DecidableEq ι]
   (p:ℝ) (i:ι) (f:Finset ι → ℝ) :
   (∑ d:Finset ι,localCoeff p {i} d*f d)=(p-1)⁻¹*(f ∅-p*f {i}):=by
 classical
 rw [<- sum_subset (s₁:=(Finset.univ.filter (λ d:Finset ι↦ d ⊆ {i})))
   (QU _ _)]
 · have he:(Finset.univ.filter (λ d:Finset ι↦ d ⊆ {i}))={∅,{i}}:=by
     ext d
     simp only [filter_mem,mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
     constructor
     · intro hd
       by_cases hi:i∈d
       · exact Or.inr (Finset.Subset.antisymm hd (Xy.mpr hi))
       · exact Or.inl (Finset.eq_empty_iff_forall_notMem.mpr
           (λ j hj↦ hi ((XW.mp (hd hj)) ▸ hj)))
     · rintro (rfl | rfl) <;> simp
   rw [he,Xx (by simp),Xk]
   simp [localCoeff]
   ring
 · intro d _ hd
   have hn:¬ d ⊆ {i}:=fun h=>hd (Qc.mpr ⟨mem_univ _,h⟩)
   simp [localCoeff,hn]

private lemma sieveMask_singleton {ι:Type*} [DecidableEq ι] (m:Option ι) (i:ι) :
   sieveMask m {i}=if some i=m then ∅ else {i}:=by
 by_cases h:some i=m
 · subst m
   simp [sieveMask]
 · cases m with
   | none=>simp [sieveMask]
   | some j=>
     rw [Qm h]
     ext a
     have e0:i≠j:=fun he=>h (congrArg some he)
     simp [sieveMask,Finset.mem_erase,Finset.mem_singleton,and_iff_right_of_imp
       (λ ha:a=i↦ ha ▸ e0)]

private lemma pairMean_empty {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι) :
   pairMean p m (∅:Finset ι) ∅=1:=by simp [pairMean]

private lemma pairMean_union_singleton {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι)
   {d e:Finset ι} {i:ι} (h:d ∪ e={i}) :
   pairMean p m d e=if some i=m then 0 else (m.elim p (λ _↦ p-1))⁻¹:=by
 unfold pairMean
 rw [h,sieveMask_singleton]
 by_cases hi:some i=m <;> simp [hi]

private lemma pairMean_two {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι)
   {i j:ι} (e0:i≠j) :
   pairMean p m {i} {j}=0:=by
 have o9:({i} ∪ {j}:Finset ι).card=2:=by
   rw [Finset.singleton_union,Finset.card_insert_of_notMem (by simpa using e0)]
   simp
 have he:({i} ∪ {j}:Finset ι)≠∅:=fun h=>by simp [h] at o9
 unfold pairMean
 rw [Qm he,Qm (λ h↦ by have:=h.1; omega)]

private lemma local_kernel_as_coefficient_sum {ι:Type*} [Fintype ι] [DecidableEq ι]
   (p:ℝ) (m:Option ι) (a b:Finset ι) :
   (∑ d:Finset ι,∑ e:Finset ι,localCoeff p a d*localCoeff p b e *
     pairMean p m d e)=sieveKernel p m (a,b):=by
 classical
 by_cases ha:a.card≤1
 · by_cases hb:b.card≤1
   · let q:=m.elim p (λ _↦ p-1)
     let M:=pairMean p m
     let C:=localCoeff (ι:=ι) p
     have a8:(∑ d:Finset ι,∑ e:Finset ι,C a d*C b e*M d e) =
         ∑ d:Finset ι,C a d*(∑ e:Finset ι,C b e*M d e):=by
       refine sum_eq rfl (λ d _↦ ?_)
       simp only [QC,mul_assoc]
     change (∑ d:Finset ι,∑ e:Finset ι,C a d*C b e*M d e)=_
     rw [a8]
     rcases card_le_one_cases ha with (rfl | ⟨i,rfl⟩) <;>
       rcases card_le_one_cases hb with (rfl | ⟨j,rfl⟩)
     · cases m <;> simp [C,M,localCoeff_empty,pairMean_empty,sieveKernel,sieveMask]
     · dsimp only [C,M]
       rw [localCoeff_empty,localCoeff_singleton,pairMean_empty,
         pairMean_union_singleton p m (by simp:(∅:Finset ι) ∪ {j}={j})]
       by_cases h:some j=m <;>
         simp [sieveKernel,sieveMask_singleton,h,show sieveMask m (∅:Finset ι)=∅ by cases m <;> simp [sieveMask],
           div_eq_mul_inv] <;> ring_nf <;> simp
     · dsimp only [C,M]
       rw [localCoeff_singleton]
       simp_rw [localCoeff_empty]
       rw [pairMean_empty,pairMean_union_singleton p m (by simp:({i}:Finset ι) ∪ ∅={i})]
       by_cases h:some i=m <;>
         simp [sieveKernel,sieveMask_singleton,h,show sieveMask m (∅:Finset ι)=∅ by cases m <;> simp [sieveMask],
           div_eq_mul_inv] <;> ring_nf <;> simp
     · dsimp only [C,M]
       rw [localCoeff_singleton]
       simp_rw [localCoeff_singleton]
       rw [pairMean_empty,
         pairMean_union_singleton p m (by simp:(∅:Finset ι) ∪ {j}={j}),
         pairMean_union_singleton p m (by simp:({i}:Finset ι) ∪ ∅={i})]
       by_cases e0:i=j
       · subst j
         rw [pairMean_union_singleton p m (by simp:({i}:Finset ι) ∪ {i}={i})]
         by_cases hi:some i=m <;>
           simp [sieveKernel,sieveMask_singleton,hi,div_eq_mul_inv,pow_succ] <;> ring
       · rw [pairMean_two p m e0]
         by_cases hi:some i=m <;> by_cases hj:some j=m
         · exact (e0 (Option.some.inj (hi.trans hj.symm))).elim
         all_goals simp [sieveKernel,sieveMask_singleton,hi,hj,Ne.symm e0,Finset.inter_singleton,
           div_eq_mul_inv,pow_succ] <;> ring
   · simp [localCoeff,sieveKernel,hb]
 · simp [localCoeff,sieveKernel,ha]

private noncomputable def expandedWeight {β ι:Type*} [Fintype β] [DecidableEq β]
   [Fintype ι] [DecidableEq ι] (p:β → ℝ) (y:(β → Finset ι) → ℝ)
   (d:β → Finset ι):ℝ:=
 ∑ r:β → Finset ι,y r*∏ j:β,localCoeff (p j) (r j) (d j)

private def sievePairEquiv (β ι:Type*) :
   ((β → Finset ι) × (β → Finset ι)) ≃ (β → Finset ι × Finset ι) where
 toFun d j:=(d.1 j,d.2 j)
 invFun z:=(λ j↦ (z j).1,λ j↦ (z j).2)
 left_inv d:=Prod.ext rfl rfl
 right_inv z:=funext (λ _↦ Prod.eta _)

private lemma expanded_modelMoment_eq_kernel {β ι:Type*} [Fintype β] [DecidableEq β]
   [Fintype ι] [DecidableEq ι] (p:β → ℝ) (y:(β → Finset ι) → ℝ) (m:Option ι) :
   (∑ d:β → Finset ι,∑ e:β → Finset ι,
     expandedWeight p y d*expandedWeight p y e *
       ∏ j:β,pairMean (p j) m (d j) (e j)) =
     ∑ a:β → Finset ι × Finset ι,y (λ j↦ (a j).1)*y (λ j↦ (a j).2) *
       ∏ j:β,sieveKernel (p j) m (a j):=by
 classical
 rw [<- Ws (λ (d e:β → Finset ι)↦
   expandedWeight p y d*expandedWeight p y e *
     ∏ j:β,pairMean (p j) m (d j) (e j))]
 calc
   (∑ d:(β → Finset ι) × (β → Finset ι),expandedWeight p y d.1 *
     expandedWeight p y d.2*∏ j:β,pairMean (p j) m (d.1 j) (d.2 j)) =
       ∑ z:β → Finset ι × Finset ι,
         expandedWeight p y (λ j↦ (z j).1)*expandedWeight p y (λ j↦ (z j).2) *
           ∏ j:β,pairMean (p j) m (z j).1 (z j).2:=by
     exact sum_equiv (sievePairEquiv β ι) _ _ (λ _↦ rfl)
   _=∑ r:β → Finset ι,∑ s:β → Finset ι,y r*y s *
       ∏ j:β,sieveKernel (p j) m (r j,s j):=by
     unfold expandedWeight
     rw [integrate_two_product_weights y y
       (λ j r (z:Finset ι × Finset ι)↦ localCoeff (p j) r z.1)
       (λ j s (z:Finset ι × Finset ι)↦ localCoeff (p j) s z.2)
       (λ j z↦ pairMean (p j) m z.1 z.2)]
     refine sum_eq rfl (λ r _↦ sum_eq rfl (λ s _↦ ?_))
     congr 1
     refine prod_congr rfl (λ j _↦ ?_)
     rw [sum_prod_type]
     exact local_kernel_as_coefficient_sum (p j) m (r j) (s j)
   _=_:=by
     rw [<- Ws (λ (r s:β → Finset ι)↦
       y r*y s*∏ j:β,sieveKernel (p j) m (r j,s j))]
     exact sum_equiv (sievePairEquiv β ι) _ _ (λ _↦ rfl)

private def transposeSieveSets {β ι:Type*} [Fintype β] [DecidableEq ι]
   (a:β → Finset ι) (i:ι):Finset β:=
 Finset.univ.filter (λ p↦ i∈a p)

private def selectedPrimes {T:Finset ℕ} {ι:Type*} [DecidableEq ι]
   (a:T → Finset ι):Finset T:=
 Finset.univ.filter (λ p↦ a p≠∅)

private lemma primeProd_mono {T:Finset ℕ}
   (hT:∀ p∈T,0 < p) {s t:Finset T} (v4:s ⊆ t) :
   primeProd s≤ primeProd t:=
 Finset.prod_le_prod_of_subset_of_one_le' v4 (λ p _ _↦ hT p p.2)

private lemma selectedPrimes_le_product {ι:Type*} [Fintype ι] [DecidableEq ι]
   {T:Finset ℕ} (hT:∀ p∈T,0 < p) (a:T → Finset ι) :
   primeProd (selectedPrimes a) ≤
     ∏ i:ι,primeProd (transposeSieveSets a i):=by
 classical
 unfold primeProd selectedPrimes transposeSieveSets
 simp only [Zf]
 rw [WA]
 refine Finset.prod_le_prod' (λ p _↦ ?_)
 rw [<- Zf,Finset.filter_mem_eq_inter,Finset.univ_inter,prod_const]
 by_cases h:a p=∅
 · simp [h]
 · rw [Q2 h]
   have hc:1≤(a p).card:=ZS.mpr (QH.mpr h)
   exact (pow_one (p:ℕ)).symm.trans_le
     (XQ (hT p p.2) hc)

private noncomputable def boxArrayWeight {T:Finset ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
   {L:ℕ} (R:ℝ) (c:(ι → Fin L) → ℝ) (a:T → Finset ι):ℝ:=
 tupleBoxWeight R c (λ i↦ primeProd (transposeSieveSets a i))

private lemma boxArrayWeight_support {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀ p∈T,0 < p) {L:ℕ} (hL:0 < L) {R:ℝ} (hR:1≤ R)
   (c:(ι → Fin L) → ℝ) (hc:∀ a,L < ∑ i,((a i).val+1) → c a=0)
   {r:T → Finset ι} (hr:boxArrayWeight R c r≠0) :
   (primeProd (selectedPrimes r):ℝ)≤ R:=by
 by_contra! h
 apply hr
 unfold boxArrayWeight
 apply tupleBoxWeight_support hL hR c hc
 apply h.trans_le
 rw [<- cast_prod]
 exact_mod_cast selectedPrimes_le_product hT r

private lemma expandedWeight_support {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀ p∈T,0 < p) (y:(T → Finset ι) → ℝ) (R:ℝ)
   (hy:∀ r,y r≠0 → (primeProd (selectedPrimes r):ℝ)≤ R)
   {d:T → Finset ι} (hd:expandedWeight (λ p:T↦ (p:ℕ)) y d≠0) :
   (∀ p,(d p).card≤1) ∧ (primeProd (selectedPrimes d):ℝ)≤ R:=by
 classical
 obtain ⟨r,hr⟩:∃ r:T → Finset ι,y r*∏ p:T,
     localCoeff (p:ℕ) (r p) (d p)≠0:=by
   by_contra! hh
   exact hd (sum_eq_zero (λ r _↦ hh r))
 have cn:∀ p:T,(r p).card≤1 ∧ d p ⊆ r p:=by
   intro p
   by_contra h
   have a9:localCoeff (p:ℕ) (r p) (d p)=0:=Qm h
   exact hr (by rw [Zi (mem_univ p) a9,mul_zero])
 have oj:y r≠0:=fun h=>hr (by rw [h,zero_mul])
 have b0:selectedPrimes d ⊆ selectedPrimes r:=by
   intro p hp
   have n6:=(Qc.mp hp).2
   apply Qc.mpr
   refine ⟨mem_univ _,λ he↦ ?_⟩
   exact n6 (Wj.mp (he ▸ (cn p).2))
 exact ⟨λ p↦ (card_le_card (cn p).2).trans (cn p).1,
   (QD.mpr (primeProd_mono hT b0)).trans (hy r oj)⟩

private noncomputable def boxScale (W L:ℕ) (R:ℝ):ℝ:=
 ((W.totient:ℝ)/(W:ℝ))*rlog R/(L:ℝ)

private lemma boxScale_pos {W L:ℕ} (hW:0 < W) (hL:0 < L) {R:ℝ} (hR:1 < R) :
   0 < boxScale W L R:=
 div_pos (mul_pos (div_pos (Qj.mpr (Qr.mpr hW)) (Qj.mpr hW))
   (log_pos hR)) (Qj.mpr hL)

private lemma tendsto_boxScale_atTop {W L:ℕ} (hW:0 < W) (hL:0 < L) :
   Tendsto (boxScale W L) atTop atTop:=by
 have hρ:(0:ℝ) < W.totient/(W:ℝ):=
   div_pos (Qj.mpr (Qr.mpr hW)) (Qj.mpr hW)
 have ht:=Real.tendsto_log_atTop.const_mul_atTop hρ
 exact ht.atTop_div_const (Qj.mpr hL)

private lemma tendsto_boxMass_div_scale {W L:ℕ} (hW:0 < W) (j:Fin L) :
   Tendsto (λ R:ℝ↦ boxMass W R j/boxScale W L R) atTop (𝓝 1):=by
 obtain ⟨C,_,hC⟩:=logBox_mass_asymp hW
 have hL:0 < L:=Xg j.isLt
 have u5:∀ᶠ R:ℝ in atTop,|boxMass W R j-boxScale W L R| ≤ C:=by
   filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
   exact hC R hR j
 have ht:Tendsto (λ R:ℝ↦
     (boxMass W R j-boxScale W L R)/boxScale W L R) atTop (𝓝 0):=
   tendsto_bdd_div_atTop_nhds_zero
     (u5.mono (λ t h↦ (Zk.mp h).1))
     (u5.mono (λ t h↦ (Zk.mp h).2))
     (tendsto_boxScale_atTop hW hL)
 have p2:=ht.add (Zg (x:=(1:ℝ)) (f:=(atTop:Filter ℝ)))
 have he:(λ R:ℝ↦ (boxMass W R j-boxScale W L R)/boxScale W L R+1)
     =ᶠ[atTop] (λ R:ℝ↦ boxMass W R j/boxScale W L R):=by
   filter_upwards [eventually_gt_atTop (1:ℝ)] with R hR
   rw [sub_div,div_self (boxScale_pos hW hL hR).ne',sub_add_cancel]
 simpa only [zero_add] using p2.congr' he

private def sieveDegree {ι:Type*} [Fintype ι] (m:Option ι):ℕ:=
 Fintype.card ι+m.elim 0 (λ _↦ 1)

private lemma boxMoment_scale {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (c:(ι → Fin L) → ℝ) (m:Option ι) (u:ℝ) (x:Fin L → ℝ) :
   boxMoment c m (λ j↦ u*x j) =
     u^sieveDegree m*boxMoment c m x:=by
 classical
 have b2:(∏    i:ι,u*(if some i=m then u else 1))=u^sieveDegree m:=by
   rw [prod_mul_distrib,prod_const,card_univ]
   cases m with
   | none=>simp [sieveDegree]
   | some j=>
     rw [show (∏ i:ι,if some i=some j then u else 1)=u by
       rw [Finset.prod_eq_single j]
       · simp
       · intro i _ h
         simp [h]
       · simp]
     simp [sieveDegree,pow_succ]
 unfold boxMoment
 simp only [QC]
 refine sum_eq rfl (λ a _↦ sum_eq rfl (λ b _↦ ?_))
 have d0:∀     i:ι,
     (if some i=m then (u*x (a i))*(u*x (b i))
       else if a i=b i then u*x (a i) else 0) =
     (u*(if some i=m then u else 1)) *
       (if some i=m then x (a i)*x (b i) else if a i=b i then x (a i) else 0):=by
   intro i
   by_cases hi:some i=m
   · simp only [hi,if_true]
     ring
   · by_cases b5:a i=b i <;> simp [hi,b5]
 simp only [d0,prod_mul_distrib,b2]
 ring

private lemma tendsto_normalized_boxMoment {ι:Type*} [Fintype ι] [DecidableEq ι]
   {W L:ℕ} (hW:0 < W) (c:(ι → Fin L) → ℝ) (m:Option ι) :
   Tendsto (λ R:ℝ↦ boxMoment c m (λ j↦ boxMass W R j/boxScale W L R))
     atTop (𝓝 (boxMoment c m (λ _↦ 1))):=by
 unfold boxMoment
 apply tendsto_finsetSum _ (λ a _↦ ?_)
 apply tendsto_finsetSum _ (λ b _↦ ?_)
 apply Tendsto.const_mul
 apply tendsto_finsetProd _ (λ i _↦ ?_)
 have h₁:=tendsto_boxMass_div_scale hW (a i)
 have h₂:=tendsto_boxMass_div_scale hW (b i)
 by_cases hi:some i=m
 · simpa only [hi,if_true] using h₁.mul h₂
 · by_cases b5:a i=b i
   · simpa only [hi,if_false,b5,if_true] using h₁
   · simpa only [hi,if_false,b5] using
       (Zg (x:=(0:ℝ)) (f:=(atTop:Filter ℝ)))

private lemma boxMoment_one_none {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (c:(ι → Fin L) → ℝ) :
   boxMoment c (none:Option ι) (λ _↦ 1)=∑ a:ι → Fin L,(c a)^2:=by
 classical
 unfold boxMoment
 simp only [Option.some_ne_none,if_false]
 refine sum_eq rfl (λ a _↦ ?_)
 rw [sum_eq_single a]
 · simp [pow_two]
 · intro b _ hb
   have c1:¬ ∀ i,a i=b i:=fun h=>hb (funext h).symm
   obtain ⟨i,hi⟩:=Xj.mp c1
   rw [Zi (mem_univ i) (Qm hi),mul_zero]
 · simp

private lemma sum_agree_off_coordinate {ι σ:Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
   (a:ι → σ) (m:ι) (c:(ι → σ) → ℝ) :
   (∑ b∈(Finset.univ:Finset (ι → σ)).filter (λ b↦ ∀ i,i≠m → a i=b i),c b) =
     ∑ j:σ,c (update a m j):=by
 classical
 refine W9 (λ b:ι → σ↦ b m) (update a m) ?_ ?_ ?_ ?_ ?_
 · simp
 · intro j _
   exact Qc.mpr ⟨mem_univ _,λ i hi↦ (QJ hi j a).symm⟩
 · intro b hb
   funext i
   by_cases hi:i=m
   · subst i
     simp
   · rw [QJ hi]
     exact (Qc.mp hb).2 i hi
 · simp
 · intro b hb
   congr
   funext i
   by_cases hi:i=m
   · subst i
     simp
   · rw [QJ hi]
     exact ((Qc.mp hb).2 i hi).symm

private lemma boxMoment_one_some {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (c:(ι → Fin L) → ℝ) (m:ι) (j₀:Fin L) :
   boxMoment c (some m) (λ _↦ 1) =
     ∑ a∈(Finset.univ:Finset (ι → Fin L)).filter (λ a↦ a m=j₀),
       (∑ j:Fin L,c (update a m j))^2:=by
 classical
 unfold boxMoment
 have b2    (a b:ι → Fin L) :
     (∏ i:ι,(if some i=some m then (1:ℝ)*1 else if a i=b i then 1 else 0)) =
       if ∀ i,i≠m → a i=b i then 1 else 0:=by
   by_cases h:∀ i,i≠m → a i=b i
   · rw [Q2 h]
     apply Wu
     intro i _
     by_cases hi:i=m
     · simp [hi]
     · simp [hi,h i hi]
   · rw [Qm h]
     obtain ⟨i,hh⟩:=Xj.mp h
     have hi:i≠m:=fun he=>hh (λ hn↦ (hn he).elim)
     have b5:a i≠b i:=fun he=>hh (λ _↦ he)
     exact Zi (mem_univ i) (by simp [hi,b5])
 change (∑ a:ι → Fin L,∑ b:ι → Fin L,c a*c b *
   ∏ i:ι,(if some i=some m then (1:ℝ)*1 else if a i=b i then 1 else 0))=_
 simp_rw [b2,mul_assoc,<- QC]
 have q1     (a:ι → Fin L) :
     (∑ b:ι → Fin L,c b*(if ∀ i,i≠m → a i=b i then 1 else 0)) =
       ∑ j:Fin L,c (update a m j):=by
   simp only [mul_ite,mul_one,mul_zero]
   rw [<- sum_filter]
   exact sum_agree_off_coordinate a m c
 simp_rw [q1]
 let U:=(Finset.univ:Finset (ι → Fin L)).filter (λ a↦ a m=j₀)
 let e:(ι → Fin L) ≃ U × Fin L:=
   { toFun:=fun a=>(⟨update a m j₀,by simp [U]⟩,a m)
     invFun:=fun af=>update af.1 m af.2
     left_inv:=fun a=>by
       funext i
       by_cases hi:i=m <;> simp [hi,QJ]
     right_inv:=fun af=>by
       apply Prod.ext
       · apply Subtype.ext
         funext i
         have ha:(af.1:ι → Fin L) m=j₀:=(Qc.mp af.1.2).2
         by_cases hi:i=m <;> simp [hi,ha,QJ]
       · simp }
 have b8:(∑  a:ι → Fin L,c a*∑ j:Fin L,c (update a m j)) =
     ∑ af:U × Fin L,c (update af.1 m af.2) *
       ∑ j:Fin L,c (update af.1 m j):=by
   apply sum_equiv e
   intro a
   change c a*(∑ j:Fin L,c (update a m j)) =
     c (update (update a m j₀) m (a m)) *
       ∑ j:Fin L,c (update (update a m j₀) m j)
   simp [Function.update_idem]
 rw [b8,sum_prod_type]
 change _=∑ a∈U,_
 rw [Wt U (λ _↦ Iff.rfl)]
 refine sum_eq rfl (λ a _↦ ?_)
 change (∑ y:Fin L,c (update (a:ι → Fin L) m y) *
   ∑ j:Fin L,c (update (a:ι → Fin L) m j))=_
 rw [<- Z1,pow_two]

private lemma localCoeff_sum_abs_le {ι:Type*} [Fintype ι] [DecidableEq ι]
   {p:ℝ} (hp:2≤ p) (d:Finset ι) :
   (∑ r:Finset ι,|localCoeff p r d|)≤(1+(p-1)⁻¹)^Fintype.card ι:=by
 classical
 let w:=(p-1)⁻¹
 have hw:0≤ w:=QZ.mpr (by linarith)
 by_cases hd:d.card≤1
 · rcases card_le_one_cases hd with (rfl | ⟨i,rfl⟩)
   · rw [<- sum_pow_card_finset w]
     refine Qd (λ r _↦ ?_)
     unfold localCoeff
     split
     · rw [Finset.card_empty,pow_zero,mul_one,Qi (Q8 hw _)]
     · rw [abs_zero]
       exact Q8 hw _
   · rw [sum_eq_single ({i}:Finset ι)]
     · have he:w*p=1+w:=by
         unfold w
         field_simp [show p-1≠0 by linarith]
         ring
       simp only [localCoeff,Finset.card_singleton,le_refl,Finset.Subset.rfl,and_self,
         if_true,pow_one,abs_mul,abs_neg,Qi (show 0≤(p-1)⁻¹ from hw),Qi (show 0≤ p by linarith)]
       change w*p≤(1+w)^Fintype.card ι
       rw [he]
       apply le_self_pow₀ (by linarith)
       exact Nat.ne_of_gt (XT.mpr ⟨i⟩)
     · intro r _ hr
       have h:¬ (r.card≤1 ∧ ({i}:Finset ι) ⊆ r):=by
         rintro ⟨hc,b0⟩
         exact hr (Zr b0 (by simpa using hc)).symm
       rw [localCoeff,Qm h,abs_zero]
     · simp
 · have hz:∀ r:Finset ι,localCoeff p r d=0:=by
     intro r
     unfold localCoeff
     rw [Qm (λ h↦ hd ((card_le_card h.2).trans h.1))]
   simp only [hz,abs_zero,Finset.sum_const_zero]
   exact Q8 (by linarith) _

private lemma expandedWeight_abs_le {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀ p∈T,2≤ p) (y:(T → Finset ι) → ℝ) {C:ℝ} (hC:0≤ C)
   (hy:∀ r,|y r| ≤ C) (d:T → Finset ι) :
   |expandedWeight (λ p:T↦ (p:ℕ)) y d| ≤
     C*(∏ p:T,(1+primeFactor p))^Fintype.card ι:=by
 classical
 unfold expandedWeight
 calc
     _≤∑ r:T → Finset ι,|y r*∏ p:T,localCoeff (p:ℕ) (r p) (d p)|:=
       Zh _ _
     _≤∑ r:T → Finset ι,C*∏ p:T,|localCoeff (p:ℕ) (r p) (d p)|:=by
       refine Qd (λ r _↦ ?_)
       rw [abs_mul,abs_prod]
       exact Qb (hy r) (QP (λ _ _↦ Qg _))
     _=C*∏ p:T,(∑ a:Finset ι,|localCoeff (p:ℕ) a (d p)|):=by
       rw [<- QC,<- Zb (λ (p:T) (r:Finset ι)↦
         |localCoeff (p:ℕ) r (d p)|)]
     _≤_:=by
       rw [<- prod_pow]
       apply Qa _ hC
       refine prod_le_prod (λ p _↦ sum_nonneg (λ _ _↦ Qg _)) (λ p _↦ ?_)
       exact localCoeff_sum_abs_le (by exact_mod_cast hT p p.2) (d p)

private lemma selectedPrimes_union_value_le {T:Finset ℕ} (hT:∀ p∈T,0 < p)
   (s t:Finset T) :
   primeProd (s ∪ t)≤ primeProd s*primeProd t:=by
 classical
 have he:=Finset.prod_union_inter (s₁:=s) (s₂:=t) (f:=fun p:T=>(p:ℕ))
 change primeProd (s ∪ t)*primeProd (s ∩ t) =
   primeProd s*primeProd t at he
 rw [<- he]
 exact Nat.le_mul_of_pos_right _ (Z2 (λ p _↦ hT p p.2))

private lemma count_supported_selectors {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀ p∈T,2≤ p) {R:ℝ} (hR:0≤ R) (S:Finset (T → Finset ι))
   (hS:∀ d∈S,(∀ p,(d p).card≤1) ∧ (primeProd (selectedPrimes d):ℝ)≤ R) :
   (S.card:ℝ)≤ R*(∏ p:T,(1+primeFactor p))^Fintype.card ι:=by
 classical
 let g:T → Finset ι → ℝ:=fun p d=>(primeFactor p)^d.card
 have dj:∀ p:T,0≤ primeFactor p:=by
   intro p
   have h:(2:ℝ)≤(p:ℕ):=by exact_mod_cast hT p p.2
   exact QZ.mpr (by linarith)
 calc
   _=∑ _d∈S,(1:ℝ):=by simp
   _≤∑ d∈S,R*∏ p:T,g p (d p):=by
     refine Qd (λ d hd↦ ?_)
     obtain ⟨k5,ry⟩:=hS d hd
     have d9:(0:ℝ) < primeProd (selectedPrimes d):=by
       exact Qj.mpr (Z2 (λ p _↦ by have:=hT p p.2; omega))
     have b2:((primeProd    (selectedPrimes d):ℕ):ℝ)⁻¹≤∏ p:T,g p (d p):=by
       rw [primeProd,cast_prod,<- prod_inv_distrib,selectedPrimes,Zf]
       refine prod_le_prod (λ p _↦ by split <;> positivity) (λ p _↦ ?_)
       by_cases hp:d p=∅
       · simp [hp,g]
       · have hc:(d p).card=1:=le_antisymm (k5 p)
           (ZS.mpr (QH.mpr hp))
         simp only [Q2 hp,g,hc,pow_one]
         have h:(2:ℝ)≤(p:ℕ):=by exact_mod_cast hT p p.2
         exact inv_anti₀ (by linarith) (by linarith)
     calc
       1=(primeProd (selectedPrimes d):ℝ) *
           (primeProd (selectedPrimes d):ℝ)⁻¹:=(mul_inv_cancel₀ d9.ne').symm
       _≤ R*(∏ p:T,g p (d p)):=mul_le_mul ry b2 (QZ.mpr d9.le) hR
   _≤∑ d:T → Finset ι,R*∏ p:T,g p (d p):=
     sum_le_of_subset (subset_univ _) (λ d _ _↦
       Qe hR (QP (λ p _↦ Q8 (dj p) _)))
   _=_:=by
     rw [<- QC,<- Zb g,<- prod_pow]
     simp only [g,sum_pow_card_finset]

private noncomputable def rootWeight {ι:Type*} {T:Finset ℕ}
   (h:ι → ℕ) (n:ℕ) (d:T → Finset ι):ℝ:=by
 classical
 exact if ∀ p:T,∀ i∈d p,(p:ℕ)∣n+h i then 1 else 0

private lemma rootWeight_mul {ι:Type*} [DecidableEq ι] {T:Finset ℕ}
   (h:ι → ℕ) (n:ℕ) (d e:T → Finset ι) :
   rootWeight h n d*rootWeight h n e =
     rootWeight h n (λ p↦ d p ∪ e p):=by
 classical
 have he:(∀ p:T,∀ i∈d p ∪ e p,(p:ℕ)∣n+h i) ↔
     (∀ p:T,∀ i∈d p,(p:ℕ)∣n+h i) ∧ (∀ p:T,∀ i∈e p,(p:ℕ)∣n+h i):=by
   constructor
   · exact λ hh↦ ⟨λ p i hi↦ hh p i (XL _ hi),
       λ p i hi↦ hh p i (XJ _ hi)⟩
   · rintro ⟨hd,he⟩ p i hi
     exact (Finset.mem_union.mp hi).elim (hd p i) (he p i)
 unfold rootWeight
 by_cases hd:∀ p:T,∀ i∈d p,(p:ℕ)∣n+h i
 · by_cases i2:∀ p:T,∀ i∈e p,(p:ℕ)∣n+h i
   · rw [Q2 hd,Q2 i2,Q2 (he.mpr ⟨hd,i2⟩),one_mul]
   · rw [Q2 hd,Qm i2,Qm (λ h↦ i2 (he.mp h).2),mul_zero]
 · rw [Qm hd,Qm (λ h↦ hd (he.mp h).1),zero_mul]

private noncomputable def observable {ι:Type*} (h:ι → ℕ) (m:Option ι) (n:ℕ):ℝ:=
 m.elim 1 (λ i↦ primeLog (n+h i))

private noncomputable def observedWeight {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (h:ι → ℕ) (coeff:(T → Finset ι) → ℝ) (n:ℕ):ℝ:=
 ∑ d:T → Finset ι,coeff d*rootWeight h n d

private lemma sum_observedMoment_expanded {ι:Type*} [Fintype ι] [DecidableEq ι]
   {T:Finset ℕ} (h:ι → ℕ) (coeff:(T → Finset ι) → ℝ) (S:Finset ℕ) (m:Option ι) :
   (∑ n∈S,observedWeight h coeff n^2*observable h m n) =
     ∑ d:T → Finset ι,∑ e:T → Finset ι,coeff d*coeff e *
       ∑ n∈S,rootWeight h n (λ p↦ d p ∪ e p)*observable h m n:=by
 classical
 calc
   _=∑ n∈S,∑ d:T → Finset ι,∑ e:T → Finset ι,coeff d*coeff e *
         (rootWeight h n (λ p↦ d p ∪ e p)*observable h m n):=by
     refine sum_eq rfl (λ n _↦ ?_)
     rw [pow_two,observedWeight,sum_mul_sum,Z1]
     simp only [Z1]
     refine sum_eq rfl (λ d _↦ sum_eq rfl (λ e _↦ ?_))
     rw [<- rootWeight_mul]
     ring
   _=_:=by
     rw [Ze]
     refine sum_eq rfl (λ d _↦ ?_)
     rw [Ze]
     refine sum_eq rfl (λ e _↦ ?_)
     rw [QC]

private def modulus {ι:Type*} [DecidableEq ι] {T:Finset ℕ}
   (W:ℕ) (d:T → Finset ι):ℕ:=
 W*primeProd (selectedPrimes d)

private lemma totient_modulus {W:ℕ} {T:Finset ℕ}
   (hp:∀ p∈T,p.Prime) (g2:∀ p∈T,¬ p∣W) (s:Finset T) :
   (W*primeProd s).totient=W.totient*∏ p∈s,((p:ℕ)-1):=by
 let e:T ↪ ℕ:=⟨Subtype.val,Subtype.val_injective⟩
 have f1:primeProd s=∏ p∈s.map e,p:=by rw [X5]; rfl
 have a1:∀ p∈s.map e,p.Prime:=by
   intro p pp
   obtain ⟨p,_,rfl⟩:=Q9.mp pp
   exact hp p p.2
 have a2:W.Coprime (primeProd s):=
   ZO (λ p _↦ ((hp p p.2).coprime_iff_not_dvd.mpr (g2 p p.2)).symm)
 rw [Nat.totient_mul a2,f1,Nat.totient_eq_div_primeFactors_mul (∏ p∈s.map e,p),
   primeFactors_prod a1,Nat.div_self (Z2 (λ p hp↦ (a1 p hp).pos)),
   one_mul,X5]
 rfl

private lemma modulus_pos {ι:Type*} [DecidableEq ι] {W:ℕ} {T:Finset ℕ}
   (hW:0 < W) (hp:∀ p∈T,p.Prime) (d:T → Finset ι) :
   0 < modulus W d:=
 ZA hW (Z2 (λ p _↦ (hp p p.2).pos))

private noncomputable def termError {ι:Type*} (h:ι → ℕ) (m:Option ι)
   (x y:ℝ) (q:ℕ):ℝ:=
 m.elim 2 (λ i↦ maxAPError (y+h i) q+maxAPError (x+h i) q)

private lemma termError_nonneg {ι:Type*} (h:ι → ℕ) (m:Option ι)
   (x y:ℝ) (q:ℕ):0≤ termError h m x y q:=by
 cases m with
 | none=>norm_num [termError]
 | some i=>exact Zy (maxAPError_nonneg _ _) (maxAPError_nonneg _ _)

private lemma sieve_single_term_estimate {ι:Type*} [DecidableEq ι] {W ν:ℕ}
   (hW:0 < W) (h:ι → ℕ) (a2:∀ i,(ν+h i).Coprime W)
   {R x y:ℝ} (hx:0≤ x) (e4:x≤ y) (ep:R≤ x)
   (b1:∀ p∈siftPrimes W R,Injective (λ i↦ h i % p))
   (m:Option ι) (d:siftPrimes W R → Finset ι) :
   |(∑ n∈(finIoc ⌊x⌋₊ ⌊y⌋₊).filter (λ n↦ n ≡ ν [MOD W]),
     rootWeight h n d*observable h m n) -
     ((y-x)/(m.elim (W:ℝ) (λ _↦ (W.totient:ℝ)))) *
     (∏ p:siftPrimes W R,pairMean (p:ℕ) m (d p) ∅)| ≤
     termError h m x y (modulus W d):=by
 classical
 let T:=siftPrimes W R
 let P:=selectedPrimes d
 let Q:=modulus W d
 let I:=(finIoc ⌊x⌋₊ ⌊y⌋₊).filter (λ n↦ n ≡ ν [MOD W])
 let e:T ↪ ℕ:=⟨Subtype.val,Subtype.val_injective⟩
 have hp:∀ p∈T,p.Prime:=fun p hp=>siftPrimes_prime hp
 have hn:∀ p∈T,¬ p∣W:=fun p hp=>siftPrimes_not_dvd hp
 by_cases hg:∀ p:T,(d p).card≤1 ∧ sieveMask m (d p)=d p
 · let iₚ:(p:T) → p∈P → ι:=fun p hp=>
     (QH.mpr (Qc.mp hp).2).choose
   have q0 (p:T) (hp:p∈P):iₚ p hp∈d p:=
     (QH.mpr (Qc.mp hp).2).choose_spec
   let a:ℕ → ℕ:=fun p=>
     if hp:p∈T then if hs:(⟨p,hp⟩:T)∈P then h (iₚ _ hs) else 0 else 0
   have ha (p:T) (hs:p∈P):a p=h (iₚ p hs):=by
     unfold a
     rw [Wx p.2,Wx hs]
   have hQ:Q=W*∏ p∈P.map e,p:=by
     rw [X5]
     rfl
   obtain ⟨z,hz⟩:=exists_sieve_residue (ν:=ν) hW (P.map e)
     (λ p a6↦ by obtain ⟨p,_,rfl⟩:=Q9.mp a6; exact hp p p.2)
     (λ p a6↦ by obtain ⟨p,_,rfl⟩:=Q9.mp a6; exact hn p p.2) a
   rw [<- hQ] at hz
   have i9:∀    n:ℕ,
       (∀ p:T,∀ j∈d p,(p:ℕ)∣n+h j) ↔
         ∀ p∈P.map e,p∣n+a p:=by
     intro n
     constructor
     · intro hh p a6
       obtain ⟨p,hs,rfl⟩:=Q9.mp a6
       change (p:ℕ)∣n+a p
       rw [ha p hs]
       exact hh p _ (q0 p hs)
     · intro hh p j hj
       have hs:p∈P:=Qc.mpr ⟨mem_univ _,
         λ h↦ by simpa [h] using hj⟩
       have c8:=hh p (Finset.mem_map_of_mem _ hs)
       rw [ha p hs] at c8
       rwa [Z4.mp (hg p).1 _ (q0 p hs) _ hj] at c8
   have a8:(∑   n∈I,rootWeight h n d*observable h m n) =
       ∑ n∈(finIoc ⌊x⌋₊ ⌊y⌋₊).filter (λ n↦ n ≡ z [MOD Q]),observable h m n:=by
     have b8:I.filter (λ n↦ ∀ p:T,∀ j∈d p,(p:ℕ)∣n+h j) =
         (finIoc ⌊x⌋₊ ⌊y⌋₊).filter (λ n↦ n ≡ z [MOD Q]):=by
       ext n
       simp only [I,filter_mem,i9,hz,and_assoc]
     simp only [rootWeight,ite_mul,one_mul,zero_mul]
     rw [<- sum_filter,b8]
   have gb:(∏    p:T,pairMean (p:ℕ) m (d p) ∅) =
       ∏ p∈P,(m.elim (p:ℝ) (λ _↦ (p:ℝ)-1))⁻¹:=by
     rw [show P=Finset.univ.filter (λ p↦ d p≠∅) from rfl,Zf]
     refine prod_congr rfl (λ p _↦ ?_)
     by_cases hu:d p=∅
     · simp [hu,pairMean_empty]
     · have hc:(d p).card=1:=le_antisymm (hg p).1
         (ZS.mpr (QH.mpr hu))
       simp [pairMean,hu,hc,(hg p).2]
   rw [a8,gb]
   have o4:=modulus_pos hW hp d
   cases m with
   | none=>
     simp only [observable,termError,Option.elim_none,sum_const,nsmul_eq_mul,mul_one]
     have p3:(y-x)/(W:ℝ)*∏ p∈P,(↑(p:ℕ):ℝ)⁻¹=(y-x)/(Q:ℝ):=by
       rw [prod_inv_distrib,div_eq_mul_inv,mul_assoc,<- mul_inv]
       congr 1
       simp only [Q,modulus,primeProd,P,cast_mul,cast_prod]
     rw [p3]
     exact residueInterval_error hx e4 o4
   | some j=>
     simp only [observable,termError,Option.elim_some]
     have p3:(y-x)/(W.totient:ℝ)*∏ p∈P,((↑(p:ℕ):ℝ)-1)⁻¹ =
         (y-x)/(Q.totient:ℝ):=by
       rw [prod_inv_distrib,div_eq_mul_inv,mul_assoc,<- mul_inv]
       congr 1
       rw [show Q=W*primeProd P from rfl,totient_modulus hp hn,
         cast_mul,cast_prod]
       congr 1
       apply congrArg (λ x:ℝ↦ (W.totient:ℝ)*x)
       exact prod_congr rfl (λ p _↦ by rw [cast_sub (hp p p.2).one_le,Nat.cast_one])
     rw [p3]
     apply primeResidueInterval_error hx e4 o4
     change (z+h j).Coprime Q
     rw [hQ]
     have nl:=(hz z).mp (Nat.ModEq.refl _)
     apply sieve_residue_shift_coprime _ (λ p a6↦ by
       obtain ⟨p,_,rfl⟩:=Q9.mp a6
       exact hp p p.2) (λ p a6↦ by
       obtain ⟨p,_,rfl⟩:=Q9.mp a6
       exact hn p p.2) a nl (a2 j)
     intro p hs
     obtain ⟨p,a6,rfl⟩:=Q9.mp hs
     change a p % (p:ℕ)≠h j % (p:ℕ)
     rw [ha p a6]
     intro he
     have hj:iₚ p a6=j:=b1 p p.2 he
     have hi:=q0 p a6
     rw [hj,<- (hg p).2,sieveMask_mem] at hi
     exact hi.1 rfl
 · obtain ⟨p,u0⟩:=Xj.mp    hg
   have c1:d p≠∅:=by
     intro h
     apply u0
     rw [h]
     cases m <;> simp [sieveMask]
   have cs:pairMean (p:ℕ) m (d p) ∅=0:=by
     simp only [pairMean,Finset.union_empty,Qm c1]
     rw [Qm (λ hh↦ u0 ⟨hh.1.le,hh.2⟩)]
   have a9:∑    n∈I,rootWeight h n d*observable h m n=0:=by
     refine sum_eq_zero (λ n da↦ ?_)
     by_cases hs:∀ q:T,∀ i∈d q,(q:ℕ)∣n+h i
     · rw [rootWeight,Q2 hs,one_mul]
       have hc:(d p).card≤1:=Z4.mpr (λ i hi j hj↦ by
         apply b1 p p.2
         exact Z0 n ((Nat.modEq_zero_iff_dvd.mpr (hs p i hi)).trans
           (Nat.modEq_zero_iff_dvd.mpr (hs p j hj)).symm))
       have au:sieveMask m (d p)≠d p:=fun he=>u0 ⟨hc,he⟩
       cases m with
       | none=>exact (au rfl).elim
       | some j=>
         have hj:j∈d p:=by
           by_contra h
           exact au (erase_eq_of_notMem h)
         have z6:=hs p j hj
         have bt:x < (n:ℝ):=
           (XH hx).mp (Finset.mem_Ioc.mp (Qc.mp da).1).1
         have pa:((p:ℕ):ℝ)≤  R:=
           (QD.mpr          (Finset.mem_Ioc.mp (ZU                _ p.2)).2).trans
             (Q6       (by
               by_contra! h9
               have h0:=Xh.mpr (show R < 1 by linarith)
               have f0:=(Finset.mem_Ioc.mp (ZU _ p.2)).2
               have d9:=(hp p p.2).pos
               omega))
         have n5:(p:ℕ) < n+h j:=by
           have ul:(p:ℕ) < n:=by exact_mod_cast pa.trans_lt (ep.trans_lt bt)
           omega
         have br:¬ (n+h j).Prime:=by
           intro a1
           rcases (Nat.dvd_prime a1).mp z6 with h1 | he
           · exact (hp p p.2).ne_one h1
           · omega
         exact Qm br
     · rw [rootWeight,Qm hs,zero_mul]
   rw [a9,Zi (mem_univ p) cs,mul_zero,sub_zero,abs_zero]
   exact termError_nonneg _ _ _ _ _

private lemma weighted_pair_discrepancy {α:Type*} [Fintype α] (coeff:α → ℝ)
   (obs pred err:α × α → ℝ) {B:ℝ} (hB:0≤ B) (hc:∀ d,|coeff d| ≤ B)
   (he:∀ d,|obs d-pred d| ≤ err d) :
   |(∑ d:α × α,coeff d.1*coeff d.2*obs d) -
     ∑ d:α × α,coeff d.1*coeff d.2*pred d| ≤
     B^2*∑ d∈(Finset.univ.filter (λ d↦ coeff d≠0)) ×ˢ
       (Finset.univ.filter (λ d↦ coeff d≠0)),err d:=by
 classical
 let S:=(Finset.univ:Finset α).filter (λ d↦ coeff d≠0)
 let f:α × α → ℝ:=fun d=>coeff d.1*coeff d.2*(obs d-pred d)
 have d3:(∑ d:α × α,coeff d.1*coeff d.2*obs d) -
     (∑ d:α × α,coeff d.1*coeff d.2*pred d)=∑ d:α × α,f d:=by
   rw [<- sum_sub_distrib]
   exact sum_eq rfl (λ _ _↦ (mul_sub ..).symm)
 rw [d3,<- sum_subset (s₁:=S ×ˢ S) (s₂:=Finset.univ) (subset_univ _)]
 · calc
     _≤∑ d∈S ×ˢ S,|f d|:=Zh _ _
     _≤∑ d∈S ×ˢ S,B^2*err d:=by
       refine Qd (λ d _↦ ?_)
       simp only [f,abs_mul,pow_two]
       exact mul_le_mul (mul_le_mul (hc _) (hc _) (Qg _) hB) (he d) (Qg _)
         (Qe hB hB)
     _=_:=(QC ..).symm
 · intro d _ hd
   have a9:coeff d.1=0 ∨ coeff d.2=0:=by
     by_contra! hn
     exact hd (Z3.mpr ⟨Qc.mpr ⟨mem_univ _,hn.1⟩,
       Qc.mpr ⟨mem_univ _,hn.2⟩⟩)
   rcases a9 with h | h <;> simp [f,h]

private lemma pairMean_union {ι:Type*} [DecidableEq ι]
   (p:ℝ) (m:Option ι) (d e:Finset ι) :
   pairMean p m d e=pairMean p m (d ∪ e) ∅:=by
 simp only [pairMean,Finset.union_empty]

private noncomputable def modelMoment {ι:Type*} [Fintype ι] [DecidableEq ι]
   (W:ℕ) (R:ℝ) (y:(siftPrimes W R → Finset ι) → ℝ) (m:Option ι):ℝ:=
 ∑ a:siftPrimes W R → Finset ι × Finset ι,y (λ p↦ (a p).1)*y (λ p↦ (a p).2) *
   ∏ p:siftPrimes W R,sieveKernel (p:ℕ) m (a p)

private lemma sieve_observed_difference_le {ι:Type*} [Fintype ι] [DecidableEq ι] {W ν:ℕ}
   (hW:0 < W) (h:ι → ℕ) (a2:∀ i,(ν+h i).Coprime W)
   {R x y:ℝ} (hx:0≤ x) (e4:x≤ y) (ep:R≤ x)
   (b1:∀ p∈siftPrimes W R,Injective (λ i↦ h i % p))
   (a:(siftPrimes W R → Finset ι) → ℝ)
   (m:Option ι) {B:ℝ} (hB:0≤ B)
   (i7:∀ d,|expandedWeight (λ p:siftPrimes W R↦ (p:ℕ)) a d| ≤ B) :
   let T:=siftPrimes W R;
   let coeff:=expandedWeight (λ p:T↦ (p:ℕ)) a;
   let S:Finset (T → Finset ι):=Finset.univ.filter (λ d↦ coeff d≠0);
   let I:=(finIoc ⌊x⌋₊ ⌊y⌋₊).filter (λ n↦ n ≡ ν [MOD W]);
   |(∑ n∈I,observedWeight h coeff n^2*observable h m n) -
     ((y-x)/m.elim (W:ℝ) (λ _↦ (W.totient:ℝ)))*modelMoment W R a m| ≤
     B^2*(∑ de∈S ×ˢ S,termError h m x y (modulus W (λ p↦ de.1 p ∪ de.2 p))):=by
 classical
 dsimp only
 let T:=siftPrimes W R
 let coeff:=expandedWeight (λ p:T↦ (p:ℕ)) a
 let I:=(finIoc ⌊x⌋₊ ⌊y⌋₊).filter (λ n↦ n ≡ ν [MOD W])
 let F:=(y-x)/m.elim (W:ℝ) (λ _↦ (W.totient:ℝ))
 let obs:(T → Finset ι) × (T → Finset ι) → ℝ:=fun de=>
   ∑ n∈I,rootWeight h n (λ p↦ de.1 p ∪ de.2 p)*observable h m n
 let pred:(T → Finset ι) × (T → Finset ι) → ℝ:=fun de=>
   F*∏ p:T,pairMean (p:ℕ) m (de.1 p) (de.2 p)
 let err:(T → Finset ι) × (T → Finset ι) → ℝ:=fun de=>
   termError h m x y (modulus W (λ p↦ de.1 p ∪ de.2 p))
 have he:∀ de,|obs de-pred de| ≤ err de:=by
   intro de
   unfold obs pred err
   have i2:(∏ p:T,pairMean (p:ℕ) m (de.1 p) (de.2 p)) =
       ∏ p:T,pairMean (p:ℕ) m (de.1 p ∪ de.2 p) ∅:=
     prod_congr rfl (λ p _↦ pairMean_union _ _ _ _)
   rw [i2]
   exact sieve_single_term_estimate hW h a2 hx e4 ep b1 m _
 change |(∑ n∈I,observedWeight h coeff n^2*observable h m n) -
   F*modelMoment W R a m| ≤ _
 rw [sum_observedMoment_expanded,modelMoment,<- expanded_modelMoment_eq_kernel]
 have z1:(∑ d:T → Finset ι,∑ e:T → Finset ι,coeff d*coeff e*obs (d,e)) =
     ∑ de:(T → Finset ι) × (T → Finset ι),coeff de.1*coeff de.2*obs de:=
   (Ws (λ (d e:T → Finset ι)↦ coeff d*coeff e*obs (d,e))).symm
 have fx:F*(∑ d:T → Finset ι,∑ e:T → Finset ι,coeff d*coeff e *
     ∏ p:T,pairMean (p:ℕ) m (d p) (e p)) =
     ∑ de:(T → Finset ι) × (T → Finset ι),coeff de.1*coeff de.2*pred de:=by
   rw [sum_prod_type]
   simp only [QC]
   exact sum_eq rfl (λ d _↦ sum_eq rfl (λ e _↦ by unfold pred; ring))
 change |(∑ d:T → Finset ι,∑ e:T → Finset ι,coeff d*coeff e*obs (d,e)) -
   F*(∑ d:T → Finset ι,∑ e:T → Finset ι,coeff d*coeff e *
     ∏ p:T,pairMean (p:ℕ) m (d p) (e p))| ≤ _
 rw [z1,fx]
 exact weighted_pair_discrepancy coeff obs pred err hB i7 he

private lemma selectedPrimes_of_union {ι:Type*} [DecidableEq ι] {T:Finset ℕ}
   (d e:T → Finset ι) :
   selectedPrimes (λ p↦ d p ∪ e p)=selectedPrimes d ∪ selectedPrimes e:=by
 classical
 ext p
 simp [selectedPrimes,Finset.union_eq_empty]
 tauto

private lemma selector_pair_sum_by_modulus {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀ p∈T,0 < p) (S:Finset (T → Finset ι)) (W:ℕ) {R:ℝ}
   (hS:∀ d∈S,(primeProd (selectedPrimes d):ℝ)≤ R)
   (E:ℕ → ℝ) (hE:∀ q,0≤ E q) :
   (∑ de∈S ×ˢ S,E (modulus W (λ p↦ de.1 p ∪ de.2 p))) ≤
     ∑ s∈(Finset.univ:Finset (Finset T)).filter (λ s↦ (primeProd s:ℝ)≤ R^2),
       ((Fintype.card (Finset ι × Finset ι):ℝ)^s.card)*E (W*primeProd s):=by
 classical
 let P:((T → Finset ι) × (T → Finset ι)) → Finset T:=
   λ de↦ selectedPrimes de.1 ∪ selectedPrimes de.2
 let Z:=(Finset.univ:Finset (Finset T)).filter (λ s↦ (primeProd s:ℝ)≤ R^2)
 have f1:∀   de∈S ×ˢ S,P de∈Z:=by
   intro de qn
   obtain ⟨hd,he⟩:=Z3.mp qn
   have cz:=Qf (α:=ℝ) (primeProd (selectedPrimes de.2))
   have hR:0≤ R:=cz.trans (hS _ he)
   refine Qc.mpr ⟨mem_univ _,?_⟩
   have hu:=(QD.mpr (selectedPrimes_union_value_le hT _ _) :
     ((primeProd (P de):ℕ):ℝ) ≤
       ↑(primeProd (selectedPrimes de.1)*primeProd (selectedPrimes de.2)))
   rw [cast_mul] at hu
   exact hu.trans ((mul_le_mul (hS _ hd) (hS _ he) cz hR).trans_eq ((pow_two R).symm))
 simp only [modulus,selectedPrimes_of_union]
 change (∑ de∈S ×ˢ S,E (W*primeProd (P de)))≤_
 rw [<- Finset.sum_fiberwise_of_maps_to' f1 (λ s↦ E (W*primeProd s))]
 refine Qd (λ s _↦ ?_)
 let F:=(S ×ˢ S).filter (λ de↦ P de=s)
 change (∑ _de∈F,E (W*primeProd s))≤_
 rw [sum_const,nsmul_eq_mul]
 apply Qb _ (hE _)
 have e1:Injective   (λ de:F↦
     λ p:s↦ ((de.val.1 p,de.val.2 p):Finset ι × Finset ι)):=by
   intro de de' h
   apply Subtype.ext
   have hs:P de.val=s:=(Qc.mp de.2).2
   have v8:P de'.val=s:=(Qc.mp de'.2).2
   have a9 (de:(T → Finset ι) × (T → Finset ι)) (he:P de=s) {p:T}
       (hp:p ∉ s):de.1 p=∅ ∧ de.2 p=∅:=by
     have hh:p ∉ P de:=he.symm ▸ hp
     constructor
     · by_contra hd
       exact hh (XL _ (Qc.mpr ⟨mem_univ _,hd⟩))
     · by_contra hd
       exact hh (XJ _ (Qc.mpr ⟨mem_univ _,hd⟩))
   have jb (p:T):(de.val.1 p,de.val.2 p)=(de'.val.1 p,de'.val.2 p):=by
     by_cases hp:p∈s
     · exact congrFun h ⟨p,hp⟩
     · obtain ⟨h₁,h₂⟩:=a9 _ hs hp
       obtain ⟨h₃,h₄⟩:=a9 _ v8 hp
       rw [h₁,h₂,h₃,h₄]
   exact Prod.ext (funext (λ p↦ congrArg Prod.fst (jb p)))
     (funext (λ p↦ congrArg Prod.snd (jb p)))
 have b9:=Fintype.card_le_of_injective _ e1
 rw [Fintype.card_fun,card_coe,card_coe] at b9
 exact_mod_cast b9

private lemma primeProd_injective {T:Finset ℕ} (hp:∀ p∈T,p.Prime) :
   Injective (primeProd (T:=T)):=by
 let e:T ↪ ℕ:=⟨Subtype.val,Subtype.val_injective⟩
 have a1 (s:Finset T):∀ p∈s.map e,p.Prime:=by
   intro p pp
   obtain ⟨p,_,rfl⟩:=Q9.mp pp
   exact hp p p.2
 have he (s:Finset T):(primeProd s).primeFactors=s.map e:=by
   rw [show primeProd s=∏ p∈s.map e,p by rw [X5]; rfl,
     primeFactors_prod (a1 s)]
 intro s t h
 apply XX e
 rw [<- he,<- he,h]

private lemma totient_moment_subsets_le {W:ℕ} {T:Finset ℕ}
   (hW:0 < W) (hp:∀ p∈T,p.Prime) (g2:∀ p∈T,¬ p∣W)
   (K:ℕ) (Z:Finset (Finset T)) :
   (∑ s∈Z,((K:ℝ)^s.card)^2/((W*primeProd s).totient:ℝ)) ≤
     (1/(W.totient:ℝ))*(∏ p:T,(1+primeFactor p))^(K^2):=by
 let w:T → ℝ:=fun p=>primeFactor p
 let z:T → ℝ:=fun p=>(K:ℝ)^2*w p
 have hφ:(0:ℝ) < W.totient:=Qj.mpr (Qr.mpr hW)
 have hw:∀ p:T,0≤ w p:=fun p=>primeFactor_nonneg (hp p p.2)
 have he (s:Finset T):((K:ℝ)^s.card)^2/((W*primeProd s).totient:ℝ) =
     (1/(W.totient:ℝ))*∏ p∈s,z p:=by
   rw [totient_modulus hp g2,cast_mul,cast_prod]
   have b2:(∏ p∈s,(((p:ℕ)-1:ℕ):ℝ))=(∏ p∈s,(((p:ℕ):ℝ)-1)):=by
     refine prod_congr (rfl:s=s) (λ (p:T) _↦ ?_)
     rw [cast_sub (hp p p.2).one_le,Nat.cast_one]
   rw [b2]
   unfold z w primeFactor
   rw [prod_mul_distrib,prod_const,prod_inv_distrib,
     ← pow_mul,mul_comm s.card 2,pow_mul,div_eq_mul_inv,mul_inv,one_div]
   ring
 simp_rw [he,<- QC]
 apply Qa _ (one_div_nonneg.mpr hφ.le)
 calc
   _≤∑ s:Finset T,∏ p∈s,z p:=
     sum_le_of_subset (subset_univ _)
       (λ s _ _↦ QP (λ p _↦ Qe (Qk _) (hw p)))
   _=∏ p:T,(1+z p):=by
     simpa only [XV] using (X4 (f:=z) Finset.univ).symm
   _≤_:=by
     rw [<- prod_pow]
     refine prod_le_prod (λ p _↦ Zy Qq (Qe (Qk _) (hw p))) (λ p _↦ ?_)
     have h:=one_add_mul_le_pow (a:=w p) (show -2≤ w p by linarith [hw p]) (K^2)
     simpa [z,ZN] using h

private lemma weighted_progression_sq_of_injection {α:Type*} (S:Finset α)
   (q:α → ℕ) (hq:InjOn q S) (w:α → ℝ) {x:ℝ} (hx:2≤ x) {Q:ℕ}
   (hQ:(Q:ℝ)≤ x) (f1:∀ s∈S,q s∈finIcc 1 Q) :
   (∑ s∈S,w s*maxAPError x (q s))^2 ≤
     (∑ q∈finIcc 1 Q,maxAPError x q)*((2*rlog x+1)*x) *
     ∑ s∈S,(w s)^2/((q s).totient:ℝ):=by
 classical
 let E:=maxAPError x
 have hE:∀ j,0≤ E j:=maxAPError_nonneg x
 have hs:∑ s∈S,E (q s)≤∑ j∈finIcc 1 Q,E j:=by
   rw [<- Zw hq]
   exact sum_le_of_subset
     (λ j hj↦ by obtain ⟨s,hs,rfl⟩:=Qo.mp hj; exact f1 s hs)
     (λ j _ _↦ hE j)
 have hg:∑ s∈S,(w s)^2*E (q s) ≤
     ((2*rlog x+1)*x)*∑ s∈S,(w s)^2/((q s).totient:ℝ):=by
   rw [QC]
   refine Qd (λ s hs↦ ?_)
   obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp (f1 s hs)
   have h:=maxAPError_crude hx hl ((QD.mpr hu).trans hQ)
   exact (Qa h (Qk _)).trans_eq (by ring)
 have a5:0≤ rlog x:=QM (by linarith)
 calc
   _≤(∑ s∈S,E (q s))*∑ s∈S,(w s)^2*E (q s):=by
     exact ZR S (λ s _↦ hE (q s))
       (λ s _↦ Qe (Qk _) (hE (q s))) (λ s _↦ by ring_nf; exact le_rfl)
   _≤_:=by
     rw [mul_assoc]
     exact mul_le_mul hs hg (sum_nonneg (λ s _↦ Qe (Qk _) (hE (q s))))
       (sum_nonneg (λ j _↦ hE j))

private lemma weighted_bv_algebra {x z C D l A B:ℝ} {d j:ℕ}
   (hx:0≤ x) (hl:1≤ l) (hC:0≤ C) (hD:0≤ D)
   (hA:0≤ A) (hB:0≤ B)
   (ha:A≤ C*x/l^(d+2*j+1)) (hb:B≤ D*l^d)
   (hz:z^2≤ A*((2*l+1)*x)*B) :
   z≤ sqrt (3*C*D)*(x/l^j):=by
 have aw:0 < l:=by linarith
 have jl:0≤ C*x/l^(d+2*j+1):=Q3 (Qe hC hx) (by positivity)
 have vh:0≤ D*l^d:=Qe hD (Q8 aw.le _)
 have hm:(2*l+1)*x≤3*l*x:=Qb (by linarith) hx
 have a3:z^2≤(C*x/l^(d+2*j+1))*(3*l*x)*(D*l^d):=by
   apply hz.trans
   exact mul_le_mul (mul_le_mul ha hm (by positivity) jl) hb hB
     (Qe jl (by positivity))
 have he:(C*x/l^(d+2*j+1))*(3*l*x)*(D*l^d) =
     (3*C*D)*(x/l^j)^2:=by
   have pu:l^(2*j)=(l^j)^2:=by rw [<- pow_mul,XG]
   rw [pow_add,pow_add,pu,pow_one,div_pow]
   field_simp
 rw [he] at a3
 have j6:0≤3*C*D:=by positivity
 have k8:0≤ sqrt (3*C*D)*(x/l^j):=by positivity
 apply le_of_abs_le
 rw [<- Qi k8,<- sq_le_sq]
 rw [mul_pow,Real.sq_sqrt j6]
 exact a3

private lemma weighted_progression_from_bv (hbv:HasBombieriVinogradov) (d j:ℕ) :
   ∃ B C:ℝ,0≤ C ∧ ∀ {α:Type} (S:Finset α) (q:α → ℕ) (w:α → ℝ)
     {t D:ℝ} {Q:ℕ},2≤ t → 1≤ rlog t → (Q:ℝ)≤ t →
     Q≤⌊sqrt t/rlog t^B⌋₊ →
     InjOn q S → (∀ s∈S,q s∈finIcc 1 Q) → 0≤ D →
     (∑ s∈S,(w s)^2/((q s).totient:ℝ))≤ D*(rlog t)^d →
     ∑ s∈S,w s*maxAPError t (q s) ≤
       sqrt (3*C*D)*(t/(rlog t)^j):=by
 have hA:(0:ℝ) < ((d+2*j+1:ℕ):ℝ):=by positivity
 obtain ⟨B,C,h⟩:=sum_maxAPError (hbv:=hbv) hA
 refine ⟨B,max C 0,le_max_right _ _,?_⟩
 intro α S q w t D Q ht a5 rz hQ e1 f1 hD t3
 have ha:=h t ht Q hQ
 rw [rpow_natCast] at ha
 have rf:∑ q∈finIcc 1 Q,maxAPError _ q ≤
     max C 0*t/(rlog t)^(d+2*j+1):=ha.trans
   (Qh (Qb (le_max_left _ _) (by linarith)) (by positivity))
 exact weighted_bv_algebra (show 0≤ t by linarith) a5 (le_max_right _ _) hD
   (sum_nonneg (λ _ _↦ maxAPError_nonneg _ _))
   (sum_nonneg (λ s _↦ Q3 (Qk _) (Qf _)))
   rf t3 (weighted_progression_sq_of_injection S q e1 w ht rz f1)

private noncomputable def coefficientBound {α:Type*} [Fintype α] (c:α → ℝ):ℝ:=
 1+∑ a:α,|c a|

private lemma coefficientBound_pos {α:Type*} [Fintype α] (c:α → ℝ) :
   0 < coefficientBound c:=by
 unfold coefficientBound
 linarith [sum_nonneg (s:=(Finset.univ:Finset α)) (λ a _↦ Qg (c a))]

private lemma abs_coeff_le_bound {α:Type*} [Fintype α] (c:α → ℝ) (a:α) :
   |c a| ≤ coefficientBound c:=
 (XU                   (λ   a _↦ Qg         (c a)) (mem_univ a)).trans
   (by unfold coefficientBound; linarith)

private noncomputable def eulerProduct (W:ℕ) (R:ℝ):ℝ:=
 ∏ p∈siftPrimes W R,(1+primeFactor p)

private lemma eulerProduct_ge_one (W:ℕ) (R:ℝ):1≤ eulerProduct W R:=
 Wv (λ p hp↦ by linarith [primeFactor_nonneg (siftPrimes_prime hp)])

private lemma eulerProduct_subtype (W:ℕ) (R:ℝ) :
   (∏ p:siftPrimes W R,(1+primeFactor p))=eulerProduct W R:=
 (Wk (siftPrimes W R) (λ _↦ Iff.rfl) (λ p↦ 1+primeFactor p)).symm

private lemma exists_eulerProduct_log_bound {W:ℕ} (hW:0 < W) :
   ∃ A:ℝ,0 < A ∧ ∀ R:ℝ,2≤ R → eulerProduct W R≤ A*rlog R:=by
 obtain ⟨C,hC⟩:=sifted_euler_product_le hW
 let ρ:=(W.totient:ℝ)/W
 have hρ:0≤ ρ:=by positivity
 let A:=8*ρ+max C 0/rlog 2+1
 have jg:0 < rlog 2:=log_pos (by norm_num)
 refine ⟨A,by dsimp [A]; positivity,λ R hR↦ ?_⟩
 have hl:0≤ rlog R:=QM (by linarith)
 have hc:max C 0≤ max C 0/rlog 2*rlog R:=by
   calc
     _=max C 0/rlog 2*rlog 2:=(div_mul_cancel₀ _ jg.ne').symm
     _≤_:=Qa (Q1 (by norm_num) hR)
       (Q3 (le_max_right _ _) jg.le)
 have hh:eulerProduct W R≤8*ρ*rlog R+C:=hC R hR
 dsimp [A]
 linarith [le_max_left C 0]

private lemma eventual_eulerProduct_le_scale {W L:ℕ} (hW:0 < W) (hL:0 < L) :
   ∀ᶠ R:ℝ in atTop,eulerProduct W R≤(9*(L:ℝ))*boxScale W L R:=by
 obtain ⟨C,hC⟩:=sifted_euler_product_le hW
 have hg:=(tendsto_boxScale_atTop (L:=1) hW Nat.one_pos).eventually_ge_atTop C
 filter_upwards [eventually_ge_atTop (2:ℝ),hg] with R hR hc
 have o0:eulerProduct W R≤8*((W.totient:ℝ)/W)*rlog R+C:=hC R hR
 simp only [boxScale,Nat.cast_one,div_one] at hc
 have hl:(L:ℝ)≠0:=QE.mpr hL.ne'
 have he:9*(L:ℝ)*boxScale W L R=9*((W.totient:ℝ)/W)*rlog R:=by
   unfold boxScale
   calc
     _=9*((((W.totient:ℝ)/W)*rlog R/L)*L):=by ring
     _=_:=by rw [div_mul_cancel₀ _ hl]; ring
 rw [he]
 linarith only [hc,o0]

private lemma normalized_error_bound {a b A U K C ε:ℝ} {n:ℕ}
   (hU:0 < U) (hA:0≤ A) (hK:0≤ K) (hC:0≤ C) (hε:0≤ ε)
   (h:|a-b| ≤ C*A^n*ε) (sy:A≤ K*U) :
   |a/U^n-b/U^n| ≤ C*K^n*ε:=by
 rw [<- sub_div,abs_div,Qu (pow_pos hU _),div_le_iff₀ (pow_pos hU _)]
 calc
   _≤ C*A^n*ε:=h
   _≤ C*(K*U)^n*ε:=
     Qb (Qa (pow_le_pow_left₀ hA sy _) hC) hε
   _=_:=by rw [mul_pow]; ring

private lemma exists_sieve_model_approximation {ι:Type*} [Fintype ι] [DecidableEq ι]
   {L:ℕ} (hL:0 < L) (c:(ι → Fin L) → ℝ) {ε:ℝ} (hε:0 < ε) :
   ∃ D:ℕ,2≤ D ∧ ∀ W:ℕ,0 < W → (∀ p≤ D,p.Prime → p∣W) →
     ∀ᶠ R:ℝ in atTop,∀ m:Option ι,
       |modelMoment W R (boxArrayWeight R c) m/boxScale W L R^sieveDegree m -
         boxMoment c m (λ _↦ 1)| ≤ ε:=by
 classical
 let C:=coefficientBound c
 let K:ℝ:=8*Fintype.card (Finset ι × Finset ι)
 let B:ℝ:=C^2*(9*(L:ℝ))^(Fintype.card ι+1)
 have hB:0≤ B:=by dsimp [B]; positivity
 have ht:Tendsto (λ D:ℕ↦ K/(D:ℝ)) atTop (𝓝 0):=
   (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop K
 have p2:Tendsto (λ D:ℕ↦ B*(exp (K/(D:ℝ))-1)) atTop (𝓝 0):=by
   have he:=Real.tendsto_exp_nhds_zero_nhds_one.comp ht
   simpa only [W4,sub_self,mul_zero] using (he.sub (Zg (x:=(1:ℝ)))).const_mul B
 obtain ⟨D,hD,b4⟩:=((eventually_ge_atTop (2:ℕ)).and
   (p2.eventually (eventually_lt_nhds (show (0:ℝ) < ε/2 by linarith)))).exists
 refine ⟨D,hD,λ W hW ek↦ ?_⟩
 apply eventually_all.mpr
 intro m
 let n:=sieveDegree m
 let U:=boxScale W L
 let Tail:=exp (K/(D:ℝ))-1
 have o3:0≤ Tail:=QN.mpr (Real.one_le_exp_iff.mpr (by dsimp [K]; positivity))
 have hK:(1:ℝ)≤9*(L:ℝ):=by
   have hh:(1:ℝ)≤ L:=by exact_mod_cast hL
   linarith
 have hn:n≤ Fintype.card ι+1:=by cases m <;> simp [n,sieveDegree]
 have kw:=tendsto_normalized_boxMoment hW c m
 have z5:∀ᶠ   R:ℝ in atTop,
     |boxMoment c m (λ j↦ boxMass W R j/U R) -
       boxMoment c m (λ _↦ 1)| < ε/2:=by
   simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp kw _ (show (0:ℝ) < ε/2 by linarith)
 filter_upwards [eventually_gt_atTop (1:ℝ),eventual_eulerProduct_le_scale hW hL,z5]
   with R hR hA gj
 have hU:0 < U R:=boxScale_pos hW hL hR
 have rp:0 < U R^n:=pow_pos hU _
 have hC:0≤ C:=(coefficientBound_pos c).le
 let T:=siftPrimes W R
 let v:(T → Finset ι × Finset ι) → ℝ:=fun z=>
   boxArrayWeight R c (λ p↦ (z p).1)*boxArrayWeight R c (λ p↦ (z p).2)
 have hv:∀ z,|v z| ≤ C^2:=by
   intro z
   dsimp only [v]
   rw [abs_mul,pow_two]
   exact mul_le_mul
     (abs_tupleBoxWeight_le hR.le c hC (abs_coeff_le_bound c) _)
     (abs_tupleBoxWeight_le hR.le c hC (abs_coeff_le_bound c) _) (Qg _) hC
 have h:=global_sieve_kernel_difference hD ek R m v (Qk C) hv
 have hd:(∑ z:T → Finset ι × Finset ι,v z *
     ∏ p:T,diagonal (primeFactor p) m (z p))=boxMoment c m (boxMass W R):=
   diagonal_eq_boxMoment hR.le c m
 rw [hd] at h
 have kx:|modelMoment W R (boxArrayWeight R c) m -
     boxMoment c m (boxMass W R)| ≤ C^2*eulerProduct W R^n*Tail:=h
 have fy:boxMoment c m (λ j↦ boxMass W R j/U R) =
     boxMoment c m (boxMass W R)/U R^n:=by
   have he:boxMass W R=fun j:Fin L=>U R*(boxMass W R j/U R):=by
     funext j
     rw [mul_div_left_comm,div_self hU.ne',mul_one]
   have hm:=boxMoment_scale c m (U R) (λ j↦ boxMass W R j/U R)
   rw [<- he] at hm
   exact (eq_div_iff rp.ne').mpr (by rw [mul_comm]; exact hm.symm)
 have a4:=normalized_error_bound hU (le_trans Qq (eulerProduct_ge_one W R))
   (Qq.trans hK) (Qk C) o3 kx hA
 rw [<- fy] at a4
 have cy:_≤ B*Tail:=a4.trans
   (Qb (Qa (pow_le_pow_right₀ hK hn) (Qk C)) o3)
 have d4:=ZM
   (modelMoment W R (boxArrayWeight R c) m/U R^n)
   (boxMoment c m (λ j↦ boxMass W R j/U R))
   (boxMoment c m (λ _↦ 1))
 exact d4.trans (by linarith only [cy,gj,b4])

private noncomputable def sieveRadius (X:ℝ):ℝ:=X^(1/8:ℝ)

private lemma tendsto_sieveRadius:Tendsto sieveRadius atTop atTop:=
 tendsto_rpow_atTop (by norm_num)

private lemma sieveRadius_sq {X:ℝ} (hX:0≤ X) :
   sieveRadius X^(2:ℕ)=X^(1/4:ℝ):=by
 unfold sieveRadius
 rw [<- rpow_natCast,<- Real.rpow_mul hX]
 norm_num

private lemma eventually_sieveRadius_geometry :
   ∀ᶠ X:ℝ in atTop,2≤ sieveRadius X ∧ sieveRadius X≤ X/2:=by
 have p8:=(tendsto_rpow_atTop (y:=7/8) (by norm_num)).eventually_ge_atTop 2
 filter_upwards [tendsto_sieveRadius.eventually_ge_atTop 2,p8,eventually_ge_atTop (0:ℝ)]
   with X hX a7 j9
 refine ⟨hX,(le_div_iff₀ (by norm_num:(0:ℝ) < 2)).mpr ?_⟩
 calc
   sieveRadius X*2≤ X^(1/8:ℝ)*X^(7/8:ℝ):=
     Qa a7 (by exact zero_le_two.trans hX)
   _=X:=by rw [<- Real.rpow_add_of_nonneg j9 (by norm_num) (by norm_num)]; norm_num

private lemma eventually_log_power_le_rpow (a:ℝ) {b c:ℝ} (hb:0 < b) (hc:0 < c) :
   ∀ᶠ t:ℝ in atTop,rlog t^a≤ c*t^b:=by
 have ht:=(isLittleO_log_rpow_rpow_atTop a hb).bound hc
 filter_upwards [ht,eventually_ge_atTop (1:ℝ)] with t h aj
 have hn:0≤ rlog t:=QM aj
 simpa only [Wb (Qp hn _),
   Wb (Qp (Qq.trans aj) _)] using h

private lemma eventually_rpow_quarter_bv_range {A B:ℝ} (hA:0 < A) :
   ∀ᶠ t:ℝ in atTop,
     A*t^(1/4:ℝ)≤ t ∧ A*t^(1/4:ℝ)≤ sqrt t/rlog t^B:=by
 have h₁:=(tendsto_rpow_atTop (y:=3/4) (by norm_num)).eventually_ge_atTop A
 have h₂:=eventually_log_power_le_rpow B (b:=1/4) (by norm_num) (Xv.mpr hA)
 filter_upwards [h₁,h₂,eventually_gt_atTop (1:ℝ)] with t aj v2 ht
 have v3:0 < t:=by linarith
 have a7:0≤ t^(1/4:ℝ):=Qp v3.le _
 constructor
 · calc
     A*t^(1/4:ℝ)≤ t^(3/4:ℝ)*t^(1/4:ℝ):=
       Qb aj a7
     _=t:=by rw [<- rpow_add v3]; norm_num
 · rw [le_div_iff₀ (Qz (log_pos ht) _),Real.sqrt_eq_rpow]
   calc
     A*t^(1/4:ℝ)*rlog t^B ≤
         A*t^(1/4:ℝ)*(A⁻¹*t^(1/4:ℝ)):=
       Qa v2 (Qe hA.le a7)
     _=t^(1/4:ℝ)*t^(1/4:ℝ):=by
       rw [mul_mul_mul_comm,mul_inv_cancel₀ hA.ne',one_mul]
     _=t^(1/2:ℝ):=by rw [<- rpow_add v3]; norm_num

private lemma quarter_growth_of_endpoint {X t:ℝ} (hX:0≤ X) (ht:X/2≤ t) :
   sieveRadius X^(2:ℕ)≤2*t^(1/4:ℝ):=by
 have p2:0≤ t:=by linarith
 rw [sieveRadius_sq hX]
 calc
   X^(1/4:ℝ)≤(2*t)^(1/4:ℝ):=
     Real.rpow_le_rpow hX (by linarith) (by norm_num)
   _=(2:ℝ)^(1/4:ℝ)*t^(1/4:ℝ):=Real.mul_rpow (by norm_num) p2
   _≤_:=by
     refine Qb ?_ (Qp p2 _)
     conv_rhs=>rw [<- rpow_one (2:ℝ)]
     exact rpow_mono_exp (by norm_num) (by norm_num)

private lemma tendsto_endpoint {η:ℝ} (hη:0 < η) (c:ℕ) :
   Tendsto (λ X:ℝ↦ η*X+(c:ℝ)) atTop atTop:=
 (tendsto_id.const_mul_atTop hη).atTop_add Zg

private lemma eventual_bv_sieve_cutoff {W:ℕ} (hW:0 < W) (B:ℝ) {η:ℝ}
   (hη:(1/2:ℝ)≤ η) (c:ℕ) :
   ∀ᶠ X:ℝ in atTop,
     let t:=η*X+(c:ℝ)
     (⌊(W:ℝ)*sieveRadius X^(2:ℕ)⌋₊:ℝ)≤ t ∧
     ⌊(W:ℝ)*sieveRadius X^(2:ℕ)⌋₊≤⌊sqrt t/rlog t^B⌋₊:=by
 have ng:0 < η:=by linarith
 have jq:(0:ℝ) < W:=Qj.mpr hW
 have h:=(tendsto_endpoint ng c).eventually
   (eventually_rpow_quarter_bv_range (B:=B) (show 0 < 2*(W:ℝ) by positivity))
 filter_upwards [h,eventually_ge_atTop (0:ℝ)] with X hQ hX
 let t:=η*X+(c:ℝ)
 have ht:X/2≤ t:=by
   dsimp [t]
   nlinarith [Qe (QN.mpr hη) hX,Qf (α:=ℝ) c]
 have a3:(W:ℝ)*sieveRadius X^(2:ℕ)≤(2*(W:ℝ))*t^(1/4:ℝ):=by
   have e8:=Qa (quarter_growth_of_endpoint hX ht) jq.le
   simpa only [<- mul_assoc,mul_comm (W:ℝ) 2] using e8
 have hf:(⌊(W:ℝ)*sieveRadius X^(2:ℕ)⌋₊:ℝ)≤(W:ℝ)*sieveRadius X^(2:ℕ):=
   Q6 (by positivity)
 exact ⟨hf.trans (a3.trans hQ.1),X2 (hf.trans (a3.trans hQ.2))⟩

private noncomputable def sieveWeightAt {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (W:ℕ) (R:ℝ) (c:(ι → Fin L) → ℝ) (h:ι → ℕ):ℕ → ℝ:=
 observedWeight h (expandedWeight (λ p:siftPrimes W R↦ (p:ℕ)) (boxArrayWeight R c))

private noncomputable def sieveInterval (W ν:ℕ) (X:ℝ):Finset ℕ:=
 (finIoc ⌊X/2⌋₊ ⌊X⌋₊).filter (λ n↦ n ≡ ν [MOD W])

private noncomputable def observedMomentAt {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (W ν:ℕ) (X:ℝ) (c:(ι → Fin L) → ℝ) (h:ι → ℕ) (m:Option ι):ℝ:=
 ∑ n∈sieveInterval W ν X,sieveWeightAt W (sieveRadius X) c h n^2*observable h m n

private lemma apply_observed_error {ι:Type*} [Fintype ι] [DecidableEq ι] {L W ν:ℕ}
   (hW:0 < W) (h:ι → ℕ) (a2:∀ i,(ν+h i).Coprime W) {X:ℝ}
   (hX:0≤ X) (hR:1≤ sieveRadius X) (ru:sieveRadius X≤ X/2)
   (b1:∀ p,p.Prime → ¬ p∣W → Injective (λ i↦ h i % p))
   (c:(ι → Fin L) → ℝ) (m:Option ι) :
   let R:=sieveRadius X;
   let T:=siftPrimes W R;
   let coeff:=expandedWeight (λ p:T↦ (p:ℕ)) (boxArrayWeight R c);
   let S:Finset (T → Finset ι):=Finset.univ.filter (λ d↦ coeff d≠0);
   |observedMomentAt W ν X c h m -
       ((X/2)/m.elim (W:ℝ) (λ _↦ (W.totient:ℝ))) *
       modelMoment W R (boxArrayWeight R c) m| ≤
     (coefficientBound c*eulerProduct W R^Fintype.card ι)^2 *
       (∑ de∈S ×ˢ S,termError h m (X/2) X (modulus W (λ p↦ de.1 p ∪ de.2 p))):=by
 classical
 dsimp only
 let R:=sieveRadius X
 let T:=siftPrimes W R
 let C:=coefficientBound c
 let A:=eulerProduct W R
 have hC:=(coefficientBound_pos c).le
 have hA:=(eulerProduct_ge_one W R).trans' Qq
 have ha:∀ d,|expandedWeight (λ p:T↦ (p:ℕ)) (boxArrayWeight R c) d| ≤ C*A^Fintype.card ι:=by
   intro d
   change _≤ C*eulerProduct W R^Fintype.card ι
   rw [<- eulerProduct_subtype W R]
   exact expandedWeight_abs_le (λ p hp↦ (siftPrimes_prime hp).two_le)
     (boxArrayWeight R c) hC (λ a↦ abs_tupleBoxWeight_le hR c hC (abs_coeff_le_bound c) _) d
 have he:=sieve_observed_difference_le hW h a2 (show 0≤ X/2 by linarith)
   (show X/2≤ X by linarith) ru
   (λ p hp↦ b1 p (siftPrimes_prime hp) (siftPrimes_not_dvd hp))
   (boxArrayWeight R c) m (Qe hC (Q8 hA _)) ha
 dsimp only at he
 rw [show X-X/2=X/2 by ring] at he
 exact he

private lemma eventually_observed_none_error {ι:Type*} [Fintype ι] [DecidableEq ι] {W ν L:ℕ}
   (hW:0 < W) (hL:0 < L) (h:ι → ℕ) (a2:∀ i,(ν+h i).Coprime W)
   (b1:∀ p,p.Prime → ¬ p∣W → Injective (λ i↦ h i % p))
   (c:(ι → Fin L) → ℝ) (hc:∀ a,L < ∑ i,((a i).val+1) → c a=0) :
   ∀ᶠ X:ℝ in atTop,
     |observedMomentAt W ν X c h none -
       (X/2/(W:ℝ)) *
       modelMoment W (sieveRadius X) (boxArrayWeight (sieveRadius X) c) none| ≤ X:=by
 classical
 obtain ⟨A₀,fi,hA⟩:=exists_eulerProduct_log_bound hW
 let k:=Fintype.card ι
 let C:=coefficientBound c
 let K:=2*C^2*A₀^(4*k)
 have hK:0 < K:=by
   have hC:0 < C:=coefficientBound_pos c
   dsimp [K]
   positivity
 have a5:=eventually_log_power_le_rpow (↑(4*k:ℕ)) (b:=1/2) (by norm_num) (Xv.mpr hK)
 filter_upwards [eventually_sieveRadius_geometry,eventually_ge_atTop (1:ℝ),a5] with X d6 hX ax
 let R:=sieveRadius X
 let A:=eulerProduct W R
 let T:=siftPrimes W R
 let coeff:=expandedWeight (λ p:T↦ (p:ℕ)) (boxArrayWeight R c)
 let S:Finset (T → Finset ι):=Finset.univ.filter (λ d↦ coeff d≠0)
 have s8:1≤ R:=one_le_two.trans d6.1
 have rx:0≤ R:=Qq.trans s8
 have sz:0≤ A:=Qq.trans (eulerProduct_ge_one W R)
 have hp:∀ p∈T,Nat.Prime p:=fun p hp=>siftPrimes_prime hp
 have q9:=count_supported_selectors     (T:=T) (λ p a6↦  (hp p a6).two_le)  rx  S
   (λ   d hd↦ expandedWeight_support (λ   p a6↦ (hp p a6).pos)
     (boxArrayWeight R c) R (λ _ hr↦ boxArrayWeight_support (λ p a6↦ (hp p a6).pos)
       hL s8 c hc hr) (Qc.mp hd).2)
 rw [eulerProduct_subtype] at q9
 have i6:=apply_observed_error hW h a2 (Qq.trans hX) s8 d6.2 b1 c none
 dsimp only at i6
 have a8:(∑ de∈S ×ˢ S,termError h none (X/2) X
     (modulus W (λ p↦ de.1 p ∪ de.2 p)))=2*(S.card:ℝ)^2:=by
   simp only [termError,Option.elim_none,sum_const,nsmul_eq_mul,
     Finset.card_product,cast_mul]
   ring
 have h₁:=i6.trans     (show (C*A^k)^2 *
     (∑ de∈S ×ˢ S,termError h none (X/2) X
       (modulus W (λ p↦ de.1 p ∪ de.2 p))) ≤
     2*C^2*R^2*A^(4*k) by
     rw [a8]
     calc
       _≤(C*A^k)^2*(2*(R*A^k)^2):=
         Qa                        (Qa
           (pow_le_pow_left₀ (Qf _) q9 2) (by norm_num)) (Qk _)
       _=_:=by rw [pow_mul]; ring)
 have gf:rlog R≤ rlog X:=Q1 (by linarith) (by linarith only [d6.2,hX])
 have sx:A≤ A₀*rlog X:=(hA R d6.1).trans (Qa gf fi.le)
 rw [rpow_natCast] at ax
 apply h₁.trans
 calc
   _≤2*C^2*R^2*(A₀*rlog X)^(4*k):=
     Qa (pow_le_pow_left₀ sz sx _) (by positivity)
   _=K*(R^2*rlog X^(4*k)):=by unfold K; rw [mul_pow]; ring
   _≤ K*(R^2*(K⁻¹*X^(1/2:ℝ))):=by
     exact Qa (Qa ax (Qk _)) hK.le
   _=X^(3/4:ℝ):=by
     rw [show R^2=X^(1/4:ℝ) from sieveRadius_sq (by linarith)]
     calc
       _=(K*K⁻¹)*(X^(1/4:ℝ)*X^(1/2:ℝ)):=by ring
       _=_:=by rw [mul_inv_cancel₀ hK.ne',one_mul,<- rpow_add (by linarith)]; norm_num
   _≤ X:=(rpow_mono_exp hX (by norm_num:(3/4:ℝ)≤1)).trans_eq (rpow_one _)

private lemma bv_coefficient_cancellation {C A D t l:ℝ} (hl:0 < l) (k:ℕ) :
   (C*(A*l)^k)^2*(D*(t/l^(2*k+2))) =
     ((C*A^k)^2*D)*(t/l^2):=by
 have he:l^(2*k)=(l^k)^2:=by rw [<- pow_mul,XG]
 rw [mul_pow,pow_add,he]
 field_simp
 ring

private lemma endpoint_error_arithmetic {X t l K:ℝ} (hX:0≤ X) (ht:0≤ t) (s0:t≤2*X)
   (hl:1≤ l) (hK:0≤ K) (sp:4*K≤ l):K*(t/l^2)≤ X/2:=by
 have aw:0 < l:=by linarith
 have w7:l≤ l^2:=by nlinarith [Qe aw.le (QN.mpr hl)]
 rw [<- mul_div_assoc,div_le_iff₀ (X7 aw)]
 have h₁:=Qa s0 hK
 have h₂:=Qb (sp.trans w7) (show 0≤ X/2 by linarith)
 nlinarith only [h₁,h₂]

private lemma eventually_endpoint_weighted_error {ι:Type*} [Fintype ι] [DecidableEq ι] {W L:ℕ}
   (hW:0 < W) (hbv:HasBombieriVinogradov) (c:(ι → Fin L) → ℝ)
   {η:ℝ} (io:(1/2:ℝ)≤ η) (nf:η≤1) (v:ℕ) :
   ∀ᶠ X:ℝ in atTop,
     let R:=sieveRadius X;
     let t:=η*X+(v:ℝ);
     (coefficientBound c*eulerProduct W R^Fintype.card ι)^2 *
       (∑ s∈(Finset.univ:Finset (Finset (siftPrimes W R))).filter
         (λ s↦ (primeProd s:ℝ)≤ R^2),
         (Fintype.card (Finset ι × Finset ι):ℝ)^s.card *
         maxAPError t (W*primeProd s))≤ X/2:=by
 classical
 let k:=Fintype.card ι
 let K:=Fintype.card (Finset ι × Finset ι)
 let j:=2*k+2
 let d:=K^2
 let C:=coefficientBound c
 have hC:0≤ C:=(coefficientBound_pos c).le
 obtain ⟨A₀,fi,fe⟩:=exists_eulerProduct_log_bound hW
 obtain ⟨B,Cbv,tz,a3⟩:=weighted_progression_from_bv hbv d j
 let D:=(1/(W.totient:ℝ))*A₀^d
 have hD:0≤ D:=by dsimp [D]; positivity
 let N:=sqrt (3*Cbv*D)
 let Tail:=(C*A₀^k)^2*N
 have o3:0≤ Tail:=by dsimp [Tail,N]; positivity
 have hη:0 < η:=by linarith
 have ht:=tendsto_endpoint hη v
 have a5:=Real.tendsto_log_atTop.comp ht
 filter_upwards [eventually_sieveRadius_geometry,eventually_ge_atTop ((v:ℝ)+1),
   eventual_bv_sieve_cutoff hW B io v,ht.eventually_ge_atTop 2,
   a5.eventually_ge_atTop 1,a5.eventually_ge_atTop (4*Tail)] with X d6 hX m9 v2 u2 p7
 dsimp only [Function.comp_apply] at v2 u2 p7
 dsimp only
 let R:=sieveRadius X
 let T:=siftPrimes W R
 let A:=eulerProduct W R
 let t:ℝ:=η*X+v
 let Z:=(Finset.univ:Finset (Finset T)).filter (λ s↦ (primeProd s:ℝ)≤ R^2)
 let Q:=⌊(W:ℝ)*R^(2:ℕ)⌋₊
 let q:Finset T → ℕ:=fun s=>W*primeProd s
 let w:Finset T → ℝ:=fun s=>(K:ℝ)^s.card
 have j9:0≤ X:=by linarith [Qf (α:=ℝ) v]
 have v3:0≤ t:=by linarith only [v2]
 have s0:t≤2*X:=by
   dsimp only [t]
   have e8:=Qb nf j9
   linarith only [e8,hX]
 have rt:R≤ t:=d6.2.trans (by
   dsimp [t]
   nlinarith [Qe (QN.mpr io) j9,Qf (α:=ℝ) v])
 have hA:0≤ A:=Qq.trans (eulerProduct_ge_one W R)
 have t1:A≤ A₀*rlog t:=(fe R d6.1).trans
   (Qa (Q1 (by linarith only [d6.1]) rt) fi.le)
 have hp:∀ p∈T,p.Prime:=fun p hp=>siftPrimes_prime hp
 have z3:∀ p∈T,¬ p∣W:=fun p hp=>siftPrimes_not_dvd hp
 have e1:Injective q:=fun s t he=>
   primeProd_injective hp (Z7 hW he)
 have f1:∀ s∈Z,q s∈finIcc 1 Q:=by
   intro s hs
   have j4:0 < primeProd s:=Z2 (λ p _↦ (hp p p.2).pos)
   refine Finset.mem_Icc.mpr ⟨ZA hW j4,X2 ?_⟩
   change (↑(W*primeProd s):ℝ)≤_
   rw [cast_mul]
   exact Qa (Qc.mp hs).2 (Qf W)
 have t3:=totient_moment_subsets_le hW hp z3 K Z
 rw [eulerProduct_subtype] at t3
 have p0:∑     s∈Z,(w s)^2/((q s).totient:ℝ)≤ D*rlog t^d:=
   t3.trans   (by
     calc
       _≤(1/(W.totient:ℝ))*(A₀*rlog t)^d:=
         Qa (pow_le_pow_left₀ hA t1 _) (by positivity)
       _=_:=by dsimp [D]; rw [mul_pow]; ring)
 have sv:∑ s∈Z,w s*maxAPError t (q s)≤ N*(t/(rlog t)^j):=
   a3 Z q w v2 u2 m9.1 m9.2 e1.injOn f1 hD p0
 have hE:0≤∑ s∈Z,w s*maxAPError t (q s):=
   sum_nonneg (λ s _↦ Qe (Q8 (Qf K) _) (maxAPError_nonneg _ _))
 have f4:(C*A^k)^2≤(C*(A₀*rlog t)^k)^2:=
   pow_le_pow_left₀ (Qe hC (Q8 hA _))
     (Qa (pow_le_pow_left₀ hA t1 _) hC) 2
 change (C*A^k)^2*(∑ s∈Z,w s*maxAPError t (q s))≤ X/2
 calc
   _≤(C*(A₀*rlog t)^k)^2*(N*(t/(rlog t)^j)):=
     mul_le_mul f4 sv hE (Qk _)
   _=Tail*(t/rlog t^2):=bv_coefficient_cancellation (by linarith) k
   _≤_:=endpoint_error_arithmetic j9 v3 s0 u2 o3 p7

private lemma eventually_observed_some_error {ι:Type*} [Fintype ι] [DecidableEq ι] {W ν L:ℕ}
   (hW:0 < W) (hL:0 < L) (hbv:HasBombieriVinogradov)
   (h:ι → ℕ) (a2:∀ i,(ν+h i).Coprime W)
   (b1:∀ p,p.Prime → ¬ p∣W → Injective (λ i↦ h i % p))
   (c:(ι → Fin L) → ℝ) (hc:∀ a,L < ∑ i,((a i).val+1) → c a=0) (m:ι) :
   ∀ᶠ X:ℝ in atTop,
     |observedMomentAt W ν X c h (some m) -
       (X/2/(W.totient:ℝ)) *
       modelMoment W (sieveRadius X) (boxArrayWeight (sieveRadius X) c) (some m)| ≤ X:=by
 classical
 have q2:=eventually_endpoint_weighted_error hW hbv c (η:=1) (by norm_num) le_rfl (h m)
 have x5:=eventually_endpoint_weighted_error hW hbv c (η:=1/2) le_rfl (by norm_num) (h m)
 filter_upwards [eventually_sieveRadius_geometry,eventually_ge_atTop (0:ℝ),q2,x5]
   with X d6 hX q2 x5
 dsimp only at q2 x5
 let R:=sieveRadius X
 let T:=siftPrimes W R
 let coeff:=expandedWeight (λ p:T↦ (p:ℕ)) (boxArrayWeight R c)
 let S:Finset (T → Finset ι):=Finset.univ.filter (λ d↦ coeff d≠0)
 let F:=(coefficientBound c*eulerProduct W R^Fintype.card ι)^2
 have s8:1≤ R:=one_le_two.trans d6.1
 have hp:∀ p∈T,Nat.Prime p:=fun p hp=>siftPrimes_prime hp
 have hs:∀ d∈S,(primeProd (selectedPrimes d):ℝ)≤ R:=fun d hd=>
   (expandedWeight_support (λ p a6↦ (hp p a6).pos)
     (boxArrayWeight R c) R (λ _ hr↦ boxArrayWeight_support (λ p a6↦ (hp p a6).pos)
       hL s8 c hc hr) (Qc.mp hd).2).2
 have od:=selector_pair_sum_by_modulus (λ p a6↦ (hp p a6).pos) S W hs
   (maxAPError (X+h m)) (maxAPError_nonneg _)
 have oc:=selector_pair_sum_by_modulus (λ p a6↦ (hp p a6).pos) S W hs
   (maxAPError (X/2+h m)) (maxAPError_nonneg _)
 have i6:=apply_observed_error hW h a2 hX s8 d6.2 b1 c (some m)
 dsimp only at i6
 refine i6.trans ?_
 change F*(∑ de∈S ×ˢ S,
   (maxAPError (X+h m) (modulus W (λ p↦ de.1 p ∪ de.2 p)) +
   maxAPError (X/2+h m) (modulus W (λ p↦ de.1 p ∪ de.2 p))))≤ X
 rw [sum_add_distrib,mul_add]
 rw [one_mul] at q2
 rw [show (1/2:ℝ)*X=X/2 by ring] at x5
 have hF:0≤ F:=Qk _
 have g6:=(Qa od hF).trans q2
 have qt:=(Qa oc hF).trans x5
 linarith only [g6,qt]

private noncomputable def sieveMomentScale {ι:Type*} [Fintype ι] (W L:ℕ) (X:ℝ)
   (m:Option ι):ℝ:=
 (X/2/m.elim (W:ℝ) (λ _↦ (W.totient:ℝ))) *
   boxScale W L (sieveRadius X)^sieveDegree m

private lemma sieveMomentScale_ratio {ι:Type*} [Fintype ι] {W L:ℕ}
   (hW:0 < W) (hL:0 < L) {X:ℝ} (hX:0 < X) (m:ι) :
   sieveMomentScale W L X (some m) =
   sieveMomentScale W L X (none:Option ι)*(rlog X/(8*(L:ℝ))):=by
 have jq:(W:ℝ)≠0:=QE.mpr hW.ne'
 have hφ:(W.totient:ℝ)≠0:=QE.mpr (Qr.mpr hW).ne'
 have ez:(L:ℝ)≠0:=QE.mpr hL.ne'
 simp only [sieveMomentScale,sieveDegree,Option.elim_some,Option.elim_none,Nat.add_zero,pow_succ]
 have he:boxScale W L (sieveRadius X) =
     ((W.totient:ℝ)/W)*(rlog X/(8*(L:ℝ))):=by
   unfold boxScale sieveRadius
   rw [log_rpow hX]
   field_simp
 rw [he]
 field_simp

private lemma combine_model_and_observed {e X α U a b c:ℝ} {d:ℕ}
   (hα:0≤ α) (hU:0 < U) (hX:X≤ e*(α*U^d))
   (b5:|a-α*b| ≤ X) (qx:|b/U^d-c| ≤ e) :
   (c-2*e)*(α*U^d)≤ a ∧ a≤(c+2*e)*(α*U^d):=by
 have js:0 < U^d:=pow_pos hU _
 obtain ⟨hl,hu⟩:=Zk.mp qx
 have d5:(c-e)*U^d≤ b:=(le_div_iff₀ js).mp (by linarith)
 have f8:b≤(c+e)*U^d:=(div_le_iff₀ js).mp (by linarith)
 have kv:=Qa d5 hα
 have md:=Qa f8 hα
 obtain ⟨rg,rd⟩:=Zk.mp b5
 constructor <;> nlinarith only [kv,md,rg,rd,hX]

private lemma eventually_sieve_moment_between {ι:Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
   {W ν L:ℕ} (hW:0 < W) (hL:0 < L) (hbv:HasBombieriVinogradov)
   (h:ι → ℕ) (a2:∀ i,(ν+h i).Coprime W)
   (b1:∀ p,p.Prime → ¬ p∣W → Injective (λ i↦ h i % p))
   (c:(ι → Fin L) → ℝ) (hc:∀ a,L < ∑ i,((a i).val+1) → c a=0) {ε:ℝ} (hε:0 < ε)
   (p6:∀ᶠ     R:ℝ in atTop,∀ m:Option ι,
     |modelMoment W R (boxArrayWeight R c) m/boxScale W L R^sieveDegree m -
       boxMoment c m (λ _↦ 1)| ≤ ε) :
   ∀ᶠ X:ℝ in atTop,∀ m:Option ι,
     (boxMoment c m (λ _↦ 1)-2*ε)*sieveMomentScale W L X m
      ≤ observedMomentAt W ν X c h m ∧
     observedMomentAt W ν X c h m
      ≤(boxMoment c m (λ _↦ 1)+2*ε)*sieveMomentScale W L X m:=by
 let U:ℝ → ℝ:=fun X=>boxScale W L (sieveRadius X)
 have hU:=(tendsto_boxScale_atTop hW hL).comp tendsto_sieveRadius
 have z1:∀ᶠ   X:ℝ in atTop,∀ m:Option ι,
     |observedMomentAt W ν X c h m -
       (X/2/m.elim (W:ℝ) (λ _↦ (W.totient:ℝ))) *
         modelMoment W (sieveRadius X) (boxArrayWeight (sieveRadius X) c) m| ≤ X:=by
   apply eventually_all.mpr
   intro m
   cases m with
   | none=>exact eventually_observed_none_error hW hL h a2 b1 c hc
   | some m=>exact eventually_observed_some_error hW hL hbv h a2 b1 c hc m
 filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_sieveRadius.eventually p6,
   hU.eventually_ge_atTop (1:ℝ),hU.eventually_ge_atTop (2*(W:ℝ)/ε),z1]
   with X hX hb jr ro ha
 intro m
 let P:=m.elim (W:ℝ) (λ _↦ (W.totient:ℝ))
 have hP:0 < P:=by
   cases m
   · exact Qj.mpr hW
   · exact Qj.mpr (Qr.mpr hW)
 have se:P≤(W:ℝ):=by
   cases m
   · exact le_rfl
   · exact QD.mpr (Nat.totient_le W)
 have mg:1≤ sieveDegree m:=by
   have hk:=XT.mpr (inferInstance:Nonempty ι)
   unfold sieveDegree
   omega
 have gz:0 < U X:=lt_of_lt_of_le zero_lt_one jr
 have a7:U X≤ U X^sieveDegree m:=
   (pow_one (U X)).symm.trans_le (pow_le_pow_right₀ jr mg)
 have fk:2*P≤ ε*U X^sieveDegree m:=by
   have h₁:2*(W:ℝ)≤ U X*ε:=(div_le_iff₀ hε).mp ro
   have h₂:=Qb a7 hε.le
   have h₃:=Qa se (by norm_num:(0:ℝ)≤2)
   linarith only [h₁,h₂,h₃]
 have hα:0≤ X/2/P:=Q3
   (Q3 hX.le (show (0:ℝ)≤2 by norm_num)) hP.le
 have rl:X≤  ε*(X/2/P*U X^sieveDegree m):=by
   have hh:=Qa fk hα
   have he:X/2/P*(2*P)=X:=by
     calc
       _=(X/2*2/P)*P:=by ring
       _=X/2*2:=div_mul_cancel₀ _ hP.ne'
       _=X:=by ring
   rw [he] at hh
   exact hh.trans_eq (by ring)
 exact combine_model_and_observed hα gz rl (ha m) (hb m)

private lemma maynard_moment_gap_algebra {r I J L s ℓ b c:ℝ}
   (hr:0≤ r) (hI:0 < I) (hL:0 < L) (hs:0 < s) (hℓ:0 < ℓ)
   (hJ:128*(r+1)*I < J/L) (hb:b≤2*I*s)
   (hc:(J/2)*(s*(ℓ/(8*L)))≤ c) :
   r*(2*ℓ)*b < c:=by
 have u4:0 < s*ℓ:=mul_pos hs hℓ
 have hj:4*r*I < (J/L)/16:=by
   nlinarith only [hJ,hI,Qe hr hI.le]
 have hh:=mul_lt_mul_of_pos_right hj u4
 have he:(J/L)/16*(s*ℓ)=(J/2)*(s*(ℓ/(8*L))):=by ring
 calc
   _≤(r*(2*ℓ))*(2*I*s):=
     Qa hb (Qe hr (by positivity))
   _=(4*r*I)*(s*ℓ):=by ring
   _ < (J/2)*(s*(ℓ/(8*L))):=hh.trans_eq he
   _≤_:=hc

private lemma small_error_budget {k:ℕ} {I:ℝ} (hI:0 < I) :
   ∃ ε:ℝ,0 < ε ∧ 2*ε≤ I ∧ (k:ℝ)*(2*ε)≤ I/2:=by
 have hk:(0:ℝ)≤ k:=Qf k
 let ε:=I/(4*((k:ℝ)+1))
 have b6:(0:ℝ) < 4*((k:ℝ)+1):=by linarith
 refine ⟨ε,div_pos hI b6,?_,?_⟩
 · change 2*(I/(4*((k:ℝ)+1)))≤ I
   rw [<- mul_div_assoc,div_le_iff₀ b6]
   nlinarith [Qe hk hI.le]
 · change (k:ℝ)*(2*(I/(4*((k:ℝ)+1))))≤ I/2
   rw [<- mul_div_assoc,<- mul_div_assoc,div_le_iff₀ b6]
   ring_nf
   linarith

private lemma maynard_affine_for_weight {r k L:ℕ} (hk:0 < k) (hL:0 < L)
   (c:(Fin k → Fin L) → ℝ)
   (hc:∀ a,L < ∑ i:Fin k,((a i).val+1) → c a=0)
   (hI:0 < ∑ a:Fin k → Fin L,(c a)^2)
   (t2:128*((r:ℝ)+1)*(∑   a:Fin k → Fin L,(c a)^2) <
     (1/(L:ℝ))*∑ m:Fin k,
       ∑ a∈(Finset.univ:Finset (Fin k → Fin L)).filter (λ a↦ a m=⟨0,hL⟩),
         (∑ j:Fin L,c (update a m j))^2)
   (hbv:HasBombieriVinogradov) (h:Fin k → ℕ) (e1:Injective h)
   {M b:ℕ} (hM:0 < M)
   (f9:∀ p,p.Prime → ∃ x,∀ i,¬ p∣M*x+b+h i) (N:ℕ) :
   ∃ x,N < x ∧ r≤((Finset.univ:Finset (Fin k)).filter
     (λ i↦ (M*x+b+h i).Prime)).card:=by
 classical
 letI:Nonempty (Fin k):=⟨⟨0,hk⟩⟩
 let I:=∑ a:Fin k → Fin L,(c a)^2
 let Jm:Fin k → ℝ:=fun m=>∑ a ∈
   (Finset.univ:Finset (Fin k → Fin L)).filter (λ a↦ a m=⟨0,hL⟩),
   (∑ j:Fin L,c (update a m j))^2
 let J:=∑ m:Fin k,Jm m
 have jv:128*((r:ℝ)+1)*I < J/(L:ℝ):=by
   change _ < (1/(L:ℝ))*J at t2
   rwa [Wn] at t2
 have ez:(0:ℝ) < L:=Qj.mpr hL
 have fd:0 < I:=hI
 have hr:(0:ℝ)≤ r:=Qf r
 have my:I≤ J:=by
   have h₁:=(lt_div_iff₀ ez).mp jv
   have b3:(1:ℝ)≤ L:=by exact_mod_cast hL
   have h₂:(1:ℝ)≤128*((r:ℝ)+1)*L:=by
     have h₃:=Qv (show (1:ℝ)≤128*((r:ℝ)+1) by linarith) b3
     exact h₃
   have hh:=Qb h₂ fd.le
   nlinarith only [h₁,hh]
 obtain ⟨ε,hε,ni,nh⟩:=small_error_budget (k:=k) fd
 obtain ⟨D,_,p6⟩:=exists_sieve_model_approximation hL c hε
 obtain ⟨W,ν,hW,bg,_,hν,ek,a2,b1⟩:=
   exists_sifted_affine_progression h e1 hM f9 D
 have he:=eventually_sieve_moment_between hW hL hbv h a2 b1 c hc hε (p6 W hW ek)
 let B:ℕ:=Finset.univ.sup h
 have hB:∀ i,h i≤ B:=fun i=>X8 (f:=h) (mem_univ i)
 have mm:∀ᶠ   X:ℝ in atTop,
     (∀ m:Option (Fin k),
       (boxMoment c m (λ _↦ 1)-2*ε)*sieveMomentScale W L X m
        ≤ observedMomentAt W ν X c h m ∧
       observedMomentAt W ν X c h m
        ≤(boxMoment c m (λ _↦ 1)+2*ε)*sieveMomentScale W L X m) ∧
     2≤ sieveRadius X ∧ 2≤ X ∧ (B:ℝ)≤ X ∧ 2*((M*N+b:ℕ):ℝ)≤ X:=by
   filter_upwards [he,eventually_sieveRadius_geometry,eventually_ge_atTop (2:ℝ),
     eventually_ge_atTop (B:ℝ),eventually_ge_atTop (2*((M*N+b:ℕ):ℝ))]
     with X u1 hR hX fg jp
   exact ⟨u1,hR.1,hX,fg,jp⟩
 obtain ⟨X,u1,hR,hX,fg,jp⟩:=mm.exists
 have j9:0 < X:=by linarith
 have hℓ:0 < rlog X:=log_pos (by linarith)
 let s:=sieveMomentScale W L X (none:Option (Fin k))
 have hs:0 < s:=by
   unfold s sieveMomentScale
   simp only [Option.elim_none]
   exact mul_pos (div_pos (div_pos j9 (by norm_num)) (Qj.mpr hW))
     (pow_pos (boxScale_pos hW hL (by linarith)) _)
 let v:=s*(rlog X/(8*(L:ℝ)))
 have hv:0≤ v:=Qe hs.le (Q3 hℓ.le (by positivity))
 have c6:observedMomentAt W ν X c h none≤2*I*s:=by
   have hh:=(u1 (none:Option (Fin k))).2
   rw [boxMoment_one_none] at hh
   exact hh.trans (Qb (by linarith only [ni]) hs.le)
 have d0 (m:Fin k):(Jm m-2*ε)*v≤ observedMomentAt W ν X c h (some m):=by
   have hh:=(u1 (some m)).1
   rw [boxMoment_one_some c m ⟨0,hL⟩,sieveMomentScale_ratio hW hL j9] at hh
   exact hh
 have al:(J/2)*v≤∑ m:Fin k,observedMomentAt W ν X c h (some m):=by
   have hh:=Qd (λ m (_:m∈(Finset.univ:Finset (Fin k)))↦ d0 m)
   rw [<- Z1,sum_sub_distrib,sum_const,
     card_univ,card_fin,nsmul_eq_mul] at hh
   exact (Qb
     (show J/2≤ J-(k:ℝ)*(2*ε) by linarith only [my,nh]) hv).trans hh
 have dq:=maynard_moment_gap_algebra hr fd ez hs hℓ jv c6 al
 let S:=sieveInterval W ν X
 let u:=sieveWeightAt W (sieveRadius X) c h
 have fz:observedMomentAt W ν X c h none=∑ n∈S,u n^2:=by
   simp only [observedMomentAt,observable,Option.elim_none,mul_one,S,u]
 have fr:(∑ m:Fin k,observedMomentAt W ν X c h (some m)) =
     ∑ n∈S,u n^2*∑ i:Fin k,primeLog (n+h i):=by
   simp only [observedMomentAt,observable,Option.elim_some,S,u]
   rw [Ze]
   exact sum_eq rfl (λ n _↦ (QC ..).symm)
 rw [fz,fr] at dq
 have a5:∀ n∈S,∀ i,(n+h i).Prime → rlog ((n+h i:ℕ):ℝ)≤2*rlog X:=by
   intro n hn i hp
   have jf:(n:ℝ)≤ X:=(QD.mpr (Finset.mem_Ioc.mp (Qc.mp hn).1).2).trans
     (Q6 j9.le)
   have uz:(h i:ℝ)≤ X:=(QD.mpr (hB i)).trans fg
   have a8:((n+h i:ℕ):ℝ)≤ X^(2:ℕ):=by
     rw [Nat.cast_add]
     nlinarith [Qe j9.le (QN.mpr hX)]
   have hh:=Q1 (Qj.mpr hp.pos) a8
   rw [log_pow] at hh
   exact hh
 obtain ⟨n,hn,ol⟩:=exists_prime_count_of_moments r S (λ n i↦ n+h i) u
   (show 0≤2*rlog X by positivity) a5 dq
 have e9:n ≡ b [MOD M]:=((Qc.mp hn).2.of_dvd bg).trans hν
 have ml:M*N+b < n:=by
   have n5:=(XH (show 0≤ X/2 by positivity)).mp
     (Finset.mem_Ioc.mp (Qc.mp hn).1).1
   exact_mod_cast (show ((M*N+b:ℕ):ℝ) < n by linarith)
 obtain ⟨x,hx,rfl⟩:=exists_affine_parameter ml e9
 exact ⟨x,hx,ol⟩

theorem affine_clusters:HasBombieriVinogradov →
   ∀ r:ℕ,∃ k:ℕ,∀ (H:Finset ℕ) (M b:ℕ),k≤ H.card → 0 < M →
   (∀ p,p.Prime → ∃ x,∀ a∈H,¬ p∣M*x+b+a) →
   ∀ N:ℕ,∃ x,N < x ∧ r≤(H.filter λ a↦ (M*x+b+a).Prime).card:=by
 classical
 change MaynardH2.HasBombieriVinogradov → _
 intro hbv r
 obtain ⟨k,L,hk,hL,c,_,hc,hI,t2⟩:=
   MaynardH2.exists_maynard_weights (128*((r:ℝ)+1))
 refine ⟨k,λ H M b b9 hM r5 N↦ ?_⟩
 obtain ⟨H',b0,ef⟩:=Finset.exists_subset_card_eq b9
 let e:Fin k ≃ H':=(H'.equivFinOfCardEq ef).symm
 let h:Fin k → ℕ:=fun i=>(e i:ℕ)
 have e1:Injective h:=Subtype.val_injective.comp e.injective
 have f0:∀ i,h i∈H:=fun i=>b0 (e i).2
 have f9:∀ p,p.Prime → ∃ x,∀ i,¬ p∣M*x+b+h i:=by
   intro p hp
   obtain ⟨x,hx⟩:=r5 p hp
   exact ⟨x,λ i↦ hx (h i) (f0 i)⟩
 obtain ⟨x,hx,hr⟩:=MaynardH2.maynard_affine_for_weight hk hL c hc hI t2 hbv h e1 hM f9 N
 let I:=(Finset.univ:Finset (Fin k)).filter (λ i↦ (M*x+b+h i).Prime)
 let f:Fin k ↪ ℕ:=⟨h,e1⟩
 have f1:I.map f ⊆ H.filter (λ a↦ (M*x+b+a).Prime):=by
   intro a ha
   obtain ⟨i,hi,rfl⟩:=Q9.mp ha
   exact Qc.mpr ⟨f0 i,(Qc.mp hi).2⟩
 refine ⟨x,hx,hr.trans ?_⟩
 simpa only [Finset.card_map] using card_le_card f1

end MaynardH2

namespace ThetaBV
open Finset Real

noncomputable def thetaAt (x : ℝ) (q a : ℕ) : ℝ :=
  ∑ p ∈ (range (⌊x⌋₊ + 1)).filter (λ p ↦ p.Prime ∧ p % q = a % q), log p

private lemma theta_filter (x : ℝ) (q a : ℕ) :
    thetaAt x q a = ∑ p ∈ ((Ioc 0 ⌊x⌋₊).filter (λ p ↦ p % q = a % q)).filter Nat.Prime, log p := by
  unfold thetaAt
  congr 1
  ext p
  simp only [Qc, mem_range, mem_Ioc, Nat.lt_succ_iff]
  exact ⟨λ ⟨c2, hp, hm⟩ ↦ ⟨⟨⟨hp.pos, c2⟩, hm⟩, hp⟩,
    λ ⟨⟨⟨_, c2⟩, hm⟩, hp⟩ ↦ ⟨c2, hp, hm⟩⟩

private lemma theta_sandwich (x : ℝ) (q a : ℕ) :
    0 ≤ thetaAt x q a ∧ thetaAt x q a ≤ Chebyshev.theta x := by
  rw [theta_filter]
  have hf (p : ℕ) (hp : p.Prime) : 0 ≤ log (p : ℝ) := QM (by exact_mod_cast hp.one_le)
  refine ⟨sum_nonneg λ p hp ↦ hf p (Qc.mp hp).2, ?_⟩
  unfold Chebyshev.theta
  exact Zv
    (λ p hp ↦ Qc.mpr ⟨(Qc.mp (Qc.mp hp).1).1, (Qc.mp hp).2⟩)
    (λ p hp _ ↦ hf p (Qc.mp hp).2)

private lemma theta_psi_error {x : ℝ} (hx : 1 ≤ x) (q a : ℕ) :
    |thetaAt x q a - OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q (a % q)| ≤
      2 * sqrt x * log x := by
  rw [theta_filter]
  unfold OAI.LargePrimeGaps.residuePrefix OAI.LargePrimeGaps.residueSlice
  let W (p : ℕ) := ArithmeticFunction.vonMangoldt p - if p.Prime then log (p : ℝ) else 0
  have hW (p : ℕ) : 0 ≤ W p := by
    unfold W
    by_cases hp : p.Prime
    · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simpa [hp] using ArithmeticFunction.vonMangoldt_nonneg (n := p)
  let S := Ioc 0 ⌊x⌋₊
  let R := S.filter (λ p ↦ p % q = a % q)
  have a8 (T : Finset ℕ) : ∑ p ∈ T, W p =
      (∑ p ∈ T, ArithmeticFunction.vonMangoldt p) - ∑ p ∈ T.filter Nat.Prime, log (p : ℝ) := by
    simp only [W, sum_sub_distrib, sum_filter]
  have bs : 0 ≤ ∑ p ∈ R, W p := sum_nonneg λ p _ ↦ hW p
  have a3 : ∑ p ∈ R, W p ≤ ∑ p ∈ S, W p :=
    Zv (QU _ _) (λ p _ _ ↦ hW p)
  rw [XE, ← a8 R, Qi bs]
  exact a3.trans (by rw [a8 S]; exact Chebyshev.psi_sub_theta_le hx)

theorem theta_bv_of_psi_bv (bv : OAI.LargePrimeGaps.BombieriVinogradov) :
    ∀ A : ℝ, 0 < A → ∃ B C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ a : ℕ → ℕ, (∀ q, (a q).Coprime q) →
      ∑ q ∈ Icc 1 ⌊sqrt x / log x ^ B⌋₊, |thetaAt x q (a q) - x / (q.totient : ℝ)|
        ≤ C * x / log x ^ A := by
  intro A hA
  obtain ⟨b, hb, C₀, bj, x₀, ah, hbv⟩ := bv A hA
  let B := max b (A + 1)
  let X := max x₀ (exp 1)
  have hB : 0 ≤ B := hb.le.trans (le_max_left _ _)
  have rm : 0 < X := (lt_trans zero_lt_one ah).trans_le (le_max_left _ _)
  let K := ⌊sqrt X / log 2 ^ B⌋₊
  let C₁ : ℝ := K * (log 4 + 1) * log X ^ A
  have gy : 1 ≤ log X := by
    rw [← log_exp 1]
    exact Q1 (exp_pos _) (le_max_right _ _)
  have vs : 0 ≤ C₁ :=
    Qe (Qe (Qf _) (by positivity)) (by positivity)
  refine ⟨B, C₀ + 2 + C₁, λ x hx a ha ↦ ?_⟩
  have o7 : 0 < x := by linarith
  have hl : 0 < log x := log_pos (by linarith)
  let Q := ⌊sqrt x / log x ^ B⌋₊
  have hQ : (Q : ℝ) ≤ sqrt x / log x ^ B := Q6 (by positivity)
  by_cases ei : X ≤ x
  · have a5   : 1 ≤ log x := gy.trans    (Q1 rm  ei)
    have c8 (t : ℝ) (ht : t ≤ B) : sqrt x / log x ^ B ≤ sqrt x / log x ^ t :=
      Qt (Q4 _) (Qz hl _) (rpow_le_rpow_of_exponent_le a5 ht)
    have m9 : Q ≤ ⌊x ^ (1 / 2 : ℝ) * log x ^ (-b)⌋₊ := by
      apply QR
      rw [← sqrt_eq_rpow, rpow_neg hl.le, div_eq_mul_inv]
      exact c8 b (le_max_left _ _)
    have a8 := (Zv
      (λ q hq ↦ mem_Icc.mpr ⟨(mem_Icc.mp hq).1, (mem_Icc.mp hq).2.trans m9⟩)
      (λ   q _ _ ↦  W3                (OAI.LargePrimeGaps.endpointError x q))).trans
        (hbv x ((le_max_left _ _).trans ei))
    have m1    (q : ℕ) (hq : q ∈ Icc 1 Q) :
        |thetaAt x q (a q) - x / (q.totient : ℝ)| ≤
          (OAI.LargePrimeGaps.endpointError x q : ℝ) + 2 * sqrt x * log x := by
      have j3 : 0 < q := (mem_Icc.mp hq).1
      have fv : (a q % q).Coprime q := by
        change (a q % q).gcd q = 1
        rw [← Nat.gcd_rec q (a q)]
        exact (ha q).symm
      let e := OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q (a q % q)
      have he : |e - x / (q.totient : ℝ)| ≤ (OAI.LargePrimeGaps.endpointError x q : ℝ) := by
        have he := X8 (f := λ c ↦ if Nat.Coprime c q then
          NNReal.mk |OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c -
            x / (q.totient : ℝ)| (Qg _) else 0) (mem_range.mpr (Wq (a q) j3))
        simpa only [OAI.LargePrimeGaps.endpointError, Q2 fv, NNReal.coe_mk] using QX.mpr he
      calc
        _ ≤ |thetaAt x q (a q) - e| + |e - x / (q.totient : ℝ)| := ZM _ _ _
        _ ≤ 2 * sqrt x * log x + (OAI.LargePrimeGaps.endpointError x q : ℝ) :=
          add_le_add (theta_psi_error (by linarith) _ _) he
        _ = _ := add_comm _ _
    have ga    : (Q : ℝ) * (2 * sqrt x * log x) ≤ 2 * x / log x ^ A := by
      calc
        _ ≤ (sqrt x / log x ^ (A + 1)) * (2 * sqrt x * log x) :=
          Qb (hQ.trans (c8 _ (le_max_right _ _))) (by positivity)
        _ = _ := by
          rw [rpow_add hl, rpow_one, Zx]
          apply (div_eq_div_iff (by positivity) (by positivity)).mpr
          calc
            sqrt x * (2 * sqrt x * log x) * log x ^ A =
                2 * (sqrt x)^2 * (log x ^ A * log x) := by ring
            _ = _ := by rw [sq_sqrt o7.le]
    calc
      _ ≤ _ := Qd m1
      _ ≤ (C₀ + 2 + C₁) * x / log x ^ A := by
        rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        rw [rpow_neg hl.le, ← div_eq_mul_inv] at a8
        have kk : 0 ≤ C₁ * x / log x ^ A := by positivity
        rw [add_mul, add_mul, add_div, add_div]
        linarith only [ga, a8, kk]
  · have iu  := le_of_not_ge ei
    have sc : Q ≤ K := QR (div_le_div₀ (Q4 _)
      (sqrt_le_sqrt iu) (Qz (log_pos (by norm_num)) _)
      (rpow_le_rpow (QM (by norm_num)) (Q1 (by norm_num) hx) hB))
    have m1 (q : ℕ) (hq : q ∈ Icc 1 Q) :
        |thetaAt x q (a q) - x / (q.totient : ℝ)| ≤ (log 4 + 1) * x := by
      have ht := theta_sandwich x q (a q)
      have h7 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Qr.mpr (mem_Icc.mp hq).1
      rw [Zk]
      constructor <;> nlinarith only [ht.1, ht.2, Chebyshev.theta_le_log4_mul_x o7.le,
        div_le_self o7.le h7, Q3 o7.le (show 0 ≤ (q.totient : ℝ) by positivity),
        Qe (QM (by norm_num : (1 : ℝ) ≤ 4)) o7.le]
    calc
      _ ≤ _ := Qd m1
      _ = (Q : ℝ) * ((log 4 + 1) * x) := by simp [nsmul_eq_mul]
      _ ≤ (C₀ + 2 + C₁) * x / log x ^ A := by
        apply (le_div_iff₀ (Qz hl A)).mpr
        have hp : log x ^ A ≤ log X ^ A := rpow_le_rpow hl.le (Q1 o7 iu) hA.le
        calc
          _ ≤ (K : ℝ) * ((log 4 + 1) * x) * log X ^ A :=
            mul_le_mul (Qb (QD.mpr sc) (by positivity)) hp (by positivity) (by positivity)
          _ = C₁ * x := by dsimp [C₁]; ring
          _ ≤ _ := Qb (by linarith) o7.le

end ThetaBV

namespace QuadraticPrimeBlocks

def AffineClusters : Prop :=
  ∀ r : ℕ, ∃ k : ℕ, ∀ (H : Finset ℕ) (M b : ℕ), k ≤ H.card → 0 < M →
    (∀ p, p.Prime → ∃ x, ∀ a ∈ H, ¬ p ∣ M * x + b + a) →
    ∀ N : ℕ, ∃ x, N < x ∧ r ≤ (H.filter λ a ↦ (M * x + b + a).Prime).card

private def step (k : ℕ) : ℕ := 8 * k.factorial
private def bound (k : ℕ) : ℕ := 1 + step k * k
private def shift (k : ℕ) (i : Fin k) : ℕ := 1 + step k * i.val
private def shifts (k : ℕ) : Finset ℕ := Finset.univ.image (shift k)

private lemma step_pos (k : ℕ) : 0 < step k := by
  unfold step
  positivity

private lemma shift_injective (k : ℕ) : Function.Injective (shift k) := by
  intro i j h
  exact Fin.ext (Z7 (step_pos k) (Xb h))

private lemma card_shifts (k : ℕ) : (shifts k).card = k := by
  simp [shifts, Xp _ (shift_injective k)]

private lemma shift_le_bound {k : ℕ} (i : Fin k) : shift k i ≤ bound k := by
  unfold shift bound
  have h := Zu (step k) i.isLt.le
  omega

private lemma shift_coprime_step {k : ℕ} (i : Fin k) : (shift k i).Coprime (step k) := by
  unfold shift
  rw [add_comm]
  simp

private lemma admissible_shifts (k : ℕ) :
    ∀ p, p.Prime → ∃ x, ∀ a ∈ shifts k, ¬ p ∣ x + a := by
  classical
  intro p hp
  by_cases oy : p ≤ k
  · refine ⟨0, λ a ha hd ↦ ?_⟩
    obtain ⟨i, _, rfl⟩ := Qo.mp ha
    have j5 : p ∣ step k := ZV (W2 hp.pos oy) 8
    have cu : p ∣ step k * i.val := ZY j5 i.val
    rw [zero_add, shift] at hd
    have h1 : p ∣ 1 := (Nat.dvd_add_left cu).mp hd
    exact hp.not_dvd_one h1
  · let : Fact p.Prime := ⟨hp⟩
    let bad := (shifts k).image (λ a : ℕ ↦ -(a : ZMod p))
    have b9 : bad.card < Fintype.card (ZMod p) := by
      rw [ZMod.card p]
      exact Finset.card_image_le.trans_lt (by rw [card_shifts]; omega)
    obtain ⟨r, hr⟩ : ∃ r : ZMod p, r ∉ bad := by
      by_contra! h
      rw [Finset.eq_univ_of_forall h, Finset.card_univ] at b9
      exact lt_irrefl _ b9
    refine ⟨r.val, λ a ha hd ↦ ?_⟩
    have hz : (r : ZMod p) + (a : ZMod p) = 0 := by
      simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using (ZMod.natCast_eq_zero_iff _ p).mpr hd
    exact hr (Qo.mpr ⟨a, ha, (eq_neg_of_add_eq_zero_left hz).symm⟩)

private lemma affine_admissible (H : Finset ℕ) (M b : ℕ)
    (f9 : ∀ p, p.Prime → ∃ x, ∀ a ∈ H, ¬ p ∣ x + a)
    (a2 : ∀ p, p.Prime → p ∣ M → ∀ a ∈ H, ¬ p ∣ b + a) :
    ∀ p, p.Prime → ∃ x, ∀ a ∈ H, ¬ p ∣ M * x + b + a := by
  intro p hp
  by_cases hM : p ∣ M
  · exact ⟨0, by simpa using a2 p hp hM⟩
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := f9 p hp
  have sk : (M : ZMod p) ≠ 0 := λ h ↦ hM ((ZMod.natCast_eq_zero_iff M p).mp h)
  let r : ZMod p := (M : ZMod p)⁻¹ * (x - (b : ZMod p))
  refine ⟨r.val, λ a ha hd ↦ hx a ha ((ZMod.natCast_eq_zero_iff _ p).mp ?_)⟩
  have he := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at he ⊢
  rw [ZMod.natCast_zmod_val] at he
  have hr : (M : ZMod p) * r + (b : ZMod p) = x := by
    dsimp [r]
    rw [← mul_assoc, mul_inv_cancel₀ sk, one_mul, sub_add_cancel]
  rwa [hr] at he

private lemma cover (k : ℕ) :
    ∃ M b : ℕ, 0 < M ∧
      (∀ p, p.Prime → ∃ x, ∀ a ∈ shifts k, ¬ p ∣ (step k * M) * x + step k * b + a) ∧
      ∀ x, M < x → ∀ a ≤ bound k,
        (step k * (M * x + b) + a).Prime → a ∈ shifts k := by
  let g : ℕ := step k
  have hg : 0 < g := step_pos k
  let W : ℕ := bound k
  let H := shifts k
  let S := Finset.Icc 0 W \ H
  let q (a : ℕ) := Nat.nth Nat.Prime (max W g + 1 + a)
  have k3 := Nat.infinite_setOfPred_prime
  have j3 (a : ℕ) : (q a).Prime := ZF k3 _
  have ao (a : ℕ) : max W g < q a :=
    (Nat.lt_succ_self (max W g)).trans_le
      ((ZH (max W g + 1) a).trans ((Nat.nth_strictMono k3).id_le _))
  have iz (a : ℕ) : W < q a := (le_max_left W g).trans_lt (ao a)
  have w1 (a : ℕ) : g < q a := (le_max_right W g).trans_lt (ao a)
  have os : Function.Injective q := λ a b b5 ↦
    Xb (Nat.nth_injective k3 b5)
  have g1 : Set.Pairwise (S : Set ℕ) (Function.onFun Nat.Coprime q) := by
    intro a _ b _ b5
    exact (Xc (j3 a) (j3 b)).2 (λ h ↦ b5 (os h))
  let M := ∏ a ∈ S, q a
  let residue (a : ℕ) : ℕ :=
    let : Fact (q a).Prime := ⟨j3 a⟩
    (-(a : ZMod (q a)) / (g : ZMod (q a))).val
  let b := Nat.chineseRemainderOfFinset residue q S (λ a _ ↦ (j3 a).ne_zero) g1
  have hM : 0 < M := Z2 λ a _ ↦ (j3 a).pos
  have c8 (a : ℕ) (ha : a ∈ S) : q a ∣ g * (b : ℕ) + a := by
    let : Fact (q a).Prime := ⟨j3 a⟩
    have dp : (g : ZMod (q a)) ≠ 0 := by
      intro h
      exact (w1 a).not_ge (QS hg ((ZMod.natCast_eq_zero_iff _ _).mp h))
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    have hb : ((b : ℕ) : ZMod (q a)) = residue a :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 (b.property a ha)
    rw [hb]
    dsimp only [residue]
    rw [ZMod.natCast_zmod_val, div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ dp, mul_one,
      neg_add_cancel]
  refine ⟨M, b, hM, affine_admissible H (g * M) (g * b) (admissible_shifts k) ?_, ?_⟩
  · intro p hp cu a ha ap
    rcases hp.dvd_mul.mp cu with jc | pc
    · obtain ⟨i, _, rfl⟩ := Qo.mp ha
      have hd : p ∣ shift k i := by
        simpa using Nat.dvd_sub ap (ZY jc (b : ℕ))
      have hc := Nat.dvd_gcd hd jc
      rw [(shift_coprime_step i).gcd_eq_one] at hc
      exact hp.not_dvd_one hc
    · obtain ⟨u, hu, ow⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff q).mp pc
      have he := (Nat.prime_dvd_prime_iff_eq hp (j3 u)).mp ow
      subst p
      have hh := (Nat.modEq_zero_iff_dvd.mpr ap).trans (Nat.modEq_zero_iff_dvd.mpr (c8 u hu)).symm
      have b5 := Z0 (g * (b : ℕ)) hh
      have y1 : a ≤ W := by
        obtain ⟨i, _, rfl⟩ := Qo.mp ha
        exact shift_le_bound i
      have ny := (Finset.mem_Icc.mp (Xo.mp hu).1).2
      have eau := b5.eq_of_lt_of_lt (y1.trans_lt (iz u)) (ny.trans_lt (iz u))
      exact (Xo.mp hu).2 (eau ▸ ha)
  · intro x hx a rc hp
    by_contra ha
    have hs : a ∈ S := Xo.mpr ⟨Finset.mem_Icc.mpr ⟨XP _, rc⟩, ha⟩
    have ja : q a ∣ M := XK q hs
    have w0 : q a < g * (M * x + (b : ℕ)) + a := by
      have c2 := QS hM ja
      have uq := Zm x hM
      have ve := Zm (M * x + (b : ℕ)) hg
      omega
    have hd : q a ∣ g * (M * x + (b : ℕ)) + a := by
      rw [mul_add, add_assoc]
      exact (ZV (ZY ja x) g).add (c8 a hs)
    rcases hp.eq_one_or_self_of_dvd (q a) hd with h | h
    · exact (j3 a).ne_one h
    · exact w0.ne h

private lemma jacobi_eq_one_of_modEq {q d : ℕ} (h8 : q % 8 = 1) (hd : 0 < d)
    (iy : q ≡ 1 [MOD d]) : jacobiSym (d : ℤ) q = 1 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases ho : Odd d
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four' ho (by omega : q % 4 = 1)]
      exact (Wa (Int.natCast_modEq_iff.mpr iy)).trans (jacobiSym.one_left d)
    · have qr : 2 ∣ d := by
        have he := Nat.not_odd_iff_even.mp ho
        rcases he with ⟨e, he⟩
        exact ⟨e, by omega⟩
      obtain ⟨e, rfl⟩ := qr
      have he : e ∣ 2 * e := dvd_mul_left e 2
      have o9 : jacobiSym 2 q = 1 := by
        rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)), ZMod.χ₈_nat_eq_if_mod_eight]
        simp [h8, show q % 2 = 1 by omega]
      rw [Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, o9, one_mul,
        ih e (by omega) (by omega) (iy.of_dvd he)]

private lemma selected_square {k t : ℕ} {i j : Fin k} (e0 : i ≠ j)
    (hq : (step k * t + shift k j).Prime) :
    IsSquare ((step k * t + shift k i : ℕ) : ZMod (step k * t + shift k j)) := by
  let g := step k
  let q := g * t + shift k j
  let p := g * t + shift k i
  change IsSquare (p : ZMod q)
  let : Fact q.Prime := ⟨hq⟩
  have cr : q = g * (t + j.val) + 1 := by dsimp [q, shift, g]; ring
  have w1 : q ≡ 1 [MOD g] := by rw [cr]; simp [Nat.ModEq, Nat.add_mod]
  have ot : q ≡ 1 [MOD 8] := w1.of_dvd (dvd_mul_right 8 k.factorial)
  have h8 : q % 8 = 1 := ot
  have h9 : jacobiSym (-1) q = 1 := by
    rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
      ZMod.χ₄_nat_one_mod_four (by omega)]
  have e3 (a b : Fin k) (b5 : b < a) : jacobiSym ((a.val - b.val : ℕ) : ℤ) q = 1 := by
    have tr : b.val < a.val := b5
    have hd : a.val - b.val ∣ g :=
      ZV (W2 (by omega) (by omega)) 8
    exact jacobi_eq_one_of_modEq h8 (by omega) (w1.of_dvd hd)
  have d3    : jacobiSym ((i.val : ℤ) - (j.val : ℤ)) q = 1 := by
    rcases lt_or_gt_of_ne e0 with h | h
    · have h' : i.val < j.val := h
      rw [show (i.val : ℤ) - (j.val : ℤ) = -((j.val - i.val : ℕ) : ℤ) by omega,
        ← neg_one_mul, jacobiSym.mul_left, h9, e3 j i h, one_mul]
    · have h' : j.val < i.val := h
      rw [show (i.val : ℤ) - (j.val : ℤ) = ((i.val - j.val : ℕ) : ℤ) by omega,
        e3 i j h]
  have ct : (p : ℤ) - (q : ℤ) = (g : ℤ) * ((i.val : ℤ) - (j.val : ℤ)) := by
    dsimp [p, q, shift, g]
    ring
  have ky : jacobiSym (p : ℤ) q = 1 := by
    have e9 : (p : ℤ) % (q : ℤ) = ((p : ℤ) - (q : ℤ)) % (q : ℤ) := by simp
    rw [Wa e9, ct, jacobiSym.mul_left,
      jacobi_eq_one_of_modEq h8 (step_pos k) w1, d3, one_mul]
  simpa only [Int.cast_natCast] using ZMod.isSquare_of_jacobiSym_eq_one ky

open OMA.S_oeis_a243901 (pr)

lemma infinite_square_blocks (z8 : AffineClusters) :
    ∀ m : ℕ, 0 < m → Set.Infinite {n : ℕ | 0 < n ∧ ∀ i j : ℕ, i ≤ m → j ≤ m → i ≠ j →
      IsSquare ((pr (n + i) : ℕ) : ZMod (pr (n + j)))} := by
  intro m _
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k, hk⟩ := z8 (m + 1)
  obtain ⟨M, b, hM, f9, ck⟩ := cover k
  let g : ℕ := step k
  have hg : 0 < g := step_pos k
  let pN := Nat.nth Nat.Prime N
  obtain ⟨x, hx, t5⟩ := hk (shifts k) (g * M) (g * b) (card_shifts k).ge
    (ZA hg hM) f9 (max M pN)
  have ns : M < x := (le_max_left M pN).trans_lt hx
  let y := g * (M * x + b)
  have e4 : x ≤ y :=
    (Zm                     x hM).trans ((ZH               _ _).trans
      (Zm _ hg))
  have me : g * M * x + g * b = y := by dsimp [y]; ring
  rw [me] at t5
  let T := (shifts k).filter λ a ↦ (y + a).Prime
  have rq : m + 1 ≤ T.card := t5
  have hT : T.Nonempty := ZS.mp (by omega)
  let aMin := T.min' hT
  let aMax := T.max' hT
  have gx : aMin ∈ T := Finset.min'_mem T hT
  have bd : aMax ∈ T := Finset.max'_mem T hT
  have nc : aMin ≤ aMax := Finset.min'_le T aMax bd
  have rj : aMax ≤ bound k := by
    obtain ⟨i, _, hi⟩ := Qo.mp (Qc.mp bd).1
    rw [← hi]
    exact shift_le_bound i
  let P := T.image (λ a ↦ y + a)
  have sd : P.card = T.card :=
    Xp T (λ a₁ a₂ h ↦ Xb h)
  have u7    (p : ℕ) : p ∈ P ↔ y + aMin ≤ p ∧ p ≤ y + aMax ∧ p.Prime := by
    constructor
    · intro hp
      obtain ⟨a, ha, rfl⟩ := Qo.mp hp
      exact ⟨Wg (Finset.min'_le T a ha) y,
        Wg (Finset.le_max' T a ha) y, (Qc.mp ha).2⟩
    · rintro ⟨d5, f8, hp⟩
      let d := p - y
      have j5 : y + d = p := by omega
      have q7 : d ≤ bound k := by omega
      have qq : d ∈ shifts k := ck x ns d q7 (j5.symm ▸ hp)
      exact Qo.mpr ⟨d, Qc.mpr ⟨qq, j5.symm ▸ hp⟩, j5⟩
  let i := Nat.count Nat.Prime (y + aMin)
  have q9 : Nat.count Nat.Prime (y + aMax + 1) = i + P.card := by
    rw [Xm, show i = ((Finset.range (y + aMin)).filter Nat.Prime).card from
      Xm Nat.Prime (y + aMin)]
    have go : Disjoint ((Finset.range (y + aMin)).filter Nat.Prime) P := by
      rw [QG]
      intro p pd pb
      have n5 : p < y + aMin := Ql.mp (Qc.mp pd).1
      have jj : y + aMin ≤ p := ((u7 p).mp pb).1
      omega
    rw [← Xs go]
    congr 1
    ext p
    simp only [Qc, Finset.mem_range, Finset.mem_union, u7]
    by_cases hp : p.Prime
    · simp only [hp, and_true]
      omega
    · simp [hp]
  have k3 := Nat.infinite_setOfPred_prime
  have g3 := Nat.nth_strictMono k3
  have x3 : Nat.nth Nat.Prime i = y + aMin := Nat.nth_count (Qc.mp gx).2
  have p8 : pN < y + aMin := ((le_max_right M pN).trans_lt hx).trans_le
    (e4.trans (ZH _ _))
  have va : N < i := g3.lt_iff_lt.mp (by rwa [x3])
  refine ⟨i + 1, ⟨by omega, ?_⟩, by omega⟩
  have d9 (j : ℕ) : pr (i + 1 + j) = Nat.nth Nat.Prime (i + j) := by
    unfold pr
    rw [show i + 1 + j - 1 = i + j by omega]
  have am (j : ℕ) (hj : j ≤ m) : ∃ s : Fin k, pr (i + 1 + j) = y + shift k s := by
    rw [d9]
    have hp : (Nat.nth Nat.Prime (i + j)).Prime := ZF k3 (i + j)
    have d5 : y + aMin ≤ Nat.nth Nat.Prime (i + j) := by
      rw [← x3]
      exact g3.monotone (ZH i j)
    have f8 : Nat.nth Nat.Prime (i + j) ≤ y + aMax := by
      have n5 : i + j < Nat.count Nat.Prime (y + aMax + 1) := by omega
      have pj := Nat.nth_lt_of_lt_count n5
      omega
    obtain ⟨a, ha, ap⟩ := Qo.mp ((u7 _).mpr ⟨d5, f8, hp⟩)
    obtain ⟨s, _, rfl⟩ := Qo.mp (Qc.mp ha).1
    exact ⟨s, ap.symm⟩
  intro a c ha hc jo
  obtain ⟨s, hs⟩ := am a ha
  obtain ⟨t, ht⟩ := am c hc
  have v4 : s ≠ t := by
    rintro rfl
    have b8 := hs.trans ht.symm
    rw [d9, d9] at b8
    have := g3.injective b8
    omega
  have a1 : (y + shift k t).Prime := by
    rw [← ht, d9]
    exact ZF k3 _
  rw [hs, ht]
  exact selected_square v4 a1

end QuadraticPrimeBlocks

theorem OMA.solution : type_of% @OMA.S_oeis_a243901.main := by
  apply QuadraticPrimeBlocks.infinite_square_blocks
  exact MaynardH2.affine_clusters
    (ThetaBV.theta_bv_of_psi_bv OAI.LargePrimeGaps.bombieriVinogradov)
