import OMAReductions.R_Erdos1140_erdos_1140_variants_at_most_one_exception_R1_H1_R1_H2_R1_H1_R1
import Mathlib
alias Qa:=Finset.mem_range
alias Qb:=Finset.sum_congr
alias Qc:=measurable_const
alias Qd:=Nat.mod_eq_of_lt
alias Qe:=abs_of_pos
alias Qf:=abs_of_nonneg
alias Qg:=Real.rpow_nonneg
alias Qh:=MeasureTheory.ae_restrict_mem
alias Qi:=MeasureTheory.Measure.prod_restrict
alias Qj:=measurable_snd
alias Qk:=mul_nonneg
alias Ql:=Nat.mod_lt
alias Qm:=measurable_fst
alias Qn:=abs_nonneg
alias Qo:=mul_le_mul_of_nonneg_left
alias Qp:=measurable_id
alias Qq:=abs_add_le
alias Qr:=Real.rpow_le_rpow_of_exponent_ge
alias Qs:=MeasureTheory.Measure.volume_eq_prod
alias Qt:=Set.mem_singleton_iff
alias Qu:=Real.exp_pos
alias Qv:=DirichletCharacter.apply_eq_zero_iff
alias Qw:=mem_ball_iff_norm
alias Qx:=inv_pos
alias Qy:=Real.rpow_le_rpow_of_exponent_le
alias Qz:=QuadraticAlgebra.im_one
alias Q1:=Real.log_le_sub_one_of_pos
alias Q2:=Nat.prime_two
alias Q3:=if_neg
alias Q4:=Nat.le_of_dvd
alias Q5:=Ideal.mem_span_singleton
alias Q6:=Finset.sum_comm
alias Q7:=Complex.abs_re_le_norm
alias Q8:=Complex.norm_cpow_eq_rpow_re_of_pos
alias Q9:=intervalIntegral.integral_of_le
alias QA:=Nat.eq_of_mul_eq_mul_left
alias QB:=ClassGroup.mk0_eq_one_iff
alias QC:=Real.rpow_pos_of_pos
alias QD:=Set.singleton_subset_iff
alias QE:=Nat.card_eq_fintype_card
alias QF:=Nat.Prime.dvd_of_dvd_pow
alias QG:=DifferentiableOn.fun_sum
alias QH:=MeasureTheory.Measure.restrict_congr_set
alias QI:=summable_geometric_of_lt_one
alias QJ:=Real.rpow_add
alias QK:=Complex.continuous_exp
alias QL:=Real.rpow_neg
alias QM:=div_eq_mul_inv
alias QN:=Nat.prime_dvd_prime_iff_eq
alias QO:=Nat.card_congr
alias QP:=Equiv.sum_comp
alias QQ:=Fin.sum_univ_eq_sum_range
alias QR:=beq_false_of_ne
alias QS:=Real.exp_add
alias QT:=Finset.sum_bij
alias QU:=Nat.cast_nonneg
alias QV:=Real.measurable_log
alias QW:=Real.exp_lt_one_iff
alias QX:=Real.exp_le_one_iff
alias QY:=sq_nonneg
alias QZ:=if_pos
alias Za:=inv_nonneg
alias Zb:=Nat.dvd_of_mod_eq_zero
alias Zc:=Filter.Eventually.of_forall
alias Zd:=congr_arg
alias Ze:=Nat.div_add_mod
alias Zf:=abs_le
alias Zg:=Nat.cast_ne_zero
alias Zh:=Real.rpow_le_rpow
alias Zi:=MulChar.mul_apply
alias Zj:=Metric.ball_mem_nhds
alias Zk:=Finset.sum_eq_single
alias Zl:=Real.exp_nat_mul
alias Zm:=Ideal.dvd_iff_le
alias Zn:=abs_sub
alias Zo:=Real.log_nonpos
alias Zp:=norm_add_le
alias Zq:=Function.comp_def
alias Zr:=Fintype.sum_prod_type
alias Zs:=div_lt_one
alias Zt:=continuous_const
alias Zu:=sq_pos_of_pos
alias Zv:=abs_of_nonpos
alias Zw:=Ideal.span_le
alias Zx:=sub_eq_zero
alias Zy:=neg_lt_zero
alias Zz:=Nat.Prime.coprime_iff_not_dvd
alias Z0:=Ideal.mem_sup_right
alias Z1:=Function.comp_apply
alias Z2:=Finite.of_injective
alias Z3:=mul_le_mul_of_nonneg_right
alias Z4:=eq_neg_of_add_eq_zero_left
alias Z5:=div_nonneg
alias Z6:=Nat.pos_of_ne_zero
alias Z7:=Ideal.mem_sup_left
alias Z8:=Nat.add_mul_mod_self_left
alias Z9:=pow_ne_zero
alias ZA:=Nat.gcd_dvd_right
alias ZB:=Ideal.mul_mem_mul
alias ZC:=Nat.dvd_prime
alias ZD:=zpow_pos
alias ZE:=Nat.div_eq_of_lt
alias ZF:=LSeries.term_of_ne_zero
alias ZG:=Ideal.exists_le_maximal
alias ZH:=tsum_congr
alias ZI:=Summable.mul_of_nonneg
alias ZJ:=Real.log_inv
alias ZK:=Complex.cpow_add
alias ZL:=Nat.mul_add_div
alias ZM:=Nat.even_or_odd
alias ZN:=Finset.mem_univ
alias ZO:=Polynomial.coeff_zero
alias ZP:=Nat.cast_pos
alias ZQ:=Fintype.bijective_iff_injective_and_card
alias ZR:=Metric.mem_ball_self
alias ZS:=MeasureTheory.integral_add
alias ZT:=Real.exp_le_exp
alias ZU:=Polynomial.degree_map_eq_of_injective
alias ZV:=Real.mul_rpow
alias ZW:=Ideal.span_singleton_mul_right_unit
alias ZX:=div_le_one
alias ZY:=beq_iff_eq
alias ZZ:=add_left_injective
alias Xa:=abs_of_neg
alias Xb:=Set.mem_insert_iff
alias Xc:=Set.finite_coe_iff
alias Xd:=Rat.mul_den_eq_num
alias Xe:=Int.cast_injective
alias Xf:=Nat.add_sub_of_le
alias Xg:=Finset.sum_eq_zero
alias Xh:=tsum_mul_tsum_of_summable_norm
alias Xi:=Submodule.mul_le
alias Xj:=Set.disjoint_iff
alias Xk:=Real.rpow_le_one
alias Xl:=Real.one_le_rpow
alias Xm:=Nat.dvd_antisymm
alias Xn:=ClassGroup.mk0_eq_mk0_inv_iff
alias Xo:=Nat.Coprime.coprime_dvd_left
alias Xp:=Real.rpow_add_one
alias Xq:=MeasureTheory.integral_tsum
alias Xr:=Complex.continuous_re
alias Xs:=zpow_mul
alias Xt:=pow_nonneg
alias Xu:=Ideal.submodule_span_eq
alias Xv:=Summable.of_nonneg_of_le
alias Xw:=Real.one_rpow
alias Xx:=Real.inv_rpow
alias Xy:=Ideal.add_mem
alias Xz:=summable_prod_of_nonneg
alias X0:=Nat.mul_div_cancel_left
alias X1:=Metric.ball_subset_ball
alias X2:=abs_lt
alias X3:=Real.sq_sqrt
alias X4:=Nat.divisors_prime_pow
alias X5:=Int.cast_neg
alias X6:=Complex.measurable_log
alias X7:=Real.rpow_one
alias X8:=ENNReal.tsum_mul_left
alias X9:=Real.rpow_def_of_pos
alias XA:=Nat.card_eq_two_iff'
alias XB:=Real.continuous_exp
alias XC:=Real.add_one_le_exp
alias XD:=sub_nonneg
alias XE:=Nat.coprime_primes
alias XF:=Submodule.mem_sup
alias XG:=Nat.succ_le_of_lt
alias XH:=Nat.Prime.dvd_mul
alias XI:=MulChar.one_apply
alias XJ:=LSeries.term_zero
alias XK:=Ideal.zero_eq_bot
alias XL:=Ideal.mul_le_left
alias XM:=Finset.mem_filter
alias XN:=Complex.zero_cpow
alias XO:=Summable.of_norm
alias XP:=Nat.succ_ne_zero
alias XQ:=Nat.mem_divisors
alias XR:=Nat.gcd_dvd_left
alias XS:=Int.dvd_add_left
open Nat (add_mod add_mod_left add_mod_right add_sub_cancel add_sub_cancel_left cast_add cast_le cast_lt cast_mul cast_ne_zero cast_nonneg cast_ofNat cast_one cast_pos cast_pow cast_sub cast_sum cast_zero div_add_mod mod_add_div mod_eq_of_lt mod_lt mod_mod mul_mod mul_mod_left mul_mod_right sub_add_cancel)
open ZMod (intCast_eq_intCast_iff natCast_eq_natCast_iff natCast_eq_zero_iff natCast_mod natCast_self val_eq_zero val_lt val_natCast val_natCast_of_lt val_one val_zero)
open Real (exp_le_exp exp_lt_exp exp_nonneg exp_pos exp_zero log_div log_exp log_mul log_neg log_nonneg log_one log_pos log_pow log_rpow norm_eq_abs rpow_add rpow_add_one rpow_le_rpow rpow_le_rpow_of_exponent_ge rpow_mul rpow_natCast rpow_neg rpow_nonneg rpow_one rpow_pos_of_pos rpow_sub rpow_zero sq_sqrt sqrt_nonneg sqrt_pos)
open Complex (abs_re_le_norm add_re continuous_im continuous_ofReal continuous_re cpow_add cpow_def_of_ne_zero cpow_natCast cpow_neg cpow_one cpow_zero exp_ne_zero measurable_ofReal mul_re natCast_re neg_re norm_cpow_eq_rpow_re_of_pos norm_exp norm_real ofReal_add ofReal_div ofReal_im ofReal_intCast ofReal_inv ofReal_mul ofReal_natCast ofReal_ne_zero ofReal_neg ofReal_one ofReal_pow ofReal_re ofReal_sub ofReal_zero one_re sub_re zero_re)
open Finset (card_range disjoint_left filter_congr mul_sum range_zero sum_Ico_add sum_Ico_consecutive sum_Ico_succ_top sum_add_distrib sum_bij sum_boole sum_comm sum_congr sum_const sum_const_zero sum_empty sum_eq_sum_Ico_succ_bot sum_eq_zero sum_filter sum_ite sum_ite_eq sum_ite_eq' sum_mul sum_neg_distrib sum_range_add sum_range_id sum_range_id_mul_two sum_range_succ sum_range_succ' sum_sub_distrib sum_union)
open Bool (false_eq_true)
open Polynomial (aeval_X aeval_def cyclotomic eval₂_eq_eval_map map_cyclotomic)

open NumberField
private lemma d0 {n:ℕ} (hn:n.Prime) (gw:n≠2) :
  ¬ IsSquare ((2*n:ℕ):ℚ):=by
 rintro ⟨q,hq⟩
 have h1:((2*n:ℕ):ℚ)*(q.den:ℚ)^2=(q.num:ℚ)^2:=by
  have gt:q*(q.den:ℚ)=(q.num:ℚ):=Xd q
  calc
   ((2*n:ℕ):ℚ)*(q.den:ℚ)^2
    = (q*q)*(q.den:ℚ)^2:=by rw [hq]
   _=(q*(q.den:ℚ))^2:=by ring
   _=(q.num:ℚ)^2:=by rw [gt]
 have h2:(2*(n:ℤ))*(q.den:ℤ)^2=q.num^2:=by exact_mod_cast h1
 have a93:2*n*q.den^2=q.num.natAbs^2:=by
  have:=Zd Int.natAbs h2
  simpa [Int.natAbs_mul,Int.natAbs_pow] using this
 have bw:2 ∣ q.num.natAbs :=
  QF Q2 (n:=2) ⟨n*q.den^2,by linarith⟩
 obtain ⟨k,hk⟩:=bw
 have h4:n*q.den^2=2*k^2:=by nlinarith
 have a94:2 ∣ q.den:=by
  have ra:2 ∣ n*q.den^2:=⟨k^2,by linarith⟩
  have hnd:¬ (2 ∣ n):=by
   intro h;rcases (ZC hn).mp h with h1 | h2
   · omega
   · exact gw h2.symm
  exact QF Q2 ((XH Q2).mp ra |>.resolve_left hnd)
 have c9:Nat.Coprime q.num.natAbs q.den:=q.reduced
 have:2 ∣ Nat.gcd q.num.natAbs q.den:=Nat.dvd_gcd ⟨k,hk⟩ a94
 rw [c9.gcd_eq_one] at this;omega
lemma exists_ringOfIntegers_equiv_H2 {n t:ℕ} (hn:n.Prime) (ht:Odd t)
  (e8:2*n=t^2+1)
  (K:Type) [Field K] [NumberField K] (s:K)
  (hs:s^2=((t^2+1:ℕ):K))
  (qd:Algebra.adjoin ℚ ({s} : Set K)=⊤) :
  Nonempty (QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0 ≃ₐ[ℤ] 𝓞 K):=by
 have gw:n≠2:=by
  obtain ⟨m,rfl⟩:=ht
  have:2*n=4*m^2+4*m+2:=by linarith
  omega
 set d:ℤ:=(t:ℤ)^2+1
 have j7:d=2*(n:ℤ):=by
  have:((2*n:ℕ):ℤ)=((t^2+1:ℕ):ℤ):=Zd Nat.cast e8
  push_cast at this;linarith
 have yw:¬ IsSquare (d:ℚ):=by
  rw [show (d:ℚ)=((2*n:ℕ):ℚ) by exact_mod_cast j7]
  exact d0 hn gw
 have hsK:s^2=algebraMap ℚ K (d:ℚ):=by rw [hs];push_cast [d];simp
 let f:QuadraticAlgebra ℚ (d:ℚ) 0 →ₐ[ℚ] K :=
  QuadraticAlgebra.lift ⟨s,by rw [← sq,hsK,Algebra.smul_def,mul_one,zero_smul,add_zero]⟩
 have yr:Function.Injective f:=by
  intro x y ao
  have h0:f (x-y)=0:=by rw [map_sub,ao,sub_self]
  suffices h:x-y=0 from Zx.mp h
  set z:=x-y
  have hz:algebraMap ℚ K z.re+algebraMap ℚ K z.im*s=0:=by
   have:f z=algebraMap ℚ K z.re+algebraMap ℚ K z.im*s:=by simp [f,Algebra.smul_def]
   rw [h0] at this;exact this.symm
  by_cases bj:z.im=0
  ·
   have wq:z.re=0:=by simpa [bj] using hz
   ext <;> assumption
  ·
   exfalso
   have a22:s=algebraMap ℚ K (-z.re/z.im):=by
    have h1:algebraMap ℚ K z.im≠0:=by
     intro h;exact bj ((algebraMap ℚ K).injective (by simpa using h))
    rw [map_div₀,map_neg]
    field_simp [h1]
    linear_combination hz
   have c5:(d:ℚ)=(-z.re/z.im)^2:=by
    apply (algebraMap ℚ K).injective
    rw [map_pow,← a22,hsK]
   exact yw ⟨-z.re/z.im,by simpa [sq] using c5⟩
 have uh:Function.Surjective f:=by
  have z2:f.range=⊤:=by
   rw [eq_top_iff,← qd,Algebra.adjoin_le_iff]
   intro x hx
   rw [Qt] at hx;subst hx
   exact ⟨⟨0,1⟩,by simp [f]⟩
  intro y
  have hy:y∈f.range:=by rw [z2];trivial
  exact hy
 let eQ:QuadraticAlgebra ℚ (d:ℚ) 0 ≃ₐ[ℚ] K:=AlgEquiv.ofBijective f ⟨yr,uh⟩
 let incl:QuadraticAlgebra ℤ d 0 →ₐ[ℤ] QuadraticAlgebra ℚ (d:ℚ) 0 :=
  QuadraticAlgebra.lift ⟨⟨0,1⟩,by ext <;> simp⟩
 have q9:∀ z:QuadraticAlgebra ℤ d 0,incl z=⟨(z.re:ℚ),(z.im:ℚ)⟩:=by
  intro z;ext <;> simp [incl]
 have xx:∀ z:QuadraticAlgebra ℤ d 0,IsIntegral ℤ (eQ (incl z)):=fun z =>
  (IsIntegral.of_finite ℤ z).map ((eQ.toAlgHom.restrictScalars ℤ).comp incl)
 let g:QuadraticAlgebra ℤ d 0 →ₐ[ℤ] 𝓞 K :=
  AlgHom.codRestrict ((eQ.toAlgHom.restrictScalars ℤ).comp incl) (integralClosure ℤ K) xx
 have yf:Function.Injective g:=by
  intro x y ao
  have h1:incl x=incl y:=eQ.injective (Zd Subtype.val ao)
  rw [q9,q9] at h1
  ext
  · exact_mod_cast (by simpa using Zd QuadraticAlgebra.re h1:(x.re:ℚ)=(y.re:ℚ))
  · exact_mod_cast (by simpa using Zd QuadraticAlgebra.im h1:(x.im:ℚ)=(y.im:ℚ))
 have ud:Function.Surjective g:=by
  intro ⟨y,hy⟩
  set x:QuadraticAlgebra ℚ (d:ℚ) 0:=eQ.symm y
  have ds:IsIntegral ℤ x:=by
   have:x=(eQ.symm.toAlgHom.restrictScalars ℤ) y:=rfl
   rw [this];exact hy.map _
  let conj:QuadraticAlgebra ℚ (d:ℚ) 0 →ₐ[ℤ] QuadraticAlgebra ℚ (d:ℚ) 0 :=
   (QuadraticAlgebra.lift (R:=ℚ) (a:=(d:ℚ)) (b:=0)
    ⟨⟨0,-1⟩,by ext <;> simp [QuadraticAlgebra.re_one,Qz]⟩).restrictScalars ℤ
  have sl:conj x=⟨x.re,-x.im⟩:=by
   ext <;> simp [conj,Algebra.smul_def]
  have gp:IsIntegral ℤ (conj x):=ds.map conj
  have tc:IsIntegral ℤ (algebraMap ℚ (QuadraticAlgebra ℚ (d:ℚ) 0) (2*x.re)):=by
   have z4:algebraMap ℚ (QuadraticAlgebra ℚ (d:ℚ) 0) (2*x.re)=x+conj x:=by rw [sl];ext <;> simp [Algebra.algebraMap_eq_smul_one,QuadraticAlgebra.re_one,Qz] <;> ring
   rw [z4];exact ds.add gp
  have tv:IsIntegral ℤ (algebraMap ℚ (QuadraticAlgebra ℚ (d:ℚ) 0) (x.re^2-(d:ℚ)*x.im^2)):=by
   have b3:algebraMap ℚ (QuadraticAlgebra ℚ (d:ℚ) 0) (x.re^2-(d:ℚ)*x.im^2)=x*conj x:=by rw [sl];ext <;> simp [Algebra.algebraMap_eq_smul_one,QuadraticAlgebra.re_one,Qz] <;> ring
   rw [b3];exact ds.mul gp
  have rz:Function.Injective (algebraMap ℚ (QuadraticAlgebra ℚ (d:ℚ) 0)):=by
   intro a b w2
   simpa [Algebra.algebraMap_eq_smul_one,QuadraticAlgebra.re_one] using Zd QuadraticAlgebra.re w2
  have b19:IsIntegral ℤ (2*x.re):=(isIntegral_algebraMap_iff rz).mp tc
  have b40:IsIntegral ℤ (x.re^2-(d:ℚ)*x.im^2):=(isIntegral_algebraMap_iff rz).mp tv
  obtain ⟨u,hu⟩:=IsIntegrallyClosed.isIntegral_iff.mp b19
  obtain ⟨v,hv⟩:=IsIntegrallyClosed.isIntegral_iff.mp b40
  have gh:((2*n:ℕ):ℚ)*(2*x.im)^2=((u^2-4*v:ℤ):ℚ):=by
   have hu':(u:ℚ)=2*x.re:=by simpa using hu
   have hv':(v:ℚ)=x.re^2-(d:ℚ)*x.im^2:=by simpa using hv
   have hdq:((2*n:ℕ):ℚ)=(d:ℚ):=by exact_mod_cast j7.symm
   rw [hdq];push_cast;rw [hu',hv'];ring
  set q:ℚ:=2*x.im
  have wx:q.den=1:=by
   have h1:((2*n:ℕ):ℚ)*(q.num:ℚ)^2=((u^2-4*v:ℤ):ℚ)*(q.den:ℚ)^2:=by
    have gt:q*(q.den:ℚ)=(q.num:ℚ):=Xd q
    calc
     ((2*n:ℕ):ℚ)*(q.num:ℚ)^2
      = ((2*n:ℕ):ℚ)*(q*(q.den:ℚ))^2:=by rw [gt]
     _=(((2*n:ℕ):ℚ)*q^2)*(q.den:ℚ)^2:=by ring
     _=((u^2-4*v:ℤ):ℚ)*(q.den:ℚ)^2:=by rw [gh]
   have h2:(2*(n:ℤ))*q.num^2=(u^2-4*v)*(q.den:ℤ)^2:=by exact_mod_cast h1
   have a93:2*n*q.num.natAbs^2=(u^2-4*v).natAbs*q.den^2:=by
    have:=Zd Int.natAbs h2
    simpa [Int.natAbs_mul,Int.natAbs_pow] using this
   have j5:q.den^2 ∣ 2*n*q.num.natAbs^2:=⟨(u^2-4*v).natAbs,by linarith⟩
   have c9:Nat.Coprime (q.den^2) (q.num.natAbs^2):=(q.reduced.symm).pow 2 2
   have yt:q.den^2 ∣ 2*n:=c9.dvd_of_dvd_mul_right j5
   by_contra q8
   obtain ⟨p,hp,ms⟩:=Nat.exists_prime_and_dvd q8
   have m5:p^2 ∣ 2*n:=(pow_dvd_pow_of_dvd ms 2).trans yt
   have a32:p ∣ 2*n:=(dvd_pow_self p (by decide:2≠0)).trans m5
   rcases (hp.dvd_mul).mp a32 with b37 | b36
   ·
    have a33:p=2:=(ZC Q2).mp b37 |>.resolve_left hp.ne_one
    subst a33
    obtain ⟨k,hk⟩:=m5
    have vi:2 ∣ n:=⟨k,by linarith⟩
    rcases (ZC hn).mp vi with h1 | h2
    · omega
    · exact gw h2.symm
   ·
    have a29:p=n:=(ZC hn).mp b36 |>.resolve_left hp.ne_one
    rw [a29] at m5
    obtain ⟨k,hk⟩:=m5
    have tw:n ∣ 2:=⟨k,by nlinarith [hn.pos]⟩
    have:=Q4 (by decide) tw
    have:=hn.two_le;omega
  set w:ℤ:=q.num
  have hw:(w:ℚ)=2*x.im:=by
   have gt:=Xd q
   rw [wx] at gt;simpa [w,q] using gt.symm
  have d06:u^2-2*(n:ℤ)*w^2=4*v:=by
   have hq':((u^2-2*(n:ℤ)*w^2:ℤ):ℚ)=((4*v:ℤ):ℚ):=by
    push_cast at gh ⊢;rw [hw];linarith [gh]
   exact_mod_cast hq'
  have og:¬ (2 ∣ n):=by
   intro h;rcases (ZC hn).mp h with h1 | h2
   · omega
   · exact gw h2.symm
  have ta:(2:ℤ) ∣ u:=by
   have h1:(2:ℤ) ∣ u^2:=⟨(n:ℤ)*w^2+2*v,by linarith⟩
   have h2:2 ∣ u.natAbs^2:=by
    have:=Int.natAbs_dvd_natAbs.mpr h1
    simpa [Int.natAbs_pow] using this
   exact Int.natCast_dvd.mpr (QF Q2 h2)
  obtain ⟨a,rfl⟩:=ta
  have sz:(2:ℤ) ∣ w:=by
   have h1:(2:ℤ) ∣ (n:ℤ)*w^2:=⟨a^2-v,by linarith⟩
   have h2:2 ∣ n*w.natAbs^2:=by
    have:=Int.natAbs_dvd_natAbs.mpr h1
    simpa [Int.natAbs_mul,Int.natAbs_pow] using this
   have h3:2 ∣ w.natAbs^2:=(XH Q2).mp h2 |>.resolve_left og
   exact Int.natCast_dvd.mpr (QF Q2 h3)
  obtain ⟨b,hb⟩:=sz
  refine ⟨⟨a,b⟩,Subtype.ext ?_⟩
  have a17:incl ⟨a,b⟩=x:=by
   rw [q9];ext
   ·
    have hu':(2*a:ℚ)=2*x.re:=by simpa using hu
    linarith
   ·
    have hw':(2*b:ℚ)=2*x.im:=by rw [hb] at hw;simpa using hw
    linarith
  show eQ (incl ⟨a,b⟩)=y
  rw [a17,AlgEquiv.apply_symm_apply]
 exact ⟨AlgEquiv.ofBijective g ⟨yf,ud⟩⟩

open scoped BigOperators Topology
open Complex MeasureTheory Set Filter
noncomputable section
namespace ShintaniCone
def B1 (x:ℝ):ℝ:=x-1/2
def B2 (x:ℝ):ℝ:=x^2-x+1/6
def phi (x w:ℝ):ℝ :=
 if w=0 then 1 else w*Real.exp (-x*w)/(1-Real.exp (-w))
def d65 (x w:ℝ):ℝ :=
 phi x w-(1-B1 x*w+B2 x/2*w^2)
private def d66 (x w:ℝ):ℝ :=
 w*Real.exp (-x*w)-(1-Real.exp (-w))*(1-B1 x*w+B2 x/2*w^2)
private lemma d30 {w:ℝ} (hw:0 ≤ w):w/(1+w) ≤ 1-Real.exp (-w):=by
 have h1:1+w ≤ Real.exp w:=by linarith [XC w]
 have e9:0 < 1+w:=by linarith
 have f2:Real.exp (-w) ≤ (1+w)⁻¹:=by rw [Real.exp_neg];exact inv_anti₀ e9 h1
 have a9:1-(1+w)⁻¹=w/(1+w):=by field_simp;ring
 linarith
private lemma d28 {w:ℝ} (hw:0 < w):0 < 1-Real.exp (-w):=by
 have h:=d30 hw.le
 have e9:0 < w/(1+w):=div_pos hw (by linarith)
 linarith
private lemma d11 {g g':ℝ→ ℝ}
  (fe:g 0=0) (hd:∀ s:ℝ,HasDerivAt g (g' s) s) (e9:∀ s ≥ 0,0 ≤ g' s) :
  ∀ a ≥ 0,0 ≤ g a:=by
 intro a ha
 have rr:MonotoneOn g (Ici 0) :=
  monotoneOn_of_deriv_nonneg (convex_Ici 0)
   (λ s _↦ (hd s).continuousAt.continuousWithinAt)
   (λ s _↦ (hd s).differentiableAt.differentiableWithinAt)
   (λ s hs↦ by rw [(hd s).deriv];exact e9 s (le_of_lt (by simpa using hs)))
 have h0:(0:ℝ)∈Ici (0:ℝ):=Set.mem_Ici.mpr le_rfl
 have:=rr h0 ha ha
 linarith
private lemma d41 {a:ℝ} : 1-a ≤ Real.exp (-a):=by linarith [XC (-a)]
private lemma d31 (s:ℝ) :
  HasDerivAt (λ t:ℝ↦ Real.exp (-t)) (-Real.exp (-s)) s:=by
 simpa using (hasDerivAt_neg s).exp
private lemma d51 {a:ℝ} (ha:0 ≤ a):Real.exp (-a) ≤ 1-a+a^2/2:=by
 have h:=d11 (g:=fun s=>(1-s+s^2/2)-Real.exp (-s))
  (g':=fun s=>Real.exp (-s)-(1-s)) (by simp)
  (λ   s↦ by
   have h1:HasDerivAt (λ t:ℝ↦ 1-t) (-1) s:=by simpa using (hasDerivAt_const s (1:ℝ)).fun_sub (hasDerivAt_id s)
   have h2:HasDerivAt (λ t:ℝ↦ t^2/2) s s :=
    ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
   exact ((h1.fun_add h2).fun_sub (d31 s)).congr_deriv (by ring))
  (λ s _↦ by linarith [d41 (a:=s)]) a ha
 linarith
private lemma d52 {a:ℝ} (ha:0 ≤ a) :
  1-a+a^2/2-a^3/6 ≤ Real.exp (-a):=by
 have h:=d11
  (g:=fun s=>Real.exp (-s)-(1-s+s^2/2-s^3/6))
  (g':=fun s=>(1-s+s^2/2)-Real.exp (-s)) (by simp)
  (λ   s↦ by
   have h1:HasDerivAt (λ t:ℝ↦ 1-t) (-1) s:=by simpa using (hasDerivAt_const s (1:ℝ)).fun_sub (hasDerivAt_id s)
   have h2:HasDerivAt (λ t:ℝ↦ t^2/2) s s :=
    ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
   have h3:HasDerivAt (λ t:ℝ↦ t^3/6) (s^2/2) s :=
    ((hasDerivAt_pow 3 s).div_const 6).congr_deriv (by ring)
   exact ((d31 s).fun_sub ((h1.fun_add h2).fun_sub h3)).congr_deriv (by ring))
  (λ s hs↦ by linarith [d51 hs]) a ha
 linarith
private lemma d53 {a:ℝ} (ha:0 ≤ a) :
  Real.exp (-a) ≤ 1-a+a^2/2-a^3/6+a^4/24:=by
 have h:=d11
  (g:=fun s=>(1-s+s^2/2-s^3/6+s^4/24)-Real.exp (-s))
  (g':=fun s=>Real.exp (-s)-(1-s+s^2/2-s^3/6)) (by simp)
  (λ   s↦ by
   have h1:HasDerivAt (λ t:ℝ↦ 1-t) (-1) s:=by simpa using (hasDerivAt_const s (1:ℝ)).fun_sub (hasDerivAt_id s)
   have h2:HasDerivAt (λ t:ℝ↦ t^2/2) s s :=
    ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
   have h3:HasDerivAt (λ t:ℝ↦ t^3/6) (s^2/2) s :=
    ((hasDerivAt_pow 3 s).div_const 6).congr_deriv (by ring)
   have h4:HasDerivAt (λ t:ℝ↦ t^4/24) (s^3/6) s :=
    ((hasDerivAt_pow 4 s).div_const 24).congr_deriv (by ring)
   exact ((((h1.fun_add h2).fun_sub h3).fun_add h4).fun_sub (d31 s)).congr_deriv (by ring))
  (λ s hs↦ by linarith [d52 hs]) a ha
 linarith
private lemma d22 {a:ℝ} (ha:0 ≤ a) :
  |Real.exp (-a)-(1-a+a^2/2-a^3/6)| ≤ a^4/24:=by
 rw [Zf];constructor <;> linarith [d52 ha,d53 ha]
private lemma d23 {a:ℝ} (ha:0 ≤ a) :
  |Real.exp (-a)-(1-a+a^2/2)| ≤ a^3/6:=by
 rw [Zf];constructor <;> linarith [d51 ha,d52 ha]
private lemma d58 {x:ℝ} (g7:0 ≤ x) (k3:x ≤ 1) : |B1 x| ≤ 1/2:=by rw [B1,Zf];constructor <;> linarith
private lemma d59 {x:ℝ} (g7:0 ≤ x) (k3:x ≤ 1) : |B2 x| ≤ 1/6:=by rw [B2,Zf];constructor <;> nlinarith
private lemma d54 {x w M:ℝ} (g7:0 ≤ x) (k3:x ≤ 1) (c8:0 < w) (w5:w ≤ M) :
  |d66 x w| ≤ (1+M+M^2)*w^4:=by
 set r1:=Real.exp (-x*w)-(1-x*w+(x*w)^2/2)
 set r2:=Real.exp (-w)-(1-w+w^2/2-w^3/6)
 have ws : |r1| ≤ (x*w)^3/6:=by simpa [r1,neg_mul] using d23 (Qk g7 c8.le)
 have bb : |r2| ≤ w^4/24:=d22 c8.le
 have pu:Real.exp (-x*w)=1-x*w+(x*w)^2/2+r1:=by dsimp [r1];ring
 have pt:Real.exp (-w)=1-w+w^2/2-w^3/6+r2:=by dsimp [r2];ring
 have tu:d66 x w =
   w*r1+r2*(1-B1 x*w+B2 x/2*w^2) +
   w^4*(B1 x/6+B2 x/4)-w^5*(B2 x/12):=by
  simp only [d66,B1,B2];rw [pu,pt];ring
 have hB1:=d58 g7 k3
 have hB2:=d59 g7 k3
 have oc:0 ≤ M:=le_trans c8.le w5
 have hxw:(x*w)^3 ≤ w^3 :=
  pow_le_pow_left₀ (Qk g7 c8.le) (by nlinarith) 3
 have hQ : |1-B1 x*w+B2 x/2*w^2| ≤ 1+M/2+M^2/12:=by
  have h1:=Qq (1-B1 x*w) (B2 x/2*w^2)
  have h2 : |1-B1 x*w| ≤ 1+|B1 x| * w:=by
   have:=Zn (1:ℝ) (B1 x*w)
   rw [abs_one,abs_mul,Qe c8] at this;exact this
  have h3 : |B2 x/2*w^2|=|B2 x|/2*w^2:=by rw [abs_mul,abs_div,Qe (by positivity:(0:ℝ) < 2),Qf (QY w)]
  have h4 : |B1 x| * w ≤ (1/2)*M:=by gcongr
  have h5 : |B2 x|/2*w^2 ≤ (1/6)/2*M^2:=by gcongr
  linarith
 have ht1 : |w*r1| ≤ w^4/6:=by
  rw [abs_mul,Qe c8]
  calc
   w*|r1| ≤ w*((x*w)^3/6):=by gcongr
   _ ≤ w*(w^3/6):=by gcongr
   _=w^4/6:=by ring
 have i0 : |r2*(1-B1 x*w+B2 x/2*w^2)| ≤
   (1+M/2+M^2/12)/24*w^4:=by
  rw [abs_mul]
  calc
   |r2| * |1-B1 x*w+B2 x/2*w^2|
    ≤ (w^4/24)*(1+M/2+M^2/12):=by gcongr
   _=(1+M/2+M^2/12)/24*w^4:=by ring
 have ht3 : |w^4*(B1 x/6+B2 x/4)| ≤ (1/8)*w^4:=by
  rw [abs_mul,Qf (by positivity:(0:ℝ) ≤ w^4)]
  have hbc : |B1 x/6+B2 x/4| ≤ 1/8:=by
   have:=Qq (B1 x/6) (B2 x/4)
   rw [abs_div,abs_div,Qe (by norm_num:(0:ℝ) < 6),
     Qe (by norm_num:(0:ℝ) < 4)] at this
   linarith
  calc
   w^4*|B1 x/6+B2 x/4| ≤ w^4*(1/8):=by gcongr
   _=(1/8)*w^4:=by ring
 have ht4 : |w^5*(B2 x/12)| ≤ (M/72)*w^4:=by
  rw [abs_mul,Qf (by positivity:(0:ℝ) ≤ w^5),abs_div,
    Qe (by norm_num:(0:ℝ) < 12)]
  calc
   w^5*(|B2 x|/12)=w*(|B2 x|/12)*w^4:=by ring
   _ ≤ M*((1/6)/12)*w^4:=by gcongr
   _=(M/72)*w^4:=by ring
 rw [tu]
 have ca : |w*r1+r2*(1-B1 x*w+B2 x/2*w^2) +
   w^4*(B1 x/6+B2 x/4)-w^5*(B2 x/12)| ≤
   |w*r1|+|r2*(1-B1 x*w+B2 x/2*w^2)| +
   |w^4*(B1 x/6+B2 x/4)|+|w^5*(B2 x/12)|:=by
  have h1:=Zn (w*r1+r2*(1-B1 x*w+B2 x/2*w^2) +
   w^4*(B1 x/6+B2 x/4)) (w^5*(B2 x/12))
  have h2:=Qq (w*r1+r2*(1-B1 x*w+B2 x/2*w^2))
   (w^4*(B1 x/6+B2 x/4))
  have h3:=Qq (w*r1) (r2*(1-B1 x*w+B2 x/2*w^2))
  linarith
 have hw4:0 ≤ w^4:=by positivity
 have a65:(1:ℝ)/6+(1+M/2+M^2/12)/24+1/8+M/72 ≤ 1+M+M^2:=by nlinarith
 calc
  |w*r1+r2*(1-B1 x*w+B2 x/2*w^2) +
    w^4*(B1 x/6+B2 x/4)-w^5*(B2 x/12)|
   ≤ (1/6+(1+M/2+M^2/12)/24+1/8+M/72)*w^4:=by linarith
  _ ≤ (1+M+M^2)*w^4:=by gcongr
lemma d55 {x w M:ℝ} (g7:0 ≤ x) (k3:x ≤ 1) (c8:0 < w) (w5:w ≤ M) :
  |d65 x w| ≤ (1+M)*(1+M+M^2)*w^3:=by
 have h1:=d28 c8
 have af:=d30 c8.le
 have ts:d65 x w=d66 x w/(1-Real.exp (-w)):=by
  simp only [d65,phi,c8.ne',↓reduceIte,d66]
  field_simp [h1.ne']
 rw [ts,abs_div,Qe h1]
 have ce:=d54 g7 k3 c8 w5
 have t9:0 < w/(1+w):=div_pos c8 (by linarith)
 have oc:0 ≤ M:=le_trans c8.le w5
 calc
  |d66 x w|/(1-Real.exp (-w))
   ≤ ((1+M+M^2)*w^4)/(w/(1+w)) :=
    div_le_div₀ (by positivity) ce t9 af
  _=(1+w)*(1+M+M^2)*w^3:=by field_simp [c8.ne']
  _ ≤ (1+M)*(1+M+M^2)*w^3:=by gcongr
private def d66' (x w:ℝ):ℝ :=
 (1-x*w)*Real.exp (-x*w)
  - Real.exp (-w)*(1-B1 x*w+B2 x/2*w^2)
  - (1-Real.exp (-w))*(-B1 x+B2 x*w)
private lemma d35 (x w:ℝ):HasDerivAt (d66 x) (d66' x w) w:=by
 have h1:HasDerivAt (λ t:ℝ↦ t*Real.exp (-x*t))
   ((1-x*w)*Real.exp (-x*w)) w:=by
  have hm:HasDerivAt (λ t:ℝ↦ -x*t) (-x) w :=
   ((hasDerivAt_id w).const_mul (-x)).congr_deriv (by ring)
  have he:HasDerivAt (λ t:ℝ↦ Real.exp (-x*t)) (-x*Real.exp (-x*w)) w :=
   hm.exp.congr_deriv (by ring)
  exact ((hasDerivAt_id w).fun_mul he).congr_deriv (by simp [id];ring)
 have h2:HasDerivAt (λ t:ℝ↦ 1-Real.exp (-t)) (Real.exp (-w)) w :=
  ((hasDerivAt_const w (1:ℝ)).fun_sub (d31 w)).congr_deriv (by ring)
 have h3:HasDerivAt (λ t:ℝ↦ 1-B1 x*t+B2 x/2*t^2)
   (-B1 x+B2 x*w) w:=by
  have ha:HasDerivAt (λ t:ℝ↦ 1-B1 x*t) (-B1 x) w:=by
   have hm:HasDerivAt (λ t:ℝ↦ B1 x*t) (B1 x) w :=
    ((hasDerivAt_id w).const_mul (B1 x)).congr_deriv (by ring)
   exact ((hasDerivAt_const w (1:ℝ)).fun_sub hm).congr_deriv (by ring)
  have hb:HasDerivAt (λ t:ℝ↦ B2 x/2*t^2) (B2 x*w) w :=
   ((hasDerivAt_pow 2 w).const_mul (B2 x/2)).congr_deriv (by ring)
  exact ha.fun_add hb
 exact (h1.fun_sub (h2.fun_mul h3)).congr_deriv (by simp only [d66'];ring)
private lemma d46 {x w M:ℝ} (g7:0 ≤ x) (k3:x ≤ 1) (c8:0 < w) (w5:w ≤ M) :
  |d66' x w| ≤ 4*(1+M)^3*w^3:=by
 set r1:=Real.exp (-x*w)-(1-x*w+(x*w)^2/2)
 set r2:=Real.exp (-w)-(1-w+w^2/2-w^3/6)
 have ws : |r1| ≤ (x*w)^3/6:=by simpa [r1,neg_mul] using d23 (Qk g7 c8.le)
 have bb : |r2| ≤ w^4/24:=d22 c8.le
 have pu:Real.exp (-x*w)=1-x*w+(x*w)^2/2+r1:=by dsimp [r1];ring
 have pt:Real.exp (-w)=1-w+w^2/2-w^3/6+r2:=by dsimp [r2];ring
 have oc:0 ≤ M:=le_trans c8.le w5
 have hxw:(x*w)^3 ≤ w^3 :=
  pow_le_pow_left₀ (Qk g7 c8.le) (by nlinarith) 3
 have a9:d66' x w =
   (1-x*w)*r1
   - r2*((1/2+x)+(1/3-x^2)*w+(1/12-x/2+x^2/2)*w^2)
   + w^3*(-x^3/2+x^2-x/3)
   + w^4*(1/72+x/4-5*x^2/12)
   + w^5*((1/6-x+x^2)/12):=by
  simp only [d66',B1,B2];rw [pu,pt];ring
 have hx2:0 ≤ x^2 ∧ x^2 ≤ 1:=⟨QY x,by nlinarith⟩
 have hx3:0 ≤ x^3 ∧ x^3 ≤ 1:=⟨by positivity,by nlinarith [hx2.2]⟩
 have n4 : |(1-x*w)*r1| ≤ ((1+M)/6)*w^3:=by
  rw [abs_mul]
  have h1x : |1-x*w| ≤ 1+M:=by
   have:=Zn (1:ℝ) (x*w)
   rw [abs_one,Qf (Qk g7 c8.le)] at this;nlinarith
  calc
   |1-x*w| * |r1| ≤ (1+M)*((x*w)^3/6):=by gcongr
   _ ≤ (1+M)*(w^3/6):=by gcongr
   _=((1+M)/6)*w^3:=by ring
 have db : |r2*((1/2+x)+(1/3-x^2)*w +
   (1/12-x/2+x^2/2)*w^2)| ≤ (M*(2+M+M^2)/24)*w^3:=by
  rw [abs_mul]
  have hq0 : |1/2+x| ≤ 2:=by rw [Zf];constructor <;> linarith
  have ek : |1/3-x^2| ≤ 1:=by rw [Zf];constructor <;> linarith
  have x1 : |1/12-x/2+x^2/2| ≤ 1:=by rw [Zf];constructor <;> linarith
  have hq : |(1/2+x)+(1/3-x^2)*w +
    (1/12-x/2+x^2/2)*w^2| ≤ 2+M+M^2:=by
   have h1:=Qq ((1/2+x)+(1/3-x^2)*w)
    ((1/12-x/2+x^2/2)*w^2)
   have h2:=Qq (1/2+x) ((1/3-x^2)*w)
   have h3 : |(1/3-x^2)*w| ≤ M:=by rw [abs_mul,Qe c8];nlinarith
   have h4 : |(1/12-x/2+x^2/2)*w^2| ≤ M^2:=by
    rw [abs_mul,Qf (QY w)]
    calc
     |1/12-x/2+x^2/2| * w^2 ≤ 1*M^2:=by gcongr
     _=M^2:=one_mul _
   linarith
  calc
   |r2| * |(1/2+x)+(1/3-x^2)*w +
     (1/12-x/2+x^2/2)*w^2|
    ≤ (w^4/24)*(2+M+M^2):=by gcongr
   _=w*((2+M+M^2)/24)*w^3:=by ring
   _ ≤ M*((2+M+M^2)/24)*w^3:=by gcongr
   _=(M*(2+M+M^2)/24)*w^3:=by ring
 have ha3 : |w^3*(-x^3/2+x^2-x/3)| ≤ 2*w^3:=by
  rw [abs_mul,Qf (by positivity:(0:ℝ) ≤ w^3)]
  have hc : |-x^3/2+x^2-x/3| ≤ 2:=by rw [Zf];constructor <;> linarith
  calc
   w^3*|-x^3/2+x^2-x/3| ≤ w^3*2:=by gcongr
   _=2*w^3:=by ring
 have ha4 : |w^4*(1/72+x/4-5*x^2/12)| ≤ M*w^3:=by
  rw [abs_mul,Qf (by positivity:(0:ℝ) ≤ w^4)]
  have hc : |1/72+x/4-5*x^2/12| ≤ 1:=by rw [Zf];constructor <;> linarith
  calc
   w^4*|1/72+x/4-5*x^2/12|=w*|1/72+x/4-5*x^2/12| * w^3:=by ring
   _ ≤ M*1*w^3:=by gcongr
   _=M*w^3:=by ring
 have ha5 : |w^5*((1/6-x+x^2)/12)| ≤ M^2*w^3:=by
  rw [abs_mul,Qf (by positivity:(0:ℝ) ≤ w^5)]
  have hc : |(1/6-x+x^2)/12| ≤ 1:=by rw [Zf];constructor <;> linarith
  calc
   w^5*|(1/6-x+x^2)/12|=w^2*|(1/6-x+x^2)/12| * w^3:=by ring
   _ ≤ M^2*1*w^3:=by gcongr
   _=M^2*w^3:=by ring
 rw [a9]
 set t1:=(1-x*w)*r1
 set t2:=r2*((1/2+x)+(1/3-x^2)*w +
  (1/12-x/2+x^2/2)*w^2)
 set t3:=w^3*(-x^3/2+x^2-x/3)
 set t4:=w^4*(1/72+x/4-5*x^2/12)
 set t5:=w^5*((1/6-x+x^2)/12)
 have ca : |t1-t2+t3+t4+t5| ≤ |t1|+|t2|+|t3|+|t4|+|t5|:=by
  have h1:=Qq (t1-t2+t3+t4) t5
  have h2:=Qq (t1-t2+t3) t4
  have h3:=Qq (t1-t2) t3
  have h4:=Zn t1 t2
  linarith
 have hw3:0 ≤ w^3:=by positivity
 have hM2:0 ≤ M^2:=QY M
 have hM3:0 ≤ M^3:=by positivity
 have a65:(1+M)/6+M*(2+M+M^2)/24+2+M+M^2 ≤ 4*(1+M)^3:=by
  have fg:4*(1+M)^3=4+12*M+12*M^2+4*M^3:=by ring
  have b0:M*(2+M+M^2)=2*M+M^2+M^3:=by ring
  linarith
 calc
  |t1-t2+t3+t4+t5|
   ≤ ((1+M)/6+M*(2+M+M^2)/24+2+M+M^2)*w^3:=by linarith
  _ ≤ 4*(1+M)^3*w^3:=by gcongr
lemma d12 {x w M:ℝ}
  (g7:0 ≤ x) (k3:x ≤ 1) (c8:0 < w) (w5:w ≤ M) :
  ∃ d:ℝ,HasDerivAt (d65 x) d w ∧ |d| ≤ 5*(1+M)^5*w^2:=by
 have h1:=d28 c8
 have af:=d30 c8.le
 have h2:HasDerivAt (λ t:ℝ↦ 1-Real.exp (-t)) (Real.exp (-w)) w :=
  ((hasDerivAt_const w (1:ℝ)).fun_sub (d31 w)).congr_deriv (by ring)
 have i4:HasDerivAt (λ t:ℝ↦ d66 x t/(1-Real.exp (-t)))
   ((d66' x w*(1-Real.exp (-w))-d66 x w*Real.exp (-w)) /
    (1-Real.exp (-w))^2) w :=
  (d35 x w).fun_div h2 h1.ne'
 have hEq:(λ t:ℝ↦ d66 x t/(1-Real.exp (-t))) =ᶠ[𝓝 w] d65 x:=by
  filter_upwards [eventually_gt_nhds c8] with t ht
  simp only [d65,phi,ht.ne',↓reduceIte,d66]
  field_simp [(d28 ht).ne']
 refine ⟨_,i4.congr_of_eventuallyEq hEq.symm,?_⟩
 have ce:=d54 g7 k3 c8 w5
 have d05:=d46 g7 k3 c8 w5
 have oc:0 ≤ M:=le_trans c8.le w5
 have ui:Real.exp (-w) ≤ 1:=QX.mpr (by linarith)
 have b86:1-Real.exp (-w) ≤ w:=by linarith [d41 (a:=w)]
 have z2 : |d66' x w*(1-Real.exp (-w))-d66 x w*Real.exp (-w)| ≤
   (4*(1+M)^3+(1+M+M^2))*w^4:=by
  have ht:=Zn (d66' x w*(1-Real.exp (-w))) (d66 x w*Real.exp (-w))
  have ha : |d66' x w*(1-Real.exp (-w))| ≤ 4*(1+M)^3*w^4:=by
   rw [abs_mul,Qe h1]
   calc
    |d66' x w| * (1-Real.exp (-w))
     ≤ (4*(1+M)^3*w^3)*w:=by gcongr
    _=4*(1+M)^3*w^4:=by ring
  have hb : |d66 x w*Real.exp (-w)| ≤ (1+M+M^2)*w^4:=by
   rw [abs_mul,Qe (Qu _)]
   calc
    |d66 x w| * Real.exp (-w) ≤ ((1+M+M^2)*w^4)*1:=by gcongr
    _=(1+M+M^2)*w^4:=mul_one _
  linarith
 have t9:0 < w/(1+w):=div_pos c8 (by linarith)
 have a57:(w/(1+w))^2 ≤ (1-Real.exp (-w))^2 :=
  pow_le_pow_left₀ t9.le af 2
 rw [abs_div,Qe (Zu h1)]
 calc
  |d66' x w*(1-Real.exp (-w))-d66 x w*Real.exp (-w)|/(1-Real.exp (-w))^2
   ≤ ((4*(1+M)^3+(1+M+M^2))*w^4)/(w/(1+w))^2 :=
    div_le_div₀ (by positivity) z2 (Zu t9) a57
  _=(1+w)^2*(4*(1+M)^3+(1+M+M^2))*w^2:=by field_simp [c8.ne']
  _ ≤ (1+M)^2*(5*(1+M)^3)*w^2:=by
    have hM2:0 ≤ M^2:=QY M
    have hM3:0 ≤ M^3:=by positivity
    have h45:4*(1+M)^3+(1+M+M^2) ≤ 5*(1+M)^3:=by
     have:(1+M)^3=1+3*M+3*M^2+M^3:=by ring
     linarith
    have h1w:(1+w)^2 ≤ (1+M)^2:=by gcongr
    gcongr
  _=5*(1+M)^5*w^2:=by ring
end ShintaniCone
namespace ShintaniCone
private lemma d29 {u ε:ℝ} (a0:0 < u) (y6:u ≤ 1) (hε:0 < ε) :
  |Real.log u| ≤ u^(-ε)/ε:=by
 have p5:Real.log u ≤ 0:=Zo a0.le y6
 rw [Zv p5]
 have h1:Real.log (u^(-ε)) ≤ u^(-ε):=by linarith [Q1 (QC a0 (-ε))]
 rw [log_rpow a0] at h1
 have h2:ε*(-Real.log u) ≤ u^(-ε):=by linarith
 exact (le_div_iff₀' hε).mpr h2
private lemma d0 {b α:ℝ} (y9:0 < b) (fu:b ≤ 1)
  (hα : -1 < α) :
  IntegrableOn (λ u:ℝ↦ u^α*(1+|Real.log u|)) (Ioc 0 b) volume:=by
 set ε:=(α+1)/2
 have hε:0 < ε:=by dsimp [ε];linarith
 have hα' : -1 < α-ε:=by dsimp [ε];linarith
 have hint:IntegrableOn (λ u:ℝ↦ (1+1/ε)*u^(α-ε)) (Ioc 0 b) volume:=by
  have b4:IntervalIntegrable (λ u:ℝ↦ u^(α-ε)) volume 0 b :=
   intervalIntegral.intervalIntegrable_rpow' hα'
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le y9.le).mp b4).const_mul (1+1/ε)
 refine hint.mono' ?_ ?_
 ·
  refine Measurable.aestronglyMeasurable ?_
  fun_prop
 ·
  filter_upwards [Qh measurableSet_Ioc] with u hu
  have a0:0 < u:=hu.1
  have y6:u ≤ 1:=hu.2.trans fu
  have ey:=d29 a0 y6 hε
  have a18:1 ≤ u^(-ε):=by
   have:u^ε ≤ 1:=Xk a0.le y6 hε.le
   rw [QL a0.le]
   exact one_le_inv₀ (QC a0 ε) |>.mpr this
  rw [norm_eq_abs,Qf (Qk (Qg a0.le _) (by positivity))]
  calc
   u^α*(1+|Real.log u|)
    ≤ u^α*(u^(-ε)+u^(-ε)/ε):=by gcongr
   _=(1+1/ε)*(u^α*u^(-ε)):=by ring
   _=(1+1/ε)*u^(α-ε):=by rw [← QJ a0,sub_eq_add_neg]
private lemma d2 {M c:ℝ} (hc:0 < c) :
  IntegrableOn (λ u:ℝ↦ u^M*(1+|Real.log u|)*Real.exp (-c*u)) (Ioi 1) volume:=by
 set N:ℕ:=Nat.ceil (max M 0)+2
 have b72:M+1 ≤ (N:ℝ):=by
  have h1:max M 0 ≤ Nat.ceil (max M 0):=Nat.le_ceil _
  have h2:M ≤ max M 0:=le_max_left _ _
  simp only [N,cast_add,cast_ofNat];linarith
 have fr:0 < c/2:=half_pos hc
 have ps:IntegrableOn (λ u:ℝ↦ (2*(N.factorial:ℝ)/(c/2)^N)*Real.exp (-(c/2)*u))
   (Ioi 1) volume:=by
  have h1:IntegrableOn (λ u:ℝ↦ Real.exp (-(c/2)*u)) (Ioi 1) volume :=
   integrableOn_exp_mul_Ioi (Zy.mpr fr) 1
  exact h1.const_mul _
 refine ps.mono' ?_ ?_
 ·
  refine Measurable.aestronglyMeasurable ?_
  fun_prop
 ·
  filter_upwards [Qh measurableSet_Ioi] with u hu
  have y6:(1:ℝ) < u:=hu
  have a0:0 < u:=lt_trans zero_lt_one y6
  have ua:0 ≤ Real.log u:=log_nonneg y6.le
  have b91:Real.log u ≤ u:=by linarith [Q1 a0]
  have b89:u^M*(1+|Real.log u|) ≤ 2*u^(N:ℝ):=by
   rw [Qf ua]
   have w3:1+Real.log u ≤ 2*u:=by linarith
   have hr:u^M*(2*u)=2*u^(M+1):=by rw [QJ a0,X7];ring
   have rr:u^(M+1) ≤ u^(N:ℝ):=Qy y6.le b72
   calc
    u^M*(1+Real.log u) ≤ u^M*(2*u):=by gcongr
    _=2*u^(M+1):=hr
    _ ≤ 2*u^(N:ℝ):=by gcongr
  have x4:((c/2)*u)^N/(N.factorial:ℝ) ≤ Real.exp ((c/2)*u) :=
   Real.pow_div_factorial_le_exp ((c/2)*u) (by positivity) N
  have huN:u^(N:ℝ)*Real.exp (-(c/2)*u) ≤ (N.factorial:ℝ)/(c/2)^N:=by
   rw [rpow_natCast]
   have h1:(c/2)^N*u^N ≤ (N.factorial:ℝ)*Real.exp ((c/2)*u):=by
    rw [← mul_pow]
    have h':=(div_le_iff₀ (by positivity:(0:ℝ) < N.factorial)).mp x4
    linarith
   have h2:u^N ≤ ((N.factorial:ℝ)/(c/2)^N)*Real.exp ((c/2)*u):=by
    rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity:(0:ℝ) < (c/2)^N)]
    linarith
   have h3:Real.exp (-(c/2)*u)=(Real.exp ((c/2)*u))⁻¹:=by rw [← Real.exp_neg];congr 1;ring
   rw [h3]
   calc
    u^N*(Real.exp ((c/2)*u))⁻¹
     ≤ (((N.factorial:ℝ)/(c/2)^N)*Real.exp ((c/2)*u))*(Real.exp ((c/2)*u))⁻¹:=by
      gcongr
    _=(N.factorial:ℝ)/(c/2)^N:=by rw [mul_assoc,mul_inv_cancel₀ (Qu _).ne',mul_one]
  have kf:Real.exp (-c*u)=Real.exp (-(c/2)*u)*Real.exp (-(c/2)*u):=by rw [← QS];congr 1;ring
  rw [norm_eq_abs,Qf (by positivity)]
  calc
   u^M*(1+|Real.log u|)*Real.exp (-c*u)
    ≤ (2*u^(N:ℝ))*Real.exp (-c*u):=by gcongr
   _=2*(u^(N:ℝ)*Real.exp (-(c/2)*u))*Real.exp (-(c/2)*u):=by rw [kf];ring
   _ ≤ 2*((N.factorial:ℝ)/(c/2)^N)*Real.exp (-(c/2)*u):=by gcongr
   _=(2*(N.factorial:ℝ)/(c/2)^N)*Real.exp (-(c/2)*u):=by ring
private lemma d10 {v:ℝ} (c2:0 ≤ v) (v7:v ≤ 1/2)
  {s:ℂ} {B:ℝ} (hs : ‖s-1‖ ≤ B) :
  ‖((1-v:ℝ):ℂ)^(s-1)-1‖ ≤ 2*B*Real.exp B*v:=by
 have a6:0 < 1-v:=by linarith
 have c97:(1/2:ℝ) ≤ 1-v:=by linarith
 have p5:Real.log (1-v) ≤ 0:=Zo a6.le (by linarith)
 have ph : |Real.log (1-v)| ≤ 2*v:=by
  rw [Zv p5]
  have h:=Q1 (Qx.mpr a6)
  rw [ZJ] at h
  have f2:(1-v)⁻¹-1=v/(1-v):=by field_simp [a6.ne'];ring
  have i4:v/(1-v) ≤ 2*v:=by rw [div_le_iff₀ a6];nlinarith
  linarith
 have a62:((1-v:ℝ):ℂ)^(s-1)=Complex.exp ((s-1)*(Real.log (1-v):ℂ)):=by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr a6.ne'),
    ← Complex.ofReal_log a6.le,mul_comm]
 rw [a62]
 set z:ℂ:=(s-1)*(Real.log (1-v):ℂ)
 have d00 : ‖z‖ ≤ B*(2*v):=by
  rw [norm_mul,norm_real,norm_eq_abs]
  have hB0:0 ≤ B:=le_trans (norm_nonneg _) hs
  exact mul_le_mul hs ph (Qn _) hB0
 have b88 : ‖z‖ ≤ B:=by
  have hB0:0 ≤ B:=le_trans (norm_nonneg _) hs
  nlinarith
 have pr : ‖Complex.exp z-1‖ ≤ ‖z‖*Real.exp ‖z‖:=by
  have h:=Complex.norm_exp_sub_sum_le_norm_mul_exp z 1
  simpa using h
 have hB0:0 ≤ B:=le_trans (norm_nonneg _) hs
 calc
  ‖Complex.exp z-1‖ ≤ ‖z‖*Real.exp ‖z‖:=pr
  _ ≤ (B*(2*v))*Real.exp B:=by
    gcongr
  _=2*B*Real.exp B*v:=by ring
end ShintaniCone
namespace ShintaniCone
def d42 (g:ℝ→ ℝ) (s:ℂ):ℂ :=
 ∫ v in Ioc (0:ℝ) (1/2),
  (v:ℂ)^(s-1)*(((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ)-(g 0:ℂ))
def d56 (g:ℝ→ ℝ) (s:ℂ):ℂ :=
 ((1/2:ℝ):ℂ)^s*((g 0:ℂ)+(g 1:ℂ)) +
 s*d42 g s +
 s*d42 (λ v↦ g (1-v)) s
lemma d36 (g:ℝ→ ℝ) :
  d56 g 0=(g 0:ℂ)+(g 1:ℂ):=by
 simp [d56]
private lemma d27 {x:ℝ} (hx:0 < x) (w:ℂ) :
  ‖(x:ℂ)^w‖=x^w.re :=
 Q8 hx w
private lemma d13 {x:ℝ} (hx:0 < x) (s:ℂ) :
  HasDerivAt (λ z:ℂ↦ (x:ℂ)^(z-1))
   ((x:ℂ)^(s-1)*(Real.log x:ℂ)) s:=by
 have h1:HasDerivAt (λ z:ℂ↦ z-1) 1 s:=by simpa using (hasDerivAt_id s).sub_const (1:ℂ)
 have h2:=h1.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))
 simpa [Complex.ofReal_log hx.le] using h2
private lemma d3 {g:ℝ→ ℝ} {M L:ℝ}
  (g6:Measurable g) (hM:0 ≤ M) (hL:0 ≤ L)
  (e7:∀ v∈Icc (0:ℝ) (1/2),|g v| ≤ M)
  (p6:∀ v∈Icc (0:ℝ) (1/2),|g v-g 0| ≤ L*v) :
  DifferentiableOn ℂ (d42 g) {s:ℂ | -1/4 < s.re}:=by
 intro s₀ k4
 set α:ℝ:=(s₀.re+(-1/4:ℝ))/2
 have a15 : -1/4 < α:=by dsimp [α];linarith [show -1/4 < s₀.re from k4]
 have a14:α < s₀.re:=by dsimp [α];linarith [show -1/4 < s₀.re from k4]
 set δ:ℝ:=(s₀.re-α)/2
 have hδ:0 < δ:=by dsimp [δ];linarith
 set B:ℝ:=‖s₀-1‖+δ+1
 have hB:0 ≤ B:=by positivity
 set K:ℝ:=(2*B*Real.exp B*M+L)+2*Real.exp B*M
 have j6:IntegrableOn (λ v:ℝ↦ K*(v^α*(1+|Real.log v|))) (Ioc 0 (1/2)) volume :=
  (d0 (by norm_num) (by norm_num) (by linarith)).const_mul K
 let F:ℂ→ ℝ→ ℂ:=fun s v =>
  (v:ℂ)^(s-1)*(((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ)-(g 0:ℂ))
 let F':ℂ→ ℝ→ ℂ:=fun s v =>
  (v:ℂ)^(s-1)*(Real.log v:ℂ)*(((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ)-(g 0:ℂ)) +
  (v:ℂ)^(s-1)*(((1-v:ℝ):ℂ)^(s-1)*(Real.log (1-v):ℂ)*(g v:ℂ))
 have k6:∀ s∈Metric.ball s₀ δ,∀ v∈Ioc (0:ℝ) (1/2),
   ‖((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ)-(g 0:ℂ)‖ ≤ (2*B*Real.exp B*M+L)*v:=by
  intro s hs v hv
  have ei : ‖s-1‖ ≤ B:=by
   have h1 : ‖s-s₀‖ < δ:=Qw.mp hs
   calc
    ‖s-1‖=‖(s-s₀)+(s₀-1)‖:=by congr 1;ring
    _ ≤ ‖s-s₀‖+‖s₀-1‖:=Zp _ _
    _ ≤ B:=by dsimp [B];linarith
  have w6:v∈Icc (0:ℝ) (1/2):=⟨hv.1.le,hv.2⟩
  have c6:((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ)-(g 0:ℂ) =
    (((1-v:ℝ):ℂ)^(s-1)-1)*(g v:ℂ)+((g v-g 0:ℝ):ℂ):=by
   push_cast;ring
  rw [c6]
  have h1:=d10 hv.1.le hv.2 ei
  have h2 : ‖(g v:ℂ)‖ ≤ M:=by simpa [norm_real] using e7 v w6
  have h3 : ‖((g v-g 0:ℝ):ℂ)‖ ≤ L*v:=by rw [norm_real,norm_eq_abs];exact p6 v w6
  have a34:0 ≤ 2*B*Real.exp B*v:=by have:=hv.1.le;positivity
  calc
   ‖(((1-v:ℝ):ℂ)^(s-1)-1)*(g v:ℂ)+((g v-g 0:ℝ):ℂ)‖
    ≤ ‖(((1-v:ℝ):ℂ)^(s-1)-1)*(g v:ℂ)‖+‖((g v-g 0:ℝ):ℂ)‖:=Zp _ _
   _ ≤ (2*B*Real.exp B*v)*M+L*v:=by rw [norm_mul];gcongr
   _=(2*B*Real.exp B*M+L)*v:=by ring
 have w9:∀ s∈Metric.ball s₀ δ,α ≤ s.re:=by
  intro s hs
  have h1 : |s.re-s₀.re| ≤ ‖s-s₀‖:=by simpa [sub_re] using Q7 (s-s₀)
  have h2 : ‖s-s₀‖ < δ:=Qw.mp hs
  rw [Zf] at h1;dsimp [δ] at h2;linarith
 have r4:∀ s∈Metric.ball s₀ δ,∀ v∈Ioc (0:ℝ) (1/2),
   ‖((1-v:ℝ):ℂ)^(s-1)‖ ≤ Real.exp B:=by
  intro s hs v hv
  have ei : ‖s-1‖ ≤ B:=by
   have h1 : ‖s-s₀‖ < δ:=Qw.mp hs
   calc
    ‖s-1‖=‖(s-s₀)+(s₀-1)‖:=by congr 1;ring
    _ ≤ ‖s-s₀‖+‖s₀-1‖:=Zp _ _
    _ ≤ B:=by dsimp [B];linarith
  have a6:0 < 1-v:=by linarith [hv.2]
  rw [d27 a6]
  have p5:Real.log (1-v) ≤ 0:=Zo a6.le (by linarith [hv.1])
  have cg : -1 ≤ Real.log (1-v):=by
   have h:=Q1 (Qx.mpr a6)
   rw [ZJ] at h
   have:(1-v)⁻¹ ≤ 2:=by rw [inv_le_comm₀ a6 (by norm_num:(0:ℝ) < 2)];linarith [hv.2]
   linarith
  have e4 : |(s-1).re| ≤ B:=le_trans (Q7 _) ei
  rw [X9 a6]
  apply ZT.mpr
  have:Real.log (1-v)*(s-1).re ≤ |Real.log (1-v)| * |(s-1).re|:=by rw [← abs_mul];exact le_abs_self _
  have qe : |Real.log (1-v)| ≤ 1:=by rw [Zf];constructor <;> linarith
  calc
   Real.log (1-v)*(s-1).re ≤ |Real.log (1-v)| * |(s-1).re|:=this
   _ ≤ 1*B:=by gcongr
   _=B:=one_mul _
 have x5:HasDerivAt     (d42 g) (∫ v in Ioc (0:ℝ) (1/2),F' s₀ v) s₀:=by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
   (bound:=fun v=>K*(v^α*(1+|Real.log v|))) (Zj s₀ hδ)
   ?_ ?_ ?_ ?_ ?_ ?_).2
  ·
   exact Zc λ s↦ Measurable.aestronglyMeasurable (by
    refine Measurable.mul ?_ (Measurable.sub (Measurable.mul ?_ ?_) Qc)
    · exact (measurable_ofReal).pow_const _
    · exact (measurable_ofReal.comp (Qc.sub Qp)).pow_const _
    · exact measurable_ofReal.comp g6)
  ·
   have xy:IntegrableOn (λ v:ℝ↦ (2*B*Real.exp B*M+L)*v^α)
     (Ioc 0 (1/2)) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
     (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α))).const_mul _
   refine xy.mono' ?_ ?_
   ·
    exact Measurable.aestronglyMeasurable (by
     refine Measurable.mul ?_ (Measurable.sub (Measurable.mul ?_ ?_) Qc)
     · exact (measurable_ofReal).pow_const _
     · exact (measurable_ofReal.comp (Qc.sub Qp)).pow_const _
     · exact measurable_ofReal.comp g6)
   ·
    filter_upwards [Qh measurableSet_Ioc] with v hv
    have c2:0 < v:=hv.1
    have v7:v ≤ 1:=by linarith [hv.2]
    have r6:s₀∈Metric.ball s₀ δ:=ZR hδ
    rw [norm_mul,d27 c2]
    have e4:α ≤ s₀.re:=w9 s₀ r6
    have dy:v^(s₀-1).re*v ≤ v^α:=by
     have:v^(s₀-1).re*v=v^s₀.re:=by rw [sub_re,one_re,← Xp c2.ne'];ring_nf
     rw [this]
     exact Qr c2 v7 e4
    calc
     v^(s₀-1).re*‖((1-v:ℝ):ℂ)^(s₀-1)*(g v:ℂ)-(g 0:ℂ)‖
      ≤ v^(s₀-1).re*((2*B*Real.exp B*M+L)*v):=by
       gcongr;exact k6 s₀ r6 v hv
     _=(2*B*Real.exp B*M+L)*(v^(s₀-1).re*v):=by ring
     _ ≤ (2*B*Real.exp B*M+L)*v^α:=by gcongr
  ·
   exact Measurable.aestronglyMeasurable (by
    refine Measurable.add ?_ ?_
    ·
     refine Measurable.mul (Measurable.mul ?_ ?_) (Measurable.sub (Measurable.mul ?_ ?_) Qc)
     · exact measurable_ofReal.pow_const _
     · exact measurable_ofReal.comp QV
     · exact (measurable_ofReal.comp (Qc.sub Qp)).pow_const _
     · exact measurable_ofReal.comp g6
    ·
     refine Measurable.mul ?_ (Measurable.mul (Measurable.mul ?_ ?_) ?_)
     · exact measurable_ofReal.pow_const _
     · exact (measurable_ofReal.comp (Qc.sub Qp)).pow_const _
     · exact measurable_ofReal.comp (QV.comp (Qc.sub Qp))
     · exact measurable_ofReal.comp g6)
  ·
   filter_upwards [Qh measurableSet_Ioc] with v hv s hs
   have c2:0 < v:=hv.1
   have v7:v ≤ 1:=by linarith [hv.2]
   have a6:0 < 1-v:=by linarith [hv.2]
   have xo : |Real.log (1-v)| ≤ 2*v:=by
    have f7:Real.log (1-v) ≤ 0:=Zo a6.le (by linarith [hv.1])
    rw [Zv f7]
    have h:=Q1 (Qx.mpr a6)
    rw [ZJ] at h
    have f2:(1-v)⁻¹-1=v/(1-v):=by field_simp [a6.ne'];ring
    have i4:v/(1-v) ≤ 2*v:=by rw [div_le_iff₀ a6];nlinarith [hv.2]
    linarith
   have dy:v^(s-1).re*v ≤ v^α:=by
    have:v^(s-1).re*v=v^s.re:=by rw [sub_re,one_re,← Xp c2.ne'];ring_nf
    rw [this]
    exact Qr c2 v7 (w9 s hs)
   have wb : ‖(v:ℂ)^(s-1)*(Real.log v:ℂ) *
     (((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ)-(g 0:ℂ))‖ ≤
     (2*B*Real.exp B*M+L)*(v^α*|Real.log v|):=by
    rw [norm_mul,norm_mul,d27 c2,norm_real,norm_eq_abs]
    calc
     v^(s-1).re*|Real.log v| * ‖((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ)-(g 0:ℂ)‖
      ≤ v^(s-1).re*|Real.log v| * ((2*B*Real.exp B*M+L)*v):=by
       gcongr;exact k6 s hs v hv
     _=(2*B*Real.exp B*M+L)*((v^(s-1).re*v)*|Real.log v|):=by ring
     _ ≤ (2*B*Real.exp B*M+L)*(v^α*|Real.log v|):=by gcongr
   have wa : ‖(v:ℂ)^(s-1) *
     (((1-v:ℝ):ℂ)^(s-1)*(Real.log (1-v):ℂ)*(g v:ℂ))‖ ≤
     (2*Real.exp B*M)*v^α:=by
    rw [norm_mul,norm_mul,norm_mul,d27 c2,norm_real,
      norm_real,norm_eq_abs,norm_eq_abs]
    have hgv : |g v| ≤ M:=e7 v ⟨hv.1.le,hv.2⟩
    have b85:=r4 s hs v hv
    calc
     v^(s-1).re*(‖((1-v:ℝ):ℂ)^(s-1)‖*|Real.log (1-v)| * |g v|)
      ≤ v^(s-1).re*(Real.exp B*(2*v)*M):=by gcongr
     _=(2*Real.exp B*M)*(v^(s-1).re*v):=by ring
     _ ≤ (2*Real.exp B*M)*v^α:=by gcongr
   have js:0 ≤ (2*B*Real.exp B*M+L):=by positivity
   have et:0 ≤ 2*Real.exp B*M:=by positivity
   have hvα:0 ≤ v^α:=Qg c2.le α
   calc
    ‖F' s v‖
     ≤ ‖(v:ℂ)^(s-1)*(Real.log v:ℂ) *
       (((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ)-(g 0:ℂ))‖ +
      ‖(v:ℂ)^(s-1) *
       (((1-v:ℝ):ℂ)^(s-1)*(Real.log (1-v):ℂ)*(g v:ℂ))‖ :=
      Zp _ _
    _ ≤ (2*B*Real.exp B*M+L)*(v^α*|Real.log v|)+(2*Real.exp B*M)*v^α :=
      add_le_add wb wa
    _ ≤ K*(v^α*(1+|Real.log v|)):=by
      dsimp [K]
      have:0 ≤ v^α*|Real.log v|:=Qk hvα (Qn _)
      nlinarith
  · exact j6
  ·
   filter_upwards [Qh measurableSet_Ioc] with v hv s _
   have c2:0 < v:=hv.1
   have a6:0 < 1-v:=by linarith [hv.2]
   have p9:=d13 c2 s
   have p8:=((d13 a6 s).mul_const (g v:ℂ)).sub_const (g 0:ℂ)
   exact (p9.fun_mul p8).congr_deriv (by ring)
 exact x5.differentiableAt.differentiableWithinAt
end ShintaniCone
namespace ShintaniCone
private lemma d18 {b:ℝ} (hb:0 < b) {s:ℂ} (hs:0 < s.re) :
  ∫ v in Ioc (0:ℝ) b,(v:ℂ)^(s-1)=(b:ℂ)^s/s:=by
 rw [← Q9 hb.le]
 have n7:s≠0:=fun h=>by rw [h,zero_re] at hs;exact lt_irrefl _ hs
 have e4 : -1 < (s-1).re:=by rw [sub_re,one_re];linarith
 have hint:=integral_cpow (a:=(0:ℝ)) (b:=b) (r:=s-1)
  (Or.inl e4)
 simpa [sub_add_cancel,XN n7] using hint
lemma d7 {g:ℝ→ ℝ} {M L:ℝ}
  (g6:Measurable g) (hM:0 ≤ M) (hL:0 ≤ L)
  (e7:∀ v∈Icc (0:ℝ) 1,|g v| ≤ M)
  (a41:∀ v∈Icc (0:ℝ) (1/2),|g v-g 0| ≤ L*v)
  (a40:∀ v∈Icc (0:ℝ) (1/2),|g (1-v)-g 1| ≤ L*v) :
  DifferentiableOn ℂ (d56 g) {s:ℂ | -1/4 < s.re}:=by
 have h1:DifferentiableOn ℂ (d42 g) {s:ℂ | -1/4 < s.re} :=
  d3 g6 hM hL
   (λ v hv↦ e7 v ⟨hv.1,by linarith [hv.2]⟩) a41
 have h2:DifferentiableOn ℂ (d42 (λ v↦ g (1-v))) {s:ℂ | -1/4 < s.re} :=
  d3 (g6.comp (Qc.sub Qp)) hM hL
   (λ v hv↦ e7 (1-v) ⟨by linarith [hv.2],by linarith [hv.1]⟩)
   (λ v hv↦ by simpa using a40 v hv)
 have h0:DifferentiableOn ℂ (λ s:ℂ↦ ((1/2:ℝ):ℂ)^s*((g 0:ℂ)+(g 1:ℂ)))
   {s:ℂ | -1/4 < s.re}:=by
  intro s _
  exact (((hasDerivAt_id s).const_cpow (Or.inl (by norm_num))).mul_const _).differentiableAt.differentiableWithinAt
 exact (h0.add (differentiableOn_id.mul h1)).add (differentiableOn_id.mul h2)
lemma d19 {g:ℝ→ ℝ} {M:ℝ}
  (g6:Measurable g) (hM:0 ≤ M)
  (e7:∀ v∈Icc (0:ℝ) 1,|g v| ≤ M)
  {s:ℂ} (hs:0 < s.re) :
  d56 g s =
   s*∫ v in Ioc (0:ℝ) 1,(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ):=by
 have n7:s≠0:=fun h=>by rw [h,zero_re] at hs;exact lt_irrefl _ hs
 have j4:∀        (f:ℝ→ ℝ),Measurable f→ (∀ v∈Icc (0:ℝ) (1/2),|f v| ≤ M) →
   IntegrableOn (λ v:ℝ↦ (v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(f v:ℂ))
    (Ioc 0 (1/2)) volume:=by
  intro f hf yo
  have b4:IntegrableOn (λ v:ℝ↦ ((2:ℝ)^(|s.re-1|)*M)*v^(s.re-1))
    (Ioc 0 (1/2)) volume :=
   ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re-1))).const_mul _
  refine b4.mono' ?_ ?_
  ·
   exact Measurable.aestronglyMeasurable (by
    refine (Measurable.mul (Measurable.mul ?_ ?_) ?_)
    · exact measurable_ofReal.pow_const _
    · exact (measurable_ofReal.comp (Qc.sub Qp)).pow_const _
    · exact measurable_ofReal.comp hf)
  ·
   filter_upwards [Qh measurableSet_Ioc] with v hv
   have c2:0 < v:=hv.1
   have f3:0 < 1-v:=by linarith [hv.2]
   rw [norm_mul,norm_mul,d27 c2,d27 f3,
     norm_real,norm_eq_abs,sub_re,one_re]
   have oh:(1-v)^(s.re-1) ≤ (2:ℝ)^|s.re-1|:=by
    by_cases g8:0 ≤ s.re-1
    ·
     rw [Qf g8]
     calc
      (1-v)^(s.re-1) ≤ 1^(s.re-1) :=
        Zh f3.le (by linarith [hv.1]) g8
      _=1:=Xw _
      _ ≤ 2^(s.re-1):=Xl (by norm_num) g8
    ·
     push Not at g8
     rw [Xa g8]
     have h1:(1-v)^(s.re-1)=((1-v)⁻¹)^(-(s.re-1)):=by rw [Xx f3.le,← QL f3.le,neg_neg]
     rw [h1]
     have f2:(1-v)⁻¹ ≤ 2:=by rw [inv_le_comm₀ f3 (by norm_num:(0:ℝ) < 2)];linarith [hv.2]
     exact Zh (Za.mpr f3.le) f2 (by linarith)
   have hfv : |f v| ≤ M:=yo v ⟨hv.1.le,hv.2⟩
   calc
    v^(s.re-1)*(1-v)^(s.re-1)*|f v|
     ≤ v^(s.re-1)*(2:ℝ)^|s.re-1| * M:=by gcongr
    _=((2:ℝ)^|s.re-1| * M)*v^(s.re-1):=by ring
 have xz:∀ c:ℂ,IntegrableOn (λ v:ℝ↦ (v:ℂ)^(s-1)*c)
   (Ioc 0 (1/2)) volume:=by
  intro c
  have b4:IntegrableOn (λ v:ℝ↦ ‖c‖*v^(s.re-1)) (Ioc 0 (1/2)) volume :=
   ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re-1))).const_mul _
  refine b4.mono' (Measurable.aestronglyMeasurable
   ((measurable_ofReal.pow_const _).mul Qc)) ?_
  filter_upwards [Qh measurableSet_Ioc] with v hv
  rw [norm_mul,d27 hv.1,sub_re,one_re,mul_comm]
 have p7:∀ (f:ℝ→ ℝ),Measurable f→ (∀ v∈Icc (0:ℝ) (1/2),|f v| ≤ M) →
   ((1/2:ℝ):ℂ)^s*(f 0:ℂ)+s*d42 f s =
   s*∫ v in Ioc (0:ℝ) (1/2),
    (v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(f v:ℂ):=by
  intro f hf yo
  have c6:d42 f s =
    (∫ v in Ioc (0:ℝ) (1/2),(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(f v:ℂ)) -
    (∫ v in Ioc (0:ℝ) (1/2),(v:ℂ)^(s-1)*(f 0:ℂ)):=by
   unfold d42
   rw [← integral_sub (j4 f hf yo) (xz (f 0:ℂ))]
   refine setIntegral_congr_fun measurableSet_Ioc λ v _↦ by ring
  rw [c6,integral_mul_const,d18 (by norm_num) hs]
  field_simp [n7]
  ring
 have h1:=p7 g g6 (λ v hv↦ e7 v ⟨hv.1,by linarith [hv.2]⟩)
 have h2:=p7 (λ v↦ g (1-v)) (g6.comp (Qc.sub Qp))
  (λ v hv↦ e7 (1-v) ⟨by linarith [hv.2],by linarith [hv.1]⟩)
 have au : ∫ v in Ioc (0:ℝ) (1/2),
    (v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(g (1-v):ℂ) =
   ∫ v in Ioc (1/2:ℝ) 1,
    (v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ):=by
  rw [← Q9 (by norm_num:(0:ℝ) ≤ 1/2),
    ← Q9 (by norm_num:(1/2:ℝ) ≤ 1)]
  have g5:=intervalIntegral.integral_comp_sub_left
   (λ v:ℝ↦ (v:ℂ)^(s-1)*(1-(v:ℂ))^(s-1)*(g v:ℂ)) (1:ℝ)
   (a:=(0:ℝ)) (b:=1/2)
  norm_num at g5
  simp only [ofReal_sub,ofReal_one] at g5 ⊢
  rw [← g5]
  refine intervalIntegral.integral_congr λ v _↦ by ring
 have cw:IntegrableOn
   (λ v:ℝ↦ (v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ))
   (Ioc 0 1) volume:=by
  have jk:Ioc (0:ℝ) 1=Ioc 0 (1/2) ∪ Ioc (1/2) 1 :=
   (Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
  rw [jk,integrableOn_union]
  refine ⟨j4 g g6 (λ v hv↦ e7 v ⟨hv.1,by linarith [hv.2]⟩),?_⟩
  have mc:=j4 (λ v↦ g (1-v))
   (g6.comp (Qc.sub Qp))
   (λ v hv↦ e7 (1-v) ⟨by linarith [hv.2],by linarith [hv.1]⟩)
  have b47:IntegrableOn
    ((λ v:ℝ↦ (v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ)) ∘ (λ v↦ 1-v))
    (Ico 0 (1/2)) volume:=by
   have hae:(Ico (0:ℝ) (1/2):Set ℝ) =ᵐ[volume] Ioc 0 (1/2) :=
    Ico_ae_eq_Ioc
   rw [integrableOn_congr_set_ae hae]
   refine mc.congr_fun (λ v _↦ ?_) measurableSet_Ioc
   simp only [Z1]
   have:(1-(1-v):ℝ)=v:=by ring
   rw [this];ring
  have mz:=(Measure.measurePreserving_sub_left volume (1:ℝ)).integrableOn_comp_preimage
   (MeasurableEquiv.subLeft (1:ℝ)).measurableEmbedding
   (s:=Ioc (1/2:ℝ) 1)
   (f:=fun v:ℝ=>(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ))
  have oz:(λ v:ℝ↦ 1-v) ⁻¹' Ioc (1/2:ℝ) 1=Ico 0 (1/2):=by
   ext v;simp only [mem_preimage,mem_Ioc,mem_Ico];constructor <;> intro h <;> constructor <;> linarith
  rw [oz] at mz
  exact mz.mp b47
 have vv:(∫ v in Ioc (0:ℝ) (1/2),
    (v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ)) +
   (∫ v in Ioc (1/2:ℝ) 1,
    (v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ)) =
   ∫ v in Ioc (0:ℝ) 1,
    (v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ):=by
  rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
   (cw.mono_set (Ioc_subset_Ioc_right (by norm_num)))
   (cw.mono_set (Ioc_subset_Ioc_left (by norm_num))),
   Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)]
 simp only [sub_zero] at h2
 simp only [d56]
 calc
  ((1/2:ℝ):ℂ)^s*((g 0:ℂ)+(g 1:ℂ)) +
    s*d42 g s+s*d42 (λ v↦ g (1-v)) s
   = (((1/2:ℝ):ℂ)^s*(g 0:ℂ)+s*d42 g s) +
    (((1/2:ℝ):ℂ)^s*(g 1:ℂ)+s*d42 (λ v↦ g (1-v)) s):=by ring
  _=s*(∫ v in Ioc (0:ℝ) (1/2),
     (v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ)) +
    s*(∫ v in Ioc (0:ℝ) (1/2),
     (v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(g (1-v):ℂ)):=by
    rw [h1,h2]
  _=s*((∫ v in Ioc (0:ℝ) (1/2),
     (v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ)) +
    (∫ v in Ioc (1/2:ℝ) 1,
     (v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ))):=by
    rw [au,← mul_add]
  _=s*∫ v in Ioc (0:ℝ) 1,
     (v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(g v:ℂ):=by rw [vv]
end ShintaniCone
namespace ShintaniCone
def d47 (S:Set ℝ) (H:ℝ→ ℝ→ ℝ) (s:ℂ):ℂ :=
 ∫ p in S ×ˢ Ioc (0:ℝ) (1/2),
  (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1) *
   (((1-p.2:ℝ):ℂ)^(s-1)*(H p.1 p.2:ℂ)-(H p.1 0:ℂ))
def d60 (S:Set ℝ) (h:ℝ→ ℝ) (s:ℂ):ℂ :=
 ∫ u in S,(u:ℂ)^(2*s-3)*(h u:ℂ)
def d61 (S:Set ℝ) (H:ℝ→ ℝ→ ℝ) (s:ℂ):ℂ :=
 ((1/2:ℝ):ℂ)^s*(d60 S (λ u↦ H u 0) s+d60 S (λ u↦ H u 1) s) +
 s*d47 S H s +
 s*d47 S (λ u v↦ H u (1-v)) s
private lemma d8 {u:ℝ} (hu:0 < u) (s:ℂ) :
  HasDerivAt (λ z:ℂ↦ (u:ℂ)^(2*z-3))
   ((u:ℂ)^(2*s-3)*(2*(Real.log u:ℂ))) s:=by
 have h1:HasDerivAt (λ z:ℂ↦ 2*z-3) 2 s:=by
  have ha:HasDerivAt (λ z:ℂ↦ 2*z) 2 s:=by simpa using (hasDerivAt_id s).const_mul (2:ℂ)
  exact ha.sub_const (3:ℂ)
 have h2:=h1.const_cpow (Or.inl (ofReal_ne_zero.mpr hu.ne'))
 convert h2 using 1
 rw [Complex.ofReal_log hu.le];ring
private lemma d14 {S:Set ℝ} {h:ℝ→ ℝ}
  (b9:MeasurableSet S) (f6:∀ u∈S,0 < u) (cj:Measurable h)
  (m3:∀      s₀:ℂ,-1/4 < s₀.re→ ∃ δ > 0,∃ domU:ℝ→ ℝ,
   IntegrableOn domU S volume ∧
   ∀ s∈Metric.ball s₀ δ,∀ u∈S,
    u^(2*s.re-3)*(1+|Real.log u|)*|h u| ≤ domU u) :
  DifferentiableOn ℂ (d60 S h) {s:ℂ | -1/4 < s.re}:=by
 intro s₀ k4
 obtain ⟨δ,hδ,domU,i9,e7⟩:=m3 s₀ k4
 let F:ℂ→ ℝ→ ℂ:=fun s u=>(u:ℂ)^(2*s-3)*(h u:ℂ)
 let F':ℂ→ ℝ→ ℂ:=fun s u=>(u:ℂ)^(2*s-3)*(2*(Real.log u:ℂ))*(h u:ℂ)
 have x5:HasDerivAt (d60 S h) (∫ u in S,F' s₀ u) s₀:=by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
   (bound:=fun u=>2*domU u) (Zj s₀ hδ) ?_ ?_ ?_ ?_ ?_ ?_).2
  ·
   exact Zc λ s↦ Measurable.aestronglyMeasurable
    ((measurable_ofReal.pow_const _).mul (measurable_ofReal.comp cj))
  ·
   refine i9.mono' (Measurable.aestronglyMeasurable
    ((measurable_ofReal.pow_const _).mul (measurable_ofReal.comp cj))) ?_
   filter_upwards [Qh b9] with u hu
   have a0:=f6 u hu
   rw [norm_mul,d27 a0,norm_real,norm_eq_abs]
   have e4:(2*s₀-3).re=2*s₀.re-3:=by simp
   rw [e4]
   have h1:1 ≤ 1+|Real.log u|:=by linarith [Qn (Real.log u)]
   have hb:=e7 s₀ (ZR hδ) u hu
   have r9:0 ≤ u^(2*s₀.re-3):=Qg a0.le _
   have fy:0 ≤ |h u|:=Qn _
   calc
    u^(2*s₀.re-3)*|h u|=u^(2*s₀.re-3)*1*|h u|:=by ring
    _ ≤ u^(2*s₀.re-3)*(1+|Real.log u|)*|h u|:=by gcongr
    _ ≤ domU u:=hb
  ·
   exact Measurable.aestronglyMeasurable (by
    refine (Measurable.mul (Measurable.mul ?_ ?_) ?_)
    · exact measurable_ofReal.pow_const _
    · exact Qc.mul (measurable_ofReal.comp QV)
    · exact measurable_ofReal.comp cj)
  ·
   filter_upwards [Qh b9] with u hu s hs
   have a0:=f6 u hu
   rw [norm_mul,norm_mul,norm_mul,d27 a0,norm_real,
     norm_real,norm_eq_abs,norm_eq_abs]
   have a06 : ‖(2:ℂ)‖=2:=by norm_num
   have e4:(2*s-3).re=2*s.re-3:=by simp
   rw [a06,e4]
   have hb:=e7 s hs u hu
   have r9:0 ≤ u^(2*s.re-3):=Qg a0.le _
   have fy:0 ≤ |h u|:=Qn _
   nlinarith [Qn (Real.log u)]
  · exact i9.const_mul 2
  ·
   filter_upwards [Qh b9] with u hu s _
   exact (d8 (f6 u hu) s).mul_const (h u:ℂ)
 exact x5.differentiableAt.differentiableWithinAt
private lemma d5 {S:Set ℝ} {H:ℝ→ ℝ→ ℝ}
  (b9:MeasurableSet S) (f6:∀ u∈S,0 < u)
  (j2:Measurable (Function.uncurry H)) (q1:Measurable (λ u↦ H u 0))
  (m3:∀      s₀:ℂ,-1/4 < s₀.re→ ∃ δ > 0,∃ domU:ℝ→ ℝ,
   IntegrableOn domU S volume ∧
   (∀ u∈S,0 ≤ domU u) ∧
   (∀ s∈Metric.ball s₀ δ,∀ u∈S,∀ v∈Icc (0:ℝ) (1/2),
    u^(2*s.re-3)*(1+|Real.log u|)*|H u v| ≤ domU u) ∧
   (∀ s∈Metric.ball s₀ δ,∀ u∈S,∀ v∈Icc (0:ℝ) (1/2),
    u^(2*s.re-3)*(1+|Real.log u|)*|H u v-H u 0| ≤ domU u*v)) :
  DifferentiableOn ℂ (d47 S H) {s:ℂ | -1/4 < s.re}:=by
 intro s₀ k4
 obtain ⟨δ₁,hδ₁,domU,i9,fj,il,uo⟩:=m3 s₀ k4
 set α:ℝ:=(s₀.re+(-1/4:ℝ))/2
 have a15 : -1/4 < α:=by dsimp [α];linarith [show -1/4 < s₀.re from k4]
 have a14:α < s₀.re:=by dsimp [α];linarith [show -1/4 < s₀.re from k4]
 set δ:ℝ:=min δ₁ ((s₀.re-α)/2)
 have hδ:0 < δ:=lt_min hδ₁ (by linarith)
 have me:δ ≤ δ₁:=min_le_left _ _
 have b95:δ ≤ (s₀.re-α)/2:=min_le_right _ _
 set B:ℝ:=‖s₀-1‖+δ+1
 have hB:0 ≤ B:=by positivity
 set K:ℝ:=3*(2*B*Real.exp B+1)+2*Real.exp B
 have hK:0 ≤ K:=by positivity
 have a52:IntegrableOn (λ v:ℝ↦ v^α*(1+|Real.log v|)) (Ioc 0 (1/2)) volume :=
  d0 (by norm_num) (by norm_num) (by linarith)
 have fk:IntegrableOn
   (λ p:ℝ × ℝ↦ K*(domU p.1*(p.2^α*(1+|Real.log p.2|))))
   (S ×ˢ Ioc 0 (1/2)) (volume.prod volume):=by
  rw [IntegrableOn,← Qi]
  exact (i9.mul_prod a52).const_mul K
 let F:ℂ→ ℝ × ℝ→ ℂ:=fun s p =>
  (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1) *
   (((1-p.2:ℝ):ℂ)^(s-1)*(H p.1 p.2:ℂ)-(H p.1 0:ℂ))
 let F':ℂ→ ℝ × ℝ→ ℂ:=fun s p =>
  ((p.1:ℂ)^(2*s-3)*(2*(Real.log p.1:ℂ))*(p.2:ℂ)^(s-1) +
  (p.1:ℂ)^(2*s-3)*((p.2:ℂ)^(s-1)*(Real.log p.2:ℂ))) *
   (((1-p.2:ℝ):ℂ)^(s-1)*(H p.1 p.2:ℂ)-(H p.1 0:ℂ)) +
  (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1) *
   (((1-p.2:ℝ):ℂ)^(s-1)*(Real.log (1-p.2):ℂ)*(H p.1 p.2:ℂ))
 have ml:∀ s∈Metric.ball s₀ δ,‖s-1‖ ≤ B:=fun s hs=>by
  have h1 : ‖s-s₀‖ < δ:=Qw.mp hs
  calc
   ‖s-1‖=‖(s-s₀)+(s₀-1)‖:=by congr 1;ring
   _ ≤ ‖s-s₀‖+‖s₀-1‖:=Zp _ _
   _ ≤ B:=by dsimp [B];linarith
 have w9:∀ s∈Metric.ball s₀ δ,α ≤ s.re:=fun s hs=>by
  have h1 : |s.re-s₀.re| ≤ ‖s-s₀‖:=by simpa [sub_re] using Q7 (s-s₀)
  have h2 : ‖s-s₀‖ < δ:=Qw.mp hs
  rw [Zf] at h1;linarith
 have r4:∀ s∈Metric.ball s₀ δ,∀ v∈Ioc (0:ℝ) (1/2),
   ‖((1-v:ℝ):ℂ)^(s-1)‖ ≤ Real.exp B:=fun s hs v hv=>by
  have ei:=ml s hs
  have a6:0 < 1-v:=by linarith [hv.2]
  rw [d27 a6]
  have p5:Real.log (1-v) ≤ 0:=Zo a6.le (by linarith [hv.1])
  have cg : -1 ≤ Real.log (1-v):=by
   have h:=Q1 (Qx.mpr a6)
   rw [ZJ] at h
   have:(1-v)⁻¹ ≤ 2:=by rw [inv_le_comm₀ a6 (by norm_num:(0:ℝ) < 2)];linarith [hv.2]
   linarith
  have e4 : |(s-1).re| ≤ B:=le_trans (Q7 _) ei
  rw [X9 a6]
  apply ZT.mpr
  have qe : |Real.log (1-v)| ≤ 1:=by rw [Zf];constructor <;> linarith
  calc
   Real.log (1-v)*(s-1).re ≤ |Real.log (1-v)*(s-1).re|:=le_abs_self _
   _=|Real.log (1-v)| * |(s-1).re|:=abs_mul _ _
   _ ≤ 1*B:=by gcongr
   _=B:=one_mul _
 have k6:∀ s∈Metric.ball s₀ δ,∀ u∈S,∀ v∈Ioc (0:ℝ) (1/2),
   u^(2*s.re-3)*(1+|Real.log u|) *
    ‖((1-v:ℝ):ℂ)^(s-1)*(H u v:ℂ)-(H u 0:ℂ)‖ ≤
   (2*B*Real.exp B+1)*domU u*v:=by
  intro s hs u hu v hv
  have ct:s∈Metric.ball s₀ δ₁:=X1 me hs
  have ei:=ml s hs
  have w6:v∈Icc (0:ℝ) (1/2):=⟨hv.1.le,hv.2⟩
  have c6:((1-v:ℝ):ℂ)^(s-1)*(H u v:ℂ)-(H u 0:ℂ) =
    (((1-v:ℝ):ℂ)^(s-1)-1)*(H u v:ℂ)+((H u v-H u 0:ℝ):ℂ):=by
   push_cast;ring
  rw [c6]
  have h1:=d10 hv.1.le hv.2 ei
  have hM:=il s ct u hu v w6
  have hL:=uo s ct u hu v w6
  have y2:0 ≤ u^(2*s.re-3)*(1+|Real.log u|) :=
   Qk (Qg (f6 u hu).le _) (by positivity)
  have ca : ‖(((1-v:ℝ):ℂ)^(s-1)-1)*(H u v:ℂ)+((H u v-H u 0:ℝ):ℂ)‖ ≤
    (2*B*Real.exp B*v)*|H u v|+|H u v-H u 0|:=by
   calc
    _ ≤ ‖(((1-v:ℝ):ℂ)^(s-1)-1)*(H u v:ℂ)‖+‖((H u v-H u 0:ℝ):ℂ)‖ :=
      Zp _ _
    _=‖((1-v:ℝ):ℂ)^(s-1)-1‖*|H u v|+|H u v-H u 0|:=by rw [norm_mul,norm_real,norm_real,norm_eq_abs,norm_eq_abs]
    _ ≤ (2*B*Real.exp B*v)*|H u v|+|H u v-H u 0|:=by gcongr
  have a34:0 ≤ 2*B*Real.exp B*v:=by have:=hv.1.le;positivity
  calc
   u^(2*s.re-3)*(1+|Real.log u|) *
     ‖(((1-v:ℝ):ℂ)^(s-1)-1)*(H u v:ℂ)+((H u v-H u 0:ℝ):ℂ)‖
    ≤ u^(2*s.re-3)*(1+|Real.log u|)*((2*B*Real.exp B*v)*|H u v|+|H u v-H u 0|):=by
     gcongr
   _=(2*B*Real.exp B*v)*(u^(2*s.re-3)*(1+|Real.log u|)*|H u v|) +
     u^(2*s.re-3)*(1+|Real.log u|)*|H u v-H u 0|:=by ring
   _ ≤ (2*B*Real.exp B*v)*domU u+domU u*v:=by gcongr
   _=(2*B*Real.exp B+1)*domU u*v:=by ring
 have na:∀ s:ℂ,AEStronglyMeasurable (F s) ((volume.prod volume).restrict (S ×ˢ Ioc 0 (1/2))):=by
  intro s
  refine Measurable.aestronglyMeasurable ?_
  refine Measurable.mul (Measurable.mul ?_ ?_) (Measurable.sub (Measurable.mul ?_ ?_) ?_)
  · exact (measurable_ofReal.comp Qm).pow_const _
  · exact (measurable_ofReal.comp Qj).pow_const _
  · exact (measurable_ofReal.comp (Qc.sub Qj)).pow_const _
  · exact measurable_ofReal.comp j2
  · exact measurable_ofReal.comp (q1.comp Qm)
 have x5:HasDerivAt     (d47 S H)
   (∫ p in S ×ˢ Ioc (0:ℝ) (1/2),F' s₀ p) s₀:=by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
   (bound:=fun p:ℝ × ℝ=>K*(domU p.1*(p.2^α*(1+|Real.log p.2|))))
   (Zj s₀ hδ) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Zc na
  ·
   refine fk.mono' (na s₀) ?_
   filter_upwards [Qh (b9.prod measurableSet_Ioc)] with p hp
   have a0:=f6 p.1 hp.1
   have c2:0 < p.2:=hp.2.1
   have v7:p.2 ≤ 1:=by linarith [hp.2.2]
   have r6:s₀∈Metric.ball s₀ δ:=ZR hδ
   rw [norm_mul,norm_mul,d27 a0,d27 c2]
   have e4:(2*s₀-3).re=2*s₀.re-3:=by simp
   rw [e4]
   have w3:1 ≤ 1+|Real.log p.1|:=by linarith [Qn (Real.log p.1)]
   have h1v:1 ≤ 1+|Real.log p.2|:=by linarith [Qn (Real.log p.2)]
   have ie:=k6 s₀ r6 p.1 hp.1 p.2 hp.2
   have js:0 ≤ p.1^(2*s₀.re-3):=Qg a0.le _
   have dy:p.2^(s₀-1).re*p.2 ≤ p.2^α:=by
    have:p.2^(s₀-1).re*p.2=p.2^s₀.re:=by rw [sub_re,one_re,← Xp c2.ne'];ring_nf
    rw [this];exact Qr c2 v7 (w9 s₀ r6)
   have mj:p.1^(2*s₀.re-3)*‖((1-p.2:ℝ):ℂ)^(s₀-1)*(H p.1 p.2:ℂ)-(H p.1 0:ℂ)‖ ≤
     (2*B*Real.exp B+1)*domU p.1*p.2:=by
    have et:0 ≤ ‖((1-p.2:ℝ):ℂ)^(s₀-1)*(H p.1 p.2:ℂ)-(H p.1 0:ℂ)‖:=norm_nonneg _
    calc
     p.1^(2*s₀.re-3)*‖((1-p.2:ℝ):ℂ)^(s₀-1)*(H p.1 p.2:ℂ)-(H p.1 0:ℂ)‖
      = p.1^(2*s₀.re-3)*1*‖((1-p.2:ℝ):ℂ)^(s₀-1)*(H p.1 p.2:ℂ)-(H p.1 0:ℂ)‖:=by ring
     _ ≤ p.1^(2*s₀.re-3)*(1+|Real.log p.1|)*‖((1-p.2:ℝ):ℂ)^(s₀-1)*(H p.1 p.2:ℂ)-(H p.1 0:ℂ)‖:=by gcongr
     _ ≤ (2*B*Real.exp B+1)*domU p.1*p.2:=ie
   have e02:2*B*Real.exp B+1 ≤ K:=by
    dsimp [K];have:=(Qu B).le;nlinarith
   have fi:=fj p.1 hp.1
   have dx:0 ≤ p.2^α:=Qg c2.le _
   calc
    p.1^(2*s₀.re-3)*p.2^(s₀-1).re *
      ‖((1-p.2:ℝ):ℂ)^(s₀-1)*(H p.1 p.2:ℂ)-(H p.1 0:ℂ)‖
     = p.2^(s₀-1).re*(p.1^(2*s₀.re-3) *
      ‖((1-p.2:ℝ):ℂ)^(s₀-1)*(H p.1 p.2:ℂ)-(H p.1 0:ℂ)‖):=by ring
    _ ≤ p.2^(s₀-1).re*((2*B*Real.exp B+1)*domU p.1*p.2):=by gcongr
    _=(2*B*Real.exp B+1)*(domU p.1*(p.2^(s₀-1).re*p.2)):=by ring
    _ ≤ K*(domU p.1*(p.2^α*(1+|Real.log p.2|))):=by
      have xq:p.2^(s₀-1).re*p.2 ≤ p.2^α*(1+|Real.log p.2|):=by nlinarith
      have xp:domU p.1*(p.2^(s₀-1).re*p.2) ≤ domU p.1*(p.2^α*(1+|Real.log p.2|)):=by gcongr
      have e14:0 ≤ domU p.1*(p.2^α*(1+|Real.log p.2|)):=by positivity
      have e13:0 ≤ domU p.1*(p.2^(s₀-1).re*p.2):=by positivity
      nlinarith
  ·
   refine Measurable.aestronglyMeasurable ?_
   refine Measurable.add ?_ ?_
   ·
    refine Measurable.mul (Measurable.add ?_ ?_) (Measurable.sub (Measurable.mul ?_ ?_) ?_)
    ·
     exact (Measurable.mul ((measurable_ofReal.comp Qm).pow_const _)
      (Qc.mul (measurable_ofReal.comp (QV.comp Qm)))).mul
      ((measurable_ofReal.comp Qj).pow_const _)
    ·
     exact ((measurable_ofReal.comp Qm).pow_const _).mul
      (((measurable_ofReal.comp Qj).pow_const _).mul
       (measurable_ofReal.comp (QV.comp Qj)))
    · exact (measurable_ofReal.comp (Qc.sub Qj)).pow_const _
    · exact measurable_ofReal.comp j2
    · exact measurable_ofReal.comp (q1.comp Qm)
   ·
    exact (((measurable_ofReal.comp Qm).pow_const _).mul
     ((measurable_ofReal.comp Qj).pow_const _)).mul
     ((((measurable_ofReal.comp (Qc.sub Qj)).pow_const _).mul
      (measurable_ofReal.comp (QV.comp (Qc.sub Qj)))).mul
      (measurable_ofReal.comp j2))
  ·
   filter_upwards [Qh (b9.prod measurableSet_Ioc)] with p hp s hs
   have a0:=f6 p.1 hp.1
   have c2:0 < p.2:=hp.2.1
   have v7:p.2 ≤ 1:=by linarith [hp.2.2]
   have a6:0 < 1-p.2:=by linarith [hp.2.2]
   have e4:(2*s-3).re=2*s.re-3:=by simp
   have fi:=fj p.1 hp.1
   have dx:0 ≤ p.2^α:=Qg c2.le _
   have dy:p.2^(s-1).re*p.2 ≤ p.2^α:=by
    have:p.2^(s-1).re*p.2=p.2^s.re:=by rw [sub_re,one_re,← Xp c2.ne'];ring_nf
    rw [this];exact Qr c2 v7 (w9 s hs)
   have xo : |Real.log (1-p.2)| ≤ 2*p.2:=by
    have f7:Real.log (1-p.2) ≤ 0:=Zo a6.le (by linarith [hp.2.1])
    rw [Zv f7]
    have h:=Q1 (Qx.mpr a6)
    rw [ZJ] at h
    have f2:(1-p.2)⁻¹-1=p.2/(1-p.2):=by field_simp [a6.ne'];ring
    have i4:p.2/(1-p.2) ≤ 2*p.2:=by rw [div_le_iff₀ a6];nlinarith [hp.2.2]
    linarith
   have ie:=k6 s hs p.1 hp.1 p.2 hp.2
   set D:=((1-p.2:ℝ):ℂ)^(s-1)*(H p.1 p.2:ℂ)-(H p.1 0:ℂ)
   have ht1 : ‖(p.1:ℂ)^(2*s-3)*(2*(Real.log p.1:ℂ))*(p.2:ℂ)^(s-1)*D‖ ≤
     2*(2*B*Real.exp B+1)*domU p.1*p.2^α:=by
    rw [norm_mul,norm_mul,norm_mul,norm_mul,d27 a0,d27 c2,
      norm_real,norm_eq_abs,e4]
    have bv : ‖(2:ℂ)‖=2:=by norm_num
    rw [bv]
    have m4:p.1^(2*s.re-3)*|Real.log p.1| * ‖D‖ ≤
      (2*B*Real.exp B+1)*domU p.1*p.2:=by
     have r9:0 ≤ p.1^(2*s.re-3)*‖D‖:=Qk (Qg a0.le _) (norm_nonneg _)
     nlinarith [Qn (Real.log p.1)]
    calc
     p.1^(2*s.re-3)*(2*|Real.log p.1|)*p.2^(s-1).re*‖D‖
      = 2*p.2^(s-1).re*(p.1^(2*s.re-3)*|Real.log p.1| * ‖D‖):=by ring
     _ ≤ 2*p.2^(s-1).re*((2*B*Real.exp B+1)*domU p.1*p.2):=by gcongr
     _=2*(2*B*Real.exp B+1)*domU p.1*(p.2^(s-1).re*p.2):=by ring
     _ ≤ 2*(2*B*Real.exp B+1)*domU p.1*p.2^α:=by gcongr
   have i0 : ‖(p.1:ℂ)^(2*s-3)*((p.2:ℂ)^(s-1)*(Real.log p.2:ℂ))*D‖ ≤
     (2*B*Real.exp B+1)*domU p.1*(p.2^α*|Real.log p.2|):=by
    rw [norm_mul,norm_mul,norm_mul,d27 a0,d27 c2,
      norm_real,norm_eq_abs,e4]
    have m4:p.1^(2*s.re-3)*‖D‖ ≤ (2*B*Real.exp B+1)*domU p.1*p.2:=by
     have r9:0 ≤ p.1^(2*s.re-3)*‖D‖:=Qk (Qg a0.le _) (norm_nonneg _)
     nlinarith [Qn (Real.log p.1)]
    calc
     p.1^(2*s.re-3)*(p.2^(s-1).re*|Real.log p.2|)*‖D‖
      = p.2^(s-1).re*|Real.log p.2| * (p.1^(2*s.re-3)*‖D‖):=by ring
     _ ≤ p.2^(s-1).re*|Real.log p.2| * ((2*B*Real.exp B+1)*domU p.1*p.2):=by gcongr
     _=(2*B*Real.exp B+1)*domU p.1*((p.2^(s-1).re*p.2)*|Real.log p.2|):=by ring
     _ ≤ (2*B*Real.exp B+1)*domU p.1*(p.2^α*|Real.log p.2|):=by gcongr
   have ht3 : ‖(p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1) *
     (((1-p.2:ℝ):ℂ)^(s-1)*(Real.log (1-p.2):ℂ)*(H p.1 p.2:ℂ))‖ ≤
     2*Real.exp B*domU p.1*p.2^α:=by
    rw [norm_mul,norm_mul,norm_mul,norm_mul,d27 a0,d27 c2,
      norm_real,norm_real,norm_eq_abs,norm_eq_abs,e4]
    have b85:=r4 s hs p.2 hp.2
    have hM:=il s (X1 me hs) p.1 hp.1 p.2 ⟨hp.2.1.le,hp.2.2⟩
    have m4:p.1^(2*s.re-3)*|H p.1 p.2| ≤ domU p.1:=by
     have r9:0 ≤ p.1^(2*s.re-3)*|H p.1 p.2|:=Qk (Qg a0.le _) (Qn _)
     nlinarith [Qn (Real.log p.1)]
    calc
     p.1^(2*s.re-3)*p.2^(s-1).re *
       (‖((1-p.2:ℝ):ℂ)^(s-1)‖*|Real.log (1-p.2)| * |H p.1 p.2|)
      = ‖((1-p.2:ℝ):ℂ)^(s-1)‖*|Real.log (1-p.2)| * p.2^(s-1).re *
       (p.1^(2*s.re-3)*|H p.1 p.2|):=by ring
     _ ≤ Real.exp B*(2*p.2)*p.2^(s-1).re*domU p.1:=by gcongr
     _=2*Real.exp B*domU p.1*(p.2^(s-1).re*p.2):=by ring
     _ ≤ 2*Real.exp B*domU p.1*p.2^α:=by gcongr
   have ow:F' s p =
     ((p.1:ℂ)^(2*s-3)*(2*(Real.log p.1:ℂ))*(p.2:ℂ)^(s-1)*D +
     (p.1:ℂ)^(2*s-3)*((p.2:ℂ)^(s-1)*(Real.log p.2:ℂ))*D) +
     (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1) *
      (((1-p.2:ℝ):ℂ)^(s-1)*(Real.log (1-p.2):ℂ)*(H p.1 p.2:ℂ)):=by
    dsimp [F',D];ring
   rw [ow]
   have ca : ‖((p.1:ℂ)^(2*s-3)*(2*(Real.log p.1:ℂ))*(p.2:ℂ)^(s-1)*D +
     (p.1:ℂ)^(2*s-3)*((p.2:ℂ)^(s-1)*(Real.log p.2:ℂ))*D) +
     (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1) *
      (((1-p.2:ℝ):ℂ)^(s-1)*(Real.log (1-p.2):ℂ)*(H p.1 p.2:ℂ))‖ ≤
     2*(2*B*Real.exp B+1)*domU p.1*p.2^α +
     (2*B*Real.exp B+1)*domU p.1*(p.2^α*|Real.log p.2|) +
     2*Real.exp B*domU p.1*p.2^α:=by
    have h1:=Zp
     ((p.1:ℂ)^(2*s-3)*(2*(Real.log p.1:ℂ))*(p.2:ℂ)^(s-1)*D +
     (p.1:ℂ)^(2*s-3)*((p.2:ℂ)^(s-1)*(Real.log p.2:ℂ))*D)
     ((p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1) *
      (((1-p.2:ℝ):ℂ)^(s-1)*(Real.log (1-p.2):ℂ)*(H p.1 p.2:ℂ)))
    have h2:=Zp
     ((p.1:ℂ)^(2*s-3)*(2*(Real.log p.1:ℂ))*(p.2:ℂ)^(s-1)*D)
     ((p.1:ℂ)^(2*s-3)*((p.2:ℂ)^(s-1)*(Real.log p.2:ℂ))*D)
    linarith
   have e12:0 ≤ domU p.1*p.2^α:=Qk fi dx
   have e11:0 ≤ domU p.1*(p.2^α*|Real.log p.2|):=Qk fi (Qk dx (Qn _))
   have e09:0 ≤ Real.exp B:=(Qu B).le
   have e10:0 ≤ 2*B*Real.exp B+1:=by positivity
   calc
    _ ≤ 2*(2*B*Real.exp B+1)*domU p.1*p.2^α +
       (2*B*Real.exp B+1)*domU p.1*(p.2^α*|Real.log p.2|) +
       2*Real.exp B*domU p.1*p.2^α:=ca
    _ ≤ K*(domU p.1*(p.2^α*(1+|Real.log p.2|))):=by
      dsimp [K]
      nlinarith
  · exact fk
  ·
   filter_upwards [Qh (b9.prod measurableSet_Ioc)] with p hp s _
   have a0:=f6 p.1 hp.1
   have c2:0 < p.2:=hp.2.1
   have a6:0 < 1-p.2:=by linarith [hp.2.2]
   have p9:=d8 a0 s
   have p8:=d13 c2 s
   have hd3:=((d13 a6 s).mul_const (H p.1 p.2:ℂ)).sub_const (H p.1 0:ℂ)
   exact (p9.fun_mul p8).fun_mul hd3
 exact x5.differentiableAt.differentiableWithinAt
lemma d15 {S:Set ℝ} {H:ℝ→ ℝ→ ℝ}
  (b9:MeasurableSet S) (f6:∀ u∈S,0 < u)
  (j2:Measurable (Function.uncurry H))
  (q1:Measurable (λ u↦ H u 0))
  (gf:Measurable (λ u↦ H u 1))
  (m3:∀      s₀:ℂ,-1/4 < s₀.re→ ∃ δ > 0,∃ domU:ℝ→ ℝ,
   IntegrableOn domU S volume ∧
   (∀ u∈S,0 ≤ domU u) ∧
   (∀ s∈Metric.ball s₀ δ,∀ u∈S,∀ v∈Icc (0:ℝ) 1,
    u^(2*s.re-3)*(1+|Real.log u|)*|H u v| ≤ domU u) ∧
   (∀ s∈Metric.ball s₀ δ,∀ u∈S,∀ v∈Icc (0:ℝ) (1/2),
    u^(2*s.re-3)*(1+|Real.log u|)*|H u v-H u 0| ≤ domU u*v) ∧
   (∀ s∈Metric.ball s₀ δ,∀ u∈S,∀ v∈Icc (0:ℝ) (1/2),
    u^(2*s.re-3)*(1+|Real.log u|)*|H u (1-v)-H u 1| ≤ domU u*v)) :
  DifferentiableOn ℂ (d61 S H) {s:ℂ | -1/4 < s.re}:=by
 have he0:DifferentiableOn ℂ (d60 S (λ u↦ H u 0)) {s:ℂ | -1/4 < s.re} :=
  d14 b9 f6 q1 λ s₀ k4↦ by
   obtain ⟨δ,hδ,domU,i9,_,hM,_,_⟩:=m3 s₀ k4
   exact ⟨δ,hδ,domU,i9,λ s hs u hu↦ hM s hs u hu 0 ⟨le_rfl,zero_le_one⟩⟩
 have sg:DifferentiableOn ℂ (d60 S (λ u↦ H u 1)) {s:ℂ | -1/4 < s.re} :=
  d14 b9 f6 gf λ s₀ k4↦ by
   obtain ⟨δ,hδ,domU,i9,_,hM,_,_⟩:=m3 s₀ k4
   exact ⟨δ,hδ,domU,i9,λ s hs u hu↦ hM s hs u hu 1 ⟨zero_le_one,le_rfl⟩⟩
 have hh0:DifferentiableOn ℂ (d47 S H) {s:ℂ | -1/4 < s.re} :=
  d5 b9 f6 j2 q1 λ s₀ k4↦ by
   obtain ⟨δ,hδ,domU,i9,r9,hM,hL0,_⟩:=m3 s₀ k4
   exact ⟨δ,hδ,domU,i9,r9,
    λ s hs u hu v hv↦ hM s hs u hu v ⟨hv.1,by linarith [hv.2]⟩,hL0⟩
 have hh1:DifferentiableOn ℂ (d47 S (λ u v↦ H u (1-v))) {s:ℂ | -1/4 < s.re} :=
  d5 b9 f6
   (j2.comp (Qm.prodMk (Qc.sub Qj)))
   (by simpa using gf) λ s₀ k4↦ by
   obtain ⟨δ,hδ,domU,i9,r9,hM,_,hL1⟩:=m3 s₀ k4
   exact ⟨δ,hδ,domU,i9,r9,
    λ s hs u hu v hv↦ hM s hs u hu (1-v) ⟨by linarith [hv.2],by linarith [hv.1]⟩,
    λ s hs u hu v hv↦ by simpa using hL1 s hs u hu v hv⟩
 have b4:DifferentiableOn ℂ (λ s:ℂ↦ ((1/2:ℝ):ℂ)^s) {s:ℂ | -1/4 < s.re} :=
  λ s _↦ ((hasDerivAt_id s).const_cpow (Or.inl (by norm_num))).differentiableAt.differentiableWithinAt
 exact ((b4.mul (he0.add sg)).add (differentiableOn_id.mul hh0)).add (differentiableOn_id.mul hh1)
end ShintaniCone
namespace ShintaniCone
lemma d24 {S:Set ℝ} {H:ℝ→ ℝ→ ℝ} {domU:ℝ→ ℝ} {s:ℂ}
  (b9:MeasurableSet S) (f6:∀ u∈S,0 < u)
  (j2:Measurable (Function.uncurry H))
  (i9:IntegrableOn domU S volume)
  (hs:0 < s.re)
  (e7:∀ u∈S,∀ v∈Icc (0:ℝ) 1,u^(2*s.re-3)*|H u v| ≤ domU u) :
  d61 S H s =
   s*∫ p in S ×ˢ Ioc (0:ℝ) 1,
    (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1)*(H p.1 p.2:ℂ):=by
 have n7:s≠0:=fun h=>by rw [h,zero_re] at hs;exact lt_irrefl _ hs
 have j4:∀        (F:ℝ→ ℝ→ ℝ),Measurable (Function.uncurry F) →
   (∀ u∈S,∀ v∈Icc (0:ℝ) (1/2),u^(2*s.re-3)*|F u v| ≤ domU u) →
   IntegrableOn (λ p:ℝ × ℝ ↦
    (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1)*(F p.1 p.2:ℂ))
    (S ×ˢ Ioc 0 (1/2)) (volume.prod volume):=by
  intro F su sv
  have jp:IntegrableOn (λ v:ℝ↦ (2:ℝ)^|s.re-1| * v^(s.re-1))
    (Ioc 0 (1/2)) volume :=
   ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re-1))).const_mul _
  have b0:IntegrableOn (λ p:ℝ × ℝ↦ domU p.1*((2:ℝ)^|s.re-1| * p.2^(s.re-1)))
    (S ×ˢ Ioc 0 (1/2)) (volume.prod volume):=by
   rw [IntegrableOn,← Qi]
   exact i9.mul_prod jp
  refine b0.mono' ?_ ?_
  ·
   refine Measurable.aestronglyMeasurable ?_
   exact ((((measurable_ofReal.comp Qm).pow_const _).mul
    ((measurable_ofReal.comp Qj).pow_const _)).mul
    ((measurable_ofReal.comp (Qc.sub Qj)).pow_const _)).mul
    (measurable_ofReal.comp su)
  ·
   filter_upwards [Qh (b9.prod measurableSet_Ioc)] with p hp
   have a0:=f6 p.1 hp.1
   have c2:0 < p.2:=hp.2.1
   have f3:0 < 1-p.2:=by linarith [hp.2.2]
   have k8:(2*s-3).re=2*s.re-3:=by simp
   have h7:(s-1).re=s.re-1:=by simp
   rw [norm_mul,norm_mul,norm_mul,d27 a0,d27 c2,
     d27 f3,norm_real,norm_eq_abs,k8,h7]
   have oh:(1-p.2)^(s.re-1) ≤ (2:ℝ)^|s.re-1|:=by
    by_cases g8:0 ≤ s.re-1
    ·
     rw [Qf g8]
     calc
      (1-p.2)^(s.re-1) ≤ 1^(s.re-1) :=
        Zh f3.le (by linarith [hp.2.1]) g8
      _=1:=Xw _
      _ ≤ 2^(s.re-1):=Xl (by norm_num) g8
    ·
     push Not at g8
     rw [Xa g8]
     have h1:(1-p.2)^(s.re-1)=((1-p.2)⁻¹)^(-(s.re-1)):=by rw [Xx f3.le,← QL f3.le,neg_neg]
     rw [h1]
     have f2:(1-p.2)⁻¹ ≤ 2:=by rw [inv_le_comm₀ f3 (by norm_num:(0:ℝ) < 2)];linarith [hp.2.2]
     exact Zh (Za.mpr f3.le) f2 (by linarith)
   have hFu:=sv p.1 hp.1 p.2 ⟨hp.2.1.le,hp.2.2⟩
   calc
    p.1^(2*s.re-3)*p.2^(s.re-1)*(1-p.2)^(s.re-1)*|F p.1 p.2|
     = (p.1^(2*s.re-3)*|F p.1 p.2|)*((1-p.2)^(s.re-1)*p.2^(s.re-1)):=by ring
    _ ≤ domU p.1*((2:ℝ)^|s.re-1| * p.2^(s.re-1)):=by
      have r9:0 ≤ p.1^(2*s.re-3)*|F p.1 p.2| :=
       Qk (Qg a0.le _) (Qn _)
      have hdu:0 ≤ domU p.1:=le_trans r9 hFu
      have et:0 ≤ (1-p.2)^(s.re-1)*p.2^(s.re-1) :=
       Qk (Qg f3.le _) (Qg c2.le _)
      gcongr
 have ng:∀ (h:ℝ→ ℝ),Measurable h→ (∀ u∈S,u^(2*s.re-3)*|h u| ≤ domU u) →
   IntegrableOn (λ p:ℝ × ℝ↦ (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*(h p.1:ℂ))
    (S ×ˢ Ioc 0 (1/2)) (volume.prod volume):=by
  intro h hm hb
  have jp:IntegrableOn (λ v:ℝ↦ v^(s.re-1)) (Ioc 0 (1/2)) volume :=
   (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re-1))
  have b0:IntegrableOn (λ p:ℝ × ℝ↦ domU p.1*p.2^(s.re-1))
    (S ×ˢ Ioc 0 (1/2)) (volume.prod volume):=by
   rw [IntegrableOn,← Qi]
   exact i9.mul_prod jp
  refine b0.mono' ?_ ?_
  ·
   exact Measurable.aestronglyMeasurable
    ((((measurable_ofReal.comp Qm).pow_const _).mul
     ((measurable_ofReal.comp Qj).pow_const _)).mul
     (measurable_ofReal.comp (hm.comp Qm)))
  ·
   filter_upwards [Qh (b9.prod measurableSet_Ioc)] with p hp
   have a0:=f6 p.1 hp.1
   have c2:0 < p.2:=hp.2.1
   have k8:(2*s-3).re=2*s.re-3:=by simp
   have h7:(s-1).re=s.re-1:=by simp
   rw [norm_mul,norm_mul,d27 a0,d27 c2,
     norm_real,norm_eq_abs,k8,h7]
   calc
    p.1^(2*s.re-3)*p.2^(s.re-1)*|h p.1|
     = (p.1^(2*s.re-3)*|h p.1|)*p.2^(s.re-1):=by ring
    _ ≤ domU p.1*p.2^(s.re-1):=by gcongr;exact hb p.1 hp.1
 have p7:∀ (F:ℝ→ ℝ→ ℝ),Measurable (Function.uncurry F) →
   (∀ u∈S,∀ v∈Icc (0:ℝ) (1/2),u^(2*s.re-3)*|F u v| ≤ domU u) →
   ((1/2:ℝ):ℂ)^s*d60 S (λ u↦ F u 0) s+s*d47 S F s =
   s*∫ p in S ×ˢ Ioc (0:ℝ) (1/2),
    (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1)*(F p.1 p.2:ℂ):=by
  intro F su sv
  have b78:Measurable (λ u↦ F u 0):=su.comp (Qp.prodMk Qc)
  have h1:=j4 F su sv
  have h2:=ng (λ u↦ F u 0) b78 (λ u hu↦ sv u hu 0 ⟨le_rfl,by norm_num⟩)
  have c6:d47 S F s =
    (∫ p in S ×ˢ Ioc (0:ℝ) (1/2),
     (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1)*(F p.1 p.2:ℂ)) -
    (∫ p in S ×ˢ Ioc (0:ℝ) (1/2),
     (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*(F p.1 0:ℂ)):=by
   unfold d47
   rw [Qs] at *
   rw [← integral_sub h1 h2]
   refine setIntegral_congr_fun (b9.prod measurableSet_Ioc) λ p _↦ by ring
  have jo:(∫ p in S ×ˢ Ioc (0:ℝ) (1/2),
     (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*(F p.1 0:ℂ)) =
    d60 S (λ u↦ F u 0) s*(((1/2:ℝ):ℂ)^s/s):=by
   rw [Qs,← Qi]
   have i7:(λ p:ℝ × ℝ↦ (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*(F p.1 0:ℂ)) =
     λ p:ℝ × ℝ↦ ((p.1:ℂ)^(2*s-3)*(F p.1 0:ℂ))*(p.2:ℂ)^(s-1):=by
    funext p;ring
   rw [i7,integral_prod_mul (f:=fun u:ℝ=>(u:ℂ)^(2*s-3)*(F u 0:ℂ))
     (g:=fun v:ℝ=>(v:ℂ)^(s-1)),d18 (by norm_num) hs]
   rfl
  rw [c6,jo]
  field_simp [n7]
  ring
 have b58:=p7 H j2 (λ u hu v hv↦ e7 u hu v ⟨hv.1,by linarith [hv.2]⟩)
 have x7:Measurable (Function.uncurry λ u v↦ H u (1-v)) :=
  j2.comp (Qm.prodMk (Qc.sub Qj))
 have ys:=p7 (λ u v↦ H u (1-v)) x7
  (λ u hu v hv↦ e7 u hu (1-v) ⟨by linarith [hv.2],by linarith [hv.1]⟩)
 simp only [sub_zero] at ys
 let gInt:ℝ × ℝ→ ℂ:=fun p =>
  (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1)*(H p.1 p.2:ℂ)
 have ew:MeasurePreserving (λ p:ℝ × ℝ↦ (p.1,1-p.2))
   (volume.prod volume) (volume.prod volume) :=
  (MeasurePreserving.id volume).prod (Measure.measurePreserving_sub_left volume (1:ℝ))
 have cy:MeasurableEmbedding (λ p:ℝ × ℝ↦ (p.1,1-p.2)) :=
  (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.subLeft (1:ℝ)) |>.measurableEmbedding
 have cv:(λ p:ℝ × ℝ↦ (p.1,1-p.2)) ⁻¹' (S ×ˢ Ioc (1/2:ℝ) 1)=S ×ˢ Ico (0:ℝ) (1/2):=by
  ext ⟨u,v⟩;simp only [mem_preimage,mem_prod,mem_Ioc,mem_Ico]
  constructor <;> rintro ⟨hu,v7,hv2⟩ <;> exact ⟨hu,by linarith,by linarith⟩
 have gr:(volume.prod volume).restrict (S ×ˢ Ico (0:ℝ) (1/2)) =
   (volume.prod volume).restrict (S ×ˢ Ioc (0:ℝ) (1/2)):=by
  rw [← Qi,← Qi,QH Ico_ae_eq_Ioc]
 have tg:(∫ p in S ×ˢ Ioc (0:ℝ) (1/2),
    (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1)*(H p.1 (1-p.2):ℂ)) =
   ∫ p in S ×ˢ Ioc (1/2:ℝ) 1,gInt p:=by
  have dl:=ew.setIntegral_preimage_emb cy gInt (S ×ˢ Ioc (1/2:ℝ) 1)
  rw [cv,gr] at dl
  rw [Qs,← dl]
  refine setIntegral_congr_fun (b9.prod measurableSet_Ioc) λ ⟨u,v⟩ _↦ ?_
  simp only [Z1,gInt]
  have:(1-(1-v):ℝ)=v:=by ring
  rw [this];ring
 have kb:IntegrableOn gInt (S ×ˢ Ioc (1/2:ℝ) 1) (volume.prod volume):=by
  have cz:=(ew.integrableOn_comp_preimage cy (f:=gInt)
   (s:=S ×ˢ Ioc (1/2:ℝ) 1))
  rw [cv,IntegrableOn,gr] at cz
  refine cz.mp ?_
  have mc:=j4 (λ u v↦ H u (1-v)) x7
   (λ u hu v hv↦ e7 u hu (1-v) ⟨by linarith [hv.2],by linarith [hv.1]⟩)
  refine mc.congr_fun (λ ⟨u,v⟩ _↦ ?_) (b9.prod measurableSet_Ioc)
  simp only [Z1,gInt]
  have:(1-(1-v):ℝ)=v:=by ring
  rw [this];ring
 have nf:IntegrableOn gInt (S ×ˢ Ioc (0:ℝ) (1/2)) (volume.prod volume) :=
  j4 H j2 (λ u hu v hv↦ e7 u hu v ⟨hv.1,by linarith [hv.2]⟩)
 have ol:(∫ p in S ×ˢ Ioc (0:ℝ) (1/2),gInt p)+(∫ p in S ×ˢ Ioc (1/2:ℝ) 1,gInt p) =
   ∫ p in S ×ˢ Ioc (0:ℝ) 1,gInt p:=by
  have bk:Disjoint (S ×ˢ Ioc (0:ℝ) (1/2)) (S ×ˢ Ioc (1/2:ℝ) 1):=by
   rw [Xj]
   rintro ⟨u,v⟩ ⟨⟨_,_,h1⟩,⟨_,h2,_⟩⟩;linarith
  have ea:(S ×ˢ Ioc (0:ℝ) (1/2)) ∪ (S ×ˢ Ioc (1/2:ℝ) 1)=S ×ˢ Ioc (0:ℝ) 1:=by rw [← Set.prod_union,Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)]
  rw [Qs,← setIntegral_union bk (b9.prod measurableSet_Ioc) nf kb,ea]
 simp only [d61]
 calc
  ((1/2:ℝ):ℂ)^s*(d60 S (λ u↦ H u 0) s+d60 S (λ u↦ H u 1) s) +
    s*d47 S H s+s*d47 S (λ u v↦ H u (1-v)) s
   = (((1/2:ℝ):ℂ)^s*d60 S (λ u↦ H u 0) s+s*d47 S H s) +
    (((1/2:ℝ):ℂ)^s*d60 S (λ u↦ H u 1) s +
     s*d47 S (λ u v↦ H u (1-v)) s):=by ring
  _=s*(∫ p in S ×ˢ Ioc (0:ℝ) (1/2),gInt p) +
    s*(∫ p in S ×ˢ Ioc (0:ℝ) (1/2),
     (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1)*(H p.1 (1-p.2):ℂ)):=by
    rw [b58,ys]
  _=s*((∫ p in S ×ˢ Ioc (0:ℝ) (1/2),gInt p)+(∫ p in S ×ˢ Ioc (1/2:ℝ) 1,gInt p)):=by rw [tg,← mul_add]
  _=s*∫ p in S ×ˢ Ioc (0:ℝ) 1,gInt p:=by rw [ol]
end ShintaniCone
namespace ShintaniCone
def lam (η v:ℝ):ℝ:=η*v+η⁻¹*(1-v)
def d67 (η v:ℝ):ℝ:=(lam η v)⁻¹
def d68 (η x₁ x₂ v:ℝ):ℝ:=-B1 x₁*(lam η v)⁻¹-B1 x₂
def d69 (η x₁ x₂ v:ℝ):ℝ:=B2 x₁/2*(lam η v)⁻¹+B1 x₁*B1 x₂+B2 x₂/2*lam η v
def d70 (η x₁ x₂ u v:ℝ):ℝ :=
 (lam η v)⁻¹*phi x₁ u*phi x₂ (lam η v*u)
def d71 (η x₁ x₂ u v:ℝ):ℝ :=
 d67 η v+d68 η x₁ x₂ v*u+d69 η x₁ x₂ v*u^2
def d72 (η x₁ x₂ u v:ℝ):ℝ :=
 d70 η x₁ x₂ u v-d71 η x₁ x₂ u v
private lemma d57 {η v:ℝ} (hη:1 < η) (hv:v∈Icc (0:ℝ) 1) :
  η⁻¹ ≤ lam η v ∧ lam η v ≤ η:=by
 have f9:0 < η:=by linarith
 have y3:η⁻¹ ≤ η:=by
  have:η⁻¹ ≤ 1:=inv_le_one_of_one_le₀ hη.le
  linarith
 have c2:=hv.1;have v7:=hv.2
 simp only [lam]
 constructor <;> nlinarith
private lemma d64 {η v:ℝ} (hη:1 < η) (hv:v∈Icc (0:ℝ) 1):0 < lam η v :=
 lt_of_lt_of_le (Qx.mpr (by linarith)) (d57 hη hv).1
private lemma d32 {a b c:ℝ} (hc:0 < c) (ha:c ≤ a) (hb:c ≤ b) :
  |a⁻¹-b⁻¹| ≤ |a-b|/c^2:=by
 have ns:0 < a:=lt_of_lt_of_le hc ha
 have y9:0 < b:=lt_of_lt_of_le hc hb
 have a9:a⁻¹-b⁻¹=(b-a)/(a*b):=by field_simp [ns.ne',y9.ne']
 rw [a9,abs_div,abs_sub_comm,Qe (mul_pos ns y9)]
 have b0:c^2 ≤ a*b:=by rw [sq];exact mul_le_mul ha hb hc.le ns.le
 exact div_le_div_of_nonneg_left (Qn _) (Zu hc) b0
private lemma d43 {x w M:ℝ} (g7:0 ≤ x) (k3:x ≤ 1)
  (c8:0 < w) (w5:w ≤ M) :
  |phi x w| ≤ 1+M:=by
 have h1:=d28 c8
 have af:=d30 c8.le
 have fg:Real.exp (-x*w) ≤ 1:=QX.mpr (by nlinarith)
 simp only [phi,c8.ne',↓reduceIte]
 rw [Qf (Z5 (Qk c8.le (Qu _).le) h1.le)]
 have ce:w*Real.exp (-x*w) ≤ w:=by nlinarith
 calc
  w*Real.exp (-x*w)/(1-Real.exp (-w))
   ≤ w/(w/(1+w)):=div_le_div₀ c8.le ce (div_pos c8 (by linarith)) af
  _=1+w:=by field_simp [c8.ne']
  _ ≤ 1+M:=by linarith
set_option maxHeartbeats 600000 in
private lemma d48 {η x₁ x₂:ℝ} (hη:1 < η)
  (g4:0 < x₁) (i5:x₁ ≤ 1) (f4:0 < x₂) (g3:x₂ ≤ 1) :
  ∃ C:ℝ,0 ≤ C ∧
   (∀ u∈Ioc (0:ℝ) 1,∀ v∈Icc (0:ℝ) 1,|d72 η x₁ x₂ u v| ≤ C*u^3) ∧
   (∀ u∈Ioc (0:ℝ) 1,∀ v₁∈Icc (0:ℝ) 1,∀ v₂∈Icc (0:ℝ) 1,
    |d72 η x₁ x₂ u v₁-d72 η x₁ x₂ u v₂| ≤ C*u^3*|v₁-v₂|):=by
 have f9:0 < η:=by linarith
 let Q:ℝ→ ℝ→ ℝ:=fun x w=>1-B1 x*w+B2 x/2*w^2
 let g:ℝ→ ℝ→ ℝ:=fun u l =>
  d65 x₁ u*(l⁻¹-B1 x₂*u+B2 x₂/2*l*u^2+d65 x₂ (l*u)/l) +
  Q x₁ u*(d65 x₂ (l*u)/l) -
  (B1 x₁*B2 x₂/2*l+B2 x₁*B1 x₂/2)*u^3 +
  B2 x₁*B2 x₂/4*l*u^4
 have bs:∀ u v,lam η v≠0→ d72 η x₁ x₂ u v=g u (lam η v):=by
  intro u v hl
  have a31:phi x₁ u=Q x₁ u+d65 x₁ u:=by simp [Q,d65]
  have a30:phi x₂ (lam η v*u)=Q x₂ (lam η v*u)+d65 x₂ (lam η v*u):=by simp [Q,d65]
  simp only [d72,d70,d71,d67,d68,d69,g]
  rw [a31,a30];dsimp [Q];field_simp [hl];ring
 have v5:=d58 g4.le i5
 have mb:=d59 g4.le i5
 have y4:=d58 f4.le g3
 have ma:=d59 f4.le g3
 set M_R:ℝ:=η*(1+η)*(1+η+η^2)*η^3
 set M_dR:ℝ:=5*(1+η)^5*η^5+(1+η)*(1+η+η^2)*η^5
 have c74:0 ≤ M_R:=by positivity
 have ux:0 ≤ M_dR:=by positivity
 have ir:∀ u∈Ioc (0:ℝ) 1,∀ l∈Icc η⁻¹ η,|d65 x₂ (l*u)/l| ≤ M_R*u^3:=by
  intro u hu l hl
  have a0:0 < u:=hu.1
  have b8:0 < l:=lt_of_lt_of_le (Qx.mpr f9) hl.1
  have i3:0 < l*u:=mul_pos b8 a0
  have ka:l*u ≤ η:=by nlinarith [hl.2,hu.2]
  have hrb:=d55 f4.le g3 i3 ka
  rw [abs_div,Qe b8]
  have f2:l⁻¹ ≤ η:=by rw [inv_le_comm₀ b8 f9];exact hl.1
  have hl3:l^3 ≤ η^3:=pow_le_pow_left₀ b8.le hl.2 3
  have aq:0 ≤ u^3:=by positivity
  calc
   |d65 x₂ (l*u)|/l
    ≤ ((1+η)*(1+η+η^2)*(l*u)^3)*l⁻¹:=by rw [QM];gcongr
   _=((1+η)*(1+η+η^2)*(l^3*u^3))*l⁻¹:=by rw [mul_pow]
   _ ≤ ((1+η)*(1+η+η^2)*(η^3*u^3))*η:=by
     have:0 ≤ (1+η)*(1+η+η^2)*(η^3*u^3):=by positivity
     gcongr
   _=M_R*u^3:=by dsimp [M_R];ring
 have nv:∀ u∈Ioc (0:ℝ) 1,∀ l∈Icc η⁻¹ η,
   ∃ d:ℝ,HasDerivAt (λ t↦ d65 x₂ (t*u)/t) d l ∧ |d| ≤ M_dR*u^3:=by
  intro u hu l hl
  have a0:0 < u:=hu.1
  have aq:0 ≤ u^3:=by positivity
  have b8:0 < l:=lt_of_lt_of_le (Qx.mpr f9) hl.1
  have i3:0 < l*u:=mul_pos b8 a0
  have ka:l*u ≤ η:=by nlinarith [hl.2,hu.2]
  obtain ⟨dr,sh,nl⟩:=d12 f4.le g3 i3 ka
  have ch:HasDerivAt (λ t:ℝ↦ t*u) u l:=by simpa using (hasDerivAt_id l).mul_const u
  have dl:HasDerivAt (λ t:ℝ↦ d65 x₂ (t*u)) (dr*u) l:=by simpa [Zq] using HasDerivAt.comp l sh ch
  have i4:HasDerivAt (λ t:ℝ↦ d65 x₂ (t*u)/t)
    ((dr*u*l-d65 x₂ (l*u)*1)/l^2) l:=by
   simpa using dl.fun_div (hasDerivAt_id l) b8.ne'
  refine ⟨_,i4,?_⟩
  have hrb:=d55 f4.le g3 i3 ka
  have f2:l⁻¹ ≤ η:=by rw [inv_le_comm₀ b8 f9];exact hl.1
  have ry:(l^2)⁻¹ ≤ η^2:=by rw [← inv_pow];exact pow_le_pow_left₀ (Za.mpr b8.le) f2 2
  have hl3:l^3 ≤ η^3:=pow_le_pow_left₀ b8.le hl.2 3
  have z2 : |dr*u*l-d65 x₂ (l*u)*1| ≤
    (5*(1+η)^5*η^3+(1+η)*(1+η+η^2)*η^3)*u^3:=by
   have ht:=Zn (dr*u*l) (d65 x₂ (l*u)*1)
   have ha : |dr*u*l| ≤ 5*(1+η)^5*η^3*u^3:=by
    rw [abs_mul,abs_mul,Qe a0,Qe b8]
    calc
     |dr| * u*l ≤ (5*(1+η)^5*(l*u)^2)*u*l:=by gcongr
     _=5*(1+η)^5*l^3*u^3:=by ring
     _ ≤ 5*(1+η)^5*η^3*u^3:=by gcongr
   have hb : |d65 x₂ (l*u)*1| ≤ (1+η)*(1+η+η^2)*η^3*u^3:=by
    rw [mul_one]
    calc
     |d65 x₂ (l*u)| ≤ (1+η)*(1+η+η^2)*(l*u)^3:=hrb
     _=(1+η)*(1+η+η^2)*l^3*u^3:=by ring
     _ ≤ (1+η)*(1+η+η^2)*η^3*u^3:=by gcongr
   linarith
  rw [abs_div,Qe (Zu b8),QM]
  have b90:0 ≤ (5*(1+η)^5*η^3+(1+η)*(1+η+η^2)*η^3)*u^3:=by positivity
  calc
   |dr*u*l-d65 x₂ (l*u)*1| * (l^2)⁻¹
    ≤ ((5*(1+η)^5*η^3+(1+η)*(1+η+η^2)*η^3)*u^3)*η^2:=by
     gcongr
   _=M_dR*u^3:=by dsimp [M_dR];ring
 have ny:∀ u∈Ioc (0:ℝ) 1,|Q x₁ u| ≤ 2:=by
  intro u hu
  dsimp [Q]
  have h1:=Qq (1-B1 x₁*u) (B2 x₁/2*u^2)
  have h2:=Zn (1:ℝ) (B1 x₁*u)
  rw [abs_one,abs_mul,Qe hu.1] at h2
  have h3 : |B2 x₁/2*u^2| ≤ 1/12:=by
   rw [abs_mul,abs_div,Qe (by norm_num:(0:ℝ) < 2),Qf (QY u)]
   have hu2:u^2 ≤ 1:=by nlinarith [hu.1,hu.2]
   calc
    |B2 x₁|/2*u^2 ≤ (1/6)/2*1:=by gcongr
    _=1/12:=by norm_num
  have ix : |B1 x₁| * u ≤ 1/2:=by
   calc
    |B1 x₁| * u ≤ (1/2)*1:=mul_le_mul v5 hu.2 hu.1.le (by norm_num)
    _=1/2:=by norm_num
  linarith
 have nw:∀ u∈Ioc (0:ℝ) 1,|d65 x₁ u| ≤ 6*u^3:=by
  intro u hu
  have h:=d55 g4.le i5 hu.1 hu.2
  have aq:0 ≤ u^3:=Xt hu.1.le 3
  linarith
 set C_val:ℝ:=6*(η+1+η+M_R)+2*M_R+(η+1)+η
 set C_der:ℝ:=6*(η^2+1+M_dR)+2*M_dR+2
 set C:ℝ:=max C_val (C_der*η)
 have q7:0 ≤ C:=le_trans (by positivity:0 ≤ C_val) (le_max_left _ _)
 refine ⟨C,q7,?_,?_⟩
 ·
  intro u hu v hv
  have hl:=d57 hη hv
  have b8:=d64 hη hv
  rw [bs u v b8.ne']
  have a0:=hu.1;have y6:=hu.2
  have aq:0 ≤ u^3:=by positivity
  have f2:(lam η v)⁻¹ ≤ η:=by rw [inv_le_comm₀ b8 f9];exact hl.1
  have x4 : |(lam η v)⁻¹-B1 x₂*u+B2 x₂/2*lam η v*u^2+d65 x₂ (lam η v*u)/lam η v| ≤
    η+1+η+M_R:=by
   have ha : |(lam η v)⁻¹| ≤ η:=by rw [Qe (Qx.mpr b8)];exact f2
   have hb : |B1 x₂*u| ≤ 1:=by rw [abs_mul,Qe a0];nlinarith
   have hc : |B2 x₂/2*lam η v*u^2| ≤ η:=by
    rw [abs_mul,abs_mul,abs_div,Qe (by norm_num:(0:ℝ) < 2),
      Qe b8,Qf (QY u)]
    have hu2:u^2 ≤ 1:=by nlinarith
    have h1 : |B2 x₂|/2*lam η v ≤ η:=by nlinarith [hl.2]
    nlinarith [QY u]
   have hd : |d65 x₂ (lam η v*u)/lam η v| ≤ M_R:=by
    have h1:=ir u hu (lam η v) hl
    have mg:u^3 ≤ 1:=by nlinarith [QY u]
    nlinarith
   have t1:=Qq ((lam η v)⁻¹-B1 x₂*u+B2 x₂/2*lam η v*u^2)
    (d65 x₂ (lam η v*u)/lam η v)
   have t2:=Qq ((lam η v)⁻¹-B1 x₂*u) (B2 x₂/2*lam η v*u^2)
   have t3:=Zn (lam η v)⁻¹ (B1 x₂*u)
   linarith
  have es : |d65 x₁ u*((lam η v)⁻¹-B1 x₂*u+B2 x₂/2*lam η v*u^2 +
    d65 x₂ (lam η v*u)/lam η v)| ≤ 6*(η+1+η+M_R)*u^3:=by
   rw [abs_mul]
   calc
    |d65 x₁ u| * _ ≤ (6*u^3)*(η+1+η+M_R):=by
      have:=nw u hu;gcongr
    _=6*(η+1+η+M_R)*u^3:=by ring
  have m5 : |Q x₁ u*(d65 x₂ (lam η v*u)/lam η v)| ≤ 2*M_R*u^3:=by
   rw [abs_mul]
   calc
    |Q x₁ u| * |d65 x₂ (lam η v*u)/lam η v| ≤ 2*(M_R*u^3):=by
      have:=ny u hu;have:=ir u hu (lam η v) hl;gcongr
    _=2*M_R*u^3:=by ring
  have rn : |(B1 x₁*B2 x₂/2*lam η v+B2 x₁*B1 x₂/2)*u^3| ≤ (η+1)*u^3:=by
   rw [abs_mul,Qf aq]
   have h1 : |B1 x₁*B2 x₂/2*lam η v+B2 x₁*B1 x₂/2| ≤ η+1:=by
    have ht:=Qq (B1 x₁*B2 x₂/2*lam η v) (B2 x₁*B1 x₂/2)
    have ha : |B1 x₁*B2 x₂/2*lam η v| ≤ η:=by
     rw [abs_mul,abs_div,abs_mul,Qe (by norm_num:(0:ℝ) < 2),Qe b8]
     calc
      |B1 x₁| * |B2 x₂|/2*lam η v ≤ (1/2)*(1/6)/2*η:=by gcongr;exact hl.2
      _ ≤ η:=by linarith
    have hb : |B2 x₁*B1 x₂/2| ≤ 1:=by
     rw [abs_div,abs_mul,Qe (by norm_num:(0:ℝ) < 2)]
     calc
      |B2 x₁| * |B1 x₂|/2 ≤ (1/6)*(1/2)/2:=by gcongr
      _ ≤ 1:=by norm_num
    linarith
   gcongr
  have hp4 : |B2 x₁*B2 x₂/4*lam η v*u^4| ≤ η*u^3:=by
   have:B2 x₁*B2 x₂/4*lam η v*u^4=(B2 x₁*B2 x₂/4*lam η v*u)*u^3:=by ring
   rw [this,abs_mul,Qf aq]
   have h1 : |B2 x₁*B2 x₂/4*lam η v*u| ≤ η:=by
    rw [abs_mul,abs_mul,abs_div,abs_mul,Qe (by norm_num:(0:ℝ) < 4),
      Qe b8,Qe a0]
    calc
     |B2 x₁| * |B2 x₂|/4*lam η v*u ≤ (1/6)*(1/6)/4*η*1:=by gcongr;exact hl.2
     _ ≤ η:=by linarith
   gcongr
  have ca : |g u (lam η v)| ≤ C_val*u^3:=by
   dsimp only [g]
   set s1:=d65 x₁ u*((lam η v)⁻¹-B1 x₂*u+B2 x₂/2*lam η v*u^2 +
    d65 x₂ (lam η v*u)/lam η v)
   set s2:=Q x₁ u*(d65 x₂ (lam η v*u)/lam η v)
   set s3:=(B1 x₁*B2 x₂/2*lam η v+B2 x₁*B1 x₂/2)*u^3
   set s4:=B2 x₁*B2 x₂/4*lam η v*u^4
   have t1:=Qq (s1+s2-s3) s4
   have t2:=Zn (s1+s2) s3
   have t3:=Qq s1 s2
   dsimp [C_val];linarith
  have a01:C_val ≤ C:=le_max_left _ _
  calc
   |g u (lam η v)| ≤ C_val*u^3:=ca
   _ ≤ C*u^3:=by gcongr
 ·
  intro u hu v₁ dw v₂ dv
  have nc:=d57 hη dw
  have nb:=d57 hη dv
  have b52:=d64 hη dw
  have b51:=d64 hη dv
  rw [bs u v₁ b52.ne',bs u v₂ b51.ne']
  have a0:=hu.1;have y6:=hu.2
  have aq:0 ≤ u^3:=by positivity
  have fm:∀       l∈Icc η⁻¹ η,∃ d:ℝ,HasDerivAt (g u) d l ∧ |d| ≤ C_der*u^3:=by
   intro l hl
   have b8:0 < l:=lt_of_lt_of_le (Qx.mpr f9) hl.1
   obtain ⟨dr,sh,nl⟩:=nv u hu l hl
   have yy:HasDerivAt (λ t:ℝ↦ t⁻¹) (-(l^2)⁻¹) l:=hasDerivAt_inv b8.ne'
   have yx:HasDerivAt (λ t:ℝ↦ B2 x₂/2*t*u^2) (B2 x₂/2*u^2) l:=by
    have:=((hasDerivAt_id l).const_mul (B2 x₂/2)).mul_const (u^2)
    exact this.congr_deriv (by ring)
   have px:HasDerivAt (λ t:ℝ↦ t⁻¹-B1 x₂*u+B2 x₂/2*t*u^2 +
     d65 x₂ (t*u)/t) (-(l^2)⁻¹+B2 x₂/2*u^2+dr) l:=by
    exact (((yy.sub_const (B1 x₂*u)).fun_add yx).fun_add sh).congr_deriv (by ring)
   have a61:=px.const_mul (d65 x₁ u)
   have a60:=sh.const_mul (Q x₁ u)
   have a59:HasDerivAt (λ t:ℝ↦ (B1 x₁*B2 x₂/2*t+B2 x₁*B1 x₂/2)*u^3)
     (B1 x₁*B2 x₂/2*u^3) l:=by
    have:=(((hasDerivAt_id l).const_mul (B1 x₁*B2 x₂/2)).add_const (B2 x₁*B1 x₂/2)).mul_const (u^3)
    exact this.congr_deriv (by ring)
   have a58:HasDerivAt (λ t:ℝ↦ B2 x₁*B2 x₂/4*t*u^4)
     (B2 x₁*B2 x₂/4*u^4) l:=by
    have:=((hasDerivAt_id l).const_mul (B2 x₁*B2 x₂/4)).mul_const (u^4)
    exact this.congr_deriv (by ring)
   refine ⟨_,((a61.fun_add a60).fun_sub a59).fun_add a58,?_⟩
   have ry:(l^2)⁻¹ ≤ η^2:=by
    have f2:l⁻¹ ≤ η:=by rw [inv_le_comm₀ b8 f9];exact hl.1
    rw [← inv_pow];exact pow_le_pow_left₀ (Za.mpr b8.le) f2 2
   have vw:u^2 ≤ 1:=by nlinarith
   have mg:u^3 ≤ 1:=by nlinarith [QY u]
   have e20 : |-(l^2)⁻¹+B2 x₂/2*u^2+dr| ≤ η^2+1+M_dR:=by
    have t1:=Qq (-(l^2)⁻¹+B2 x₂/2*u^2) dr
    have t2:=Qq (-(l^2)⁻¹) (B2 x₂/2*u^2)
    rw [abs_neg,Qe (Qx.mpr (Zu b8))] at t2
    have h2 : |B2 x₂/2*u^2| ≤ 1:=by
     rw [abs_mul,abs_div,Qe (by norm_num:(0:ℝ) < 2),Qf (QY u)]
     calc
      |B2 x₂|/2*u^2 ≤ (1/6)/2*1 :=
        mul_le_mul (by linarith) vw (QY u) (by norm_num)
      _ ≤ 1:=by norm_num
    have h3 : |dr| ≤ M_dR:=by
     calc
      |dr| ≤ M_dR*u^3:=nl
      _ ≤ M_dR*1:=Qo mg ux
      _=M_dR:=mul_one _
    linarith
   have n4 : |d65 x₁ u*(-(l^2)⁻¹+B2 x₂/2*u^2+dr)| ≤ 6*(η^2+1+M_dR)*u^3:=by
    rw [abs_mul]
    calc
     |d65 x₁ u| * _ ≤ (6*u^3)*(η^2+1+M_dR):=by
       have:=nw u hu;gcongr
     _=6*(η^2+1+M_dR)*u^3:=by ring
   have db : |Q x₁ u*dr| ≤ 2*M_dR*u^3:=by
    rw [abs_mul]
    calc
     |Q x₁ u| * |dr| ≤ 2*(M_dR*u^3):=by
       have:=ny u hu;gcongr
     _=2*M_dR*u^3:=by ring
   have ha3 : |B1 x₁*B2 x₂/2*u^3| ≤ 1*u^3:=by
    rw [abs_mul,Qf aq]
    have : |B1 x₁*B2 x₂/2| ≤ 1:=by
     rw [abs_div,abs_mul,Qe (by norm_num:(0:ℝ) < 2)]
     calc
      |B1 x₁| * |B2 x₂|/2 ≤ (1/2)*(1/6)/2:=by gcongr
      _ ≤ 1:=by norm_num
    gcongr
   have ha4 : |B2 x₁*B2 x₂/4*u^4| ≤ 1*u^3:=by
    have:B2 x₁*B2 x₂/4*u^4=(B2 x₁*B2 x₂/4*u)*u^3:=by ring
    rw [this,abs_mul,Qf aq]
    have : |B2 x₁*B2 x₂/4*u| ≤ 1:=by
     rw [abs_mul,abs_div,abs_mul,Qe (by norm_num:(0:ℝ) < 4),Qe a0]
     calc
      |B2 x₁| * |B2 x₂|/4*u ≤ (1/6)*(1/6)/4*1:=by gcongr
      _ ≤ 1:=by norm_num
    gcongr
   have t1:=Qq ((d65 x₁ u*(-(l^2)⁻¹+B2 x₂/2*u^2+dr)+Q x₁ u*dr) -
    B1 x₁*B2 x₂/2*u^3) (B2 x₁*B2 x₂/4*u^4)
   have t2:=Zn (d65 x₁ u*(-(l^2)⁻¹+B2 x₂/2*u^2+dr)+Q x₁ u*dr)
    (B1 x₁*B2 x₂/2*u^3)
   have t3:=Qq (d65 x₁ u*(-(l^2)⁻¹+B2 x₂/2*u^2+dr)) (Q x₁ u*dr)
   dsimp [C_der];linarith
  have ev:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=g u)
   (f':=fun l=>deriv (g u) l) (s:=Icc η⁻¹ η) (C:=C_der*u^3)
   (λ l hl↦ by
    obtain ⟨d,hd,_⟩:=fm l hl
    rw [hd.deriv];exact hd.hasDerivWithinAt)
   (λ l hl↦ by
    obtain ⟨d,hd,ie⟩:=fm l hl
    rw [hd.deriv,norm_eq_abs];exact ie)
   (convex_Icc _ _) nb nc
  rw [norm_eq_abs,norm_eq_abs] at ev
  have m1 : |lam η v₁-lam η v₂| ≤ η*|v₁-v₂|:=by
   have a9:lam η v₁-lam η v₂=(η-η⁻¹)*(v₁-v₂):=by simp [lam];ring
   have am:η⁻¹ ≤ η:=le_trans (inv_le_one_of_one_le₀ hη.le) hη.le
   rw [a9,abs_mul,Qf (XD.mpr am)]
   have:η-η⁻¹ ≤ η:=by linarith [Qx.mpr f9]
   gcongr
  have a91:C_der*η ≤ C:=le_max_right _ _
  have mj:C_der*u^3*|lam η v₁-lam η v₂| ≤ (C_der*η)*u^3*|v₁-v₂|:=by
   have:(C_der*η)*u^3*|v₁-v₂|=C_der*u^3*(η*|v₁-v₂|):=by ring
   rw [this]
   exact Qo m1 (by positivity)
  exact (ev.trans mj).trans (Z3
   (Z3 a91 aq) (Qn _))
private lemma d37 {η x₁ x₂:ℝ} (hη:1 < η)
  (g4:0 < x₁) (_hx₁1:x₁ ≤ 1) (f4:0 < x₂) (g3:x₂ ≤ 1) :
  ∃ C:ℝ,0 ≤ C ∧
   (∀ u∈Ioi (1:ℝ),∀ v∈Icc (0:ℝ) 1,
    |d70 η x₁ x₂ u v| ≤ C*u^3*Real.exp (-x₁*u)) ∧
   (∀ u∈Ioi (1:ℝ),∀ v₁∈Icc (0:ℝ) 1,∀ v₂∈Icc (0:ℝ) 1,
    |d70 η x₁ x₂ u v₁-d70 η x₁ x₂ u v₂| ≤
     C*u^3*Real.exp (-x₁*u)*|v₁-v₂|):=by
 have f9:0 < η:=by linarith
 have si:0 < 1-Real.exp (-1):=d28 zero_lt_one
 have u6:0 < 1-Real.exp (-η⁻¹):=d28 (Qx.mpr f9)
 let h:ℝ→ ℝ→ ℝ:=fun u l=>Real.exp (-x₂*l*u)/(1-Real.exp (-l*u))
 have bu:∀ u∈Ioi (1:ℝ),∀ v∈Icc (0:ℝ) 1,
   d70 η x₁ x₂ u v=(u^2*Real.exp (-x₁*u)/(1-Real.exp (-u)))*h u (lam η v):=by
  intro u hu v hv
  have a0:0 < u:=lt_trans zero_lt_one hu
  have b8:=d64 hη hv
  simp only [d70,phi,a0.ne',(mul_pos b8 a0).ne',↓reduceIte,h]
  field_simp [b8.ne']
 set A1:ℝ:=(1-Real.exp (-1))⁻¹
 set A2:ℝ:=(1-Real.exp (-η⁻¹))⁻¹
 set C:ℝ:=max (A1*A2) (A1*(2*A2^2)*η)
 have q7:0 ≤ C:=le_trans (by positivity:0 ≤ A1*A2) (le_max_left _ _)
 have rj:∀ u∈Ioi (1:ℝ),
   |u^2*Real.exp (-x₁*u)/(1-Real.exp (-u))| ≤ A1*u^2*Real.exp (-x₁*u):=by
  intro u hu
  have a0:0 < u:=lt_trans zero_lt_one hu
  have w3:1-Real.exp (-1) ≤ 1-Real.exp (-u):=by
   have:Real.exp (-u) ≤ Real.exp (-1):=ZT.mpr (by linarith [hu.out])
   linarith
  have c24:0 < 1-Real.exp (-u):=lt_of_lt_of_le si w3
  rw [Qf (by positivity),QM]
  have f2:(1-Real.exp (-u))⁻¹ ≤ A1:=inv_anti₀ si w3
  calc
   u^2*Real.exp (-x₁*u)*(1-Real.exp (-u))⁻¹
    ≤ u^2*Real.exp (-x₁*u)*A1:=by gcongr
   _=A1*u^2*Real.exp (-x₁*u):=by ring
 refine ⟨C,q7,?_,?_⟩
 ·
  intro u hu v hv
  rw [bu u hu v hv,abs_mul]
  have a0:0 < u:=lt_trans zero_lt_one hu
  have hl:=d57 hη hv
  have xl:η⁻¹ ≤ lam η v*u:=by
   calc
    η⁻¹=η⁻¹*1:=(mul_one _).symm
    _ ≤ lam η v*u:=mul_le_mul hl.1 (le_of_lt hu.out) zero_le_one (d64 hη hv).le
  have s9:1-Real.exp (-η⁻¹) ≤ 1-Real.exp (-(lam η v*u)):=by
   have:Real.exp (-(lam η v*u)) ≤ Real.exp (-η⁻¹):=ZT.mpr (by linarith)
   linarith
  have d07 : |h u (lam η v)| ≤ A2:=by
   have r7:0 < 1-Real.exp (-(lam η v*u)):=lt_of_lt_of_le u6 s9
   have f7 : -lam η v*u=-(lam η v*u):=by ring
   simp only [h,f7]
   rw [Qf (by positivity)]
   have sd:Real.exp (-x₂*lam η v*u) ≤ 1 :=
    QX.mpr                  (by
     have e9:0 < x₂*lam η v*u:=mul_pos (mul_pos f4 (d64 hη hv)) a0
     linarith [show -x₂*lam η v*u=-(x₂*lam η v*u) by ring])
   rw [QM]
   calc
    Real.exp (-x₂*lam η v*u)*(1-Real.exp (-(lam η v*u)))⁻¹
     ≤ 1*A2:=by gcongr;exact inv_anti₀ u6 s9
    _=A2:=one_mul _
  have e04:u^2 ≤ u^3:=by nlinarith [hu.out]
  have a01:A1*A2 ≤ C:=le_max_left _ _
  calc
   |u^2*Real.exp (-x₁*u)/(1-Real.exp (-u))| * |h u (lam η v)|
    ≤ (A1*u^2*Real.exp (-x₁*u))*A2:=by gcongr;exact rj u hu
   _=(A1*A2)*u^2*Real.exp (-x₁*u):=by ring
   _ ≤ C*u^3*Real.exp (-x₁*u):=by
     have:0 ≤ Real.exp (-x₁*u):=(Qu _).le
     have:0 ≤ u^2:=QY u
     have:0 ≤ u^3:=by positivity
     gcongr
 ·
  intro u hu v₁ dw v₂ dv
  rw [bu u hu v₁ dw,bu u hu v₂ dv,← mul_sub,abs_mul]
  have a0:0 < u:=lt_trans zero_lt_one hu
  have nc:=d57 hη dw
  have nb:=d57 hη dv
  have fl:∀ l∈Icc η⁻¹ η,∃ d:ℝ,HasDerivAt (h u) d l ∧ |d| ≤ 2*A2^2*u:=by
   intro l hl
   have b8:0 < l:=lt_of_lt_of_le (Qx.mpr f9) hl.1
   have xl:η⁻¹ ≤ l*u:=by nlinarith [hl.1,hu.out]
   have s9:1-Real.exp (-η⁻¹) ≤ 1-Real.exp (-(l*u)):=by
    have:Real.exp (-(l*u)) ≤ Real.exp (-η⁻¹):=ZT.mpr (by linarith)
    linarith
   have r7:0 < 1-Real.exp (-l*u):=by
    have : -l*u=-(l*u):=by ring
    rw [this];exact lt_of_lt_of_le u6 s9
   have p9:HasDerivAt (λ t:ℝ↦ Real.exp (-x₂*t*u))
     ((-x₂*u)*Real.exp (-x₂*l*u)) l:=by
    have hm:HasDerivAt (λ t:ℝ↦ -x₂*t*u) (-x₂*u) l:=by
     have:=((hasDerivAt_id l).const_mul (-x₂)).mul_const u
     exact this.congr_deriv (by ring)
    exact hm.exp.congr_deriv (by ring)
   have p8:HasDerivAt (λ t:ℝ↦ 1-Real.exp (-t*u)) (u*Real.exp (-l*u)) l:=by
    have hm:HasDerivAt (λ t:ℝ↦ -t*u) (-u) l:=by
     have:=(hasDerivAt_neg l).mul_const u
     exact this.congr_deriv (by ring)
    have he:=hm.exp
    exact ((hasDerivAt_const l (1:ℝ)).fun_sub he).congr_deriv (by ring)
   refine ⟨_,p9.fun_div p8 r7.ne',?_⟩
   rw [abs_div,Qe (Zu r7),QM]
   have ry:((1-Real.exp (-l*u))^2)⁻¹ ≤ A2^2:=by
    rw [← inv_pow]
    have:(1-Real.exp (-l*u))⁻¹ ≤ A2:=by
     have f7 : -l*u=-(l*u):=by ring
     rw [f7];exact inv_anti₀ u6 s9
    exact pow_le_pow_left₀ (Za.mpr r7.le) this 2
   have sd:Real.exp (-x₂*l*u) ≤ 1:=QX.mpr (by
    have e9:0 < x₂*l*u:=mul_pos (mul_pos f4 b8) a0
    linarith [show -x₂*l*u=-(x₂*l*u) by ring])
   have e00:Real.exp (-l*u) ≤ 1:=QX.mpr (by
    have e9:0 < l*u:=mul_pos b8 a0
    linarith [show -l*u=-(l*u) by ring])
   have e03:1-Real.exp (-l*u) ≤ 1:=by linarith [Qu (-l*u)]
   have z2 : |(-x₂*u)*Real.exp (-x₂*l*u)*(1-Real.exp (-l*u)) -
     Real.exp (-x₂*l*u)*(u*Real.exp (-l*u))| ≤ 2*u:=by
    have ht:=Zn ((-x₂*u)*Real.exp (-x₂*l*u)*(1-Real.exp (-l*u)))
     (Real.exp (-x₂*l*u)*(u*Real.exp (-l*u)))
    have ha : |(-x₂*u)*Real.exp (-x₂*l*u)*(1-Real.exp (-l*u))| ≤ u:=by
     rw [abs_mul,abs_mul,abs_mul,abs_neg,Qe f4,Qe a0,
       Qe (Qu _),Qe r7]
     have:x₂*u ≤ u:=by nlinarith
     have:x₂*u*Real.exp (-x₂*l*u) ≤ u:=by nlinarith [Qu (-x₂*l*u)]
     nlinarith
    have hb : |Real.exp (-x₂*l*u)*(u*Real.exp (-l*u))| ≤ u:=by
     rw [abs_mul,abs_mul,Qe (Qu _),Qe a0,Qe (Qu _)]
     have:u*Real.exp (-l*u) ≤ u:=by nlinarith [Qu (-l*u)]
     nlinarith [Qu (-x₂*l*u)]
    linarith
   calc
    |(-x₂*u)*Real.exp (-x₂*l*u)*(1-Real.exp (-l*u)) -
      Real.exp (-x₂*l*u)*(u*Real.exp (-l*u))| * ((1-Real.exp (-l*u))^2)⁻¹
     ≤ (2*u)*A2^2:=by gcongr
    _=2*A2^2*u:=by ring
  have ev:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=h u)
   (f':=fun l=>deriv (h u) l) (s:=Icc η⁻¹ η) (C:=2*A2^2*u)
   (λ l hl↦ by obtain ⟨d,hd,_⟩:=fl l hl;rw [hd.deriv];exact hd.hasDerivWithinAt)
   (λ l hl↦ by obtain ⟨d,hd,ie⟩:=fl l hl;rw [hd.deriv,norm_eq_abs];exact ie)
   (convex_Icc _ _) nb nc
  rw [norm_eq_abs,norm_eq_abs] at ev
  have m1 : |lam η v₁-lam η v₂| ≤ η*|v₁-v₂|:=by
   have a9:lam η v₁-lam η v₂=(η-η⁻¹)*(v₁-v₂):=by simp [lam];ring
   have am:η⁻¹ ≤ η:=le_trans (inv_le_one_of_one_le₀ hη.le) hη.le
   rw [a9,abs_mul,Qf (XD.mpr am)]
   have:η-η⁻¹ ≤ η:=by linarith [Qx.mpr f9]
   gcongr
  have a01:A1*(2*A2^2)*η ≤ C:=le_max_right _ _
  calc
   |u^2*Real.exp (-x₁*u)/(1-Real.exp (-u))| * |h u (lam η v₁)-h u (lam η v₂)|
    ≤ (A1*u^2*Real.exp (-x₁*u))*(2*A2^2*u*(η*|v₁-v₂|)):=by
     have m4 : |h u (lam η v₁)-h u (lam η v₂)| ≤ 2*A2^2*u*(η*|v₁-v₂|) :=
      ev.trans (by gcongr)
     have:=rj u hu
     gcongr
   _=(A1*(2*A2^2)*η)*u^3*Real.exp (-x₁*u)*|v₁-v₂|:=by ring
   _ ≤ C*u^3*Real.exp (-x₁*u)*|v₁-v₂|:=by gcongr
end ShintaniCone
namespace ShintaniCone
private lemma d33 {A:ℝ} (hA:0 < A) {s:ℂ} (hs:0 < s.re) :
  Complex.Gamma s*(A:ℂ)^(-s) =
   ∫ t in Ioi (0:ℝ),Complex.exp (-(A*t:ℝ))*(t:ℂ)^(s-1):=by
 rw [Complex.Gamma_eq_integral hs,Complex.GammaIntegral]
 have g5:=MeasureTheory.integral_comp_mul_left_Ioi
  (λ y:ℝ↦ Complex.exp (-y)*(y:ℂ)^(s-1)) (0:ℝ) hA
 rw [mul_zero] at g5
 have i7:∀ t∈Ioi (0:ℝ),
   Complex.exp (-(A*t:ℝ))*((A*t:ℝ):ℂ)^(s-1) =
    (A:ℂ)^(s-1)*(Complex.exp (-(A*t:ℝ))*(t:ℂ)^(s-1)):=by
  intro t ht
  rw [ofReal_mul,Complex.mul_cpow_ofReal_nonneg hA.le ht.out.le]
  ring
 have h1:(A:ℂ)^(s-1)*∫ t in Ioi (0:ℝ),Complex.exp (-(A*t:ℝ))*(t:ℂ)^(s-1) =
   (A⁻¹:ℝ) • ∫ y in Ioi (0:ℝ),Complex.exp (-y)*(y:ℂ)^(s-1):=by
  rw [← integral_const_mul,← g5]
  refine setIntegral_congr_fun measurableSet_Ioi λ t ht↦ (i7 t ht).symm
 rw [Complex.real_smul,ofReal_inv] at h1
 have sw:(A:ℂ)≠0:=ofReal_ne_zero.mpr hA.ne'
 have a27:(A:ℂ)^(s-1)≠0:=by rw [cpow_def_of_ne_zero sw];exact exp_ne_zero _
 have cd:(A:ℂ)^(-s)=((A:ℂ)^(s-1))⁻¹*(A:ℂ)⁻¹:=by
  rw [← cpow_neg,← Complex.cpow_neg_one,← ZK _ _ sw]
  congr 1;ring
 have uc:(∫ x in Ioi (0:ℝ),(Real.exp (-x):ℂ)*(x:ℂ)^(s-1)) =
   ∫ y in Ioi (0:ℝ),Complex.exp (-y)*(y:ℂ)^(s-1):=by
  refine setIntegral_congr_fun measurableSet_Ioi λ x _↦ by rw [Complex.ofReal_exp,ofReal_neg]
 rw [uc]
 calc
  (∫ y in Ioi (0:ℝ),Complex.exp (-y)*(y:ℂ)^(s-1))*(A:ℂ)^(-s)
   = ((A:ℂ)^(s-1))⁻¹*((A:ℂ)⁻¹*∫ y in Ioi (0:ℝ),Complex.exp (-y)*(y:ℂ)^(s-1)):=by rw [cd];ring
  _=((A:ℂ)^(s-1))⁻¹*((A:ℂ)^(s-1)*∫ t in Ioi (0:ℝ),Complex.exp (-(A*t:ℝ))*(t:ℂ)^(s-1)):=by rw [h1]
  _=∫ t in Ioi (0:ℝ),Complex.exp (-(A*t:ℝ))*(t:ℂ)^(s-1):=by rw [← mul_assoc,inv_mul_cancel₀ a27,one_mul]
private lemma d9 {A:ℝ} (hA:0 < A) {s:ℂ} (hs:0 < s.re) :
  IntegrableOn (λ t:ℝ↦ Complex.exp (-(A*t:ℝ))*(t:ℂ)^(s-1)) (Ioi 0) volume:=by
 have ea:Ioi (0:ℝ)=Ioc 0 1 ∪ Ioi 1:=(Ioc_union_Ioi_eq_Ioi zero_le_one).symm
 rw [ea,integrableOn_union]
 have rt:Measurable (λ t:ℝ↦ Complex.exp (-(A*t:ℝ))*(t:ℂ)^(s-1)) :=
  (QK.measurable.comp
   ((measurable_ofReal.comp (Qc.mul Qp)).neg)).mul
   (measurable_ofReal.pow_const _)
 constructor
 ·
  have b4:IntegrableOn (λ t:ℝ↦ t^(s.re-1)) (Ioc 0 1) volume :=
   (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re-1))
  refine b4.mono' rt.aestronglyMeasurable ?_
  filter_upwards [Qh measurableSet_Ioc] with t ht
  have h7:(s-1).re=s.re-1:=by simp
  rw [norm_mul,norm_exp,d27 ht.1,h7]
  have jn:(-(A*t:ℝ):ℂ).re=-(A*t):=by simp
  rw [jn]
  have sd:Real.exp (-(A*t)) ≤ 1:=QX.mpr (by nlinarith [ht.1])
  calc
   Real.exp (-(A*t))*t^(s.re-1) ≤ 1*t^(s.re-1):=by
     gcongr;exact Qg ht.1.le _
   _=t^(s.re-1):=one_mul _
 ·
  have j6:=d2 (M:=s.re-1) (c:=A) hA
  refine j6.mono' rt.aestronglyMeasurable ?_
  filter_upwards [Qh measurableSet_Ioi] with t ht
  have o9:0 < t:=lt_trans zero_lt_one ht
  have h7:(s-1).re=s.re-1:=by simp
  rw [norm_mul,norm_exp,d27 o9,h7]
  have jn:(-(A*t:ℝ):ℂ).re=-A*t:=by simp
  rw [jn]
  have h1:1 ≤ 1+|Real.log t|:=by linarith [Qn (Real.log t)]
  have js:0 ≤ t^(s.re-1):=Qg o9.le _
  have et:0 ≤ Real.exp (-A*t):=(Qu _).le
  calc
   Real.exp (-A*t)*t^(s.re-1)
    = t^(s.re-1)*1*Real.exp (-A*t):=by ring
   _ ≤ t^(s.re-1)*(1+|Real.log t|)*Real.exp (-A*t):=by gcongr
private lemma d16 {A B:ℝ} (hA:0 < A) (hB:0 < B)
  {s:ℂ} (hs:0 < s.re) :
  Complex.Gamma s^2*((A*B:ℝ):ℂ)^(-s) =
   ∫ q in Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1,
    (q.1:ℂ)^(2*s-1)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1) *
     Complex.exp (-((A*q.2+B*(1-q.2))*q.1:ℝ)):=by
 have dk:=MeasureTheory.integral_posConvolution
  (d9 hA hs) (d9 hB hs)
  (ContinuousLinearMap.mul ℝ ℂ)
 simp_rw [ContinuousLinearMap.mul_apply'] at dk
 have hAB:Complex.Gamma s^2*((A*B:ℝ):ℂ)^(-s) =
   (Complex.Gamma s*(A:ℂ)^(-s))*(Complex.Gamma s*(B:ℂ)^(-s)):=by
  rw [ofReal_mul,Complex.mul_cpow_ofReal_nonneg hA.le hB.le];ring
 rw [hAB,d33 hA hs,d33 hB hs,← dk]
 have m8:∀ u∈Ioi (0:ℝ),
   (∫ y in (0:ℝ)..u,
    Complex.exp (-(A*y:ℝ))*(y:ℂ)^(s-1) *
    (Complex.exp (-(B*(u-y):ℝ))*((u-y:ℝ):ℂ)^(s-1))) =
   ∫ v in Ioc (0:ℝ) 1,
    (u:ℂ)^(2*s-1)*(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1) *
     Complex.exp (-((A*v+B*(1-v))*u:ℝ)):=by
  intro u hu
  have a0:0 < u:=hu
  rw [← Q9 zero_le_one]
  have g5:=intervalIntegral.integral_comp_mul_left
   (λ y:ℝ↦ Complex.exp (-(A*y:ℝ))*(y:ℂ)^(s-1) *
    (Complex.exp (-(B*(u-y):ℝ))*((u-y:ℝ):ℂ)^(s-1)))
   (a:=(0:ℝ)) (b:=1) a0.ne'
  rw [mul_zero,mul_one,Complex.real_smul,ofReal_inv] at g5
  have h9:(u:ℂ)≠0:=ofReal_ne_zero.mpr a0.ne'
  have b3:=congrArg ((u:ℂ)*·) g5
  rw [← mul_assoc,mul_inv_cancel₀ h9,one_mul,← intervalIntegral.integral_const_mul] at b3
  rw [← b3]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with v hv
  rw [uIoc_of_le zero_le_one] at hv
  have c2:0 < v:=hv.1
  have f3:0 ≤ 1-v:=by linarith [hv.2]
  have tk:u-u*v=u*(1-v):=by ring
  rw [tk,ofReal_mul u v,ofReal_mul u (1-v),
    Complex.mul_cpow_ofReal_nonneg a0.le c2.le,
    Complex.mul_cpow_ofReal_nonneg a0.le f3]
  have s8:Complex.exp (-(A*(u*v):ℝ))*Complex.exp (-(B*(u*(1-v)):ℝ)) =
    Complex.exp (-((A*v+B*(1-v))*u:ℝ)):=by
   rw [← Complex.exp_add];congr 1;push_cast;ring
  have cd:(u:ℂ)*((u:ℂ)^(s-1)*(u:ℂ)^(s-1))=(u:ℂ)^(2*s-1):=by
   calc
    (u:ℂ)*((u:ℂ)^(s-1)*(u:ℂ)^(s-1))
     = (u:ℂ)^(1:ℂ)*(u:ℂ)^(s-1+(s-1)):=by rw [cpow_one,← ZK _ _ h9]
    _=(u:ℂ)^(1+(s-1+(s-1))):=(ZK _ _ h9).symm
    _=(u:ℂ)^(2*s-1):=by congr 1;ring
  calc
   (u:ℂ)*(Complex.exp (-(A*(u*v):ℝ))*((u:ℂ)^(s-1)*(v:ℂ)^(s-1)) *
     (Complex.exp (-(B*(u*(1-v)):ℝ))*((u:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1))))
    = ((u:ℂ)*((u:ℂ)^(s-1)*(u:ℂ)^(s-1))) *
     (v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1) *
     (Complex.exp (-(A*(u*v):ℝ))*Complex.exp (-(B*(u*(1-v)):ℝ))):=by ring
   _=(u:ℂ)^(2*s-1)*(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1) *
     Complex.exp (-((A*v+B*(1-v))*u:ℝ)):=by rw [cd,s8]
 rw [setIntegral_congr_fun measurableSet_Ioi m8]
 have vj:Integrable      (λ q:ℝ × ℝ ↦
   (q.1:ℂ)^(2*s-1)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1) *
    Complex.exp (-((A*q.2+B*(1-q.2))*q.1:ℝ)))
   ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioc (0:ℝ) 1))):=by
  set c:=min A B
  have hc:0 < c:=lt_min hA hB
  have kd:IntegrableOn (λ u:ℝ↦ u^(2*s.re-1)*Real.exp (-c*u)) (Ioi 0) volume:=by
   have h1:IntegrableOn (λ u:ℝ↦ ‖Complex.exp (-(c*u:ℝ))*(u:ℂ)^(2*s-1)‖)
     (Ioi 0) volume:=(d9 hc (s:=2*s) (by simp;linarith)).norm
   refine h1.congr_fun (λ u hu↦ ?_) measurableSet_Ioi
   have a0:0 < u:=hu
   dsimp only
   rw [norm_mul,norm_exp,d27 a0]
   have h7:(-(c*u:ℝ):ℂ).re=-c*u:=by simp
   have k8:(2*s-1).re=2*s.re-1:=by simp
   rw [h7,k8,mul_comm]
  have a46:IntegrableOn   (λ v:ℝ↦ v^(s.re-1)*(1-v)^(s.re-1)) (Ioc 0 1) volume:=by
   have c6:Ioc (0:ℝ) 1=Ioc 0 (1/2) ∪ Ioc (1/2) 1 :=
    (Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
   rw [c6,integrableOn_union]
   have dj:IntegrableOn    (λ v:ℝ↦ v^(s.re-1)*(1-v)^(s.re-1))
     (Ioc 0 (1/2)) volume:=by
    have b4:IntegrableOn (λ v:ℝ↦ (2:ℝ)^|s.re-1| * v^(s.re-1))
      (Ioc 0 (1/2)) volume :=
     ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re-1))).const_mul _
    refine b4.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [Qh measurableSet_Ioc] with v hv
    have c2:0 < v:=hv.1
    have f3:0 < 1-v:=by linarith [hv.2]
    rw [norm_eq_abs,Qf (Qk (Qg c2.le _) (Qg f3.le _))]
    have oh:(1-v)^(s.re-1) ≤ (2:ℝ)^|s.re-1|:=by
     by_cases g8:0 ≤ s.re-1
     ·
      rw [Qf g8]
      calc
       (1-v)^(s.re-1) ≤ 1^(s.re-1) :=
         Zh f3.le (by linarith [hv.1]) g8
       _=1:=Xw _
       _ ≤ 2^(s.re-1):=Xl (by norm_num) g8
     ·
      push Not at g8
      rw [Xa g8]
      have:(1-v)^(s.re-1)=((1-v)⁻¹)^(-(s.re-1)):=by rw [Xx f3.le,← QL f3.le,neg_neg]
      rw [this]
      have f2:(1-v)⁻¹ ≤ 2:=by rw [inv_le_comm₀ f3 (by norm_num:(0:ℝ) < 2)];linarith [hv.2]
      exact Zh (Za.mpr f3.le) f2 (by linarith)
    calc
     v^(s.re-1)*(1-v)^(s.re-1) ≤ v^(s.re-1)*2^|s.re-1|:=by gcongr
     _=2^|s.re-1| * v^(s.re-1):=by ring
   refine ⟨dj,?_⟩
   have mz:=(Measure.measurePreserving_sub_left volume (1:ℝ)).integrableOn_comp_preimage
    (MeasurableEquiv.subLeft (1:ℝ)).measurableEmbedding
    (s:=Ioc (1/2:ℝ) 1)
    (f:=fun v:ℝ=>v^(s.re-1)*(1-v)^(s.re-1))
   have oz:(λ v:ℝ↦ 1-v) ⁻¹' Ioc (1/2:ℝ) 1=Ico 0 (1/2):=by
    ext v;simp only [mem_preimage,mem_Ioc,mem_Ico];constructor <;> intro h <;> constructor <;> linarith
   rw [oz,integrableOn_congr_set_ae Ico_ae_eq_Ioc] at mz
   refine mz.mp (dj.congr_fun (λ v _↦ ?_) measurableSet_Ioc)
   simp only [Z1];rw [show (1-(1-v):ℝ)=v by ring,mul_comm]
  have b0:Integrable (λ q:ℝ × ℝ ↦
    (q.1^(2*s.re-1)*Real.exp (-c*q.1))*(q.2^(s.re-1)*(1-q.2)^(s.re-1)))
    ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioc (0:ℝ) 1))) :=
   kd.mul_prod a46
  have j1:(volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioc (0:ℝ) 1)) =
    (volume.prod volume).restrict (Ioi (0:ℝ) ×ˢ Ioo (0:ℝ) 1):=by
   rw [← Qi,QH Ioo_ae_eq_Ioc]
  rw [j1] at b0 ⊢
  refine b0.mono' (Measurable.aestronglyMeasurable (by
   refine (((measurable_ofReal.comp Qm).pow_const _).mul
    ((measurable_ofReal.comp Qj).pow_const _)).mul
    ((measurable_ofReal.comp (Qc.sub Qj)).pow_const _) |>.mul ?_
   exact QK.measurable.comp
    ((measurable_ofReal.comp (by fun_prop)).neg))) ?_
  filter_upwards [Qh (measurableSet_Ioi.prod measurableSet_Ioo)] with q hq
  have a0:0 < q.1:=hq.1
  have c2:0 < q.2:=hq.2.1
  have a6:0 < 1-q.2:=by linarith [hq.2.2]
  have k8:(2*s-1).re=2*s.re-1:=by simp
  have h7:(s-1).re=s.re-1:=by simp
  rw [norm_mul,norm_mul,norm_mul,d27 a0,d27 c2,
    d27 a6,norm_exp,k8,h7]
  have tm:(-((A*q.2+B*(1-q.2))*q.1:ℝ):ℂ).re=-((A*q.2+B*(1-q.2))*q.1):=by
   simp
  rw [tm]
  have c85:c ≤ A*q.2+B*(1-q.2):=by
   have h1:c ≤ A:=min_le_left _ _
   have h2:c ≤ B:=min_le_right _ _
   nlinarith [c2,a6]
  have ui:Real.exp (-((A*q.2+B*(1-q.2))*q.1)) ≤ Real.exp (-c*q.1) :=
   ZT.mpr (by nlinarith)
  calc
   q.1^(2*s.re-1)*q.2^(s.re-1)*(1-q.2)^(s.re-1) *
     Real.exp (-((A*q.2+B*(1-q.2))*q.1))
    = (q.1^(2*s.re-1)*Real.exp (-((A*q.2+B*(1-q.2))*q.1))) *
     (q.2^(s.re-1)*(1-q.2)^(s.re-1)):=by ring
   _ ≤ (q.1^(2*s.re-1)*Real.exp (-c*q.1)) *
     (q.2^(s.re-1)*(1-q.2)^(s.re-1)):=by gcongr
 rw [Qs,← Qi,MeasureTheory.integral_prod _ vj]
end ShintaniCone
namespace ShintaniCone
def d62 (η x₁ x₂:ℝ) (s:ℂ):ℂ :=
 (1/2:ℂ)*d56 (d69 η x₁ x₂) s +
 s*(d56 (d67 η) s/(2*s-2) +
   d56 (d68 η x₁ x₂) s/(2*s-1) +
   d61 (Ioc 0 1) (d72 η x₁ x₂) s +
   d61 (Ioi 1) (d70 η x₁ x₂) s)
lemma d44 (η x₁ x₂:ℝ) (hη:1 < η) :
  d62 η x₁ x₂ 0 =
   ((B1 x₁*B1 x₂+(η+η⁻¹)/4*(B2 x₁+B2 x₂):ℝ):ℂ):=by
 simp only [d62,zero_mul,add_zero,d36,d69,lam]
 have f9:η≠0:=by linarith
 push_cast
 simp only [mul_zero,zero_add,sub_zero,mul_one,sub_self,add_zero,inv_inv]
 ring
private lemma d45 (x:ℝ):Measurable (phi x):=by
 unfold phi
 exact Measurable.ite (measurableSet_singleton 0) Qc
  ((Qp.mul (XB.measurable.comp (Qc.mul Qp))).div
   (Qc.sub (XB.measurable.comp measurable_neg)))
private lemma d38 (η x₁ x₂:ℝ) :
  Measurable (Function.uncurry (d70 η x₁ x₂)):=by
 unfold Function.uncurry d70 lam
 refine (((Qc.mul Qj).add
  (Qc.mul (Qc.sub Qj))).inv.mul
  ((d45 x₁).comp Qm)).mul ?_
 exact (d45 x₂).comp
  ((((Qc.mul Qj).add
   (Qc.mul (Qc.sub Qj)))).mul Qm)
private lemma d39 (η x₁ x₂:ℝ) :
  Measurable (Function.uncurry (d72 η x₁ x₂)):=by
 refine (d38 η x₁ x₂).sub ?_
 unfold d71 d67 d68 d69 lam
 fun_prop
lemma d17 {η x₁ x₂:ℝ} (hη:1 < η)
  (g4:0 < x₁) (i5:x₁ ≤ 1) (f4:0 < x₂) (g3:x₂ ≤ 1) :
  DifferentiableOn ℂ (d62 η x₁ x₂) ({s:ℂ | -1/4 < s.re} \ {1/2,1}):=by
 have f9:0 < η:=by linarith
 have m1:∀ v₁ v₂:ℝ,|lam η v₁-lam η v₂| ≤ η*|v₁-v₂|:=fun v₁ v₂=>by
  have a9:lam η v₁-lam η v₂=(η-η⁻¹)*(v₁-v₂):=by simp [lam];ring
  have am:η⁻¹ ≤ η:=le_trans (inv_le_one_of_one_le₀ hη.le) hη.le
  rw [a9,abs_mul,Qf (XD.mpr am)]
  have:η-η⁻¹ ≤ η:=by linarith [Qx.mpr f9]
  gcongr
 have o1:∀ v₁∈Icc (0:ℝ) 1,∀ v₂∈Icc (0:ℝ) 1,
   |(lam η v₁)⁻¹-(lam η v₂)⁻¹| ≤ η^3*|v₁-v₂|:=fun v₁ dw v₂ dv=>by
  have h1:=d32 (Qx.mpr f9) (d57 hη dw).1 (d57 hη dv).1
  have h2 : |lam η v₁-lam η v₂|/(η⁻¹)^2=η^2*|lam η v₁-lam η v₂|:=by rw [inv_pow,div_inv_eq_mul,mul_comm]
  rw [h2] at h1
  calc
   |(lam η v₁)⁻¹-(lam η v₂)⁻¹| ≤ η^2*|lam η v₁-lam η v₂|:=h1
   _ ≤ η^2*(η*|v₁-v₂|):=by gcongr;exact m1 v₁ v₂
   _=η^3*|v₁-v₂|:=by ring
 have y3:∀ v∈Icc (0:ℝ) 1,|(lam η v)⁻¹| ≤ η:=fun v hv=>by
  have b8:=d64 hη hv
  rw [Qe (Qx.mpr b8),inv_le_comm₀ b8 f9];exact (d57 hη hv).1
 have qa:DifferentiableOn ℂ (d56 (d67 η)) {s:ℂ | -1/4 < s.re} :=
  d7 (M:=η) (L:=η^3) (by unfold d67 lam;fun_prop) f9.le (by positivity)
   y3
   (λ v hv↦ by simpa [d67,sub_zero,Qf hv.1] using o1 v ⟨hv.1,by linarith [hv.2]⟩ 0 ⟨le_rfl,zero_le_one⟩)
   (λ v hv↦ by
    have h:=o1 (1-v) ⟨by linarith [hv.2],by linarith [hv.1]⟩ 1 ⟨zero_le_one,le_rfl⟩
    have k7 : |1-v-1|=v:=by rw [show (1-v-1:ℝ)=-v by ring,abs_neg,Qf hv.1]
    rw [k7] at h
    exact h)
 have pz:DifferentiableOn ℂ (d56 (d68 η x₁ x₂)) {s:ℂ | -1/4 < s.re}:=by
  have v5:=d58 g4.le i5
  have y4:=d58 f4.le g3
  refine d7 (by unfold d68 lam;fun_prop)
   (by positivity:0 ≤ η+1) (by positivity:0 ≤ η^3) ?_ ?_ ?_
  ·
   intro v hv
   simp only [d68]
   have ht:=Zn (-B1 x₁*(lam η v)⁻¹) (B1 x₂)
   rw [abs_mul,abs_neg] at ht
   have h1 : |B1 x₁| * |(lam η v)⁻¹| ≤ η:=by
    calc
     |B1 x₁| * |(lam η v)⁻¹| ≤ (1/2)*η:=by gcongr;exact y3 v hv
     _ ≤ η:=by linarith
   linarith
  ·
   intro v hv
   have a9:d68 η x₁ x₂ v-d68 η x₁ x₂ 0=-B1 x₁*((lam η v)⁻¹-(lam η 0)⁻¹):=by simp [d68];ring
   rw [a9,abs_mul,abs_neg]
   have h1:=o1 v ⟨hv.1,by linarith [hv.2]⟩ 0 ⟨le_rfl,zero_le_one⟩
   simp only [sub_zero,Qf hv.1] at h1
   calc
    |B1 x₁| * |(lam η v)⁻¹-(lam η 0)⁻¹| ≤ 1*(η^3*v):=by
      have : |B1 x₁| ≤ 1:=by linarith
      gcongr
    _=η^3*v:=one_mul _
  ·
   intro v hv
   have a9:d68 η x₁ x₂ (1-v)-d68 η x₁ x₂ 1=-B1 x₁*((lam η (1-v))⁻¹-(lam η 1)⁻¹):=by simp [d68];ring
   rw [a9,abs_mul,abs_neg]
   have h1:=o1 (1-v) ⟨by linarith [hv.2],by linarith [hv.1]⟩ 1 ⟨zero_le_one,le_rfl⟩
   have k7 : |1-v-1|=v:=by rw [show (1-v-1:ℝ)=-v by ring,abs_neg,Qf hv.1]
   rw [k7] at h1
   calc
    |B1 x₁| * |(lam η (1-v))⁻¹-(lam η 1)⁻¹| ≤ 1*(η^3*v):=by
      have : |B1 x₁| ≤ 1:=by linarith
      gcongr
    _=η^3*v:=one_mul _
 have py:DifferentiableOn       ℂ (d56 (d69 η x₁ x₂)) {s:ℂ | -1/4 < s.re}:=by
  have v5:=d58 g4.le i5
  have mb:=d59 g4.le i5
  have y4:=d58 f4.le g3
  have ma:=d59 f4.le g3
  refine d7 (by unfold d69 lam;fun_prop)
   (by positivity:0 ≤ 2*η+1) (by positivity:0 ≤ η^3+η) ?_ ?_ ?_
  ·
   intro v hv
   simp only [d69]
   have t1:=Qq (B2 x₁/2*(lam η v)⁻¹+B1 x₁*B1 x₂) (B2 x₂/2*lam η v)
   have t2:=Qq (B2 x₁/2*(lam η v)⁻¹) (B1 x₁*B1 x₂)
   have h1 : |B2 x₁/2*(lam η v)⁻¹| ≤ η:=by
    rw [abs_mul,abs_div,Qe (by norm_num:(0:ℝ) < 2)]
    calc
     |B2 x₁|/2*|(lam η v)⁻¹| ≤ (1/6)/2*η:=by gcongr;exact y3 v hv
     _ ≤ η:=by linarith
   have h2 : |B1 x₁*B1 x₂| ≤ 1:=by
    rw [abs_mul]
    calc
     |B1 x₁| * |B1 x₂| ≤ (1/2)*(1/2):=by gcongr
     _ ≤ 1:=by norm_num
   have h3 : |B2 x₂/2*lam η v| ≤ η:=by
    rw [abs_mul,abs_div,Qe (by norm_num:(0:ℝ) < 2),Qe (d64 hη hv)]
    calc
     |B2 x₂|/2*lam η v ≤ (1/6)/2*η :=
       mul_le_mul (by linarith) (d57 hη hv).2 (d64 hη hv).le (by norm_num)
     _ ≤ η:=by linarith
   linarith
  ·
   intro v hv
   have a9:d69 η x₁ x₂ v-d69 η x₁ x₂ 0 =
     B2 x₁/2*((lam η v)⁻¹-(lam η 0)⁻¹)+B2 x₂/2*(lam η v-lam η 0):=by
    simp [d69];ring
   rw [a9]
   have ht:=Qq (B2 x₁/2*((lam η v)⁻¹-(lam η 0)⁻¹)) (B2 x₂/2*(lam η v-lam η 0))
   have h1:=o1 v ⟨hv.1,by linarith [hv.2]⟩ 0 ⟨le_rfl,zero_le_one⟩
   have h2:=m1 v 0
   simp only [sub_zero,Qf hv.1] at h1 h2
   have ha : |B2 x₁/2*((lam η v)⁻¹-(lam η 0)⁻¹)| ≤ η^3*v:=by
    rw [abs_mul,abs_div,Qe (by norm_num:(0:ℝ) < 2)]
    calc
     |B2 x₁|/2*|(lam η v)⁻¹-(lam η 0)⁻¹| ≤ 1*(η^3*v):=by
       have : |B2 x₁|/2 ≤ 1:=by linarith
       gcongr
     _=η^3*v:=one_mul _
   have hb : |B2 x₂/2*(lam η v-lam η 0)| ≤ η*v:=by
    rw [abs_mul,abs_div,Qe (by norm_num:(0:ℝ) < 2)]
    calc
     |B2 x₂|/2*|lam η v-lam η 0| ≤ 1*(η*v):=by
       have : |B2 x₂|/2 ≤ 1:=by linarith
       gcongr
     _=η*v:=one_mul _
   linarith
  ·
   intro v hv
   have a9:d69 η x₁ x₂ (1-v)-d69 η x₁ x₂ 1 =
     B2 x₁/2*((lam η (1-v))⁻¹-(lam η 1)⁻¹)+B2 x₂/2*(lam η (1-v)-lam η 1):=by
    simp [d69];ring
   rw [a9]
   have ht:=Qq (B2 x₁/2*((lam η (1-v))⁻¹-(lam η 1)⁻¹)) (B2 x₂/2*(lam η (1-v)-lam η 1))
   have h1:=o1 (1-v) ⟨by linarith [hv.2],by linarith [hv.1]⟩ 1 ⟨zero_le_one,le_rfl⟩
   have h2:=m1 (1-v) 1
   have k7 : |1-v-1|=v:=by rw [show (1-v-1:ℝ)=-v by ring,abs_neg,Qf hv.1]
   rw [k7] at h1 h2
   have ha : |B2 x₁/2*((lam η (1-v))⁻¹-(lam η 1)⁻¹)| ≤ η^3*v:=by
    rw [abs_mul,abs_div,Qe (by norm_num:(0:ℝ) < 2)]
    calc
     |B2 x₁|/2*|(lam η (1-v))⁻¹-(lam η 1)⁻¹| ≤ 1*(η^3*v):=by
       have : |B2 x₁|/2 ≤ 1:=by linarith
       gcongr
     _=η^3*v:=one_mul _
   have hb : |B2 x₂/2*(lam η (1-v)-lam η 1)| ≤ η*v:=by
    rw [abs_mul,abs_div,Qe (by norm_num:(0:ℝ) < 2)]
    calc
     |B2 x₂|/2*|lam η (1-v)-lam η 1| ≤ 1*(η*v):=by
       have : |B2 x₂|/2 ≤ 1:=by linarith
       gcongr
     _=η*v:=one_mul _
   linarith
 have vd:DifferentiableOn ℂ (d61 (Ioc 0 1) (d72 η x₁ x₂)) {s:ℂ | -1/4 < s.re}:=by
  obtain ⟨C,q7,x9,y0⟩:=d48 hη g4 i5 f4 g3
  refine d15 measurableSet_Ioc (λ u hu↦ hu.1) (d39 η x₁ x₂)
   ((d39 η x₁ x₂).comp (Qp.prodMk Qc))
   ((d39 η x₁ x₂).comp (Qp.prodMk Qc)) ?_
  intro s₀ k4
  set δ:ℝ:=(s₀.re+1/4)/2
  have hδ:0 < δ:=by dsimp [δ];linarith [show -1/4 < s₀.re from k4]
  set α:ℝ:=2*(s₀.re-δ)
  have hα : -1 < α:=by dsimp [α,δ];linarith [show -1/4 < s₀.re from k4]
  refine ⟨δ,hδ,λ u↦ C*(u^α*(1+|Real.log u|)),
   (d0 zero_lt_one le_rfl hα).const_mul C,
   λ u hu↦ Qk q7 (Qk (Qg hu.1.le _) (by positivity)),
   ?_,?_,?_⟩
  ·
   intro s hs u hu v hv
   have q4:s₀.re-δ ≤ s.re:=by
    have h1 : |s.re-s₀.re| ≤ ‖s-s₀‖:=by simpa [sub_re] using Q7 (s-s₀)
    have h2 : ‖s-s₀‖ < δ:=Qw.mp hs
    rw [Zf] at h1;linarith
   have w7:u^(2*s.re-3)*u^3 ≤ u^α:=by
    have h1:u^(2*s.re-3)*u^3=u^(2*s.re):=by rw [← rpow_natCast u 3,← QJ hu.1];norm_num
    rw [h1]
    exact Qr hu.1 hu.2 (by dsimp [α];linarith)
   have y2:0 ≤ u^(2*s.re-3)*(1+|Real.log u|) :=
    Qk (Qg hu.1.le _) (by positivity)
   calc
    u^(2*s.re-3)*(1+|Real.log u|)*|d72 η x₁ x₂ u v|
     ≤ u^(2*s.re-3)*(1+|Real.log u|)*(C*u^3) :=
      Qo (x9 u hu v hv) y2
    _=C*((u^(2*s.re-3)*u^3)*(1+|Real.log u|)):=by ring
    _ ≤ C*(u^α*(1+|Real.log u|)):=by gcongr
  ·
   intro s hs u hu v hv
   have q4:s₀.re-δ ≤ s.re:=by
    have h1 : |s.re-s₀.re| ≤ ‖s-s₀‖:=by simpa [sub_re] using Q7 (s-s₀)
    have h2 : ‖s-s₀‖ < δ:=Qw.mp hs
    rw [Zf] at h1;linarith
   have w7:u^(2*s.re-3)*u^3 ≤ u^α:=by
    have h1:u^(2*s.re-3)*u^3=u^(2*s.re):=by rw [← rpow_natCast u 3,← QJ hu.1];norm_num
    rw [h1]
    exact Qr hu.1 hu.2 (by dsimp [α];linarith)
   have p6:=y0 u hu v ⟨hv.1,by linarith [hv.2]⟩ 0 ⟨le_rfl,zero_le_one⟩
   simp only [sub_zero,Qf hv.1] at p6
   have y2:0 ≤ u^(2*s.re-3)*(1+|Real.log u|) :=
    Qk (Qg hu.1.le _) (by positivity)
   calc
    u^(2*s.re-3)*(1+|Real.log u|)*|d72 η x₁ x₂ u v-d72 η x₁ x₂ u 0|
     ≤ u^(2*s.re-3)*(1+|Real.log u|)*(C*u^3*v) :=
      Qo p6 y2
    _=C*((u^(2*s.re-3)*u^3)*(1+|Real.log u|))*v:=by ring
    _ ≤ C*(u^α*(1+|Real.log u|))*v:=by have:=hv.1;gcongr
  ·
   intro s hs u hu v hv
   have q4:s₀.re-δ ≤ s.re:=by
    have h1 : |s.re-s₀.re| ≤ ‖s-s₀‖:=by simpa [sub_re] using Q7 (s-s₀)
    have h2 : ‖s-s₀‖ < δ:=Qw.mp hs
    rw [Zf] at h1;linarith
   have w7:u^(2*s.re-3)*u^3 ≤ u^α:=by
    have h1:u^(2*s.re-3)*u^3=u^(2*s.re):=by rw [← rpow_natCast u 3,← QJ hu.1];norm_num
    rw [h1]
    exact Qr hu.1 hu.2 (by dsimp [α];linarith)
   have p6:=y0 u hu (1-v) ⟨by linarith [hv.2],by linarith [hv.1]⟩ 1 ⟨zero_le_one,le_rfl⟩
   have k7 : |1-v-1|=v:=by rw [show (1-v-1:ℝ)=-v by ring,abs_neg,Qf hv.1]
   rw [k7] at p6
   have y2:0 ≤ u^(2*s.re-3)*(1+|Real.log u|) :=
    Qk (Qg hu.1.le _) (by positivity)
   calc
    u^(2*s.re-3)*(1+|Real.log u|)*|d72 η x₁ x₂ u (1-v)-d72 η x₁ x₂ u 1|
     ≤ u^(2*s.re-3)*(1+|Real.log u|)*(C*u^3*v) :=
      Qo p6 y2
    _=C*((u^(2*s.re-3)*u^3)*(1+|Real.log u|))*v:=by ring
    _ ≤ C*(u^α*(1+|Real.log u|))*v:=by have:=hv.1;gcongr
 have ve:DifferentiableOn ℂ (d61 (Ioi 1) (d70 η x₁ x₂)) {s:ℂ | -1/4 < s.re}:=by
  obtain ⟨C,q7,x9,y0⟩:=d37 hη g4 i5 f4 g3
  refine d15 measurableSet_Ioi (λ u hu↦ lt_trans zero_lt_one hu)
   (d38 η x₁ x₂)
   ((d38 η x₁ x₂).comp (Qp.prodMk Qc))
   ((d38 η x₁ x₂).comp (Qp.prodMk Qc)) ?_
  intro s₀ _
  set M:ℝ:=2*(s₀.re+1)
  refine ⟨1,zero_lt_one,λ u↦ C*(u^M*(1+|Real.log u|)*Real.exp (-x₁*u)),
   (d2 g4).const_mul C,
   λ u hu↦ Qk q7 (Qk (Qk (Qg (lt_trans zero_lt_one hu).le _) (by positivity)) (Qu _).le),
   ?_,?_,?_⟩
  ·
   intro s hs u hu v hv
   have a0:0 < u:=lt_trans zero_lt_one hu
   have q4:2*s.re ≤ M:=by
    have h1 : |s.re-s₀.re| ≤ ‖s-s₀‖:=by simpa [sub_re] using Q7 (s-s₀)
    have h2 : ‖s-s₀‖ < 1:=Qw.mp hs
    rw [Zf] at h1;dsimp [M];linarith
   have w7:u^(2*s.re-3)*u^3 ≤ u^M:=by
    have h1:u^(2*s.re-3)*u^3=u^(2*s.re):=by rw [← rpow_natCast u 3,← QJ a0];norm_num
    rw [h1];exact Qy hu.out.le q4
   calc
    u^(2*s.re-3)*(1+|Real.log u|)*|d70 η x₁ x₂ u v|
     ≤ u^(2*s.re-3)*(1+|Real.log u|)*(C*u^3*Real.exp (-x₁*u)):=by
      have:=x9 u hu v hv;gcongr
    _=C*((u^(2*s.re-3)*u^3)*(1+|Real.log u|)*Real.exp (-x₁*u)):=by ring
    _ ≤ C*(u^M*(1+|Real.log u|)*Real.exp (-x₁*u)):=by gcongr
  ·
   intro s hs u hu v hv
   have a0:0 < u:=lt_trans zero_lt_one hu
   have q4:2*s.re ≤ M:=by
    have h1 : |s.re-s₀.re| ≤ ‖s-s₀‖:=by simpa [sub_re] using Q7 (s-s₀)
    have h2 : ‖s-s₀‖ < 1:=Qw.mp hs
    rw [Zf] at h1;dsimp [M];linarith
   have w7:u^(2*s.re-3)*u^3 ≤ u^M:=by
    have h1:u^(2*s.re-3)*u^3=u^(2*s.re):=by rw [← rpow_natCast u 3,← QJ a0];norm_num
    rw [h1];exact Qy hu.out.le q4
   have p6:=y0 u hu v ⟨hv.1,by linarith [hv.2]⟩ 0 ⟨le_rfl,zero_le_one⟩
   simp only [sub_zero,Qf hv.1] at p6
   calc
    u^(2*s.re-3)*(1+|Real.log u|)*|d70 η x₁ x₂ u v-d70 η x₁ x₂ u 0|
     ≤ u^(2*s.re-3)*(1+|Real.log u|)*(C*u^3*Real.exp (-x₁*u)*v):=by gcongr
    _=C*((u^(2*s.re-3)*u^3)*(1+|Real.log u|)*Real.exp (-x₁*u))*v:=by ring
    _ ≤ C*(u^M*(1+|Real.log u|)*Real.exp (-x₁*u))*v:=by have:=hv.1;gcongr
  ·
   intro s hs u hu v hv
   have a0:0 < u:=lt_trans zero_lt_one hu
   have q4:2*s.re ≤ M:=by
    have h1 : |s.re-s₀.re| ≤ ‖s-s₀‖:=by simpa [sub_re] using Q7 (s-s₀)
    have h2 : ‖s-s₀‖ < 1:=Qw.mp hs
    rw [Zf] at h1;dsimp [M];linarith
   have w7:u^(2*s.re-3)*u^3 ≤ u^M:=by
    have h1:u^(2*s.re-3)*u^3=u^(2*s.re):=by rw [← rpow_natCast u 3,← QJ a0];norm_num
    rw [h1];exact Qy hu.out.le q4
   have p6:=y0 u hu (1-v) ⟨by linarith [hv.2],by linarith [hv.1]⟩ 1 ⟨zero_le_one,le_rfl⟩
   have k7 : |1-v-1|=v:=by rw [show (1-v-1:ℝ)=-v by ring,abs_neg,Qf hv.1]
   rw [k7] at p6
   calc
    u^(2*s.re-3)*(1+|Real.log u|)*|d70 η x₁ x₂ u (1-v)-d70 η x₁ x₂ u 1|
     ≤ u^(2*s.re-3)*(1+|Real.log u|)*(C*u^3*Real.exp (-x₁*u)*v):=by gcongr
    _=C*((u^(2*s.re-3)*u^3)*(1+|Real.log u|)*Real.exp (-x₁*u))*v:=by ring
    _ ≤ C*(u^M*(1+|Real.log u|)*Real.exp (-x₁*u))*v:=by have:=hv.1;gcongr
 set Ω:Set ℂ:={s:ℂ | -1/4 < s.re} \ {1/2,1}
 have g5:Ω ⊆ {s:ℂ | -1/4 < s.re}:=Set.sdiff_subset
 have fn:DifferentiableOn ℂ (λ s:ℂ↦ d56 (d67 η) s/(2*s-2)) Ω:=by
  refine (qa.mono g5).div ((differentiableOn_const 2 |>.mul differentiableOn_id).sub (differentiableOn_const 2)) ?_
  intro s hs
  have q8:s≠1:=fun h=>hs.2 (by simp [h])
  intro h0;apply q8;linear_combination h0/2
 have p9:DifferentiableOn ℂ (λ s:ℂ↦ d56 (d68 η x₁ x₂) s/(2*s-1)) Ω:=by
  refine (pz.mono g5).div ((differentiableOn_const 2 |>.mul differentiableOn_id).sub (differentiableOn_const 1)) ?_
  intro s hs
  have e5:s≠1/2:=fun h=>hs.2 (by simp [h])
  intro h0;apply e5;linear_combination h0/2
 exact ((differentiableOn_const (1/2:ℂ)).mul (py.mono g5)).add
  (differentiableOn_id.mul (((fn.add p9).add (vd.mono g5)).add (ve.mono g5)))
end ShintaniCone
namespace ShintaniCone
private lemma d25 {w:ℂ} (hw : -1 < w.re) :
  ∫ u in Ioc (0:ℝ) 1,(u:ℂ)^w=(w+1)⁻¹:=by
 have e5:w+1≠0:=by
  intro h;have:=congrArg Complex.re h;simp at this;linarith
 rw [← Q9 zero_le_one]
 have h:=integral_cpow (a:=(0:ℝ)) (b:=1) (r:=w) (Or.inl hw)
 simpa [XN e5,one_div] using h
private lemma d49 {a b:ℝ} (hb:0 < b) :
  ∑' m:ℕ,Real.exp (-(a+(m:ℝ)*b))=Real.exp (-a)/(1-Real.exp (-b)):=by
 have i7:(λ m:ℕ↦ Real.exp (-(a+(m:ℝ)*b))) =
   λ m:ℕ↦ Real.exp (-a)*(Real.exp (-b))^m:=by
  funext m;rw [← Zl,← QS];congr 1;ring
 rw [i7,tsum_mul_left,tsum_geometric_of_lt_one (Qu _).le (QW.mpr (Zy.mpr hb)),
   QM]
set_option maxHeartbeats 800000 in
lemma d40 {η x₁ x₂:ℝ} (hη:1 < η)
  (g4:0 < x₁) (i5:x₁ ≤ 1) (f4:0 < x₂) (g3:x₂ ≤ 1)
  {s:ℂ} (hs:1 < s.re) :
  d62 η x₁ x₂ s=(Complex.Gamma (s+1))^2 *
   ∑' p:ℕ × ℕ,(((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*η) *
    (((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*η⁻¹)):ℂ)^(-s):=by
 have n7:0 < s.re:=lt_trans zero_lt_one hs
 have ba:s≠0:=fun h=>by rw [h,zero_re] at n7;exact lt_irrefl _ n7
 have f9:0 < η:=by linarith
 have b93:0 < η⁻¹:=Qx.mpr f9
 let term:ℕ × ℕ→ ℝ × ℝ→ ℂ:=fun p q =>
  (q.1:ℂ)^(2*s-1)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1) *
   Complex.exp (-(((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*lam η q.2))*q.1:ℝ))
 have oq:∀ p:ℕ × ℕ,
   Complex.Gamma s^2*(((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*η) *
    (((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*η⁻¹)):ℂ)^(-s) =
   ∫ q in Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1,term p q:=by
  intro ⟨m,n⟩
  have hA:0 < ((m:ℝ)+x₁)+((n:ℝ)+x₂)*η:=by positivity
  have hB:0 < ((m:ℝ)+x₁)+((n:ℝ)+x₂)*η⁻¹:=by positivity
  have h:=d16 hA hB n7
  rw [ofReal_mul] at h
  convert h using 2
  · push_cast;rfl
  · ext ⟨u,v⟩;simp only [term,lam];congr 3;ring
 have cb:∀ q∈Ioi (0:ℝ) ×ˢ Ioo (0:ℝ) 1,
   (∑' p:ℕ × ℕ,term p q) =
   (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1) *
    (d70 η x₁ x₂ q.1 q.2:ℂ):=by
  rintro ⟨u,v⟩ ⟨hu,hv⟩
  have a0:0 < u:=hu
  have b8:0 < lam η v:=d64 hη ⟨hv.1.le,hv.2.le⟩
  have i3:0 < lam η v*u:=mul_pos b8 a0
  have jf:(∑' p:ℕ × ℕ,
    Real.exp (-((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*lam η v)*u))) =
    (Real.exp (-x₁*u)/(1-Real.exp (-u))) *
    (Real.exp (-x₂*(lam η v*u))/(1-Real.exp (-(lam η v*u)))):=by
   have x4:∀ p:ℕ × ℕ,
     Real.exp (-((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*lam η v)*u)) =
     Real.exp (-(x₁*u+(p.1:ℝ)*u)) *
     Real.exp (-(x₂*(lam η v*u)+(p.2:ℝ)*(lam η v*u))):=by
    rintro ⟨m,n⟩;rw [← QS];congr 1;ring
   simp_rw [x4]
   have h1:Summable (λ m:ℕ↦ Real.exp (-(x₁*u+(m:ℝ)*u))):=by
    have:(λ m:ℕ↦ Real.exp (-(x₁*u+(m:ℝ)*u))) =
      λ m:ℕ↦ Real.exp (-(x₁*u))*(Real.exp (-u))^m:=by
     funext m;rw [← Zl,← QS];congr 1;ring
    rw [this]
    exact (QI (Qu _).le (QW.mpr (Zy.mpr a0))).mul_left _
   have h2:Summable (λ n:ℕ↦ Real.exp (-(x₂*(lam η v*u)+(n:ℝ)*(lam η v*u)))):=by
    have:(λ n:ℕ↦ Real.exp (-(x₂*(lam η v*u)+(n:ℝ)*(lam η v*u)))) =
      λ n:ℕ↦ Real.exp (-(x₂*(lam η v*u)))*(Real.exp (-(lam η v*u)))^n:=by
     funext n;rw [← Zl,← QS];congr 1;ring
    rw [this]
    exact (QI (Qu _).le (QW.mpr (Zy.mpr i3))).mul_left _
   rw [← Xh h1.norm h2.norm]
   rw [d49 a0,d49 i3]
   congr 2 <;> ring
  have tb:(∑' p:ℕ × ℕ,
    Complex.exp (-((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*lam η v)*u:ℝ))) =
    (((Real.exp (-x₁*u)/(1-Real.exp (-u))) *
     (Real.exp (-x₂*(lam η v*u))/(1-Real.exp (-(lam η v*u)))):ℝ):ℂ):=by
   have xc:(λ p:ℕ × ℕ ↦
     Complex.exp (-((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*lam η v)*u:ℝ))) =
     λ p:ℕ × ℕ↦ ((Real.exp (-((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*lam η v)*u)):ℝ):ℂ):=by
    funext p;rw [Complex.ofReal_exp,ofReal_neg]
   rw [xc,← Complex.ofReal_tsum,jf]
  simp only [term]
  rw [tsum_mul_left,tb]
  have zx:(d70 η x₁ x₂ u v:ℝ) =
    u^2*((Real.exp (-x₁*u)/(1-Real.exp (-u))) *
     (Real.exp (-x₂*(lam η v*u))/(1-Real.exp (-(lam η v*u))))):=by
   simp only [d70,phi,a0.ne',i3.ne',↓reduceIte]
   field_simp [b8.ne',(d28 a0).ne',(d28 i3).ne']
  have h9:(u:ℂ)≠0:=ofReal_ne_zero.mpr a0.ne'
  have b4:(u:ℂ)^(2*s-3)*((u^2:ℝ):ℂ)=(u:ℂ)^(2*s-1):=by
   rw [ofReal_pow,← cpow_natCast (u:ℂ) 2,← ZK _ _ h9]
   congr 1;norm_num;ring
  rw [zx,ofReal_mul (u^2)]
  calc
   (u:ℂ)^(2*s-1)*(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1) *
     (((Real.exp (-x₁*u)/(1-Real.exp (-u))) *
      (Real.exp (-x₂*(lam η v*u))/(1-Real.exp (-(lam η v*u)))):ℝ):ℂ)
    = ((u:ℂ)^(2*s-3)*((u^2:ℝ):ℂ))*(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1) *
     (((Real.exp (-x₁*u)/(1-Real.exp (-u))) *
      (Real.exp (-x₂*(lam η v*u))/(1-Real.exp (-(lam η v*u)))):ℝ):ℂ):=by
     rw [b4]
   _=(u:ℂ)^(2*s-3)*(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1) *
     (((u^2:ℝ):ℂ)*(((Real.exp (-x₁*u)/(1-Real.exp (-u))) *
      (Real.exp (-x₂*(lam η v*u))/(1-Real.exp (-(lam η v*u)))):ℝ):ℂ)):=by ring
 have kz:∃ M₁:ℝ,0 ≤ M₁ ∧ ∀ u∈Ioc (0:ℝ) 1,∀ v∈Icc (0:ℝ) 1,
   |d70 η x₁ x₂ u v| ≤ M₁:=by
  refine ⟨η*2*(1+η),by positivity,λ u hu v hv↦ ?_⟩
  have b8:=d64 hη hv
  have f2:(lam η v)⁻¹ ≤ η:=by rw [inv_le_comm₀ b8 f9];exact (d57 hη hv).1
  have h1:=d43 g4.le i5 hu.1 hu.2
  have i3:0 < lam η v*u:=mul_pos b8 hu.1
  have xk:lam η v*u ≤ η:=by nlinarith [(d57 hη hv).2,hu.2]
  have h2:=d43 f4.le g3 i3 xk
  simp only [d70,abs_mul,Qe (Qx.mpr b8)]
  calc
   (lam η v)⁻¹*|phi x₁ u| * |phi x₂ (lam η v*u)|
    ≤ η*(1+1)*(1+η):=by gcongr
   _=η*2*(1+η):=by norm_num
 obtain ⟨M₁,c71,hM₁⟩:=kz
 obtain ⟨C₂,c84,hC₂,_⟩:=d37 hη g4 i5 f4 g3
 have fa:IntegrableOn (λ v:ℝ↦ v^(s.re-1)*(1-v)^(s.re-1)) (Ioc 0 1) volume:=by
  have h1:IntegrableOn (λ _:ℝ↦ (1:ℝ)) (Ioc 0 1) volume:=integrableOn_const (by simp)
  refine h1.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [Qh measurableSet_Ioc] with v hv
  have c2:0 < v:=hv.1
  have f3:0 ≤ 1-v:=by linarith [hv.2]
  rw [norm_eq_abs,Qf (Qk (Qg c2.le _) (Qg f3 _))]
  have ha:v^(s.re-1) ≤ 1:=Xk c2.le hv.2 (by linarith)
  have hb:(1-v)^(s.re-1) ≤ 1:=Xk f3 (by linarith [hv.1]) (by linarith)
  nlinarith [Qg c2.le (s.re-1)]
 have kc:IntegrableOn (λ u:ℝ↦ M₁*u^(2*s.re-3)) (Ioc 0 1) volume :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
   (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2*s.re-3))).const_mul M₁
 have bi:IntegrableOn (λ u:ℝ↦ C₂*(u^(2*s.re)*(1+|Real.log u|)*Real.exp (-x₁*u)))
   (Ioi 1) volume :=
  (d2 (M:=2*s.re) g4).const_mul C₂
 have v0:IntegrableOn (λ q:ℝ × ℝ ↦
   (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d70 η x₁ x₂ q.1 q.2:ℂ))
   (Ioc 0 1 ×ˢ Ioc 0 1) (volume.prod volume):=by
  have b0:IntegrableOn (λ q:ℝ × ℝ ↦
    (M₁*q.1^(2*s.re-3))*(q.2^(s.re-1)*(1-q.2)^(s.re-1)))
    (Ioc 0 1 ×ˢ Ioc 0 1) (volume.prod volume):=by
   rw [IntegrableOn,← Qi];exact kc.mul_prod fa
  have j1:(volume.prod volume).restrict (Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1) =
    (volume.prod volume).restrict (Ioc (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1):=by
   rw [← Qi,← Qi,QH Ioo_ae_eq_Ioc]
  rw [IntegrableOn,j1] at b0 ⊢
  refine b0.mono' (Measurable.aestronglyMeasurable (by
   exact ((((measurable_ofReal.comp Qm).pow_const _).mul
    ((measurable_ofReal.comp Qj).pow_const _)).mul
    ((measurable_ofReal.comp (Qc.sub Qj)).pow_const _)).mul
    (measurable_ofReal.comp (d38 η x₁ x₂)))) ?_
  filter_upwards [Qh (measurableSet_Ioc.prod measurableSet_Ioo)] with q hq
  have k8:(2*s-3).re=2*s.re-3:=by simp
  have h7:(s-1).re=s.re-1:=by simp
  rw [norm_mul,norm_mul,norm_mul,d27 hq.1.1,d27 hq.2.1,
    d27 (by linarith [hq.2.2]),norm_real,norm_eq_abs,k8,h7]
  have hF:=hM₁ q.1 hq.1 q.2 ⟨hq.2.1.le,hq.2.2.le⟩
  calc
   q.1^(2*s.re-3)*q.2^(s.re-1)*(1-q.2)^(s.re-1)*|d70 η x₁ x₂ q.1 q.2|
    = (|d70 η x₁ x₂ q.1 q.2| * q.1^(2*s.re-3))*(q.2^(s.re-1)*(1-q.2)^(s.re-1)):=by ring
   _ ≤ (M₁*q.1^(2*s.re-3))*(q.2^(s.re-1)*(1-q.2)^(s.re-1)):=by
     have js:0 ≤ q.1^(2*s.re-3):=Qg hq.1.1.le _
     have et:0 ≤ q.2^(s.re-1)*(1-q.2)^(s.re-1) :=
      Qk (Qg hq.2.1.le _) (Qg (by linarith [hq.2.2]) _)
     gcongr
 have bt:IntegrableOn (λ q:ℝ × ℝ ↦
   (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d70 η x₁ x₂ q.1 q.2:ℂ))
   (Ioi 1 ×ˢ Ioc 0 1) (volume.prod volume):=by
  have b0:IntegrableOn (λ q:ℝ × ℝ ↦
    (C₂*(q.1^(2*s.re)*(1+|Real.log q.1|)*Real.exp (-x₁*q.1))) *
    (q.2^(s.re-1)*(1-q.2)^(s.re-1)))
    (Ioi 1 ×ˢ Ioc 0 1) (volume.prod volume):=by
   rw [IntegrableOn,← Qi];exact bi.mul_prod fa
  have j1:(volume.prod volume).restrict (Ioi (1:ℝ) ×ˢ Ioc (0:ℝ) 1) =
    (volume.prod volume).restrict (Ioi (1:ℝ) ×ˢ Ioo (0:ℝ) 1):=by
   rw [← Qi,← Qi,QH Ioo_ae_eq_Ioc]
  rw [IntegrableOn,j1] at b0 ⊢
  refine b0.mono' (Measurable.aestronglyMeasurable (by
   exact ((((measurable_ofReal.comp Qm).pow_const _).mul
    ((measurable_ofReal.comp Qj).pow_const _)).mul
    ((measurable_ofReal.comp (Qc.sub Qj)).pow_const _)).mul
    (measurable_ofReal.comp (d38 η x₁ x₂)))) ?_
  filter_upwards [Qh (measurableSet_Ioi.prod measurableSet_Ioo)] with q hq
  have a0:0 < q.1:=lt_trans zero_lt_one hq.1
  have k8:(2*s-3).re=2*s.re-3:=by simp
  have h7:(s-1).re=s.re-1:=by simp
  rw [norm_mul,norm_mul,norm_mul,d27 a0,d27 hq.2.1,
    d27 (by linarith [hq.2.2]),norm_real,norm_eq_abs,k8,h7]
  have hF:=hC₂ q.1 hq.1 q.2 ⟨hq.2.1.le,hq.2.2.le⟩
  have b4:q.1^(2*s.re-3)*q.1^3=q.1^(2*s.re):=by rw [← rpow_natCast q.1 3,← QJ a0];norm_num
  have dn:1 ≤ 1+|Real.log q.1|:=by linarith [Qn (Real.log q.1)]
  have e08:0 ≤ q.1^(2*s.re-3):=Qg a0.le _
  have e07:0 ≤ q.2^(s.re-1)*(1-q.2)^(s.re-1) :=
   Qk (Qg hq.2.1.le _) (Qg (by linarith [hq.2.2]) _)
  have m4:q.1^(2*s.re-3)*|d70 η x₁ x₂ q.1 q.2| ≤
    C₂*(q.1^(2*s.re)*(1+|Real.log q.1|)*Real.exp (-x₁*q.1)):=by
   calc
    q.1^(2*s.re-3)*|d70 η x₁ x₂ q.1 q.2|
     ≤ q.1^(2*s.re-3)*(C₂*q.1^3*Real.exp (-x₁*q.1)):=by gcongr
    _=C₂*((q.1^(2*s.re-3)*q.1^3)*1*Real.exp (-x₁*q.1)):=by ring
    _ ≤ C₂*(q.1^(2*s.re)*(1+|Real.log q.1|)*Real.exp (-x₁*q.1)):=by
      rw [b4];have:0 ≤ q.1^(2*s.re):=Qg a0.le _
      have:0 ≤ Real.exp (-x₁*q.1):=(Qu _).le
      gcongr
  calc
   q.1^(2*s.re-3)*q.2^(s.re-1)*(1-q.2)^(s.re-1)*|d70 η x₁ x₂ q.1 q.2|
    = (q.1^(2*s.re-3)*|d70 η x₁ x₂ q.1 q.2|)*(q.2^(s.re-1)*(1-q.2)^(s.re-1)):=by ring
   _ ≤ (C₂*(q.1^(2*s.re)*(1+|Real.log q.1|)*Real.exp (-x₁*q.1))) *
     (q.2^(s.re-1)*(1-q.2)^(s.re-1)):=by gcongr
 have ky:IntegrableOn (λ q:ℝ × ℝ ↦
   (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d70 η x₁ x₂ q.1 q.2:ℂ))
   (Ioi 0 ×ˢ Ioc 0 1) (volume.prod volume):=by
  have ea:Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1=(Ioc 0 1 ×ˢ Ioc 0 1) ∪ (Ioi 1 ×ˢ Ioc 0 1):=by rw [← Set.union_prod,Ioc_union_Ioi_eq_Ioi zero_le_one]
  rw [ea,integrableOn_union];exact ⟨v0,bt⟩
 have jh:(∑'         p:ℕ × ℕ,∫ q in Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1,term p q) =
   ∫ q in Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1,
    (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d70 η x₁ x₂ q.1 q.2:ℂ):=by
  have j1:(volume:Measure (ℝ × ℝ)).restrict (Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1) =
    (volume:Measure (ℝ × ℝ)).restrict (Ioi (0:ℝ) ×ˢ Ioo (0:ℝ) 1):=by
   rw [Qs,← Qi,← Qi,
     QH Ioo_ae_eq_Ioc]
  have z1:=Xq (μ:=(volume:Measure (ℝ × ℝ)).restrict (Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1))
   (f:=term) (λ p↦ Measurable.aestronglyMeasurable (by
    refine (((measurable_ofReal.comp Qm).pow_const _).mul
     ((measurable_ofReal.comp Qj).pow_const _)).mul
     ((measurable_ofReal.comp (Qc.sub Qj)).pow_const _) |>.mul ?_
    exact QK.measurable.comp
     ((measurable_ofReal.comp (by unfold lam;fun_prop)).neg))) ?_
  ·
   rw [← z1,j1]
   refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) λ q hq↦ cb q hq
  ·
   rw [← lintegral_tsum (λ p↦ (Measurable.enorm (by
    refine (((measurable_ofReal.comp Qm).pow_const _).mul
     ((measurable_ofReal.comp Qj).pow_const _)).mul
     ((measurable_ofReal.comp (Qc.sub Qj)).pow_const _) |>.mul ?_
    exact QK.measurable.comp
     ((measurable_ofReal.comp (by unfold lam;fun_prop)).neg))).aemeasurable)]
   have pq:(∫⁻ q in Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1,
     ‖(q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1) *
      (d70 η x₁ x₂ q.1 q.2:ℂ)‖ₑ) < ⊤:=by
    rw [Qs]
    exact ky.2
   refine ne_of_lt (lt_of_le_of_lt ?_ pq)
   rw [j1]
   refine lintegral_mono_ae ?_
   filter_upwards [Qh (measurableSet_Ioi.prod measurableSet_Ioo)] with q hq
   have eo:∀ p:ℕ × ℕ,‖term p q‖ₑ =
     ‖(q.1:ℂ)^(2*s-1)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)‖ₑ *
     ENNReal.ofReal (Real.exp (-((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*lam η q.2)*q.1))):=by
    intro p
    simp only [term,enorm_mul]
    congr 1
    rw [← ofReal_norm,norm_exp]
    have:(-((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*lam η q.2)*q.1:ℝ):ℂ).re =
      -((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*lam η q.2)*q.1):=by simp
    rw [this]
   simp_rw [eo]
   rw [X8]
   have th:(∑' p:ℕ × ℕ,
     ENNReal.ofReal (Real.exp (-((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*lam η q.2)*q.1)))) =
     ENNReal.ofReal (q.1^(-2:ℝ)*d70 η x₁ x₂ q.1 q.2):=by
    have a0:0 < q.1:=hq.1
    have b8:0 < lam η q.2:=d64 hη ⟨hq.2.1.le,hq.2.2.le⟩
    have i3:0 < lam η q.2*q.1:=mul_pos b8 a0
    have h1:Summable (λ m:ℕ↦ Real.exp (-(x₁*q.1+(m:ℝ)*q.1))):=by
     have:(λ m:ℕ↦ Real.exp (-(x₁*q.1+(m:ℝ)*q.1))) =
       λ m:ℕ↦ Real.exp (-(x₁*q.1))*(Real.exp (-q.1))^m:=by
      funext m;rw [← Zl,← QS];congr 1;ring
     rw [this]
     exact (QI (Qu _).le (QW.mpr (Zy.mpr a0))).mul_left _
    have h2:Summable (λ n:ℕ↦ Real.exp (-(x₂*(lam η q.2*q.1)+(n:ℝ)*(lam η q.2*q.1)))):=by
     have:(λ n:ℕ↦ Real.exp (-(x₂*(lam η q.2*q.1)+(n:ℝ)*(lam η q.2*q.1)))) =
       λ n:ℕ↦ Real.exp (-(x₂*(lam η q.2*q.1)))*(Real.exp (-(lam η q.2*q.1)))^n:=by
      funext n;rw [← Zl,← QS];congr 1;ring
     rw [this]
     exact (QI (Qu _).le (QW.mpr (Zy.mpr i3))).mul_left _
    have a21:Summable (λ p:ℕ × ℕ ↦
      Real.exp (-((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*lam η q.2)*q.1))):=by
     have x4:(λ p:ℕ × ℕ↦ Real.exp (-((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*lam η q.2)*q.1))) =
       λ   p:ℕ × ℕ↦ Real.exp (-(x₁*q.1+(p.1:ℝ)*q.1)) *
        Real.exp (-(x₂*(lam η q.2*q.1)+(p.2:ℝ)*(lam η q.2*q.1))):=by
      funext ⟨m,n⟩;rw [← QS];congr 1;ring
     rw [x4]
     exact ZI h1 h2 (λ _↦ (Qu _).le) (λ _↦ (Qu _).le)
    rw [← ENNReal.ofReal_tsum_of_nonneg (λ _↦ (Qu _).le) a21]
    congr 1
    have x4:∀ p:ℕ × ℕ,
      Real.exp (-((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*lam η q.2)*q.1)) =
      Real.exp (-(x₁*q.1+(p.1:ℝ)*q.1)) *
      Real.exp (-(x₂*(lam η q.2*q.1)+(p.2:ℝ)*(lam η q.2*q.1))):=by
     rintro ⟨m,n⟩;rw [← QS];congr 1;ring
    simp_rw [x4]
    rw [← Xh h1.norm h2.norm,
      d49 a0,d49 i3]
    simp only [d70,phi,a0.ne',i3.ne',↓reduceIte]
    rw [show (-2:ℝ)=-((2:ℕ):ℝ) by norm_num,QL a0.le,rpow_natCast]
    have h1e : -(x₁*q.1)=-x₁*q.1:=by ring
    have h2e : -(x₂*(lam η q.2*q.1))=-x₂*(lam η q.2*q.1):=by ring
    rw [h1e,h2e]
    field_simp [a0.ne',b8.ne',(d28 a0).ne',(d28 i3).ne']
   rw [th]
   have a0:0 < q.1:=hq.1
   have b8:0 < lam η q.2:=d64 hη ⟨hq.2.1.le,hq.2.2.le⟩
   have i3:0 < lam η q.2*q.1:=mul_pos b8 a0
   have a88:0 ≤ d70 η x₁ x₂ q.1 q.2:=by
    simp only [d70,phi,a0.ne',i3.ne',↓reduceIte]
    exact Qk (Qk (Za.mpr b8.le)
     (Z5 (Qk a0.le (Qu _).le) (d28 a0).le))
     (Z5 (Qk i3.le (Qu _).le) (d28 i3).le)
   rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg _)]
   apply le_of_eq;congr 1
   have h7:(2*s-1).re=2*s.re-1:=by simp
   have b30:(2*s-3).re=2*s.re-3:=by simp
   rw [norm_mul,norm_mul,norm_mul,norm_mul,norm_mul,
     d27 a0,d27 a0,h7,b30,
     norm_real,norm_eq_abs,Qf a88]
   have b4:q.1^(2*s.re-1)*q.1^(-2:ℝ)=q.1^(2*s.re-3):=by rw [← QJ a0];congr 1;ring
   calc
    q.1^(2*s.re-1)*‖(q.2:ℂ)^(s-1)‖*‖((1-q.2:ℝ):ℂ)^(s-1)‖ *
      (q.1^(-2:ℝ)*d70 η x₁ x₂ q.1 q.2)
     = (q.1^(2*s.re-1)*q.1^(-2:ℝ))*‖(q.2:ℂ)^(s-1)‖ *
      ‖((1-q.2:ℝ):ℂ)^(s-1)‖*d70 η x₁ x₂ q.1 q.2:=by ring
    _=q.1^(2*s.re-3)*‖(q.2:ℂ)^(s-1)‖*‖((1-q.2:ℝ):ℂ)^(s-1)‖ *
      d70 η x₁ x₂ q.1 q.2:=by rw [b4]
 have zg:d56 (d67 η) s =
   s*∫ v in Ioc (0:ℝ) 1,(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(d67 η v:ℂ) :=
  d19 (M:=η) (by unfold d67 lam;fun_prop) f9.le
   (λ v hv↦ by
    simp only [d67];rw [Qe (Qx.mpr (d64 hη hv)),inv_le_comm₀ (d64 hη hv) f9]
    exact (d57 hη hv).1) n7
 have zf:d56 (d68 η x₁ x₂) s =
   s*∫ v in Ioc (0:ℝ) 1,(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(d68 η x₁ x₂ v:ℂ):=by
  have v5:=d58 g4.le i5
  have y4:=d58 f4.le g3
  refine d19 (M:=η+1) (by unfold d68 lam;fun_prop) (by positivity) (λ v hv↦ ?_) n7
  simp only [d68]
  have ht:=Zn (-B1 x₁*(lam η v)⁻¹) (B1 x₂)
  rw [abs_mul,abs_neg,Qe (Qx.mpr (d64 hη hv))] at ht
  have f2:(lam η v)⁻¹ ≤ η:=by rw [inv_le_comm₀ (d64 hη hv) f9];exact (d57 hη hv).1
  have ci:0 ≤ (lam η v)⁻¹:=Za.mpr (d64 hη hv).le
  have h1 : |B1 x₁| * (lam η v)⁻¹ ≤ η:=by
   calc
    |B1 x₁| * (lam η v)⁻¹ ≤ (1/2)*η:=by gcongr
    _ ≤ η:=by linarith
  linarith
 have ze:d56 (d69 η x₁ x₂) s =
   s*∫ v in Ioc (0:ℝ) 1,(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(d69 η x₁ x₂ v:ℂ):=by
  have v5:=d58 g4.le i5;have mb:=d59 g4.le i5
  have y4:=d58 f4.le g3;have ma:=d59 f4.le g3
  refine d19 (M:=2*η+1) (by unfold d69 lam;fun_prop) (by positivity) (λ v hv↦ ?_) n7
  simp only [d69]
  have t1:=Qq (B2 x₁/2*(lam η v)⁻¹+B1 x₁*B1 x₂) (B2 x₂/2*lam η v)
  have t2:=Qq (B2 x₁/2*(lam η v)⁻¹) (B1 x₁*B1 x₂)
  have f2:(lam η v)⁻¹ ≤ η:=by rw [inv_le_comm₀ (d64 hη hv) f9];exact (d57 hη hv).1
  have ci:0 ≤ (lam η v)⁻¹:=Za.mpr (d64 hη hv).le
  have h1 : |B2 x₁/2*(lam η v)⁻¹| ≤ η:=by
   rw [abs_mul,abs_div,Qe (by norm_num:(0:ℝ) < 2),Qe (Qx.mpr (d64 hη hv))]
   calc
    |B2 x₁|/2*(lam η v)⁻¹ ≤ (1/6)/2*η:=by gcongr
    _ ≤ η:=by linarith
  have h2 : |B1 x₁*B1 x₂| ≤ 1:=by
   rw [abs_mul];calc |B1 x₁| * |B1 x₂| ≤ (1/2)*(1/2):=by gcongr
    _ ≤ 1:=by norm_num
  have h3 : |B2 x₂/2*lam η v| ≤ η:=by
   rw [abs_mul,abs_div,Qe (by norm_num:(0:ℝ) < 2),Qe (d64 hη hv)]
   calc
    |B2 x₂|/2*lam η v ≤ (1/6)/2*η :=
      mul_le_mul (by linarith) (d57 hη hv).2 (d64 hη hv).le (by norm_num)
    _ ≤ η:=by linarith
  linarith
 have bs:d61 (Ioc 0 1) (d72 η x₁ x₂) s =
   s*∫ p in Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1,
    (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1)*(d72 η x₁ x₂ p.1 p.2:ℂ):=by
  obtain ⟨C,q7,x9,_⟩:=d48 hη g4 i5 f4 g3
  refine d24 (domU:=fun u=>C*u^(2*s.re)) measurableSet_Ioc (λ u hu↦ hu.1)
   (d39 η x₁ x₂)
   (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2*s.re))).const_mul C) n7 ?_
  intro u hu v hv
  have b4:u^(2*s.re-3)*u^3=u^(2*s.re):=by rw [← rpow_natCast u 3,← QJ hu.1];norm_num
  calc
   u^(2*s.re-3)*|d72 η x₁ x₂ u v|
    ≤ u^(2*s.re-3)*(C*u^3):=Qo (x9 u hu v hv) (Qg hu.1.le _)
   _=C*(u^(2*s.re-3)*u^3):=by ring
   _=C*u^(2*s.re):=by rw [b4]
 have bu:d61 (Ioi 1) (d70 η x₁ x₂) s =
   s*∫ p in Ioi (1:ℝ) ×ˢ Ioc (0:ℝ) 1,
    (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1)*(d70 η x₁ x₂ p.1 p.2:ℂ):=by
  refine d24
   (domU:=fun u=>C₂*(u^(2*s.re)*(1+|Real.log u|)*Real.exp (-x₁*u)))
   measurableSet_Ioi (λ u hu↦ lt_trans zero_lt_one hu) (d38 η x₁ x₂)
   bi n7 ?_
  intro u hu v hv
  have a0:0 < u:=lt_trans zero_lt_one hu
  have b4:u^(2*s.re-3)*u^3=u^(2*s.re):=by rw [← rpow_natCast u 3,← QJ a0];norm_num
  have dn:1 ≤ 1+|Real.log u|:=by linarith [Qn (Real.log u)]
  calc
   u^(2*s.re-3)*|d70 η x₁ x₂ u v|
    ≤ u^(2*s.re-3)*(C₂*u^3*Real.exp (-x₁*u)) :=
     Qo (hC₂ u hu v hv) (Qg a0.le _)
   _=C₂*((u^(2*s.re-3)*u^3)*1*Real.exp (-x₁*u)):=by ring
   _ ≤ C₂*(u^(2*s.re)*(1+|Real.log u|)*Real.exp (-x₁*u)):=by
     rw [b4];have:0 ≤ u^(2*s.re):=Qg a0.le _
     have:0 ≤ Real.exp (-x₁*u):=(Qu _).le
     gcongr
 have co:∀ (k:ℕ) (ck:ℝ→ ℝ),
   (∫ p in Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1,
    (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1) *
     ((ck p.2*p.1^k:ℝ):ℂ)) =
   (2*s-2+k)⁻¹ *
    (∫ v in Ioc (0:ℝ) 1,(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(ck v:ℂ)):=by
  intro k ck
  rw [Qs,← Qi]
  have x6:(∫ p:ℝ × ℝ,
    (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1) *
     ((ck p.2*p.1^k:ℝ):ℂ) ∂(volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1))) =
    ∫ p:ℝ × ℝ,
     (p.1:ℂ)^(2*s-3+(k:ℂ)) *
     ((p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1)*(ck p.2:ℂ))
     ∂(volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1)):=by
   rw [Qi]
   refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) λ ⟨u,v⟩ ⟨hu,_⟩↦ ?_
   have h9:(u:ℂ)≠0:=ofReal_ne_zero.mpr hu.1.ne'
   rw [ofReal_mul,ofReal_pow,← cpow_natCast (u:ℂ) k]
   have b4:(u:ℂ)^(2*s-3)*(u:ℂ)^(k:ℂ)=(u:ℂ)^(2*s-3+(k:ℂ)) :=
    (ZK _ _ h9).symm
   calc
    (u:ℂ)^(2*s-3)*(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*((ck v:ℂ)*(u:ℂ)^(k:ℂ))
     = ((u:ℂ)^(2*s-3)*(u:ℂ)^(k:ℂ))*((v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(ck v:ℂ)):=by ring
    _=(u:ℂ)^(2*s-3+(k:ℂ))*((v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(ck v:ℂ)):=by rw [b4]
  rw [x6,integral_prod_mul (f:=fun u:ℝ=>(u:ℂ)^(2*s-3+(k:ℂ)))
    (g:=fun v:ℝ=>(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(ck v:ℂ))]
  have e4 : -1 < (2*s-3+(k:ℂ)).re:=by simp;linarith
  rw [d25 e4]
  congr 2;ring
 have r3:∀ (k:ℕ) (ck:ℝ→ ℝ) (Mk:ℝ),
   Measurable ck→ 0 ≤ Mk→ (∀ v∈Icc (0:ℝ) 1,|ck v| ≤ Mk) →
   IntegrableOn (λ p:ℝ × ℝ ↦
    (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1) *
     ((ck p.2*p.1^k:ℝ):ℂ)) (Ioc 0 1 ×ˢ Ioc 0 1) (volume.prod volume):=by
  intro k ck Mk hck hMk b62
  have kd:IntegrableOn (λ u:ℝ↦ Mk*u^(2*s.re-3)) (Ioc 0 1) volume :=
   ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2*s.re-3))).const_mul Mk
  have b0:IntegrableOn (λ q:ℝ × ℝ ↦
    (Mk*q.1^(2*s.re-3))*(q.2^(s.re-1)*(1-q.2)^(s.re-1)))
    (Ioc 0 1 ×ˢ Ioc 0 1) (volume.prod volume):=by
   rw [IntegrableOn,← Qi];exact kd.mul_prod fa
  have j1:(volume.prod volume).restrict (Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1) =
    (volume.prod volume).restrict (Ioc (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1):=by
   rw [← Qi,← Qi,QH Ioo_ae_eq_Ioc]
  rw [IntegrableOn,j1] at b0 ⊢
  refine b0.mono' (Measurable.aestronglyMeasurable (by
   exact ((((measurable_ofReal.comp Qm).pow_const _).mul
    ((measurable_ofReal.comp Qj).pow_const _)).mul
    ((measurable_ofReal.comp (Qc.sub Qj)).pow_const _)).mul
    (measurable_ofReal.comp ((hck.comp Qj).mul (Qm.pow_const k))))) ?_
  filter_upwards [Qh (measurableSet_Ioc.prod measurableSet_Ioo)] with q hq
  have k8:(2*s-3).re=2*s.re-3:=by simp
  have h7:(s-1).re=s.re-1:=by simp
  rw [norm_mul,norm_mul,norm_mul,d27 hq.1.1,d27 hq.2.1,
    d27 (by linarith [hq.2.2]),norm_real,norm_eq_abs,k8,h7,
    abs_mul,Qf (Xt hq.1.1.le k)]
  have huk:q.1^k ≤ 1:=pow_le_one₀ hq.1.1.le hq.1.2
  have b61 : |ck q.2| ≤ Mk:=b62 q.2 ⟨hq.2.1.le,hq.2.2.le⟩
  have js:0 ≤ q.1^(2*s.re-3):=Qg hq.1.1.le _
  have et:0 ≤ q.2^(s.re-1)*(1-q.2)^(s.re-1) :=
   Qk (Qg hq.2.1.le _) (Qg (by linarith [hq.2.2]) _)
  have b34 : |ck q.2| * q.1^k ≤ Mk:=by
   calc
    |ck q.2| * q.1^k ≤ Mk*1:=mul_le_mul b61 huk (Xt hq.1.1.le k) hMk
    _=Mk:=mul_one _
  calc
   q.1^(2*s.re-3)*q.2^(s.re-1)*(1-q.2)^(s.re-1)*(|ck q.2| * q.1^k)
    = (|ck q.2| * q.1^k*q.1^(2*s.re-3))*(q.2^(s.re-1)*(1-q.2)^(s.re-1)):=by ring
   _ ≤ (Mk*q.1^(2*s.re-3))*(q.2^(s.re-1)*(1-q.2)^(s.re-1)):=by gcongr
 have cq:IntegrableOn (λ p:ℝ × ℝ ↦
   (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1) *
    ((d67 η p.2*p.1^0:ℝ):ℂ)) (Ioc 0 1 ×ˢ Ioc 0 1) (volume.prod volume) :=
  r3          0 (d67 η) η (by unfold d67 lam;fun_prop) f9.le
   (λ v hv↦ by
    simp only [d67];rw [Qe (Qx.mpr (d64 hη hv)),inv_le_comm₀ (d64 hη hv) f9]
    exact (d57 hη hv).1)
 have cp:IntegrableOn (λ p:ℝ × ℝ ↦
   (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1) *
    ((d68 η x₁ x₂ p.2*p.1^1:ℝ):ℂ)) (Ioc 0 1 ×ˢ Ioc 0 1) (volume.prod volume):=by
  have v5:=d58 g4.le i5;have y4:=d58 f4.le g3
  refine r3 1 (d68 η x₁ x₂) (η+1) (by unfold d68 lam;fun_prop) (by positivity) (λ v hv↦ ?_)
  simp only [d68]
  have ht:=Zn (-B1 x₁*(lam η v)⁻¹) (B1 x₂)
  rw [abs_mul,abs_neg,Qe (Qx.mpr (d64 hη hv))] at ht
  have f2:(lam η v)⁻¹ ≤ η:=by rw [inv_le_comm₀ (d64 hη hv) f9];exact (d57 hη hv).1
  have ci:0 ≤ (lam η v)⁻¹:=Za.mpr (d64 hη hv).le
  have : |B1 x₁| * (lam η v)⁻¹ ≤ η:=by calc |B1 x₁| * (lam η v)⁻¹ ≤ (1/2)*η:=by gcongr
   _ ≤ η:=by linarith
  linarith
 have iu:IntegrableOn (λ p:ℝ × ℝ ↦
   (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1) *
    ((d69 η x₁ x₂ p.2*p.1^2:ℝ):ℂ)) (Ioc 0 1 ×ˢ Ioc 0 1) (volume.prod volume):=by
  have v5:=d58 g4.le i5;have mb:=d59 g4.le i5
  have y4:=d58 f4.le g3;have ma:=d59 f4.le g3
  refine r3 2 (d69 η x₁ x₂) (2*η+1) (by unfold d69 lam;fun_prop) (by positivity) (λ v hv↦ ?_)
  simp only [d69]
  have t1:=Qq (B2 x₁/2*(lam η v)⁻¹+B1 x₁*B1 x₂) (B2 x₂/2*lam η v)
  have t2:=Qq (B2 x₁/2*(lam η v)⁻¹) (B1 x₁*B1 x₂)
  have f2:(lam η v)⁻¹ ≤ η:=by rw [inv_le_comm₀ (d64 hη hv) f9];exact (d57 hη hv).1
  have ci:0 ≤ (lam η v)⁻¹:=Za.mpr (d64 hη hv).le
  have h1 : |B2 x₁/2*(lam η v)⁻¹| ≤ η:=by
   rw [abs_mul,abs_div,Qe (by norm_num:(0:ℝ) < 2),Qe (Qx.mpr (d64 hη hv))]
   calc
    |B2 x₁|/2*(lam η v)⁻¹ ≤ (1/6)/2*η:=by gcongr
    _ ≤ η:=by linarith
  have h2 : |B1 x₁*B1 x₂| ≤ 1:=by
   rw [abs_mul];calc |B1 x₁| * |B1 x₂| ≤ (1/2)*(1/2):=by gcongr
    _ ≤ 1:=by norm_num
  have h3 : |B2 x₂/2*lam η v| ≤ η:=by
   rw [abs_mul,abs_div,Qe (by norm_num:(0:ℝ) < 2),Qe (d64 hη hv)]
   calc
    |B2 x₂|/2*lam η v ≤ (1/6)/2*η :=
      mul_le_mul (by linarith) (d57 hη hv).2 (d64 hη hv).le (by norm_num)
    _ ≤ η:=by linarith
  linarith
 have nz:IntegrableOn (λ p:ℝ × ℝ ↦
   (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1)*(d71 η x₁ x₂ p.1 p.2:ℂ))
   (Ioc 0 1 ×ˢ Ioc 0 1) (volume.prod volume):=by
  refine ((cq.add cp).add iu).congr_fun (λ p _↦ ?_) (measurableSet_Ioc.prod measurableSet_Ioc)
  simp only [Pi.add_apply,d71,pow_zero,mul_one,pow_one]
  push_cast;ring
 have zt:IntegrableOn (λ p:ℝ × ℝ ↦
   (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1)*(d72 η x₁ x₂ p.1 p.2:ℂ))
   (Ioc 0 1 ×ˢ Ioc 0 1) (volume.prod volume):=by
  refine (v0.sub nz).congr_fun (λ p _↦ ?_) (measurableSet_Ioc.prod measurableSet_Ioc)
  simp only [Pi.sub_apply,d72];push_cast;ring
 have jl:(∫ q in Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1,
    (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d70 η x₁ x₂ q.1 q.2:ℂ)) =
   (∫ q in Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1,
    (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d71 η x₁ x₂ q.1 q.2:ℂ)) +
   (∫ q in Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1,
    (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d72 η x₁ x₂ q.1 q.2:ℂ)) +
   (∫ q in Ioi (1:ℝ) ×ˢ Ioc (0:ℝ) 1,
    (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d70 η x₁ x₂ q.1 q.2:ℂ)):=by
  have bk:Disjoint (Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1) (Ioi (1:ℝ) ×ˢ Ioc (0:ℝ) 1):=by rw [Xj];rintro ⟨u,_⟩ ⟨⟨⟨_,h1⟩,_⟩,⟨h2,_⟩⟩;linarith [h2.out]
  have ea:(Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1) ∪ (Ioi (1:ℝ) ×ˢ Ioc (0:ℝ) 1)=Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1:=by rw [← Set.union_prod,Ioc_union_Ioi_eq_Ioi zero_le_one]
  have h1:(∫ q in Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1,
     (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d70 η x₁ x₂ q.1 q.2:ℂ)) =
    (∫ q in Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1,
     (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d70 η x₁ x₂ q.1 q.2:ℂ)) +
    (∫ q in Ioi (1:ℝ) ×ˢ Ioc (0:ℝ) 1,
     (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d70 η x₁ x₂ q.1 q.2:ℂ)):=by
   rw [Qs,← setIntegral_union bk (measurableSet_Ioi.prod measurableSet_Ioc) v0 bt,ea]
  have h2:(∫ q in Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1,
     (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d70 η x₁ x₂ q.1 q.2:ℂ)) =
    (∫ q in Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1,
     (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d71 η x₁ x₂ q.1 q.2:ℂ)) +
    (∫ q in Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1,
     (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d72 η x₁ x₂ q.1 q.2:ℂ)):=by
   rw [Qs,← ZS nz zt]
   refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) λ p _↦ ?_
   simp only [d72];push_cast;ring
  rw [h1,h2]
 have uu:(∫ q in Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1,
    (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d71 η x₁ x₂ q.1 q.2:ℂ)) =
   (2*s-2)⁻¹*(∫ v in Ioc (0:ℝ) 1,(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(d67 η v:ℂ)) +
   (2*s-1)⁻¹*(∫ v in Ioc (0:ℝ) 1,(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(d68 η x₁ x₂ v:ℂ)) +
   (2*s)⁻¹*(∫ v in Ioc (0:ℝ) 1,(v:ℂ)^(s-1)*((1-v:ℝ):ℂ)^(s-1)*(d69 η x₁ x₂ v:ℂ)):=by
  have ag:(∫ q in Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1,
     (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*(d71 η x₁ x₂ q.1 q.2:ℂ)) =
    (∫ q in Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1,
     (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*((d67 η q.2*q.1^0:ℝ):ℂ)) +
    (∫ q in Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1,
     (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*((d68 η x₁ x₂ q.2*q.1^1:ℝ):ℂ)) +
    (∫ q in Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1,
     (q.1:ℂ)^(2*s-3)*(q.2:ℂ)^(s-1)*((1-q.2:ℝ):ℂ)^(s-1)*((d69 η x₁ x₂ q.2*q.1^2:ℝ):ℂ)):=by
   have qt:IntegrableOn (λ p:ℝ × ℝ ↦
     (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1)*((d67 η p.2*p.1^0:ℝ):ℂ) +
     (p.1:ℂ)^(2*s-3)*(p.2:ℂ)^(s-1)*((1-p.2:ℝ):ℂ)^(s-1)*((d68 η x₁ x₂ p.2*p.1^1:ℝ):ℂ))
     (Ioc 0 1 ×ˢ Ioc 0 1) (volume.prod volume):=cq.add cp
   rw [Qs,← ZS cq cp,← ZS qt iu]
   refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) λ p _↦ ?_
   simp only [d71,pow_zero,mul_one,pow_one];push_cast;ring
  rw [ag,co 0 (d67 η),co 1 (d68 η x₁ x₂),co 2 (d69 η x₁ x₂)]
  simp only [cast_zero,cast_one,cast_ofNat,add_zero]
  have h1:(2*s-2+(1:ℂ))=2*s-1:=by ring
  have h2:(2*s-2+(2:ℂ))=2*s:=by ring
  rw [h1,h2]
 have kx:Complex.Gamma (s+1)=s*Complex.Gamma s:=Complex.Gamma_add_one s ba
 rw [kx,mul_pow,mul_assoc,← tsum_mul_left]
 simp_rw [oq]
 rw [jh,jl,uu]
 simp only [d62,zg,zf,ze,bs,bu]
 have q8:2*s-2≠0:=by intro h;have:=congrArg Complex.re h;simp at this;linarith
 have b41:2*s-1≠0:=by intro h;have:=congrArg Complex.re h;simp at this;linarith
 field_simp [ba,q8,b41]
 ring
theorem d4 (η x₁ x₂:ℝ)
  (hη:1 < η) (k5:0 < x₁) (i6:x₁ ≤ 1) (o8:0 < x₂) (w4:x₂ ≤ 1) :
  ∃ F:ℂ→ ℂ,
   DifferentiableOn ℂ F ({s:ℂ | -1/4 < s.re} \ {1/2,1}) ∧
   (∀ s:ℂ,1 < s.re→ F s=(Complex.Gamma (s+1))^2 *
    ∑' p:ℕ × ℕ,(((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*η) *
     (((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*η⁻¹)):ℂ)^(-s)) ∧
   F 0=((B1 x₁*B1 x₂+(η+η⁻¹)/4*(B2 x₁+B2 x₂):ℝ):ℂ) :=
 ⟨d62 η x₁ x₂,
 d17 hη k5 i6 o8 w4,
 λ _ hs↦ d40 hη k5 i6 o8 w4 hs,
 d44 η x₁ x₂ hη⟩
theorem analytic_eq_at_zero_of_eq_on_halfplane {f g:ℂ→ ℂ}
  (hf:DifferentiableOn ℂ f ({s:ℂ | -1/4 < s.re} \ {1/2,1}))
  (hg:DifferentiableOn ℂ g ({s:ℂ | -1/4 < s.re} \ {1/2,1}))
  (a9:∀ s:ℂ,1 < s.re→ f s=g s):f 0=g 0:=by
 let U₁:Set ℂ:={s:ℂ | -1/4 < s.re ∧ s.re < 1/2}
 let U₂:Set ℂ:={s:ℂ | -1/4 < s.re ∧ 0 < s.im}
 let U₃:Set ℂ:={s:ℂ | 1 < s.re}
 let U:Set ℂ:=(U₁ ∪ U₂) ∪ U₃
 have qi:IsOpen U₁ :=
  (isOpen_lt Zt Xr).inter (isOpen_lt Xr Zt)
 have qg:IsOpen U₂ :=
  (isOpen_lt Zt Xr).inter (isOpen_lt Zt continuous_im)
 have gb:IsOpen U₃:=isOpen_lt Zt Xr
 have ip:IsOpen U:=(qi.union qg).union gb
 have qj:Convex ℝ U₁:=by
  intro x hx y hy a b ha hb w2
  simp only [U₁,Set.mem_ofPred_eq,add_re,Complex.real_smul,mul_re,
   ofReal_re,ofReal_im,zero_mul,sub_zero] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ga <;> constructor <;> nlinarith
 have qh:Convex ℝ U₂:=by
  intro x hx y hy a b ha hb w2
  simp only [U₂,Set.mem_ofPred_eq,add_re,Complex.add_im,Complex.real_smul,
   mul_re,Complex.mul_im,ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ga <;> constructor <;> nlinarith
 have qf:Convex ℝ U₃:=by
  intro x hx y hy a b ha hb w2
  simp only [U₃,Set.mem_ofPred_eq,add_re,Complex.real_smul,mul_re,
   ofReal_re,ofReal_im,zero_mul,sub_zero] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ga <;> nlinarith
 have ur:IsPreconnected U:=by
  have dd:IsPreconnected (U₁ ∪ U₂) :=
   qj.isPreconnected.union'       ⟨Complex.I,by simp [U₁];norm_num,by simp [U₂];norm_num⟩
    qh.isPreconnected
  exact dd.union' ⟨(2:ℂ)+Complex.I,Or.inr (by simp [U₂];norm_num),by simp [U₃]⟩
   qf.isPreconnected
 have nt:U ⊆ {s:ℂ | -1/4 < s.re} \ {1/2,1}:=by
  intro s hs
  rcases hs with (h1 | h2) | h3
  ·
   refine ⟨h1.1,?_⟩
   simp only [Xb,Qt];push Not
   refine ⟨λ h↦ ?_,λ h↦ ?_⟩
   · have:=congrArg Complex.re h;simp at this;linarith [h1.2]
   · have:=congrArg Complex.re h;simp at this;linarith [h1.2]
  ·
   refine ⟨h2.1,?_⟩
   simp only [Xb,Qt];push Not
   refine ⟨λ h↦ ?_,λ h↦ ?_⟩
   · have:=congrArg Complex.im h;simp at this;linarith [h2.2]
   · have:=congrArg Complex.im h;simp at this;linarith [h2.2]
  ·
   have h3':1 < s.re:=h3
   refine ⟨show -1/4 < s.re by linarith,?_⟩
   simp only [Xb,Qt];push Not
   refine ⟨λ h↦ ?_,λ h↦ ?_⟩
   · have:=congrArg Complex.re h;simp at this;linarith
   · have:=congrArg Complex.re h;simp at this;linarith
 have hfA:AnalyticOnNhd ℂ f U:=(hf.mono nt).analyticOnNhd ip
 have hgA:AnalyticOnNhd ℂ g U:=(hg.mono nt).analyticOnNhd ip
 have h2:(2:ℂ)∈U:=Or.inr (by simp [U₃])
 have h0:(0:ℂ)∈U:=Or.inl (Or.inl (by simp [U₁];norm_num))
 have fh:f =ᶠ[𝓝 (2:ℂ)] g :=
  Filter.eventuallyEq_iff_exists_mem.mpr ⟨U₃,gb.mem_nhds (by simp [U₃]),λ s hs↦ a9 s hs⟩
 exact hfA.eqOn_of_preconnected_of_eventuallyEq hgA ur h2 fh h0
private noncomputable def d50 (x:ℝ) (s:ℂ):ℂ :=
 s/(s-1)-(B1 x:ℂ)+(B2 x/2:ℂ)*(s/(s+1)) +
 s*(∫ u in Ioc (0:ℝ) 1,(u:ℂ)^(s-2)*(d65 x u:ℂ)) +
 s*(∫ u in Ioi (1:ℝ),(u:ℂ)^(s-2)*(phi x u:ℂ))
private lemma d34 (x:ℝ):d50 x 0=((1/2-x:ℝ):ℂ):=by
 simp only [d50,zero_div,zero_mul,zero_sub,add_zero,B1]
 push_cast;ring
private lemma d26 (x:ℝ):Measurable (phi x):=by
 unfold phi
 exact Measurable.ite (measurableSet_eq_fun Qp Qc) Qc (by fun_prop)
private lemma d20 (x:ℝ):Measurable (d65 x):=by
 unfold d65
 exact (d26 x).sub (by fun_prop)
private lemma d6 {x:ℝ} (g7:0 < x) (k3:x ≤ 1) :
  DifferentiableOn ℂ (d50 x) ({s:ℂ | -1/4 < s.re} \ {1/2,1}):=by
 intro s₀ k4
 have c15 : -1/4 < s₀.re:=k4.1
 have tf:s₀≠1:=fun h=>k4.2 (Or.inr h)
 have gi:s₀+1≠0:=by
  intro h;have:=congrArg Complex.re h;simp at this;linarith
 have h1:DifferentiableAt ℂ (λ s:ℂ↦ s/(s-1)) s₀ :=
  differentiableAt_id.div (differentiableAt_id.sub (differentiableAt_const (1:ℂ))) (sub_ne_zero.mpr tf)
 have h2:DifferentiableAt ℂ (λ s:ℂ↦ (B2 x/2:ℂ)*(s/(s+1))) s₀ :=
  (differentiableAt_id.div (differentiableAt_id.add (differentiableAt_const (1:ℂ))) gi).const_mul _
 have zs:DifferentiableAt ℂ (λ s:ℂ↦ ∫ u in Ioc (0:ℝ) 1,(u:ℂ)^(s-2)*(d65 x u:ℂ)) s₀:=by
  set δ:ℝ:=(s₀.re+1/4)/2
  have hδ:0 < δ:=by dsimp [δ];linarith
  set α:ℝ:=s₀.re-δ
  have hα : -1/4 < α:=by dsimp [α,δ];linarith
  set C:ℝ:=6
  have bd:∀ u∈Ioc (0:ℝ) 1,|d65 x u| ≤ C*u^3:=by
   intro u hu
   have h:=d55 g7.le k3 hu.1 hu.2
   norm_num at h;exact h
  have t8:∀ s:ℂ,AEStronglyMeasurable (λ u:ℝ↦ (u:ℂ)^(s-2)*(d65 x u:ℂ))
    (volume.restrict (Ioc 0 1)):=fun s =>
   Measurable.aestronglyMeasurable ((measurable_ofReal.pow_const _).mul
    (measurable_ofReal.comp (d20 x)))
  have al:AEStronglyMeasurable
    (λ u:ℝ↦ (u:ℂ)^(s₀-2)*Complex.log (u:ℂ)*(d65 x u:ℂ))
    (volume.restrict (Ioc 0 1)) :=
   Measurable.aestronglyMeasurable (((measurable_ofReal.pow_const _).mul
    (X6.comp measurable_ofReal)).mul
    (measurable_ofReal.comp (d20 x)))
  have n2:Integrable (λ u:ℝ↦ C*(u^(α+1)*(1+|Real.log u|)))
    (volume.restrict (Ioc 0 1)) :=
   (d0 zero_lt_one le_rfl (by linarith : -1 < α+1)).const_mul C
  have gg:Integrable (λ u:ℝ↦ (u:ℂ)^(s₀-2)*(d65 x u:ℂ))
    (volume.restrict (Ioc 0 1)):=by
   refine n2.mono' (t8 s₀) ?_
   filter_upwards [Qh measurableSet_Ioc] with u hu
   rw [norm_mul,d27 hu.1,norm_real,norm_eq_abs]
   have e4:(s₀-2).re=s₀.re-2:=by simp
   rw [e4]
   have w3:u^(s₀.re-2) ≤ u^(α-2):=Qr hu.1 hu.2 (by linarith)
   have b4:u^(α-2)*u^3=u^(α+1):=by rw [← rpow_natCast u 3,← QJ hu.1];congr 1;ring
   have dn:1 ≤ 1+|Real.log u|:=by linarith [Qn (Real.log u)]
   have z7:=bd u hu
   calc
    u^(s₀.re-2)*|d65 x u|
     ≤ u^(α-2)*(C*u^3) :=
      mul_le_mul w3 z7 (Qn _) (Qg hu.1.le _)
    _=C*((u^(α-2)*u^3)*1):=by ring
    _ ≤ C*(u^(α+1)*(1+|Real.log u|)):=by rw [b4];have:0 ≤ u^(α+1):=Qg hu.1.le _;gcongr
  have jz:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
   (F':=fun s u=>(u:ℂ)^(s-2)*Complex.log (u:ℂ)*(d65 x u:ℂ))
   (Zj s₀ hδ)
   (Zc t8) gg al ?_ n2 ?_
  · exact jz.2.differentiableAt
  ·
   filter_upwards [Qh measurableSet_Ioc] with u hu s hs
   have z5:α ≤ s.re:=by
    have kg : |s.re-s₀.re| < δ:=by
     calc
      |s.re-s₀.re|=|(s-s₀).re|:=by simp
      _ ≤ ‖s-s₀‖:=Q7 _
      _ < δ:=by simpa [Complex.dist_eq] using Metric.mem_ball.mp hs
    linarith [(X2.mp kg).1]
   rw [norm_mul,norm_mul,d27 hu.1,norm_real,norm_eq_abs,
     ← Complex.ofReal_log hu.1.le,norm_real,norm_eq_abs]
   have e4:(s-2).re=s.re-2:=by simp
   rw [e4]
   have w3:u^(s.re-2) ≤ u^(α-2):=Qr hu.1 hu.2 (by linarith)
   have b4:u^(α-2)*u^3=u^(α+1):=by rw [← rpow_natCast u 3,← QJ hu.1];congr 1;ring
   have z7:=bd u hu
   have ey : |Real.log u| ≤ 1+|Real.log u|:=by linarith
   calc
    u^(s.re-2)*|Real.log u| * |d65 x u|
     ≤ u^(α-2)*(1+|Real.log u|)*(C*u^3):=by
      have:0 ≤ u^(α-2):=Qg hu.1.le _
      have:0 ≤ |Real.log u|:=Qn _
      have:0 ≤ |d65 x u|:=Qn _
      gcongr
    _=C*((u^(α-2)*u^3)*(1+|Real.log u|)):=by ring
    _=C*(u^(α+1)*(1+|Real.log u|)):=by rw [b4]
  ·
   filter_upwards [Qh measurableSet_Ioc] with u hu s _
   have h9:(u:ℂ)≠0:=ofReal_ne_zero.mpr hu.1.ne'
   have p9:HasDerivAt (λ z:ℂ↦ (u:ℂ)^(z-2)) ((u:ℂ)^(s-2)*Complex.log (u:ℂ)) s:=by simpa using ((hasDerivAt_id s).sub (hasDerivAt_const s (2:ℂ))).const_cpow (Or.inl h9)
   exact p9.mul_const (d65 x u:ℂ)
 have hI2:DifferentiableAt ℂ (λ s:ℂ↦ ∫ u in Ioi (1:ℝ),(u:ℂ)^(s-2)*(phi x u:ℂ)) s₀:=by
  set δ:ℝ:=1
  have hδ:0 < δ:=zero_lt_one
  set M:ℝ:=s₀.re+1
  have en:∀ u∈Ioi (1:ℝ),|phi x u| ≤ 2*u*Real.exp (-x*u):=by
   intro u hu
   have a0:0 < u:=lt_trans zero_lt_one hu
   have h1e:(1:ℝ)/2 ≤ 1-Real.exp (-u):=by
    have h:=d30 a0.le
    have yd:(1:ℝ)/2 ≤ u/(1+u):=by rw [div_le_div_iff₀ (by norm_num) (by linarith)];linarith [hu.out]
    linarith
   simp only [phi,a0.ne',↓reduceIte]
   rw [Qe (div_pos (mul_pos a0 (Qu _)) (d28 a0))]
   rw [div_le_iff₀ (d28 a0)]
   nlinarith [mul_pos a0 (Qu (-x*u))]
  have t8:∀ s:ℂ,AEStronglyMeasurable (λ u:ℝ↦ (u:ℂ)^(s-2)*(phi x u:ℂ))
    (volume.restrict (Ioi 1)):=fun s =>
   Measurable.aestronglyMeasurable ((measurable_ofReal.pow_const _).mul
    (measurable_ofReal.comp (d26 x)))
  have al:AEStronglyMeasurable
    (λ u:ℝ↦ (u:ℂ)^(s₀-2)*Complex.log (u:ℂ)*(phi x u:ℂ))
    (volume.restrict (Ioi 1)) :=
   Measurable.aestronglyMeasurable (((measurable_ofReal.pow_const _).mul
    (X6.comp measurable_ofReal)).mul
    (measurable_ofReal.comp (d26 x)))
  have n2:Integrable (λ u:ℝ↦ 2*(u^(M-1)*(1+|Real.log u|)*Real.exp (-x*u)))
    (volume.restrict (Ioi 1)) :=
   (d2 (M:=M-1) g7).const_mul 2
  have gg:Integrable (λ u:ℝ↦ (u:ℂ)^(s₀-2)*(phi x u:ℂ))
    (volume.restrict (Ioi 1)):=by
   refine n2.mono' (t8 s₀) ?_
   filter_upwards [Qh measurableSet_Ioi] with u hu
   have a0:0 < u:=lt_trans zero_lt_one hu
   rw [norm_mul,d27 a0,norm_real,norm_eq_abs]
   have e4:(s₀-2).re=s₀.re-2:=by simp
   rw [e4]
   have w3:u^(s₀.re-2) ≤ u^(M-2):=Qy hu.out.le (by dsimp [M];linarith)
   have b4:u^(M-2)*u=u^(M-1):=by
    conv_lhs=>rhs;rw [← X7 u]
    rw [← QJ a0];congr 1;ring
   have dn:1 ≤ 1+|Real.log u|:=by linarith [Qn (Real.log u)]
   have rm:=en u hu
   calc
    u^(s₀.re-2)*|phi x u|
     ≤ u^(M-2)*(2*u*Real.exp (-x*u)) :=
      mul_le_mul w3 rm (Qn _) (Qg a0.le _)
    _=2*((u^(M-2)*u)*1*Real.exp (-x*u)):=by ring
    _ ≤ 2*(u^(M-1)*(1+|Real.log u|)*Real.exp (-x*u)):=by
      rw [b4];have:0 ≤ u^(M-1):=Qg a0.le _
      have:0 ≤ Real.exp (-x*u):=(Qu _).le;gcongr
  have jz:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
   (F':=fun s u=>(u:ℂ)^(s-2)*Complex.log (u:ℂ)*(phi x u:ℂ))
   (Zj s₀ hδ)
   (Zc t8) gg al ?_ n2 ?_
  · exact jz.2.differentiableAt
  ·
   filter_upwards [Qh measurableSet_Ioi] with u hu s hs
   have a0:0 < u:=lt_trans zero_lt_one hu
   have z5:s.re ≤ M:=by
    have kg : |s.re-s₀.re| < δ:=by
     calc
      |s.re-s₀.re|=|(s-s₀).re|:=by simp
      _ ≤ ‖s-s₀‖:=Q7 _
      _ < δ:=by simpa [Complex.dist_eq] using Metric.mem_ball.mp hs
    linarith [(X2.mp kg).2]
   rw [norm_mul,norm_mul,d27 a0,norm_real,norm_eq_abs,
     ← Complex.ofReal_log a0.le,norm_real,norm_eq_abs]
   have e4:(s-2).re=s.re-2:=by simp
   rw [e4]
   have w3:u^(s.re-2) ≤ u^(M-2):=Qy hu.out.le (by linarith)
   have b4:u^(M-2)*u=u^(M-1):=by
    conv_lhs=>rhs;rw [← X7 u]
    rw [← QJ a0];congr 1;ring
   have rm:=en u hu
   have ey : |Real.log u| ≤ 1+|Real.log u|:=by linarith
   calc
    u^(s.re-2)*|Real.log u| * |phi x u|
     ≤ u^(M-2)*(1+|Real.log u|)*(2*u*Real.exp (-x*u)):=by
      have:0 ≤ u^(M-2):=Qg a0.le _
      have:0 ≤ |Real.log u|:=Qn _
      have:0 ≤ |phi x u|:=Qn _
      gcongr
    _=2*((u^(M-2)*u)*(1+|Real.log u|)*Real.exp (-x*u)):=by ring
    _=2*(u^(M-1)*(1+|Real.log u|)*Real.exp (-x*u)):=by rw [b4]
  ·
   filter_upwards [Qh measurableSet_Ioi] with u hu s _
   have a0:0 < u:=lt_trans zero_lt_one hu
   have h9:(u:ℂ)≠0:=ofReal_ne_zero.mpr a0.ne'
   have p9:HasDerivAt (λ z:ℂ↦ (u:ℂ)^(z-2)) ((u:ℂ)^(s-2)*Complex.log (u:ℂ)) s:=by simpa using ((hasDerivAt_id s).sub (hasDerivAt_const s (2:ℂ))).const_cpow (Or.inl h9)
   exact p9.mul_const (phi x u:ℂ)
 exact ((((h1.sub (differentiableAt_const _)).add h2).add (differentiableAt_id.mul zs)).add
  (differentiableAt_id.mul hI2)).differentiableWithinAt
private lemma d1 {x:ℝ} (g7:0 < x) (k3:x ≤ 1)
  {s:ℂ} (hs:1 < s.re) :
  d50 x s=Complex.Gamma (s+1)*HurwitzZeta.hurwitzZeta (x:UnitAddCircle) s:=by
 have n7:0 < s.re:=by linarith
 have ba:s≠0:=fun h=>by subst h;simp at hs;linarith
 have b55:=HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ⟨g7.le,k3⟩ hs
 rw [← b55.tsum_eq]
 have k0:∀ m:ℕ,
   Complex.Gamma s*(1/((m:ℂ)+(x:ℂ))^s) =
    ∫ u in Ioi (0:ℝ),Complex.exp (-(((m:ℝ)+x)*u:ℝ))*(u:ℂ)^(s-1):=by
  intro m
  have hm:0 < (m:ℝ)+x:=by positivity
  rw [← d33 hm n7]
  congr 1
  rw [one_div,← cpow_neg,ofReal_add,ofReal_natCast]
 have zu:Complex.Gamma (s+1)=s*Complex.Gamma s:=Complex.Gamma_add_one s ba
 rw [zu,mul_assoc,← tsum_mul_left]
 simp_rw [k0]
 have x3:IntegrableOn (λ u:ℝ↦ (u:ℂ)^(s-2)*(phi x u:ℂ)) (Ioc 0 1) volume:=by
  have j6:IntegrableOn (λ u:ℝ↦ 2*u^(s.re-2)) (Ioc 0 1) volume :=
   ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re-2))).const_mul 2
  refine j6.mono' (Measurable.aestronglyMeasurable ((measurable_ofReal.pow_const _).mul
   (measurable_ofReal.comp (d26 x)))) ?_
  filter_upwards [Qh measurableSet_Ioc] with u hu
  rw [norm_mul,d27 hu.1,norm_real,norm_eq_abs]
  have e4:(s-2).re=s.re-2:=by simp
  rw [e4]
  have hb:=d43 g7.le k3 hu.1 hu.2
  have r9:0 ≤ u^(s.re-2):=Qg hu.1.le _
  calc
   u^(s.re-2)*|phi x u| ≤ u^(s.re-2)*(1+1):=Qo hb r9
   _=2*u^(s.re-2):=by ring
 have x2:IntegrableOn (λ u:ℝ↦ (u:ℂ)^(s-2)*(phi x u:ℂ)) (Ioi 1) volume:=by
  have j6:IntegrableOn (λ u:ℝ↦ 2*(u^(s.re-1)*(1+|Real.log u|)*Real.exp (-x*u)))
    (Ioi 1) volume:=(d2 (M:=s.re-1) g7).const_mul 2
  refine j6.mono' (Measurable.aestronglyMeasurable ((measurable_ofReal.pow_const _).mul
   (measurable_ofReal.comp (d26 x)))) ?_
  filter_upwards [Qh measurableSet_Ioi] with u hu
  have a0:0 < u:=lt_trans zero_lt_one hu
  rw [norm_mul,d27 a0,norm_real,norm_eq_abs]
  have e4:(s-2).re=s.re-2:=by simp
  rw [e4]
  have h1e:(1:ℝ)/2 ≤ 1-Real.exp (-u):=by
   have h:=d30 a0.le
   have yd:(1:ℝ)/2 ≤ u/(1+u):=by rw [div_le_div_iff₀ (by norm_num) (by linarith)];linarith [hu.out]
   linarith
  have rm : |phi x u| ≤ 2*u*Real.exp (-x*u):=by
   simp only [phi,a0.ne',↓reduceIte]
   rw [Qe (div_pos (mul_pos a0 (Qu _)) (d28 a0))]
   rw [div_le_iff₀ (d28 a0)]
   nlinarith [mul_pos a0 (Qu (-x*u))]
  have b4:u^(s.re-2)*u=u^(s.re-1):=by
   conv_lhs=>rhs;rw [← X7 u]
   rw [← QJ a0];congr 1;ring
  have dn:1 ≤ 1+|Real.log u|:=by linarith [Qn (Real.log u)]
  calc
   u^(s.re-2)*|phi x u|
    ≤ u^(s.re-2)*(2*u*Real.exp (-x*u)) :=
     Qo rm (Qg a0.le _)
   _=2*((u^(s.re-2)*u)*1*Real.exp (-x*u)):=by ring
   _ ≤ 2*(u^(s.re-1)*(1+|Real.log u|)*Real.exp (-x*u)):=by
     rw [b4];have:0 ≤ u^(s.re-1):=Qg a0.le _
     have:0 ≤ Real.exp (-x*u):=(Qu _).le;gcongr
 have el:IntegrableOn (λ u:ℝ↦ (u:ℂ)^(s-2)*(phi x u:ℂ)) (Ioi 0) volume:=by rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,integrableOn_union];exact ⟨x3,x2⟩
 have au:(∑' m:ℕ,∫ u in Ioi (0:ℝ),Complex.exp (-(((m:ℝ)+x)*u:ℝ))*(u:ℂ)^(s-1)) =
   ∫ u in Ioi (0:ℝ),(u:ℂ)^(s-2)*(phi x u:ℂ):=by
  have cb:∀ u∈Ioi (0:ℝ),
    (∑' m:ℕ,Complex.exp (-(((m:ℝ)+x)*u:ℝ))*(u:ℂ)^(s-1)) =
     (u:ℂ)^(s-2)*(phi x u:ℂ):=by
   intro u hu
   have a0:0 < u:=hu
   have a47:(∑' m:ℕ,Complex.exp (-(((m:ℝ)+x)*u:ℝ))) =
     ((Real.exp (-x*u)/(1-Real.exp (-u)):ℝ):ℂ):=by
    have xc:(λ m:ℕ↦ Complex.exp (-(((m:ℝ)+x)*u:ℝ))) =
      λ m:ℕ↦ ((Real.exp (-(x*u+(m:ℝ)*u)):ℝ):ℂ):=by
     funext m;rw [Complex.ofReal_exp,ofReal_neg];congr 2;push_cast;ring
    rw [xc,← Complex.ofReal_tsum,d49 a0]
    congr 2;ring
   rw [tsum_mul_right,a47]
   simp only [phi,a0.ne',↓reduceIte]
   have h9:(u:ℂ)≠0:=ofReal_ne_zero.mpr a0.ne'
   have b4:(u:ℂ)^(s-2)*(u:ℂ)=(u:ℂ)^(s-1):=by
    conv_lhs=>rhs;rw [← cpow_one (u:ℂ)]
    rw [← ZK _ _ h9];congr 1;ring
   rw [ofReal_div,ofReal_div,ofReal_mul]
   calc
    ((Real.exp (-x*u):ℝ):ℂ)/((1-Real.exp (-u):ℝ):ℂ)*(u:ℂ)^(s-1)
     = ((Real.exp (-x*u):ℝ):ℂ)/((1-Real.exp (-u):ℝ):ℂ)*((u:ℂ)^(s-2)*(u:ℂ)):=by rw [b4]
    _=(u:ℂ)^(s-2)*((u:ℂ)*((Real.exp (-x*u):ℝ):ℂ)/((1-Real.exp (-u):ℝ):ℂ)):=by ring
  have ht:=Xq (μ:=volume.restrict (Ioi (0:ℝ)))
   (f:=fun (m:ℕ) (u:ℝ)=>Complex.exp (-(((m:ℝ)+x)*u:ℝ))*(u:ℂ)^(s-1))
   (λ   m↦ Measurable.aestronglyMeasurable
    ((QK.measurable.comp
     ((measurable_ofReal.comp (Qc.mul Qp)).neg)).mul
     (measurable_ofReal.pow_const _))) ?_
  · rw [← ht];exact setIntegral_congr_fun measurableSet_Ioi cb
  ·
   rw [← lintegral_tsum (f:=fun (m:ℕ) (u:ℝ) =>
     ‖Complex.exp (-(((m:ℝ)+x)*u:ℝ))*(u:ℂ)^(s-1)‖ₑ)
    (λ   m↦ (Measurable.enorm
     ((QK.measurable.comp
      ((measurable_ofReal.comp (Qc.mul Qp)).neg)).mul
      (measurable_ofReal.pow_const _))).aemeasurable)]
   refine ne_of_lt (lt_of_le_of_lt ?_ el.2)
   refine lintegral_mono_ae ?_
   filter_upwards [Qh measurableSet_Ioi] with u hu
   have a0:0 < u:=hu
   have eo:∀ m:ℕ,‖Complex.exp (-(((m:ℝ)+x)*u:ℝ))*(u:ℂ)^(s-1)‖ₑ =
     ‖(u:ℂ)^(s-1)‖ₑ*ENNReal.ofReal (Real.exp (-(x*u+(m:ℝ)*u))):=by
    intro m
    rw [enorm_mul,mul_comm];congr 1
    rw [← ofReal_norm,norm_exp]
    congr 2;simp;ring
   simp_rw [eo]
   rw [X8]
   have h1:Summable (λ m:ℕ↦ Real.exp (-(x*u+(m:ℝ)*u))):=by
    have:(λ m:ℕ↦ Real.exp (-(x*u+(m:ℝ)*u))) =
      λ m:ℕ↦ Real.exp (-(x*u))*(Real.exp (-u))^m:=by
     funext m;rw [← Zl,← QS];congr 1;ring
    rw [this]
    exact (QI (Qu _).le
     (QW.mpr (Zy.mpr a0))).mul_left _
   rw [← ENNReal.ofReal_tsum_of_nonneg (λ _↦ (Qu _).le) h1,d49 a0]
   rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg _)]
   apply le_of_eq;congr 1
   have tq:0 ≤ phi x u:=by
    simp only [phi,a0.ne',↓reduceIte]
    exact Z5 (Qk a0.le (Qu _).le) (d28 a0).le
   rw [norm_mul,d27 a0,d27 a0,
     norm_real,norm_eq_abs,Qf tq]
   simp only [phi,a0.ne',↓reduceIte]
   have h7:(s-1).re=s.re-1:=by simp
   have k8:(s-2).re=s.re-2:=by simp
   rw [h7,k8]
   have b4:u^(s.re-2)*u=u^(s.re-1):=by
    conv_lhs=>rhs;rw [← X7 u]
    rw [← QJ a0];congr 1;ring
   have he : -(x*u)=-x*u:=by ring
   rw [he,← b4];ring
 rw [au]
 have bk:Disjoint (Ioc (0:ℝ) 1) (Ioi (1:ℝ)):=by rw [Xj];intro u ⟨h1,h2⟩;linarith [h1.2,h2.out]
 have c6:(∫ u in Ioi (0:ℝ),(u:ℂ)^(s-2)*(phi x u:ℂ)) =
   (∫ u in Ioc (0:ℝ) 1,(u:ℂ)^(s-2)*(phi x u:ℂ)) +
   (∫ u in Ioi (1:ℝ),(u:ℂ)^(s-2)*(phi x u:ℂ)):=by
  rw [← setIntegral_union bk measurableSet_Ioi x3 x2,Ioc_union_Ioi_eq_Ioi zero_le_one]
 rw [c6]
 have be:IntegrableOn (λ u:ℝ↦ (u:ℂ)^(s-2)) (Ioc 0 1) volume:=by
  have j6:IntegrableOn (λ u:ℝ↦ u^(s.re-2)) (Ioc 0 1) volume :=
   (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re-2))
  refine j6.mono' (Measurable.aestronglyMeasurable (measurable_ofReal.pow_const _)) ?_
  filter_upwards [Qh measurableSet_Ioc] with u hu
  rw [d27 hu.1];simp
 have es:IntegrableOn (λ u:ℝ↦ -(B1 x:ℂ)*(u:ℂ)^(s-1)) (Ioc 0 1) volume:=by
  have j6:IntegrableOn (λ u:ℝ↦ u^(s.re-1)) (Ioc 0 1) volume :=
   (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re-1))
  refine (j6.mono' (Measurable.aestronglyMeasurable (measurable_ofReal.pow_const _)) ?_).const_mul _
  filter_upwards [Qh measurableSet_Ioc] with u hu
  rw [d27 hu.1];simp
 have m5:IntegrableOn (λ u:ℝ↦ (B2 x/2:ℂ)*(u:ℂ)^s) (Ioc 0 1) volume:=by
  have j6:IntegrableOn (λ u:ℝ↦ u^s.re) (Ioc 0 1) volume :=
   (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re))
  refine (j6.mono' (Measurable.aestronglyMeasurable (measurable_ofReal.pow_const _)) ?_).const_mul _
  filter_upwards [Qh measurableSet_Ioc] with u hu
  rw [d27 hu.1]
 have ox:IntegrableOn (λ u:ℝ↦ (u:ℂ)^(s-2)*(d65 x u:ℂ)) (Ioc 0 1) volume:=by
  have j6:IntegrableOn (λ u:ℝ↦ 6*u^(s.re+1)) (Ioc 0 1) volume :=
   ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re+1))).const_mul 6
  refine j6.mono' (Measurable.aestronglyMeasurable ((measurable_ofReal.pow_const _).mul
   (measurable_ofReal.comp (d20 x)))) ?_
  filter_upwards [Qh measurableSet_Ioc] with u hu
  rw [norm_mul,d27 hu.1,norm_real,norm_eq_abs]
  have e4:(s-2).re=s.re-2:=by simp
  rw [e4]
  have z7:=d55 g7.le k3 hu.1 hu.2
  norm_num at z7
  have b4:u^(s.re-2)*u^3=u^(s.re+1):=by rw [← rpow_natCast u 3,← QJ hu.1];congr 1;ring
  calc
   u^(s.re-2)*|d65 x u| ≤ u^(s.re-2)*(6*u^3) :=
     Qo z7 (Qg hu.1.le _)
   _=6*(u^(s.re-2)*u^3):=by ring
   _=6*u^(s.re+1):=by rw [b4]
 have va:(∫ u in Ioc (0:ℝ) 1,(u:ℂ)^(s-2)*(phi x u:ℂ)) =
   (s-1)⁻¹-(B1 x:ℂ)*s⁻¹+(B2 x/2:ℂ)*(s+1)⁻¹ +
   ∫ u in Ioc (0:ℝ) 1,(u:ℂ)^(s-2)*(d65 x u:ℂ):=by
  have h01:IntegrableOn (λ u:ℝ↦ (u:ℂ)^(s-2)+-(B1 x:ℂ)*(u:ℂ)^(s-1)) (Ioc 0 1) volume :=
   be.add es
  have b87:IntegrableOn (λ u:ℝ↦ ((u:ℂ)^(s-2)+-(B1 x:ℂ)*(u:ℂ)^(s-1)) +
    (B2 x/2:ℂ)*(u:ℂ)^s) (Ioc 0 1) volume:=h01.add m5
  have x6:(∫ u in Ioc (0:ℝ) 1,(u:ℂ)^(s-2)*(phi x u:ℂ)) =
    ∫ u in Ioc (0:ℝ) 1,(((u:ℂ)^(s-2)+-(B1 x:ℂ)*(u:ℂ)^(s-1)) +
     (B2 x/2:ℂ)*(u:ℂ)^s)+(u:ℂ)^(s-2)*(d65 x u:ℂ):=by
   refine setIntegral_congr_fun measurableSet_Ioc λ u hu↦ ?_
   have h9:(u:ℂ)≠0:=ofReal_ne_zero.mpr hu.1.ne'
   have b39:(u:ℂ)^(s-2)*(u:ℂ)=(u:ℂ)^(s-1):=by
    conv_lhs=>rhs;rw [← cpow_one (u:ℂ)]
    rw [← ZK _ _ h9];congr 1;ring
   have b38:(u:ℂ)^(s-2)*((u:ℂ)^2)=(u:ℂ)^s:=by rw [← cpow_natCast (u:ℂ) 2,← ZK _ _ h9];congr 1;norm_num
   have tr:phi x u=(1-B1 x*u+B2 x/2*u^2)+d65 x u:=by simp only [d65];ring
   rw [tr];push_cast
   calc
    (u:ℂ)^(s-2)*(1-(B1 x:ℂ)*(u:ℂ)+(B2 x:ℂ)/2*(u:ℂ)^2+(d65 x u:ℂ))
     = (u:ℂ)^(s-2)+-(B1 x:ℂ)*((u:ℂ)^(s-2)*(u:ℂ)) +
      (B2 x:ℂ)/2*((u:ℂ)^(s-2)*(u:ℂ)^2)+(u:ℂ)^(s-2)*(d65 x u:ℂ):=by ring
    _=(((u:ℂ)^(s-2)+-(B1 x:ℂ)*(u:ℂ)^(s-1)) +
      (B2 x/2:ℂ)*(u:ℂ)^s)+(u:ℂ)^(s-2)*(d65 x u:ℂ):=by rw [b39,b38]
  rw [x6,ZS b87 ox,ZS h01 m5,ZS be es,
    integral_const_mul,integral_const_mul,
    d25 (by simp;linarith : -1 < (s-2).re),
    d25 (by simp;linarith : -1 < (s-1).re),
    d25 (by linarith : -1 < s.re)]
  have ha:s-2+1=s-1:=by ring
  have hb:s-1+1=s:=by ring
  rw [ha,hb];ring
 rw [va]
 simp only [d50]
 have ct:s-1≠0:=by intro h;have:=congrArg Complex.re h;simp at this;linarith
 have b25:s+1≠0:=by intro h;have:=congrArg Complex.re h;simp at this;linarith
 field_simp [ba,ct,b25]
theorem d21 {x:ℝ} (g7:0 < x) (k3:x ≤ 1) :
  HurwitzZeta.hurwitzZeta (x:UnitAddCircle) 0=((1/2-x:ℝ):ℂ):=by
 have a9:=analytic_eq_at_zero_of_eq_on_halfplane
  (f:=d50 x)
  (g:=fun s=>Complex.Gamma (s+1)*HurwitzZeta.hurwitzZeta (x:UnitAddCircle) s)
  (d6 g7 k3)
  (λ   s hs↦ by
   have z5 : -1/4 < s.re:=hs.1
   have hG:DifferentiableAt ℂ (λ z↦ Complex.Gamma (z+1)) s :=
    (Complex.differentiableAt_Gamma (s+1) (λ m↦ by
     intro h;have:=congrArg Complex.re h;simp at this
     linarith [z5,QU (α:=ℝ) m])).comp s
     (differentiableAt_id.add (differentiableAt_const (1:ℂ)))
   have hH:DifferentiableAt ℂ (HurwitzZeta.hurwitzZeta (x:UnitAddCircle)) s :=
    HurwitzZeta.differentiableAt_hurwitzZeta _ (λ h↦ hs.2 (Or.inr h))
   exact (hG.mul hH).differentiableWithinAt)
  (λ s hs↦ d1 g7 k3 hs)
 rw [d34,zero_add,Complex.Gamma_one,one_mul] at a9
 exact a9.symm
theorem LFunction_apply_zero_of_ne_one {N:ℕ} [NeZero N] (χ:DirichletCharacter ℂ N) (hχ:χ≠1) :
  DirichletCharacter.LFunction χ 0=-(1/(N:ℂ))*∑ a∈Finset.range N,(a:ℂ)*χ a:=by
 have kv:0 < N:=NeZero.pos N
 have e21:(N:ℂ)≠0:=Zg.mpr (NeZero.ne N)
 have hN1:N≠1:=by
  intro h;subst h;exact hχ (Subsingleton.elim _ _)
 have h0:χ 0=0:=χ.map_zero' hN1
 change ZMod.LFunction (λ j↦ χ j) 0=_
 rw [ZMod.LFunction,neg_zero,cpow_zero,one_mul]
 have k0:∀ j:ZMod N,
   χ j*HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) 0 =
    χ j*((1/2:ℂ)-(j.val:ℂ)/(N:ℂ)):=by
  intro j
  by_cases hj:j=0
  · simp [hj,h0]
  ·
   have a45:0 < j.val:=Z6 (λ h↦ hj ((val_eq_zero j).mp h))
   have xt:j.val < N:=val_lt j
   have g7:0 < (j.val:ℝ)/(N:ℝ):=div_pos (ZP.mpr a45) (ZP.mpr kv)
   have k3:(j.val:ℝ)/(N:ℝ) ≤ 1:=(ZX (ZP.mpr kv)).mpr (cast_le.mpr xt.le)
   rw [ZMod.toAddCircle_apply,d21 g7 k3]
   push_cast;ring
 simp_rw [k0]
 have w8 : ∑ j:ZMod N,χ j=0:=by
  have h:=MulChar.sum_eq_zero_of_ne_one hχ
  simpa using h
 calc
  ∑ j:ZMod N,χ j*(1/2-(j.val:ℂ)/(N:ℂ))
   = (1/2:ℂ)*(∑ j:ZMod N,χ j)-(1/(N:ℂ))*(∑ j:ZMod N,(j.val:ℂ)*χ j):=by
    simp only [mul_sub,sum_sub_distrib,mul_sum]
    congr 1 <;> refine Qb rfl λ j _↦ by ring
  _=-(1/(N:ℂ))*(∑ j:ZMod N,(j.val:ℂ)*χ j):=by rw [w8,mul_zero,zero_sub,neg_mul]
  _=-(1/(N:ℂ))*∑ a∈Finset.range N,(a:ℂ)*χ a:=by
    congr 1
    refine Finset.sum_nbij' (λ j:ZMod N↦ j.val) (λ a:ℕ↦ (a:ZMod N))
     (λ j _↦ Qa.mpr (val_lt j))
     (λ _ _↦ ZN _)
     (λ j _↦ ZMod.natCast_zmod_val j)
     (λ a ha↦ val_natCast_of_lt (Qa.mp ha))
     (λ j _↦ by rw [ZMod.natCast_zmod_val])
theorem shintani_cone_continuation_unified (η x₁ x₂:ℝ)
  (hη:1 < η) (k5:0 < x₁) (i6:x₁ ≤ 1) (o8:0 ≤ x₂) (w4:x₂ ≤ 1) :
  ∃ F:ℂ→ ℂ,
   DifferentiableOn ℂ F ({s:ℂ | -1/4 < s.re} \ {1/2,1}) ∧
   (∀ s:ℂ,1 < s.re→ F s=(Complex.Gamma (s+1))^2 *
    ∑' p:ℕ × ℕ,(((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*η) *
     (((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*η⁻¹)):ℂ)^(-s)) ∧
   F 0=((B1 x₁*B1 x₂+(η+η⁻¹)/4*(B2 x₁+B2 x₂):ℝ):ℂ):=by
 rcases eq_or_lt_of_le o8 with rfl | vq
 ·
  obtain ⟨F₁,qw,qv,qu⟩ :=
   d4 η x₁ 1 hη k5 i6 zero_lt_one le_rfl
  refine ⟨λ s↦ (Complex.Gamma (s+1))^2*HurwitzZeta.hurwitzZeta (x₁:UnitAddCircle) (2*s)+F₁ s,
   ?_,?_,?_⟩
  ·
   intro s hs
   have z5 : -1/4 < s.re:=hs.1
   have hG:DifferentiableAt ℂ (λ z↦ (Complex.Gamma (z+1))^2) s :=
    ((Complex.differentiableAt_Gamma (s+1) (λ m↦ by
     intro h;have:=congrArg Complex.re h;simp at this
     linarith [z5,QU (α:=ℝ) m])).comp s
     (differentiableAt_id.add (differentiableAt_const (1:ℂ)))).pow 2
   have vh:2*s≠1:=by
    intro h;apply hs.2;left
    calc
     s=(2*s)/2:=by ring
     _=1/2:=by rw [h]
   have hH:DifferentiableAt ℂ (λ z↦ HurwitzZeta.hurwitzZeta (x₁:UnitAddCircle) (2*z)) s :=
    (HurwitzZeta.differentiableAt_hurwitzZeta _ vh).comp s
     ((differentiableAt_const (2:ℂ)).mul differentiableAt_id)
   exact ((hG.mul hH).differentiableWithinAt).add (qw s hs)
  ·
   intro s hs
   dsimp only
   have h2s:1 < (2*s).re:=by simp;linarith
   have sa:=HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ⟨k5.le,i6⟩ h2s
   have mi:∀ m:ℕ,
     1/((m:ℂ)+(x₁:ℂ))^(2*s) =
      (((((m:ℝ)+x₁)+((0:ℕ)+(0:ℝ))*η) *
       (((m:ℝ)+x₁)+((0:ℕ)+(0:ℝ))*η⁻¹)):ℂ)^(-s):=by
    intro m
    have f5:0 < (m:ℝ)+x₁:=by positivity
    have a38:(((m:ℝ)+x₁:ℝ):ℂ)≠0:=ofReal_ne_zero.mpr f5.ne'
    have a23:(((((m:ℝ)+x₁)+((0:ℕ)+(0:ℝ))*η) *
      (((m:ℝ)+x₁)+((0:ℕ)+(0:ℝ))*η⁻¹)):ℂ) =
      ((((m:ℝ)+x₁)*((m:ℝ)+x₁):ℝ):ℂ):=by
     push_cast;ring
    rw [a23,ofReal_mul,Complex.mul_cpow_ofReal_nonneg f5.le f5.le,
      ← ZK _ _ a38,one_div,← cpow_neg,
      ofReal_add,ofReal_natCast]
    congr 1;ring
   have vy:HurwitzZeta.hurwitzZeta (x₁:UnitAddCircle) (2*s) =
     ∑' m:ℕ,(((((m:ℝ)+x₁)+((0:ℕ)+(0:ℝ))*η) *
      (((m:ℝ)+x₁)+((0:ℕ)+(0:ℝ))*η⁻¹)):ℂ)^(-s):=by
    rw [← sa.tsum_eq];simp_rw [mi]
   rw [qv s hs,vy,← mul_add]
   congr 1
   let g:ℕ × ℕ→ ℂ:=fun p =>
    (((((p.1:ℝ)+x₁)+((p.2:ℝ)+0)*η)*(((p.1:ℝ)+x₁)+((p.2:ℝ)+0)*η⁻¹)):ℂ)^(-s)
   have wh:Summable (λ p:ℕ × ℕ↦ g (p.1,p.2+1)):=by
    have j6:Summable (λ p:ℕ × ℕ↦ (((p.1:ℝ)+x₁)^(-s.re))*(((p.2:ℝ)+1)*η⁻¹)^(-s.re)):=by
     have ct:Summable (λ m:ℕ↦ ((m:ℝ)+x₁)^(-s.re)):=by
      have h:=(HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ⟨k5.le,i6⟩ hs).summable.norm
      refine h.congr λ m↦ ?_
      have f5:0 < (m:ℝ)+x₁:=by positivity
      rw [norm_div,norm_one,one_div,← ofReal_natCast,← ofReal_add,
        d27 f5,← QL f5.le]
     have wn:Summable (λ n:ℕ↦ (((n:ℝ)+1)*η⁻¹)^(-s.re)):=by
      have h:=(HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a:=1) ⟨zero_le_one,le_rfl⟩ hs).summable.norm
      have h':Summable (λ n:ℕ↦ ((n:ℝ)+1)^(-s.re)):=h.congr λ n↦ by
       have v9:0 < (n:ℝ)+1:=by positivity
       rw [norm_div,norm_one,one_div]
       have e0:((n:ℂ)+((1:ℝ):ℂ))=(((n:ℝ)+1:ℝ):ℂ):=by push_cast;rfl
       rw [e0,d27 v9,← QL v9.le]
      have b3:=h'.mul_right ((η⁻¹)^(-s.re))
      refine b3.congr λ n↦ ?_
      rw [ZV (by positivity) (by positivity)]
     exact ZI ct wn (λ _↦ Qg (by positivity) _)
      (λ _↦ Qg (by positivity) _)
    refine Summable.of_norm_bounded j6 λ ⟨m,n⟩↦ ?_
    have hA:0 < (m:ℝ)+x₁+((n+1:ℕ)+(0:ℝ))*η:=by positivity
    have hB:0 < (m:ℝ)+x₁+((n+1:ℕ)+(0:ℝ))*η⁻¹:=by positivity
    have b0:0 < ((m:ℝ)+x₁+((n+1:ℕ)+(0:ℝ))*η) *
      ((m:ℝ)+x₁+((n+1:ℕ)+(0:ℝ))*η⁻¹):=mul_pos hA hB
    have e0:g (m,n+1) =
      ((((m:ℝ)+x₁+((n+1:ℕ)+(0:ℝ))*η) *
       ((m:ℝ)+x₁+((n+1:ℕ)+(0:ℝ))*η⁻¹):ℝ):ℂ)^(-s):=by
     simp only [g];push_cast;rfl
    rw [e0,d27 b0,neg_re]
    rw [QL b0.le,QL (by positivity),QL (by positivity),
      ← mul_inv,inv_le_inv₀ (QC b0 _)
       (mul_pos (QC (by positivity) _) (QC (by positivity) _))]
    rw [← ZV (by positivity) (by positivity)]
    refine Zh (by positivity) ?_ (by linarith)
    have h1:(m:ℝ)+x₁ ≤ (m:ℝ)+x₁+((n+1:ℕ)+(0:ℝ))*η:=by
     have:0 ≤ (((n+1:ℕ):ℝ)+0)*η:=by positivity
     linarith
    have h2:((n:ℝ)+1)*η⁻¹ ≤ (m:ℝ)+x₁+((n+1:ℕ)+(0:ℝ))*η⁻¹:=by
     push_cast;linarith
    exact mul_le_mul h1 h2 (by positivity) hA.le
   have wi:Summable (λ m:ℕ↦ g (m,0)):=by
    refine sa.summable.congr λ m↦ ?_
    have h:=mi m
    simpa only [g,cast_zero,ofReal_zero] using h
   let g0:ℕ × ℕ→ ℂ:=fun p=>if p.2=0 then g p else 0
   let g1:ℕ × ℕ→ ℂ:=fun p=>if p.2=0 then 0 else g p
   have fe:HasSum g0 (∑' m:ℕ,g (m,0)):=by
    refine (Function.Injective.hasSum_iff (g:=fun m:ℕ=>(m,0)) (f:=g0)
     (λ a b h↦ (Prod.mk.inj h).1) ?_).mp ?_
    ·
     rintro ⟨m,_ | n⟩ e5
     · exact (e5 ⟨m,rfl⟩).elim
     · simp [g0]
    · simpa [Zq,g0] using wi.hasSum
   have hg1:HasSum g1 (∑' p:ℕ × ℕ,g (p.1,p.2+1)):=by
    refine (Function.Injective.hasSum_iff (g:=fun p:ℕ × ℕ=>(p.1,p.2+1)) (f:=g1)
     (λ a b h↦ Prod.ext (Prod.mk.inj h).1 (Nat.succ.inj (Prod.mk.inj h).2)) ?_).mp ?_
    ·
     rintro ⟨m,_ | n⟩ e5
     · simp [g1]
     · exact (e5 ⟨(m,n),rfl⟩).elim
    · simpa [Zq,g1] using wh.hasSum
   have z1:(∑' p:ℕ × ℕ,g p)=(∑' m:ℕ,g (m,0))+(∑' p:ℕ × ℕ,g (p.1,p.2+1)):=by
    have ag:HasSum g ((∑' m:ℕ,g (m,0))+(∑' p:ℕ × ℕ,g (p.1,p.2+1))):=by
     refine (fe.add hg1).congr_fun λ p↦ ?_
     by_cases hp:p.2=0 <;> simp [g0,g1,hp]
    exact ag.tsum_eq
   have td:(∑' p:ℕ × ℕ,(((((p.1:ℝ)+x₁)+((p.2:ℝ)+(0:ℝ))*η) *
      (((p.1:ℝ)+x₁)+((p.2:ℝ)+(0:ℝ))*η⁻¹)):ℂ)^(-s))=∑' p:ℕ × ℕ,g p:=by
    refine ZH λ p↦ by simp only [g,ofReal_zero]
   rw [td,z1]
   congr 1
   refine ZH λ ⟨m,n⟩↦ by simp only [g];congr 1;push_cast;ring
  ·
   dsimp only
   rw [zero_add,Complex.Gamma_one,one_pow,one_mul,mul_zero,
     d21 k5 i6,qu]
   simp only [B1,B2];push_cast;ring
 · exact d4 η x₁ x₂ hη k5 i6 vq w4
end ShintaniCone

open scoped BigOperators Topology nonZeroDivisors
open Complex NumberField Ideal
noncomputable section
namespace H2AlgebraBridge
lemma d24 {t m:ℕ} (ht:2 ≤ t) (hm:m < 2*t) (x y:ℤ)
  (h:(x^2-((t:ℤ)^2+1)*y^2).natAbs=m):(Nat.sqrt m)^2=m:=by
 have go:∀ b a:ℕ,((a:ℤ)^2-((t:ℤ)^2+1)*(b:ℤ)^2).natAbs=m→ (Nat.sqrt m)^2=m:=by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
   intro a eq
   by_cases bz:b=0
   ·
    subst b
    have base:a^2=m:=by simpa [Int.natAbs_pow] using eq
    simp [← base]
   have bpos:(1:ℤ) ≤ b:=by omega
   have tpos:(2:ℤ) ≤ t:=by omega
   have mlt:(m:ℤ) < 2*t:=by exact_mod_cast hm
   have b2:(1:ℤ) ≤ (b:ℤ)^2:=by nlinarith
   have gap:=Qo b2 (by positivity:(0:ℤ) ≤ t)
   have e:(a:ℤ)^2-((t:ℤ)^2+1)*(b:ℤ)^2=m ∨
     (a:ℤ)^2-((t:ℤ)^2+1)*(b:ℤ)^2=-(m:ℤ):=by omega
   have lo:((t:ℤ)-1)*b < a:=by
    by_contra! hh
    have:=(sq_le_sq₀ (by positivity:(0:ℤ) ≤ a)
     (Qk (by omega) (by positivity):0 ≤ ((t:ℤ)-1)*b)).mpr hh
    rcases e with e | e <;> nlinarith
   have hi:(a:ℤ) < ((t:ℤ)+1)*b:=by
    by_contra! hh
    have:=(sq_le_sq₀ (by positivity:(0:ℤ) ≤ ((t:ℤ)+1)*b)
     (by positivity:(0:ℤ) ≤ a)).mpr hh
    rcases e with e | e <;> nlinarith
   let A:ℤ:=((t:ℤ)^2+1)*b-t*a
   let B:ℤ:=t*b-a
   have bsmall:B.natAbs < b:=by dsimp [B];ring_nf at lo hi;omega
   apply ih B.natAbs bsmall A.natAbs
   have E:A^2-((t:ℤ)^2+1)*B^2=-((a:ℤ)^2-((t:ℤ)^2+1)*(b:ℤ)^2):=by
    dsimp [A,B];ring
   simpa only [Int.natCast_natAbs,sq_abs] using
    (show (A^2-((t:ℤ)^2+1)*B^2).natAbs=m by rw [E,Int.natAbs_neg,eq])
 exact go y.natAbs x.natAbs (by simpa only [Int.natCast_natAbs,sq_abs] using h)
lemma d41 {K:Type} [Field K] [NumberField K] {d:ℤ}
  (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K) (z:QuadraticAlgebra ℤ d 0) :
  Algebra.norm ℤ (j z)=z.re^2-d*z.im^2:=by
 have b46:Algebra.leftMulMatrix (QuadraticAlgebra.basis d 0) z=!![z.re,d*z.im;z.im,z.re]:=by
  ext i k
  fin_cases i <;> fin_cases k <;>
   (rw [Algebra.leftMulMatrix_apply,LinearMap.toMatrix_apply];simp [QuadraticAlgebra.basis])
 rw [Algebra.norm_eq_of_algEquiv j,Algebra.norm_eq_matrix_det (QuadraticAlgebra.basis d 0),
   b46,Matrix.det_fin_two]
 simp;ring
def d27 {K:Type} [Field K] [NumberField K] {d:ℤ}
  (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K) {p:ℕ} (hp:0 < p)
  (r:ZMod p) (hr:r^2=(d:ZMod p)):Ideal (𝓞 K) :=
 letI:NeZero p:=⟨hp.ne'⟩
 let h:QuadraticAlgebra ℤ d 0 →ₐ[ℤ] ZMod p :=
  QuadraticAlgebra.lift ⟨r,by simpa [← pow_two,zsmul_eq_mul] using hr⟩
 RingHom.ker (h.toRingHom.comp j.symm.toRingHom)
lemma d5 {K:Type} [Field K] [NumberField K] {d:ℤ}
  (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K) {p:ℕ} (hp:0 < p)
  (r:ZMod p) (hr:r^2=(d:ZMod p)) :
  (d27 j hp r hr).absNorm=p:=by
 haveI:NeZero p:=⟨hp.ne'⟩
 let h:QuadraticAlgebra ℤ d 0 →ₐ[ℤ] ZMod p :=
  QuadraticAlgebra.lift ⟨r,by simpa [← pow_two,zsmul_eq_mul] using hr⟩
 let f:=h.toRingHom.comp j.symm.toRingHom
 have sur:Function.Surjective f:=fun z=>⟨(z.val:ℕ),by simp [f]⟩
 exact (QO (f.quotientKerEquivOfSurjective sur).toEquiv).trans
  (by simp [QE])
lemma d6 {K:Type} [Field K] [NumberField K] {d:ℤ}
  (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K) {p:ℕ} (hp:0 < p)
  (r:ZMod p) (hr:r^2=(d:ZMod p)) (z:QuadraticAlgebra ℤ d 0) :
  j z∈d27 j hp r hr ↔ (z.re:ZMod p)+(z.im:ZMod p)*r=0:=by
 haveI:NeZero p:=⟨hp.ne'⟩
 simp [d27,RingHom.mem_ker,QuadraticAlgebra.lift]
lemma d11 {K:Type} [Field K] [NumberField K] {t:ℕ}
  (ht:2 ≤ t) {d:ℤ} (form:d=(t:ℤ)^2+1) (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K)
  {I:Ideal (𝓞 K)} {m:ℕ} (norm:I.absNorm=m) (hm:m < 2*t)
  (princ:I.IsPrincipal):(Nat.sqrt m)^2=m:=by
 obtain ⟨x,hx⟩:=princ
 obtain ⟨⟨a,b⟩,rfl⟩:=j.surjective x
 rw [Xu] at hx
 apply d24 ht hm a b
 simpa only [hx,Ideal.absNorm_span_singleton,d41 j ⟨a,b⟩,form] using norm
lemma d35 {p:ℕ} (hp:p.Prime):(Nat.sqrt p)^2≠p:=by
 intro h
 have j5:Nat.sqrt p ∣ p:=⟨Nat.sqrt p,by rw [← sq,h]⟩
 rcases hp.eq_one_or_self_of_dvd _ j5 with h1 | h2
 · rw [h1] at h;norm_num at h;exact hp.ne_one h.symm
 · rw [h2] at h;nlinarith [hp.two_le]
lemma d7 {p:ℕ} (hp:p.Prime) (m5:p≠2) :
  (Nat.sqrt (2*p))^2≠2*p:=by
 intro h
 set k:=Nat.sqrt (2*p)
 have bw:2 ∣ k:=QF Q2 ⟨p,by rw [h]⟩
 obtain ⟨m,hm⟩:=bw
 have h4:4*m^2=2*p:=by rw [hm] at h;linarith
 have h2p:2 ∣ p:=⟨m^2,by omega⟩
 exact m5 ((QN Q2 hp).mp h2p).symm
theorem inert_of_odd_prime_lt {K:Type} [Field K] [NumberField K] {n t:ℕ}
  (i0:2 ≤ t) {d:ℤ} (j7:d=2*(n:ℤ)) (form:d=(t:ℤ)^2+1)
  (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K) (cl:NumberField.classNumber K=2)
  {p:ℕ} (hp:p.Prime) (m5:p≠2) (mq:p < t) :
  ∀ r:ZMod p,r^2≠((t^2+1:ℕ):ZMod p):=by
 classical
 intro r hr
 have hrd:r^2=(d:ZMod p):=by rw [form];simpa using hr
 let P0:=d27 j hp.pos r hrd
 have nP:P0.absNorm=p:=d5 j hp.pos r hrd
 let P:(Ideal (𝓞 K))⁰:=⟨P0,Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by rw [nP];exact hp.ne_zero)⟩
 have p8:(0:ZMod 2)^2=(d:ZMod 2):=by rw [j7];simp [show (2:ZMod 2)=0 from rfl]
 let Q0:=d27 j (by decide:0 < 2) (0:ZMod 2) p8
 have nQ:Q0.absNorm=2:=d5 j (by decide:0 < 2) (0:ZMod 2) p8
 let Q:(Ideal (𝓞 K))⁰:=⟨Q0,Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by rw [nQ];decide)⟩
 have n0:Nat.card (ClassGroup (𝓞 K))=2:=by rwa [QE]
 obtain ⟨u,_,uniq⟩:=(XA 1).mp n0
 have hP:ClassGroup.mk0 P≠1:=fun h =>
  d35 hp (d11 i0 form j nP (by omega) ((QB P.prop).mp h))
 have hQ:ClassGroup.mk0 Q≠1:=fun h=>by
  have:=d11 i0 form j nQ (by omega) ((QB Q.prop).mp h)
  norm_num at this
 have same:ClassGroup.mk0 Q=(ClassGroup.mk0 P)⁻¹ :=
  (uniq _ hQ).trans (uniq _ (by simpa using hP)).symm
 obtain ⟨x,_,hx⟩:=Xn.mp same
 exact d7 hp m5
  (d11 i0 form j (I:=Q.val*P.val) (by rw [map_mul,nQ,nP]) (by omega) ⟨x,hx⟩)
def normZ (d:ℤ) (z:QuadraticAlgebra ℤ d 0):ℤ:=z.re^2-d*z.im^2
lemma d42 (d:ℤ) (x y:QuadraticAlgebra ℤ d 0) :
  normZ d (x*y)=normZ d x*normZ d y:=by
 simp only [normZ,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,zero_mul,add_zero]
 ring
lemma d43 (d:ℤ):normZ d 1=1:=by simp [normZ,QuadraticAlgebra.re_one,Qz]
lemma d44 (d:ℤ) (z:QuadraticAlgebra ℤ d 0):normZ d (-z)=normZ d z:=by simp [normZ]
lemma d14 {t:ℕ} (j3:Odd t) {z:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0}
  (hz:z≠0):normZ ((t:ℤ)^2+1) z≠0:=by
 obtain ⟨u,hu⟩:=j3
 have ki:(t:ℤ)^2+1=4*((u:ℤ)^2+(u:ℤ))+2:=by
  have:(t:ℤ)=2*(u:ℤ)+1:=by exact_mod_cast hu
  rw [this];ring
 have c52:((t:ℤ)^2+1)%4=2:=by rw [ki];omega
 have go:∀ b a:ℕ,(a:ℤ)^2=((t:ℤ)^2+1)*(b:ℤ)^2→ a=0 ∧ b=0:=by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
   intro a h
   by_cases hb:b=0
   · subst hb;simp at h;exact ⟨h,rfl⟩
   ·
    have rb:(2:ℤ) ∣ (a:ℤ)^2:=by rw [h,ki];exact ⟨(2*((u:ℤ)^2+(u:ℤ))+1)*(b:ℤ)^2,by ring⟩
    have db:2 ∣ a:=by
     have:2 ∣ a^2:=by exact_mod_cast rb
     exact QF Q2 this
    obtain ⟨a',rfl⟩:=db
    have hb2:2 ∣ b:=by
     have h4:4*(a':ℤ)^2=((t:ℤ)^2+1)*(b:ℤ)^2:=by push_cast at h;linarith
     rcases ZM b with ⟨b',rfl⟩ | ⟨b',rfl⟩
     · exact ⟨b',by omega⟩
     ·
      exfalso
      have c5:((2*b'+1:ℕ):ℤ)^2=4*((b':ℤ)^2+(b':ℤ))+1:=by push_cast;ring
      rw [c5,ki] at h4
      have h4':4*(a':ℤ)^2 =
        4*((4*((u:ℤ)^2+(u:ℤ))+2)*((b':ℤ)^2+(b':ℤ))+((u:ℤ)^2+(u:ℤ)))+2:=by
       linarith
      omega
    obtain ⟨b',rfl⟩:=hb2
    have h8:b' < 2*b':=by omega
    have h':(a':ℤ)^2=((t:ℤ)^2+1)*(b':ℤ)^2:=by push_cast at h;linarith
    obtain ⟨ga,z0⟩:=ih b' h8 a' h'
    omega
 intro h
 have c5:(z.re.natAbs:ℤ)^2=((t:ℤ)^2+1)*(z.im.natAbs:ℤ)^2:=by
  simp only [normZ] at h
  rw [Int.natCast_natAbs,Int.natCast_natAbs,sq_abs,sq_abs];linarith
 obtain ⟨h1,h2⟩:=go z.im.natAbs z.re.natAbs c5
 exact hz (QuadraticAlgebra.ext (Int.natAbs_eq_zero.mp h1) (Int.natAbs_eq_zero.mp h2))
def d47 (t:ℕ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0:=⟨(t:ℤ),1⟩
def d40 (t:ℕ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0:=⟨-(t:ℤ),1⟩
def d48 (t:ℕ):(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ where
 val:=d47 t
 inv:=d40 t
 val_inv:=by ext <;> simp [d47,d40,QuadraticAlgebra.re_one,Qz] <;> ring
 inv_val:=by ext <;> simp [d47,d40,QuadraticAlgebra.re_one,Qz] <;> ring
lemma d45 (t:ℕ):normZ ((t:ℤ)^2+1) (d47 t)=-1:=by simp only [normZ,d47];ring
lemma d36 (t:ℕ):normZ ((t:ℤ)^2+1) (d40 t)=-1:=by simp only [normZ,d40];ring
lemma d15 {t:ℕ} (ht:2 ≤ t) (u:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ) :
  ∃ (sgn:ℤ) (k:ℤ),(sgn=1 ∨ sgn=-1) ∧
   (u:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) =
    (sgn:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) *
     ((d48 t^k:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0):=by
 have xd:normZ ((t:ℤ)^2+1) (u:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)=1 ∨
   normZ ((t:ℤ)^2+1) (u:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)=-1:=by
  have b3:normZ ((t:ℤ)^2+1) (u:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) *
    normZ ((t:ℤ)^2+1) ((u⁻¹:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)=1:=by
   rw [← d42,Units.mul_inv,d43]
  exact Int.eq_one_or_neg_one_of_mul_eq_one b3
 suffices hgo:∀ (b:ℕ) (z:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0),
   z.im.natAbs=b→ (normZ ((t:ℤ)^2+1) z=1 ∨ normZ ((t:ℤ)^2+1) z=-1) →
   ∃ (sgn:ℤ) (k:ℤ),(sgn=1 ∨ sgn=-1) ∧
    z=(sgn:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) *
     ((d48 t^k:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) by
  exact hgo (u:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0).im.natAbs u rfl xd
 intro b
 induction b using Nat.strong_induction_on with
 | h b ih =>
  intro z sn y7
  by_cases y9:b=0
  ·
   subst y9
   have bj:z.im=0:=Int.natAbs_eq_zero.mp sn
   simp only [normZ,bj,sq,mul_zero,sub_zero] at y7
   have e4:z.re=1 ∨ z.re=-1:=by
    rcases y7 with h1 | h1
    · exact mul_self_eq_one_iff.mp h1
    · nlinarith
   refine ⟨z.re,0,e4,?_⟩
   ext <;> simp [bj,QuadraticAlgebra.re_one,Qz]
  ·
   have fb:z.im≠0:=fun h=>y9 (by rw [← sn,h];rfl)
   have fu:(1:ℤ) ≤ |z.im|:=Int.one_le_abs fb
   have hb2:(1:ℤ) ≤ z.im^2:=by nlinarith [sq_abs z.im]
   have i0:(2:ℤ) ≤ (t:ℤ):=by exact_mod_cast ht
   have e19:(t:ℤ) ≤ (t:ℤ)*z.im^2:=by nlinarith
   have w0:((t:ℤ)-1)*|z.im| < |z.re|:=by
    by_contra! hh
    have c5:=(sq_le_sq₀ (Qn z.re) (by nlinarith)).mpr hh
    simp only [normZ] at y7
    rw [sq_abs,mul_pow,sq_abs] at c5
    rcases y7 with h1 | h1 <;> nlinarith
   have w1 : |z.re| < ((t:ℤ)+1)*|z.im|:=by
    by_contra! hh
    have c5:=(sq_le_sq₀ (by nlinarith) (Qn z.re)).mpr hh
    simp only [normZ] at y7
    rw [mul_pow,sq_abs,sq_abs] at c5
    rcases y7 with h1 | h1 <;> nlinarith
   by_cases jm:0 ≤ z.re*z.im
   ·
    let z':=d40 t*z
    have h8:z'.im.natAbs < b:=by
     have po:z'.im=z.re-(t:ℤ)*z.im:=by simp [z',d40,QuadraticAlgebra.im_mul];ring
     have fy : |z.re-(t:ℤ)*z.im| < |z.im|:=by
      rcases le_or_gt 0 z.im with hi | hi
      ·
       have hr:0 ≤ z.re:=by nlinarith [lt_of_le_of_ne hi (Ne.symm fb)]
       rw [Qf hi] at w0 w1 ⊢;rw [Qf hr] at w0 w1
       rw [X2];ring_nf at w0 w1;constructor <;> linarith
      ·
       have hr:z.re ≤ 0:=by nlinarith
       rw [Xa hi] at w0 w1 ⊢;rw [Zv hr] at w0 w1
       rw [X2];ring_nf at w0 w1;constructor <;> linarith
     rw [po,← sn]
     exact Int.ofNat_lt.mp (by simpa [Int.natCast_natAbs] using fy)
    have pc:normZ ((t:ℤ)^2+1) z'=1 ∨ normZ ((t:ℤ)^2+1) z'=-1:=by
     rw [d42,d36]
     rcases y7 with h | h <;> [right;left] <;> linarith
    obtain ⟨sgn,k,cc,vo⟩:=ih z'.im.natAbs h8 z' rfl pc
    refine ⟨sgn,k+1,cc,?_⟩
    calc
     z=(d48 t:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*z':=by
       change z=d47 t*(d40 t*z)
       rw [← mul_assoc]
       have:d47 t*d40 t=1:=(d48 t).val_inv
       rw [this,one_mul]
     _=(sgn:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) *
        ((d48 t:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) *
         ((d48 t^k:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)):=by
       rw [vo];ring
     _=(sgn:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) *
        ((d48 t^(k+1):(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0):=by
       congr 1;rw [zpow_add_one,Units.val_mul,mul_comm]
   ·
    push Not at jm
    let z':=d47 t*z
    have h8:z'.im.natAbs < b:=by
     have po:z'.im=z.re+(t:ℤ)*z.im:=by simp [z',d47,QuadraticAlgebra.im_mul];ring
     have fy : |z.re+(t:ℤ)*z.im| < |z.im|:=by
      rcases lt_or_gt_of_ne fb with hi | hi
      ·
       have hr:0 ≤ z.re:=by nlinarith
       rw [Xa hi] at w0 w1 ⊢;rw [Qf hr] at w0 w1
       rw [X2];ring_nf at w0 w1;constructor <;> linarith
      ·
       have hr:z.re ≤ 0:=by nlinarith
       rw [Qe hi] at w0 w1 ⊢;rw [Zv hr] at w0 w1
       rw [X2];ring_nf at w0 w1;constructor <;> linarith
     rw [po,← sn]
     exact Int.ofNat_lt.mp (by simpa [Int.natCast_natAbs] using fy)
    have pc:normZ ((t:ℤ)^2+1) z'=1 ∨ normZ ((t:ℤ)^2+1) z'=-1:=by
     rw [d42,d45]
     rcases y7 with h | h <;> [right;left] <;> linarith
    obtain ⟨sgn,k,cc,vo⟩:=ih z'.im.natAbs h8 z' rfl pc
    refine ⟨sgn,k-1,cc,?_⟩
    calc
     z=(((d48 t)⁻¹:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*z':=by
       change z=d40 t*(d47 t*z)
       rw [← mul_assoc]
       have:d40 t*d47 t=1:=(d48 t).inv_val
       rw [this,one_mul]
     _=(sgn:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) *
        ((((d48 t)⁻¹:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) *
         ((d48 t^k:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)):=by
       rw [vo];ring
     _=(sgn:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) *
        ((d48 t^(k-1):(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0):=by
       congr 1;rw [zpow_sub_one,Units.val_mul,mul_comm]
lemma d9 {R:Type*} [CommRing R] (f:R →+* ℝ) (u:Rˣ) (q:ℤ) :
  f ((u^q:Rˣ):R)=(f (u:R))^q:=by
 have h:=congrArg Units.val (map_zpow (Units.map f.toMonoidHom) u q)
 simpa [Units.map] using h
def emb₁ (t:ℕ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0 →+* ℝ :=
 (QuadraticAlgebra.lift ⟨Real.sqrt (((t:ℝ)^2+1)),by
  simp [← pow_two,zsmul_eq_mul,X3 (by positivity:(0:ℝ) ≤ (t:ℝ)^2+1)]⟩).toRingHom
def emb₂ (t:ℕ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0 →+* ℝ :=
 (QuadraticAlgebra.lift ⟨-Real.sqrt (((t:ℝ)^2+1)),by
  simp [← pow_two,zsmul_eq_mul,X3 (by positivity:(0:ℝ) ≤ (t:ℝ)^2+1)]⟩).toRingHom
lemma emb₁_apply (t:ℕ) (z:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) :
  emb₁ t z=(z.re:ℝ)+(z.im:ℝ)*Real.sqrt ((t:ℝ)^2+1):=by
 simp [emb₁,QuadraticAlgebra.lift]
lemma emb₂_apply (t:ℕ) (z:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) :
  emb₂ t z=(z.re:ℝ)-(z.im:ℝ)*Real.sqrt ((t:ℝ)^2+1):=by
 simp [emb₂,QuadraticAlgebra.lift];ring
lemma emb₁_mul_emb₂ (t:ℕ) (z:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) :
  emb₁ t z*emb₂ t z=(normZ ((t:ℤ)^2+1) z:ℝ):=by
 rw [emb₁_apply,emb₂_apply,normZ]
 have c5:Real.sqrt ((t:ℝ)^2+1)^2=(t:ℝ)^2+1:=X3 (by positivity)
 push_cast
 calc
  ((z.re:ℝ)+(z.im:ℝ)*Real.sqrt ((t:ℝ)^2+1)) *
    ((z.re:ℝ)-(z.im:ℝ)*Real.sqrt ((t:ℝ)^2+1))
   = (z.re:ℝ)^2-(z.im:ℝ)^2*(Real.sqrt ((t:ℝ)^2+1)^2):=by ring
  _=(z.re:ℝ)^2-((t:ℝ)^2+1)*(z.im:ℝ)^2:=by rw [c5];ring
def d49 (t:ℕ):ℝ:=((t:ℝ)+Real.sqrt ((t:ℝ)^2+1))^2
lemma d32 {t:ℕ} (ht:1 ≤ t):1 < d49 t:=by
 have h1:(1:ℝ) ≤ (t:ℝ):=by exact_mod_cast ht
 have h2:0 < Real.sqrt ((t:ℝ)^2+1):=sqrt_pos.mpr (by positivity)
 unfold d49;nlinarith
lemma d38 (t:ℕ):(d49 t)⁻¹=(Real.sqrt ((t:ℝ)^2+1)-(t:ℝ))^2:=by
 have b0:((t:ℝ)+Real.sqrt ((t:ℝ)^2+1))*(Real.sqrt ((t:ℝ)^2+1)-(t:ℝ))=1:=by
  have c5:Real.sqrt ((t:ℝ)^2+1)^2=(t:ℝ)^2+1:=X3 (by positivity)
  nlinarith
 have c5:d49 t*(Real.sqrt ((t:ℝ)^2+1)-(t:ℝ))^2=1:=by
  unfold d49;rw [← mul_pow,b0,one_pow]
 exact inv_eq_of_mul_eq_one_right c5
lemma d33 (t:ℕ):d49 t=(2*(t:ℝ)^2+1)+2*(t:ℝ)*Real.sqrt ((t:ℝ)^2+1):=by
 unfold d49
 have c5:Real.sqrt ((t:ℝ)^2+1)^2=(t:ℝ)^2+1:=X3 (by positivity)
 nlinarith
lemma d21 (t:ℕ):(d49 t)⁻¹=(2*(t:ℝ)^2+1)-2*(t:ℝ)*Real.sqrt ((t:ℝ)^2+1):=by
 rw [d38]
 have c5:Real.sqrt ((t:ℝ)^2+1)^2=(t:ℝ)^2+1:=X3 (by positivity)
 nlinarith
lemma d30 (t:ℕ):d49 t+(d49 t)⁻¹=4*(t:ℝ)^2+2:=by rw [d21,d33];ring
lemma emb₁_eps (t:ℕ):emb₁ t (d47 t)=(t:ℝ)+Real.sqrt ((t:ℝ)^2+1):=by simp [emb₁_apply,d47]
lemma emb₂_eps (t:ℕ):emb₂ t (d47 t)=(t:ℝ)-Real.sqrt ((t:ℝ)^2+1):=by simp [emb₂_apply,d47]
lemma emb₁_eps_sq (t:ℕ):emb₁ t (d47 t^2)=d49 t:=by rw [map_pow,emb₁_eps];rfl
lemma emb₂_eps_sq (t:ℕ):emb₂ t (d47 t^2)=(d49 t)⁻¹:=by rw [map_pow,emb₂_eps,d38];ring
def d46 (t:ℕ) (m n:ℕ) (k:Fin (2*t)):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0 :=
 ⟨((m:ℤ)+(n:ℤ)+1)+(t:ℤ)*(2*(t:ℤ)*(n:ℤ)+(k.val:ℤ)),
  2*(t:ℤ)*(n:ℤ)+(k.val:ℤ)⟩
lemma emb₁_coneElem {t:ℕ} (ht:0 < t) (m n:ℕ) (k:Fin (2*t)) :
  emb₁ t (d46 t m n k) =
   ((m:ℝ)+(1-(k.val:ℝ)/(2*(t:ℝ)))) +
   ((n:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))*d49 t:=by
 have wc:(t:ℝ)≠0:=Zg.mpr ht.ne'
 rw [emb₁_apply,d46,d33];push_cast;field_simp [wc];ring
lemma emb₂_coneElem {t:ℕ} (ht:0 < t) (m n:ℕ) (k:Fin (2*t)) :
  emb₂ t (d46 t m n k) =
   ((m:ℝ)+(1-(k.val:ℝ)/(2*(t:ℝ)))) +
   ((n:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))*(d49 t)⁻¹:=by
 have wc:(t:ℝ)≠0:=Zg.mpr ht.ne'
 rw [emb₂_apply,d46,d21];push_cast;field_simp [wc];ring
lemma emb₁_coneElem_pos {t:ℕ} (ht:1 ≤ t) (m n:ℕ) (k:Fin (2*t)) :
  0 < emb₁ t (d46 t m n k):=by
 rw [emb₁_coneElem (by omega)]
 have hk:(k.val:ℝ)/(2*(t:ℝ)) < 1 :=
  (Zs (by positivity)).mpr (by exact_mod_cast k.isLt)
 have h1:0 < (m:ℝ)+(1-(k.val:ℝ)/(2*(t:ℝ))):=by positivity
 have h2:0 ≤ ((n:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))*d49 t:=by
  have:=d32 ht;positivity
 linarith
lemma emb₂_coneElem_pos {t:ℕ} (ht:1 ≤ t) (m n:ℕ) (k:Fin (2*t)) :
  0 < emb₂ t (d46 t m n k):=by
 rw [emb₂_coneElem (by omega)]
 have hk:(k.val:ℝ)/(2*(t:ℝ)) < 1 :=
  (Zs (by positivity)).mpr (by exact_mod_cast k.isLt)
 have h1:0 < (m:ℝ)+(1-(k.val:ℝ)/(2*(t:ℝ))):=by positivity
 have h2:0 ≤ ((n:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))*(d49 t)⁻¹:=by
  have:=d32 ht;positivity
 linarith
lemma d22 {t:ℕ} (ht:1 ≤ t) (m n:ℕ) (k:Fin (2*t)) :
  0 < normZ ((t:ℤ)^2+1) (d46 t m n k):=by
 have h:(0:ℝ) < (normZ ((t:ℤ)^2+1) (d46 t m n k):ℝ):=by rw [← emb₁_mul_emb₂];exact mul_pos (emb₁_coneElem_pos ht m n k) (emb₂_coneElem_pos ht m n k)
 exact_mod_cast h
lemma d10 (t m n:ℕ) (k:Fin (2*t)) :
  normZ ((t:ℤ)^2+1) (d46 t m n k) =
   ((m:ℤ)+(n:ℤ)+1)^2 +
   2*(t:ℤ)*((m:ℤ)+(n:ℤ)+1)*(2*(t:ℤ)*(n:ℤ)+(k.val:ℤ)) -
   (2*(t:ℤ)*(n:ℤ)+(k.val:ℤ))^2:=by
 simp only [normZ,d46];ring
lemma d12 {t:ℕ} (ht:1 ≤ t) (m n:ℕ) (k:Fin (2*t)) :
  1 ≤ emb₁ t (d46 t m n k)/emb₂ t (d46 t m n k) ∧
  emb₁ t (d46 t m n k)/emb₂ t (d46 t m n k) < (d49 t)^2:=by
 have nj:0 < emb₂ t (d46 t m n k):=emb₂_coneElem_pos ht m n k
 have o7:1 < d49 t:=d32 ht
 have b6:0 < d49 t:=by linarith
 constructor
 ·
  rw [one_le_div nj,emb₁_coneElem (by omega),emb₂_coneElem (by omega)]
  have f2:(d49 t)⁻¹ ≤ d49 t:=by
   have:(d49 t)⁻¹ ≤ 1:=inv_le_one_of_one_le₀ o7.le
   linarith
  have r9:0 ≤ (n:ℝ)+(k.val:ℝ)/(2*(t:ℝ)):=by positivity
  nlinarith
 ·
  rw [div_lt_iff₀ nj,emb₁_coneElem (by omega),emb₂_coneElem (by omega)]
  have f2:(d49 t)⁻¹*(d49 t)^2=d49 t:=by field_simp [b6.ne']
  have hk:(k.val:ℝ)/(2*(t:ℝ)) < 1 :=
   (Zs (by positivity)).mpr (by exact_mod_cast k.isLt)
  have h1:0 < (m:ℝ)+(1-(k.val:ℝ)/(2*(t:ℝ))):=by positivity
  have c5:1 < (d49 t)^2:=by nlinarith
  calc
   ((m:ℝ)+(1-(k.val:ℝ)/(2*(t:ℝ)))) +
     ((n:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))*d49 t
    < ((m:ℝ)+(1-(k.val:ℝ)/(2*(t:ℝ))))*(d49 t)^2 +
     ((n:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))*((d49 t)⁻¹*(d49 t)^2):=by rw [f2];nlinarith
   _=(d49 t)^2*(((m:ℝ)+(1-(k.val:ℝ)/(2*(t:ℝ)))) +
     ((n:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))*(d49 t)⁻¹):=by ring
lemma d2 {t:ℕ} (ht:2 ≤ t) (j3:Odd t)
  (z:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) (hz:z≠0) :
  ∃! p:ℕ × ℕ × Fin (2*t),
   ∃ u:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ,
    (u:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*z=d46 t p.1 p.2.1 p.2.2:=by
 have o7:1 < d49 t:=d32 (by omega)
 have b6:0 < d49 t:=by linarith
 have hsd:0 < Real.sqrt ((t:ℝ)^2+1):=sqrt_pos.mpr (by positivity)
 have hex:∃ p:ℕ × ℕ × Fin (2*t),
   ∃ u:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ,
    (u:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*z=d46 t p.1 p.2.1 p.2.2:=by
  have y7:normZ ((t:ℤ)^2+1) z≠0:=d14 j3 hz
  obtain ⟨u₁,dz⟩:∃ u₁:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ,
    0 < normZ ((t:ℤ)^2+1) ((u₁:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*z):=by
   rcases lt_or_gt_of_ne y7 with f7 | e9
   ·
    refine ⟨d48 t,?_⟩
    rw [d42];change normZ _ (d47 t)*normZ _ z > 0
    rw [d45];linarith
   · exact ⟨1,by simpa using e9⟩
  let z₁:=(u₁:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*z
  have mr:0 < emb₁ t z₁*emb₂ t z₁:=by rw [emb₁_mul_emb₂];exact_mod_cast dz
  obtain ⟨u₂,sg,nj⟩:∃ u₂:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ,
    0 < emb₁ t ((u₂:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*z₁) ∧
    0 < emb₂ t ((u₂:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*z₁):=by
   rcases lt_or_gt_of_ne (left_ne_zero_of_mul mr.ne') with f7 | e9
   ·
    refine ⟨-1,?_,?_⟩
    · simp [map_neg];linarith
    · simp [map_neg];nlinarith
   · exact ⟨1,by simpa using e9,by simpa using pos_of_mul_pos_right mr e9.le⟩
  let z₂:=(u₂:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*z₁
  let r:ℝ:=emb₁ t z₂/emb₂ t z₂
  have hr:0 < r:=div_pos sg nj
  have ey:0 < 2*Real.log (d49 t):=mul_pos two_pos (log_pos o7)
  let q:ℤ:=-⌊Real.log r/(2*Real.log (d49 t))⌋
  let u₃:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ:=d48 t^(2*q)
  let z₃:=(u₃:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*z₂
  have nk:emb₁ t (u₃:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)=(d49 t)^q:=by
   have c5:u₃=(d48 t^(2:ℤ))^q:=by dsimp [u₃];rw [← Xs]
   rw [c5,d9]
   have h2:emb₁ t ((d48 t^(2:ℤ):(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)=d49 t:=by
    change emb₁ t (d47 t^2)=d49 t;exact emb₁_eps_sq t
   rw [h2]
  have ni:emb₂ t (u₃:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)=((d49 t)⁻¹)^q:=by
   have c5:u₃=(d48 t^(2:ℤ))^q:=by dsimp [u₃];rw [← Xs]
   rw [c5,d9]
   have h2:emb₂ t ((d48 t^(2:ℤ):(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)=(d49 t)⁻¹:=by
    change emb₂ t (d47 t^2)=(d49 t)⁻¹;exact emb₂_eps_sq t
   rw [h2]
  have c46:0 < emb₁ t z₃:=by rw [map_mul,nk];exact mul_pos (ZD b6 q) sg
  have nh:0 < emb₂ t z₃:=by rw [map_mul,ni];exact mul_pos (ZD (Qx.mpr b6) q) nj
  have mn:emb₁ t z₃/emb₂ t z₃=(d49 t)^(2*q)*r:=by
   have ce:emb₁ t z₃=(d49 t)^q*emb₁ t z₂:=by rw [map_mul,nk]
   have af:emb₂ t z₃=((d49 t)⁻¹)^q*emb₂ t z₂:=by rw [map_mul,ni]
   rw [ce,af,mul_div_mul_comm]
   have h1:(d49 t)^q/((d49 t)⁻¹)^q=(d49 t)^(2*q):=by rw [inv_zpow,div_inv_eq_mul,← zpow_add₀ b6.ne'];congr 1;ring
   rw [h1]
  have b49:1 ≤ emb₁ t z₃/emb₂ t z₃:=by
   rw [mn]
   have yj:=Int.floor_le (Real.log r/(2*Real.log (d49 t)))
   have cg:0 ≤ Real.log ((d49 t)^(2*q)*r):=by
    rw [log_mul (ZD b6 _).ne' hr.ne',Real.log_zpow]
    have:((2*q:ℤ):ℝ)=-2*(⌊Real.log r/(2*Real.log (d49 t))⌋ : ℝ):=by
     dsimp [q];push_cast;ring
    rw [this]
    have:=(le_div_iff₀ ey).mp yj
    linarith
   exact (Real.log_nonneg_iff (mul_pos (ZD b6 _) hr)).mp cg
  have b54:emb₁ t z₃/emb₂ t z₃ < (d49 t)^2:=by
   rw [mn]
   have yj:=Int.lt_floor_add_one (Real.log r/(2*Real.log (d49 t)))
   have ub:Real.log ((d49 t)^(2*q)*r) < Real.log ((d49 t)^2):=by
    rw [log_mul (ZD b6 _).ne' hr.ne',Real.log_zpow,log_pow]
    have:((2*q:ℤ):ℝ)=-2*(⌊Real.log r/(2*Real.log (d49 t))⌋ : ℝ):=by
     dsimp [q];push_cast;ring
    rw [this]
    have:=(div_lt_iff₀ ey).mp yj
    push_cast at this ⊢;linarith
   exact (Real.log_lt_log_iff (mul_pos (ZD b6 _) hr) (pow_pos b6 2)).mp ub
  have ya:0 ≤ z₃.im:=by
   have h1:emb₂ t z₃ ≤ emb₁ t z₃:=(one_le_div nh).mp b49
   rw [emb₁_apply,emb₂_apply] at h1
   have:(0:ℝ) ≤ (z₃.im:ℝ):=by nlinarith
   exact_mod_cast this
  have d01:z₃.im < 2*(t:ℤ)*(z₃.re-(t:ℤ)*z₃.im):=by
   have h1:emb₁ t z₃ < (d49 t)^2*emb₂ t z₃:=by
    have:=(div_lt_iff₀ nh).mp b54;linarith
   have h2:(d49 t)⁻¹*emb₁ t z₃ < d49 t*emb₂ t z₃:=by
    have:=mul_lt_mul_of_pos_left h1 (Qx.mpr b6)
    have f2:(d49 t)⁻¹*((d49 t)^2*emb₂ t z₃)=d49 t*emb₂ t z₃:=by field_simp [b6.ne']
    linarith
   have ch:d49 t*emb₂ t z₃-(d49 t)⁻¹*emb₁ t z₃ =
     2*Real.sqrt ((t:ℝ)^2+1)*(2*(t:ℝ)*((z₃.re:ℝ)-(t:ℝ)*(z₃.im:ℝ))-(z₃.im:ℝ)):=by
    rw [emb₁_apply,emb₂_apply,d21,d33];ring
   have hR:(z₃.im:ℝ) < 2*(t:ℝ)*((z₃.re:ℝ)-(t:ℝ)*(z₃.im:ℝ)):=by nlinarith
   exact_mod_cast hR
  let v:ℕ:=z₃.im.toNat
  have hv:(v:ℤ)=z₃.im:=Int.toNat_of_nonneg ya
  let n:ℕ:=v/(2*t)
  let k:Fin (2*t):=⟨v%(2*t),Ql v (by omega)⟩
  have ok:(2*(t:ℤ)*(n:ℤ)+(k.val:ℤ))=z₃.im:=by rw [← hv];exact_mod_cast Ze v (2*t)
  have d02:(n:ℤ)+1 ≤ z₃.re-(t:ℤ)*z₃.im:=by
   have:2*(t:ℤ)*(n:ℤ) ≤ z₃.im:=by rw [← ok];omega
   nlinarith
  let m:ℕ:=(z₃.re-(t:ℤ)*z₃.im-(n:ℤ)-1).toNat
  have hm:(m:ℤ)=z₃.re-(t:ℤ)*z₃.im-(n:ℤ)-1:=Int.toNat_of_nonneg (by omega)
  refine ⟨(m,n,k),u₃*u₂*u₁,?_⟩
  have tx:((u₃*u₂*u₁:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*z=z₃:=by simp [z₃,z₂,z₁,mul_assoc]
  rw [tx]
  ext
  · simp only [d46,ok,hm];ring
  · simp only [d46,ok]
 obtain ⟨p₀,u₀,hu₀⟩:=hex
 refine ⟨p₀,⟨u₀,hu₀⟩,?_⟩
 rintro ⟨m₁,n₁,k₁⟩ ⟨u₁,dz⟩
 let w:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ:=u₁*u₀⁻¹
 have hw:(w:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*d46 t p₀.1 p₀.2.1 p₀.2.2=d46 t m₁ n₁ k₁:=by
  calc
   (w:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*d46 t p₀.1 p₀.2.1 p₀.2.2
    = (u₁:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) *
      (((u₀⁻¹:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) *
       ((u₀:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*z)):=by rw [← hu₀];simp [w,mul_assoc]
   _=(u₁:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*z:=by
      rw [← mul_assoc ((u₀⁻¹:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0),
        Units.inv_mul,one_mul]
   _=d46 t m₁ n₁ k₁:=dz
 obtain ⟨sgn,r,cc,rf⟩:=d15 ht w
 have y5:0 < normZ ((t:ℤ)^2+1) (w:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0):=by
  have h1:=d22 (by omega) p₀.1 p₀.2.1 p₀.2.2
  have h2:=d22 (by omega) m₁ n₁ k₁
  have h3:normZ ((t:ℤ)^2+1) (w:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) *
    normZ ((t:ℤ)^2+1) (d46 t p₀.1 p₀.2.1 p₀.2.2) =
    normZ ((t:ℤ)^2+1) (d46 t m₁ n₁ k₁):=by rw [← d42,hw]
  nlinarith
 have mx:∀ k:ℤ,normZ ((t:ℤ)^2+1) ((d48 t^k:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0) =
   (((-1:ℤˣ)^k:ℤˣ):ℤ):=by
  let yb:MonoidHom (QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ ℤˣ :=
   {
    toFun:=fun x =>
     {
      val:=normZ ((t:ℤ)^2+1) (x:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)
      inv:=normZ ((t:ℤ)^2+1) ((x⁻¹:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)
      val_inv:=by rw [← d42,Units.mul_inv,d43]
      inv_val:=by rw [← d42,Units.inv_mul,d43] }
    map_one':=by ext;simp [d43]
    map_mul':=fun a b=>by ext;simp [d42] }
  intro k
  have h:=congrArg Units.val (map_zpow yb (d48 t) k)
  have h1:yb (d48 t)=(-1:ℤˣ):=Units.ext (d45 t)
  rw [h1] at h
  exact h
 have tn:Even r:=by
  rw [rf,d42,mx] at y5
  have tl:normZ ((t:ℤ)^2+1) (sgn:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)=1:=by
   rcases cc with rfl | rfl <;> simp [normZ,QuadraticAlgebra.re_one,Qz]
  rw [tl,one_mul] at y5
  rcases Int.even_or_odd r with fh | ⟨k,rfl⟩
  · exact fh
  ·
   exfalso
   have:(((-1:ℤˣ)^(2*k+1):ℤˣ):ℤ)=-1:=by
    rw [zpow_add_one,Xs]
    have c5:(-1:ℤˣ)^(2:ℤ)=1:=by decide
    rw [c5,one_zpow,one_mul];rfl
   linarith
 obtain ⟨q,rfl⟩:=tn
 have se:emb₁ t (w:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)=(sgn:ℝ)*(d49 t)^q:=by
  rw [rf,map_mul,map_intCast]
  congr 1
  have h2:d48 t^(q+q)=(d48 t^(2:ℤ))^q:=by rw [← Xs,two_mul]
  rw [h2,d9]
  have c5:emb₁ t ((d48 t^(2:ℤ):(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)=d49 t:=by
   change emb₁ t (d47 t^2)=d49 t;exact emb₁_eps_sq t
  rw [c5]
 have a51:emb₂ t (w:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)=(sgn:ℝ)*((d49 t)⁻¹)^q:=by
  rw [rf,map_mul,map_intCast]
  congr 1
  have h2:d48 t^(q+q)=(d48 t^(2:ℤ))^q:=by rw [← Xs,two_mul]
  rw [h2,d9]
  have c5:emb₂ t ((d48 t^(2:ℤ):(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ):QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)=(d49 t)⁻¹:=by
   change emb₂ t (d47 t^2)=(d49 t)⁻¹;exact emb₂_eps_sq t
  rw [c5]
 have rh:sgn=1:=by
  have h1:=emb₁_coneElem_pos (by omega) p₀.1 p₀.2.1 p₀.2.2
  have h2:=emb₁_coneElem_pos (by omega) m₁ n₁ k₁
  have h3:=congrArg (emb₁ t) hw
  rw [map_mul,se] at h3
  rcases cc with rfl | rfl
  · rfl
  · exfalso;push_cast at h3;have:0 < (d49 t)^q:=ZD b6 q;nlinarith
 have hq0:q=0:=by
  have y9:=d12 (by omega) p₀.1 p₀.2.1 p₀.2.2
  have fu:=d12 (by omega) m₁ n₁ k₁
  have ws:emb₁ t (d46 t m₁ n₁ k₁)/emb₂ t (d46 t m₁ n₁ k₁) =
    (d49 t)^(2*q)*(emb₁ t (d46 t p₀.1 p₀.2.1 p₀.2.2)/emb₂ t (d46 t p₀.1 p₀.2.1 p₀.2.2)):=by
   rw [← hw,map_mul,map_mul,se,a51,rh]
   simp only [Int.cast_one,one_mul,mul_div_mul_comm]
   congr 1;rw [inv_zpow,div_inv_eq_mul,← zpow_add₀ b6.ne'];congr 1;ring
  rw [ws] at fu
  by_contra e5
  rcases lt_or_gt_of_ne e5 with h8 | hgt
  ·
   have s5:2*q ≤ -2:=by omega
   have b4:(d49 t)^(2*q) ≤ (d49 t)^(-2:ℤ):=zpow_le_zpow_right₀ o7.le s5
   have h1:(d49 t)^(2*q)*(emb₁ t (d46 t p₀.1 p₀.2.1 p₀.2.2)/emb₂ t (d46 t p₀.1 p₀.2.1 p₀.2.2)) <
     (d49 t)^(-2:ℤ)*(d49 t)^2:=by
    have a28:0 < (d49 t)^(2*q):=ZD b6 _
    calc
     _ < (d49 t)^(2*q)*(d49 t)^2:=mul_lt_mul_of_pos_left y9.2 a28
     _ ≤ (d49 t)^(-2:ℤ)*(d49 t)^2:=Z3 b4 (Xt b6.le 2)
   have e06:(d49 t)^(-2:ℤ)*(d49 t)^2=1:=by rw [zpow_neg,zpow_ofNat,inv_mul_cancel₀ (pow_pos b6 2).ne']
   linarith [fu.1]
  ·
   have yd:2 ≤ 2*q:=by omega
   have b4:(d49 t)^(2:ℤ) ≤ (d49 t)^(2*q):=zpow_le_zpow_right₀ o7.le yd
   have h1:(d49 t)^2 ≤ (d49 t)^(2*q)*(emb₁ t (d46 t p₀.1 p₀.2.1 p₀.2.2)/emb₂ t (d46 t p₀.1 p₀.2.1 p₀.2.2)):=by
    calc
     (d49 t)^2=(d49 t)^(2:ℤ)*1:=by simp
     _ ≤ (d49 t)^(2*q)*(emb₁ t (d46 t p₀.1 p₀.2.1 p₀.2.2)/emb₂ t (d46 t p₀.1 p₀.2.1 p₀.2.2)) :=
       mul_le_mul b4 y9.1 zero_le_one (zpow_nonneg b6.le _)
   linarith [fu.2]
 have hw1:(w:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)=1:=by rw [rf,rh,hq0];simp
 rw [hw1,one_mul] at hw
 have bj:=congrArg QuadraticAlgebra.im hw
 have e4:=congrArg QuadraticAlgebra.re hw
 simp only [d46] at bj e4
 have k7:2*t*p₀.2.1+p₀.2.2.val=2*t*n₁+k₁.val:=by exact_mod_cast bj
 have rp:n₁=p₀.2.1:=by
  have h1:=congrArg (·/(2*t)) k7
  rw [ZL (by omega),ZL (by omega),
    ZE p₀.2.2.isLt,ZE k₁.isLt,add_zero,add_zero] at h1
  exact h1.symm
 have a44:k₁=p₀.2.2:=Fin.ext (by
  have h1:=congrArg (·%(2*t)) k7
  rw [Nat.mul_add_mod,Nat.mul_add_mod,Qd p₀.2.2.isLt,Qd k₁.isLt] at h1
  exact h1.symm)
 have bf:m₁=p₀.1:=by rw [← bj,rp] at e4;omega
 exact Prod.ext bf (Prod.ext rp a44)
def chiK_int (n:ℕ) [Fact n.Prime]:DirichletCharacter ℤ (8*n) :=
 DirichletCharacter.changeLevel (dvd_mul_right 8 n) ZMod.χ₈ *
 DirichletCharacter.changeLevel (dvd_mul_left n 8) (quadraticChar (ZMod n))
def chiK (n:ℕ) [Fact n.Prime]:DirichletCharacter ℂ (8*n) :=
 (chiK_int n).ringHomComp (Int.castRingHom ℂ)
lemma d16 {n:ℕ} [Fact n.Prime] (s0:n%4=1) {p:ℕ} (hp:p.Prime) :
  chiK_int n p =
   if p=2 ∨ p=n then 0
   else @legendreSym p ⟨hp⟩ (2*(n:ℤ)):=by
 haveI:Fact p.Prime:=⟨hp⟩
 have gw:n≠2:=by omega
 by_cases h2:p=2
 ·
  subst h2
  simp only [true_or,↓reduceIte,chiK_int,Zi]
  have c9:¬ IsCoprime (2:ℤ) (8*n:ℕ):=by
   intro h
   have bw:(2:ℤ) ∣ (8*n:ℕ):=⟨4*n,by push_cast;ring⟩
   have hu:=Int.isUnit_iff.mp (h.isUnit_of_dvd' (dvd_refl 2) bw)
   omega
  have h0:(DirichletCharacter.changeLevel (dvd_mul_right 8 n) ZMod.χ₈) (2:ZMod (8*n))=0:=by
   have h:=(Qv (DirichletCharacter.changeLevel (dvd_mul_right 8 n) ZMod.χ₈) (2:ℤ)).mpr c9
   simpa using h
  rw [cast_ofNat,h0,zero_mul]
 ·
  by_cases xa:p=n
  ·
   subst xa
   simp only [or_true,↓reduceIte,chiK_int,Zi]
   have c9:¬ IsCoprime (p:ℤ) (8*p:ℕ):=by
    intro h
    have j5:(p:ℤ) ∣ (8*p:ℕ):=⟨8,by push_cast;ring⟩
    have hu:=Int.isUnit_iff.mp (h.isUnit_of_dvd' (dvd_refl (p:ℤ)) j5)
    have:=hp.two_le;omega
   have h0:(DirichletCharacter.changeLevel (dvd_mul_left p 8) (quadraticChar (ZMod p))) (p:ZMod (8*p))=0:=by
    have h:=(Qv (DirichletCharacter.changeLevel (dvd_mul_left p 8) (quadraticChar (ZMod p))) (p:ℤ)).mpr c9
    simpa using h
   rw [h0,mul_zero]
  ·
   simp only [h2,xa,or_self,↓reduceIte,chiK_int,Zi]
   have a64:Nat.Coprime p 8:=by
    have h2p:¬ 2 ∣ p:=fun h=>h2 ((QN Q2 hp).mp h).symm
    exact (Zz Q2 |>.mpr h2p).symm.pow_right 3
   have a63:Nat.Coprime p n:=(XE hp Fact.out).mpr xa
   have nm:IsCoprime (p:ℤ) (8*n:ℕ):=by exact_mod_cast (a64.mul_right a63).isCoprime
   have h1:=DirichletCharacter.changeLevel_eq_cast_of_dvd' ZMod.χ₈ (dvd_mul_right 8 n) nm
   have ix:=DirichletCharacter.changeLevel_eq_cast_of_dvd' (quadraticChar (ZMod n)) (dvd_mul_left n 8) nm
   simp only [Int.cast_natCast] at h1 ix
   rw [h1,ix]
   have a43:ZMod.χ₈ (p:ZMod 8)=legendreSym p 2:=by
    have:=legendreSym.at_two (p:=p) h2
    simpa using this.symm
   have a42:quadraticChar (ZMod n) (p:ZMod n)=legendreSym p n:=by
    have:quadraticChar (ZMod n) (p:ZMod n)=legendreSym n (p:ℤ):=by simp [legendreSym]
    rw [this]
    exact (legendreSym.quadratic_reciprocity_one_mod_four (p:=n) (q:=p) s0 h2).symm
   rw [a43,a42,← legendreSym.mul]
lemma d28 {n:ℕ} [Fact n.Prime] (s0:n%4=1) :
  chiK_int n (-1:ZMod (8*n))=1:=by
 have c9:IsCoprime (-1:ℤ) (8*n:ℕ):=isCoprime_one_left.neg_left
 simp only [chiK_int,Zi]
 have h1:=DirichletCharacter.changeLevel_eq_cast_of_dvd' ZMod.χ₈ (dvd_mul_right 8 n) c9
 have h2:=DirichletCharacter.changeLevel_eq_cast_of_dvd' (quadraticChar (ZMod n)) (dvd_mul_left n 8) c9
 simp only [X5,Int.cast_one] at h1 h2
 rw [h1,h2]
 have v7:ZMod.χ₈ (-1:ZMod 8)=1:=by decide
 have hv2:quadraticChar (ZMod n) (-1:ZMod n)=1:=by
  have:quadraticChar (ZMod n) (-1:ZMod n)=legendreSym n (-1:ℤ):=by simp [legendreSym]
  rw [this,legendreSym.at_neg_one (by omega:n≠2)]
  exact ZMod.χ₄_nat_one_mod_four s0
 rw [v7,hv2,mul_one]
lemma d3 {K:Type} [Field K] [NumberField K]
  {I J:Ideal (𝓞 K)} (s5:J ≤ I) (u2:J.absNorm=I.absNorm) (hI:I≠⊥):J=I:=by
 obtain ⟨Q,hQ⟩:=Zm.mpr s5
 have b74:I.absNorm≠0:=Ideal.absNorm_eq_zero_iff.not.mpr hI
 have b3:I.absNorm*Q.absNorm=I.absNorm:=by rw [← map_mul,← hQ,u2]
 have hQ1:Q.absNorm=1:=mul_left_cancel₀ b74 (by rw [b3,mul_one])
 rw [hQ,Ideal.absNorm_eq_one_iff.mp hQ1,Ideal.mul_top]
lemma d0 {K:Type} [Field K] [NumberField K] {d:ℤ}
  (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K):Module.finrank ℤ (𝓞 K)=2:=by
 have h:=LinearEquiv.finrank_eq j.toLinearEquiv
 rw [← h,Module.finrank_eq_card_basis (QuadraticAlgebra.basis d 0)]
 simp
lemma d17 {K:Type} [Field K] [NumberField K] {d:ℤ}
  (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K) (m:ℕ) :
  (Ideal.span {(m:𝓞 K)}).absNorm=m^2:=by
 rw [Ideal.absNorm_span_natCast,d0 j]
lemma d8 {K:Type} [Field K] [NumberField K] {d:ℤ}
  (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K) {a b:ℕ} (ha:0 < a) (hb:0 < b) (c9:Nat.Coprime a b) :
  Nat.card {I:Ideal (𝓞 K) // I.absNorm=a*b} =
   Nat.card {I:Ideal (𝓞 K) // I.absNorm=a}*Nat.card {I:Ideal (𝓞 K) // I.absNorm=b}:=by
 have b64:∃ u v:ℤ,u*(a:ℤ)+v*(b:ℤ)=1 :=
  ⟨Nat.gcdA a b,Nat.gcdB a b,by
   have h:=Nat.gcd_eq_gcd_ab a b
   rw [c9.gcd_eq_one] at h
   have h1:(1:ℤ)=(a:ℤ)*Nat.gcdA a b+(b:ℤ)*Nat.gcdB a b:=by exact_mod_cast h
   linarith⟩
 obtain ⟨u,v,huv⟩:=b64
 have h1K:(u:𝓞 K)*(a:𝓞 K)+(v:𝓞 K)*(b:𝓞 K)=1:=by exact_mod_cast huv
 have b3:∀ L:Ideal (𝓞 K),L.absNorm=a*b →
   (L ⊔ Ideal.span {(a:𝓞 K)})*(L ⊔ Ideal.span {(b:𝓞 K)})=L:=by
  intro L hL
  apply le_antisymm
  ·
   rw [Xi]
   intro x hx y hy
   obtain ⟨x₁,k5,x₂,o8,rfl⟩:=XF.mp hx
   obtain ⟨y₁,vp,y₂,rd,rfl⟩:=XF.mp hy
   rw [Q5] at o8 rd
   obtain ⟨r₁,rfl⟩:=o8
   obtain ⟨r₂,rfl⟩:=rd
   have b66:((a*b:ℕ):𝓞 K)∈L:=by rw [← hL];exact Ideal.absNorm_mem L
   have bg:(a:𝓞 K)*r₁*((b:𝓞 K)*r₂)∈L:=by
    have:(a:𝓞 K)*r₁*((b:𝓞 K)*r₂)=((a*b:ℕ):𝓞 K)*(r₁*r₂):=by push_cast;ring
    rw [this];exact L.mul_mem_right _ b66
   have h1:x₁*(y₁+(b:𝓞 K)*r₂)∈L:=L.mul_mem_right _ k5
   have h2:(a:𝓞 K)*r₁*y₁∈L:=L.mul_mem_left _ vp
   have a9:(x₁+(a:𝓞 K)*r₁)*(y₁+(b:𝓞 K)*r₂) =
     x₁*(y₁+(b:𝓞 K)*r₂)+((a:𝓞 K)*r₁*y₁+(a:𝓞 K)*r₁*((b:𝓞 K)*r₂)):=by ring
   rw [a9];exact L.add_mem h1 (L.add_mem h2 bg)
  ·
   intro x hx
   have dt:x=((a:𝓞 K)*(u:𝓞 K))*x+x*((b:𝓞 K)*(v:𝓞 K)):=by
    calc
     x=1*x:=(one_mul x).symm
     _=((u:𝓞 K)*(a:𝓞 K)+(v:𝓞 K)*(b:𝓞 K))*x:=by rw [h1K]
     _=_:=by ring
   rw [dt]
   exact Xy _
    (ZB (Z0 (Q5.mpr ⟨(u:𝓞 K),rfl⟩))
     (Z7 hx))
    (ZB (Z7 hx)
     (Z0 (Q5.mpr ⟨(v:𝓞 K),rfl⟩)))
 have mw:∀ L:Ideal (𝓞 K),L.absNorm=a*b →
   (L ⊔ Ideal.span {(a:𝓞 K)}).absNorm=a ∧ (L ⊔ Ideal.span {(b:𝓞 K)}).absNorm=b:=by
  intro L hL
  have b0:(L ⊔ Ideal.span {(a:𝓞 K)}).absNorm*(L ⊔ Ideal.span {(b:𝓞 K)}).absNorm=a*b:=by rw [← map_mul,b3 L hL,hL]
  have p9:(L ⊔ Ideal.span {(a:𝓞 K)}).absNorm ∣ a^2:=by rw [← d17 j a];exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
  have p8:(L ⊔ Ideal.span {(b:𝓞 K)}).absNorm ∣ b^2:=by rw [← d17 j b];exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
  have da:Nat.Coprime (L ⊔ Ideal.span {(a:𝓞 K)}).absNorm b :=
   Xo p9 (c9.pow_left 2)
  have fr:Nat.Coprime (L ⊔ Ideal.span {(b:𝓞 K)}).absNorm a :=
   Xo p8 (c9.symm.pow_left 2)
  have hda:(L ⊔ Ideal.span {(a:𝓞 K)}).absNorm ∣ a:=da.dvd_of_dvd_mul_right ⟨_,b0.symm⟩
  have had:a ∣ (L ⊔ Ideal.span {(a:𝓞 K)}).absNorm :=
   fr.symm.dvd_of_dvd_mul_right ⟨b,by rw [mul_comm,← b0,mul_comm]⟩
  have kq:(L ⊔ Ideal.span {(a:𝓞 K)}).absNorm=a:=Xm hda had
  have bo:(L ⊔ Ideal.span {(b:𝓞 K)}).absNorm=b :=
   QA ha (by rw [← kq,b0,kq])
  exact ⟨kq,bo⟩
 rw [← Nat.card_prod]
 refine QO
  {
   toFun:=fun L =>
    (⟨L.val ⊔ Ideal.span {(a:𝓞 K)},(mw L.val L.prop).1⟩,
    ⟨L.val ⊔ Ideal.span {(b:𝓞 K)},(mw L.val L.prop).2⟩)
   invFun:=fun ⟨I,J⟩=>⟨I.val*J.val,by rw [map_mul,I.prop,J.prop]⟩
   left_inv:=fun L=>Subtype.ext (b3 L.val L.prop)
   right_inv:=?_ }
 rintro ⟨⟨I,hI⟩,⟨J,hJ⟩⟩
 have haI:(a:𝓞 K)∈I:=by rw [← hI];exact Ideal.absNorm_mem I
 have hbJ:(b:𝓞 K)∈J:=by rw [← hJ];exact Ideal.absNorm_mem J
 refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> dsimp only
 ·
  apply le_antisymm
  · exact sup_le XL (Zw.mpr (QD.mpr haI))
  ·
   intro x hx
   have dt:x=x*((b:𝓞 K)*(v:𝓞 K))+(a:𝓞 K)*((u:𝓞 K)*x):=by
    calc
     x=x*1:=(mul_one x).symm
     _=x*((u:𝓞 K)*(a:𝓞 K)+(v:𝓞 K)*(b:𝓞 K)):=by rw [h1K]
     _=_:=by ring
   rw [dt]
   exact Xy _
    (Z7 (ZB hx (J.mul_mem_right _ hbJ)))
    (Z0 (Q5.mpr ⟨(u:𝓞 K)*x,rfl⟩))
 ·
  apply le_antisymm
  · exact sup_le Ideal.mul_le_right (Zw.mpr (QD.mpr hbJ))
  ·
   intro x hx
   have dt:x=((a:𝓞 K)*(u:𝓞 K))*x+(b:𝓞 K)*((v:𝓞 K)*x):=by
    calc
     x=1*x:=(one_mul x).symm
     _=((u:𝓞 K)*(a:𝓞 K)+(v:𝓞 K)*(b:𝓞 K))*x:=by rw [h1K]
     _=_:=by ring
   rw [dt]
   exact Xy _
    (Z7 (ZB (I.mul_mem_right _ haI) hx))
    (Z0 (Q5.mpr ⟨(v:𝓞 K)*x,rfl⟩))
lemma d1 {K:Type} [Field K] [NumberField K] {n:ℕ}
  [Fact n.Prime] (s0:n%4=1) {d:ℤ} (j7:d=2*(n:ℤ))
  (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K) {p:ℕ} (hp:p.Prime) (k:ℕ) :
  (Nat.card {I:Ideal (𝓞 K) // I.absNorm=p^k} : ℤ) =
   ∑ i∈Finset.range (k+1),(chiK_int n p)^i:=by
 haveI:Fact p.Prime:=⟨hp⟩
 have p3:n.Prime:=Fact.out
 have hχp:=d16 s0 hp
 have b31:∀ (P:Ideal (𝓞 K)),P.absNorm=p→ P^2=Ideal.span {(p:𝓞 K)} →
   ∀ m:ℕ,Nat.card {I:Ideal (𝓞 K) // I.absNorm=p^m}=1:=by
  intro P bp c7 m
  have it:P.IsPrime:=Ideal.isPrime_of_irreducible_absNorm (by rw [bp];exact hp)
  have a80:P.IsMaximal:=it.isMaximal (Ideal.absNorm_eq_zero_iff.not.mp (by rw [bp];exact hp.ne_zero))
  have df:∀ m:ℕ,∀ I:Ideal (𝓞 K),I.absNorm=p^m→ I=P^m:=by
   intro m
   induction m with
   | zero =>
    intro I hI;simp only [pow_zero] at hI ⊢
    rw [Ideal.one_eq_top];exact Ideal.absNorm_eq_one_iff.mp hI
   | succ m ih =>
    intro I hI
    have br:I≠⊤:=fun h=>by
     rw [h,Ideal.absNorm_top] at hI
     have:1 < p^(m+1):=one_lt_pow₀ hp.one_lt (XP m)
     omega
    obtain ⟨M,n5,t7⟩:=ZG I br
    have v8:((p^(m+1):ℕ):𝓞 K)∈M:=t7 (by rw [← hI];exact Ideal.absNorm_mem I)
    have mv:(p:𝓞 K)∈M:=by rw [cast_pow] at v8;exact n5.isPrime.mem_of_pow_mem (m+1) v8
    have b69:P^2 ≤ M:=by rw [c7];exact Zw.mpr (QD.mpr mv)
    have hPM:P ≤ M:=n5.isPrime.le_of_pow_le b69
    have a81:P=M:=a80.eq_of_le n5.ne_top hPM
    rw [← a81] at t7
    obtain ⟨I',o4⟩:=Zm.mpr t7
    have vc:I'.absNorm=p^m:=by
     have h1:P.absNorm*I'.absNorm=p*p^m:=by rw [← map_mul,← o4,hI,pow_succ']
     rw [bp] at h1;exact QA hp.pos h1
    rw [o4,ih I' vc,pow_succ']
  have n0:Nat.card {I:Ideal (𝓞 K) // I.absNorm=p^m}=Nat.card Unit:=by
   refine QO
    {
     toFun:=fun _=>()
     invFun:=fun _=>⟨P^m,by rw [map_pow,bp]⟩
     left_inv:=fun I=>Subtype.ext (df m I.val I.prop).symm
     right_inv:=fun ()=>rfl }
  simpa using n0
 by_cases bv:p=2 ∨ p=n
 ·
  have hP:∃ P:Ideal (𝓞 K),P.absNorm=p ∧ P^2=Ideal.span {(p:𝓞 K)}:=by
   have fn:(0:ZMod p)^2=(d:ZMod p):=by
    rw [j7]
    rcases bv with rfl | rfl
    · simp [show (2:ZMod 2)=0 from rfl]
    · simp
   let P:=d27 j hp.pos 0 fn
   have bp:P.absNorm=p:=d5 j hp.pos 0 fn
   refine ⟨P,bp,?_⟩
   apply d3
   ·
    rw [sq,Xi]
    intro x hx y hy
    obtain ⟨⟨a₁,b₁⟩,rfl⟩:=j.surjective x
    obtain ⟨⟨a₂,b₂⟩,rfl⟩:=j.surjective y
    rw [d6] at hx hy
    simp only [mul_zero,add_zero,ZMod.intCast_zmod_eq_zero_iff_dvd] at hx hy
    obtain ⟨c₁,ii⟩:=hx
    obtain ⟨c₂,ig⟩:=hy
    have ms:(p:ℤ) ∣ d:=by rw [j7];rcases bv with rfl | rfl <;> [exact ⟨n,by ring⟩;exact ⟨2,by ring⟩]
    obtain ⟨q,hq⟩:=ms
    rw [Q5]
    refine ⟨j ⟨(p:ℤ)*c₁*c₂+q*b₁*b₂,c₁*b₂+c₂*b₁⟩,?_⟩
    rw [← map_mul,← map_natCast j,← map_mul]
    congr 1;ext <;> simp [ii,ig,hq] <;> ring
   · rw [map_pow,bp,d17 j p]
   · exact Ideal.absNorm_eq_zero_iff.not.mp (by rw [d17 j p];exact Z9 2 hp.ne_zero)
  obtain ⟨P,bp,c7⟩:=hP
  rw [b31 P bp c7 k,hχp,QZ bv]
  simp [sum_range_succ']
 ·
  push Not at bv
  rw [hχp,Q3 (by tauto)]
  have ms:¬ (p:ℤ) ∣ d:=by
   rw [j7]
   intro j5
   have z8:p ∣ 2*n:=by exact_mod_cast j5
   rcases hp.dvd_mul.mp z8 with h1 | h2
   · exact bv.1 ((QN hp Q2).mp h1)
   · exact bv.2 ((QN hp p3).mp h2)
  have sj:(d:ZMod p)≠0:=by
   intro h;exact ms ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h)
  by_cases c5:IsSquare (d:ZMod p)
  ·
   have pj:legendreSym p (2*(n:ℤ))=1:=by rw [← j7];exact (legendreSym.eq_one_iff p sj).mpr c5
   rw [pj]
   obtain ⟨r,hr⟩:=c5
   have bb:r^2=(d:ZMod p):=by rw [sq,← hr]
   have wr:(-r)^2=(d:ZMod p):=by rw [neg_sq,bb]
   have a24:r≠0:=fun h=>sj (by rw [← bb,h];simp)
   have mo:r≠-r:=by
    intro h
    have h2r:(2:ZMod p)*r=0:=by
     calc
      (2:ZMod p)*r=r+r:=two_mul r
      _=r+(-r):=by nth_rw 2 [h]
      _=0:=add_neg_cancel r
    have b5:(2:ZMod p)≠0:=by
     intro h20
     have:p ∣ 2:=(natCast_eq_zero_iff 2 p).mp h20
     exact bv.1 ((QN hp Q2).mp this)
    exact a24 ((mul_eq_zero.mp h2r).resolve_left b5)
   let P₁:=d27 j hp.pos r bb
   let P₂:=d27 j hp.pos (-r) wr
   have ai:P₁.absNorm=p:=d5 j hp.pos r bb
   have ah:P₂.absNorm=p:=d5 j hp.pos (-r) wr
   have gc:P₁.IsPrime:=Ideal.isPrime_of_irreducible_absNorm (by rw [ai];exact hp)
   have qs:P₂.IsPrime:=Ideal.isPrime_of_irreducible_absNorm (by rw [ah];exact hp)
   have ob:P₁.IsMaximal:=gc.isMaximal (Ideal.absNorm_eq_zero_iff.not.mp (by rw [ai];exact hp.ne_zero))
   have oa:P₂.IsMaximal:=qs.isMaximal (Ideal.absNorm_eq_zero_iff.not.mp (by rw [ah];exact hp.ne_zero))
   have uv:P₁≠P₂:=by
    intro a9
    have jy:j ⟨-(r.val:ℤ),1⟩∈P₁:=by rw [d6];simp
    rw [a9,d6] at jy
    simp only [X5,Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_one,one_mul] at jy
    have:r=-r:=Z4 (by
     calc
      r+r=-(-r+-r):=by ring
      _=0:=by rw [jy,neg_zero])
    exact mo this
   have a82:P₁*P₂=Ideal.span {(p:𝓞 K)}:=by
    apply d3
    ·
     rw [Xi]
     intro x hx y hy
     obtain ⟨⟨a₁,b₁⟩,rfl⟩:=j.surjective x
     obtain ⟨⟨a₂,b₂⟩,rfl⟩:=j.surjective y
     rw [d6] at hx hy
     have n4:(a₁:ZMod p)=-((b₁:ZMod p)*r):=Z4 hx
     have db:(a₂:ZMod p)=(b₂:ZMod p)*r:=by
      have:(a₂:ZMod p)-(b₂:ZMod p)*r=0:=by simpa [sub_eq_add_neg,mul_neg] using hy
      exact Zx.mp this
     have wq:((a₁*a₂+d*b₁*b₂:ℤ):ZMod p)=0:=by
      push_cast;rw [n4,db,← bb];ring
     have b53:((a₁*b₂+b₁*a₂:ℤ):ZMod p)=0:=by
      push_cast;rw [n4,db];ring
     obtain ⟨c₁,ii⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp wq
     obtain ⟨c₂,ig⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp b53
     rw [Q5]
     refine ⟨j ⟨c₁,c₂⟩,?_⟩
     rw [← map_mul,← map_natCast j,← map_mul]
     congr 1;ext
     ·
      simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast]
      linarith
     ·
      simp only [QuadraticAlgebra.im_mul,QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast]
      linarith
    · rw [map_mul,ai,ah,d17 j p,sq]
    · exact Ideal.absNorm_eq_zero_iff.not.mp (by rw [d17 j p];exact Z9 2 hp.ne_zero)
   have dg:∀ m:ℕ,∀ I:Ideal (𝓞 K),I.absNorm=p^m →
     ∃ i:Fin (m+1),I=P₁^i.val*P₂^(m-i.val):=by
    intro m
    induction m with
    | zero =>
     intro I hI;refine ⟨⟨0,by omega⟩,?_⟩
     simpa using Ideal.absNorm_eq_one_iff.mp hI
    | succ m ih =>
     intro I hI
     have br:I≠⊤:=fun h=>by
      rw [h,Ideal.absNorm_top] at hI
      have:1 < p^(m+1):=one_lt_pow₀ hp.one_lt (XP m)
      omega
     obtain ⟨M,n5,t7⟩:=ZG I br
     have v8:((p^(m+1):ℕ):𝓞 K)∈M:=t7 (by rw [← hI];exact Ideal.absNorm_mem I)
     have mv:(p:𝓞 K)∈M:=by rw [cast_pow] at v8;exact n5.isPrime.mem_of_pow_mem (m+1) v8
     have a83:P₁*P₂ ≤ M:=by rw [a82];exact Zw.mpr (QD.mpr mv)
     rcases n5.isPrime.mul_le.mp a83 with h1 | h2
     ·
      have qr:P₁=M:=ob.eq_of_le n5.ne_top h1
      rw [← qr] at t7
      obtain ⟨I',o4⟩:=Zm.mpr t7
      have u9:I'.absNorm=p^m:=by
       have h1:P₁.absNorm*I'.absNorm=p*p^m:=by rw [← map_mul,← o4,hI,pow_succ']
       rw [ai] at h1;exact QA hp.pos h1
      obtain ⟨i,hi⟩:=ih I' u9
      refine ⟨⟨i.val+1,by omega⟩,?_⟩
      rw [o4,hi];dsimp only
      have:m+1-(i.val+1)=m-i.val:=by omega
      rw [this,pow_succ',mul_assoc]
     ·
      have qr:P₂=M:=oa.eq_of_le n5.ne_top h2
      rw [← qr] at t7
      obtain ⟨I',o4⟩:=Zm.mpr t7
      have u9:I'.absNorm=p^m:=by
       have h1:P₂.absNorm*I'.absNorm=p*p^m:=by rw [← map_mul,← o4,hI,pow_succ']
       rw [ah] at h1;exact QA hp.pos h1
      obtain ⟨i,hi⟩:=ih I' u9
      refine ⟨⟨i.val,by omega⟩,?_⟩
      rw [o4,hi];dsimp only
      have:m+1-i.val=(m-i.val)+1:=by omega
      rw [this,pow_succ'];ring
   have pn:Function.Injective (λ i:Fin (k+1) ↦
     (⟨P₁^i.val*P₂^(k-i.val),by
      rw [map_mul,map_pow,map_pow,ai,ah,← pow_add,Xf (by omega)]⟩ :
      {I:Ideal (𝓞 K) // I.absNorm=p^k})):=by
    intro i₁ i₂ a9
    have jb:P₁^i₁.val*P₂^(k-i₁.val)=P₁^i₂.val*P₂^(k-i₂.val):=congrArg Subtype.val a9
    by_contra e5
    have h8:i₁.val < i₂.val ∨ i₂.val < i₁.val:=lt_or_gt_of_ne (λ h↦ e5 (Fin.ext h))
    have ij:∀ a b:ℕ,a < b→ b ≤ k→ P₁^a*P₂^(k-a)=P₁^b*P₂^(k-b)→ False:=by
     intro a b w2 hbk h
     have h1:P₁^a*P₂^(k-b)*P₂^(b-a)=P₁^a*P₂^(k-b)*P₁^(b-a):=by
      have e1:k-b+(b-a)=k-a:=by omega
      have e2:a+(b-a)=b:=by omega
      calc
       P₁^a*P₂^(k-b)*P₂^(b-a)
        = P₁^a*P₂^(k-b+(b-a)):=by rw [mul_assoc,pow_add]
       _=P₁^a*P₂^(k-a):=by rw [e1]
       _=P₁^b*P₂^(k-b):=h
       _=P₁^(a+(b-a))*P₂^(k-b):=by rw [e2]
       _=P₁^a*P₂^(k-b)*P₁^(b-a):=by rw [pow_add];ring
     have b42:P₁^a*P₂^(k-b)≠0:=by
      rw [XK]
      exact Ideal.absNorm_eq_zero_iff.not.mp (by
       rw [map_mul,map_pow,map_pow,ai,ah]
       exact mul_ne_zero (Z9 _ hp.ne_zero) (Z9 _ hp.ne_zero))
     have h2:P₂^(b-a)=P₁^(b-a):=mul_left_cancel₀ b42 h1
     have s5:P₂^(b-a) ≤ P₁:=by rw [h2];exact Ideal.pow_le_self (by omega)
     exact uv (oa.eq_of_le ob.ne_top (gc.le_of_pow_le s5)).symm
    rcases h8 with h | h
    · exact ij i₁.val i₂.val h (by omega) jb
    · exact ij i₂.val i₁.val h (by omega) jb.symm
   have o2:Function.Bijective (λ i:Fin (k+1) ↦
     (⟨P₁^i.val*P₂^(k-i.val),by
      rw [map_mul,map_pow,map_pow,ai,ah,← pow_add,Xf (by omega)]⟩ :
      {I:Ideal (𝓞 K) // I.absNorm=p^k})) :=
    ⟨pn,λ I↦ by obtain ⟨i,hi⟩:=dg k I.val I.prop;exact ⟨i,Subtype.ext hi.symm⟩⟩
   have n0:Nat.card {I:Ideal (𝓞 K) // I.absNorm=p^k}=k+1:=by rw [← QO (Equiv.ofBijective _ o2)];simp
   rw [n0];simp
  ·
   have pj:legendreSym p (2*(n:ℤ))=-1:=by rw [← j7];exact (legendreSym.eq_neg_one_iff p).mpr c5
   rw [pj]
   have ro:∀ I:Ideal (𝓞 K),I.absNorm≠p:=by
    intro I oe
    haveI it:I.IsPrime:=Ideal.isPrime_of_irreducible_absNorm (by rw [oe];exact hp)
    haveI:IsDomain (𝓞 K ⧸ I):=Ideal.Quotient.isDomain I
    have np:Nat.card (𝓞 K ⧸ I)=p:=oe
    haveI:Finite (𝓞 K ⧸ I):=Nat.finite_of_card_ne_zero (by rw [np];exact hp.ne_zero)
    letI:Fintype (𝓞 K ⧸ I):=Fintype.ofFinite _
    have yl:Fintype.card (𝓞 K ⧸ I)=p:=by rw [← QE,np]
    have tt:(p:𝓞 K ⧸ I)=0:=by
     rw [← map_natCast (Ideal.Quotient.mk I),Ideal.Quotient.eq_zero_iff_mem]
     rw [← oe];exact Ideal.absNorm_mem I
    have hrc:ringChar (𝓞 K ⧸ I)=p:=CharP.ringChar_of_prime_eq_zero hp tt
    have:CharP (𝓞 K ⧸ I) p:=hrc ▸ ringChar.charP (𝓞 K ⧸ I)
    let f:ZMod p →+* (𝓞 K ⧸ I):=ZMod.castHom (dvd_refl p) (𝓞 K ⧸ I)
    have sc:Function.Injective f:=RingHom.injective f
    have yi:Function.Surjective f :=
     ((ZQ f).mpr ⟨sc,by rw [ZMod.card,yl]⟩).2
    let e:ZMod p ≃+* (𝓞 K ⧸ I):=RingEquiv.ofBijective f ⟨sc,yi⟩
    let r:ZMod p:=e.symm (Ideal.Quotient.mk I (j ⟨0,1⟩))
    have bb:r^2=(d:ZMod p):=by
     apply e.injective
     rw [map_pow,RingEquiv.apply_symm_apply,← map_pow,map_intCast]
     have b23:(j ⟨0,1⟩)^2=(d:𝓞 K):=by rw [sq,← map_mul,← map_intCast j];congr 1;ext <;> simp
     rw [b23,map_intCast]
    exact c5 ⟨r,by rw [← sq,bb]⟩
   have xb:(Ideal.span {(p:𝓞 K)}).IsMaximal:=by
    rw [Ideal.isMaximal_iff]
    refine ⟨λ h↦ ?_,λ J x s5 hxn hxJ↦ ?_⟩
    ·
     have z2:Ideal.span {(p:𝓞 K)}=⊤:=Ideal.eq_top_of_isUnit_mem _ h isUnit_one
     have:=congrArg Ideal.absNorm z2
     rw [d17 j p,Ideal.absNorm_top] at this
     have:=hp.two_le;nlinarith
    ·
     have j5:J.absNorm ∣ p^2:=by rw [← d17 j p];exact Ideal.absNorm_dvd_absNorm_of_le s5
     rcases (Nat.dvd_prime_pow hp).mp j5 with ⟨a,ha,iv⟩
     have db:a=0 ∨ a=1 ∨ a=2:=by omega
     rcases db with rfl | rfl | rfl
     ·
      simp only [pow_zero] at iv
      rw [Ideal.absNorm_eq_one_iff.mp iv];trivial
     · simp only [pow_one] at iv;exact (ro J iv).elim
     ·
      exfalso
      have a9:=d3 s5 (by rw [iv,d17 j p])
       (Ideal.absNorm_eq_zero_iff.not.mp (by rw [iv];exact Z9 2 hp.ne_zero))
      exact hxn (a9 ▸ hxJ)
   have no:∀     m:ℕ,(Even m→ ∀ I:Ideal (𝓞 K),I.absNorm=p^m→ I=(Ideal.span {(p:𝓞 K)})^(m/2)) ∧
     (Odd m→ ∀ I:Ideal (𝓞 K),I.absNorm≠p^m):=by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
     rcases m with _ | _ | m
     · refine ⟨λ _ I hI↦ by simpa using Ideal.absNorm_eq_one_iff.mp hI,λ h↦ by cases h;omega⟩
     · refine ⟨λ h↦ by obtain ⟨a,ha⟩:=h;omega,λ _ I↦ by simpa using ro I⟩
     ·
      have m4:∀ I:Ideal (𝓞 K),I.absNorm=p^(m+2) →
        ∃ I':Ideal (𝓞 K),I=Ideal.span {(p:𝓞 K)}*I' ∧ I'.absNorm=p^m:=by
       intro I hI
       have br:I≠⊤:=fun h=>by
        rw [h,Ideal.absNorm_top] at hI
        have:1 < p^(m+2):=one_lt_pow₀ hp.one_lt (by omega)
        omega
       obtain ⟨M,n5,t7⟩:=ZG I br
       have v8:((p^(m+2):ℕ):𝓞 K)∈M:=t7 (by rw [← hI];exact Ideal.absNorm_mem I)
       have mv:(p:𝓞 K)∈M:=by rw [cast_pow] at v8;exact n5.isPrime.mem_of_pow_mem (m+2) v8
       have b35:Ideal.span {(p:𝓞 K)}=M :=
        xb.eq_of_le n5.ne_top (Zw.mpr (QD.mpr mv))
       rw [← b35] at t7
       obtain ⟨I',o4⟩:=Zm.mpr t7
       have u9:I'.absNorm=p^m:=QA (pow_pos hp.pos 2)
        (by
         have h1:(Ideal.span {(p:𝓞 K)}).absNorm*I'.absNorm=p^(m+2):=by rw [← map_mul,← o4,hI]
         rw [d17 j p] at h1
         rw [h1,pow_add,mul_comm])
       exact ⟨I',o4,u9⟩
      constructor
      ·
       intro hm I hI
       obtain ⟨I',o4,u9⟩:=m4 I hI
       have hme:Even m:=by obtain ⟨r,hr⟩:=hm;exact ⟨r-1,by omega⟩
       have a87:=(ih m (by omega)).1 hme I' u9
       rw [o4,a87,show (m+2)/2=m/2+1 by omega,pow_succ']
      ·
       intro hm I hI
       obtain ⟨I',_,u9⟩:=m4 I hI
       have hmo:Odd m:=by obtain ⟨r,hr⟩:=hm;exact ⟨r-1,by omega⟩
       exact (ih m (by omega)).2 hmo I' u9
   have ot:∀ m:ℕ,∑ i∈Finset.range (m+1),(-1:ℤ)^i=if Even m then 1 else 0:=by
    intro m
    induction m with
    | zero=>simp
    | succ m ih =>
     rw [sum_range_succ,ih]
     rcases ZM m with hm | hm
     ·
      have h1:¬ Even (m+1):=by obtain ⟨r,rfl⟩:=hm;rintro ⟨s,hs⟩;omega
      have h2:(-1:ℤ)^(m+1)=-1:=by obtain ⟨r,rfl⟩:=hm;rw [pow_succ,← two_mul,pow_mul];norm_num
      simp [hm,h1,h2]
     ·
      have h1:Even (m+1):=by obtain ⟨r,rfl⟩:=hm;exact ⟨r+1,by ring⟩
      have h2:¬ Even m:=by obtain ⟨r,rfl⟩:=hm;rintro ⟨s,hs⟩;omega
      have h3:(-1:ℤ)^(m+1)=1:=by obtain ⟨r,rfl⟩:=hm;rw [show 2*r+1+1=2*(r+1) by ring,pow_mul];norm_num
      simp [h1,h2,h3]
   rw [ot k]
   rcases ZM k with hk | hk
   ·
    rw [QZ hk]
    have n0:Nat.card {I:Ideal (𝓞 K) // I.absNorm=p^k}=Nat.card Unit:=by
     refine QO
      {
       toFun:=fun _=>()
       invFun:=fun _=>⟨(Ideal.span {(p:𝓞 K)})^(k/2),by
        rw [map_pow,d17 j p,← pow_mul]
        obtain ⟨r,rfl⟩:=hk;congr 1;omega⟩
       left_inv:=fun I=>Subtype.ext ((no k).1 hk I.val I.prop).symm
       right_inv:=fun ()=>rfl }
    simpa using n0
   ·
    have e5:¬ Even k:=by obtain ⟨r,rfl⟩:=hk;rintro ⟨s,hs⟩;omega
    rw [Q3 e5]
    have:IsEmpty {I:Ideal (𝓞 K) // I.absNorm=p^k}:=⟨λ I↦ (no k).2 hk I.val I.prop⟩
    simp
theorem d29 {K:Type} [Field K] [NumberField K] {n:ℕ}
  [Fact n.Prime] (s0:n%4=1) {d:ℤ} (j7:d=2*(n:ℤ))
  (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K) (m:ℕ) (hm:1 ≤ m) :
  (Nat.card {I:Ideal (𝓞 K) // I.absNorm=m} : ℤ) =
   ∑ e∈m.divisors,chiK_int n e:=by
 induction m using Nat.strong_induction_on with
 | h m ih =>
  by_cases xi:m=1
  ·
   subst xi
   have n0:Nat.card {I:Ideal (𝓞 K) // I.absNorm=1}=1:=by
    have h:Nat.card {I:Ideal (𝓞 K) // I.absNorm=1}=Nat.card Unit :=
     QO
      {
       toFun:=fun _=>()
       invFun:=fun _=>⟨⊤,Ideal.absNorm_top⟩
       left_inv:=fun I=>Subtype.ext (Ideal.absNorm_eq_one_iff.mp I.prop).symm
       right_inv:=fun ()=>rfl }
    simpa using h
   simp [n0]
  ·
   have hm2:2 ≤ m:=by omega
   let p:=m.minFac
   have hp:p.Prime:=Nat.minFac_prime (by omega)
   let k:=m.factorization p
   have nd:1 ≤ k:=Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.minFac_dvd m)
   have gv:p^k ∣ m:=Nat.ordProj_dvd m p
   let m':=m/p^k
   have bf:m=p^k*m':=(Nat.mul_div_cancel' gv).symm
   have gx:1 ≤ m':=Nat.div_pos (Q4 (by omega) gv) (pow_pos hp.pos k)
   have c9:Nat.Coprime (p^k) m':=by
    refine (Zz hp).mpr ?_ |>.pow_left k
    intro j5
    have h1:p^(k+1) ∣ m:=by
     obtain ⟨q,hq⟩:=j5
     exact ⟨q,by rw [bf,hq,pow_succ];ring⟩
    have h2:=(hp.pow_dvd_iff_le_factorization (by omega)).mp h1
    omega
   by_cases b48:m'=1
   ·
    have b43:m=p^k:=by rw [bf,b48,mul_one]
    rw [b43,d1 s0 j7 j hp k,X4 hp,Finset.sum_map]
    refine Qb rfl λ i _↦ by simp
   ·
    have xj:m' < m:=by
     have:1 < p^k:=one_lt_pow₀ hp.one_lt (by omega)
     nlinarith
    rw [bf,d8 j (pow_pos hp.pos k) gx c9,cast_mul,
      d1 s0 j7 j hp k,ih m' xj gx]
    have i4:(p^k*m').divisors=((p^k).divisors ×ˢ m'.divisors).image (λ x↦ x.1*x.2):=by
     ext x;simp only [XQ,Finset.mem_image,Finset.mem_product,Prod.exists]
     constructor
     ·
      rintro ⟨hx,e5⟩
      refine ⟨Nat.gcd x (p^k),Nat.gcd x m',⟨⟨ZA _ _,(pow_pos hp.pos k).ne'⟩,
       ⟨ZA _ _,by omega⟩⟩,?_⟩
      have h1:Nat.Coprime (Nat.gcd x (p^k)) (Nat.gcd x m') :=
       c9.coprime_dvd_left (ZA _ _) |>.coprime_dvd_right (ZA _ _)
      have p9:Nat.gcd x (p^k)*Nat.gcd x m' ∣ x :=
       h1.mul_dvd_of_dvd_of_dvd (XR _ _) (XR _ _)
      have p8:x ∣ Nat.gcd x (p^k)*Nat.gcd x m':=by
       have ye:=c9.gcd_mul x
       rw [Nat.gcd_eq_left hx] at ye
       exact dvd_of_eq ye
      exact Xm p9 p8
     ·
      rintro ⟨a,b,⟨⟨ha,_⟩,⟨hb,_⟩⟩,rfl⟩
      exact ⟨mul_dvd_mul ha hb,mul_ne_zero (pow_pos hp.pos k).ne' (by omega)⟩
    rw [i4,Finset.sum_image]
    ·
     rw [Finset.sum_product]
     have tp : ∑ i∈Finset.range (k+1),chiK_int n p^i=∑ a∈(p^k).divisors,chiK_int n a:=by
      rw [X4 hp,Finset.sum_map]
      refine Qb rfl λ i _↦ by simp
     rw [tp,sum_mul]
     refine Qb rfl λ a _↦ ?_
     rw [mul_sum]
     refine Qb rfl λ b _↦ ?_
     rw [cast_mul,map_mul]
    ·
     intro x hx y hy ao
     dsimp only at ao
     simp only [Finset.mem_coe,Finset.mem_product,XQ] at hx hy
     have da:Nat.Coprime x.1 y.2:=c9.coprime_dvd_left hx.1.1 |>.coprime_dvd_right hy.2.1
     have fr:Nat.Coprime y.1 x.2:=c9.coprime_dvd_left hy.1.1 |>.coprime_dvd_right hx.2.1
     have h1:x.1=y.1:=Xm
      (da.dvd_of_dvd_mul_right ⟨x.2,ao.symm⟩)
      (fr.dvd_of_dvd_mul_right ⟨y.2,ao⟩)
     have vr:0 < x.1:=Z6 (λ h0↦ hx.1.2 (zero_dvd_iff.mp (h0 ▸ hx.1.1)))
     have h2:x.2=y.2:=QA vr (by rw [← h1] at ao;exact ao)
     exact Prod.ext h1 h2
def coneNorm (t a b:ℕ) (k:Fin (2*t)):ℤ :=
 ((a:ℤ)+(b:ℤ)+1)^2 +
 2*(t:ℤ)*((a:ℤ)+(b:ℤ)+1)*(2*(t:ℤ)*(b:ℤ)+(k.val:ℤ)) -
 (2*(t:ℤ)*(b:ℤ)+(k.val:ℤ))^2
lemma d25 (t a b:ℕ) (k:Fin (2*t)) :
  coneNorm t a b k=normZ ((t:ℤ)^2+1) (d46 t a b k) :=
 (d10 t a b k).symm
lemma d37 {t:ℕ} (ht:1 ≤ t) (a b:ℕ) (k:Fin (2*t)) :
  0 < coneNorm t a b k:=by
 rw [d25];exact d22 ht a b k
lemma d31 {t:ℕ} (M a b m n:ℕ) (k:Fin (2*t)) :
  ((coneNorm t (M*m+a) (M*n+b) k:ℤ):ZMod M)=((coneNorm t a b k:ℤ):ZMod M):=by
 simp only [coneNorm]
 push_cast
 simp only [natCast_self,zero_mul,zero_add]
lemma d26 {t:ℕ} (a b:ℕ) (k:Fin (2*t)) :
  2 ∣ coneNorm t a b k ↔ (a+b+1+k.val)%2=0:=by
 have h1:coneNorm t a b k=((a:ℤ)+(b:ℤ)+1)^2-(k.val:ℤ)^2 +
   2*((t:ℤ)*((a:ℤ)+(b:ℤ)+1)*(2*(t:ℤ)*(b:ℤ)+(k.val:ℤ)) -
    2*(t:ℤ)^2*(b:ℤ)^2-2*(t:ℤ)*(b:ℤ)*(k.val:ℤ)):=by
  simp only [coneNorm];ring
 rw [h1,XS (dvd_mul_right 2 _)]
 have kh:((a:ℤ)+(b:ℤ)+1)^2-(k.val:ℤ)^2 =
   ((a+b+1+k.val:ℕ):ℤ)*((a:ℤ)+(b:ℤ)+1-(k.val:ℤ)):=by push_cast;ring
 rw [kh]
 constructor
 ·
  intro hd
  rcases Int.prime_two.dvd_mul.mp hd with h | h
  ·
   have:2 ∣ (a+b+1+k.val):=by exact_mod_cast h
   omega
  ·
   obtain ⟨c,hc⟩:=h
   have:((a+b+1+k.val:ℕ):ℤ)=2*(c+(k.val:ℤ)):=by push_cast;linarith
   omega
 ·
  intro hm
  have:(2:ℤ) ∣ ((a+b+1+k.val:ℕ):ℤ):=by exact_mod_cast (Zb hm)
  exact dvd_mul_of_dvd_left this _
lemma d18 {t:ℕ} (j3:Odd t) (a b:ℕ) (k:Fin (2*t)) :
  ((d46 t a b k).re:ZMod 2)=0 ↔ (a+b+1+k.val)%2=0:=by
 rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
 obtain ⟨u,hu⟩:=j3
 have htZ:(t:ℤ)=2*(u:ℤ)+1:=by exact_mod_cast hu
 have e4:(d46 t a b k).re=((a+b+1+k.val:ℕ):ℤ) +
   2*((u:ℤ)*(2*(t:ℤ)*(b:ℤ)+(k.val:ℤ))+(t:ℤ)*(b:ℤ)):=by
  simp only [d46];rw [htZ];push_cast;ring
 rw [e4,cast_ofNat,XS (dvd_mul_right 2 _)]
 constructor
 ·
  intro h
  have hd:2 ∣ (a+b+1+k.val):=by exact_mod_cast h
  exact Nat.mod_eq_zero_of_dvd hd
 · intro h;exact_mod_cast Zb h
private lemma d19 {K:Type} [Field K] [NumberField K] {t:ℕ}
  (i0:2 ≤ t) (j3:Odd t)
  (j:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0 ≃ₐ[ℤ] 𝓞 K)
  {p₁ p₂:ℕ × ℕ × Fin (2*t)}
  (o5:Ideal.span {j (d46 t p₁.1 p₁.2.1 p₁.2.2)}=Ideal.span {j (d46 t p₂.1 p₂.2.1 p₂.2.2)}) :
  p₁=p₂:=by
 obtain ⟨uK,huK⟩:=Ideal.span_singleton_eq_span_singleton.mp o5
 let u:(QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)ˣ:=Units.map j.symm.toRingHom.toMonoidHom uK
 have hu:(u:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)*d46 t p₁.1 p₁.2.1 p₁.2.2 =
   d46 t p₂.1 p₂.2.1 p₂.2.2:=by
  apply j.injective
  rw [map_mul]
  have huj:j (u:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)=(uK:𝓞 K):=by simp [u]
  rw [huj,mul_comm,huK]
 have e5:d46 t p₁.1 p₁.2.1 p₁.2.2≠0:=fun h0=>by
  have:=d22 (by omega) p₁.1 p₁.2.1 p₁.2.2
  rw [h0] at this;simp [normZ] at this
 obtain ⟨p₀,_,df⟩:=d2 i0 j3 (d46 t p₁.1 p₁.2.1 p₁.2.2) e5
 exact (df p₁ ⟨1,by simp⟩).trans (df p₂ ⟨u,hu⟩).symm
lemma d13 {K:Type} [Field K] [NumberField K] {n t:ℕ}
  (i0:2 ≤ t) (j3:Odd t) (e8:2*n=t^2+1)
  (j:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0 ≃ₐ[ℤ] 𝓞 K)
  (fp:NumberField.classNumber K=2) (m:ℕ) (hm:1 ≤ m) :
  Nat.card {I:Ideal (𝓞 K) // I.absNorm=m} =
   Nat.card {p:ℕ × ℕ × Fin (2*t) // (coneNorm t p.1 p.2.1 p.2.2).natAbs=m} +
   Nat.card {p:ℕ × ℕ × Fin (2*t) //
    (p.1+p.2.1+1+p.2.2.val)%2=0 ∧ (coneNorm t p.1 p.2.1 p.2.2).natAbs=2*m}:=by
 classical
 have j7:((t:ℤ)^2+1)=2*(n:ℤ):=by exact_mod_cast e8.symm
 have p8:(0:ZMod 2)^2=(((t:ℤ)^2+1:ℤ):ZMod 2):=by rw [j7];simp [show (2:ZMod 2)=0 from rfl]
 let Q0:=d27 j (by decide:0 < 2) (0:ZMod 2) p8
 have nQ:Q0.absNorm=2:=d5 j (by decide:0 < 2) (0:ZMod 2) p8
 have c67:Q0≠⊥:=Ideal.absNorm_eq_zero_iff.not.mp (by rw [nQ];decide)
 let Q:(Ideal (𝓞 K))⁰:=⟨Q0,Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by rw [nQ];decide)⟩
 have un:Nat.card (ClassGroup (𝓞 K))=2:=by rwa [QE]
 obtain ⟨uCl,_,uniqCl⟩:=(XA 1).mp un
 have nx:ClassGroup.mk0 Q≠1:=fun h=>by
  have:=d11 i0 rfl j nQ (by omega) ((QB Q.prop).mp h)
  norm_num at this
 have b92:Finite {I:Ideal (𝓞 K) // I.absNorm=m} :=
  Xc.mpr (Ideal.finite_setOfPred_absNorm_eq m)
 have d09:Finite {I:Ideal (𝓞 K) // I.absNorm=m ∧ I.IsPrincipal} :=
  Z2                  (λ   I:{I:Ideal (𝓞 K) // I.absNorm=m ∧ I.IsPrincipal}↦ (⟨I.val,I.prop.1⟩:{I:Ideal (𝓞 K) // I.absNorm=m}))
   (λ a b h↦ Subtype.ext (by simpa using congrArg Subtype.val h))
 have d08:Finite {I:Ideal (𝓞 K) // I.absNorm=m ∧ ¬ I.IsPrincipal} :=
  Z2                  (λ   I:{I:Ideal (𝓞 K) // I.absNorm=m ∧ ¬ I.IsPrincipal}↦ (⟨I.val,I.prop.1⟩:{I:Ideal (𝓞 K) // I.absNorm=m}))
   (λ a b h↦ Subtype.ext (by simpa using congrArg Subtype.val h))
 have c6:Nat.card {I:Ideal (𝓞 K) // I.absNorm=m} =
   Nat.card {I:Ideal (𝓞 K) // I.absNorm=m ∧ I.IsPrincipal} +
   Nat.card {I:Ideal (𝓞 K) // I.absNorm=m ∧ ¬ I.IsPrincipal}:=by
  rw [← Nat.card_sum]
  refine QO
   {
    toFun:=fun I=>if h:I.val.IsPrincipal then Sum.inl ⟨I.val,I.prop,h⟩ else Sum.inr ⟨I.val,I.prop,h⟩
    invFun:=Sum.elim (λ I↦ ⟨I.val,I.prop.1⟩) (λ I↦ ⟨I.val,I.prop.1⟩)
    left_inv:=fun I=>by by_cases h:I.val.IsPrincipal <;> simp [h]
    right_inv:=fun x=>by rcases x with ⟨I,h1,h2⟩ | ⟨I,h1,h2⟩ <;> simp [h2] }
 rw [c6]
 have a70:Nat.card {I:Ideal (𝓞 K) // I.absNorm=m ∧ I.IsPrincipal} =
   Nat.card {p:ℕ × ℕ × Fin (2*t) // (coneNorm t p.1 p.2.1 p.2.2).natAbs=m}:=by
  refine (QO (Equiv.ofBijective
   (λ   p:{p:ℕ × ℕ × Fin (2*t) // (coneNorm t p.1 p.2.1 p.2.2).natAbs=m} ↦
    (⟨Ideal.span {j (d46 t p.val.1 p.val.2.1 p.val.2.2)},
     by rw [Ideal.absNorm_span_singleton,d41,← normZ,← d25];exact p.prop,
     ⟨j (d46 t p.val.1 p.val.2.1 p.val.2.2),submodule_span_eq.symm⟩⟩ :
     {I:Ideal (𝓞 K) // I.absNorm=m ∧ I.IsPrincipal})) ?_)).symm
  constructor
  ·
   intro p₁ p₂ a9
   exact Subtype.ext (d19 i0 j3 j (congrArg Subtype.val a9))
  ·
   rintro ⟨I,iw,⟨x,hx⟩⟩
   rw [Xu] at hx
   obtain ⟨z,rfl⟩:=j.surjective x
   have hz:z≠0:=fun h0=>by
    rw [h0,map_zero,Ideal.span_singleton_zero] at hx
    rw [hx,Ideal.absNorm_bot] at iw;omega
   obtain ⟨p,⟨u,hu⟩,_⟩:=d2 i0 j3 z hz
   have o5:Ideal.span {j (d46 t p.1 p.2.1 p.2.2)}=I:=by
    have jc:IsUnit (j (u:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)) :=
     j.toRingHom.isUnit_map u.isUnit
    rw [← hu,map_mul,mul_comm,ZW jc,← hx]
   have u2:(coneNorm t p.1 p.2.1 p.2.2).natAbs=m:=by rw [d25,normZ,← d41 j,← Ideal.absNorm_span_singleton,o5,iw]
   exact ⟨⟨p,u2⟩,Subtype.ext o5⟩
 have a69:Nat.card {I:Ideal (𝓞 K) // I.absNorm=m ∧ ¬ I.IsPrincipal} =
   Nat.card {p:ℕ × ℕ × Fin (2*t) //
    (p.1+p.2.1+1+p.2.2.val)%2=0 ∧ (coneNorm t p.1 p.2.1 p.2.2).natAbs=2*m}:=by
  have rs:∀ p:ℕ × ℕ × Fin (2*t),
    (p.1+p.2.1+1+p.2.2.val)%2=0 ↔ j (d46 t p.1 p.2.1 p.2.2)∈Q0:=fun p=>by
   rw [d6,mul_zero,add_zero,d18 j3]
  have m2:∀ p:{p:ℕ × ℕ × Fin (2*t) //
    (p.1+p.2.1+1+p.2.2.val)%2=0 ∧ (coneNorm t p.1 p.2.1 p.2.2).natAbs=2*m},
    ∃ I:Ideal (𝓞 K),Ideal.span {j (d46 t p.val.1 p.val.2.1 p.val.2.2)}=Q0*I ∧
     I.absNorm=m ∧ ¬ I.IsPrincipal:=by
   intro p
   have s5:Ideal.span {j (d46 t p.val.1 p.val.2.1 p.val.2.2)} ≤ Q0 :=
    Zw.mpr (QD.mpr ((rs p.val).mp p.prop.1))
   obtain ⟨I,hI⟩:=Zm.mpr s5
   have hIn:I.absNorm=m:=by
    have h1:Q0.absNorm*I.absNorm=2*m:=by
     rw [← map_mul,← hI,Ideal.absNorm_span_singleton,d41,← normZ,← d25]
     exact p.prop.2
    rw [nQ] at h1;omega
   have ge:¬ I.IsPrincipal:=by
    intro oe
    have a86:I∈(Ideal (𝓞 K))⁰:=Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by rw [hIn];omega)
    let I0:(Ideal (𝓞 K))⁰:=⟨I,a86⟩
    have zs:ClassGroup.mk0 I0=1:=(QB I0.prop).mpr oe
    have zo:ClassGroup.mk0 (Q*I0)=1 :=
     (QB (Q*I0).prop).mpr
      ⟨j (d46 t p.val.1 p.val.2.1 p.val.2.2),by rw [Xu];exact hI.symm⟩
    rw [map_mul,zs,mul_one] at zo
    exact nx zo
   exact ⟨I,hI,hIn,ge⟩
  let fwd:{p:ℕ × ℕ × Fin (2*t) //
    (p.1+p.2.1+1+p.2.2.val)%2=0 ∧ (coneNorm t p.1 p.2.1 p.2.2).natAbs=2*m} →
    {I:Ideal (𝓞 K) // I.absNorm=m ∧ ¬ I.IsPrincipal} :=
   λ p↦ ⟨(m2 p).choose,(m2 p).choose_spec.2⟩
  refine (QO (Equiv.ofBijective fwd ?_)).symm
  constructor
  ·
   intro p₁ p₂ a9
   have b75:(m2 p₁).choose=(m2 p₂).choose:=congrArg Subtype.val a9
   have o5:Ideal.span {j (d46 t p₁.val.1 p₁.val.2.1 p₁.val.2.2)} =
     Ideal.span {j (d46 t p₂.val.1 p₂.val.2.1 p₂.val.2.2)}:=by
    rw [(m2 p₁).choose_spec.1,(m2 p₂).choose_spec.1,b75]
   exact Subtype.ext (d19 i0 j3 j o5)
  ·
   rintro ⟨I,iw,ge⟩
   let I0:(Ideal (𝓞 K))⁰:=⟨I,Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by rw [iw];omega)⟩
   have b77:ClassGroup.mk0 I0≠1:=fun h=>ge ((QB I0.prop).mp h)
   have jm:ClassGroup.mk0 Q=(ClassGroup.mk0 I0)⁻¹ :=
    (uniqCl _ nx).trans (uniqCl _ (by simpa using b77)).symm
   obtain ⟨x,_,hx⟩:=Xn.mp jm
   obtain ⟨z,rfl⟩:=j.surjective x
   have hz:z≠0:=fun h0=>by
    have h1:(Q0*I).absNorm=2*m:=by rw [map_mul,nQ,iw]
    change Q0*I=Ideal.span {j z} at hx
    rw [hx,h0,map_zero,Ideal.span_singleton_zero,Ideal.absNorm_bot] at h1
    omega
   obtain ⟨p,⟨u,hu⟩,_⟩:=d2 i0 j3 z hz
   have o5:Ideal.span {j (d46 t p.1 p.2.1 p.2.2)}=Q0*I:=by
    have jc:IsUnit (j (u:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0)) :=
     j.toRingHom.isUnit_map u.isUnit
    change Q0*I=Ideal.span {j z} at hx
    rw [← hu,map_mul,mul_comm,ZW jc,← hx]
   have b50:j (d46 t p.1 p.2.1 p.2.2)∈Q0:=by
    have:Ideal.span {j (d46 t p.1 p.2.1 p.2.2)} ≤ Q0:=by rw [o5];exact XL
    exact this (Ideal.mem_span_singleton_self _)
   have a7:(p.1+p.2.1+1+p.2.2.val)%2=0:=(rs p).mpr b50
   have u2:(coneNorm t p.1 p.2.1 p.2.2).natAbs=2*m:=by rw [d25,normZ,← d41 j,← Ideal.absNorm_span_singleton,o5,map_mul,nQ,iw]
   refine ⟨⟨p,a7,u2⟩,Subtype.ext ?_⟩
   dsimp only [fwd]
   have xe:Q0*(m2 ⟨p,a7,u2⟩).choose=Q0*I:=by rw [← (m2 ⟨p,a7,u2⟩).choose_spec.1,o5]
   exact mul_left_cancel₀ (by rwa [XK]) xe
 rw [a70,a69]
def shintaniTerm (t M a b:ℕ) (k:Fin (2*t)):ℝ :=
 let x₁:ℝ:=((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ)
 let x₂:ℝ:=((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ)
 (x₁-1/2)*(x₂-1/2) +
  ((2*(t:ℝ)^2+1)/2)*((x₁^2-x₁+1/6)+(x₂^2-x₂+1/6))
private lemma d23 {η x₁ x₂:ℝ} (hη:1 < η)
  (k5:0 < x₁) (i6:x₁ ≤ 1) (o8:0 ≤ x₂) {s:ℂ} (hs:1 < s.re) :
  Summable (λ p:ℕ × ℕ ↦
   ‖(((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*η) *
    (((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*η⁻¹):ℝ):ℂ)^(-s)‖):=by
 have a13:0 < η:=by linarith
 have c99:0 < η⁻¹:=Qx.mpr a13
 have ct:Summable (λ m:ℕ↦ ((m:ℝ)+x₁)^(-s.re)):=by
  have h:=(HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ⟨k5.le,i6⟩ hs).summable.norm
  refine h.congr λ m↦ ?_
  have f5:0 < (m:ℝ)+x₁:=by positivity
  rw [norm_div,norm_one,one_div]
  have e0:((m:ℂ)+(x₁:ℂ))=(((m:ℝ)+x₁:ℝ):ℂ):=by push_cast;rfl
  rw [e0,Q8 f5,← QL f5.le]
 have n7:Summable (λ m:ℕ↦ (((m:ℝ)+x₁)^(-s.re))^2):=by
  have h2s:1 < (2*s).re:=by simp;linarith
  have h:=(HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ⟨k5.le,i6⟩ h2s).summable.norm
  refine h.congr λ m↦ ?_
  have f5:0 < (m:ℝ)+x₁:=by positivity
  rw [norm_div,norm_one,one_div]
  have e0:((m:ℂ)+(x₁:ℂ))=(((m:ℝ)+x₁:ℝ):ℂ):=by push_cast;rfl
  rw [e0,Q8 f5,← QL f5.le,← rpow_natCast,
    ← rpow_mul f5.le]
  congr 1;simp;ring
 have wn:Summable (λ n:ℕ↦ (((n:ℝ)+1)*η⁻¹)^(-s.re)):=by
  have h:=(HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a:=1) ⟨zero_le_one,le_rfl⟩ hs).summable.norm
  have h':Summable (λ n:ℕ↦ ((n:ℝ)+1)^(-s.re)):=h.congr λ n↦ by
   have v9:0 < (n:ℝ)+1:=by positivity
   rw [norm_div,norm_one,one_div]
   have e0:((n:ℂ)+((1:ℝ):ℂ))=(((n:ℝ)+1:ℝ):ℂ):=by push_cast;rfl
   rw [e0,Q8 v9,← QL v9.le]
  exact (h'.mul_right ((η⁻¹)^(-s.re))).congr λ n↦ by rw [ZV (by positivity) (by positivity)]
 have a53:Summable (λ p:ℕ × ℕ↦ (((p.1:ℝ)+x₁)^(-s.re))*(((p.2:ℝ)+1)*η⁻¹)^(-s.re)) :=
  ZI ct wn (λ _↦ Qg (by positivity) _) (λ _↦ Qg (by positivity) _)
 let f:ℕ × ℕ→ ℝ:=fun p =>
  ‖(((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*η) *
   (((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*η⁻¹):ℝ):ℂ)^(-s)‖
 have yq:∀ m:ℕ,f (m,0) ≤ (((m:ℝ)+x₁)^(-s.re))^2:=by
  intro m
  have f5:0 < (m:ℝ)+x₁:=by positivity
  have hA:0 < (m:ℝ)+x₁+((0:ℕ)+x₂)*η:=by positivity
  have hB:0 < (m:ℝ)+x₁+((0:ℕ)+x₂)*η⁻¹:=by positivity
  have b0:0 < ((m:ℝ)+x₁+((0:ℕ)+x₂)*η)*((m:ℝ)+x₁+((0:ℕ)+x₂)*η⁻¹):=mul_pos hA hB
  simp only [f]
  rw [Q8 b0,neg_re,QL b0.le,
    QL f5.le,inv_pow,inv_le_inv₀ (QC b0 _) (pow_pos (QC f5 _) 2)]
  rw [← rpow_natCast,← rpow_mul f5.le,mul_comm s.re,rpow_mul f5.le,rpow_natCast]
  refine Zh (by positivity) ?_ (by linarith)
  have h1:(m:ℝ)+x₁ ≤ (m:ℝ)+x₁+((0:ℕ)+x₂)*η:=by
   have:0 ≤ ((0:ℕ)+x₂)*η:=by positivity
   linarith
  have h2:(m:ℝ)+x₁ ≤ (m:ℝ)+x₁+((0:ℕ)+x₂)*η⁻¹:=by
   have:0 ≤ ((0:ℕ)+x₂)*η⁻¹:=by positivity
   linarith
  rw [sq];exact mul_le_mul h1 h2 f5.le hA.le
 have yp:∀ p:ℕ × ℕ,f (p.1,p.2+1) ≤ (((p.1:ℝ)+x₁)^(-s.re))*(((p.2:ℝ)+1)*η⁻¹)^(-s.re):=by
  rintro ⟨m,n⟩
  have f5:0 < (m:ℝ)+x₁:=by positivity
  have hA:0 < (m:ℝ)+x₁+((n+1:ℕ)+x₂)*η:=by positivity
  have hB:0 < (m:ℝ)+x₁+((n+1:ℕ)+x₂)*η⁻¹:=by positivity
  have b0:0 < ((m:ℝ)+x₁+((n+1:ℕ)+x₂)*η)*((m:ℝ)+x₁+((n+1:ℕ)+x₂)*η⁻¹):=mul_pos hA hB
  simp only [f]
  rw [Q8 b0,neg_re,QL b0.le,
    QL f5.le,QL (by positivity),← mul_inv,
    inv_le_inv₀ (QC b0 _)
     (mul_pos (QC f5 _) (QC (by positivity) _)),
    ← ZV f5.le (by positivity)]
  refine Zh (by positivity) ?_ (by linarith)
  have h1:(m:ℝ)+x₁ ≤ (m:ℝ)+x₁+((n+1:ℕ)+x₂)*η:=by
   have:0 ≤ (((n+1:ℕ):ℝ)+x₂)*η:=by positivity
   linarith
  have h2:((n:ℝ)+1)*η⁻¹ ≤ (m:ℝ)+x₁+((n+1:ℕ)+x₂)*η⁻¹:=by
   push_cast;nlinarith
  exact mul_le_mul h1 h2 (by positivity) hA.le
 have hf0:Summable (λ m:ℕ↦ f (m,0)) :=
  Xv (λ _↦ norm_nonneg _) yq n7
 have hf1:Summable (λ p:ℕ × ℕ↦ f (p.1,p.2+1)) :=
  Xv (λ _↦ norm_nonneg _) yp a53
 let f0:ℕ × ℕ→ ℝ:=fun p=>if p.2=0 then f p else 0
 let f1:ℕ × ℕ→ ℝ:=fun p=>if p.2=0 then 0 else f p
 have b27:Summable f0:=by
  refine ⟨∑' m:ℕ,f (m,0),(Function.Injective.hasSum_iff (g:=fun m:ℕ=>(m,0)) (f:=f0)
   (λ a b h↦ (Prod.mk.inj h).1) ?_).mp ?_⟩
  ·
   rintro ⟨m,_ | n⟩ e5
   · exact (e5 ⟨m,rfl⟩).elim
   · simp [f0]
  · simpa [Zq,f0] using hf0.hasSum
 have b26:Summable f1:=by
  refine ⟨∑' p:ℕ × ℕ,f (p.1,p.2+1),(Function.Injective.hasSum_iff (g:=fun p:ℕ × ℕ=>(p.1,p.2+1)) (f:=f1)
   (λ a b h↦ Prod.ext (Prod.mk.inj h).1 (Nat.succ.inj (Prod.mk.inj h).2)) ?_).mp ?_⟩
  ·
   rintro ⟨m,_ | n⟩ e5
   · simp [f1]
   · exact (e5 ⟨(m,n),rfl⟩).elim
  · simpa [Zq,f1] using hf1.hasSum
 exact (b27.add b26).congr λ p↦ by simp only [f0,f1];split_ifs <;> simp only [add_zero,zero_add] <;> rfl
private def d34 (t M:ℕ) (hM:0 < M) :
  ((Fin (2*t) × Fin M × Fin M) × (ℕ × ℕ)) ≃ (ℕ × ℕ × Fin (2*t)) where
 toFun:=fun ⟨⟨k,a,b⟩,⟨u,v⟩⟩=>(M*u+a.val,M*v+b.val,k)
 invFun:=fun ⟨m,n,k⟩=>((k,⟨m%M,Ql m hM⟩,⟨n%M,Ql n hM⟩),(m/M,n/M))
 left_inv:=fun ⟨⟨k,a,b⟩,⟨u,v⟩⟩=>by
  ext
  · rfl
  · simp [Qd a.isLt]
  · simp [Qd b.isLt]
  · simp [ZL hM,ZE a.isLt]
  · simp [ZL hM,ZE b.isLt]
 right_inv:=fun ⟨m,n,k⟩=>by
  ext
  · exact Ze m M
  · exact Ze n M
  · rfl
private lemma d20 {t:ℕ} (ht:1 ≤ t) {M:ℕ} (hM:0 < M) (a b:ℕ) (k:Fin (2*t)) (u v:ℕ) :
  ((coneNorm t (M*u+a) (M*v+b) k).natAbs:ℝ) =
   ((M^2:ℕ):ℝ) *
    ((((u:ℝ)+((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ)) +
     ((v:ℝ)+((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ))*d49 t) *
    (((u:ℝ)+((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ)) +
     ((v:ℝ)+((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ))*(d49 t)⁻¹)):=by
 have e9:=d37 ht (M*u+a) (M*v+b) k
 have h1:((coneNorm t (M*u+a) (M*v+b) k).natAbs:ℤ)=coneNorm t (M*u+a) (M*v+b) k :=
  Int.natAbs_of_nonneg e9.le
 have e0:((coneNorm t (M*u+a) (M*v+b) k).natAbs:ℝ) =
   (coneNorm t (M*u+a) (M*v+b) k:ℝ):=by
  rw [← Int.cast_natCast (R:=ℝ),h1]
 rw [e0,d25,← emb₁_mul_emb₂,emb₁_coneElem (by omega),emb₂_coneElem (by omega)]
 have b71:(M:ℝ)≠0:=Zg.mpr hM.ne'
 push_cast;field_simp [b71];ring
private lemma tsum_cone_g₁ {t q:ℕ} [NeZero q] (i0:2 ≤ t) (c4:0 < q)
  (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:1 < s.re) :
  let g₁:ℕ × ℕ × Fin (2*t)→ ℂ:=fun p =>
   χ ((coneNorm t p.1 p.2.1 p.2.2).natAbs:ZMod q)*((coneNorm t p.1 p.2.1 p.2.2).natAbs:ℂ)^(-s)
  Summable g₁ ∧
  ∑' p,g₁ p =
   ∑ k:Fin (2*t),∑ a:Fin q,∑ b:Fin q,
    χ ((coneNorm t a.val b.val k:ℤ):ZMod q)*(((q^2:ℕ):ℝ):ℂ)^(-s) *
     ∑' p:ℕ × ℕ,
      ((((((p.1:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)) +
       ((p.2:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ))*d49 t) *
       (((p.1:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)) +
       ((p.2:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ))*(d49 t)⁻¹)):ℝ):ℂ)^(-s):=by
 intro g₁
 have o7:1 < d49 t:=d32 (by omega)
 have fd:∀ (k:Fin (2*t)) (a b:Fin q) (p:ℕ × ℕ),
   g₁ (d34 t q c4 ((k,a,b),p)) =
    χ ((coneNorm t a.val b.val k:ℤ):ZMod q)*(((q^2:ℕ):ℝ):ℂ)^(-s) *
    ((((((p.1:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)) +
     ((p.2:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ))*d49 t) *
     (((p.1:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)) +
     ((p.2:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ))*(d49 t)⁻¹)):ℝ):ℂ)^(-s):=by
  intro k a b ⟨u,v⟩
  dsimp only [g₁,d34,Equiv.coe_fn_mk]
  have e9:=d37 (by omega:1 ≤ t) (q*u+a.val) (q*v+b.val) k
  have z8:((coneNorm t (q*u+a.val) (q*v+b.val) k).natAbs:ZMod q) =
    ((coneNorm t a.val b.val k:ℤ):ZMod q):=by
   rw [← Int.cast_natCast,Int.natAbs_of_nonneg e9.le,d31]
  rw [z8,← ofReal_natCast,d20 (by omega) c4 a.val b.val k u v,ofReal_mul]
  have aa:(k.val:ℝ)/(2*(t:ℝ)) < 1:=(Zs (by positivity)).mpr (by exact_mod_cast k.isLt)
  have h1:0 < (u:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ):=by
   have:0 < ((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ) :=
    div_pos (by linarith [QU (α:=ℝ) a.val]) (ZP.mpr c4)
   linarith [QU (α:=ℝ) u]
  have h2:0 ≤ (v:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ):=by positivity
  have h3:0 < d49 t:=by linarith
  have h4:0 < (d49 t)⁻¹:=Qx.mpr h3
  rw [Complex.mul_cpow_ofReal_nonneg (by positivity) (Qk (by positivity) (by positivity)),mul_assoc]
 have s7:∀ r:Fin (2*t) × Fin q × Fin q,
   Summable (λ p:ℕ × ℕ↦ g₁ (d34 t q c4 (r,p))):=by
  rintro ⟨k,a,b⟩
  simp_rw [fd k a b]
  have a8:(0:ℝ) < (q:ℝ):=ZP.mpr c4
  have aa:(k.val:ℝ)/(2*(t:ℝ)) < 1:=(Zs (by positivity)).mpr (by exact_mod_cast k.isLt)
  have xr:0 ≤ (k.val:ℝ)/(2*(t:ℝ)):=by positivity
  have k5:0 < ((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ) :=
   div_pos (by linarith [QU (α:=ℝ) a.val]) a8
  have i6:((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ) ≤ 1:=by
   rw [ZX a8];have n4:(a.val:ℝ)+1 ≤ (q:ℝ):=by exact_mod_cast a.isLt
   linarith
  have o8:0 ≤ ((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ):=Z5 (by positivity) a8.le
  exact (XO (d23 o7 k5 i6 o8 hs)).mul_left _
 have u4:Summable g₁:=by
  rw [← (d34 t q c4).summable_iff]
  exact ((Xz (f:=fun x=>‖g₁ (d34 t q c4 x)‖) (λ _↦ norm_nonneg _)).mpr
   ⟨λ r↦ (s7 r).norm,summable_of_hasFiniteSupport (Set.toFinite _)⟩).of_norm
 refine ⟨u4,?_⟩
 rw [← (d34 t q c4).tsum_eq g₁]
 have wg:Summable (λ x:(Fin (2*t) × Fin q × Fin q) × (ℕ × ℕ)↦ g₁ (d34 t q c4 x)) :=
  (d34 t q c4).summable_iff.mpr u4
 rw [wg.tsum_prod' s7,tsum_fintype,Zr]
 simp_rw [Zr]
 refine Qb rfl λ k _↦ Qb rfl λ a _↦ Qb rfl λ b _↦ ?_
 simp_rw [fd k a b,tsum_mul_left]
private def d50 (t q:ℕ) (χ:DirichletCharacter ℂ q) (s:ℂ) (p:ℕ × ℕ × Fin (2*t)):ℂ :=
 if (p.1+p.2.1+1+p.2.2.val)%2=0 then
  χ ((coneNorm t p.1 p.2.1 p.2.2).natAbs:ZMod q)*(((coneNorm t p.1 p.2.1 p.2.2).natAbs/2:ℕ):ℂ)^(-s)
 else 0
private lemma hg₂_term_eq {t q:ℕ} [NeZero q] (i0:2 ≤ t) (c4:0 < q) (e3:0 < 2*q)
  (χ:DirichletCharacter ℂ q) (s:ℂ) (k:Fin (2*t)) (a b:Fin (2*q)) (p:ℕ × ℕ) :
  d50 t q χ s (d34 t (2*q) e3 ((k,a,b),p)) =
   if (a.val+b.val+1+k.val)%2=0 then
    χ ((coneNorm t a.val b.val k:ℤ):ZMod q)*(((2*q^2:ℕ):ℝ):ℂ)^(-s) *
    ((((((p.1:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)) +
     ((p.2:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ))*d49 t) *
     (((p.1:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)) +
     ((p.2:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ))*(d49 t)⁻¹)):ℝ):ℂ)^(-s)
   else 0:=by
 rcases p with ⟨u,v⟩
 have o7:1 < d49 t:=d32 (by omega)
 dsimp only [d50,d34,Equiv.coe_fn_mk]
 have r8:((2*q*u+a.val+(2*q*v+b.val)+1+k.val)%2=0) ↔
   ((a.val+b.val+1+k.val)%2=0):=by
  have h1:2*q*u+a.val+(2*q*v+b.val)+1+k.val =
    (a.val+b.val+1+k.val)+2*(q*(u+v)):=by ring
  rw [h1,Z8]
 by_cases a7:(a.val+b.val+1+k.val)%2=0
 ·
  rw [QZ (r8.mpr a7),QZ a7]
  have e9:=d37 (by omega:1 ≤ t) (2*q*u+a.val) (2*q*v+b.val) k
  have q5:2 ∣ (coneNorm t (2*q*u+a.val) (2*q*v+b.val) k).natAbs:=by
   have hd:=(d26 (2*q*u+a.val) (2*q*v+b.val) k).mpr (r8.mpr a7)
   rw [← Int.natAbs_of_nonneg e9.le] at hd;exact_mod_cast hd
  have z8:((coneNorm t (2*q*u+a.val) (2*q*v+b.val) k).natAbs:ZMod q) =
    ((coneNorm t a.val b.val k:ℤ):ZMod q):=by
   rw [← Int.cast_natCast,Int.natAbs_of_nonneg e9.le]
   have h1:2*q*u+a.val=q*(2*u)+a.val:=by ring
   have h2:2*q*v+b.val=q*(2*v)+b.val:=by ring
   rw [h1,h2,d31]
  rw [z8]
  have a56:(((coneNorm t (2*q*u+a.val) (2*q*v+b.val) k).natAbs/2:ℕ):ℝ) =
    ((coneNorm t (2*q*u+a.val) (2*q*v+b.val) k).natAbs:ℝ)/2:=by
   obtain ⟨c,hc⟩:=q5;rw [hc,X0 c two_pos];push_cast;ring
  rw [← ofReal_natCast,a56,d20 (by omega) e3 a.val b.val k u v]
  have b84:(((2*q)^2:ℕ):ℝ)/2=((2*q^2:ℕ):ℝ):=by push_cast;ring
  rw [mul_div_right_comm,b84,ofReal_mul]
  have aa:(k.val:ℝ)/(2*(t:ℝ)) < 1:=(Zs (by positivity)).mpr (by exact_mod_cast k.isLt)
  have h1:0 < (u:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ):=by
   have:0 < ((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ) :=
    div_pos (by linarith [QU (α:=ℝ) a.val]) (ZP.mpr e3)
   linarith [QU (α:=ℝ) u]
  have h2:0 ≤ (v:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ):=by positivity
  have h3:0 < d49 t:=by linarith
  have h4:0 < (d49 t)⁻¹:=Qx.mpr h3
  rw [Complex.mul_cpow_ofReal_nonneg (QU _)
   (Qk (add_nonneg h1.le (Qk h2 h3.le)) (add_nonneg h1.le (Qk h2 h4.le))),mul_assoc]
 · rw [Q3 (r8.not.mpr a7),Q3 a7]
private lemma tsum_cone_g₂ {t q:ℕ} [NeZero q] (i0:2 ≤ t) (c4:0 < q)
  (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:1 < s.re) :
  Summable (d50 t q χ s) ∧
  ∑' p,d50 t q χ s p =
   ∑ k:Fin (2*t),∑ a:Fin (2*q),∑ b:Fin (2*q),
    if (a.val+b.val+1+k.val)%2=0 then
     χ ((coneNorm t a.val b.val k:ℤ):ZMod q)*(((2*q^2:ℕ):ℝ):ℂ)^(-s) *
      ∑' p:ℕ × ℕ,
       ((((((p.1:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)) +
        ((p.2:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ))*d49 t) *
        (((p.1:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)) +
        ((p.2:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ))*(d49 t)⁻¹)):ℝ):ℂ)^(-s)
    else 0:=by
 have e3:0 < 2*q:=by omega
 have o7:1 < d49 t:=d32 (by omega)
 have s6:∀ r:Fin (2*t) × Fin (2*q) × Fin (2*q),
   Summable (λ p:ℕ × ℕ↦ d50 t q χ s (d34 t (2*q) e3 (r,p))):=by
  rintro ⟨k,a,b⟩
  have b57:(λ p:ℕ × ℕ↦ d50 t q χ s (d34 t (2*q) e3 ((k,a,b),p)))=fun p =>
    if (a.val+b.val+1+k.val)%2=0 then
     χ ((coneNorm t a.val b.val k:ℤ):ZMod q)*(((2*q^2:ℕ):ℝ):ℂ)^(-s) *
     ((((((p.1:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)) +
      ((p.2:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ))*d49 t) *
      (((p.1:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)) +
      ((p.2:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ))*(d49 t)⁻¹)):ℝ):ℂ)^(-s)
    else 0:=funext λ p↦ hg₂_term_eq i0 c4 e3 χ s k a b p
  rw [b57]
  by_cases a7:(a.val+b.val+1+k.val)%2=0
  ·
   simp only [a7,↓reduceIte]
   have a8:(0:ℝ) < ((2*q:ℕ):ℝ):=ZP.mpr e3
   have aa:(k.val:ℝ)/(2*(t:ℝ)) < 1:=(Zs (by positivity)).mpr (by exact_mod_cast k.isLt)
   have xr:0 ≤ (k.val:ℝ)/(2*(t:ℝ)):=by positivity
   have k5:0 < ((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ) :=
    div_pos (by linarith [QU (α:=ℝ) a.val]) a8
   have i6:((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ) ≤ 1:=by
    rw [ZX a8];have n4:(a.val:ℝ)+1 ≤ ((2*q:ℕ):ℝ):=by exact_mod_cast a.isLt
    linarith
   have o8:0 ≤ ((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ):=Z5 (by positivity) a8.le
   exact (XO (d23 o7 k5 i6 o8 hs)).mul_left _
  · simp only [a7,↓reduceIte];exact summable_zero
 have u3:Summable (d50 t q χ s):=by
  rw [← (d34 t (2*q) e3).summable_iff]
  exact ((Xz (f:=fun x=>‖d50 t q χ s (d34 t (2*q) e3 x)‖) (λ _↦ norm_nonneg _)).mpr
   ⟨λ r↦ (s6 r).norm,summable_of_hasFiniteSupport (Set.toFinite _)⟩).of_norm
 refine ⟨u3,?_⟩
 rw [← (d34 t (2*q) e3).tsum_eq (d50 t q χ s)]
 have wg:Summable (λ x:(Fin (2*t) × Fin (2*q) × Fin (2*q)) × (ℕ × ℕ)↦ d50 t q χ s (d34 t (2*q) e3 x)) :=
  ((d34 t (2*q) e3).summable_iff (f:=d50 t q χ s)).mpr u3
 rw [wg.tsum_prod' s6,tsum_fintype,Zr]
 simp_rw [Zr]
 refine Qb rfl λ k _↦ Qb rfl λ a _↦ Qb rfl λ b _↦ ?_
 rw [ZH (λ p↦ hg₂_term_eq i0 c4 e3 χ s k a b p)]
 by_cases a7:(a.val+b.val+1+k.val)%2=0
 · simp only [a7,↓reduceIte,tsum_mul_left]
 · simp only [a7,↓reduceIte,tsum_zero]
private lemma d4 {K:Type} [Field K] [NumberField K] {n t q:ℕ}
  [Fact n.Prime] [NeZero q]
  (i0:2 ≤ t) (j3:Odd t) (e8:2*n=t^2+1) (s0:n%4=1)
  (j:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0 ≃ₐ[ℤ] 𝓞 K)
  (fp:NumberField.classNumber K=2) (c4:0 < q)
  (χ:DirichletCharacter ℂ q)
  (χ':DirichletCharacter ℂ (q*(8*n))) (q2:∀ m:ℕ,χ' m=χ m*chiK n m)
  {s:ℂ} (hs:1 < s.re) :
  χ 2*(DirichletCharacter.LFunction χ s*DirichletCharacter.LFunction χ' s) =
   χ 2*(∑ k:Fin (2*t),∑ a:Fin q,∑ b:Fin q,
    χ ((coneNorm t a.val b.val k:ℤ):ZMod q)*(((q^2:ℕ):ℝ):ℂ)^(-s) *
     ∑' p:ℕ × ℕ,
      ((((((p.1:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)) +
       ((p.2:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ))*d49 t) *
       (((p.1:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)) +
       ((p.2:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ))*(d49 t)⁻¹)):ℝ):ℂ)^(-s)) +
   (∑ k:Fin (2*t),∑ a:Fin (2*q),∑ b:Fin (2*q),
    if (a.val+b.val+1+k.val)%2=0 then
     χ ((coneNorm t a.val b.val k:ℤ):ZMod q)*(((2*q^2:ℕ):ℝ):ℂ)^(-s) *
      ∑' p:ℕ × ℕ,
       ((((((p.1:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)) +
        ((p.2:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ))*d49 t) *
        (((p.1:ℝ)+((a.val:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)) +
        ((p.2:ℝ)+((b.val:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ))*(d49 t)⁻¹)):ℝ):ℂ)^(-s)
    else 0):=by
 have p3:n.Prime:=Fact.out
 haveI:NeZero (q*(8*n)):=⟨mul_ne_zero c4.ne' (mul_ne_zero (by decide) p3.ne_zero)⟩
 have j7:((t:ℤ)^2+1)=2*(n:ℤ):=by exact_mod_cast e8.symm
 have dk:DirichletCharacter.LFunction χ s*DirichletCharacter.LFunction χ' s =
   LSeries (λ m:ℕ↦ χ m*(Nat.card {I:Ideal (𝓞 K) // I.absNorm=m} : ℂ)) s:=by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs,DirichletCharacter.LFunction_eq_LSeries χ' hs,
    ← LSeries_convolution' (ZMod.LSeriesSummable_of_one_lt_re χ hs) (ZMod.LSeriesSummable_of_one_lt_re χ' hs)]
  refine LSeries_congr (s:=s) λ {m} hm↦ ?_
  rw [LSeries.convolution_def]
  change ∑ x∈m.divisorsAntidiagonal,χ x.1*χ' x.2=χ m*(Nat.card {I:Ideal (𝓞 K) // I.absNorm=m} : ℂ)
  rw [Nat.sum_divisorsAntidiagonal' (f:=fun a b=>χ a*χ' b)]
  have k0:∀ d∈m.divisors,χ (m/d)*χ' d=χ m*chiK n d:=fun d hd=>by rw [q2,← mul_assoc,← map_mul,← cast_mul,Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
  rw [Qb rfl k0,← mul_sum]
  congr 1
  have e0:((Nat.card {I:Ideal (𝓞 K) // I.absNorm=m} : ℤ):ℂ) =
    (∑ e∈m.divisors,chiK_int n e:ℤ) :=
   congrArg (Int.cast:ℤ→ ℂ) (d29 s0 j7 j m (Z6 hm))
  simpa [chiK] using e0.symm
 let g₁:ℕ × ℕ × Fin (2*t)→ ℂ:=fun p =>
  χ ((coneNorm t p.1 p.2.1 p.2.2).natAbs:ZMod q)*((coneNorm t p.1 p.2.1 p.2.2).natAbs:ℂ)^(-s)
 let g₂:ℕ × ℕ × Fin (2*t)→ ℂ:=d50 t q χ s
 obtain ⟨u4,dh⟩:=tsum_cone_g₁ i0 c4 χ hs
 obtain ⟨u3,ji⟩:=tsum_cone_g₂ i0 c4 χ hs
 have a50:HasSum (λ m:ℕ ↦
   LSeries.term (λ m↦ χ m*(Nat.card {p:ℕ × ℕ × Fin (2*t) // (coneNorm t p.1 p.2.1 p.2.2).natAbs=m} : ℂ)) s m)
   (∑' p,g₁ p):=by
  have hf:=u4.hasSum.tsum_fiberwise (λ p:ℕ × ℕ × Fin (2*t)↦ (coneNorm t p.1 p.2.1 p.2.2).natAbs)
  refine hf.congr_fun λ m↦ ?_
  by_cases f5:m=0
  ·
   subst f5;simp only [XJ]
   haveI:IsEmpty ↑((λ p:ℕ × ℕ × Fin (2*t)↦ (coneNorm t p.1 p.2.1 p.2.2).natAbs) ⁻¹' {0}) :=
    ⟨λ p↦ (d37 (by omega:1 ≤ t) p.val.1 p.val.2.1 p.val.2.2).ne'
     (Int.natAbs_eq_zero.mp (Qt.mp p.prop))⟩
   exact (tsum_empty).symm
  ·
   simp only [ZF f5]
   have a48:Finite {I:Ideal (𝓞 K) // I.absNorm=m} :=
    Xc.mpr (Ideal.finite_setOfPred_absNorm_eq m)
   have pq:Finite ↑((λ p:ℕ × ℕ × Fin (2*t)↦ (coneNorm t p.1 p.2.1 p.2.2).natAbs) ⁻¹' {m}) :=
    Z2                  (λ   p:↑((λ   p:ℕ × ℕ × Fin (2*t)↦ (coneNorm t p.1 p.2.1 p.2.2).natAbs) ⁻¹' {m}) ↦
     (⟨Ideal.span {j (d46 t p.val.1 p.val.2.1 p.val.2.2)},by
      rw [Ideal.absNorm_span_singleton,d41,← normZ,← d25]
      exact Qt.mp p.prop⟩ :
      {I:Ideal (𝓞 K) // I.absNorm=m}))
     (λ p₁ p₂ h↦ Subtype.ext (d19 i0 j3 j (by simpa using congrArg Subtype.val h)))
   letI:Fintype ↑((λ p:ℕ × ℕ × Fin (2*t)↦ (coneNorm t p.1 p.2.1 p.2.2).natAbs) ⁻¹' {m}) :=
    Fintype.ofFinite _
   rw [tsum_fintype]
   have q0:∀ p:↑((λ p:ℕ × ℕ × Fin (2*t)↦ (coneNorm t p.1 p.2.1 p.2.2).natAbs) ⁻¹' {m}),
     g₁ p.val=χ m*(m:ℂ)^(-s):=fun p=>by
    have hp:(coneNorm t p.val.1 p.val.2.1 p.val.2.2).natAbs=m:=Qt.mp p.prop
    simp only [g₁,hp]
   have um:Nat.card ↑((λ p:ℕ × ℕ × Fin (2*t)↦ (coneNorm t p.1 p.2.1 p.2.2).natAbs) ⁻¹' {m}) =
     Nat.card {p:ℕ × ℕ × Fin (2*t) // (coneNorm t p.1 p.2.1 p.2.2).natAbs=m}:=rfl
   rw [Qb rfl (λ p _↦ q0 p),sum_const,Finset.card_univ,nsmul_eq_mul,
     ← QE,cpow_neg,← QM]
   rw [um]
   ring
 have a49:HasSum   (λ m:ℕ ↦
   χ 2*LSeries.term (λ m↦ χ m *
    (Nat.card {p:ℕ × ℕ × Fin (2*t) //
     (p.1+p.2.1+1+p.2.2.val)%2=0 ∧ (coneNorm t p.1 p.2.1 p.2.2).natAbs=2*m} : ℂ)) s m)
   (∑' p,g₂ p):=by
  have hf:=u3.hasSum.tsum_fiberwise (λ p:ℕ × ℕ × Fin (2*t)↦ (coneNorm t p.1 p.2.1 p.2.2).natAbs/2)
  refine hf.congr_fun λ m↦ ?_
  by_cases f5:m=0
  ·
   subst f5;simp only [XJ,mul_zero]
   have q3:∀ p:↑((λ p:ℕ × ℕ × Fin (2*t)↦ (coneNorm t p.1 p.2.1 p.2.2).natAbs/2) ⁻¹' {0}),
     g₂ p.val=0:=fun p=>by
    by_cases a7:(p.val.1+p.val.2.1+1+p.val.2.2.val)%2=0
    ·
     exfalso
     have e9:=d37 (by omega:1 ≤ t) p.val.1 p.val.2.1 p.val.2.2
     have fh:2 ∣ (coneNorm t p.val.1 p.val.2.1 p.val.2.2).natAbs:=by
      have:=(d26 p.val.1 p.val.2.1 p.val.2.2).mpr a7
      rw [← Int.natAbs_of_nonneg e9.le] at this;exact_mod_cast this
     have e18:2 ≤ (coneNorm t p.val.1 p.val.2.1 p.val.2.2).natAbs :=
      Q4 (Int.natAbs_pos.mpr e9.ne') fh
     have be:(coneNorm t p.val.1 p.val.2.1 p.val.2.2).natAbs/2=0:=Qt.mp p.prop
     omega
    · simp [g₂,d50,a7]
   rw [ZH q3,tsum_zero]
  ·
   simp only [ZF f5]
   have a48:Finite {I:Ideal (𝓞 K) // I.absNorm=2*m} :=
    Xc.mpr (Ideal.finite_setOfPred_absNorm_eq (2*m))
   let S:={p:ℕ × ℕ × Fin (2*t) //
    (p.1+p.2.1+1+p.2.2.val)%2=0 ∧ (coneNorm t p.1 p.2.1 p.2.2).natAbs=2*m}
   have pq:Finite S:=Z2
    (λ p:S↦ (⟨Ideal.span {j (d46 t p.val.1 p.val.2.1 p.val.2.2)},by
     rw [Ideal.absNorm_span_singleton,d41,← normZ,← d25];exact p.prop.2⟩ :
     {I:Ideal (𝓞 K) // I.absNorm=2*m}))
    (λ p₁ p₂ h↦ Subtype.ext (d19 i0 j3 j (by simpa using congrArg Subtype.val h)))
   let T:=↑((λ p:ℕ × ℕ × Fin (2*t)↦ (coneNorm t p.1 p.2.1 p.2.2).natAbs/2) ⁻¹' {m})
   let emb:S→ T:=fun p=>⟨p.val,Qt.mpr (by dsimp only;rw [p.prop.2];omega)⟩
   have pv:Function.Injective emb:=fun a b h=>Subtype.ext (by simpa [emb] using congrArg Subtype.val h)
   have mh:(∑' p:T,g₂ p.val)=∑' p:S,g₂ (emb p).val:=by
    symm
    exact Function.Injective.tsum_eq (f:=fun x:T=>g₂ x.val) pv λ x hx↦ by
     by_cases a7:(x.val.1+x.val.2.1+1+x.val.2.2.val)%2=0
     ·
      have e9:=d37 (by omega:1 ≤ t) x.val.1 x.val.2.1 x.val.2.2
      have fh:2 ∣ (coneNorm t x.val.1 x.val.2.1 x.val.2.2).natAbs:=by
       have:=(d26 x.val.1 x.val.2.1 x.val.2.2).mpr a7
       rw [← Int.natAbs_of_nonneg e9.le] at this;exact_mod_cast this
      have h2m:(coneNorm t x.val.1 x.val.2.1 x.val.2.2).natAbs=2*m:=by
       obtain ⟨c,hc⟩:=fh
       have dt:(coneNorm t x.val.1 x.val.2.1 x.val.2.2).natAbs/2=m:=Qt.mp x.prop
       rw [hc] at dt;omega
      exact ⟨⟨x.val,a7,h2m⟩,Subtype.ext rfl⟩
     · exact (hx (by simp [g₂,d50,a7])).elim
   rw [show (∑' b:T,g₂ b.val)=∑' p:S,g₂ (emb p).val from mh]
   letI:Fintype S:=Fintype.ofFinite S
   rw [tsum_fintype]
   have q0:∀ p:S,g₂ (emb p).val=χ 2*(χ m*(m:ℂ)^(-s)):=fun p=>by
    simp only [g₂,d50,emb,p.prop.1,↓reduceIte,p.prop.2,X0 m two_pos,
     cast_mul,cast_ofNat,map_mul,mul_assoc]
   simp_rw [q0,sum_const,Finset.card_univ,nsmul_eq_mul,← QE,
     cpow_neg,← QM]
   ring
 have a85:χ 2*(DirichletCharacter.LFunction χ s*DirichletCharacter.LFunction χ' s) =
   χ 2*(∑' p,g₁ p)+∑' p,g₂ p:=by
  rw [dk]
  have ag:=((a50.mul_left (χ 2)).add a49).tsum_eq
  rw [← ag,LSeries,← tsum_mul_left]
  refine ZH λ m↦ ?_
  by_cases f5:m=0
  · simp [f5]
  ·
   simp only [ZF f5,d13 i0 j3 e8 j fp m (Z6 f5),
    cast_add]
   ring
 rw [a85,dh,ji]
theorem shintani_L_zero_identity {K:Type} [Field K] [NumberField K] {n t q:ℕ}
  [Fact n.Prime] [NeZero q]
  (i0:2 ≤ t) (j3:Odd t) (e8:2*n=t^2+1)
  (j:QuadraticAlgebra ℤ ((t:ℤ)^2+1) 0 ≃ₐ[ℤ] 𝓞 K)
  (fp:NumberField.classNumber K=2)
  (x1:2 ≤ q) (a5:Odd q) (ri:Nat.Coprime q (2*n))
  (χ:DirichletCharacter ℂ q) (rc:χ (-1)=-1)
  (ks:∀         (η x₁ x₂:ℝ),1 < η→ 0 < x₁→ x₁ ≤ 1→ 0 ≤ x₂→ x₂ ≤ 1 →
   ∃ F:ℂ→ ℂ,
    DifferentiableOn ℂ F ({s:ℂ | -1/4 < s.re} \ {1/2,1}) ∧
    (∀ s:ℂ,1 < s.re→ F s=(Complex.Gamma (s+1))^2 *
     ∑' p:ℕ × ℕ,(((((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*η) *
      (((p.1:ℝ)+x₁)+((p.2:ℝ)+x₂)*η⁻¹)):ℂ)^(-s)) ∧
    F 0=(((x₁-1/2)*(x₂-1/2)+(η+η⁻¹)/4*((x₁^2-x₁+1/6)+(x₂^2-x₂+1/6)):ℝ):ℂ))
  (a78:∀ {f g:ℂ→ ℂ},
   DifferentiableOn ℂ f ({s:ℂ | -1/4 < s.re} \ {1/2,1}) →
   DifferentiableOn ℂ g ({s:ℂ | -1/4 < s.re} \ {1/2,1}) →
   (∀ s:ℂ,1 < s.re→ f s=g s)→ f 0=g 0)
  (zh:∀ {N:ℕ} [NeZero N] (ψ:DirichletCharacter ℂ N),ψ≠1 →
   DirichletCharacter.LFunction ψ 0=-(1/(N:ℂ))*∑ a∈Finset.range N,(a:ℂ)*ψ a) :
  χ 2*((-(1/(q:ℂ))*∑ a∈Finset.range q,(a:ℂ)*χ a) *
  (-(1/((q*(8*n):ℕ):ℂ)) *
    ∑ b∈Finset.range (q*(8*n)),(b:ℂ)*(χ b*chiK n b))) =
  χ 2*(∑ k:Fin (2*t),∑ a∈Finset.range q,∑ b∈Finset.range q,
   χ ((coneNorm t a b k:ℤ):ZMod q)*(shintaniTerm t q a b k:ℂ)) +
  (∑ k:Fin (2*t),∑ a∈Finset.range (2*q),∑ b∈Finset.range (2*q),
   if (a+b+1+k.val)%2=0 then
    χ ((coneNorm t a b k:ℤ):ZMod q)*(shintaniTerm t (2*q) a b k:ℂ)
   else 0):=by
 have p3:n.Prime:=Fact.out
 have s0:n%4=1:=by
  obtain ⟨u,hu⟩:=j3
  have he:n=2*(u*(u+1))+1:=by rw [hu] at e8;nlinarith
  rcases ZM u with ⟨r,rfl⟩ | ⟨r,rfl⟩
  ·
   have:n=4*(r*(2*r+1))+1:=by linarith
   omega
  ·
   have:n=4*((2*r+1)*(r+1))+1:=by linarith
   omega
 have c4:0 < q:=by omega
 have e3:0 < 2*q:=by omega
 haveI:NeZero (q*(8*n)):=⟨mul_ne_zero (by omega) (mul_ne_zero (by decide) p3.ne_zero)⟩
 let χ':DirichletCharacter ℂ (q*(8*n)) :=
  DirichletCharacter.changeLevel (dvd_mul_right q (8*n)) χ *
  DirichletCharacter.changeLevel (dvd_mul_left (8*n) q) (chiK n)
 have q2:∀ m:ℕ,χ' m=χ m*chiK n m:=by
  intro m
  simp only [χ',Zi]
  by_cases hmq:Nat.Coprime m q
  ·
   by_cases xf:Nat.Coprime m (8*n)
   ·
    have c9:IsCoprime (m:ℤ) (q*(8*n):ℕ):=by exact_mod_cast (hmq.mul_right xf).isCoprime
    have h1:=DirichletCharacter.changeLevel_eq_cast_of_dvd' χ (dvd_mul_right q (8*n)) c9
    have h2:=DirichletCharacter.changeLevel_eq_cast_of_dvd' (chiK n) (dvd_mul_left (8*n) q) c9
    simp only [Int.cast_natCast] at h1 h2;rw [h1,h2]
   ·
    have eu:¬ IsCoprime (m:ℤ) (8*n:ℕ):=fun h=>xf (Nat.isCoprime_iff_coprime.mp h)
    have pe:¬ IsCoprime (m:ℤ) (q*(8*n):ℕ):=fun h=>eu (by rw [cast_mul] at h;exact h.of_mul_right_right)
    have dq:chiK n ((m:ℤ):ZMod (8*n))=0:=(Qv (chiK n) m).mpr eu
    have dp:(DirichletCharacter.changeLevel (dvd_mul_left (8*n) q) (chiK n)) ((m:ℤ):ZMod (q*(8*n)))=0 :=
     (Qv _ m).mpr pe
    simp only [Int.cast_natCast] at dq dp;rw [dq,dp,mul_zero,mul_zero]
  ·
   have eu:¬ IsCoprime (m:ℤ) (q:ℕ):=fun h=>hmq (Nat.isCoprime_iff_coprime.mp h)
   have pe:¬ IsCoprime (m:ℤ) (q*(8*n):ℕ):=fun h=>eu (by rw [cast_mul] at h;exact h.of_mul_right_left)
   have dq:χ ((m:ℤ):ZMod q)=0:=(Qv χ m).mpr eu
   have dp:(DirichletCharacter.changeLevel (dvd_mul_right q (8*n)) χ) ((m:ℤ):ZMod (q*(8*n)))=0 :=
    (Qv _ m).mpr pe
   simp only [Int.cast_natCast] at dq dp;rw [dq,dp,zero_mul,zero_mul]
 have md:χ≠1:=fun h1=>by
  have:=congrArg (λ ψ:DirichletCharacter ℂ q↦ ψ (-1)) h1
  rw [rc,XI isUnit_one.neg] at this;norm_num at this
 have gl:χ'≠1:=fun h1=>by
  have sk:IsCoprime (-1:ℤ) (q*(8*n):ℕ):=isCoprime_one_left.neg_left
  have f7:χ' (-1)=-1:=by
   simp only [χ',Zi]
   have h1':=DirichletCharacter.changeLevel_eq_cast_of_dvd' χ (dvd_mul_right q (8*n)) sk
   have ix:=DirichletCharacter.changeLevel_eq_cast_of_dvd' (chiK n) (dvd_mul_left (8*n) q) sk
   simp only [X5,Int.cast_one] at h1' ix
   rw [h1',ix,rc,show chiK n (-1:ZMod (8*n))=1 by simp [chiK,d28 s0],mul_one]
  have:=congrArg (λ ψ:DirichletCharacter ℂ (q*(8*n))↦ ψ (-1)) h1
  rw [f7,XI isUnit_one.neg] at this;norm_num at this
 have o7:1 < d49 t:=d32 (by omega)
 have q6:∀        (M:ℕ) (hM:0 < M) (a b:ℕ) (ha:a < M) (hb:b < M) (k:Fin (2*t)),
   ∃ F:ℂ→ ℂ,
    DifferentiableOn ℂ F ({s:ℂ | -1/4 < s.re} \ {1/2,1}) ∧
    (∀ s:ℂ,1 < s.re→ F s=(Complex.Gamma (s+1))^2 *
     ∑' p:ℕ × ℕ,
      ((((((p.1:ℝ)+((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ)) +
       ((p.2:ℝ)+((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ))*d49 t) *
       (((p.1:ℝ)+((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ)) +
       ((p.2:ℝ)+((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ))*(d49 t)⁻¹)):ℝ):ℂ)^(-s)) ∧
    F 0=(shintaniTerm t M a b k:ℂ):=by
  intro M hM a b ha hb k
  have a8:(0:ℝ) < (M:ℝ):=ZP.mpr hM
  have aa:(k.val:ℝ)/(2*(t:ℝ)) < 1:=(Zs (by positivity)).mpr (by exact_mod_cast k.isLt)
  have xr:0 ≤ (k.val:ℝ)/(2*(t:ℝ)):=by positivity
  have k5:0 < ((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ):=div_pos (by linarith [QU (α:=ℝ) a]) a8
  have i6:((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ) ≤ 1:=by
   rw [ZX a8];have n4:(a:ℝ)+1 ≤ (M:ℝ):=by exact_mod_cast XG ha
   linarith
  have o8:0 ≤ ((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ):=Z5 (by positivity) a8.le
  have w4:((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ) ≤ 1:=by
   rw [ZX a8];have fu:(b:ℝ)+1 ≤ (M:ℝ):=by exact_mod_cast XG hb
   linarith
  obtain ⟨F,kh,a19,q3⟩:=ks (d49 t) _ _ o7 k5 i6 o8 w4
  refine ⟨F,kh,λ s hs↦ ?_,?_⟩
  · rw [a19 s hs];congr 1;refine ZH λ p↦ by push_cast;rfl
  · rw [q3];simp only [shintaniTerm];congr 1;rw [d30 t];ring
 let F₁ (k:Fin (2*t)) (a b:Fin q):ℂ→ ℂ:=(q6 q c4 a.val b.val a.isLt b.isLt k).choose
 let F₂ (k:Fin (2*t)) (a b:Fin (2*q)):ℂ→ ℂ:=(q6 (2*q) e3 a.val b.val a.isLt b.isLt k).choose
 have ak:=fun (k:Fin (2*t)) (a b:Fin q)=>(q6 q c4 a.val b.val a.isLt b.isLt k).choose_spec
 have aj:=fun (k:Fin (2*t)) (a b:Fin (2*q))=>(q6 (2*q) e3 a.val b.val a.isLt b.isLt k).choose_spec
 let LHS (s:ℂ):ℂ:=χ 2*((Complex.Gamma (s+1))^2 *
  (DirichletCharacter.LFunction χ s*DirichletCharacter.LFunction χ' s))
 let RHS (s:ℂ):ℂ :=
  χ 2*(∑ k:Fin (2*t),∑ a:Fin q,∑ b:Fin q,
   χ ((coneNorm t a.val b.val k:ℤ):ZMod q)*(((q^2:ℕ):ℝ):ℂ)^(-s)*F₁ k a b s) +
  (∑ k:Fin (2*t),∑ a:Fin (2*q),∑ b:Fin (2*q),
   if (a.val+b.val+1+k.val)%2=0 then
    χ ((coneNorm t a.val b.val k:ℤ):ZMod q)*(((2*q^2:ℕ):ℝ):ℂ)^(-s)*F₂ k a b s
   else 0)
 have od:DifferentiableOn ℂ LHS ({s:ℂ | -1/4 < s.re} \ {1/2,1}):=fun s hs=>by
  have z5 : -1/4 < s.re:=hs.1
  have hG:DifferentiableAt ℂ (λ z↦ (Complex.Gamma (z+1))^2) s :=
   ((Complex.differentiableAt_Gamma (s+1) (λ m↦ by
    intro h;have:=congrArg Complex.re h;simp at this
    linarith [z5,QU (α:=ℝ) m])).comp s
    (differentiableAt_id.add (differentiableAt_const (1:ℂ)))).pow 2
  exact ((hG.mul ((DirichletCharacter.differentiable_LFunction md s).mul
   (DirichletCharacter.differentiable_LFunction gl s))).const_mul _).differentiableWithinAt
 have nu:DifferentiableOn ℂ RHS ({s:ℂ | -1/4 < s.re} \ {1/2,1}):=by
  have ik:∀ (c:ℝ),0 < c→ DifferentiableOn ℂ (λ s:ℂ↦ (c:ℂ)^(-s)) ({s:ℂ | -1/4 < s.re} \ {1/2,1}) :=
   λ c hc s _↦ ((differentiableAt_id.neg).const_cpow (Or.inl (ofReal_ne_zero.mpr hc.ne'))).differentiableWithinAt
  have h1:DifferentiableOn ℂ (λ s↦ χ 2*∑ k:Fin (2*t),∑ a:Fin q,∑ b:Fin q,
    χ ((coneNorm t a.val b.val k:ℤ):ZMod q)*(((q^2:ℕ):ℝ):ℂ)^(-s)*F₁ k a b s)
    ({s:ℂ | -1/4 < s.re} \ {1/2,1}) :=
   (QG λ k _↦ QG λ a _↦ QG λ b _ ↦
    ((ik (q^2:ℕ) (by positivity)).const_mul _).mul (ak k a b).1).const_mul _
  have h2:DifferentiableOn ℂ (λ s↦ ∑ k:Fin (2*t),∑ a:Fin (2*q),∑ b:Fin (2*q),
    if (a.val+b.val+1+k.val)%2=0 then
     χ ((coneNorm t a.val b.val k:ℤ):ZMod q)*(((2*q^2:ℕ):ℝ):ℂ)^(-s)*F₂ k a b s
    else 0) ({s:ℂ | -1/4 < s.re} \ {1/2,1}) :=
   QG                       λ   k _↦ QG                       λ   a _↦ QG                       λ   b _↦ by
    by_cases a7:(a.val+b.val+1+k.val)%2=0
    ·
     simp only [a7,↓reduceIte]
     exact (((ik (2*q^2:ℕ) (by positivity)).const_mul _).mul (aj k a b).1)
    · simp only [a7,↓reduceIte];exact differentiableOn_const 0
  exact h1.add h2
 have vf:∀ s:ℂ,1 < s.re→ LHS s=RHS s:=fun s hs=>by
  have a72:=d4 i0 j3 e8 s0 j fp c4 χ χ' q2 hs
  dsimp only [LHS,RHS]
  rw [show χ 2*((Complex.Gamma (s+1))^2*(DirichletCharacter.LFunction χ s*DirichletCharacter.LFunction χ' s)) =
    (Complex.Gamma (s+1))^2*(χ 2*(DirichletCharacter.LFunction χ s*DirichletCharacter.LFunction χ' s)) by ring,
   a72,mul_add]
  congr 1
  ·
   rw [← mul_assoc,mul_comm ((Complex.Gamma (s+1))^2) (χ 2),mul_assoc]
   congr 1
   simp only [mul_sum]
   refine Qb rfl λ k _↦ Qb rfl λ a _↦ Qb rfl λ b _↦ ?_
   dsimp only [F₁];rw [(ak k a b).2.1 s hs];ring
  ·
   simp only [mul_sum]
   refine Qb rfl λ k _↦ Qb rfl λ a _↦ Qb rfl λ b _↦ ?_
   by_cases a7:(a.val+b.val+1+k.val)%2=0
   · simp only [a7,↓reduceIte];dsimp only [F₂];rw [(aj k a b).2.1 s hs];ring
   · simp only [a7,↓reduceIte,mul_zero]
 have h0:=a78 od nu vf
 dsimp only [LHS,RHS] at h0
 rw [zero_add,Complex.Gamma_one,one_pow,one_mul,zh χ md,zh χ' gl] at h0
 have a90:∀ k a b,F₁ k a b 0=(shintaniTerm t q a.val b.val k:ℂ):=fun k a b=>(ak k a b).2.2
 have a89:∀ k a b,F₂ k a b 0=(shintaniTerm t (2*q) a.val b.val k:ℂ):=fun k a b=>(aj k a b).2.2
 simp only [q2,neg_zero,cpow_zero,mul_one,a90,a89] at h0
 have ff:∀ {M:ℕ} (f:ℕ→ ℕ→ ℂ),
   (∑ a:Fin M,∑ b:Fin M,f a.val b.val)=∑ a∈Finset.range M,∑ b∈Finset.range M,f a b:=by
  intro M f
  rw [QQ (λ a↦ ∑ b:Fin M,f a b) M]
  exact Qb rfl λ a _↦ QQ (f a) M
 rw [h0]
 congr 1
 ·
  congr 1
  exact Qb rfl λ k _↦ ff (λ a b↦ χ ((coneNorm t a b k:ℤ):ZMod q)*(shintaniTerm t q a b k:ℂ))
 ·
  exact Qb rfl λ k _↦ ff (λ a b ↦
   if (a+b+1+k.val)%2=0 then χ ((coneNorm t a b k:ℤ):ZMod q)*(shintaniTerm t (2*q) a b k:ℂ) else 0)
end H2AlgebraBridge

namespace H2CyclotomicTable
open scoped BigOperators
theorem d1 {d P:ℕ} [Fact P.Prime] (hd:2 ≤ d)
  (z:ZMod P) (hz:Polynomial.aeval z (cyclotomic d ℤ)=0)
  (f:Polynomial ℤ)
  (hf:Polynomial.aeval (Complex.exp (2*Real.pi*Complex.I/(d:ℂ))) f=0) :
  Polynomial.aeval z f=0:=by
 have fn:d≠0:=by omega
 have:NeZero (d:ℚ):=⟨Zg.mpr fn⟩
 have p0:IsPrimitiveRoot (Complex.exp (2*Real.pi*Complex.I/(d:ℂ))) d :=
  Complex.isPrimitiveRoot_exp d fn
 have b45:minpoly ℚ (Complex.exp (2*Real.pi*Complex.I/(d:ℂ)))=cyclotomic d ℚ :=
  (p0.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat (by omega))).symm
 have a54:cyclotomic d ℚ ∣ f.map (Int.castRingHom ℚ):=by
  rw [← b45]
  refine minpoly.dvd ℚ _ ?_
  rw [show Int.castRingHom ℚ=algebraMap ℤ ℚ from rfl,Polynomial.aeval_map_algebraMap]
  exact hf
 have b44:(cyclotomic d ℤ).Monic:=cyclotomic.monic d ℤ
 have ic:f=cyclotomic d ℤ*(f /ₘ cyclotomic d ℤ) +
   (f %ₘ cyclotomic d ℤ):=by
  rw [add_comm];exact (Polynomial.modByMonic_add_div f (cyclotomic d ℤ)).symm
 have mm:f %ₘ cyclotomic d ℤ=0:=by
  set r:=f %ₘ cyclotomic d ℤ
  have ex:(cyclotomic d ℤ).map (Int.castRingHom ℚ)=cyclotomic d ℚ :=
   map_cyclotomic d (Int.castRingHom ℚ)
  have uk:cyclotomic d ℚ ∣ r.map (Int.castRingHom ℚ):=by
   have h1:f.map (Int.castRingHom ℚ) =
     cyclotomic d ℚ*(f /ₘ cyclotomic d ℤ).map (Int.castRingHom ℚ) +
     r.map (Int.castRingHom ℚ):=by
    conv_lhs=>rw [ic]
    simp [Polynomial.map_add,Polynomial.map_mul,ex]
   have h2:r.map (Int.castRingHom ℚ) =
     f.map (Int.castRingHom ℚ) -
     cyclotomic d ℚ*(f /ₘ cyclotomic d ℤ).map (Int.castRingHom ℚ):=by
    rw [h1];ring
   rw [h2]
   exact dvd_sub a54 (dvd_mul_right _ _)
  have yv:r.degree < (cyclotomic d ℤ).degree :=
   Polynomial.degree_modByMonic_lt f b44
  have ul:(r.map (Int.castRingHom ℚ)).degree < (cyclotomic d ℚ).degree:=by
   rw [← ex,ZU Xe,
     ZU Xe]
   exact yv
  have b32:r.map (Int.castRingHom ℚ)=0 :=
   Polynomial.eq_zero_of_dvd_of_degree_lt uk ul
  exact Polynomial.map_injective (Int.castRingHom ℚ) Xe (by simp [b32])
 rw [ic,mm,add_zero,map_mul,hz,zero_mul]
noncomputable def d78 (q d:ℕ) [Fact q.Prime] (hd:2 ≤ d)
  (expTable:ℕ→ ℕ)
  (h1:expTable 1%d=0)
  (b3:∀ a b:ZMod q,a≠0→ b≠0→ expTable (a*b).val%d=(expTable a.val+expTable b.val)%d) :
  DirichletCharacter ℂ q:=by
 let ζ:ℂ:=Complex.exp (2*Real.pi*Complex.I/(d:ℂ))
 have p0:IsPrimitiveRoot ζ d:=Complex.isPrimitiveRoot_exp d (by omega)
 have i8:∀ n:ℕ,ζ^n=ζ^(n%d):=fun n=>by
  conv_lhs=>rw [← Ze n d]
  rw [pow_add,pow_mul,p0.pow_eq_one,one_pow,one_mul]
 refine
  {
   toFun:=fun a=>if a=0 then 0 else ζ^(expTable a.val)
   map_one':=by
    have ek:(1:ZMod q)≠0:=one_ne_zero
    rw [Q3 ek,val_one,i8,h1,pow_zero]
   map_mul':=fun a b=>by
    by_cases ha:a=0
    · subst ha;simp
    ·
     by_cases hb:b=0
     · subst hb;simp
     ·
      have w2:a*b≠0:=mul_ne_zero ha hb
      rw [Q3 w2,Q3 ha,Q3 hb,i8,b3 a b ha hb,← i8,pow_add]
   map_nonunit':=fun a ha=>by
    have ns:a=0:=by
     by_contra e5
     exact ha (IsUnit.mk0 a e5)
    simp [ns] }
lemma d25 {q d:ℕ} [Fact q.Prime] (hd:2 ≤ d)
  (expTable:ℕ→ ℕ)
  (h1:expTable 1%d=0)
  (b3:∀ a b:ZMod q,a≠0→ b≠0→ expTable (a*b).val%d=(expTable a.val+expTable b.val)%d)
  (a:ZMod q) :
  d78 q d hd expTable h1 b3 a =
   if a=0 then 0 else (Complex.exp (2*Real.pi*Complex.I/(d:ℂ)))^(expTable a.val):=rfl
lemma d17 {q d:ℕ} [Fact q.Prime] (hd:2 ≤ d) (c50:d%2=0)
  (expTable:ℕ→ ℕ)
  (h1:expTable 1%d=0)
  (b3:∀ a b:ZMod q,a≠0→ b≠0→ expTable (a*b).val%d=(expTable a.val+expTable b.val)%d)
  (jr:expTable (q-1)%d=d/2) :
  d78 q d hd expTable h1 b3 (-1)=-1:=by
 have hq:q.Prime:=Fact.out
 have xh:(-1:ZMod q)≠0:=neg_ne_zero.mpr one_ne_zero
 have ty:(-1:ZMod q).val=q-1:=by
  cases q with
  | zero=>exact absurd hq (by decide)
  | succ k=>simp [ZMod.val_neg_one]
 rw [d25,Q3 xh,ty]
 let ζ:ℂ:=Complex.exp (2*Real.pi*Complex.I/(d:ℂ))
 have p0:IsPrimitiveRoot ζ d:=Complex.isPrimitiveRoot_exp d (by omega)
 have i8:ζ^(expTable (q-1))=ζ^(expTable (q-1)%d):=by
  conv_lhs=>rw [← Ze (expTable (q-1)) d]
  rw [pow_add,pow_mul,p0.pow_eq_one,one_pow,one_mul]
 rw [i8,jr]
 have c5:(ζ^(d/2))^2=1:=by rw [← pow_mul,show d/2*2=d by omega];exact p0.pow_eq_one
 have q8:ζ^(d/2)≠1:=p0.pow_ne_one_of_pos_of_lt (by omega) (by omega)
 exact (sq_eq_one_iff.mp c5).resolve_left q8
noncomputable def d114 (q:ℕ) (expTable:ℕ→ ℕ) (a:ZMod q):Polynomial ℤ :=
 if a=0 then 0 else Polynomial.X^(expTable a.val)
lemma d14 {q d:ℕ} [Fact q.Prime] (hd:2 ≤ d)
  (expTable:ℕ→ ℕ)
  (h1:expTable 1%d=0)
  (b3:∀ a b:ZMod q,a≠0→ b≠0→ expTable (a*b).val%d=(expTable a.val+expTable b.val)%d)
  (a:ZMod q) :
  Polynomial.aeval (Complex.exp (2*Real.pi*Complex.I/(d:ℂ))) (d114 q expTable a) =
   d78 q d hd expTable h1 b3 a:=by
 rw [d114,d25]
 split_ifs <;> simp
lemma d21 {q P:ℕ} (expTable:ℕ→ ℕ) (z:ZMod P) (a:ZMod q) :
  Polynomial.aeval z (d114 q expTable a)=if a=0 then 0 else z^(expTable a.val):=by
 rw [d114]
 split_ifs <;> simp
def d79 (t M a b k:ℤ):ℤ :=
 3*(2*(a+1)-M)*(2*b-M) +
 (2*t^2+1)*(6*((a+1)^2+b^2)-6*M*(a+1+b)+2*M^2) -
 12*t*(a+1-b)*k+6*k^2
lemma d0 (t M a b:ℕ) (k:Fin (2*t)) (ht:0 < t) (hM:0 < M) :
  (d79 t M a b k.val:ℝ) =
   12*(M:ℝ)^2 *
    (let x₁:ℝ:=((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ)
    let x₂:ℝ:=((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(M:ℝ)
    (x₁-1/2)*(x₂-1/2) +
     ((2*(t:ℝ)^2+1)/2)*((x₁^2-x₁+1/6)+(x₂^2-x₂+1/6))):=by
 have o9:(t:ℝ)≠0:=Zg.mpr ht.ne'
 have oc:(M:ℝ)≠0:=Zg.mpr hM.ne'
 dsimp only [d79]
 push_cast
 field_simp [o9,oc]
 ring
def coneNormZ (r a b c:ℤ):ℤ :=
 (a+b+1)^2+2*r*(a+b+1)*(2*r*b+c)-(2*r*b+c)^2
lemma d26 {q t r a b c:ℕ} (h:t%q=r) :
  ((coneNormZ t a b c:ℤ):ZMod q)=((coneNormZ r a b c:ℤ):ZMod q):=by
 simp only [coneNormZ];push_cast;rw [← h,natCast_mod]
lemma d42 {P:ℕ} [Fact P.Prime] (c7:2 < P):(2:ZMod P)≠0:=by
 intro h
 have hd:P ∣ 2:=(natCast_eq_zero_iff 2 P).mp (by simpa using h)
 have:=Q4 (by decide) hd
 omega
lemma d43 {P:ℕ} [Fact P.Prime] (j9:3 < P):(6:ZMod P)≠0:=by
 intro h
 have hP:P.Prime:=Fact.out
 have hd:P ∣ 6:=(natCast_eq_zero_iff 6 P).mp (by simpa using h)
 have s5:=Q4 (by decide) hd
 have e17:P≠4:=fun h4=>by subst h4;exact absurd hP (by decide)
 have e16:P≠5:=fun h5=>by subst h5;exact absurd hd (by decide)
 have e15:P≠6:=fun h6=>by subst h6;exact absurd hP (by decide)
 omega
lemma d27 {P:ℕ} [Fact P.Prime] (c7:2 < P) (Q:ℕ) :
  ∑ j∈Finset.range Q,(j:ZMod P)=(Q:ZMod P)*((Q:ZMod P)-1)*(2:ZMod P)⁻¹:=by
 have b5:=d42 c7
 induction Q with
 | zero=>simp
 | succ n ih =>
  rw [sum_range_succ,ih,Nat.cast_succ]
  apply mul_right_cancel₀ b5
  have sx:(2:ZMod P)⁻¹*2=1:=inv_mul_cancel₀ b5
  calc
   ((n:ZMod P)*((n:ZMod P)-1)*(2:ZMod P)⁻¹+(n:ZMod P))*2
     = (n:ZMod P)*((n:ZMod P)-1)*((2:ZMod P)⁻¹*2)+2*(n:ZMod P):=by ring
   _=(n:ZMod P)*((n:ZMod P)-1)*1+2*(n:ZMod P):=by rw [sx]
   _=((n:ZMod P)+1)*((n:ZMod P)+1-1)*1:=by ring
   _=((n:ZMod P)+1)*((n:ZMod P)+1-1)*((2:ZMod P)⁻¹*2):=by rw [sx]
   _=((n:ZMod P)+1)*((n:ZMod P)+1-1)*(2:ZMod P)⁻¹*2:=by ring
lemma d28 {P:ℕ} [Fact P.Prime] (j9:3 < P) (Q:ℕ) :
  ∑ j∈Finset.range Q,(j:ZMod P)^2 =
   (Q:ZMod P)*((Q:ZMod P)-1)*(2*(Q:ZMod P)-1)*(6:ZMod P)⁻¹:=by
 have m0:=d43 j9
 induction Q with
 | zero=>simp
 | succ n ih =>
  rw [sum_range_succ,ih,Nat.cast_succ]
  apply mul_right_cancel₀ m0
  have dm:(6:ZMod P)⁻¹*6=1:=inv_mul_cancel₀ m0
  calc
   ((n:ZMod P)*((n:ZMod P)-1)*(2*(n:ZMod P)-1)*(6:ZMod P)⁻¹+(n:ZMod P)^2)*6
     = (n:ZMod P)*((n:ZMod P)-1)*(2*(n:ZMod P)-1)*((6:ZMod P)⁻¹*6)+6*(n:ZMod P)^2:=by ring
   _=(n:ZMod P)*((n:ZMod P)-1)*(2*(n:ZMod P)-1)*1+6*(n:ZMod P)^2:=by rw [dm]
   _=((n:ZMod P)+1)*((n:ZMod P)+1-1)*(2*((n:ZMod P)+1)-1)*1:=by ring
   _=((n:ZMod P)+1)*((n:ZMod P)+1-1)*(2*((n:ZMod P)+1)-1)*((6:ZMod P)⁻¹*6):=by rw [dm]
   _=((n:ZMod P)+1)*((n:ZMod P)+1-1)*(2*((n:ZMod P)+1)-1)*(6:ZMod P)⁻¹*6:=by ring
lemma d49 {P:ℕ} [Fact P.Prime] (j9:3 < P) (q L w:ℕ)
  (hq:(q:ZMod P)≠0) (hL:(L:ZMod P)≠0) :
  ∑ j∈Finset.range L,
   ((((q*j+w:ℕ):ZMod P)/((L*q:ℕ):ZMod P))^2 -
   (((q*j+w:ℕ):ZMod P)/((L*q:ℕ):ZMod P))+(6:ZMod P)⁻¹) =
  (L:ZMod P)⁻¹ *
   ((((w:ZMod P)/(q:ZMod P))^2-((w:ZMod P)/(q:ZMod P))+(6:ZMod P)⁻¹)):=by
 have c7:2 < P:=by omega
 have b5:=d42 c7
 have m0:=d43 j9
 have fg:∀ j:ℕ,
   (((q*j+w:ℕ):ZMod P)/((L*q:ℕ):ZMod P))^2 -
   (((q*j+w:ℕ):ZMod P)/((L*q:ℕ):ZMod P))+(6:ZMod P)⁻¹ =
   (L:ZMod P)⁻¹^2*(j:ZMod P)^2 +
   (2*(w:ZMod P)*(q:ZMod P)⁻¹*(L:ZMod P)⁻¹^2-(L:ZMod P)⁻¹)*(j:ZMod P) +
   (((w:ZMod P)/(q:ZMod P))^2*(L:ZMod P)⁻¹^2 -
   ((w:ZMod P)/(q:ZMod P))*(L:ZMod P)⁻¹+(6:ZMod P)⁻¹):=fun j=>by
  push_cast
  field_simp [hq,hL,m0]
  ring
 simp_rw [fg,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,
  d28 j9,d27 c7]
 field_simp [hq,hL,b5,m0]
 ring
lemma d29 {α:Type*} [AddCommMonoid α] (M Q R:ℕ) (f:ℕ→ α) :
  ∑ k∈Finset.range (M*Q+R),f k =
   (∑ j∈Finset.range Q,∑ c∈Finset.range M,f (M*j+c)) +
   ∑ c∈Finset.range R,f (M*Q+c):=by
 rw [sum_range_add]
 congr 1
 induction Q with
 | zero=>simp
 | succ n ih =>
  rw [Nat.mul_succ,sum_range_add,sum_range_succ,ih]
structure d115 (q P:ℕ) where
 toFun:ZMod q→ ZMod P
 map_zero:toFun 0=0
 map_mul:∀ a b:ZMod q,toFun (a*b)=toFun a*toFun b
 map_neg_one:toFun (-1)=-1
lemma d115.map_neg {q P:ℕ} (χ:d115 q P) (a:ZMod q):χ.toFun (-a)=-χ.toFun a:=by rw [← neg_one_mul,χ.map_mul,χ.map_neg_one,neg_one_mul]
def quadF {q P:ℕ} [NeZero q] (χ:d115 q P) (r:ZMod q) (w:ZMod q):ZMod P :=
 ∑ u:ZMod q,χ.toFun (u^2+2*r*w*u-w^2)
lemma d73 {q P:ℕ} [Fact q.Prime] (χ:d115 q P) (r w:ZMod q) (hw:w≠0) :
  quadF χ r w=χ.toFun (w^2)*quadF χ r 1:=by
 unfold quadF
 rw [mul_sum]
 have o2:Function.Bijective (λ z:ZMod q↦ w*z) :=
  (mul_right_injective₀ hw).bijective_of_finite
 rw [← QP (Equiv.ofBijective _ o2)]
 refine Qb rfl λ z _↦ ?_
 have h1:(w*z)^2+2*r*w*(w*z)-w^2=w^2*(z^2+2*r*1*z-1^2):=by ring
 rw [Equiv.ofBijective_apply,h1,χ.map_mul]
lemma d30 {q P:ℕ} [NeZero q] [Fact P.Prime] (c7:2 < P) (χ:d115 q P) (r:ZMod q) :
  ∑ w:ZMod q,quadF χ r w=0:=by
 have b5:=d42 c7
 unfold quadF
 have f7:∀ (u w:ZMod q),
   χ.toFun (w^2+2*r*(-u)*w-(-u)^2)=-χ.toFun (u^2+2*r*w*u-w^2):=fun u w=>by
  have:w^2+2*r*(-u)*w-(-u)^2=-(u^2+2*r*w*u-w^2):=by ring
  rw [this,χ.map_neg]
 have os:(∑ w:ZMod q,∑ u:ZMod q,χ.toFun (u^2+2*r*w*u-w^2)) =
   -(∑ w:ZMod q,∑ u:ZMod q,χ.toFun (u^2+2*r*w*u-w^2)):=by
  rw [← sum_neg_distrib]
  simp_rw [← sum_neg_distrib,← f7]
  rw [Q6]
  refine Qb rfl λ u _↦ ?_
  have o2:Function.Bijective (λ x:ZMod q↦ -x):=neg_injective.bijective_of_finite
  conv_rhs=>rw [← QP (Equiv.ofBijective _ o2)]
  exact Qb rfl λ w _↦ by
   simp only [Equiv.ofBijective_apply]
   congr 1;ring
 have h2S:(2:ZMod P)*(∑ w:ZMod q,∑ u:ZMod q,χ.toFun (u^2+2*r*w*u-w^2))=0:=by
  calc
   (2:ZMod P)*_=_+_:=by ring
   _=_+-_:=by conv_lhs=>rhs;rw [os]
   _=0:=add_neg_cancel _
 exact (mul_eq_zero.mp h2S).resolve_left b5
lemma d31 {q P:ℕ} [NeZero q] (f:ZMod q→ ZMod P) :
  ∑ a∈Finset.range q,f (a:ZMod q)=∑ x:ZMod q,f x:=by
 rw [← QQ (λ a↦ f (a:ZMod q)) q]
 refine QT (λ (a:Fin q) _↦ (a.val:ZMod q)) (λ _ _↦ ZN _) ?_ ?_ (λ _ _↦ rfl)
 ·
  intro a₁ _ a₂ _ h
  have h1:a₁.val=((a₁.val:ZMod q)).val:=(val_natCast_of_lt a₁.isLt).symm
  have h2:a₂.val=((a₂.val:ZMod q)).val:=(val_natCast_of_lt a₂.isLt).symm
  exact Fin.ext (by rw [h1,h2,h])
 ·
  intro x _
  exact ⟨⟨x.val,val_lt x⟩,ZN _,ZMod.natCast_zmod_val x⟩
lemma sum_range_two_mul_par' {q P:ℕ} [Fact q.Prime] (a5:Odd q) (p:ℕ) (hp:p < 2) (f:ZMod q→ ZMod P) :
  ∑ u∈Finset.range (2*q),(if u%2=p then f (u:ZMod q) else 0)=∑ x:ZMod q,f x:=by
 have hq:q.Prime:=Fact.out
 have x1:2 < q:=by rcases a5 with ⟨m,hm⟩;have:=hq.two_le;omega
 have b5:=d42 (P:=q) x1
 have c6 : ∑ u∈Finset.range (2*q),(if u%2=p then f (u:ZMod q) else 0) =
   ∑ k∈Finset.range q,f ((2*k+p:ℕ):ZMod q):=by
  have hs:∀ n:ℕ,∑ u∈Finset.range (2*n),(if u%2=p then f (u:ZMod q) else 0) =
    ∑ k∈Finset.range n,f ((2*k+p:ℕ):ZMod q):=fun n=>by
   induction n with
   | zero=>simp
   | succ m ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
    simp only [sum_range_succ,Finset.sum_range_zero,zero_add,add_zero]
    interval_cases p <;> simp [mul_mod_right,add_mod]
  exact hs q
 rw [c6]
 have e0:(∑ k∈Finset.range q,f ((2*k+p:ℕ):ZMod q)) =
   ∑ k∈Finset.range q,(λ x:ZMod q↦ f (2*x+(p:ZMod q))) (k:ZMod q):=by
  refine Qb rfl λ k _↦ ?_;push_cast;rfl
 rw [e0,d31 (λ x:ZMod q↦ f (2*x+(p:ZMod q)))]
 have o2:Function.Bijective (λ x:ZMod q↦ 2*x+(p:ZMod q)) :=
  ((ZZ (p:ZMod q)).comp (mul_right_injective₀ b5)).bijective_of_finite
 exact QP (Equiv.ofBijective _ o2) f
lemma d18 {q P:ℕ} [Fact q.Prime] (a5:Odd q) (isTwo:Bool) (s p:ℕ) (hp:p < 2)
  (f:ZMod q→ ZMod P) :
  ∑ b∈Finset.range (if isTwo then 2*q else q),
   (if (!isTwo||(s+b)%2==p) then f ((s+b:ℕ):ZMod q) else 0) =
  ∑ x:ZMod q,f x:=by
 cases isTwo with
 | false =>
  simp only [false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or]
  have e0:(∑ b∈Finset.range q,f ((s+b:ℕ):ZMod q)) =
    ∑ b∈Finset.range q,(λ x:ZMod q↦ f ((s:ZMod q)+x)) (b:ZMod q):=by
   refine Qb rfl λ b _↦ ?_;push_cast;rfl
  rw [e0,d31 (λ x:ZMod q↦ f ((s:ZMod q)+x))]
  exact QP (Equiv.addLeft (s:ZMod q)) f
 | true =>
  simp only [↓reduceIte,Bool.not_true,Bool.false_or,ZY]
  have pa:∀ b:ℕ,((s+b)%2=p) ↔ (b%2=(p+s%2)%2):=fun b=>by omega
  simp_rw [pa]
  have e0:(∑ b∈Finset.range (2*q),if b%2=(p+s%2)%2 then f ((s+b:ℕ):ZMod q) else 0) =
    ∑ b∈Finset.range (2*q),if b%2=(p+s%2)%2 then
     (λ x:ZMod q↦ f ((s:ZMod q)+x)) (b:ZMod q) else 0:=by
   refine Qb rfl λ b _↦ ?_;split_ifs <;> [push_cast;skip] <;> rfl
  rw [e0,sum_range_two_mul_par' a5 ((p+s%2)%2) (Ql _ (by decide))
   (λ x:ZMod q↦ f ((s:ZMod q)+x))]
  exact QP (Equiv.addLeft (s:ZMod q)) f
lemma d22 {q P:ℕ} [Fact q.Prime] (a5:Odd q) (χ:d115 q P) (isTwo:Bool)
  (r a c:ℕ) :
  ∑ b∈Finset.range (if isTwo then 2*q else q),
   (if (!isTwo||(a+b+1+c)%2==0) then χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) else 0) =
  quadF χ (r:ZMod q) (2*(r:ZMod q)*((a:ZMod q)+1)-(c:ZMod q)):=by
 set w:ZMod q:=2*(r:ZMod q)*((a:ZMod q)+1)-(c:ZMod q)
 have i7:∀ b:ℕ,
   ((coneNormZ r a b c:ℤ):ZMod q) =
   (((a+1)+b:ℕ):ZMod q)^2+2*(r:ZMod q)*w*(((a+1)+b:ℕ):ZMod q)-w^2:=fun b=>by
  simp only [coneNormZ,w];push_cast;ring
 have a7:∀ b:ℕ,(!isTwo||(a+b+1+c)%2==0)=(!isTwo||((a+1)+b)%2==c%2):=fun b=>by
  cases isTwo <;> simp;omega
 simp_rw [a7,i7]
 exact d18 a5 isTwo (a+1) (c%2) (Ql c (by decide))
  (λ u:ZMod q↦ χ.toFun (u^2+2*(r:ZMod q)*w*u-w^2))
lemma d23 {q P:ℕ} [Fact q.Prime] (a5:Odd q) (χ:d115 q P) (isTwo:Bool)
  (r a b:ℕ) :
  ∑ c∈Finset.range (if isTwo then 2*q else q),
   (if (!isTwo||(a+b+1+c)%2==0) then χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) else 0) =
  -quadF χ (r:ZMod q) ((a+b+1:ℕ):ZMod q):=by
 set u:ZMod q:=((a+b+1:ℕ):ZMod q)
 have i7:∀ c:ℕ,
   χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) =
   -χ.toFun ((-(2*(r:ZMod q)*(b:ZMod q)+(c:ZMod q)))^2 +
    2*(r:ZMod q)*u*(-(2*(r:ZMod q)*(b:ZMod q)+(c:ZMod q)))-u^2):=fun c=>by
  rw [← χ.map_neg]
  congr 1
  simp only [coneNormZ,u];push_cast;ring
 have a7:∀ c:ℕ,(!isTwo||(a+b+1+c)%2==0)=(!isTwo||(0+c)%2==(a+b+1)%2):=fun c=>by
  cases isTwo <;> simp;omega
 simp_rw [a7,i7]
 have pd:∀ (g:ℕ→ ZMod P),
   (∑ c∈Finset.range (if isTwo then 2*q else q),if (!isTwo||(0+c)%2==(a+b+1)%2) then -g c else 0) =
   -(∑ c∈Finset.range (if isTwo then 2*q else q),if (!isTwo||(0+c)%2==(a+b+1)%2) then g c else 0):=fun g=>by
  rw [← sum_neg_distrib]
  exact Qb rfl λ c _↦ by split_ifs <;> simp
 rw [pd]
 congr 1
 have z4:=d18 a5 isTwo 0 ((a+b+1)%2) (Ql _ (by decide))
  (λ x:ZMod q↦ χ.toFun ((-(2*(r:ZMod q)*(b:ZMod q)+x))^2 +
   2*(r:ZMod q)*u*(-(2*(r:ZMod q)*(b:ZMod q)+x))-u^2))
 simp only [zero_add] at z4 ⊢
 rw [z4]
 have o2:Function.Bijective (λ x:ZMod q↦ -(2*(r:ZMod q)*(b:ZMod q)+x)) :=
  (neg_injective.comp (add_right_injective _)).bijective_of_finite
 exact QP (Equiv.ofBijective _ o2) (λ v:ZMod q↦ χ.toFun (v^2+2*(r:ZMod q)*u*v-u^2))
lemma d2 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (a5:Odd q) (c7:2 < P) (χ:d115 q P) (isTwo:Bool)
  (r c:ℕ) (n8:0 < r) (i1:r < q) :
  ∑ a∈Finset.range (if isTwo then 2*q else q),∑ b∈Finset.range (if isTwo then 2*q else q),
   (if (!isTwo||(a+b+1+c)%2==0) then χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) else 0)=0:=by
 simp_rw [d22 a5 χ isTwo r _ c]
 have hq:q.Prime:=Fact.out
 have x1:2 < q:=by rcases a5 with ⟨m,hm⟩;have:=hq.two_le;omega
 have a04:(2*(r:ZMod q))≠0:=by
  have b5:=d42 (P:=q) x1
  have b28:(r:ZMod q)≠0:=by
   intro h;have hd:=(natCast_eq_zero_iff r q).mp h
   have:=Q4 n8 hd;omega
  exact mul_ne_zero b5 b28
 have o2:Function.Bijective (λ x:ZMod q↦ 2*(r:ZMod q)*(x+1)-(c:ZMod q)) :=
  ((sub_left_injective (b:=(c:ZMod q))).comp ((mul_right_injective₀ a04).comp (ZZ 1))).bijective_of_finite
 have sb:(∑ a∈Finset.range q,quadF χ (r:ZMod q) (2*(r:ZMod q)*((a:ZMod q)+1)-(c:ZMod q)))=0:=by
  rw [d31 (λ x:ZMod q↦ quadF χ (r:ZMod q) (2*(r:ZMod q)*(x+1)-(c:ZMod q)))]
  exact (QP (Equiv.ofBijective _ o2) (quadF χ (r:ZMod q))).trans (d30 c7 χ (r:ZMod q))
 cases isTwo with
 | false=>exact sb
 | true =>
  simp only [↓reduceIte]
  rw [show 2*q=q+q by ring,sum_range_add]
  simp only [cast_add,natCast_self,zero_add]
  rw [sb,add_zero]
def d74 {q P:ℕ} (χ:d115 q P) (isTwo:Bool) (t:ℕ):ZMod P :=
 let M:=if isTwo then 2*q else q
 ∑ k∈Finset.range (2*t),∑ a∈Finset.range M,∑ b∈Finset.range M,
  if (!isTwo||(a+b+1+k)%2==0) then
   χ.toFun ((coneNormZ t a b k:ℤ):ZMod q)*(d79 t M a b k:ZMod P)
  else 0
def sumDf {q P:ℕ} (χ:d115 q P) (isTwo:Bool) (r:ℕ):ZMod P :=
 let M:=if isTwo then 2*q else q
 ∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range M,
  if (!isTwo||(a+b+1+c)%2==0) then
   χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
    ((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)))
  else 0
def sumDt {q P:ℕ} (χ:d115 q P) (isTwo:Bool) (r:ℕ):ZMod P :=
 let M:=if isTwo then 2*q else q
 let R:=if isTwo then 2*r else (2*r)%q
 ∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range R,
  if (!isTwo||(a+b+1+c)%2==0) then
   χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
    ((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)))
  else 0
def d118 {q P:ℕ} (χ:d115 q P) (isTwo:Bool) (r:ℕ):ZMod P :=
 let M:=if isTwo then 2*q else q
 ∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range M,
  if (!isTwo||(a+b+1+c)%2==0) then
   χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*(((a:ZMod P)+1-(b:ZMod P))*(c:ZMod P))
  else 0
def d119 {q P:ℕ} (χ:d115 q P) (isTwo:Bool) (r:ℕ):ZMod P :=
 let M:=if isTwo then 2*q else q
 let R:=if isTwo then 2*r else (2*r)%q
 ∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range R,
  if (!isTwo||(a+b+1+c)%2==0) then
   χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P))
  else 0
def d120 {q P:ℕ} [NeZero q] [Fact P.Prime] (χ:d115 q P) (isTwo:Bool) (r:ℕ):ZMod P :=
 (if isTwo then (2:ZMod P)⁻¹ else 1) *
  (quadF χ (r:ZMod q) 0*(6:ZMod P)⁻¹ +
  quadF χ (r:ZMod q) 1 *
   ∑ w∈Finset.Ico 1 q,
    χ.toFun ((w:ZMod q)^2) *
     (((w:ZMod P)/(q:ZMod P))^2-(w:ZMod P)/(q:ZMod P)+(6:ZMod P)⁻¹))
def d121 {q P:ℕ} [NeZero q] [Fact P.Prime] (χ:d115 q P) (isTwo:Bool) (r:ℕ):ZMod P :=
 let M:=if isTwo then 2*q else q
 6*(M:ZMod P)⁻¹*sumDf χ isTwo r+12*(M:ZMod P)^2*d120 χ isTwo r
def d122 {q P:ℕ} [Fact P.Prime] (χ:d115 q P) (isTwo:Bool) (r:ℕ):ZMod P :=
 let M:=if isTwo then 2*q else q
 let R:=if isTwo then 2*r else (2*r)%q
 (-(3:ZMod P))*(R:ZMod P)*(M:ZMod P)⁻¹*sumDf χ isTwo r +
 3*sumDt χ isTwo r +
 12*(M:ZMod P)⁻¹*d118 χ isTwo r +
 12*d119 χ isTwo r
lemma d45 {q:ℕ} (hq:0 < q) (s u0:ℕ) (a0:u0 < q) :
  (s+(u0+q-s%q)%q)%q=u0:=by
 have hs:s%q < q:=Ql s hq
 have i4:=Ze s q
 rw [add_mod,mod_mod,← add_mod,
   show s+(u0+q-s%q)=q*(s/q+1)+u0 by rw [mul_add,mul_one];omega,
   Nat.mul_add_mod,Qd a0]
lemma d6 {q:ℕ} {α:Type*} [AddCommMonoid α] [NeZero q]
  (s u0:ℕ) (a0:u0 < q) (g:ℕ→ α) :
  (∑ x∈Finset.range q,if (s+x)%q=u0 then g x else 0)=g ((u0+q-s%q)%q):=by
 have hq:0 < q:=NeZero.pos q
 set x0:=(u0+q-s%q)%q
 have mf:x0 < q:=Ql _ hq
 have gn:(s+x0)%q=u0:=d45 hq s u0 a0
 rw [Zk x0]
 · rw [QZ gn]
 ·
  intro x hx e5;rw [Q3];intro p4
  have a16:x < q:=Qa.mp hx
  have hz:((x:ZMod q))=((x0:ZMod q)):=by
   have dd:((s+x:ℕ):ZMod q)=((s+x0:ℕ):ZMod q):=by rw [← natCast_mod,← natCast_mod (s+x0),p4,gn]
   push_cast at dd;linear_combination dd
  have:=congrArg ZMod.val hz
  rw [val_natCast_of_lt a16,val_natCast_of_lt mf] at this
  exact e5 this
 · intro pf;exact (pf (Qa.mpr mf)).elim
lemma d75 {q P:ℕ} [NeZero q] (M:ℕ) (f:ZMod q→ ZMod P) (g:ℕ→ ℕ→ ZMod P) :
  ∑ a∈Finset.range M,∑ b∈Finset.range M,f ((a+b+1:ℕ):ZMod q)*g a b =
   ∑ u0∈Finset.range q,f (u0:ZMod q) *
    ∑ a∈Finset.range M,∑ b∈Finset.range M,if (a+b+1)%q=u0 then g a b else 0:=by
 have hq:0 < q:=NeZero.pos q
 have m8:∀ a b:ℕ,
   f ((a+b+1:ℕ):ZMod q)*g a b =
    ∑ u0∈Finset.range q,f (u0:ZMod q)*(if (a+b+1)%q=u0 then g a b else 0):=fun a b=>by
  rw [Zk ((a+b+1)%q)]
  · simp only [↓reduceIte,natCast_mod]
  · intro u0 _ e5;simp [e5.symm]
  · intro pf;exact (pf (Qa.mpr (Ql _ hq))).elim
 simp_rw [m8]
 have h1:∀ a:ℕ,(∑ b∈Finset.range M,∑ u0∈Finset.range q,
   f (u0:ZMod q)*if (a+b+1)%q=u0 then g a b else 0) =
   ∑ u0∈Finset.range q,∑ b∈Finset.range M,
    f (u0:ZMod q)*if (a+b+1)%q=u0 then g a b else 0:=fun a=>Q6
 simp_rw [h1]
 rw [Q6]
 refine Qb rfl λ u0 _↦ ?_
 simp_rw [← mul_sum]
lemma d15 {q P:ℕ} [NeZero q] (isTwo:Bool) (u0:ℕ) (a0:u0 < q) :
  let M:=if isTwo then 2*q else q
  (∑ a∈Finset.range M,∑ b∈Finset.range M,
   if (a+b+1)%q=u0 then ((a:ZMod P)+1-(b:ZMod P)) else 0) =
  if isTwo then (4*q:ZMod P) else (q:ZMod P):=by
 intro M
 have hq:0 < q:=NeZero.pos q
 have ej:∀ a:ℕ,
   (∑ b∈Finset.range q,if (a+b+1)%q=u0 then ((a:ZMod P)+1-(b:ZMod P)) else 0) =
   (a:ZMod P)+1-(((u0+q-(a+1)%q)%q:ℕ):ZMod P):=fun a=>by
  have i7:∀ b:ℕ,(a+b+1)%q=((a+1)+b)%q:=fun b=>by rw [show a+b+1=a+1+b by omega]
  simp_rw [i7]
  exact d6 (a+1) u0 a0 (λ b↦ (a:ZMod P)+1-(b:ZMod P))
 have io : ∑ a∈Finset.range q,(((u0+q-(a+1)%q)%q:ℕ):ZMod P) =
   ∑ b∈Finset.range q,(b:ZMod P):=by
  refine QT (λ a _↦ (u0+q-(a+1)%q)%q)
   (λ a _↦ Qa.mpr (Ql _ hq)) ?_ ?_ (λ _ _↦ rfl)
  ·
   intro a₁ fx a₂ fv a9
   have h1:a₁ < q:=Qa.mp fx
   have h2:a₂ < q:=Qa.mp fv
   have xi:((a₁+1)+(u0+q-(a₁+1)%q)%q)%q=u0:=d45 hq (a₁+1) u0 a0
   have hm2:((a₂+1)+(u0+q-(a₂+1)%q)%q)%q=u0:=d45 hq (a₂+1) u0 a0
   have hz:((a₁:ZMod q))=((a₂:ZMod q)):=by
    have dd:(((a₁+1)+(u0+q-(a₁+1)%q)%q:ℕ):ZMod q) =
      (((a₂+1)+(u0+q-(a₂+1)%q)%q:ℕ):ZMod q):=by
     rw [← natCast_mod,← natCast_mod ((a₂+1)+_),xi,hm2]
    rw [a9] at dd;push_cast at dd;linear_combination dd
   have:=congrArg ZMod.val hz
   rwa [val_natCast_of_lt h1,val_natCast_of_lt h2] at this
  ·
   intro b hb
   have j0:b < q:=Qa.mp hb
   refine ⟨(u0+2*q-b-1)%q,Qa.mpr (Ql _ hq),?_⟩
   set a:=(u0+2*q-b-1)%q
   have a37:(a+1)%q=(u0+q-b)%q:=by
    have hz:((a+1:ℕ):ZMod q)=((u0+q-b:ℕ):ZMod q):=by
     dsimp only [a];rw [cast_add,natCast_mod,← cast_add]
     have h1:u0+2*q-b-1+1=u0+q-b+q:=by omega
     rw [h1,cast_add,natCast_self,add_zero]
    have:=congrArg ZMod.val hz
    rw [← val_natCast_of_lt (Ql (a+1) hq),natCast_mod,
      ← val_natCast_of_lt (Ql (u0+q-b) hq),natCast_mod] at *
    exact this
   have bo:((u0+q-(a+1)%q)%q:ZMod q)=(b:ZMod q):=by
    rw [natCast_mod,a37]
    have s5:(u0+q-b)%q ≤ u0+q:=le_trans (Ql _ hq).le (by omega)
    rw [cast_sub s5,natCast_mod,cast_sub (by omega:b ≤ u0+q)]
    push_cast;ring
   have:=congrArg ZMod.val bo
   rwa [val_natCast_of_lt (Ql _ hq),val_natCast_of_lt j0] at this
 cases isTwo with
 | false =>
  simp only [M,false_eq_true,↓reduceIte]
  simp_rw [ej,sum_sub_distrib,sum_add_distrib,io]
  simp
 | true =>
  simp only [M,↓reduceIte]
  have of:∀ a:ℕ,
    (∑ b∈Finset.range (2*q),if (a+b+1)%q=u0 then ((a:ZMod P)+1-(b:ZMod P)) else 0) =
    2*((a:ZMod P)+1-(((u0+q-(a+1)%q)%q:ℕ):ZMod P))-(q:ZMod P):=fun a=>by
   rw [show 2*q=q+q by ring,sum_range_add]
   have eg:∀ b:ℕ,(a+(q+b)+1)%q=(a+b+1)%q:=fun b=>by rw [show a+(q+b)+1=(a+b+1)+q by omega,add_mod_right]
   simp_rw [eg]
   have ra:(∑ b∈Finset.range q,if (a+b+1)%q=u0 then ((a:ZMod P)+1-((q+b:ℕ):ZMod P)) else 0) =
     (∑ b∈Finset.range q,if (a+b+1)%q=u0 then ((a:ZMod P)+1-(b:ZMod P)) else 0) -
     (∑ b∈Finset.range q,if (a+b+1)%q=u0 then (q:ZMod P) else 0):=by
    rw [← sum_sub_distrib]
    refine Qb rfl λ b _↦ ?_
    split_ifs <;> [push_cast;skip] <;> ring
   have b60:(∑ b∈Finset.range q,if (a+b+1)%q=u0 then (q:ZMod P) else 0)=(q:ZMod P):=by
    have i7:∀ b:ℕ,(a+b+1)%q=((a+1)+b)%q:=fun b=>by rw [show a+b+1=a+1+b by omega]
    simp_rw [i7]
    exact d6 (a+1) u0 a0 (λ _↦ (q:ZMod P))
   rw [ra,b60,ej];ring
  simp_rw [of]
  rw [show 2*q=q+q by ring,sum_range_add]
  have jv:∀ a:ℕ,(q+a+1)%q=(a+1)%q:=fun a=>by rw [show q+a+1=(a+1)+q by omega,add_mod_right]
  simp_rw [jv,cast_add]
  simp_rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,sum_add_distrib,
   io,sum_const,card_range,nsmul_eq_mul]
  ring
lemma d19 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (a5:Odd q) (c7:2 < P) (χ:d115 q P) (isTwo:Bool) (r:ℕ) :
  let M:=if isTwo then 2*q else q
  ∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range M,
   (if (!isTwo||(a+b+1+c)%2==0) then
    χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P))
   else 0)=0:=by
 intro M
 have m8:∀ a b:ℕ,
   (∑ c∈Finset.range M,if (!isTwo||(a+b+1+c)%2==0) then
    χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) =
   (-quadF χ (r:ZMod q) ((a+b+1:ℕ):ZMod q))*((a:ZMod P)+1-(b:ZMod P)):=fun a b=>by
  rw [← d23 a5 χ isTwo r a b,sum_mul]
  exact Qb rfl λ c _↦ by split_ifs <;> ring
 simp_rw [m8]
 rw [d75 (q:=q) M (λ u↦ -quadF χ (r:ZMod q) u) (λ a b↦ (a:ZMod P)+1-(b:ZMod P))]
 have q0:∀ u0∈Finset.range q,
   (-quadF χ (r:ZMod q) (u0:ZMod q)) *
    (∑ a∈Finset.range M,∑ b∈Finset.range M,if (a+b+1)%q=u0 then ((a:ZMod P)+1-(b:ZMod P)) else 0) =
   (-quadF χ (r:ZMod q) (u0:ZMod q))*(if isTwo then (4*q:ZMod P) else (q:ZMod P)):=fun u0 a0=>by
  rw [d15 isTwo u0 (Qa.mp a0)]
 rw [Qb rfl q0,← sum_mul,sum_neg_distrib,
   d31 (quadF χ (r:ZMod q)),d30 c7,neg_zero,zero_mul]
lemma d20 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (a5:Odd q) (c7:2 < P) (χ:d115 q P) (isTwo:Bool) (r:ℕ) :
  let M:=if isTwo then 2*q else q
  ∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range M,
   (if (!isTwo||(a+b+1+c)%2==0) then
    χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
     (6*(((a:ZMod P)+1)^2+(b:ZMod P)^2)-6*(M:ZMod P)*((a:ZMod P)+1+(b:ZMod P)) +
      2*(M:ZMod P)^2)
   else 0)=0:=by
 intro M
 have hq:0 < q:=NeZero.pos q
 have m8:∀ a b:ℕ,
   (∑ c∈Finset.range M,if (!isTwo||(a+b+1+c)%2==0) then
    χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
     (6*(((a:ZMod P)+1)^2+(b:ZMod P)^2)-6*(M:ZMod P)*((a:ZMod P)+1+(b:ZMod P)) +
      2*(M:ZMod P)^2) else 0) =
   (-quadF χ (r:ZMod q) ((a+b+1:ℕ):ZMod q)) *
    (6*(((a:ZMod P)+1)^2+(b:ZMod P)^2)-6*(M:ZMod P)*((a:ZMod P)+1+(b:ZMod P)) +
     2*(M:ZMod P)^2):=fun a b=>by
  rw [← d23 a5 χ isTwo r a b,sum_mul]
  exact Qb rfl λ c _↦ by split_ifs <;> ring
 simp_rw [m8]
 let g1:ℕ→ ZMod P:=fun a=>6*((a:ZMod P)+1)^2-6*(M:ZMod P)*((a:ZMod P)+1)+(M:ZMod P)^2
 let g2:ℕ→ ZMod P:=fun b=>6*(b:ZMod P)^2-6*(M:ZMod P)*(b:ZMod P)+(M:ZMod P)^2
 have ov:∀ a b:ℕ,
   6*(((a:ZMod P)+1)^2+(b:ZMod P)^2)-6*(M:ZMod P)*((a:ZMod P)+1+(b:ZMod P)) +
    2*(M:ZMod P)^2=g1 a+g2 b:=fun a b=>by dsimp only [g1,g2];ring
 simp_rw [ov]
 rw [d75 (q:=q) M (λ u↦ -quadF χ (r:ZMod q) u) (λ a b↦ g1 a+g2 b)]
 have nn:∀ s u0:ℕ,u0 < q →
   (∑ x∈Finset.range q,if (s+x)%q=u0 then (1:ZMod P) else 0)=1:=fun s u0 a0 =>
  d6 s u0 a0 (λ _↦ (1:ZMod P))
 have za:∀ s u0:ℕ,u0 < q →
   (∑ x∈Finset.range M,if (s+x)%q=u0 then (1:ZMod P) else 0)=if isTwo then 2 else 1:=fun s u0 a0=>by
  cases isTwo with
  | false=>exact nn s u0 a0
  | true =>
   simp only [M,↓reduceIte]
   rw [show 2*q=q+q by ring,sum_range_add]
   have hsh:∀ x:ℕ,(s+(q+x))%q=(s+x)%q:=fun x=>by rw [show s+(q+x)=(s+x)+q by omega,add_mod_right]
   simp_rw [hsh,nn s u0 a0];ring
 let C:ZMod P:=(if isTwo then 2 else 1)*((∑ a∈Finset.range M,g1 a)+(∑ b∈Finset.range M,g2 b))
 have q0:∀ u0∈Finset.range q,
   (∑ a∈Finset.range M,∑ b∈Finset.range M,if (a+b+1)%q=u0 then g1 a+g2 b else 0)=C:=fun u0 a0=>by
  have b18:u0 < q:=Qa.mp a0
  have r5:(∑ a∈Finset.range M,∑ b∈Finset.range M,if (a+b+1)%q=u0 then g1 a+g2 b else 0) =
    (∑ a∈Finset.range M,g1 a*∑ b∈Finset.range M,if (a+1+b)%q=u0 then (1:ZMod P) else 0) +
    (∑ b∈Finset.range M,g2 b*∑ a∈Finset.range M,if (b+1+a)%q=u0 then (1:ZMod P) else 0):=by
   have h1:∀ a b:ℕ,(if (a+b+1)%q=u0 then g1 a+g2 b else 0) =
     (if (a+1+b)%q=u0 then g1 a*1 else 0)+(if (b+1+a)%q=u0 then g2 b*1 else 0):=fun a b=>by
    rw [show a+1+b=a+b+1 by omega,show b+1+a=a+b+1 by omega]
    split_ifs <;> ring
   simp_rw [h1,sum_add_distrib]
   congr 1
   ·
    refine Qb rfl λ a _↦ ?_
    rw [mul_sum];exact Qb rfl λ b _↦ by split_ifs <;> ring
   ·
    rw [Q6]
    refine Qb rfl λ b _↦ ?_
    rw [mul_sum];exact Qb rfl λ a _↦ by split_ifs <;> ring
  rw [r5]
  simp_rw [za _ u0 b18]
  dsimp only [C];rw [← sum_mul,← sum_mul];ring
 have x6:∀ u0∈Finset.range q,
   (-quadF χ (r:ZMod q) (u0:ZMod q)) *
    (∑ a∈Finset.range M,∑ b∈Finset.range M,if (a+b+1)%q=u0 then g1 a+g2 b else 0) =
   (-quadF χ (r:ZMod q) (u0:ZMod q))*C:=fun u0 a0=>by rw [q0 u0 a0]
 rw [Qb rfl x6,← sum_mul,sum_neg_distrib,
   d31 (quadF χ (r:ZMod q)),d30 c7,neg_zero,zero_mul]
lemma d24 {q P:ℕ} [Fact q.Prime] [Fact P.Prime] (j9:3 < P)
  (χ:d115 q P) (r L:ℕ) (i2:(q:ZMod P)≠0) (st:(L:ZMod P)≠0) :
  ∑ m∈Finset.range (L*q),
   quadF χ (r:ZMod q) (m:ZMod q) *
    ((((m:ZMod P)/((L*q:ℕ):ZMod P))^2 -
     ((m:ZMod P)/((L*q:ℕ):ZMod P))+(6:ZMod P)⁻¹)) =
  (L:ZMod P)⁻¹ *
   (quadF χ (r:ZMod q) 0*(6:ZMod P)⁻¹ +
   quadF χ (r:ZMod q) 1 *
    ∑ w∈Finset.Ico 1 q,
     χ.toFun ((w:ZMod q)^2) *
      (((w:ZMod P)/(q:ZMod P))^2-(w:ZMod P)/(q:ZMod P)+(6:ZMod P)⁻¹)):=by
 have hq:q.Prime:=Fact.out
 have z9:L*q=q*L+0:=by ring
 rw [Qb (congrArg Finset.range z9) (λ _ _↦ rfl),d29,
   range_zero,sum_empty,add_zero,Q6]
 have k0:∀ w∈Finset.range q,
   (∑ j∈Finset.range L,
    quadF χ (r:ZMod q) ((q*j+w:ℕ):ZMod q) *
     ((((q*j+w:ℕ):ZMod P)/((L*q:ℕ):ZMod P))^2 -
     (((q*j+w:ℕ):ZMod P)/((L*q:ℕ):ZMod P))+(6:ZMod P)⁻¹)) =
   (L:ZMod P)⁻¹ *
    (quadF χ (r:ZMod q) (w:ZMod q) *
     (((w:ZMod P)/(q:ZMod P))^2-(w:ZMod P)/(q:ZMod P)+(6:ZMod P)⁻¹)):=fun w _=>by
  have bc:∀ j:ℕ,((q*j+w:ℕ):ZMod q)=(w:ZMod q):=fun j=>by
   push_cast;simp
  simp_rw [bc,← mul_sum,d49 j9 q L w i2 st]
  ring
 rw [Qb rfl k0,← mul_sum]
 congr 1
 rw [Finset.range_eq_Ico,sum_eq_sum_Ico_succ_bot hq.pos]
 simp only [cast_zero,zero_div,zero_pow (by decide:2≠0),sub_zero,zero_add]
 congr 1
 rw [mul_sum]
 refine Qb rfl λ w hw↦ ?_
 have c8:(w:ZMod q)≠0:=by
  intro h
  have hd:q ∣ w:=(natCast_eq_zero_iff w q).mp h
  have t9:0 < w:=(Finset.mem_Ico.mp hw).1
  have du:w < q:=(Finset.mem_Ico.mp hw).2
  have:=Q4 t9 hd;omega
 rw [d73 χ (r:ZMod q) (w:ZMod q) c8];ring
lemma d59 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (a5:Odd q) (j9:3 < P) (χ:d115 q P) (isTwo:Bool)
  (r t:ℕ) (o9:0 < t) (n6:t%q=r)
  (i2:(q:ZMod P)≠0) (rg:(t:ZMod P)≠0) :
  let M:=if isTwo then 2*q else q
  (∑ k∈Finset.range (2*t),∑ a∈Finset.range M,∑ b∈Finset.range M,
   if (!isTwo||(a+b+1+k)%2==0) then
    χ.toFun ((coneNormZ t a b k:ℤ):ZMod q) *
     (((((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
      (((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹) +
     ((((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
      (((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹))
   else 0) =
  (t:ZMod P)⁻¹*d120 χ isTwo r:=by
 intro M
 have b5:=d42 (P:=P) (by omega)
 have eb:(t:ZMod q)=(r:ZMod q):=by rw [← n6,natCast_mod]
 let L:ℕ:=if isTwo then 4*t else 2*t
 have ss:L*q=2*t*M:=by cases isTwo <;> (simp only [L,M,false_eq_true,↓reduceIte];try ring)
 have st:(L:ZMod P)≠0:=by
  cases isTwo
  ·
   simp only [L,false_eq_true,↓reduceIte,cast_mul,cast_ofNat]
   exact mul_ne_zero b5 rg
  ·
   simp only [L,↓reduceIte,cast_mul,cast_ofNat]
   have qy:(4:ZMod P)≠0:=by rw [show (4:ZMod P)=2*2 by ring];exact mul_ne_zero b5 b5
   exact mul_ne_zero qy rg
 have c6:(∑     k∈Finset.range (2*t),∑ a∈Finset.range M,∑ b∈Finset.range M,
   if (!isTwo||(a+b+1+k)%2==0) then
    χ.toFun ((coneNormZ t a b k:ℤ):ZMod q) *
     (((((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
      (((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹) +
     ((((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
      (((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹))
   else 0) =
   (∑ k∈Finset.range (2*t),∑ a∈Finset.range M,
    quadF χ (r:ZMod q) ((2*t*(a+1)-k:ℤ):ZMod q) *
     ((((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
     (((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹)) +
   (∑ k∈Finset.range (2*t),∑ b∈Finset.range M,
    quadF χ (r:ZMod q) ((2*t*b+k:ℕ):ZMod q) *
     ((((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
     (((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹)):=by
  have ag:∀ k a b:ℕ,
    (if (!isTwo||(a+b+1+k)%2==0) then
     χ.toFun ((coneNormZ t a b k:ℤ):ZMod q) *
      (((((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
       (((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹) +
      ((((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
       (((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹))
    else 0) =
    (if (!isTwo||(a+b+1+k)%2==0) then
     χ.toFun ((coneNormZ t a b k:ℤ):ZMod q) *
      ((((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
      (((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹)
    else 0) +
    (if (!isTwo||(a+b+1+k)%2==0) then
     χ.toFun ((coneNormZ t a b k:ℤ):ZMod q) *
      ((((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
      (((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹)
    else 0):=fun k a b=>by split_ifs <;> ring
  simp_rw [ag,sum_add_distrib]
  congr 1
  ·
   refine Qb rfl λ k _↦ Qb rfl λ a _↦ ?_
   have cm:(∑ b∈Finset.range M,if (!isTwo||(a+b+1+k)%2==0) then
     χ.toFun ((coneNormZ t a b k:ℤ):ZMod q) *
      ((((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
      (((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹) else 0) =
     (∑ b∈Finset.range M,if (!isTwo||(a+b+1+k)%2==0) then
      χ.toFun ((coneNormZ r a b k:ℤ):ZMod q) else 0) *
     ((((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
     (((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹):=by
    rw [sum_mul]
    refine Qb rfl λ b _↦ ?_
    split_ifs
    · rw [d26 n6]
    · ring
   rw [cm,d22 a5 χ isTwo r a k]
   congr 2;push_cast;rw [eb]
  ·
   refine Qb rfl λ k _↦ ?_
   rw [Q6]
   refine Qb rfl λ b _↦ ?_
   have cm:(∑ a∈Finset.range M,if (!isTwo||(a+b+1+k)%2==0) then
     χ.toFun ((coneNormZ t a b k:ℤ):ZMod q) *
      ((((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
      (((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹) else 0) =
     (∑ a∈Finset.range M,if (!isTwo||((b+1)+a)%2==k%2) then
      χ.toFun ((((b+1)+a:ℕ):ZMod q)^2 +
       2*(r:ZMod q)*((2*t*b+k:ℕ):ZMod q)*(((b+1)+a:ℕ):ZMod q) -
       ((2*t*b+k:ℕ):ZMod q)^2) else 0) *
     ((((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
     (((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹):=by
    rw [sum_mul]
    refine Qb rfl λ a _↦ ?_
    have a7:(!isTwo||(a+b+1+k)%2==0)=(!isTwo||((b+1)+a)%2==k%2):=by
     cases isTwo <;> simp;omega
    rw [a7]
    split_ifs
    · congr 2;simp only [coneNormZ];push_cast;rw [eb];ring
    · ring
   rw [cm]
   congr 1
   exact d18 a5 isTwo (b+1) (k%2) (Ql k (by decide))
    (λ u:ZMod q↦ χ.toFun (u^2+2*(r:ZMod q)*((2*t*b+k:ℕ):ZMod q)*u -
     ((2*t*b+k:ℕ):ZMod q)^2))
 rw [c6]
 have hS2:(∑ k∈Finset.range (2*t),∑ b∈Finset.range M,
   quadF χ (r:ZMod q) ((2*t*b+k:ℕ):ZMod q) *
    ((((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
    (((2*t*b+k:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹)) =
   ∑ m∈Finset.range (L*q),
    quadF χ (r:ZMod q) (m:ZMod q) *
     ((((m:ZMod P)/((L*q:ℕ):ZMod P))^2 -
      ((m:ZMod P)/((L*q:ℕ):ZMod P))+(6:ZMod P)⁻¹)):=by
  rw [Q6,ss]
  have h:=d29 (2*t) M 0 (λ m↦ quadF χ (r:ZMod q) (m:ZMod q) *
   ((((m:ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
    ((m:ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹)))
  simpa using h.symm
 have hS1:(∑ k∈Finset.range (2*t),∑ a∈Finset.range M,
   quadF χ (r:ZMod q) ((2*t*(a+1)-k:ℤ):ZMod q) *
    ((((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
    (((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹)) =
   ∑ m∈Finset.range (L*q),
    quadF χ (r:ZMod q) (m:ZMod q) *
     ((((m:ZMod P)/((L*q:ℕ):ZMod P))^2 -
      ((m:ZMod P)/((L*q:ℕ):ZMod P))+(6:ZMod P)⁻¹)):=by
  rw [Q6,ss]
  have xs:∀ a∈Finset.range M,
    (∑ k∈Finset.range (2*t),
     quadF χ (r:ZMod q) ((2*t*(a+1)-k:ℤ):ZMod q) *
      ((((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
      (((2*t*(a+1)-k:ℤ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹)) =
    ∑ k'∈Finset.range (2*t),
     quadF χ (r:ZMod q) (((2*t*a+k'+1:ℕ):ZMod q)) *
      (((((2*t*a+k'+1:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
       (((2*t*a+k'+1:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹)):=fun a _=>by
   refine QT (λ k _↦ 2*t-1-k)
    (λ k hk↦ Qa.mpr (by have:=Qa.mp hk;omega))
    (λ k₁ hk₁ k₂ hk₂ h↦ by have:=Qa.mp hk₁;have:=Qa.mp hk₂;omega)
    (λ k' rv↦ ⟨2*t-1-k',Qa.mpr (by have:=Qa.mp rv;omega),
     by have:=Qa.mp rv;omega⟩)
    (λ   k hk↦ by
     have aa:=Qa.mp hk
     have a9:(2*(t:ℤ)*((a:ℤ)+1)-(k:ℤ))=((2*t*a+(2*t-1-k)+1:ℕ):ℤ):=by
      have nd:1+k ≤ 2*t:=by omega
      have z8:2*t*a+(2*t-1-k)+1+k=2*t*(a+1):=by
       have g5:(2*t-1-k)+1+k=2*t:=by omega
       linarith [show 2*t*(a+1)=2*t*a+2*t by ring]
      have hz:=congrArg (Nat.cast:ℕ→ ℤ) z8
      push_cast at hz ⊢;linarith
     rw [a9];push_cast;rfl)
  rw [Qb rfl xs]
  have b3:=(d29 (2*t) M 0 (λ m↦ quadF χ (r:ZMod q) ((m+1:ℕ):ZMod q) *
   (((((m+1:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))^2 -
    (((m+1:ℕ):ZMod P)/((2*t*M:ℕ):ZMod P))+(6:ZMod P)⁻¹)))).symm
  simp only [add_zero,range_zero,sum_empty] at b3
  rw [b3]
  set N:=2*t*M
  have kv:0 < N:=by
   have a8:0 < M:=by cases isTwo <;> [exact NeZero.pos q;exact mul_pos two_pos (NeZero.pos q)]
   exact mul_pos (mul_pos two_pos o9) a8
  have a84:(N:ZMod P)≠0:=by rw [← ss,cast_mul];exact mul_ne_zero st i2
  have b70:(N:ZMod q)=0:=by rw [← ss,cast_mul,natCast_self,mul_zero]
  have hfN:quadF χ (r:ZMod q) (N:ZMod q) *
    ((((N:ZMod P)/(N:ZMod P))^2-((N:ZMod P)/(N:ZMod P))+(6:ZMod P)⁻¹)) =
    quadF χ (r:ZMod q) (0:ZMod q) *
     ((((0:ZMod P)/(N:ZMod P))^2-((0:ZMod P)/(N:ZMod P))+(6:ZMod P)⁻¹)):=by
   rw [b70,div_self a84];ring
  have eg:∀ f:ℕ→ ZMod P,f N=f 0→ (∑ m∈Finset.range N,f (m+1))=∑ m∈Finset.range N,f m:=fun f h0=>by
   cases hN:N with
   | zero=>omega
   | succ n =>
    rw [hN] at h0
    rw [sum_range_succ,sum_range_succ',h0]
  exact eg (λ m↦ quadF χ (r:ZMod q) (m:ZMod q) *
   ((((m:ZMod P)/(N:ZMod P))^2-((m:ZMod P)/(N:ZMod P))+(6:ZMod P)⁻¹))) (by simpa using hfN)
 rw [hS1,hS2,d24 j9 χ r L i2 st]
 unfold d120
 cases isTwo with
 | false =>
  simp only [L,false_eq_true,↓reduceIte,cast_mul,cast_ofNat,one_mul]
  field_simp [b5,rg];ring
 | true =>
  simp only [L,↓reduceIte,cast_mul,cast_ofNat]
  have qy:(4:ZMod P)≠0:=by rw [show (4:ZMod P)=2*2 by ring];exact mul_ne_zero b5 b5
  field_simp [b5,qy,rg];ring
set_option maxHeartbeats 600000 in
theorem d9 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (a5:Odd q) (t6:5 ≤ P) (b7:q≠P)
  (χ:d115 q P) (isTwo:Bool)
  (r:ℕ) (n8:0 < r) (i1:r < q)
  (t:ℕ) (_ht0:0 < t) (n6:t%q=r) :
  d74 χ isTwo t=d122 χ isTwo r+d121 χ isTwo r*(t:ZMod P):=by
 have hq:q.Prime:=Fact.out
 have hP:P.Prime:=Fact.out
 have c7:2 < P:=by omega
 have j9:3 < P:=by omega
 have b5:=d42 c7
 have i2:(q:ZMod P)≠0:=by
  intro h
  have hd:P ∣ q:=(natCast_eq_zero_iff q P).mp h
  rcases hq.eq_one_or_self_of_dvd P hd with h1 | a9
  · have:=hP.two_le;omega
  · exact b7 a9.symm
 set M:=if isTwo then 2*q else q
 set R:=if isTwo then 2*r else (2*r)%q
 have gd:(M:ZMod P)≠0:=by
  cases isTwo
  · exact i2
  · simp only [M,↓reduceIte,cast_mul,cast_ofNat];exact mul_ne_zero b5 i2
 have a8:0 < M:=by cases isTwo <;> [exact hq.pos;exact mul_pos two_pos hq.pos]
 have v6:∀ t':ℕ,t'%q=r→ 2*t'=M*((2*t')/M)+R:=fun t' p2=>by
  have z7:(2*t')%M=R:=by
   cases isTwo with
   | false =>
    simp only [M,R,false_eq_true,↓reduceIte]
    conv_lhs=>rw [mul_mod,p2,← Qd i1,← mul_mod]
   | true =>
    simp only [M,R,↓reduceIte]
    have h1:t'=q*(t'/q)+r:=by rw [← p2];exact (Ze t' q).symm
    have h2:2*t'=(2*q)*(t'/q)+2*r:=by linarith
    rw [h2,Nat.mul_add_mod,Qd (by omega)]
  rw [← z7];exact (Ze (2*t') M).symm
 have sp:∀ t':ℕ,t'%q=r→ (((2*t')/M:ℕ):ZMod P)=(2*(t':ZMod P)-(R:ZMod P))*(M:ZMod P)⁻¹:=fun t' p2=>by
  have h:=congrArg (Nat.cast:ℕ→ ZMod P) (v6 t' p2)
  push_cast at h
  apply mul_right_cancel₀ gd
  rw [mul_assoc,inv_mul_cancel₀ gd,mul_one]
  linear_combination h.symm
 let sumW0f:ZMod P:=∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range M,
  if (!isTwo||(a+b+1+c)%2==0) then
   χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
    (3*(2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
    (6*(((a:ZMod P)+1)^2+(b:ZMod P)^2)-6*(M:ZMod P)*((a:ZMod P)+1+(b:ZMod P))+2*(M:ZMod P)^2))
  else 0
 let sumW0t:ZMod P:=∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range R,
  if (!isTwo||(a+b+1+c)%2==0) then
   χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
    (3*(2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
    (6*(((a:ZMod P)+1)^2+(b:ZMod P)^2)-6*(M:ZMod P)*((a:ZMod P)+1+(b:ZMod P))+2*(M:ZMod P)^2))
  else 0
 let sumW2t:ZMod P:=∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range R,
  if (!isTwo||(a+b+1+c)%2==0) then
   χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
    (2*(6*(((a:ZMod P)+1)^2+(b:ZMod P)^2)-6*(M:ZMod P)*((a:ZMod P)+1+(b:ZMod P))+2*(M:ZMod P)^2))
  else 0
 let sumU1t:ZMod P:=∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range R,
  if (!isTwo||(a+b+1+c)%2==0) then
   χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*(((a:ZMod P)+1-(b:ZMod P))*(c:ZMod P))
  else 0
 let A0:ZMod P:=-(R:ZMod P)*(M:ZMod P)⁻¹*sumW0f+sumW0t
 let A1:ZMod P:=2*(M:ZMod P)⁻¹*sumW0f+12*(R:ZMod P)*(M:ZMod P)⁻¹*d118 χ isTwo r -
   12*sumU1t+12*(R:ZMod P)*d119 χ isTwo r
 let A2:ZMod P:=-(24:ZMod P)*(M:ZMod P)⁻¹*d118 χ isTwo r+sumW2t-24*d119 χ isTwo r
 have rl:∀    t':ℕ,t'%q=r →
   d74 χ isTwo t'=A0+A1*(t':ZMod P)+A2*(t':ZMod P)^2:=fun t' p2=>by
  have wm:d74 χ isTwo t' =
    ∑ k∈Finset.range (2*t'),∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+k)%2==0) then
      χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q)*(d79 t' M a b k:ZMod P) else 0:=rfl
  rw [wm]
  set Q:=(2*t')/M
  have i4:2*t'=M*Q+R:=v6 t' p2
  rw [i4,d29]
  have k1:∀ j a b c:ℕ,(!isTwo||(a+b+1+(M*j+c))%2==0)=(!isTwo||(a+b+1+c)%2==0):=fun j a b c=>by
   cases isTwo
   · simp
   ·
    simp only [M,↓reduceIte,Bool.not_true,Bool.false_or]
    have:a+b+1+(2*q*j+c)=(a+b+1+c)+2*(q*j):=by ring
    rw [this,Z8]
  have pl:∀ k:ℕ,
    (∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+k)%2==0) then
      χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q)*(6*(k:ZMod P)^2) else 0)=0:=fun k=>by
   have h1:(∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+k)%2==0) then
      χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q)*(6*(k:ZMod P)^2) else 0) =
     (∑ a∈Finset.range M,∑ b∈Finset.range M,
      if (!isTwo||(a+b+1+k)%2==0) then
       χ.toFun ((coneNormZ r a b k:ℤ):ZMod q) else 0)*(6*(k:ZMod P)^2):=by
    simp_rw [sum_mul]
    refine Qb rfl λ a _↦ Qb rfl λ b _↦ ?_
    split_ifs
    · rw [d26 p2]
    · ring
   rw [h1,d2 a5 c7 χ isTwo r k n8 i1,zero_mul]
  have gq:∀      k:ℕ,
    (∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+k)%2==0) then
      χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q)*(d79 t' M a b k:ZMod P) else 0) =
    (∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+k)%2==0) then
      χ.toFun ((coneNormZ r a b k:ℤ):ZMod q) *
       (3*(2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
       (6*(((a:ZMod P)+1)^2+(b:ZMod P)^2)-6*(M:ZMod P)*((a:ZMod P)+1+(b:ZMod P))+2*(M:ZMod P)^2))
     else 0) +
    (t':ZMod P)^2*(∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+k)%2==0) then
      χ.toFun ((coneNormZ r a b k:ℤ):ZMod q) *
       (2*(6*(((a:ZMod P)+1)^2+(b:ZMod P)^2)-6*(M:ZMod P)*((a:ZMod P)+1+(b:ZMod P))+2*(M:ZMod P)^2))
     else 0) -
    12*(t':ZMod P)*(k:ZMod P)*(∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+k)%2==0) then
      χ.toFun ((coneNormZ r a b k:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P))
     else 0):=fun k=>by
   have h0:=pl k
   have r5:(∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+k)%2==0) then
      χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q)*(d79 t' M a b k:ZMod P) else 0) =
     (∑ a∈Finset.range M,∑ b∈Finset.range M,
      if (!isTwo||(a+b+1+k)%2==0) then
       χ.toFun ((coneNormZ r a b k:ℤ):ZMod q) *
        (3*(2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
        (6*(((a:ZMod P)+1)^2+(b:ZMod P)^2)-6*(M:ZMod P)*((a:ZMod P)+1+(b:ZMod P))+2*(M:ZMod P)^2))
      else 0) +
     (t':ZMod P)^2*(∑ a∈Finset.range M,∑ b∈Finset.range M,
      if (!isTwo||(a+b+1+k)%2==0) then
       χ.toFun ((coneNormZ r a b k:ℤ):ZMod q) *
        (2*(6*(((a:ZMod P)+1)^2+(b:ZMod P)^2)-6*(M:ZMod P)*((a:ZMod P)+1+(b:ZMod P))+2*(M:ZMod P)^2))
      else 0) -
     12*(t':ZMod P)*(k:ZMod P)*(∑ a∈Finset.range M,∑ b∈Finset.range M,
      if (!isTwo||(a+b+1+k)%2==0) then
       χ.toFun ((coneNormZ r a b k:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P))
      else 0) +
     (∑ a∈Finset.range M,∑ b∈Finset.range M,
      if (!isTwo||(a+b+1+k)%2==0) then
       χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q)*(6*(k:ZMod P)^2) else 0):=by
    simp_rw [mul_sum]
    rw [← sum_add_distrib,← sum_sub_distrib,← sum_add_distrib]
    refine Qb rfl λ a _↦ ?_
    rw [← sum_add_distrib,← sum_sub_distrib,← sum_add_distrib]
    refine Qb rfl λ b _↦ ?_
    split_ifs
    · rw [d26 p2];simp only [d79];push_cast;ring
    · ring
   rw [r5,h0,add_zero]
  have c3:∀ (K:ℕ) (f:ℕ→ ℕ→ ℕ→ ZMod P),
    (∑ c∈Finset.range K,∑ a∈Finset.range M,∑ b∈Finset.range M,f a b c) =
    ∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range K,f a b c:=fun K f=>by
   rw [Q6]
   exact Qb rfl λ a _↦ Q6
  have ue:∀      j:ℕ,
    (∑ c∈Finset.range M,∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+(M*j+c))%2==0) then
      χ.toFun ((coneNormZ t' a b ((M*j+c:ℕ):ℤ):ℤ):ZMod q)*(d79 t' M a b ((M*j+c:ℕ):ℤ):ZMod P)
     else 0) =
    sumW0f-12*(t':ZMod P)*d118 χ isTwo r:=fun j=>by
   simp_rw [gq,sum_sub_distrib,sum_add_distrib,← mul_sum]
   have km:∀ c a b:ℕ,((coneNormZ r a b ((M*j+c:ℕ):ℤ):ℤ):ZMod q)=((coneNormZ r a b c:ℤ):ZMod q):=fun c a b=>by
    simp only [coneNormZ];push_cast
    have o0:(M:ZMod q)=0:=by dsimp only [M];cases isTwo <;> simp
    rw [o0,zero_mul,zero_add]
   have es:(∑ c∈Finset.range M,∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+(M*j+c))%2==0) then
      χ.toFun ((coneNormZ r a b ((M*j+c:ℕ):ℤ):ℤ):ZMod q) *
       (3*(2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
       (6*(((a:ZMod P)+1)^2+(b:ZMod P)^2)-6*(M:ZMod P)*((a:ZMod P)+1+(b:ZMod P))+2*(M:ZMod P)^2))
     else 0)=sumW0f:=by
    rw [c3];refine Qb rfl λ a _↦ Qb rfl λ b _↦ Qb rfl λ c _↦ ?_
    rw [k1,km]
   have m5:(∑  c∈Finset.range M,∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+(M*j+c))%2==0) then
      χ.toFun ((coneNormZ r a b ((M*j+c:ℕ):ℤ):ℤ):ZMod q) *
       (2*(6*(((a:ZMod P)+1)^2+(b:ZMod P)^2)-6*(M:ZMod P)*((a:ZMod P)+1+(b:ZMod P))+2*(M:ZMod P)^2))
     else 0)=0:=by
    rw [c3]
    have a92:(∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range M,
      if (!isTwo||(a+b+1+(M*j+c))%2==0) then
       χ.toFun ((coneNormZ r a b ((M*j+c:ℕ):ℤ):ℤ):ZMod q) *
        (2*(6*(((a:ZMod P)+1)^2+(b:ZMod P)^2)-6*(M:ZMod P)*((a:ZMod P)+1+(b:ZMod P))+2*(M:ZMod P)^2))
      else 0) =
      2*∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range M,
       if (!isTwo||(a+b+1+c)%2==0) then
        χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
         (6*(((a:ZMod P)+1)^2+(b:ZMod P)^2)-6*(M:ZMod P)*((a:ZMod P)+1+(b:ZMod P))+2*(M:ZMod P)^2)
       else 0:=by
     simp_rw [mul_sum]
     refine Qb rfl λ a _↦ Qb rfl λ b _↦ Qb rfl λ c _↦ ?_
     rw [k1,km];split_ifs <;> ring
    rw [a92,d20 a5 c7 χ isTwo r,mul_zero]
   have rn:(∑  c∈Finset.range M,12*(t':ZMod P)*((M*j+c:ℕ):ZMod P) *
     ∑ a∈Finset.range M,∑ b∈Finset.range M,
      if (!isTwo||(a+b+1+(M*j+c))%2==0) then
       χ.toFun ((coneNormZ r a b ((M*j+c:ℕ):ℤ):ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P))
      else 0)=12*(t':ZMod P)*d118 χ isTwo r:=by
    have r5:∀ c:ℕ,
      12*(t':ZMod P)*((M*j+c:ℕ):ZMod P) *
       (∑ a∈Finset.range M,∑ b∈Finset.range M,
        if (!isTwo||(a+b+1+(M*j+c))%2==0) then
         χ.toFun ((coneNormZ r a b ((M*j+c:ℕ):ℤ):ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) =
      12*(t':ZMod P)*((M*j:ℕ):ZMod P) *
       (∑ a∈Finset.range M,∑ b∈Finset.range M,
        if (!isTwo||(a+b+1+c)%2==0) then
         χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) +
      12*(t':ZMod P) *
       (∑ a∈Finset.range M,∑ b∈Finset.range M,
        if (!isTwo||(a+b+1+c)%2==0) then
         χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*(((a:ZMod P)+1-(b:ZMod P))*(c:ZMod P)) else 0):=fun c=>by
     have h1:(∑ a∈Finset.range M,∑ b∈Finset.range M,
       if (!isTwo||(a+b+1+(M*j+c))%2==0) then
        χ.toFun ((coneNormZ r a b ((M*j+c:ℕ):ℤ):ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) =
       ∑ a∈Finset.range M,∑ b∈Finset.range M,
        if (!isTwo||(a+b+1+c)%2==0) then
         χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0 :=
      Qb rfl λ a _↦ Qb rfl λ b _↦ by rw [k1,km]
     rw [h1]
     have h2:(∑ a∈Finset.range M,∑ b∈Finset.range M,
       if (!isTwo||(a+b+1+c)%2==0) then
        χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*(((a:ZMod P)+1-(b:ZMod P))*(c:ZMod P)) else 0) =
       (c:ZMod P)*∑ a∈Finset.range M,∑ b∈Finset.range M,
        if (!isTwo||(a+b+1+c)%2==0) then
         χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0:=by
      simp_rw [mul_sum];refine Qb rfl λ a _↦ Qb rfl λ b _↦ by split_ifs <;> ring
     rw [h2];push_cast;ring
    simp_rw [r5,sum_add_distrib,← mul_sum]
    rw [c3,d19 a5 c7 χ isTwo r,mul_zero,zero_add,c3]
    rfl
   rw [es,m5,mul_zero,add_zero,rn]
  have a20:(∑   c∈Finset.range R,∑ a∈Finset.range M,∑ b∈Finset.range M,
    if (!isTwo||(a+b+1+(M*Q+c))%2==0) then
     χ.toFun ((coneNormZ t' a b ((M*Q+c:ℕ):ℤ):ℤ):ZMod q)*(d79 t' M a b ((M*Q+c:ℕ):ℤ):ZMod P)
    else 0) =
    sumW0t+(t':ZMod P)^2*sumW2t-12*(t':ZMod P)*((2*(t':ZMod P)-(R:ZMod P))*d119 χ isTwo r+sumU1t):=by
   simp_rw [gq,sum_sub_distrib,sum_add_distrib,← mul_sum]
   have kn:∀ c a b:ℕ,((coneNormZ r a b ((M*Q+c:ℕ):ℤ):ℤ):ZMod q)=((coneNormZ r a b c:ℤ):ZMod q):=fun c a b=>by
    simp only [coneNormZ];push_cast
    have o0:(M:ZMod q)=0:=by dsimp only [M];cases isTwo <;> simp
    rw [o0,zero_mul,zero_add]
   have zq:((M*Q:ℕ):ZMod P)=2*(t':ZMod P)-(R:ZMod P):=by
    have h:=congrArg (Nat.cast:ℕ→ ZMod P) i4;push_cast at h ⊢;linear_combination h.symm
   congr 1
   ·
    congr 1
    · rw [c3];refine Qb rfl λ a _↦ Qb rfl λ b _↦ Qb rfl λ c _↦ by rw [k1,kn]
    · congr 1;rw [c3];refine Qb rfl λ a _↦ Qb rfl λ b _↦ Qb rfl λ c _↦ by rw [k1,kn]
   ·
    have r5:∀ c:ℕ,
      12*(t':ZMod P)*((M*Q+c:ℕ):ZMod P) *
       (∑ a∈Finset.range M,∑ b∈Finset.range M,
        if (!isTwo||(a+b+1+(M*Q+c))%2==0) then
         χ.toFun ((coneNormZ r a b ((M*Q+c:ℕ):ℤ):ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) =
      12*(t':ZMod P)*(2*(t':ZMod P)-(R:ZMod P)) *
       (∑ a∈Finset.range M,∑ b∈Finset.range M,
        if (!isTwo||(a+b+1+c)%2==0) then
         χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) +
      12*(t':ZMod P) *
       (∑ a∈Finset.range M,∑ b∈Finset.range M,
        if (!isTwo||(a+b+1+c)%2==0) then
         χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*(((a:ZMod P)+1-(b:ZMod P))*(c:ZMod P)) else 0):=fun c=>by
     have h1:(∑ a∈Finset.range M,∑ b∈Finset.range M,
       if (!isTwo||(a+b+1+(M*Q+c))%2==0) then
        χ.toFun ((coneNormZ r a b ((M*Q+c:ℕ):ℤ):ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) =
       ∑ a∈Finset.range M,∑ b∈Finset.range M,
        if (!isTwo||(a+b+1+c)%2==0) then
         χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0 :=
      Qb rfl λ a _↦ Qb rfl λ b _↦ by rw [k1,kn]
     rw [h1]
     have h2:(∑ a∈Finset.range M,∑ b∈Finset.range M,
       if (!isTwo||(a+b+1+c)%2==0) then
        χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*(((a:ZMod P)+1-(b:ZMod P))*(c:ZMod P)) else 0) =
       (c:ZMod P)*∑ a∈Finset.range M,∑ b∈Finset.range M,
        if (!isTwo||(a+b+1+c)%2==0) then
         χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0:=by
      simp_rw [mul_sum];refine Qb rfl λ a _↦ Qb rfl λ b _↦ by split_ifs <;> ring
     rw [h2,cast_add,zq];ring
    simp_rw [r5,sum_add_distrib,← mul_sum,c3]
    dsimp only [d119,sumU1t];ring
  simp_rw [ue]
  rw [sum_const,card_range,nsmul_eq_mul,sp t' p2,a20]
  dsimp only [A0,A1,A2];ring
 let E:ZMod P:=-(6:ZMod P)*(R:ZMod P)*(M:ZMod P)⁻¹*d118 χ isTwo r +
   6*sumU1t-6*(R:ZMod P)*d119 χ isTwo r+6*(M:ZMod P)^2*d120 χ isTwo r
 have pk:∀       t':ℕ,0 < t'→ t'%q=r→ (t':ZMod P)≠0 →
   d74 χ isTwo t'=d122 χ isTwo r+d121 χ isTwo r*(t':ZMod P)+E*(t':ZMod P)⁻¹:=fun t' b21 p2 jg=>by
  have m0:=d43 j9
  have e22:((2*t'*M:ℕ):ZMod P)≠0:=by push_cast;exact mul_ne_zero (mul_ne_zero b5 jg) gd
  have hid:∀ a b k:ℕ,
    (d79 t' M a b k:ZMod P) =
    3*((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P))) +
    6*(t':ZMod P)⁻¹*(((a:ZMod P)+1-(b:ZMod P))*(k:ZMod P)) -
    3*(t':ZMod P)⁻¹^2*(k:ZMod P)^2 +
    6*(M:ZMod P)^2*(2*(t':ZMod P)^2+1) *
     (((((2*t'*(a+1)-k:ℤ):ZMod P)/((2*t'*M:ℕ):ZMod P))^2 -
      (((2*t'*(a+1)-k:ℤ):ZMod P)/((2*t'*M:ℕ):ZMod P))+(6:ZMod P)⁻¹) +
     ((((2*t'*b+k:ℕ):ZMod P)/((2*t'*M:ℕ):ZMod P))^2 -
      (((2*t'*b+k:ℕ):ZMod P)/((2*t'*M:ℕ):ZMod P))+(6:ZMod P)⁻¹)):=fun a b k=>by
   simp only [d79];push_cast
   field_simp [b5,m0,jg,gd]
   ring
  have wm:d74 χ isTwo t' =
    ∑ k∈Finset.range (2*t'),∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+k)%2==0) then
      χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q)*(d79 t' M a b k:ZMod P) else 0:=rfl
  rw [wm]
  simp_rw [hid]
  have b24:(∑  k∈Finset.range (2*t'),∑ a∈Finset.range M,∑ b∈Finset.range M,
    if (!isTwo||(a+b+1+k)%2==0) then
     χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q) *
      (3*((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P))) +
      6*(t':ZMod P)⁻¹*(((a:ZMod P)+1-(b:ZMod P))*(k:ZMod P)) -
      3*(t':ZMod P)⁻¹^2*(k:ZMod P)^2 +
      6*(M:ZMod P)^2*(2*(t':ZMod P)^2+1) *
       (((((2*t'*(a+1)-k:ℤ):ZMod P)/((2*t'*M:ℕ):ZMod P))^2 -
        (((2*t'*(a+1)-k:ℤ):ZMod P)/((2*t'*M:ℕ):ZMod P))+(6:ZMod P)⁻¹) +
        ((((2*t'*b+k:ℕ):ZMod P)/((2*t'*M:ℕ):ZMod P))^2 -
        (((2*t'*b+k:ℕ):ZMod P)/((2*t'*M:ℕ):ZMod P))+(6:ZMod P)⁻¹)))
    else 0) =
    3*(∑ k∈Finset.range (2*t'),∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+k)%2==0) then
      χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q) *
       ((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P))) else 0) +
    6*(t':ZMod P)⁻¹*(∑ k∈Finset.range (2*t'),(k:ZMod P)*∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+k)%2==0) then
      χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) -
    3*(t':ZMod P)⁻¹^2*(∑ k∈Finset.range (2*t'),(k:ZMod P)^2*∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+k)%2==0) then
      χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q) else 0) +
    6*(M:ZMod P)^2*(2*(t':ZMod P)^2+1) *
     (∑ k∈Finset.range (2*t'),∑ a∈Finset.range M,∑ b∈Finset.range M,
      if (!isTwo||(a+b+1+k)%2==0) then
       χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q) *
        (((((2*t'*(a+1)-k:ℤ):ZMod P)/((2*t'*M:ℕ):ZMod P))^2 -
         (((2*t'*(a+1)-k:ℤ):ZMod P)/((2*t'*M:ℕ):ZMod P))+(6:ZMod P)⁻¹) +
        ((((2*t'*b+k:ℕ):ZMod P)/((2*t'*M:ℕ):ZMod P))^2 -
         (((2*t'*b+k:ℕ):ZMod P)/((2*t'*M:ℕ):ZMod P))+(6:ZMod P)⁻¹))
      else 0):=by
   simp_rw [mul_sum]
   rw [← sum_add_distrib,← sum_sub_distrib,← sum_add_distrib]
   refine Qb rfl λ k _↦ ?_
   rw [← sum_add_distrib,← sum_sub_distrib,← sum_add_distrib]
   refine Qb rfl λ a _↦ ?_
   rw [← sum_add_distrib,← sum_sub_distrib,← sum_add_distrib]
   refine Qb rfl λ b _↦ ?_
   split_ifs <;> ring
  rw [b24,d59 a5 j9 χ isTwo r t' b21 p2 i2 jg]
  have rn:(∑ k∈Finset.range (2*t'),(k:ZMod P)^2*∑ a∈Finset.range M,∑ b∈Finset.range M,
    if (!isTwo||(a+b+1+k)%2==0) then χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q) else 0)=0:=by
   refine Xg λ k _↦ ?_
   have h0:(∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+k)%2==0) then χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q) else 0)=0:=by
    have h1:∀ a b:ℕ,((coneNormZ t' a b k:ℤ):ZMod q)=((coneNormZ r a b k:ℤ):ZMod q):=fun a b =>
     d26 p2
    simp_rw [h1]
    exact d2 a5 c7 χ isTwo r k n8 i1
   rw [h0,mul_zero]
  set Q:=(2*t')/M
  have i4:2*t'=M*Q+R:=v6 t' p2
  have c3:∀ (K:ℕ) (f:ℕ→ ℕ→ ℕ→ ZMod P),
    (∑ c∈Finset.range K,∑ a∈Finset.range M,∑ b∈Finset.range M,f a b c) =
    ∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range K,f a b c:=fun K f=>by
   rw [Q6];exact Qb rfl λ a _↦ Q6
  have bl:∀ j a b c:ℕ,((coneNormZ t' a b ((M*j+c:ℕ):ℤ):ℤ):ZMod q)=((coneNormZ r a b c:ℤ):ZMod q):=fun j a b c=>by
   have htq:(t':ZMod q)=(r:ZMod q):=by rw [← p2,natCast_mod]
   have o0:(M:ZMod q)=0:=by dsimp only [M];cases isTwo <;> simp
   simp only [coneNormZ];push_cast;rw [htq,o0,zero_mul,zero_add]
  have y1:∀ j a b c:ℕ,(!isTwo||(a+b+1+(M*j+c))%2==0)=(!isTwo||(a+b+1+c)%2==0):=fun j a b c=>by
   cases isTwo
   · simp
   ·
    simp only [M,↓reduceIte,Bool.not_true,Bool.false_or]
    have:a+b+1+(2*q*j+c)=(a+b+1+c)+2*(q*j):=by ring
    rw [this,Z8]
  have es:(∑ k∈Finset.range (2*t'),∑ a∈Finset.range M,∑ b∈Finset.range M,
    if (!isTwo||(a+b+1+k)%2==0) then
     χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q) *
      ((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P))) else 0) =
    (Q:ZMod P)*sumDf χ isTwo r+sumDt χ isTwo r:=by
   rw [i4,d29]
   have hj:∀ j:ℕ,(∑ c∈Finset.range M,∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+(M*j+c))%2==0) then
      χ.toFun ((coneNormZ t' a b ((M*j+c:ℕ):ℤ):ℤ):ZMod q) *
       ((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P))) else 0) =
     sumDf χ isTwo r:=fun j=>by
    rw [c3];refine Qb rfl λ a _↦ Qb rfl λ b _↦ Qb rfl λ c _↦ by rw [y1,bl]
   have vz:(∑ c∈Finset.range R,∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+(M*Q+c))%2==0) then
      χ.toFun ((coneNormZ t' a b ((M*Q+c:ℕ):ℤ):ℤ):ZMod q) *
       ((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P))) else 0) =
     sumDt χ isTwo r:=by
    rw [c3];refine Qb rfl λ a _↦ Qb rfl λ b _↦ Qb rfl λ c _↦ by rw [y1,bl]
   simp_rw [hj,sum_const,card_range,nsmul_eq_mul,vz]
  have m5:(∑  k∈Finset.range (2*t'),(k:ZMod P)*∑ a∈Finset.range M,∑ b∈Finset.range M,
    if (!isTwo||(a+b+1+k)%2==0) then
     χ.toFun ((coneNormZ t' a b k:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) =
    (Q:ZMod P)*d118 χ isTwo r+(2*(t':ZMod P)-(R:ZMod P))*d119 χ isTwo r+sumU1t:=by
   rw [i4,d29]
   have zq:((M*Q:ℕ):ZMod P)=2*(t':ZMod P)-(R:ZMod P):=by
    have h:=congrArg (Nat.cast:ℕ→ ZMod P) i4;push_cast at h ⊢;linear_combination h.symm
   have hj:∀ j:ℕ,(∑ c∈Finset.range M,((M*j+c:ℕ):ZMod P)*∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+(M*j+c))%2==0) then
      χ.toFun ((coneNormZ t' a b ((M*j+c:ℕ):ℤ):ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) =
     d118 χ isTwo r:=fun j=>by
    have r5:∀ c:ℕ,((M*j+c:ℕ):ZMod P)*(∑ a∈Finset.range M,∑ b∈Finset.range M,
      if (!isTwo||(a+b+1+(M*j+c))%2==0) then
       χ.toFun ((coneNormZ t' a b ((M*j+c:ℕ):ℤ):ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) =
      ((M*j:ℕ):ZMod P)*(∑ a∈Finset.range M,∑ b∈Finset.range M,
       if (!isTwo||(a+b+1+c)%2==0) then
        χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) +
      (∑ a∈Finset.range M,∑ b∈Finset.range M,
       if (!isTwo||(a+b+1+c)%2==0) then
        χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*(((a:ZMod P)+1-(b:ZMod P))*(c:ZMod P)) else 0):=fun c=>by
     have h1:(∑ a∈Finset.range M,∑ b∈Finset.range M,
       if (!isTwo||(a+b+1+(M*j+c))%2==0) then
        χ.toFun ((coneNormZ t' a b ((M*j+c:ℕ):ℤ):ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) =
       ∑ a∈Finset.range M,∑ b∈Finset.range M,
        if (!isTwo||(a+b+1+c)%2==0) then
         χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0 :=
      Qb rfl λ a _↦ Qb rfl λ b _↦ by rw [y1,bl]
     rw [h1]
     have h2:(∑ a∈Finset.range M,∑ b∈Finset.range M,
       if (!isTwo||(a+b+1+c)%2==0) then
        χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*(((a:ZMod P)+1-(b:ZMod P))*(c:ZMod P)) else 0) =
       (c:ZMod P)*∑ a∈Finset.range M,∑ b∈Finset.range M,
        if (!isTwo||(a+b+1+c)%2==0) then
         χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0:=by
      simp_rw [mul_sum];refine Qb rfl λ a _↦ Qb rfl λ b _↦ by split_ifs <;> ring
     rw [h2];push_cast;ring
    simp_rw [r5,sum_add_distrib,← mul_sum]
    rw [c3,d19 a5 c7 χ isTwo r,mul_zero,zero_add,c3];rfl
   have vz:(∑  c∈Finset.range R,((M*Q+c:ℕ):ZMod P)*∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+(M*Q+c))%2==0) then
      χ.toFun ((coneNormZ t' a b ((M*Q+c:ℕ):ℤ):ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) =
     (2*(t':ZMod P)-(R:ZMod P))*d119 χ isTwo r+sumU1t:=by
    have r5:∀ c:ℕ,((M*Q+c:ℕ):ZMod P)*(∑ a∈Finset.range M,∑ b∈Finset.range M,
      if (!isTwo||(a+b+1+(M*Q+c))%2==0) then
       χ.toFun ((coneNormZ t' a b ((M*Q+c:ℕ):ℤ):ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) =
      (2*(t':ZMod P)-(R:ZMod P))*(∑ a∈Finset.range M,∑ b∈Finset.range M,
       if (!isTwo||(a+b+1+c)%2==0) then
        χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) +
      (∑ a∈Finset.range M,∑ b∈Finset.range M,
       if (!isTwo||(a+b+1+c)%2==0) then
        χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*(((a:ZMod P)+1-(b:ZMod P))*(c:ZMod P)) else 0):=fun c=>by
     have h1:(∑ a∈Finset.range M,∑ b∈Finset.range M,
       if (!isTwo||(a+b+1+(M*Q+c))%2==0) then
        χ.toFun ((coneNormZ t' a b ((M*Q+c:ℕ):ℤ):ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0) =
       ∑ a∈Finset.range M,∑ b∈Finset.range M,
        if (!isTwo||(a+b+1+c)%2==0) then
         χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0 :=
      Qb rfl λ a _↦ Qb rfl λ b _↦ by rw [y1,bl]
     rw [h1]
     have h2:(∑ a∈Finset.range M,∑ b∈Finset.range M,
       if (!isTwo||(a+b+1+c)%2==0) then
        χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*(((a:ZMod P)+1-(b:ZMod P))*(c:ZMod P)) else 0) =
       (c:ZMod P)*∑ a∈Finset.range M,∑ b∈Finset.range M,
        if (!isTwo||(a+b+1+c)%2==0) then
         χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0:=by
      simp_rw [mul_sum];refine Qb rfl λ a _↦ Qb rfl λ b _↦ by split_ifs <;> ring
     rw [h2,cast_add,zq];ring
    simp_rw [r5,sum_add_distrib,← mul_sum]
    rw [c3,c3];rfl
   simp_rw [hj,sum_const,card_range,nsmul_eq_mul,vz];ring
  rw [es,m5,rn,mul_zero,sub_zero,sp t' p2]
  have kw:(if isTwo then 2*q else q)=M:=rfl
  have kt:(if isTwo then 2*r else (2*r)%q)=R:=rfl
  simp only [d122,d121,E,kw,kt]
  field_simp [jg,gd]
  ring
 let poly:Polynomial (ZMod P) :=
  Polynomial.C (-E)+Polynomial.C (A0-d122 χ isTwo r)*Polynomial.X +
  Polynomial.C (A1-d121 χ isTwo r)*Polynomial.X^2+Polynomial.C A2*Polynomial.X^3
 have u1:poly=0:=by
  by_contra e5
  have b59:poly.natDegree ≤ 3:=by
   refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
   ·
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    ·
     refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
     · simp [Polynomial.natDegree_C]
     · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
   · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have c9:Nat.Coprime q P:=(XE hq hP).mpr b7
  have wo:∀ T:ZMod P,T≠0→ T∈poly.roots.toFinset:=fun T hT=>by
   rw [Multiset.mem_toFinset,Polynomial.mem_roots e5,Polynomial.IsRoot.def]
   let e:=ZMod.chineseRemainder c9
   let x:=e.symm ((r:ZMod q),T)
   let t':=x.val
   have z3:t'%q=r:=by
    have h1:(t':ZMod q)=(r:ZMod q):=by
     have:=congrArg Prod.fst (e.apply_symm_apply ((r:ZMod q),T))
     simpa [e,x,t',ZMod.chineseRemainder] using this
    have:=congrArg ZMod.val h1
    rw [val_natCast,val_natCast_of_lt i1] at this
    exact this
   have te:0 < t':=by
    by_contra h0
    have:t'=0:=by omega
    rw [this,Nat.zero_mod] at z3;omega
   have ec:(t':ZMod P)=T:=by
    have:=congrArg Prod.snd (e.apply_symm_apply ((r:ZMod q),T))
    simpa [e,x,t',ZMod.chineseRemainder] using this
   have h1:=rl t' z3
   have h2:=pk t' te z3 (by rw [ec];exact hT)
   have a9:=h1.symm.trans h2
   rw [ec] at a9
   have b3:=congrArg (λ u↦ T*u) a9
   have zi:T*T⁻¹=1:=mul_inv_cancel₀ hT
   have jq:poly.eval T =
     -E+(A0-d122 χ isTwo r)*T+(A1-d121 χ isTwo r)*T^2+A2*T^3:=by
    simp [poly]
   rw [jq]
   linear_combination b3+E*zi
  have g5:(Finset.univ.erase (0:ZMod P)) ⊆ poly.roots.toFinset:=fun T hT =>
   wo T (Finset.mem_erase.mp hT).1
  have b63:(Finset.univ.erase (0:ZMod P)).card ≤ poly.roots.toFinset.card :=
   Finset.card_le_card g5
  have b09:(Finset.univ.erase (0:ZMod P)).card=P-1:=by rw [Finset.card_erase_of_mem (ZN _),Finset.card_univ,ZMod.card]
  have b08:poly.roots.toFinset.card ≤ 3 :=
   le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' poly) b59)
  omega
 have hA2:A2=0:=by
  have:=congrArg (λ p↦ p.coeff 3) u1
  simp only [poly,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,
   Polynomial.coeff_C,ZO] at this
  simpa using this
 have hA1:A1=d121 χ isTwo r:=by
  have:=congrArg (λ p↦ p.coeff 2) u1
  simp only [poly,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,
   Polynomial.coeff_C,ZO] at this
  exact Zx.mp (by simpa using this)
 have sw:A0=d122 χ isTwo r:=by
  have:=congrArg (λ p↦ p.coeff 1) u1
  simp only [poly,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,
   Polynomial.coeff_C,ZO] at this
  exact Zx.mp (by simpa using this)
 rw [rl t n6,sw,hA1,hA2,zero_mul,add_zero]
private lemma d50 {R:Type*} [Ring R] {a b:ℕ} (h:b ≤ a) :
  ((a-b:ℕ):R)=(a:R)-(b:R):=by
 have hc:=congrArg (Nat.cast:ℕ→ R) (sub_add_cancel h)
 push_cast at hc
 exact eq_sub_of_add_eq hc
theorem d16 {q d P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (hd:2 ≤ d) (t6:5 ≤ P) (b7:q≠P)
  (expTable:ℕ→ ℕ)
  (h1:expTable 1%d=0)
  (b3:∀ a b:ZMod q,a≠0→ b≠0→ expTable (a*b).val%d=(expTable a.val+expTable b.val)%d)
  (z:ZMod P) (kj:Polynomial.aeval z (cyclotomic d ℤ)=0)
  (χ:d115 q P) (de:∀ a:ZMod q,χ.toFun a=if a=0 then 0 else z^(expTable a.val))
  (ee : ∑ a∈Finset.range q,(a:ZMod P)*χ.toFun (a:ZMod q)=0)
  (t n:ℕ) (o9:0 < t) (rq:(n:ZMod P)≠0)
  (chiK_val:ℕ→ ℤ)
  (m9     :
   let χC:=d78 q d hd expTable h1 b3
   χC 2*((-(1/(q:ℂ))*∑ a∈Finset.range q,(a:ℂ)*χC a) *
   (-(1/((q*(8*n):ℕ):ℂ)) *
     ∑ b∈Finset.range (q*(8*n)),(b:ℂ)*(χC b*(chiK_val b:ℂ)))) =
   χC 2*(∑ k:Fin (2*t),∑ a∈Finset.range q,∑ b∈Finset.range q,
    χC ((coneNormZ t a b k.val:ℤ):ZMod q) *
     (let x₁:ℝ:=((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)
     let x₂:ℝ:=((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)
     (((x₁-1/2)*(x₂-1/2) +
      ((2*(t:ℝ)^2+1)/2)*((x₁^2-x₁+1/6)+(x₂^2-x₂+1/6)):ℝ):ℂ))) +
   (∑ k:Fin (2*t),∑ a∈Finset.range (2*q),∑ b∈Finset.range (2*q),
    if (a+b+1+k.val)%2=0 then
     χC ((coneNormZ t a b k.val:ℤ):ZMod q) *
      (let x₁:ℝ:=((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)
      let x₂:ℝ:=((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)
      (((x₁-1/2)*(x₂-1/2) +
       ((2*(t:ℝ)^2+1)/2)*((x₁^2-x₁+1/6)+(x₂^2-x₂+1/6)):ℝ):ℂ))
    else 0)) :
  4*χ.toFun 2*d74 χ false t+d74 χ true t=0:=by
 have hq:q.Prime:=Fact.out
 have hP:P.Prime:=Fact.out
 have c4:0 < q:=hq.pos
 have e3:0 < 2*q:=by omega
 have i2:(q:ZMod P)≠0:=by
  intro h
  have j5:P ∣ q:=(natCast_eq_zero_iff q P).mp h
  rcases hq.eq_one_or_self_of_dvd P j5 with h1' | a9
  · have:=hP.two_le;omega
  · exact b7 a9.symm
 have h2P:(2:ZMod P)≠0:=d42 (by omega)
 have h8P:(8:ZMod P)≠0:=by rw [show (8:ZMod P)=2*2*2 by ring];exact mul_ne_zero (mul_ne_zero h2P h2P) h2P
 set χC:=d78 q d hd expTable h1 b3
 set ζ:ℂ:=Complex.exp (2*Real.pi*Complex.I/(d:ℂ))
 have hqC:(q:ℂ)≠0:=Zg.mpr c4.ne'
 have b33:((q*(8*n):ℕ):ℂ)≠0:=by
  have v9:n≠0:=fun h0=>by subst h0;simp at rq
  exact Zg.mpr (mul_ne_zero c4.ne' (mul_ne_zero (by decide) v9))
 let polyL:Polynomial ℤ :=
  Polynomial.C (48*(q:ℤ)^2)*d114 q expTable (2:ZMod q) *
   (∑ a∈Finset.range q,Polynomial.C (a:ℤ)*d114 q expTable (a:ZMod q)) *
   (∑ b∈Finset.range (q*(8*n)),Polynomial.C ((b:ℤ)*chiK_val b)*d114 q expTable (b:ZMod q))
 let polyR1:Polynomial ℤ :=
  ∑ k∈Finset.range (2*t),∑ a∈Finset.range q,∑ b∈Finset.range q,
   d114 q expTable ((coneNormZ t a b k:ℤ):ZMod q)*Polynomial.C (d79 t q a b k)
 let polyR2:Polynomial ℤ :=
  ∑ k∈Finset.range (2*t),∑ a∈Finset.range (2*q),∑ b∈Finset.range (2*q),
   if (a+b+1+k)%2=0 then
    d114 q expTable ((coneNormZ t a b k:ℤ):ZMod q)*Polynomial.C (d79 t ((2*q:ℕ):ℤ) a b k)
   else 0
 let polyR:Polynomial ℤ :=
  Polynomial.C ((q:ℤ)*((q*(8*n):ℕ):ℤ)) *
   (Polynomial.C 4*d114 q expTable (2:ZMod q)*polyR1+polyR2)
 have uj:Polynomial.aeval      ζ (polyL-polyR)=0:=by
  rw [map_sub,Zx]
  have ju:=congrArg (λ x:ℂ↦ ((48*(q:ℤ)^2:ℤ):ℂ)*((q:ℂ)*((q*(8*n):ℕ):ℂ))*x) m9
  have uz:Polynomial.aeval ζ polyL =
    ((48*(q:ℤ)^2:ℤ):ℂ)*((q:ℂ)*((q*(8*n):ℕ):ℂ)) *
     (χC 2*((-(1/(q:ℂ))*∑ a∈Finset.range q,(a:ℂ)*χC a) *
     (-(1/((q*(8*n):ℕ):ℂ)) *
       ∑ b∈Finset.range (q*(8*n)),(b:ℂ)*(χC b*(chiK_val b:ℂ))))):=by
   simp only [polyL,ζ,map_mul,map_sum,Polynomial.aeval_C,map_intCast,map_natCast,map_pow,map_ofNat,
    d14 hd expTable h1 b3,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat,eq_intCast]
   have wk:(∑ b∈Finset.range (q*(8*n)),(b:ℂ)*(chiK_val b:ℂ)*χC b) =
     ∑ b∈Finset.range (q*(8*n)),(b:ℂ)*(χC b*(chiK_val b:ℂ)) :=
    Qb rfl λ b _↦ by ring
   rw [wk]
   field_simp [hqC,b33]
   ring
  have qq:Polynomial.aeval ζ polyR1 =
    (12*(q:ℂ)^2)*∑ k:Fin (2*t),∑ a∈Finset.range q,∑ b∈Finset.range q,
     χC ((coneNormZ t a b k.val:ℤ):ZMod q) *
      (let x₁:ℝ:=((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)
      let x₂:ℝ:=((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)
      (((x₁-1/2)*(x₂-1/2) +
       ((2*(t:ℝ)^2+1)/2)*((x₁^2-x₁+1/6)+(x₂^2-x₂+1/6)):ℝ):ℂ)):=by
   simp only [polyR1,ζ,map_sum,map_mul,map_intCast,
    d14 hd expTable h1 b3,eq_intCast]
   rw [← QQ _ (2*t),mul_sum]
   refine Qb rfl λ k _↦ ?_
   rw [mul_sum];refine Qb rfl λ a _↦ ?_
   rw [mul_sum];refine Qb rfl λ b _↦ ?_
   have k0:=congrArg (Complex.ofReal) (d0 t q a b k o9 c4)
   simp only [ofReal_intCast,ofReal_mul,ofReal_pow,ofReal_natCast,
    Complex.ofReal_ofNat] at k0
   rw [k0];ring
  have qn:Polynomial.aeval       ζ polyR2 =
    (48*(q:ℂ)^2)*∑ k:Fin (2*t),∑ a∈Finset.range (2*q),∑ b∈Finset.range (2*q),
     if (a+b+1+k.val)%2=0 then
      χC ((coneNormZ t a b k.val:ℤ):ZMod q) *
       (let x₁:ℝ:=((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)
       let x₂:ℝ:=((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)
       (((x₁-1/2)*(x₂-1/2) +
        ((2*(t:ℝ)^2+1)/2)*((x₁^2-x₁+1/6)+(x₂^2-x₂+1/6)):ℝ):ℂ))
     else 0:=by
   simp only [polyR2,map_sum]
   rw [← QQ _ (2*t),mul_sum]
   refine Qb rfl λ k _↦ ?_
   rw [mul_sum];refine Qb rfl λ a _↦ ?_
   rw [mul_sum];refine Qb rfl λ b _↦ ?_
   split_ifs
   ·
    simp only [ζ,map_mul,map_intCast,d14 hd expTable h1 b3,eq_intCast]
    have k0:=congrArg (Complex.ofReal) (d0 t (2*q) a b k o9 e3)
    simp only [ofReal_intCast,ofReal_mul,ofReal_pow,ofReal_natCast,
     Complex.ofReal_ofNat] at k0
    rw [k0];push_cast;ring
   · simp
  have ut:Polynomial.aeval      ζ polyR =
    ((48*(q:ℤ)^2:ℤ):ℂ)*((q:ℂ)*((q*(8*n):ℕ):ℂ)) *
     (χC 2*(∑ k:Fin (2*t),∑ a∈Finset.range q,∑ b∈Finset.range q,
      χC ((coneNormZ t a b k.val:ℤ):ZMod q) *
       (let x₁:ℝ:=((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)
       let x₂:ℝ:=((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)
       (((x₁-1/2)*(x₂-1/2) +
        ((2*(t:ℝ)^2+1)/2)*((x₁^2-x₁+1/6)+(x₂^2-x₂+1/6)):ℝ):ℂ))) +
     (∑ k:Fin (2*t),∑ a∈Finset.range (2*q),∑ b∈Finset.range (2*q),
      if (a+b+1+k.val)%2=0 then
       χC ((coneNormZ t a b k.val:ℤ):ZMod q) *
        (let x₁:ℝ:=((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)
        let x₂:ℝ:=((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)
        (((x₁-1/2)*(x₂-1/2) +
         ((2*(t:ℝ)^2+1)/2)*((x₁^2-x₁+1/6)+(x₂^2-x₂+1/6)):ℝ):ℂ))
      else 0)):=by
   simp only [polyR,map_mul,map_add,Polynomial.aeval_C,map_intCast,map_natCast,map_ofNat,
    qq,qn,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,eq_intCast]
   rw [show Polynomial.aeval ζ (d114 q expTable 2)=χC 2 from d14 hd expTable h1 b3 2]
   push_cast;ring
  rw [uz,ut]
  exact ju
 have jw:=d1 hd z kj (polyL-polyR) uj
 rw [map_sub,Zx] at jw
 have uy:Polynomial.aeval z polyL=0:=by
  simp only [polyL,map_mul,map_sum,Polynomial.aeval_C,map_intCast,map_natCast,map_pow,map_ofNat,
   d21 expTable z,Int.cast_natCast,eq_intCast]
  have ti:(∑ a∈Finset.range q,(a:ZMod P)*(if (a:ZMod q)=0 then 0 else z^expTable (a:ZMod q).val)) =
    ∑ a∈Finset.range q,(a:ZMod P)*χ.toFun (a:ZMod q) :=
   Qb rfl λ a _↦ by rw [de]
  rw [ti,ee,mul_zero,zero_mul]
 have qo:Polynomial.aeval z polyR1=d74 χ false t:=by
  simp only [polyR1,d74,false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,
   map_sum,map_mul,Polynomial.aeval_C,map_intCast,d21 expTable z,eq_intCast]
  refine Qb rfl λ k _↦ Qb rfl λ a _↦ Qb rfl λ b _↦ ?_
  rw [de]
 have qm:Polynomial.aeval z polyR2=d74 χ true t:=by
  simp only [polyR2,d74,↓reduceIte,Bool.not_true,Bool.false_or,map_sum]
  refine Qb rfl λ k _↦ Qb rfl λ a _↦ Qb rfl λ b _↦ ?_
  by_cases a7:(a+b+1+k)%2=0
  ·
   simp only [a7,↓reduceIte,beq_self_eq_true,map_mul,Polynomial.aeval_C,map_intCast,
    d21 expTable z,eq_intCast]
   rw [de]
  ·
   have o3:((a+b+1+k)%2==0)=false:=QR a7
   simp [a7,o3]
 have us:Polynomial.aeval z polyR =
   ((q:ZMod P)*((q*(8*n):ℕ):ZMod P)) *
    (4*χ.toFun 2*d74 χ false t+d74 χ true t):=by
  simp only [polyR,map_mul,map_add,map_intCast,map_natCast,map_ofNat,
   d21 expTable z,qo,qm]
  rw [← de 2]
 rw [uy,us] at jw
 have uf:(q:ZMod P)*((q*(8*n):ℕ):ZMod P)≠0:=by
  push_cast;exact mul_ne_zero i2 (mul_ne_zero i2 (mul_ne_zero h8P rq))
 exact (mul_eq_zero.mp jw.symm).resolve_left uf
lemma d51 {q P:ℕ} [Fact q.Prime] (a5:Odd q) (χ:d115 q P) (isTwo:Bool) (r:ℕ) :
  sumDf χ isTwo r =
   let M:=if isTwo then 2*q else q
   ∑ a∈Finset.range M,∑ b∈Finset.range M,
    (-quadF χ (r:ZMod q) ((a+b+1:ℕ):ZMod q)) *
     ((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P))):=by
 dsimp only [sumDf]
 set M:=if isTwo then 2*q else q
 refine Qb rfl λ a _↦ Qb rfl λ b _↦ ?_
 have a26:(∑ c∈Finset.range M,
   if (!isTwo||(a+b+1+c)%2==0) then
    χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
     ((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)))
   else 0) =
   (∑ c∈Finset.range M,
    if (!isTwo||(a+b+1+c)%2==0) then χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) else 0) *
    ((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P))):=by
  rw [sum_mul];refine Qb rfl λ c _↦ by split_ifs <;> ring
 rw [a26,d23 a5 χ isTwo r a b]
lemma d10 {q P:ℕ} [Fact q.Prime] (a5:Odd q) (χ:d115 q P) (r:ℕ) :
  sumDf χ true r=4*sumDf χ false r:=by
 rw [d51 a5 χ true r,d51 a5 χ false r]
 simp only [↓reduceIte,false_eq_true,cast_mul,cast_ofNat]
 have h2q:2*q=q+q:=by ring
 rw [h2q,sum_range_add]
 have m8:∀ a:ℕ,
   (∑ b∈Finset.range (q+q),
    (-quadF χ (r:ZMod q) ((a+b+1:ℕ):ZMod q)) *
     ((2*((a:ZMod P)+1)-2*(q:ZMod P))*(2*(b:ZMod P)-2*(q:ZMod P)))) =
   2*∑ b∈Finset.range q,
    (-quadF χ (r:ZMod q) ((a+b+1:ℕ):ZMod q)) *
     ((2*((a:ZMod P)+1)-2*(q:ZMod P))*(2*(b:ZMod P)-(q:ZMod P))):=fun a=>by
  rw [sum_range_add,mul_sum,← sum_add_distrib]
  refine Qb rfl λ b _↦ ?_
  have bc:((a+(q+b)+1:ℕ):ZMod q)=((a+b+1:ℕ):ZMod q):=by
   push_cast;simp
  rw [bc];push_cast;ring
 simp_rw [m8]
 rw [← sum_add_distrib,mul_sum]
 refine Qb rfl λ a _↦ ?_
 rw [← mul_add,mul_sum,← sum_add_distrib,mul_sum]
 refine Qb rfl λ b _↦ ?_
 have bc:(((q+a)+b+1:ℕ):ZMod q)=((a+b+1:ℕ):ZMod q):=by
  push_cast;simp
 rw [bc];push_cast;ring
lemma d11 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (a5:Odd q) (c7:2 < P) (χ:d115 q P) (r:ℕ) :
  d121 χ true r=2*d121 χ false r:=by
 have b5:=d42 c7
 unfold d121 d120
 simp only [↓reduceIte,false_eq_true,one_mul,cast_mul,cast_ofNat]
 rw [d10 a5 χ r]
 field_simp [b5]
 ring
lemma d7 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (a5:Odd q) (j9:3 < P) (χ:d115 q P) (r:ℕ) :
  sumDf χ false r =
   ∑ u0∈Finset.range q,
    (-quadF χ (r:ZMod q) (u0:ZMod q)) *
     ((q:ZMod P)*(2*(u0:ZMod P)-(q:ZMod P)) +
     ((q:ZMod P)^2*((q:ZMod P)+1) -
      4*((q:ZMod P)*((q:ZMod P)+1)*(2*(q:ZMod P)+1)*(6:ZMod P)⁻¹)) +
     2*(q:ZMod P)*((q-u0:ℕ):ZMod P)*((u0:ZMod P)+1)):=by
 have hq:q.Prime:=Fact.out
 have c7:2 < P:=by omega
 have b5:=d42 c7
 have m0:=d43 j9
 rw [d51 a5 χ false r]
 simp only [false_eq_true,↓reduceIte]
 have i7:∀ a∈Finset.range q,
   (∑ b∈Finset.range q,
    (-quadF χ (r:ZMod q) ((a+b+1:ℕ):ZMod q)) *
     ((2*((a:ZMod P)+1)-(q:ZMod P))*(2*(b:ZMod P)-(q:ZMod P)))) =
   ∑ u0∈Finset.range q,
    (-quadF χ (r:ZMod q) (u0:ZMod q)) *
     ((2*((a:ZMod P)+1)-(q:ZMod P)) *
      (2*(((u0+q-(a+1)%q)%q:ℕ):ZMod P)-(q:ZMod P))):=fun a _=>by
  refine QT (λ b _↦ (a+b+1)%q)
   (λ b _↦ Qa.mpr (Ql _ hq.pos))
   (λ   b₁ ft b₂ fs a9↦ by
    have h1:b₁ < q:=Qa.mp ft
    have h2:b₂ < q:=Qa.mp fs
    have ek:((a+b₁+1:ℕ):ZMod q)=((a+b₂+1:ℕ):ZMod q):=by rw [← natCast_mod,← natCast_mod (a+b₂+1),a9]
    have hb:(b₁:ZMod q)=(b₂:ZMod q):=by
     push_cast at ek;linear_combination ek
    have:=congrArg ZMod.val hb
    rwa [val_natCast_of_lt h1,val_natCast_of_lt h2] at this)
   (λ u0 a0↦ by
    have ar:=Qa.mp a0
    refine ⟨(u0+q-(a+1)%q)%q,Qa.mpr (Ql _ hq.pos),?_⟩
    rw [show a+(u0+q-(a+1)%q)%q+1=(a+1)+(u0+q-(a+1)%q)%q by ring]
    exact d45 hq.pos (a+1) u0 ar)
   (λ   b hb↦ by
    have j0:=Qa.mp hb
    have ek:((a+b+1:ℕ):ZMod q)=(((a+b+1)%q:ℕ):ZMod q):=by rw [natCast_mod]
    have bo:((a+b+1)%q+q-(a+1)%q)%q=b:=by
     have h1:=d45 hq.pos (a+1) ((a+b+1)%q) (Ql _ hq.pos)
     have h2:((a+1+((a+b+1)%q+q-(a+1)%q)%q:ℕ):ZMod q)=((a+b+1:ℕ):ZMod q):=by rw [← natCast_mod,h1,natCast_mod]
     have h3:((((a+b+1)%q+q-(a+1)%q)%q:ℕ):ZMod q)=(b:ZMod q):=by
      push_cast at h2;linear_combination h2
     have:=congrArg ZMod.val h3
     rwa [val_natCast_of_lt (Ql _ hq.pos),val_natCast_of_lt j0] at this
    rw [ek,bo])
 rw [Qb rfl i7,Q6]
 refine Qb rfl λ u0 a0↦ ?_
 have ar:=Qa.mp a0
 rw [← mul_sum]
 congr 1
 have a66:∀ a∈Finset.range q,
   (((u0+q-(a+1)%q)%q:ℕ):ZMod P) =
   (u0:ZMod P)-((a:ZMod P)+1)+(if a < u0 then 0 else (q:ZMod P)):=fun a ha=>by
  have n3:=Qa.mp ha
  by_cases h8:a < u0
  ·
   rw [QZ h8,add_zero]
   have n4:a+1 < q:=by omega
   have p4:(u0+q-(a+1)%q)%q=u0-(a+1):=by
    rw [Qd n4,show u0+q-(a+1)=(u0-(a+1))+q by omega,
     add_mod_right,Qd (by omega)]
   rw [p4,d50 (by omega:a+1 ≤ u0)];push_cast;ring
  ·
   rw [Q3 h8]
   by_cases n4:a+1=q
   ·
    have p4:(u0+q-(a+1)%q)%q=u0:=by rw [n4,Nat.mod_self,Nat.sub_zero,add_mod_right,Qd ar]
    rw [p4]
    have oy:((a:ZMod P)+1)=(q:ZMod P):=by
     have:=congrArg (Nat.cast:ℕ→ ZMod P) n4;push_cast at this;exact this
    rw [oy];ring
   ·
    have a76:a+1 < q:=by omega
    have p4:(u0+q-(a+1)%q)%q=u0+q-(a+1):=by rw [Qd a76,Qd (by omega)]
    rw [p4,d50 (by omega:a+1 ≤ u0+q)];push_cast;ring
 have c6:(∑ a∈Finset.range q,
   (2*((a:ZMod P)+1)-(q:ZMod P)) *
    (2*(((u0+q-(a+1)%q)%q:ℕ):ZMod P)-(q:ZMod P))) =
   (∑ a∈Finset.range q,
    ((2*(u0:ZMod P)-(q:ZMod P))*(2*((a:ZMod P)+1)-(q:ZMod P)) +
    2*(q:ZMod P)*((a:ZMod P)+1)-4*((a:ZMod P)+1)^2)) +
   (∑ a∈Finset.range q,
    if a < u0 then 0 else 2*(q:ZMod P)*(2*((a:ZMod P)+1)-(q:ZMod P))):=by
  rw [← sum_add_distrib]
  refine Qb rfl λ a ha↦ ?_
  rw [a66 a ha];split_ifs <;> ring
 rw [c6]
 have dh:(∑ a∈Finset.range q,((a:ZMod P)+1))=(q:ZMod P)*((q:ZMod P)+1)*(2:ZMod P)⁻¹:=by
  rw [sum_add_distrib,d27 c7,sum_const,card_range,nsmul_eq_mul,mul_one]
  field_simp [b5];ring
 have ji:(∑ a∈Finset.range q,((a:ZMod P)+1)^2) =
   (q:ZMod P)*((q:ZMod P)+1)*(2*(q:ZMod P)+1)*(6:ZMod P)⁻¹:=by
  have c5:∀ a:ℕ,((a:ZMod P)+1)^2=(a:ZMod P)^2+2*(a:ZMod P)+1:=fun a=>by ring
  simp_rw [c5,sum_add_distrib,← mul_sum,d28 j9,d27 c7,
   sum_const,card_range,nsmul_eq_mul,mul_one]
  field_simp [b5,m0];ring
 have er:(∑ a∈Finset.range q,
   ((2*(u0:ZMod P)-(q:ZMod P))*(2*((a:ZMod P)+1)-(q:ZMod P)) +
   2*(q:ZMod P)*((a:ZMod P)+1)-4*((a:ZMod P)+1)^2)) =
   (q:ZMod P)*(2*(u0:ZMod P)-(q:ZMod P)) +
   ((q:ZMod P)^2*((q:ZMod P)+1) -
   4*((q:ZMod P)*((q:ZMod P)+1)*(2*(q:ZMod P)+1)*(6:ZMod P)⁻¹)):=by
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  rw [sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,dh,ji]
  field_simp [b5,m0];ring
 have ep:(∑ a∈Finset.range q,
   if a < u0 then 0 else 2*(q:ZMod P)*(2*((a:ZMod P)+1)-(q:ZMod P))) =
   2*(q:ZMod P)*((q-u0:ℕ):ZMod P)*((u0:ZMod P)+1):=by
  have g5:(∑ a∈Finset.range q,
    if a < u0 then 0 else 2*(q:ZMod P)*(2*((a:ZMod P)+1)-(q:ZMod P))) =
    (∑ a∈Finset.range q,2*(q:ZMod P)*(2*((a:ZMod P)+1)-(q:ZMod P))) -
    (∑ a∈Finset.range u0,2*(q:ZMod P)*(2*((a:ZMod P)+1)-(q:ZMod P))):=by
   have gs:q=u0+(q-u0):=by omega
   have hL:(∑ a∈Finset.range q,
     if a < u0 then (0:ZMod P) else 2*(q:ZMod P)*(2*((a:ZMod P)+1)-(q:ZMod P))) =
     ∑ a∈Finset.range (q-u0),2*(q:ZMod P)*(2*(((u0+a:ℕ):ZMod P)+1)-(q:ZMod P)):=by
    conv_lhs=>arg 1;rw [gs]
    rw [sum_range_add]
    rw [Xg (λ a ha↦ QZ (Qa.mp ha)),zero_add]
    exact Qb rfl λ a _↦ Q3 (by omega)
   have hR:(∑ a∈Finset.range q,2*(q:ZMod P)*(2*((a:ZMod P)+1)-(q:ZMod P))) =
     (∑ a∈Finset.range u0,2*(q:ZMod P)*(2*((a:ZMod P)+1)-(q:ZMod P))) +
     (∑ a∈Finset.range (q-u0),2*(q:ZMod P)*(2*(((u0+a:ℕ):ZMod P)+1)-(q:ZMod P))):=by
    conv_lhs=>arg 1;rw [gs]
    rw [sum_range_add]
   rw [hL,hR];ring
  rw [g5]
  have ou:(∑ a∈Finset.range u0,((a:ZMod P)+1))=(u0:ZMod P)*((u0:ZMod P)+1)*(2:ZMod P)⁻¹:=by
   rw [sum_add_distrib,d27 c7,sum_const,card_range,nsmul_eq_mul,mul_one]
   field_simp [b5];ring
  simp_rw [← mul_sum,sum_sub_distrib,← mul_sum,
   sum_const,card_range,nsmul_eq_mul,dh,ou]
  rw [d50 ar.le];field_simp [b5];ring
 rw [er,ep]
lemma d80 {q P:ℕ} [Fact q.Prime] (χ:d115 q P) (r u:ZMod q) :
  quadF χ (-r) u=quadF χ r u:=by
 unfold quadF
 refine (QP (Equiv.neg (ZMod q)) (λ v↦ χ.toFun (v^2+2*(-r)*u*v-u^2))).symm.trans ?_
 refine Qb rfl λ v _↦ ?_
 congr 1;simp only [Equiv.neg_apply];ring
lemma d46 {q P:ℕ} [Fact q.Prime] [Fact P.Prime] (a5:Odd q) (χ:d115 q P) (isTwo:Bool)
  (r:ℕ) (i1:r < q) :
  d121 χ isTwo (q-r)=d121 χ isTwo r:=by
 have f7:((q-r:ℕ):ZMod q)=-(r:ZMod q):=by rw [d50 i1.le,natCast_self,zero_sub]
 have hDf:sumDf χ isTwo (q-r)=sumDf χ isTwo r:=by
  rw [d51 a5 χ isTwo (q-r),d51 a5 χ isTwo r]
  simp_rw [f7,d80]
 have b81:d120 χ isTwo (q-r)=d120 χ isTwo r:=by
  unfold d120;simp_rw [f7,d80]
 unfold d121;rw [hDf,b81]
private lemma d3 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (c7:2 < P) (χ:d115 q P) (isTwo:Bool) :
  let M:=if isTwo then 2*q else q
  (∑ y∈Finset.Ico 1 M,
   if (!isTwo||y%2==0) then χ.toFun ((y:ZMod q)^2)*(2*(y:ZMod P)-(M:ZMod P)) else 0)=0:=by
 intro M
 have b5:=d42 c7
 have f7:(∑ y∈Finset.Ico 1 M,
   if (!isTwo||y%2==0) then χ.toFun ((y:ZMod q)^2)*(2*(y:ZMod P)-(M:ZMod P)) else 0) =
   -(∑ y∈Finset.Ico 1 M,
    if (!isTwo||y%2==0) then χ.toFun ((y:ZMod q)^2)*(2*(y:ZMod P)-(M:ZMod P)) else 0):=by
  rw [← sum_neg_distrib]
  refine QT (λ y _↦ M-y)
   (λ y hy↦ Finset.mem_Ico.mpr (by have:=Finset.mem_Ico.mp hy;omega))
   (λ y₁ vp y₂ rd h↦ by have:=Finset.mem_Ico.mp vp;have:=Finset.mem_Ico.mp rd;omega)
   (λ y hy↦ ⟨M-y,Finset.mem_Ico.mpr (by have:=Finset.mem_Ico.mp hy;omega),
    by have:=Finset.mem_Ico.mp hy;omega⟩)
   (λ   y hy↦ by
    have oj:y ≤ M:=(Finset.mem_Ico.mp hy).2.le
    have a7:(!isTwo||y%2==0)=(!isTwo||(M-y)%2==0):=by
     cases isTwo
     · simp
     ·
      simp only [M,↓reduceIte,Bool.not_true,Bool.false_or] at oj ⊢
      by_cases h:y%2=0 <;> simp [h] <;> omega
    have c5:((M-y:ℕ):ZMod q)^2=(y:ZMod q)^2:=by
     have o0:(M:ZMod q)=0:=by dsimp only [M];cases isTwo <;> simp
     rw [d50 oj,o0];ring
    have ch:2*((M-y:ℕ):ZMod P)-(M:ZMod P)=-(2*(y:ZMod P)-(M:ZMod P)):=by rw [d50 oj];ring
    rw [a7];split_ifs
    · rw [c5,ch];ring
    · simp)
 apply mul_left_cancel₀ b5
 linear_combination f7
set_option maxHeartbeats 600000 in
theorem d47 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (a5:Odd q) (c7:2 < P) (b7:q≠P) (χ:d115 q P) (isTwo:Bool)
  (r:ℕ) (n8:0 < r) (i1:r < q) :
  d122 χ isTwo (q-r)=-d122 χ isTwo r:=by
 have hq:q.Prime:=Fact.out
 have hP:P.Prime:=Fact.out
 have b5:=d42 c7
 have i2:(q:ZMod P)≠0:=by
  intro h
  have hd:P ∣ q:=(natCast_eq_zero_iff q P).mp h
  rcases hq.eq_one_or_self_of_dvd P hd with h1 | a9
  · have:=hP.two_le;omega
  · exact b7 a9.symm
 set M:=if isTwo then 2*q else q
 set R:=if isTwo then 2*r else (2*r)%q
 set R':=if isTwo then 2*(q-r) else (2*(q-r))%q
 have a8:0 < M:=by cases isTwo <;> [exact hq.pos;exact mul_pos two_pos hq.pos]
 have gd:(M:ZMod P)≠0:=by
  cases isTwo
  · exact i2
  · simp only [M,↓reduceIte,cast_mul,cast_ofNat];exact mul_ne_zero b5 i2
 have zk:0 < R:=by
  cases isTwo with
  | true=>simp only [R,↓reduceIte];omega
  | false =>
   simp only [R,false_eq_true,↓reduceIte]
   by_contra h0
   have j5:q ∣ 2*r:=Zb (by omega)
   rcases hq.dvd_mul.mp j5 with h2 | hr
   · rcases a5 with ⟨m,hm⟩;have:=Q4 (by decide) h2;omega
   · have:=Q4 n8 hr;omega
 have ku:R < M:=by
  cases isTwo with
  | true=>simp only [M,R,↓reduceIte];omega
  | false=>simp only [M,R,false_eq_true,↓reduceIte];exact Ql _ hq.pos
 have zn:R'=M-R:=by
  cases isTwo with
  | true=>simp only [M,R,R',↓reduceIte];omega
  | false =>
   simp only [M,R,R',false_eq_true,↓reduceIte]
   have h1:2*(q-r)+2*r=2*q:=by omega
   have h2:(2*(q-r)+2*r)%q=0:=by rw [h1,mul_mod_left]
   rw [add_mod] at h2
   have cf:2*(q-r)%q < q:=Ql _ hq.pos
   have xm:2*r%q < q:=Ql _ hq.pos
   have d04:0 < 2*r%q:=by simpa [R] using zk
   have z4:2*(q-r)%q+2*r%q=q:=by
    rcases Zb h2 with ⟨k,hk⟩
    have ru:k≠0:=by intro ru;subst ru;omega
    have aa:k < 2:=by nlinarith
    have nd:k=1:=by omega
    subst nd;omega
   omega
 have iq:(R:ZMod q)=2*(r:ZMod q):=by
  cases isTwo with
  | true=>simp only [R,↓reduceIte];push_cast;ring
  | false=>simp only [R,false_eq_true,↓reduceIte];rw [natCast_mod];push_cast;ring
 have o0:(M:ZMod q)=0:=by dsimp only [M];cases isTwo <;> simp
 have my:((q-r:ℕ):ZMod q)=-(r:ZMod q):=by rw [d50 i1.le,natCast_self,zero_sub]
 let D (c:ℕ):ZMod P :=
  ∑ a∈Finset.range M,∑ b∈Finset.range M,
   if (!isTwo||(a+b+1+c)%2==0) then
    χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
     ((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)))
   else 0
 let U0 (c:ℕ):ZMod P :=
  ∑ a∈Finset.range M,∑ b∈Finset.range M,
   if (!isTwo||(a+b+1+c)%2==0) then
    χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P))
   else 0
 have gz:∀ a b c':ℕ,a < M→ b < M→ c' < M →
   ((coneNormZ ((q-r:ℕ):ℤ) a b c':ℤ):ZMod q) =
   ((coneNormZ r ((M-1-b:ℕ):ℤ) ((M-1-a:ℕ):ℤ) (((M-c')%M:ℕ):ℤ):ℤ):ZMod q):=fun a b c' n3 j0 n1=>by
  set c:=(M-c')%M
  have fq:(c:ZMod q)=-(c':ZMod q):=by
   by_cases nr:c'=0
   · subst nr;simp [c]
   · rw [show c=M-c' from Qd (by omega),d50 n1.le,o0,zero_sub]
  have kr:((M-1-b:ℕ):ZMod q)=-1-(b:ZMod q):=by rw [d50 (by omega:b ≤ M-1),d50 a8,o0];ring
  have kp:((M-1-a:ℕ):ZMod q)=-1-(a:ZMod q):=by rw [d50 (by omega:a ≤ M-1),d50 a8,o0];ring
  simp only [coneNormZ];push_cast;rw [my,kr,kp,fq];ring
 have ez:∀ a b c':ℕ,a < M→ b < M→ c' < M →
   (!isTwo||(a+b+1+c')%2==0) =
   (!isTwo||(M-1-b+(M-1-a)+1+(M-c')%M)%2==0):=fun a b c' n3 j0 n1=>by
  cases isTwo
  · simp
  ·
   simp only [M,↓reduceIte,Bool.not_true,Bool.false_or] at n3 j0 n1 ⊢
   have kk:(2*q-c')%(2*q)%2=c'%2:=by
    by_cases nr:c'=0
    · subst nr;simp
    · rw [Qd (by omega:2*q-c' < 2*q)];omega
   have jx:(2*q-1-b+(2*q-1-a)+1+(2*q-c')%(2*q))%2=(a+b+1+c')%2:=by rw [add_mod,kk];omega
   rw [jx]
 have xv:∀     c'∈Finset.range M,
   (∑ a∈Finset.range M,∑ b∈Finset.range M,
    if (!isTwo||(a+b+1+c')%2==0) then
     χ.toFun ((coneNormZ ((q-r:ℕ):ℤ) a b c':ℤ):ZMod q) *
      ((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)))
    else 0)=D ((M-c')%M):=fun c' n9=>by
  have n1:=Qa.mp n9
  rw [Q6]
  refine QT (λ b _↦ M-1-b)
   (λ b hb↦ Qa.mpr (by have:=Qa.mp hb;omega))
   (λ b₁ ft b₂ fs h↦ by have:=Qa.mp ft;have:=Qa.mp fs;omega)
   (λ a ha↦ ⟨M-1-a,Qa.mpr (by have:=Qa.mp ha;omega),
    by have:=Qa.mp ha;omega⟩)
   (λ   b hb↦ by
    have j0:=Qa.mp hb
    refine QT (λ a _↦ M-1-a)
     (λ a ha↦ Qa.mpr (by have:=Qa.mp ha;omega))
     (λ a₁ fx a₂ fv h↦ by have:=Qa.mp fx;have:=Qa.mp fv;omega)
     (λ b' z0↦ ⟨M-1-b',Qa.mpr (by have:=Qa.mp z0;omega),
      by have:=Qa.mp z0;omega⟩)
     (λ   a ha↦ by
      have n3:=Qa.mp ha
      rw [ez a b c' n3 j0 n1];split_ifs
      ·
       rw [gz a b c' n3 j0 n1]
       rw [d50 (R:=ZMod P) (by omega:b ≤ M-1),
        d50 (R:=ZMod P) (by omega:a ≤ M-1),d50 (R:=ZMod P) a8]
       push_cast;ring
      · rfl))
 have ho:∀      c'∈Finset.range M,
   (∑ a∈Finset.range M,∑ b∈Finset.range M,
    if (!isTwo||(a+b+1+c')%2==0) then
     χ.toFun ((coneNormZ ((q-r:ℕ):ℤ) a b c':ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P))
    else 0)=U0 ((M-c')%M):=fun c' n9=>by
  have n1:=Qa.mp n9
  rw [Q6]
  refine QT (λ b _↦ M-1-b)
   (λ b hb↦ Qa.mpr (by have:=Qa.mp hb;omega))
   (λ b₁ ft b₂ fs h↦ by have:=Qa.mp ft;have:=Qa.mp fs;omega)
   (λ a ha↦ ⟨M-1-a,Qa.mpr (by have:=Qa.mp ha;omega),
    by have:=Qa.mp ha;omega⟩)
   (λ   b hb↦ by
    have j0:=Qa.mp hb
    refine QT (λ a _↦ M-1-a)
     (λ a ha↦ Qa.mpr (by have:=Qa.mp ha;omega))
     (λ a₁ fx a₂ fv h↦ by have:=Qa.mp fx;have:=Qa.mp fv;omega)
     (λ b' z0↦ ⟨M-1-b',Qa.mpr (by have:=Qa.mp z0;omega),
      by have:=Qa.mp z0;omega⟩)
     (λ   a ha↦ by
      have n3:=Qa.mp ha
      rw [ez a b c' n3 j0 n1];split_ifs
      ·
       rw [gz a b c' n3 j0 n1]
       rw [d50 (R:=ZMod P) (by omega:b ≤ M-1),
        d50 (R:=ZMod P) (by omega:a ≤ M-1),d50 (R:=ZMod P) a8]
       push_cast;ring
      · rfl))
 have c3:∀ (K:ℕ) (f:ℕ→ ℕ→ ℕ→ ZMod P),
   (∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range K,f a b c) =
   ∑ c∈Finset.range K,∑ a∈Finset.range M,∑ b∈Finset.range M,f a b c:=fun K f=>by
  calc
   (∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range K,f a b c)
    = ∑ a∈Finset.range M,∑ c∈Finset.range K,∑ b∈Finset.range M,f a b c :=
      Qb rfl λ a _↦ Q6
   _=∑ c∈Finset.range K,∑ a∈Finset.range M,∑ b∈Finset.range M,f a b c:=Q6
 have cs:∀ g:ℕ→ ZMod P,
   (∑ c∈Finset.range R,g c)+(∑ c'∈Finset.range R',g ((M-c')%M)) =
   (∑ c∈Finset.range M,g c)+g 0-g R:=fun g=>by
  have zl:0 < R':=by omega
  conv_lhs=>arg 2;rw [Finset.range_eq_Ico,sum_eq_sum_Ico_succ_bot zl]
  simp only [Nat.sub_zero,Nat.mod_self]
  have b76:(∑ c'∈Finset.Ico 1 R',g ((M-c')%M))=∑ c∈Finset.Ico (R+1) M,g c:=by
   refine QT (λ c' _↦ M-c')
    (λ c' n9↦ Finset.mem_Ico.mpr (by have:=Finset.mem_Ico.mp n9;omega))
    (λ c₁ ii c₂ ig h↦ by have:=Finset.mem_Ico.mp ii;have:=Finset.mem_Ico.mp ig;omega)
    (λ c hc↦ ⟨M-c,Finset.mem_Ico.mpr (by have:=Finset.mem_Ico.mp hc;omega),
     by have:=Finset.mem_Ico.mp hc;omega⟩)
    (λ c' n9↦ by have:=Finset.mem_Ico.mp n9;rw [Qd (by omega)])
  rw [b76]
  have uw:(∑ c∈Finset.range M,g c)=(∑ c∈Finset.range R,g c)+g R+∑ c∈Finset.Ico (R+1) M,g c:=by
   rw [Finset.range_eq_Ico,← sum_Ico_consecutive g (Nat.zero_le R) ku.le,
    sum_eq_sum_Ico_succ_bot ku,← Finset.range_eq_Ico];ring
  rw [uw];ring
 have qx:sumDf χ isTwo (q-r)=sumDf χ isTwo r:=by
  rw [d51 a5 χ isTwo (q-r),d51 a5 χ isTwo r]
  simp_rw [my,d80]
 have gk:sumDf χ isTwo r=∑ c∈Finset.range M,D c:=c3 M _
 have dc:(∑ c∈Finset.range M,U0 c)=0:=by rw [← c3 M _];exact d19 a5 c7 χ isTwo r
 have vg:sumDt χ isTwo r+sumDt χ isTwo (q-r)=sumDf χ isTwo r+D 0-D R:=by
  have h1:sumDt χ isTwo r=∑ c∈Finset.range R,D c:=c3 R _
  have h2:sumDt χ isTwo (q-r)=∑ c'∈Finset.range R',D ((M-c')%M):=by
   rw [show sumDt χ isTwo (q-r)=∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range R',_ from rfl,
    c3 R' _]
   exact Qb rfl λ c' n9↦ xv c' (Qa.mpr (by have:=Qa.mp n9;omega))
  rw [h1,h2,cs D,← gk]
 have ql:d119 χ isTwo r+d119 χ isTwo (q-r)=U0 0-U0 R:=by
  have h1:d119 χ isTwo r=∑ c∈Finset.range R,U0 c:=c3 R _
  have h2:d119 χ isTwo (q-r)=∑ c'∈Finset.range R',U0 ((M-c')%M):=by
   rw [show d119 χ isTwo (q-r)=∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range R',_ from rfl,
    c3 R' _]
   exact Qb rfl λ c' n9↦ ho c' (Qa.mpr (by have:=Qa.mp n9;omega))
  rw [h1,h2,cs U0,dc,zero_add]
 have qk:d118 χ isTwo r+d118 χ isTwo (q-r)=-(M:ZMod P)*U0 0:=by
  have gu:∀ r0:ℕ,d118 χ isTwo r0 =
    ∑ c∈Finset.range M,(c:ZMod P)*∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+c)%2==0) then
      χ.toFun ((coneNormZ ((r0:ℕ):ℤ) a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0:=fun r0=>by
   rw [show d118 χ isTwo r0=∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range M,_ from rfl,c3 M _]
   refine Qb rfl λ c _↦ ?_
   simp_rw [mul_sum];refine Qb rfl λ a _↦ Qb rfl λ b _↦ by split_ifs <;> ring
  have h1:d118 χ isTwo r=∑ c∈Finset.range M,(c:ZMod P)*U0 c:=gu r
  have h2:d118 χ isTwo (q-r)=∑ c'∈Finset.range M,(c':ZMod P)*U0 ((M-c')%M):=by
   rw [gu (q-r)]
   exact Qb rfl λ c' n9↦ by rw [ho c' n9]
  rw [h1,h2,Finset.range_eq_Ico,sum_eq_sum_Ico_succ_bot a8,sum_eq_sum_Ico_succ_bot a8]
  simp only [cast_zero,zero_mul,zero_add]
  have b29:(∑ c'∈Finset.Ico 1 M,(c':ZMod P)*U0 ((M-c')%M)) =
    ∑ c∈Finset.Ico 1 M,((M:ZMod P)-(c:ZMod P))*U0 c:=by
   refine QT (λ c' _↦ M-c')
    (λ c' n9↦ Finset.mem_Ico.mpr (by have:=Finset.mem_Ico.mp n9;omega))
    (λ c₁ ii c₂ ig h↦ by have:=Finset.mem_Ico.mp ii;have:=Finset.mem_Ico.mp ig;omega)
    (λ c hc↦ ⟨M-c,Finset.mem_Ico.mpr (by have:=Finset.mem_Ico.mp hc;omega),
     by have:=Finset.mem_Ico.mp hc;omega⟩)
    (λ c' n9↦ by
     have n1:=(Finset.mem_Ico.mp n9).2
     have c56:=(Finset.mem_Ico.mp n9).1
     rw [Qd (by omega),d50 n1.le];ring)
  rw [b29,← sum_add_distrib]
  have kl:(∑ c∈Finset.Ico 1 M,((c:ZMod P)*U0 c+((M:ZMod P)-(c:ZMod P))*U0 c)) =
    (M:ZMod P)*∑ c∈Finset.Ico 1 M,U0 c:=by
   rw [mul_sum];refine Qb rfl λ c _↦ by ring
  rw [kl]
  have vb:(∑ c∈Finset.Ico 1 M,U0 c)=-U0 0:=by
   have h:=dc
   rw [Finset.range_eq_Ico,sum_eq_sum_Ico_succ_bot a8] at h
   linear_combination h
  rw [vb];ring
 have gj:3*D          0-3*D R-12*U0 R=0:=by
  have a00:D    0 =
    ∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+R)%2==0) then
      χ.toFun ((coneNormZ r a b R:ℤ):ZMod q) *
       ((2*(((a+M-1)%M:ℕ):ZMod P)+2-(M:ZMod P)) *
       (2*(((b+1)%M:ℕ):ZMod P)-(M:ZMod P)))
     else 0:=by
   dsimp only [D]
   refine (QT      (λ   a _↦ (a+M-1)%M)
    (λ a _↦ Qa.mpr (Ql _ a8))
    (λ   a₁ fx a₂ fv h↦ by
     have h1:=Qa.mp fx;have h2:=Qa.mp fv
     by_cases dq:a₁=0 <;> by_cases dp:a₂=0
     · omega
     ·
      conv_lhs at h=>rw [dq,zero_add,Qd (by omega:M-1 < M)]
      conv_rhs at h=>rw [show a₂+M-1=(a₂-1)+M by omega,add_mod_right,Qd (by omega:a₂-1 < M)]
      omega
     ·
      conv_rhs at h=>rw [dp,zero_add,Qd (by omega:M-1 < M)]
      conv_lhs at h=>rw [show a₁+M-1=(a₁-1)+M by omega,add_mod_right,Qd (by omega:a₁-1 < M)]
      omega
     ·
      rw [show a₁+M-1=(a₁-1)+M by omega,show a₂+M-1=(a₂-1)+M by omega,
       add_mod_right,add_mod_right,Qd (by omega:a₁-1 < M),Qd (by omega:a₂-1 < M)] at h;omega)
    (λ   a' ga↦ by
     have a77:=Qa.mp ga
     refine ⟨(a'+1)%M,Qa.mpr (Ql _ a8),?_⟩
     by_cases bg:a'+1=M
     · rw [bg,Nat.mod_self,zero_add,Qd (by omega)];omega
     ·
      have h8:a'+1 < M:=by omega
      rw [Qd h8,show a'+1+M-1=a'+M by omega,
       add_mod_right,Qd a77])
    (λ   a ha↦ by
     have n3:=Qa.mp ha
     refine QT (λ b _↦ (b+1)%M)
      (λ b _↦ Qa.mpr (Ql _ a8))
      (λ   b₁ ft b₂ fs h↦ by
       have h1:=Qa.mp ft;have h2:=Qa.mp fs
       by_cases nc:b₁+1=M <;> by_cases nb:b₂+1=M
       · omega
       ·
        conv_lhs at h=>rw [nc,Nat.mod_self]
        conv_rhs at h=>rw [Qd (by omega:b₂+1 < M)]
        omega
       ·
        conv_rhs at h=>rw [nb,Nat.mod_self]
        conv_lhs at h=>rw [Qd (by omega:b₁+1 < M)]
        omega
       · rw [Qd (by omega:b₁+1 < M),Qd (by omega:b₂+1 < M)] at h;omega)
      (λ   b' z0↦ by
       have a74:=Qa.mp z0
       refine ⟨(b'+M-1)%M,Qa.mpr (Ql _ a8),?_⟩
       by_cases hz:b'=0
       · rw [hz,zero_add,Qd (by omega:M-1 < M),show M-1+1=M by omega,Nat.mod_self]
       ·
        have h8:b'-1 < M:=by omega
        have g5:b'+M-1=(b'-1)+M:=by omega
        rw [g5,add_mod_right,Qd h8,
         show b'-1+1=b' by omega,Qd a74])
      (λ   b hb↦ by
       have j0:=Qa.mp hb
       have kr:(((a+M-1)%M:ℕ):ZMod q)=(a:ZMod q)-1:=by
        by_cases hz:a=0
        · rw [hz,zero_add,Qd (by omega:M-1 < M),d50 a8,o0];push_cast;ring
        ·
         rw [show a+M-1=(a-1)+M by omega,add_mod_right,
          Qd (by omega:a-1 < M),d50 (by omega:1 ≤ a)];push_cast;ring
       have kp:(((b+1)%M:ℕ):ZMod q)=(b:ZMod q)+1:=by
        by_cases hl:b+1=M
        ·
         rw [hl,Nat.mod_self]
         have e0:=congrArg (Nat.cast:ℕ→ ZMod q) hl
         push_cast at e0;rw [o0] at e0;linear_combination e0.symm
        · rw [Qd (by omega:b+1 < M)];push_cast;ring
       have bm:((coneNormZ r a b R:ℤ):ZMod q) =
         ((coneNormZ r (((a+M-1)%M:ℕ):ℤ) (((b+1)%M:ℕ):ℤ) 0:ℤ):ZMod q):=by
        simp only [coneNormZ,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,
         Int.cast_ofNat,Int.cast_one,Int.cast_zero,Int.cast_natCast]
        rw [iq,kr,kp];ring
       have a7:(!isTwo||(a+b+1+R)%2==0) =
         (!isTwo||((a+M-1)%M+(b+1)%M+1+0)%2==0):=by
        cases isTwo
        · simp
        ·
         simp only [M,R,↓reduceIte,Bool.not_true,Bool.false_or] at n3 j0 ⊢
         have hqp:=hq.pos
         have hap:(a+2*q-1)%(2*q)%2=(a+1)%2:=by
          by_cases hz:a=0
          · rw [hz,zero_add,Qd (by omega:2*q-1 < 2*q)];omega
          ·
           rw [show a+2*q-1=(a-1)+2*q by omega,add_mod_right,
            Qd (by omega:a-1 < 2*q)];omega
         have hbp:(b+1)%(2*q)%2=(b+1)%2:=by
          by_cases hl:b+1=2*q
          · rw [hl,Nat.mod_self];omega
          · rw [Qd (by omega:b+1 < 2*q)]
         have jx:((a+2*q-1)%(2*q)+(b+1)%(2*q)+1+0)%2=(a+b+1+2*r)%2:=by rw [add_zero,add_mod,add_mod ((a+2*q-1)%(2*q)),hap,hbp];omega
         rw [jx]
       rw [a7];split_ifs
       · rw [bm];ring
       · rfl))).symm
  rw [a00]
  dsimp only [D,U0]
  have kl    :
    3*(∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+R)%2==0) then
      χ.toFun ((coneNormZ r a b R:ℤ):ZMod q) *
       ((2*(((a+M-1)%M:ℕ):ZMod P)+2-(M:ZMod P)) *
       (2*(((b+1)%M:ℕ):ZMod P)-(M:ZMod P)))
     else 0) -
    3*(∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+R)%2==0) then
      χ.toFun ((coneNormZ r a b R:ℤ):ZMod q) *
       ((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)))
     else 0) -
    12*(∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+R)%2==0) then
      χ.toFun ((coneNormZ r a b R:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P))
     else 0) =
    (-12)*(∑ a∈Finset.range M,∑ b∈Finset.range M,
     if (!isTwo||(a+b+1+R)%2==0) then χ.toFun ((coneNormZ r a b R:ℤ):ZMod q) else 0) +
    6*(M:ZMod P)*(∑ b∈Finset.range M,
     if (!isTwo||(0+b+1+R)%2==0) then
      χ.toFun ((coneNormZ r 0 b R:ℤ):ZMod q)*(2*((b:ZMod P)+1)-(M:ZMod P))
     else 0) -
    6*(M:ZMod P)*(∑ a∈Finset.range M,
     if (!isTwo||(a+(M-1)+1+R)%2==0) then
      χ.toFun ((coneNormZ r a ((M-1:ℕ):ℤ) R:ℤ):ZMod q)*(2*(a:ZMod P)-(M:ZMod P))
     else 0):=by
   have a68:(∑ b∈Finset.range M,
     if (!isTwo||(0+b+1+R)%2==0) then
      χ.toFun ((coneNormZ r 0 b R:ℤ):ZMod q)*(2*((b:ZMod P)+1)-(M:ZMod P))
     else 0) =
     ∑ a∈Finset.range M,∑ b∈Finset.range M,
      if a=0 then
       (if (!isTwo||(a+b+1+R)%2==0) then
        χ.toFun ((coneNormZ r a b R:ℤ):ZMod q)*(2*((b:ZMod P)+1)-(M:ZMod P)) else 0)
      else 0:=by
    symm
    rw [Zk 0]
    · simp
    · intro a _ e5;simp [e5]
    · intro h0;exact absurd (Qa.mpr a8) h0
   have a67:(∑ a∈Finset.range M,
     if (!isTwo||(a+(M-1)+1+R)%2==0) then
      χ.toFun ((coneNormZ r a ((M-1:ℕ):ℤ) R:ℤ):ZMod q)*(2*(a:ZMod P)-(M:ZMod P))
     else 0) =
     ∑ a∈Finset.range M,∑ b∈Finset.range M,
      if b=M-1 then
       (if (!isTwo||(a+b+1+R)%2==0) then
        χ.toFun ((coneNormZ r a b R:ℤ):ZMod q)*(2*(a:ZMod P)-(M:ZMod P)) else 0)
      else 0:=by
    refine Qb rfl λ a _↦ ?_
    symm
    rw [Zk (M-1)]
    · simp
    · intro b _ e5;simp [e5]
    · intro hM1;exact absurd (Qa.mpr (by omega)) hM1
   rw [a68,a67]
   simp_rw [mul_sum]
   rw [← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
   refine Qb rfl λ a ha↦ ?_
   rw [← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
   refine Qb rfl λ b hb↦ ?_
   have n3:=Qa.mp ha
   have j0:=Qa.mp hb
   have a75:(2*(((a+M-1)%M:ℕ):ZMod P)+2-(M:ZMod P)) =
     (2*(a:ZMod P)-(M:ZMod P))+(if a=0 then 2*(M:ZMod P) else 0):=by
    by_cases hz:a=0
    · rw [hz,QZ rfl,zero_add,Qd (by omega),d50 a8];push_cast;ring
    ·
     rw [Q3 hz,add_zero,show a+M-1=(a-1)+M by omega,add_mod_right,
      Qd (by omega),d50 (by omega:1 ≤ a)];push_cast;ring
   have a73:(2*(((b+1)%M:ℕ):ZMod P)-(M:ZMod P)) =
     (2*((b:ZMod P)+1)-(M:ZMod P))-(if b=M-1 then 2*(M:ZMod P) else 0):=by
    by_cases hl:b=M-1
    · rw [hl,QZ rfl,show M-1+1=M by omega,Nat.mod_self,d50 a8];push_cast;ring
    · rw [Q3 hl,sub_zero,Qd (by omega)];push_cast;ring
   rw [a75,a73]
   by_cases h0:a=0 <;> by_cases h1:b=M-1
   ·
    subst h0;subst h1
    have fo:((coneNormZ r ((0:ℕ):ℤ) ((M-1:ℕ):ℤ) R:ℤ):ZMod q)=0:=by simp only [coneNormZ];push_cast;rw [d50 a8,o0,iq];ring
    rw [fo,χ.map_zero]
    split_ifs <;> ring
   · simp only [h0,h1,↓reduceIte];split_ifs <;> ring
   · simp only [h0,h1,↓reduceIte];split_ifs <;> ring
   · simp only [h0,h1,↓reduceIte];split_ifs <;> ring
  rw [kl,d2 a5 c7 χ isTwo r R n8 i1,mul_zero,zero_add]
  have vn:(∑     b∈Finset.range M,
    if (!isTwo||(0+b+1+R)%2==0) then
     χ.toFun ((coneNormZ r 0 b R:ℤ):ZMod q)*(2*((b:ZMod P)+1)-(M:ZMod P))
    else 0)=0:=by
   have i7:(∑ b∈Finset.range M,
     if (!isTwo||(0+b+1+R)%2==0) then
      χ.toFun ((coneNormZ r 0 b R:ℤ):ZMod q)*(2*((b:ZMod P)+1)-(M:ZMod P))
     else 0) =
     ∑ y∈Finset.Ico 1 M,
      if (!isTwo||y%2==0) then
       χ.toFun ((y:ZMod q)^2)*(2*(y:ZMod P)-(M:ZMod P))
      else 0:=by
    conv_lhs=>arg 1;rw [show M=(M-1)+1 by omega]
    rw [sum_range_succ]
    have bg:(if (!isTwo||(0+(M-1)+1+R)%2==0) then
      χ.toFun ((coneNormZ r 0 ((M-1:ℕ):ℤ) R:ℤ):ZMod q)*(2*(((M-1:ℕ):ZMod P)+1)-(M:ZMod P))
     else 0)=0:=by
     have fo:((coneNormZ r 0 ((M-1:ℕ):ℤ) R:ℤ):ZMod q)=0:=by simp only [coneNormZ];push_cast;rw [d50 a8,o0,iq];ring
     rw [fo,χ.map_zero];split_ifs <;> ring
    rw [bg,add_zero]
    refine QT (λ b _↦ b+1)
     (λ b hb↦ Finset.mem_Ico.mpr (by have:=Qa.mp hb;omega))
     (λ b₁ _ b₂ _ h↦ by omega)
     (λ y hy↦ ⟨y-1,Qa.mpr (by have:=Finset.mem_Ico.mp hy;omega),
      by have:=Finset.mem_Ico.mp hy;omega⟩)
     (λ   b _↦ by
      have bm:((coneNormZ r 0 b R:ℤ):ZMod q)=((b+1:ℕ):ZMod q)^2:=by simp only [coneNormZ];push_cast;rw [iq];ring
      have a7:(!isTwo||(0+b+1+R)%2==0)=(!isTwo||(b+1)%2==0):=by
       cases isTwo
       · simp
       ·
        simp only [R,↓reduceIte,Bool.not_true,Bool.false_or]
        by_cases h:(b+1)%2=0 <;> simp [h] <;> omega
      rw [a7,bm];push_cast;rfl)
   rw [i7];exact d3 c7 χ isTwo
  have vm:(∑ a∈Finset.range M,
    if (!isTwo||(a+(M-1)+1+R)%2==0) then
     χ.toFun ((coneNormZ r a ((M-1:ℕ):ℤ) R:ℤ):ZMod q)*(2*(a:ZMod P)-(M:ZMod P))
    else 0)=0:=by
   have i7:(∑ a∈Finset.range M,
     if (!isTwo||(a+(M-1)+1+R)%2==0) then
      χ.toFun ((coneNormZ r a ((M-1:ℕ):ℤ) R:ℤ):ZMod q)*(2*(a:ZMod P)-(M:ZMod P))
     else 0) =
     ∑ a∈Finset.Ico 1 M,
      if (!isTwo||a%2==0) then
       χ.toFun ((a:ZMod q)^2)*(2*(a:ZMod P)-(M:ZMod P))
      else 0:=by
    rw [Finset.range_eq_Ico,sum_eq_sum_Ico_succ_bot a8]
    have yk:(if (!isTwo||(0+(M-1)+1+R)%2==0) then
      χ.toFun ((coneNormZ r ((0:ℕ):ℤ) ((M-1:ℕ):ℤ) R:ℤ):ZMod q)*(2*((0:ℕ):ZMod P)-(M:ZMod P))
     else 0)=0:=by
     have fo:((coneNormZ r ((0:ℕ):ℤ) ((M-1:ℕ):ℤ) R:ℤ):ZMod q)=0:=by simp only [coneNormZ];push_cast;rw [d50 a8,o0,iq];ring
     rw [fo,χ.map_zero];split_ifs <;> ring
    rw [yk,zero_add]
    refine Qb rfl λ a _↦ ?_
    have bm:((coneNormZ r a ((M-1:ℕ):ℤ) R:ℤ):ZMod q)=(a:ZMod q)^2:=by simp only [coneNormZ];push_cast;rw [d50 a8,o0,iq];ring
    have a7:(!isTwo||(a+(M-1)+1+R)%2==0)=(!isTwo||a%2==0):=by
     cases isTwo
     · simp
     ·
      simp only [M,R,↓reduceIte,Bool.not_true,Bool.false_or]
      have hqp:=hq.pos
      by_cases h:a%2=0 <;> simp [h] <;> omega
    rw [a7,bm]
   rw [i7];exact d3 c7 χ isTwo
  rw [vn,vm,mul_zero,sub_self]
 have w8:d122 χ isTwo (q-r)+d122 χ isTwo r=0:=by
  have kw:(if isTwo then 2*q else q)=M:=rfl
  have kt:(if isTwo then 2*r else (2*r)%q)=R:=rfl
  have zm:(if isTwo then 2*(q-r) else (2*(q-r))%q)=R':=rfl
  have b68:(R':ZMod P)=(M:ZMod P)-(R:ZMod P):=by rw [zn,d50 ku.le]
  unfold d122
  simp only [kw,kt,zm,b68,qx]
  have sr:(M:ZMod P)*(M:ZMod P)⁻¹=1:=mul_inv_cancel₀ gd
  linear_combination
   3*vg+12*(M:ZMod P)⁻¹*qk+12*ql+gj-3*sumDf χ isTwo r*sr-12*U0 0*sr
 linear_combination w8
def d81 (f:ℕ→ ℕ):ℕ→ ℕ→ ℕ→ ℕ
 | 0,_,_=>0
 | _,_,0=>0
 | _,lo,1=>f lo
 | fuel+1,lo,len =>
  let b1:=len/2
  d81 f fuel lo b1+d81 f fuel (lo+b1) (len-b1)
def d82 (f g:ℕ→ ℕ):ℕ→ ℕ→ ℕ→ ℕ
 | 0,_,_=>0
 | _,_,0=>0
 | _,_,1=>0
 | fuel+1,lo,len =>
  let b1:=len/2
  d82 f g fuel lo b1+d82 f g fuel (lo+b1) (len-b1) +
   d81 f fuel lo b1*d81 g fuel (lo+b1) (len-b1)
def d108 (P len:ℕ) (f:ℕ→ ℕ):ℕ:=d81 f 9 0 len%P
def d109 (P len:ℕ) (f g:ℕ→ ℕ):ℕ:=d82 f g 9 0 len%P
def d110:ℕ→ ℕ→ ℕ→ ℕ→ ℕ→ ℕ
 | 0,_,_,acc,_=>acc
 | fuel+1,base,exp,acc,P =>
  if exp==0 then acc
  else d110 fuel ((base*base)%P) (exp/2) (if exp%2==1 then (acc*base)%P else acc) P
def d123 (a e P:ℕ):ℕ:=d110 16 (a%P) e 1 P
def d92 (q r P:ℕ) (chi:ℕ→ ℕ):ℕ :=
 let F0:=d108 P q λ u↦ chi ((u*u)%q)
 let Kr:=d108 P q λ z↦ chi (((z*z+2*r*z)%q+q-1)%q)
 let qp:=q%P
 let base:=(qp*qp%P*(qp+1)+6*P-(4*q*(q+1)*(2*q+1)/6)%P)%P
 d108 P q λ u0 ↦
  let Fu:=if u0==0 then F0 else (chi ((u0*u0)%q)*Kr)%P
  let negFu:=(P-Fu)%P
  let u0p:=u0%P
  let sab:=(qp*((2*u0p+P-qp)%P)+base+2*qp*((q-u0)%P)%P*(u0p+1))%P
  (negFu*sab)%P
def d83 (q r P:ℕ) (chi:ℕ→ ℕ):ℕ :=
 let inv6:=d123 6 (P-2) P
 let invq:=d123 q (P-2) P
 let F0:=d108 P q λ u↦ chi ((u*u)%q)
 let Kr:=d108 P q λ z↦ chi (((z*z+2*r*z)%q+q-1)%q)
 let B2sum:=d108 P q λ w ↦
  if w==0 then 0 else
  let x:=(w*invq)%P
  let b2:=(x*x+P-x+inv6)%P
  (chi ((w*w)%q)*b2)%P
 (F0*inv6+Kr*B2sum)%P
def d124 (q r P:ℕ) (chi:ℕ→ ℕ):ℕ :=
 let Df1:=d92 q r P chi
 let CB21:=d83 q r P chi
 let invq:=d123 q (P-2) P
 let qp:=q%P
 let c1_1:=(6*invq%P*Df1+12*qp*qp%P*CB21)%P
 let c1_2:=(2*c1_1)%P
 ((4*chi 2)%P*c1_1+c1_2)%P
def d111 (q r P:ℕ) (chi:ℕ→ ℕ) (F0 Kr invM12 Mp r2 m6 m12 R w:ℕ):ℕ :=
 let ww:=(w*w)%q
 let rw2:=(2*r*w)%q
 let qmww:=q-ww
 let fw (u:ℕ):ℕ:=chi ((u*u+rw2*u+qmww)%q)
 let T0:=if w==0 then F0 else (chi ww*Kr)%P
 let T1:=d81 (λ u↦ u*fw u) 9 0 q%P
 let H0:=d81 (λ s ↦
  let a1:=if s==0 then q else s
  let c:=(r2*a1+q-w)%q
  let base:=invM12*c*(a1+s)
  if c < R then
   base+3*(2*a1+P-Mp)*(3*P-2*(s%P)-Mp)+12*(a1+s)
  else base) 9 0 q%P
 let H1:=d81 (λ s ↦
  let a1:=if s==0 then q else s
  let c:=(r2*a1+q-w)%q
  let base:=P-(invM12*c)%P
  if c < R then base+6*(2*a1+P-Mp)+P-12%P else base) 9 0 q%P
 let g (s:ℕ):ℕ :=
  let a1:=if s==0 then q else s
  let c:=(r2*a1+q-w)%q
  let base:=12*P-12*(c%P)
  if c < R then base+m6*(2*a1+P-Mp)+P-m12 else base
 (T0*H0+T1*H1+d82 fw g 9 0 q)%P
def d112 (q r P:ℕ) (chi:ℕ→ ℕ) (F0 Kr invM12 Mp r2 m6 m12 R par w:ℕ):ℕ :=
 let M:=2*q
 let ww:=(w*w)%q
 let rw2:=(2*r*w)%q
 let qmww:=q-ww
 let fwK (k:ℕ):ℕ :=
  let u:=2*k+par
  chi ((u*u+rw2*u+qmww)%q)
 let cOf (s:ℕ):ℕ :=
  let a1:=if s==0 then M else s
  let c0:=(r2*a1+q-w)%q
  if c0%2==par then c0 else c0+q
 let gOf (s:ℕ):ℕ :=
  let a1:=if s==0 then M else s
  let c:=cOf s
  let base:=12*P-12*(c%P)
  if c < R then base+m6*(2*(a1%P)+P-Mp)+P-m12 else base
 let a12 (s:ℕ):ℕ :=
  let a1:=if s==0 then M else s
  let c:=cOf s
  let base:=invM12*c*(a1+s)
  if c < R then
   base+3*(2*(a1%P)+P-Mp)*(3*P-2*(s%P)-Mp)+12*(a1+s)
  else base
 let a09 (s:ℕ):ℕ :=
  let a1:=if s==0 then M else s
  let c:=cOf s
  let base:=P-(invM12*c)%P
  if c < R then base+6*(2*(a1%P)+P-Mp)+P-12%P else base
 let T0:=if w==0 then F0 else (chi ww*Kr)%P
 let T1:=d81 (λ k↦ (2*k+par)*fwK k) 9 0 q%P
 let H0:=d81 (λ j↦ a12 (2*j)+a12 (2*j+1)) 9 0 q%P
 let H1:=d81 (λ j↦ a09 (2*j)+a09 (2*j+1)) 9 0 q%P
 let gPair (j:ℕ):ℕ:=gOf (2*j)+gOf (2*j+1)
 let cr:=d82 fwK gPair 9 0 q
 let diag:=if par==0 then d81 (λ k↦ fwK k*gOf (2*k+1)) 9 0 q else 0
 (T0*H0+T1*H1+cr+diag)%P
def d113 (q r P:ℕ) (chi:ℕ→ ℕ) (lo len:ℕ):ℕ :=
 let F0:=d108 P q λ u↦ chi ((u*u)%q)
 let Kr:=d108 P q λ z↦ chi (((z*z+2*r*z)%q+q-1)%q)
 let invq:=d123 q (P-2) P
 let inv2q:=d123 (2*q) (P-2) P
 let invM12_1:=(12*invq)%P
 let invM12_2:=(12*inv2q)%P
 let Mp1:=q%P;let Mp2:=(2*q)%P
 let r2:=(2*r)%q
 let m6_1:=(6*Mp1)%P;let m12_1:=(12*Mp1)%P
 let m6_2:=(6*Mp2)%P;let m12_2:=(12*Mp2)%P
 let R1:=(2*r)%q;let R2:=2*r
 let scale:=(4*chi 2)%P
 d81 (λ w ↦
  let p1:=d111 q r P chi F0 Kr invM12_1 Mp1 r2 m6_1 m12_1 R1 w
  let p2e:=d112 q r P chi F0 Kr invM12_2 Mp2 r2 m6_2 m12_2 R2 0 w
  let p2o:=d112 q r P chi F0 Kr invM12_2 Mp2 r2 m6_2 m12_2 R2 1 w
  (scale*p1+p2e+p2o)%P) 9 lo len%P
def d125 (q r P:ℕ) (chi:ℕ→ ℕ):ℕ :=
 let Df1:=d92 q r P chi
 let invq:=d123 q (P-2) P
 let R1:=(2*r)%q;let R2:=2*r
 let dfPart1:=(P-(3*(R1%P)%P*invq%P*Df1)%P)%P
 let dfPart2:=(P-(6*(R2%P)%P*invq%P*Df1)%P)%P
 let dfTot:=((4*chi 2)%P*dfPart1+dfPart2)%P
 (dfTot+d113 q r P chi 0 q)%P
lemma d4 (f:ℕ→ ℕ) :
  ∀ (fuel lo len:ℕ),2*len ≤ 2^fuel →
   d81 f fuel lo len=∑ i∈Finset.range len,f (lo+i):=by
 intro fuel
 induction fuel with
 | zero =>
  intro lo len z9
  have h0:len=0:=by omega
  subst h0;simp [d81]
 | succ k ih =>
  intro lo len z9
  cases len with
  | zero=>simp [d81]
  | succ m =>
   cases m with
   | zero=>simp [d81]
   | succ m' =>
    simp only [d81]
    set L:=m'+2
    have nd:1 ≤ k:=by
     by_contra ru
     have pm:k=0:=by omega
     subst pm;norm_num at z9;omega
    have q5:2 ∣ 2^k:=⟨2^(k-1),by
     conv_lhs=>rw [show k=(k-1)+1 by omega,pow_succ,mul_comm]⟩
    obtain ⟨c,hc⟩:=q5
    have h1:2*(L/2) ≤ 2^k:=by
     have:2^(k+1)=2*2^k:=by ring
     omega
    have h2:2*(L-L/2) ≤ 2^k:=by
     have:2^(k+1)=2*2^k:=by ring
     omega
    rw [ih lo (L/2) h1,ih (lo+L/2) (L-L/2) h2]
    have hL:L=L/2+(L-L/2):=by omega
    conv_rhs=>rw [hL,sum_range_add]
    congr 1
    exact Qb rfl λ i _↦ by rw [Nat.add_assoc]
lemma d5 (f g:ℕ→ ℕ) :
  ∀ (fuel lo len:ℕ),2*len ≤ 2^fuel →
   d82 f g fuel lo len =
    ∑ u∈Finset.range len,∑ s∈Finset.range len,if u < s then f (lo+u)*g (lo+s) else 0:=by
 intro fuel
 induction fuel with
 | zero =>
  intro lo len z9
  have h0:len=0:=by omega
  subst h0;simp [d82]
 | succ k ih =>
  intro lo len z9
  cases len with
  | zero=>simp [d82]
  | succ m =>
   cases m with
   | zero=>simp [d82]
   | succ m' =>
    simp only [d82]
    set L:=m'+2
    set b1:=L/2
    have nd:1 ≤ k:=by
     by_contra ru
     have pm:k=0:=by omega
     subst pm;norm_num at z9;omega
    have q5:2 ∣ 2^k:=⟨2^(k-1),by
     conv_lhs=>rw [show k=(k-1)+1 by omega,pow_succ,mul_comm]⟩
    obtain ⟨c,hc⟩:=q5
    have h1:2*b1 ≤ 2^k:=by
     have:2^(k+1)=2*2^k:=by ring
     dsimp only [b1];omega
    have h2:2*(L-b1) ≤ 2^k:=by
     have:2^(k+1)=2*2^k:=by ring
     dsimp only [b1];omega
    rw [ih lo b1 h1,ih (lo+b1) (L-b1) h2,
     d4 f k lo b1 h1,d4 g k (lo+b1) (L-b1) h2]
    have hL:L=b1+(L-b1):=by omega
    conv_rhs=>rw [hL,sum_range_add]
    have er:(∑ u∈Finset.range b1,∑ s∈Finset.range (b1+(L-b1)),
      if u < s then f (lo+u)*g (lo+s) else 0) =
      (∑ u∈Finset.range b1,∑ s∈Finset.range b1,if u < s then f (lo+u)*g (lo+s) else 0) +
      (∑ u∈Finset.range b1,f (lo+u))*(∑ s∈Finset.range (L-b1),g (lo+b1+s)):=by
     simp_rw [sum_range_add,sum_add_distrib]
     congr 1
     rw [sum_mul]
     refine Qb rfl λ u hu↦ ?_
     have jd:=Qa.mp hu
     rw [mul_sum]
     refine Qb rfl λ s _↦ ?_
     rw [QZ (by omega),Nat.add_assoc]
    have ep:(∑ u∈Finset.range (L-b1),∑ s∈Finset.range (b1+(L-b1)),
      if b1+u < s then f (lo+(b1+u))*g (lo+s) else 0) =
      ∑ u∈Finset.range (L-b1),∑ s∈Finset.range (L-b1),
       if u < s then f (lo+b1+u)*g (lo+b1+s) else 0:=by
     refine Qb rfl λ u _↦ ?_
     rw [sum_range_add]
     have hz:(∑ s∈Finset.range b1,if b1+u < s then f (lo+(b1+u))*g (lo+s) else 0)=0 :=
      Xg λ s hs↦ Q3 (by have:=Qa.mp hs;omega)
     rw [hz,zero_add]
     refine Qb rfl λ s _↦ ?_
     have fc:(b1+u < b1+s) ↔ (u < s):=by omega
     by_cases h:u < s
     · rw [QZ (fc.mpr h),QZ h,Nat.add_assoc,Nat.add_assoc]
     · rw [Q3 (mt fc.mp h),Q3 h]
    rw [er,ep];ring
lemma d60 {P:ℕ} :
  ∀ (fuel base exp acc:ℕ),exp < 2^fuel →
   ((d110 fuel base exp acc P:ℕ):ZMod P)=(acc:ZMod P)*(base:ZMod P)^exp:=by
 intro fuel
 induction fuel with
 | zero =>
  intro base exp acc fg
  have:exp=0:=by omega
  subst this;simp [d110]
 | succ k ih =>
  intro base exp acc fg
  simp only [d110]
  by_cases h0:exp=0
  · subst h0;simp
  ·
   have o3:(exp==0)=false:=QR h0
   simp only [o3,false_eq_true,↓reduceIte]
   have dj:exp/2 < 2^k:=by
    have:2^(k+1)=2*2^k:=by ring
    omega
   rw [ih _ _ _ dj]
   by_cases jr:exp%2=1
   ·
    simp only [jr,beq_self_eq_true,↓reduceIte,natCast_mod,cast_mul]
    have s8:exp=2*(exp/2)+1:=by omega
    conv_rhs=>rw [s8,pow_add,pow_one,pow_mul,sq]
    ring
   ·
    have a71:(exp%2==1)=false:=QR jr
    simp only [a71,false_eq_true,↓reduceIte,natCast_mod,cast_mul]
    have s8:exp=2*(exp/2):=by omega
    conv_rhs=>rw [s8,pow_mul,sq]
lemma d93 {P:ℕ} [Fact P.Prime] (j8:P < 65536) (a:ℕ) (ha:(a:ZMod P)≠0) :
  ((d123 a (P-2) P:ℕ):ZMod P)=(a:ZMod P)⁻¹:=by
 have hP:P.Prime:=Fact.out
 have c7:2 ≤ P:=hP.two_le
 unfold d123
 rw [d60 16 (a%P) (P-2) 1 (by omega),cast_one,one_mul,natCast_mod]
 apply mul_left_cancel₀ ha
 rw [mul_inv_cancel₀ ha,← pow_succ',show P-2+1=P-1 by omega]
 exact ZMod.pow_card_sub_one_eq_one ha
lemma d52 (q:ℕ):6 ∣ q*(q+1)*(2*q+1):=by
 induction q with
 | zero=>simp
 | succ n ih =>
  obtain ⟨k,hk⟩:=ih
  refine ⟨k+(n+1)^2,?_⟩
  linarith [show (n+1)*(n+1+1)*(2*(n+1)+1) =
   n*(n+1)*(2*n+1)+6*(n+1)^2 by ring]
lemma d53 (q r P:ℕ) (chi:ℕ→ ℕ) (lo a b:ℕ) (w2:a+b ≤ 256) :
  d113 q r P chi lo (a+b)=(d113 q r P chi lo a+d113 q r P chi (lo+a) b)%P:=by
 unfold d113
 dsimp only
 rw [d4 _ 9 lo (a+b) (by omega),
  d4 _ 9 lo a (by omega),
  d4 _ 9 (lo+a) b (by omega),
  sum_range_add]
 conv_rhs=>rw [add_mod,mod_mod,mod_mod,← add_mod]
 congr 1;congr 1
 exact Qb rfl λ i _↦ by rw [show lo+(a+i)=lo+a+i by omega]
private lemma d94 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (f8:q ≤ 256) (χ:d115 q P) (chiNat:ℕ→ ℕ)
  (e6:∀ x < q,(chiNat x:ZMod P)=χ.toFun (x:ZMod q)) (r:ℕ) :
  ((d108 P q λ u↦ chiNat ((u*u)%q):ℕ):ZMod P)=quadF χ (r:ZMod q) 0 ∧
  ((d108 P q λ z↦ chiNat (((z*z+2*r*z)%q+q-1)%q):ℕ):ZMod P) =
   quadF χ (r:ZMod q) 1:=by
 have hq:q.Prime:=Fact.out
 constructor
 ·
  unfold d108
  rw [natCast_mod,d4 _ 9 0 q (by omega),cast_sum]
  simp only [zero_add]
  unfold quadF
  rw [← d31]
  refine Qb rfl λ u _↦ ?_
  rw [e6 _ (Ql _ hq.pos),natCast_mod]
  congr 1;push_cast;ring
 ·
  unfold d108
  rw [natCast_mod,d4 _ 9 0 q (by omega),cast_sum]
  simp only [zero_add]
  unfold quadF
  rw [← d31]
  refine Qb rfl λ z _↦ ?_
  rw [e6 _ (Ql _ hq.pos),natCast_mod]
  have b56:1 ≤ (z*z+2*r*z)%q+q:=by have:=hq.pos;omega
  rw [d50 b56,cast_add,natCast_mod,natCast_self]
  congr 1;push_cast;ring
lemma d48 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (a5:Odd q) (f8:q ≤ 256) (j9:3 < P)
  (χ:d115 q P) (chiNat:ℕ→ ℕ)
  (e6:∀ x < q,(chiNat x:ZMod P)=χ.toFun (x:ZMod q)) (r:ℕ) :
  ((d92 q r P chiNat:ℕ):ZMod P)=sumDf χ false r:=by
 have hq:q.Prime:=Fact.out
 have hP:P.Prime:=Fact.out
 have m0:=d43 j9
 have x8:=d94 f8 χ chiNat e6 r
 rw [d7 a5 j9 χ r]
 unfold d92 d108
 dsimp only
 rw [natCast_mod,d4 _ 9 0 q (by omega),cast_sum]
 refine Qb rfl λ u0 a0↦ ?_
 have ar:=Qa.mp a0
 simp only [zero_add]
 have zy:d81 (λ u↦ chiNat (u*u%q)) 9 0 q%P < P:=Ql _ hP.pos
 have zz:((d81 (λ u↦ chiNat (u*u%q)) 9 0 q%P:ℕ):ZMod P)=quadF χ (r:ZMod q) 0:=x8.1
 have zr:((d81 (λ z↦ chiNat (((z*z+2*r*z)%q+q-1)%q)) 9 0 q%P:ℕ):ZMod P) =
   quadF χ (r:ZMod q) 1:=x8.2
 have zv:(if (u0==0)=true then d81 (λ u↦ chiNat (u*u%q)) 9 0 q%P
   else chiNat (u0*u0%q)*(d81 (λ z↦ chiNat (((z*z+2*r*z)%q+q-1)%q)) 9 0 q%P)%P) < P:=by
  split_ifs
  · exact zy
  · exact Ql _ hP.pos
 have zw:(((if (u0==0)=true then d81 (λ u↦ chiNat (u*u%q)) 9 0 q%P
   else chiNat (u0*u0%q)*(d81 (λ z↦ chiNat (((z*z+2*r*z)%q+q-1)%q)) 9 0 q%P)%P):ℕ):ZMod P) =
   quadF χ (r:ZMod q) (u0:ZMod q):=by
  by_cases h0:u0=0
  · subst h0;simp [zz]
  ·
   have o3:(u0==0)=false:=QR h0
   simp only [o3,false_eq_true,↓reduceIte,natCast_mod,cast_mul,zr]
   rw [e6 _ (Ql _ hq.pos),natCast_mod]
   have vx:(u0:ZMod q)≠0:=by
    intro h;have hd:=(natCast_eq_zero_iff u0 q).mp h
    have:=Q4 (by omega) hd;omega
   rw [d73 χ (r:ZMod q) (u0:ZMod q) vx];push_cast;ring
 have a55:((4*q*(q+1)*(2*q+1)/6:ℕ):ZMod P) =
   4*((q:ZMod P)*((q:ZMod P)+1)*(2*(q:ZMod P)+1)*(6:ZMod P)⁻¹):=by
  obtain ⟨k,hk⟩:=d52 q
  have b82:4*q*(q+1)*(2*q+1)=6*(4*k):=by linarith
  have i4:4*q*(q+1)*(2*q+1)/6=4*k:=by rw [b82,Nat.mul_div_right _ (by decide)]
  have hkP:(6:ZMod P)*(k:ZMod P)=(q:ZMod P)*((q:ZMod P)+1)*(2*(q:ZMod P)+1):=by
   have hc:=congrArg (Nat.cast:ℕ→ ZMod P) hk;push_cast at hc;exact hc.symm
  rw [i4];push_cast
  apply mul_right_cancel₀ m0
  have dm:(6:ZMod P)⁻¹*6=1:=inv_mul_cancel₀ m0
  calc
   (4*(k:ZMod P))*6=4*(6*(k:ZMod P)):=by ring
   _=4*((q:ZMod P)*((q:ZMod P)+1)*(2*(q:ZMod P)+1)):=by rw [hkP]
   _=4*((q:ZMod P)*((q:ZMod P)+1)*(2*(q:ZMod P)+1)*((6:ZMod P)⁻¹*6)):=by rw [dm,mul_one]
   _=4*((q:ZMod P)*((q:ZMod P)+1)*(2*(q:ZMod P)+1)*(6:ZMod P)⁻¹)*6:=by ring
 have qb:(4*q*(q+1)*(2*q+1)/6)%P ≤ q%P*(q%P)%P*(q%P+1)+6*P:=by
  have:=Ql (4*q*(q+1)*(2*q+1)/6) hP.pos;omega
 have wv:q%P ≤ 2*(u0%P)+P:=by have:=Ql q hP.pos;omega
 simp only [natCast_mod,cast_mul,cast_add]
 rw [d50 zv.le,zw,d50 wv,d50 qb]
 simp only [natCast_mod,natCast_self,cast_add,cast_mul,cast_ofNat,a55]
 ring
lemma d44 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (f8:q ≤ 256) (j9:3 < P) (j8:P < 65536) (b7:q≠P)
  (χ:d115 q P) (chiNat:ℕ→ ℕ)
  (e6:∀ x < q,(chiNat x:ZMod P)=χ.toFun (x:ZMod q)) (r:ℕ) :
  ((d83 q r P chiNat:ℕ):ZMod P)=d120 χ false r:=by
 have hq:q.Prime:=Fact.out
 have hP:P.Prime:=Fact.out
 have m0:=d43 j9
 have i2:(q:ZMod P)≠0:=by
  intro h;have hd:=(natCast_eq_zero_iff q P).mp h
  rcases hq.eq_one_or_self_of_dvd P hd with h1 | a9
  · have:=hP.two_le;omega
  · exact b7 a9.symm
 have x8:=d94 f8 χ chiNat e6 r
 have rx:=d93 j8 6 m0
 have bh:=d93 j8 q i2
 unfold d83 d120
 simp only [false_eq_true,↓reduceIte,one_mul,natCast_mod,cast_add,cast_mul,
  rx,x8.1,x8.2]
 congr 1;congr 1
 unfold d108
 rw [natCast_mod,d4 _ 9 0 q (by omega),cast_sum]
 rw [Finset.range_eq_Ico,sum_eq_sum_Ico_succ_bot hq.pos]
 simp only [zero_add,beq_self_eq_true,↓reduceIte,cast_zero]
 refine Qb rfl λ w hw↦ ?_
 have t9:0 < w:=(Finset.mem_Ico.mp hw).1
 have du:w < q:=(Finset.mem_Ico.mp hw).2
 have o3:(w==0)=false:=QR (by omega)
 simp only [o3,false_eq_true,↓reduceIte,natCast_mod,cast_mul]
 rw [e6 _ (Ql _ hq.pos),natCast_mod]
 have b17:w*d123 q (P-2) P%P ≤ w*d123 q (P-2) P%P*(w*d123 q (P-2) P%P)+P:=by
  have:=Ql (w*d123 q (P-2) P) hP.pos;omega
 rw [cast_add,d50 b17]
 simp only [natCast_mod,natCast_self,cast_add,cast_mul,rx,bh,cast_ofNat]
 rw [QM];push_cast;ring
theorem d84 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (a5:Odd q) (f8:q ≤ 256) (j9:3 < P) (j8:P < 65536) (b7:q≠P)
  (χ:d115 q P) (chiNat:ℕ→ ℕ)
  (e6:∀ x < q,(chiNat x:ZMod P)=χ.toFun (x:ZMod q)) (r:ℕ) :
  ((d124 q r P chiNat:ℕ):ZMod P)=4*χ.toFun 2*d121 χ false r+d121 χ true r:=by
 have hq:q.Prime:=Fact.out
 have hP:P.Prime:=Fact.out
 have x1:2 < q:=by rcases a5 with ⟨m,hm⟩;have:=hq.two_le;omega
 have i2:(q:ZMod P)≠0:=by
  intro h;have hd:=(natCast_eq_zero_iff q P).mp h
  rcases hq.eq_one_or_self_of_dvd P hd with h1 | a9
  · have:=hP.two_le;omega
  · exact b7 a9.symm
 rw [d11 a5 (by omega) χ r]
 unfold d124
 dsimp only
 simp only [natCast_mod,cast_add,cast_mul,cast_ofNat,
  d48 a5 f8 j9 χ chiNat e6 r,
  d44 f8 j9 j8 b7 χ chiNat e6 r,
  d93 j8 q i2,e6 2 x1]
 unfold d121
 simp only [false_eq_true,↓reduceIte]
 ring
private lemma d32 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (f8:q ≤ 256) (t6:5 ≤ P) (j8:P < 65536) (b7:q≠P)
  (χ:d115 q P) (chiNat:ℕ→ ℕ)
  (e6:∀ x < q,(chiNat x:ZMod P)=χ.toFun (x:ZMod q)) (r:ℕ) :
  let F0:=d108 P q λ u↦ chiNat ((u*u)%q)
  let Kr:=d108 P q λ z↦ chiNat (((z*z+2*r*z)%q+q-1)%q)
  let invM12:=(12*d123 q (P-2) P)%P
  let Mp:=q%P
  let r2:=(2*r)%q
  let m6:=(6*Mp)%P
  let m12:=(12*Mp)%P
  let R:=(2*r)%q
  ((∑ w∈Finset.range q,d111 q r P chiNat F0 Kr invM12 Mp r2 m6 m12 R w:ℕ):ZMod P) =
   3*sumDt χ false r+12*(q:ZMod P)⁻¹*d118 χ false r+12*d119 χ false r:=by
 intro F0 Kr invM12 Mp r2 m6 m12 R
 have hq:q.Prime:=Fact.out
 have hP:P.Prime:=Fact.out
 have i2:(q:ZMod P)≠0:=by
  intro h;have hd:=(natCast_eq_zero_iff q P).mp h
  rcases hq.eq_one_or_self_of_dvd P hd with h1 | a9
  · have:=hP.two_le;omega
  · exact b7 a9.symm
 have x8:=d94 f8 χ chiNat e6 r
 have bh:=d93 j8 q i2
 have k2:(invM12:ZMod P)=12*(q:ZMod P)⁻¹:=by simp only [invM12,natCast_mod,cast_mul,cast_ofNat,bh]
 have bq:(Mp:ZMod P)=(q:ZMod P):=by simp [Mp]
 have xg:(m6:ZMod P)=6*(q:ZMod P):=by simp [m6,bq]
 have pg:(m12:ZMod P)=12*(q:ZMod P):=by simp [m12,bq]
 have hW:∀ w∈Finset.range q,
   ((d111 q r P chiNat F0 Kr invM12 Mp r2 m6 m12 R w:ℕ):ZMod P) =
   ∑ s∈Finset.range q,∑ u∈Finset.range q,
    let a1:=if s=0 then q else s
    let c:=(r2*a1+q-w)%q
    let b:=(u+q-s)%q
    χ.toFun ((u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2) *
     (12*(q:ZMod P)⁻¹*(c:ZMod P)*((a1:ZMod P)-(b:ZMod P)) +
     if c < R then
      3*(2*(a1:ZMod P)-(q:ZMod P))*(2*(b:ZMod P)-(q:ZMod P)) +
      12*((a1:ZMod P)-(b:ZMod P))
     else 0):=fun w hw=>by
  have du:=Qa.mp hw
  unfold d111
  dsimp only
  rw [natCast_mod,cast_add,cast_add,cast_mul,cast_mul,
   natCast_mod,natCast_mod,natCast_mod,
   d4 _ 9 0 q (by omega),
   d4 _ 9 0 q (by omega),
   d4 _ 9 0 q (by omega),
   d5 _ _ 9 0 q (by omega)]
  simp only [zero_add,cast_sum,cast_mul]
  have yh:∀ u:ℕ,
    (chiNat ((u*u+2*r*w%q*u+(q-w*w%q))%q):ZMod P) =
    χ.toFun ((u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2):=fun u=>by
   rw [e6 _ (Ql _ hq.pos),natCast_mod]
   congr 1
   have iy:w*w%q ≤ q:=(Ql _ hq.pos).le
   simp only [cast_add,cast_mul,d50 iy,natCast_mod,natCast_self]
   push_cast;ring
  have zj:((if (w==0)=true then F0 else chiNat (w*w%q)*Kr%P:ℕ):ZMod P) =
    ∑ u∈Finset.range q,
     χ.toFun ((u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2):=by
   have ed:(∑ u∈Finset.range q,
     χ.toFun ((u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2)) =
     quadF χ (r:ZMod q) (w:ZMod q):=by
    unfold quadF;rw [← d31]
   rw [ed]
   by_cases h0:w=0
   · subst h0;simp [F0,x8.1]
   ·
    have o3:(w==0)=false:=QR h0
    simp only [o3,false_eq_true,↓reduceIte,natCast_mod,cast_mul]
    dsimp only [Kr];rw [x8.2,e6 _ (Ql _ hq.pos),natCast_mod]
    have iz:(w:ZMod q)≠0:=by
     intro h;have hd:=(natCast_eq_zero_iff w q).mp h
     have:=Q4 (by omega) hd;omega
    rw [d73 χ (r:ZMod q) (w:ZMod q) iz];push_cast;ring
  rw [zj]
  simp_rw [yh]
  rw [sum_mul,sum_mul]
  simp_rw [mul_sum,← sum_add_distrib]
  conv_lhs=>rw [Q6]
  refine Qb rfl λ s hs↦ ?_
  have ef:=Qa.mp hs
  refine Qb rfl λ u hu↦ ?_
  have jd:=Qa.mp hu
  have zp:Mp < P:=Ql _ hP.pos
  have wl:s%P < P:=Ql _ hP.pos
  simp only [ZY]
  set a1:=if s=0 then q else s
  set c:=(r2*a1+q-w)%q
  set b:=(u+q-s)%q
  have u8:(b:ZMod P)=(u:ZMod P)-(s:ZMod P)+(if u < s then (q:ZMod P) else 0):=by
   by_cases h8:u < s
   ·
    rw [QZ h8]
    have u7:b=u+q-s:=Qd (by omega)
    rw [u7,d50 (by omega:s ≤ u+q)];push_cast;ring
   ·
    rw [Q3 h8,add_zero]
    have u7:b=u-s:=by
     dsimp only [b]
     rw [show u+q-s=(u-s)+q by omega,add_mod_right,Qd (by omega)]
    rw [u7,d50 (by omega:s ≤ u)]
  have zd:c%P < P:=Ql _ hP.pos
  have vk:12%P < P:=Ql _ hP.pos
  have tz:m12 < P:=Ql _ hP.pos
  have g9:invM12*c%P < P:=Ql _ hP.pos
  have az:Mp ≤ 2*a1+P:=by omega
  have ay:Mp ≤ 3*P-2*(s%P):=by omega
  have ax:2*(s%P) ≤ 3*P:=by omega
  have aw:12*(c%P) ≤ 12*P:=by omega
  have av:12%P ≤ (P-invM12*c%P)+6*(2*a1+P-Mp)+P:=by omega
  have jj:m12 ≤ (12*P-12*(c%P))+m6*(2*a1+P-Mp)+P:=by omega
  by_cases bn:c < R <;> by_cases ap:u < s
  ·
   simp only [bn,ap,↓reduceIte,u8,cast_add,cast_mul,cast_ofNat,yh,
    d50 av,d50 jj,d50 az,d50 ay,
    d50 ax,d50 aw,d50 g9.le,
    natCast_mod,natCast_self,k2,bq,xg,pg]
   field_simp [i2];ring
  ·
   simp only [bn,ap,↓reduceIte,u8,cast_zero,add_zero,cast_add,cast_mul,cast_ofNat,
    d50 av,d50 az,d50 ay,
    d50 ax,d50 g9.le,
    natCast_mod,natCast_self,k2,bq]
   ring
  ·
   simp only [bn,ap,↓reduceIte,u8,add_zero,cast_add,cast_mul,cast_ofNat,yh,
    d50 aw,d50 g9.le,
    natCast_mod,natCast_self,k2]
   field_simp [i2];ring
  ·
   simp only [bn,ap,↓reduceIte,u8,cast_zero,add_zero,cast_add,cast_mul,cast_ofNat,
    d50 g9.le,natCast_mod,natCast_self,k2]
   ring
 rw [cast_sum,Qb rfl hW]
 rw [Q6]
 have au:(∑    s∈Finset.range q,∑ w∈Finset.range q,∑ u∈Finset.range q,
   let a1:=if s=0 then q else s
   let c:=(r2*a1+q-w)%q
   let b:=(u+q-s)%q
   χ.toFun ((u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2) *
    (12*(q:ZMod P)⁻¹*(c:ZMod P)*((a1:ZMod P)-(b:ZMod P)) +
    if c < R then
     3*(2*(a1:ZMod P)-(q:ZMod P))*(2*(b:ZMod P)-(q:ZMod P)) +
     12*((a1:ZMod P)-(b:ZMod P))
    else 0)) =
   ∑ a∈Finset.range q,∑ b∈Finset.range q,∑ c∈Finset.range q,
    χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
     (12*(q:ZMod P)⁻¹*(c:ZMod P)*((a:ZMod P)+1-(b:ZMod P)) +
     if c < R then
      3*(2*((a:ZMod P)+1)-(q:ZMod P))*(2*(b:ZMod P)-(q:ZMod P)) +
      12*((a:ZMod P)+1-(b:ZMod P))
     else 0):=by
  refine QT      (λ   s _↦ (if s=0 then q else s)-1)
   (λ s hs↦ Qa.mpr (by have:=Qa.mp hs;split_ifs <;> omega))
   (λ s₁ wf s₂ we h↦ by
    have:=Qa.mp wf;have:=Qa.mp we
    by_cases h1:s₁=0 <;> by_cases h2:s₂=0 <;> simp [h1,h2] at h <;> omega)
   (λ a ha↦ by
    have n3:=Qa.mp ha
    refine ⟨(a+1)%q,Qa.mpr (Ql _ hq.pos),?_⟩
    by_cases hl:a+1=q
    · rw [hl,Nat.mod_self];simp;omega
    · rw [Qd (by omega:a+1 < q),Q3 (by omega)];omega)
   (λ   s hs↦ by
    have ef:=Qa.mp hs
    rw [Q6]
    set a:=(if s=0 then q else s)-1
    have n4:a+1=if s=0 then q else s:=by dsimp only [a];split_ifs <;> omega
    have eh:(a+1)%q=s:=by
     rw [n4];by_cases h0:s=0
     · subst h0;simp
     · rw [Q3 h0,Qd ef]
    refine QT (λ u _↦ (u+q-s)%q)
     (λ u _↦ Qa.mpr (Ql _ hq.pos))
     (λ u₁ dz u₂ vu h↦ by
      have h1:=Qa.mp dz;have h2:=Qa.mp vu
      have hz:((u₁+q-s:ℕ):ZMod q)=((u₂+q-s:ℕ):ZMod q):=by rw [← natCast_mod,← natCast_mod (u₂+q-s),h]
      rw [d50 (by omega:s ≤ u₁+q),d50 (by omega:s ≤ u₂+q)] at hz
      have je:(u₁:ZMod q)=(u₂:ZMod q):=by push_cast at hz;linear_combination hz
      have:=congrArg ZMod.val je
      rwa [val_natCast_of_lt h1,val_natCast_of_lt h2] at this)
     (λ   b hb↦ by
      have j0:=Qa.mp hb
      refine ⟨(s+b)%q,Qa.mpr (Ql _ hq.pos),?_⟩
      have hz:(((s+b)%q+q-s:ℕ):ZMod q)=(b:ZMod q):=by
       rw [d50 (by omega:s ≤ (s+b)%q+q),cast_add,natCast_mod,natCast_self]
       push_cast;ring
      have:=congrArg ZMod.val hz
      rwa [val_natCast,val_natCast_of_lt j0] at this)
     (λ   u hu↦ by
      have jd:=Qa.mp hu
      set b:=(u+q-s)%q
      have om:(u:ZMod q)=((a+b+1:ℕ):ZMod q):=by
       have qc:(b:ZMod q)=(u:ZMod q)-(s:ZMod q):=by
        dsimp only [b];rw [natCast_mod,d50 (by omega:s ≤ u+q),cast_add,natCast_self];ring
       have fz:((a+1:ℕ):ZMod q)=(s:ZMod q):=by rw [← eh,natCast_mod]
       push_cast at fz ⊢;rw [qc];linear_combination -fz
      refine QT (λ w _↦ (r2*(a+1)+q-w)%q)
       (λ w _↦ Qa.mpr (Ql _ hq.pos))
       (λ w₁ vt w₂ vs h↦ by
        have h1:=Qa.mp vt;have h2:=Qa.mp vs
        have hz:((r2*(a+1)+q-w₁:ℕ):ZMod q)=((r2*(a+1)+q-w₂:ℕ):ZMod q):=by rw [← natCast_mod,← natCast_mod (r2*(a+1)+q-w₂),h]
        rw [d50 (by omega:w₁ ≤ r2*(a+1)+q),d50 (by omega:w₂ ≤ r2*(a+1)+q)] at hz
        have ja:(w₁:ZMod q)=(w₂:ZMod q):=by push_cast at hz;linear_combination -hz
        have:=congrArg ZMod.val ja
        rwa [val_natCast_of_lt h1,val_natCast_of_lt h2] at this)
       (λ   c hc↦ by
        have zb:=Qa.mp hc
        refine ⟨(r2*(a+1)+q-c)%q,Qa.mpr (Ql _ hq.pos),?_⟩
        have hz:((r2*(a+1)+q-(r2*(a+1)+q-c)%q:ℕ):ZMod q)=(c:ZMod q):=by
         have cf:(r2*(a+1)+q-c)%q < q:=Ql _ hq.pos
         rw [d50 (by omega:(r2*(a+1)+q-c)%q ≤ r2*(a+1)+q),
          natCast_mod,d50 (by omega:c ≤ r2*(a+1)+q)]
         push_cast;ring
        have:=congrArg ZMod.val hz
        rwa [val_natCast,val_natCast_of_lt zb] at this)
       (λ   w hw↦ by
        have du:=Qa.mp hw
        rw [← n4]
        have fq:(((r2*(a+1)+q-w)%q:ℕ):ZMod q)=2*(r:ZMod q)*((a:ZMod q)+1)-(w:ZMod q):=by
         rw [natCast_mod,d50 (by omega:w ≤ r2*(a+1)+q),
          cast_add,cast_mul,natCast_self]
         simp only [r2,natCast_mod];push_cast;ring
        have bm:(u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2 =
          ((coneNormZ r a b (((r2*(a+1)+q-w)%q:ℕ):ℤ):ℤ):ZMod q):=by
         simp only [coneNormZ,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,
          Int.cast_ofNat,Int.cast_one,Int.cast_natCast]
         rw [om,fq];push_cast;ring
        rw [bm];push_cast;rfl)))
 rw [au]
 unfold sumDt d118 d119
 simp only [false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or]
 have a79:R ≤ q:=(Ql _ hq.pos).le
 have z6:∀       a b:ℕ,
   (∑ c∈Finset.range q,
    χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
     (12*(q:ZMod P)⁻¹*(c:ZMod P)*((a:ZMod P)+1-(b:ZMod P)) +
     if c < R then
      3*(2*((a:ZMod P)+1)-(q:ZMod P))*(2*(b:ZMod P)-(q:ZMod P)) +
      12*((a:ZMod P)+1-(b:ZMod P))
     else 0)) =
   3*(∑ c∈Finset.range R,χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
      ((2*((a:ZMod P)+1)-(q:ZMod P))*(2*(b:ZMod P)-(q:ZMod P)))) +
   12*(q:ZMod P)⁻¹*(∑ c∈Finset.range q,χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
      (((a:ZMod P)+1-(b:ZMod P))*(c:ZMod P))) +
   12*(∑ c∈Finset.range R,χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P))):=fun a b=>by
  have h1:(∑ c∈Finset.range q,
    χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
     (12*(q:ZMod P)⁻¹*(c:ZMod P)*((a:ZMod P)+1-(b:ZMod P)) +
     if c < R then
      3*(2*((a:ZMod P)+1)-(q:ZMod P))*(2*(b:ZMod P)-(q:ZMod P)) +
      12*((a:ZMod P)+1-(b:ZMod P))
     else 0)) =
    (∑ c∈Finset.range q,
     χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
      (12*(q:ZMod P)⁻¹*(c:ZMod P)*((a:ZMod P)+1-(b:ZMod P)))) +
    (∑ c∈Finset.range q,
     if c < R then
      χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
       (3*(2*((a:ZMod P)+1)-(q:ZMod P))*(2*(b:ZMod P)-(q:ZMod P)) +
       12*((a:ZMod P)+1-(b:ZMod P)))
     else 0):=by
   rw [← sum_add_distrib]
   exact Qb rfl λ c _↦ by split_ifs <;> ring
  have h2:(∑ c∈Finset.range q,
    if c < R then
     χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
      (3*(2*((a:ZMod P)+1)-(q:ZMod P))*(2*(b:ZMod P)-(q:ZMod P)) +
      12*((a:ZMod P)+1-(b:ZMod P)))
    else 0) =
    ∑ c∈Finset.range R,
     χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
      (3*(2*((a:ZMod P)+1)-(q:ZMod P))*(2*(b:ZMod P)-(q:ZMod P)) +
      12*((a:ZMod P)+1-(b:ZMod P))):=by
   conv_lhs=>arg 1;rw [show q=R+(q-R) by omega]
   rw [sum_range_add]
   conv_lhs=>arg 2;rw [Xg (λ c _↦ Q3 (by omega))]
   rw [add_zero]
   exact Qb rfl λ c hc↦ QZ (Qa.mp hc)
  rw [h1,h2]
  simp_rw [mul_sum]
  have cn:(∑ c∈Finset.range R,
    χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
     (3*(2*((a:ZMod P)+1)-(q:ZMod P))*(2*(b:ZMod P)-(q:ZMod P)) +
     12*((a:ZMod P)+1-(b:ZMod P)))) =
    (∑ c∈Finset.range R,3*(χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
     ((2*((a:ZMod P)+1)-(q:ZMod P))*(2*(b:ZMod P)-(q:ZMod P))))) +
    (∑ c∈Finset.range R,12*(χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)))):=by
   rw [← sum_add_distrib];exact Qb rfl λ c _↦ by ring
  have oy:(∑ c∈Finset.range q,
    χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
     (12*(q:ZMod P)⁻¹*(c:ZMod P)*((a:ZMod P)+1-(b:ZMod P)))) =
    ∑ c∈Finset.range q,12*(q:ZMod P)⁻¹ *
     (χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*(((a:ZMod P)+1-(b:ZMod P))*(c:ZMod P))) :=
   Qb rfl λ c _↦ by ring
  rw [cn,oy];ring
 simp_rw [z6,sum_add_distrib,← mul_sum]
 rfl
set_option maxHeartbeats 600000 in
private lemma d33 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (a5:Odd q) (f8:q ≤ 256) (t6:5 ≤ P) (j8:P < 65536) (b7:q≠P)
  (χ:d115 q P) (chiNat:ℕ→ ℕ)
  (e6:∀ x < q,(chiNat x:ZMod P)=χ.toFun (x:ZMod q))
  (r:ℕ) (i1:r < q) :
  let F0:=d108 P q λ u↦ chiNat ((u*u)%q)
  let Kr:=d108 P q λ z↦ chiNat (((z*z+2*r*z)%q+q-1)%q)
  let invM12:=(12*d123 (2*q) (P-2) P)%P
  let Mp:=(2*q)%P
  let r2:=(2*r)%q
  let m6:=(6*Mp)%P
  let m12:=(12*Mp)%P
  let R:=2*r
  ((∑ w∈Finset.range q,
    (d112 q r P chiNat F0 Kr invM12 Mp r2 m6 m12 R 0 w +
    d112 q r P chiNat F0 Kr invM12 Mp r2 m6 m12 R 1 w):ℕ):ZMod P) =
   3*sumDt χ true r+12*((2*q:ℕ):ZMod P)⁻¹*d118 χ true r+12*d119 χ true r:=by
 intro F0 Kr invM12 Mp r2 m6 m12 R
 have hq:q.Prime:=Fact.out
 have hP:P.Prime:=Fact.out
 have b5:=d42 (P:=P) (by omega)
 have i2:(q:ZMod P)≠0:=by
  intro h;have hd:=(natCast_eq_zero_iff q P).mp h
  rcases hq.eq_one_or_self_of_dvd P hd with h1 | a9
  · have:=hP.two_le;omega
  · exact b7 a9.symm
 have qz:((2*q:ℕ):ZMod P)≠0:=by push_cast;exact mul_ne_zero b5 i2
 have x8:=d94 f8 χ chiNat e6 r
 have xw:=d93 j8 (2*q) qz
 have k2:(invM12:ZMod P)=12*((2*q:ℕ):ZMod P)⁻¹:=by simp only [invM12,natCast_mod,cast_mul,cast_ofNat,xw]
 set M:=2*q
 have bq:(Mp:ZMod P)=(M:ZMod P):=by simp [Mp,M]
 have xg:(m6:ZMod P)=6*(M:ZMod P):=by simp [m6,bq]
 have pg:(m12:ZMod P)=12*(M:ZMod P):=by simp [m12,bq]
 have a25:(2:ZMod q)≠0:=by
  intro h;have hd:=(natCast_eq_zero_iff 2 q).mp (by simpa using h)
  rcases a5 with ⟨m,hm⟩;have:=Q4 (by decide) hd;have:=hq.two_le;omega
 have so:∀    (par:ℕ),par < 2→ ∀ w∈Finset.range q,
   ((d112 q r P chiNat F0 Kr invM12 Mp r2 m6 m12 R par w:ℕ):ZMod P) =
   ∑ s∈Finset.range M,∑ k∈Finset.range q,
    let u:=2*k+par
    let a1:=if s=0 then M else s
    let c0:=(r2*a1+q-w)%q
    let c:=if c0%2=par then c0 else c0+q
    let b:=(u+M-s)%M
    χ.toFun ((u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2) *
     (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a1:ZMod P)-(b:ZMod P)) +
     if c < R then
      3*(2*(a1:ZMod P)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
      12*((a1:ZMod P)-(b:ZMod P))
     else 0):=fun par a7 w hw=>by
  have du:=Qa.mp hw
  unfold d112
  dsimp only
  rw [natCast_mod,cast_add,cast_add,cast_add,cast_mul,cast_mul,
   natCast_mod,natCast_mod,natCast_mod,
   d4 _ 9 0 q (by omega),
   d4 _ 9 0 q (by omega),
   d4 _ 9 0 q (by omega),
   d5 _ _ 9 0 q (by omega)]
  have pw:((if (par==0)=true then
    d81 (λ k↦ chiNat (((2*k+par)*(2*k+par)+2*r*w%q*(2*k+par)+(q-w*w%q))%q) *
     (let a1:=if (2*k+1==0)=true then 2*q else 2*k+1
     let c0:=(r2*a1+q-w)%q
     let c:=if (c0%2==par)=true then c0 else c0+q
     let base:=12*P-12*(c%P)
     if c < R then base+m6*(2*(a1%P)+P-Mp)+P-m12 else base)) 9 0 q
    else 0:ℕ):ZMod P) =
    ∑ k∈Finset.range q,
     (chiNat (((2*k+par)*(2*k+par)+2*r*w%q*(2*k+par)+(q-w*w%q))%q):ZMod P) *
     (if par=0 then
      ((let a1:=if (2*k+1==0)=true then 2*q else 2*k+1
       let c0:=(r2*a1+q-w)%q
       let c:=if (c0%2==par)=true then c0 else c0+q
       let base:=12*P-12*(c%P)
       if c < R then base+m6*(2*(a1%P)+P-Mp)+P-m12 else base:ℕ):ZMod P)
     else 0):=by
   by_cases be:par=0
   · subst be;simp [d4 _ 9 0 q (by omega)]
   ·
    have o3:(par==0)=false:=QR be
    simp [be,o3]
  rw [pw]
  simp only [zero_add,cast_sum,cast_mul,cast_add]
  have yg:∀ k:ℕ,
    (chiNat (((2*k+par)*(2*k+par)+2*r*w%q*(2*k+par)+(q-w*w%q))%q):ZMod P) =
    χ.toFun (((2*k+par:ℕ):ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*((2*k+par:ℕ):ZMod q)-(w:ZMod q)^2):=fun k=>by
   rw [e6 _ (Ql _ hq.pos),natCast_mod]
   congr 1
   have iy:w*w%q ≤ q:=(Ql _ hq.pos).le
   simp only [cast_add,cast_mul,d50 iy,natCast_mod,natCast_self]
   push_cast;ring
  have zj:((if (w==0)=true then F0 else chiNat (w*w%q)*Kr%P:ℕ):ZMod P) =
    ∑ k∈Finset.range q,
     χ.toFun (((2*k+par:ℕ):ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*((2*k+par:ℕ):ZMod q)-(w:ZMod q)^2):=by
   have ed:(∑ k∈Finset.range q,
     χ.toFun (((2*k+par:ℕ):ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*((2*k+par:ℕ):ZMod q)-(w:ZMod q)^2)) =
     quadF χ (r:ZMod q) (w:ZMod q):=by
    have o2:Function.Bijective (λ x:ZMod q↦ 2*x+(par:ZMod q)) :=
     ((ZZ (par:ZMod q)).comp (mul_right_injective₀ a25)).bijective_of_finite
    unfold quadF
    rw [← (QP (Equiv.ofBijective _ o2) (λ u↦ χ.toFun (u^2+2*(r:ZMod q)*(w:ZMod q)*u-(w:ZMod q)^2))),
     ← d31]
    exact Qb rfl λ k _↦ by simp only [Equiv.ofBijective_apply];congr 1;push_cast;ring
   rw [ed]
   by_cases h0:w=0
   · subst h0;simp [F0,x8.1]
   ·
    have o3:(w==0)=false:=QR h0
    simp only [o3,false_eq_true,↓reduceIte,natCast_mod,cast_mul]
    dsimp only [Kr];rw [x8.2,e6 _ (Ql _ hq.pos),natCast_mod]
    have iz:(w:ZMod q)≠0:=by
     intro h;have hd:=(natCast_eq_zero_iff w q).mp h
     have:=Q4 (by omega) hd;omega
    rw [d73 χ (r:ZMod q) (w:ZMod q) iz];push_cast;ring
  have mu:∀ (n:ℕ) (F:ℕ→ ZMod P),(∑ s∈Finset.range (2*n),F s)=∑ j∈Finset.range n,(F (2*j)+F (2*j+1)):=by
   intro n F
   induction n with
   | zero=>simp
   | succ m ih =>
    rw [show 2*(m+1)=(2*m+1)+1 by ring,sum_range_succ,sum_range_succ,
     sum_range_succ,ih];ring
  rw [zj]
  simp_rw [yg]
  conv_rhs=>rw [Q6]
  have cu:∀        k∈Finset.range q,
    (∑ s∈Finset.range M,
     let u:=2*k+par
     let a1:=if s=0 then M else s
     let c0:=(r2*a1+q-w)%q
     let c:=if c0%2=par then c0 else c0+q
     let b:=(u+M-s)%M
     χ.toFun ((u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2) *
      (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a1:ZMod P)-(b:ZMod P)) +
      if c < R then
       3*(2*(a1:ZMod P)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
       12*((a1:ZMod P)-(b:ZMod P))
      else 0)) =
    ∑ j∈Finset.range q,
     ((let u:=2*k+par
      let a1:=if 2*j=0 then M else 2*j
      let c0:=(r2*a1+q-w)%q
      let c:=if c0%2=par then c0 else c0+q
      let b:=(u+M-2*j)%M
      χ.toFun ((u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2) *
       (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a1:ZMod P)-(b:ZMod P)) +
       if c < R then
        3*(2*(a1:ZMod P)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
        12*((a1:ZMod P)-(b:ZMod P))
       else 0)) +
     (let u:=2*k+par
      let a1:=if 2*j+1=0 then M else 2*j+1
      let c0:=(r2*a1+q-w)%q
      let c:=if c0%2=par then c0 else c0+q
      let b:=(u+M-(2*j+1))%M
      χ.toFun ((u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2) *
       (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a1:ZMod P)-(b:ZMod P)) +
       if c < R then
        3*(2*(a1:ZMod P)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
        12*((a1:ZMod P)-(b:ZMod P))
       else 0))):=fun k _=>mu q _
  simp only [cast_add,cast_mul] at cu
  conv_rhs=>rw [Qb rfl cu]
  have yu:(∑ k∈Finset.range q,
    χ.toFun (((2*k+par:ℕ):ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*((2*k+par:ℕ):ZMod q)-(w:ZMod q)^2) *
    (if par=0 then
     ((let a1:=if (2*k+1==0)=true then 2*q else 2*k+1
      let c0:=(r2*a1+q-w)%q
      let c:=if (c0%2==par)=true then c0 else c0+q
      let base:=12*P-12*(c%P)
      if c < R then base+m6*(2*(a1%P)+P-Mp)+P-m12 else base:ℕ):ZMod P)
    else 0)) =
    ∑ k∈Finset.range q,∑ j∈Finset.range q,
     if j=k ∧ par=0 then
      χ.toFun (((2*k+par:ℕ):ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*((2*k+par:ℕ):ZMod q)-(w:ZMod q)^2) *
      ((let a1:=if (2*j+1==0)=true then 2*q else 2*j+1
       let c0:=(r2*a1+q-w)%q
       let c:=if (c0%2==par)=true then c0 else c0+q
       let base:=12*P-12*(c%P)
       if c < R then base+m6*(2*(a1%P)+P-Mp)+P-m12 else base:ℕ):ZMod P)
     else 0:=by
   refine Qb rfl λ k hk↦ ?_
   rw [Zk k]
   · by_cases be:par=0 <;> simp [be]
   · intro j _ e5;simp [e5]
   · intro rv;exact absurd hk rv
  rw [yu,sum_mul,sum_mul]
  simp_rw [mul_sum]
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine Qb rfl λ k hk↦ ?_
  have aa:=Qa.mp hk
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine Qb rfl λ j hj↦ ?_
  have xt:=Qa.mp hj
  have mq:∀ (s:ℕ),s < M →
    let u:=2*k+par
    let a1:=if s=0 then M else s
    let c0:=(r2*a1+q-w)%q
    let c:=if c0%2=par then c0 else c0+q
    let b:=(u+M-s)%M
    let a96:ℕ :=
     let base:=invM12*c*(a1+s)
     if c < R then base+3*(2*(a1%P)+P-Mp)*(3*P-2*(s%P)-Mp)+12*(a1+s) else base
    let a95:ℕ :=
     let base:=P-invM12*c%P
     if c < R then base+6*(2*(a1%P)+P-Mp)+P-12%P else base
    let gNat:ℕ :=
     let base:=12*P-12*(c%P)
     if c < R then base+m6*(2*(a1%P)+P-Mp)+P-m12 else base
    (a96:ZMod P)+(u:ZMod P)*(a95:ZMod P)+(if u < s then (gNat:ZMod P) else 0) =
    12*(M:ZMod P)⁻¹*(c:ZMod P)*((a1:ZMod P)-(b:ZMod P)) +
     if c < R then
      3*(2*(a1:ZMod P)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
      12*((a1:ZMod P)-(b:ZMod P))
     else 0:=fun s ef=>by
   dsimp only
   set u:=2*k+par
   have jd:u < M:=by omega
   set a1:=if s=0 then M else s
   set c0:=(r2*a1+q-w)%q
   set c:=if c0%2=par then c0 else c0+q
   set b:=(u+M-s)%M
   have u8:(b:ZMod P)=(u:ZMod P)-(s:ZMod P)+(if u < s then (M:ZMod P) else 0):=by
    by_cases h8:u < s
    ·
     rw [QZ h8]
     have u7:b=u+M-s:=Qd (by omega)
     rw [u7,d50 (by omega:s ≤ u+M)];push_cast;ring
    ·
     rw [Q3 h8,add_zero]
     have u7:b=u-s:=by
      dsimp only [b]
      rw [show u+M-s=(u-s)+M by omega,add_mod_right,Qd (by omega)]
     rw [u7,d50 (by omega:s ≤ u)]
   have zp:Mp < P:=Ql _ hP.pos
   have wl:s%P < P:=Ql _ hP.pos
   have zd:c%P < P:=Ql _ hP.pos
   have vk:12%P < P:=Ql _ hP.pos
   have tz:m12 < P:=Ql _ hP.pos
   have g9:invM12*c%P < P:=Ql _ hP.pos
   have az:Mp ≤ 2*(a1%P)+P:=by omega
   have ay:Mp ≤ 3*P-2*(s%P):=by omega
   have ax:2*(s%P) ≤ 3*P:=by omega
   have aw:12*(c%P) ≤ 12*P:=by omega
   have av:12%P ≤ (P-invM12*c%P)+6*(2*(a1%P)+P-Mp)+P:=by omega
   have jj:m12 ≤ (12*P-12*(c%P))+m6*(2*(a1%P)+P-Mp)+P:=by omega
   by_cases bn:c < R <;> by_cases ap:u < s
   ·
    simp only [bn,ap,↓reduceIte,u8,cast_add,cast_mul,cast_ofNat,
     d50 av,d50 jj,d50 az,d50 ay,
     d50 ax,d50 aw,d50 g9.le,
     natCast_mod,natCast_self,k2,bq,xg,pg]
    field_simp [qz];ring
   ·
    simp only [bn,ap,↓reduceIte,u8,add_zero,cast_add,cast_mul,cast_ofNat,
     d50 av,d50 az,d50 ay,
     d50 ax,d50 g9.le,
     natCast_mod,natCast_self,k2,bq]
    ring
   ·
    simp only [bn,ap,↓reduceIte,u8,add_zero,cast_add,cast_mul,cast_ofNat,
     d50 aw,d50 g9.le,
     natCast_mod,natCast_self,k2]
    field_simp [qz];ring
   ·
    simp only [bn,ap,↓reduceIte,u8,add_zero,cast_add,cast_mul,
     d50 g9.le,natCast_mod,natCast_self,k2]
    ring
  have wz:=mq (2*j) (by omega)
  have wy:=mq (2*j+1) (by omega)
  have xn:(2*k+par < 2*j) ↔ (k < j):=by omega
  have cf:(2*k+par < 2*j+1) ↔ (k < j ∨ (j=k ∧ par=0)):=by omega
  have uq:∀ n:ℕ,((n==0)=true) ↔ n=0:=fun n=>ZY
  have pb:∀ n:ℕ,((n%2==par)=true) ↔ n%2=par:=fun n=>ZY
  simp only [uq,pb] at wz wy ⊢
  rw [← wz,← wy]
  by_cases gy:k < j
  ·
   have hjk:¬(j=k ∧ par=0):=by omega
   simp only [gy,hjk,xn.mpr gy,cf.mpr (Or.inl gy),↓reduceIte,
    cast_add,cast_mul,yg,add_zero]
   ring
  ·
   have v9:¬(2*k+par < 2*j):=mt xn.mp gy
   by_cases u5:j=k ∧ par=0
   ·
    have a39:2*k+par < 2*j+1:=cf.mpr (Or.inr u5)
    rw [Q3 gy,QZ u5,Q3 v9,QZ a39]
    simp only [cast_add,cast_mul,cast_zero,add_zero]
    ring
   ·
    have hn1:¬(2*k+par < 2*j+1):=by rw [cf];tauto
    simp only [gy,v9,u5,hn1,↓reduceIte,
     cast_add,cast_mul,cast_zero,add_zero]
    ring
 rw [cast_sum]
 have wj:(∑ w∈Finset.range q,
   ((d112 q r P chiNat F0 Kr invM12 Mp r2 m6 m12 R 0 w +
    d112 q r P chiNat F0 Kr invM12 Mp r2 m6 m12 R 1 w:ℕ):ZMod P)) =
   ∑ par∈Finset.range 2,∑ w∈Finset.range q,∑ s∈Finset.range M,∑ k∈Finset.range q,
    let u:=2*k+par
    let a1:=if s=0 then M else s
    let c0:=(r2*a1+q-w)%q
    let c:=if c0%2=par then c0 else c0+q
    let b:=(u+M-s)%M
    χ.toFun ((u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2) *
     (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a1:ZMod P)-(b:ZMod P)) +
     if c < R then
      3*(2*(a1:ZMod P)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
      12*((a1:ZMod P)-(b:ZMod P))
     else 0):=by
  rw [sum_range_succ,Finset.sum_range_one,← sum_add_distrib]
  refine Qb rfl λ w hw↦ ?_
  rw [cast_add,so 0 (by decide) w hw,so 1 (by decide) w hw]
 rw [wj]
 have wp:(∑     par∈Finset.range 2,∑ w∈Finset.range q,∑ s∈Finset.range M,∑ k∈Finset.range q,
   let u:=2*k+par
   let a1:=if s=0 then M else s
   let c0:=(r2*a1+q-w)%q
   let c:=if c0%2=par then c0 else c0+q
   let b:=(u+M-s)%M
   χ.toFun ((u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2) *
    (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a1:ZMod P)-(b:ZMod P)) +
    if c < R then
     3*(2*(a1:ZMod P)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
     12*((a1:ZMod P)-(b:ZMod P))
    else 0)) =
   ∑ a∈Finset.range M,∑ b∈Finset.range M,∑ c∈Finset.range M,
    if (a+b+1+c)%2=0 then
     χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
      (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a:ZMod P)+1-(b:ZMod P)) +
      if c < R then
       3*(2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
       12*((a:ZMod P)+1-(b:ZMod P))
      else 0)
    else 0:=by
  have b22:∀ par:ℕ,
    (∑ w∈Finset.range q,∑ s∈Finset.range M,∑ k∈Finset.range q,
     let u:=2*k+par
     let a1:=if s=0 then M else s
     let c0:=(r2*a1+q-w)%q
     let c:=if c0%2=par then c0 else c0+q
     let b:=(u+M-s)%M
     χ.toFun ((u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2) *
      (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a1:ZMod P)-(b:ZMod P)) +
      if c < R then
       3*(2*(a1:ZMod P)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
       12*((a1:ZMod P)-(b:ZMod P))
      else 0)) =
    ∑ s∈Finset.range M,∑ k∈Finset.range q,∑ w∈Finset.range q,
     let u:=2*k+par
     let a1:=if s=0 then M else s
     let c0:=(r2*a1+q-w)%q
     let c:=if c0%2=par then c0 else c0+q
     let b:=(u+M-s)%M
     χ.toFun ((u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2) *
      (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a1:ZMod P)-(b:ZMod P)) +
      if c < R then
       3*(2*(a1:ZMod P)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
       12*((a1:ZMod P)-(b:ZMod P))
      else 0):=fun par=>by
   rw [Q6]
   exact Qb rfl λ s _↦ Q6
  simp_rw [b22]
  rw [Q6]
  have a8:0 < M:=mul_pos two_pos hq.pos
  refine QT      (λ   s _↦ (if s=0 then M else s)-1)
   (λ s hs↦ Qa.mpr (by have:=Qa.mp hs;split_ifs <;> omega))
   (λ s₁ wf s₂ we h↦ by
    have:=Qa.mp wf;have:=Qa.mp we
    by_cases h1:s₁=0 <;> by_cases h2:s₂=0 <;> simp [h1,h2] at h <;> omega)
   (λ a ha↦ by
    have n3:=Qa.mp ha
    refine ⟨(a+1)%M,Qa.mpr (Ql _ a8),?_⟩
    by_cases hl:a+1=M
    · rw [hl,Nat.mod_self];simp;omega
    · rw [Qd (by omega:a+1 < M),Q3 (by omega)];omega)
   (λ   s hs↦ by
    have ef:=Qa.mp hs
    set a:=(if s=0 then M else s)-1
    have n4:a+1=if s=0 then M else s:=by dsimp only [a];split_ifs <;> omega
    have eh:(a+1)%M=s:=by
     rw [n4];by_cases h0:s=0
     · subst h0;simp
     · rw [Q3 h0,Qd ef]
    have oo:∀ (n:ℕ) (F:ℕ→ ZMod P),(∑ par∈Finset.range 2,∑ k∈Finset.range n,F (2*k+par)) =
      ∑ u∈Finset.range (2*n),F u:=by
     intro n F
     rw [sum_range_succ,Finset.sum_range_one,← sum_add_distrib]
     symm
     induction n with
     | zero=>simp
     | succ m ih =>
      rw [show 2*(m+1)=(2*m+1)+1 by ring,sum_range_succ,sum_range_succ,
       sum_range_succ,ih];ring
    let Fu (u:ℕ):ZMod P:=∑ w∈Finset.range q,
     let a1:=if s=0 then M else s
     let c0:=(r2*a1+q-w)%q
     let c:=if c0%2=u%2 then c0 else c0+q
     let b:=(u+M-s)%M
     χ.toFun ((u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2) *
      (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a1:ZMod P)-(b:ZMod P)) +
      if c < R then
       3*(2*(a1:ZMod P)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
       12*((a1:ZMod P)-(b:ZMod P))
      else 0)
    have r8:∀ par∈Finset.range 2,∀ k∈Finset.range q,
      (∑ w∈Finset.range q,
       let u:=2*k+par
       let a1:=if s=0 then M else s
       let c0:=(r2*a1+q-w)%q
       let c:=if c0%2=par then c0 else c0+q
       let b:=(u+M-s)%M
       χ.toFun ((u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2) *
        (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a1:ZMod P)-(b:ZMod P)) +
        if c < R then
         3*(2*(a1:ZMod P)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
         12*((a1:ZMod P)-(b:ZMod P))
        else 0))=Fu (2*k+par):=fun par a7 k _=>by
     have m5:=Qa.mp a7
     have p4:(2*k+par)%2=par:=by omega
     simp only [Fu,p4]
    rw [Qb rfl λ par a7↦ Qb rfl λ k hk↦ r8 par a7 k hk,
     oo q Fu]
    dsimp only [Fu]
    refine QT (λ u _↦ (u+M-s)%M)
     (λ u _↦ Qa.mpr (Ql _ a8))
     (λ u₁ dz u₂ vu h↦ by
      have h1:=Qa.mp dz;have h2:=Qa.mp vu
      have hz:((u₁+M-s:ℕ):ZMod M)=((u₂+M-s:ℕ):ZMod M):=by rw [← natCast_mod,← natCast_mod (u₂+M-s),h]
      rw [d50 (by omega:s ≤ u₁+M),d50 (by omega:s ≤ u₂+M)] at hz
      have je:(u₁:ZMod M)=(u₂:ZMod M):=by push_cast at hz;linear_combination hz
      have:=congrArg ZMod.val je
      rwa [val_natCast_of_lt h1,val_natCast_of_lt h2] at this)
     (λ   b hb↦ by
      have j0:=Qa.mp hb
      refine ⟨(s+b)%M,Qa.mpr (Ql _ a8),?_⟩
      have hz:(((s+b)%M+M-s:ℕ):ZMod M)=(b:ZMod M):=by
       rw [d50 (by omega:s ≤ (s+b)%M+M),cast_add,natCast_mod,natCast_self]
       push_cast;ring
      have:=congrArg ZMod.val hz
      rwa [val_natCast,val_natCast_of_lt j0] at this)
     (λ   u hu↦ by
      have jd:=Qa.mp hu
      set b:=(u+M-s)%M
      have o0:(M:ZMod q)=0:=by simp [M]
      have om:(u:ZMod q)=((a+b+1:ℕ):ZMod q):=by
       have b65:(b:ZMod M)=(u:ZMod M)-(s:ZMod M):=by
        dsimp only [b];rw [natCast_mod,d50 (by omega:s ≤ u+M),cast_add,natCast_self];ring
       have qc:(b:ZMod q)=(u:ZMod q)-(s:ZMod q):=by
        have hc:=congrArg (ZMod.castHom (dvd_mul_left q 2) (ZMod q)) b65
        simpa [M] using hc
       have fz:((a+1:ℕ):ZMod q)=(s:ZMod q):=by
        have b67:((a+1:ℕ):ZMod M)=(s:ZMod M):=by rw [← eh,natCast_mod]
        have hc:=congrArg (ZMod.castHom (dvd_mul_left q 2) (ZMod q)) b67
        simpa [M] using hc
       push_cast at fz ⊢;rw [qc];linear_combination -fz
      have c08:u%2=(a+b+1)%2:=by
       have c58:b%2=(u+s)%2:=by
        by_cases h8:u < s
        ·
         have:b=u+2*q-s:=Qd (by omega)
         rw [this];omega
        ·
         have:b=u-s:=by
          dsimp only [b]
          rw [show u+M-s=(u-s)+M by omega,add_mod_right,Qd (by omega)]
         rw [this];omega
       have c17:(a+1)%2=s%2:=by
        rw [n4];by_cases h0:s=0
        · subst h0;simp [M]
        · rw [Q3 h0]
       omega
      have c20:q%2=1:=by rcases a5 with ⟨m,hm⟩;omega
      have nq:(∑ c∈Finset.range M,
        if (a+b+1+c)%2=0 then
         χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
          (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a:ZMod P)+1-(b:ZMod P)) +
          if c < R then
           3*(2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
           12*((a:ZMod P)+1-(b:ZMod P))
          else 0)
        else 0) =
        ∑ c∈(Finset.range M).filter (λ c↦ c%2=u%2),
         χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
          (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a:ZMod P)+1-(b:ZMod P)) +
          if c < R then
           3*(2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
           12*((a:ZMod P)+1-(b:ZMod P))
          else 0):=by
       rw [sum_filter]
       refine Qb rfl λ c _↦ ?_
       have fc:((a+b+1+c)%2=0) ↔ (c%2=u%2):=by omega
       by_cases h:c%2=u%2
       · rw [QZ (fc.mpr h),QZ h]
       · rw [Q3 (mt fc.mp h),Q3 h]
      rw [nq]
      refine QT
       (λ w _ ↦
        let c0:=(r2*(a+1)+q-w)%q
        if c0%2=u%2 then c0 else c0+q)
       (λ w _↦ by
        dsimp only
        have e01:(r2*(a+1)+q-w)%q < q:=Ql _ hq.pos
        rw [XM,Qa]
        split_ifs with h <;> constructor <;> omega)
       (λ   w₁ vt w₂ vs h↦ by
        dsimp only at h
        have h1:=Qa.mp vt;have h2:=Qa.mp vs
        have jv:(r2*(a+1)+q-w₁)%q=(r2*(a+1)+q-w₂)%q:=by
         have da:=Ql (r2*(a+1)+q-w₁) hq.pos
         have fr:=Ql (r2*(a+1)+q-w₂) hq.pos
         have:=congrArg (·%q) h
         split_ifs at this <;> simp [add_mod_right,Qd da,Qd fr] at this <;> exact this
        have hz:((r2*(a+1)+q-w₁:ℕ):ZMod q)=((r2*(a+1)+q-w₂:ℕ):ZMod q):=by rw [← natCast_mod,← natCast_mod (r2*(a+1)+q-w₂),jv]
        rw [d50 (by omega:w₁ ≤ r2*(a+1)+q),d50 (by omega:w₂ ≤ r2*(a+1)+q)] at hz
        have ja:(w₁:ZMod q)=(w₂:ZMod q):=by push_cast at hz;linear_combination -hz
        have:=congrArg ZMod.val ja
        rwa [val_natCast_of_lt h1,val_natCast_of_lt h2] at this)
       (λ   c hc↦ by
        rw [XM,Qa] at hc
        have zb:c < M:=hc.1
        have kk:c%2=u%2:=hc.2
        refine ⟨(r2*(a+1)+q-c%q)%q,Qa.mpr (Ql _ hq.pos),?_⟩
        dsimp only
        have nr:(r2*(a+1)+q-(r2*(a+1)+q-c%q)%q)%q=c%q:=by
         have cf:(r2*(a+1)+q-c%q)%q < q:=Ql _ hq.pos
         have xm:c%q < q:=Ql _ hq.pos
         have hz:((r2*(a+1)+q-(r2*(a+1)+q-c%q)%q:ℕ):ZMod q)=((c%q:ℕ):ZMod q):=by
          rw [d50 (by omega:(r2*(a+1)+q-c%q)%q ≤ r2*(a+1)+q),
           natCast_mod,d50 (by omega:c%q ≤ r2*(a+1)+q)]
          push_cast;ring
         have:=congrArg ZMod.val hz
         rwa [val_natCast,val_natCast_of_lt xm] at this
        rw [nr]
        by_cases hcq:c < q
        · rw [Qd hcq,QZ kk]
        ·
         have p4:c%q=c-q:=by
          have yz:c=(c-q)+q:=by omega
          conv_lhs=>rw [yz]
          rw [add_mod_right,Qd (by omega:c-q < q)]
         rw [p4,Q3 (by omega)];omega)
       (λ   w hw↦ by
        have du:=Qa.mp hw
        rw [← n4]
        set c0:=(r2*(a+1)+q-w)%q
        set c:=if c0%2=u%2 then c0 else c0+q
        have fq:(c:ZMod q)=2*(r:ZMod q)*((a:ZMod q)+1)-(w:ZMod q):=by
         have sm:(c0:ZMod q)=2*(r:ZMod q)*((a:ZMod q)+1)-(w:ZMod q):=by
          dsimp only [c0]
          rw [natCast_mod,d50 (by omega:w ≤ r2*(a+1)+q),
           cast_add,cast_mul,natCast_self]
          simp only [r2,natCast_mod];push_cast;ring
         dsimp only [c];split_ifs
         · exact sm
         · rw [cast_add,natCast_self,add_zero];exact sm
        have bm:(u:ZMod q)^2+2*(r:ZMod q)*(w:ZMod q)*(u:ZMod q)-(w:ZMod q)^2 =
          ((coneNormZ r a b c:ℤ):ZMod q):=by
         simp only [coneNormZ,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,
          Int.cast_ofNat,Int.cast_one,Int.cast_natCast]
         rw [om,fq];push_cast;ring
        rw [bm];push_cast;rfl)))
 rw [wp]
 unfold sumDt d118 d119
 simp only [↓reduceIte,Bool.not_true,Bool.false_or]
 have a79:R ≤ M:=by omega
 have z6:∀       a b:ℕ,
   (∑ c∈Finset.range M,
    if (a+b+1+c)%2=0 then
     χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
      (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a:ZMod P)+1-(b:ZMod P)) +
      if c < R then
       3*(2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
       12*((a:ZMod P)+1-(b:ZMod P))
      else 0)
    else 0) =
   3*(∑ c∈Finset.range R,
    if ((a+b+1+c)%2==0)=true then
     χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
      ((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)))
    else 0) +
   12*(M:ZMod P)⁻¹*(∑ c∈Finset.range M,
    if ((a+b+1+c)%2==0)=true then
     χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*(((a:ZMod P)+1-(b:ZMod P))*(c:ZMod P))
    else 0) +
   12*(∑ c∈Finset.range R,
    if ((a+b+1+c)%2==0)=true then
     χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P))
    else 0):=fun a b=>by
  have h1:(∑ c∈Finset.range M,
    if (a+b+1+c)%2=0 then
     χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
      (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a:ZMod P)+1-(b:ZMod P)) +
      if c < R then
       3*(2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
       12*((a:ZMod P)+1-(b:ZMod P))
      else 0)
    else 0) =
    (∑ c∈Finset.range M,
     if (a+b+1+c)%2=0 then
      χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
       (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a:ZMod P)+1-(b:ZMod P)))
     else 0) +
    (∑ c∈Finset.range M,
     if c < R then
      (if (a+b+1+c)%2=0 then
       χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
        (3*(2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
        12*((a:ZMod P)+1-(b:ZMod P)))
      else 0)
     else 0):=by
   rw [← sum_add_distrib]
   exact Qb rfl λ c _↦ by split_ifs <;> ring
  have h2:(∑ c∈Finset.range M,
    if c < R then
     (if (a+b+1+c)%2=0 then
      χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
       (3*(2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
       12*((a:ZMod P)+1-(b:ZMod P)))
     else 0)
    else 0) =
    ∑ c∈Finset.range R,
     if (a+b+1+c)%2=0 then
      χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
       (3*(2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
       12*((a:ZMod P)+1-(b:ZMod P)))
     else 0:=by
   conv_lhs=>arg 1;rw [show M=R+(M-R) by omega]
   rw [sum_range_add]
   conv_lhs=>arg 2;rw [Xg (λ c _↦ Q3 (by omega))]
   rw [add_zero]
   exact Qb rfl λ c hc↦ QZ (Qa.mp hc)
  rw [h1,h2]
  simp_rw [mul_sum,ZY]
  have cn:(∑ c∈Finset.range R,
    if (a+b+1+c)%2=0 then
     χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
      (3*(2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P)) +
      12*((a:ZMod P)+1-(b:ZMod P)))
    else 0) =
    (∑ c∈Finset.range R,3*(if (a+b+1+c)%2=0 then
     χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
      ((2*((a:ZMod P)+1)-(M:ZMod P))*(2*(b:ZMod P)-(M:ZMod P))) else 0)) +
    (∑ c∈Finset.range R,12*(if (a+b+1+c)%2=0 then
     χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*((a:ZMod P)+1-(b:ZMod P)) else 0)):=by
   rw [← sum_add_distrib];exact Qb rfl λ c _↦ by split_ifs <;> ring
  have b73:(∑ c∈Finset.range M,
    if (a+b+1+c)%2=0 then
     χ.toFun ((coneNormZ r a b c:ℤ):ZMod q) *
      (12*(M:ZMod P)⁻¹*(c:ZMod P)*((a:ZMod P)+1-(b:ZMod P)))
    else 0) =
    ∑ c∈Finset.range M,12*(M:ZMod P)⁻¹*(if (a+b+1+c)%2=0 then
     χ.toFun ((coneNormZ r a b c:ℤ):ZMod q)*(((a:ZMod P)+1-(b:ZMod P))*(c:ZMod P)) else 0) :=
   Qb rfl λ c _↦ by split_ifs <;> ring
  rw [cn,b73];ring
 simp_rw [z6,sum_add_distrib,← mul_sum]
 rfl
theorem d85 {q P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (a5:Odd q) (f8:q ≤ 256) (t6:5 ≤ P) (j8:P < 65536) (b7:q≠P)
  (χ:d115 q P) (chiNat:ℕ→ ℕ)
  (e6:∀ x < q,(chiNat x:ZMod P)=χ.toFun (x:ZMod q))
  (r:ℕ) (i1:r < q) :
  ((d125 q r P chiNat:ℕ):ZMod P)=4*χ.toFun 2*d122 χ false r+d122 χ true r:=by
 have hq:q.Prime:=Fact.out
 have hP:P.Prime:=Fact.out
 have x1:2 < q:=by rcases a5 with ⟨m,hm⟩;have:=hq.two_le;omega
 have b5:=d42 (P:=P) (by omega)
 have i2:(q:ZMod P)≠0:=by
  intro h;have hd:=(natCast_eq_zero_iff q P).mp h
  rcases hq.eq_one_or_self_of_dvd P hd with h1 | a9
  · have:=hP.two_le;omega
  · exact b7 a9.symm
 have bh:=d93 j8 q i2
 have b80:=d48 a5 f8 (by omega) χ chiNat e6 r
 have b79:=d10 a5 χ r
 have hP1:=d32 f8 t6 j8 b7 χ chiNat e6 r
 have c7:=d33 a5 f8 t6 j8 b7 χ chiNat e6 r i1
 have b20:((d113 q r P chiNat 0 q:ℕ):ZMod P) =
   4*χ.toFun 2*(3*sumDt χ false r+12*(q:ZMod P)⁻¹*d118 χ false r+12*d119 χ false r) +
   (3*sumDt χ true r+12*((2*q:ℕ):ZMod P)⁻¹*d118 χ true r+12*d119 χ true r):=by
  unfold d113
  dsimp only
  rw [natCast_mod,d4 _ 9 0 q (by omega),cast_sum]
  simp only [zero_add,natCast_mod,cast_add,cast_mul,cast_ofNat,e6 2 x1]
  set F0:=d108 P q λ u↦ chiNat ((u*u)%q)
  set Kr:=d108 P q λ z↦ chiNat (((z*z+2*r*z)%q+q-1)%q)
  set invM12_1:=(12*d123 q (P-2) P)%P
  set invM12_2:=(12*d123 (2*q) (P-2) P)%P
  set Mp1:=q%P
  set Mp2:=(2*q)%P
  set r2:=(2*r)%q
  set m6_1:=(6*Mp1)%P
  set m12_1:=(12*Mp1)%P
  set m6_2:=(6*Mp2)%P
  set m12_2:=(12*Mp2)%P
  set R1:=(2*r)%q
  set R2:=2*r
  have r5:(∑ w∈Finset.range q,
    (4*χ.toFun 2*((d111 q r P chiNat F0 Kr invM12_1 Mp1 r2 m6_1 m12_1 R1 w:ℕ):ZMod P) +
    ((d112 q r P chiNat F0 Kr invM12_2 Mp2 r2 m6_2 m12_2 R2 0 w:ℕ):ZMod P) +
    ((d112 q r P chiNat F0 Kr invM12_2 Mp2 r2 m6_2 m12_2 R2 1 w:ℕ):ZMod P))) =
    4*χ.toFun 2*((∑ w∈Finset.range q,d111 q r P chiNat F0 Kr invM12_1 Mp1 r2 m6_1 m12_1 R1 w:ℕ):ZMod P) +
    ((∑ w∈Finset.range q,
     (d112 q r P chiNat F0 Kr invM12_2 Mp2 r2 m6_2 m12_2 R2 0 w +
     d112 q r P chiNat F0 Kr invM12_2 Mp2 r2 m6_2 m12_2 R2 1 w):ℕ):ZMod P):=by
   simp only [cast_sum,cast_add,mul_sum,← sum_add_distrib]
   exact Qb rfl λ w _↦ by ring
  rw [r5,hP1,c7];push_cast;rfl
 unfold d125
 dsimp only
 have xq:3*(2*r%q%P)%P*d123 q (P-2) P%P*d92 q r P chiNat%P ≤ P :=
  (Ql _ hP.pos).le
 have xp:6*(2*r%P)%P*d123 q (P-2) P%P*d92 q r P chiNat%P ≤ P :=
  (Ql _ hP.pos).le
 simp only [natCast_mod,cast_add,cast_mul,cast_ofNat,b20]
 rw [d50 xq,d50 xp]
 simp only [natCast_mod,natCast_self,cast_mul,cast_ofNat,bh,b80,e6 2 x1]
 unfold d122
 simp only [false_eq_true,↓reduceIte,b79,cast_mul,cast_ofNat]
 field_simp [b5,i2]
 ring
lemma d54 {q d:ℕ} [Fact q.Prime] (g:ZMod q)
  (fe:g≠0) (yc:∀ k:Fin (q-2),g^(k.val+1)≠1)
  (expTable:ℕ→ ℕ) (h1:expTable 1%d=0)
  (m4:∀ a:ZMod q,a≠0→ expTable (g*a).val%d=(expTable a.val+1)%d) :
  ∀ a b:ZMod q,a≠0→ b≠0 →
   expTable (a*b).val%d=(expTable a.val+expTable b.val)%d:=by
 have hq:q.Prime:=Fact.out
 have x1:2 ≤ q:=hq.two_le
 let ug:(ZMod q)ˣ:=Units.mk0 g fe
 let φ:Fin (q-1)→ (ZMod q)ˣ:=fun k=>ug^k.val
 have pn:Function.Injective φ:=by
  intro i j hij
  by_contra e5
  have h8:i.val < j.val ∨ j.val < i.val:=Nat.lt_or_gt.mp (Fin.val_ne_of_ne e5)
  have rk:∀ a b:Fin (q-1),a.val < b.val→ ug^a.val=ug^b.val→ False:=by
   intro a b w2 a9
   have w3:ug^(b.val-a.val)=1:=by
    have b3:ug^a.val*ug^(b.val-a.val)=ug^a.val*1:=by rw [← pow_add,Xf w2.le,a9,mul_one]
    exact mul_left_cancel b3
   have h1z:g^(b.val-a.val)=1:=by
    have:=Zd Units.val w3
    simpa [ug] using this
   have hk:b.val-a.val-1 < q-2:=by omega
   have q8:=yc ⟨b.val-a.val-1,hk⟩
   rw [show b.val-a.val-1+1=b.val-a.val by omega] at q8
   exact q8 h1z
  rcases h8 with h8 | h8
  · exact rk i j h8 hij
  · exact rk j i h8 hij.symm
 have n0:Fintype.card (Fin (q-1))=Fintype.card (ZMod q)ˣ:=by rw [Fintype.card_fin,ZMod.card_units_eq_totient,Nat.totient_prime hq]
 have dg:Function.Surjective φ :=
  (ZQ φ).mpr ⟨pn,n0⟩ |>.2
 have ab:∀ k:ℕ,expTable (g^k).val%d=k%d:=by
  intro k
  induction k with
  | zero=>simpa [pow_zero,val_one] using h1
  | succ m ih =>
   rw [pow_succ',m4 (g^m) (Z9 m fe),add_mod,ih,← add_mod]
 intro a b ha hb
 obtain ⟨ia,hia⟩:=dg (Units.mk0 a ha)
 obtain ⟨ib,hib⟩:=dg (Units.mk0 b hb)
 have ga:g^ia.val=a:=by simpa [φ,ug] using Zd Units.val hia
 have z0:g^ib.val=b:=by simpa [φ,ug] using Zd Units.val hib
 rw [← ga,← z0,← pow_add,ab]
 conv_rhs=>rw [add_mod,ab,ab,← add_mod]
lemma d12 {P d:ℕ} [Fact P.Prime] (hd:2 ≤ d) (z:ZMod P)
  (gm:z^d=1) (an:∀ k:Fin (d-1),z^(k.val+1)≠1) :
  IsPrimitiveRoot z d:=by
 refine IsPrimitiveRoot.iff_def z d |>.mpr ⟨gm,λ l hl↦ ?_⟩
 by_contra a36
 have e05:l%d≠0:=fun h=>a36 (Zb h)
 have d03:l%d < d:=Ql l (by omega)
 have hzr:z^(l%d)=1:=by
  have i4:z^l=z^(d*(l/d)+l%d):=by rw [Ze]
  rw [i4,pow_add,pow_mul,gm,one_pow,one_mul] at hl
  exact hl
 have hk:=an ⟨l%d-1,by omega⟩
 rw [show l%d-1+1=l%d by omega] at hk
 exact hk hzr
theorem d13 {q d P:ℕ} [Fact q.Prime] [Fact P.Prime]
  (a5:Odd q) (f8:q ≤ 256) (hd:2 ≤ d) (q5:Even d)
  (t6:5 ≤ P) (j8:P < 65536) (b7:q≠P)
  (g:ZMod q) (fe:g≠0) (yc:∀ k:Fin (q-2),g^(k.val+1)≠1)
  (expTable:ℕ→ ℕ) (h1:expTable 1%d=0)
  (m4:∀ a:ZMod q,a≠0→ expTable (g*a).val%d=(expTable a.val+1)%d)
  (f7:expTable (q-1)%d=d/2)
  (z:ZMod P) (gm:z^d=1) (an:∀ k:Fin (d-1),z^(k.val+1)≠1)
  (chiNat:ℕ→ ℕ)
  (e6:∀ x < q,(chiNat x:ZMod P)=if (x:ZMod q)=0 then 0 else z^(expTable x))
  (ee : ∑ a∈Finset.range q,(a:ZMod P)*(chiNat a:ZMod P)=0)
  (t n:ℕ) (o9:0 < t) (rq:(n:ZMod P)≠0) (chiK_val:ℕ→ ℤ)
  (m9:∀     (χC:DirichletCharacter ℂ q),χC (-1)=-1 →
   χC 2*((-(1/(q:ℂ))*∑ a∈Finset.range q,(a:ℂ)*χC a) *
   (-(1/((q*(8*n):ℕ):ℂ)) *
     ∑ b∈Finset.range (q*(8*n)),(b:ℂ)*(χC b*(chiK_val b:ℂ)))) =
   χC 2*(∑ k:Fin (2*t),∑ a∈Finset.range q,∑ b∈Finset.range q,
    χC ((coneNormZ t a b k.val:ℤ):ZMod q) *
     (let x₁:ℝ:=((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)
     let x₂:ℝ:=((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)
     (((x₁-1/2)*(x₂-1/2) +
      ((2*(t:ℝ)^2+1)/2)*((x₁^2-x₁+1/6)+(x₂^2-x₂+1/6)):ℝ):ℂ))) +
   (∑ k:Fin (2*t),∑ a∈Finset.range (2*q),∑ b∈Finset.range (2*q),
    if (a+b+1+k.val)%2=0 then
     χC ((coneNormZ t a b k.val:ℤ):ZMod q) *
      (let x₁:ℝ:=((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)
      let x₂:ℝ:=((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)
      (((x₁-1/2)*(x₂-1/2) +
       ((2*(t:ℝ)^2+1)/2)*((x₁^2-x₁+1/6)+(x₂^2-x₂+1/6)):ℝ):ℂ))
    else 0))
  (r:ℕ) (n8:0 < r) (i1:r < q) (n6:t%q=r ∨ t%q=q-r) :
  ((d125 q r P chiNat:ℕ):ZMod P)+((d124 q r P chiNat:ℕ):ZMod P)*(t:ZMod P)=0 ∨
  -((d125 q r P chiNat:ℕ):ZMod P)+((d124 q r P chiNat:ℕ):ZMod P)*(t:ZMod P)=0:=by
 have hq:q.Prime:=Fact.out
 have hP:P.Prime:=Fact.out
 have b3:=d54 g fe yc expTable h1 m4
 have p0:=d12 hd z gm an
 have i8:∀ m:ℕ,z^m=z^(m%d):=fun m=>by
  conv_lhs=>rw [← Ze m d]
  rw [pow_add,pow_mul,gm,one_pow,one_mul]
 have kj:Polynomial.aeval z (cyclotomic d ℤ)=0:=by
  rw [aeval_def,eval₂_eq_eval_map,map_cyclotomic]
  exact p0.isRoot_cyclotomic (by omega)
 have b16:z^(d/2)=-1:=by
  obtain ⟨m,hm⟩:=q5
  have hdm:d/2=m:=by omega
  have c5:(z^(d/2))^2=1:=by rw [← pow_mul,show d/2*2=d by omega,gm]
  rcases sq_eq_one_iff.mp c5 with e9 | a35
  ·
   exfalso
   have hk:=an ⟨d/2-1,by omega⟩
   rw [show d/2-1+1=d/2 by omega] at hk
   exact hk e9
  · exact a35
 let χ:d115 q P :=
  {
   toFun:=fun a=>if a=0 then 0 else z^(expTable a.val)
   map_zero:=QZ rfl
   map_mul:=fun a b=>by
    by_cases ha:a=0
    · subst ha;simp
    ·
     by_cases hb:b=0
     · subst hb;simp
     ·
      have w2:a*b≠0:=mul_ne_zero ha hb
      rw [Q3 w2,Q3 ha,Q3 hb,← pow_add,i8 (expTable (a*b).val),
       i8 (expTable a.val+expTable b.val),b3 a b ha hb]
   map_neg_one:=by
    have e5:(-1:ZMod q)≠0:=neg_ne_zero.mpr one_ne_zero
    have jb:(-1:ZMod q).val=q-1:=by
     have h1q:(-1:ZMod q)=((q-1:ℕ):ZMod q):=by rw [d50 hq.one_le,natCast_self,cast_one,zero_sub]
     rw [h1q,val_natCast_of_lt (by have:=hq.two_le;omega)]
    rw [Q3 e5,jb,i8,f7,b16] }
 have ko:∀ x < q,(chiNat x:ZMod P)=χ.toFun (x:ZMod q):=fun x hx=>by
  rw [e6 x hx]
  simp only [χ,val_natCast_of_lt hx]
 have tj : ∑ a∈Finset.range q,(a:ZMod P)*χ.toFun (a:ZMod q)=0:=by
  rw [← ee]
  exact Qb rfl λ a ha↦ by rw [ko a (Qa.mp ha)]
 have sy:d78 q d hd expTable h1 b3 (-1)=-1 :=
  d17 hd (Nat.even_iff.mp q5) expTable h1 b3 f7
 have q3:=d16 hd t6 b7 expTable h1 b3 z kj χ (λ _↦ rfl)
  tj t n o9 rq chiK_val (m9 _ sy)
 have yn:=d85 a5 f8 t6 j8 b7 χ chiNat ko r i1
 have ym:=d84 a5 f8 (by omega) j8 b7 χ chiNat ko r
 rcases n6 with n6 | n6
 ·
  left
  rw [d9 a5 t6 b7 χ false r n8 i1 t o9 n6,
   d9 a5 t6 b7 χ true r n8 i1 t o9 n6] at q3
  rw [yn,ym]
  linear_combination q3
 ·
  right
  have wu:0 < q-r:=by omega
  have wt:q-r < q:=by omega
  rw [d9 a5 t6 b7 χ false (q-r) wu wt t o9 n6,
   d9 a5 t6 b7 χ true (q-r) wu wt t o9 n6,
   d47 a5 (by omega) b7 χ false r n8 i1,
   d47 a5 (by omega) b7 χ true r n8 i1,
   d46 a5 χ false r i1,
   d46 a5 χ true r i1] at q3
  rw [yn,ym]
  linear_combination q3
lemma d61 (q r P:ℕ) (chi:ℕ→ ℕ) (a1 a2 a3 a4:ℕ)
  (z4:a1+a2+a3+a4=q) (hq:q ≤ 256)
  (vdf v1 v2 v3 v4:ℕ)
  (hdf:(let Df1:=d92 q r P chi
   let invq:=d123 q (P-2) P
   let R1:=(2*r)%q;let R2:=2*r
   let dfPart1:=(P-(3*(R1%P)%P*invq%P*Df1)%P)%P
   let dfPart2:=(P-(6*(R2%P)%P*invq%P*Df1)%P)%P
   ((4*chi 2)%P*dfPart1+dfPart2)%P)=vdf)
  (h1:d113 q r P chi 0 a1=v1)
  (h2:d113 q r P chi a1 a2=v2)
  (h3:d113 q r P chi (a1+a2) a3=v3)
  (h4:d113 q r P chi (a1+a2+a3) a4=v4) :
  d125 q r P chi=(vdf+((((v1+v2)%P+v3)%P+v4)%P))%P:=by
 unfold d125
 dsimp only
 rw [hdf]
 have c6:d113 q r P chi 0 q=(((v1+v2)%P+v3)%P+v4)%P:=by
  rw [show d113 q r P chi 0 q=d113 q r P chi 0 (a1+a2+a3+a4) by rw [z4]]
  rw [d53 q r P chi 0 (a1+a2+a3) a4 (by omega)]
  rw [d53 q r P chi 0 (a1+a2) a3 (by omega)]
  rw [d53 q r P chi 0 a1 a2 (by omega)]
  simp only [zero_add,h1,h2,h3,h4]
 rw [c6]
lemma d76 {P:ℕ} [Fact P.Prime] {c0 c1 t0 t:ℕ}
  (ch:((c0:ZMod P)+(c1:ZMod P)*(t:ZMod P)=0) ∨
   (-(c0:ZMod P)+(c1:ZMod P)*(t:ZMod P)=0))
  (da:(c1:ZMod P)≠0)
  (a9:(c0:ZMod P)+(c1:ZMod P)*(t0:ZMod P)=0) :
  (t:ZMod P)=(t0:ZMod P) ∨ (t:ZMod P)=-(t0:ZMod P):=by
 rcases ch with h | h
 ·
  left
  have b3:(c1:ZMod P)*((t:ZMod P)-(t0:ZMod P))=0:=by linear_combination h-a9
  exact Zx.mp ((mul_eq_zero.mp b3).resolve_left da)
 ·
  right
  have b3:(c1:ZMod P)*((t:ZMod P)+(t0:ZMod P))=0:=by linear_combination h+a9
  exact Z4 ((mul_eq_zero.mp b3).resolve_left da)
lemma d77 {P:ℕ} {t0 t:ℕ} (x:ZMod P)
  (v8:(t:ZMod P)=(t0:ZMod P) ∨ (t:ZMod P)=-(t0:ZMod P))
  (c5:x^2=(t0:ZMod P)^2+1)
  (o6:∀ y:ZMod P,y^2≠((t^2+1:ℕ):ZMod P)):False:=by
 apply o6 x
 push_cast
 rcases v8 with h | h
 · rw [h,c5]
 · rw [h,neg_sq,c5]
lemma d105 {P:ℕ} [Fact P.Prime] {t0 t:ℕ} (o9:0 < t0) (wd:t0 < P)
  (v8:(t:ZMod P)=(t0:ZMod P) ∨ (t:ZMod P)=-(t0:ZMod P)) :
  t%P=t0 ∨ t%P=P-t0:=by
 rcases v8 with h | h
 ·
  left
  have:=Zd ZMod.val h
  simpa [val_natCast,Qd wd] using this
 ·
  right
  have f7 : -(t0:ZMod P)=((P-t0:ℕ):ZMod P):=by rw [d50 wd.le,natCast_self,zero_sub]
  rw [f7] at h
  have:=Zd ZMod.val h
  simpa [val_natCast,Qd (show P-t0 < P by omega)] using this
def d116 (x:ℕ):ℕ:=if x<23 then if x<11 then if x<5 then if x<2 then if x<1 then 0 else 0 else if x<3 then 0 else if x<4 then 0 else 0 else if x<8 then if x<6 then 1 else if x<7 then 0 else 0 else if x<9 then 0 else if x<10 then 0 else 1 else if x<17 then if x<14 then if x<12 then 1 else if x<13 then 0 else 1 else if x<15 then 0 else if x<16 then 1 else 0 else if x<20 then if x<18 then 0 else if x<19 then 0 else 1 else if x<21 then 1 else if x<22 then 0 else 1 else if x<35 then if x<29 then if x<26 then if x<24 then 1 else if x<25 then 0 else 0 else if x<27 then 1 else if x<28 then 0 else 0 else if x<32 then if x<30 then 1 else if x<31 then 1 else 1 else if x<33 then 0 else if x<34 then 1 else 0 else if x<41 then if x<38 then if x<36 then 1 else if x<37 then 0 else 0 else if x<39 then 1 else if x<40 then 1 else 1 else if x<44 then if x<42 then 1 else if x<43 then 0 else 1 else if x<45 then 1 else if x<46 then 1 else 1
def d117 (x:ℕ):ℕ:=if x<23 then if x<11 then if x<5 then if x<2 then if x<1 then 0 else 1 else if x<3 then 1 else if x<4 then 1 else 1 else if x<8 then if x<6 then 4 else if x<7 then 1 else 1 else if x<9 then 1 else if x<10 then 1 else 4 else if x<17 then if x<14 then if x<12 then 4 else if x<13 then 1 else 4 else if x<15 then 1 else if x<16 then 4 else 1 else if x<20 then if x<18 then 1 else if x<19 then 1 else 4 else if x<21 then 4 else if x<22 then 1 else 4 else if x<35 then if x<29 then if x<26 then if x<24 then 4 else if x<25 then 1 else 1 else if x<27 then 4 else if x<28 then 1 else 1 else if x<32 then if x<30 then 4 else if x<31 then 4 else 4 else if x<33 then 1 else if x<34 then 4 else 1 else if x<41 then if x<38 then if x<36 then 4 else if x<37 then 1 else 1 else if x<39 then 4 else if x<40 then 4 else 4 else if x<44 then if x<42 then 4 else if x<43 then 1 else 4 else if x<45 then 4 else if x<46 then 4 else 4
def d106 (x:ℕ):ℕ:=if x<23 then if x<11 then if x<5 then if x<2 then if x<1 then 0 else 0 else if x<3 then 18 else if x<4 then 20 else 36 else if x<8 then if x<6 then 1 else if x<7 then 38 else 32 else if x<9 then 8 else if x<10 then 40 else 19 else if x<17 then if x<14 then if x<12 then 7 else if x<13 then 10 else 11 else if x<15 then 4 else if x<16 then 21 else 26 else if x<20 then if x<18 then 16 else if x<19 then 12 else 45 else if x<21 then 37 else if x<22 then 6 else 25 else if x<35 then if x<29 then if x<26 then if x<24 then 5 else if x<25 then 28 else 2 else if x<27 then 29 else if x<28 then 14 else 22 else if x<32 then if x<30 then 35 else if x<31 then 39 else 3 else if x<33 then 44 else if x<34 then 27 else 34 else if x<41 then if x<38 then if x<36 then 33 else if x<37 then 30 else 42 else if x<39 then 17 else if x<40 then 31 else 9 else if x<44 then if x<42 then 15 else if x<43 then 24 else 13 else if x<45 then 43 else if x<46 then 41 else 23
def d107 (x:ℕ):ℕ:=if x<23 then if x<11 then if x<5 then if x<2 then if x<1 then 0 else 1 else if x<3 then 91 else if x<4 then 116 else 80 else if x<8 then if x<6 then 60 else if x<7 then 131 else 77 else if x<9 then 52 else if x<10 then 112 else 39 else if x<17 then if x<14 then if x<12 then 75 else if x<13 then 106 else 105 else if x<15 then 57 else if x<16 then 10 else 6 else if x<20 then if x<18 then 63 else if x<19 then 45 else 95 else if x<21 then 74 else if x<22 then 36 else 14 else if x<35 then if x<29 then if x<26 then if x<24 then 84 else if x<25 then 55 else 125 else if x<27 then 103 else if x<28 then 65 else 44 else if x<32 then if x<30 then 94 else if x<31 then 76 else 133 else if x<33 then 129 else if x<34 then 82 else 34 else if x<41 then if x<38 then if x<36 then 33 else if x<37 then 64 else 100 else if x<39 then 27 else if x<40 then 87 else 62 else if x<44 then if x<42 then 8 else if x<43 then 79 else 59 else if x<45 then 23 else if x<46 then 48 else 138
def d95 (x:ℕ):ℕ:=if x<69 then if x<34 then if x<17 then if x<8 then if x<4 then if x<2 then if x<1 then 0 else 0 else if x<3 then 1 else 41 else if x<6 then if x<5 then 2 else 40 else if x<7 then 42 else 4 else if x<12 then if x<10 then if x<9 then 3 else 36 else if x<11 then 41 else 30 else if x<14 then if x<13 then 43 else 18 else if x<15 then 5 else if x<16 then 35 else 4 else if x<25 then if x<21 then if x<19 then if x<18 then 15 else 37 else if x<20 then 15 else 42 else if x<23 then if x<22 then 45 else 31 else if x<24 then 27 else 44 else if x<29 then if x<27 then if x<26 then 34 else 19 else if x<28 then 31 else 6 else if x<31 then if x<30 then 2 else 36 else if x<32 then 10 else if x<33 then 5 else 25 else if x<51 then if x<42 then if x<38 then if x<36 then if x<35 then 16 else 44 else if x<37 then 38 else 34 else if x<40 then if x<39 then 16 else 13 else if x<41 then 43 else 32 else if x<46 then if x<44 then if x<43 then 0 else 23 else if x<45 then 32 else 30 else if x<48 then if x<47 then 28 else 6 else if x<49 then 45 else if x<50 then 8 else 35 else if x<60 then if x<55 then if x<53 then if x<52 then 10 else 20 else if x<54 then 1 else 32 else if x<57 then if x<56 then 24 else 7 else if x<58 then 10 else if x<59 then 3 else 21 else if x<64 then if x<62 then if x<61 then 37 else 37 else if x<63 then 11 else 40 else if x<66 then if x<65 then 6 else 12 else if x<67 then 26 else if x<68 then 16 else 17 else if x<104 then if x<86 then if x<77 then if x<73 then if x<71 then if x<70 then 22 else 45 else if x<72 then 40 else 39 else if x<75 then if x<74 then 3 else 35 else if x<76 then 29 else 17 else if x<81 then if x<79 then if x<78 then 34 else 14 else if x<80 then 14 else 44 else if x<83 then if x<82 then 26 else 33 else if x<84 then 30 else if x<85 then 1 else 9 else if x<95 then if x<90 then if x<88 then if x<87 then 24 else 43 else if x<89 then 33 else 12 else if x<92 then if x<91 then 31 else 22 else if x<93 then 29 else if x<94 then 5 else 7 else if x<99 then if x<97 then if x<96 then 9 else 0 else if x<98 then 23 else 9 else if x<101 then if x<100 then 20 else 36 else if x<102 then 39 else if x<103 then 11 else 15 else if x<121 then if x<112 then if x<108 then if x<106 then if x<105 then 21 else 39 else if x<107 then 2 else 28 else if x<110 then if x<109 then 33 else 13 else if x<111 then 25 else 29 else if x<116 then if x<114 then if x<113 then 8 else 42 else if x<115 then 11 else 21 else if x<118 then if x<117 then 4 else 8 else if x<119 then 22 else if x<120 then 19 else 38 else if x<130 then if x<125 then if x<123 then if x<122 then 14 else 38 else if x<124 then 27 else 12 else if x<127 then if x<126 then 28 else 41 else if x<128 then 20 else if x<129 then 7 else 18 else if x<134 then if x<132 then if x<131 then 13 else 26 else if x<133 then 27 else 19 else if x<136 then if x<135 then 17 else 25 else if x<137 then 18 else if x<138 then 24 else 23
def d96 (x:ℕ):ℕ:=if x<69 then if x<34 then if x<17 then if x<8 then if x<4 then if x<2 then if x<1 then 0 else 1 else if x<3 then 108 else 41 else if x<6 then if x<5 then 30 else 203 else if x<7 then 273 else 69 else if x<12 then if x<10 then if x<9 then 193 else 19 else if x<11 then 41 else 256 else if x<14 then if x<13 then 122 else 236 else if x<15 then 250 else if x<16 then 13 else 69 else if x<25 then if x<21 then if x<19 then if x<18 then 261 else 113 else if x<20 then 261 else 273 else if x<23 then if x<22 then 59 else 225 else if x<24 then 208 else 157 else if x<29 then if x<27 then if x<26 then 213 else 4 else if x<28 then 225 else 131 else if x<31 then if x<30 then 30 else 19 else if x<32 then 175 else if x<33 then 250 else 247 else if x<51 then if x<42 then if x<38 then if x<36 then if x<35 then 211 else 157 else if x<37 then 16 else 213 else if x<40 then if x<39 then 211 else 258 else if x<41 then 122 else 201 else if x<46 then if x<44 then if x<43 then 1 else 276 else if x<45 then 201 else 256 else if x<48 then if x<47 then 27 else 131 else if x<49 then 59 else if x<50 then 52 else 13 else if x<60 then if x<55 then if x<53 then if x<52 then 175 else 155 else if x<54 then 108 else 201 else if x<57 then if x<56 then 169 else 21 else if x<58 then 175 else if x<59 then 193 else 120 else if x<64 then if x<62 then if x<61 then 113 else 113 else if x<63 then 64 else 203 else if x<66 then if x<65 then 131 else 264 else if x<67 then 84 else if x<68 then 211 else 74 else if x<104 then if x<86 then if x<77 then if x<73 then if x<71 then if x<70 then 218 else 59 else if x<72 then 203 else 66 else if x<75 then if x<74 then 193 else 13 else if x<76 then 146 else 74 else if x<81 then if x<79 then if x<78 then 213 else 164 else if x<80 then 164 else 157 else if x<83 then if x<82 then 84 else 102 else if x<84 then 256 else if x<85 then 108 else 76 else if x<95 then if x<90 then if x<88 then if x<87 then 169 else 122 else if x<89 then 102 else 264 else if x<92 then if x<91 then 225 else 218 else if x<93 then 146 else if x<94 then 250 else 21 else if x<99 then if x<97 then if x<96 then 76 else 1 else if x<98 then 276 else 76 else if x<101 then if x<100 then 155 else 19 else if x<102 then 66 else if x<103 then 64 else 261 else if x<121 then if x<112 then if x<108 then if x<106 then if x<105 then 120 else 66 else if x<107 then 30 else 27 else if x<110 then if x<109 then 102 else 258 else if x<111 then 247 else 146 else if x<116 then if x<114 then if x<113 then 52 else 273 else if x<115 then 64 else 120 else if x<118 then if x<117 then 69 else 52 else if x<119 then 218 else if x<120 then 4 else 16 else if x<130 then if x<125 then if x<123 then if x<122 then 164 else 16 else if x<124 then 208 else 264 else if x<127 then if x<126 then 27 else 41 else if x<128 then 155 else if x<129 then 21 else 236 else if x<134 then if x<132 then if x<131 then 258 else 84 else if x<133 then 208 else 4 else if x<136 then if x<135 then 74 else 247 else if x<137 then 236 else if x<138 then 169 else 276
lemma d97:d124 47 2 5 d117=4:=rfl
lemma d98:d124 47 3 5 d117=4:=rfl
lemma d99:d124 47 5 5 d117=4:=rfl
lemma d100:d124 47 9 5 d117=4:=rfl
lemma d86:d124 47 13 5 d117=4:=rfl
lemma d87:d124 47 21 5 d117=4:=rfl
lemma d88:d124 47 22 5 d117=4:=rfl
lemma d62:d124 47 15 139 d107=14:=rfl
lemma d63:d124 47 16 139 d107=33:=rfl
lemma d64:d124 47 18 139 d107=10:=rfl
lemma d65:d124 47 19 139 d107=94:=rfl
lemma d66:d124 47 23 139 d107=39:=rfl
lemma d55:d124 139 19 277 d96=23:=rfl
lemma d56:d124 139 42 277 d96=28:=rfl
set_option maxHeartbeats 1600000 in
lemma d101:d125 47 2 5 d117=2:=rfl
set_option maxHeartbeats 1600000 in
lemma d102:d125 47 3 5 d117=3:=rfl
set_option maxHeartbeats 1600000 in
lemma d103:d125 47 5 5 d117=0:=rfl
set_option maxHeartbeats 1600000 in
lemma d104:d125 47 9 5 d117=3:=rfl
set_option maxHeartbeats 1600000 in
lemma d89:d125 47 13 5 d117=3:=rfl
set_option maxHeartbeats 1600000 in
lemma d90:d125 47 21 5 d117=3:=rfl
set_option maxHeartbeats 1600000 in
lemma d91:d125 47 22 5 d117=2:=rfl
set_option maxHeartbeats 1600000 in
lemma d67:d125 47 15 139 d107=12:=rfl
set_option maxHeartbeats 1600000 in
lemma d68:d125 47 16 139 d107=75:=rfl
set_option maxHeartbeats 1600000 in
lemma d69:d125 47 18 139 d107=136:=rfl
set_option maxHeartbeats 1600000 in
lemma d70:d125 47 19 139 d107=21:=rfl
set_option maxHeartbeats 1600000 in
lemma d71:d125 47 23 139 d107=62:=rfl
set_option maxHeartbeats 2500000 in
lemma d34:d113 139 19 277 d96 0 35=21:=rfl
set_option maxHeartbeats 2500000 in
lemma d35:d113 139 19 277 d96 35 35=157:=rfl
set_option maxHeartbeats 2500000 in
lemma d36:d113 139 19 277 d96 70 35=192:=rfl
set_option maxHeartbeats 2500000 in
lemma d37:d113 139 19 277 d96 105 34=104:=rfl
lemma d57:d125 139 19 277 d96=117 :=
 d61 139 19 277 d96 35 35 35 34 rfl (by decide) 197 21 157 192 104
  rfl d34 d35 d36 d37
set_option maxHeartbeats 2500000 in
lemma d38:d113 139 42 277 d96 0 35=105:=rfl
set_option maxHeartbeats 2500000 in
lemma d39:d113 139 42 277 d96 35 35=141:=rfl
set_option maxHeartbeats 2500000 in
lemma d40:d113 139 42 277 d96 70 35=109:=rfl
set_option maxHeartbeats 2500000 in
lemma d41:d113 139 42 277 d96 105 34=251:=rfl
lemma d58:d125 139 42 277 d96=18 :=
 d61 139 42 277 d96 35 35 35 34 rfl (by decide) 243 105 141 109 251
  rfl d38 d39 d40 d41
lemma d72 (r:Fin 47)
  (h:∀ x:ZMod 47,x^2≠((r.val^2+1:ℕ):ZMod 47)) :
  (r.val=2 ∨ r.val=45) ∨ (r.val=3 ∨ r.val=44) ∨ (r.val=5 ∨ r.val=42) ∨
  (r.val=9 ∨ r.val=38) ∨ (r.val=13 ∨ r.val=34) ∨ (r.val=21 ∨ r.val=26) ∨
  (r.val=22 ∨ r.val=25) ∨ (r.val=15 ∨ r.val=32) ∨ (r.val=16 ∨ r.val=31) ∨
  (r.val=18 ∨ r.val=29) ∨ (r.val=19 ∨ r.val=28) ∨ (r.val=23 ∨ r.val=24):=by
 revert r;decide
local instance:Fact (Nat.Prime 5):=⟨by decide⟩
local instance:Fact (Nat.Prime 47):=⟨by decide⟩
local instance:Fact (Nat.Prime 139):=⟨by decide⟩
local instance:Fact (Nat.Prime 277):=⟨by norm_num⟩
set_option maxRecDepth 4096 in
theorem H2_contradiction {n t:ℕ} (ht:3045 < t) (e8:2*n=t^2+1)
  (chiK_val:ℕ→ ℤ)
  (o6:∀ p:ℕ,p.Prime→ p≠2→ p < t→ ∀ x:ZMod p,x^2≠((t^2+1:ℕ):ZMod p))
  (m9:∀     (q:ℕ) [Fact q.Prime],Odd q→ Nat.Coprime q (2*n) →
   ∀ (χC:DirichletCharacter ℂ q),χC (-1)=-1 →
   χC 2*((-(1/(q:ℂ))*∑ a∈Finset.range q,(a:ℂ)*χC a) *
   (-(1/((q*(8*n):ℕ):ℂ)) *
     ∑ b∈Finset.range (q*(8*n)),(b:ℂ)*(χC b*(chiK_val b:ℂ)))) =
   χC 2*(∑ k:Fin (2*t),∑ a∈Finset.range q,∑ b∈Finset.range q,
    χC ((coneNormZ t a b k.val:ℤ):ZMod q) *
     (let x₁:ℝ:=((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)
     let x₂:ℝ:=((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/(q:ℝ)
     (((x₁-1/2)*(x₂-1/2) +
      ((2*(t:ℝ)^2+1)/2)*((x₁^2-x₁+1/6)+(x₂^2-x₂+1/6)):ℝ):ℂ))) +
   (∑ k:Fin (2*t),∑ a∈Finset.range (2*q),∑ b∈Finset.range (2*q),
    if (a+b+1+k.val)%2=0 then
     χC ((coneNormZ t a b k.val:ℤ):ZMod q) *
      (let x₁:ℝ:=((a:ℝ)+1-(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)
      let x₂:ℝ:=((b:ℝ)+(k.val:ℝ)/(2*(t:ℝ)))/((2*q:ℕ):ℝ)
      (((x₁-1/2)*(x₂-1/2) +
       ((2*(t:ℝ)^2+1)/2)*((x₁^2-x₁+1/6)+(x₂^2-x₂+1/6)):ℝ):ℂ))
    else 0)):False:=by
 have cx:=o6 5 (by decide) (by decide) (by omega)
 have pp:=o6 47 (by decide) (by decide) (by omega)
 have di:=o6 139 (by decide) (by decide) (by omega)
 have ke:=o6 277 (by norm_num) (by decide) (by omega)
 have jt:∀ p:ℕ,p.Prime→ (∀ x:ZMod p,x^2≠((t^2+1:ℕ):ZMod p)) →
   (n:ZMod p)≠0:=by
  intro p _ xu v9
  apply xu 0
  rw [← e8];push_cast;rw [v9];ring
 have c9:∀ p:ℕ,p.Prime→ (∀ x:ZMod p,x^2≠((t^2+1:ℕ):ZMod p)) →
   Nat.Coprime p (2*n):=by
  intro p hp xu
  rw [Zz hp]
  intro j5
  apply xu 0
  rw [← e8,(natCast_eq_zero_iff (2*n) p).mpr j5]
  ring
 have k9:∀ r:ℕ,0 < r→ r < 47→ (t%47=r ∨ t%47=47-r) →
   ((d125 47 r 5 d117:ℕ):ZMod 5)+((d124 47 r 5 d117:ℕ):ZMod 5)*(t:ZMod 5)=0 ∨
   -((d125 47 r 5 d117:ℕ):ZMod 5)+((d124 47 r 5 d117:ℕ):ZMod 5)*(t:ZMod 5)=0 :=
  λ   r n8 i1 n6↦ d13 (q:=47) (d:=2) (P:=5)
   ⟨23,rfl⟩ (by decide) (by decide) ⟨1,rfl⟩ (by decide) (by decide) (by decide)
   5 (by decide) (by decide) d116 (by decide) (by decide) (by decide)
   4 (by decide) (by decide) d117 (by decide) (by decide)
   t n (by omega) (jt 5 (by decide) cx) chiK_val
   (m9 47 ⟨23,rfl⟩ (c9 47 (by decide) pp)) r n8 i1 n6
 have m7:∀ r:ℕ,0 < r→ r < 47→ (t%47=r ∨ t%47=47-r) →
   ((d125 47 r 139 d107:ℕ):ZMod 139)+((d124 47 r 139 d107:ℕ):ZMod 139)*(t:ZMod 139)=0 ∨
   -((d125 47 r 139 d107:ℕ):ZMod 139)+((d124 47 r 139 d107:ℕ):ZMod 139)*(t:ZMod 139)=0 :=
  λ   r n8 i1 n6↦ d13 (q:=47) (d:=46) (P:=139)
   ⟨23,rfl⟩ (by decide) (by decide) ⟨23,rfl⟩ (by decide) (by decide) (by decide)
   5 (by decide) (by decide) d106 (by decide) (by decide) (by decide)
   60 (by decide) (by decide) d107 (by decide) (by decide)
   t n (by omega) (jt 139 (by decide) di) chiK_val
   (m9 47 ⟨23,rfl⟩ (c9 47 (by decide) pp)) r n8 i1 n6
 have y8:∀ r:ℕ,0 < r→ r < 139→ (t%139=r ∨ t%139=139-r) →
   ((d125 139 r 277 d96:ℕ):ZMod 277)+((d124 139 r 277 d96:ℕ):ZMod 277)*(t:ZMod 277)=0 ∨
   -((d125 139 r 277 d96:ℕ):ZMod 277)+((d124 139 r 277 d96:ℕ):ZMod 277)*(t:ZMod 277)=0 :=
  λ   r n8 i1 n6↦ d13 (q:=139) (d:=46) (P:=277)
   ⟨69,rfl⟩ (by decide) (by decide) ⟨23,rfl⟩ (by decide) (by decide) (by decide)
   2 (by decide) (by decide) d95 (by decide) (by decide) (by decide)
   108 (by decide) (by decide) d96 (by decide) (by decide)
   t n (by omega) (jt 277 (by norm_num) ke) chiK_val
   (m9 139 ⟨69,rfl⟩ (c9 139 (by decide) di)) r n8 i1 n6
 have b83:∀ x:ZMod 47,x^2≠((((t%47)^2+1:ℕ):ZMod 47)):=by
  intro x hx
  apply pp x
  rw [hx];push_cast;simp [natCast_mod]
 have zc:=d72 ⟨t%47,Ql t (by decide)⟩ b83
 have oi:(t%139=19 ∨ t%139=139-19) ∨ (t%139=42 ∨ t%139=139-42):=by
  rcases zc with h | h | h | h | h | h | h | h | h | h | h | h
  ·
   have hl:=k9 2 (by decide) (by decide) h;rw [d101,d97] at hl
   exact (d77 (P:=5) (t0:=2) 0 (d76 hl (by decide) (by decide)) (by decide) cx).elim
  ·
   have hl:=k9 3 (by decide) (by decide) h;rw [d102,d98] at hl
   exact (d77 (P:=5) (t0:=3) 0 (d76 hl (by decide) (by decide)) (by decide) cx).elim
  ·
   have hl:=k9 5 (by decide) (by decide) h;rw [d103,d99] at hl
   exact (d77 (P:=5) (t0:=0) 1 (d76 hl (by decide) (by decide)) (by decide) cx).elim
  ·
   have hl:=k9 9 (by decide) (by decide) h;rw [d104,d100] at hl
   exact (d77 (P:=5) (t0:=3) 0 (d76 hl (by decide) (by decide)) (by decide) cx).elim
  ·
   have hl:=k9 13 (by decide) (by decide) h;rw [d89,d86] at hl
   exact (d77 (P:=5) (t0:=3) 0 (d76 hl (by decide) (by decide)) (by decide) cx).elim
  ·
   have hl:=k9 21 (by decide) (by decide) h;rw [d90,d87] at hl
   exact (d77 (P:=5) (t0:=3) 0 (d76 hl (by decide) (by decide)) (by decide) cx).elim
  ·
   have hl:=k9 22 (by decide) (by decide) h;rw [d91,d88] at hl
   exact (d77 (P:=5) (t0:=2) 0 (d76 hl (by decide) (by decide)) (by decide) cx).elim
  ·
   have hl:=m7 15 (by decide) (by decide) h;rw [d67,d62] at hl
   exact Or.inl (d105 (by decide) (by decide) (d76 hl (by decide) (by decide)))
  ·
   have hl:=m7 16 (by decide) (by decide) h;rw [d68,d63] at hl
   exact (d77 (P:=139) (t0:=23) 104 (d76 hl (by decide) (by decide)) (by decide) di).elim
  ·
   have hl:=m7 18 (by decide) (by decide) h;rw [d69,d64] at hl
   exact Or.inr (d105 (by decide) (by decide) (d76 hl (by decide) (by decide)))
  ·
   have hl:=m7 19 (by decide) (by decide) h;rw [d70,d65] at hl
   exact Or.inl (d105 (by decide) (by decide) (d76 hl (by decide) (by decide)))
  ·
   have hl:=m7 23 (by decide) (by decide) h;rw [d71,d66] at hl
   exact (d77 (P:=139) (t0:=59) 110 (d76 hl (by decide) (by decide)) (by decide) di).elim
 rcases oi with h | h
 ·
  have hl:=y8 19 (by decide) (by decide) h;rw [d57,d55] at hl
  exact d77 (P:=277) (t0:=19) 202 (d76 hl (by decide) (by decide)) (by decide) ke
 ·
  have hl:=y8 42 (by decide) (by decide) h;rw [d58,d56] at hl
  exact d77 (P:=277) (t0:=217) 0 (d76 hl (by decide) (by decide)) (by decide) ke
end H2CyclotomicTable

namespace H2Final
theorem h2_proof:OMA.R_Erdos1140_erdos_1140_variants_at_most_one_exception_R1_H1_R1_H2_R1_H1_R1.H2:=by
 intro n t hn _htp j3 e8 ht K _ _ s hs qd fp
 exfalso
 haveI:Fact n.Prime:=⟨hn⟩
 obtain ⟨j⟩:=exists_ringOfIntegers_equiv_H2 hn j3 e8 K s hs qd
 have o6:∀ p:ℕ,p.Prime→ p≠2→ p<t→ ∀ x:ZMod p,x^2≠((t^2+1:ℕ):ZMod p):=by
  intro p hp m5 mq
  exact H2AlgebraBridge.inert_of_odd_prime_lt (by omega)
   (show ((t:ℤ)^2+1)=2*(n:ℤ) by exact_mod_cast e8.symm) rfl j fp hp m5 mq
 refine H2CyclotomicTable.H2_contradiction ht e8 (λ b ↦ H2AlgebraBridge.chiK_int n b) o6 ?_
 intro q hqF a5 ri χC vl
 have hq:q.Prime:=hqF.out
 have m9:=H2AlgebraBridge.shintani_L_zero_identity (q:=q) (by omega) j3 e8 j fp hq.two_le a5 ri χC vl
  (λ η x₁ x₂ hη k5 i6 o8 w4 ↦ ShintaniCone.shintani_cone_continuation_unified η x₁ x₂ hη k5 i6 o8 w4)
  (λ hf hg a9 ↦ ShintaniCone.analytic_eq_at_zero_of_eq_on_halfplane hf hg a9)
  (λ ψ hψ ↦ ShintaniCone.LFunction_apply_zero_of_ne_one ψ hψ)
 simpa only [H2AlgebraBridge.chiK,MulChar.ringHomComp_apply,Int.coe_castRingHom,
  H2AlgebraBridge.coneNorm,H2CyclotomicTable.coneNormZ,H2AlgebraBridge.shintaniTerm] using m9
end H2Final

theorem OMA.solution:OMA.R_Erdos1140_erdos_1140_variants_at_most_one_exception_R1_H1_R1_H2_R1_H1_R1.H2:=H2Final.h2_proof
