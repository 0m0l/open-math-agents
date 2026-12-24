import OMAReductions.R_Erdos1201_erdos_1201_R2
import Mathlib
open Real
open MeasureTheory
open Filter
abbrev G := ℝ
abbrev Z := ℂ
open scoped Classical
open Finset
abbrev Ou:=@mul_le_mul_of_nonneg_left
abbrev Om:=@mul_le_mul_of_nonneg_right
abbrev Ok:=@rpow_le_rpow_of_exponent_le
abbrev a0:=@sum_congr
abbrev a1:=@lt_of_lt_of_le
abbrev a2:=@sum_le_sum
abbrev a3:=@mem_filter
abbrev a4:=@le_of_lt
abbrev a5:=@div_le_div_of_nonneg_left
abbrev a6:=@le_trans
abbrev a7:=@log_le_log
abbrev a8:=@sq_nonneg
abbrev a9:=@rpow_pos_of_pos
abbrev b0:=@one_div_le_one_div_of_le
abbrev b1:=@mul_le_mul
abbrev b2:=@le_max_left
abbrev b3:=@div_le_div_of_nonneg_right
abbrev b4:=@le_max_right
abbrev b5:=@mul_sum
abbrev b6:=@ne_of_gt
abbrev b7:=@log_le_sub_one_of_pos
abbrev b8:=@rpow_natCast
abbrev b9:=@abs_of_pos
abbrev c0:=@tendsto_natCast_atTop_atTop
abbrev c1:=@abs_of_nonneg
abbrev c2:=@rpow_add
abbrev c3:=@sum_le_sum_of_subset_of_nonneg
abbrev c4:=@norm_eq_abs
abbrev c5:=@nsmul_eq_mul
abbrev c6:=@rpow_one
abbrev c7:=@rpow_mul
abbrev c8:=@continuous_finsetSum
abbrev c9:=@card_le_card
abbrev d0:=@norm_mul
abbrev d1:=@sum_add_distrib
abbrev d2:=@norm_nonneg
abbrev d3:=@log_nonneg
abbrev d4:=@tendsto_rpow_atTop
abbrev d5:=@mem_Icc
abbrev d6:=@log_mul
abbrev d7:=@mem_Ioc
abbrev d8:=@if_neg
abbrev d9:=@integral_const_mul
abbrev e0:=@filter_subset
abbrev e1:=@add_le_add
abbrev e2:=@sum_const
abbrev e3:=@mul_one
abbrev e4:=@setIntegral_mono_on
abbrev e5:=@rpow_le_rpow
abbrev e6:=@sum_nonneg
abbrev e7:=@sum_filter
abbrev e8:=@continuous_const
abbrev e9:=@disjoint_left
abbrev f0:=@norm_sum_le
abbrev f1:=@rpow_def_of_pos
abbrev f2:=@if_pos
abbrev f3:=@mul_comm
abbrev f4:=@log_pow
abbrev f5:=@exp_pos
abbrev f6:=@add_one_le_exp
abbrev f7:=@dvd_mul_right
abbrev f8:=@rpow_le_rpow_of_nonpos
abbrev f9:=@div_nonneg
abbrev g0:=@pow_ne_zero
abbrev g4:=@exp_log
abbrev g5:=@lt_of_le_of_lt
abbrev g6:=@Ioc_eq_empty_of_le
abbrev g7:=@sum_comm
abbrev g8:=@norm_sub_le
abbrev g9:=@norm_add_le
abbrev i0:=@mem_union
abbrev i1:=@hasDerivAt_id
abbrev i2:=@exp_one_lt_d9
abbrev i3:=@one_div
abbrev i4:=@mul_nonneg
abbrev i5:=@le_refl
abbrev i6:=@div_le_one
abbrev i7:=@div_eq_mul_inv
abbrev i8:=@sq_pos_of_pos
abbrev i9:=@mem_coe
abbrev j1:=@log_pos
abbrev j2:=@min_le_left
abbrev j3:=@sum_union
abbrev j4:=@measurableSet_Ioi
abbrev j5:=@log_exp
abbrev j6:=@min_le_right
abbrev j7:=@rpow_nonneg
abbrev j8:=@sum_sub_distrib
abbrev j9:=@pow_pos
abbrev k0:=@mem_Ico
abbrev k3:=@memLp_two_iff_integrable_sq_norm
abbrev k4:=@measurableSet_Ioc
abbrev k5:=@measurableSet_Ico
abbrev k6:=@log_rpow
abbrev k7:=@intervalIntegrable_const
abbrev k8:=@rpow_sub
abbrev k9:=@pow_succ
abbrev l0:=@mul_lt_mul_of_pos_right
abbrev l1:=@div_le_self
abbrev l2:=@div_pos
abbrev l3:=@sum_empty
abbrev l4:=@mem_singleton
abbrev l5:=@mul_pos
abbrev l6:=@setIntegral_mono_set
abbrev l7:=@mem_product
abbrev l8:=@exists_hasDerivAt_eq_slope
abbrev l9:=@congrArg
abbrev m2:=@sum_Ioc_succ_top
abbrev m3:=@mul_self_sqrt
abbrev m4:=@mem_univ
abbrev m5:=@integrable_indicator_iff
abbrev m6:=@continuous_id
abbrev m7:=@card_union_le
abbrev m8:=@mul_pow
abbrev m9:=@card_biUnion_le
abbrev n0:=@sum_subset
abbrev n1:=@mem_insert
abbrev n2:=@integrableOn_const
abbrev n3:=@zero_lt_one
abbrev n4:=@sum_eq_zero
abbrev n5:=@one_le_rpow
abbrev n6:=@norm_zero
abbrev n7:=@integral_biUnion_finset
abbrev n8:=@sum_mul
abbrev n9:=@setIntegral_union
abbrev o0:=@log_lt_log_iff
abbrev o1:=@log_div
abbrev o2:=@integral_congr_ae
abbrev o3:=@hasDerivAt_log
abbrev o4:=@sum_Ico_succ_top
abbrev o5:=@sq_abs
abbrev o6:=@fourierIntegral_convergent_iff
abbrev o7:=@sum_singleton
abbrev o8:=@single_le_sum
abbrev o9:=@rpow_neg
abbrev p0:=@mul_zero
abbrev p1:=@mul_rpow
abbrev p2:=@mul_ne_zero
abbrev p3:=@integral_Ico_eq_integral_Ioc
abbrev p4:=@continuousOn_id
abbrev p5:=@Finset.prod_le_prod
abbrev p6:=@mem_Ioo
abbrev p7:=@map_mul
abbrev p8:=@abs_neg
abbrev p9:=@mul_assoc
abbrev r0:=@sum_insert
abbrev r1:=@one_le_exp
abbrev r2:=@one_le_div
abbrev r3:=@log_le_log_iff
abbrev r4:=@integral_finsetSum
abbrev r5:=@abs_nonneg
abbrev r6:=@zero_le_one
abbrev r7:=@sub_le_iff_le_add
abbrev r8:=@smul_eq_mul
abbrev r9:=@sum_fiberwise_of_maps_to
abbrev s0:=@zero_rpow
abbrev s1:=@zero_add
abbrev s2:=@sum_image
abbrev s3:=@eventually_atTop
abbrev s4:=@ae_of_all
abbrev s5:=@one_mul
abbrev s6:=@mul_lt_mul_of_pos_left
abbrev s7:=@continuous_fourierChar
abbrev s8:=@abs_mul
abbrev s9:=@abs_div
abbrev t0:=@card_le_card_of_injOn
abbrev t1:=@true_and
abbrev t2:=@sum_mul_sum
abbrev t3:=@sub_eq_add_neg
abbrev t4:=@mem_biUnion
abbrev t5:=@lt_or_ge
abbrev t6:=@inv_mul_eq_div
abbrev t7:=@hasDerivAt_inv
abbrev t8:=@exp_nat_mul
abbrev t9:=@Icc_subset_Icc
abbrev u0:=@rpow_zero
abbrev u1:=@mem_range
abbrev u2:=@map_sum
abbrev u3:=@exp_add
abbrev u4:=@eventually_ge_atTop
abbrev u5:=@abs_of_nonpos
abbrev u6:=@prod_const
abbrev u7:=@prod_congr
abbrev u8:=@le_rfl
abbrev u9:=@iteratedDeriv_succ
abbrev v0:=@zero_mul
abbrev v1:=@sum_nbij
abbrev v2:=@rpow_add_one
abbrev v3:=@norm_div
abbrev v4:=@iteratedDeriv_one
abbrev v5:=@iteratedDeriv_eq_iteratedFDeriv
abbrev v6:=@prod_inv_distrib
abbrev v7:=@mem_erase
abbrev v8:=@lt_min
abbrev v9:=@continuous_inner
abbrev w0:=@card_univ
abbrev w1:=@sqrt_nonneg
abbrev w2:=@iteratedDeriv_const_mul_field
abbrev w3:=@summable_geometric_of_lt_one
abbrev w4:=@integral_Icc_eq_integral_Ioc
abbrev w5:=@rpow_lt_rpow_of_exponent_lt
abbrev w6:=@integrableOn_Ioi_rpow_of_lt
abbrev w7:=@div_pow
abbrev w8:=@div_le_div_iff_of_pos_right
abbrev w9:=@norm_pow
abbrev x0:=@norm_neg
abbrev x1:=@lt_or_gt_of_ne
abbrev x2:=@log_lt_log
abbrev x3:=@le_or_gt
abbrev x4:=@le_min_iff
abbrev x5:=@inner_self_eq_norm_sq_to_K
abbrev x6:=@hasDerivAt_pow
abbrev x7:=@eq_or_lt_of_le
abbrev x8:=@add_neg_cancel
abbrev x9:=@sq_sum_le_card_mul_sum_sq
abbrev y0:=@not_nonempty_iff_eq_empty
abbrev y1:=@tsum_geometric_of_lt_one
abbrev y2:=@mul_div_assoc
abbrev y3:=@exists_nat_gt
abbrev y4:=@add_sum_erase
abbrev y5:=@sum_mul_sq_le_sq_mul_sq
abbrev y6:=@sin_pos_of_pos_of_lt_pi
abbrev y7:=@gt_iff_lt
abbrev y8:=@rpow_intCast
abbrev y9:=@pow_mul
abbrev z0:=@neg_neg
abbrev z1:=@lt_of_not_ge
abbrev z2:=@log_one
abbrev z3:=@le_mul_of_one_le_right
abbrev z4:=@integral_add
abbrev z5:=@dvd_mul_left
abbrev z6:=@abs_sub_comm
abbrev z7:=@abs_le
abbrev z8:=@measurableSet_biInter
abbrev z9:=@zero_sub
abbrev A1:=@two_ne_zero
abbrev A2:=@sum_ite_eq'
abbrev A3:=@mul_one_div
abbrev A4:=@lt_trans
abbrev A5:=@le_abs_self
abbrev A6:=@eq_or_ne
abbrev A7:=@setIntegral_nonneg
abbrev A8:=@neg_le_neg
abbrev A9:=@fourier_eq
abbrev B1:=@continuousOn_const
abbrev B5:=@sq_sqrt
abbrev B6:=@sin_sq_add_cos_sq
abbrev B7:=@one_pow
abbrev B8:=@min'_le
abbrev Gj:=@intervalIntegral.integral_eq_sub_of_hasDerivAt
abbrev Gk:=@Nat.cast_nonneg
abbrev Gl:=@Complex.norm_real
abbrev Gm:=@Nat.floor_le
abbrev Gn:=@Nat.mul_div_cancel'
abbrev Go:=@Nat.lt_floor_add_one
abbrev Gp:=@intervalIntegral.integral_add_adjacent_intervals
abbrev Gq:=@intervalIntegral.integral_of_le
abbrev Gr:=@intervalIntegral.integral_nonneg
abbrev Gs:=@Nat.le_induction
abbrev Gt:=@Nat.le_floor
abbrev Gu:=@intervalIntegral.integral_const_mul
abbrev Gv:=@Complex.norm_exp_ofReal_mul_I
abbrev Gw:=@Nat.cast_sub
abbrev Gx:=@Nat.lt_of_le_of_lt
abbrev Gy:=@Nat.cast_mul
abbrev Gz:=@intervalIntegral.norm_integral_le_of_norm_le_const
abbrev HA:=@ContinuousOn.intervalIntegrable_of_Icc
abbrev HB:=@Complex.normSq_eq_norm_sq
abbrev HC:=@Continuous.intervalIntegrable
abbrev HD:=@Nat.div_dvd_of_dvd
abbrev HE:=@intervalIntegral.integral_mono_on
abbrev HF:=@Nat.sub_le
abbrev HG:=@Real.pi_ne_zero
abbrev HH:=@Real.pi_pos
abbrev HI:=@Set.disjoint_left
abbrev HJ:=@Nat.succ_le_of_lt
abbrev HK:=@Complex.conj_ofReal
abbrev HL:=@Set.uIcc_of_le
abbrev HM:=@Nat.pos_of_ne_zero
abbrev HN:=@Nat.add_sub_cancel
abbrev HO:=@Nat.eq_of_mul_eq_mul_left
abbrev HP:=@Complex.exp_add
abbrev HQ:=@Nat.pow_le_pow_right
abbrev HR:=@Nat.le_succ
abbrev HS:=@Nat.le_ceil
abbrev HT:=@intervalIntegral.integral_const
abbrev HU:=@Nat.count_eq_card_filter_range
abbrev HV:=@intervalIntegral.integral_sub
abbrev HW:=@Nat.coprime_primes
abbrev HX:=@Nat.cast_zero
abbrev HY:=@Nat.le_div_iff_mul_le
abbrev HZ:=@Nat.mul_div_right
abbrev Ha:=@Fin.snoc_castSucc
abbrev Hb:=@Continuous.integrableOn_Ioc
abbrev Hc:=@Nat.prime_dvd_prime_iff_eq
abbrev Hd:=@Nat.mul_pos
abbrev He:=@Nat.eq_of_mul_eq_mul_right
abbrev Hf:=@Nat.add_le_add_right
abbrev Hg:=@Nat.card_Ioc
abbrev Hh:=@Nat.card_Icc
abbrev Hi:=@Fintype.card_fin
abbrev Hj:=@Complex.mul_conj
abbrev Hk:=@Complex.exp_conj
abbrev Hl:=@Nat.cast_div_le
abbrev Hm:=@Fin.ext
abbrev Hn:=@Complex.ofReal_one
abbrev Ho:=@Set.Ioc_subset_Icc_self
abbrev Hp:=@Set.mem_ofPred_eq
abbrev Hq:=@Nat.factorial_pos
abbrev Hr:=@Nat.div_div_eq_div_mul
abbrev Hs:=@Nat.cast_one
abbrev Ht:=@Nat.cast_div
abbrev Hu:=@Int.floor_mono
abbrev Hv:=@Complex.re_sum
abbrev Hw:=@Complex.ofRealLI_apply
abbrev Hx:=@Complex.conj_I
abbrev Hy:=@ContinuousAt.continuousWithinAt
abbrev Hz:=@ContinuousOn.mul
abbrev IA:=@Nat.cast_prod
abbrev IB:=@intervalIntegral.integral_add
abbrev IC:=@Nat.div_add_mod
abbrev ID:=@Set.mem_iUnion
abbrev IE:=@Nat.not_prime_zero
abbrev IF:=@Nat.floor_le_floor
abbrev IG:=@Complex.ofReal_sum
abbrev IH:=@Complex.ofReal_mul
abbrev II:=@Complex.norm_I
abbrev IJ:=@intervalIntegral.norm_integral_le_integral_norm
abbrev IK:=@Nat.dvd_lcm_right
abbrev IL:=@Complex.ofReal_re
abbrev IM:=@Complex.norm_conj
abbrev IN:=@Set.Ioc_union_Ioi_eq_Ioi
abbrev IP:=@Set.Icc_subset_Icc_right
abbrev IQ:=@Nat.le_of_dvd
abbrev IR:=@Nat.mul_div_cancel_left
abbrev IS:=@Nat.eq_zero_of_not_pos
abbrev IT:=@VectorFourier.fourierIntegral_continuous
abbrev IU:=@Nat.div_lt_iff_lt_mul
abbrev IV:=@Nat.lcm_dvd
abbrev IW:=@Nat.div_le_div_right
abbrev IX:=@Int.lt_floor_add_one
abbrev IY:=@EReal.coe_le_coe_iff
abbrev IZ:=@Complex.ofReal_zero
abbrev Ia:=@intervalIntegral.integral_finsetSum
abbrev Ib:=@intervalIntegral.integral_comp_neg
abbrev Ic:=@Nat.mod_lt
abbrev Ie:=@Nat.floor_le_of_le
abbrev If:=@Nat.div_mul_cancel
abbrev Ig:=@Set.mem_inter_iff
abbrev Ih:=@Nat.lt_succ_of_le
abbrev Ii:=@Nat.floor_natCast
abbrev Ij:=@Nat.cast_add
abbrev Ik:=@ContinuousOn.locallyIntegrableOn
abbrev Il:=@Complex.I_ne_zero
abbrev Im:=@intervalIntegral.integral_congr
abbrev In:=@Nat.lt_succ_self
abbrev Io:=@Nat.dvd_lcm_left
abbrev Ip:=@Nat.zero_le
abbrev Iq:=@Option.some.inj
abbrev Ir:=@Ne.symm
abbrev Is:=@Nat.one_le_pow
abbrev It:=@Set.Ioc_disjoint_Ioi_same
abbrev Iu:=@Fin.sum_univ_eq_sum_range
abbrev Iv:=@Set.mem_union
abbrev Iw:=@Nat.exists_eq_add_of_le'
abbrev Ix:=@Fin.snoc_last
abbrev Iy:=@EReal.coe_div
abbrev Iz:=@Set.indicator_of_notMem
abbrev JA:=@Int.floor_le
abbrev JB:=@Complex.abs_im_le_norm
abbrev JC:=@Set.inter_subset_left
abbrev JD:=@Set.mem_Ioi
abbrev JE:=@Set.indicator_of_mem
abbrev JF:=@Nat.factorial_le_pow
abbrev JG:=@EReal.coe_lt_coe_iff
abbrev JH:=@Complex.ofReal_ofNat
abbrev JI:=@Nat.pow_log_le_self
abbrev JJ:=@Nat.mul_le_mul_left
abbrev JK:=@Nat.lt_two_pow_self
abbrev JL:=@Nat.ceil_lt_add_one
abbrev JM:=@Nat.mul_div_cancel
abbrev JN:=@Complex.re_le_norm
abbrev JO:=@Complex.ofReal_sin
abbrev JP:=@Complex.ofReal_cos
abbrev JQ:=@Complex.norm_ofNat
abbrev Ny:=@div_le_div_iff₀
abbrev Nz:=@div_le_div₀
abbrev OA:=@div_le_iff₀
abbrev OB:=@div_le_one_of_le₀
abbrev OC:=@div_lt_iff₀
abbrev OD:=@le_div_iff₀
abbrev OE:=@lt_div_iff₀
abbrev OF:=@mul_div_cancel_right₀
abbrev OG:=@one_le_pow₀
abbrev OH:=@pow_le_pow_left₀
abbrev OI:=@pow_le_pow_right₀
abbrev NX:=@HasDerivAt
abbrev Nj:=@Continuous
abbrev Nm:=@ContinuousOn
abbrev Nx:=@IntervalIntegrable
abbrev OJ:=@IntegrableOn
abbrev OK:=@ContDiffAt
abbrev OL:=@MeasurableSet
abbrev ON:=@Integrable
abbrev OO:=@Tendsto
abbrev B:=@Fin
abbrev OQ:=@Finset
abbrev OR:=@Complex.I
noncomputable abbrev OS:=@Complex.exp
abbrev OT:=@Set.Icc
abbrev OU:=@Nat.Prime
abbrev OV:=@Nat.factorial
abbrev OW:=@Set.Ioi
abbrev OX:=@Set.Ioc
abbrev OY:=@Set.Ico
abbrev OZ:=@Nat.count
abbrev Ob:=@Nat.lcm
abbrev Od:=@Nat.Coprime
abbrev Oe:=@Set.Iic
abbrev Og:=@Fintype.piFinset
abbrev Oh:=@Set.InjOn
noncomputable abbrev Oi:=@Chebyshev.theta
abbrev Oj:=@RCLike.re
namespace Erdos1201.Ws54
noncomputable def q0 (l:G) (k:ℕ):Set ℕ:=
 { n:ℕ |
  ((sSup {p:ℕ | p.Prime/\p∣ ∏i∈range (k+1), (n+i)}:ℕ):G)>(n:G)^(1-l)}
noncomputable def q1 (X k:ℕ) (l:G):OQ ℕ:=
 (Ico X (2*X)).filter fun n=>
  ∀i≤ k,∀p:ℕ,p.Prime->p∣(n+i)->(p:G)<=((2*X:ℕ):G)^(1-l)
theorem q2 (l:G) (k:ℕ):0∉q0 l k:=by
 intro h0;simp only[q0,Hp,HX,y7] at h0
 have Q2:(∏i∈range (k+1), (0+i))=0:=
  prod_eq_zero (u1.mpr (Nat.zero_lt_succ k)) (by simp)
 rw[Q2] at h0;have kq: ¬BddAbove {p:ℕ | p.Prime/\p∣0}:=by intro ⟨b,hb⟩;obtain ⟨p,kp,C8⟩ :=Nat.exists_infinite_primes (b+1);have hle:p<=b:=hb ⟨C8,dvd_zero p⟩;omega
 have tK:sSup {p:ℕ | p.Prime/\p∣0}=0:=
  Nat.sSup_of_not_bddAbove kq
 rw[tK,HX] at h0;exact not_lt_of_ge (j7 u8 (1-l)) h0
theorem q3 {l:G} {k n:ℕ} (T:1<=n): n∈q0 l k↔ ∃i≤ k,∃p:ℕ,p.Prime/\p∣(n+i)/\(n:G)^(1-l)<(p:G):=by
 set M:ℕ:= ∏i∈range (k+1), (n+i);set S:Set ℕ:={p:ℕ | p.Prime/\p∣M};have Z9:0< M:=prod_pos fun i _=>by omega
 have mx:BddAbove S:= ⟨M,fun p F=>IQ Z9 F.2⟩;constructor
 · intro cE
   simp only[q0,Hp,y7] at cE
   change (n:G)^(1-l)<((sSup S:ℕ):G) at cE
   have bO:0< sSup S:=by
    have h0:(0:G)<((sSup S:ℕ):G):=
      g5 (j7 (Gk n) (1-l)) cE
    exact_mod_cast h0
   have gF:S.Nonempty:=by by_contra hne;rw[Set.not_nonempty_iff_eq_empty] at hne;rw[hne,csSup_empty] at bO;exact lt_irrefl 0 bO
   have ir:sSup S∈S:=Nat.sSup_mem gF mx
   obtain ⟨C8,Y7⟩ :=ir
   have hp_irred:Prime (sSup S):=Nat.prime_iff.mp C8
   obtain ⟨i,lp,rG⟩ :=(hp_irred.dvd_finsetProd_iff (fun i=>n+i)).mp Y7
   exact ⟨i,Nat.lt_succ_iff.mp (u1.mp lp),sSup S,C8,rG,cE⟩
 · rintro ⟨i,lq,p,C8,Y7,pY⟩
   simp only[q0,Hp,y7]
   change (n:G)^(1-l)<((sSup S:ℕ):G)
   have cD:p∈S:=by refine ⟨C8,dvd_trans Y7 ?_⟩;exact dvd_prod_of_mem (fun j=>n+j) (u1.mpr (Ih lq))
   have gf:(p:G)<=((sSup S:ℕ):G):=by exact_mod_cast le_csSup mx cD
   exact a1 pY gf
theorem q4 {MH Mr:G} {k:ℕ} (NQ:MH<=Mr): q0 MH k⊆q0 Mr k:=by
 intro n T;have uh:n≠0:=fun h=>q2 MH k (h▸T);have rk:(1:G)<=(n:G):=by exact_mod_cast HM uh
 simp only[q0,Hp,y7] at T⊢;have E7:1-Mr<=1-MH:=by linarith
 exact g5 (Ok rk E7) T
theorem q5 {A Ol:Set ℕ} (zP:A⊆Ol): atTop.liminf (fun x:ℕ=>(((OZ (· ∈A) x:G)/(x:G)):EReal))<= atTop.liminf (fun x:ℕ=>(((OZ (· ∈Ol) x:G)/(x:G)):EReal)):=by
 refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
 refine Eventually.of_forall fun x=>?_;rw[<- Iy,<-Iy,IY];apply b3 _ (Gk x);have xo:OZ (· ∈A) x<=OZ (· ∈Ol) x:=by simp only[OZ];rw[HU,HU];refine c9 fun n T=>?_;rw[a3] at T⊢;exact ⟨T.1,zP T.2⟩
 exact_mod_cast xo
def q6 (m:ℕ): ∑j∈range (m+1),2^j<=2*2^m:=by
 induction m with
 | zero=>simp
 | succ m ih=>
  rw[sum_range_succ];have O4:2^(m+1)=2*2^m:=by ring
  omega
def q7 {l:G} {X k n:ℕ} (NQ:l<=1) (hX:1<=X) (R1:n∈Ico X (2*X)) (eZ:n∉q0 l k): n∈q1 X k l:=by
 rw[q1,a3];refine ⟨R1,fun i hi p C8 Y7=>?_⟩;have F3:1<=n:=a6 hX (k0.mp R1).1;have bS:n< 2*X:=(k0.mp R1).2;have nX:(p:G)<=(n:G)^(1-l):=by by_contra hlt;exact eZ ((q3 F3).mpr ⟨i,hi,p,C8,Y7,z1 hlt⟩)
 have aL:(n:G)^(1-l)<=((2*X:ℕ):G)^(1-l):=
  e5 (Gk n) (by exact_mod_cast a4 bS) (by linarith)
 exact a6 nX aL
def q8 {η:EReal} {δ:G} (Mb:0< η) (Lt:(δ:EReal)< η): (1-η:EReal)<=((1-δ:G):EReal):=by
 cases η with
 | bot=>exact absurd Mb (not_lt_bot)
 | top=>
  have wq:(1:EReal)- ⊤ = ⊥ :=by simp
  rw[wq];exact bot_le
 | coe Oo=>
  have hδr:δ< Oo:=EReal.coe_lt_coe_iff.mp Lt;have C9:(1:EReal)-(Oo:EReal)=((1-Oo:G):EReal):=by rw[<- EReal.coe_one,<-EReal.coe_sub]
  rw[C9,IY];linarith
theorem q9 (mc: ∀l:G,0< l->l< 1/4->∀η:G,0< η-> ∃k:ℕ,∃KG:ℕ,∀X≥ KG,(#(q1 X k l):G)<=(η/2)*(X:G)): ∀(l:G),l> 0->∀(η:EReal),η> 0->∃k:ℕ, atTop.liminf (fun x:ℕ=> (((OZ (· ∈q0 l k) x:G)/(x:G)):EReal))≥(1-η:EReal):=by
 intro l NQ η Mb;set LG:G:=min l (1/8);have Mm:0< LG:=v8 NQ (by norm_num)
 have NA:LG< 1/4:=g5 (j6 l (1/8)) (by norm_num)
 have Mz:LG<=l:=j2 l (1/8);obtain ⟨δ,KX,NP⟩ :=EReal.exists_between_coe_real Mb;have LU:0< δ:=by rw[<- EReal.coe_zero,JG] at KX;exact KX
 obtain ⟨k,KG,Kv⟩ :=mc LG Mm NA (δ/2) (half_pos LU);refine ⟨k,?_⟩
 have K5:
    atTop.liminf (fun x:ℕ=>(((OZ (· ∈q0 LG k) x:G)/(x:G)):EReal))<=
      atTop.liminf (fun x:ℕ=>(((OZ (· ∈q0 l k) x:G)/(x:G)):EReal)):=
  q5 (q4 Mz)
 have vU:(1-η:EReal)<=((1-δ:G):EReal):=q8 Mb NP;refine a6 vU (a6 ?_ K5);refine le_liminf_of_le (by isBoundedDefault) ?_
 set Jj:ℕ:=KG;obtain ⟨N,hN⟩ :=y3 ((2^Jj:G)/(δ/2));set Nn:ℕ:=max (2^Jj) N;refine s3.mpr ⟨Nn,fun x e=>?_⟩;have gV:2^Jj<=x:=a6 (b2 _ _) e;have nz:N<=x:=a6 (b4 _ _) e;have N7:0< x:=a1 (Nat.two_pow_pos Jj) gV;have dm:(0:G)<(x:G):=Nat.cast_pos.mpr N7;set m:ℕ:=Nat.log 2 x;have ie:2^m<=x:=JI 2 (Nat.ne_of_gt N7);set I9:OQ ℕ:=(range x).filter (fun n=>n∉q0 LG k)
 have C9:I9⊆
    range (2^Jj)∪(Icc Jj m).biUnion (fun j=>q1 (2^j) k LG):=by
  intro n T;rw[a3,u1] at T;obtain ⟨bS,eZ⟩ :=T;rw[i0];by_cases J1:n< 2^Jj
  · exact Or.inl (u1.mpr J1)
  · right
    have bT:2^Jj<=n:=le_of_not_gt J1
    have F3:0< n:=a1 (Nat.two_pow_pos Jj) bT
    set j:ℕ:=Nat.log 2 n
    rw[t4]
    refine ⟨j,d5.mpr ⟨Nat.le_log_of_pow_le (by norm_num) bT,
      Nat.log_mono_right (a4 bS)⟩,?_⟩
    have R1:n∈Ico (2^j) (2*2^j):=by
      rw[k0];refine ⟨JI 2 (Nat.ne_of_gt F3),?_⟩;have hlt:n< 2^(j+1):=Nat.lt_pow_succ_log_self (by norm_num) n
      simpa[pow_succ'] using hlt
    exact q7 (by linarith) Nat.one_le_two_pow R1 eZ
 have Z4: #I9<=2^Jj+ ∑j∈Icc Jj m,#(q1 (2^j) k LG):=by
  calc #I9
      <=#(range (2^Jj)∪(Icc Jj m).biUnion (fun j=>q1 (2^j) k LG)):=
        c9 C9
    _<=#(range (2^Jj))+ #((Icc Jj m).biUnion (fun j=>q1 (2^j) k LG)):=
        m7 _ _
    _<=2^Jj+ ∑j∈Icc Jj m,#(q1 (2^j) k LG):=by rw[card_range];exact Nat.add_le_add_left m9 _
 have dq:
    ∑j∈Icc Jj m,(#(q1 (2^j) k LG):G)<=(δ/2)*(x:G):=by
  have J6: ∀j∈Icc Jj m,
      (#(q1 (2^j) k LG):G)<=((δ/2)/2)*((2^j:ℕ):G):=by
    intro j hj;have uB:Jj<=j:=(d5.mp hj).1
    have vj:KG<=2^j:=
      a6 (a4 JK) (HQ (by norm_num) uB)
    exact Kv (2^j) vj
  have co: ∑j∈Icc Jj m,2^j<=2*2^m:=by
    have jW:Icc Jj m⊆range (m+1):=by intro j hj;exact u1.mpr (Ih (d5.mp hj).2)
    exact a6 (sum_le_sum_of_subset jW) (q6 m)
  have bw: ∑j∈Icc Jj m,((2^j:ℕ):G)<=2*(x:G):=by
    calc ∑j∈Icc Jj m,((2^j:ℕ):G)
        =((∑j∈Icc Jj m,2^j:ℕ):G):=by push_cast;rfl
      _<=((2*2^m:ℕ):G):=by exact_mod_cast co
      _=2*((2^m:ℕ):G):=by push_cast;rfl
      _<=2*(x:G):=by
          apply Ou _ (by norm_num)
          exact_mod_cast ie
  calc ∑j∈Icc Jj m,(#(q1 (2^j) k LG):G)
      <=∑j∈Icc Jj m,((δ/2)/2)*((2^j:ℕ):G):=
        a2 J6
    _=((δ/2)/2)* ∑j∈Icc Jj m,((2^j:ℕ):G):=by rw[<- b5]
    _<=((δ/2)/2)*(2*(x:G)):=
        Ou bw (by positivity)
    _=(δ/2)*(x:G):=by ring
 have du:((2^Jj:ℕ):G)<=(δ/2)*(x:G):=by
  have O:(2^Jj:G)<(δ/2)*(N:G):=by rw[OC (half_pos LU)] at hN;linarith
  have o:(N:G)<=(x:G):=by exact_mod_cast nz
  have h3:(δ/2)*(N:G)<=(δ/2)*(x:G):=
    Ou o (a4 (half_pos LU))
  have E8:((2^Jj:ℕ):G)=(2^Jj:G):=by push_cast;rfl
  rw[E8];exact a6 (a4 O) h3
 have hbad_real:(#I9:G)<=δ*(x:G):=by
  calc (#I9:G)
      <=((2^Jj+ ∑j∈Icc Jj m,#(q1 (2^j) k LG):ℕ):G):=by exact_mod_cast Z4
    _=((2^Jj:ℕ):G)+ ∑j∈Icc Jj m,(#(q1 (2^j) k LG):G):=by push_cast;rfl
    _<=(δ/2)*(x:G)+(δ/2)*(x:G):=e1 du dq
    _=δ*(x:G):=by ring
 have fr:OZ (· ∈q0 LG k) x+ #I9=x:=by
  simp only[OZ];rw[HU];have At:Disjoint ((range x).filter (fun n=>n∈q0 LG k)) I9:=by rw[disjoint_filter];intro n _ O o;exact o O
  have Y5:
      ((range x).filter (fun n=>n∈q0 LG k))∪I9=range x:=by ext n;simp only[I9,i0,a3];tauto
  rw[<- card_union_of_disjoint At,Y5,card_range]
 have ef:(1-δ)*(x:G)<=(OZ (· ∈q0 LG k) x:G):=by
  have hadd_real:(OZ (· ∈q0 LG k) x:G)+(#I9:G)=(x:G):=by exact_mod_cast fr
  linarith
 rw[<- Iy,IY,OD dm];exact ef
end Erdos1201.Ws54
namespace Erdos1201.Ws54
theorem Gi: ∃Ot:G,0< Ot/\ ∀x:G,2<=x-> (Nat.primeCounting ⌊x⌋₊ :G)<=Ot*x/log x:=by
 refine ⟨2*log 4+2,by positivity,fun x e=>?_⟩
 have eF:1< x:=by linarith
 have bu:0< x:=by linarith
 have Q4:0< log x:=j1 eF;have dD:=Chebyshev.pi_le_log4_mul_div eF;have bM:log √x=log x/2:=log_sqrt bu.le;have D3:log x<=2* √x:=by have O:=b7 (sqrt_pos.mpr bu);linarith[bM]
 have jZ: √x<=2*x/log x:=by
  rw[OD Q4]
  calc
    √x*log x<=√x*(2* √x):=
      Ou D3 (w1 x)
    _=2*(√x* √x):=by ring
    _=2*x:=by rw[m3 bu.le]
 calc
   (Nat.primeCounting ⌊x⌋₊ :G)<=log 4*x/log √x+ √x:=dD
   _=2*log 4*x/log x+ √x:=by rw[bM];ring
   _<=2*log 4*x/log x+2*x/log x:=by linarith
   _=(2*log 4+2)*x/log x:=by ring
def Gh (M N:ℕ) (hM:1<=M) (hMN:M<=N): ∑n∈Ioc M N,(1:G)/(n:G)<=log ((N:G)/(M:G)):=by
 induction N,hMN using Gs with
 | base=>
  simp[div_self (show (M:G)≠0 by positivity)]
 | succ k hk ih=>
  have M6:(0:G)<(k:G):=by exact_mod_cast (show 0< k by omega)
  have N0:(0:G)<((k+1:ℕ):G):=by positivity
  have Z9:(0:G)<(M:G):=by positivity
  have Ao:(1:G)/((k+1:ℕ):G)<=log (((k+1:ℕ):G)/(k:G)):=by
    have O:=b7 (l2 M6 N0)
    have o:log ((k:G)/((k+1:ℕ):G))=
        -log (((k+1:ℕ):G)/(k:G)):=by rw[<- log_inv,inv_div]
    rw[o] at O;have h3:(k:G)/((k+1:ℕ):G)-1= -((1:G)/((k+1:ℕ):G)):=by push_cast;field_simp;ring
    linarith
  rw[m2 hk]
  calc
    ∑n∈Ioc M k,(1:G)/(n:G)+(1:G)/((k+1:ℕ):G)
      <=log ((k:G)/(M:G))+log (((k+1:ℕ):G)/(k:G)):=
        e1 ih Ao
    _=log (((k:G)/(M:G))*(((k+1:ℕ):G)/(k:G))):=
        (d6 (l2 M6 Z9).ne' (l2 N0 M6).ne').symm
    _=log (((k+1:ℕ):G)/(M:G)):=by congr 1;field_simp
theorem Fk (M N:ℕ) (hM:1<=M) (hMN:M<=N): ∑n∈Ioc M N,(1:G)/(n:G)<=log ((N:G)/(M:G))+1/(M:G):=by
 have O:=Gh M N hM hMN;have o:(0:G)<=1/(M:G):=by positivity
 linarith
def Gg (P N:ℕ) (hP:1<=P) (hPN:P<=N): ∑n∈Ioc P N,(1:G)/((n:G)^2)<=1/(P:G)-1/(N:G):=by
 induction N,hPN using Gs with
 | base=>simp
 | succ k hk ih=>
  have M6:(0:G)<(k:G):=by exact_mod_cast (show 0< k by omega)
  have N0:(0:G)<((k+1:ℕ):G):=by positivity
  have Ao:(1:G)/(((k+1:ℕ):G)^2)<=1/(k:G)-1/((k+1:ℕ):G):=by
    have G3:1/(k:G)-1/((k+1:ℕ):G)=
        1/((k:G)*((k+1:ℕ):G)):=by push_cast;field_simp;ring
    rw[G3];gcongr;rw[sq];gcongr;omega
  rw[m2 hk];linarith
theorem Fj (P N:ℕ) (hP:2<=P): ∑p∈(Ioc P N).filter OU,(1:G)/((p:G)^2)<=2/(P:G):=by
 have C9:
    ∑p∈(Ioc P N).filter OU,(1:G)/((p:G)^2)<=
    ∑n∈Ioc P N,(1:G)/((n:G)^2):=
  c3 (e0 _ _) fun _ _ _=>by positivity
 rcases x3 N P with zA | hPN
 · rw[g6 zA,filter_empty,l3]
   positivity
 · have O:=Gg P N (by omega) hPN.le
   have o:(0:G)<=1/(N:G):=by positivity
   have h3:(0:G)<=1/(P:G):=by positivity
   have h4:(2:G)/(P:G)=2*(1/(P:G)):=by ring
   linarith
def Gf {n:ℕ} (T:1<=n): (n:G)*log (n:G)-(n:G)<=log (n.factorial:G)/\ log (n.factorial:G)<=(n:G)*log (n:G):=by
 constructor
 · have vZ:=Stirling.le_log_factorial_stirling (n:=n) (by omega)
   have hlogn:0<=log (n:G):=d3 (by exact_mod_cast T)
   have xX:(1:G)<=2*π:=by linarith[two_le_pi]
   have hlog2pi:0<=log (2*π):=d3 xX
   linarith
 · have as:(n.factorial:G)<=(n:G)^n:=by exact_mod_cast JF n
   have R4:(0:G)<(n.factorial:G):=by exact_mod_cast Hq n
   calc
     log (n.factorial:G)<=log ((n:G)^n):=a7 R4 as
     _=(n:G)*log (n:G):=f4 (n:G) n
def Ge (n:ℕ): ∑m∈Icc 2 n,(1:G)/((m:G)* √(m:G))<=2:=by
 rcases t5 n 2 with T | T
 · rw[Icc_eq_empty (by omega),l3]
   norm_num
 · have aG:
      ∑m∈Icc 2 n,(1:G)/((m:G)* √(m:G))<=
      2/ √(1:G)-2/ √(n:G):=by
    induction n,T using Gs with
    | base=>
      simp only[Icc_self,o7,Nat.cast_ofNat,sqrt_one,div_one];have hsqrt2_pos:0< √(2:G):=sqrt_pos.mpr (by norm_num)
      have hsq2: √(2:G)* √(2:G)=2:=m3 (by norm_num)
      have uQ:(2:G)/ √(2:G)= √(2:G):=by rw[div_eq_iff hsqrt2_pos.ne'];linarith
      have hge:(5/4:G)<=√(2:G):=le_sqrt_of_sq_le (by norm_num)
      rw[uQ,OA (by positivity)]
      nlinarith
    | succ k hk ih=>
      have M6:(0:G)<(k:G):=by positivity
      have N0:(0:G)<((k+1:ℕ):G):=by positivity
      have hsk_pos:0< √(k:G):=sqrt_pos.mpr M6;have hsk1_pos:0< √((k+1:ℕ):G):=sqrt_pos.mpr N0
      have qQ: √(k:G)<=√((k+1:ℕ):G):=
        sqrt_le_sqrt (by exact_mod_cast HR k)
      have ka:(√((k+1:ℕ):G)- √(k:G))*(√((k+1:ℕ):G)+ √(k:G))=1:=by have O:=m3 N0.le;have o:=m3 M6.le;push_cast at O⊢;nlinarith
      have Ao:
          (1:G)/(((k+1:ℕ):G)* √((k+1:ℕ):G))<=
          2/ √(k:G)-2/ √((k+1:ℕ):G):=by
        have hdenom:
            √(k:G)* √((k+1:ℕ):G)*(√((k+1:ℕ):G)+ √(k:G))<=
            2*(((k+1:ℕ):G)* √((k+1:ℕ):G)):=by
          have O: √(k:G)* √((k+1:ℕ):G)<=√((k+1:ℕ):G)* √((k+1:ℕ):G):=
            Om qQ hsk1_pos.le
          have o: √((k+1:ℕ):G)* √((k+1:ℕ):G)=((k+1:ℕ):G):=
            m3 N0.le
          have h3: √((k+1:ℕ):G)+ √(k:G)<=2* √((k+1:ℕ):G):=by linarith
          calc
            √(k:G)* √((k+1:ℕ):G)*(√((k+1:ℕ):G)+ √(k:G))
              <=((k+1:ℕ):G)*(2* √((k+1:ℕ):G)):=
                b1 (O.trans_eq o) h3 (by positivity) N0.le
            _=2*(((k+1:ℕ):G)* √((k+1:ℕ):G)):=by ring
        have ec:
            2/ √(k:G)-2/ √((k+1:ℕ):G)=
            2/(√(k:G)* √((k+1:ℕ):G)*(√((k+1:ℕ):G)+ √(k:G))):=by
          have hsum_pos:0< √((k+1:ℕ):G)+ √(k:G):=by positivity
          field_simp;linarith[ka]
        rw[ec];rw[Ny (by positivity) (by positivity)]
        linarith
      rw[sum_Icc_succ_top (by omega)]
      linarith
   have S4:(0:G)<=2/ √(n:G):=by positivity
   simp only[sqrt_one,div_one] at aG
   linarith
def Gd (n:ℕ): ∑p∈(Icc 1 n).filter OU, log (p:G)/((p:G)*((p:G)-1))<=8:=by
 have C9:(Icc 1 n).filter OU⊆Icc 2 n:=by intro p F;simp only[a3,d5] at F⊢;exact ⟨F.2.two_le,F.1.2⟩
 have J6: ∀p∈(Icc 1 n).filter OU,
    log (p:G)/((p:G)*((p:G)-1))<=
    4*((1:G)/((p:G)* √(p:G))):=by
  intro p F;have ri:2<=p:=(a3.mp F).2.two_le;have F0:(0:G)<(p:G):=by positivity
  have hp2r:(2:G)<=(p:G):=by exact_mod_cast ri
  have bV:log (p:G)<=2* √(p:G):=by have O:=b7 (sqrt_pos.mpr F0);have o:log √(p:G)=log (p:G)/2:=log_sqrt F0.le;linarith
  have hpm1:(p:G)/2<=(p:G)-1:=by linarith
  have dC:(0:G)<(p:G)-1:=by linarith
  have hsq: √(p:G)* √(p:G)=(p:G):=m3 F0.le
  calc
    log (p:G)/((p:G)*((p:G)-1))
      <=(2* √(p:G))/((p:G)*((p:G)/2)):=by gcongr
    _=4*((1:G)/((p:G)* √(p:G))):=by have yK: √(p:G)≠0:=(sqrt_pos.mpr F0).ne';field_simp;nlinarith[hsq]
 calc
   ∑p∈(Icc 1 n).filter OU,
       log (p:G)/((p:G)*((p:G)-1))
     <=∑p∈(Icc 1 n).filter OU,
         4*((1:G)/((p:G)* √(p:G))):=a2 J6
   _=4* ∑p∈(Icc 1 n).filter OU,
         (1:G)/((p:G)* √(p:G)):=(b5 ..).symm
   _<=4* ∑m∈Icc 2 n,(1:G)/((m:G)* √(m:G)):=by gcongr
   _<=4*2:=by
       exact Ou (Ge n) (by norm_num)
   _=8:=by norm_num
def Gc (n:ℕ): log (n.factorial:G)= ∑p∈(Icc 1 n).filter OU, (padicValNat p n.factorial:G)*log (p:G):=by
 have gu:n.factorial≠0:=Nat.factorial_ne_zero n
 have yV:n.factorial.primeFactors=(Icc 1 n).filter OU:=by
  ext p;simp only[Nat.mem_primeFactors,a3,d5];constructor
  · rintro ⟨F,H7,_⟩
    exact ⟨⟨F.one_le,F.dvd_factorial.mp H7⟩,F⟩
  · rintro ⟨⟨_,yU⟩,F⟩
    exact ⟨F,F.dvd_factorial.mpr yU,gu⟩
 have Q2:(n.factorial:G)=
    ∏p∈(Icc 1 n).filter OU,
      ((p:G)^(padicValNat p n.factorial)):=by
  have U9:n.factorial=
      ∏p∈(Icc 1 n).filter OU,p^(n.factorial.factorization p):=by
    rw[<- yV,<-Nat.prod_factorization_eq_prod_primeFactors,
      Nat.prod_factorization_pow_eq_self gu]
  conv_lhs=>rw[U9]
  push_cast;refine u7 rfl fun p F=>?_;rw[Nat.factorization_def _ (a3.mp F).2]
 rw[Q2,log_prod]
 · refine a0 rfl fun p _=>?_
   rw[f4]
 · intro p F
   have F0:(0:G)<(p:G):=by exact_mod_cast (a3.mp F).2.pos
   exact (j9 F0 _).ne'
def Gb {n:ℕ} (T:1<=n): |∑p∈(Icc 1 n).filter OU,log (p:G)/(p:G)- log (n:G)| <=9:=by
 have F3:(0:G)<(n:G):=by positivity
 let Ps:=(Icc 1 n).filter OU
 have bv: ∀p∈Ps,
    (padicValNat p n.factorial:G)=
      ((n/p:ℕ):G)+(padicValNat p (n/p).factorial:G):=by
  intro p F;have:Fact p.Prime:= ⟨(a3.mp F).2⟩
  have O:padicValNat p n.factorial=padicValNat p (p*(n/p)).factorial:=
    (padicValNat_mul_div_factorial n).symm
  have o:padicValNat p (p*(n/p)).factorial=
      padicValNat p (n/p).factorial+n/p:=
    padicValNat_factorial_mul (n/p)
  have h3:padicValNat p n.factorial=n/p+padicValNat p (n/p).factorial:=by omega
  exact_mod_cast h3
 have og:
    log (n.factorial:G)=
      ∑p∈Ps,((n/p:ℕ):G)*log (p:G)+
      ∑p∈Ps,(padicValNat p (n/p).factorial:G)*log (p:G):=by rw[Gc,<-d1];refine a0 rfl fun p F=>?_;rw[bv p F,add_mul]
 let E1:G:=(1/(n:G))*
    ∑p∈Ps,((n:G)/(p:G)-((n/p:ℕ):G))*log (p:G)
 let E2:G:=(1/(n:G))*
    ∑p∈Ps,(padicValNat p (n/p).factorial:G)*log (p:G)
 have hM_eq:
    ∑p∈Ps,log (p:G)/(p:G)-log (n.factorial:G)/(n:G)=
      E1-E2:=by
  have bJ:
      ∑p∈Ps,log (p:G)/(p:G)=
        (1/(n:G))* ∑p∈Ps,((n:G)/(p:G))*log (p:G):=by rw[b5];refine a0 rfl fun p _=>?_;field_simp
  rw[bJ,og];simp only[E1,E2]
  have ct:
      ∑p∈Ps,((n:G)/(p:G)-((n/p:ℕ):G))*log (p:G)=
      ∑p∈Ps,((n:G)/(p:G))*log (p:G)-
      ∑p∈Ps,((n/p:ℕ):G)*log (p:G):=by
    rw[<- j8];exact a0 rfl fun _ _=>by ring
  rw[ct];ring
 have hE1_nonneg:0<=E1:=by
  refine i4 (by positivity) (e6 fun p F=>?_)
  have C8:p.Prime:=(a3.mp F).2;have bV:0<=log (p:G):=d3 (by exact_mod_cast C8.one_le)
  have W0:((n/p:ℕ):G)<=(n:G)/(p:G):=Hl;exact i4 (by linarith) bV
 have hE1_le:E1<=log 4:=by
  have S3:
      ∑p∈Ps,((n:G)/(p:G)-((n/p:ℕ):G))*log (p:G)<=
        ∑p∈Ps,log (p:G):=by
    refine a2 fun p F=>?_;have C8:p.Prime:=(a3.mp F).2;have F0:(0:G)<(p:G):=by exact_mod_cast C8.pos
    have bV:0<=log (p:G):=d3 (by exact_mod_cast C8.one_le)
    have hrem:(n:G)/(p:G)-((n/p:ℕ):G)<=1:=by
      have od:=IC n p;have hmod_lt:((n%p:ℕ):G)<(p:G):=by exact_mod_cast Ic n C8.pos
      have E8:(n:G)=(p:G)*((n/p:ℕ):G)+((n%p:ℕ):G):=by exact_mod_cast od.symm
      rw[r7,OA F0];linarith
    nlinarith
  have gY: ∑p∈Ps,log (p:G)=Oi (n:G):=by rw[Oi,Chebyshev.theta,Ii];refine a0 ?_ fun _ _=>rfl;ext p;simp only[Ps,a3,d5,d7];exact ⟨fun ⟨⟨_,o⟩,F⟩ =>⟨⟨F.pos,o⟩,F⟩,fun ⟨⟨_,o⟩,F⟩ =>⟨⟨F.one_le,o⟩,F⟩⟩
  have gX:Oi (n:G)<=log 4*(n:G):=
    Chebyshev.theta_le_log4_mul_x F3.le
  calc
    E1<=(1/(n:G))* ∑p∈Ps,log (p:G):=by
      exact Ou S3 (by positivity)
    _=(1/(n:G))*Oi (n:G):=by rw[gY]
    _<=(1/(n:G))*(log 4*(n:G)):=
      Ou gX (by positivity)
    _=log 4:=by field_simp
 have hE2_nonneg:0<=E2:=by
  refine i4 (by positivity) (e6 fun p F=>?_)
  have bV:0<=log (p:G):=
    d3 (by exact_mod_cast (a3.mp F).2.one_le)
  positivity
 have hE2_le:E2<=8:=by
  have O0: ∀p∈Ps,
      (padicValNat p (n/p).factorial:G)*log (p:G)<=
        (n:G)*(log (p:G)/((p:G)*((p:G)-1))):=by
    intro p F;have C8:p.Prime:=(a3.mp F).2;have:Fact p.Prime:= ⟨C8⟩;have F0:(0:G)<(p:G):=by exact_mod_cast C8.pos
    have dC:(0:G)<(p:G)-1:=by
      have:(2:G)<=(p:G):=by exact_mod_cast C8.two_le
      linarith
    have bV:0<=log (p:G):=d3 (by exact_mod_cast C8.one_le)
    have hval_le:((p:G)-1)*(padicValNat p (n/p).factorial:G)<=((n/p:ℕ):G):=by
      rcases A6 (n/p) 0 with h0 | hne
      · simp[h0]
      · have hlt:=sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hne
        have E8:((p-1:ℕ):G)*(padicValNat p (n/p).factorial:G)<=
            ((n/p:ℕ):G):=by exact_mod_cast hlt.le
        rwa[Gw C8.one_le,Hs] at E8
    have W0:((n/p:ℕ):G)<=(n:G)/(p:G):=Hl
    have hv:(padicValNat p (n/p).factorial:G)<=
        (n:G)/((p:G)*((p:G)-1)):=by
      rw[OD (l5 F0 dC)]
      have O:((p:G)-1)*(padicValNat p (n/p).factorial:G)<=(n:G)/(p:G):=
        hval_le.trans W0
      have o:=(OD F0).mp O;linarith
    calc
      (padicValNat p (n/p).factorial:G)*log (p:G)
        <=((n:G)/((p:G)*((p:G)-1)))*log (p:G):=
          Om hv bV
      _=(n:G)*(log (p:G)/((p:G)*((p:G)-1))):=by ring
  calc
    E2<=(1/(n:G))* ∑p∈Ps,
          (n:G)*(log (p:G)/((p:G)*((p:G)-1))):=
        Ou (a2 O0) (by positivity)
    _= ∑p∈Ps,log (p:G)/((p:G)*((p:G)-1)):=by rw[<- b5,<-p9,one_div_mul_cancel F3.ne',s5]
    _<=8:=Gd n
 have hlog4_le:log 4<=8:=by
  have O:=b7 (show (0:G)< 4 by norm_num)
  linarith
 have rN:=Gf T;have hfac_div_lo:log (n:G)-1<=log (n.factorial:G)/(n:G):=by rw[OD F3];linarith[rN.1]
 have hfac_div_hi:log (n.factorial:G)/(n:G)<=log (n:G):=by rw[OA F3];linarith[rN.2]
 rw[z7];constructor<;> linarith
theorem Ga: ∃Ot:G,0< Ot/\ ∀x:G,2<=x-> |∑p∈(Icc 1 ⌊x⌋₊).filter OU,log p/(p:G)-log x| <=Ot:=by
 refine ⟨10,by norm_num,fun x e=>?_⟩
 have bu:0<=x:=by linarith
 have yY:2<=⌊x⌋₊ :=Gt e;have qb:1<=⌊x⌋₊ :=by omega
 have F3:(0:G)<(⌊x⌋₊ :G):=by positivity
 have U9:=Gb qb
 have bW:0<=log x-log (⌊x⌋₊ :G)/\
    log x-log (⌊x⌋₊ :G)<=1:=by
  constructor
  · have:log (⌊x⌋₊ :G)<=log x:=
      a7 F3 (Gm bu)
    linarith
  · rw[<- o1 (by linarith:x≠0) F3.ne']
    have O:=b7 (l2 (by linarith:0< x) F3)
    have o:x/(⌊x⌋₊ :G)-1<=1:=by
      have hlt:x<(⌊x⌋₊ :G)+1:=Go x;have hge:(1:G)<=(⌊x⌋₊ :G):=by exact_mod_cast qb
      rw[r7,OA F3];linarith
    linarith
 rw[z7] at U9⊢;constructor<;> linarith
def Fi {t:G} (ht:1< t): NX (fun u:G=>-(log u)⁻¹) (1/(t*log t^2)) t:=by
 have cn:t≠0:=by linarith
 have L8:log t≠0:=(j1 ht).ne';have O:NX log t⁻¹ t:=o3 cn
 have o:NX (fun u=>(log u)⁻¹) (-(t⁻¹)/log t^2) t:=
  O.inv L8
 have h3:NX (fun u=>-(log u)⁻¹) (-(-(t⁻¹)/log t^2)) t:=o.neg;convert h3 using 1;field_simp
def GZ {t:G} (ht:1< t): NX (fun u:G=>log (log u)) (1/(t*log t)) t:=by
 have cn:t≠0:=by linarith
 have L8:log t≠0:=(j1 ht).ne';have O:NX log t⁻¹ t:=o3 cn;have o:=O.log L8;convert o using 1;field_simp
def Fh {a:G} (ha:1< a): OJ (fun t:G=>1/(t*log t^2)) (OW a):=by
 refine integrableOn_Ioi_deriv_of_nonneg'
  (g:=fun u=>-(log u)⁻¹) (l:=0) ?_ ?_ ?_
 · intro t ht
   exact Fi (ha.trans_le ht)
 · intro t ht
   have ao:1< t:=ha.trans ht
   have Q4:0< log t:=j1 ao
   positivity
 · simpa using tendsto_log_atTop.inv_tendsto_atTop.neg
def GY {a:G} (ha:1< a): ∫t in OW a,1/(t*log t^2)=1/log a:=by
 have h:=integral_Ioi_of_hasDerivAt_of_nonneg'
  (g:=fun u=>-(log u)⁻¹) (l:=0)
  (fun t ht=>Fi (ha.trans_le ht))
  (fun t ht=>by
    have ao:1< t:=ha.trans ht;have Q4:0< log t:=j1 ao
    positivity)
  (by simpa using tendsto_log_atTop.inv_tendsto_atTop.neg)
 rw[h];simp[i3]
theorem GX: ∃(Ol Ot:G),0< Ot/\ ∀x:G,2<=x-> |∑p∈(Icc 1 ⌊x⌋₊).filter OU,(1:G)/(p:G)- log (log x)-Ol| <=Ot/log x:=by
 obtain ⟨C1,qA,xD⟩ :=Ga;let c:ℕ->G:=fun k=>if k.Prime then log (k:G)/(k:G) else 0;let A:G->G:=fun t=>∑k∈Icc 0 ⌊t⌋₊,c k;let Op:G->G:=fun t=>A t-log t;let g:G->G:=fun t=>Op t/(t*log t^2);have dl:c 0=0:=by simp[c,IE]
 have cc:c 1=0:=by simp[c,Nat.not_prime_one]
 have vN: ∀t:G,A t=
    ∑p∈(Icc 1 ⌊t⌋₊).filter OU,log (p:G)/(p:G):=by intro t;simp only[A,c,e7];rw[Icc_eq_cons_Ioc (Ip _),sum_cons];simp only[IE,↓reduceIte,s1];rfl
 have fB: ∀t:G,2<=t->|Op t| <=C1:=by intro t ht;simpa[Op,vN t] using xD t ht
 have hg_loc_A:LocallyIntegrableOn
    (fun t:G=>(1/(t*log t^2))*A t) (Set.Ici (2:G)):=by
  refine locallyIntegrableOn_mul_sum_Icc c (by norm_num) ?_
  refine Ik ?_ measurableSet_Ici;intro t ht;have ao:1< t:=a1 (by norm_num) ht
  have cn:t≠0:=by linarith
  have L8:log t≠0:=(j1 ao).ne';have O7:t*log t^2≠0:=p2 cn (g0 2 L8);exact Hy (by fun_prop)
 have fk:LocallyIntegrableOn
    (fun t:G=>1/(t*log t)) (Set.Ici (2:G)):=by
  refine Ik ?_ measurableSet_Ici;intro t ht;have ao:1< t:=a1 (by norm_num) ht
  have cn:t≠0:=by linarith
  have L8:log t≠0:=(j1 ao).ne';have O7:t*log t≠0:=p2 cn L8;exact Hy (by fun_prop)
 have oB:AEStronglyMeasurable g
    (volume.restrict (OW (2:G))):=by
  have C9:=(hg_loc_A.sub fk).aestronglyMeasurable.mono_set Set.Ioi_subset_Ici_self;refine C9.congr ?_;filter_upwards[ae_restrict_mem j4] with t ht;have ao:1< t:=A4 (by norm_num) ht
  have cn:t≠0:=by linarith
  have L8:log t≠0:=(j1 ao).ne';simp only[Pi.sub_apply,g,Op];field_simp
 have hg_int_Ioi2:OJ g (OW (2:G)):=by
  refine Integrable.mono'
    ((Fh (a:=2) (by norm_num)).const_mul C1)
    oB ?_
  filter_upwards[ae_restrict_mem j4] with t ht;have tf:2<=t:=a4 ht;have ao:1< t:=by linarith
  have cn:0< t:=by linarith
  have L8:0< log t:=j1 ao;rw[c4];simp only[g,s9,b9 (l5 cn (j9 L8 2))]
  calc
    |Op t| /(t*log t^2)<=C1/(t*log t^2):=
      b3 (fB t tf) (by positivity)
    _=C1*(1/(t*log t^2)):=by ring
 let gT:G:= ∫t in OW (2:G),g t;refine ⟨1-log (log 2)+gT,2*C1,by positivity,fun x e=>?_⟩
 have eF:1< x:=by linarith
 have bu:0< x:=by linarith
 have qf:0< log x:=j1 eF
 have dn:
    ∑p∈(Icc 1 ⌊x⌋₊).filter OU,(1:G)/(p:G)=
    ∑k∈Icc 0 ⌊x⌋₊, (log (k:G))⁻¹*c k:=by
  rw[Icc_eq_cons_Ioc (Ip _),sum_cons];simp only[HX,dl,p0,s1];rw[e7];refine a0 rfl fun k _=>?_;by_cases hk:k.Prime
  · have hlogk:log (k:G)≠0:=
      (j1 (by exact_mod_cast hk.one_lt)).ne'
    simp only[c,hk,↓reduceIte]
    field_simp
  · simp[c,hk]
 have R6: ∀t:G,1< t->
    deriv (fun u=>(log u)⁻¹) t= -(t*log t^2)⁻¹:=by
  intro t ht;have cn:t≠0:=by linarith
  have L8:log t≠0:=(j1 ht).ne'
  have hd:NX (fun u=>(log u)⁻¹) (-(t*log t^2)⁻¹) t:=by
    have O:=(o3 cn).inv L8;rwa[show-t⁻¹/log t^2= -(t*log t^2)⁻¹ by field_simp] at O
  exact hd.deriv
 have lX:
    ∑k∈Icc 0 ⌊x⌋₊, (log (k:G))⁻¹*c k=
      (log x)⁻¹*A x-
        ∫t in OX (2:G) x,deriv (fun u=>(log u)⁻¹) t*A t:=by
  refine sum_mul_eq_sub_integral_mul₁ c dl cc x (f:=fun u=>(log u)⁻¹) ?_ ?_
  · intro t ht
    have ao:1< t:=a1 (by norm_num) ht.1
    have cn:t≠0:=by linarith
    have L8:log t≠0:=(j1 ao).ne'
    fun_prop
  · refine (ContinuousOn.integrableOn_Icc (f:=fun t=>-(t*log t^2)⁻¹) fun t ht=>?_).congr_fun
      (fun t ht=>(R6 t (a1 (by norm_num) ht.1)).symm) measurableSet_Icc
    have ao:1< t:=a1 (by norm_num) ht.1
    have cn:t≠0:=by linarith
    have L8:log t≠0:=(j1 ao).ne'
    have O7:t*log t^2≠0:=p2 cn (g0 2 L8)
    exact Hy (by fun_prop)
 have ot:
    -(∫t in OX (2:G) x,deriv (fun u=>(log u)⁻¹) t*A t)=
      ∫t in OX (2:G) x,(1/(t*log t))+g t:=by
  rw[<- integral_neg];refine setIntegral_congr_fun k4 fun t ht=>?_;have ao:1< t:=A4 (by norm_num) ht.1
  have cn:t≠0:=by linarith
  have L8:log t≠0:=(j1 ao).ne';rw[R6 t ao];simp only[g,Op];field_simp;ring
 have V2:OJ (fun t:G=>1/(t*log t))
    (OX (2:G) x):=
  (fk.integrableOn_compact_subset Set.Icc_subset_Ici_self isCompact_Icc).mono_set
    Ho
 have bb:OJ g (OX (2:G) x):=
  hg_int_Ioi2.mono_set (Set.Ioc_subset_Ioi_self)
 have dX:OJ g (OW x):=
  hg_int_Ioi2.mono_set (Set.Ioi_subset_Ioi e)
 have dU:
    ∫t in OX (2:G) x,1/(t*log t)=
      log (log x)-log (log 2):=by
  rw[<- Gq e]
  refine Gj
    (f:=fun u=>log (log u)) ?_ ?_
  · intro t ht
    rw[HL e] at ht
    exact GZ (a1 (by norm_num) ht.1)
  · rw[intervalIntegrable_iff_integrableOn_Ioc_of_le e]
    exact V2
 have C6:gT=(∫t in OX (2:G) x,g t)+ ∫t in OW x,g t:=by
  have Y5:OW (2:G)=OX (2:G) x∪OW x:=
    (IN e).symm
  have At:Disjoint (OX (2:G) x) (OW x):=by rw[HI];intro t ao tf;exact not_lt.mpr ao.2 tf
  dsimp only[gT];rw[Y5,n9 At j4 bb dX]
 have jR: |∫t in OW x,g t| <=C1/log x:=by
  calc
    |∫t in OW x,g t|
      <=∫t in OW x,|g t| :=by
        simpa only[c4] using
          norm_integral_le_integral_norm (f:=g)
    _<=∫t in OW x,C1*(1/(t*log t^2)):=by
        refine e4 dX.abs
          ((Fh eF).const_mul C1) j4 fun t ht=>?_
        have tf:2<=t:=a6 e (a4 ht);have ao:1< t:=by linarith
        have cn:0< t:=by linarith
        have uo:0< log t:=j1 ao;simp only[g,s9,b9 (l5 cn (j9 uo 2))]
        calc
          |Op t| /(t*log t^2)<=C1/(t*log t^2):=
            b3 (fB t tf) (by positivity)
          _=C1*(1/(t*log t^2)):=by ring
    _=C1* ∫t in OW x,1/(t*log t^2):=
        d9 _ _
    _=C1*(1/log x):=by rw[GY eF]
    _=C1/log x:=by ring
 have lo:
    ∑p∈(Icc 1 ⌊x⌋₊).filter OU,(1:G)/(p:G)-
      log (log x)-(1-log (log 2)+gT)=
    Op x/log x- ∫t in OW x,g t:=by
  have ll:
      ∫t in OX (2:G) x,(1/(t*log t))+g t=
        (∫t in OX (2:G) x,1/(t*log t))+ ∫t in OX (2:G) x,g t:=
    z4 V2 bb
  have zO:(log x)⁻¹*A x=1+Op x/log x:=by simp only[Op];field_simp;ring
  linarith[dn,lX,ot,ll,dU,C6,zO]
 rw[lo]
 calc
   |Op x/log x- ∫t in OW x,g t|
     <=|Op x/log x| + |∫t in OW x,g t| :=abs_sub _ _
   _= |Op x| /log x+ |∫t in OW x,g t| :=by rw[s9,b9 qf]
   _<=C1/log x+C1/log x:=
       e1 (b3 (fB x e) qf.le) jR
   _=2*C1/log x:=by ring
theorem Dg: ∃Ot:G,0< Ot/\ ∀(Ov x:G),2<=Ov->Ov<=x-> |∑p∈(Ioc ⌊Ov⌋₊ ⌊x⌋₊).filter OU,(1:G)/(p:G)- log (log x/log Ov)| <=Ot/log Ov:=by
 obtain ⟨Ol,Ot,hC,yo⟩ :=GX;refine ⟨2*Ot,by positivity,fun Ov x hy tm=>?_⟩
 have e:2<=x:=hy.trans tm;have qe:0< log Ov:=j1 (by linarith)
 have qf:0< log x:=j1 (by linarith)
 have D3:log Ov<=log x:=a7 (by linarith) tm
 have hfl_y:1<=⌊Ov⌋₊ :=by have:2<=⌊Ov⌋₊ :=Gt hy;omega
 have cR: ⌊Ov⌋₊ <=⌊x⌋₊ :=IF tm
 have eM:
    ∑p∈(Icc 1 ⌊x⌋₊).filter OU,(1:G)/(p:G)=
      ∑p∈(Icc 1 ⌊Ov⌋₊).filter OU,(1:G)/(p:G)+
      ∑p∈(Ioc ⌊Ov⌋₊ ⌊x⌋₊).filter OU,(1:G)/(p:G):=by
  rw[<- j3]
  · congr 1
    ext p
    simp only[i0,a3,d5,d7]
    constructor
    · intro ⟨⟨O,o⟩,F⟩
      rcases x3 p ⌊Ov⌋₊ with hpy | hpy
      · exact Or.inl ⟨⟨O,hpy⟩,F⟩
      · exact Or.inr ⟨⟨hpy,o⟩,F⟩
    · rintro (⟨⟨O,o⟩,F⟩ | ⟨⟨O,o⟩,F⟩)
      · exact ⟨⟨O,o.trans cR⟩,F⟩
      · exact ⟨⟨by omega,o⟩,F⟩
  · rw[e9]
    intro p tg ri
    simp only[a3,d5,d7] at tg ri
    omega
 have G3:
    ∑p∈(Ioc ⌊Ov⌋₊ ⌊x⌋₊).filter OU,(1:G)/(p:G)-
      log (log x/log Ov)=
    (∑p∈(Icc 1 ⌊x⌋₊).filter OU,(1:G)/(p:G)-
      log (log x)-Ol)-
    (∑p∈(Icc 1 ⌊Ov⌋₊).filter OU,(1:G)/(p:G)-
      log (log Ov)-Ol):=by rw[o1 qf.ne' qe.ne'];linarith
 rw[G3]
 calc
   |(∑p∈(Icc 1 ⌊x⌋₊).filter OU,(1:G)/(p:G)-
       log (log x)-Ol)-
     (∑p∈(Icc 1 ⌊Ov⌋₊).filter OU,(1:G)/(p:G)-
       log (log Ov)-Ol)|
     <=|∑p∈(Icc 1 ⌊x⌋₊).filter OU,(1:G)/(p:G)-
         log (log x)-Ol| +
       |∑p∈(Icc 1 ⌊Ov⌋₊).filter OU,(1:G)/(p:G)-
         log (log Ov)-Ol| :=abs_sub _ _
   _<=Ot/log x+Ot/log Ov:=e1 (yo x e) (yo Ov hy)
   _<=Ot/log Ov+Ot/log Ov:=by gcongr
   _=2*Ot/log Ov:=by ring
def GW (A d:ℕ) (hd:1<=d): #((Ioc A (2*A)).filter fun a=>d∣a)=2*A/d-A/d:=by
 have G9:0< d:=by omega
 have se:
    #((Ioc A (2*A)).filter fun a=>d∣a)=
      #(Ioc (A/d) (2*A/d)):=by
  symm;refine card_bij (fun k _=>d*k) ?_ ?_ ?_
  · intro k hk
    simp only[d7,a3] at hk⊢
    refine ⟨⟨?_,?_⟩,f7 d k⟩
    · have O:=(IU G9).mp hk.1
      linarith
    · have o:=(HY G9).mp hk.2
      linarith
  · intro k1 _ k2 _ h
    exact HO G9 h
  · intro a ha
    simp only[a3,d7] at ha
    obtain ⟨k,rfl⟩ :=ha.2
    refine ⟨k,?_,rfl⟩
    simp only[d7]
    refine ⟨(IU G9).mpr (by linarith),
      (HY G9).mpr (by linarith)⟩
 rw[se,Hg]
def Dc (A d:ℕ) (hd:1<=d): (A:G)/(d:G)-1<=(#((Ioc A (2*A)).filter fun a=>d∣a):G)/\ (#((Ioc A (2*A)).filter fun a=>d∣a):G)<=(A:G)/(d:G)+1:=by
 have G9:(0:G)<(d:G):=by positivity
 rw[GW A d hd];have hle:A/d<=2*A/d:=IW (by omega)
 rw[Gw hle]
 have O:(A:G)/(d:G)-1<=((A/d:ℕ):G)/\
    ((A/d:ℕ):G)<=(A:G)/(d:G):=by
  refine ⟨?_,Hl⟩;have od:=IC A d;have hlt:((A%d:ℕ):G)<(d:G):=by exact_mod_cast Ic A (by omega)
  have E8:(A:G)=(d:G)*((A/d:ℕ):G)+((A%d:ℕ):G):=by exact_mod_cast od.symm
  rw[r7,OA G9];linarith
 have o:(2*A:G)/(d:G)-1<=((2*A/d:ℕ):G)/\
    ((2*A/d:ℕ):G)<=(2*A:G)/(d:G):=by
  refine ⟨?_,by exact_mod_cast (Hl (m:=2*A) (n:=d) (α:=G))⟩
  have od:=IC (2*A) d
  have hlt:(((2*A)%d:ℕ):G)<(d:G):=by
    exact_mod_cast Ic (2*A) (by omega)
  have E8:(2*A:G)=(d:G)*((2*A/d:ℕ):G)+(((2*A)%d:ℕ):G):=by exact_mod_cast od.symm
  rw[r7,OA G9];linarith
 have htwo:(2*A:G)/(d:G)-(A:G)/(d:G)=(A:G)/(d:G):=by ring
 constructor<;> linarith
theorem GV (P Q A:ℕ) (hP:2<=P) (CE:P< Q) (hA:1<=A):
  let S:G:= ∑p∈(Ioc P Q).filter OU,(1:G)/(p:G)
  0< S->
    (#((Ioc A (2*A)).filter fun a=>
      ∀p∈(Ioc P Q).filter OU,¬(p∣a)):G)<=
      (A:G)/S+4*(Q:G)^2/S^2:=by
 intro S hS;let Os:=Ioc A (2*A);let Ps:=(Ioc P Q).filter OU;let ω:ℕ->G:=fun a=>∑p∈Ps,if p∣a then (1:G) else 0
 have X8:(#Os:G)=(A:G):=by
  simp only[Os,Hg];have:2*A-A=A:=by omega
  exact_mod_cast this
 have hmarkov:
    S^2*(#(Os.filter fun a=>∀p∈Ps,¬(p∣a)):G)<=
      ∑a∈Os,(ω a-S)^2:=by
  have C9:
      ∑a∈Os.filter (fun a=>∀p∈Ps,¬(p∣a)), (ω a-S)^2<=
        ∑a∈Os,(ω a-S)^2:=
    c3 (e0 _ _) fun _ _ _=>a8 _
  have cY:
      ∑a∈Os.filter (fun a=>∀p∈Ps,¬(p∣a)), (ω a-S)^2=
        S^2*(#(Os.filter fun a=>∀p∈Ps,¬(p∣a)):G):=by
    calc
      ∑a∈Os.filter (fun a=>∀p∈Ps,¬(p∣a)), (ω a-S)^2
        = ∑_a∈Os.filter (fun a=>∀p∈Ps,¬(p∣a)),S^2:=by
          refine a0 rfl fun a ha=>?_;have h0:ω a=0:=by refine n4 fun p F=>?_;simp[(a3.mp ha).2 p F]
          rw[h0];ring
      _=S^2*(#(Os.filter fun a=>∀p∈Ps,¬(p∣a)):G):=by rw[e2,c5,f3]
  linarith
 have V7:
    ∑a∈Os,(ω a-S)^2=
      (∑a∈Os,ω a^2)-2*S*(∑a∈Os,ω a)+(A:G)*S^2:=by
  have O: ∀a∈Os,(ω a-S)^2=ω a^2-2*S*ω a+S^2:=fun _ _=>by ring
  rw[a0 rfl O,d1,j8,
    <-b5,e2,c5,X8]
 have iP: ∑a∈Os,ω a= ∑p∈Ps,(#(Os.filter fun a=>p∣a):G):=by simp only[ω];rw[g7];refine a0 rfl fun p _=>?_;rw[<- e7,e2,c5,e3]
 have iO:(A:G)*S-(#Ps:G)<=∑a∈Os,ω a:=by
  rw[iP]
  calc
    (A:G)*S-(#Ps:G)
      = ∑p∈Ps,((A:G)/(p:G)-1):=by
        rw[j8,e2,c5,e3];congr 1;simp only[S,Ps,b5];refine a0 rfl fun p _=>by ring
    _<=∑p∈Ps,(#(Os.filter fun a=>p∣a):G):=by refine a2 fun p F=>?_;exact (Dc A p (a3.mp F).2.one_le).1
 have eR:
    ∑a∈Os,ω a^2=
      ∑p∈Ps,∑q∈Ps,(#(Os.filter fun a=>p∣a/\q∣a):G):=by
  have hsq: ∀a∈Os,
      ω a^2= ∑p∈Ps,∑q∈Ps,if p∣a/\q∣a then (1:G) else 0:=by intro a _;simp only[ω,sq,n8,b5];refine a0 rfl fun p _=>a0 rfl fun q _=>?_;split_ifs<;> simp_all
  rw[a0 rfl hsq,g7];refine a0 rfl fun p _=>?_;rw[g7];refine a0 rfl fun q _=>?_;rw[<- e7,e2,c5,e3]
 have eQ:
    ∑a∈Os,ω a^2<=(A:G)*S+(A:G)*S^2+(#Ps:G)^2:=by
  rw[eR]
  have dF: ∀p∈Ps,∀q∈Ps,
      (#(Os.filter fun a=>p∣a/\q∣a):G)<=
        (if p=q then (A:G)/(p:G) else (A:G)/((p:G)*(q:G)))+1:=by
    intro p F q hq;have C8:p.Prime:=(a3.mp F).2;have D5:q.Prime:=(a3.mp hq).2;by_cases T0:p=q
    · subst T0
      simp only[↓reduceIte,and_self]
      exact (Dc A p C8.one_le).2
    · simp only[T0,↓reduceIte]
      have lL:Od p q:=(HW C8 D5).mpr T0
      have ly:
          (Os.filter fun a=>p∣a/\q∣a)=(Os.filter fun a=>p*q∣a):=by
        ext a;simp only[a3]
        exact and_congr_right fun _=>
          ⟨fun ⟨O,o⟩ =>lL.mul_dvd_of_dvd_of_dvd O o,
            fun h=>⟨(f7 p q).trans h,(z5 q p).trans h⟩⟩
      rw[ly]
      have wC:1<=p*q:=Hd C8.pos D5.pos
      have Y3:=(Dc A (p*q) wC).2
      simpa[Gy] using Y3
  have S3:
      ∑p∈Ps,∑q∈Ps,(#(Os.filter fun a=>p∣a/\q∣a):G)<=
        ∑p∈Ps,∑q∈Ps,
          ((if p=q then (A:G)/(p:G) else (A:G)/((p:G)*(q:G)))+1):=
    a2 fun p F=>a2 fun q hq=>dF p F q hq
  have lI:
      ∑p∈Ps,∑q∈Ps,
        ((if p=q then (A:G)/(p:G) else (A:G)/((p:G)*(q:G)))+1)<=
      (A:G)*S+(A:G)*S^2+(#Ps:G)^2:=by
    have O0: ∀p∈Ps,∀q∈Ps,
        (if p=q then (A:G)/(p:G) else (A:G)/((p:G)*(q:G)))+1<=
          (if p=q then (A:G)/(p:G) else 0)+(A:G)/((p:G)*(q:G))+1:=by
      intro p _ q _;split_ifs
      · have:(0:G)<=(A:G)/((p:G)*(q:G)):=by positivity
        linarith
      · linarith
    calc
      ∑p∈Ps,∑q∈Ps,
          ((if p=q then (A:G)/(p:G) else (A:G)/((p:G)*(q:G)))+1)
        <=∑p∈Ps,∑q∈Ps,
            ((if p=q then (A:G)/(p:G) else 0)+
              (A:G)/((p:G)*(q:G))+1):=
          a2 fun p F=>a2 fun q hq=>O0 p F q hq
      _=(∑p∈Ps,∑q∈Ps,if p=q then (A:G)/(p:G) else 0)+
          (∑p∈Ps,∑q∈Ps,(A:G)/((p:G)*(q:G)))+
          ∑p∈Ps,∑_q∈Ps,(1:G):=by simp only[d1]
      _=(A:G)*S+(A:G)*S^2+(#Ps:G)^2:=by
          have O: ∑p∈Ps,∑q∈Ps,(if p=q then (A:G)/(p:G) else 0)=
              (A:G)*S:=by
            have K1: ∀p∈Ps,
                ∑q∈Ps,(if p=q then (A:G)/(p:G) else 0)=(A:G)/(p:G):=by intro p F;rw[sum_ite_eq Ps p];simp[F]
            rw[a0 rfl K1];simp only[S,Ps,b5];refine a0 rfl fun p _=>by ring
          have o: ∑p∈Ps,∑q∈Ps,(A:G)/((p:G)*(q:G))=
              (A:G)*S^2:=by
            simp only[S,Ps,sq,n8,b5];refine a0 rfl fun p _=>a0 rfl fun q _=>by ring
          have h3: ∑_p∈Ps,∑_q∈Ps,(1:G)=(#Ps:G)^2:=by simp[sq]
          rw[O,o,h3]
  exact S3.trans lI
 have fF:(#Ps:G)<=(Q:G):=by
  have O: #Ps<=#(Ioc P Q):=c9 (e0 _ _);have o: #(Ioc P Q)<=Q:=by rw[Hg];omega
  exact_mod_cast O.trans o
 have hS_le:S<=(#Ps:G):=by
  calc
    S= ∑p∈Ps,(1:G)/(p:G):=rfl
    _<=∑_p∈Ps,(1:G):=by
        refine a2 fun p F=>?_;have tg:(1:G)<=(p:G):=by exact_mod_cast (a3.mp F).2.one_le
        exact OB tg (by positivity)
    _=(#Ps:G):=by simp
 have sy:(1:G)<=(Q:G):=by exact_mod_cast (show 1<=Q by omega)
 have gx:(#Ps:G)^2+2*S*(#Ps:G)<=4*(Q:G)^2:=by
  have hPs_nonneg:(0:G)<=(#Ps:G):=by positivity
  have hS_le_Q:S<=(Q:G):=hS_le.trans fF;nlinarith
 have hmoment:
    S^2*(#(Os.filter fun a=>∀p∈Ps,¬(p∣a)):G)<=
      (A:G)*S+4*(Q:G)^2:=by
  have O: ∑a∈Os,(ω a-S)^2<=
      (A:G)*S+(#Ps:G)^2+2*S*(#Ps:G):=by rw[V7];nlinarith[iO,eQ]
  linarith
 have ph:0< S^2:=i8 hS
 rw[show (A:G)/S+4*(Q:G)^2/S^2=
    ((A:G)*S+4*(Q:G)^2)/S^2 by field_simp]
 rw[OD ph];linarith
theorem GU (P A:ℕ) (hP:2<=P) (hA:1<=A): (#((Ioc A (2*A)).filter fun a=> ∃p:ℕ,p.Prime/\P< p/\p^2∣a):G)<= 2*(A:G)/(P:G)+sqrt (2*(A:G)):=by
 let N:=Nat.sqrt (2*A);let Os:=Ioc A (2*A);let Ps:=(Ioc P N).filter OU
 have C9:
    (Os.filter fun a=>∃p:ℕ,p.Prime/\P< p/\p^2∣a)⊆
      Ps.biUnion fun p=>Os.filter fun a=>p^2∣a:=by
  intro a ha;simp only[a3,t4,d7,Os,Ps,N] at ha⊢;obtain ⟨⟨vf,yl⟩,p,F,zx,H7⟩ :=ha;have F4:0< a:=by omega
  have rh:p^2<=2*A:=(IQ F4 H7).trans yl;have nY:p<=Nat.sqrt (2*A):=by rw[Nat.le_sqrt,<-sq];exact rh
  exact ⟨p,⟨⟨zx,nY⟩,F⟩, ⟨vf,yl⟩,H7⟩
 have O8:
    (#(Os.filter fun a=>∃p:ℕ,p.Prime/\P< p/\p^2∣a):G)<=
      ∑p∈Ps,(#(Os.filter fun a=>p^2∣a):G):=by
  have U9:
      #(Os.filter fun a=>∃p:ℕ,p.Prime/\P< p/\p^2∣a)<=
        ∑p∈Ps,#(Os.filter fun a=>p^2∣a):=
    (c9 C9).trans m9
  exact_mod_cast U9
 have cr:
    ∑p∈Ps,(#(Os.filter fun a=>p^2∣a):G)<=
      ∑p∈Ps,((A:G)/((p:G)^2)+1):=by refine a2 fun p F=>?_;have C8:p.Prime:=(a3.mp F).2;have nZ:1<=p^2:=Is 2 p C8.pos;have Y3:=(Dc A (p^2) nZ).2;simpa[Nat.cast_pow] using Y3
 have hPs_le_sqrt:(#Ps:G)<=sqrt (2*(A:G)):=by
  have O: #Ps<=N:=by
    calc
      #Ps<=#(Ioc P N):=c9 (e0 _ _)
      _=N-P:=Hg P N
      _<=N:=HF N P
  have o:(N:G)<=sqrt (2*(A:G)):=by
    rw[le_sqrt (Gk N) (by positivity)]
    have hsq:N*N<=2*A:=Nat.sqrt_le (2*A);have hsq':(N:G)*(N:G)<=2*(A:G):=by exact_mod_cast hsq
    nlinarith
  exact (Nat.cast_le.mpr O).trans o
 calc
   (#(Os.filter fun a=>∃p:ℕ,p.Prime/\P< p/\p^2∣a):G)
     <=∑p∈Ps,((A:G)/((p:G)^2)+1):=O8.trans cr
   _=(A:G)*(∑p∈Ps,(1:G)/((p:G)^2))+(#Ps:G):=by
       rw[d1,e2,c5,e3,b5];congr 1;refine a0 rfl fun p _=>by ring
   _<=(A:G)*(2/(P:G))+sqrt (2*(A:G)):=by gcongr;exact Fj P N hP
   _=2*(A:G)/(P:G)+sqrt (2*(A:G)):=by ring
end Erdos1201.Ws54
namespace Erdos1201.Ws54
noncomputable def AV (t:G) (n:ℕ):Z:=
 OS (-(t:Z)*OR*(log (n:G):Z))
noncomputable def An (x:G):Z:=
 OS (2*π*OR*(x:Z))
noncomputable def As (N:ℕ) (u:G):G:=
 if u<=((N/2:ℕ):G) then 0
 else if u<(N:G) then (u-((N/2:ℕ):G))/((N-N/2:ℕ):G)
 else if u<=2*(N:G) then 1
 else if u<=((2*N+N/2:ℕ):G) then
  (((2*N+N/2:ℕ):G)-u)/((N/2:ℕ):G)
 else 0
def Df (t:G) (n:ℕ): ‖AV t n‖ =1:=by
 unfold AV
 have h: -(t:Z)*OR*(log (n:G):Z)=
    ((-t*log (n:G):G):Z)*OR:=by push_cast;ring
 rw[h,Gv]
def GT (t:G) {m n:ℕ} (hm:m≠0) (T:n≠0): AV t (m*n)=AV t m*AV t n:=by unfold AV;rw[Gy,d6 (Nat.cast_ne_zero.mpr hm) (Nat.cast_ne_zero.mpr T)];push_cast;rw[mul_add,show OS=Complex.exp from rfl,HP]
def Fg (t:G) (n:ℕ):starRingEnd Z (AV t n)=AV (-t) n:=by unfold AV;rw[<- Hk];congr 1;simp only[p7,map_neg,HK,Hx];push_cast;ring
def GS (s t:G) (n:ℕ):AV (s+t) n=AV s n*AV t n:=by unfold AV;rw[<- HP];congr 1;push_cast;ring
def CR (x:G): ‖An x‖ =1:=by
 unfold An
 have h:2*(π:Z)*OR*(x:Z)=
    ((2*π*x:G):Z)*OR:=by push_cast;ring
 rw[h,Gv]
def Ff (x Ov:G):An (x+Ov)=An x*An Ov:=by unfold An;rw[<- HP];congr 1;push_cast;ring
def GR (x Ov:G):An (x-Ov)=An x*starRingEnd Z (An Ov):=by unfold An;rw[<- Hk,<-HP];congr 1;simp only[p7,map_ofNat,HK,Hx];push_cast;ring
def Fe (x:G):An (-x)=starRingEnd Z (An x):=by unfold An;rw[<- Hk];congr 1;simp only[p7,map_ofNat,HK,Hx];push_cast;ring
def GQ (m:ℤ):An (m:G)=1:=by
 unfold An
 have h:2*(π:Z)*OR*((m:G):Z)=
    (m:Z)*(2*π*OR):=by push_cast;ring
 rw[h,show OS=Complex.exp from rfl,Complex.exp_int_mul_two_pi_mul_I]
def GP (x:G) (m:ℤ):An (x-(m:G))=An x:=by rw[t3,Ff,<-Int.cast_neg,GQ,e3]
def Fd (t:G) (n:ℕ): AV t n=An (-t/(2*π)*log (n:G)):=by unfold AV An;congr 1;have dD:(π:Z)≠0:=Complex.ofReal_ne_zero.mpr HG;push_cast;field_simp[dD]
def Cu (N:ℕ) (u:G):0<=As N u:=by
 unfold As;split_ifs with O o h3 h4
 · exact i5 0
 · apply f9
   · linarith
   · positivity
 · norm_num
 · apply f9
   · linarith
   · positivity
 · exact i5 0
def Cx (N:ℕ) (u:G):As N u<=1:=by
 unfold As;split_ifs with O o h3 h4
 · norm_num
 · have hle:N/2<=N:=Nat.div_le_self N 2
   have E8:((N-N/2:ℕ):G)=(N:G)-((N/2:ℕ):G):=
    Gw hle
   have I5:0<((N-N/2:ℕ):G):=by rw[E8];linarith
   rw[i6 I5,E8]
   linarith
 · exact i5 1
 · by_cases h0:N/2=0
   · simp[h0]
   · have I5:(0:G)<((N/2:ℕ):G):=Nat.cast_pos.mpr (HM h0)
     rw[i6 I5]
     push_cast
     linarith
 · norm_num
def Cc {N:ℕ} {u:G} (hN:1<=N) (O:(N:G)<=u) (o:u<=2*(N:G)):As N u=1:=by
 unfold As
 have dV:((N/2:ℕ):G)<(N:G):=by
  exact_mod_cast Nat.div_lt_self (by omega) (by omega)
 rw[d8 (by linarith),d8 (by linarith),f2 o]
def Fc {N:ℕ} {u:G} (hu:u<=((N/2:ℕ):G)): As N u=0:=by unfold As;rw[f2 hu]
def Fb {N:ℕ} {u:G} (hN:2<=N) (hu:((2*N+N/2:ℕ):G)<=u):As N u=0:=by
 unfold As
 have O:((N/2:ℕ):G)<((2*N+N/2:ℕ):G):=by
  exact_mod_cast (by omega:N/2< 2*N+N/2)
 have o:(N:G)<((2*N+N/2:ℕ):G):=by
  exact_mod_cast (by omega:N< 2*N+N/2)
 have h3:2*(N:G)<((2*N+N/2:ℕ):G):=by
  have:2*N< 2*N+N/2:=by omega
  exact_mod_cast this
 rw[d8 (by linarith),d8 (by linarith),d8 (by linarith)]
 split_ifs with h4
 · have G0:u=((2*N+N/2:ℕ):G):=le_antisymm h4 hu
   simp[G0]
 · rfl
noncomputable def BO (t u:G):Z:=
 OS (-(t:Z)*OR*(log u:Z))
def Ca (t:G) (n:ℕ):BO t (n:G)=AV t n:=rfl
def Cw (t u:G): ‖BO t u‖ =1:=by
 unfold BO
 have h: -(t:Z)*OR*(log u:Z)=
    ((-t*log u:G):Z)*OR:=by push_cast;ring
 rw[h,Gv]
def Ct (t:G) {u:G} (hu:u≠0): NX (BO t) ((-(t:Z)*OR/(u:Z))*BO t u) u:=by
 unfold BO
 have Q4:NX (fun x:G=>(log x:Z)) ((u⁻¹:G):Z) u:=
  (o3 hu).ofReal_comp
 have F5:NX (fun x:G=>-(t:Z)*OR*(log x:Z))
    (-(t:Z)*OR*((u⁻¹:G):Z)) u:=
  Q4.const_mul (-(t:Z)*OR)
 refine F5.cexp.congr_deriv ?_;push_cast;ring
def GO {t:G} (ht:t≠0) {u:G} (hu:u≠0): NX (fun x:G=>BO t x/(-(t:Z)*OR)) (((1/u:G):Z)*BO t u) u:=by refine ((Ct t hu).div_const (-(t:Z)*OR)).congr_deriv ?_;have yH:(t:Z)≠0:=Complex.ofReal_ne_zero.mpr ht;have nr:(u:Z)≠0:=Complex.ofReal_ne_zero.mpr hu;push_cast;field_simp[yH,nr]
def GN (t:G) {u:G} (hu:u≠0): NX (fun x:G=>((1/x:G):Z)*BO t x) ((-(1+(t:Z)*OR)/(u:Z)^2)*BO t u) u:=by
 have P4:NX (fun x:G=>((1/x:G):Z)) ((-(1/u^2:G)):Z) u:=by
  have O:NX (fun x:G=>x⁻¹) (-(u^2)⁻¹) u:=t7 hu;have o:(fun x:G=>((1/x:G):Z))=(fun x:G=>((x⁻¹:G):Z)):=by ext x;simp[i3]
  rw[o];simpa[i3] using O.ofReal_comp
 refine (P4.mul (Ct t hu)).congr_deriv ?_;have nr:(u:Z)≠0:=Complex.ofReal_ne_zero.mpr hu;push_cast;field_simp[nr];ring
theorem GM: ∃Ot:G,0< Ot/\ ∀(M N:ℕ) (t:G),1<=M->M<=N->t≠0-> ‖∑n∈Ioc M N,((1:G)/(n:G):Z)*AV t n‖ <= Ot*(1/ |t| +(1+ |t|)/(M:G)):=by
 refine ⟨2,by norm_num,?_⟩
 intro M N t hM hMN ht;let f:G->Z:=fun u=>((1/u:G):Z)*BO t u;let Oz:G->Z:=fun u=>BO t u/(-(t:Z)*OR);let df:G->Z:=fun u=>(-(1+(t:Z)*OR)/(u:Z)^2)*BO t u
 have S7: ∀a b:G,0< a->a<=b->Nm f (OT a b):=by
  intro a b ha _;refine Hz ?_ ?_
  · refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine B1.div p4 ?_
    intro x e;linarith[e.1]
  · refine Complex.continuous_exp.comp_continuousOn ?_
    refine B1.mul ?_
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine continuousOn_log.mono ?_
    intro x e;exact b6 (a1 ha e.1)
 have W1: ∀a b:G,0< a->a<=b->Nm df (OT a b):=by
  intro a b ha _;refine Hz ?_ ?_
  · refine B1.div ?_ ?_
    · exact (Complex.continuous_ofReal.comp_continuousOn p4).pow 2
    · intro x e
      have bu:x≠0:=b6 (a1 ha e.1)
      exact g0 2 (Complex.ofReal_ne_zero.mpr bu)
  · refine Complex.continuous_exp.comp_continuousOn ?_
    refine B1.mul ?_
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine continuousOn_log.mono ?_
    intro x e;exact b6 (a1 ha e.1)
 have iW: ∀u:G,0< u->‖df u‖ <=(1+ |t|)/u^2:=by
  intro u hu
  simp only[df,d0,v3,x0,Cw,e3,w9,
    Gl,c4,o5]
  gcongr
  calc ‖(1:Z)+(t:Z)*OR‖
      <=‖(1:Z)‖ + ‖(t:Z)*OR‖ :=g9 _ _
    _=1+ |t| :=by simp[Gl]
 have Ao: ∀n∈Ioc M N,
    ‖f (n:G)- ∫u in ((n-1:ℕ):G)..(n:G),f u‖ <=
      (1+ |t|)*(1/((n-1:ℕ):G)-1/(n:G)):=by
  intro n T;have kx:M< n:=(d7.mp T).1
  have Q9:(0:G)<((n-1:ℕ):G):=by
    exact_mod_cast (by omega:0< n-1)
  have U8:((n-1:ℕ):G)<=(n:G):=by
    exact_mod_cast (by omega:n-1<=n)
  have dQ:(n:G)-((n-1:ℕ):G)=1:=by
    have:n=(n-1)+1:=by omega
    conv_lhs=>rw[this]
    push_cast;ring
  have cY: ∫_ in ((n-1:ℕ):G)..(n:G),f (n:G)=f (n:G):=by rw[HT,dQ,one_smul]
  have lz:Nx f volume ((n-1:ℕ):G) (n:G):=
    (S7 _ _ Q9 U8).intervalIntegrable_of_Icc U8
  rw[<- cY,<-HV k7 lz]
  have K1: ∀u∈OT ((n-1:ℕ):G) (n:G),
      ‖f (n:G)-f u‖ <=(1+ |t|)*(1/((n-1:ℕ):G)-1/(n:G)):=by
    intro u hu;have I4:0< u:=a1 Q9 hu.1
    have fn: ∫v in u..(n:G),df v=f (n:G)-f u:=by
      apply Gj
      · intro x e
        rw[HL hu.2] at e
        exact GN t (b6 (a1 I4 e.1))
      · exact (W1 u (n:G) I4 hu.2).intervalIntegrable_of_Icc hu.2
    rw[<- fn]
    have bZ:Nx (fun v=>‖df v‖) volume u (n:G):=
      ((W1 u (n:G) I4 hu.2).norm).intervalIntegrable_of_Icc hu.2
    have bY:Nx (fun v:G=>(1+ |t|)/v^2)
        volume ((n-1:ℕ):G) (n:G):=by apply HA U8;refine B1.div (p4.pow 2) ?_;intro x e;exact g0 2 (b6 (a1 Q9 e.1))
    have ln:Nx (fun v:G=>(1+ |t|)/v^2)
        volume u (n:G):=by apply HA hu.2;refine B1.div (p4.pow 2) ?_;intro x e;exact g0 2 (b6 (a1 I4 e.1))
    have iA: ‖∫v in u..(n:G),df v‖ <=∫v in u..(n:G), ‖df v‖ :=
      IJ hu.2
    have uw: ∫v in u..(n:G), ‖df v‖ <=∫v in u..(n:G), (1+ |t|)/v^2:=by apply HE hu.2 bZ ln;intro v hv;exact iW v (a1 I4 hv.1)
    have hle3: ∫v in u..(n:G), (1+ |t|)/v^2<=
        ∫v in ((n-1:ℕ):G)..(n:G), (1+ |t|)/v^2:=by
      have iF:Nx (fun v:G=>(1+ |t|)/v^2)
          volume ((n-1:ℕ):G) u:=by apply HA hu.1;refine B1.div (p4.pow 2) ?_;intro x e;exact g0 2 (b6 (a1 Q9 e.1))
      have C6:=Gp iF ln;have S4:0<=∫v in ((n-1:ℕ):G)..u,(1+ |t|)/v^2:=by apply Gr hu.1;intro v _;positivity
      linarith
    have bv: ∫v in ((n-1:ℕ):G)..(n:G), (1+ |t|)/v^2=
        (1+ |t|)*(1/((n-1:ℕ):G)-1/(n:G)):=by
      have F7: ∀x∈Set.uIcc ((n-1:ℕ):G) (n:G),
          NX (fun v:G=>-(1+ |t|)/v) ((1+ |t|)/x^2) x:=by
        intro x e;rw[HL U8] at e;have bu:x≠0:=b6 (a1 Q9 e.1);have O:NX (fun v:G=>v⁻¹) (-(x^2)⁻¹) x:=t7 bu;have o:=O.const_mul (-(1+ |t|));have lw:(fun v:G=>-(1+ |t|)/v)=(fun v:G=>-(1+ |t|)*v⁻¹):=by ext v;rw[i7]
        rw[lw];refine o.congr_deriv ?_;rw[i7];ring
      rw[Gj F7 bY];ring
    linarith
  have kt:=Gz (C:=(1+ |t|)*
    (1/((n-1:ℕ):G)-1/(n:G))) (f:=fun u=>f (n:G)-f u)
    (a:=((n-1:ℕ):G)) (b:=(n:G)) (by
      intro u hu;rw[Set.uIoc_of_le U8] at hu
      exact K1 u ⟨a4 hu.1,hu.2⟩)
  rwa[dQ,b9 n3,e3] at kt
 have dp: ∑n∈Ioc M N,∫u in ((n-1:ℕ):G)..(n:G),f u=
    ∫u in (M:G)..(N:G),f u:=by
  clear Ao;induction N,hMN using Gs with
  | base=>simp
  | succ k hk ih=>
    rw[m2 hk,ih];simp only[HN];have M6:(0:G)<(M:G):=Nat.cast_pos.mpr (by omega)
    have go:(M:G)<=(k:G):=Nat.cast_le.mpr hk;have lc:(k:G)<=((k+1:ℕ):G):=Nat.cast_le.mpr (HR k)
    have O:Nx f volume (M:G) (k:G):=
      (S7 _ _ M6 go).intervalIntegrable_of_Icc go
    have o:Nx f volume (k:G) ((k+1:ℕ):G):=
      (S7 _ _ (a1 M6 go) lc).intervalIntegrable_of_Icc lc
    exact Gp O o
 have bU: ‖∫u in (M:G)..(N:G),f u‖ <=2/ |t| :=by
  have Z9:(0:G)<(M:G):=Nat.cast_pos.mpr (by omega)
  have mM:(M:G)<=(N:G):=Nat.cast_le.mpr hMN
  have fn: ∫u in (M:G)..(N:G),f u=Oz (N:G)-Oz (M:G):=by
    apply Gj
    · intro x e
      rw[HL mM] at e
      exact GO ht (b6 (a1 Z9 e.1))
    · exact (S7 _ _ Z9 mM).intervalIntegrable_of_Icc mM
  rw[fn];have zG: ‖Oz (N:G)‖ =1/ |t| :=by simp[Oz,Cw,Gl]
  have zH: ‖Oz (M:G)‖ =1/ |t| :=by simp[Oz,Cw,Gl]
  calc ‖Oz (N:G)-Oz (M:G)‖
      <=‖Oz (N:G)‖ + ‖Oz (M:G)‖ :=g8 _ _
    _=2/ |t| :=by rw[zG,zH];ring
 have aG: ∑n∈Ioc M N,(1/((n-1:ℕ):G)-1/(n:G))=
    1/(M:G)-1/(N:G):=by
  clear Ao dp bU;induction N,hMN using Gs with
  | base=>simp
  | succ k hk ih=>
    rw[m2 hk,ih];simp only[HN];ring
 have G3: ∑n∈Ioc M N,((1:G)/(n:G):Z)*AV t n=
    (∫u in (M:G)..(N:G),f u)+
      ∑n∈Ioc M N,(f (n:G)- ∫u in ((n-1:ℕ):G)..(n:G),f u):=by rw[<- dp,<-d1];refine a0 rfl fun n _=>?_;simp[f,Ca]
 rw[G3]
 have eb:
    ‖∑n∈Ioc M N,(f (n:G)- ∫u in ((n-1:ℕ):G)..(n:G),f u)‖ <=
      (1+ |t|)/(M:G):=by
  calc ‖∑n∈Ioc M N,(f (n:G)- ∫u in ((n-1:ℕ):G)..(n:G),f u)‖
      <=∑n∈Ioc M N,‖f (n:G)- ∫u in ((n-1:ℕ):G)..(n:G),f u‖ :=
        f0 _ _
    _<=∑n∈Ioc M N,(1+ |t|)*(1/((n-1:ℕ):G)-1/(n:G)):=
        a2 Ao
    _=(1+ |t|)* ∑n∈Ioc M N,(1/((n-1:ℕ):G)-1/(n:G)):=by rw[<- b5]
    _=(1+ |t|)*(1/(M:G)-1/(N:G)):=by rw[aG]
    _<=(1+ |t|)*(1/(M:G)):=by
        have O:0<=1+ |t| :=by positivity
        have o:0<=1/(N:G):=by positivity
        nlinarith
    _=(1+ |t|)/(M:G):=by ring
 calc ‖(∫u in (M:G)..(N:G),f u)+
       ∑n∈Ioc M N,(f (n:G)- ∫u in ((n-1:ℕ):G)..(n:G),f u)‖
     <=‖∫u in (M:G)..(N:G),f u‖ +
         ‖∑n∈Ioc M N,(f (n:G)- ∫u in ((n-1:ℕ):G)..(n:G),f u)‖ :=
       g9 _ _
   _<=2/ |t| +(1+ |t|)/(M:G):=e1 bU eb
   _<=2*(1/ |t| +(1+ |t|)/(M:G)):=by
       have S4:0<=(1+ |t|)/(M:G):=by positivity
       have h2t:2*(1/ |t|)=2/ |t| :=by ring
       linarith
def q61 (M N:ℕ) (hMN:M< N) (w:ℕ->G) (Oq:ℕ->Z): ∑n∈Ioc M N,(w n:Z)*Oq n= (w N:Z)*(∑k∈Ioc M N,Oq k)- ∑n∈Ico (M+1) N, (((w (n+1)-w n:G):Z))*(∑k∈Ioc M n,Oq k):=by
 induction N,hMN using Gs with
 | base=>
  have O:Ioc M (M+1)={M+1}:=by ext x;simp
  simp[O]
 | succ m hm ih=>
  rw[m2 (by omega),ih]
  rw[o4 hm];rw[m2 (by omega)]
  push_cast;ring
def Cv (a b:ℕ) (W5:a<=b) (g:ℕ->G): ∑n∈Ico a b,(g (n+1)-g n)=g b-g a:=by
 induction b,W5 using Gs with
 | base=>simp
 | succ m hm ih=>
  rw[o4 hm,ih];ring
def Db {M N:ℕ} (hMN:M<=N) (w:ℕ->G) (Oq:ℕ->Z) {W Ol:G} (hW:0<=W) (hB:0<=Ol) (jH: ∀n∈Ioc M N,0<=w n/\w n<=W) (nA:(∀m n,M< m->m<=n->n<=N->w m<=w n)\/ (∀m n,M< m->m<=n->n<=N->w n<=w m)) (hS: ∀k,M<=k->k<=N->‖∑n∈Ioc M k,Oq n‖ <=Ol): ‖∑n∈Ioc M N,(w n:Z)*Oq n‖ <=2*W*Ol:=by
 by_cases hlt:M< N
 · rw[q61 M N hlt w Oq]
   have Q7: ‖(w N:Z)* ∑k∈Ioc M N,Oq k‖ <=W*Ol:=by rw[d0,Gl,c4];have yE:=jH N (d7.mpr ⟨hlt,i5 N⟩);rw[c1 yE.1];exact b1 yE.2 (hS N hMN (i5 N)) (d2 _) hW
   have wn: ∑n∈Ico (M+1) N,|w (n+1)-w n| <=W:=by
    have hwM1:=jH (M+1) (d7.mpr ⟨In M,hlt⟩);have yE:=jH N (d7.mpr ⟨hlt,i5 N⟩);rcases nA with xb | hdec
    · have H0: ∑n∈Ico (M+1) N,|w (n+1)-w n| =
          ∑n∈Ico (M+1) N,(w (n+1)-w n):=by
        refine a0 rfl fun n T=>?_;rw[k0] at T;rw[c1];linarith[xb n (n+1) (by omega) (HR n) (by omega)]
      rw[H0,Cv (M+1) N hlt w]
      linarith[hwM1.1,yE.2]
    · have H0: ∑n∈Ico (M+1) N,|w (n+1)-w n| =
          ∑n∈Ico (M+1) N,(-(w (n+1))-(-(w n))):=by
        refine a0 rfl fun n T=>?_;rw[k0] at T;rw[u5]
        · ring
        · linarith[hdec n (n+1) (by omega) (HR n) (by omega)]
      rw[H0,Cv (M+1) N hlt (fun n=>-w n)]
      linarith[hwM1.2,yE.1]
   have Y6: ‖∑n∈Ico (M+1) N,
      (((w (n+1)-w n:G):Z))* ∑k∈Ioc M n,Oq k‖ <=W*Ol:=by
    calc ‖∑n∈Ico (M+1) N,
          (((w (n+1)-w n:G):Z))* ∑k∈Ioc M n,Oq k‖
        <=∑n∈Ico (M+1) N,
            ‖(((w (n+1)-w n:G):Z))* ∑k∈Ioc M n,Oq k‖ :=
          f0 _ _
      _<=∑n∈Ico (M+1) N,|w (n+1)-w n| *Ol:=by
          refine a2 fun n T=>?_;rw[k0] at T;rw[d0,Gl,c4];exact Ou (hS n (by omega) (by omega)) (r5 _)
      _=(∑n∈Ico (M+1) N,|w (n+1)-w n|)*Ol:=by rw[<- n8]
      _<=W*Ol:=Om wn hB
   calc ‖(w N:Z)* ∑k∈Ioc M N,Oq k-
         ∑n∈Ico (M+1) N,
           (((w (n+1)-w n:G):Z))* ∑k∈Ioc M n,Oq k‖
       <=‖(w N:Z)* ∑k∈Ioc M N,Oq k‖ +
           ‖∑n∈Ico (M+1) N,
             (((w (n+1)-w n:G):Z))* ∑k∈Ioc M n,Oq k‖ :=
         g8 _ _
     _<=W*Ol+W*Ol:=e1 Q7 Y6
     _=2*W*Ol:=by ring
 · have G0:M=N:=by omega
   subst G0
   simp only[g6 (i5 M),l3,n6]
   positivity
def Fa {x θ:G} (Nh:0< θ) (eF:θ<=x) (nq:x<=1-θ): 2*θ<=sin (π*x):=by
 by_cases dV:x<=1/2
 · have h0:0<=π*x:=by nlinarith[HH]
   have O:π*x<=π/2:=by nlinarith[HH]
   have hE:=mul_le_sin h0 O
   have dD:π≠0:=HG
   have bN:2/π*(π*x)=2*x:=by field_simp
   linarith
 · push Not at dV
   have h0:0<=π*(1-x):=by nlinarith[HH]
   have O:π*(1-x)<=π/2:=by nlinarith[HH]
   have hE:=mul_le_sin h0 O
   have dD:π≠0:=HG
   have bN:2/π*(π*(1-x))=2*(1-x):=by field_simp
   have tB:sin (π*(1-x))=sin (π*x):=by
    have:π*(1-x)=π-π*x:=by ring
    rw[this,sin_pi_sub]
   linarith
def GK {x Ov:G} (bu:0< x) (eD:x<=Ov) (hy1:Ov< 1): cos (π*Ov)/sin (π*Ov)<= cos (π*x)/sin (π*x):=by
 have yJ:0< sin (π*x):=
  y6 (by nlinarith[HH]) (by nlinarith[HH])
 have yI:0< sin (π*Ov):=
  y6 (by nlinarith[HH]) (by nlinarith[HH])
 rw[Ny yI yJ]
 have C9:cos (π*x)*sin (π*Ov)-
    cos (π*Ov)*sin (π*x)=
    sin (π*(Ov-x)):=by
  have:π*(Ov-x)=π*Ov-π*x:=by ring
  rw[this,sin_sub];ring
 have S4:0<=sin (π*(Ov-x)):=
  sin_nonneg_of_nonneg_of_le_pi (by nlinarith[HH]) (by nlinarith[HH])
 linarith
def GJ {x:G} (hE:sin (π*x)≠0): (-(1/2:Z)-(OR/2)*((cos (π*x)/sin (π*x):G):Z))* (An x-1)=1:=by
 unfold An;have G0:2*(π:Z)*OR*(x:Z)=((2*(π*x):G):Z)*OR:=by push_cast;ring
 rw[G0,show OS=Complex.exp from rfl,Complex.exp_mul_I];set s:Z:=(sin (π*x):Z);set c:Z:=(cos (π*x):Z)
 have oM:Complex.cos ((2*(π*x):G):Z)=1-2*s^2:=by
  rw[<- JP,cos_two_mul']
  have:cos (π*x)^2-sin (π*x)^2=
      1-2*sin (π*x)^2:=by linarith[B6 (π*x)]
  rw[this]
  simp only[s,Complex.ofReal_sub,Hn,IH,JH,
    Complex.ofReal_pow]
 have tI:Complex.sin ((2*(π*x):G):Z)=2*s*c:=by rw[<- JO,sin_two_mul];simp only[s,c,IH,JH]
 rw[oM,tI];have tH:s≠0:=Complex.ofReal_ne_zero.mpr hE;have tX:s^2+c^2=1:=by simp only[s,c];exact_mod_cast B6 (π*x)
 rw[Complex.ofReal_div];change (-(1/2:Z)-OR/2*(c/s))*(1-2*s^2+2*s*c*OR-1)=1;field_simp[tH];linear_combination 2*s*tX-2*s*c^2*Complex.I_sq
def GI (a b:ℕ) (W5:a< b) (c s:ℕ->Z): ∑n∈Ico a b,c n*(s (n+1)-s n)= c (b-1)*s b-c a*s a- ∑n∈Ico a (b-1), (c (n+1)-c n)*s (n+1):=by
 induction b,W5 using Gs with
 | base=>
  simp;ring
 | succ m hm ih=>
  rw[o4 (by omega),ih]
  simp only[HN];have jB:a<=m-1:=by omega
  have C6:Ico a m=insert (m-1) (Ico a (m-1)):=by ext x;simp only[k0,n1];omega
  have P2:m-1∉Ico a (m-1):=by simp
  rw[C6,r0 P2];have O1:m-1+1=m:=by omega
  rw[O1];ring
def GH {a b:ℕ} (W5:a<=b) (f:ℕ->G) {θ:G} (Nh:0< θ) (hθ2:θ<=1/2) (LR: ∀n∈Ico a b,θ<=f (n+1)-f n/\f (n+1)-f n<=1-θ) (Jy: ∀m n,a<=m->m<=n->n< b->f (m+1)-f m<=f (n+1)-f n): ‖∑n∈Icc a b,An (f n)‖ <=2/θ:=by
 by_cases hlt:a< b
 · let Δ:ℕ->G:=fun n=>f (n+1)-f n
   let s:ℕ->Z:=fun n=>An (f n)
   let Jk:ℕ->G:=fun n=>cos (π*Δ n)/sin (π*Δ n)
   let c:ℕ->Z:=fun n=>-(1/2:Z)-(OR/2)*(Jk n:Z)
   have cW: ∀n∈Ico a b,|Jk n| <=1/(2*θ):=by
    intro n T;have Y3:=LR n T;have hE:2*θ<=sin (π*Δ n):=Fa Nh Y3.1 Y3.2;have aK:0< sin (π*Δ n):=by linarith
    simp only[Jk,s9,b9 aK]
    calc |cos (π*Δ n)| /sin (π*Δ n)
        <=1/sin (π*Δ n):=by gcongr;exact abs_cos_le_one _
      _<=1/(2*θ):=by gcongr
   have qr: ∀n∈Ico a b,‖c n‖ <=1/2+1/(4*θ):=by
    intro n T
    calc ‖-(1/2:Z)-(OR/2)*(Jk n:Z)‖
        <=‖-(1/2:Z)‖ + ‖(OR/2)*(Jk n:Z)‖ :=g8 _ _
      _=1/2+(1/2)* |Jk n| :=by simp[Gl]
      _<=1/2+(1/2)*(1/(2*θ)):=by gcongr;exact cW n T
      _=1/2+1/(4*θ):=by ring
   have aM: ∑n∈Ico a b,s n=
      ∑n∈Ico a b,c n*(s (n+1)-s n):=by
    refine a0 rfl fun n T=>?_;have Y3:=LR n T;have aK:0< sin (π*Δ n):=by linarith[Fa Nh Y3.1 Y3.2]
    have nL:s (n+1)-s n=s n*(An (Δ n)-1):=by
      simp only[s,Δ];have hf:f (n+1)=f n+(f (n+1)-f n):=by ring
      conv_lhs=>rw[hf,Ff]
      ring
    rw[nL,<-p9,f3 (c n) (s n),p9,
      GJ (b6 aK),e3]
   have C6: ∑n∈Icc a b,s n=(∑n∈Ico a b,s n)+s b:=by
    have eP:Icc a b=insert b (Ico a b):=by ext x;simp only[d5,n1,k0];omega
    rw[eP,r0 (by simp),add_comm]
   rw[show (∑n∈Icc a b,An (f n))= ∑n∈Icc a b,s n from rfl,
    C6,aM,GI a b hlt c s]
   have P8:a∈Ico a b:=k0.mpr ⟨i5 a,hlt⟩
   have eg:b-1∈Ico a b:=k0.mpr ⟨by omega,by omega⟩
   have hsum_diff: ‖∑n∈Ico a (b-1), (c (n+1)-c n)*s (n+1)‖ <=
      1/(2*θ):=by
    have eY: ∀n∈Ico a (b-1),
        ‖(c (n+1)-c n)*s (n+1)‖ =(1/2)*(Jk n-Jk (n+1)):=by
      intro n T;rw[k0] at T
      have oI:c (n+1)-c n=
          (OR/2)*(((Jk n-Jk (n+1):G):Z)):=by simp only[c];push_cast;ring
      rw[oI,d0,d0,v3,II,JQ,
        Gl,c4]
      have yP: ‖s (n+1)‖ =1:=CR _;rw[yP,e3];have hbd1:=LR n (k0.mpr ⟨T.1,by omega⟩)
      have hbd2:=LR (n+1) (k0.mpr ⟨by omega,by omega⟩)
      have K5:=Jy n (n+1) T.1 (HR n) (by omega)
      have hcot_le:Jk (n+1)<=Jk n:=
        GK (by linarith) K5 (by linarith)
      rw[c1 (by linarith)]
    calc ‖∑n∈Ico a (b-1), (c (n+1)-c n)*s (n+1)‖
        <=∑n∈Ico a (b-1), ‖(c (n+1)-c n)*s (n+1)‖ :=f0 _ _
      _= ∑n∈Ico a (b-1), (1/2)*(Jk n-Jk (n+1)):=
          a0 rfl eY
      _=(1/2)* ∑n∈Ico a (b-1), ((-Jk (n+1))-(-Jk n)):=by
          rw[<- b5];congr 1;refine a0 rfl fun n _=>by ring
      _=(1/2)*(Jk a-Jk (b-1)):=by
          rw[Cv a (b-1) (by omega) (fun n=>-Jk n)]
          ring
      _<=(1/2)*(|Jk a| + |Jk (b-1)|):=by have O:=A5 (Jk a);have o:=neg_le_abs (Jk (b-1));linarith
      _<=(1/2)*(1/(2*θ)+1/(2*θ)):=by
          gcongr
          · exact cW a P8
          · exact cW (b-1) eg
      _=1/(2*θ):=by ring
   have yN: ‖s b‖ =1:=CR _
   have yO: ‖s a‖ =1:=CR _
   have hcb: ‖c (b-1)*s b‖ <=1/2+1/(4*θ):=by rw[d0,yN,e3];exact qr (b-1) eg
   have hca: ‖c a*s a‖ <=1/2+1/(4*θ):=by rw[d0,yO,e3];exact qr a P8
   have tz: ‖c (b-1)*s b-c a*s a-
      ∑n∈Ico a (b-1), (c (n+1)-c n)*s (n+1)+s b‖ <=
      ‖c (b-1)*s b‖ + ‖c a*s a‖ +
        ‖∑n∈Ico a (b-1), (c (n+1)-c n)*s (n+1)‖ + ‖s b‖ :=by
    calc ‖c (b-1)*s b-c a*s a-
          ∑n∈Ico a (b-1), (c (n+1)-c n)*s (n+1)+s b‖
        <=‖c (b-1)*s b-c a*s a-
            ∑n∈Ico a (b-1), (c (n+1)-c n)*s (n+1)‖ + ‖s b‖ :=
          g9 _ _
      _<=(‖c (b-1)*s b-c a*s a‖ +
            ‖∑n∈Ico a (b-1), (c (n+1)-c n)*s (n+1)‖)+ ‖s b‖ :=by gcongr;exact g8 _ _
      _<=(‖c (b-1)*s b‖ + ‖c a*s a‖ +
            ‖∑n∈Ico a (b-1), (c (n+1)-c n)*s (n+1)‖)+ ‖s b‖ :=by gcongr;exact g8 _ _
      _=_:=by ring
   have h2le:(2:G)<=1/θ:=by rw[OD Nh];linarith
   have hfinal:(1/2+1/(4*θ))+(1/2+1/(4*θ))+1/(2*θ)+1=2+1/θ:=by field_simp;ring
   have h2div:2/θ=1/θ+1/θ:=by ring
   linarith
 · have G0:a=b:=by omega
   subst G0
   simp only[Icc_self,o7,CR]
   rw[OD Nh]
   linarith
def GG {M N:ℕ} (hMN:M<=N) (f:ℕ->G) {C5 Op:G} (G7:0< C5) (hR:1<=Op) (Ao: ∀n,M+1<=n->n+1<=N-1-> C5<=(f (n+2)-f (n+1))-(f (n+1)-f n)) (tF:M+2<=N-> (f N-f (N-1))-(f (M+2)-f (M+1))<=Op*C5*((N-M:ℕ):G)): ‖∑n∈Ioc M N,An (f n)‖ <= 16*Op*(((N-M:ℕ):G)*sqrt C5+1/sqrt C5):=by
 by_cases aX:1/4<=C5
 · have tE:1/2<=sqrt C5:=by
    have O:sqrt (1/4:G)=1/2:=by
      rw[show (1/4:G)=(1/2)^2 by norm_num,sqrt_sq (by norm_num)]
    rw[<- O];exact sqrt_le_sqrt aX
   calc ‖∑n∈Ioc M N,An (f n)‖
       <=∑n∈Ioc M N,‖An (f n)‖ :=f0 _ _
     _=((N-M:ℕ):G):=by simp[CR]
     _<=16*Op*(((N-M:ℕ):G)*sqrt C5+1/sqrt C5):=by
         have O:0<=1/sqrt C5:=by positivity
         have o:((N-M:ℕ):G)<=2*(((N-M:ℕ):G)*sqrt C5):=by nlinarith
         nlinarith
 · push Not at aX
   set θ:G:=sqrt C5 with hθ_def
   have KV:0< θ:=sqrt_pos.mpr G7
   have NS:θ< 1/2:=by
    have O:sqrt (1/4:G)=1/2:=by
      rw[show (1/4:G)=(1/2)^2 by norm_num,sqrt_sq (by norm_num)]
    rw[<- O];exact sqrt_lt_sqrt (a4 G7) aX
   have Mn:θ^2=C5:=B5 (a4 G7)
   have h1_le_inv:1<=1/θ:=by rw[OD KV];linarith
   by_cases J1:N< M+2
   · by_cases G0:M=N
     · subst G0
       simp only[g6 (i5 M),l3,n6]
       positivity
     · have sE:N=M+1:=by omega
       subst sE
       have tG:Ioc M (M+1)={M+1}:=by ext x;simp
       simp only[tG,o7,CR]
       have h0:0<=(((M+1-M:ℕ):G)*θ):=by positivity
       nlinarith
   · push Not at J1
     let Δ:ℕ->G:=fun n=>f (n+1)-f n
     have LA: ∀p q,M+1<=p->p<=q->q<=N-1->
        C5*((q-p:ℕ):G)<=Δ q-Δ p:=by
      intro p q F T0 hq;induction q,T0 using Gs with
      | base=>simp
      | succ k hk ih=>
        have zc:=ih (by omega)
        have O:=Ao k (by omega) (by omega)
        have C9:((k+1-p:ℕ):G)=((k-p:ℕ):G)+1:=by
          have:k+1-p=(k-p)+1:=by omega
          rw[this];push_cast;ring
        rw[C9];dsimp only[Δ] at zc⊢;linarith
     have Jy: ∀p q,M+1<=p->p<=q->q<=N-1->Δ p<=Δ q:=by
      intro p q F T0 hq;have hg:=LA p q F T0 hq;have h0:0<=C5*((q-p:ℕ):G):=by positivity
      linarith
     set S:OQ ℕ:=Ioc M (N-1) with hS_def
     have kb:Ioc M N=insert N S:=by ext x;simp only[d7,n1,S];omega
     have jn:N∉S:=by simp[S];omega
     set m0:ℤ:= ⌊Δ (M+1)⌋with of
     set m1:ℤ:= ⌊Δ (N-1)⌋ +1 with oe
     let fU:ℕ->ℤ×Bool:=fun n=>
      let m:ℤ:= ⌊Δ n⌋
      if Δ n<(m:G)+θ then (m,true)
      else if Δ n<=(m:G)+1-θ then (m,false)
      else (m+1,true)
     have aT: ∀n∈S,fU n∈(Icc m0 m1)×ˢ ({true,false}:OQ Bool):=by
      intro n T;rw[d7] at T;have dP:Δ (M+1)<=Δ n:=Jy (M+1) n (i5 _) (by omega) T.2
      have fi:Δ n<=Δ (N-1):=Jy n (N-1) (by omega) T.2 (i5 _)
      have lx:m0<=⌊Δ n⌋ :=Hu dP;have hfl_hi: ⌊Δ n⌋ <=⌊Δ (N-1)⌋ :=Hu fi
      simp only[fU,l7,d5,n1,
        l4]
      split_ifs<;> refine ⟨⟨by omega,by omega⟩,by simp⟩
     have fo: ∑n∈S,An (f n)=
        ∑p∈(Icc m0 m1)×ˢ ({true,false}:OQ Bool),
          ∑n∈S.filter (fun n=>fU n=p),An (f n):=
      (r9 aT _).symm
     have jN: ∀m:ℤ,
        ‖∑n∈S.filter (fun n=>fU n=(m,true)),An (f n)‖ <=3/θ:=by
      intro m;set Oz:=S.filter (fun n=>fU n=(m,true));by_cases hne:Oz.Nonempty
      · have gg: ∀n∈Oz,(m:G)-θ< Δ n/\Δ n<(m:G)+θ:=by
          intro n T;simp only[Oz,a3,fU] at T;have cR:(⌊Δ n⌋ :G)<=Δ n:=JA (Δ n);have hfl_lt:Δ n<(⌊Δ n⌋ :G)+1:=IX (Δ n);rcases T with ⟨_,cZ⟩;split_ifs at cZ with O o
          · have gj: ⌊Δ n⌋ =m:=by simpa using l9 Prod.fst cZ
            rw[<- gj]
            exact ⟨by linarith,O⟩
          · simp at cZ
          · have gj: ⌊Δ n⌋ +1=m:=by simpa using l9 Prod.fst cZ
            have hmR:(m:G)=(⌊Δ n⌋ :G)+1:=by exact_mod_cast gj.symm
            push Not at o
            exact ⟨by linarith,by linarith⟩
        let p:=Oz.min' hne
        let q:=Oz.max' hne
        have uf:p∈Oz:=min'_mem Oz hne
        have rd:q∈Oz:=max'_mem Oz hne
        have rg:p∈S:=(a3.mp uf).1
        have rc:q∈S:=(a3.mp rd).1
        have T0:p<=q:=B8 Oz q rd
        have C9:Oz⊆Icc p q:=by intro x e;exact d5.mpr ⟨B8 Oz x e,le_max' Oz x e⟩
        have N1:Oz.card<=q-p+1:=by
          calc Oz.card<=(Icc p q).card:=c9 C9
            _=q+1-p:=Hh p q
            _=q-p+1:=by omega
        have hgrowth:=LA p q (by have:=(d7.mp rg).1;omega) T0
          (d7.mp rc).2
        have ue:=gg p uf
        have tS:=gg q rd
        have hqp_le:((q-p:ℕ):G)<=2/θ:=by
          have wW:C5*((q-p:ℕ):G)< 2*θ:=by linarith
          rw[<- Mn] at wW;have O:θ*((q-p:ℕ):G)< 2:=by nlinarith
          rw[OD KV];linarith
        calc ‖∑n∈Oz,An (f n)‖
            <=∑n∈Oz,‖An (f n)‖ :=f0 _ _
          _=(Oz.card:G):=by simp[CR]
          _<=((q-p+1:ℕ):G):=by exact_mod_cast N1
          _=((q-p:ℕ):G)+1:=by push_cast;ring
          _<=2/θ+1:=by linarith
          _<=3/θ:=by
              have:2/θ+1/θ=3/θ:=by ring
              linarith
      · rw[y0.mp hne]
        simp only[l3,n6]
        positivity
     have iQ: ∀m:ℤ,
        ‖∑n∈S.filter (fun n=>fU n=(m,false)),An (f n)‖ <=2/θ:=by
      intro m;set Oz:=S.filter (fun n=>fU n=(m,false));by_cases hne:Oz.Nonempty
      · have V0: ∀n∈S,n∈Oz↔(m:G)+θ<=Δ n/\Δ n<=(m:G)+1-θ:=by
          intro n qa;simp only[Oz,a3,fU,qa,t1];constructor
          · intro cZ
            split_ifs at cZ with O o
            · simp at cZ
            · have gj: ⌊Δ n⌋ =m:=by simpa using l9 Prod.fst cZ
              rw[<- gj]
              exact ⟨by linarith,o⟩
            · simp at cZ
          · rintro ⟨O,o⟩
            have am: ⌊Δ n⌋ =m:=Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
            rw[am,d8 (by linarith),f2 o]
        let p:=Oz.min' hne
        let q:=Oz.max' hne
        have uf:p∈Oz:=min'_mem Oz hne
        have rd:q∈Oz:=max'_mem Oz hne
        have rg:p∈S:=(a3.mp uf).1
        have rc:q∈S:=(a3.mp rd).1
        have T0:p<=q:=B8 Oz q rd
        have ai:Oz=Icc p q:=by
          ext x;constructor
          · intro e
            exact d5.mpr ⟨B8 Oz x e,le_max' Oz x e⟩
          · intro e
            rw[d5] at e
            have ts:x∈S:=by rw[d7] at rg rc⊢;omega
            rw[V0 x ts]
            have ue:=(V0 p rg).mp uf
            have tS:=(V0 q rc).mp rd
            have O:=Jy p x (by have:=(d7.mp rg).1;omega) e.1
              (d7.mp ts).2
            have o:=Jy x q (by have:=(d7.mp ts).1;omega) e.2
              (d7.mp rc).2
            exact ⟨by linarith,by linarith⟩
        rw[ai]
        let g:ℕ->G:=fun n=>f n-(m:G)*(n:G)
        have H0: ∑n∈Icc p q,An (f n)=
            ∑n∈Icc p q,An (g n):=by
          refine a0 rfl fun n _=>?_;simp only[g];have:(m:G)*(n:G)=((m*(n:ℤ):ℤ):G):=by push_cast;ring
          rw[this,GP]
        rw[H0]
        apply GH T0 g KV (a4 NS)
        · intro n T
          rw[k0] at T
          have qa:n∈S:=by rw[d7] at rg rc⊢;omega
          have yX:n∈Oz:=by rw[ai];exact d5.mpr ⟨T.1,a4 T.2⟩
          have Y3:=(V0 n qa).mp yX
          have hg:g (n+1)-g n=Δ n-(m:G):=by simp only[g,Δ];push_cast;ring
          rw[hg]
          exact ⟨by linarith,by linarith⟩
        · intro x Ov e eD hy
          have zg:g (x+1)-g x=Δ x-(m:G):=by simp only[g,Δ];push_cast;ring
          have zf:g (Ov+1)-g Ov=Δ Ov-(m:G):=by simp only[g,Δ];push_cast;ring
          rw[zg,zf]
          have hp_lo:=(d7.mp rg).1
          have hq_hi:=(d7.mp rc).2
          linarith[Jy x Ov (by omega) eD (by omega)]
      · rw[y0.mp hne]
        simp only[l3,n6]
        positivity
     have hS_bd: ‖∑n∈S,An (f n)‖ <=((Icc m0 m1).card:G)*(5/θ):=by
      rw[fo,sum_product]
      calc ‖∑m∈Icc m0 m1,
            ∑b∈({true,false}:OQ Bool),
              ∑n∈S.filter (fun n=>fU n=(m,b)),An (f n)‖
          <=∑m∈Icc m0 m1,
              ‖∑b∈({true,false}:OQ Bool),
                ∑n∈S.filter (fun n=>fU n=(m,b)),An (f n)‖ :=
            f0 _ _
        _<=∑m∈Icc m0 m1,(5/θ):=by
            refine a2 fun m _=>?_;rw[sum_pair (by decide:true≠false)]
            calc ‖(∑n∈S.filter (fun n=>fU n=(m,true)),An (f n))+
                  ∑n∈S.filter (fun n=>fU n=(m,false)),An (f n)‖
                <=‖∑n∈S.filter (fun n=>fU n=(m,true)),An (f n)‖ +
                    ‖∑n∈S.filter (fun n=>fU n=(m,false)),An (f n)‖ :=
                  g9 _ _
              _<=3/θ+2/θ:=e1 (jN m) (iQ m)
              _=5/θ:=by ring
        _=((Icc m0 m1).card:G)*(5/θ):=by simp
     have ae:m0<=m1:=by
      have dP:Δ (M+1)<=Δ (N-1):=Jy (M+1) (N-1) (i5 _) (by omega) (i5 _)
      have:=Hu dP;omega
     have hcard_m:((Icc m0 m1).card:G)<=Op*C5*((N-M:ℕ):G)+3:=by
      have sb:((Icc m0 m1).card:ℤ)=m1+1-m0:=by
        rw[Int.card_Icc];exact Int.toNat_of_nonneg (by omega)
      have sc:((Icc m0 m1).card:G)=(m1:G)+1-(m0:G):=by exact_mod_cast sb
      rw[sc];have O:(⌊Δ (N-1)⌋ :G)<=Δ (N-1):=JA _;have o:Δ (M+1)-1<(⌊Δ (M+1)⌋ :G):=by linarith[IX (Δ (M+1))]
      have yK:=tF J1;have vy:N-1+1=N:=by omega
      have hΔ_N:Δ (N-1)=f N-f (N-1):=by simp only[Δ,vy]
      have hΔ_M:Δ (M+1)=f (M+2)-f (M+1):=rfl;simp only[of,oe,Int.cast_add,Int.cast_one];linarith
     rw[kb,r0 jn]
     calc ‖An (f N)+ ∑n∈S,An (f n)‖
         <=‖An (f N)‖ + ‖∑n∈S,An (f n)‖ :=g9 _ _
       _<=1+((Icc m0 m1).card:G)*(5/θ):=by rw[CR];linarith
       _<=1/θ+(Op*C5*((N-M:ℕ):G)+3)*(5/θ):=by
           have h5:0<=5/θ:=by positivity
           nlinarith
       _=5*Op*((N-M:ℕ):G)*θ+16/θ:=by rw[<- Mn];field_simp[b6 KV];ring
       _<=16*Op*(((N-M:ℕ):G)*θ+1/θ):=by
           have h0:0<=((N-M:ℕ):G)*θ:=by positivity
           have O:0<=1/θ:=by positivity
           have vW:16/θ=16*(1/θ):=by ring
           nlinarith
def FZ {a b:G} (W5:a<=b) {g:G->G} (K6:Nm g (OT a b)) {C5:G} (G7:0< C5) (W4: ∀x∈OT a b,C5<=|g x|): (∀x∈OT a b,C5<=g x)\/(∀x∈OT a b,C5<=-g x):=by
 have ha:a∈OT a b:= ⟨i5 a,W5⟩;rcases le_total 0 (g a) with hga | hga
 · left
   intro x e
   have ow:0< g x:=by
    by_contra hle;push Not at hle;have oy:0< g a:=by have:=W4 a ha;rw[c1 hga] at this;linarith
    have fT:(0:G)∈OT (g x) (g a):= ⟨hle,a4 oy⟩;have C9:OT a x⊆OT a b:=IP e.2;obtain ⟨c,hc,xc⟩ :=intermediate_value_Icc' e.1 (K6.mono C9) fT;have:=W4 c (C9 hc);rw[xc,abs_zero] at this;linarith
   have:=W4 x e
   rwa[b9 ow] at this
 · right
   intro x e
   have ox:g x< 0:=by
    by_contra hge;push Not at hge;have oz:g a< 0:=by have:=W4 a ha;rw[u5 hga] at this;linarith
    have fT:(0:G)∈OT (g a) (g x):= ⟨a4 oz,hge⟩;have C9:OT a x⊆OT a b:=IP e.2;obtain ⟨c,hc,xc⟩ :=intermediate_value_Icc e.1 (K6.mono C9) fT;have:=W4 c (C9 hc);rw[xc,abs_zero] at this;linarith
   have:=W4 x e
   rwa[abs_of_neg ox] at this
def FY {k:ℕ} {f:G->G} {x:G} (hf:OK G k f x):ContinuousAt (iteratedDeriv k f) x:=by
 have O:=hf.continuousAt_iteratedFDeriv (i5 (k:WithTop ℕ∞))
 have o:iteratedDeriv k f=
    (fun L:ContinuousMultilinearMap G (fun _:B k=>G) G=>L (fun _=>1))∘
      iteratedFDeriv G k f:=by ext Ov;exact v5
 rw[o];exact (ContinuousMultilinearMap.apply G (fun _:B k=>G) G (fun _=>1)).continuous.continuousAt.comp O
def FX (k:ℕ) {f:G->G} {x:G} (hf:OK G (k+1:ℕ) f x): NX (iteratedDeriv k f) (iteratedDeriv (k+1) f x) x:=by
 have rS:DifferentiableAt G (iteratedFDeriv G k f) x:=
  hf.differentiableAt_iteratedFDeriv (by exact_mod_cast In k)
 have gB:DifferentiableAt G (iteratedDeriv k f) x:=by
  have o:iteratedDeriv k f=
      (fun L:ContinuousMultilinearMap G (fun _:B k=>G) G=>L (fun _=>1))∘
        iteratedFDeriv G k f:=by ext Ov;exact v5
  rw[o]
  exact (ContinuousMultilinearMap.apply G (fun _:B k=>G) G (fun _=>1)).differentiableAt.comp
    x rS
 rw[u9];exact gB.hasDerivAt
def FW {M N:ℕ} (hMN:M<=N) (f:G->G) {C5 Op:G} (G7:0< C5) (hR:1<=Op) (G3: ∀x∈OT (M:G) (N:G),OK G 2 f x) (Y3: ∀x∈OT (M:G) (N:G), C5<=iteratedDeriv 2 f x/\iteratedDeriv 2 f x<=Op*C5): ‖∑n∈Ioc M N,An (f (n:G))‖ <= 16*Op*(((N-M:ℕ):G)*sqrt C5+1/sqrt C5):=by
 have gA: ∀x∈OT (M:G) (N:G),NX f (deriv f x) x:=by
  intro x e;exact ((G3 x e).differentiableAt (by norm_num)).hasDerivAt
 have gz: ∀x∈OT (M:G) (N:G),
    NX (deriv f) (iteratedDeriv 2 f x) x:=by intro x e;simpa[v4] using FX 1 (G3 x e)
 have ad: ∀x:G,(M:G)<=x->x+2<=(N:G)->
    C5<=(f (x+2)-f (x+1))-(f (x+1)-f x)/\
      (f (x+2)-f (x+1))-(f (x+1)-f x)<=Op*C5:=by
  intro x eF nq;let h:G->G:=fun u=>f (u+1)-f u
  have dW: ∀u∈OT x (x+1),NX h (deriv f (u+1)-deriv f u) u:=by
    intro u hu;have ty:u∈OT (M:G) (N:G):= ⟨by linarith[hu.1],by linarith[hu.2]⟩
    have tx:u+1∈OT (M:G) (N:G):= ⟨by linarith[hu.1],by linarith[hu.2]⟩
    have nw:NX (fun v=>f (v+1)) (deriv f (u+1)) u:=by have gB:=(gA (u+1) tx).comp u ((i1 u).add_const (1:G));simpa[Function.comp_def,e3] using gB
    exact nw.sub (gA u ty)
  have ov:Nm h (OT x (x+1)):=
    fun u hu=>(dW u hu).continuousAt.continuousWithinAt
  obtain ⟨ξ,Ko,LV⟩ :=l8 h (fun u=>deriv f (u+1)-deriv f u)
    (by linarith:x< x+1) ov (fun u hu=>dW u ⟨a4 hu.1,a4 hu.2⟩)
  have LW:OT ξ (ξ+1)⊆OT (M:G) (N:G):=by
    intro u hu;exact ⟨by linarith[Ko.1,hu.1],by linarith[Ko.2,hu.2]⟩
  have W1:Nm (deriv f) (OT ξ (ξ+1)):=
    fun u hu=>(gz u (LW hu)).continuousAt.continuousWithinAt
  obtain ⟨η,Mb,hη_eq⟩ :=l8 (deriv f) (iteratedDeriv 2 f)
    (by linarith:ξ< ξ+1) W1
    (fun u hu=>gz u (LW ⟨a4 hu.1,a4 hu.2⟩))
  have bv:(f (x+2)-f (x+1))-(f (x+1)-f x)=iteratedDeriv 2 f η:=by
    have O:(h (x+1)-h x)/((x+1)-x)=(f (x+2)-f (x+1))-(f (x+1)-f x):=by simp only[h];ring
    have o:(deriv f (ξ+1)-deriv f ξ)/((ξ+1)-ξ)=deriv f (ξ+1)-deriv f ξ:=by ring
    linarith
  rw[bv];exact Y3 η (LW ⟨a4 Mb.1,a4 Mb.2⟩)
 apply GG hMN (fun n=>f (n:G)) G7 hR
 · intro n qb yY
   have h:=ad (n:G) (by exact_mod_cast (by omega:M<=n))
    (by exact_mod_cast (by omega:n+2<=N))
   have cc:((n+1:ℕ):G)=(n:G)+1:=by push_cast;ring
   have tl:((n+2:ℕ):G)=(n:G)+2:=by push_cast;ring
   rw[cc,tl]
   exact h.1
 · intro J1
   have aG:(f (N:G)-f ((N-1:ℕ):G))-(f ((M+2:ℕ):G)-f ((M+1:ℕ):G))=
      ∑n∈Ico (M+1) (N-1),
        ((f ((n+2:ℕ):G)-f ((n+1:ℕ):G))-(f ((n+1:ℕ):G)-f (n:G))):=by
    have h:=Cv (M+1) (N-1) (by omega)
      (fun n=>f ((n+1:ℕ):G)-f (n:G))
    have sE:N-1+1=N:=by omega
    rw[sE] at h;exact h.symm
   rw[aG]
   calc ∑n∈Ico (M+1) (N-1),
         ((f ((n+2:ℕ):G)-f ((n+1:ℕ):G))-(f ((n+1:ℕ):G)-f (n:G)))
       <=∑_n∈Ico (M+1) (N-1), (Op*C5):=by
         refine a2 fun n T=>?_;rw[k0] at T
         have h:=ad (n:G) (by exact_mod_cast (by omega:M<=n))
           (by exact_mod_cast (by omega:n+2<=N))
         have cc:((n+1:ℕ):G)=(n:G)+1:=by push_cast;ring
         have tl:((n+2:ℕ):G)=(n:G)+2:=by push_cast;ring
         rw[cc,tl];exact h.2
     _=((N-1-(M+1):ℕ):G)*(Op*C5):=by simp
     _<=((N-M:ℕ):G)*(Op*C5):=by
         have C9:((N-1-(M+1):ℕ):G)<=((N-M:ℕ):G):=by
           exact_mod_cast (by omega:N-1-(M+1)<=N-M)
         exact Om C9 (by positivity)
     _=Op*C5*((N-M:ℕ):G):=by ring
theorem FV {M N:ℕ} (hMN:M<=N) (f:G->G) {C5 Op:G} (G7:0< C5) (hR:1<=Op) (G3: ∀x∈OT (M:G) (N:G),OK G 2 f x) (Y3: ∀x∈OT (M:G) (N:G), C5<=|iteratedDeriv 2 f x| /\ |iteratedDeriv 2 f x| <=Op*C5): ‖∑n∈Ioc M N,An (f (n:G))‖ <= 16*Op*(((N-M:ℕ):G)*sqrt C5+1/sqrt C5):=by
 have K6:Nm (iteratedDeriv 2 f) (OT (M:G) (N:G)):=
  fun x e=>(FY (G3 x e)).continuousWithinAt
 rcases FZ (Nat.cast_le.mpr hMN) K6 G7 (fun x e=>(Y3 x e).1) with
  I5 | hneg
 · refine FW hMN f G7 hR G3 fun x e=>⟨I5 x e,?_⟩
   have:=(Y3 x e).2
   rwa[b9 (a1 G7 (I5 x e))] at this
 · have be: ‖∑n∈Ioc M N,An (f (n:G))‖ =
      ‖∑n∈Ioc M N,An ((-f) (n:G))‖ :=by
    have O: ∑n∈Ioc M N,An ((-f) (n:G))=
        starRingEnd Z (∑n∈Ioc M N,An (f (n:G))):=by rw[u2];refine a0 rfl fun n _=>?_;exact Fe (f (n:G))
    rw[O,IM]
   rw[be]
   refine FW hMN (-f) G7 hR (fun x e=>(G3 x e).neg) fun x e=>?_
   rw[iteratedDeriv_neg]
   refine ⟨hneg x e,?_⟩
   have:=(Y3 x e).2
   rwa[<- p8,b9 (a1 G7 (hneg x e))] at this
def GF (k:ℕ) {g g' bs:G->Z} {M:G} (_hM:0<=M) (hg: ∀u∈OT (k:G) ((k+1:ℕ):G),NX g (g' u) u) (tk: ∀u∈OT (k:G) ((k+1:ℕ):G),NX g' (bs u) u) (ca:Nm bs (OT (k:G) ((k+1:ℕ):G))) (ar: ∀u∈OT (k:G) ((k+1:ℕ):G), ‖bs u‖ <=M): ‖(g (k:G)+g ((k+1:ℕ):G))/2- ∫u in (k:G)..((k+1:ℕ):G),g u‖ <=M/2:=by
 have hle:(k:G)<=((k+1:ℕ):G):=by exact_mod_cast HR k
 have dQ:((k+1:ℕ):G)-(k:G)=1:=by push_cast;ring
 let p:G->Z:=fun u=>(((u-(k:G))*(u-((k+1:ℕ):G))/2:G):Z);let p':G->Z:=fun u=>((u-((k:G)+1/2):G):Z);let H:G->Z:=fun u=>p u*g' u-p' u*g u;have dG: ∀u:G,NX p (p' u) u:=by intro u;have O:NX (fun x:G=>x-(k:G)) 1 u:=(i1 u).sub_const _;have o:NX (fun x:G=>x-((k+1:ℕ):G)) 1 u:=(i1 u).sub_const _;have h3:=(O.mul o).div_const (2:G);refine h3.ofReal_comp.congr_deriv ?_;simp only[p'];push_cast;ring
 have ik: ∀u:G,NX p' 1 u:=by intro u;have O:NX (fun x:G=>x-((k:G)+1/2)) 1 u:=(i1 u).sub_const _;simpa[p'] using O.ofReal_comp
 have mW: ∀u∈Set.uIcc (k:G) ((k+1:ℕ):G),
    NX H (p u*bs u-g u) u:=by intro u hu;rw[HL hle] at hu;have nw:=(dG u).mul (tk u hu);have rW:=(ik u).mul (hg u hu);refine (nw.sub rW).congr_deriv ?_;ring
 have cP:Nm g (OT (k:G) ((k+1:ℕ):G)):=
  fun u hu=>(hg u hu).continuousAt.continuousWithinAt
 have hp_cont:Nm p (OT (k:G) ((k+1:ℕ):G)):=
  fun u _=>(dG u).continuousAt.continuousWithinAt
 have cK:Nx g volume (k:G) ((k+1:ℕ):G):=
  cP.intervalIntegrable_of_Icc hle
 have iE:Nx (fun u=>p u*bs u) volume
    (k:G) ((k+1:ℕ):G):=
  (hp_cont.mul ca).intervalIntegrable_of_Icc hle
 have fn: ∫u in (k:G)..((k+1:ℕ):G), (p u*bs u-g u)=
    H ((k+1:ℕ):G)-H (k:G):=
  Gj mW (iE.sub cK)
 have sI:H ((k+1:ℕ):G)-H (k:G)= -(g (k:G)+g ((k+1:ℕ):G))/2:=by simp only[H,p,p'];push_cast;ring
 rw[HV iE cK,sI] at fn
 have G3:(g (k:G)+g ((k+1:ℕ):G))/2- ∫u in (k:G)..((k+1:ℕ):G),g u=
    -(∫u in (k:G)..((k+1:ℕ):G),p u*bs u):=by linear_combination fn
 rw[G3,x0]
 have ks: ∀u∈Set.uIoc (k:G) ((k+1:ℕ):G), ‖p u*bs u‖ <=M/2:=by
  intro u hu;rw[Set.uIoc_of_le hle] at hu;have tw:u∈OT (k:G) ((k+1:ℕ):G):= ⟨a4 hu.1,hu.2⟩
  have gf: ‖p u‖ <=1/2:=by
    simp only[p,Gl,c4];have O:0<=u-(k:G):=by linarith[tw.1]
    have o:u-(k:G)<=1:=by linarith[tw.2,dQ]
    have h3:0<=((k+1:ℕ):G)-u:=by linarith[tw.2]
    have h4:((k+1:ℕ):G)-u<=1:=by linarith[tw.1,dQ]
    rw[s9,b9 (by norm_num:(0:G)< 2),s8,
      c1 O]
    have W4: |u-((k+1:ℕ):G)| =((k+1:ℕ):G)-u:=by
      rw[u5 (by linarith)];ring
    rw[W4];nlinarith
  calc ‖p u*bs u‖ = ‖p u‖ * ‖bs u‖ :=d0 _ _
    _<=(1/2)*M:=b1 gf (ar u tw) (d2 _) (by norm_num)
    _=M/2:=by ring
 have L7:=Gz ks;rwa[dQ,b9 n3,e3] at L7
def GE (p q:ℕ) (T0:p< q) (g:ℕ->Z): ∑k∈Ico p q,(g k+g (k+1))/2= (g p+g q)/2+ ∑k∈Ioo p q,g k:=by
 induction q,T0 using Gs with
 | base=>
  have O:Ico p (p+1)={p}:=by ext x;simp
  have o:Ioo p (p+1)= ∅ :=by ext x;simp
  simp[O,o]
 | succ m hm ih=>
  rw[o4 (by omega),ih]
  have C6:Ioo p (m+1)=insert m (Ioo p m):=by ext x;simp only[p6,n1];omega
  have P2:m∉Ioo p m:=by simp
  rw[C6,r0 P2];ring
def GD {p q:ℕ} (T0:p< q) {g g' bs:G->Z} {M:G} (hM:0<=M) (hg: ∀u∈OT (p:G) (q:G),NX g (g' u) u) (tk: ∀u∈OT (p:G) (q:G),NX g' (bs u) u) (ca:Nm bs (OT (p:G) (q:G))) (ar: ∀u∈OT (p:G) (q:G), ‖bs u‖ <=M): ‖((g (p:G)+g (q:G))/2+ ∑k∈Ioo p q,g (k:G))- ∫u in (p:G)..(q:G),g u‖ <=((q-p:ℕ):G)*(M/2):=by
 have cP:Nm g (OT (p:G) (q:G)):=
  fun u hu=>(hg u hu).continuousAt.continuousWithinAt
 have lj: ∑k∈Ico p q,∫u in (k:G)..((k+1:ℕ):G),g u=
    ∫u in (p:G)..(q:G),g u:=by
  have hle:p<=q:=a4 T0;clear T0;induction q,hle using Gs with
  | base=>simp
  | succ m hm ih=>
    have bL:OT (p:G) (m:G)⊆OT (p:G) ((m+1:ℕ):G):=
      IP (by exact_mod_cast HR m)
    have ga:OT (m:G) ((m+1:ℕ):G)⊆OT (p:G) ((m+1:ℕ):G):=
      Set.Icc_subset_Icc_left (by exact_mod_cast hm)
    rw[o4 hm,ih (fun u hu=>hg u (bL hu))
      (fun u hu=>tk u (bL hu)) (ca.mono bL) (fun u hu=>ar u (bL hu))
      (cP.mono bL)]
    exact Gp
      ((cP.mono bL).intervalIntegrable_of_Icc (by exact_mod_cast hm))
      ((cP.mono ga).intervalIntegrable_of_Icc (by exact_mod_cast HR m))
 rw[<- GE p q T0 (fun k=>g (k:G)),<-lj,<-j8]
 calc ‖∑k∈Ico p q,
       ((g (k:G)+g ((k+1:ℕ):G))/2- ∫u in (k:G)..((k+1:ℕ):G),g u)‖
     <=∑k∈Ico p q,
         ‖(g (k:G)+g ((k+1:ℕ):G))/2- ∫u in (k:G)..((k+1:ℕ):G),g u‖ :=
       f0 _ _
   _<=∑_k∈Ico p q,(M/2):=by
       refine a2 fun k hk=>?_;rw[k0] at hk
       have C9:OT (k:G) ((k+1:ℕ):G)⊆OT (p:G) (q:G):=
         Set.Icc_subset_Icc (by exact_mod_cast hk.1) (by exact_mod_cast hk.2)
       exact GF k hM (fun u hu=>hg u (C9 hu)) (fun u hu=>tk u (C9 hu))
         (ca.mono C9) (fun u hu=>ar u (C9 hu))
   _=((q-p:ℕ):G)*(M/2):=by simp
def GC (t:G) {u:G} (hu:u≠0): NX (fun x:G=>(x:Z)*BO t x/(1-(t:Z)*OR)) (BO t u) u:=by
 have O7:(1:Z)-(t:Z)*OR≠0:=by intro h;have qX:=l9 Complex.re h;simp at qX
 have e:NX (fun x:G=>(x:Z)) 1 u:=(i1 u).ofReal_comp;have Q2:=(e.mul (Ct t hu)).div_const (1-(t:Z)*OR);refine Q2.congr_deriv ?_;have nr:(u:Z)≠0:=Complex.ofReal_ne_zero.mpr hu;field_simp[O7,nr];ring
def GB (t:G) {u:G} (hu:u≠0): NX (fun x:G=>(x:Z)^2*BO t x/((1-(t:Z)*OR)*(2-(t:Z)*OR))) ((u:Z)*BO t u/(1-(t:Z)*OR)) u:=by
 have uS:(1:Z)-(t:Z)*OR≠0:=by intro h;have qX:=l9 Complex.re h;simp at qX
 have uR:(2:Z)-(t:Z)*OR≠0:=by intro h;have qX:=l9 Complex.re h;simp at qX
 have nq:NX (fun x:G=>(x:Z)^2) (2*(u:Z)) u:=by have h:=((i1 u).ofReal_comp).pow 2;refine h.congr_deriv ?_;simp
 have Q2:=(nq.mul (Ct t hu)).div_const
  ((1-(t:Z)*OR)*(2-(t:Z)*OR))
 refine Q2.congr_deriv ?_;have nr:(u:Z)≠0:=Complex.ofReal_ne_zero.mpr hu;field_simp[uS,uR,nr];ring
def De (α β t:G) {p q:G} (F:0< p) (T0:p<=q):
  let G1:G->Z:=fun u=>(u:Z)*BO t u/(1-(t:Z)*OR)
  let G2:G->Z:=fun u=>
    (u:Z)^2*BO t u/((1-(t:Z)*OR)*(2-(t:Z)*OR))
  ∫u in p..q,((α*u+β:G):Z)*BO t u=
    (((α*q+β:G):Z)*G1 q-(α:Z)*G2 q)-
      (((α*p+β:G):Z)*G1 p-(α:Z)*G2 p):=by
 intro G1 G2
 have F7: ∀u∈Set.uIcc p q,
    NX (fun x:G=>((α*x+β:G):Z)*G1 x-(α:Z)*G2 x)
      (((α*u+β:G):Z)*BO t u) u:=by
  intro u hu;rw[HL T0] at hu;have vY:u≠0:=b6 (a1 F hu.1)
  have kS:NX (fun x:G=>((α*x+β:G):Z)) (α:Z) u:=by
    have O:NX (fun x:G=>α*x+β) α u:=by simpa using ((i1 u).const_mul α).add_const β
    exact O.ofReal_comp
  have O:=kS.mul (GC t vY);have o:=(GB t vY).const_mul (α:Z);refine (O.sub o).congr_deriv ?_;ring
 have K6:Nm (fun u:G=>((α*u+β:G):Z)*BO t u) (OT p q):=by
  refine Hz ?_ ?_
  · exact Complex.continuous_ofReal.comp_continuousOn
      ((B1.mul p4).add B1)
  · refine Complex.continuous_exp.comp_continuousOn ?_
    refine B1.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
    refine continuousOn_log.mono fun x e=>b6 (a1 F e.1)
 exact Gj F7 (K6.intervalIntegrable_of_Icc T0)
def FU (α β t:G) {u:G} (hu:u≠0):
  let g:G->Z:=fun x=>((α*x+β:G):Z)*BO t x
  let g':G->Z:=fun x=>
    ((α:Z)+((α*x+β:G):Z)*(-(t:Z)*OR/(x:Z)))*BO t x
  let bs:G->Z:=fun x=>
    (2*(α:Z)*(-(t:Z)*OR/(x:Z))+
      ((α*x+β:G):Z)*(((t:Z)*OR-(t:Z)^2)/(x:Z)^2))*BO t x
  NX g (g' u) u/\NX g' (bs u) u:=by
 intro g g' bs;have nr:(u:Z)≠0:=Complex.ofReal_ne_zero.mpr hu
 have kS:NX (fun x:G=>((α*x+β:G):Z)) (α:Z) u:=by
  have O:NX (fun x:G=>α*x+β) α u:=by simpa using ((i1 u).const_mul α).add_const β
  exact O.ofReal_comp
 have hg:NX g (g' u) u:=by refine (kS.mul (Ct t hu)).congr_deriv ?_;simp only[g'];ring
 have tk:NX g' (bs u) u:=by
  have P4:NX (fun x:G=>-(t:Z)*OR/(x:Z))
      ((t:Z)*OR/(u:Z)^2) u:=by
    have O:NX (fun x:G=>(x:Z)⁻¹) (-(1/(u:Z)^2)) u:=by have h:=((i1 u).ofReal_comp).inv nr;refine h.congr_deriv ?_;simp[neg_div]
    have o:=O.const_mul (-(t:Z)*OR)
    have lw:(fun x:G=>-(t:Z)*OR/(x:Z))=
        (fun x:G=>-(t:Z)*OR*(x:Z)⁻¹):=by ext x;rw[i7]
    rw[lw];refine o.congr_deriv ?_;ring
  have qn:NX
      (fun x:G=>(α:Z)+((α*x+β:G):Z)*(-(t:Z)*OR/(x:Z)))
      ((α:Z)*(-(t:Z)*OR/(u:Z))+
        ((α*u+β:G):Z)*((t:Z)*OR/(u:Z)^2)) u:=by simpa using (kS.mul P4).const_add (α:Z)
  refine (qn.mul (Ct t hu)).congr_deriv ?_;simp only[bs];field_simp[nr];linear_combination (((α*u+β:G):Z)*(t:Z)^2*BO t u)*Complex.I_sq
 exact ⟨hg,tk⟩
def GA (N:ℕ) (hN:4<=N) (t:G):
  let a:=N/2
  let b:=N
  let c:=2*N
  let d:=2*N+N/2
  let g1:G->Z:=fun u=>(((1/((b-a:ℕ):G))*u+
    (-(a:G)/((b-a:ℕ):G)):G):Z)*BO t u
  let g2:G->Z:=fun u=>(((0:G)*u+1:G):Z)*BO t u
  let g3:G->Z:=fun u=>(((-(1/((d-c:ℕ):G)))*u+
    ((d:G)/((d-c:ℕ):G)):G):Z)*BO t u
  ∑n∈Icc 1 (3*N), (As N (n:G):Z)*AV t n=
    ((g1 (a:G)+g1 (b:G))/2+ ∑k∈Ioo a b,g1 (k:G))+
    ((g2 (b:G)+g2 (c:G))/2+ ∑k∈Ioo b c,g2 (k:G))+
    ((g3 (c:G)+g3 (d:G))/2+ ∑k∈Ioo c d,g3 (k:G)):=by
 intro a b c d g1 g2 g3;have W5:a< b:=by omega
 have hbc:b< c:=by omega
 have zk:c< d:=by omega
 have hd3:d<=3*N:=by omega
 have oS:(0:G)<((b-a:ℕ):G):=by exact_mod_cast (by omega:0< b-a)
 have oL:(0:G)<((d-c:ℕ):G):=by exact_mod_cast (by omega:0< d-c)
 have W3:((b-a:ℕ):G)=(b:G)-(a:G):=Gw (a4 W5);have W2:((d-c:ℕ):G)=(d:G)-(c:G):=Gw (a4 zk)
 have xj:g1 (a:G)=0:=by
  simp only[g1];have h0:1/((b-a:ℕ):G)*(a:G)+ -(a:G)/((b-a:ℕ):G)=0:=by ring
  rw[h0];simp
 have xi:g1 (b:G)=AV t b:=by
  simp only[g1,Ca];have O:1/((b-a:ℕ):G)*(b:G)+ -(a:G)/((b-a:ℕ):G)=1:=by field_simp[b6 oS];linarith[W3]
  rw[O];simp
 have xh:g2 (b:G)=AV t b:=by simp[g2,Ca]
 have xg:g2 (c:G)=AV t c:=by simp[g2,Ca]
 have xf:g3 (c:G)=AV t c:=by
  simp only[g3,Ca];have O: -(1/((d-c:ℕ):G))*(c:G)+(d:G)/((d-c:ℕ):G)=1:=by field_simp[b6 oL];linarith[W2]
  rw[O];simp
 have xe:g3 (d:G)=0:=by
  simp only[g3];have h0: -(1/((d-c:ℕ):G))*(d:G)+(d:G)/((d-c:ℕ):G)=0:=by ring
  rw[h0];simp
 have nM: ∑n∈Icc 1 (3*N), (As N (n:G):Z)*AV t n=
    ∑n∈Ioo a d,(As N (n:G):Z)*AV t n:=by
  symm;refine n0 ?_ ?_
  · intro n T;rw[p6] at T;rw[d5];omega
  · intro n T ku
    rw[d5] at T;rw[p6] at ku
    have h0:As N (n:G)=0:=by
      by_cases hle:n<=a
      · exact Fc (by exact_mod_cast hle)
      · have hge:d<=n:=by omega
        exact Fb (by omega) (by exact_mod_cast hge)
    simp[h0]
 rw[nM,xj,xi,xh,xg,xf,xe]
 have uc: ∑n∈Ioo a d,(As N (n:G):Z)*AV t n=
    (∑k∈Ioo a b,(As N (k:G):Z)*AV t k)+
    (As N (b:G):Z)*AV t b+
    (∑k∈Ioo b c,(As N (k:G):Z)*AV t k)+
    (As N (c:G):Z)*AV t c+
    (∑k∈Ioo c d,(As N (k:G):Z)*AV t k):=by
  have O:Ioo a d=Ioo a b∪({b}∪(Ioo b c∪({c}∪Ioo c d))):=by ext x;simp only[p6,i0,l4];omega
  rw[O];rw[j3 (by rw[e9];intro x e;simp only[p6,i0,l4] at e⊢;omega)]
  rw[j3 (by rw[e9];intro x e;simp only[p6,i0,l4] at e⊢;omega)]
  rw[j3 (by rw[e9];intro x e;simp only[p6,i0,l4] at e⊢;omega)]
  rw[j3 (by rw[e9];intro x e;simp only[p6,l4] at e⊢;omega)]
  simp only[o7];ring
 rw[uc]
 have yD:As N (b:G)=1:=
  Cc (by omega) (i5 _) (by linarith[show (0:G)<=(N:G) by positivity])
 have yC:As N (c:G)=1:=
  Cc (by omega) (by push_cast[c];linarith) (by push_cast[c];linarith)
 have bJ: ∑k∈Ioo a b,(As N (k:G):Z)*AV t k=
    ∑k∈Ioo a b,g1 (k:G):=by
  refine a0 rfl fun k hk=>?_;rw[p6] at hk;have ha_lt:((N/2:ℕ):G)<(k:G):=by exact_mod_cast hk.1
  have lT:(k:G)<(N:G):=by exact_mod_cast hk.2
  have hw:As N (k:G)=
      1/((b-a:ℕ):G)*(k:G)+ -(a:G)/((b-a:ℕ):G):=by
    unfold As;rw[d8 (by linarith),f2 lT]
    simp only[a,b];ring
  simp only[g1,Ca,hw]
 have aH: ∑k∈Ioo b c,(As N (k:G):Z)*AV t k=
    ∑k∈Ioo b c,g2 (k:G):=by
  refine a0 rfl fun k hk=>?_;rw[p6] at hk
  have hw:As N (k:G)=1:=
    Cc (by omega) (by exact_mod_cast (a4 hk.1))
      (by exact_mod_cast (a4 hk.2))
  simp[g2,Ca,hw]
 have tD: ∑k∈Ioo c d,(As N (k:G):Z)*AV t k=
    ∑k∈Ioo c d,g3 (k:G):=by
  refine a0 rfl fun k hk=>?_;rw[p6] at hk;have hc_lt:2*(N:G)<(k:G):=by exact_mod_cast hk.1
  have uT:(k:G)<((2*N+N/2:ℕ):G):=by exact_mod_cast hk.2
  have O:((N/2:ℕ):G)<(k:G):=by exact_mod_cast (by omega:N/2< k)
  have o:(N:G)<=(k:G):=by exact_mod_cast (by omega:N<=k)
  have hw:As N (k:G)=
      -(1/((d-c:ℕ):G))*(k:G)+(d:G)/((d-c:ℕ):G):=by
    unfold As;rw[d8 (by linarith),d8 (by linarith),d8 (by linarith),f2 (a4 uT)]
    have rV:d-c=N/2:=by omega
    simp only[d,rV];ring
  simp only[g3,Ca,hw]
 rw[yD,yC,bJ,aH,tD];simp only[Hn,s5];ring
set_option maxHeartbeats 0 in
def Dd {N:ℕ} (D4:(0:G)<(N:G)) (t:G) {p q:ℕ} {α β:G} (kp:(N:G)/3<=(p:G)) (T0:p< q) (KN: |α| <=3/(N:G)) (ok: ∀u∈OT (p:G) (q:G), |α*u+β| <=1): ‖(((((α*(p:G)+β:G):Z)*BO t (p:G)+ ((α*(q:G)+β:G):Z)*BO t (q:G))/2+ ∑k∈Ioo p q,((α*(k:G)+β:G):Z)*BO t (k:G))- ∫u in (p:G)..(q:G), ((α*u+β:G):Z)*BO t u)‖ <= ((q-p:ℕ):G)*(((27* |t| +9*t^2)/(N:G)^2)/2):=by
 let bs:G->Z:=fun x=>
  (2*(α:Z)*(-(t:Z)*OR/(x:Z))+
    ((α*x+β:G):Z)*(((t:Z)*OR-(t:Z)^2)/(x:Z)^2))*BO t x
 have F0:(0:G)<(p:G):=by linarith
 have iZ:Nm bs (OT (p:G) (q:G)):=by
  have iq:Nm (BO t) (OT (p:G) (q:G)):=by refine Complex.continuous_exp.comp_continuousOn ?_;refine B1.mul (Complex.continuous_ofReal.comp_continuousOn ?_);exact continuousOn_log.mono fun x e=>b6 (a1 F0 e.1)
  have yz:Nm (fun x:G=>(x:Z)) (OT (p:G) (q:G)):=
    Complex.continuous_ofReal.comp_continuousOn p4
  have jE: ∀x∈OT (p:G) (q:G), (x:Z)≠0:=fun x e=>
    Complex.ofReal_ne_zero.mpr (b6 (a1 F0 e.1))
  refine Hz ?_ iq;refine ContinuousOn.add ?_ ?_
  · exact B1.mul (B1.div yz jE)
  · refine Hz ?_ ?_
    · exact Complex.continuous_ofReal.comp_continuousOn
        ((B1.mul p4).add B1)
    · exact B1.div (yz.pow 2) (fun x e=>g0 2 (jE x e))
 refine GD T0 (by positivity)
  (fun u hu=>(FU α β t (b6 (a1 F0 hu.1))).1)
  (fun u hu=>(FU α β t (b6 (a1 F0 hu.1))).2)
  iZ ?_
 intro u hu;have pU:(N:G)/3<=u:=a6 kp hu.1;have I4:0< u:=by linarith
 have hnorm_it: ‖(t:Z)*OR-(t:Z)^2‖ <=|t| +t^2:=by
  calc ‖(t:Z)*OR-(t:Z)^2‖
      <=‖(t:Z)*OR‖ + ‖(t:Z)^2‖ :=g8 _ _
    _= |t| +t^2:=by simp[Gl,o5]
 calc ‖bs u‖
     = ‖2*(α:Z)*(-(t:Z)*OR/(u:Z))+
         ((α*u+β:G):Z)*(((t:Z)*OR-(t:Z)^2)/(u:Z)^2)‖ :=by simp only[bs,d0,Cw,e3]
   _<=‖2*(α:Z)*(-(t:Z)*OR/(u:Z))‖ +
         ‖((α*u+β:G):Z)*(((t:Z)*OR-(t:Z)^2)/(u:Z)^2)‖ :=
       g9 _ _
   _<=2*(3/(N:G))*(|t| /((N:G)/3))+1*((|t| +t^2)/((N:G)/3)^2):=by
       apply e1
       · simp only[d0,v3,x0,JQ,Gl,
           II,e3,c4,b9 I4]
         have O: |t| /u<=|t| /((N:G)/3):=by gcongr
         have o:2* |α| <=2*(3/(N:G)):=by linarith
         exact b1 o O (by positivity) (by positivity)
       · simp only[d0,v3,Gl,w9,c4,
           b9 I4]
         have O: ‖(t:Z)*OR-(t:Z)^2‖ /u^2<=
             (|t| +t^2)/((N:G)/3)^2:=by
           have hsq:((N:G)/3)^2<=u^2:=by nlinarith
           calc ‖(t:Z)*OR-(t:Z)^2‖ /u^2
               <=(|t| +t^2)/u^2:=by gcongr
             _<=(|t| +t^2)/((N:G)/3)^2:=by gcongr
         exact b1 (ok u hu) O (by positivity) (by norm_num)
   _=(27* |t| +9*t^2)/(N:G)^2:=by field_simp[b6 D4];ring
def Fz {N:ℕ} {t:G} (hN:4<=N) (ht:t≠0) (pW: |t| <=(N:G)^((2:G)/3)): ‖∑n∈Icc 1 (3*N), (As N (n:G):Z)*AV t n‖ <= 108*((N:G)/t^2+(N:G)^((2:G)/3)):=by
 let a:=N/2;let b:=N;let c:=2*N;let d:=2*N+N/2;let Ly:G:=1/((b-a:ℕ):G);let NF:G:= -(a:G)/((b-a:ℕ):G);let NW:G:=0;let Ni:G:=1;let MG:G:= -(1/((d-c:ℕ):G));let NG:G:=(d:G)/((d-c:ℕ):G);let g1:G->Z:=fun u=>((Ly*u+NF:G):Z)*BO t u;let g2:G->Z:=fun u=>((NW*u+Ni:G):Z)*BO t u;let g3:G->Z:=fun u=>((MG*u+NG:G):Z)*BO t u
 let G2:G->Z:=fun u=>
  (u:Z)^2*BO t u/((1-(t:Z)*OR)*(2-(t:Z)*OR))
 have D4:(0:G)<(N:G):=by exact_mod_cast (by omega:0< N)
 have ce:(N:G)/3<=(a:G):=by
  have:N<=3*(N/2):=by omega
  have hR:(N:G)<=3*(a:G):=by exact_mod_cast this
  linarith
 have ee:(d:G)<=3*(N:G):=by exact_mod_cast (by omega:d<=3*N)
 have hba_ge:(N:G)/3<=((b-a:ℕ):G):=by
  have:N<=3*(b-a):=by omega
  have hR:(N:G)<=3*((b-a:ℕ):G):=by exact_mod_cast this
  linarith
 have hdc_ge:(N:G)/3<=((d-c:ℕ):G):=by
  have:N<=3*(d-c):=by omega
  have hR:(N:G)<=3*((d-c:ℕ):G):=by exact_mod_cast this
  linarith
 set no:G:=(27* |t| +9*t^2)/(N:G)^2 with jo
 have MA: |Ly| <=3/(N:G):=by
  have Ml:0< Ly:=l2 n3 (by linarith)
  rw[b9 Ml];simp only[Ly];rw[Ny (by linarith) D4]
  linarith
 have MB: |MG| <=3/(N:G):=by
  have I5:(0:G)< 1/((d-c:ℕ):G):=l2 n3 (by linarith)
  simp only[MG,p8,b9 I5];rw[Ny (by linarith) D4]
  linarith
 have h1_err:=Dd (α:=Ly) (β:=NF) D4 t ce (by omega:a< b) MA (by
  intro u hu;have W3:((b-a:ℕ):G)=(b:G)-(a:G):=Gw (by omega)
  have bv:Ly*u+NF=(u-(a:G))/((b-a:ℕ):G):=by simp only[Ly,NF];ring
  rw[bv,c1 (f9 (by linarith[hu.1]) (by linarith)),
    i6 (by linarith),W3]
  linarith[hu.2])
 have h2_err:=Dd (α:=NW) (β:=Ni) D4 t
  (a6 ce (by exact_mod_cast (by omega:a<=b))) (by omega:b< c) (by
  simp only[NW,abs_zero];positivity) (by
  intro u _;simp[NW,Ni])
 have h3_err:=Dd (α:=MG) (β:=NG) D4 t
  (a6 ce (by exact_mod_cast (by omega:a<=c))) (by omega:c< d) MB (by
  intro u hu;have W2:((d-c:ℕ):G)=(d:G)-(c:G):=Gw (by omega)
  have bv:MG*u+NG=((d:G)-u)/((d-c:ℕ):G):=by simp only[MG,NG];ring
  rw[bv,c1 (f9 (by linarith[hu.2]) (by linarith)),
    i6 (by linarith),W2]
  linarith[hu.1])
 have F4:(0:G)<(a:G):=by linarith
 have bg:(0:G)<(b:G):=D4;have sd:(0:G)<(c:G):=by positivity
 have bZ:=De Ly NF t (q:=(b:G)) F4
  (by exact_mod_cast (by omega:a<=b))
 have bY:=De NW Ni t (q:=(c:G)) bg
  (by exact_mod_cast (by omega:b<=c))
 have uD:=De MG NG t (q:=(d:G)) sd
  (by exact_mod_cast (by omega:c<=d))
 have rx:Ly*(a:G)+NF=0:=by simp only[Ly,NF];ring
 have rv:Ly*(b:G)+NF=1:=by
  have W3:((b-a:ℕ):G)=(b:G)-(a:G):=Gw (by omega)
  simp only[Ly,NF];field_simp[b6 (by linarith:(0:G)<((b-a:ℕ):G))]
  linarith
 have ru:MG*(c:G)+NG=1:=by
  have W2:((d-c:ℕ):G)=(d:G)-(c:G):=Gw (by omega)
  simp only[MG,NG];field_simp[b6 (by linarith:(0:G)<((d-c:ℕ):G))]
  linarith
 have rt:MG*(d:G)+NG=0:=by simp only[MG,NG];ring
 have fh:
    (∫u in (a:G)..(b:G),g1 u)+(∫u in (b:G)..(c:G),g2 u)+
      (∫u in (c:G)..(d:G),g3 u)=
    -(Ly:Z)*(G2 (b:G)-G2 (a:G))-(MG:Z)*(G2 (d:G)-G2 (c:G)):=by dsimp only[g1,g2,g3];rw[bZ,bY,uD,rx,rv,ru,rt];simp only[NW,Ni,v0,s1,IZ,Hn];ring
 have dj: ∀u:G,0<=u->u<=3*(N:G)->‖G2 u‖ <=9*(N:G)^2/t^2:=by
  intro u vY hu3;have O: |t| <=‖(1:Z)-(t:Z)*OR‖ :=by have:=JB ((1:Z)-(t:Z)*OR);simpa using this
  have o: |t| <=‖(2:Z)-(t:Z)*OR‖ :=by have:=JB ((2:Z)-(t:Z)*OR);simpa using this
  have K7:0< |t| :=abs_pos.mpr ht
  have oK:t^2<=
      ‖(1:Z)-(t:Z)*OR‖ * ‖(2:Z)-(t:Z)*OR‖ :=by rw[<- o5];nlinarith
  simp only[G2,v3,d0,w9,Gl,c4,
    c1 vY,Cw,e3]
  calc u^2/(‖(1:Z)-(t:Z)*OR‖ * ‖(2:Z)-(t:Z)*OR‖)
      <=(3*(N:G))^2/t^2:=by
        apply Nz (by positivity) (by nlinarith) (sq_pos_of_ne_zero ht) oK
    _=9*(N:G)^2/t^2:=by ring
 have hint_bd:
    ‖(∫u in (a:G)..(b:G),g1 u)+(∫u in (b:G)..(c:G),g2 u)+
      (∫u in (c:G)..(d:G),g3 u)‖ <=108*((N:G)/t^2):=by
  rw[fh];have xP:=dj (a:G) (by positivity) (by exact_mod_cast (by omega:a<=3*N))
  have xO:=dj (b:G) (by positivity) (by exact_mod_cast (by omega:b<=3*N))
  have xN:=dj (c:G) (by positivity) (by exact_mod_cast (by omega:c<=3*N))
  have xM:=dj (d:G) (by positivity) ee
  have rU: ‖G2 (b:G)-G2 (a:G)‖ <=18*(N:G)^2/t^2:=by
    calc ‖G2 (b:G)-G2 (a:G)‖ <=‖G2 (b:G)‖ + ‖G2 (a:G)‖ :=g8 _ _
      _<=9*(N:G)^2/t^2+9*(N:G)^2/t^2:=e1 xO xP
      _=18*(N:G)^2/t^2:=by ring
  have rT: ‖G2 (d:G)-G2 (c:G)‖ <=18*(N:G)^2/t^2:=by
    calc ‖G2 (d:G)-G2 (c:G)‖ <=‖G2 (d:G)‖ + ‖G2 (c:G)‖ :=g8 _ _
      _<=9*(N:G)^2/t^2+9*(N:G)^2/t^2:=e1 xM xN
      _=18*(N:G)^2/t^2:=by ring
  calc ‖-(Ly:Z)*(G2 (b:G)-G2 (a:G))-(MG:Z)*(G2 (d:G)-G2 (c:G))‖
      <=‖-(Ly:Z)*(G2 (b:G)-G2 (a:G))‖ + ‖(MG:Z)*(G2 (d:G)-G2 (c:G))‖ :=
        g8 _ _
    _<=(3/(N:G))*(18*(N:G)^2/t^2)+(3/(N:G))*(18*(N:G)^2/t^2):=by
        apply e1
        · rw[d0,x0,Gl,c4]
          exact b1 MA rU (d2 _) (by positivity)
        · rw[d0,Gl,c4]
          exact b1 MB rT (d2 _) (by positivity)
    _=108*((N:G)/t^2):=by field_simp[b6 D4,ht];ring
 have hrem_bd:(((b-a:ℕ):G)+((c-b:ℕ):G)+((d-c:ℕ):G))*(no/2)<=
    36*(N:G)^((2:G)/3):=by
  have V6:((b-a:ℕ):G)+((c-b:ℕ):G)+((d-c:ℕ):G)<=2*(N:G):=by
    have:(b-a)+(c-b)+(d-c)<=2*N:=by omega
    exact_mod_cast this
  have sE:(1:G)<=(N:G):=by exact_mod_cast (by omega:1<=N)
  have ht_div: |t| /(N:G)<=(N:G)^((2:G)/3):=by
    calc |t| /(N:G)<=|t| /1:=by gcongr
      _= |t| :=div_one _
      _<=(N:G)^((2:G)/3):=pW
  have ht2_div:t^2/(N:G)<=(N:G)^((2:G)/3):=by
    have hsq:t^2<=((N:G)^((2:G)/3))^2:=by rw[<- o5];exact OH (r5 t) pW 2
    have O4:((N:G)^((2:G)/3))^2/(N:G)=(N:G)^((1:G)/3):=by
      rw[<- b8 ((N:G)^((2:G)/3)) 2,
        <-c7 (a4 D4)]
      conv_lhs=>rhs;rw[<- c6 (N:G)]
      rw[<- k8 D4];norm_num
    have K5:(N:G)^((1:G)/3)<=(N:G)^((2:G)/3):=
      Ok sE (by norm_num)
    calc t^2/(N:G)<=((N:G)^((2:G)/3))^2/(N:G):=by gcongr
      _=(N:G)^((1:G)/3):=O4
      _<=(N:G)^((2:G)/3):=K5
  calc (((b-a:ℕ):G)+((c-b:ℕ):G)+((d-c:ℕ):G))*(no/2)
      <=(2*(N:G))*(no/2):=Om V6 (by positivity)
    _=27*(|t| /(N:G))+9*(t^2/(N:G)):=by rw[jo];field_simp[b6 D4]
    _<=27*(N:G)^((2:G)/3)+9*(N:G)^((2:G)/3):=by linarith
    _=36*(N:G)^((2:G)/3):=by ring
 rw[GA N hN t];set T1:=(g1 (a:G)+g1 (b:G))/2+ ∑k∈Ioo a b,g1 (k:G);set T2:=(g2 (b:G)+g2 (c:G))/2+ ∑k∈Ioo b c,g2 (k:G);set T3:=(g3 (c:G)+g3 (d:G))/2+ ∑k∈Ioo c d,g3 (k:G);set I1:= ∫u in (a:G)..(b:G),g1 u;set I2:= ∫u in (b:G)..(c:G),g2 u;set I3:= ∫u in (c:G)..(d:G),g3 u;have C6:T1+T2+T3=(I1+I2+I3)+((T1-I1)+(T2-I2)+(T3-I3)):=by ring
 rw[C6]
 have cm: ‖(I1+I2+I3)+((T1-I1)+(T2-I2)+(T3-I3))‖ <=
    ‖I1+I2+I3‖ +(‖T1-I1‖ + ‖T2-I2‖ + ‖T3-I3‖):=by
  calc ‖(I1+I2+I3)+((T1-I1)+(T2-I2)+(T3-I3))‖
      <=‖I1+I2+I3‖ + ‖(T1-I1)+(T2-I2)+(T3-I3)‖ :=g9 _ _
    _<=‖I1+I2+I3‖ +(‖(T1-I1)+(T2-I2)‖ + ‖T3-I3‖):=by gcongr;exact g9 _ _
    _<=‖I1+I2+I3‖ +(‖T1-I1‖ + ‖T2-I2‖ + ‖T3-I3‖):=by gcongr;exact g9 _ _
 have dA:0<=(N:G)^((2:G)/3):=by positivity
 linarith
def Fy {x:G} (e:x≠0): iteratedDeriv 2 log x= -(x^2)⁻¹:=by
 rw[u9,v4];have G0:deriv log=ᶠ[nhds x] (fun u:G=>u⁻¹):=by filter_upwards[isOpen_ne.mem_nhds e] with u hu;exact (o3 hu).deriv
 rw[G0.deriv_eq];exact (t7 e).deriv
def Fx {N:ℕ} {t:G} (hN:4<=N) (L3:(N:G)^((2:G)/3)< |t|) (M3: |t| <=4*(N:G)): ‖∑n∈Icc 1 (3*N), (As N (n:G):Z)*AV t n‖ <= 100000*(N:G)^((2:G)/3):=by
 let a:=N/2;let b:=N;let c:=2*N;let d:=2*N+N/2;have D4:(0:G)<(N:G):=by exact_mod_cast (by omega:0< N)
 have sE:(1:G)<=(N:G):=by exact_mod_cast (by omega:1<=N)
 have K7:0< |t| :=g5 (by positivity) L3
 have ce:(N:G)/3<=(a:G):=by
  have:N<=3*(N/2):=by omega
  have hR:(N:G)<=3*(a:G):=by exact_mod_cast this
  linarith
 have ee:(d:G)<=3*(N:G):=by exact_mod_cast (by omega:d<=3*N)
 have aD: ∀p q:ℕ,a<=p->p<=q->q<=d->
    ‖∑n∈Ioc p q,AV t n‖ <=15552*(N:G)^((2:G)/3):=by
  intro p q lV T0 yR;let f:G->G:=fun u=>(-t/(2*π))*log u
  have H0: ∑n∈Ioc p q,AV t n= ∑n∈Ioc p q,An (f (n:G)):=
    a0 rfl fun n _=>Fd t n
  rw[H0];set C5:G:= |t| /(18*π*(N:G)^2) with K0;have R2:0< C5:=by positivity
  have nB:=FV T0 f R2 (by norm_num:(1:G)<=81) (by
    intro x e
    have bu:x≠0:=b6 (by
      have:(N:G)/3<=(p:G):=a6 ce (by exact_mod_cast lV)
      linarith[e.1])
    exact contDiffAt_const.mul (contDiffAt_log.mpr bu)) (by
    intro x e;have aB:(N:G)/3<=x:=a6 ce (a6 (by exact_mod_cast lV) e.1)
    have fX:x<=3*(N:G):=a6 e.2 (a6 (by exact_mod_cast yR) ee)
    have N7:0< x:=by linarith
    have rW:iteratedDeriv 2 f x=(-t/(2*π))*(-(x^2)⁻¹):=by show iteratedDeriv 2 (fun u=>(-t/(2*π))*log u) x=_;rw[w2,Fy (b6 N7)]
    rw[rW,s8,s9,p8,b9 (by positivity:0< 2*π),
      p8,abs_inv,b9 (i8 N7)]
    have bN: |t| /(2*π)*(x^2)⁻¹= |t| /(2*π*x^2):=by rw[i7,i7];ring
    rw[bN];constructor
    · rw[K0]
      have hsq:x^2<=9*(N:G)^2:=by nlinarith
      have O7:2*π*x^2<=18*π*(N:G)^2:=by nlinarith[HH]
      exact a5 (a4 K7) (by positivity) O7
    · rw[K0]
      have hsq:(N:G)^2/9<=x^2:=by nlinarith
      have O7:2*π*((N:G)^2/9)<=2*π*x^2:=by nlinarith[HH]
      calc |t| /(2*π*x^2)
          <=|t| /(2*π*((N:G)^2/9)):=
            a5 (a4 K7) (by positivity) O7
        _=81*(|t| /(18*π*(N:G)^2)):=by
            field_simp[HG,b6 D4];ring)
  have V6:((q-p:ℕ):G)<=3*(N:G):=by
    have:q-p<=3*N:=by omega
    exact_mod_cast this
  have hN_sqrt_lam:(N:G)*sqrt C5<=(N:G)^((2:G)/3):=by
    have O:((N:G)*sqrt C5)^2<=((N:G)^((2:G)/3))^2:=by
      rw[m8,B5 (a4 R2),K0];have L0:(N:G)^2*(|t| /(18*π*(N:G)^2))= |t| /(18*π):=by field_simp[HG,b6 D4]
      rw[L0];have wD:(3:G)< π:=Real.pi_gt_three
      have hleN: |t| /(18*π)<=(N:G):=by
        rw[OA (by positivity)]
        nlinarith
      have hN_le_pow:(N:G)<=((N:G)^((2:G)/3))^2:=by
        rw[<- b8 ((N:G)^((2:G)/3)) 2,
          <-c7 (a4 D4)]
        conv_lhs=>rw[<- c6 (N:G)]
        exact Ok sE (by norm_num)
      linarith
    nlinarith[a8 ((N:G)*sqrt C5-(N:G)^((2:G)/3)),
      w1 C5,j7 (a4 D4) ((2:G)/3)]
  have hinv_sqrt_lam:1/sqrt C5<=9*(N:G)^((2:G)/3):=by
    have hpi4:π< 4:=Real.pi_lt_four
    have O:(1/sqrt C5)^2<=(9*(N:G)^((2:G)/3))^2:=by
      rw[w7,B7,B5 (a4 R2),K0,one_div_div]
      have nV:((N:G)^((2:G)/3))^2*(N:G)^((2:G)/3)=(N:G)^2:=by
        rw[<- k9,<-b8 ((N:G)^((2:G)/3)) 3,
          <-c7 (a4 D4)]
        norm_num
      rw[OA K7]
      have F5:(9*(N:G)^((2:G)/3))^2*(N:G)^((2:G)/3)=81*(N:G)^2:=by
        calc (9*(N:G)^((2:G)/3))^2*(N:G)^((2:G)/3)
            =81*(((N:G)^((2:G)/3))^2*(N:G)^((2:G)/3)):=by ring
          _=81*(N:G)^2:=by rw[nV]
      have hlt_mul:(9*(N:G)^((2:G)/3))^2*(N:G)^((2:G)/3)<=
          (9*(N:G)^((2:G)/3))^2* |t| :=by
        exact Ou (a4 L3) (by positivity)
      nlinarith[i8 D4]
    have ua:0<=1/sqrt C5:=by positivity
    have tZ:0<=9*(N:G)^((2:G)/3):=by positivity
    nlinarith
  calc ‖∑n∈Ioc p q,An (f (n:G))‖
      <=16*81*(((q-p:ℕ):G)*sqrt C5+1/sqrt C5):=nB
    _<=16*81*(3*(N:G)*sqrt C5+1/sqrt C5):=by have h0:0<=sqrt C5:=w1 _;nlinarith
    _<=16*81*(3*(N:G)^((2:G)/3)+9*(N:G)^((2:G)/3)):=by linarith
    _=15552*(N:G)^((2:G)/3):=by ring
 have C6: ∑n∈Icc 1 (3*N), (As N (n:G):Z)*AV t n=
    (∑n∈Ioc a b,(As N (n:G):Z)*AV t n)+
    (∑n∈Ioc b c,(As N (n:G):Z)*AV t n)+
    (∑n∈Ioc c d,(As N (n:G):Z)*AV t n):=by
  have wv: ∑n∈Icc 1 (3*N), (As N (n:G):Z)*AV t n=
      ∑n∈Ioc a d,(As N (n:G):Z)*AV t n:=by
    symm;refine n0 ?_ ?_
    · intro n T;rw[d7] at T;rw[d5];omega
    · intro n T ku
      rw[d5] at T;rw[d7] at ku
      have h0:As N (n:G)=0:=by
        by_cases hle:n<=a
        · exact Fc (by exact_mod_cast hle)
        · exact Fb (by omega) (by exact_mod_cast (by omega:d<=n))
      simp[h0]
  rw[wv];have hu:Ioc a d=(Ioc a b∪Ioc b c)∪Ioc c d:=by ext x;simp only[d7,i0];omega
  rw[hu,j3 (by rw[e9];intro x e;simp only[d7,i0] at e⊢;omega),
    j3 (by rw[e9];intro x e;simp only[d7] at e⊢;omega)]
 have hpiece1: ‖∑n∈Ioc a b,(As N (n:G):Z)*AV t n‖ <=
    2*1*(15552*(N:G)^((2:G)/3)):=by
  apply Db (by omega:a<=b) (fun n=>As N (n:G)) (AV t)
    (by norm_num) (by positivity)
    (fun n _=>⟨Cu N _,Cx N _⟩)
  · left
    intro m n hm kB T
    by_cases ui:n=N
    · rw[ui,Cc (by omega) (i5 _) (by linarith)]
      exact Cx N _
    · have qd:(m:G)<(N:G):=by exact_mod_cast (by omega:m< N)
      have bS:(n:G)<(N:G):=by exact_mod_cast (by omega:n< N)
      have dM:((N/2:ℕ):G)<(m:G):=by exact_mod_cast hm
      have kx:((N/2:ℕ):G)<(n:G):=by exact_mod_cast (by omega:N/2< n)
      unfold As
      rw[d8 (by linarith),f2 qd,d8 (by linarith),f2 bS]
      gcongr
  · intro k nu wd;exact aD a k (i5 _) nu (by omega)
 have hpiece2: ‖∑n∈Ioc b c,(As N (n:G):Z)*AV t n‖ <=
    2*1*(15552*(N:G)^((2:G)/3)):=by
  apply Db (by omega:b<=c) (fun n=>As N (n:G)) (AV t)
    (by norm_num) (by positivity)
    (fun n _=>⟨Cu N _,Cx N _⟩)
  · left
    intro m n hm kB T
    have yB:As N (m:G)=1:=
      Cc (by omega) (by exact_mod_cast (by omega:N<=m))
        (by exact_mod_cast (by omega:m<=2*N))
    have yA:As N (n:G)=1:=
      Cc (by omega) (by exact_mod_cast (by omega:N<=n))
        (by exact_mod_cast T)
    rw[yB,yA]
  · intro k nu wd;exact aD b k (by omega) nu (by omega)
 have hpiece3: ‖∑n∈Ioc c d,(As N (n:G):Z)*AV t n‖ <=
    2*1*(15552*(N:G)^((2:G)/3)):=by
  apply Db (by omega:c<=d) (fun n=>As N (n:G)) (AV t)
    (by norm_num) (by positivity)
    (fun n _=>⟨Cu N _,Cx N _⟩)
  · right
    intro m n hm kB T
    have dM:2*(N:G)<(m:G):=by exact_mod_cast hm
    have kx:2*(N:G)<(n:G):=by exact_mod_cast (by omega:2*N< n)
    have ae:(m:G)<=((2*N+N/2:ℕ):G):=by exact_mod_cast (by omega:m<=d)
    have pZ:(n:G)<=((2*N+N/2:ℕ):G):=by exact_mod_cast T
    have hhalf_lt:((N/2:ℕ):G)< 2*(N:G):=by exact_mod_cast (by omega:N/2< 2*N)
    have hN_lt:(N:G)< 2*(N:G):=by linarith
    unfold As
    rw[d8 (by linarith),d8 (by linarith),d8 (by linarith),f2 pZ,
      d8 (by linarith),d8 (by linarith),d8 (by linarith),f2 ae]
    gcongr
  · intro k nu wd;exact aD c k (by omega) nu wd
 rw[C6]
 have cm: ‖(∑n∈Ioc a b,(As N (n:G):Z)*AV t n)+
    (∑n∈Ioc b c,(As N (n:G):Z)*AV t n)+
    (∑n∈Ioc c d,(As N (n:G):Z)*AV t n)‖ <=
    ‖∑n∈Ioc a b,(As N (n:G):Z)*AV t n‖ +
    ‖∑n∈Ioc b c,(As N (n:G):Z)*AV t n‖ +
    ‖∑n∈Ioc c d,(As N (n:G):Z)*AV t n‖ :=by
  calc _<=‖(∑n∈Ioc a b,(As N (n:G):Z)*AV t n)+
            (∑n∈Ioc b c,(As N (n:G):Z)*AV t n)‖ +
            ‖∑n∈Ioc c d,(As N (n:G):Z)*AV t n‖ :=g9 _ _
    _<=_:=by gcongr;exact g9 _ _
 have dA:0<=(N:G)^((2:G)/3):=by positivity
 linarith
theorem Fw: ∃Ot:G,0< Ot/\ ∀(N:ℕ) (t:G),4<=N->t≠0->|t| <=4*(N:G)-> ‖∑n∈Icc 1 (3*N), (As N (n:G):Z)*AV t n‖ <= Ot*((N:G)/t^2+(N:G)^((2:G)/3)):=by
 refine ⟨100000,by norm_num,?_⟩
 intro N t hN ht M3;by_cases J1: |t| <=(N:G)^((2:G)/3)
 · have h:=Fz hN ht J1
   have S4:0<=(N:G)/t^2+(N:G)^((2:G)/3):=by positivity
   linarith
 · push Not at J1
   have h:=Fx hN J1 M3
   have S4:0<=(N:G)/t^2:=by positivity
   linarith
def Fv (w:Z): ‖w‖ ^2=(w*starRingEnd Z w).re:=by rw[Hj,IL,HB]
def Fu {M N H:ℕ} (hMN:M<=N) (hH:1<=H) (Oq:ℕ->Z) (hz: ∀n,‖Oq n‖ =1): ‖∑n∈Ioc M N,Oq n‖ ^2<= (((N-M:ℕ):G)+(H:G))/(H:G)* (((N-M:ℕ):G)+ 2* ∑d∈Ico 1 H, ‖∑n∈Ioc M (N-d),Oq (n+d)*starRingEnd Z (Oq n)‖):=by
 set Os:OQ ℕ:=Ioc M (N+H);let g:ℕ->ℕ->Z:=fun m h=>if M+h< m/\m<=N+h then Oq (m-h) else 0
 have X8:(Os.card:G)=((N-M:ℕ):G)+(H:G):=by
  have hc:Os.card=N-M+H:=by simp only[Os,Hg];omega
  rw[hc];push_cast;ring
 have Ah:(0:G)<(H:G):=by exact_mod_cast (by omega:0< H)
 have qR: ∀h∈range H,∑m∈Os,g m h= ∑n∈Ioc M N,Oq n:=by
  intro h hh;rw[u1] at hh
  have ly: ∑m∈Os,g m h=
      ∑m∈Os.filter (fun m=>M+h< m/\m<=N+h),Oq (m-h):=by simp only[g,sum_ite,sum_const_zero,add_zero]
  rw[ly];have eP:Os.filter (fun m=>M+h< m/\m<=N+h)=Ioc (M+h) (N+h):=by ext m;simp only[Os,a3,d7];omega
  rw[eP];symm;refine v1 (fun n=>n+h) ?_ ?_ ?_ ?_
  · intro n T;rw[d7] at T⊢;omega
  · intro a _ b _ W5;dsimp only at W5;omega
  · intro m hm
    rw[i9,d7] at hm
    exact ⟨m-h,by rw[i9,d7];omega,by dsimp only;omega⟩
  · intro n _;simp
 have sJ:((H:ℕ):Z)* ∑n∈Ioc M N,Oq n=
    ∑m∈Os,∑h∈range H,g m h:=by
  rw[g7]
  calc ((H:ℕ):Z)* ∑n∈Ioc M N,Oq n
      = ∑_h∈range H,∑n∈Ioc M N,Oq n:=by simp
    _= ∑h∈range H,∑m∈Os,g m h:=
        a0 rfl fun h hh=>(qR h hh).symm
 have zi:((H:G)* ‖∑n∈Ioc M N,Oq n‖)^2<=
    (Os.card:G)* ∑m∈Os,‖∑h∈range H,g m h‖ ^2:=by
  have kr:(H:G)* ‖∑n∈Ioc M N,Oq n‖ =
      ‖∑m∈Os,∑h∈range H,g m h‖ :=by rw[<- sJ,d0,Complex.norm_natCast]
  rw[kr]
  have cm: ‖∑m∈Os,∑h∈range H,g m h‖ <=
      ∑m∈Os,(1:G)* ‖∑h∈range H,g m h‖ :=by simpa using f0 Os (fun m=>∑h∈range H,g m h)
  have hsq: ‖∑m∈Os,∑h∈range H,g m h‖ ^2<=
      (∑m∈Os,(1:G)* ‖∑h∈range H,g m h‖)^2:=
    OH (d2 _) cm 2
  have uV:=y5 Os (fun _=>(1:G))
    (fun m=>‖∑h∈range H,g m h‖)
  simp only[B7,e2,c5,e3] at uV;exact a6 hsq uV
 let Ox:ℕ->ℕ->Z:=fun Jz Jw=>∑m∈Os,g m Jz*starRingEnd Z (g m Jw)
 have V7: ∑m∈Os,‖∑h∈range H,g m h‖ ^2=
    ∑p∈range H×ˢ range H,(Ox p.1 p.2).re:=by
  have O: ∀m∈Os,‖∑h∈range H,g m h‖ ^2=
      ∑Jz∈range H,∑Jw∈range H,(g m Jz*starRingEnd Z (g m Jw)).re:=by intro m _;rw[Fv,u2,n8];simp_rw[b5];rw[Hv];refine a0 rfl fun Jz _=>?_;rw[Hv]
  rw[a0 rfl O,sum_product];rw[g7];refine a0 rfl fun Jz _=>?_;rw[g7];refine a0 rfl fun Jw _=>?_;rw[Hv]
 have pD: ∀h∈range H,(Ox h h).re=((N-M:ℕ):G):=by
  intro h hh;rw[u1] at hh
  have O:Ox h h= ∑m∈Os,(if M+h< m/\m<=N+h then (1:Z) else 0):=by
    refine a0 rfl fun m _=>?_;simp only[g];split_ifs
    · rw[Hj,HB,hz,B7,Hn]
    · simp
  rw[O,Hv]
  have o: ∑m∈Os,(if M+h< m/\m<=N+h then (1:Z) else 0).re=
      ((Os.filter (fun m=>M+h< m/\m<=N+h)).card:G):=by rw[card_eq_sum_ones,Nat.cast_sum,Hs];rw[e7];refine a0 rfl fun m _=>?_;split_ifs<;> simp
  rw[o];have eP:Os.filter (fun m=>M+h< m/\m<=N+h)=Ioc (M+h) (N+h):=by ext m;simp only[Os,a3,d7];omega
  rw[eP,Hg];have:N+h-(M+h)=N-M:=by omega
  rw[this]
 have vD: ∀Jz∈range H,∀Jw∈range H,Jz< Jw->
    Ox Jz Jw= ∑n∈Ioc M (N-(Jw-Jz)),
      Oq (n+(Jw-Jz))*starRingEnd Z (Oq n):=by
  intro Jz NZ Jw Na hlt;rw[u1] at NZ Na
  have O:Ox Jz Jw= ∑m∈Os.filter (fun m=>M+Jw< m/\m<=N+Jz),
      Oq (m-Jz)*starRingEnd Z (Oq (m-Jw)):=by
    rw[e7];refine a0 rfl fun m _=>?_;simp only[g];by_cases cc:M+Jz< m/\m<=N+Jz<;> by_cases tl:M+Jw< m/\m<=N+Jw
    · rw[f2 cc,f2 tl,f2 ⟨tl.1,cc.2⟩]
    · rw[f2 cc,d8 tl,map_zero,p0,d8 (by omega)]
    · rw[d8 cc,v0,d8 (by omega)]
    · rw[d8 cc,v0,d8 (by omega)]
  rw[O];have eP:Os.filter (fun m=>M+Jw< m/\m<=N+Jz)=Ioc (M+Jw) (N+Jz):=by ext m;simp only[Os,a3,d7];omega
  rw[eP];refine v1 (fun m=>m-Jw) ?_ ?_ ?_ ?_
  · intro m hm;rw[d7] at hm⊢;omega
  · intro a ha b hb W5
    rw[i9,d7] at ha hb;dsimp only at W5;omega
  · intro n T
    rw[i9,d7] at T
    exact ⟨n+Jw,by rw[i9,d7];omega,by dsimp only;omega⟩
  · intro m hm
    rw[d7] at hm
    have C9:m-Jz=m-Jw+(Jw-Jz):=by omega
    rw[C9]
 have pB: ∀Jz Jw,(Ox Jw Jz).re=(Ox Jz Jw).re:=by
  intro Jz Jw;have hc:Ox Jw Jz=starRingEnd Z (Ox Jz Jw):=by simp only[Ox,u2,p7,RingHomCompTriple.comp_apply,RingHom.id_apply];refine a0 rfl fun m _=>f3 _ _
  rw[hc,Complex.conj_re]
 set P:=range H×ˢ range H;set ak:=P.filter (fun p=>p.1=p.2);set fV:=P.filter (fun p=>p.1< p.2);set pQ:=P.filter (fun p=>p.2< p.1)
 have mF:P=ak∪(fV∪pQ):=by
  ext p;simp only[ak,fV,pQ,i0,a3];constructor
  · intro F
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inr (Or.inl ⟨F,h⟩)
    · exact Or.inl ⟨F,h⟩
    · exact Or.inr (Or.inr ⟨F,h⟩)
  · rintro (⟨F,_⟩ | ⟨F,_⟩ | ⟨F,_⟩)<;> exact F
 have rR:Disjoint ak (fV∪pQ):=by rw[e9];intro p F;simp only[ak,fV,pQ,a3,i0] at F⊢;omega
 have rQ:Disjoint fV pQ:=by rw[e9];intro p F;simp only[fV,pQ,a3] at F⊢;omega
 have iU: ∑p∈ak,(Ox p.1 p.2).re=(H:G)*((N-M:ℕ):G):=by
  have se: ∑p∈ak,(Ox p.1 p.2).re= ∑h∈range H,(Ox h h).re:=by
    symm;refine v1 (fun h=>(h,h)) ?_ ?_ ?_ ?_
    · intro h hh;simp[ak,P,hh]
    · intro a _ b _ W5;simpa using W5
    · intro p F
      simp only[i9,ak,P,a3,l7] at F
      exact ⟨p.1,F.1.1,Prod.ext rfl F.2⟩
    · intro _ _;rfl
  rw[se]
  calc ∑h∈range H,(Ox h h).re
      = ∑_h∈range H,((N-M:ℕ):G):=a0 rfl pD
    _=(H:G)*((N-M:ℕ):G):=by simp
 have iJ: ∑p∈pQ,(Ox p.1 p.2).re= ∑p∈fV,(Ox p.1 p.2).re:=by
  refine v1 (fun p=>(p.2,p.1)) ?_ ?_ ?_ ?_
  · intro p F;simp only[pQ,fV,P,a3,l7] at F⊢
    exact ⟨⟨F.1.2,F.1.1⟩,F.2⟩
  · intro a _ b _ W5;exact Prod.ext (l9 Prod.snd W5) (l9 Prod.fst W5)
  · intro p F
    simp only[i9,fV,P,a3,l7] at F
    refine ⟨(p.2,p.1),?_,rfl⟩
    simp only[i9,pQ,P,a3,l7]
    exact ⟨⟨F.1.2,F.1.1⟩,F.2⟩
  · intro p _;exact pB p.2 p.1
 have hlt_bd: ∑p∈fV,(Ox p.1 p.2).re<=
    (H:G)* ∑d∈Ico 1 H,
      ‖∑n∈Ioc M (N-d),Oq (n+d)*starRingEnd Z (Oq n)‖ :=by
  have aT: ∀p∈fV,p.2-p.1∈Ico 1 H:=by intro p F;simp only[fV,P,a3,l7,u1] at F;rw[k0];omega
  rw[<- r9 aT,b5];refine a2 fun d hd=>?_;set Oz:=fV.filter (fun p=>p.2-p.1=d)
  have pL:(Oz.card:G)<=(H:G):=by
    have aZ:Oz.card<=(range H).card:=by
      refine t0 Prod.fst ?_ ?_
      · intro p F
        simp only[Oz,fV,P,a3,l7,i9] at F⊢
        exact F.1.1.1
      · intro a ha b hb W5
        simp only[Oz,fV,P,a3,l7,i9] at ha hb
        exact Prod.ext W5 (by omega)
    simpa using (Nat.cast_le (α:=G)).mpr aZ
  calc ∑p∈Oz,(Ox p.1 p.2).re
      <=∑_p∈Oz,‖∑n∈Ioc M (N-d),Oq (n+d)*starRingEnd Z (Oq n)‖ :=by refine a2 fun p F=>?_;simp only[Oz,fV,P,a3,l7] at F;rw[vD p.1 F.1.1.1 p.2 F.1.1.2 F.1.2,F.2];exact JN _
    _=(Oz.card:G)* ‖∑n∈Ioc M (N-d),Oq (n+d)*starRingEnd Z (Oq n)‖ :=by simp
    _<=(H:G)* ‖∑n∈Ioc M (N-d),Oq (n+d)*starRingEnd Z (Oq n)‖ :=
        Om pL (d2 _)
 have cr: ∑m∈Os,‖∑h∈range H,g m h‖ ^2<=
    (H:G)*(((N-M:ℕ):G)+
      2* ∑d∈Ico 1 H,
        ‖∑n∈Ioc M (N-d),Oq (n+d)*starRingEnd Z (Oq n)‖):=by
  rw[V7,mF,j3 rR,j3 rQ,
    iU,iJ]
  linarith
 have kE:(H:G)^2* ‖∑n∈Ioc M N,Oq n‖ ^2<=
    (((N-M:ℕ):G)+(H:G))*
      ((H:G)*(((N-M:ℕ):G)+
        2* ∑d∈Ico 1 H,
          ‖∑n∈Ioc M (N-d),Oq (n+d)*starRingEnd Z (Oq n)‖)):=by
  calc (H:G)^2* ‖∑n∈Ioc M N,Oq n‖ ^2
      =((H:G)* ‖∑n∈Ioc M N,Oq n‖)^2:=by ring
    _<=(Os.card:G)* ∑m∈Os,‖∑h∈range H,g m h‖ ^2:=zi
    _=(((N-M:ℕ):G)+(H:G))* ∑m∈Os,‖∑h∈range H,g m h‖ ^2:=by rw[X8]
    _<=_:=Ou cr (by positivity)
 have pH:(0:G)<(H:G)^2:=i8 Ah;have I6:=(le_div_iff₀' pH).mpr kE;refine a6 I6 ?_
 have G0:(((N-M:ℕ):G)+(H:G))*
    ((H:G)*(((N-M:ℕ):G)+
      2* ∑d∈Ico 1 H,
        ‖∑n∈Ioc M (N-d),Oq (n+d)*starRingEnd Z (Oq n)‖))/(H:G)^2=
    (((N-M:ℕ):G)+(H:G))/(H:G)*
      (((N-M:ℕ):G)+
        2* ∑d∈Ico 1 H,
          ‖∑n∈Ioc M (N-d),Oq (n+d)*starRingEnd Z (Oq n)‖):=by field_simp[b6 Ah]
 rw[G0]
def Ft {H:ℕ} (hH:1<=H) {α:G} (JZ:0< α) (hα2:α<=1/2): ∑d∈Ico 1 H,(d:G)^(-α)<=2*(H:G)^(1-α):=by
 have Ao: ∀d∈Ico 1 H,
    (1-α)*(d:G)^(-α)<=(d:G)^(1-α)-((d-1:ℕ):G)^(1-α):=by
  intro d hd;rw[k0] at hd;have hlt:((d-1:ℕ):G)<(d:G):=by exact_mod_cast (by omega:d-1< d)
  have K6:Nm (fun x:G=>x^(1-α)) (OT ((d-1:ℕ):G) (d:G)):=by
    intro x _;exact (continuousAt_rpow_const x (1-α) (Or.inr (by linarith))).continuousWithinAt
  have F7: ∀x∈Set.Ioo ((d-1:ℕ):G) (d:G),
      NX (fun u:G=>u^(1-α)) ((1-α)*x^(-α)) x:=by
    intro x e;have bu:0< x:=g5 (by positivity) e.1
    have h:=hasDerivAt_rpow_const (p:=1-α) (Or.inl (b6 bu));refine h.congr_deriv ?_;have:1-α-1= -α:=by ring
    rw[this]
  obtain ⟨ξ,Ko,LV⟩ :=l8 (fun u:G=>u^(1-α))
    (fun x=>(1-α)*x^(-α)) hlt K6 F7
  have dQ:(d:G)-((d-1:ℕ):G)=1:=by
    have nw:d=(d-1)+1:=by omega
    conv_lhs=>arg 1;rw[nw]
    push_cast;ring
  rw[dQ,div_one] at LV;have NC:0< ξ:=g5 (by positivity) Ko.1
  have aL:(d:G)^(-α)<=ξ^(-α):=
    f8 NC (a4 Ko.2) (by linarith)
  nlinarith
 have aG: ∑d∈Ico 1 H,((d:G)^(1-α)-((d-1:ℕ):G)^(1-α))=
    ((H-1:ℕ):G)^(1-α):=by
  have h: ∑d∈Ico 1 H,((d:G)^(1-α)-((d-1:ℕ):G)^(1-α))=
      ∑d∈Ico 0 (H-1), (((d+1:ℕ):G)^(1-α)-(d:G)^(1-α)):=by
    refine v1 (fun d=>d-1) ?_ ?_ ?_ ?_
    · intro d hd;rw[k0] at hd⊢;omega
    · intro a ha b hb W5;dsimp only at W5;rw[i9,k0] at ha hb;omega
    · intro k hk
      rw[i9,k0] at hk
      exact ⟨k+1,by rw[i9,k0];omega,by dsimp only;omega⟩
    · intro d hd
      rw[k0] at hd
      have:d-1+1=d:=by omega
      rw[this]
  rw[h,Cv 0 (H-1) (Ip _) (fun d=>(d:G)^(1-α))];simp[s0 (by linarith:1-α≠0)]
 have aI:(1-α)* ∑d∈Ico 1 H,(d:G)^(-α)<=(H:G)^(1-α):=by
  calc (1-α)* ∑d∈Ico 1 H,(d:G)^(-α)
      = ∑d∈Ico 1 H,(1-α)*(d:G)^(-α):=b5 _ _ _
    _<=∑d∈Ico 1 H,((d:G)^(1-α)-((d-1:ℕ):G)^(1-α)):=
        a2 Ao
    _=((H-1:ℕ):G)^(1-α):=aG
    _<=(H:G)^(1-α):=
        e5 (by positivity) (by exact_mod_cast HF H 1) (by linarith)
 have hsum_nonneg:0<=∑d∈Ico 1 H,(d:G)^(-α):=
  e6 fun _ _=>by positivity
 nlinarith
def Fs {k M N d:ℕ} (vA:M< N-d) (hd:1<=d) {g:G->G} {C5 Op:G} (G7:0< C5) (P5: ∀x∈OT (M:G) (N:G),OK G (k+1) g x) (dY: ∀x∈OT (M:G) (N:G), C5<=iteratedDeriv (k+1) g x/\iteratedDeriv (k+1) g x<=Op*C5): (∀x∈OT (M:G) ((N-d:ℕ):G),OK G k (fun u=>g (u+(d:G))-g u) x)/\ (∀x∈OT (M:G) ((N-d:ℕ):G), (d:G)*C5<=|iteratedDeriv k (fun u=>g (u+(d:G))-g u) x| /\ |iteratedDeriv k (fun u=>g (u+(d:G))-g u) x| <=Op*((d:G)*C5)):=by
 have G9:(0:G)<(d:G):=by exact_mod_cast (by omega:0< d)
 have ct:((N-d:ℕ):G)+(d:G)=(N:G):=by
  have:N-d+d=N:=by omega
  exact_mod_cast this
 have bo: ∀x∈OT (M:G) ((N-d:ℕ):G),
    OT x (x+(d:G))⊆OT (M:G) (N:G):=by
  intro x e u hu;exact ⟨by linarith[e.1,hu.1],by linarith[e.2,hu.2,ct]⟩
 have R5: ∀x∈OT (M:G) ((N-d:ℕ):G),
    OK G k (fun u=>g (u+(d:G))) x/\OK G k g x:=by
  intro x e;have eF:x∈OT (M:G) (N:G):=bo x e ⟨i5 _,by linarith⟩
  have nq:x+(d:G)∈OT (M:G) (N:G):=bo x e ⟨by linarith,i5 _⟩
  have O:OK G k (fun u=>g (u+(d:G))) x:=
    ((P5 (x+(d:G)) nq).comp x (contDiffAt_id.add contDiffAt_const)).of_le
      (by exact_mod_cast HR k)
  have o:OK G k g x:=(P5 x eF).of_le (by exact_mod_cast HR k)
  exact ⟨O,o⟩
 refine ⟨fun x e=>(R5 x e).1.sub (R5 x e).2,?_⟩;intro x e;have C9:=bo x e;have ⟨O,o⟩ :=R5 x e
 have zd:iteratedDeriv k (fun u=>g (u+(d:G))-g u) x=
    iteratedDeriv k g (x+(d:G))-iteratedDeriv k g x:=by have h:=iteratedDeriv_sub O o;rw[iteratedDeriv_comp_add_const] at h;exact h
 have ed: ∀u∈OT x (x+(d:G)),
    NX (iteratedDeriv k g) (iteratedDeriv (k+1) g u) u:=
  fun u hu=>FX k (P5 u (C9 hu))
 have oN:Nm (iteratedDeriv k g) (OT x (x+(d:G))):=
  fun u hu=>(ed u hu).continuousAt.continuousWithinAt
 obtain ⟨ξ,Ko,LV⟩ :=l8 (iteratedDeriv k g)
  (iteratedDeriv (k+1) g) (by linarith:x< x+(d:G)) oN
  (fun u hu=>ed u ⟨a4 hu.1,a4 hu.2⟩)
 have bv:iteratedDeriv k (fun u=>g (u+(d:G))-g u) x=
    (d:G)*iteratedDeriv (k+1) g ξ:=by
  rw[zd];have O7:x+(d:G)-x=(d:G):=by ring
  rw[O7,eq_div_iff (b6 G9)] at LV;linarith
 have Lw:=dY ξ (C9 ⟨a4 Ko.1,a4 Ko.2⟩);rw[bv,b9 (l5 G9 (a1 G7 Lw.1))];exact ⟨Ou Lw.1 (a4 G9),by nlinarith[Lw.2]⟩
def Fr {k:ℕ} (hk:2<=k) {Ot:G} (qA:1<=Ot) (ez: ∀(M N:ℕ) (f:G->G) (C5 Op:G), M<=N->0< C5->1<=Op-> (∀x∈OT (M:G) (N:G),OK G k f x)-> (∀x∈OT (M:G) (N:G), C5<=|iteratedDeriv k f x| /\ |iteratedDeriv k f x| <=Op*C5)-> ‖∑n∈Ioc M N,An (f (n:G))‖ <= Ot*Op*(((N-M:ℕ):G)*C5^((1:G)/((2:G)^k-2))+ ((N-M:ℕ):G)^(1-(2:G)/(2:G)^(k-1))* C5^(-((1:G)/((2:G)^k-2))))) {M N:ℕ} {g:G->G} {C5 Op:G} (hMN:M<=N) (hlt:M< N) (G7:0< C5) (hR:1<=Op) (gQ:1<=C5^(-(1:G)/((2:G)^k-1))) (vK:C5^(-(1:G)/((2:G)^k-1))<=((N-M:ℕ):G)) (P5: ∀x∈OT (M:G) (N:G),OK G (k+1) g x) (dY: ∀x∈OT (M:G) (N:G), C5<=iteratedDeriv (k+1) g x/\iteratedDeriv (k+1) g x<=Op*C5): ‖∑n∈Ioc M N,An (g (n:G))‖ <= 5*Ot*Op*(((N-M:ℕ):G)*C5^((1:G)/(2*((2:G)^k-1)))+ ((N-M:ℕ):G)^(1-(2:G)/(2:G)^k)* C5^(-((1:G)/(2*((2:G)^k-1))))):=by
 set L:G:=((N-M:ℕ):G) with bn;have E0:0< L:=by rw[bn];exact_mod_cast (by omega:0< N-M)
 set Ox:G:=(2:G)^k with di
 have X6:4<=Ox:=by
  rw[di];have:(2:ℕ)^2<=2^k:=HQ (by norm_num) hk
  exact_mod_cast this
 have M7:0< Ox:=by linarith
 have gO:0< Ox-2:=by linarith
 have X7:0< Ox-1:=by linarith
 have jt:(2:G)^(k-1)=Ox/2:=by
  have nu:k=(k-1)+1:=by omega
  rw[di];conv_rhs=>rw[nu,k9]
  ring
 set α:G:=1/(Ox-2) with LS;set β:G:=1-2/(Ox/2) with MC;set Kf:G:=1/(2*(Ox-1)) with Ke;set Lm:G:=1-2/Ox with LB;have KB:0< α:=by rw[LS];positivity
 have KN:α<=1/2:=by
  rw[LS,Ny gO (by norm_num:(0:G)< 2)]
  linarith
 have Ls:0<=β:=by
  rw[MC,sub_nonneg,i6 (by linarith)]
  linarith
 set D1:G:=C5^(-(1:G)/(Ox-1)) with Q0;have P9:0< D1:=a9 G7 _;set H:ℕ:=Nat.floor D1 with sK
 have fN:1<=H:=Nat.one_le_iff_ne_zero.mpr (by
  intro h0;have:=Go D1;rw[<- sK,h0] at this;simp at this
  linarith)
 have bp:(H:G)<=D1:=Gm (a4 P9)
 have fM:D1/2<=(H:G):=by
  have rq:D1<(H:G)+1:=Go D1;have hH1R:(1:G)<=(H:G):=by exact_mod_cast fN
  linarith
 have hH_le_L:(H:G)<=L:=a6 bp vK;have Ah:(0:G)<(H:G):=by exact_mod_cast (by omega:0< H)
 have qE:=Fu hMN fN (fun n=>An (g (n:G)))
  (fun _=>CR _)
 have st: ∀d∈Ico 1 H,
    ‖∑n∈Ioc M (N-d),
      An (g ((n+d:ℕ):G))*starRingEnd Z (An (g (n:G)))‖ <=
    Ot*Op*(L*((d:G)*C5)^α+L^β*((d:G)*C5)^(-α)):=by
  intro d hd;rw[k0] at hd;have G9:(0:G)<(d:G):=by exact_mod_cast (by omega:0< d)
  by_cases vA:N-d<=M
  · have rO:Ioc M (N-d)= ∅ :=g6 vA
    rw[rO,l3,n6]
    positivity
  push Not at vA;let gd:G->G:=fun x=>g (x+(d:G))-g x
  have H0: ∑n∈Ioc M (N-d),
      An (g ((n+d:ℕ):G))*starRingEnd Z (An (g (n:G)))=
      ∑n∈Ioc M (N-d),An (gd (n:G)):=by refine a0 rfl fun n _=>?_;simp only[gd,Ij];exact (GR _ _).symm
  rw[H0];obtain ⟨lr,rI⟩ :=Fs vA hd.1 G7 P5 dY
  have qh:=ez M (N-d) gd ((d:G)*C5) Op (a4 vA)
    (l5 G9 G7) hR lr rI
  have kU:((N-d-M:ℕ):G)<=L:=by
    rw[bn];exact_mod_cast (by omega:N-d-M<=N-M)
  rw[jt] at qh;refine a6 qh ?_;apply Ou _ (by positivity)
  apply e1
  · exact Om kU (by positivity)
  · exact Om
      (e5 (by positivity) kU Ls) (by positivity)
 have nD: ∑d∈Ico 1 H,((d:G)*C5)^α<=
    (H:G)*(D1*C5)^α:=by
  calc ∑d∈Ico 1 H,((d:G)*C5)^α
      <=∑_d∈Ico 1 H,(D1*C5)^α:=by
        refine a2 fun d hd=>?_;rw[k0] at hd;have ee:(d:G)<=D1:=a6 (by exact_mod_cast a4 hd.2) bp
        exact e5 (by positivity) (Om ee (a4 G7))
          (a4 KB)
    _=((H-1:ℕ):G)*(D1*C5)^α:=by simp
    _<=(H:G)*(D1*C5)^α:=
        Om (by exact_mod_cast HF H 1) (by positivity)
 have nC: ∑d∈Ico 1 H,((d:G)*C5)^(-α)<=
    4*(H:G)*(D1*C5)^(-α):=by
  have cU: ∑d∈Ico 1 H,((d:G)*C5)^(-α)=
      (∑d∈Ico 1 H,(d:G)^(-α))*C5^(-α):=by
    rw[n8];refine a0 rfl fun d _=>p1 (by positivity) (a4 G7)
  rw[cU];have jT:=Ft fN KB KN;have bE:(H:G)^(1-α)=(H:G)*(H:G)^(-α):=by rw[t3,c2 Ah,c6]
  have jv:(H:G)^(-α)<=2*D1^(-α):=by
    have O:(H:G)^(-α)<=(D1/2)^(-α):=
      f8 (by positivity) fM (by linarith)
    have o:(D1/2)^(-α)=2^α*D1^(-α):=by
      rw[i7,p1 (a4 P9) (by positivity),
        inv_rpow (by norm_num:(0:G)<=2),<-o9 (by norm_num:(0:G)<=2),
        z0,f3]
    have No:(2:G)^α<=2:=by
      conv_rhs=>rw[<- c6 (2:G)]
      exact Ok (by norm_num) (by linarith)
    have h3:(2:G)^α*D1^(-α)<=2*D1^(-α):=
      Om No (by positivity)
    linarith
  have M5:D1^(-α)*C5^(-α)=(D1*C5)^(-α):=
    (p1 (a4 P9) (a4 G7)).symm
  calc (∑d∈Ico 1 H,(d:G)^(-α))*C5^(-α)
      <=(2*(H:G)^(1-α))*C5^(-α):=
        Om jT (by positivity)
    _=2*(H:G)*((H:G)^(-α)*C5^(-α)):=by rw[bE];ring
    _<=2*(H:G)*((2*D1^(-α))*C5^(-α)):=by
        apply Ou _ (by positivity)
        exact Om jv (by positivity)
    _=4*(H:G)*(D1*C5)^(-α):=by rw[<- M5];ring
 have ch:(D1*C5)^α=C5^((1:G)/(Ox-1)):=by
  rw[Q0];conv_lhs=>arg 1;rhs;rw[<- c6 C5]
  rw[<- c2 G7,<-c7 (a4 G7)];congr 1;rw[LS];field_simp[b6 X7,b6 gO];ring
 have bD:(D1*C5)^(-α)=C5^(-((1:G)/(Ox-1))):=by
  rw[o9 (by positivity),ch,<-o9 (a4 G7)]
 have vH:1/D1=C5^((1:G)/(Ox-1)):=by rw[Q0,i3,<-o9 (a4 G7)];congr 1;ring
 have mO:(L+(H:G))/(H:G)<=2*L/(H:G):=by
  exact b3 (by linarith) (a4 Ah)
 have hL_ratio_Hreal:2*L/(H:G)*L<=4*L^2*C5^((1:G)/(Ox-1)):=by
  have O:1/(H:G)<=2/D1:=by rw[Ny Ah P9];linarith
  calc 2*L/(H:G)*L=2*L^2*(1/(H:G)):=by ring
    _<=2*L^2*(2/D1):=Ou O (by positivity)
    _=4*L^2*(1/D1):=by ring
    _=4*L^2*C5^((1:G)/(Ox-1)):=by rw[vH]
 have hsum_Sd_total: ∑d∈Ico 1 H,
    ‖∑n∈Ioc M (N-d),
      An (g ((n+d:ℕ):G))*starRingEnd Z (An (g (n:G)))‖ <=
    Ot*Op*(H:G)*(L*C5^((1:G)/(Ox-1))+
      4*L^β*C5^(-((1:G)/(Ox-1)))):=by
  calc ∑d∈Ico 1 H,
        ‖∑n∈Ioc M (N-d),
          An (g ((n+d:ℕ):G))*starRingEnd Z (An (g (n:G)))‖
      <=∑d∈Ico 1 H,
          (Ot*Op*(L*((d:G)*C5)^α+L^β*((d:G)*C5)^(-α))):=
        a2 st
    _=Ot*Op*(L*(∑d∈Ico 1 H,((d:G)*C5)^α)+
          L^β*(∑d∈Ico 1 H,((d:G)*C5)^(-α))):=by rw[<- b5,d1,<-b5,<-b5]
    _<=Ot*Op*(L*((H:G)*(D1*C5)^α)+
          L^β*(4*(H:G)*(D1*C5)^(-α))):=by
        apply Ou _ (by positivity)
        apply e1
        · exact Ou nD (a4 E0)
        · exact Ou nC (by positivity)
    _=Ot*Op*(H:G)*(L*C5^((1:G)/(Ox-1))+
          4*L^β*C5^(-((1:G)/(Ox-1)))):=by rw[ch,bD];ring
 have fJ:L*L^β=(L^Lm)^2:=by
  rw[<- b8 (L^Lm) 2,<-c7 (a4 E0)];conv_lhs=>lhs;rw[<- c6 L]
  rw[<- c2 E0];congr 1;rw[MC,LB];field_simp[b6 M7];ring
 have dR:C5^((1:G)/(Ox-1))=(C5^Kf)^2:=by rw[<- b8 (C5^Kf) 2,<-c7 (a4 G7)];congr 1;rw[Ke];push_cast;field_simp[b6 X7]
 have kW:C5^(-((1:G)/(Ox-1)))=(C5^(-Kf))^2:=by rw[<- b8 (C5^(-Kf)) 2,<-c7 (a4 G7)];congr 1;rw[Ke];push_cast;field_simp[b6 X7]
 have hl: ‖∑n∈Ioc M N,An (g (n:G))‖ ^2<=
    (5*Ot*Op*(L*C5^Kf+L^Lm*C5^(-Kf)))^2:=by
  have wo: ‖∑n∈Ioc M N,An (g (n:G))‖ ^2<=
      2*L/(H:G)*(L+2*(Ot*Op*(H:G)*
        (L*C5^((1:G)/(Ox-1))+4*L^β*C5^(-((1:G)/(Ox-1)))))):=by
    refine a6 qE ?_;apply b1 mO
    · linarith
    · positivity
    · positivity
  have yF:2*L/(H:G)*(L+2*(Ot*Op*(H:G)*
        (L*C5^((1:G)/(Ox-1))+4*L^β*C5^(-((1:G)/(Ox-1))))))=
      2*L/(H:G)*L+4*Ot*Op*L^2*C5^((1:G)/(Ox-1))+
        16*Ot*Op*(L*L^β)*C5^(-((1:G)/(Ox-1))):=by field_simp[b6 Ah];ring
  rw[yF,fJ,dR,kW] at wo;have Q7:2*L/(H:G)*L<=4*L^2*(C5^Kf)^2:=by rwa[<- dR]
  have wi:1<=Ot*Op:=one_le_mul_of_one_le_of_one_le qA hR
  have jg:0<=L*C5^Kf:=
    i4 (a4 E0) (j7 (a4 G7) _)
  have jf:0<=L^Lm*C5^(-Kf):=
    i4 (j7 (a4 E0) _) (j7 (a4 G7) _)
  set X:G:=L*C5^Kf;set Of:G:=L^Lm*C5^(-Kf);have Q5:4*L^2*(C5^Kf)^2=4*X^2:=by simp only[X];ring
  have zt:4*Ot*Op*L^2*(C5^Kf)^2=4*Ot*Op*X^2:=by simp only[X];ring
  have zq:16*Ot*Op*(L^Lm)^2*(C5^(-Kf))^2=16*Ot*Op*Of^2:=by simp only[Of];ring
  rw[zt,zq] at wo;rw[Q5] at Q7
  have zW:(4+4*Ot*Op)*X^2+16*Ot*Op*Of^2<=
      25*(Ot*Op)^2*(X+Of)^2:=by
    have O:4+4*Ot*Op<=25*(Ot*Op)^2:=by nlinarith only[wi]
    have o:16*Ot*Op<=25*(Ot*Op)^2:=by nlinarith only[wi]
    have zs:X^2+Of^2<=(X+Of)^2:=by nlinarith only[jg,jf]
    nlinarith only[O,o,zs,wi,a8 X,a8 Of]
  have xT:(5*Ot*Op*(X+Of))^2=25*(Ot*Op)^2*(X+Of)^2:=by ring
  rw[xT];linarith only[wo,Q7,zW]
 have dv:0<=5*Ot*Op*(L*C5^Kf+L^Lm*C5^(-Kf)):=
  i4 (by positivity)
    (add_nonneg (i4 (a4 E0) (j7 (a4 G7) _))
      (i4 (j7 (a4 E0) _) (j7 (a4 G7) _)))
 exact le_of_pow_le_pow_left₀ (by norm_num:2≠0) dv hl
def Fq (k:ℕ) (hk:2<=k): ∃Ot:G,1<=Ot/\ ∀(M N:ℕ) (f:G->G) (C5 Op:G), M<=N->0< C5->1<=Op-> (∀x∈OT (M:G) (N:G),OK G k f x)-> (∀x∈OT (M:G) (N:G), C5<=|iteratedDeriv k f x| /\ |iteratedDeriv k f x| <=Op*C5)-> ‖∑n∈Ioc M N,An (f (n:G))‖ <= Ot*Op*(((N-M:ℕ):G)*C5^((1:G)/((2:G)^k-2))+ ((N-M:ℕ):G)^(1-(2:G)/(2:G)^(k-1))* C5^(-((1:G)/((2:G)^k-2)))):=by
 induction k,hk using Gs with
 | base=>
  refine ⟨16,by norm_num,?_⟩
  intro M N f C5 Op hMN G7 hR G3 Y3;have o:=FV hMN f G7 hR G3 Y3;have V9:(1:G)/((2:G)^(2:ℕ)-2)=1/2:=by norm_num
  have gw:(1:G)-(2:G)/(2:G)^((2:ℕ)-1)=0:=by norm_num
  rw[V9,gw,u0,s5,<-sqrt_eq_rpow,
    o9 (a4 G7),<-sqrt_eq_rpow,<-i3]
  exact o
 | succ k hk ih=>
  obtain ⟨Ot,qA,ez⟩ :=ih;refine ⟨5*Ot,by linarith,?_⟩
  intro M N f C5 Op hMN G7 hR G3 Y3;by_cases G0:M=N
  · subst G0
    simp only[g6 (i5 M),l3,n6]
    positivity
  have hlt:M< N:=by omega
  set L:G:=((N-M:ℕ):G) with bn;have zE:1<=L:=by rw[bn];exact_mod_cast (by omega:1<=N-M)
  have E0:0< L:=by linarith
  set Ox:G:=(2:G)^k with di
  have X6:4<=Ox:=by
    rw[di];have:(2:ℕ)^2<=2^k:=HQ (by norm_num) hk
    exact_mod_cast this
  have M7:0< Ox:=by linarith
  have X7:0< Ox-1:=by linarith
  have pP:(2:G)^(k+1)-2=2*(Ox-1):=by rw[k9];ring
  set Kf:G:=1/(2*(Ox-1)) with Ke;set Lm:G:=1-2/Ox with LB
  have eK:
      L*C5^((1:G)/((2:G)^(k+1)-2))+
        L^(1-(2:G)/(2:G)^(k+1-1))*
          C5^(-((1:G)/((2:G)^(k+1)-2)))=
      L*C5^Kf+L^Lm*C5^(-Kf):=by rw[pP,HN]
  rw[eK]
  have htriv_S: ‖∑n∈Ioc M N,An (f (n:G))‖ <=L:=by
    calc ‖∑n∈Ioc M N,An (f (n:G))‖
        <=∑n∈Ioc M N,‖An (f (n:G))‖ :=f0 _ _
      _=L:=by simp[CR,bn]
  set D1:G:=C5^(-(1:G)/(Ox-1)) with Q0;by_cases gQ:D1< 1
  · have kX:1<=C5:=by
      by_contra rq;push Not at rq
      have iK:1<=C5^(-(1:G)/(Ox-1)):=by
        have kv: -(1:G)/(Ox-1)<=0:=by
          rw[neg_div];exact neg_nonpos.mpr (by positivity)
        have O:=f8 G7 (a4 rq) kv;rwa[one_rpow] at O
      linarith
    have dB:1<=C5^Kf:=n5 kX (by positivity)
    have mP:L<=L*C5^Kf:=z3 (a4 E0) dB
    have h2_nonneg:0<=L^Lm*C5^(-Kf):=by positivity
    have xU:1<=5*Ot*Op:=by nlinarith
    nlinarith
  push Not at gQ;by_cases vK:L< D1
  · have nJ:D1^((1:G)/2)=C5^(-Kf):=by rw[Q0,<-c7 (a4 G7)];congr 1;rw[Ke];field_simp[b6 X7]
    have jr:L^((1:G)/2)<=C5^(-Kf):=by
      rw[<- nJ];exact e5 (a4 E0) (a4 vK) (by norm_num)
    have V8:1<=Lm+1/2:=by
      rw[LB]
      have h2K:2/Ox<=1/2:=by
        rw[Ny M7 (by norm_num:(0:G)< 2)]
        linarith
      linarith
    have mP:L<=L^Lm*C5^(-Kf):=by
      calc L=L^(1:G):=(c6 L).symm
        _<=L^(Lm+1/2):=Ok zE V8
        _=L^Lm*L^((1:G)/2):=c2 E0 _ _
        _<=L^Lm*C5^(-Kf):=Ou jr (by positivity)
    have h1_nonneg:0<=L*C5^Kf:=by positivity
    have xU:1<=5*Ot*Op:=by nlinarith
    nlinarith
  push Not at vK
  suffices bP: ∀(g:G->G),
      (∀x∈OT (M:G) (N:G),OK G (k+1) g x)->
      (∀x∈OT (M:G) (N:G),
        C5<=iteratedDeriv (k+1) g x/\iteratedDeriv (k+1) g x<=Op*C5)->
      ‖∑n∈Ioc M N,An (g (n:G))‖ <=
        5*Ot*Op*(L*C5^Kf+L^Lm*C5^(-Kf)) by
    have K6:Nm (iteratedDeriv (k+1) f) (OT (M:G) (N:G)):=
      fun x e=>(FY (G3 x e)).continuousWithinAt
    rcases FZ (Nat.cast_le.mpr hMN) K6 G7 (fun x e=>(Y3 x e).1) with
      I5 | hneg
    · refine bP f G3 fun x e=>⟨I5 x e,?_⟩
      have:=(Y3 x e).2
      rwa[b9 (a1 G7 (I5 x e))] at this
    · have be: ‖∑n∈Ioc M N,An (f (n:G))‖ =
          ‖∑n∈Ioc M N,An ((-f) (n:G))‖ :=by
        have O: ∑n∈Ioc M N,An ((-f) (n:G))=
            starRingEnd Z (∑n∈Ioc M N,An (f (n:G))):=by rw[u2];exact a0 rfl fun n _=>Fe (f (n:G))
        rw[O,IM]
      rw[be]
      refine bP (-f) (fun x e=>(G3 x e).neg) fun x e=>?_
      rw[iteratedDeriv_neg]
      refine ⟨hneg x e,?_⟩
      have:=(Y3 x e).2
      rwa[<- p8,b9 (a1 G7 (hneg x e))] at this
  intro g P5 dY;exact Fr hk qA ez hMN hlt G7 hR gQ vK P5 dY
theorem Fp (k:ℕ) (hk:2<=k): ∃Ot:G,0< Ot/\ ∀(M N:ℕ) (f:G->G) (C5 Op:G), M<=N->0< C5->1<=Op-> (∀x∈OT (M:G) (N:G),OK G k f x)-> (∀x∈OT (M:G) (N:G), C5<=|iteratedDeriv k f x| /\ |iteratedDeriv k f x| <=Op*C5)-> ‖∑n∈Ioc M N,An (f (n:G))‖ <= Ot*Op*(((N-M:ℕ):G)*C5^((1:G)/((2:G)^k-2))+ ((N-M:ℕ):G)^(1-(2:G)/(2:G)^(k-1))* C5^(-((1:G)/((2:G)^k-2)))):=by
 obtain ⟨Ot,qA,ez⟩ :=Fq k hk;exact ⟨Ot,by linarith,ez⟩
def Fo (k:ℕ) (hk:1<=k) {x:G} (e:x≠0): iteratedDeriv k log x= (-1:G)^(k-1)*((OV (k-1):ℕ):G)/x^k:=by
 induction k,hk using Gs generalizing x with
 | base=>
  simp only[v4,Nat.sub_self,pow_zero,Nat.factorial_zero,Hs,
    e3,pow_one,i3]
  exact (o3 e).deriv
 | succ m hm ih=>
  rw[u9]
  have G0:iteratedDeriv m log=ᶠ[nhds x]
      (fun u:G=>(-1:G)^(m-1)*((OV (m-1):ℕ):G)/u^m):=by filter_upwards[isOpen_ne.mem_nhds e] with u hu;exact ih hu
  rw[G0.deriv_eq];have O4:NX (fun u:G=>(u^m)⁻¹) (-(m:G)*x^(m-1)/(x^m)^2) x:=by have O:NX (fun u:G=>u^m) ((m:G)*x^(m-1)) x:=x6 m x;have o:=O.inv (g0 m e);refine o.congr_deriv ?_;ring
  have cY:=O4.const_mul ((-1:G)^(m-1)*((OV (m-1):ℕ):G))
  have lw:(fun u:G=>(-1:G)^(m-1)*((OV (m-1):ℕ):G)/u^m)=
      (fun u:G=>(-1:G)^(m-1)*((OV (m-1):ℕ):G)*(u^m)⁻¹):=by ext u;rw[i7]
  rw[lw,cY.deriv];have jB:m=(m-1)+1:=by omega
  have rN:(OV m:G)=(m:G)*(OV (m-1):G):=by
    have wU:(m:G)=((m-1:ℕ):G)+1:=by exact_mod_cast jB
    simp only[OV];conv_lhs=>rw[jB,Nat.factorial_succ]
    push_cast;rw[wU]
  simp only[HN];rw[rN]
  have ib:x^(m-1)/(x^m)^2=1/x^(m+1):=by
    have O:x^(m+1)*x^(m-1)=(x^m)^2:=by rw[<- pow_add,<-y9];congr 1;omega
    field_simp[g0 m e,g0 (m+1) e];linarith
  have tJ:(-1:G)^m=(-1:G)^(m-1)*(-1):=by
    conv_lhs=>rw[jB,k9]
  rw[tJ];have jE:x^m≠0:=g0 m e;have hx1_ne:x^(m+1)≠0:=g0 (m+1) e
  calc (-1:G)^(m-1)*(OV (m-1):G)*(-(m:G)*x^(m-1)/(x^m)^2)
      =(-1:G)^(m-1)*(-1)*((m:G)*(OV (m-1):G))*
          (x^(m-1)/(x^m)^2):=by ring
    _=(-1:G)^(m-1)*(-1)*((m:G)*(OV (m-1):G))*
          (1/x^(m+1)):=by rw[ib]
    _=_:=by ring
def Fn (Ox:ℕ) (hK:2<=Ox) {A az:G} (hA:1<=A) (L3:A^((1:G)/2)<=az) (M3:az<=A^Ox): ∃k∈Icc 2 (Ox+1), A^((k:G)-3/2)<=az/\az<=A^((k:G)-1/2):=by
 induction Ox,hK using Gs with
 | base=>
  by_cases O:az<=A^((3:G)/2)
  · refine ⟨2,by simp,?_,?_⟩
    · rw[show ((2:ℕ):G)-3/2=1/2 by norm_num];exact L3
    · rw[show ((2:ℕ):G)-1/2=3/2 by norm_num];exact O
  · push Not at O
    refine ⟨3,by simp,?_,?_⟩
    · rw[show ((3:ℕ):G)-3/2=3/2 by norm_num];exact a4 O
    · have hle:A^(2:ℕ)<=A^((3:G)-1/2):=by
        rw[<- b8];exact Ok hA (by norm_num)
      exact a6 M3 hle
 | succ m hm ih=>
  by_cases hle:az<=A^m
  · obtain ⟨k,hk,O,o⟩ :=ih hle
    exact ⟨k,d5.mpr ⟨(d5.mp hk).1,
      a6 (d5.mp hk).2 (HR _)⟩,O,o⟩
  · push Not at hle
    by_cases kC:az<=A^((m:G)+1/2)
    · refine ⟨m+1,d5.mpr ⟨by omega,by omega⟩,?_,?_⟩
      · have O:A^(((m+1:ℕ):G)-3/2)<=A^m:=by rw[<- b8];apply Ok hA;push_cast;linarith
        exact a6 O (a4 hle)
      · have G0:((m+1:ℕ):G)-1/2=(m:G)+1/2:=by push_cast;ring
        rw[G0];exact kC
    · push Not at kC
      refine ⟨m+2,d5.mpr ⟨by omega,by omega⟩,?_,?_⟩
      · have G0:((m+2:ℕ):G)-3/2=(m:G)+1/2:=by push_cast;ring
        rw[G0];exact a4 kC
      · have O:A^(m+1)<=A^(((m+2:ℕ):G)-1/2):=by rw[<- b8];apply Ok hA;push_cast;linarith
        exact a6 M3 O
def Fm (k:ℕ) (hk:2<=k): ∃Ol:G,0< Ol/\ ∀(A M N:ℕ) (t:G), 4<=A->A<=M->M<=N->N<=2*A-> (A:G)^((k:G)-3/2)<=|t| ->|t| <=(A:G)^((k:G)-1/2)-> ‖∑n∈Ioc M N,((1:G)/(n:G):Z)*AV t n‖ <= Ol*(A:G)^(-((1:G)/(4*(2:G)^(k-1)))):=by
 obtain ⟨Ck,hCk_pos,sR⟩ :=Fp k hk;set Q:G:=(2:G)^(k-1) with mB
 have sx:2<=Q:=by
  rw[mB];have:2^1<=2^(k-1):=HQ (by norm_num) (by omega)
  exact_mod_cast this
 have mA:0< Q:=by linarith
 have ta:(2:G)^k-2=2*Q-2:=by
  have nu:k=(k-1)+1:=by omega
  conv_lhs=>rw[nu,k9]
  rw[mB];ring
 have eB:0< 2*Q-2:=by linarith
 set γ:G:=(OV (k-1):G)/(2*π*(2:G)^k) with MD;have ME:0< γ:=by have rN:0<(OV (k-1):G):=Nat.cast_pos.mpr (Hq _);positivity
 set Ol:G:=2*Ck*(2:G)^k*
  (γ^((1:G)/(2*Q-2))+γ^(-((1:G)/(2*Q-2)))) with sT
 refine ⟨Ol,by positivity,?_⟩
 intro A M N t hA wj hMN sD L3 M3;have F8:(0:G)<(A:G):=by exact_mod_cast (by omega:0< A)
 have vP:(1:G)<=(A:G):=by exact_mod_cast (by omega:1<=A)
 have K7:0< |t| :=a1 (a9 F8 _) L3
 have kn: ∀Oo:ℕ,M<=Oo->Oo<=N->
    ‖∑n∈Ioc M Oo,AV t n‖ <=
      (Ol/2)*(A:G)*(A:G)^(-((1:G)/(4*Q))):=by
  intro Oo zC yQ;let f:G->G:=fun u=>(-t/(2*π))*log u
  have H0: ∑n∈Ioc M Oo,AV t n= ∑n∈Ioc M Oo,An (f (n:G)):=
    a0 rfl fun n _=>Fd t n
  rw[H0];set C5:G:=γ*(|t| /(A:G)^k) with K0;have R2:0< C5:=by positivity
  have sv:(1:G)<=(2:G)^k:=by exact_mod_cast Is k 2 (by norm_num)
  have G3: ∀x∈OT (M:G) (Oo:G),OK G k f x:=by
    intro x e;have bu:x≠0:=b6 (a1 F8 (a6 (by exact_mod_cast wj) e.1))
    exact contDiffAt_const.mul (contDiffAt_log.mpr bu)
  have Y3: ∀x∈OT (M:G) (Oo:G),
      C5<=|iteratedDeriv k f x| /\ |iteratedDeriv k f x| <=(2:G)^k*C5:=by
    intro x e;have aB:(A:G)<=x:=a6 (by exact_mod_cast wj) e.1
    have fX:x<=2*(A:G):=
      a6 e.2 (a6 (Nat.cast_le.mpr yQ) (by exact_mod_cast sD))
    have N7:0< x:=a1 F8 aB
    have zh:iteratedDeriv k f x=
        (-t/(2*π))*
          ((-1:G)^(k-1)*((OV (k-1):ℕ):G)/x^k):=by
      show iteratedDeriv k (fun u=>(-t/(2*π))*log u) x=_;rw[w2,Fo k (by omega) (b6 N7)]
    rw[zh,s8,s9,p8,b9 (by positivity:0< 2*π),
      s9,s8,abs_pow,p8,abs_one,B7,s5,
      b9 (Nat.cast_pos.mpr (Hq _):(0:G)<(OV (k-1):G)),
      b9 (j9 N7 k)]
    have bN: |t| /(2*π)*((OV (k-1):G)/x^k)=
        (OV (k-1):G)* |t| /(2*π*x^k):=by ring
    rw[bN];have nS:(A:G)^k<=x^k:=OH (a4 F8) aB k;have nT:x^k<=(2:G)^k*(A:G)^k:=by rw[<- m8];exact OH (a4 N7) fX k
    constructor
    · rw[K0,MD]
      have O7:2*π*x^k<=2*π*((2:G)^k*(A:G)^k):=
        Ou nT (by positivity)
      have O:=a5 (by positivity:0<=(OV (k-1):G)* |t|)
        (by positivity) O7
      refine a6 ?_ O
      apply le_of_eq
      field_simp[HG,b6 F8]
    · rw[K0,MD]
      have O7:2*π*(A:G)^k<=2*π*x^k:=
        Ou nS (by positivity)
      have O:=a5 (by positivity:0<=(OV (k-1):G)* |t|)
        (by positivity) O7
      refine a6 O ?_
      apply le_of_eq
      field_simp[HG,b6 F8]
  have nB:=sR M Oo f C5 ((2:G)^k) zC R2 sv G3 Y3;rw[ta] at nB
  have V6:((Oo-M:ℕ):G)<=(A:G):=by
    exact_mod_cast (by omega:Oo-M<=A)
  have hO:(A:G)^(-(3:G)/2)<=|t| /(A:G)^k:=by
    rw[OD (j9 F8 k),<-b8 (A:G) k,<-c2 F8];have: -(3:G)/2+(k:G)=(k:G)-3/2:=by ring
    rw[this];exact L3
  have hZ: |t| /(A:G)^k<=(A:G)^(-(1:G)/2):=by
    rw[OA (j9 F8 k),<-b8 (A:G) k,<-c2 F8];have: -(1:G)/2+(k:G)=(k:G)-1/2:=by ring
    rw[this];exact M3
  have Q7:((Oo-M:ℕ):G)*C5^((1:G)/(2*Q-2))<=
      (A:G)*γ^((1:G)/(2*Q-2))*(A:G)^(-((1:G)/(4*Q))):=by
    have om:C5^((1:G)/(2*Q-2))<=
        γ^((1:G)/(2*Q-2))*(A:G)^(-((1:G)/(4*Q))):=by
      rw[K0,p1 (a4 ME) (by positivity)]
      apply Ou _ (by positivity)
      calc (|t| /(A:G)^k)^((1:G)/(2*Q-2))
          <=((A:G)^(-(1:G)/2))^((1:G)/(2*Q-2)):=
            e5 (by positivity) hZ (by positivity)
        _=(A:G)^((-(1:G)/2)*((1:G)/(2*Q-2))):=
            (c7 (a4 F8) _ _).symm
        _<=(A:G)^(-((1:G)/(4*Q))):=by
            apply Ok vP;have O:(-(1:G)/2)*((1:G)/(2*Q-2))= -((1:G)/(4*Q-4)):=by field_simp[b6 eB];ring
            rw[O,neg_le_neg_iff];exact a5 (by norm_num) (by linarith) (by linarith)
    calc ((Oo-M:ℕ):G)*C5^((1:G)/(2*Q-2))
        <=(A:G)*(γ^((1:G)/(2*Q-2))*(A:G)^(-((1:G)/(4*Q)))):=
          b1 V6 om (by positivity) (a4 F8)
      _=(A:G)*γ^((1:G)/(2*Q-2))*(A:G)^(-((1:G)/(4*Q))):=by ring
  have Y6:((Oo-M:ℕ):G)^(1-(2:G)/Q)*C5^(-((1:G)/(2*Q-2)))<=
      (A:G)*γ^(-((1:G)/(2*Q-2)))*(A:G)^(-((1:G)/(4*Q))):=by
    have dZ:0<=1-(2:G)/Q:=by rw[sub_nonneg,i6 mA];exact sx
    have kT:((Oo-M:ℕ):G)^(1-(2:G)/Q)<=(A:G)^(1-(2:G)/Q):=
      e5 (by positivity) V6 dZ
    have ol:C5^(-((1:G)/(2*Q-2)))<=
        γ^(-((1:G)/(2*Q-2)))*(A:G)^((3:G)/(4*Q-4)):=by
      rw[K0,p1 (a4 ME) (by positivity)]
      apply Ou _ (by positivity)
      calc (|t| /(A:G)^k)^(-((1:G)/(2*Q-2)))
          <=((A:G)^(-(3:G)/2))^(-((1:G)/(2*Q-2))):=
            f8 (a9 F8 _) hO
              (neg_nonpos.mpr (by positivity))
        _=(A:G)^((-(3:G)/2)*(-((1:G)/(2*Q-2)))):=
            (c7 (a4 F8) _ _).symm
        _=(A:G)^((3:G)/(4*Q-4)):=by congr 1;field_simp[b6 eB];ring
    have iS:1-(2:G)/Q+(3:G)/(4*Q-4)<=1-(1:G)/(4*Q):=by
      have xW:0< 4*Q-4:=by linarith
      have xz:0< Q-1:=by linarith
      have ec:(1-(1:G)/(4*Q))-(1-(2:G)/Q+(3:G)/(4*Q-4))=
          (4*Q-7)/(4*Q*(Q-1)):=by field_simp[b6 mA,b6 xW,b6 xz];ring
      have hpos_diff:0<=(4*Q-7)/(4*Q*(Q-1)):=
        f9 (by linarith) (by nlinarith)
      linarith
    calc ((Oo-M:ℕ):G)^(1-(2:G)/Q)*C5^(-((1:G)/(2*Q-2)))
        <=(A:G)^(1-(2:G)/Q)*
            (γ^(-((1:G)/(2*Q-2)))*(A:G)^((3:G)/(4*Q-4))):=
          b1 kT ol (by positivity) (by positivity)
      _=γ^(-((1:G)/(2*Q-2)))*
            ((A:G)^(1-(2:G)/Q)*(A:G)^((3:G)/(4*Q-4))):=by ring
      _=γ^(-((1:G)/(2*Q-2)))*(A:G)^(1-(2:G)/Q+(3:G)/(4*Q-4)):=by rw[<- c2 F8]
      _<=γ^(-((1:G)/(2*Q-2)))*(A:G)^(1-(1:G)/(4*Q)):=
          Ou (Ok vP iS) (by positivity)
      _=(A:G)*γ^(-((1:G)/(2*Q-2)))*(A:G)^(-((1:G)/(4*Q))):=by
          rw[show (1:G)-(1:G)/(4*Q)=1+(-((1:G)/(4*Q))) by ring,
            c2 F8,c6];ring
  calc ‖∑n∈Ioc M Oo,An (f (n:G))‖
      <=Ck*(2:G)^k*(((Oo-M:ℕ):G)*C5^((1:G)/(2*Q-2))+
          ((Oo-M:ℕ):G)^(1-(2:G)/Q)*C5^(-((1:G)/(2*Q-2)))):=nB
    _<=Ck*(2:G)^k*
          ((A:G)*γ^((1:G)/(2*Q-2))*(A:G)^(-((1:G)/(4*Q)))+
           (A:G)*γ^(-((1:G)/(2*Q-2)))*(A:G)^(-((1:G)/(4*Q)))):=
        Ou (e1 Q7 Y6) (by positivity)
    _=(Ol/2)*(A:G)*(A:G)^(-((1:G)/(4*Q))):=by rw[sT];ring
 have E8: ∑n∈Ioc M N,((1:G)/(n:G):Z)*AV t n=
    ∑n∈Ioc M N,(((1/(n:G):G):Z))*AV t n:=by refine a0 rfl fun n _=>?_;simp
 rw[E8]
 have lX:=Db hMN (fun n=>1/(n:G)) (AV t)
  (W:=1/(A:G)) (Ol:=(Ol/2)*(A:G)*(A:G)^(-((1:G)/(4*Q))))
  (by positivity) (by positivity)
  (by
    intro n T;rw[d7] at T;have bT:(A:G)<=(n:G):=by exact_mod_cast (by omega:A<=n)
    exact ⟨by positivity,b0 F8 bT⟩)
  (Or.inr fun m n hm kB _=>
    b0 (by exact_mod_cast (by omega:0< m)) (by exact_mod_cast kB))
  kn
 refine a6 lX ?_;apply le_of_eq;field_simp[b6 F8]
theorem Fl (Ox:ℕ) (hK:2<=Ox): ∃(δ Ot:G),0< δ/\0< Ot/\ ∀(A M N:ℕ) (t:G), 4<=A->A<=M->M<=N->N<=2*A-> (A:G)^((1:G)/2)<=|t| ->|t| <=(A:G)^Ox-> ‖∑n∈Ioc M N,((1:G)/(n:G):Z)*AV t n‖ <=Ot*(A:G)^(-δ):=by
 have cV: ∀k:ℕ,∃Ol:G,0< Ol/\
    (2<=k->∀(A M N:ℕ) (t:G),
      4<=A->A<=M->M<=N->N<=2*A->
      (A:G)^((k:G)-3/2)<=|t| ->|t| <=(A:G)^((k:G)-1/2)->
      ‖∑n∈Ioc M N,((1:G)/(n:G):Z)*AV t n‖ <=
        Ol*(A:G)^(-((1:G)/(4*(2:G)^(k-1))))):=by
  intro k;by_cases hk:2<=k
  · obtain ⟨Ol,Q1,ng⟩ :=Fm k hk
    exact ⟨Ol,Q1,fun _=>ng⟩
  · exact ⟨1,n3,fun h=>absurd h hk⟩
 choose Ol Q1 ng using cV;set δ:G:=1/(4*(2:G)^Ox) with My;set Ot:G:= ∑k∈Icc 2 (Ox+1),Ol k with hC_def
 have S2:0< Ot:=by
  have vS:2∈Icc 2 (Ox+1):=d5.mpr ⟨i5 2,by omega⟩
  calc 0< Ol 2:=Q1 2
    _<=∑k∈Icc 2 (Ox+1),Ol k:=
        o8 (fun k _=>a4 (Q1 k)) vS
 refine ⟨δ,Ot,by positivity,S2,?_⟩
 intro A M N t hA wj hMN sD L3 M3;have vP:(1:G)<=(A:G):=by exact_mod_cast (by omega:1<=A)
 obtain ⟨k,ff,rz,rA⟩ :=Fn Ox hK vP L3 M3;have hk_bounds:=d5.mp ff;have O:=ng k hk_bounds.1 A M N t hA wj hMN sD rz rA
 have nc:Ol k<=Ot:=
  o8 (fun j _=>a4 (Q1 j)) ff
 have J9:(A:G)^(-((1:G)/(4*(2:G)^(k-1))))<=(A:G)^(-δ):=by
  apply Ok vP;rw[My,neg_le_neg_iff]
  have h2pow:(2:G)^(k-1)<=(2:G)^Ox:=by
    exact_mod_cast HQ (by norm_num) (by omega:k-1<=Ox)
  exact a5 (by norm_num) (by positivity) (by linarith)
 calc ‖∑n∈Ioc M N,((1:G)/(n:G):Z)*AV t n‖
     <=Ol k*(A:G)^(-((1:G)/(4*(2:G)^(k-1)))):=O
   _<=Ot*(A:G)^(-δ):=
       b1 nc J9 (by positivity) (a4 S2)
end Erdos1201.Ws54
namespace Erdos1201.Ws54
noncomputable def Al (a:ℕ->Z) (N:ℕ) (t:G):Z:=
 ∑n∈Icc 1 N,a n*OS (-(t:Z)*OR*(log (n:G):Z))
def BM (W:OQ G):Prop:=
 ∀JV∈W,∀JW∈W,JV≠JW->1<=|JV-JW|
def CQ (a:ℕ->Z) (N:ℕ):Nj (Al a N):=by unfold Al;refine c8 _ fun n _=>?_;refine e8.mul (Complex.continuous_exp.comp ?_);exact ((Complex.continuous_ofReal.neg.mul e8).mul e8)
def FT (a:ℕ->Z) (N:ℕ) (t:G): ‖Al a N t‖ ^2= ∑m∈Icc 1 N,∑n∈Icc 1 N, ((a m*starRingEnd Z (a n)).re* cos ((log (n:G)-log (m:G))*t)- (a m*starRingEnd Z (a n)).im* sin ((log (n:G)-log (m:G))*t)):=by
 have hsq: ‖Al a N t‖ ^2=(Al a N t*starRingEnd Z (Al a N t)).re:=by rw[Hj,IL,HB]
 rw[hsq];unfold Al;rw[u2,t2,Hv];refine a0 rfl fun m _=>?_;rw[Hv];refine a0 rfl fun n _=>?_
 have E7:
    a m*OS (-(t:Z)*OR*(log (m:G):Z))*
      starRingEnd Z (a n*OS (-(t:Z)*OR*(log (n:G):Z)))=
    (a m*starRingEnd Z (a n))*
      OS ((((log (n:G)-log (m:G))*t:G):Z)*OR):=by
  rw[p7,<-Hk]
  have be:
      starRingEnd Z (-(t:Z)*OR*(log (n:G):Z))=
        (t:Z)*OR*(log (n:G):Z):=by simp only[p7,map_neg,HK,Hx];ring
  rw[be]
  have F5:
      a m*OS (-(t:Z)*OR*(log (m:G):Z))*
        (starRingEnd Z (a n)*OS ((t:Z)*OR*(log (n:G):Z)))=
      (a m*starRingEnd Z (a n))*
        (OS (-(t:Z)*OR*(log (m:G):Z))*
          OS ((t:Z)*OR*(log (n:G):Z))):=by ring
  rw[F5,<-HP];congr 2;push_cast;ring
 rw[E7,show OS=Complex.exp from rfl,Complex.exp_mul_I,<-JP,<-JO]
 simp only[Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,IL,
  Complex.ofReal_im,Complex.I_re,Complex.I_im,p0,e3,add_zero,s1,sub_zero]
def FS {f:G->G} (L:G) (ob: ∀t,f (-t)= -f t): ∫t in (-L)..L,f t=0:=by
 have O: ∫t in (-L)..L,f (-t)= ∫t in (-L)..L,f t:=by have h:=Ib (a:= -L) (b:=L) f;simp only[z0] at h;exact h
 have o: ∫t in (-L)..L,f (-t)= -(∫t in (-L)..L,f t):=by simp_rw[ob];exact intervalIntegral.integral_neg
 linarith
def DZ {f:G->G} (L:G) (lE: ∀t,f (-t)=f t) (K6:Nj f): ∫t in (-L)..L,f t=2* ∫t in (0:G)..L,f t:=by
 have C6:(∫t in (-L)..(0:G),f t)+(∫t in (0:G)..L,f t)= ∫t in (-L)..L,f t:=
  Gp
    (K6.intervalIntegrable _ _) (K6.intervalIntegrable _ _)
 have hneg: ∫t in (-L)..(0:G),f t= ∫t in (0:G)..L,f t:=by have h:=Ib (a:= -L) (b:=(0:G)) f;simp only[neg_zero,z0,lE] at h;exact h
 linarith
def FR (L α:G): ∫t in (-L)..L,(1- |t| /L)*sin (α*t)=0:=by refine FS L fun t=>?_;simp[p8,sin_neg]
def FQ (L:G) (hL:0< L): ∫t in (-L)..L,(1- |t| /L)*cos (0*t)=L:=by
 have K6:Nj (fun t:G=>(1- |t| /L)*cos (0*t)):=
  (e8.sub (continuous_abs.div_const L)).mul
    (continuous_cos.comp (e8.mul m6))
 rw[DZ L (fun t=>by simp[p8]) K6]
 have H0:
    ∫t in (0:G)..L,(1- |t| /L)*cos (0*t)=
      ∫t in (0:G)..L,(1-t/L):=by refine Im fun t ht=>?_;rw[HL hL.le] at ht;simp[c1 ht.1]
 rw[H0]
 have F7: ∀t∈Set.uIcc (0:G) L,
    NX (fun x:G=>x-x^2/(2*L)) (1-t/L) t:=by
  intro t _;have O:NX (fun x:G=>x) 1 t:=i1 t;have o:NX (fun x:G=>x^2) (2*t) t:=by simpa using (x6 2 t)
  have h3:NX (fun x:G=>x^2/(2*L)) ((2*t)/(2*L)) t:=
    o.div_const (2*L)
  refine (O.fun_sub h3).congr_deriv ?_;field_simp[hL.ne']
 have Z2:Nx (fun t:G=>1-t/L) volume 0 L:=
  (e8.sub (m6.div_const L)).intervalIntegrable _ _
 rw[Gj F7 Z2];field_simp[hL.ne'];ring
def FP (L α:G) (hL:0< L) (Nk:α≠0): ∫t in (-L)..L,(1- |t| /L)*cos (α*t)= 2*(1-cos (α*L))/(L*α^2):=by
 have K6:Nj (fun t:G=>(1- |t| /L)*cos (α*t)):=
  (e8.sub (continuous_abs.div_const L)).mul
    (continuous_cos.comp (e8.mul m6))
 rw[DZ L (fun t=>by simp[p8,cos_neg]) K6]
 have H0:
    ∫t in (0:G)..L,(1- |t| /L)*cos (α*t)=
      ∫t in (0:G)..L,(1-t/L)*cos (α*t):=by refine Im fun t ht=>?_;rw[HL hL.le] at ht;simp[c1 ht.1]
 rw[H0]
 have F7: ∀t∈Set.uIcc (0:G) L,
    NX
      (fun x:G=>(1-x/L)*(sin (α*x)/α)-cos (α*x)/(L*α^2))
      ((1-t/L)*cos (α*t)) t:=by
  intro t _;have kS:NX (fun x:G=>1-x/L) (-(1/L)) t:=by refine ((hasDerivAt_const t (1:G)).fun_sub ((i1 t).div_const L)).congr_deriv ?_;ring
  have Ng:NX (fun x:G=>α*x) α t:=by simpa using ((i1 t).const_mul α)
  have hE:NX (fun x:G=>sin (α*x)/α) (cos (α*t)) t:=by refine ((Ng.sin).div_const α).congr_deriv ?_;exact OF (cos (α*t)) Nk
  have oM:NX (fun x:G=>cos (α*x)/(L*α^2))
      (-sin (α*t)*α/(L*α^2)) t:=
    (Ng.cos).div_const (L*α^2)
  refine ((kS.fun_mul hE).fun_sub oM).congr_deriv ?_;field_simp[hL.ne',Nk];ring
 have Z2:
    Nx (fun t:G=>(1-t/L)*cos (α*t)) volume 0 L:=
  ((e8.sub (m6.div_const L)).mul
    (continuous_cos.comp (e8.mul m6))).intervalIntegrable _ _
 rw[Gj F7 Z2]
 simp only[p0,sin_zero,cos_zero,zero_div,sub_zero,div_self hL.ne',
  sub_self,v0]
 field_simp[hL.ne',Nk];ring
def FO {N m n:ℕ} (hm:m∈Icc 1 N) (T:n∈Icc 1 N): |(n:G)-(m:G)| /(N:G)<=|log (n:G)-log (m:G)| :=by
 have jB:1<=m:=(d5.mp hm).1;have yk:m<=N:=(d5.mp hm).2;have qb:1<=n:=(d5.mp T).1;have wN:n<=N:=(d5.mp T).2;have T6:(0:G)< m:=by positivity
 have bR:(0:G)< n:=by positivity
 have hNpos:(0:G)< N:=by have:1<=N:=a6 jB yk;positivity
 have S5: ∀{a b:G},0< a->a<=b->b<=(N:G)->
    (b-a)/(N:G)<=log b-log a:=by
  intro a b ha W5 zl;have hb:0< b:=a1 ha W5;have O:log (a/b)<=a/b-1:=b7 (l2 ha hb);have o:log (a/b)=log a-log b:=o1 ha.ne' hb.ne'
  have h3:(b-a)/b<=log b-log a:=by
    have:1-a/b=(b-a)/b:=by field_simp[hb.ne']
    linarith
  have h4:(b-a)/(N:G)<=(b-a)/b:=
    a5 (sub_nonneg.mpr W5) hb zl
  linarith
 rcases le_total (m:G) (n:G) with kB | hnm
 · have Ao:=S5 T6 kB (by exact_mod_cast wN)
   rw[c1 (sub_nonneg.mpr kB),
    c1 (sub_nonneg.mpr (a7 T6 kB))]
   exact Ao
 · have Ao:=S5 bR hnm (by exact_mod_cast yk)
   rw[z6 (n:G) (m:G),z6 (log (n:G)) (log (m:G)),
    c1 (sub_nonneg.mpr hnm),
    c1 (sub_nonneg.mpr (a7 bR hnm))]
   exact Ao
def DY (M:ℕ): ∑k∈Icc 1 M,(1:G)/(k:G)^2<=2:=by
 rcases A6 M 0 with rfl | hM
 · simp
 · have sg: ∀m:ℕ,1<=m->
      ∑k∈Icc 1 m,(1:G)/(k:G)^2<=2-1/(m:G):=by
    intro m hm;induction m,hm using Gs with
    | base=>norm_num
    | succ m hm ih=>
      have C6:Icc 1 (m+1)=insert (m+1) (Icc 1 m):=by ext x;simp only[d5,n1];omega
      have P2:m+1∉Icc 1 m:=by simp
      rw[C6,r0 P2];have T6:(0:G)< m:=by positivity
      have fb:(0:G)<(m:G)+1:=by positivity
      have G3:(1:G)/((m:G)+1)^2<=1/(m:G)-1/((m:G)+1):=by
        have:1/(m:G)-1/((m:G)+1)=1/((m:G)*((m:G)+1)):=by field_simp[T6.ne',fb.ne'];ring
        rw[this];apply b0 (l5 T6 fb);nlinarith
      push_cast;linarith
   have xD:1<=M:=HM hM
   have hMpos:(0:G)< M:=by positivity
   have hle:=sg M xD
   have:0<=(1:G)/(M:G):=by positivity
   linarith
def FN (N m:ℕ): ∑n∈(Icc 1 N).erase m,(1:G)/((n:G)-(m:G))^2<=4:=by
 have C6:
    (Icc 1 N).erase m=
      ((Icc 1 N).filter (· < m))∪((Icc 1 N).filter (m< ·)):=by ext n;simp only[v7,d5,i0,a3];omega
 have At:Disjoint ((Icc 1 N).filter (· < m)) ((Icc 1 N).filter (m< ·)):=by rw[e9];intro n O o;simp only[a3] at O o;omega
 rw[C6,j3 At]
 have uu:
    ∑n∈(Icc 1 N).filter (· < m), (1:G)/((n:G)-(m:G))^2<=2:=by
  have aZ:Oh (fun n:ℕ=>m-n) ((Icc 1 N).filter (· < m):Set ℕ):=by intro x e Ov hy eD;simp only[i9,a3,d5] at e hy;dsimp only at eD;omega
  have aT:
      Set.MapsTo (fun n:ℕ=>m-n)
        ((Icc 1 N).filter (· < m):Set ℕ) (Icc 1 m:Set ℕ):=by intro x e;simp only[i9,a3,d5] at e⊢;omega
  have hle:
      ∑n∈(Icc 1 N).filter (· < m), (1:G)/((n:G)-(m:G))^2<=
        ∑k∈Icc 1 m,(1:G)/(k:G)^2:=by
    calc
      ∑n∈(Icc 1 N).filter (· < m), (1:G)/((n:G)-(m:G))^2
          = ∑n∈(Icc 1 N).filter (· < m), (1:G)/((m-n:ℕ):G)^2:=by refine a0 rfl fun n T=>?_;have hlt:n< m:=(a3.mp T).2;rw[Gw hlt.le];ring
      _= ∑k∈((Icc 1 N).filter (· < m)).image (fun n=>m-n),
            (1:G)/(k:G)^2:=by rw[s2 (fun x e Ov hy eD=>aZ e hy eD)]
      _<=∑k∈Icc 1 m,(1:G)/(k:G)^2:=by
            refine c3 ?_ (fun _ _ _=>by positivity)
            intro k hk;rcases mem_image.mp hk with ⟨n,T,rfl⟩;exact aT T
  exact a6 hle (DY m)
 have qU:
    ∑n∈(Icc 1 N).filter (m< ·), (1:G)/((n:G)-(m:G))^2<=2:=by
  have aZ:Oh (fun n:ℕ=>n-m) ((Icc 1 N).filter (m< ·):Set ℕ):=by intro x e Ov hy eD;simp only[i9,a3,d5] at e hy;dsimp only at eD;omega
  have aT:
      Set.MapsTo (fun n:ℕ=>n-m)
        ((Icc 1 N).filter (m< ·):Set ℕ) (Icc 1 N:Set ℕ):=by intro x e;simp only[i9,a3,d5] at e⊢;omega
  have hle:
      ∑n∈(Icc 1 N).filter (m< ·), (1:G)/((n:G)-(m:G))^2<=
        ∑k∈Icc 1 N,(1:G)/(k:G)^2:=by
    calc
      ∑n∈(Icc 1 N).filter (m< ·), (1:G)/((n:G)-(m:G))^2
          = ∑n∈(Icc 1 N).filter (m< ·), (1:G)/((n-m:ℕ):G)^2:=by refine a0 rfl fun n T=>?_;have hlt:m< n:=(a3.mp T).2;rw[Gw hlt.le]
      _= ∑k∈((Icc 1 N).filter (m< ·)).image (fun n=>n-m),
            (1:G)/(k:G)^2:=by rw[s2 (fun x e Ov hy eD=>aZ e hy eD)]
      _<=∑k∈Icc 1 N,(1:G)/(k:G)^2:=by
            refine c3 ?_ (fun _ _ _=>by positivity)
            intro k hk;rcases mem_image.mp hk with ⟨n,T,rfl⟩;exact aT T
  exact a6 hle (DY N)
 linarith
theorem Cs: ∃Ot:G,0< Ot/\ ∀(Oy:G) (N:ℕ) (a:ℕ->Z),0< Oy->1<=N-> ∫t in (-Oy)..Oy,‖Al a N t‖ ^2<= Ot*(Oy+(N:G))* ∑n∈Icc 1 N,‖a n‖ ^2:=by
 refine ⟨20,by norm_num,fun Oy N a hT hN=>?_⟩
 set T':G:=max Oy (N:G);have mr:Oy<=T':=b2 Oy (N:G);have hN_le_T':(N:G)<=T':=b4 Oy (N:G);have pf:0< T':=a1 hT mr;have D4:(0:G)< N:=by positivity
 have hT'_le_sum:T'<=Oy+(N:G):=max_le (by linarith) (by linarith)
 set L:G:=2*T';have E0:0< L:=by positivity
 have rZ:Nj (fun t:G=>‖Al a N t‖ ^2):=
  ((CQ a N).norm).pow 2
 have rY:Nj (fun t:G=>(1- |t| /L)* ‖Al a N t‖ ^2):=
  (e8.sub (continuous_abs.div_const L)).mul rZ
 have M4:
    ∫t in (-Oy)..Oy,‖Al a N t‖ ^2<=
      2* ∫t in (-L)..L,(1- |t| /L)* ‖Al a N t‖ ^2:=by
  have rn:
      ∫t in (-Oy)..Oy,‖Al a N t‖ ^2<=
        ∫t in (-Oy)..Oy,2*((1- |t| /L)* ‖Al a N t‖ ^2):=by
    refine HE (by linarith)
      (rZ.intervalIntegrable _ _) ((e8.mul rY).intervalIntegrable _ _) ?_
    intro t ht;have W4: |t| <=Oy:=z7.mpr ⟨ht.1,ht.2⟩
    have I6: |t| /L<=1/2:=by
      rw[Ny E0 (by norm_num:(0:G)< 2)]
      dsimp only[L];linarith
    have hsq:0<=‖Al a N t‖ ^2:=a8 _;nlinarith
  have dI: ∀t∈OT (-L) L,0<=(1- |t| /L)* ‖Al a N t‖ ^2:=by
    intro t ht;have W4: |t| <=L:=z7.mpr ⟨ht.1,ht.2⟩;have hw:0<=1- |t| /L:=by have: |t| /L<=1:=(i6 E0).mpr W4;linarith
    exact i4 hw (a8 _)
  have hsplit1:
      (∫t in (-L)..(-Oy), (1- |t| /L)* ‖Al a N t‖ ^2)+
        (∫t in (-Oy)..Oy,(1- |t| /L)* ‖Al a N t‖ ^2)=
      ∫t in (-L)..Oy,(1- |t| /L)* ‖Al a N t‖ ^2:=
    Gp
      (rY.intervalIntegrable _ _) (rY.intervalIntegrable _ _)
  have hsplit2:
      (∫t in (-L)..Oy,(1- |t| /L)* ‖Al a N t‖ ^2)+
        (∫t in Oy..L,(1- |t| /L)* ‖Al a N t‖ ^2)=
      ∫t in (-L)..L,(1- |t| /L)* ‖Al a N t‖ ^2:=
    Gp
      (rY.intervalIntegrable _ _) (rY.intervalIntegrable _ _)
  have kV:0<=∫t in (-L)..(-Oy), (1- |t| /L)* ‖Al a N t‖ ^2:=
    Gr (by dsimp only[L];linarith) fun t ht=>
      dI t ⟨ht.1,by dsimp only[L] at*;linarith[ht.2]⟩
  have hright_nn:0<=∫t in Oy..L,(1- |t| /L)* ‖Al a N t‖ ^2:=
    Gr (by dsimp only[L];linarith) fun t ht=>
      dI t ⟨by dsimp only[L] at*;linarith[ht.1],ht.2⟩
  have hmono2:
      ∫t in (-Oy)..Oy,(1- |t| /L)* ‖Al a N t‖ ^2<=
        ∫t in (-L)..L,(1- |t| /L)* ‖Al a N t‖ ^2:=by linarith
  rw[Gu] at rn;linarith
 have V7:
    ∫t in (-L)..L,(1- |t| /L)* ‖Al a N t‖ ^2=
      ∑m∈Icc 1 N,∑n∈Icc 1 N,
        (a m*starRingEnd Z (a n)).re*
          ∫t in (-L)..L,(1- |t| /L)*
            cos ((log (n:G)-log (m:G))*t):=by
  have lw:
      (fun t:G=>(1- |t| /L)* ‖Al a N t‖ ^2)=
        fun t:G=>∑m∈Icc 1 N,∑n∈Icc 1 N,
          ((a m*starRingEnd Z (a n)).re*
              ((1- |t| /L)*cos ((log (n:G)-log (m:G))*t))-
            (a m*starRingEnd Z (a n)).im*
              ((1- |t| /L)*sin ((log (n:G)-log (m:G))*t))):=by ext t;rw[FT,b5];refine a0 rfl fun m _=>?_;rw[b5];refine a0 rfl fun n _=>?_;ring
  rw[lw]
  have aF: ∀m n:ℕ,
      Nj (fun t:G=>
        (a m*starRingEnd Z (a n)).re*
            ((1- |t| /L)*cos ((log (n:G)-log (m:G))*t))-
          (a m*starRingEnd Z (a n)).im*
            ((1- |t| /L)*sin ((log (n:G)-log (m:G))*t))):=by
    intro m n
    have hw:Nj (fun t:G=>1- |t| /L):=
      e8.sub (continuous_abs.div_const L)
    exact (e8.mul (hw.mul (continuous_cos.comp
      (e8.mul m6)))).sub
      (e8.mul (hw.mul (continuous_sin.comp
        (e8.mul m6))))
  rw[Ia fun m _=>
    (c8 _ fun n _=>aF m n).intervalIntegrable _ _]
  refine a0 rfl fun m _=>?_;rw[Ia fun n _=>(aF m n).intervalIntegrable _ _];refine a0 rfl fun n _=>?_
  have hw:Nj (fun t:G=>1- |t| /L):=
    e8.sub (continuous_abs.div_const L)
  have lK:
      Nx
        (fun t:G=>(a m*starRingEnd Z (a n)).re*
          ((1- |t| /L)*cos ((log (n:G)-log (m:G))*t)))
        volume (-L) L:=
    (e8.mul (hw.mul (continuous_cos.comp
      (e8.mul m6)))).intervalIntegrable _ _
  have kd:
      Nx
        (fun t:G=>(a m*starRingEnd Z (a n)).im*
          ((1- |t| /L)*sin ((log (n:G)-log (m:G))*t)))
        volume (-L) L:=
    (e8.mul (hw.mul (continuous_sin.comp
      (e8.mul m6)))).intervalIntegrable _ _
  rw[HV lK kd,
    Gu,Gu,
    FR,p0,sub_zero]
 have iV:
    ∑m∈Icc 1 N,∑n∈Icc 1 N,
      (a m*starRingEnd Z (a n)).re*
        ∫t in (-L)..L,(1- |t| /L)*
          cos ((log (n:G)-log (m:G))*t)<=
      L*(∑m∈Icc 1 N,‖a m‖ ^2)+
        (8*(N:G)^2/T')*(∑m∈Icc 1 N,‖a m‖ ^2):=by
  have dt:
      ∑m∈Icc 1 N,∑n∈Icc 1 N,
        (a m*starRingEnd Z (a n)).re*
          ∫t in (-L)..L,(1- |t| /L)*
            cos ((log (n:G)-log (m:G))*t)=
        L*(∑m∈Icc 1 N,‖a m‖ ^2)+
        ∑m∈Icc 1 N,∑n∈(Icc 1 N).erase m,
          (a m*starRingEnd Z (a n)).re*
            ∫t in (-L)..L,(1- |t| /L)*
              cos ((log (n:G)-log (m:G))*t):=by
    rw[b5,<-d1];refine a0 rfl fun m hm=>?_;rw[<- y4 _ _ hm];congr 1
    rw[sub_self,FQ L E0,Hj,IL,
      HB,f3]
  rw[dt];apply e1 u8
  have io: ∀m∈Icc 1 N,∀n∈(Icc 1 N).erase m,
      (a m*starRingEnd Z (a n)).re*
          ∫t in (-L)..L,(1- |t| /L)*
            cos ((log (n:G)-log (m:G))*t)<=
        ((N:G)^2/T')*
          ((‖a m‖ ^2+ ‖a n‖ ^2)/((n:G)-(m:G))^2):=by
    intro m hm n T;have hne:n≠m:=(v7.mp T).1;have dK:n∈Icc 1 N:=(v7.mp T).2;have cs:(n:G)-(m:G)≠0:=sub_ne_zero.mpr (by exact_mod_cast hne)
    have S5: |(n:G)-(m:G)| /(N:G)<=|log (n:G)-log (m:G)| :=
      FO hm dK
    have kI:0< |log (n:G)-log (m:G)| :=
      a1 (l2 (abs_pos.mpr cs) D4) S5
    have NO:log (n:G)-log (m:G)≠0:=abs_pos.mp kI;rw[FP L (log (n:G)-log (m:G)) E0 NO]
    have vC:
        0<=2*(1-cos ((log (n:G)-log (m:G))*L))/
          (L*(log (n:G)-log (m:G))^2):=by
      apply f9
      · have:=cos_le_one ((log (n:G)-log (m:G))*L)
        linarith
      · positivity
    have gN:
        2*(1-cos ((log (n:G)-log (m:G))*L))/
          (L*(log (n:G)-log (m:G))^2)<=
        2*(N:G)^2/(T'*((n:G)-(m:G))^2):=by
      have oM:1-cos ((log (n:G)-log (m:G))*L)<=2:=by have:=neg_one_le_cos ((log (n:G)-log (m:G))*L);linarith
      have qO:((n:G)-(m:G))^2/(N:G)^2<=
          (log (n:G)-log (m:G))^2:=by have h:=OH (f9 (r5 _) D4.le) S5 2;simpa[w7,o5] using h
      calc
        2*(1-cos ((log (n:G)-log (m:G))*L))/
            (L*(log (n:G)-log (m:G))^2)
            <=2*2/(L*(log (n:G)-log (m:G))^2):=by
              apply b3 (by linarith) (by positivity)
        _<=2*2/(L*(((n:G)-(m:G))^2/(N:G)^2)):=by
              apply a5 (by norm_num) (by positivity)
              exact Ou qO E0.le
        _=2*(N:G)^2/(T'*((n:G)-(m:G))^2):=by dsimp only[L];field_simp[pf.ne',cs,D4.ne']
    have qW:(a m*starRingEnd Z (a n)).re<=‖a m‖ * ‖a n‖ :=by
      calc
        (a m*starRingEnd Z (a n)).re<=‖a m*starRingEnd Z (a n)‖ :=
          JN _
        _= ‖a m‖ * ‖a n‖ :=by simp
    have vb:2*(‖a m‖ * ‖a n‖)<=‖a m‖ ^2+ ‖a n‖ ^2:=by nlinarith[a8 (‖a m‖ - ‖a n‖)]
    calc
      (a m*starRingEnd Z (a n)).re*
          (2*(1-cos ((log (n:G)-log (m:G))*L))/
            (L*(log (n:G)-log (m:G))^2))
          <=(‖a m‖ * ‖a n‖)*
            (2*(1-cos ((log (n:G)-log (m:G))*L))/
              (L*(log (n:G)-log (m:G))^2)):=
            Om qW vC
      _<=(‖a m‖ * ‖a n‖)*(2*(N:G)^2/(T'*((n:G)-(m:G))^2)):=
            Ou gN (by positivity)
      _=((N:G)^2/T')*((2*(‖a m‖ * ‖a n‖))/((n:G)-(m:G))^2):=by field_simp[pf.ne',cs]
      _<=((N:G)^2/T')*((‖a m‖ ^2+ ‖a n‖ ^2)/((n:G)-(m:G))^2):=by
            apply Ou _ (by positivity)
            exact b3 vb (a8 _)
  calc
    ∑m∈Icc 1 N,∑n∈(Icc 1 N).erase m,
        (a m*starRingEnd Z (a n)).re*
          ∫t in (-L)..L,(1- |t| /L)*
            cos ((log (n:G)-log (m:G))*t)
        <=∑m∈Icc 1 N,∑n∈(Icc 1 N).erase m,
            ((N:G)^2/T')*
              ((‖a m‖ ^2+ ‖a n‖ ^2)/((n:G)-(m:G))^2):=
          a2 fun m hm=>a2 fun n T=>io m hm n T
    _=((N:G)^2/T')*
          (∑m∈Icc 1 N,∑n∈(Icc 1 N).erase m,
            ‖a m‖ ^2/((n:G)-(m:G))^2+
           ∑m∈Icc 1 N,∑n∈(Icc 1 N).erase m,
            ‖a n‖ ^2/((n:G)-(m:G))^2):=by rw[<- d1,b5];refine a0 rfl fun m _=>?_;rw[<- d1,b5];refine a0 rfl fun n _=>?_;ring
    _=((N:G)^2/T')*
          (2* ∑m∈Icc 1 N,∑n∈(Icc 1 N).erase m,
            ‖a m‖ ^2/((n:G)-(m:G))^2):=by
          congr 1
          have fZ:
              ∑m∈Icc 1 N,∑n∈(Icc 1 N).erase m,
                ‖a n‖ ^2/((n:G)-(m:G))^2=
              ∑m∈Icc 1 N,∑n∈(Icc 1 N).erase m,
                ‖a m‖ ^2/((n:G)-(m:G))^2:=by
            have gt: ∀f:ℕ->ℕ->G,
                ∑m∈Icc 1 N,∑n∈(Icc 1 N).erase m,f m n=
                  ∑m∈Icc 1 N,∑n∈Icc 1 N,if n=m then 0 else f m n:=by intro f;refine a0 rfl fun m hm=>?_;rw[<- y4 _ _ hm];simp only[↓reduceIte,s1];refine a0 rfl fun n T=>?_;rw[d8 (v7.mp T).1]
            rw[gt,gt,g7];refine a0 rfl fun n _=>a0 rfl fun m _=>?_;by_cases hnm:n=m
            · simp[hnm]
            · have kB:m≠n:=Ir hnm
              rw[d8 hnm,d8 kB]
              congr 1
              ring
          rw[fZ,two_mul]
    _<=((N:G)^2/T')*(2*(4* ∑m∈Icc 1 N,‖a m‖ ^2)):=by
          apply Ou _ (by positivity)
          apply Ou _ (by norm_num)
          rw[b5];refine a2 fun m _=>?_
          calc
            ∑n∈(Icc 1 N).erase m,‖a m‖ ^2/((n:G)-(m:G))^2
                = ‖a m‖ ^2*
                    ∑n∈(Icc 1 N).erase m,(1:G)/((n:G)-(m:G))^2:=by rw[b5];refine a0 rfl fun n _=>?_;ring
            _<=‖a m‖ ^2*4:=
                  Ou (FN N m) (a8 _)
            _=4* ‖a m‖ ^2:=f3 _ _
    _=(8*(N:G)^2/T')* ∑m∈Icc 1 N,‖a m‖ ^2:=by ring
 have bk:0<=∑m∈Icc 1 N,‖a m‖ ^2:=
  e6 fun _ _=>a8 _
 have hN2_div:(N:G)^2/T'<=(N:G):=by rw[OA pf];nlinarith
 have cT:2*(L+8*(N:G)^2/T')<=20*(Oy+(N:G)):=by have h8:8*(N:G)^2/T'=8*((N:G)^2/T'):=y2 _ _ _;dsimp only[L];linarith
 calc
   ∫t in (-Oy)..Oy,‖Al a N t‖ ^2
       <=2* ∫t in (-L)..L,(1- |t| /L)* ‖Al a N t‖ ^2:=M4
   _<=2*(L*(∑m∈Icc 1 N,‖a m‖ ^2)+
         (8*(N:G)^2/T')*(∑m∈Icc 1 N,‖a m‖ ^2)):=by
         rw[V7];exact Ou iV (by norm_num)
   _=(2*(L+8*(N:G)^2/T'))* ∑m∈Icc 1 N,‖a m‖ ^2:=by ring
   _<=(20*(Oy+(N:G)))* ∑m∈Icc 1 N,‖a m‖ ^2:=
         Om cT bk
theorem FM: ∃Ot:G,0< Ot/\ ∀(Oy:G) (N:ℕ) (a:ℕ->Z),0< Oy->1<=N-> ∫t in (0:G)..Oy,‖Al a N t‖ ^2<= Ot*(Oy+(N:G))* ∑n∈Icc 1 N,‖a n‖ ^2:=by
 obtain ⟨Ot,hC,O5⟩ :=Cs;refine ⟨Ot,hC,fun Oy N a hT hN=>?_⟩
 have K6:Nj (fun t:G=>‖Al a N t‖ ^2):=
  ((CQ a N).norm).pow 2
 have C6:
    (∫t in (-Oy)..(0:G), ‖Al a N t‖ ^2)+
      (∫t in (0:G)..Oy,‖Al a N t‖ ^2)=
    ∫t in (-Oy)..Oy,‖Al a N t‖ ^2:=
  Gp
    (K6.intervalIntegrable _ _) (K6.intervalIntegrable _ _)
 have kV:0<=∫t in (-Oy)..(0:G), ‖Al a N t‖ ^2:=
  Gr (by linarith) fun _ _=>a8 _
 linarith[O5 Oy N a hT hN]
def FL {Oz F':G->Z} {t:G} (h:NX Oz (F' t) t): NX (fun s:G=>‖Oz s‖ ^2) (2*(Oz t*starRingEnd Z (F' t)).re) t:=by
 have qX:NX (fun s:G=>(Oz s).re) (F' t).re t:=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
 have him:NX (fun s:G=>(Oz s).im) (F' t).im t:=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
 have aI:
    NX (fun s:G=>(Oz s).re^2+(Oz s).im^2)
      (2*(Oz t).re*(F' t).re+2*(Oz t).im*(F' t).im) t:=by
  have O:NX (fun s:G=>(Oz s).re^2) (2*(Oz t).re^1*(F' t).re) t:=
    qX.pow 2
  have o:NX (fun s:G=>(Oz s).im^2) (2*(Oz t).im^1*(F' t).im) t:=
    him.pow 2
  refine (O.fun_add o).congr_deriv ?_;ring
 have lw:(fun s:G=>‖Oz s‖ ^2)=fun s:G=>(Oz s).re^2+(Oz s).im^2:=by ext s;rw[<- HB,Complex.normSq_apply];ring
 rw[lw];convert aI using 1;simp[Complex.mul_re];ring
theorem FK {Oz F':G->Z} {a Jc:G} (Lj:Jc∈OT a (a+1)) (F7: ∀t∈OT a (a+1),NX Oz (F' t) t) (K6:Nm F' (OT a (a+1))): ‖Oz Jc‖ ^2<=3*(∫t in a..(a+1), ‖Oz t‖ ^2)+ ∫t in a..(a+1), ‖F' t‖ ^2:=by
 have pK:Nm Oz (OT a (a+1)):=
  fun t ht=>(F7 t ht).continuousAt.continuousWithinAt
 have cP:Nm (fun t:G=>2*(Oz t*starRingEnd Z (F' t)).re)
    (OT a (a+1)):=by refine B1.mul (Complex.continuous_re.comp_continuousOn ?_);exact pK.mul (Complex.continuous_conj.comp_continuousOn K6)
 have hFsq_cont:Nm (fun t:G=>‖Oz t‖ ^2) (OT a (a+1)):=
  (continuous_norm.comp_continuousOn pK).pow 2
 have fP:Nm (fun t:G=>‖F' t‖ ^2) (OT a (a+1)):=
  (continuous_norm.comp_continuousOn K6).pow 2
 have ex:Nx (fun t:G=>‖Oz t‖ ^2) volume a (a+1):=
  hFsq_cont.intervalIntegrable_of_Icc (by linarith)
 have jx:Nx (fun t:G=>‖F' t‖ ^2) volume a (a+1):=
  fP.intervalIntegrable_of_Icc (by linarith)
 have ls: ∀u:G,
    |2*(Oz u*starRingEnd Z (F' u)).re| <=‖Oz u‖ ^2+ ‖F' u‖ ^2:=by
  intro u
  have qX: |(Oz u*starRingEnd Z (F' u)).re| <=‖Oz u‖ * ‖F' u‖ :=by
    calc
      |(Oz u*starRingEnd Z (F' u)).re| <=‖Oz u*starRingEnd Z (F' u)‖ :=
        Complex.abs_re_le_norm _
      _= ‖Oz u‖ * ‖F' u‖ :=by simp
  rw[s8,b9 (by norm_num:(0:G)< 2)]
  nlinarith[a8 (‖Oz u‖ - ‖F' u‖)]
 have al: ∀s∈OT a (a+1),
    ‖Oz Jc‖ ^2<=
      ‖Oz s‖ ^2+((∫u in a..(a+1), ‖Oz u‖ ^2)+ ∫u in a..(a+1), ‖F' u‖ ^2):=by
  intro s hs
  have bK:Set.uIcc s Jc⊆OT a (a+1):=
    Set.uIcc_subset_Icc hs Lj
  have iM:
      Nx (fun u:G=>2*(Oz u*starRingEnd Z (F' u)).re)
        volume s Jc:=
    (cP.mono bK).intervalIntegrable
  have fn:
      ∫u in s..Jc,2*(Oz u*starRingEnd Z (F' u)).re= ‖Oz Jc‖ ^2- ‖Oz s‖ ^2:=
    Gj
      (fun u hu=>FL (F7 u (bK hu))) iM
  have habs_int:
      |∫u in s..Jc,2*(Oz u*starRingEnd Z (F' u)).re| <=
        (∫u in a..(a+1), ‖Oz u‖ ^2)+ ∫u in a..(a+1), ‖F' u‖ ^2:=by
    have ap: ∀{p q:G},a<=p->p<=q->q<=a+1->
        |∫u in p..q,2*(Oz u*starRingEnd Z (F' u)).re| <=
          ∫u in a..(a+1), (‖Oz u‖ ^2+ ‖F' u‖ ^2):=by
      intro p q lV T0 nt
      have cC:OT p q⊆OT a (a+1):=
        fun u hu=>⟨a6 lV hu.1,a6 hu.2 nt⟩
      have fm:
          Nx (fun u:G=>|2*(Oz u*starRingEnd Z (F' u)).re|)
            volume p q:=
        ((continuous_abs.comp_continuousOn (cP.mono cC))).intervalIntegrable_of_Icc T0
      have hsum_cont:
          Nm (fun u:G=>‖Oz u‖ ^2+ ‖F' u‖ ^2) (OT a (a+1)):=
        hFsq_cont.add fP
      have O:
          |∫u in p..q,2*(Oz u*starRingEnd Z (F' u)).re| <=
            ∫u in p..q,|2*(Oz u*starRingEnd Z (F' u)).re| :=
        intervalIntegral.abs_integral_le_integral_abs T0
      have o:
          ∫u in p..q,|2*(Oz u*starRingEnd Z (F' u)).re| <=
            ∫u in p..q,(‖Oz u‖ ^2+ ‖F' u‖ ^2):=
        HE T0 fm
          ((hsum_cont.mono cC).intervalIntegrable_of_Icc T0) (fun u _=>ls u)
      have h3:
          ∫u in p..q,(‖Oz u‖ ^2+ ‖F' u‖ ^2)<=
            ∫u in a..(a+1), (‖Oz u‖ ^2+ ‖F' u‖ ^2):=by
        have ha_p:
            (∫u in a..p,(‖Oz u‖ ^2+ ‖F' u‖ ^2))+
              (∫u in p..q,(‖Oz u‖ ^2+ ‖F' u‖ ^2))=
            ∫u in a..q,(‖Oz u‖ ^2+ ‖F' u‖ ^2):=
          Gp
            ((hsum_cont.mono (fun u hu=>⟨hu.1,a6 hu.2 (a6 T0 nt)⟩)).intervalIntegrable_of_Icc lV)
            ((hsum_cont.mono cC).intervalIntegrable_of_Icc T0)
        have ha_q:
            (∫u in a..q,(‖Oz u‖ ^2+ ‖F' u‖ ^2))+
              (∫u in q..(a+1), (‖Oz u‖ ^2+ ‖F' u‖ ^2))=
            ∫u in a..(a+1), (‖Oz u‖ ^2+ ‖F' u‖ ^2):=
          Gp
            ((hsum_cont.mono (fun u hu=>⟨hu.1,a6 hu.2 nt⟩)).intervalIntegrable_of_Icc
              (a6 lV T0))
            ((hsum_cont.mono (fun u hu=>⟨a6 (a6 lV T0) hu.1,hu.2⟩)).intervalIntegrable_of_Icc nt)
        have ug:0<=∫u in a..p,(‖Oz u‖ ^2+ ‖F' u‖ ^2):=
          Gr lV fun _ _=>by positivity
        have hnn2:0<=∫u in q..(a+1), (‖Oz u‖ ^2+ ‖F' u‖ ^2):=
          Gr nt fun _ _=>by positivity
        linarith
      exact a6 O (a6 o h3)
    rw[<- IB ex jx];rcases le_total s Jc with vZ | hts
    · exact ap hs.1 vZ Lj.2
    · rw[intervalIntegral.integral_symm,p8]
      exact ap Lj.1 hts hs.2
  have hle_abs: ∫u in s..Jc,2*(Oz u*starRingEnd Z (F' u)).re<=
      |∫u in s..Jc,2*(Oz u*starRingEnd Z (F' u)).re| :=A5 _
  linarith
 have M1:=
  HE (a:=a) (b:=a+1) (by linarith)
    k7
    (ex.add k7)
    al
 rw[HT,IB ex k7,
  HT] at M1
 simp only[add_sub_cancel_left,r8,s5] at M1
 have hFsq_nn:0<=∫t in a..(a+1), ‖Oz t‖ ^2:=
  Gr (by linarith) fun _ _=>a8 _
 linarith
def FJ (a:ℕ->Z) (N:ℕ) (t:G): NX (Al a N) (Al (fun n=>-OR*(log (n:G):Z)*a n) N t) t:=by
 unfold Al
 have aI:=HasDerivAt.fun_sum (u:=Icc 1 N)
  (A:=fun n (s:G)=>a n*OS (-(s:Z)*OR*(log (n:G):Z)))
  (A':=fun n=>(-OR*(log (n:G):Z)*a n)*
    OS (-(t:Z)*OR*(log (n:G):Z)))
  fun n _=>by
    have bC:
        NX (fun s:G=>-(s:Z)*OR*(log (n:G):Z))
          (-(1:Z)*OR*(log (n:G):Z)) t:=by
      have O:NX (fun s:G=>(s:Z)) (1:Z) t:=
        Complex.ofRealCLM.hasDerivAt
      exact ((O.neg).mul_const OR).mul_const (log (n:G):Z)
    have E7:=bC.cexp;have F5:=E7.const_mul (a n);exact F5.congr_deriv (by ring)
 exact aI
def DX {f:G->G} {W:OQ G} {Oy:G} (hT:0<=Oy) (S7:Nj f) (iR: ∀t,0<=f t) (hW:BM W) (L7: ∀t∈W,|t| <=Oy): ∑Jc∈W,∫t in (Jc-1/2)..(Jc+1/2),f t<= ∫t in (-(Oy+1))..(Oy+1),f t:=by
 have H0:
    ∑Jc∈W,∫t in (Jc-1/2)..(Jc+1/2),f t=
      ∑Jc∈W,∫t in OX (Jc-1/2) (Jc+1/2),f t:=by
  refine a0 rfl fun Jc _=>?_;exact Gq (by linarith)
 rw[H0,Gq (by linarith)]
 have At:
    (W:Set G).PairwiseDisjoint (fun Jc:G=>OX (Jc-1/2) (Jc+1/2)):=by
  intro JV Jo JW Jr hne;rw[Function.onFun,HI];intro x Ky Kz;have cw:1<=|JV-JW| :=hW JV Jo JW Jr hne;rcases x3 JV JW with hle | hgt
  · rw[u5 (sub_nonpos.mpr hle)] at cw
    linarith[Ky.2,Kz.1]
  · rw[b9 (sub_pos.mpr hgt)] at cw
    linarith[Kz.2,Ky.1]
 have ul: ∀Jc∈W,OL (OX (Jc-1/2) (Jc+1/2)):=
  fun _ _=>k4
 have iI: ∀Jc∈W,
    OJ f (OX (Jc-1/2) (Jc+1/2)) volume:=
  fun Jc _=>(S7.integrableOn_Icc).mono_set Ho
 rw[<- n7 W ul At iI]
 have C9:
    (⋃Jc∈W,OX (Jc-1/2) (Jc+1/2))⊆OX (-(Oy+1)) (Oy+1):=by
  intro x e;simp only[ID,Set.mem_Ioc] at e⊢;rcases e with ⟨Jc,Lj,Ky,Kz⟩;have ht₀_abs: -Oy<=Jc/\Jc<=Oy:=z7.mp (L7 Jc Lj);exact ⟨by linarith,by linarith⟩
 exact l6
  ((S7.integrableOn_Icc).mono_set Ho)
  (Eventually.of_forall iR)
  (Eventually.of_forall fun x e=>C9 e)
theorem FI: ∃Ot:G,0< Ot/\ ∀(Oy:G) (N:ℕ) (a:ℕ->Z) (W:OQ G), 1<=Oy->1<=N->BM W->(∀t∈W,|t| <=Oy)-> ∑t∈W,‖Al a N t‖ ^2<= Ot*(Oy+(N:G))*(1+(log (N:G))^2)* ∑n∈Icc 1 N,‖a n‖ ^2:=by
 obtain ⟨Cm,hCm,O5⟩ :=Cs;refine ⟨6*Cm,by positivity,fun Oy N a W hT hN hW L7=>?_⟩
 set a':ℕ->Z:=fun n=>-OR*(log (n:G):Z)*a n
 have al: ∀Jc∈W,
    ‖Al a N Jc‖ ^2<=
      3*(∫t in (Jc-1/2)..(Jc+1/2), ‖Al a N t‖ ^2)+
        ∫t in (Jc-1/2)..(Jc+1/2), ‖Al a' N t‖ ^2:=by
  intro Jc _;have pT:(Jc-1/2)+1=Jc+1/2:=by ring
  have ws:=FK (Oz:=Al a N) (F':=Al a' N)
    (a:=Jc-1/2) (Jc:=Jc)
    (by rw[pT];exact ⟨by linarith,by linarith⟩)
    (fun t _=>FJ a N t)
    (CQ a' N).continuousOn
  rwa[pT] at ws
 have hsum_sob:
    ∑Jc∈W,‖Al a N Jc‖ ^2<=
      3*(∑Jc∈W,∫t in (Jc-1/2)..(Jc+1/2), ‖Al a N t‖ ^2)+
        ∑Jc∈W,∫t in (Jc-1/2)..(Jc+1/2), ‖Al a' N t‖ ^2:=by
  calc
    ∑Jc∈W,‖Al a N Jc‖ ^2
        <=∑Jc∈W,
            (3*(∫t in (Jc-1/2)..(Jc+1/2), ‖Al a N t‖ ^2)+
              ∫t in (Jc-1/2)..(Jc+1/2), ‖Al a' N t‖ ^2):=
          a2 al
    _=3*(∑Jc∈W,∫t in (Jc-1/2)..(Jc+1/2), ‖Al a N t‖ ^2)+
          ∑Jc∈W,∫t in (Jc-1/2)..(Jc+1/2), ‖Al a' N t‖ ^2:=by rw[d1,<-b5]
 have bZ:
    ∑Jc∈W,∫t in (Jc-1/2)..(Jc+1/2), ‖Al a N t‖ ^2<=
      ∫t in (-(Oy+1))..(Oy+1), ‖Al a N t‖ ^2:=
  DX (by linarith)
    (((CQ a N).norm).pow 2) (fun _=>a8 _) hW L7
 have bY:
    ∑Jc∈W,∫t in (Jc-1/2)..(Jc+1/2), ‖Al a' N t‖ ^2<=
      ∫t in (-(Oy+1))..(Oy+1), ‖Al a' N t‖ ^2:=
  DX (by linarith)
    (((CQ a' N).norm).pow 2) (fun _=>a8 _) hW L7
 have hmvt1:=O5 (Oy+1) N a (by linarith) hN
 have uk:=O5 (Oy+1) N a' (by linarith) hN
 have oX:
    ∑n∈Icc 1 N,‖a' n‖ ^2<=
      (log (N:G))^2* ∑n∈Icc 1 N,‖a n‖ ^2:=by
  rw[b5];refine a2 fun n T=>?_;have qb:(1:G)<=(n:G):=by exact_mod_cast (d5.mp T).1
  have wN:(n:G)<=(N:G):=by exact_mod_cast (d5.mp T).2
  have cG:0<=log (n:G):=d3 qb
  have D3:log (n:G)<=log (N:G):=
    a7 (by linarith) wN
  have oh:(log (n:G))^2<=(log (N:G))^2:=
    OH cG D3 2
  have kt: ‖a' n‖ ^2=(log (n:G))^2* ‖a n‖ ^2:=by
    dsimp only[a']
    rw[d0,d0,x0,II,s5,Gl,
      c4,m8,o5]
  rw[kt];exact Om oh (a8 _)
 have bk:0<=∑n∈Icc 1 N,‖a n‖ ^2:=
  e6 fun _ _=>a8 _
 have hT1:Oy+1+(N:G)<=2*(Oy+(N:G)):=by linarith
 have sQ:0<=Cm*(Oy+1+(N:G)):=by positivity
 have hmvt2':
    ∫t in (-(Oy+1))..(Oy+1), ‖Al a' N t‖ ^2<=
      Cm*(Oy+1+(N:G))*((log (N:G))^2* ∑n∈Icc 1 N,‖a n‖ ^2):=
  a6 uk (Ou oX sQ)
 have hlogN_sq_nn:0<=(log (N:G))^2:=a8 _
 have lN:
    3*(Cm*(Oy+1+(N:G))* ∑n∈Icc 1 N,‖a n‖ ^2)+
      Cm*(Oy+1+(N:G))*((log (N:G))^2* ∑n∈Icc 1 N,‖a n‖ ^2)<=
    6*Cm*(Oy+(N:G))*(1+(log (N:G))^2)*
      ∑n∈Icc 1 N,‖a n‖ ^2:=by
  have bf:
      Cm*(Oy+1+(N:G))*(3+(log (N:G))^2)<=
        6*Cm*(Oy+(N:G))*(1+(log (N:G))^2):=by
    have O:Cm*(Oy+1+(N:G))<=2*Cm*(Oy+(N:G)):=by nlinarith
    have o:3+(log (N:G))^2<=3*(1+(log (N:G))^2):=by linarith
    calc
      Cm*(Oy+1+(N:G))*(3+(log (N:G))^2)
          <=(2*Cm*(Oy+(N:G)))*(3*(1+(log (N:G))^2)):=
            b1 O o (by positivity) (by positivity)
      _=6*Cm*(Oy+(N:G))*(1+(log (N:G))^2):=by ring
  have G0:
      3*(Cm*(Oy+1+(N:G))* ∑n∈Icc 1 N,‖a n‖ ^2)+
        Cm*(Oy+1+(N:G))*((log (N:G))^2* ∑n∈Icc 1 N,‖a n‖ ^2)=
      (Cm*(Oy+1+(N:G))*(3+(log (N:G))^2))*
        ∑n∈Icc 1 N,‖a n‖ ^2:=by ring
  rw[G0];exact Om bf bk
 linarith
end Erdos1201.Ws54
open scoped Topology FourierTransform ComplexInnerProductSpace SchwartzMap ENNReal
namespace Erdos1201.Ws54
noncomputable def AZ (c:ℕ->G) (X:ℕ) (δ x:G):G:=
 (1/δ)* ∑n∈(Icc X (4*X)).filter
    (fun (n:ℕ)=>x<(n:G)/\(n:G)<=x*exp δ),
  c n/(n:G)
noncomputable def AN (c:ℕ->G) (X:ℕ) (t:G):Z:=
 ∑n∈Icc X (4*X), ((c n/(n:G):G):Z)*
  OS (-(t:Z)*OR*(log (n:G):Z))
def FH {f:G->Z} (ql:ON f volume) (uM:MemLp f 2 volume) (pJ:MemLp (𝓕 f) 2 volume): ∫u:G,‖f u‖ ^2= ∫ξ:G,‖𝓕 f ξ‖ ^2:=by
 have:Fact (1<=(2:ℝ≥0∞)):= ⟨by norm_num⟩
 let jA:Lp Z 2 volume:=uM.toLp f;let F1:Lp Z 2 volume:=𝓕 jA;let F2:Lp Z 2 volume:=pJ.toLp (𝓕 f)
 have ai:F1=F2:=by
  have uy:F1-F2∈(Lp.toTemperedDistributionCLM Z volume 2).ker:=by
    rw[LinearMap.mem_ker,ContinuousLinearMap.coe_coe,map_sub,sub_eq_zero];simp only[Lp.toTemperedDistributionCLM_apply];change ((𝓕 jA:Lp Z 2 volume):𝓢'(G,Z))=(F2:𝓢'(G,Z));rw[<- Lp.fourier_toTemperedDistribution_eq];ext g
    rw[TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply,
      Lp.toTemperedDistribution_apply]
    have O: ∫x:G,(𝓕 g) x•jA x= ∫x:G,(𝓕 (g:G->Z)) x•f x:=by apply o2;filter_upwards[uM.coeFn_toLp] with x e;rw[e,SchwartzMap.fourier_coe]
    have o: ∫x:G,g x•F2 x= ∫x:G,g x•(𝓕 f) x:=by apply o2;filter_upwards[pJ.coeFn_toLp] with x e;rw[e]
    rw[O,o]
    have uJ:(innerₗ G).flip=innerₗ G:=
      LinearMap.ext₂ fun x Ov=>by simp[f3]
    have fZ:=VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L:=innerₗ G) s7 v9 (g.integrable (μ:=volume)) ql
    rw[uJ] at fZ;exact fZ
  rw[Lp.ker_toTemperedDistributionCLM_eq_bot] at uy;exact sub_eq_zero.mp uy
 have K1: ⟪F2,F2⟫ = ⟪jA,jA⟫ :=by rw[<- ai];exact Lp.inner_fourier_eq jA jA
 have h_re:Oj ⟪jA,jA⟫ =Oj ⟪F2,F2⟫ :=l9 Oj K1.symm
 have hL:Oj ⟪jA,jA⟫ = ∫u:G,‖f u‖ ^2:=by
  rw[L2.inner_def]
  have G0:(fun u:G=>⟪jA u,jA u⟫)=ᵐ[volume]
      (fun u:G=>Complex.ofRealLI (‖f u‖ ^2)):=by filter_upwards[uM.coeFn_toLp] with u hu;rw[hu,x5];simp[Hw]
  rw[o2 G0,Complex.ofRealLI.integral_comp_comm];simp[Hw]
 have hR:Oj ⟪F2,F2⟫ = ∫ξ:G,‖𝓕 f ξ‖ ^2:=by
  rw[L2.inner_def]
  have G0:(fun ξ:G=>⟪F2 ξ,F2 ξ⟫)=ᵐ[volume]
      (fun ξ:G=>Complex.ofRealLI (‖𝓕 f ξ‖ ^2)):=by filter_upwards[pJ.coeFn_toLp] with ξ Ko;rw[Ko,x5];simp[Hw]
  rw[o2 G0,Complex.ofRealLI.integral_comp_comm];simp[Hw]
 linarith
noncomputable def AY (δ t:G):Z:=
 (OS ((t:Z)*OR*(δ:Z))-1)/((t:Z)*OR*(δ:Z))
def DW {δ t:G} (Lt:0< δ) (ht:t≠0): AY δ t= ∫s in (0:G)..1,OS ((t:Z)*OR*(δ:Z)*(s:Z)):=by
 let Oq:Z:=(t:Z)*OR*(δ:Z);have hz:Oq≠0:=by simp[Oq,ht,Il,Lt.ne']
 have F7: ∀s∈Set.uIcc (0:G) 1,
    NX (fun x:G=>OS (Oq*(x:Z))/Oq)
      (OS (Oq*(s:Z))) s:=by
  intro s _;have O:NX (fun x:G=>Oq*(x:Z)) Oq s:=by simpa using (Complex.ofRealCLM.hasDerivAt (x:=s)).const_mul Oq
  have o:NX (fun x:G=>OS (Oq*(x:Z)))
      (OS (Oq*(s:Z))*Oq) s:=O.cexp
  simpa[OF _ hz] using o.div_const Oq
 have Z2:Nx (fun x:G=>OS (Oq*(x:Z))) volume 0 1:=
  (HC (by fun_prop) 0 1)
 rw[Gj F7 Z2]
 simp only[AY,Oq,Hn,e3,IZ,p0,
  Complex.exp_zero,sub_div]
def FG (x:G): ‖OS ((x:Z)*OR)-1‖ <=|x| :=by
 have F7: ∀u∈Set.uIcc (0:G) x,
    NX (fun s:G=>OS ((s:Z)*OR))
      (OS ((u:Z)*OR)*OR) u:=by
  intro u _;have O:NX (fun s:G=>(s:Z)*OR) OR u:=by simpa using (Complex.ofRealCLM.hasDerivAt (x:=u)).mul_const OR
  exact O.cexp
 have Z2:Nx
    (fun s:G=>OS ((s:Z)*OR)*OR) volume 0 x:=
  (HC (by fun_prop) 0 x)
 have G0:=Gj F7 Z2;simp only[IZ,v0,Complex.exp_zero] at G0;rw[<- G0]
 have L7: ∀u∈Set.uIoc (0:G) x,
    ‖OS ((u:Z)*OR)*OR‖ <=(1:G):=by intro u _;rw[d0,Gv,II,e3]
 simpa using Gz L7
def DV {δ t:G} (Lt:0< δ): ‖AY δ t‖ <=1:=by
 by_cases ht:t=0
 · simp[AY,ht]
 · rw[DW Lt ht]
   have L7: ∀s∈Set.uIoc (0:G) 1,
      ‖OS ((t:Z)*OR*(δ:Z)*(s:Z))‖ <=(1:G):=by
    intro s _;have bC:(t:Z)*OR*(δ:Z)*(s:Z)=((t*δ*s:G):Z)*OR:=by push_cast;ring
    rw[bC,Gv]
   simpa using Gz L7
def DU {δ t:G} (Lt:0< δ) (ht:t≠0): ‖AY δ t-1‖ <=|t| *δ/2:=by
 rw[DW Lt ht];have wF:(1:Z)= ∫_s in (0:G)..1,(1:Z):=by simp
 rw[wF,<-HV]
 · have hle: ‖∫s in (0:G)..1,(OS ((t:Z)*OR*(δ:Z)*(s:Z))-1)‖ <=
      ∫s in (0:G)..1,(|t| *δ*s):=by
    refine (IJ (by norm_num)).trans ?_
    refine HE (by norm_num) ?_ ?_ ?_
    · exact (HC (by fun_prop) 0 1)
    · exact (HC (by fun_prop) 0 1)
    · intro s hs
      have bC:(t:Z)*OR*(δ:Z)*(s:Z)=
          ((t*δ*s:G):Z)*OR:=by push_cast;ring
      rw[bC]
      calc
        ‖OS (((t*δ*s:G):Z)*OR)-1‖
            <=|t*δ*s| :=FG (t*δ*s)
        _= |t| * |δ| * |s| :=by rw[s8,s8]
        _= |t| *δ*s:=by rw[b9 Lt,c1 hs.1]
   have qq: ∫s in (0:G)..1,(|t| *δ*s)= |t| *δ/2:=by rw[Gu,integral_id];ring
   linarith
 · exact HC (by fun_prop) 0 1
 · exact k7
def CZ {δ t:G} (Lt:0< δ) (ht:t≠0): ‖AY δ t‖ <=2/(|t| *δ):=by
 rw[AY,v3]
 have rj: ‖OS ((t:Z)*OR*(δ:Z))-1‖ <=2:=by
  have bC:(t:Z)*OR*(δ:Z)=((t*δ:G):Z)*OR:=by push_cast;ring
  calc
    ‖OS ((t:Z)*OR*(δ:Z))-1‖
        <=‖OS ((t:Z)*OR*(δ:Z))‖ + ‖(1:Z)‖ :=g8 _ _
    _=1+1:=by rw[bC,Gv,norm_one]
    _=2:=by norm_num
 have O7: ‖(t:Z)*OR*(δ:Z)‖ = |t| *δ:=by
  rw[d0,d0,Gl,Gl,II,e3,
    c4,c4,b9 Lt]
 rw[O7];exact b3 rj (by positivity)
def FF {JT U t:G} (Jf:0< JT) (Jv:JT<=U): ‖AY JT t-AY U t‖ <=|t| *U:=by
 by_cases ht:t=0
 · simp[AY,ht]
 · have Js:0< U:=a1 Jf Jv
   calc
     ‖AY JT t-AY U t‖
         = ‖(AY JT t-1)-(AY U t-1)‖ :=by ring_nf
     _<=‖AY JT t-1‖ + ‖AY U t-1‖ :=g8 _ _
     _<=|t| *JT/2+ |t| *U/2:=
       e1 (DU Jf ht) (DU Js ht)
     _<=|t| *U/2+ |t| *U/2:=by gcongr
     _= |t| *U:=by ring
def DT {JT U t:G} (Jf:0< JT) (Js:0< U): ‖AY JT t-AY U t‖ <=2:=by
 calc
   ‖AY JT t-AY U t‖
       <=‖AY JT t‖ + ‖AY U t‖ :=g8 _ _
   _<=1+1:=e1 (DV Jf) (DV Js)
   _=2:=by norm_num
def FE {JT U t:G} (Jf:0< JT) (Jv:JT<=U) (ht:t≠0): ‖AY JT t-AY U t‖ <=4/(|t| *JT):=by
 have Js:0< U:=a1 Jf Jv
 calc
   ‖AY JT t-AY U t‖
       <=‖AY JT t‖ + ‖AY U t‖ :=g8 _ _
   _<=2/(|t| *JT)+2/(|t| *U):=
     e1 (CZ Jf ht) (CZ Js ht)
   _<=2/(|t| *JT)+2/(|t| *JT):=by gcongr
   _=4/(|t| *JT):=by ring
def FD {n:ℕ} (T:0< n) (δ u:G): (exp u<(n:G)/\(n:G)<=exp u*exp δ)↔ u∈OY (log (n:G)-δ) (log (n:G)):=by
 have wP:(0:G)<(n:G):=Nat.cast_pos.mpr T;constructor
 · rintro ⟨O,o⟩
   refine ⟨?_,?_⟩
   · have ya:(n:G)<=exp (u+δ):=by rwa[u3]
     have Q4:=a7 wP ya
     rw[j5] at Q4
     linarith
   · have Q4:=x2 (f5 u) O
     rwa[j5] at Q4
 · rintro ⟨O,o⟩
   refine ⟨?_,?_⟩
   · have E7:=exp_lt_exp.mpr o
     rwa[g4 wP] at E7
   · have E7:=exp_le_exp.mpr (show log (n:G)<=u+δ by linarith)
     rwa[g4 wP,u3] at E7
def Cr (c:ℕ->G) {X:ℕ} (hX:1<=X) (δ u:G): AZ c X δ (exp u)= ∑n∈Icc X (4*X), ((c n/(n:G))*(1/δ))* (OY (log (n:G)-δ) (log (n:G))).indicator (fun _=>(1:G)) u:=by
 unfold AZ;rw[b5,e7];refine a0 rfl fun n T=>?_;have bR:0< n:=a1 (Nat.zero_lt_one) (a6 hX (d5.mp T).1);simp_rw[FD bR δ u];by_cases hu:u∈OY (log (n:G)-δ) (log (n:G))
 · simp[hu,f3]
 · simp[hu]
def CC (c:ℕ->G) {X:ℕ} (hX:1<=X) (δ:G): ON (fun u:G=>((AZ c X δ (exp u):G):Z)) volume:=by
 have G0:(fun u:G=>((AZ c X δ (exp u):G):Z))=
    fun u:G=>∑n∈Icc X (4*X),
      ((((c n/(n:G))*(1/δ):G):Z))*
        (OY (log (n:G)-δ) (log (n:G))).indicator (fun _=>(1:Z)) u:=by ext u;rw[Cr c hX δ u];push_cast;refine a0 rfl fun n _=>?_;by_cases hu:u∈OY (log (n:G)-δ) (log (n:G))<;> simp[hu]
 rw[G0];refine integrable_finsetSum _ fun n _=>?_;refine Integrable.const_mul ?_ _;rw[m5 k5];exact n2 (by simp)
def CY (c:ℕ->G) {X:ℕ} (hX:1<=X) (δ:G): MemLp (fun u:G=>((AZ c X δ (exp u):G):Z)) 2 volume:=by
 have G0:(fun u:G=>((AZ c X δ (exp u):G):Z))=
    fun u:G=>∑n∈Icc X (4*X),
      ((((c n/(n:G))*(1/δ):G):Z))*
        (OY (log (n:G)-δ) (log (n:G))).indicator (fun _=>(1:Z)) u:=by ext u;rw[Cr c hX δ u];push_cast;refine a0 rfl fun n _=>?_;by_cases hu:u∈OY (log (n:G)-δ) (log (n:G))<;> simp[hu]
 rw[G0];refine memLp_finsetSum _ fun n _=>?_;refine MemLp.const_mul ?_ _;exact (memLp_indicator_const 2 k5 (1:Z) (Or.inr (by simp)))
def FC (a:G) {δ:G} (Lt:0< δ) (ξ:G): (1/(δ:Z))*𝓕 ((OY (a-δ) a).indicator (fun _:G=>(1:Z))) ξ= if ξ=0 then (1:Z) else AY δ (2*π*ξ)* OS (-((2*π*ξ:G):Z)*OR*(a:Z)):=by
 rw[fourier_eq']
 have vg:(fun v:G=>
    OS (((-2*π*inner G v ξ:G):Z)*OR)•
      (OY (a-δ) a).indicator (fun _:G=>(1:Z)) v)=
    (OY (a-δ) a).indicator
      (fun v:G=>OS (((-2*π*(v*ξ):G):Z)*OR)):=by
  ext v;by_cases hv:v∈OY (a-δ) a
  · simp[hv,f3]
  · simp[hv]
 rw[vg,integral_indicator k5,p3,
  <-Gq (by linarith:a-δ<=a)]
 by_cases Ko:ξ=0
 · subst Ko
   simp[Lt.ne']
 · simp only[d8 Ko]
   let t:G:=2*π*ξ
   have ht:t≠0:=p2 (p2 A1 HG) Ko
   have yh:(t:Z)*OR≠0:=by simp[ht,Il]
   have F7: ∀v∈Set.uIcc (a-δ) a,
      NX (fun x:G=>OS (-(t:Z)*OR*(x:Z))/(-(t:Z)*OR))
        (OS (-(t:Z)*OR*(v:Z))) v:=by
    intro v _
    have O:NX (fun x:G=>-(t:Z)*OR*(x:Z))
        (-(t:Z)*OR) v:=by simpa using (Complex.ofRealCLM.hasDerivAt (x:=v)).const_mul (-(t:Z)*OR)
    have o:=O.cexp;simpa[OF _ yh] using o.div_const (-(t:Z)*OR)
   have Z2:Nx
      (fun x:G=>OS (-(t:Z)*OR*(x:Z))) volume (a-δ) a:=
    HC (by fun_prop) _ _
   have lv:(fun v:G=>OS (((-2*π*(v*ξ):G):Z)*OR))=
      fun v:G=>OS (-(t:Z)*OR*(v:Z)):=by ext v;congr 1;simp only[t];push_cast;ring
   rw[lv,Gj F7 Z2]
   have fq:OS (-(t:Z)*OR*((a-δ:G):Z))=
      OS (-(t:Z)*OR*(a:Z))*OS ((t:Z)*OR*(δ:Z)):=by rw[<- HP];congr 1;push_cast;ring
   rw[fq]
   have Nq:(δ:Z)≠0:=Complex.ofReal_ne_zero.mpr Lt.ne'
   have wr:(t:Z)*OR≠0:=by simp[ht,Il]
   simp only[AY,t]
   field_simp[Nq,wr]
   ring
def DS (c:ℕ->G) {X:ℕ} (hX:1<=X) {δ:G} (Lt:0< δ) (ξ:G): 𝓕 (fun u:G=>((AZ c X δ (exp u):G):Z)) ξ= (if ξ=0 then (1:Z) else AY δ (2*π*ξ))* AN c X (2*π*ξ):=by
 have G0:(fun u:G=>((AZ c X δ (exp u):G):Z))=
    fun u:G=>∑n∈Icc X (4*X),
      (((c n/(n:G):G):Z)*(1/(δ:Z)))*
        (OY (log (n:G)-δ) (log (n:G))).indicator (fun _=>(1:Z)) u:=by ext u;rw[Cr c hX δ u];push_cast;refine a0 rfl fun n _=>?_;by_cases hu:u∈OY (log (n:G)-δ) (log (n:G))<;> simp[hu]
 rw[G0,A9];simp_rw[smul_sum];rw[r4]
 · simp only[AN,b5]
   refine a0 rfl fun n _=>?_
   have J6: ∫v:G,
      𝐞 (-inner G v ξ)•
        ((((c n/(n:G):G):Z)*(1/(δ:Z)))*
          (OY (log (n:G)-δ) (log (n:G))).indicator (fun _=>(1:Z)) v)=
      ((c n/(n:G):G):Z)*
        ((1/(δ:Z))*𝓕 ((OY (log (n:G)-δ) (log (n:G))).indicator
          (fun _:G=>(1:Z))) ξ):=by rw[A9,<-d9,<-d9];refine o2 (s4 _ fun v=>?_);simp only[Circle.smul_def,r8];ring
   rw[J6,FC (log (n:G)) Lt ξ]
   by_cases Ko:ξ=0
   · simp[Ko]
   · simp only[d8 Ko]
     ring
 · intro n _
   refine (o6 ξ).mpr ?_
   refine Integrable.const_mul ?_ _
   rw[m5 k5]
   exact n2 (by simp)
def Cq (c:ℕ->G) {X:ℕ} (hX:1<=X) {JT U:G} (Jf:0< JT) (Js:0< U) (ξ:G): 𝓕 (fun u:G=>((AZ c X JT (exp u)-AZ c X U (exp u):G):Z)) ξ= (AY JT (2*π*ξ)-AY U (2*π*ξ))* AN c X (2*π*ξ):=by
 have C9:(fun u:G=>((AZ c X JT (exp u)-AZ c X U (exp u):G):Z))=
    (fun u:G=>((AZ c X JT (exp u):G):Z))-
    (fun u:G=>((AZ c X U (exp u):G):Z)):=by ext u;simp
 rw[C9,A9];simp_rw[Pi.sub_apply,smul_sub];rw[integral_sub]
 · change 𝓕 (fun u:G=>((AZ c X JT (exp u):G):Z)) ξ-
    𝓕 (fun u:G=>((AZ c X U (exp u):G):Z)) ξ=_
   rw[DS c hX Jf ξ,DS c hX Js ξ]
   by_cases Ko:ξ=0
   · simp[Ko,AY]
   · simp only[d8 Ko]
     ring
 · exact (o6 ξ).mpr (CC c hX JT)
 · exact (o6 ξ).mpr (CC c hX U)
def DR (c:ℕ->G) {X:ℕ} (hX:1<=X) {JT U:G} (Jf:0< JT) (Js:0< U): MemLp (𝓕 (fun u:G=>((AZ c X JT (exp u)-AZ c X U (exp u):G):Z))) 2 volume:=by
 let f:G->Z:=fun u=>((AZ c X JT (exp u)-AZ c X U (exp u):G):Z)
 have T8:f=(fun u:G=>((AZ c X JT (exp u):G):Z))-
    (fun u:G=>((AZ c X U (exp u):G):Z)):=by ext u;simp[f]
 have ql:ON f volume:=by rw[T8];exact (CC c hX JT).sub (CC c hX U)
 have K6:Nj (𝓕 f):=
  IT s7 v9 ql
 let M:G:= ∑n∈Icc X (4*X), |c n/(n:G)|;have hM_nonneg:0<=M:=e6 fun _ _=>r5 _
 have gR: ∀t:G,‖AN c X t‖ <=M:=by
  intro t
  calc
    ‖AN c X t‖
        <=∑n∈Icc X (4*X),
            ‖((c n/(n:G):G):Z)*
              OS (-(t:Z)*OR*(log (n:G):Z))‖ :=f0 _ _
    _=M:=by
      refine a0 rfl fun n _=>?_
      have bC: -(t:Z)*OR*(log (n:G):Z)=
          ((-(t*log (n:G)):G):Z)*OR:=by push_cast;ring
      rw[d0,bC,Gv,e3,Gl,
        c4]
 let Ot:G:=max (2*M) ((2/(2*π*JT)+2/(2*π*U))*M);have hC_nonneg:0<=Ot:=a6 (by positivity) (b2 _ _)
 have L7: ∀ξ:G,‖𝓕 f ξ‖ ^2<=
    (OT (-1:G) 1).indicator (fun _=>Ot^2) ξ+
    (OT (-1:G) 1)ᶜ.indicator (fun x=>Ot^2*x^(-2:G)) ξ:=by
  intro ξ;have yp:=Cq c hX Jf Js ξ;by_cases Ko:ξ∈OT (-1:G) 1
  · rw[JE Ko,Iz (by simp[Ko]),add_zero]
    have O: ‖𝓕 f ξ‖ <=Ot:=by
      rw[yp,d0]
      calc
        ‖AY JT (2*π*ξ)-AY U (2*π*ξ)‖ *
            ‖AN c X (2*π*ξ)‖
            <=2*M:=b1 (DT Jf Js) (gR _)
              (d2 _) (by norm_num)
        _<=Ot:=b2 _ _
    nlinarith[d2 (𝓕 f ξ)]
  · rw[Iz Ko,JE Ko,s1]
    have NU:ξ≠0:=by
      intro h0;subst h0;exact Ko ⟨by norm_num,by norm_num⟩
    have pV:2*π*ξ≠0:=
      p2 (p2 A1 HG) NU
    have sh: |2*π*ξ| =2*π* |ξ| :=by
      rw[s8,b9 (by positivity)]
    have O: ‖𝓕 f ξ‖ <=Ot/ |ξ| :=by
      rw[yp,d0]
      have hk: ‖AY JT (2*π*ξ)-AY U (2*π*ξ)‖ <=
          (2/(2*π*JT)+2/(2*π*U))/ |ξ| :=by
        calc
          ‖AY JT (2*π*ξ)-AY U (2*π*ξ)‖
              <=‖AY JT (2*π*ξ)‖ +
                ‖AY U (2*π*ξ)‖ :=g8 _ _
          _<=2/(|2*π*ξ| *JT)+2/(|2*π*ξ| *U):=
            e1 (CZ Jf pV)
              (CZ Js pV)
          _=(2/(2*π*JT)+2/(2*π*U))/ |ξ| :=by rw[sh];ring
      calc
        ‖AY JT (2*π*ξ)-AY U (2*π*ξ)‖ *
            ‖AN c X (2*π*ξ)‖
            <=((2/(2*π*JT)+2/(2*π*U))/ |ξ|)*M:=
              b1 hk (gR _) (d2 _) (by positivity)
        _=((2/(2*π*JT)+2/(2*π*U))*M)/ |ξ| :=by ring
        _<=Ot/ |ξ| :=b3 (b4 _ _) (r5 _)
    have hsq: ‖𝓕 f ξ‖ ^2<=(Ot/ |ξ|)^2:=by exact OH (d2 _) O 2
    have O4:(Ot/ |ξ|)^2=Ot^2*ξ^(-2:G):=by
      rw[w7,o5]
      have:ξ^(-2:G)=(ξ^2)⁻¹:=by
        rw[show (-2:G)=((-2:ℤ):G) by norm_num,y8,zpow_neg,
          zpow_two,sq]
      rw[this,i7]
    linarith
 have lk:ON
    (fun ξ:G=>(OT (-1:G) 1).indicator (fun _=>Ot^2) ξ+
      (OT (-1:G) 1)ᶜ.indicator (fun x=>Ot^2*x^(-2:G)) ξ) volume:=by
  refine Integrable.add ?_ ?_
  · rw[m5 measurableSet_Icc]
    exact n2 (by simp)
  · rw[m5 measurableSet_Icc.compl]
    have sa:(OT (-1:G) 1)ᶜ=Set.Iio (-1:G)∪OW (1:G):=by
      ext x
      simp only[Set.mem_compl_iff,Set.mem_Icc,Iv,Set.mem_Iio,JD,
        not_and_or,not_le]
    rw[sa]
    refine IntegrableOn.union ?_ ?_
    · have I5:OJ (fun x:G=>Ot^2*x^(-2:G)) (OW (1:G)) volume:=
        (w6 (by norm_num:(-2:G)< -1) n3).const_mul (Ot^2)
      have hneg:=I5.comp_neg
      rw[Set.neg_Ioi] at hneg
      refine hneg.congr_fun (fun x _=>?_) measurableSet_Iio
      have nq:(-x)^(-2:G)=x^(-2:G):=by
        rw[show (-2:G)=((-2:ℤ):G) by norm_num,y8,y8,
          zpow_neg,zpow_neg,zpow_two,zpow_two]
        ring
      dsimp only
      rw[nq]
    · exact (w6 (by norm_num:(-2:G)< -1) n3).const_mul (Ot^2)
 have or:ON (fun ξ:G=>‖𝓕 f ξ‖ ^2) volume:=
  Integrable.mono' lk (by fun_prop) (s4 _ fun ξ=>by
    rw[norm_of_nonneg (a8 _)]
    exact L7 ξ)
 exact (k3 K6.aestronglyMeasurable).mpr or
theorem FB (c:ℕ->G) (X:ℕ) (JT U:G) (hX:4<=X) (Jf:0< JT) (Js:0< U): ∫u in log (X:G)..Real.log (2*(X:G)), (AZ c X JT (exp u)-AZ c X U (exp u))^2<= (1/(2*π))* ∫t:G,‖((OS ((t:Z)*OR*(JT:Z))-1)/((t:Z)*OR*(JT:Z))- (OS ((t:Z)*OR*(U:Z))-1)/((t:Z)*OR*(U:Z)))* AN c X t‖ ^2:=by
 have Q5:1<=X:=by omega
 let f:G->Z:=fun u=>((AZ c X JT (exp u)-AZ c X U (exp u):G):Z)
 have T8:f=(fun u:G=>((AZ c X JT (exp u):G):Z))-
    (fun u:G=>((AZ c X U (exp u):G):Z)):=by ext u;simp[f]
 have ql:ON f volume:=by rw[T8];exact (CC c Q5 JT).sub (CC c Q5 U)
 have uM:MemLp f 2 volume:=by rw[T8];exact (CY c Q5 JT).sub (CY c Q5 U)
 have pJ:MemLp (𝓕 f) 2 volume:=DR c Q5 Jf Js
 have pn: ∫u:G,‖f u‖ ^2= ∫ξ:G,‖𝓕 f ξ‖ ^2:=
  FH ql uM pJ
 have D3:log (X:G)<=log (2*(X:G)):=by
  apply a7 (by positivity)
  linarith[show (0:G)<(X:G) by positivity]
 have fp: ∀u:G,‖f u‖ ^2=(AZ c X JT (exp u)-AZ c X U (exp u))^2:=by intro u;simp only[f,Gl,c4,o5]
 have iH:ON (fun u:G=>‖f u‖ ^2) volume:=
  (k3 uM.aestronglyMeasurable).mp uM
 have mR: ∫u in log (X:G)..Real.log (2*(X:G)),
    (AZ c X JT (exp u)-AZ c X U (exp u))^2<=
    ∫u:G,‖f u‖ ^2:=by rw[Gq D3];simp_rw[<- fp];exact setIntegral_le_integral iH (s4 _ fun u=>a8 _)
 have my: ∫ξ:G,‖𝓕 f ξ‖ ^2=
    (1/(2*π))*
      ∫t:G,‖(AY JT t-AY U t)*AN c X t‖ ^2:=by
  have lv:(fun ξ:G=>‖𝓕 f ξ‖ ^2)=
      fun ξ:G=>‖(AY JT (2*π*ξ)-AY U (2*π*ξ))*
        AN c X (2*π*ξ)‖ ^2:=by ext ξ;rw[Cq c Q5 Jf Js ξ]
  rw[lv]
  have gB:=Measure.integral_comp_mul_left
    (fun t:G=>‖(AY JT t-AY U t)*AN c X t‖ ^2)
    (2*π)
  rw[gB,r8,b9 (by positivity:0<(2*π)⁻¹),i3]
 calc
   ∫u in log (X:G)..Real.log (2*(X:G)),
       (AZ c X JT (exp u)-AZ c X U (exp u))^2
       <=∫u:G,‖f u‖ ^2:=mR
   _= ∫ξ:G,‖𝓕 f ξ‖ ^2:=pn
   _=(1/(2*π))*
         ∫t:G,‖(AY JT t-AY U t)*AN c X t‖ ^2:=my
def Cp (c:ℕ->G) (X:ℕ): Nj (AN c X):=by unfold AN;fun_prop
def DQ (δ t:G): AY δ (-t)=starRingEnd Z (AY δ t):=by
 simp only[AY,map_div₀,map_sub,map_one,p7,HK,
  Hx,<-Hk]
 congr 1
 · congr 1
   congr 1
   push_cast
   ring
 · push_cast
   ring
def FA (c:ℕ->G) (X:ℕ) (t:G): AN c X (-t)=starRingEnd Z (AN c X t):=by
 simp only[AN,u2,p7,HK,<-Hk,
  map_neg,Hx]
 refine a0 rfl fun n _=>?_;congr 2;push_cast;ring
def Ez (c:ℕ->G) (X:ℕ) (JT U t:G): ‖(AY JT (-t)-AY U (-t))*AN c X (-t)‖ ^2= ‖(AY JT t-AY U t)*AN c X t‖ ^2:=by
 rw[DQ,DQ,FA,<-map_sub,<-p7,
  IM]
def Ey {g:G->G} (lE: ∀t:G,g (-t)=g t): ∫t:G,g t=2* ∫t in OW (0:G),g t:=by
 have W4:(fun t:G=>g t)=fun t:G=>g |t| :=by
  ext t;rcases x3 0 t with ht | ht
  · rw[c1 ht]
  · rw[abs_of_neg ht,lE]
 nth_rw 1 [W4];rw[_root_.integral_comp_abs]
def Ex (c:ℕ->G) {X:ℕ} (hX:4<=X) (dl: ∀n,0<=c n) (cc: ∀n,c n<=1) (t:G): ‖AN c X t‖ <=4:=by
 have D7:(0:G)<(X:G):=by positivity
 calc
   ‖AN c X t‖
       <=∑n∈Icc X (4*X),
           ‖((c n/(n:G):G):Z)*
             OS (-(t:Z)*OR*(log (n:G):Z))‖ :=f0 _ _
   _<=∑_n∈Icc X (4*X), (1/(X:G)):=by
     refine a2 fun n T=>?_
     have bC: -(t:Z)*OR*(log (n:G):Z)=
         ((-(t*log (n:G)):G):Z)*OR:=by push_cast;ring
     rw[d0,bC,Gv,e3,Gl,
       c4]
     have th:(X:G)<=(n:G):=Nat.cast_le.mpr (d5.mp T).1;rw[c1 (f9 (dl n) (by positivity))]
     exact Nz r6 (cc n) D7 th
   _=((Icc X (4*X)).card:G)*(1/(X:G)):=by rw[e2,c5]
   _<=(4*(X:G))*(1/(X:G)):=by
     have N1:((Icc X (4*X)).card:G)<=4*(X:G):=by
       rw[Hh];have:4*X+1-X<=4*X:=by omega
       exact_mod_cast this
     gcongr
   _=4:=by field_simp[D7.ne']
def Ew (c:ℕ->G) {X:ℕ} (hX:4<=X) (dl: ∀n,0<=c n) (cc: ∀n,c n<=1): ∑n∈Icc X (4*X), (c n/(n:G))^2<=4/(X:G):=by
 have D7:(0:G)<(X:G):=by positivity
 calc
   ∑n∈Icc X (4*X), (c n/(n:G))^2
       <=∑_n∈Icc X (4*X), (1/(X:G))^2:=by
     refine a2 fun n T=>?_;have th:(X:G)<=(n:G):=Nat.cast_le.mpr (d5.mp T).1
     exact OH (f9 (dl n) (by positivity))
       (Nz r6 (cc n) D7 th) 2
   _=((Icc X (4*X)).card:G)*(1/(X:G))^2:=by rw[e2,c5]
   _<=(4*(X:G))*(1/(X:G))^2:=by
     have N1:((Icc X (4*X)).card:G)<=4*(X:G):=by
       rw[Hh];have:4*X+1-X<=4*X:=by omega
       exact_mod_cast this
     gcongr
   _=4/(X:G):=by field_simp[D7.ne']
def Ev {C2:G} (ci:0< C2) (fI: ∀(Oy:G) (N:ℕ) (a:ℕ->Z),0< Oy->1<=N-> ∫t in (-Oy)..Oy,‖∑n∈Icc 1 N,a n* OS (-(t:Z)*OR*(log (n:G):Z))‖ ^2<= C2*(Oy+(N:G))* ∑n∈Icc 1 N,‖a n‖ ^2) (c:ℕ->G) {X:ℕ} (hX:4<=X) (dl: ∀n,0<=c n) (cc: ∀n,c n<=1) {Oy:G} (hT:0< Oy): ∫t in (-Oy)..Oy,‖AN c X t‖ ^2<=C2*(Oy+4*(X:G))*(4/(X:G)):=by
 let a:ℕ->Z:=fun n=>if X<=n then ((c n/(n:G):G):Z) else 0
 have ub: ∀t:G,AN c X t=
    ∑n∈Icc 1 (4*X),a n*
      OS (-(t:Z)*OR*(log (n:G):Z)):=by
  intro t;unfold AN
  have C9:Icc X (4*X)⊆Icc 1 (4*X):=
    t9 (by omega) u8
  rw[<- n0 C9]
  · refine a0 rfl fun n T=>?_
    simp[a,(d5.mp T).1]
  · intro n T hnot
    have hlt: ¬X<=n:=by intro hle;exact hnot (d5.mpr ⟨hle,(d5.mp T).2⟩)
    simp[a,hlt]
 have bf: ∑n∈Icc 1 (4*X), ‖a n‖ ^2<=4/(X:G):=by
  have C9:Icc X (4*X)⊆Icc 1 (4*X):=
    t9 (by omega) u8
  rw[<- n0 C9]
  · calc
      ∑n∈Icc X (4*X), ‖a n‖ ^2
          = ∑n∈Icc X (4*X), (c n/(n:G))^2:=by refine a0 rfl fun n T=>?_;simp[a,(d5.mp T).1,c1 (dl n)]
      _<=4/(X:G):=Ew c hX dl cc
  · intro n T hnot
    have hlt: ¬X<=n:=by intro hle;exact hnot (d5.mpr ⟨hle,(d5.mp T).2⟩)
    simp[a,hlt]
 have hN:1<=4*X:=by omega
 have O5:=fI Oy (4*X) a hT hN;simp_rw[<- ub] at O5;refine O5.trans ?_;have E8:((4*X:ℕ):G)=4*(X:G):=by push_cast;ring
 rw[E8];gcongr
def Eu {R:G} (hT:0< R): OW R= ⋃k:ℕ,OX ((2:G)^k*R) ((2:G)^(k+1)*R):=by
 ext t;simp only[JD,ID,Set.mem_Ioc];constructor
 · intro ht
   have cy:1< t/R:=(one_lt_div hT).mpr ht
   obtain ⟨k,hk⟩ :=y3 (log (t/R)/log 2)
   have xZ:t/R<(2:G)^k:=by
    have ut:0< log 2:=j1 (by norm_num)
    have O:log (t/R)<(k:G)*log 2:=(OC ut).mp hk;rw[<- f4] at O;exact (o0 (by positivity) (by positivity)).mp O
   have cV: ∃m:ℕ,t<=(2:G)^(m+1)*R:=by
    refine ⟨k,?_⟩;have:t<(2:G)^k*R:=(OC hT).mp xZ
    have:(2:G)^k*R<=(2:G)^(k+1)*R:=by
      rw[k9];nlinarith[j9 (by norm_num:(0:G)< 2) k]
    linarith
   have ae:t<=(2:G)^(Nat.find cV+1)*R:=Nat.find_spec cV
   generalize hm:Nat.find cV=m at ae⊢
   refine ⟨m,?_,ae⟩
   cases m with
   | zero=>simpa using ht
   | succ m'=>
    have hlt: ¬(t<=(2:G)^(m'+1)*R):=
      Nat.find_min cV (hm.symm▸In m')
    exact z1 hlt
 · rintro ⟨k,O,_⟩
   have O4:(1:G)<=(2:G)^k:=OG (by norm_num)
   nlinarith
def Et {R:G} (hT:0< R): Pairwise (Function.onFun Disjoint fun k:ℕ=> OX ((2:G)^k*R) ((2:G)^(k+1)*R)):=by
 intro i j ba;wlog hlt:i< j generalizing i j
 · exact (this ba.symm (lt_of_le_of_ne (not_lt.mp hlt) ba.symm)).symm
 rw[Function.onFun,HI];intro t yh htj
 have O4:(2:G)^(i+1)<=(2:G)^j:=
  OI (by norm_num) (HJ hlt)
 have:(2:G)^(i+1)*R<=(2:G)^j*R:=by nlinarith
 linarith[yh.2,htj.1]
theorem Es {C2:G} (ci:0< C2) (fI: ∀(Oy:G) (N:ℕ) (a:ℕ->Z),0< Oy->1<=N-> ∫t in (-Oy)..Oy,‖∑n∈Icc 1 N,a n* OS (-(t:Z)*OR*(log (n:G):Z))‖ ^2<= C2*(Oy+(N:G))* ∑n∈Icc 1 N,‖a n‖ ^2) (c:ℕ->G) (X:ℕ) (JT U C R:G) (hX:4<=X) (Jf:0< JT) (Jv:JT<=U) (_hδ₂:U<=1/2) (Jg:0< C) (hT:C<=R) (dl: ∀n,0<=c n) (cc: ∀n,c n<=1): ∫u in log (X:G)..Real.log (2*(X:G)), (AZ c X JT (exp u)-AZ c X U (exp u))^2<= 4*(C^3*U^2)+ 4*(∫t in C..R,‖AN c X t‖ ^2)+ 256*C2*(1/(R*JT^2*(X:G))+1/(R*JT)^2):=by
 have Q5:1<=X:=by omega
 have Ji:0< U:=a1 Jf Jv;have cg:0< R:=a1 Jg hT;have D7:(0:G)<(X:G):=by positivity
 let g:G->G:=fun t=>‖(AY JT t-AY U t)*AN c X t‖ ^2;have iL: ∀t:G,0<=g t:=fun _=>a8 _
 have hg_int:ON g volume:=by
  let f:G->Z:=fun u=>((AZ c X JT (exp u)-AZ c X U (exp u):G):Z)
  have T8:f=(fun u:G=>((AZ c X JT (exp u):G):Z))-
      (fun u:G=>((AZ c X U (exp u):G):Z)):=by ext u;simp[f]
  have ql:ON f volume:=by rw[T8];exact (CC c Q5 JT).sub (CC c Q5 U)
  have pJ:=DR c Q5 Jf Ji
  have K6:Nj (𝓕 f):=
    IT s7 v9 ql
  have hsq:ON (fun ξ:G=>‖𝓕 f ξ‖ ^2) volume:=
    (k3 K6.aestronglyMeasurable).mp pJ
  have lv:(fun ξ:G=>‖𝓕 f ξ‖ ^2)=fun ξ:G=>g (2*π*ξ):=by ext ξ;simp only[g,f,Cq c Q5 Jf Ji ξ]
  rw[lv] at hsq;have P4:=hsq.comp_mul_left' (show (2*π)⁻¹≠0 by positivity)
  refine P4.congr (s4 _ fun t=>?_);have dD:2*π≠0:=by positivity
  dsimp only;rw[mul_inv_cancel_left₀ dD]
 have ig: ∫u in log (X:G)..Real.log (2*(X:G)),
    (AZ c X JT (exp u)-AZ c X U (exp u))^2<=
    (1/π)* ∫t in OW (0:G),g t:=by
  have O:=FB c X JT U hX Jf Ji
  have o: ∫t:G,g t=2* ∫t in OW (0:G),g t:=
    Ey (Ez c X JT U)
  calc
    ∫u in log (X:G)..Real.log (2*(X:G)),
        (AZ c X JT (exp u)-AZ c X U (exp u))^2
        <=(1/(2*π))* ∫t:G,g t:=O
    _=(1/π)* ∫t in OW (0:G),g t:=by rw[o];field_simp[HG]
 have C6: ∫t in OW (0:G),g t=
    (∫t in OX 0 C,g t)+
    (∫t in OX C R,g t)+
    (∫t in OW R,g t):=by
  have ty:OW (0:G)=OX 0 C∪OW C:=
    (IN Jg.le).symm
  have nw:Disjoint (OX (0:G) C) (OW C):=It
  have tx:OW C=OX C R∪OW R:=
    (IN hT).symm
  have rW:Disjoint (OX C R) (OW R):=It
  rw[ty,n9 nw j4 hg_int.integrableOn hg_int.integrableOn,
    tx,n9 rW j4 hg_int.integrableOn hg_int.integrableOn,
    add_assoc]
 have J1: ∫t in OX 0 C,g t<=16/3*(C^3*U^2):=by
  have K5: ∫t in OX 0 C,g t<=∫t in OX 0 C,(16*U^2*t^2):=by
    refine e4 hg_int.integrableOn ?_ k4 fun t ht=>?_
    · exact (Hb (by fun_prop))
    · have hD: ‖AN c X t‖ <=4:=Ex c hX dl cc t
      have hK: ‖AY JT t-AY U t‖ <=t*U:=by simpa[b9 ht.1] using FF Jf Jv (t:=t)
      have Q2: ‖(AY JT t-AY U t)*AN c X t‖ <=
          (t*U)*4:=by rw[d0];exact b1 hK hD (d2 _) (i4 ht.1.le Ji.le)
      have hsq:=OH (d2 _) Q2 2
      calc
        g t<=((t*U)*4)^2:=hsq
        _=16*U^2*t^2:=by ring
  have qq: ∫t in OX 0 C,(16*U^2*t^2)=16/3*(C^3*U^2):=by
    rw[<- Gq Jg.le,Gu,
      integral_pow]
    ring
  linarith
 have hmed: ∫t in OX C R,g t<=4* ∫t in C..R,‖AN c X t‖ ^2:=by
  rw[Gq hT,<-d9];refine e4 hg_int.integrableOn ?_ k4 fun t _=>?_
  · exact (Hb (e8.mul ((Cp c X).norm.pow 2)))
  · have hK: ‖AY JT t-AY U t‖ <=2:=
      DT Jf Ji
    have hsq: ‖AY JT t-AY U t‖ ^2<=4:=by nlinarith[d2 (AY JT t-AY U t)]
    simp only[g,d0,m8]
    exact Om hsq (a8 _)
 have hlarge: ∫t in OW R,g t<=
    C2*(256/(R*JT^2*(X:G))+1024/3/(R*JT)^2):=by
  let S:ℕ->Set G:=fun k=>OX ((2:G)^k*R) ((2:G)^(k+1)*R);have gG: ∀k,OL (S k):=fun _=>k4;have pg:Pairwise (Function.onFun Disjoint S):=Et cg;have er:OW R= ⋃k:ℕ,S k:=Eu cg
  have jM: ∫t in OW R,g t= ∑' k:ℕ,∫t in S k,g t:=by
    rw[er];exact integral_iUnion gG pg (by rw[<- er];exact hg_int.integrableOn)
  have O0: ∀k:ℕ,∫t in S k,g t<=
      C2*(128/(R*JT^2*(X:G)))*((1/2:G)^k)+
      C2*(256/(R*JT)^2)*((1/4:G)^k):=by
    intro k;let Tk:G:=(2:G)^k*R;let nn:G:=(2:G)^(k+1)*R;have pd:0< Tk:=by positivity
    have mq:0< nn:=by positivity
    have hTk_le:Tk<=nn:=by
      simp only[Tk,nn,k9];nlinarith[j9 (by norm_num:(0:G)< 2) k]
    have M4: ∫t in S k,g t<=
        (16/(Tk*JT)^2)* ∫t in S k,‖AN c X t‖ ^2:=by
      rw[<- d9];refine e4 hg_int.integrableOn ?_ k4 fun t ht=>?_
      · exact (Hb (e8.mul ((Cp c X).norm.pow 2)))
      · have K7:0< t:=A4 pd ht.1
        have hK: ‖AY JT t-AY U t‖ <=4/(Tk*JT):=by
          calc
            ‖AY JT t-AY U t‖
                <=4/(|t| *JT):=FE Jf Jv K7.ne'
            _=4/(t*JT):=by rw[b9 K7]
            _<=4/(Tk*JT):=by gcongr;exact ht.1.le
        have xG: ‖AY JT t-AY U t‖ ^2<=16/(Tk*JT)^2:=by
          have:=OH (d2 _) hK 2;linarith[show (4/(Tk*JT))^2=16/(Tk*JT)^2 by ring]
        dsimp only[g]
        rw[d0,m8]
        exact Om xG (a8 _)
    have jY: ∫t in S k,‖AN c X t‖ ^2<=
        ∫t in (-nn)..nn,‖AN c X t‖ ^2:=by
      rw[Gq (by linarith: -nn<=nn)]
      refine l6 (Hb ((Cp c X).norm.pow 2))
        (s4 _ fun _=>a8 _) (Eventually.of_forall fun t ht=>⟨by linarith[ht.1],ht.2⟩)
    have qN: ∫t in (-nn)..nn,‖AN c X t‖ ^2<=
        C2*(nn+4*(X:G))*(4/(X:G)):=
      Ev ci fI c hX dl cc mq
    have lN: ∫t in S k,g t<=
        (16/(Tk*JT)^2)*(C2*(nn+4*(X:G))*(4/(X:G))):=
      M4.trans (Ou (jY.trans qN) (by positivity))
    have halg:(16/(Tk*JT)^2)*(C2*(nn+4*(X:G))*(4/(X:G)))=
        C2*(128/(R*JT^2*(X:G)))*((1/2:G)^k)+
        C2*(256/(R*JT)^2)*((1/4:G)^k):=by
      have xZ:(2:G)^k≠0:=g0 k A1
      have zR:(4:G)^k=((2:G)^k)^2:=by
        rw[show (4:G)=2^2 by norm_num,<-y9,f3,y9]
      simp only[Tk,nn,k9,i3,inv_pow,zR];field_simp[xZ,cg.ne',Jf.ne',D7.ne'];ring
    linarith
  have bJ:Summable (fun k:ℕ=>
      C2*(128/(R*JT^2*(X:G)))*((1/2:G)^k)):=
    (w3 (by norm_num) (by norm_num)).mul_left _
  have aH:Summable (fun k:ℕ=>
      C2*(256/(R*JT)^2)*((1/4:G)^k)):=
    (w3 (by norm_num) (by norm_num)).mul_left _
  have dn:Summable (fun k:ℕ=>∫t in S k,g t):=
    Summable.of_nonneg_of_le
      (fun k=>A7 k4 fun _ _=>iL _)
      O0 (bJ.add aH)
  rw[jM]
  calc
    ∑' k:ℕ,∫t in S k,g t
        <=∑' k:ℕ,(C2*(128/(R*JT^2*(X:G)))*((1/2:G)^k)+
            C2*(256/(R*JT)^2)*((1/4:G)^k)):=
      dn.tsum_le_tsum O0 (bJ.add aH)
    _=(∑' k:ℕ,C2*(128/(R*JT^2*(X:G)))*((1/2:G)^k))+
        (∑' k:ℕ,C2*(256/(R*JT)^2)*((1/4:G)^k)):=
      bJ.tsum_add aH
    _=C2*(128/(R*JT^2*(X:G)))*(1-1/2)⁻¹+
        C2*(256/(R*JT)^2)*(1-1/4)⁻¹:=by
      rw[tsum_mul_left,tsum_mul_left,
        y1 (by norm_num) (by norm_num),
        y1 (by norm_num) (by norm_num)]
    _=C2*(256/(R*JT^2*(X:G))+1024/3/(R*JT)^2):=by ring
 have wD:(3:G)< π:=Real.pi_gt_three;have aq:0< π:=HH
 have hmed_nonneg:0<=∫t in C..R,‖AN c X t‖ ^2:=
  Gr hT fun _ _=>a8 _
 have Q7:(1/π)*(16/3*(C^3*U^2))<=4*(C^3*U^2):=by
  have bf:(1/π)*(16/3)<=4:=by rw[i3,t6,OA aq];linarith
  have I5:0<=C^3*U^2:=by positivity
  nlinarith
 have Y6:(1/π)*(4* ∫t in C..R,‖AN c X t‖ ^2)<=
    4* ∫t in C..R,‖AN c X t‖ ^2:=by
  have hpi_ge1:1/π<=1:=by rw[i6 aq];linarith
  nlinarith
 have hterm3:(1/π)*
    (C2*(256/(R*JT^2*(X:G))+1024/3/(R*JT)^2))<=
    256*C2*(1/(R*JT^2*(X:G))+1/(R*JT)^2):=by
  have ha:(1/π)*256<=256:=by
    have:1/π<=1:=by rw[i6 aq];linarith
    nlinarith
  have hb:(1/π)*(1024/3)<=256:=by rw[i3,t6,OA aq];linarith
  have hA_nonneg:0<=C2/(R*JT^2*(X:G)):=by positivity
  have hB_nonneg:0<=C2/(R*JT)^2:=by positivity
  have hL:(1/π)*
      (C2*(256/(R*JT^2*(X:G))+1024/3/(R*JT)^2))=
      ((1/π)*256)*(C2/(R*JT^2*(X:G)))+
      ((1/π)*(1024/3))*(C2/(R*JT)^2):=by ring
  have hR:256*C2*(1/(R*JT^2*(X:G))+1/(R*JT)^2)=
      256*(C2/(R*JT^2*(X:G)))+
      256*(C2/(R*JT)^2):=by ring
  rw[hL,hR];nlinarith
 calc
   ∫u in log (X:G)..Real.log (2*(X:G)),
       (AZ c X JT (exp u)-AZ c X U (exp u))^2
       <=(1/π)* ∫t in OW (0:G),g t:=ig
   _=(1/π)*(∫t in OX 0 C,g t)+
       (1/π)*(∫t in OX C R,g t)+
       (1/π)*(∫t in OW R,g t):=by rw[C6];ring
   _<=(1/π)*(16/3*(C^3*U^2))+
       (1/π)*(4* ∫t in C..R,‖AN c X t‖ ^2)+
       (1/π)*(C2*(256/(R*JT^2*(X:G))+
         1024/3/(R*JT)^2)):=by gcongr
   _<=4*(C^3*U^2)+
       4*(∫t in C..R,‖AN c X t‖ ^2)+
       256*C2*(1/(R*JT^2*(X:G))+1/(R*JT)^2):=by linarith
theorem Er (c:ℕ->G) (X:ℕ) (JT U Oa μ:G) (S:OQ ℕ) (hX:1<=X) (NB:0< μ) (hS:S⊆Ico X (2*X)) (hV: ∫u in log (X:G)..Real.log (2*(X:G)), (AZ c X JT (exp u)-AZ c X U (exp u))^2<=Oa) (xq: ∀n∈S,∀u∈OY (log (n:G)) (log ((n:G)+1)), AZ c X JT (exp u)=0/\μ<=AZ c X U (exp u)): (S.card:G)<=(2*(X:G))*Oa/μ^2:=by
 have D7:(0:G)<(X:G):=by positivity
 let f:G->G:=fun u=>(AZ c X JT (exp u)-AZ c X U (exp u))^2
 have lz:ON f volume:=by
  let fc:G->Z:=fun u=>((AZ c X JT (exp u)-AZ c X U (exp u):G):Z)
  have rM:fc=(fun u:G=>((AZ c X JT (exp u):G):Z))-
      (fun u:G=>((AZ c X U (exp u):G):Z)):=by ext u;simp[fc]
  have xk:MemLp fc 2 volume:=by rw[rM];exact (CY c hX JT).sub (CY c hX U)
  have hsq:=(k3 xk.aestronglyMeasurable).mp xk;refine hsq.congr (s4 _ fun u=>?_);simp only[f,fc,Gl,c4,o5]
 have D3:log (X:G)<=log (2*(X:G)):=by apply a7 D7;linarith
 let Os:ℕ->Set G:=fun n=>OY (log (n:G)) (log ((n:G)+1))
 have At:(S:Set ℕ).PairwiseDisjoint Os:=by
  intro m hm n T kB;wlog hlt:m< n generalizing m n
  · exact (this T hm kB.symm (lt_of_le_of_ne (not_lt.mp hlt) kB.symm)).symm
  rw[Function.onFun,HI];intro u hum hun;have jB:(m:G)+1<=(n:G):=by exact_mod_cast HJ hlt
  have hlog_mn:log ((m:G)+1)<=log (n:G):=
    a7 (by positivity) jB
  linarith[hum.2,hun.1]
 have C9:(⋃n∈S,Os n)⊆OY (log (X:G)) (log (2*(X:G))):=by
  intro u hu;simp only[ID] at hu;rcases hu with ⟨n,qa,ty,tx⟩;have uj:=k0.mp (hS qa)
  have zr:log (X:G)<=log (n:G):=
    a7 D7 (Nat.cast_le.mpr uj.1)
  have wO:(n:G)+1<=2*(X:G):=by have:n+1<=2*X:=HJ uj.2;exact_mod_cast this
  have ky:log ((n:G)+1)<=log (2*(X:G)):=
    a7 (by positivity) wO
  exact ⟨a6 zr ty,a1 tx ky⟩
 have J6: ∀n∈S,μ^2/(2*(X:G))<=∫u in Os n,f u:=by
  intro n qa;have uj:=k0.mp (hS qa);have bR:(0:G)<(n:G):=by have:1<=n:=a6 hX uj.1;positivity
  have bW:1/(2*(X:G))<=log ((n:G)+1)-log (n:G):=by
    have O:1-(((n:G)+1)/(n:G))⁻¹<=log (((n:G)+1)/(n:G)):=
      one_sub_inv_le_log_of_pos (by positivity)
    rw[o1 (by positivity) bR.ne'] at O
    have o:1-(((n:G)+1)/(n:G))⁻¹=1/((n:G)+1):=by
      field_simp[bR.ne',(show (n:G)+1≠0 by positivity)]
      ring
    have h3:(n:G)+1<=2*(X:G):=by have:n+1<=2*X:=HJ uj.2;exact_mod_cast this
    have h4:1/(2*(X:G))<=1/((n:G)+1):=
      b0 (by positivity) h3
    linarith
  have ju:log (n:G)<=log ((n:G)+1):=
    a7 bR (by linarith)
  have cY: ∫_u in Os n,(μ^2)=μ^2*(log ((n:G)+1)-log (n:G)):=by
    rw[p3,<-Gq ju,
      HT,r8,f3]
  have K5: ∫_u in Os n,(μ^2)<=∫u in Os n,f u:=by
    refine e4 (n2 (by simp[Os])) lz.integrableOn
      k5 fun u hu=>?_
    rcases xq n qa u hu with ⟨h0,hge⟩;simp only[f,h0,z9,neg_sq];exact OH NB.le hge 2
  have F5:μ^2/(2*(X:G))<=μ^2*(log ((n:G)+1)-log (n:G)):=by rw[div_eq_mul_one_div];exact Ou bW (a8 μ)
  linarith
 have S3:(S.card:G)*(μ^2/(2*(X:G)))<=Oa:=by
  calc
    (S.card:G)*(μ^2/(2*(X:G)))
        = ∑_n∈S,(μ^2/(2*(X:G))):=by rw[e2,c5]
    _<=∑n∈S,∫u in Os n,f u:=a2 J6
    _= ∫u in (⋃n∈S,Os n),f u:=
      (n7 S (fun _ _=>k5) At
        (fun _ _=>lz.integrableOn)).symm
    _<=∫u in OY (log (X:G)) (log (2*(X:G))),f u:=
      l6 lz.integrableOn (s4 _ fun _=>a8 _)
        (Eventually.of_forall C9)
    _= ∫u in log (X:G)..Real.log (2*(X:G)),f u:=by rw[p3,<-Gq D3]
    _<=Oa:=hV
 have Ns:0< μ^2:=i8 NB;rw[OD Ns];have h2X:0< 2*(X:G):=by positivity
 have F5:=Om S3 h2X.le;have hlhs:(S.card:G)*(μ^2/(2*(X:G)))*(2*(X:G))=(S.card:G)*μ^2:=by field_simp[h2X.ne']
 linarith
end Erdos1201.Ws54
namespace Erdos1201.Ws54
structure AC (X:ℕ) (l V:G) where
 J:ℕ
 hJ:1<=J
 P:B J->ℕ
 Q:B J->ℕ
 α:B J->G
 H:B J->ℕ
 Ab: ∀j,4<=P j
 CE: ∀j,P j< Q j
 Bb: ∀j,(Q j:G)<=(X:G)^(l/8)
 At: ∀(i j:B J),i< j->Q i< P j
 KB: ∀j,0< α j
 KN: ∀j,α j<=V
 Ll: ∀(i j:B J),i< j->α i< α j
 Ah: ∀j,1<=H j
def AC.y {X:ℕ} {l V:G} (L:AC X l V):B L.J:=
 ⟨0,L.hJ⟩
def AC.Ax {X:ℕ} {l V:G} (L:AC X l V):B L.J:=
 ⟨L.J-1,Nat.sub_lt L.hJ n3⟩
noncomputable def AC.AO {X:ℕ} {l V:G} (L:AC X l V)
  (j:B L.J):G:=
 ∑p∈(Ioc (L.P j) (L.Q j)).filter OU,(1:G)/(p:G)
noncomputable def AC.AP {X:ℕ} {l V:G} (L:AC X l V)
  (j:B L.J):G:=
 (L.H j:G)*(log (L.Q j:G)+1)
noncomputable def AC.BN {X:ℕ} {l V:G} (L:AC X l V)
  (j:B L.J) (ye:0< j.1):ℕ:=
 let D:B L.J:= ⟨j.1-1,Gx (HF _ _) j.isLt⟩
 ⌊log (L.P j:G)/log (L.P D:G)⌋₊ +1
noncomputable def AC.AK {X:ℕ} {l V:G} (L:AC X l V)
  (j:B L.J) (ye:0< j.1):ℕ:=
 let D:B L.J:= ⟨j.1-1,Gx (HF _ _) j.isLt⟩
 ⌊log (L.Q j:G)/log (L.P D:G)⌋₊ +1
noncomputable def AC.Av {X:ℕ} {l V:G} (L:AC X l V):ℕ:=
 ⌈log (X:G)/log (L.P L.Ax:G)⌉₊
structure AC.BW {X:ℕ} {l V:G} (L:AC X l V)
  (h:ℕ) (Y C3:G):Prop where
 sz:(L.Q L.y:G)<=(h:G)/C3
 pq:1/(L.P L.y:G)<=Y
 pI:1/(L.H L.y:G)<=Y
 js:
  (L.H L.y:G)^2*(log (L.Q L.y:G)+1)^2*
    (L.P L.y:G)^(-(2*L.α L.y))<=Y
 BR: ∀j:B L.J,0< L.AO j
 fz: ∑j:B L.J,(1/L.AO j)<=Y
 ew: ∑j:B L.J,(1/(L.H j:G)+1/(L.P j:G))<=Y
 nI: ∀(j:B L.J) (ye:0< j.1),
  let D:B L.J:= ⟨j.1-1,Gx (HF _ _) j.isLt⟩
  (L.Q D:G)<=(L.P j:G)^((L.α j-L.α D)/4)
 nH: ∀(j:B L.J) (hj:0< j.1),
  let D:B L.J:= ⟨j.1-1,Gx (HF _ _) j.isLt⟩
  L.BN j hj<=L.H D
 dr: ∀(j:B L.J) (hj:0< j.1),
  let D:B L.J:= ⟨j.1-1,Gx (HF _ _) j.isLt⟩
  (L.AP j)^2*(L.AP D)*
    ((OV (2*L.BN j hj):G))*(L.Q D:G)*
    (L.P j:G)^(-2*(L.α j-L.α D))<=Y/(2:G)^(j.1+1)
 jO:(log (X:G))^((9:G)/10)<=log (L.P L.Ax:G)
 qG:L.Av<=L.H L.Ax
 eH:L.AP L.Ax<=(X:G)^(V/2)
 jX: ∀(j:B L.J) (hj:0< j.1),
  let D:B L.J:= ⟨j.1-1,Gx (HF _ _) j.isLt⟩
  L.AK j hj<=L.H D
 cu: ∀(j:B L.J) (hj:0< j.1),
  let D:B L.J:= ⟨j.1-1,Gx (HF _ _) j.isLt⟩
  log ((L.AK j hj+1:ℕ):G)<=(L.α j-L.α D)*log (L.P D:G)
 cv: ∀(j:B L.J) (hj:0< j.1),
  let D:B L.J:= ⟨j.1-1,Gx (HF _ _) j.isLt⟩
  (L.AP j)^2*(L.AP D)*
    ((L.AK j hj+1:ℕ):G)*(L.Q D:G)^2*
    (L.P j:G)^(-(L.α j-L.α D))<=Y/(2:G)^(j.1+1)
 fC:(L.Q L.Ax:G)<=(X:G)^(V/4)
noncomputable def Ba (X:ℕ) (l:G):OQ ℕ:=
 Ioc ⌊(X:G)^(l/4)⌋₊ ⌊(X:G)^(l/2)⌋₊
noncomputable def CL {X:ℕ} {l V:G} (L:AC X l V):OQ ℕ:=
 (Ba X l).filter fun a=>
  (∀j:B L.J,∃q:ℕ,q.Prime/\L.P j< q/\q<=L.Q j/\q∣a)/\
  (∀q:ℕ,q.Prime->L.P ⟨0,L.hJ⟩ < q->¬(q^2∣a))
noncomputable def Ai (X:ℕ) (l:G) (n:ℕ):G:=
 if n∈Icc X (4*X)/\ ∃a∈Ba X l,a∣n/\(n/a).Prime then 1 else 0
noncomputable def AU {X:ℕ} {l V:G} (L:AC X l V) (n:ℕ):G:=
 if n∈Icc X (4*X)/\ ∃a∈CL L,a∣n/\(n/a).Prime then 1 else 0
noncomputable def Aa {X:ℕ} {l V:G} (L:AC X l V) (n:ℕ):G:=
 Ai X l n-AU L n
theorem Eq (X:ℕ) (l:G) (n:ℕ):0<=Ai X l n:=by unfold Ai;split_ifs<;> norm_num
theorem Ep (X:ℕ) (l:G) (n:ℕ):Ai X l n<=1:=by unfold Ai;split_ifs<;> norm_num
theorem Co {X:ℕ} {l V:G} (L:AC X l V) (n:ℕ): 0<=AU L n:=by unfold AU;split_ifs<;> norm_num
theorem DP {X:ℕ} {l V:G} (L:AC X l V) (n:ℕ): AU L n<=1:=by unfold AU;split_ifs<;> norm_num
theorem DO {X:ℕ} {l V:G} (L:AC X l V) (n:ℕ): AU L n<=Ai X l n:=by
 unfold AU Ai;split_ifs with O o
 · rfl
 · exfalso
   apply o
   refine ⟨O.1,?_⟩
   obtain ⟨a,ha,H7,F⟩ :=O.2
   exact ⟨a,(a3.mp ha).1,H7,F⟩
 · norm_num
 · rfl
theorem CX {X:ℕ} {l V:G} (L:AC X l V) (n:ℕ): 0<=Aa L n:=by unfold Aa;linarith[DO L n]
theorem DN {X:ℕ} {l V:G} (L:AC X l V) (n:ℕ): Aa L n<=1:=by unfold Aa;linarith[Ep X l n,Co L n]
def Cn {X:ℕ} {θ:G} (KV:0< θ) (NR:θ<=1) (hX:4<=(X:G)^θ):4<=(X:G):=by
 by_contra hlt;push Not at hlt;rcases A6 X 0 with rfl | hX0
 · simp[s0 KV.ne'] at hX
   linarith
 · have D8:(1:G)<=(X:G):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hX0
   have O4:(X:G)^θ<=(X:G)^(1:G):=
    Ok D8 NR
   rw[c6] at O4
   linarith
theorem Cl {X:ℕ} {l:G} (Ja:0< l) (Jb:l< 1/4) (hX:4<=(X:G)^(l/2)) {n:ℕ} (T:n∈Icc X (4*X)): (∀a∈Ba X l,a∣n->(n/a).Prime-> ((2*X:ℕ):G)^(1-l)<((n/a:ℕ):G))/\ (∀KJ∈Ba X l,∀Jm∈Ba X l, KJ∣n->Jm∣n->(n/KJ).Prime->(n/Jm).Prime->KJ=Jm):=by
 have fu:(4:G)<=(X:G):=
  Cn (by linarith) (by linarith) hX
 have AG:(0:G)<(X:G):=by linarith
 have D8:(1:G)<=(X:G):=by linarith
 have R0:(X:G)<=(n:G):=by exact_mod_cast (d5.mp T).1
 have aQ:(n:G)<=4*(X:G):=by exact_mod_cast (d5.mp T).2
 have K2: ∀a∈Ba X l,a∣n->
    (X:G)^(1-l/2)<=((n/a:ℕ):G):=by
  intro a ha H7;have P8:=d7.mp ha;have U4:0< a:=HM (by omega)
  have F4:(0:G)<(a:G):=by exact_mod_cast U4
  have N3:(a:G)<=(X:G)^(l/2):=
    (Nat.cast_le.mpr P8.2).trans (Gm (by positivity))
  have E8:((n/a:ℕ):G)=(n:G)/(a:G):=by exact_mod_cast Ht H7 F4.ne'
  rw[E8]
  calc
    (X:G)^(1-l/2)=(X:G)/(X:G)^(l/2):=by rw[k8 AG,c6]
    _<=(n:G)/(a:G):=by
      exact Nz (by linarith) R0 F4 N3
 constructor
 · intro a ha H7 _
   have vT:(2:G)^(1-l)<=2:=by
    calc
      (2:G)^(1-l)<=(2:G)^(1:G):=
        Ok (by norm_num) (by linarith)
      _=2:=c6 2
   have hpow_lt:((2*X:ℕ):G)^(1-l)<(X:G)^(1-l/2):=by
    have F5:((2*X:ℕ):G)^(1-l)=(2:G)^(1-l)*(X:G)^(1-l):=by
      push_cast;exact p1 (by norm_num) AG.le
    rw[F5];have C6:(X:G)^(1-l/2)=(X:G)^(l/2)*(X:G)^(1-l):=by rw[<- c2 AG];congr 1;ring
    rw[C6];have wf:0<(X:G)^(1-l):=a9 AG _;have xY:(2:G)^(1-l)<(X:G)^(l/2):=by linarith
    exact l0 xY wf
   exact hpow_lt.trans_le (K2 a ha H7)
 · intro KJ LK Jm LL KL KM Kn KP
   by_cases dE:n/KJ=n/Jm
   · have O:KJ*(n/KJ)=n:=Gn KL
     have o:Jm*(n/Jm)=n:=Gn KM
     rw[dE] at O
     exact He KP.pos (O.trans o.symm)
   · exfalso
     have lL:Od (n/KJ) (n/Jm):=(HW Kn KP).mpr dE
     have O3:(n/KJ)*(n/Jm)∣n:=
      lL.mul_dvd_of_dvd_of_dvd (HD KL) (HD KM)
     have F3:0< n:=by
      have hX_nat:4<=X:=by exact_mod_cast fu
      have:=(d5.mp T).1;omega
     have O2:(((n/KJ:ℕ):G))*(((n/Jm:ℕ):G))<=(n:G):=by exact_mod_cast IQ F3 O3
     have O:=K2 KJ LK KL
     have o:=K2 Jm LL KM
     have aP:(X:G)^(2-l)<=(((n/KJ:ℕ):G))*(((n/Jm:ℕ):G)):=by
      have F5:(X:G)^(2-l)=(X:G)^(1-l/2)*(X:G)^(1-l/2):=by rw[<- c2 AG];congr 1;ring
      rw[F5];exact b1 O o (by positivity) (by positivity)
     have vi:4*(X:G)<(X:G)^(2-l):=by
      have C6:(X:G)^(2-l)=(X:G)^(1-l)*(X:G):=by rw[<- v2 AG.ne'];congr 1;ring
      rw[C6]
      have xV:(4:G)<(X:G)^(1-l):=by
        have vV:l/2< 1-l:=by linarith
        have BK:(1:G)<(X:G):=by linarith
        have hlt:=w5 BK vV;linarith
      exact l0 xV AG
     linarith
theorem Eo {X:ℕ} {l V:G} (L:AC X l V) (Ja:0< l) (Jb:l< 1/4) (hX:4<=(X:G)^(l/2)) {n:ℕ} (hg:AU L n=1): ∃p:ℕ,p.Prime/\p∣n/\((2*X:ℕ):G)^(1-l)<(p:G):=by
 unfold AU at hg;split_ifs at hg with h
 · obtain ⟨T,a,ha,H7,F⟩ :=h
   have I8:a∈Ba X l:=(a3.mp ha).1
   exact ⟨n/a,F,HD H7,
    (Cl Ja Jb hX T).1 a I8 H7 F⟩
 · norm_num at hg
def En {X a:ℕ} (ha:1<=a): #((Icc X (4*X)).filter fun n=>a∣n/\(n/a).Prime)<= Nat.primeCounting (4*X/a):=by
 have F4:0< a:=by omega
 have N1:
    #((Icc X (4*X)).filter fun n=>a∣n/\(n/a).Prime)<=
      #((Icc 1 (4*X/a)).filter OU):=by
  refine t0 (fun n=>n/a) ?_ ?_
  · intro n T
    simp only[i9,a3,d5] at T⊢
    exact ⟨⟨T.2.2.one_le,IW T.1.2⟩,T.2.2⟩
  · intro Mp Kx Mq Lg I6
    simp only[i9,a3] at Kx Lg
    dsimp only at I6
    have O:a*(Mp/a)=Mp:=Gn Kx.2.1
    have o:a*(Mq/a)=Mq:=Gn Lg.2.1
    rw[I6] at O
    exact O.symm.trans o
 refine N1.trans ?_;rw[Nat.primeCounting,Nat.primeCounting',HU];refine c9 fun p F=>?_;simp only[a3,d5,u1] at F⊢;exact ⟨Ih F.1.2,F.2⟩
theorem DM: ∃F6:G,0< F6/\ ∀{X:ℕ} {l V Y:G} (L:AC X l V), 0< l->l< 1/4->0< Y->Y<=1-> 4<=(X:G)^(l/4)-> (∀j:B L.J,0< L.AO j)-> (∑j:B L.J,(1/L.AO j))<=Y-> 1/(L.P L.y:G)<=Y-> (1/(X:G))* ∑n∈Icc X (4*X),Aa L n<=F6*Y:=by
 obtain ⟨bH,hC_pi,dD⟩ :=Gi;refine ⟨312*bH,by positivity,fun {X l V Y} L Ja Jb JY LD mh BR fy wh=>?_⟩
 have fu:(4:G)<=(X:G):=
  Cn (by linarith) (by linarith) mh
 have av:(16:G)<=(X:G):=by
  have O:(4:G)^(4:G)<=((X:G)^(l/4))^(4:G):=
    e5 (by norm_num) mh (by norm_num)
  rw[<- c7 (by linarith)] at O
  have o:(X:G)^(l/4*4)<=(X:G)^(1:G):=
    Ok (by linarith) (by linarith)
  rw[c6] at o;have h44:(4:G)^(4:G)=256:=by norm_num
  linarith
 have AG:(0:G)<(X:G):=by linarith
 have hlogX_ge1:(1:G)<=log (X:G):=by
  have O:exp 1<=(X:G):=by linarith[i2]
  have:=a7 (f5 1) O;rwa[j5] at this
 have AI:0< log (X:G):=by linarith
 let F9:OQ ℕ:=Ba X l\CL L
 have hsum_bad_le:
    ∑n∈Icc X (4*X),Aa L n<=
      ∑a∈F9,(#((Icc X (4*X)).filter fun n=>a∣n/\(n/a).Prime):G):=by
  have C9:
      (Icc X (4*X)).filter (fun n=>Aa L n≠0)⊆
        F9.biUnion fun a=>(Icc X (4*X)).filter fun n=>a∣n/\(n/a).Prime:=by
    intro n T;simp only[Finset.mem_filter,Finset.mem_biUnion,F9,Finset.mem_sdiff] at T⊢;have cQ:Ai X l n=1:=by have hle:=DO L n;have hne:Ai X l n-AU L n≠0:=T.2;unfold Ai at hle hne⊢;unfold AU at hle hne;split_ifs at hle hne⊢ <;> first | rfl | linarith | norm_num at hne
    have cO:AU L n=0:=by have hne:Ai X l n-AU L n≠0:=T.2;rw[cQ] at hne;unfold AU at hne⊢;split_ifs at hne⊢ <;> first | rfl | linarith | norm_num at hne
    unfold Ai at cQ;split_ifs at cQ with hall
    · obtain ⟨a,I8,H7,F⟩ :=hall.2
      have N2:a∉CL L:=by intro W6;unfold AU at cO;rw[f2 ⟨T.1,a,W6,H7,F⟩] at cO;norm_num at cO
      exact ⟨a,⟨I8,N2⟩,T.1,H7,F⟩
    · norm_num at cQ
  have hle_card:
      ∑n∈Icc X (4*X),Aa L n<=
        (#((Icc X (4*X)).filter fun n=>Aa L n≠0):G):=by
    calc
      ∑n∈Icc X (4*X),Aa L n
        = ∑n∈(Icc X (4*X)).filter (fun n=>Aa L n≠0),Aa L n:=by
          rw[e7];refine a0 rfl fun n _=>?_;split_ifs with h
          · rfl
          · push Not at h;exact h
      _<=∑_n∈(Icc X (4*X)).filter (fun n=>Aa L n≠0), (1:G):=
          a2 fun n _=>DN L n
      _=(#((Icc X (4*X)).filter fun n=>Aa L n≠0):G):=by simp
  have U9:
      #((Icc X (4*X)).filter fun n=>Aa L n≠0)<=
        ∑a∈F9,#((Icc X (4*X)).filter fun n=>a∣n/\(n/a).Prime):=
    (c9 C9).trans m9
  exact hle_card.trans (by exact_mod_cast U9)
 have eJ: ∀a∈F9,
    (#((Icc X (4*X)).filter fun n=>a∣n/\(n/a).Prime):G)<=
      (8*bH*(X:G)/log (X:G))*(1/(a:G)):=by
  intro a ha;have I8:a∈Ba X l:=(mem_sdiff.mp ha).1;have P8:=d7.mp I8;have vf:1<=a:=by omega
  have F4:(0:G)<(a:G):=by positivity
  have N3:(a:G)<=(X:G)^(l/2):=
    (Nat.cast_le.mpr P8.2).trans (Gm (by positivity))
  have tR:(X:G)^((1:G)/2)<=4*(X:G)/(a:G):=by
    calc
      (X:G)^((1:G)/2)<=(X:G)^(1-l/2):=
        Ok (by linarith) (by linarith)
      _=(X:G)/(X:G)^(l/2):=by rw[k8 AG,c6]
      _<=4*(X:G)/(a:G):=
        Nz (by linarith) (by linarith) F4 N3
  have rb:(2:G)<=4*(X:G)/(a:G):=by
    have hsq:(2:G)<=(X:G)^((1:G)/2):=by
      have h4:(2:G)^(2:G)<=(X:G):=by
        have:(2:G)^(2:G)=4:=by norm_num
        linarith
      have:=e5 (by norm_num) h4 (show (0:G)<=1/2 by norm_num)
      rwa[<- c7 (by norm_num),show (2:G)*(1/2)=1 by norm_num,
        c6] at this
    linarith
  have S5:(1/2:G)*log (X:G)<=log (4*(X:G)/(a:G)):=by have O:=a7 (a9 AG _) tR;rwa[k6 AG] at O
  have rL: ⌊4*(X:G)/(a:G)⌋₊ =4*X/a:=by
    rw[Nat.floor_eq_iff (by positivity)]
    constructor
    · exact_mod_cast (Hl (m:=4*X) (n:=a) (α:=G))
    · have od:=IC (4*X) a
      have hlt:(((4*X)%a:ℕ):G)<(a:G):=by
        exact_mod_cast Ic (4*X) (by omega)
      have E8:(4*(X:G))=(a:G)*((4*X/a:ℕ):G)+(((4*X)%a:ℕ):G):=by exact_mod_cast od.symm
      rw[OC F4]
      linarith
  have O8:(#((Icc X (4*X)).filter fun n=>a∣n/\(n/a).Prime):G)<=
      (Nat.primeCounting ⌊4*(X:G)/(a:G)⌋₊ :G):=by rw[rL];exact_mod_cast En vf
  calc
    (#((Icc X (4*X)).filter fun n=>a∣n/\(n/a).Prime):G)
      <=(Nat.primeCounting ⌊4*(X:G)/(a:G)⌋₊ :G):=O8
    _<=bH*(4*(X:G)/(a:G))/log (4*(X:G)/(a:G)):=dD _ rb
    _<=bH*(4*(X:G)/(a:G))/((1/2:G)*log (X:G)):=by gcongr
    _=(8*bH*(X:G)/log (X:G))*(1/(a:G)):=by ring
 let A0:ℕ:= ⌊(X:G)^(l/4)⌋₊;let B0:ℕ:= ⌊(X:G)^(l/2)⌋₊;let Ox:ℕ:= ⌊log (X:G)/log 2⌋₊ +1;have hA0_ge2:2<=A0:=by have:4<=A0:=Gt mh;omega
 have hA0_ge_half:(1/2:G)*(X:G)^(l/4)<=(A0:G):=by have hlt:=Go ((X:G)^(l/4));change (X:G)^(l/4)<(A0:G)+1 at hlt;linarith
 have rX:F9⊆(range Ox).biUnion fun k=>
    F9∩Ioc (2^k*A0) (2*(2^k*A0)):=by
  intro a ha;have P8:=d7.mp (mem_sdiff.mp ha).1;have ah:A0< a:=P8.1;have lZ:a<=B0:=P8.2
  have nh:(B0:G)<=(X:G):=by
    calc
      (B0:G)<=(X:G)^(l/2):=Gm (by positivity)
      _<=(X:G)^(1:G):=Ok (by linarith) (by linarith)
      _=(X:G):=c6 _
  have tb:(X:G)<(2:G)^Ox:=by
    have iz:0< log 2:=j1 (by norm_num)
    have qu:log (X:G)/log 2<(Ox:G):=by simpa[Ox] using Go (log (X:G)/log 2)
    have F5:log (X:G)<(Ox:G)*log 2:=(OC iz).mp qu;have E7:=exp_lt_exp.mpr F5;rw[g4 AG,<-f4,g4 (by positivity)] at E7
    exact E7
  have ha_lt_2K:a<=2^Ox*A0:=by
    have vh:X< 2^Ox:=by exact_mod_cast tb
    have sU:B0<=X:=by exact_mod_cast nh
    calc
      a<=B0:=lZ
      _<=X:=sU
      _<=2^Ox:=vh.le
      _=2^Ox*1:=(e3 _).symm
      _<=2^Ox*A0:=JJ _ (by omega)
  have cV: ∃k:ℕ,k< Ox/\2^k*A0< a/\a<=2*(2^k*A0):=by
    let S:=(range Ox).filter fun k=>2^k*A0< a;have gF:S.Nonempty:= ⟨0,a3.mpr ⟨u1.mpr (by omega),by simpa using ah⟩⟩
    let k:=S.max' gF;have ff:=a3.mp (S.max'_mem gF);have gn:k< Ox:=u1.mp ff.1;refine ⟨k,gn,ff.2,?_⟩;by_contra hgt;push Not at hgt;have O4:2*(2^k*A0)=2^(k+1)*A0:=by ring
    rw[O4] at hgt;rcases x7 (HJ gn) with ld | hk1_lt
    · rw[Nat.succ_eq_add_one] at ld
      rw[ld] at hgt
      omega
    · have oq:k+1∈S:=
        a3.mpr ⟨u1.mpr hk1_lt,hgt⟩
      have hle:=S.le_max' (k+1) oq
      omega
  obtain ⟨k,gn,dP,fi⟩ :=cV
  exact t4.mpr ⟨k,u1.mpr gn,
    mem_inter.mpr ⟨ha,d7.mpr ⟨dP,fi⟩⟩⟩
 have su: ∀j:B L.J,(1:G)<=L.AO j:=by
  intro j
  have hle:1/L.AO j<=∑i:B L.J,(1/L.AO i):=
    o8 (f:=fun i:B L.J=>1/L.AO i)
      (fun i _=>by have:=BR i;positivity) (m4 j)
  have O:1/L.AO j<=1:=hle.trans (fy.trans LD);exact (i6 (BR j)).mp O
 have ft: ∀k∈range Ox,
    ∑a∈F9∩Ioc (2^k*A0) (2*(2^k*A0)), (1:G)/(a:G)<=13*Y:=by
  intro k _;let A:=2^k*A0;have nk:A0<=A:=Nat.le_mul_of_pos_left A0 (by positivity)
  have nl:1<=A:=by omega
  have F8:(0:G)<(A:G):=by positivity
  have hA_ge_half:(1/2:G)*(X:G)^(l/4)<=(A:G):=
    hA0_ge_half.trans (by exact_mod_cast nk)
  have lR:
      F9∩Ioc A (2*A)⊆
        (univ.biUnion fun j:B L.J=>
          (Ioc A (2*A)).filter fun a=>
            ∀p∈(Ioc (L.P j) (L.Q j)).filter OU,¬(p∣a))∪
        ((Ioc A (2*A)).filter fun a=>
          ∃q:ℕ,q.Prime/\L.P L.y< q/\q^2∣a):=by
    intro a ha;obtain ⟨si,ve⟩ :=mem_inter.mp ha;obtain ⟨I8,N2⟩ :=mem_sdiff.mp si;simp only[CL,a3,I8,t1,not_and_or] at N2;rw[i0];rcases N2 with qc | hsq
    · left
      push Not at qc
      obtain ⟨j,hj⟩ :=qc
      refine t4.mpr ⟨j,m4 j,a3.mpr ⟨ve,?_⟩⟩
      intro p F
      simp only[a3,d7] at F
      exact hj p F.2 F.1.1 F.1.2
    · right
      push Not at hsq
      exact a3.mpr ⟨ve,hsq⟩
  have hcard_bad:
      (#(F9∩Ioc A (2*A)):G)<=13*Y*(A:G):=by
    have ag:
        (#(F9∩Ioc A (2*A)):G)<=
          (∑j:B L.J,
            (#((Ioc A (2*A)).filter fun a=>
              ∀p∈(Ioc (L.P j) (L.Q j)).filter OU,¬(p∣a)):G))+
          (#((Ioc A (2*A)).filter fun a=>
            ∃q:ℕ,q.Prime/\L.P L.y< q/\q^2∣a):G):=by
      have O: #(F9∩Ioc A (2*A))<=
          (∑j:B L.J,
            #((Ioc A (2*A)).filter fun a=>
              ∀p∈(Ioc (L.P j) (L.Q j)).filter OU,¬(p∣a)))+
          #((Ioc A (2*A)).filter fun a=>
            ∃q:ℕ,q.Prime/\L.P L.y< q/\q^2∣a):=by
        calc
          #(F9∩Ioc A (2*A))
            <=#(univ.biUnion fun j:B L.J=>
                (Ioc A (2*A)).filter fun a=>
                  ∀p∈(Ioc (L.P j) (L.Q j)).filter OU,¬(p∣a))+
              #((Ioc A (2*A)).filter fun a=>
                ∃q:ℕ,q.Prime/\L.P L.y< q/\q^2∣a):=
              (c9 lR).trans (m7 _ _)
          _<=_:=Hf m9 _
      exact_mod_cast O
    have htk_sum:
        ∑j:B L.J,
          (#((Ioc A (2*A)).filter fun a=>
            ∀p∈(Ioc (L.P j) (L.Q j)).filter OU,¬(p∣a)):G)<=
          9*(A:G)*Y:=by
      have J6: ∀j:B L.J,
          (#((Ioc A (2*A)).filter fun a=>
            ∀p∈(Ioc (L.P j) (L.Q j)).filter OU,¬(p∣a)):G)<=
            9*(A:G)*(1/L.AO j):=by
        intro j;have xB:2<=L.P j:=by have:=L.Ab j;omega
        have yG:=GV (L.P j) (L.Q j) A xB (L.CE j) nl
          (BR j)
        have hQ2:(L.Q j:G)^2<=2*(A:G):=by
          have O:(L.Q j:G)^2<=((X:G)^(l/8))^2:=
            OH (Gk _) (L.Bb j) 2
          have o:((X:G)^(l/8))^2=(X:G)^(l/4):=by rw[<- b8,<-c7 AG.le];congr 1;ring
          linarith
        have jk:1/(L.AO j)^2<=1/L.AO j:=by have hSj1:=su j;have vp:=BR j;rw[Ny (i8 vp) vp];nlinarith
        have h4Q:4*(L.Q j:G)^2/(L.AO j)^2<=
            8*(A:G)*(1/L.AO j):=by
          calc
            4*(L.Q j:G)^2/(L.AO j)^2
              =4*(L.Q j:G)^2*(1/(L.AO j)^2):=by ring
            _<=4*(2*(A:G))*(1/L.AO j):=
                b1 (by linarith) jk (by positivity) (by positivity)
            _=8*(A:G)*(1/L.AO j):=by ring
        calc
          (#((Ioc A (2*A)).filter fun a=>
              ∀p∈(Ioc (L.P j) (L.Q j)).filter OU,¬(p∣a)):G)
            <=(A:G)/L.AO j+4*(L.Q j:G)^2/(L.AO j)^2:=yG
          _<=(A:G)*(1/L.AO j)+8*(A:G)*(1/L.AO j):=by
              have:(A:G)/L.AO j=(A:G)*(1/L.AO j):=by ring
              linarith
          _=9*(A:G)*(1/L.AO j):=by ring
      calc
        ∑j:B L.J,
            (#((Ioc A (2*A)).filter fun a=>
              ∀p∈(Ioc (L.P j) (L.Q j)).filter OU,¬(p∣a)):G)
          <=∑j:B L.J,9*(A:G)*(1/L.AO j):=
            a2 fun j _=>J6 j
        _=9*(A:G)* ∑j:B L.J,(1/L.AO j):=(b5 ..).symm
        _<=9*(A:G)*Y:=by gcongr
    have hsq_bd:
        (#((Ioc A (2*A)).filter fun a=>
          ∃q:ℕ,q.Prime/\L.P L.y< q/\q^2∣a):G)<=4*(A:G)*Y:=by
      have pr:2<=L.P L.y:=by have:=L.Ab L.y;omega
      have lO:=GU (L.P L.y) A pr nl
      have et:(L.P L.y:G)<=sqrt (2*(A:G)):=by
        rw[le_sqrt (Gk _) (by positivity)]
        have hP0_le_Q0:(L.P L.y:G)<=(L.Q L.y:G):=by exact_mod_cast (L.CE L.y).le
        have O:(L.P L.y:G)^2<=((X:G)^(l/8))^2:=
          OH (Gk _) (hP0_le_Q0.trans (L.Bb L.y)) 2
        have o:((X:G)^(l/8))^2=(X:G)^(l/4):=by rw[<- b8,<-c7 AG.le];congr 1;ring
        linarith
      have M0:(0:G)<(L.P L.y:G):=by positivity
      have jZ:sqrt (2*(A:G))<=2*(A:G)/(L.P L.y:G):=by
        rw[OD M0]
        have hsq_eq:sqrt (2*(A:G))*sqrt (2*(A:G))=2*(A:G):=
          m3 (by positivity)
        have:=Ou et (w1 (2*(A:G)));linarith
      have h4:4*(A:G)/(L.P L.y:G)<=4*(A:G)*Y:=by
        calc
          4*(A:G)/(L.P L.y:G)=4*(A:G)*(1/(L.P L.y:G)):=by ring
          _<=4*(A:G)*Y:=by gcongr
      have aH:
          2*(A:G)/(L.P L.y:G)+2*(A:G)/(L.P L.y:G)=
            4*(A:G)/(L.P L.y:G):=by ring
      linarith
    linarith
  calc
    ∑a∈F9∩Ioc A (2*A), (1:G)/(a:G)
      <=∑_a∈F9∩Ioc A (2*A), (1:G)/(A:G):=by
        refine a2 fun a ha=>?_;have ah:A< a:=(d7.mp (mem_inter.mp ha).2).1;exact b0 F8 (by exact_mod_cast ah.le)
    _=(#(F9∩Ioc A (2*A)):G)*(1/(A:G)):=by rw[e2,c5]
    _<=(13*Y*(A:G))*(1/(A:G)):=by gcongr
    _=13*Y:=by field_simp
 have cq:
    ∀(S:OQ ℕ) (f:ℕ->OQ ℕ),
      ∑a∈S.biUnion f,(1:G)/(a:G)<=∑k∈S,∑a∈f k,(1:G)/(a:G):=by
  intro S f;induction S using Finset.induction_on with
  | empty=>simp
  | insert k s zb ih=>
    rw[biUnion_insert,r0 zb]
    have Y5:=sum_union_inter (s₁:=f k) (s₂:=s.biUnion f)
      (f:=fun a:ℕ=>(1:G)/(a:G))
    have S4:(0:G)<=∑a∈f k∩s.biUnion f,(1:G)/(a:G):=
      e6 fun _ _=>by positivity
    linarith
 have hbad_recip: ∑a∈F9,(1:G)/(a:G)<=(Ox:G)*(13*Y):=by
  calc
    ∑a∈F9,(1:G)/(a:G)
      <=∑a∈(range Ox).biUnion (fun k=>
          F9∩Ioc (2^k*A0) (2*(2^k*A0))), (1:G)/(a:G):=
        c3 rX fun _ _ _=>by positivity
    _<=∑k∈range Ox,
          ∑a∈F9∩Ioc (2^k*A0) (2*(2^k*A0)), (1:G)/(a:G):=
        cq _ _
    _<=∑_k∈range Ox,(13*Y):=a2 ft
    _=(Ox:G)*(13*Y):=by simp
 have gN:(Ox:G)<=3*log (X:G):=by
  have hlog2_ge:(1/2:G)<=log 2:=by
    have O:exp (1/2:G)<=2:=by
      have hsq:exp (1/2:G)^2=exp 1:=by rw[<- t8];norm_num
      have V9:exp 1<=4:=by linarith[i2]
      nlinarith[f5 (1/2:G)]
    have:=a7 (f5 _) O;rwa[j5] at this
  have am:(⌊log (X:G)/log 2⌋₊ :G)<=log (X:G)/log 2:=
    Gm (by positivity)
  have I6:log (X:G)/log 2<=2*log (X:G):=by
    rw[OA (by linarith)]
    nlinarith
  have hK_cast:(Ox:G)=(⌊log (X:G)/log 2⌋₊ :G)+1:=by simp[Ox]
  linarith
 calc
   (1/(X:G))* ∑n∈Icc X (4*X),Aa L n
     <=(1/(X:G))* ∑a∈F9,
         (#((Icc X (4*X)).filter fun n=>a∣n/\(n/a).Prime):G):=by gcongr
   _<=(1/(X:G))* ∑a∈F9,
         (8*bH*(X:G)/log (X:G))*(1/(a:G)):=
       Ou (a2 eJ) (by positivity)
   _=(8*bH/log (X:G))* ∑a∈F9,(1:G)/(a:G):=by rw[<- b5];field_simp
   _<=(8*bH/log (X:G))*((Ox:G)*(13*Y)):=by gcongr
   _<=(8*bH/log (X:G))*((3*log (X:G))*(13*Y)):=by gcongr
   _=312*bH*Y:=by field_simp;ring
def Em:exp (1/2:G)<=2:=by
 have hsq:exp (1/2:G)^2=exp 1:=by rw[<- t8];norm_num
 have V9:exp 1<=4:=by linarith[i2]
 nlinarith[f5 (1/2:G)]
theorem El {l U:G} (Ja:0< l) (Jb:l< 1/4) (LC:0< U) (Np:U<=1/2): ∃KG:ℕ,∀X≥ KG,∀x:G,(X:G)<=x->x<=2*(X:G)-> (1/U)* ∑n∈(Icc X (4*X)).filter (fun n:ℕ=>x<(n:G)/\(n:G)<=x*exp U), Ai X l n/(n:G)≥ l/16:=by
 obtain ⟨z,BE,bm⟩ :=Dg
 have O:OO (fun X:ℕ=>(X:G)^(l/4)) atTop atTop:=
  (d4 (by linarith:(0:G)< l/4)).comp c0
 have o:OO (fun X:ℕ=>log (X:G)) atTop atTop:=
  tendsto_log_atTop.comp c0
 have lF: ∀ᶠ X:ℕ in atTop,
    64<=(X:G)^(l/4)/\
    20/(U*l)<=(X:G)^(l/4)/\
    4<=(X:G)^(l/2)/\
    (80*z/l+100/l^2+100)<=log (X:G):=by
  have yc:=O.eventually_ge_atTop 64;have yb:=O.eventually_ge_atTop (20/(U*l))
  have zX:=((d4 (by linarith:(0:G)< l/2)).comp
    c0).eventually_ge_atTop 4
  have zV:=o.eventually_ge_atTop (80*z/l+100/l^2+100);filter_upwards[yc,yb,zX,zV] with X ha hb hc hd;exact ⟨ha,hb,hc,hd⟩
 rw[s3] at lF;obtain ⟨KG,Kv⟩ :=lF;refine ⟨KG,fun X hX x aB fX=>?_⟩;obtain ⟨hX_64,vk,vl,hlogX_big⟩ :=Kv X hX
 have fu:(4:G)<=(X:G):=
  Cn (by linarith) (by linarith) vl
 have AG:(0:G)<(X:G):=by linarith
 have N7:0< x:=by linarith
 have lB:exp U<=2:=(exp_le_exp.mpr Np).trans Em;let Ov:G:=8*(X:G)^(1-l/2);let Oq:G:=(1/4)*(X:G)^(1-l/4)
 have qD:(2:G)<=Ov:=by
  have:(1:G)<=(X:G)^(1-l/2):=n5 (by linarith) (by linarith)
  dsimp[Ov];linarith
 have nx:Ov<=Oq:=by
  dsimp[Ov,Oq];have C6:(X:G)^(1-l/4)=(X:G)^(l/4)*(X:G)^(1-l/2):=by rw[<- c2 AG];congr 1;ring
  rw[C6];have wf:0<(X:G)^(1-l/2):=a9 AG _;nlinarith
 let Ps:OQ ℕ:=(Ioc ⌊Ov⌋₊ ⌊Oq⌋₊).filter OU;let Ap:ℕ->OQ ℕ:=fun p=>Ioc ⌊x/(p:G)⌋₊ ⌊x*exp U/(p:G)⌋₊
 let Sx:OQ ℕ:=(Icc X (4*X)).filter
  fun n=>x<(n:G)/\(n:G)<=x*exp U
 have V1: ∀p∈Ps,∀a∈Ap p,
    a*p∈Sx/\a∈Ba X l:=by
  intro p F a ha;have cD:=a3.mp F;have hp_Ioc:=d7.mp cD.1;have F0:(0:G)<(p:G):=by exact_mod_cast cD.2.pos
  have hp_gt_y:Ov<(p:G):=by
    have O:=Go Ov;have o:(⌊Ov⌋₊ :G)+1<=(p:G):=by exact_mod_cast hp_Ioc.1
    linarith
  have nW:(p:G)<=Oq:=(Nat.cast_le.mpr hp_Ioc.2).trans (Gm (by positivity))
  have ha_Ioc:=d7.mp ha
  have ah:x/(p:G)<(a:G):=by
    have O:=Go (x/(p:G));have o:(⌊x/(p:G)⌋₊ :G)+1<=(a:G):=by exact_mod_cast ha_Ioc.1
    linarith
  have N3:(a:G)<=x*exp U/(p:G):=
    (Nat.cast_le.mpr ha_Ioc.2).trans (Gm (by positivity))
  have ek:x<((a*p:ℕ):G):=by push_cast;exact (OC F0).mp ah
  have ej:((a*p:ℕ):G)<=x*exp U:=by push_cast;exact (OD F0).mp N3
  have jc: ⌊(X:G)^(l/4)⌋₊ < a:=by
    have O:(X:G)^(l/4)<(a:G):=by
      calc
        (X:G)^(l/4)< 4*(X:G)^(l/4):=by have:(0:G)<(X:G)^(l/4):=a9 AG _;linarith
        _=(X:G)/Oq:=by dsimp[Oq];rw[k8 AG,c6];field_simp
        _<=x/(p:G):=
          Nz (by linarith) aB F0 nW
        _<(a:G):=ah
    have o:(⌊(X:G)^(l/4)⌋₊ :G)<=(X:G)^(l/4):=Gm (by positivity)
    exact_mod_cast o.trans_lt O
  have jd:a<=⌊(X:G)^(l/2)⌋₊ :=by
    have O:(a:G)<=(1/2:G)*(X:G)^(l/2):=by
      calc
        (a:G)<=x*exp U/(p:G):=N3
        _<=(2*(X:G)*2)/Ov:=
          Nz (by positivity) (by nlinarith) (by linarith) hp_gt_y.le
        _=(1/2:G)*(X:G)^(l/2):=by dsimp[Ov];rw[k8 AG,c6];field_simp;ring
    have o:(a:G)<=(X:G)^(l/2):=by
      have:(0:G)<=(X:G)^(l/2):=by positivity
      linarith
    exact Gt o
  refine ⟨a3.mpr ⟨d5.mpr ⟨?_,?_⟩,ek,ej⟩,
    d7.mpr ⟨jc,jd⟩⟩
  · exact_mod_cast (aB.trans_lt ek).le
  · have:((a*p:ℕ):G)<=4*(X:G):=by nlinarith
    exact_mod_cast this
 have bx:
    ∑p∈Ps,∑a∈Ap p,(1:G)/(x*exp U)<=
      ∑n∈Sx,Ai X l n/(n:G):=by
  let f:(Σ _:ℕ,ℕ)->ℕ:=fun pa=>pa.2*pa.1;have wS: ∀pa∈Ps.sigma Ap,f pa∈Sx:=fun pa ud=>by obtain ⟨F,ha⟩ :=mem_sigma.mp ud;exact (V1 pa.1 F pa.2 ha).1
  have aZ:Oh f (Ps.sigma Ap:Set (Σ _:ℕ,ℕ)):=by
    intro Jt NJ KI NK G0;obtain ⟨Kn,LK⟩ :=mem_sigma.mp NJ;obtain ⟨KP,LL⟩ :=mem_sigma.mp NK;have KA:=V1 Jt.1 Kn Jt.2 LK;have KE:=V1 KI.1 KP KI.2 LL;have MS:Jt.1.Prime:=(a3.mp Kn).2;have MT:KI.1.Prime:=(a3.mp KP).2;have T:f Jt∈Icc X (4*X):=(a3.mp KA.1).1;have Mu:Jt.2∣f Jt:=f7 Jt.2 Jt.1;have Mw:KI.2∣f Jt:=G0▸f7 KI.2 KI.1;have KS:0< Jt.2:=by have:=(d7.mp KA.2).1;omega
    have KT:0< KI.2:=by have:=(d7.mp KE.2).1;omega
    have Nd:f Jt/Jt.2=Jt.1:=HZ Jt.1 KS;have Nf:f Jt/KI.2=KI.1:=by dsimp[f] at G0⊢;rw[G0,HZ KI.1 KT]
    have mb:Jt.2=KI.2:=
      (Cl Ja Jb vl T).2 Jt.2 KA.2 KI.2 KE.2 Mu Mw
        (Nd▸MS) (Nf▸MT)
    have bQ:Jt.1=KI.1:=by dsimp[f] at G0;rw[mb] at G0;exact HO KT G0
    cases Jt;cases KI;simp only[Sigma.mk.inj_iff,heq_eq_eq] at bQ mb⊢;exact ⟨bQ,mb⟩
  calc
    ∑p∈Ps,∑a∈Ap p,(1:G)/(x*exp U)
      = ∑pa∈Ps.sigma Ap,(1:G)/(x*exp U):=
        (sum_sigma Ps Ap (fun _=>(1:G)/(x*exp U))).symm
    _<=∑pa∈Ps.sigma Ap,Ai X l (f pa)/((f pa:ℕ):G):=by
        refine a2 fun pa ud=>?_;obtain ⟨F,ha⟩ :=mem_sigma.mp ud;have hm:=V1 pa.1 F pa.2 ha;have F4:0< pa.2:=by have:=(d7.mp hm.2).1;omega
        have L6:pa.1.Prime:=(a3.mp F).2
        have tj:Ai X l (f pa)=1:=by
          unfold Ai
          rw[f2 ⟨(a3.mp hm.1).1,pa.2,hm.2,f7 pa.2 pa.1,
            by simpa[f,HZ pa.1 F4] using L6⟩]
        rw[tj];have oC:(0:G)<((f pa:ℕ):G):=by have:=(a3.mp hm.1).2.1;linarith
        have rK:((f pa:ℕ):G)<=x*exp U:=(a3.mp hm.1).2.2;exact b0 oC rK
    _= ∑n∈(Ps.sigma Ap).image f,Ai X l n/(n:G):=
        (s2 (f:=fun n:ℕ=>Ai X l n/(n:G))
          fun a ha b hb h=>aZ ha hb h).symm
    _<=∑n∈Sx,Ai X l n/(n:G):=by
        refine c3 ?_ fun n _ _=>?_
        · intro n T
          obtain ⟨pa,ud,rfl⟩ :=mem_image.mp T
          exact wS pa ud
        · exact f9 (Eq X l n) (Gk n)
 have sV: ∀p∈Ps,
    x*(exp U-1)/(p:G)-1<=(#(Ap p):G):=by
  intro p F;have F0:(0:G)<(p:G):=by exact_mod_cast (a3.mp F).2.pos
  have V8:(1:G)<=exp U:=r1 LC.le
  have hle: ⌊x/(p:G)⌋₊ <=⌊x*exp U/(p:G)⌋₊ :=
    IF (b3 (by nlinarith) F0.le)
  simp only[Ap,Hg,Gw hle];have fi:=Go (x*exp U/(p:G));have dP:(⌊x/(p:G)⌋₊ :G)<=x/(p:G):=Gm (by positivity)
  have G3:x*exp U/(p:G)-x/(p:G)=x*(exp U-1)/(p:G):=by ring
  linarith
 have hsum_lo:
    ((exp U-1)/exp U)*(∑p∈Ps,(1:G)/(p:G))-
      (#Ps:G)/(x*exp U)<=
      ∑p∈Ps,∑_a∈Ap p,(1:G)/(x*exp U):=by
  have J6: ∀p∈Ps,
      ((exp U-1)/exp U)*((1:G)/(p:G))-1/(x*exp U)<=
        ∑_a∈Ap p,(1:G)/(x*exp U):=by
    intro p F;rw[e2,c5]
    have O:=Om (sV p F)
      (show (0:G)<=1/(x*exp U) by positivity)
    calc
      ((exp U-1)/exp U)*((1:G)/(p:G))-1/(x*exp U)
        =(x*(exp U-1)/(p:G)-1)*(1/(x*exp U)):=by field_simp
      _<=(#(Ap p):G)*(1/(x*exp U)):=O
  calc
    ((exp U-1)/exp U)*(∑p∈Ps,(1:G)/(p:G))-
        (#Ps:G)/(x*exp U)
      = ∑p∈Ps,(((exp U-1)/exp U)*((1:G)/(p:G))-
          1/(x*exp U)):=by rw[j8,<-b5,e2,c5];ring
    _<=∑p∈Ps,∑_a∈Ap p,(1:G)/(x*exp U):=a2 J6
 have it:(1/2:G)*log (X:G)<=log Ov:=by
  have O:(X:G)^((1:G)/2)<=Ov:=by
    dsimp[Ov]
    calc
      (X:G)^((1:G)/2)<=(X:G)^(1-l/2):=
        Ok (by linarith) (by linarith)
      _<=8*(X:G)^(1-l/2):=by
        have:(0:G)<=(X:G)^(1-l/2):=by positivity
        linarith
  have o:=a7 (a9 AG _) O;rwa[k6 AG] at o
 have aU:0< log Ov:=by
  have:0< log (X:G):=j1 (by linarith)
  linarith
 have aV:1+l/4<=log Oq/log Ov:=by
  have un:log Oq=(1-l/4)*log (X:G)-log 4:=by
    dsimp[Oq]
    rw[d6 (by norm_num) (a9 AG _).ne',
      k6 AG,o1 (by norm_num) (by norm_num),z2]
    ring
  have qe:log Ov=(1-l/2)*log (X:G)+log 8:=by
    dsimp[Ov];rw[d6 (by norm_num) (a9 AG _).ne',k6 AG]
    ring
  rw[OD aU,un,qe]
  have us:log 4<=4:=by
    have:=b7 (show (0:G)< 4 by norm_num);linarith
  have ur:log 8<=8:=by
    have:=b7 (show (0:G)< 8 by norm_num);linarith
  have kR:0<=log 4:=d3 (by norm_num)
  have dO:0<=log 8:=d3 (by norm_num)
  have dx:(100/l^2:G)<=log (X:G):=by
    have:(0:G)<=80*z/l:=by positivity
    linarith
  have kA:(100:G)<=l^2*log (X:G):=by have O:=(OA (i8 Ja)).mp dx;linarith
  nlinarith only[Ja,Jb,us,ur,kR,dO,kA]
 have hlog_log_ratio:l/5<=log (log Oq/log Ov):=by
  have O:log (1+l/4)<=log (log Oq/log Ov):=
    a7 (by linarith) aV
  have o:(l/4)/(1+l/4)<=log (1+l/4):=by
    have I5:0< 1+l/4:=by linarith
    have P4:=b7 (inv_pos.mpr I5);rw[log_inv] at P4;have lo:1-(1+l/4)⁻¹=(l/4)/(1+l/4):=by field_simp;ring
    linarith
  have h3:l/5<=(l/4)/(1+l/4):=by
    rw[OD (by linarith)]
    nlinarith only[Ja,Jb]
  linarith
 have kD:7*l/40<=∑p∈Ps,(1:G)/(p:G):=by
  have hm:=bm Ov Oq qD nx
  have uO:z/log Ov<=l/40:=by
    have oj:80*z/l<=log (X:G):=by
      have:(0:G)<=100/l^2:=by positivity
      linarith
    rw[OA aU];have o:80*z<=log (X:G)*l:=(OA Ja).mp oj;nlinarith only[Ja,it,o]
  change |∑p∈Ps,(1:G)/(p:G)-log (log Oq/log Ov)| <=z/log Ov at hm;rw[z7] at hm;linarith
 have hPs_err:(#Ps:G)/(U*x*exp U)<=l/80:=by
  have fF:(#Ps:G)<=Oq:=by
    have O: #Ps<=⌊Oq⌋₊ :=by
      calc
        #Ps<=#(Ioc ⌊Ov⌋₊ ⌊Oq⌋₊):=c9 (e0 _ _)
        _= ⌊Oq⌋₊ - ⌊Ov⌋₊ :=Hg _ _
        _<=⌊Oq⌋₊ :=HF _ _
    exact (Nat.cast_le.mpr O).trans (Gm (by positivity))
  have V8:(1:G)<=exp U:=r1 LC.le
  calc
    (#Ps:G)/(U*x*exp U)
      <=Oq/(U*(X:G)*1):=by
        refine Nz (by positivity) fF (by positivity) ?_
        exact b1 (Ou aB LC.le) V8 (by norm_num)
          (by positivity)
    _=1/(4*U*(X:G)^(l/4)):=by dsimp[Oq];rw[k8 AG,c6];field_simp
    _<=l/80:=by
        rw[Ny (by positivity) (by norm_num)]
        have O:20<=(X:G)^(l/4)*(U*l):=
          (OA (l5 LC Ja)).mp vk
        nlinarith only[O]
 have oF:(1/2:G)<=(exp U-1)/(U*exp U):=by rw[OD (l5 LC (f5 U))];have O:U+1<=exp U:=f6 U;nlinarith only[LC,O,lB]
 have lN:
    (1/U)* ∑n∈Sx,Ai X l n/(n:G)≥
      ((exp U-1)/(U*exp U))*(∑p∈Ps,(1:G)/(p:G))-
        (#Ps:G)/(U*x*exp U):=by
  have O:=Ou (hsum_lo.trans bx)
    (show (0:G)<=1/U by positivity)
  have G0:
      (1/U)*(((exp U-1)/exp U)*(∑p∈Ps,(1:G)/(p:G))-
        (#Ps:G)/(x*exp U))=
      ((exp U-1)/(U*exp U))*(∑p∈Ps,(1:G)/(p:G))-
        (#Ps:G)/(U*x*exp U):=by ring
  linarith
 have aP:(1/2:G)*(7*l/40)<=
    ((exp U-1)/(U*exp U))*(∑p∈Ps,(1:G)/(p:G)):=
  b1 oF kD (by positivity) (by positivity)
 linarith
def Ek (J:ℕ): ∑j∈range J,(1:G)/(((j:G)+1)*((j:G)+2))= 1-1/((J:G)+1):=by
 induction J with
 | zero=>simp
 | succ k ih=>
  rw[sum_range_succ,ih];have nu:((k:G)+1)≠0:=by positivity
  have wd:((k:G)+2)≠0:=by positivity
  push_cast;field_simp;ring
def DL (J:ℕ): ∑j:B J,(1:G)/(((j.1:G)+1)*((j.1:G)+2))<=1:=by
 rw[Iu (fun k:ℕ=>(1:G)/(((k:G)+1)*((k:G)+2)))];rw[Ek];have:(0:G)<=1/((J:G)+1):=by positivity
 linarith
def CB {x:G} (e:0< x):log x<=x:=by linarith[b7 e]
def Ej {x:G} (e:1<=x):log x+1<=x:=by
 linarith[b7 (show 0< x by linarith)]
def CW {x c:G} (e:0< x) (hc:0< c): log x<=c*x+log (1/c):=by
 have O:x=(c*x)*(1/c):=by field_simp
 have o:log x=log (c*x)+log (1/c):=by
  conv_lhs=>rw[O]
  exact d6 (l5 hc e).ne' (one_div_pos.mpr hc).ne'
 linarith[CB (l5 hc e)]
def BV:log 2<=1:=by
 linarith[b7 (show (0:G)< 2 by norm_num)]
def DK {u:G} (hu:2<=u): 4<=⌊exp u⌋₊ /\ u-1<=log (⌊exp u⌋₊ :G)/\ log (⌊exp u⌋₊ :G)<=u:=by
 have V9:(2:G)<=exp 1:=by linarith[f6 (1:G)]
 have gw:(4:G)<=exp 2:=by
  have hsq:exp 2=exp 1*exp 1:=by rw[<- u3];norm_num
  nlinarith only[V9,hsq]
 have lC:(4:G)<=exp u:=gw.trans (exp_le_exp.mpr hu);have cS:4<=⌊exp u⌋₊ :=Gt lC;have oD:(0:G)<(⌊exp u⌋₊ :G):=by exact_mod_cast (show 0< ⌊exp u⌋₊ by omega)
 have cR:(⌊exp u⌋₊ :G)<=exp u:=Gm (f5 u).le;have lx:exp u/2<=(⌊exp u⌋₊ :G):=by have hlt:=Go (exp u);linarith
 refine ⟨cS,?_,?_⟩
 · have Q4:=a7 (by positivity) lx
   rw[o1 (f5 u).ne' (by norm_num),j5] at Q4
   linarith[BV]
 · have Q4:=a7 oD cR
   rwa[j5] at Q4
def Ei {n:ℕ} (_hn:1<=n): log (n.factorial:G)<=(n:G)*log (n:G):=by
 have R4:(0:G)<(n.factorial:G):=by exact_mod_cast Hq n
 have as:(n.factorial:G)<=(n:G)^n:=by exact_mod_cast JF n
 calc
   log (n.factorial:G)<=log ((n:G)^n):=a7 R4 as
   _=(n:G)*log (n:G):=f4 (n:G) n
noncomputable def Ag (V Y z:G):G:=
 max 100 (log (64/V)+10/Y+z+10)
noncomputable def CA (V:G) (j:ℕ):G:=
 V*(1-1/(2:G)^(j+1))
noncomputable def AT (V:G) (j:ℕ):G:=
 V/(2:G)^(j+2)
noncomputable def Au (Y:G) (j:ℕ):G:=
 (2/Y)*(((j:G)+1)*((j:G)+2))+2
noncomputable def BL (V Y:G) (j:ℕ):G:=
 (16/AT V j)*exp (Au Y j)
noncomputable def Ae (V Y z:G):ℕ->G
 | 0=>40000*Ag V Y z/AT V 0
 | j+1=>exp ((AT V j/32)*Ae V Y z j)
noncomputable def Bm (V Y z:G) (j:ℕ):G:=
 exp (Au Y j)*Ae V Y z j
def CG {V:G} (Nk:0< V) (j:ℕ):0< AT V j:=by unfold AT;positivity
def CV (V:G) (j:ℕ): CA V (j+1)-CA V j=AT V j:=by unfold CA AT;rw[k9 (2:G) (j+1)];field_simp;ring
def BQ {V Y z:G} (JZ:0< V) (Je:V< 1/20) (JY:0< Y) (Y4:0< z): 100<=Ag V Y z/\ log (64/V)<=Ag V Y z/\ 10/Y<=Ag V Y z/\ z+10<=Ag V Y z/\ log (1/Y)<=Ag V Y z:=by
 have hlog64_nn:0<=log (64/V):=by refine d3 ?_;rw[r2 JZ];linarith
 have O:100<=Ag V Y z:=b2 _ _;have o:log (64/V)+10/Y+z+10<=Ag V Y z:=b4 _ _;have h10rho_pos:0< 10/Y:=by positivity
 have td:1/Y<=10/Y:=by rw[w8 JY];norm_num
 have hlog_rho:log (1/Y)<=10/Y:=
  (CB (one_div_pos.mpr JY)).trans td
 refine ⟨O,?_,?_,?_,?_⟩ <;> linarith
def Bz {V Y z:G} (JZ:0< V) (Je:V< 1/20) (JY:0< Y) (Y4:0< z) (j:ℕ): Ag V Y z*((j:G)+2)^2<= (AT V j/10000)*Ae V Y z j:=by
 obtain ⟨E3,S1,_,_,_⟩ :=BQ JZ Je JY Y4;induction j with
 | zero=>
  unfold Ae;have nv:AT V 0≠0:=(CG JZ 0).ne';simp only[HX];field_simp;ring_nf;rfl
 | succ k ih=>
  let C0:=Ag V Y z;let A:=(AT V k/32)*Ae V Y z k
  have vM:300*C0*((k:G)+2)^2<=A:=by
    have cx:A=(10000/32:G)*((AT V k/10000)*Ae V Y z k):=by dsimp[A];ring
    have wc:0<=C0*((k:G)+2)^2:=by positivity
    dsimp[C0] at wc⊢;linarith
  have hg1_pos:0< AT V (k+1):=CG JZ (k+1);have kf:0<(10000/AT V (k+1))*C0*(((k+1:ℕ):G)+2)^2:=by positivity
  have kG:
      log ((10000/AT V (k+1))*C0*(((k+1:ℕ):G)+2)^2)<=A:=by
    have aM:
        (10000/AT V (k+1))*C0*(((k+1:ℕ):G)+2)^2=
          ((10000/64)*(64/V))*((2:G)^(k+3)*(C0*((k:G)+3)^2)):=by unfold AT;push_cast;field_simp;ring
    rw[aM];have ua:0<(10000/64:G)*(64/V):=by positivity
    have tZ:0<(2:G)^(k+3)*(C0*((k:G)+3)^2):=by positivity
    have hpos3:0< C0*((k:G)+3)^2:=by positivity
    rw[d6 ua.ne' tZ.ne',
      d6 (by norm_num) (by positivity),
      d6 (by positivity) hpos3.ne',
      d6 (by positivity) (by positivity),
      f4,f4]
    have za:log (10000/64:G)<=200:=by
      linarith[CB (show (0:G)< 10000/64 by norm_num)]
    have oo:log C0<=C0:=CB (by linarith)
    have yZ:log ((k:G)+3)<=(k:G)+3:=CB (by positivity)
    have zT:((k+3:ℕ):G)*log 2<=((k:G)+3):=by push_cast;nlinarith only[BV]
    have uz:(k:G)+3<=((k:G)+2)^2:=by have la:(0:G)<=(k:G):=Gk k;nlinarith only[la]
    have sS:(1:G)<=((k:G)+2)^2:=by have la:(0:G)<=(k:G):=Gk k;nlinarith only[la]
    have S3:
        log (10000/64:G)+log (64/V)+
          (((k+3:ℕ):G)*log 2+
            (log C0+(2:G)*log ((k:G)+3)))<=
        300*C0*((k:G)+2)^2:=by nlinarith only[E3,S1,za,oo,yZ,zT,uz,sS]
    exact S3.trans vM
  have E7:=exp_le_exp.mpr kG;rw[g4 kf] at E7;change C0*(((k+1:ℕ):G)+2)^2<=(AT V (k+1)/10000)*exp A
  have F5:=Ou E7
    (show (0:G)<=AT V (k+1)/10000 by positivity)
  calc
    C0*(((k+1:ℕ):G)+2)^2
      =(AT V (k+1)/10000)*
          ((10000/AT V (k+1))*C0*(((k+1:ℕ):G)+2)^2):=by field_simp
    _<=(AT V (k+1)/10000)*exp A:=F5
def CF {V Y z:G} (JZ:0< V) (Je:V< 1/20) (JY:0< Y) (Y4:0< z) (j:ℕ): (2:G)^(j+2)<=Ae V Y z j/\ 10000*Ag V Y z<=Ae V Y z j:=by
 have P4:=Bz JZ Je JY Y4 j;obtain ⟨E3,_,_,_,_⟩ :=BQ JZ Je JY Y4;have N8:0< AT V j:=CG JZ j
 have gM:
    (10000/AT V j)*Ag V Y z*((j:G)+2)^2<=
      Ae V Y z j:=by
  have O:=Ou P4 (show (0:G)<=10000/AT V j by positivity)
  have o:(10000/AT V j)*((AT V j/10000)*Ae V Y z j)=
      Ae V Y z j:=by field_simp
  linarith
 have K2:(2:G)^(j+2)<=10000/AT V j:=by
  unfold AT;rw[OD (by positivity)]
  have h2pos:(0:G)<(2:G)^(j+2):=by positivity
  have:(2:G)^(j+2)*(V/(2:G)^(j+2))=V:=by field_simp
  linarith
 have dB:(1:G)<=(2:G)^(j+2):=OG (by norm_num)
 have hsq_ge1:(1:G)<=((j:G)+2)^2:=by have:(0:G)<=(j:G):=Gk j;nlinarith only[this]
 constructor
 · have qA:(1:G)<=Ag V Y z:=by linarith
   calc
     (2:G)^(j+2)<=(10000/AT V j)*1*1:=by linarith
     _<=(10000/AT V j)*Ag V Y z*((j:G)+2)^2:=by gcongr
     _<=Ae V Y z j:=gM
 · have hinv_ge:(10000:G)<=10000/AT V j:=by
    rw[OD N8]
    have rJ:AT V j<=1:=by
      unfold AT;rw[i6 (by positivity)]
      linarith
    nlinarith only[rJ]
   calc
     10000*Ag V Y z
       =10000*Ag V Y z*1:=by ring
     _<=(10000/AT V j)*Ag V Y z*((j:G)+2)^2:=by gcongr
     _<=Ae V Y z j:=gM
def DJ {V Y z:G} (JZ:0< V) (Je:V< 1/20) (JY:0< Y) (Y4:0< z) (j:ℕ): log (BL V Y j)<=3*Ag V Y z*((j:G)+2)^2:=by
 obtain ⟨E3,S1,bq,_,_⟩ :=BQ JZ Je JY Y4;unfold BL Au AT
 have H4:
    16/(V/(2:G)^(j+2))*
        exp (2/Y*(((j:G)+1)*((j:G)+2))+2)=
      ((16/V)*(2:G)^(j+2))*
        exp (2/Y*(((j:G)+1)*((j:G)+2))+2):=by field_simp
 rw[H4,d6 (by positivity) (f5 _).ne',
  d6 (by positivity) (by positivity),f4,j5]
 have O:log (16/V)<=log (64/V):=
  a7 (by positivity) (by gcongr;norm_num)
 have o:((j+2:ℕ):G)*log 2<=(j:G)+2:=by push_cast;nlinarith only[BV]
 have G8:(0:G)<=(j:G):=Gk j
 have h3:(2/Y)*(((j:G)+1)*((j:G)+2))<=Ag V Y z*((j:G)+2)^2:=by
  have:((j:G)+1)*((j:G)+2)<=((j:G)+2)^2:=by nlinarith only[G8]
  have eA:2/Y<=Ag V Y z:=by
    have h2le10:2/Y<=10/Y:=by rw[w8 JY];norm_num
    linarith
  exact b1 eA this (by positivity) (by linarith)
 have qP:(1:G)<=((j:G)+2)^2:=by nlinarith only[G8]
 have fg:(j:G)+2<=((j:G)+2)^2:=by nlinarith only[G8]
 nlinarith only[E3,S1,O,o,h3,qP,fg]
def DI {V Y z:G} (JZ:0< V) (Je:V< 1/20) (JY:0< Y) (Y4:0< z) (j:ℕ): BL V Y j*Ae V Y z j< Ae V Y z (j+1):=by
 obtain ⟨E3,S1,_,_,_⟩ :=BQ JZ Je JY Y4;have P4:=Bz JZ Je JY Y4 j
 have E0:0< Ae V Y z j:=by
  have:=(CF JZ Je JY Y4 j).1;have:(0:G)<(2:G)^(j+2):=by positivity
  linarith
 have N8:0< AT V j:=CG JZ j;have Q1:0< BL V Y j:=by unfold BL;positivity
 have uq:=DJ JZ Je JY Y4 j
 have gm:
    log (Ae V Y z j)<=
      (AT V j/64)*Ae V Y z j+
        2*Ag V Y z*((j:G)+2)^2:=by
  have O:=CW E0 (show 0< AT V j/64 by positivity)
  have o:log (1/(AT V j/64))=
      log (64/V)+((j+2:ℕ):G)*log 2:=by
    have G0:1/(AT V j/64)=(64/V)*(2:G)^(j+2):=by unfold AT;field_simp
    rw[G0,d6 (by positivity) (by positivity),f4]
  have G8:(0:G)<=(j:G):=Gk j;have h3:((j+2:ℕ):G)*log 2<=(j:G)+2:=by push_cast;nlinarith only[BV]
  have h4:log (1/(AT V j/64))<=
      2*Ag V Y z*((j:G)+2)^2:=by
    rw[o];have qP:(1:G)<=((j:G)+2)^2:=by nlinarith only[G8]
    have fg:(j:G)+2<=((j:G)+2)^2:=by nlinarith only[G8]
    nlinarith only[E3,S1,h3,qP,fg]
  linarith
 have cH:
    log (BL V Y j*Ae V Y z j)<
      (AT V j/32)*Ae V Y z j:=by
  rw[d6 Q1.ne' E0.ne'];have S2:0< Ag V Y z*((j:G)+2)^2:=by positivity
  have hscale1:(AT V j/64)*Ae V Y z j=
      (10000/64:G)*((AT V j/10000)*Ae V Y z j):=by ring
  have hscale2:(AT V j/32)*Ae V Y z j=
      (10000/32:G)*((AT V j/10000)*Ae V Y z j):=by ring
  linarith
 have E7:=exp_lt_exp.mpr cH;rw[g4 (l5 Q1 E0)] at E7;exact E7
def Eh {V Y z:G} (JZ:0< V) (Je:V< 1/20) (JY:0< Y) (Y4:0< z) {j:ℕ} (hj:1<=j): BL V Y j<=(Ae V Y z j)^((1:G)/20):=by
 obtain ⟨i,rfl⟩ :=Iw hj;have P4:=Bz JZ Je JY Y4 i;have uq:=DJ JZ Je JY Y4 (i+1);have Q1:0< BL V Y (i+1):=by unfold BL;have:=CG JZ (i+1);positivity
 have D3:
    log (BL V Y (i+1))<=
      (1/20:G)*((AT V i/32)*Ae V Y z i):=by
  have uE:(0:G)<=(i:G):=Gk i;have dx:(((i+1:ℕ):G)+2)^2<=(9/4:G)*((i:G)+2)^2:=by push_cast;nlinarith only[uE]
  have S2:0< Ag V Y z:=by linarith[(BQ JZ Je JY Y4).1]
  have O:3*Ag V Y z*(((i+1:ℕ):G)+2)^2<=
      7*Ag V Y z*((i:G)+2)^2:=by nlinarith only[S2,dx]
  have cx:(1/20:G)*((AT V i/32)*Ae V Y z i)=
      (10000/640:G)*((AT V i/10000)*Ae V Y z i):=by ring
  have wc:0<=Ag V Y z*((i:G)+2)^2:=by positivity
  linarith
 have E7:=exp_le_exp.mpr D3;rw[g4 Q1] at E7
 calc
   BL V Y (i+1)
     <=exp ((1/20:G)*((AT V i/32)*Ae V Y z i)):=E7
   _=(exp ((AT V i/32)*Ae V Y z i))^((1:G)/20):=by rw[f1 (f5 _),j5];ring_nf
   _=(Ae V Y z (i+1))^((1:G)/20):=rfl
def Eg {V Y z:G} (JZ:0< V) (Je:V< 1/20) (JY:0< Y) (Y4:0< z) {j:ℕ} (hj:1<=j): 300*Ag V Y z*((j:G)+1)^2<=log (Ae V Y z j):=by
 obtain ⟨i,rfl⟩ :=Iw hj;have P4:=Bz JZ Je JY Y4 i
 change 300*Ag V Y z*(((i+1:ℕ):G)+1)^2<=
  log (exp ((AT V i/32)*Ae V Y z i))
 rw[j5];push_cast
 have cx:(AT V i/32)*Ae V Y z i=
    (10000/32:G)*((AT V i/10000)*Ae V Y z i):=by ring
 have wc:0<=Ag V Y z*((i:G)+2)^2:=by
  have:0<=Ag V Y z:=by linarith[(BQ JZ Je JY Y4).1]
  positivity
 have hsq:((i:G)+1+1)^2=((i:G)+2)^2:=by ring
 rw[hsq];linarith
def Ef {l V Y z:G}
  (JZ:0< V) (Je:V< 1/20) (JY:0< Y) (Y4:0< z)
  {X:ℕ} (hX_log:2<=log (X:G))
  (ss:Ae V Y z 1<(log (X:G))^((19:G)/20)):
  ∃(J:ℕ) (hJ:2≤ J) (K AW:B J->G),
    (∀j:B J,j.1+1< J->
      K j=Ae V Y z j.1/\AW j=Bm V Y z j.1)/\
    (log (X:G))^((19:G)/21)<=K ⟨J-1,by omega⟩ /\
    K ⟨J-1,by omega⟩ <=(log (X:G))^((19:G)/20)/\
    AW ⟨J-1,by omega⟩ =min (l/8) (V/4)*log (X:G)/\
    (∀(j:B J) (ye:0< j.1),
      let D:B J:= ⟨j.1-1,by omega⟩
      BL V Y D.1*K D<=K j/\
      K j<=exp ((AT V D.1/32)*K D))/\
    100*Ag V Y z*(J:G)^2<=log (log (X:G)):=by
 let Oy:G:=(log (X:G))^((19:G)/20);have AI:0< log (X:G):=by linarith
 have cV: ∃m:ℕ,Oy<=Ae V Y z (m+1):=by
  obtain ⟨m,hm⟩ :=y3 Oy;refine ⟨m,?_⟩;have O4:=(CF JZ Je JY Y4 (m+1)).1
  have U9:(m:G)<=(2:G)^(m+3):=by
    have:m<=2^(m+3):=(JK (n:=m)).le.trans
      (HQ (by norm_num) (by omega))
    exact_mod_cast this
  linarith
 let m:ℕ:=Nat.find cV;have gh:Oy<=Ae V Y z (m+1):=Nat.find_spec cV
 have U1:1<=m:=by
  by_contra hm0;have h0:m=0:=by omega
  rw[h0] at gh;linarith
 have qd:Ae V Y z m< Oy:=by
  have bA:=Nat.find_min cV (show m-1< m by omega)
  push Not at bA;have:m-1+1=m:=by omega
  rwa[this] at bA
 have aW:log (Ae V Y z m)<=log (log (X:G)):=by
  have fx:Oy<=log (X:G):=by
    dsimp[Oy]
    calc
      (log (X:G))^((19:G)/20)<=(log (X:G))^(1:G):=
        Ok (by linarith) (by norm_num)
      _=log (X:G):=c6 _
  have gL:0< Ae V Y z m:=by
    have:=(CF JZ Je JY Y4 m).1;have:(0:G)<(2:G)^(m+2):=by positivity
    linarith
  exact a7 gL (qd.le.trans fx)
 have gc:=Eg JZ Je JY Y4 U1;have S2:0< Ag V Y z:=by linarith[(BQ JZ Je JY Y4).1]
 by_cases qp:BL V Y m*Ae V Y z m<=Oy
 ·
  let J:ℕ:=m+2;let K:B J->G:=fun j=>if j.1<=m then Ae V Y z j.1 else Oy
  let AW:B J->G:=fun j=>
    if j.1<=m then Bm V Y z j.1 else min (l/8) (V/4)*log (X:G)
  refine ⟨J,by omega,K,AW,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    have ti:j.1<=m:=by omega
    simp[K,AW,ti]
  · have hnot: ¬(J-1<=m):=by omega
    simp only[K,hnot,↓reduceIte,Oy]
    exact Ok (by linarith) (by norm_num)
  · have hnot: ¬(J-1<=m):=by omega
    simp only[K,hnot,↓reduceIte,Oy,i5]
  · have hnot: ¬(J-1<=m):=by omega
    simp only[AW,hnot,↓reduceIte]
  · intro j hj
    dsimp only
    have uC:j.1-1<=m:=by omega
    by_cases ti:j.1<=m
    · simp only[K,uC,ti,↓reduceIte]
      have O1:j.1=(j.1-1)+1:=by omega
      rw[O1]
      exact ⟨(DI JZ Je JY Y4 (j.1-1)).le,i5 _⟩
    · have L9:j.1-1=m:=by omega
      simp only[K,uC,ti,↓reduceIte]
      rw[L9]
      exact ⟨qp,gh⟩
  · have jB:(1:G)<=(m:G):=by exact_mod_cast U1
    have hsq:((J:G))^2<=3*((m:G)+1)^2:=by
      have xH:(J:G)=(m:G)+2:=by exact_mod_cast (rfl:J=m+2)
      rw[xH];nlinarith only[jB]
    nlinarith only[S2,gc,aW,hsq]
 ·
  push Not at qp;let J:ℕ:=m+1;let K:B J->G:=fun j=>Ae V Y z j.1
  let AW:B J->G:=fun j=>
    if j.1< m then Bm V Y z j.1 else min (l/8) (V/4)*log (X:G)
  refine ⟨J,by omega,K,AW,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    have ti:j.1< m:=by omega
    simp[K,AW,ti]
  · have L9:J-1=m:=by omega
    simp only[K,L9]
    have vL:=Eh JZ Je JY Y4 U1
    have gL:0< Ae V Y z m:=by
      have:=(CF JZ Je JY Y4 m).1;have:(0:G)<(2:G)^(m+2):=by positivity
      linarith
    have O2:Oy<=(Ae V Y z m)^((21:G)/20):=by
      calc
        Oy<=BL V Y m*Ae V Y z m:=qp.le
        _<=(Ae V Y z m)^((1:G)/20)*Ae V Y z m:=
            Om vL gL.le
        _=(Ae V Y z m)^((21:G)/20):=by rw[<- v2 gL.ne'];congr 1;norm_num
    have aL:=e5 (by positivity) O2 (show (0:G)<=20/21 by norm_num)
    rw[<- c7 gL.le,show ((21:G)/20)*(20/21)=1 by norm_num,
      c6] at aL
    dsimp[Oy] at aL
    rw[<- c7 AI.le,show ((19:G)/20)*(20/21)=19/21 by norm_num]
      at aL
    exact aL
  · have L9:J-1=m:=by omega
    simp only[K,L9]
    exact qd.le
  · have hnot: ¬(J-1< m):=by omega
    simp only[AW,hnot,↓reduceIte]
  · intro j hj
    dsimp only[K]
    have O1:j.1=(j.1-1)+1:=by omega
    rw[O1]
    exact ⟨(DI JZ Je JY Y4 (j.1-1)).le,i5 _⟩
  · have xH:(J:G)=(m:G)+1:=by exact_mod_cast (rfl:J=m+1)
    rw[xH]
    nlinarith only[S2,gc,aW]
structure AA (X:ℕ) (l V Y z:G) where
 Ja:0< l
 Jb:l< 1/4
 JZ:0< V
 Je:V< 1/20
 JY:0< Y
 LD:Y< 1/4
 BE:0< z
 Bo:16<=log (X:G)
 Am:4/min (l/8) (V/4)<=log (X:G)
 Bv:2<=(log (X:G))^((1:G)/210)
 CI:2/min (l/8) (V/4)<=(log (X:G))^((1:G)/20)
 CH:16/V<=(log (X:G))^((79:G)/100)
 BH:40*(|log (min (l/8) (V/4)/2)| +10)<=log (log (X:G))
 Bw:16/V+2<=(X:G)^(V/8)
 AI:0< log (X:G)
 BK:(1:G)<(X:G)
 AG:(0:G)<(X:G)
 J:ℕ
 Bk:2<=J
 K:B J->G
 AW:B J->G
 Aj: ∀(j:B J),j.1+1< J->
  K j=Ae V Y z j.1/\AW j=Bm V Y z j.1
 Az:(log (X:G))^((19:G)/21)<=K ⟨J-1,by omega⟩
 BS:K ⟨J-1,by omega⟩ <=(log (X:G))^((19:G)/20)
 BA:AW ⟨J-1,by omega⟩ =min (l/8) (V/4)*log (X:G)
 Ao: ∀(j:B J) (hj:0< j.1),
  BL V Y (j.1-1)*K ⟨j.1-1,by omega⟩ <=K j/\
  K j<=exp ((AT V (j.1-1)/32)*K ⟨j.1-1,by omega⟩)
 BZ:100*Ag V Y z*(J:G)^2<=log (log (X:G))
noncomputable def AA.I {X:ℕ} {l V Y z:G}
  (d:AA X l V Y z) (j:B d.J):ℕ:=
 ⌊exp (d.K j)⌋₊
noncomputable def AA.AH {X:ℕ} {l V Y z:G}
  (d:AA X l V Y z) (j:B d.J):ℕ:=
 ⌊exp (d.AW j)⌋₊
noncomputable def AA.Kg {X:ℕ} {l V Y z:G}
  (d:AA X l V Y z) (j:B d.J):G:=
 CA V j.1
noncomputable def AA.r {X:ℕ} {l V Y z:G}
  (d:AA X l V Y z) (j:B d.J):G:=
 if 0< j.1 then AT V (j.1-1) else V/2
noncomputable def AA.Ac {X:ℕ} {l V Y z:G}
  (d:AA X l V Y z) (j:B d.J):ℕ:=
 max 1 ⌊(d.I j:G)^(d.r j/4)⌋₊
def AA.Af {X:ℕ} {l V Y z:G} (d:AA X l V Y z) (j:B d.J): 0< d.r j/\d.r j<=V:=by
 dsimp[AA.r];split_ifs
 · refine ⟨CG d.JZ _,?_⟩
   unfold AT
   exact l1 d.JZ.le (OG (by norm_num))
 · exact ⟨by linarith[d.JZ],by linarith[d.JZ]⟩
def AA.Bu {X:ℕ} {l V Y z:G} (d:AA X l V Y z) (j:B d.J): 10000*Ag V Y z<=d.K j:=by
 have E3:=(BQ d.JZ d.Je d.JY d.BE).1;by_cases hj:j.1+1< d.J
 · rw[(d.Aj j hj).1]
   exact (CF d.JZ d.Je d.JY d.BE j.1).2
 · have uA:0< j.1:=by have:=d.Bk;have:=j.isLt;omega
   let D:B d.J:= ⟨j.1-1,by omega⟩
   have J2:D.1+1< d.J:=by dsimp[D];have:=j.isLt;omega
   have xF:10000*Ag V Y z<=d.K D:=by rw[(d.Aj D J2).1];exact (CF d.JZ d.Je d.JY d.BE D.1).2
   have fR:(1:G)<=BL V Y D.1:=by
    unfold BL AT Au
    have O:(1:G)<=16/(V/(2:G)^(D.1+2)):=by
      have JZ:=d.JZ;rw[r2 (by positivity)]
      have:V/(2:G)^(D.1+2)<=V:=
        l1 JZ.le (OG (by norm_num))
      linarith[d.Je]
    have JY:=d.JY
    have o:(1:G)<=exp (2/Y*(((D.1:G)+1)*((D.1:G)+2))+2):=
      r1 (by positivity)
    nlinarith only[O,o]
   have vZ:=(d.Ao j uA).1
   have fK:0<=d.K D:=by linarith
   nlinarith only[xF,fR,vZ,fK]
def AA.AJ {X:ℕ} {l V Y z:G} (d:AA X l V Y z) (j:B d.J): 100<=d.K j:=by have E3:=(BQ d.JZ d.Je d.JY d.BE).1;linarith[d.Bu j]
def AA.Aq {X:ℕ} {l V Y z:G} (d:AA X l V Y z) (j:B d.J): d.K j+2<=d.AW j:=by
 by_cases hj:j.1+1< d.J
 · rw[(d.Aj j hj).1,(d.Aj j hj).2]
   unfold Bm Au
   have JY:=d.JY
   have E7:(2:G)<=exp (2/Y*(((j.1:G)+1)*((j.1:G)+2))+2):=by
    have O:(0:G)<=2/Y*(((j.1:G)+1)*((j.1:G)+2)):=by positivity
    linarith[f6 (2/Y*(((j.1:G)+1)*((j.1:G)+2))+2)]
   have hL:=d.AJ j
   rw[(d.Aj j hj).1] at hL
   nlinarith only[E7,hL]
 · have L9:j= ⟨d.J-1,by have:=d.Bk;omega⟩ :=
    Hm (by dsimp only;have:=j.isLt;omega)
   rw[L9,d.BA]
   have AI:=d.AI
   let T4:G:=min (l/8) (V/4)
   have Z5:0< T4:=v8 (by linarith[d.Ja]) (by linarith[d.JZ])
   have O:(log (X:G))^((19:G)/20)<=(T4/2)*log (X:G):=by
    have C6:log (X:G)=
        (log (X:G))^((1:G)/20)*(log (X:G))^((19:G)/20):=by rw[<- c2 AI];norm_num
    have o:=Om d.CI
      (show (0:G)<=(log (X:G))^((19:G)/20) by positivity)
    rw[<- C6] at o;have h4:=Ou o (show (0:G)<=T4/2 by positivity)
    have h5:(T4/2)*((2/T4)*(log (X:G))^((19:G)/20))=
        (log (X:G))^((19:G)/20):=by field_simp
    linarith
   have o:(2:G)<=(T4/2)*log (X:G):=by have:=(OA Z5).mp d.Am;linarith
   linarith[d.BS]
def AA.Ad {X:ℕ} {l V Y z:G}
  (d:AA X l V Y z) (j:B d.J):
  4<=d.I j/\d.K j-1<=log (d.I j:G)/\log (d.I j:G)<=d.K j:=
 DK (by linarith[d.AJ j])
def AA.Ak {X:ℕ} {l V Y z:G}
  (d:AA X l V Y z) (j:B d.J):
  4<=d.AH j/\d.AW j-1<=log (d.AH j:G)/\log (d.AH j:G)<=d.AW j:=
 DK (by linarith[d.AJ j,d.Aq j])
def AA.Bq {X:ℕ} {l V Y z:G} (d:AA X l V Y z) (j:B d.J): d.I j< d.AH j:=by
 have hlt:log (d.I j:G)< log (d.AH j:G):=by linarith[(d.Ad j).2.2,(d.Ak j).2.1,d.Aq j]
 have E6:(0:G)<(d.I j:G):=by
  exact_mod_cast (show 0< d.I j by have:=(d.Ad j).1;omega)
 have J5:(0:G)<(d.AH j:G):=by
  exact_mod_cast (show 0< d.AH j by have:=(d.Ak j).1;omega)
 exact_mod_cast (o0 E6 J5).mp hlt
def AA.BB {X:ℕ} {l V Y z:G}
  (d:AA X l V Y z) (j:B d.J) (hj:0< j.1):
  (16/d.r j)*d.AW ⟨j.1-1,by omega⟩ <=d.K j:=by
 let D:B d.J:= ⟨j.1-1,by omega⟩
 have J2:D.1+1< d.J:=by dsimp[D];have:=j.isLt;omega
 have E5:d.r j=AT V D.1:=by simp[AA.r,hj,D]
 rw[E5,(d.Aj D J2).2];unfold Bm;have O:=(d.Ao j hj).1;rw[(d.Aj D J2).1] at O;unfold BL at O
 have G0:16/AT V D.1*(exp (Au Y D.1)*Ae V Y z D.1)=
    16/AT V D.1*exp (Au Y D.1)*Ae V Y z D.1:=by ring
 linarith
def AA.CJ {X:ℕ} {l V Y z:G}
  (d:AA X l V Y z) (j:B d.J) (hj:0< j.1):
  d.AH ⟨j.1-1,by omega⟩ < d.I j:=by
 let D:B d.J:= ⟨j.1-1,by omega⟩
 have O:=d.BB j hj;have vW:(16:G)<=16/d.r j:=by rw[OD (d.Af j).1];linarith[(d.Af j).2,d.Je]
 have xv:100<=d.AW D:=by linarith[d.AJ D,d.Aq D]
 have hU_lt:d.AW D+2<=d.K j:=by nlinarith only[O,vW,xv]
 have cH:log (d.AH D:G)< log (d.I j:G):=by linarith[(d.Ak D).2.2,(d.Ad j).2.1]
 have J5:(0:G)<(d.AH D:G):=by
  exact_mod_cast (show 0< d.AH D by have:=(d.Ak D).1;omega)
 have E6:(0:G)<(d.I j:G):=by
  exact_mod_cast (show 0< d.I j by have:=(d.Ad j).1;omega)
 exact_mod_cast (o0 J5 E6).mp cH
def AA.Da {X:ℕ} {l V Y z:G} (d:AA X l V Y z) (i j:B d.J) (ba:i< j): d.AH i< d.I j:=by
 have K5: ∀(a b:B d.J),a.1< b.1->d.AH a< d.I b:=by
  intro a b;induction hb:b.1 generalizing b with
  | zero=>intro h;omega
  | succ k ih=>
    intro W5;let b':B d.J:= ⟨k,by have:=b.isLt;omega⟩
    have M4:d.AH b'< d.I b:=by
      have bg:0< b.1:=by omega
      have h:=d.CJ b bg;have G0:(⟨b.1-1,by omega⟩ :B d.J)=b':=Hm (by dsimp[b'];omega)
      rwa[G0] at h
    rcases x7 (Nat.le_of_lt_succ W5) with rfl | hlt
    · have G0:a=b':=Hm rfl
      rwa[G0]
    · exact (ih b' rfl hlt).trans ((d.Bq b').trans M4)
 exact K5 i j ba
def AA.Cb {X:ℕ} {l V Y z:G} (d:AA X l V Y z) (j:B d.J): (d.AH j:G)<=(X:G)^(l/8):=by
 let E:B d.J:= ⟨d.J-1,by have:=d.Bk;omega⟩
 have ux:(d.AH E:G)<=(X:G)^(l/8):=by
  have O:(d.AH E:G)<=exp (d.AW E):=Gm (f5 _).le;rw[d.BA] at O
  have o:exp (min (l/8) (V/4)*log (X:G))=
      (X:G)^(min (l/8) (V/4)):=by rw[f1 d.AG];ring_nf
  have h3:(X:G)^(min (l/8) (V/4))<=(X:G)^(l/8):=
    Ok d.BK.le (j2 _ _)
  linarith
 by_cases L9:j=E
 · rwa[L9]
 · have wZ:j< E:=Fin.lt_def.mpr (by
    have hne:j.1≠d.J-1:=fun h=>L9 (Hm h)
    dsimp[E];have:=j.isLt;omega)
   have hle:d.AH j<=d.AH E:=((d.Da j E wZ).trans (d.Bq E)).le
   exact (Nat.cast_le.mpr hle).trans ux
noncomputable def AA.AB {X:ℕ} {l V Y z:G}
  (d:AA X l V Y z):AC X l V where
 J:=d.J
 hJ:=by have:=d.Bk;omega
 P:=d.I
 Q:=d.AH
 α:=d.Kg
 H:=d.Ac
 Ab:=fun j=>(d.Ad j).1
 CE:=d.Bq
 Bb:=d.Cb
 At:=d.Da
 KB:=fun j=>by
  dsimp[AA.Kg,CA]
  have o:(1:G)/(2:G)^(j.1+1)<=1/2:=by
    have:(2:G)<=(2:G)^(j.1+1):=by
      calc
        (2:G)=(2:G)^1:=(pow_one 2).symm
        _<=(2:G)^(j.1+1):=OI (by norm_num) (by omega)
    exact b0 (by norm_num) this
  nlinarith only[d.JZ,o]
 KN:=fun j=>by
  dsimp[AA.Kg,CA];have:(0:G)<=1/(2:G)^(j.1+1):=by positivity
  nlinarith only[d.JZ,this]
 Ll:=fun i j ba=>by
  dsimp[AA.Kg,CA]
  have hlt:(2:G)^(i.1+1)<(2:G)^(j.1+1):=
    pow_lt_pow_right₀ (by norm_num) (Nat.add_lt_add_right ba 1)
  have I6:1/(2:G)^(j.1+1)< 1/(2:G)^(i.1+1):=
    one_div_lt_one_div_of_lt (by positivity) hlt
  nlinarith only[d.JZ,I6]
 Ah:=fun j=>b2 _ _
def AA.BX {X:ℕ} {l V Y z:G} (d:AA X l V Y z) (j:B d.J): 10000*Ag V Y z*((j.1:G)+1)^2<=d.r j*d.K j:=by
 have E3:=(BQ d.JZ d.Je d.JY d.BE).1;by_cases eE:j.1=0
 · have T7:j.1+1< d.J:=by have:=d.Bk;omega
   have gs:d.r j=2*AT V 0:=by
    dsimp[AA.r,AT];rw[d8 (by omega)];ring
   have xE:d.K j=Ae V Y z 0:=by rw[(d.Aj j T7).1,eE]
   have P4:=Bz d.JZ d.Je d.JY d.BE 0
   rw[gs,xE,eE]
   simp only[HX] at P4⊢
   linarith
 · have cJ:0< j.1:=by omega
   let D:B d.J:= ⟨j.1-1,by omega⟩
   have J2:D.1+1< d.J:=by dsimp[D];have:=j.isLt;omega
   have E5:d.r j=AT V D.1:=by simp[AA.r,cJ,D]
   have P4:=Bz d.JZ d.Je d.JY d.BE D.1
   have gM:Ae V Y z D.1<=d.K j:=by
    have O:=(d.Ao j cJ).1;rw[(d.Aj D J2).1] at O
    have fR:(1:G)<=BL V Y D.1:=by
      unfold BL AT Au
      have zn:(1:G)<=16/(V/(2:G)^(D.1+2)):=by
        have JZ:=d.JZ;rw[r2 (by positivity)]
        have:V/(2:G)^(D.1+2)<=V:=
          l1 JZ.le (OG (by norm_num))
        linarith[d.Je]
      have JY:=d.JY
      have zm:(1:G)<=exp (2/Y*(((D.1:G)+1)*((D.1:G)+2))+2):=
        r1 (by positivity)
      nlinarith only[zn,zm]
    have fK:0<=Ae V Y z D.1:=by linarith[(CF d.JZ d.Je d.JY d.BE D.1).2]
    nlinarith only[O,fR,fK]
   have lh:(D.1:G)+2=(j.1:G)+1:=by
    have:D.1+1=j.1:=by dsimp[D];omega
    have:((D.1+1:ℕ):G)=(j.1:G):=by exact_mod_cast this
    push_cast at this;linarith
   rw[E5]
   have F5:=Ou gM (CG d.JZ D.1).le
   rw[<- lh]
   linarith
def AA.Ar {X:ℕ} {l V Y z:G} (d:AA X l V Y z) (j:B d.J): (1/2:G)*(d.I j:G)^(d.r j/4)<=(d.Ac j:G)/\ (d.Ac j:G)<=(d.I j:G)^(d.r j/4)/\ (4/Y)*(((j.1:G)+1)*((j.1:G)+2))<=(d.Ac j:G)/\ (d.Ac j:G)<=(d.I j:G):=by
 obtain ⟨E3,_,bq,_,_⟩ :=BQ d.JZ d.Je d.JY d.BE;have JY:=d.JY
 have E6:(0:G)<(d.I j:G):=by
  exact_mod_cast (show 0< d.I j by have:=(d.Ad j).1;omega)
 have mE:(1:G)<=(d.I j:G):=by
  exact_mod_cast (show 1<=d.I j by have:=(d.Ad j).1;omega)
 have V5:(1/2:G)*d.K j<=log (d.I j:G):=by linarith[(d.Ad j).2.1,d.AJ j]
 have hexp_arg:
    1000*Ag V Y z*((j.1:G)+1)^2<=
      (d.r j/4)*log (d.I j:G):=by
  have O:=d.BX j;have uG:0<=d.r j:=(d.Af j).1.le;have qy:0<=Ag V Y z*((j.1:G)+1)^2:=by positivity
  nlinarith only[O,V5,uG,qy]
 have hPrpow_ge:
    exp (1000*Ag V Y z*((j.1:G)+1)^2)<=
      (d.I j:G)^(d.r j/4):=by
  rw[f1 E6];exact exp_le_exp.mpr (by linarith)
 have G8:(0:G)<=(j.1:G):=Gk j.1
 have hPrpow_big:
    (8/Y)*(((j.1:G)+1)*((j.1:G)+2))+2<=
      (d.I j:G)^(d.r j/4):=by
  have kS:=f6 (1000*Ag V Y z*((j.1:G)+1)^2);have hsq:((j.1:G)+1)*((j.1:G)+2)<=2*((j.1:G)+1)^2:=by nlinarith only[G8]
  have te:16/Y<=100*Ag V Y z:=by
    have H4:16/Y=(16/10:G)*(10/Y):=by ring
    have I5:0< 10/Y:=by positivity
    linarith
  have O:(8/Y)*(((j.1:G)+1)*((j.1:G)+2))<=
      100*Ag V Y z*((j.1:G)+1)^2:=by
    have o:=Ou hsq (show (0:G)<=8/Y by positivity)
    have h3:=Om te (a8 ((j.1:G)+1));have H4:(8/Y)*(2*((j.1:G)+1)^2)=(16/Y)*((j.1:G)+1)^2:=by ring
    linarith
  have br:(100:G)<=Ag V Y z*((j.1:G)+1)^2:=by nlinarith only[E3,G8]
  linarith
 have hPrpow_ge2:(2:G)<=(d.I j:G)^(d.r j/4):=by
  have:(0:G)<=(8/Y)*(((j.1:G)+1)*((j.1:G)+2)):=by positivity
  linarith
 have oE:1<=⌊(d.I j:G)^(d.r j/4)⌋₊ :=Gt (by linarith)
 have qx:d.Ac j= ⌊(d.I j:G)^(d.r j/4)⌋₊ :=max_eq_right oE
 have gP:(d.Ac j:G)<=(d.I j:G)^(d.r j/4):=by
  rw[qx];exact Gm (by positivity)
 have vJ:(1/2:G)*(d.I j:G)^(d.r j/4)<=(d.Ac j:G):=by have hlt:=Go ((d.I j:G)^(d.r j/4));rw[qx];linarith
 have pG:(d.Ac j:G)<=(d.I j:G):=by
  calc
    (d.Ac j:G)<=(d.I j:G)^(d.r j/4):=gP
    _<=(d.I j:G)^(1:G):=
        Ok mE (by linarith[(d.Af j).2,d.Je])
    _=(d.I j:G):=c6 _
 have sL:(4/Y)*(((j.1:G)+1)*((j.1:G)+2))<=(d.Ac j:G):=by
  have H4:(4/Y)*(((j.1:G)+1)*((j.1:G)+2))=
      (1/2:G)*((8/Y)*(((j.1:G)+1)*((j.1:G)+2))):=by ring
  linarith
 exact ⟨vJ,gP,sL,pG⟩
def AA.CD {X:ℕ} {l V Y z:G} (d:AA X l V Y z) (bm: ∀x Ov:G,2<=x->x<=Ov-> |(∑p∈(Ioc ⌊x⌋₊ ⌊Ov⌋₊).filter OU,(1:G)/(p:G))- log (log Ov/log x)| <=z/log x) (j:B d.J): (2/Y)*(((j.1:G)+1)*((j.1:G)+2))<=d.AB.AO j:=by
 obtain ⟨_,_,bq,xQ,_⟩ :=BQ d.JZ d.Je d.JY d.BE;have JY:=d.JY;have AI:=d.AI
 have xB:(2:G)<=(d.I j:G):=by
  exact_mod_cast (show 2<=d.I j by have:=(d.Ad j).1;omega)
 have vx:(d.I j:G)<=(d.AH j:G):=by exact_mod_cast (d.Bq j).le
 have hm:=bm (d.I j:G) (d.AH j:G) xB vx;rw[Ii,Ii,z7] at hm;have V5:(1/2:G)*d.K j<=log (d.I j:G):=by linarith[(d.Ad j).2.1,d.AJ j]
 have Z1:0< log (d.I j:G):=by linarith[d.AJ j]
 have hCM_err:z/log (d.I j:G)<=1:=by rw[i6 Z1];linarith[d.Bu j,xQ]
 have aV:
    (2/Y)*(((j.1:G)+1)*((j.1:G)+2))+1<=
      log (log (d.AH j:G)/log (d.I j:G)):=by
  by_cases hj:j.1+1< d.J
  · have hU:=(d.Aj j hj).2
    have hL:=(d.Aj j hj).1
    have K2:(1/2:G)*exp (Au Y j.1)<=
        log (d.AH j:G)/log (d.I j:G):=by
      rw[OD Z1];have V4:=(d.Ak j).2.1;have kQ:=(d.Ad j).2.2;rw[hU] at V4;unfold Bm at V4;rw[<- hL] at V4
      have gw:(2:G)<=exp (Au Y j.1):=by
        unfold Au;have h0:(0:G)<=2/Y*(((j.1:G)+1)*((j.1:G)+2)):=by positivity
        linarith[f6 (2/Y*(((j.1:G)+1)*((j.1:G)+2))+2)]
      have ev:=d.AJ j;nlinarith only[V4,kQ,gw,ev]
    have J4:=a7 (by positivity) K2
    rw[d6 (by norm_num) (f5 _).ne',j5,
      o1 (by norm_num) (by norm_num),z2] at J4
    unfold Au at J4
    linarith[BV]
  · let E:B d.J:= ⟨d.J-1,by have:=d.Bk;omega⟩
    have L9:j=E:=Hm (by dsimp[E];have:=j.isLt;omega)
    rw[L9]
    let T4:G:=min (l/8) (V/4)
    have Z5:0< T4:=v8 (by linarith[d.Ja]) (by linarith[d.JZ])
    have hlogQ_ge:(T4/2)*log (X:G)<=log (d.AH E:G):=by
      have V4:=(d.Ak E).2.1;rw[d.BA] at V4;have:(2:G)<=(T4/2)*log (X:G):=by have:=(OA Z5).mp d.Am;linarith
      linarith
    have kN:log (d.I E:G)<=(log (X:G))^((19:G)/20):=
      (d.Ad E).2.2.trans d.BS
    have K2:(T4/2)*(log (X:G))^((1:G)/20)<=
        log (d.AH E:G)/log (d.I E:G):=by
      have fd:0< log (d.I E:G):=by rw[<- L9];exact Z1
      rw[OD fd]
      have C6:log (X:G)=
          (log (X:G))^((1:G)/20)*(log (X:G))^((19:G)/20):=by rw[<- c2 AI];norm_num
      have O:=Ou kN
        (show (0:G)<=(T4/2)*(log (X:G))^((1:G)/20) by positivity)
      have o:(T4/2)*(log (X:G))^((1:G)/20)*
          (log (X:G))^((19:G)/20)=(T4/2)*log (X:G):=by rw[p9,<-C6]
      linarith
    have J4:=a7 (by positivity) K2
    rw[d6 (by positivity) (a9 AI _).ne',
      k6 AI] at J4
    have hJ_quad:
        (2/Y)*(((E.1:G)+1)*((E.1:G)+2))<=
          (1/40:G)*log (log (X:G)):=by
      have zF:(E.1:G)+1=(d.J:G):=by
        have:E.1+1=d.J:=by dsimp[E];have:=d.Bk;omega
        exact_mod_cast this
      have xI:(2:G)<=(d.J:G):=by exact_mod_cast d.Bk
      have O2:(d.J:G)*((d.J:G)+1)<=2*(d.J:G)^2:=by nlinarith only[xI]
      have hrho_le:(2/Y)*(2*(d.J:G)^2)<=
          (4/10:G)*Ag V Y z*(d.J:G)^2:=by
        have O:=Om bq (a8 (d.J:G));have H4:(2/Y)*(2*(d.J:G)^2)=(4/10:G)*((10/Y)*(d.J:G)^2):=by ring
        have hrew2:(4/10:G)*(Ag V Y z*(d.J:G)^2)=
            (4/10:G)*Ag V Y z*(d.J:G)^2:=by ring
        linarith
      have o:=Ou O2 (show (0:G)<=2/Y by positivity)
      have vF:(E.1:G)+2=(d.J:G)+1:=by linarith
      rw[zF,vF];have qy:0<=Ag V Y z*(d.J:G)^2:=by have:=(BQ d.JZ d.Je d.JY d.BE).1;positivity
      have yM:(4/10:G)*Ag V Y z*(d.J:G)^2=
          (4/1000:G)*(100*Ag V Y z*(d.J:G)^2):=by ring
      have eS:100*Ag V Y z*(d.J:G)^2=
          100*(Ag V Y z*(d.J:G)^2):=by ring
      linarith[d.BZ]
    have hlog_eps: -|log (T4/2)| <=log (T4/2):=neg_abs_le _
    linarith[d.BH]
 change (2/Y)*(((j.1:G)+1)*((j.1:G)+2))<=
  ∑p∈(Ioc (d.I j) (d.AH j)).filter OU,(1:G)/(p:G)
 linarith
def AA.Bn {X:ℕ} {l V Y z:G} (d:AA X l V Y z): (d.AB.H d.AB.y:G)^2* (log (d.AB.Q d.AB.y:G)+1)^2* (d.AB.P d.AB.y:G)^ (-(2*d.AB.α d.AB.y))<=Y:=by
 obtain ⟨E3,S1,bq,_,S0⟩ :=BQ d.JZ d.Je d.JY d.BE;let C0:=Ag V Y z;change 100<=C0 at E3;let j0:B d.J:= ⟨0,by have:=d.Bk;omega⟩
 have JZ:=d.JZ;have JY:=d.JY;have NM:d.AB.α d.AB.y=V/2:=by dsimp[AA.AB,AC.y,AA.Kg,CA];ring
 change (d.Ac j0:G)^2*(log (d.AH j0:G)+1)^2*
    (d.I j0:G)^(-(2*d.AB.α d.AB.y))<=Y
 rw[NM]
 have M0:(0:G)<(d.I j0:G):=by
  exact_mod_cast (show 0< d.I j0 by have:=(d.Ad j0).1;omega)
 have gs:d.r j0=V/2:=by simp[AA.r,j0]
 have sM:(d.Ac j0:G)<=(d.I j0:G)^(V/8):=by
  have h:=(d.Ar j0).2.1;rw[gs] at h;simpa[show V/2/4=V/8 by ring] using h
 have hH0_sq:(d.Ac j0:G)^2<=(d.I j0:G)^(V/4):=by
  calc
    (d.Ac j0:G)^2<=((d.I j0:G)^(V/8))^2:=
      OH (Gk _) sM 2
    _=(d.I j0:G)^(V/4):=by rw[<- b8,<-c7 M0.le];congr 1;ring
 have gI:0< log (d.AH j0:G)+1:=by
  have:0<=log (d.AH j0:G):=d3 (by
    exact_mod_cast (show 1<=d.AH j0 by have:=(d.Ak j0).1;omega))
  linarith
 have hgapL0:10000*C0<=(V/2)*d.K j0:=by have h:=d.BX j0;rw[gs] at h;simp only[j0,HX] at h;linarith
 have hlogQ0_le:log (log (d.AH j0:G)+1)<=(V/16)*d.K j0:=by
  have lg:j0.1+1< d.J:=by dsimp[j0];have:=d.Bk;omega
  have zu:d.AW j0=Bm V Y z 0:=(d.Aj j0 lg).2;have xE:d.K j0=Ae V Y z 0:=(d.Aj j0 lg).1
  have sr:log (d.AH j0:G)+1<=2*exp (Au Y 0)*d.K j0:=by
    have O:=(d.Ak j0).2.2;rw[zu] at O;unfold Bm at O;rw[<- xE] at O;have o:(1:G)<=exp (Au Y 0):=r1 (by unfold Au;positivity)
    have h3:=d.AJ j0;nlinarith only[O,o,h3]
  have pz:0< d.K j0:=by linarith[d.AJ j0]
  have J4:=a7 gI sr
  rw[d6 (by positivity) pz.ne',
    d6 (by norm_num) (f5 _).ne',j5] at J4
  have hM0_le:Au Y 0<=2*C0:=by
    unfold Au;simp only[HX];have H4:2/Y*((0+1:G)*(0+2))=(4/10:G)*(10/Y):=by ring
    have I5:0< 10/Y:=by positivity
    linarith
  have hlogL0:log (d.K j0)<=(V/32)*d.K j0+log (32/V):=by
    have h:=CW pz (show 0< V/32 by positivity)
    simpa[one_div_div] using h
  have hlog32:log (32/V)<=C0:=
    (a7 (by positivity) (by gcongr;norm_num)).trans S1
  have ke:(V/2)*d.K j0=16*((V/32)*d.K j0):=by ring
  have eS:(V/16)*d.K j0=2*((V/32)*d.K j0):=by ring
  linarith[BV]
 have hQ0_sq_le:(log (d.AH j0:G)+1)^2<=Y*(d.I j0:G)^(3*V/4):=by
  have kJ:
      log ((log (d.AH j0:G)+1)^2)<=
        log (Y*(d.I j0:G)^(3*V/4)):=by
    rw[f4,d6 JY.ne' (a9 M0 _).ne',
      k6 M0]
    push_cast;have iy:(1/2:G)*d.K j0<=log (d.I j0:G):=by linarith[(d.Ad j0).2.1,d.AJ j0]
    have dJ: -C0<=log Y:=by
      have h:=S0;rw[o1 (by norm_num) JY.ne',z2,z9] at h
      linarith
    have hP_lo:(3/4:G)*((V/2)*d.K j0)<=
        (3*V/4)*log (d.I j0:G):=by
      have O:=Ou iy (show (0:G)<=3*V/4 by positivity)
      have H4:(3*V/4)*((1/2:G)*d.K j0)=
          (3/4:G)*((V/2)*d.K j0):=by ring
      linarith
    have eS:(V/16)*d.K j0=(1/8:G)*((V/2)*d.K j0):=by ring
    linarith
  have E7:=exp_le_exp.mpr kJ
  rw[g4 (i8 gI),
    g4 (l5 JY (a9 M0 _))] at E7
  exact E7
 have eT:
    (d.I j0:G)^(V/4)*(d.I j0:G)^(3*V/4)*
      (d.I j0:G)^(-(2*(V/2)))=1:=by
  rw[<- c2 M0,<-c2 M0];have:V/4+3*V/4+ -(2*(V/2))=0:=by ring
  rw[this,u0]
 calc
   (d.Ac j0:G)^2*(log (d.AH j0:G)+1)^2*
       (d.I j0:G)^(-(2*(V/2)))
     <=(d.I j0:G)^(V/4)*(Y*(d.I j0:G)^(3*V/4))*
         (d.I j0:G)^(-(2*(V/2))):=by gcongr
   _=Y*((d.I j0:G)^(V/4)*(d.I j0:G)^(3*V/4)*
         (d.I j0:G)^(-(2*(V/2)))):=by ring
   _=Y:=by rw[eT,e3]
def AA.Bt {X:ℕ} {l V Y z:G}
  (d:AA X l V Y z) (j:B d.J) (hj:0< j.1):
  let D:B d.J:= ⟨j.1-1,by omega⟩
  (d.AB.Q D:G)<=
    (d.AB.P j:G)^((d.AB.α j-d.AB.α D)/4):=by
 dsimp only;let D:B d.J:= ⟨j.1-1,by omega⟩
 have KF:d.AB.α j-d.AB.α D=d.r j:=by
  dsimp[AA.AB,AA.Kg,AA.r,D];rw[f2 hj];have O1:j.1=(j.1-1)+1:=by omega
  conv_lhs=>rw[O1]
  exact CV V (j.1-1)
 rw[KF]
 have E6:(0:G)<(d.I j:G):=by
  exact_mod_cast (show 0< d.I j by have:=(d.Ad j).1;omega)
 have J5:(0:G)<(d.AH D:G):=by
  exact_mod_cast (show 0< d.AH D by have:=(d.Ak D).1;omega)
 have N8:=(d.Af j).1;have O:=d.BB j hj
 have o:d.AW D<=(d.r j/16)*d.K j:=by
  have F5:=Ou O (show (0:G)<=d.r j/16 by positivity)
  have L0:(d.r j/16)*((16/d.r j)*d.AW D)=d.AW D:=by have:=N8.ne';field_simp
  linarith
 have O6:(1/2:G)*d.K j<=log (d.I j:G):=by linarith[(d.Ad j).2.1,d.AJ j]
 have D3:log (d.AH D:G)<=(d.r j/4)*log (d.I j:G):=by
  have V4:=(d.Ak D).2.2;have ys:=Ou O6 (show (0:G)<=d.r j/4 by positivity)
  have H4:(d.r j/4)*((1/2:G)*d.K j)=
      2*((d.r j/16)*d.K j):=by ring
  have wc:0<=(d.r j/16)*d.K j:=by have:=d.AJ j;positivity
  linarith
 have E7:=exp_le_exp.mpr D3;rw[g4 J5] at E7;change (d.AH D:G)<=(d.I j:G)^(d.r j/4);rwa[f1 E6,f3]
def AA.Bs {X:ℕ} {l V Y z:G}
  (d:AA X l V Y z) (j:B d.J) (hj:0< j.1):
  d.AB.BN j hj<=d.AB.H ⟨j.1-1,by change j.1-1< d.J;omega⟩ :=by
 have E3:=(BQ d.JZ d.Je d.JY d.BE).1;dsimp only[AC.BN,AA.AB];let D:B d.J:= ⟨j.1-1,by omega⟩
 have E5:d.r j=AT V D.1:=by simp[AA.r,hj,D]
 have S6:d.r D=2*d.r j:=by
  rw[E5];dsimp[AA.r,D];split_ifs with h0
  · unfold AT
    have C9:j.1-1-1+2=j.1:=by omega
    have lW:j.1-1+2=j.1+1:=by omega
    rw[C9,lW,k9];field_simp
  · have yd:j.1-1=0:=by omega
    rw[yd];unfold AT;norm_num;ring
 have K8:(1/2:G)*d.K D<=log (d.I D:G):=by linarith[(d.Ad D).2.1,d.AJ D]
 have U2:(2:G)<=log (d.I D:G):=by linarith[d.AJ D]
 have hk_le_L:
    ((⌊log (d.I j:G)/log (d.I D:G)⌋₊ +1:ℕ):G)<=d.K j:=by
  have am:(⌊log (d.I j:G)/log (d.I D:G)⌋₊ :G)<=
      log (d.I j:G)/log (d.I D:G):=Gm
    (f9 (by linarith[(d.Ad j).2.1,d.AJ j]) (by linarith))
  have I6:log (d.I j:G)/log (d.I D:G)<=d.K j/2:=
    Nz (by linarith[d.AJ j]) (d.Ad j).2.2 (by norm_num) U2
  push_cast;linarith[d.AJ j]
 have hL_le_exp:d.K j<=exp ((d.r j/32)*d.K D):=by rw[E5];exact (d.Ao j hj).2
 have X4:(0:G)<(d.I D:G):=by
  exact_mod_cast (show 0< d.I D by have:=(d.Ad D).1;omega)
 have sO:exp ((d.r j/32)*d.K D)<=(d.Ac D:G):=by
  have xL:=(d.Ar D).1;have N8:=(d.Af j).1
  have O:(d.r j/32)*d.K D+1<=
      (d.r D/4)*log (d.I D:G):=by
    rw[S6];have P4:=d.BX D;rw[S6] at P4;have h100:(100:G)<=Ag V Y z*((D.1:G)+1)^2:=by have:(0:G)<=(D.1:G):=Gk _;nlinarith only[E3,this]
    have F5:=Ou K8
      (show (0:G)<=2*d.r j/4 by positivity)
    have ke:(2*d.r j/4)*((1/2:G)*d.K D)=
        (1/8:G)*(2*d.r j*d.K D):=by ring
    have eS:(d.r j/32)*d.K D=
        (1/64:G)*(2*d.r j*d.K D):=by ring
    linarith
  have V9:exp 1*exp ((d.r j/32)*d.K D)<=
      (d.I D:G)^(d.r D/4):=by
    rw[<- u3,f1 X4];exact exp_le_exp.mpr (by linarith)
  have xl:(2:G)<=exp 1:=by linarith[f6 (1:G)]
  have uP:0< exp ((d.r j/32)*d.K D):=f5 _;nlinarith only[xL,V9,xl,uP]
 exact_mod_cast (hk_le_L.trans (hL_le_exp.trans sO))
def AA.Bf {X:ℕ} {l V Y z:G}
  (d:AA X l V Y z) (j:B d.J) (hj:0< j.1):
  let D:B d.J:= ⟨j.1-1,by omega⟩
  (d.AB.AP j)^2*(d.AB.AP D)*
    ((OV (2*d.AB.BN j hj):G))*(d.AB.Q D:G)*
    (d.AB.P j:G)^(-2*(d.AB.α j-d.AB.α D))<=
    Y/(2:G)^(j.1+1):=by
 obtain ⟨E3,S1,bq,_,S0⟩ :=BQ d.JZ d.Je d.JY d.BE;let C0:=Ag V Y z;change 100<=C0 at E3;dsimp only[AC.AP,AC.BN];let D:B d.J:= ⟨j.1-1,by omega⟩
 let L1:ℕ:= ⌊log (d.I j:G)/log (d.I D:G)⌋₊ +1
 have KF:d.AB.α j-d.AB.α D=d.r j:=by
  dsimp[AA.AB,AA.Kg,AA.r,D];rw[f2 hj];have O1:j.1=(j.1-1)+1:=by omega
  conv_lhs=>rw[O1]
  exact CV V (j.1-1)
 rw[KF]
 change ((d.Ac j:G)*(log (d.AH j:G)+1))^2*
    ((d.Ac D:G)*(log (d.AH D:G)+1))*
    ((OV (2*L1):G))*(d.AH D:G)*
    (d.I j:G)^(-2*d.r j)<=Y/(2:G)^(j.1+1)
 have JZ:=d.JZ;have JY:=d.JY;have E5:d.r j=AT V D.1:=by simp[AA.r,hj,D]
 have N8:0< d.r j:=(d.Af j).1
 have E6:(0:G)<(d.I j:G):=by
  exact_mod_cast (show 0< d.I j by have:=(d.Ad j).1;omega)
 have O6:(1/2:G)*d.K j<=log (d.I j:G):=by linarith[(d.Ad j).2.1,d.AJ j]
 have K8:(1/2:G)*d.K D<=log (d.I D:G):=by linarith[(d.Ad D).2.1,d.AJ D]
 have mQ:d.K D<=d.K j:=by
  have O:=d.BB j hj;have vW:(16:G)<=16/d.r j:=by rw[OD N8];linarith[(d.Af j).2,d.Je]
  have xv:=d.Aq D;have xF:=d.AJ D;nlinarith only[O,vW,xv,xF]
 have vI:(d.Ac j:G)^2<=(d.I j:G)^(d.r j/2):=by
  calc
    (d.Ac j:G)^2<=((d.I j:G)^(d.r j/4))^2:=
      OH (Gk _) (d.Ar j).2.1 2
    _=(d.I j:G)^(d.r j/2):=by rw[<- b8,<-c7 E6.le];congr 1;ring
 have fE:(d.AH D:G)<=(d.I j:G)^(d.r j/8):=by
  have J5:(0:G)<(d.AH D:G):=by
    exact_mod_cast (show 0< d.AH D by have:=(d.Ak D).1;omega)
  have O:=d.BB j hj
  have o:d.AW D<=(d.r j/16)*d.K j:=by
    have F5:=Ou O (show (0:G)<=d.r j/16 by positivity)
    have L0:(d.r j/16)*((16/d.r j)*d.AW D)=d.AW D:=by have:=N8.ne';field_simp
    linarith
  have D3:log (d.AH D:G)<=(d.r j/8)*log (d.I j:G):=by
    have V4:=(d.Ak D).2.2;have ys:=Ou O6 (show (0:G)<=d.r j/8 by positivity)
    have H4:(d.r j/8)*((1/2:G)*d.K j)=
        (d.r j/16)*d.K j:=by ring
    linarith
  have E7:=exp_le_exp.mpr D3;rw[g4 J5] at E7;rwa[f1 E6,f3]
 have hVQ':(d.Ac D:G)*(log (d.AH D:G)+1)*(d.AH D:G)<=
    (d.I j:G)^(3*d.r j/8):=by
  have hH'Q':(d.Ac D:G)<=(d.AH D:G):=
    (d.Ar D).2.2.2.trans (by exact_mod_cast (d.Bq D).le)
  have hlogQ':log (d.AH D:G)+1<=(d.AH D:G):=
    Ej (by exact_mod_cast (show 1<=d.AH D by have:=(d.Ak D).1;omega))
  have bX:0<=log (d.AH D:G)+1:=by
    have:0<=log (d.AH D:G):=d3
      (by exact_mod_cast (show 1<=d.AH D by have:=(d.Ak D).1;omega))
    linarith
  calc
    (d.Ac D:G)*(log (d.AH D:G)+1)*(d.AH D:G)
      <=(d.AH D:G)*(d.AH D:G)*(d.AH D:G):=by gcongr
    _=(d.AH D:G)^3:=by ring
    _<=((d.I j:G)^(d.r j/8))^3:=
        OH (Gk _) fE 3
    _=(d.I j:G)^(3*d.r j/8):=by rw[<- b8,<-c7 E6.le];congr 1;ring
 have as:((OV (2*L1):G))<=(d.I j:G)^(d.r j/3):=by
  have lb:1<=2*L1:=by omega
  have R4:(0:G)<((OV (2*L1):G)):=by exact_mod_cast Hq _
  have nm:((2*L1:ℕ):G)<=6*(d.K j/d.K D):=by
    have dg:0< d.K D:=by linarith[d.AJ D]
    have am:(⌊log (d.I j:G)/log (d.I D:G)⌋₊ :G)<=
        log (d.I j:G)/log (d.I D:G):=
      Gm (f9 (by linarith[d.AJ j]) (by linarith[d.AJ D]))
    have I6:log (d.I j:G)/log (d.I D:G)<=
        2*(d.K j/d.K D):=by
      calc
        log (d.I j:G)/log (d.I D:G)
          <=d.K j/((1/2:G)*d.K D):=
            Nz (by linarith[d.AJ j]) (d.Ad j).2.2 (by positivity) K8
        _=2*(d.K j/d.K D):=by ring
    have cj:(1:G)<=d.K j/d.K D:=(r2 dg).mpr mQ
    have E8:((2*L1:ℕ):G)=
        2*((⌊log (d.I j:G)/log (d.I D:G)⌋₊ :G)+1):=by dsimp[L1];push_cast;ring
    linarith
  have oi:log ((2*L1:ℕ):G)<=(d.r j/24)*d.K D:=by
    have pA:(1:G)<=d.K D:=by linarith[d.AJ D]
    have pN:((2*L1:ℕ):G)<=6*exp ((d.r j/32)*d.K D):=by
      calc
        ((2*L1:ℕ):G)<=6*(d.K j/d.K D):=nm
        _<=6*d.K j:=by
            gcongr;exact l1 (by linarith[d.AJ j]) pA
        _<=6*exp ((d.r j/32)*d.K D):=by gcongr;rw[E5];exact (d.Ao j hj).2
    have J4:=a7 (by exact_mod_cast (show 0< 2*L1 by omega)) pN
    rw[d6 (by norm_num) (f5 _).ne',j5] at J4
    have hlog6:log 6<=6:=CB (by norm_num)
    have J2:D.1+1< d.J:=by dsimp[D];have:=j.isLt;omega
    have P4:=Bz d.JZ d.Je d.JY d.BE D.1;rw[<-(d.Aj D J2).1,<-E5] at P4;have br:(100:G)<=C0*((D.1:G)+2)^2:=by have:(0:G)<=(D.1:G):=Gk _;nlinarith only[E3,this]
    have ke:(d.r j/32)*d.K D=(1/32:G)*(d.r j*d.K D):=by ring
    have eS:(d.r j/24)*d.K D=(1/24:G)*(d.r j*d.K D):=by ring
    dsimp[C0] at br;linarith
  have kK:log ((OV (2*L1):G))<=
      (d.r j/3)*log (d.I j:G):=by
    have O:=Ei lb
    have o:((2*L1:ℕ):G)*log ((2*L1:ℕ):G)<=
        (6*(d.K j/d.K D))*((d.r j/24)*d.K D):=
      b1 nm oi
        (d3 (by exact_mod_cast lb))
        (by have:=d.AJ j;have:=d.AJ D;positivity)
    have h3:(6*(d.K j/d.K D))*((d.r j/24)*d.K D)=
        (d.r j/4)*d.K j:=by
      have hL'_ne:d.K D≠0:=by linarith[d.AJ D]
      field_simp;ring
    have h4:(d.r j/4)*d.K j<=(d.r j/3)*log (d.I j:G):=by
      have ix:(3/4:G)*d.K j<=log (d.I j:G):=by linarith[(d.Ad j).2.1,d.AJ j]
      have F5:=Ou ix (show (0:G)<=d.r j/3 by positivity)
      have H4:(d.r j/3)*((3/4:G)*d.K j)=(d.r j/4)*d.K j:=by ring
      linarith
    linarith
  have E7:=exp_le_exp.mpr kK;rw[g4 R4] at E7;rwa[f1 E6,f3 (log _)]
 have hlogQ_sq:(log (d.AH j:G)+1)^2<=
    (Y/(2:G)^(j.1+1))*(d.I j:G)^(d.r j/2):=by
  have J5:0< log (d.AH j:G)+1:=by
    have:0<=log (d.AH j:G):=d3
      (by exact_mod_cast (show 1<=d.AH j by have:=(d.Ak j).1;omega))
    linarith
  have E0:0< d.K j:=by linarith[d.AJ j]
  have uF:10000*C0*((j.1:G)+1)^2<=d.r j*d.K j:=d.BX j
  have gm:log (d.K j)<=(d.r j/30)*d.K j:=by
    have O:=CW E0 (show 0< d.r j/40 by positivity)
    have o:log (1/(d.r j/40))=
        log (40/V)+((D.1+2:ℕ):G)*log 2:=by
      have G0:1/(d.r j/40)=(40/V)*(2:G)^(D.1+2):=by rw[E5];unfold AT;field_simp
      rw[G0,d6 (by positivity) (by positivity),f4]
    have h3:log (40/V)<=C0:=
      (a7 (by positivity) (by gcongr;norm_num)).trans S1
    have lh:((D.1+2:ℕ):G)=(j.1:G)+1:=by
      have O:D.1+2=j.1+1:=by dsimp[D];omega
      rw[O];push_cast;rfl
    have h4:((D.1+2:ℕ):G)*log 2<=(j.1:G)+1:=by rw[lh];nlinarith only[BV]
    have G8:(0:G)<=(j.1:G):=Gk _;have fS:(1:G)<=((j.1:G)+1)^2:=by nlinarith only[G8]
    have U3:(j.1:G)+1<=((j.1:G)+1)^2:=by nlinarith only[G8]
    have h5:log (1/(d.r j/40))<=2*C0*((j.1:G)+1)^2:=by rw[o];nlinarith only[E3,h3,h4,fS,U3]
    have ke:(d.r j/40)*d.K j=(1/40:G)*(d.r j*d.K j):=by ring
    have eS:(d.r j/30)*d.K j=(1/30:G)*(d.r j*d.K j):=by ring
    have wt:10000*C0*((j.1:G)+1)^2=
        5000*(2*C0*((j.1:G)+1)^2):=by ring
    have rH:0<=d.r j*d.K j:=by positivity
    linarith
  have rs:log (log (d.AH j:G)+1)<=(d.r j/12)*d.K j:=by
    have hsc_30:(d.r j/30)*d.K j=(1/30:G)*(d.r j*d.K j):=by ring
    have qT:(d.r j/12)*d.K j=(1/12:G)*(d.r j*d.K j):=by ring
    by_cases T7:j.1+1< d.J
    · have X1:log (d.AH j:G)+1<=2*exp (Au Y j.1)*d.K j:=by
        have O:=(d.Ak j).2.2;rw[(d.Aj j T7).2] at O;unfold Bm at O;rw[<-(d.Aj j T7).1] at O
        have o:(1:G)<=exp (Au Y j.1):=
          r1 (by unfold Au;positivity)
        have h3:=d.AJ j;nlinarith only[O,o,h3]
      have J4:=a7 J5 X1
      rw[d6 (by positivity) E0.ne',
        d6 (by norm_num) (f5 _).ne',j5] at J4
      have gK:Au Y j.1<=2*C0*((j.1:G)+1)^2:=by
        unfold Au;have G8:(0:G)<=(j.1:G):=Gk _;have hsq:((j.1:G)+1)*((j.1:G)+2)<=2*((j.1:G)+1)^2:=by nlinarith only[G8]
        have eA:4/Y<=C0:=by
          have H4:4/Y=(4/10:G)*(10/Y):=by ring
          have:0< 10/Y:=by positivity
          linarith
        have O:=Ou hsq (show (0:G)<=2/Y by positivity)
        have o:=Om eA (a8 ((j.1:G)+1))
        have H4:(2/Y)*(2*((j.1:G)+1)^2)=
            (4/Y)*((j.1:G)+1)^2:=by ring
        have br:(2:G)<=C0*((j.1:G)+1)^2:=by nlinarith only[E3,G8]
        linarith
      have cj:(1:G)<=C0*((j.1:G)+1)^2:=by have:(0:G)<=(j.1:G):=Gk _;nlinarith only[E3,this]
      linarith[BV]
    · have L9:j= ⟨d.J-1,by have:=d.Bk;omega⟩ :=
        Hm (by dsimp only;have:=j.isLt;omega)
      have X1:log (d.AH j:G)+1<=2*(d.K j)^2:=by
        have O:log (d.AH j:G)<=(l/8)*log (X:G):=by
          have h:=(d.Ak j).2.2;have hU:d.AW j=min (l/8) (V/4)*log (X:G):=by rw[L9,d.BA]
          have bA:min (l/8) (V/4)<=l/8:=j2 _ _;nlinarith only[h,hU,bA,d.AI]
        have AI:=d.AI
        have V3:log (X:G)<=(d.K j)^2:=by
          have hr:=e5 (by positivity) d.Az
            (show (0:G)<=21/19 by norm_num)
          rw[<- c7 AI.le,
            show ((19:G)/21)*(21/19)=1 by norm_num,c6] at hr
          rw[<- L9] at hr;have mN:(1:G)<=d.K j:=by linarith[d.AJ j]
          have o:(d.K j)^((21:G)/19)<=(d.K j)^(2:G):=
            Ok mN (by norm_num)
          rw[rpow_two] at o;exact hr.trans o
        have ev:=d.AJ j;have Lv:(l/8)*log (X:G)<=log (X:G):=by nlinarith only[d.Ja,d.Jb,AI]
        nlinarith only[O,V3,ev,Lv]
      have J4:=a7 J5 X1
      rw[d6 (by norm_num) (i8 E0).ne',f4] at J4
      have cj:(1:G)<=(1/1000:G)*(d.r j*d.K j):=by
        have:(0:G)<=(j.1:G):=Gk _;have br:(100:G)<=C0*((j.1:G)+1)^2:=by nlinarith only[E3,this]
        linarith
      push_cast at J4
      linarith[BV]
  have Z0:
      log ((log (d.AH j:G)+1)^2)<=
        log ((Y/(2:G)^(j.1+1))*(d.I j:G)^(d.r j/2)):=by
    rw[f4,
      d6 (by positivity) (a9 E6 _).ne',
      o1 JY.ne' (by positivity),f4,k6 E6]
    have dJ: -C0<=log Y:=by
      have h:=S0;rw[o1 (by norm_num) JY.ne',z2,z9] at h
      linarith
    have zU:((j.1:G)+1)*log 2<=(j.1:G)+1:=by nlinarith only[BV]
    have G8:(0:G)<=(j.1:G):=Gk _;have fS:(1:G)<=((j.1:G)+1)^2:=by nlinarith only[G8]
    have U3:(j.1:G)+1<=((j.1:G)+1)^2:=by nlinarith only[G8]
    have wE:C0+((j.1:G)+1)<=2*C0*((j.1:G)+1)^2:=by nlinarith only[E3,fS,U3]
    have kO:(d.r j/4)*d.K j<=(d.r j/2)*log (d.I j:G):=by
      have F5:=Ou O6 (show (0:G)<=d.r j/2 by positivity)
      have H4:(d.r j/2)*((1/2:G)*d.K j)=(d.r j/4)*d.K j:=by ring
      linarith
    have qT:(d.r j/12)*d.K j=(1/12:G)*(d.r j*d.K j):=by ring
    have hsc_4:(d.r j/4)*d.K j=(1/4:G)*(d.r j*d.K j):=by ring
    have nK:10000*C0*((j.1:G)+1)^2=
        5000*(2*C0*((j.1:G)+1)^2):=by ring
    push_cast;linarith
  have E7:=exp_le_exp.mpr Z0
  rw[g4 (i8 J5),
    g4 (l5 (by positivity) (a9 E6 _))] at E7
  exact E7
 have sB:(1:G)<=(d.I j:G):=by
  exact_mod_cast (show 1<=d.I j by have:=(d.Ad j).1;omega)
 have hG:
    (d.I j:G)^(d.r j/2)*(d.I j:G)^(d.r j/2)*
      (d.I j:G)^(3*d.r j/8)*(d.I j:G)^(d.r j/3)*
      (d.I j:G)^(-2*d.r j)<=1:=by
  rw[<- c2 E6,<-c2 E6,<-c2 E6,
    <-c2 E6]
  have bd:
      d.r j/2+d.r j/2+3*d.r j/8+d.r j/3+
        -2*d.r j<=0:=by linarith
  calc
    (d.I j:G)^(d.r j/2+d.r j/2+3*d.r j/8+
        d.r j/3+ -2*d.r j)
      <=(d.I j:G)^(0:G):=Ok sB bd
    _=1:=u0 _
 have H4:
    ((d.Ac j:G)*(log (d.AH j:G)+1))^2*
      ((d.Ac D:G)*(log (d.AH D:G)+1))*
      ((OV (2*L1):G))*(d.AH D:G)*
      (d.I j:G)^(-2*d.r j)=
    (d.Ac j:G)^2*(log (d.AH j:G)+1)^2*
      ((d.Ac D:G)*(log (d.AH D:G)+1)*(d.AH D:G))*
      ((OV (2*L1):G))*(d.I j:G)^(-2*d.r j):=by ring
 rw[H4]
 calc
   (d.Ac j:G)^2*(log (d.AH j:G)+1)^2*
       ((d.Ac D:G)*(log (d.AH D:G)+1)*(d.AH D:G))*
       ((OV (2*L1):G))*(d.I j:G)^(-2*d.r j)
     <=(d.I j:G)^(d.r j/2)*
         ((Y/(2:G)^(j.1+1))*(d.I j:G)^(d.r j/2))*
         (d.I j:G)^(3*d.r j/8)*
         (d.I j:G)^(d.r j/3)*
         (d.I j:G)^(-2*d.r j):=by
       have ug:0<=(d.Ac D:G)*(log (d.AH D:G)+1)*(d.AH D:G):=by
         have:0<=log (d.AH D:G):=d3
           (by exact_mod_cast (show 1<=d.AH D by have:=(d.Ak D).1;omega))
         positivity
       gcongr
   _=(Y/(2:G)^(j.1+1))*
         ((d.I j:G)^(d.r j/2)*(d.I j:G)^(d.r j/2)*
           (d.I j:G)^(3*d.r j/8)*(d.I j:G)^(d.r j/3)*
           (d.I j:G)^(-2*d.r j)):=by ring
   _<=(Y/(2:G)^(j.1+1))*1:=
       Ou hG (by positivity)
   _=Y/(2:G)^(j.1+1):=e3 _
def AA.BY {X:ℕ} {l V Y z:G} (d:AA X l V Y z): (log (X:G))^((9:G)/10)<= log (d.AB.P d.AB.Ax:G):=by
 let E:B d.J:= ⟨d.J-1,by have:=d.Bk;omega⟩
 have qg:d.AB.Ax=E:=Hm rfl;rw[qg];change (log (X:G))^((9:G)/10)<=log (d.I E:G);have kQ:=(d.Ad E).2.1
 have C6:(log (X:G))^((19:G)/21)=
    (log (X:G))^((1:G)/210)*(log (X:G))^((9:G)/10):=by rw[<- c2 d.AI];congr 1;norm_num
 have iK:(1:G)<=(log (X:G))^((9:G)/10):=
  n5 (by linarith[d.Bo]) (by norm_num)
 nlinarith only[kQ,d.Az,C6,d.Bv,iK]
def AA.Bx {X:ℕ} {l V Y z:G} (d:AA X l V Y z): d.AB.Av<=d.AB.H d.AB.Ax:=by
 have E3:=(BQ d.JZ d.Je d.JY d.BE).1;have AI:=d.AI;have JZ:=d.JZ;let E:B d.J:= ⟨d.J-1,by have:=d.Bk;omega⟩
 have qg:d.AB.Ax=E:=Hm rfl;dsimp only[AC.Av];rw[qg];change ⌈log (X:G)/log (d.I E:G)⌉₊ <=d.Ac E;have V5:(log (X:G))^((9:G)/10)<=log (d.I E:G):=by have h:=d.BY;rw[qg] at h;exact h
 have go:(⌈log (X:G)/log (d.I E:G)⌉₊ :G)<=
    2*(log (X:G))^((1:G)/10):=by
  have qo:(⌈log (X:G)/log (d.I E:G)⌉₊ :G)<
      log (X:G)/log (d.I E:G)+1:=
    JL (f9 AI.le (by positivity))
  have I6:log (X:G)/log (d.I E:G)<=
      (log (X:G))^((1:G)/10):=by
    calc
      log (X:G)/log (d.I E:G)
        <=log (X:G)/(log (X:G))^((9:G)/10):=
          a5 AI.le (by positivity) V5
      _=(log (X:G))^((1:G)/10):=by
          have O:log (X:G)/(log (X:G))^((9:G)/10)=
              (log (X:G))^((1:G)-(9:G)/10):=by rw[k8 AI,c6]
          rw[O];congr 1;norm_num
  have iK:(1:G)<=(log (X:G))^((1:G)/10):=
    n5 (by linarith[d.Bo]) (by norm_num)
  linarith
 have tc:(2:G)^d.J<=(log (X:G))^((1:G)/100):=by
  have vE:(d.J:G)<=(1/100:G)*log (log (X:G)):=by
    have sH:(1:G)<=(d.J:G):=by exact_mod_cast (show 1<=d.J by have:=d.Bk;omega)
    have mT:(d.J:G)<=(d.J:G)^2:=by nlinarith only[sH]
    nlinarith only[d.BZ,E3,mT]
  have D3:log ((2:G)^d.J)<=(1/100:G)*log (log (X:G)):=by rw[f4];nlinarith only[vE,BV]
  have E7:=exp_le_exp.mpr D3;rw[g4 (by positivity)] at E7
  rwa[f1 AI,f3]
 have hgapL_ge:V/(log (X:G))^((1:G)/100)<=d.r E:=by
  have E5:d.r E=V/(2:G)^d.J:=by
    dsimp[AA.r,E];rw[f2 (by have:=d.Bk;omega)]
    unfold AT;congr 2;have:=d.Bk;omega
  rw[E5];exact a5 JZ.le (by positivity) tc
 have oT:4*(log (X:G))^((1:G)/10)<=
    (d.r E/4)*log (d.I E:G):=by
  calc
    4*(log (X:G))^((1:G)/10)
      <=((V/4)*(log (X:G))^((79:G)/100))*
          (log (X:G))^((1:G)/10):=by
        have O:=Ou d.CH (show (0:G)<=V/4 by positivity)
        have o:(V/4)*(16/V)=4:=by field_simp;norm_num
        have h3:(4:G)<=(V/4)*(log (X:G))^((79:G)/100):=by linarith
        exact Om h3 (by positivity)
    _=(V/(log (X:G))^((1:G)/100)/4)*
          (log (X:G))^((9:G)/10):=by
        have C9:(log (X:G))^((79:G)/100)*(log (X:G))^((1:G)/10)=
            (log (X:G))^((9:G)/10)/(log (X:G))^((1:G)/100):=by rw[<- c2 AI,<-k8 AI];congr 1;norm_num
        rw[p9,C9];ring
    _<=(d.r E/4)*log (d.I E:G):=by have:0<=d.r E:=(d.Af E).1.le;gcongr
 have E6:(0:G)<(d.I E:G):=by
  exact_mod_cast (show 0< d.I E by have:=(d.Ad E).1;omega)
 have mV:2*(log (X:G))^((1:G)/10)<=(d.Ac E:G):=by
  have hH:=(d.Ar E).1
  have E7:4*(log (X:G))^((1:G)/10)<=(d.I E:G)^(d.r E/4):=by
    rw[f1 E6];have kS:=f6 (4*(log (X:G))^((1:G)/10))
    have K5:exp (4*(log (X:G))^((1:G)/10))<=
        exp (log (d.I E:G)*(d.r E/4)):=
      exp_le_exp.mpr (by linarith[oT])
    linarith
  linarith
 exact_mod_cast (go.trans mV)
def AA.Bi {X:ℕ} {l V Y z:G} (d:AA X l V Y z): d.AB.AP d.AB.Ax<=(X:G)^(V/2):=by
 have JZ:=d.JZ;have AG:=d.AG;have BK:=d.BK;let E:B d.J:= ⟨d.J-1,by have:=d.Bk;omega⟩
 have qg:d.AB.Ax=E:=Hm rfl;dsimp only[AC.AP];rw[qg];change (d.Ac E:G)*(log (d.AH E:G)+1)<=(X:G)^(V/2)
 have E6:(0:G)<(d.I E:G):=by
  exact_mod_cast (show 0< d.I E by have:=(d.Ad E).1;omega)
 have mE:(1:G)<=(d.I E:G):=by
  exact_mod_cast (show 1<=d.I E by have:=(d.Ad E).1;omega)
 have gP:(d.Ac E:G)<=(X:G)^(V/4):=by
  calc
    (d.Ac E:G)<=(d.I E:G)^(d.r E/4):=(d.Ar E).2.1
    _<=(d.I E:G)^(V/4):=
        Ok mE (by linarith[(d.Af E).2])
    _<=((X:G)^(l/8))^(V/4):=
        e5 E6.le
          ((by exact_mod_cast (d.Bq E).le:(d.I E:G)<=(d.AH E:G)).trans (d.Cb E))
          (by positivity)
    _=(X:G)^((l/8)*(V/4)):=(c7 AG.le _ _).symm
    _<=(X:G)^(V/4):=
        Ok BK.le (by nlinarith only[d.Ja,d.Jb,JZ])
 have kM:log (d.AH E:G)+1<=(X:G)^(V/4):=by
  have O:log (d.AH E:G)<=log (X:G):=by have h:=(d.Ak E).2.2;rw[d.BA] at h;have bA:min (l/8) (V/4)<=l/8:=j2 _ _;nlinarith only[h,bA,d.Ja,d.Jb,d.AI]
  have V3:log (X:G)+1<=(X:G)^(V/4):=by
    have o:=CB (a9 AG (V/8));rw[k6 AG] at o
    have h3:log (X:G)<=(8/V)*(X:G)^(V/8):=by
      have:=Ou o (show (0:G)<=8/V by positivity)
      have L0:(8/V)*((V/8)*log (X:G))=log (X:G):=by field_simp
      linarith
    have hsq:(X:G)^(V/4)=(X:G)^(V/8)*(X:G)^(V/8):=by rw[<- c2 AG];congr 1;ring
    have wf:(1:G)<=(X:G)^(V/8):=n5 BK.le (by positivity)
    have H4:16/V=2*(8/V):=by ring
    have vQ:(0:G)< 8/V:=by positivity
    nlinarith only[h3,hsq,d.Bw,wf,H4,vQ]
  linarith
 have M5:(X:G)^(V/4)*(X:G)^(V/4)=(X:G)^(V/2):=by rw[<- c2 AG];congr 1;ring
 have L4:0<=log (d.AH E:G)+1:=by
  have:0<=log (d.AH E:G):=d3
    (by exact_mod_cast (show 1<=d.AH E by have:=(d.Ak E).1;omega))
  linarith
 calc
   (d.Ac E:G)*(log (d.AH E:G)+1)
     <=(X:G)^(V/4)*(X:G)^(V/4):=
       b1 gP kM L4 (by positivity)
   _=(X:G)^(V/2):=M5
def AA.Bj {X:ℕ} {l V Y z:G} (d:AA X l V Y z): (d.AB.Q d.AB.Ax:G)<=(X:G)^(V/4):=by
 let E:B d.J:= ⟨d.J-1,by have:=d.Bk;omega⟩
 have qg:d.AB.Ax=E:=Hm rfl;rw[qg];change (d.AH E:G)<=(X:G)^(V/4);have O:(d.AH E:G)<=exp (d.AW E):=Gm (f5 _).le;rw[d.BA] at O
 have o:exp (min (l/8) (V/4)*log (X:G))=
    (X:G)^(min (l/8) (V/4)):=by rw[f1 d.AG];ring_nf
 have h3:(X:G)^(min (l/8) (V/4))<=(X:G)^(V/4):=
  Ok d.BK.le (j6 _ _)
 linarith
def AA.Ay {X:ℕ} {l V Y z:G} (d:AA X l V Y z) (j:B d.J) (hj:0< j.1): ((d.AB.AK j hj+1:ℕ):G)<=d.AW j:=by
 dsimp only[AC.AK,AA.AB];let D:B d.J:= ⟨j.1-1,by omega⟩
 have U2:(2:G)<=log (d.I D:G):=by linarith[(d.Ad D).2.1,d.AJ D]
 have hU_ge100:(100:G)<=d.AW j:=by linarith[d.AJ j,d.Aq j]
 have L4:0<=log (d.AH j:G):=by linarith[(d.Ak j).2.1]
 have am:(⌊log (d.AH j:G)/log (d.I D:G)⌋₊ :G)<=
    log (d.AH j:G)/log (d.I D:G):=
  Gm (f9 L4 (by linarith))
 have I6:log (d.AH j:G)/log (d.I D:G)<=d.AW j/2:=
  Nz (by linarith) (d.Ak j).2.2 (by norm_num) U2
 push_cast;linarith
def AA.BC {X:ℕ} {l V Y z:G}
  (d:AA X l V Y z) (j:B d.J) (hj:0< j.1):
  let D:B d.J:= ⟨j.1-1,by omega⟩
  log (d.AW j)+1<=(d.r j/4)*d.K D:=by
 dsimp only;obtain ⟨E3,_,bq,_,_⟩ :=BQ d.JZ d.Je d.JY d.BE;let C0:=Ag V Y z;change 100<=C0 at E3;let D:B d.J:= ⟨j.1-1,by omega⟩
 have E5:d.r j=AT V D.1:=by simp[AA.r,hj,D]
 have de:0< d.AW j:=by linarith[d.AJ j,d.Aq j]
 by_cases T7:j.1+1< d.J
 · have J2:D.1+1< d.J:=by dsimp[D];have:=j.isLt;omega
   have eo:d.AW j=exp (Au Y j.1)*d.K j:=by rw[(d.Aj j T7).2,(d.Aj j T7).1];rfl
   have E0:0< d.K j:=by linarith[d.AJ j]
   have mP:d.K j<=exp ((d.r j/32)*d.K D):=by rw[E5];exact (d.Ao j hj).2
   have gl:log (d.AW j)<=Au Y j.1+(d.r j/32)*d.K D:=by rw[eo,d6 (f5 _).ne' E0.ne',j5];have gm:=a7 E0 mP;rw[j5] at gm;linarith
   have P4:=Bz d.JZ d.Je d.JY d.BE D.1
   rw[<-(d.Aj D J2).1,<-E5] at P4
   have gK:Au Y j.1<=2*C0*((D.1:G)+2)^2:=by
    unfold Au;have JY:=d.JY;have li:(0:G)<=(D.1:G):=Gk _
    have lf:(j.1:G)=(D.1:G)+1:=by
      have:j.1=D.1+1:=by dsimp[D];omega
      exact_mod_cast this
    have Q2:((j.1:G)+1)*((j.1:G)+2)<=2*((D.1:G)+2)^2:=by rw[lf];nlinarith only[li]
    have vR:4/Y<=C0:=by
      have H4:4/Y=(4/10:G)*(10/Y):=by ring
      have:0< 10/Y:=by positivity
      linarith
    have O:=Ou Q2 (show (0:G)<=2/Y by positivity)
    have o:=Om vR (a8 ((D.1:G)+2))
    have H4:(2/Y)*(2*((D.1:G)+2)^2)=
        (4/Y)*((D.1:G)+2)^2:=by ring
    have br:(2:G)<=C0*((D.1:G)+2)^2:=by nlinarith only[E3,li]
    linarith
   have cj:(1:G)<=C0*((D.1:G)+2)^2:=by have:(0:G)<=(D.1:G):=Gk _;nlinarith only[E3,this]
   have ke:(d.r j/32)*d.K D=(1/32:G)*(d.r j*d.K D):=by ring
   have eS:(d.r j/4)*d.K D=(1/4:G)*(d.r j*d.K D):=by ring
   dsimp[C0] at gK cj
   linarith
 · have L9:j= ⟨d.J-1,by have:=d.Bk;omega⟩ :=
    Hm (by dsimp only;have:=j.isLt;omega)
   have X1:d.AW j<=log (X:G):=by rw[L9,d.BA];have bA:min (l/8) (V/4)<=l/8:=j2 _ _;nlinarith only[bA,d.Ja,d.Jb,d.AI]
   have gl:log (d.AW j)<=log (log (X:G)):=
    a7 de X1
   have J9:(log (X:G))^((19:G)/21)<=
      exp ((d.r j/32)*d.K D):=by
    have O:(log (X:G))^((19:G)/21)<=d.K j:=by rw[L9];exact d.Az
    have o:d.K j<=exp ((d.r j/32)*d.K D):=by rw[E5];exact (d.Ao j hj).2
    exact O.trans o
   have kH:=a7 (a9 d.AI _) J9
   rw[k6 d.AI,j5] at kH
   have hll_big:(400:G)<=log (log (X:G)):=by have:0<=|log (min (l/8) (V/4)/2)| :=r5 _;linarith[d.BH]
   have yM:(d.r j/4)*d.K D=8*((d.r j/32)*d.K D):=by ring
   linarith
def AA.Br {X:ℕ} {l V Y z:G}
  (d:AA X l V Y z) (j:B d.J) (hj:0< j.1):
  let D:B d.J:= ⟨j.1-1,by omega⟩
  d.AB.AK j hj<=d.AB.H D:=by
 dsimp only;let D:B d.J:= ⟨j.1-1,by omega⟩
 have E5:d.r j=AT V D.1:=by simp[AA.r,hj,D]
 have S6:d.r D=2*d.r j:=by
  rw[E5];dsimp[AA.r,D];split_ifs with h0
  · unfold AT
    have C9:j.1-1-1+2=j.1:=by omega
    have lW:j.1-1+2=j.1+1:=by omega
    rw[C9,lW,k9];field_simp
  · have yd:j.1-1=0:=by omega
    rw[yd];unfold AT;norm_num;ring
 have hk_le_U:(d.AB.AK j hj:G)<=d.AW j:=by have h:=d.Ay j hj;push_cast at h;linarith
 have gl:=d.BC j hj;have K8:(1/2:G)*d.K D<=log (d.I D:G):=by linarith[(d.Ad D).2.1,d.AJ D]
 have N8:0< d.r j:=(d.Af j).1
 have O:log (d.AW j)+1<=(d.r D/4)*log (d.I D:G):=by
  rw[S6]
  have F5:=Ou K8
    (show (0:G)<=2*d.r j/4 by positivity)
  have H4:(2*d.r j/4)*((1/2:G)*d.K D)=
      (d.r j/4)*d.K D:=by ring
  linarith
 have de:0< d.AW j:=by linarith[d.AJ j,d.Aq j]
 have X4:(0:G)<(d.I D:G):=by
  exact_mod_cast (show 0< d.I D by have:=(d.Ad D).1;omega)
 have V9:exp 1*d.AW j<=(d.I D:G)^(d.r D/4):=by have h:=exp_le_exp.mpr O;rw[u3,g4 de,f3 (d.AW j)] at h;rwa[f1 X4,f3 (log _)]
 have xl:(2:G)<=exp 1:=by linarith[f6 (1:G)]
 have mn:d.AW j<=(d.Ac D:G):=by have xL:=(d.Ar D).1;nlinarith only[xL,V9,xl,de]
 change d.AB.AK j hj<=d.Ac D;exact_mod_cast (hk_le_U.trans mn)
def AA.Bc {X:ℕ} {l V Y z:G}
  (d:AA X l V Y z) (j:B d.J) (hj:0< j.1):
  let D:B d.J:= ⟨j.1-1,by omega⟩
  log ((d.AB.AK j hj+1:ℕ):G)<=
    (d.AB.α j-d.AB.α D)*log (d.AB.P D:G):=by
 dsimp only;let D:B d.J:= ⟨j.1-1,by omega⟩
 have KF:d.AB.α j-d.AB.α D=d.r j:=by
  dsimp[AA.AB,AA.Kg,AA.r,D];rw[f2 hj];have O1:j.1=(j.1-1)+1:=by omega
  conv_lhs=>rw[O1]
  exact CV V (j.1-1)
 rw[KF]
 change log ((d.AB.AK j hj+1:ℕ):G)<=
  d.r j*log (d.I D:G)
 have M6:(0:G)<((d.AB.AK j hj+1:ℕ):G):=by positivity
 have iv:log ((d.AB.AK j hj+1:ℕ):G)<=
    log (d.AW j):=a7 M6 (d.Ay j hj)
 have gl:=d.BC j hj;have K8:(1/2:G)*d.K D<=log (d.I D:G):=by linarith[(d.Ad D).2.1,d.AJ D]
 have N8:0< d.r j:=(d.Af j).1;have dg:0< d.K D:=by linarith[d.AJ D]
 have F5:=Ou K8 N8.le;nlinarith only[iv,gl,F5,N8,dg]
def AA.Bd {X:ℕ} {l V Y z:G}
  (d:AA X l V Y z) (j:B d.J) (hj:0< j.1):
  let D:B d.J:= ⟨j.1-1,by omega⟩
  (d.AB.AP j)^2*(d.AB.AP D)*
    ((d.AB.AK j hj+1:ℕ):G)*(d.AB.Q D:G)^2*
    (d.AB.P j:G)^(-(d.AB.α j-d.AB.α D))<=
    Y/(2:G)^(j.1+1):=by
 obtain ⟨E3,S1,bq,_,S0⟩ :=BQ d.JZ d.Je d.JY d.BE;let C0:=Ag V Y z;change 100<=C0 at E3;dsimp only[AC.AP];let D:B d.J:= ⟨j.1-1,by omega⟩
 have KF:d.AB.α j-d.AB.α D=d.r j:=by
  dsimp[AA.AB,AA.Kg,AA.r,D];rw[f2 hj];have O1:j.1=(j.1-1)+1:=by omega
  conv_lhs=>rw[O1]
  exact CV V (j.1-1)
 rw[KF]
 change ((d.Ac j:G)*(log (d.AH j:G)+1))^2*
    ((d.Ac D:G)*(log (d.AH D:G)+1))*
    ((d.AB.AK j hj+1:ℕ):G)*(d.AH D:G)^2*
    (d.I j:G)^(-d.r j)<=Y/(2:G)^(j.1+1)
 have JZ:=d.JZ;have JY:=d.JY;have E5:d.r j=AT V D.1:=by simp[AA.r,hj,D]
 have N8:0< d.r j:=(d.Af j).1
 have E6:(0:G)<(d.I j:G):=by
  exact_mod_cast (show 0< d.I j by have:=(d.Ad j).1;omega)
 have O6:(1/2:G)*d.K j<=log (d.I j:G):=by linarith[(d.Ad j).2.1,d.AJ j]
 have vI:(d.Ac j:G)^2<=(d.I j:G)^(d.r j/2):=by
  calc
    (d.Ac j:G)^2<=((d.I j:G)^(d.r j/4))^2:=
      OH (Gk _) (d.Ar j).2.1 2
    _=(d.I j:G)^(d.r j/2):=by rw[<- b8,<-c7 E6.le];congr 1;ring
 have fE:(d.AH D:G)<=(d.I j:G)^(d.r j/12):=by
  have J5:(0:G)<(d.AH D:G):=by
    exact_mod_cast (show 0< d.AH D by have:=(d.Ak D).1;omega)
  have O:=d.BB j hj
  have o:d.AW D<=(d.r j/16)*d.K j:=by
    have F5:=Ou O (show (0:G)<=d.r j/16 by positivity)
    have L0:(d.r j/16)*((16/d.r j)*d.AW D)=d.AW D:=by have:=N8.ne';field_simp
    linarith
  have kP:(3/4:G)*d.K j<=log (d.I j:G):=by linarith[(d.Ad j).2.1,d.AJ j]
  have D3:log (d.AH D:G)<=(d.r j/12)*log (d.I j:G):=by
    have V4:=(d.Ak D).2.2;have ys:=Ou kP (show (0:G)<=d.r j/12 by positivity)
    have H4:(d.r j/12)*((3/4:G)*d.K j)=
        (d.r j/16)*d.K j:=by ring
    linarith
  have E7:=exp_le_exp.mpr D3;rw[g4 J5] at E7;rwa[f1 E6,f3]
 have hVQ'_sq:(d.Ac D:G)*(log (d.AH D:G)+1)*(d.AH D:G)^2<=
    (d.I j:G)^(d.r j/4):=by
  have bl:(0:G)<(d.AH D:G):=by
    exact_mod_cast (show 0< d.AH D by have:=(d.Ak D).1;omega)
  have mD:(1:G)<=(d.AH D:G):=by
    exact_mod_cast (show 1<=d.AH D by have:=(d.Ak D).1;omega)
  have hP'pos:(0:G)<(d.I D:G):=by
    exact_mod_cast (show 0< d.I D by have:=(d.Ad D).1;omega)
  have sC:(1:G)<=(d.I D:G):=by
    exact_mod_cast (show 1<=d.I D by have:=(d.Ad D).1;omega)
  have sN:(d.Ac D:G)<=(d.AH D:G)^((1:G)/4):=by
    calc
      (d.Ac D:G)<=(d.I D:G)^(d.r D/4):=(d.Ar D).2.1
      _<=(d.I D:G)^((1:G)/4):=
          Ok sC (by linarith[(d.Af D).2,d.Je])
      _<=(d.AH D:G)^((1:G)/4):=
          e5 hP'pos.le (by exact_mod_cast (d.Bq D).le) (by norm_num)
  have iw:log (d.AH D:G)+1<=(d.AH D:G)^((1:G)/2):=by
    have hlogQ'_ge100:(100:G)<=log (d.AH D:G):=by linarith[(d.Ak D).2.1,d.Aq D,d.AJ D]
    have pl:(26:G)<=(d.AH D:G)^((1:G)/4):=by
      rw[f1 bl];have kS:=f6 (25:G)
      have K5:exp (25:G)<=exp (log (d.AH D:G)*((1:G)/4)):=
        exp_le_exp.mpr (by linarith)
      linarith
    have iu:log (d.AH D:G)<=4*(d.AH D:G)^((1:G)/4):=by have h:=CB (a9 bl ((1:G)/4));rw[k6 bl] at h;linarith
    have hsq:(d.AH D:G)^((1:G)/2)=
        (d.AH D:G)^((1:G)/4)*(d.AH D:G)^((1:G)/4):=by rw[<- c2 bl];congr 1;norm_num
    nlinarith only[pl,iu,hsq]
  have bX:0<=log (d.AH D:G)+1:=by have:0<=log (d.AH D:G):=d3 mD;linarith
  have so:(d.Ac D:G)*(log (d.AH D:G)+1)<=(d.AH D:G):=by
    calc
      (d.Ac D:G)*(log (d.AH D:G)+1)
        <=(d.AH D:G)^((1:G)/4)*(d.AH D:G)^((1:G)/2):=
          b1 sN iw bX (by positivity)
      _=(d.AH D:G)^((3:G)/4):=by rw[<- c2 bl];congr 1;norm_num
      _<=(d.AH D:G)^(1:G):=
          Ok mD (by norm_num)
      _=(d.AH D:G):=c6 _
  calc
    (d.Ac D:G)*(log (d.AH D:G)+1)*(d.AH D:G)^2
      <=(d.AH D:G)*(d.AH D:G)^2:=
        Om so (a8 _)
    _=(d.AH D:G)^3:=by ring
    _<=((d.I j:G)^(d.r j/12))^3:=
        OH (Gk _) fE 3
    _=(d.I j:G)^(d.r j/4):=by rw[<- b8,<-c7 E6.le];congr 1;ring
 have hlogQ_kQ:
    (log (d.AH j:G)+1)^2*((d.AB.AK j hj+1:ℕ):G)<=
      (Y/(2:G)^(j.1+1))*(d.I j:G)^(d.r j/4):=by
  have J5:0< log (d.AH j:G)+1:=by
    have:0<=log (d.AH j:G):=d3
      (by exact_mod_cast (show 1<=d.AH j by have:=(d.Ak j).1;omega))
    linarith
  have rB:((d.AB.AK j hj+1:ℕ):G)<=
      2*(log (d.AH j:G)+1):=by
    dsimp only[AC.AK,AA.AB];have fe:(1:G)<=log (d.I D:G):=by linarith[(d.Ad D).2.1,d.AJ D]
    have L4:0<=log (d.AH j:G):=d3
      (by exact_mod_cast (show 1<=d.AH j by have:=(d.Ak j).1;omega))
    have am:(⌊log (d.AH j:G)/log (d.I D:G)⌋₊ :G)<=
        log (d.AH j:G)/log (d.I D:G):=
      Gm (f9 L4 (by linarith))
    have I6:log (d.AH j:G)/log (d.I D:G)<=log (d.AH j:G):=
      l1 L4 fe
    push_cast;linarith
  have E0:0< d.K j:=by linarith[d.AJ j]
  have uF:10000*C0*((j.1:G)+1)^2<=d.r j*d.K j:=d.BX j
  have gm:log (d.K j)<=(d.r j/100)*d.K j:=by
    have O:=CW E0 (show 0< d.r j/120 by positivity)
    have o:log (1/(d.r j/120))=
        log 2+log (60/V)+((D.1+2:ℕ):G)*log 2:=by
      have G0:1/(d.r j/120)=(2*(60/V))*(2:G)^(D.1+2):=by rw[E5];unfold AT;field_simp;ring
      rw[G0,d6 (by positivity) (by positivity),
        d6 (by norm_num) (by positivity),f4]
    have h3:log (60/V)<=C0:=
      (a7 (by positivity) (by gcongr;norm_num)).trans S1
    have lh:((D.1+2:ℕ):G)=(j.1:G)+1:=by
      have O:D.1+2=j.1+1:=by dsimp[D];omega
      rw[O];push_cast;rfl
    have h4:((D.1+2:ℕ):G)*log 2<=(j.1:G)+1:=by rw[lh];nlinarith only[BV]
    have G8:(0:G)<=(j.1:G):=Gk _;have fS:(1:G)<=((j.1:G)+1)^2:=by nlinarith only[G8]
    have U3:(j.1:G)+1<=((j.1:G)+1)^2:=by nlinarith only[G8]
    have h5:log (1/(d.r j/120))<=2*C0*((j.1:G)+1)^2:=by rw[o];nlinarith only[E3,h3,h4,fS,U3,BV]
    have ke:(d.r j/120)*d.K j=(1/120:G)*(d.r j*d.K j):=by ring
    have eS:(d.r j/100)*d.K j=(1/100:G)*(d.r j*d.K j):=by ring
    have wt:10000*C0*((j.1:G)+1)^2=
        5000*(2*C0*((j.1:G)+1)^2):=by ring
    have rH:0<=d.r j*d.K j:=by positivity
    linarith
  have rs:log (log (d.AH j:G)+1)<=(d.r j/40)*d.K j:=by
    have hsc_100:(d.r j/100)*d.K j=(1/100:G)*(d.r j*d.K j):=by ring
    have qS:(d.r j/40)*d.K j=(1/40:G)*(d.r j*d.K j):=by ring
    by_cases T7:j.1+1< d.J
    · have X1:log (d.AH j:G)+1<=2*exp (Au Y j.1)*d.K j:=by
        have O:=(d.Ak j).2.2;rw[(d.Aj j T7).2] at O;unfold Bm at O;rw[<-(d.Aj j T7).1] at O
        have o:(1:G)<=exp (Au Y j.1):=
          r1 (by unfold Au;positivity)
        have h3:=d.AJ j;nlinarith only[O,o,h3]
      have J4:=a7 J5 X1
      rw[d6 (by positivity) E0.ne',
        d6 (by norm_num) (f5 _).ne',j5] at J4
      have gK:Au Y j.1<=2*C0*((j.1:G)+1)^2:=by
        unfold Au;have G8:(0:G)<=(j.1:G):=Gk _;have hsq:((j.1:G)+1)*((j.1:G)+2)<=2*((j.1:G)+1)^2:=by nlinarith only[G8]
        have eA:4/Y<=C0:=by
          have H4:4/Y=(4/10:G)*(10/Y):=by ring
          have:0< 10/Y:=by positivity
          linarith
        have O:=Ou hsq (show (0:G)<=2/Y by positivity)
        have o:=Om eA (a8 ((j.1:G)+1))
        have H4:(2/Y)*(2*((j.1:G)+1)^2)=
            (4/Y)*((j.1:G)+1)^2:=by ring
        have br:(2:G)<=C0*((j.1:G)+1)^2:=by nlinarith only[E3,G8]
        linarith
      have cj:(1:G)<=C0*((j.1:G)+1)^2:=by have:(0:G)<=(j.1:G):=Gk _;nlinarith only[E3,this]
      linarith[BV]
    · have L9:j= ⟨d.J-1,by have:=d.Bk;omega⟩ :=
        Hm (by dsimp only;have:=j.isLt;omega)
      have X1:log (d.AH j:G)+1<=2*(d.K j)^2:=by
        have O:log (d.AH j:G)<=(l/8)*log (X:G):=by
          have h:=(d.Ak j).2.2;have hU:d.AW j=min (l/8) (V/4)*log (X:G):=by rw[L9,d.BA]
          have bA:min (l/8) (V/4)<=l/8:=j2 _ _;nlinarith only[h,hU,bA,d.AI]
        have AI:=d.AI
        have V3:log (X:G)<=(d.K j)^2:=by
          have hr:=e5 (by positivity) d.Az
            (show (0:G)<=21/19 by norm_num)
          rw[<- c7 AI.le,
            show ((19:G)/21)*(21/19)=1 by norm_num,c6] at hr
          rw[<- L9] at hr;have mN:(1:G)<=d.K j:=by linarith[d.AJ j]
          have o:(d.K j)^((21:G)/19)<=(d.K j)^(2:G):=
            Ok mN (by norm_num)
          rw[rpow_two] at o;exact hr.trans o
        have ev:=d.AJ j;have Lv:(l/8)*log (X:G)<=log (X:G):=by nlinarith only[d.Ja,d.Jb,AI]
        nlinarith only[O,V3,ev,Lv]
      have J4:=a7 J5 X1
      rw[d6 (by norm_num) (i8 E0).ne',f4] at J4
      have cj:(1:G)<=(1/1000:G)*(d.r j*d.K j):=by
        have:(0:G)<=(j.1:G):=Gk _;have br:(100:G)<=C0*((j.1:G)+1)^2:=by nlinarith only[E3,this]
        linarith
      push_cast at J4
      linarith[BV]
  have Z0:
      log (2*(log (d.AH j:G)+1)^3)<=
        log ((Y/(2:G)^(j.1+1))*(d.I j:G)^(d.r j/4)):=by
    rw[d6 (by norm_num) (j9 J5 3).ne',f4,
      d6 (by positivity) (a9 E6 _).ne',
      o1 JY.ne' (by positivity),f4,k6 E6]
    have dJ: -C0<=log Y:=by
      have h:=S0;rw[o1 (by norm_num) JY.ne',z2,z9] at h
      linarith
    have zU:((j.1:G)+1)*log 2<=(j.1:G)+1:=by nlinarith only[BV]
    have G8:(0:G)<=(j.1:G):=Gk _;have fS:(1:G)<=((j.1:G)+1)^2:=by nlinarith only[G8]
    have U3:(j.1:G)+1<=((j.1:G)+1)^2:=by nlinarith only[G8]
    have wE:C0+((j.1:G)+1)+1<=2*C0*((j.1:G)+1)^2:=by nlinarith only[E3,fS,U3]
    have kO:(d.r j/8)*d.K j<=(d.r j/4)*log (d.I j:G):=by
      have F5:=Ou O6 (show (0:G)<=d.r j/4 by positivity)
      have H4:(d.r j/4)*((1/2:G)*d.K j)=(d.r j/8)*d.K j:=by ring
      linarith
    have qS:(d.r j/40)*d.K j=(1/40:G)*(d.r j*d.K j):=by ring
    have hsc_8:(d.r j/8)*d.K j=(1/8:G)*(d.r j*d.K j):=by ring
    have nK:10000*C0*((j.1:G)+1)^2=
        5000*(2*C0*((j.1:G)+1)^2):=by ring
    push_cast;linarith[BV]
  have sZ:2*(log (d.AH j:G)+1)^3<=
      (Y/(2:G)^(j.1+1))*(d.I j:G)^(d.r j/4):=by
    have E7:=exp_le_exp.mpr Z0
    rw[g4 (l5 (by norm_num) (j9 J5 3)),
      g4 (l5 (by positivity) (a9 E6 _))] at E7
    exact E7
  calc
    (log (d.AH j:G)+1)^2*((d.AB.AK j hj+1:ℕ):G)
      <=(log (d.AH j:G)+1)^2*(2*(log (d.AH j:G)+1)):=
        Ou rB (a8 _)
    _=2*(log (d.AH j:G)+1)^3:=by ring
    _<=(Y/(2:G)^(j.1+1))*(d.I j:G)^(d.r j/4):=sZ
 have hI:
    (d.I j:G)^(d.r j/2)*(d.I j:G)^(d.r j/4)*
      (d.I j:G)^(d.r j/4)*(d.I j:G)^(-d.r j)=1:=by
  rw[<- c2 E6,<-c2 E6,<-c2 E6];have uN:d.r j/2+d.r j/4+d.r j/4+ -d.r j=0:=by ring
  rw[uN,u0]
 have H4:
    ((d.Ac j:G)*(log (d.AH j:G)+1))^2*
      ((d.Ac D:G)*(log (d.AH D:G)+1))*
      ((d.AB.AK j hj+1:ℕ):G)*(d.AH D:G)^2*
      (d.I j:G)^(-d.r j)=
    (d.Ac j:G)^2*
      ((log (d.AH j:G)+1)^2*((d.AB.AK j hj+1:ℕ):G))*
      ((d.Ac D:G)*(log (d.AH D:G)+1)*(d.AH D:G)^2)*
      (d.I j:G)^(-d.r j):=by ring
 rw[H4]
 calc
   (d.Ac j:G)^2*
       ((log (d.AH j:G)+1)^2*((d.AB.AK j hj+1:ℕ):G))*
       ((d.Ac D:G)*(log (d.AH D:G)+1)*(d.AH D:G)^2)*
       (d.I j:G)^(-d.r j)
     <=(d.I j:G)^(d.r j/2)*
         ((Y/(2:G)^(j.1+1))*(d.I j:G)^(d.r j/4))*
         (d.I j:G)^(d.r j/4)*
         (d.I j:G)^(-d.r j):=by
       have ug:0<=(d.Ac D:G)*(log (d.AH D:G)+1)*(d.AH D:G)^2:=by
         have:0<=log (d.AH D:G):=d3
           (by exact_mod_cast (show 1<=d.AH D by have:=(d.Ak D).1;omega))
         positivity
       gcongr
   _=(Y/(2:G)^(j.1+1))*
         ((d.I j:G)^(d.r j/2)*(d.I j:G)^(d.r j/4)*
           (d.I j:G)^(d.r j/4)*(d.I j:G)^(-d.r j)):=by ring
   _=Y/(2:G)^(j.1+1):=by rw[hI,e3]
theorem Ee {l V Y C3:G} (Ja:0< l) (Jb:l< 1/4) (JZ:0< V) (Je:V< 1/20) (JY:0< Y) (LD:Y< 1/4) (hK:1<=C3): ∃Lx:ℕ,100<=Lx/\ ∀h≥ Lx,∃KG:ℕ,∀X≥ KG, ∃L:AC X l V,L.BW h Y C3:=by
 obtain ⟨z,BE,bm⟩ :=Dg;let M2:ℕ:= ⌊exp (Bm V Y z 0)⌋₊;let Lx:ℕ:=max 100 ⌈C3*(M2:G)⌉₊;refine ⟨Lx,b2 _ _,fun h hh=>?_⟩
 have Am:OO (fun X:ℕ=>log (X:G)) atTop atTop:=
  tendsto_log_atTop.comp c0
 have hloglogX_top:
    OO (fun X:ℕ=>log (log (X:G))) atTop atTop:=
  tendsto_log_atTop.comp Am
 have hT_top:
    OO (fun X:ℕ=>(log (X:G))^((19:G)/20)) atTop atTop:=
  (d4 (by norm_num:(0:G)< 19/20)).comp Am
 have hpow210_top:
    OO (fun X:ℕ=>(log (X:G))^((1:G)/210)) atTop atTop:=
  (d4 (by norm_num:(0:G)< 1/210)).comp Am
 have hpow20_top:
    OO (fun X:ℕ=>(log (X:G))^((1:G)/20)) atTop atTop:=
  (d4 (by norm_num:(0:G)< 1/20)).comp Am
 have hpow79_top:
    OO (fun X:ℕ=>(log (X:G))^((79:G)/100)) atTop atTop:=
  (d4 (by norm_num:(0:G)< 79/100)).comp Am
 have hXa_top:
    OO (fun X:ℕ=>(X:G)^(V/8)) atTop atTop:=
  (d4 (by linarith:(0:G)< V/8)).comp c0
 have lF: ∀ᶠ X:ℕ in atTop,
    16<=log (X:G)/\
    4/min (l/8) (V/4)<=log (X:G)/\
    Ae V Y z 1+1<=(log (X:G))^((19:G)/20)/\
    2<=(log (X:G))^((1:G)/210)/\
    2/min (l/8) (V/4)<=(log (X:G))^((1:G)/20)/\
    16/V<=(log (X:G))^((79:G)/100)/\
    40*(|log (min (l/8) (V/4)/2)| +10)<=log (log (X:G))/\
    16/V+2<=(X:G)^(V/8):=by
  filter_upwards
    [Am.eventually_ge_atTop 16,
     Am.eventually_ge_atTop (4/min (l/8) (V/4)),
     hT_top.eventually_ge_atTop (Ae V Y z 1+1),
     hpow210_top.eventually_ge_atTop 2,
     hpow20_top.eventually_ge_atTop (2/min (l/8) (V/4)),
     hpow79_top.eventually_ge_atTop (16/V),
     hloglogX_top.eventually_ge_atTop (40*(|log (min (l/8) (V/4)/2)| +10)),
     hXa_top.eventually_ge_atTop (16/V+2)]
    with X O o h3 h4 h5 h6 h7 h8
  exact ⟨O,o,h3,h4,h5,h6,h7,h8⟩
 rw[s3] at lF;obtain ⟨KG,Kv⟩ :=lF;refine ⟨KG,fun X hX=>?_⟩;obtain ⟨Bo,Am,ss,Bv,CI,CH,BH,Bw⟩ :=Kv X hX;have AI:0< log (X:G):=by linarith
 have BK:(1:G)<(X:G):=by by_contra hle;push Not at hle;have:log (X:G)<=0:=log_nonpos (Gk X) hle;linarith
 have AG:(0:G)<(X:G):=by linarith
 obtain ⟨J,Bk,K,AW,Aj,Az,BS,BA,Ao,BZ⟩ :=
  Ef (l:=l) JZ Je JY BE (by linarith) (by linarith)
 let d:AA X l V Y z:=
  { Ja,Jb,JZ,Je,JY,LD,BE,Bo,Am,Bv,CI,CH,
    BH,Bw,AI,BK,AG,J,Bk,K,AW,Aj,
    Az,BS,BA,Ao,BZ}
 refine ⟨d.AB,?_⟩
 have qs: ∀j:B d.J,
    (2/Y)*(((j.1:G)+1)*((j.1:G)+2))<=d.AB.AO j:=
  fun j=>d.CD bm j
 refine
  { sz:= ?_
    pq:= ?_
    pI:= ?_
    js:=d.Bn
    BR:=fun j=>by
      have O:=qs j;have o:(0:G)<(2/Y)*(((j.1:G)+1)*((j.1:G)+2)):=by positivity
      linarith
    fz:= ?_
    ew:= ?_
    nI:=fun j hj=>d.Bt j hj
    nH:=fun j hj=>d.Bs j hj
    dr:=fun j hj=>d.Bf j hj
    jO:=d.BY
    qG:=d.Bx
    eH:=d.Bi
    jX:=fun j hj=>d.Br j hj
    cu:=fun j hj=>d.Bc j hj
    cv:=fun j hj=>d.Bd j hj
    fC:=d.Bj}
 ·
  let j0:B d.J:= ⟨0,by have:=d.Bk;omega⟩
  have sA:d.AH j0=M2:=by
    dsimp[AA.AH,M2];rw[(d.Aj j0 (by dsimp[j0];have:=d.Bk;omega)).2]
  change (d.AH j0:G)<=(h:G)/C3;rw[sA,OD (by linarith)]
  have O:C3*(M2:G)<=(⌈C3*(M2:G)⌉₊ :G):=HS _;have o:(⌈C3*(M2:G)⌉₊ :G)<=(h:G):=by exact_mod_cast (b4 100 _).trans hh
  linarith
 ·
  let j0:B d.J:= ⟨0,by have:=d.Bk;omega⟩
  change 1/(d.I j0:G)<=Y;have hH:=d.Ar j0
  have Ab:1/Y<=(d.I j0:G):=by
    have O:(0:G)< 1/Y:=one_div_pos.mpr JY;have eE:(j0.1:G)=0:=by simp[j0]
    rw[eE] at hH;have H4:4/Y*((0+1:G)*(0+2))=8*(1/Y):=by ring
    linarith
  have Z7:(0:G)<(d.I j0:G):=by have:(0:G)< 1/Y:=one_div_pos.mpr JY;linarith
  rw[OA Z7];have:=Ou Ab JY.le;have L0:Y*(1/Y)=1:=by field_simp
  linarith
 ·
  let j0:B d.J:= ⟨0,by have:=d.Bk;omega⟩
  change 1/(d.Ac j0:G)<=Y;have hH:=d.Ar j0
  have mV:1/Y<=(d.Ac j0:G):=by
    have O:(0:G)< 1/Y:=one_div_pos.mpr JY;have eE:(j0.1:G)=0:=by simp[j0]
    rw[eE] at hH;have H4:4/Y*((0+1:G)*(0+2))=8*(1/Y):=by ring
    linarith
  have Ah:(0:G)<(d.Ac j0:G):=by have:(0:G)< 1/Y:=one_div_pos.mpr JY;linarith
  rw[OA Ah];have:=Ou mV JY.le;have L0:Y*(1/Y)=1:=by field_simp
  linarith
 ·
  have J6: ∀j:B d.J,
      1/d.AB.AO j<=
        (Y/2)*(1/(((j.1:G)+1)*((j.1:G)+2))):=by
    intro j;have O:=qs j;have o:(0:G)<(2/Y)*(((j.1:G)+1)*((j.1:G)+2)):=by positivity
    calc
      1/d.AB.AO j
        <=1/((2/Y)*(((j.1:G)+1)*((j.1:G)+2))):=
          b0 o O
      _=(Y/2)*(1/(((j.1:G)+1)*((j.1:G)+2))):=by field_simp
  calc
    ∑j:B d.J,(1/d.AB.AO j)
      <=∑j:B d.J,(Y/2)*(1/(((j.1:G)+1)*((j.1:G)+2))):=
        a2 fun j _=>J6 j
    _=(Y/2)* ∑j:B d.J,(1/(((j.1:G)+1)*((j.1:G)+2))):=
        (b5 ..).symm
    _<=(Y/2)*1:=Ou (DL d.J) (by positivity)
    _<=Y:=by linarith
 ·
  have J6: ∀j:B d.J,
      1/(d.Ac j:G)+1/(d.I j:G)<=
        (Y/2)*(1/(((j.1:G)+1)*((j.1:G)+2))):=by
    intro j;have hH:=d.Ar j
    have T9:(0:G)<(d.Ac j:G):=by
      exact_mod_cast (show 0< d.Ac j by have:1<=d.Ac j:=d.AB.Ah j;omega)
    have hinv_P:1/(d.I j:G)<=1/(d.Ac j:G):=
      b0 T9 hH.2.2.2
    have hinv_H:1/(d.Ac j:G)<=
        (Y/4)*(1/(((j.1:G)+1)*((j.1:G)+2))):=by
      have I5:(0:G)<(4/Y)*(((j.1:G)+1)*((j.1:G)+2)):=by positivity
      calc
        1/(d.Ac j:G)
          <=1/((4/Y)*(((j.1:G)+1)*((j.1:G)+2))):=
            b0 I5 hH.2.2.1
        _=(Y/4)*(1/(((j.1:G)+1)*((j.1:G)+2))):=by field_simp
    linarith
  calc
    ∑j:B d.J,(1/(d.Ac j:G)+1/(d.I j:G))
      <=∑j:B d.J,(Y/2)*(1/(((j.1:G)+1)*((j.1:G)+2))):=
        a2 fun j _=>J6 j
    _=(Y/2)* ∑j:B d.J,(1/(((j.1:G)+1)*((j.1:G)+2))):=
        (b5 ..).symm
    _<=(Y/2)*1:=Ou (DL d.J) (by positivity)
    _<=Y:=by linarith
end Erdos1201.Ws54
namespace Erdos1201.Ws54
theorem Ed (N:ℕ) (W:OQ G) (a:ℕ->Z) (Ol:G) (hN:4<=N) (nf:0<=Ol) (hB: ∀JV∈W, ∑JW∈W,‖∑n∈Icc 1 (3*N), (As N (n:G):Z)*AV (JV-JW) n‖ <=Ol): ∑t∈W,‖∑n∈Icc N (2*N),a n*AV t n‖ ^2<= Ol* ∑n∈Icc N (2*N), ‖a n‖ ^2:=by
 set Oc:G->Z:=fun t=>∑n∈Icc N (2*N),a n*AV t n;set S:G:= ∑t∈W,‖Oc t‖ ^2;set A:G:= ∑n∈Icc N (2*N), ‖a n‖ ^2;have bk:0<=S:=e6 fun _ _=>a8 _;have qC:0<=A:=e6 fun _ _=>a8 _;rcases x7 bk with zv | BR
 · rw[<- zv]
   exact i4 nf qC
 set c:G->Z:=fun t=>starRingEnd Z (Oc t);set H:G->Z:=fun u=>∑n∈Icc 1 (3*N), (As N (n:G):Z)*AV u n;have bI: ∑t∈W,‖c t‖ ^2=S:=by refine a0 rfl fun t _=>?_;simp[c]
 have mv:(S:Z)= ∑n∈Icc N (2*N),a n*(∑t∈W,c t*AV t n):=by
  calc (S:Z)
      = ∑t∈W,((‖Oc t‖ ^2:G):Z):=by simp[S]
    _= ∑t∈W,c t*Oc t:=by refine a0 rfl fun t _=>?_;simp only[c];rw[f3,Hj,HB]
    _= ∑t∈W,∑n∈Icc N (2*N),c t*(a n*AV t n):=by refine a0 rfl fun t _=>?_;simp only[Oc,b5]
    _= ∑n∈Icc N (2*N),∑t∈W,c t*(a n*AV t n):=g7
    _= ∑n∈Icc N (2*N),a n*(∑t∈W,c t*AV t n):=by
        refine a0 rfl fun n _=>?_;rw[b5];refine a0 rfl fun t _=>by ring
 have jj:S<=∑n∈Icc N (2*N), ‖a n‖ * ‖∑t∈W,c t*AV t n‖ :=by
  have O: ‖(S:Z)‖ =S:=by rw[Gl,c4,c1 bk]
  rw[<- O,mv]
  calc ‖∑n∈Icc N (2*N),a n*(∑t∈W,c t*AV t n)‖
      <=∑n∈Icc N (2*N), ‖a n*(∑t∈W,c t*AV t n)‖ :=f0 _ _
    _= ∑n∈Icc N (2*N), ‖a n‖ * ‖∑t∈W,c t*AV t n‖ :=by refine a0 rfl fun n _=>d0 _ _
 have zL:S^2<=A* ∑n∈Icc N (2*N), ‖∑t∈W,c t*AV t n‖ ^2:=by
  have hsq:S^2<=(∑n∈Icc N (2*N), ‖a n‖ * ‖∑t∈W,c t*AV t n‖)^2:=
    OH bk jj 2
  exact a6 hsq (y5 _ _ _)
 have eG:
    ∑n∈Icc N (2*N), ‖∑t∈W,c t*AV t n‖ ^2<=
      ∑n∈Icc 1 (3*N),As N (n:G)* ‖∑t∈W,c t*AV t n‖ ^2:=by
  have H0: ∑n∈Icc N (2*N), ‖∑t∈W,c t*AV t n‖ ^2=
      ∑n∈Icc N (2*N),As N (n:G)* ‖∑t∈W,c t*AV t n‖ ^2:=by
    refine a0 rfl fun n T=>?_;rw[d5] at T
    rw[Cc (by omega) (by exact_mod_cast T.1)
      (by exact_mod_cast T.2),s5]
  rw[H0]
  refine c3 ?_ fun n _ _=>
    i4 (Cu N (n:G)) (a8 _)
  intro n T;rw[d5] at T⊢;omega
 set Q:G:= ∑n∈Icc 1 (3*N),As N (n:G)* ‖∑t∈W,c t*AV t n‖ ^2
 have vr:0<=Q:=e6 fun n _=>
  i4 (Cu N (n:G)) (a8 _)
 have vt:(Q:Z)= ∑JV∈W,∑JW∈W,c JV*starRingEnd Z (c JW)*H (JV-JW):=by
  calc (Q:Z)
      = ∑n∈Icc 1 (3*N),
          (As N (n:G):Z)*((‖∑t∈W,c t*AV t n‖ ^2:G):Z):=by simp[Q]
    _= ∑n∈Icc 1 (3*N),
          (As N (n:G):Z)*
            ((∑JV∈W,c JV*AV JV n)*starRingEnd Z (∑JW∈W,c JW*AV JW n)):=by refine a0 rfl fun n _=>?_;rw[Hj,HB]
    _= ∑n∈Icc 1 (3*N),
          ∑JV∈W,∑JW∈W,
            c JV*starRingEnd Z (c JW)*((As N (n:G):Z)*AV (JV-JW) n):=by refine a0 rfl fun n _=>?_;rw[u2,t2,b5];refine a0 rfl fun JV _=>?_;rw[b5];refine a0 rfl fun JW _=>?_;rw[p7,Fg,t3,GS];ring
    _= ∑JV∈W,∑n∈Icc 1 (3*N),∑JW∈W,
          c JV*starRingEnd Z (c JW)*((As N (n:G):Z)*AV (JV-JW) n):=
        g7
    _= ∑JV∈W,∑JW∈W,∑n∈Icc 1 (3*N),
          c JV*starRingEnd Z (c JW)*((As N (n:G):Z)*AV (JV-JW) n):=by refine a0 rfl fun JV _=>g7
    _= ∑JV∈W,∑JW∈W,c JV*starRingEnd Z (c JW)*H (JV-JW):=by refine a0 rfl fun JV _=>a0 rfl fun JW _=>?_;simp only[H,b5]
 have pF: ∀u:G,‖H (-u)‖ = ‖H u‖ :=by
  intro u;have be:starRingEnd Z (H u)=H (-u):=by simp only[H,u2,p7,HK,Fg]
  rw[<- be,IM]
 have vs:Q<=Ol*S:=by
  have pk: ‖(Q:Z)‖ =Q:=by rw[Gl,c4,c1 vr]
  have M4:Q<=∑JV∈W,∑JW∈W,‖c JV‖ * ‖c JW‖ * ‖H (JV-JW)‖ :=by
    rw[<- pk,vt]
    calc ‖∑JV∈W,∑JW∈W,c JV*starRingEnd Z (c JW)*H (JV-JW)‖
        <=∑JV∈W,‖∑JW∈W,c JV*starRingEnd Z (c JW)*H (JV-JW)‖ :=f0 _ _
      _<=∑JV∈W,∑JW∈W,‖c JV*starRingEnd Z (c JW)*H (JV-JW)‖ :=
          a2 fun _ _=>f0 _ _
      _= ∑JV∈W,∑JW∈W,‖c JV‖ * ‖c JW‖ * ‖H (JV-JW)‖ :=by refine a0 rfl fun JV _=>a0 rfl fun JW _=>?_;simp
  have jY: ∑JV∈W,∑JW∈W,‖c JV‖ * ‖c JW‖ * ‖H (JV-JW)‖ <=
      (1/2:G)*(∑JV∈W,‖c JV‖ ^2* ∑JW∈W,‖H (JV-JW)‖)+
      (1/2:G)*(∑JW∈W,‖c JW‖ ^2* ∑JV∈W,‖H (JV-JW)‖):=by
    have J6: ∀JV∈W,∀JW∈W,
        ‖c JV‖ * ‖c JW‖ * ‖H (JV-JW)‖ <=
          (1/2:G)*(‖c JV‖ ^2* ‖H (JV-JW)‖)+
          (1/2:G)*(‖c JW‖ ^2* ‖H (JV-JW)‖):=by
      intro JV _ JW _;have ham:2*(‖c JV‖ * ‖c JW‖)<=‖c JV‖ ^2+ ‖c JW‖ ^2:=by nlinarith[a8 (‖c JV‖ - ‖c JW‖)]
      have hH_nn:0<=‖H (JV-JW)‖ :=d2 _;nlinarith
    calc ∑JV∈W,∑JW∈W,‖c JV‖ * ‖c JW‖ * ‖H (JV-JW)‖
        <=∑JV∈W,∑JW∈W,
            ((1/2:G)*(‖c JV‖ ^2* ‖H (JV-JW)‖)+
             (1/2:G)*(‖c JW‖ ^2* ‖H (JV-JW)‖)):=
          a2 fun JV Jo=>a2 fun JW Jr=>J6 JV Jo JW Jr
      _=(1/2:G)*(∑JV∈W,∑JW∈W,‖c JV‖ ^2* ‖H (JV-JW)‖)+
          (1/2:G)*(∑JV∈W,∑JW∈W,‖c JW‖ ^2* ‖H (JV-JW)‖):=by simp_rw[d1,<-b5]
      _=(1/2:G)*(∑JV∈W,‖c JV‖ ^2* ∑JW∈W,‖H (JV-JW)‖)+
          (1/2:G)*(∑JW∈W,‖c JW‖ ^2* ∑JV∈W,‖H (JV-JW)‖):=by
          congr 1
          · congr 1
            refine a0 rfl fun JV _=>(b5 _ _ _).symm
          · congr 1
            rw[g7]
            refine a0 rfl fun JW _=>(b5 _ _ _).symm
  have bJ: ∑JV∈W,‖c JV‖ ^2* ∑JW∈W,‖H (JV-JW)‖ <=Ol*S:=by
    calc ∑JV∈W,‖c JV‖ ^2* ∑JW∈W,‖H (JV-JW)‖
        <=∑JV∈W,‖c JV‖ ^2*Ol:=
          a2 fun JV Jo=>Ou (hB JV Jo) (a8 _)
      _=(∑JV∈W,‖c JV‖ ^2)*Ol:=(n8 _ _ _).symm
      _=Ol*S:=by rw[bI,f3]
  have aH: ∑JW∈W,‖c JW‖ ^2* ∑JV∈W,‖H (JV-JW)‖ <=Ol*S:=by
    have tB: ∀JW∈W,∑JV∈W,‖H (JV-JW)‖ <=Ol:=by
      intro JW Jr
      have G0: ∑JV∈W,‖H (JV-JW)‖ = ∑JV∈W,‖H (JW-JV)‖ :=by
        refine a0 rfl fun JV _=>?_;rw[show JV-JW= -(JW-JV) by ring,pF]
      rw[G0];exact hB JW Jr
    calc ∑JW∈W,‖c JW‖ ^2* ∑JV∈W,‖H (JV-JW)‖
        <=∑JW∈W,‖c JW‖ ^2*Ol:=
          a2 fun JW Jr=>Ou (tB JW Jr) (a8 _)
      _=(∑JW∈W,‖c JW‖ ^2)*Ol:=(n8 _ _ _).symm
      _=Ol*S:=by rw[bI,f3]
  linarith
 have hS2:S^2<=A*(Ol*S):=
  a6 zL (Ou (a6 eG vs) qC)
 nlinarith
def Ec (M:ℕ): ∑k∈Icc 1 M,(1:G)/(k:G)^2<=2:=by
 rcases A6 M 0 with rfl | hM
 · simp
 · have sg: ∀m:ℕ,1<=m->
      ∑k∈Icc 1 m,(1:G)/(k:G)^2<=2-1/(m:G):=by
    intro m hm;induction m,hm using Gs with
    | base=>norm_num
    | succ m hm ih=>
      have C6:Icc 1 (m+1)=insert (m+1) (Icc 1 m):=by ext x;simp only[d5,n1];omega
      rw[C6,r0 (by simp)]
      have T6:(0:G)<(m:G):=by positivity
      have fb:(0:G)<(m:G)+1:=by positivity
      have G3:(1:G)/((m:G)+1)^2<=1/(m:G)-1/((m:G)+1):=by
        have:1/(m:G)-1/((m:G)+1)=1/((m:G)*((m:G)+1)):=by field_simp[T6.ne',fb.ne'];ring
        rw[this];apply b0 (l5 T6 fb);nlinarith
      push_cast;linarith
   have hle:=sg M (HM hM)
   have:0<=(1:G)/(M:G):=by positivity
   linarith
theorem Eb {W:OQ G} (hW:BM W) {JV:G} (Jo:JV∈W): ∑JW∈W.erase JV,(1:G)/(JV-JW)^2<=8:=by
 have C6:W.erase JV=
    ((W.erase JV).filter (· < JV))∪((W.erase JV).filter (JV< ·)):=by
  ext x;simp only[v7,i0,a3];constructor
  · intro ⟨hne,e⟩
    rcases x1 hne with hlt | hgt
    · exact Or.inl ⟨⟨hne,e⟩,hlt⟩
    · exact Or.inr ⟨⟨hne,e⟩,hgt⟩
  · rintro (⟨h,_⟩ | ⟨h,_⟩)<;> exact h
 have At:Disjoint ((W.erase JV).filter (· < JV)) ((W.erase JV).filter (JV< ·)):=by rw[e9];intro x eF nq;simp only[a3] at eF nq;linarith
 have dV: ∀(S:OQ G) (s:G),
    (s=1\/s= -1)->
    (∀x∈S,x∈W/\1<=s*(x-JV))->
    ∑x∈S,(1:G)/(JV-x)^2<=2:=by
  intro S s hs hS;let φ:G->ℕ:=fun x=>Nat.floor (s*(x-JV))
  have aZ:Oh φ (S:Set G):=by
    intro x e Ov hy eD;by_contra hne;have yy:=(hS x e).1;have yv:=(hS Ov hy).1;have cw:1<=|x-Ov| :=hW x yy Ov yv hne;have jD:0<=s*(x-JV):=by linarith[(hS x e).2]
    have tn:0<=s*(Ov-JV):=by linarith[(hS Ov hy).2]
    have aB:(φ x:G)<=s*(x-JV):=Gm jD;have fX:s*(x-JV)<(φ x:G)+1:=Go _;have hy_lo:(φ Ov:G)<=s*(Ov-JV):=Gm tn;have hy_hi:s*(Ov-JV)<(φ Ov:G)+1:=Go _;have hφ_eq:(φ x:G)=(φ Ov:G):=by exact_mod_cast eD
    have cb: |s*(x-JV)-s*(Ov-JV)| < 1:=abs_lt.mpr ⟨by linarith,by linarith⟩
    have F5: |s*(x-JV)-s*(Ov-JV)| = |x-Ov| :=by
      have:s*(x-JV)-s*(Ov-JV)=s*(x-Ov):=by ring
      rw[this,s8];rcases hs with rfl | rfl<;> simp
    linarith
  have iK: ∀x∈S,1<=φ x:=by
    intro x e
    exact Nat.one_le_iff_ne_zero.mpr (by
      intro h0;have:=Go (s*(x-JV));change s*(x-JV)<(φ x:G)+1 at this;rw[h0] at this;simp at this
      linarith[(hS x e).2])
  set M:ℕ:=(S.image φ).sup id;have C9:S.image φ⊆Icc 1 M:=by intro k hk;rw[d5];rcases mem_image.mp hk with ⟨x,e,rfl⟩;exact ⟨iK x e,le_sup (f:=id) hk⟩
  calc ∑x∈S,(1:G)/(JV-x)^2
      <=∑x∈S,(1:G)/(φ x:G)^2:=by
        refine a2 fun x e=>?_;have MF:(0:G)<(φ x:G):=by exact_mod_cast (by have:=iK x e;omega:0< φ x)
        have jD:0<=s*(x-JV):=by linarith[(hS x e).2]
        have NV:(φ x:G)<=s*(x-JV):=Gm jD
        have hsq:(φ x:G)^2<=(JV-x)^2:=by
          have O:(φ x:G)^2<=(s*(x-JV))^2:=
            OH (a4 MF) NV 2
          have o:(s*(x-JV))^2=(JV-x)^2:=by rcases hs with rfl | rfl<;> ring
          linarith
        exact b0 (j9 MF 2) hsq
    _= ∑k∈S.image φ,(1:G)/(k:G)^2:=by rw[s2 (fun x e Ov hy eD=>aZ e hy eD)]
    _<=∑k∈Icc 1 M,(1:G)/(k:G)^2:=
        c3 C9 fun _ _ _=>by positivity
    _<=2:=Ec M
 have uu: ∑JW∈(W.erase JV).filter (· < JV), (1:G)/(JV-JW)^2<=2:=by
  refine dV _ (-1) (Or.inr rfl) fun x e=>?_;simp only[a3,v7] at e;have cw:=hW JV Jo x e.1.2 (Ir e.1.1);rw[b9 (sub_pos.mpr e.2)] at cw;exact ⟨e.1.2,by linarith⟩
 have qU: ∑JW∈(W.erase JV).filter (JV< ·), (1:G)/(JV-JW)^2<=2:=by
  refine dV _ 1 (Or.inl rfl) fun x e=>?_;simp only[a3,v7] at e;have cw:=hW x e.1.2 JV Jo e.1.1;rw[b9 (sub_pos.mpr e.2)] at cw;exact ⟨e.1.2,by linarith⟩
 rw[C6,j3 At];linarith
theorem Ea: ∃Ot:G,0< Ot/\ ∀(N:ℕ) (W:OQ G) (a:ℕ->Z), 4<=N->BM W->(∀JV∈W,∀JW∈W,|JV-JW| <=4*(N:G))-> ∑t∈W,‖∑n∈Icc N (2*N),a n*AV t n‖ ^2<= Ot*((N:G)+(W.card:G)*(N:G)^((2:G)/3))* ∑n∈Icc N (2*N), ‖a n‖ ^2:=by
 obtain ⟨KY,LI,tA⟩ :=Fw;refine ⟨3+8*KY,by positivity,fun N W a hN hW af=>?_⟩
 set Ol:G:=(3+8*KY)*((N:G)+(W.card:G)*(N:G)^((2:G)/3));have nf:0<=Ol:=by positivity
 refine Ed N W a Ol hN nf fun JV Jo=>?_;rw[<- y4 _ _ Jo]
 have hdiag:
    ‖∑n∈Icc 1 (3*N), (As N (n:G):Z)*AV (JV-JV) n‖ <=
      3*(N:G):=by
  calc ‖∑n∈Icc 1 (3*N), (As N (n:G):Z)*AV (JV-JV) n‖
      <=∑n∈Icc 1 (3*N),
          ‖(As N (n:G):Z)*AV (JV-JV) n‖ :=f0 _ _
    _<=∑_n∈Icc 1 (3*N), (1:G):=by
        refine a2 fun n _=>?_
        rw[d0,Gl,c4,
          c1 (Cu N (n:G)),Df,e3]
        exact Cx N (n:G)
    _=3*(N:G):=by simp
 have hoff:
    ∑JW∈W.erase JV,
      ‖∑n∈Icc 1 (3*N), (As N (n:G):Z)*AV (JV-JW) n‖ <=
      8*KY*(N:G)+KY*(W.card:G)*(N:G)^((2:G)/3):=by
  calc ∑JW∈W.erase JV,
        ‖∑n∈Icc 1 (3*N), (As N (n:G):Z)*AV (JV-JW) n‖
      <=∑JW∈W.erase JV,KY*((N:G)/(JV-JW)^2+(N:G)^((2:G)/3)):=by refine a2 fun JW Jr=>?_;have hne:JW≠JV:=(v7.mp Jr).1;have NL:JW∈W:=(v7.mp Jr).2;exact tA N (JV-JW) hN (sub_ne_zero.mpr (Ir hne)) (af JV Jo JW NL)
    _=KY*((N:G)*(∑JW∈W.erase JV,(1:G)/(JV-JW)^2)+
          ((W.erase JV).card:G)*(N:G)^((2:G)/3)):=by
        rw[<- b5,d1,e2,c5,
          b5]
        congr 1;congr 1;refine a0 rfl fun JW _=>by ring
    _<=KY*((N:G)*8+(W.card:G)*(N:G)^((2:G)/3)):=by
        apply Ou _ (a4 LI);apply e1
        · exact Ou (Eb hW Jo) (by positivity)
        · have N1:((W.erase JV).card:G)<=(W.card:G):=by exact_mod_cast c9 (erase_subset JV W)
          exact Om N1 (by positivity)
    _=8*KY*(N:G)+KY*(W.card:G)*(N:G)^((2:G)/3):=by ring
 have hW_nn:0<=(W.card:G)*(N:G)^((2:G)/3):=by positivity
 dsimp only[Ol];nlinarith
theorem EZ: ∃Ot:G,0< Ot/\ ∀(X:ℕ) (W:OQ G) (a:ℕ->Z), 4<=X->BM W->(∀JV∈W,∀JW∈W,|JV-JW| <=4*(X:G))-> ∑t∈W,‖∑n∈Icc X (4*X),a n*AV t n‖ ^2<= Ot*((X:G)+(W.card:G)*(X:G)^((2:G)/3))* ∑n∈Icc X (4*X), ‖a n‖ ^2:=by
 obtain ⟨KY,LI,we⟩ :=Ea;refine ⟨4*KY,by positivity,fun X W a hX hW af=>?_⟩
 have aJ:Icc X (4*X)=
    Icc X (2*X)∪Icc (2*X+1) (4*X):=by ext n;simp only[d5,i0];omega
 have At:Disjoint (Icc X (2*X)) (Icc (2*X+1) (4*X)):=by rw[e9];intro n O o;simp only[d5] at O o;omega
 have al: ∀t∈W,
    ‖∑n∈Icc X (4*X),a n*AV t n‖ ^2<=
      2* ‖∑n∈Icc X (2*X),a n*AV t n‖ ^2+
      2* ‖∑n∈Icc (2*X+1) (4*X),a n*AV t n‖ ^2:=by
  intro t _;rw[aJ,j3 At];set MZ:Z:= ∑n∈Icc X (2*X),a n*AV t n;set Ma:Z:= ∑n∈Icc (2*X+1) (4*X),a n*AV t n;have cm: ‖MZ+Ma‖ <=‖MZ‖ + ‖Ma‖ :=g9 MZ Ma
  have hsq: ‖MZ+Ma‖ ^2<=(‖MZ‖ + ‖Ma‖)^2:=
    OH (d2 _) cm 2
  nlinarith[a8 (‖MZ‖ - ‖Ma‖)]
 have eM:
    ∑t∈W,‖∑n∈Icc X (4*X),a n*AV t n‖ ^2<=
      2*(∑t∈W,‖∑n∈Icc X (2*X),a n*AV t n‖ ^2)+
      2*(∑t∈W,‖∑n∈Icc (2*X+1) (4*X),a n*AV t n‖ ^2):=by
  calc ∑t∈W,‖∑n∈Icc X (4*X),a n*AV t n‖ ^2
      <=∑t∈W,(2* ‖∑n∈Icc X (2*X),a n*AV t n‖ ^2+
          2* ‖∑n∈Icc (2*X+1) (4*X),a n*AV t n‖ ^2):=
        a2 al
    _=2*(∑t∈W,‖∑n∈Icc X (2*X),a n*AV t n‖ ^2)+
        2*(∑t∈W,‖∑n∈Icc (2*X+1) (4*X),a n*AV t n‖ ^2):=by rw[d1,<-b5,<-b5]
 have hpart1:=we X W a hX hW af;let Jm:ℕ->Z:=fun n=>if 2*X+1<=n then a n else 0;have ga:Icc (2*X+1) (4*X)⊆Icc (2*X) (2*(2*X)):=by intro n T;rw[d5] at T⊢;omega
 have Lq: ∀t:G,
    ∑n∈Icc (2*X+1) (4*X),a n*AV t n=
      ∑n∈Icc (2*X) (2*(2*X)),Jm n*AV t n:=by
  intro t
  calc ∑n∈Icc (2*X+1) (4*X),a n*AV t n
      = ∑n∈Icc (2*X+1) (4*X),Jm n*AV t n:=by refine a0 rfl fun n T=>?_;simp only[Jm,f2 (d5.mp T).1]
    _= ∑n∈Icc (2*X) (2*(2*X)),Jm n*AV t n:=by
        refine n0 ga fun n T hnot=>?_;rw[d5] at T hnot;have hlt: ¬(2*X+1<=n):=by omega
        simp only[Jm,d8 hlt,v0]
 have Lo:
    ∑n∈Icc (2*X) (2*(2*X)), ‖Jm n‖ ^2=
      ∑n∈Icc (2*X+1) (4*X), ‖a n‖ ^2:=by
  symm
  calc ∑n∈Icc (2*X+1) (4*X), ‖a n‖ ^2
      = ∑n∈Icc (2*X+1) (4*X), ‖Jm n‖ ^2:=by refine a0 rfl fun n T=>?_;simp only[Jm,f2 (d5.mp T).1]
    _= ∑n∈Icc (2*X) (2*(2*X)), ‖Jm n‖ ^2:=by
        refine n0 ga fun n T hnot=>?_;rw[d5] at T hnot;have hlt: ¬(2*X+1<=n):=by omega
        simp only[Jm,d8 hlt,n6,zero_pow (by norm_num:2≠0)]
 have rP: ∀JV∈W,∀JW∈W,|JV-JW| <=4*((2*X:ℕ):G):=by intro JV Jo JW Jr;have O:=af JV Jo JW Jr;push_cast;linarith
 have U0:=we (2*X) W Jm (by omega) hW rP
 simp_rw[<- Lq] at U0;rw[Lo] at U0
 have pO:((2*X:ℕ):G)^((2:G)/3)<=2*(X:G)^((2:G)/3):=by
  push_cast;rw[p1 (by norm_num:(0:G)<=2) (by positivity)]
  apply Om _ (by positivity)
  conv_rhs=>rw[<- c6 (2:G)]
  exact Ok (by norm_num) (by norm_num)
 have oQ:
    KY*(((2*X:ℕ):G)+(W.card:G)*((2*X:ℕ):G)^((2:G)/3))<=
      2*KY*((X:G)+(W.card:G)*(X:G)^((2:G)/3)):=by
  have O:((2*X:ℕ):G)+(W.card:G)*((2*X:ℕ):G)^((2:G)/3)<=
      2*((X:G)+(W.card:G)*(X:G)^((2:G)/3)):=by
    have E8:((2*X:ℕ):G)=2*(X:G):=by push_cast;ring
    have F5:(W.card:G)*((2*X:ℕ):G)^((2:G)/3)<=
        (W.card:G)*(2*(X:G)^((2:G)/3)):=
      Ou pO (by positivity)
    linarith
  nlinarith
 have ip:
    ∑n∈Icc X (4*X), ‖a n‖ ^2=
      (∑n∈Icc X (2*X), ‖a n‖ ^2)+
      (∑n∈Icc (2*X+1) (4*X), ‖a n‖ ^2):=by rw[aJ,j3 At]
 have hpart2:
    ∑t∈W,‖∑n∈Icc (2*X+1) (4*X),a n*AV t n‖ ^2<=
      2*KY*((X:G)+(W.card:G)*(X:G)^((2:G)/3))*
        ∑n∈Icc (2*X+1) (4*X), ‖a n‖ ^2:=
  a6 U0 (Om oQ
    (e6 fun _ _=>a8 _))
 have hA1_nn:0<=∑n∈Icc X (2*X), ‖a n‖ ^2:=
  e6 fun _ _=>a8 _
 have hF_nn:0<=KY*((X:G)+(W.card:G)*(X:G)^((2:G)/3)):=by positivity
 rw[ip];nlinarith
noncomputable def AR {X:ℕ} {l V:G} (L:AC X l V)
  (j:B L.J) (q:ℕ):ℕ:=
 ⌊(L.H j:G)*log (q:G)⌋₊
noncomputable def AL {X:ℕ} {l V:G} (L:AC X l V)
  (j:B L.J):OQ ℕ:=
 Icc ⌊(L.H j:G)*log (L.P j:G)⌋₊ ⌊(L.H j:G)*log (L.Q j:G)⌋₊
noncomputable def AM {X:ℕ} {l V:G} (L:AC X l V)
  (j:B L.J) (v:ℕ):G:=
 max (L.P j:G) (exp ((v:G)/(L.H j:G)))
noncomputable def BG {X:ℕ} {l V:G} (L:AC X l V)
  (j:B L.J) (v:ℕ):OQ ℕ:=
 (Ioc (L.P j) (L.Q j)).filter (fun q=>q.Prime/\AR L j q=v)
noncomputable def AQ {X:ℕ} {l V:G} (L:AC X l V)
  (j:B L.J) (v:ℕ) (t:G):Z:=
 ∑q∈BG L j v,((1/(q:G):G):Z)*
  OS (-(t:Z)*OR*(log (q:G):Z))
def BU {X:ℕ} {l V:G} (L:AC X l V)
  (j:B L.J) (t:G):Prop:=
 ∀v∈AL L j,‖AQ L j v t‖ <=(AM L j v)^(-(L.α j))
def Aw {X:ℕ} {l V:G} (L:AC X l V)
  (C R:G) (j:B L.J):Set G:=
 {t∈OT C R | BU L j t/\ ∀i:B L.J,i< j->¬BU L i t}
def Bh {X:ℕ} {l V:G} (L:AC X l V)
  (C R:G):Set G:=
 {t∈OT C R | ∀j:B L.J,¬BU L j t}
def Bl {X:ℕ} {l V:G} (L:AC X l V) (j:B L.J): 1< log (L.P j:G):=by
 have zz:(4:G)<=(L.P j:G):=by exact_mod_cast L.Ab j
 have E7:exp 1<(L.P j:G):=a1 (by linarith[i2]) zz
 have Q4:=x2 (f5 1) E7;rwa[j5] at Q4
def CU {X:ℕ} {l V:G} (L:AC X l V) (j:B L.J): 1< log (L.Q j:G):=by
 have CE:(L.P j:G)<(L.Q j:G):=by exact_mod_cast L.CE j
 have E6:(0:G)<(L.P j:G):=by have:=L.Ab j;positivity
 exact (Bl L j).trans (x2 E6 CE)
def CT {X:ℕ} {l V:G} (L:AC X l V) (j:B L.J): ((AL L j).card:G)<=L.AP j:=by
 have gQ:(1:G)<=(L.H j:G):=by exact_mod_cast L.Ah j
 have L4:0<=log (L.Q j:G):=by linarith[CU L j]
 have C9:AL L j⊆Icc 0 ⌊(L.H j:G)*log (L.Q j:G)⌋₊ :=
  t9 (Ip _) u8
 have Z4:(AL L j).card<=⌊(L.H j:G)*log (L.Q j:G)⌋₊ +1:=by have O:=c9 C9;rw[Hh] at O;omega
 have am:(⌊(L.H j:G)*log (L.Q j:G)⌋₊ :G)<=(L.H j:G)*log (L.Q j:G):=
  Gm (by positivity)
 have E8:((AL L j).card:G)<=(⌊(L.H j:G)*log (L.Q j:G)⌋₊ :G)+1:=by exact_mod_cast Z4
 unfold AC.AP;nlinarith
def BP {X:ℕ} {l V:G} (L:AC X l V) (j:B L.J) {v:ℕ} (hv:v∈AL L j): (L.P j:G)<=AM L j v/\AM L j v<=(L.Q j:G):=by
 constructor
 · exact b2 _ _
 · refine max_le (by exact_mod_cast (L.CE j).le) ?_
   have pS:v<=⌊(L.H j:G)*log (L.Q j:G)⌋₊ :=(d5.mp hv).2
   have T9:(0:G)<(L.H j:G):=by exact_mod_cast L.Ah j
   have L4:0<=log (L.Q j:G):=by linarith[CU L j]
   have hv_real:(v:G)<=(L.H j:G)*log (L.Q j:G):=
    (Nat.cast_le.mpr pS).trans (Gm (by positivity))
   have I6:(v:G)/(L.H j:G)<=log (L.Q j:G):=by rw[OA T9];linarith
   have J5:(0:G)<(L.Q j:G):=by
    exact_mod_cast (show 0< L.Q j by have:=L.Ab j;have:=L.CE j;omega)
   calc
     exp ((v:G)/(L.H j:G))<=exp (log (L.Q j:G)):=
       exp_le_exp.mpr I6
     _=(L.Q j:G):=g4 J5
def CS {X:ℕ} {l V:G} (L:AC X l V) (j:B L.J) {q:ℕ} (hq:q∈Ioc (L.P j) (L.Q j)): AR L j q∈AL L j:=by
 have cE:=d7.mp hq
 have E6:(0:G)<(L.P j:G):=by
  exact_mod_cast (show 0< L.P j by have:=L.Ab j;omega)
 have dy:(0:G)<(q:G):=by
  exact_mod_cast (show 0< q by have:=L.Ab j;have:=cE.1;omega)
 have vG:(0:G)<=(L.H j:G):=Gk _;refine d5.mpr ⟨?_,?_⟩
 · exact IF (Ou
    (a7 E6 (by exact_mod_cast cE.1.le)) vG)
 · exact IF (Ou
    (a7 dy (by exact_mod_cast cE.2)) vG)
def BJ {X:ℕ} {l V:G} (L:AC X l V) (j:B L.J) {v q:ℕ} (hq:q∈BG L j v): q.Prime/\L.P j< q/\q<=L.Q j/\ AM L j v<=(q:G)/\ (q:G)< AM L j v*exp (1/(L.H j:G)):=by
 simp only[BG,a3,d7] at hq;obtain ⟨⟨vu,wy⟩,L6,hv⟩ :=hq;have T9:(0:G)<(L.H j:G):=by exact_mod_cast L.Ah j
 have dy:(0:G)<(q:G):=by exact_mod_cast L6.pos
 have hlogq_nn:0<=log (q:G):=d3 (by exact_mod_cast L6.one_le)
 have pS:(v:G)<=(L.H j:G)*log (q:G):=by
  rw[<- hv];exact Gm (by positivity)
 have hv_lt:(L.H j:G)*log (q:G)<(v:G)+1:=by rw[<- hv];exact Go _
 have S8:exp ((v:G)/(L.H j:G))<=(q:G):=by
  have I6:(v:G)/(L.H j:G)<=log (q:G):=by rw[OA T9];linarith
  calc
    exp ((v:G)/(L.H j:G))<=exp (log (q:G)):=exp_le_exp.mpr I6
    _=(q:G):=g4 dy
 have hq_lt_exp:(q:G)< exp ((v:G)/(L.H j:G))*exp (1/(L.H j:G)):=by
  have I6:log (q:G)<(v:G)/(L.H j:G)+1/(L.H j:G):=by rw[<- add_div,OE T9];linarith
  calc
    (q:G)=exp (log (q:G)):=(g4 dy).symm
    _< exp ((v:G)/(L.H j:G)+1/(L.H j:G)):=exp_lt_exp.mpr I6
    _=exp ((v:G)/(L.H j:G))*exp (1/(L.H j:G)):=u3 _ _
 refine ⟨L6,vu,wy,max_le (by exact_mod_cast vu.le) S8,?_⟩
 exact hq_lt_exp.trans_le (Om (b4 _ _) (f5 _).le)
def EY {X:ℕ} {l V:G} (L:AC X l V) (j:B L.J): (AL L j).biUnion (BG L j)= (Ioc (L.P j) (L.Q j)).filter OU:=by
 ext q;simp only[t4,BG,a3];constructor
 · rintro ⟨_,_,pE,L6,_⟩
   exact ⟨pE,L6⟩
 · rintro ⟨pE,L6⟩
   exact ⟨AR L j q,CS L j pE,pE,L6,rfl⟩
def EX {X:ℕ} {l V:G} (L:AC X l V) (j:B L.J): (AL L j:Set ℕ).PairwiseDisjoint (BG L j):=by intro v₁ _ v₂ _ hne;rw[Function.onFun,e9];intro q O o;simp only[BG,a3] at O o;exact hne (O.2.2.symm.trans o.2.2)
def DH {X:ℕ} {l V:G} (L:AC X l V) (j:B L.J) (v:ℕ): ∑q∈BG L j v,(1:G)/(q:G)<=1:=by
 let S:=BG L j v;let qv:=AM L j v;have P0:(4:G)<=qv:=a6 (by exact_mod_cast L.Ab j) (b2 _ _)
 have S8:exp (1/(L.H j:G))<=exp 1:=by
  refine exp_le_exp.mpr ?_;have gQ:(1:G)<=(L.H j:G):=by exact_mod_cast L.Ah j
  exact OB gQ (by positivity)
 have hexp1_lt3:exp 1< 3:=by linarith[i2]
 rcases t5 qv 8 with wV | hge8
 ·
  have C9:S⊆({5,7,11,13,17,19,23}:OQ ℕ):=by
    intro q hq;obtain ⟨L6,vu,_,_,T5⟩ :=BJ L j hq;have yS:5<=q:=by have:=L.Ab j;omega
    have nP:(q:G)< 24:=by
      calc
        (q:G)< qv*exp (1/(L.H j:G)):=T5
        _<=qv*exp 1:=Ou S8 (by linarith)
        _< 8*3:=mul_lt_mul wV hexp1_lt3.le (f5 1) (by norm_num)
        _=24:=by norm_num
    have wz:q<=23:=by
      have:q< 24:=by exact_mod_cast nP
      omega
    have:q=5\/q=7\/q=11\/q=13\/q=17\/q=19\/q=23:=by have cE:q∈Icc 5 23:=d5.mpr ⟨yS,wz⟩;revert L6;fin_cases cE<;> decide
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl<;> simp
  calc
    ∑q∈S,(1:G)/(q:G)
      <=∑q∈({5,7,11,13,17,19,23}:OQ ℕ), (1:G)/(q:G):=
        c3 C9 fun _ _ _=>by positivity
    _<=1:=by norm_num
 ·
  let M:ℕ:= ⌊qv⌋₊;let N:ℕ:= ⌊qv*exp 1⌋₊;have hM8:8<=M:=Gt hge8;have pw:6<=M-2:=by omega
  rcases t5 N (M-2) with zB | hMN
  ·
    have mw:S= ∅ :=by
      rw[eq_empty_iff_forall_notMem];intro q hq;obtain ⟨_,_,_,H8,T5⟩ :=BJ L j hq;have nR:M<=q:=Ie H8
      have nQ:q<=N:=Gt (T5.le.trans
        (Ou S8 (by linarith)))
      omega
    change ∑q∈S,(1:G)/(q:G)<=1;rw[mw];simp
  ·
    have h2sum:
        2* ∑q∈S,(1:G)/(q:G)<=∑n∈Ioc (M-2) N,(1:G)/(n:G):=by
      have ob: ∀q∈S,Odd q:=by
        intro q hq;obtain ⟨L6,vu,_,_,_⟩ :=BJ L j hq;have wI:q≠2:=by have:=L.Ab j;omega
        exact L6.odd_of_ne_two wI
      have ko:
          2* ∑q∈S,(1:G)/(q:G)<=
            ∑q∈S,((1:G)/((q-1:ℕ):G)+(1:G)/(q:G)):=by
        rw[b5];refine a2 fun q hq=>?_;obtain ⟨L6,_,_,_,_⟩ :=BJ L j hq
        have km:(0:G)<((q-1:ℕ):G):=by
          have:=L6.two_le;exact_mod_cast (show 0< q-1 by omega)
        have hle:(1:G)/(q:G)<=(1:G)/((q-1:ℕ):G):=
          b0 km (by exact_mod_cast HF q 1)
        linarith
      have At:Disjoint S (S.image (fun q=>q-1)):=by
        rw[e9];intro x ts tt;rcases mem_image.mp tt with ⟨Ov,yw,rfl⟩;have yx:=ob (Ov-1) ts;have yu:=ob Ov yw;obtain ⟨k,hk⟩ :=yu;have:Even (Ov-1):= ⟨k,by omega⟩
        exact (Nat.not_even_iff_odd.mpr yx) this
      have aZ:Oh (fun q:ℕ=>q-1) (S:Set ℕ):=by intro x e Ov hy eD;have nq:=(BJ L j e).1.two_le;have yg:=(BJ L j hy).1.two_le;dsimp only at eD;omega
      have eL:
          ∑q∈S,((1:G)/((q-1:ℕ):G)+(1:G)/(q:G))=
            ∑n∈S∪S.image (fun q=>q-1), (1:G)/(n:G):=by
        rw[j3 At,s2 (fun x e Ov hy h=>aZ e hy h),
          d1,add_comm]
      have C9:S∪S.image (fun q=>q-1)⊆Ioc (M-2) N:=by
        intro n T;rcases i0.mp T with O | o
        · obtain ⟨_,_,_,H8,T5⟩ :=BJ L j O
          have hn_ge_M:M<=n:=Ie H8
          have oc:n<=N:=Gt (T5.le.trans
            (Ou S8 (by linarith)))
          exact d7.mpr ⟨by omega,oc⟩
        · rcases mem_image.mp o with ⟨q,hq,rfl⟩
          obtain ⟨_,_,_,H8,T5⟩ :=BJ L j hq
          have nR:M<=q:=Ie H8
          have nQ:q<=N:=Gt (T5.le.trans
            (Ou S8 (by linarith)))
          exact d7.mpr ⟨by omega,by omega⟩
      calc
        2* ∑q∈S,(1:G)/(q:G)
          <=∑n∈S∪S.image (fun q=>q-1), (1:G)/(n:G):=by rw[<- eL];exact ko
        _<=∑n∈Ioc (M-2) N,(1:G)/(n:G):=
            c3 C9 fun _ _ _=>by positivity
    have qi:=Fk (M-2) N (by omega) hMN
    have pv:(0:G)<((M-2:ℕ):G):=by positivity
    have sF:(5/8:G)*qv<=((M-2:ℕ):G):=by
      have hlt:qv<(M:G)+1:=Go qv
      have E8:((M-2:ℕ):G)=(M:G)-2:=by
        rw[Gw (by omega)];norm_num
      linarith
    have mJ:(N:G)<=qv*exp 1:=Gm (by positivity)
    have cy:(N:G)/((M-2:ℕ):G)<=(8/5:G)*exp 1:=by
      calc
        (N:G)/((M-2:ℕ):G)
          <=(qv*exp 1)/((5/8:G)*qv):=
            Nz (by positivity) mJ (by positivity) sF
        _=(8/5:G)*exp 1:=by field_simp[show qv≠0 by linarith]
    have D4:(0:G)<(N:G):=by exact_mod_cast (show 0< N by omega)
    have D3:log ((N:G)/((M-2:ℕ):G))<=8/5:=by
      calc
        log ((N:G)/((M-2:ℕ):G))
          <=log ((8/5:G)*exp 1):=
            a7 (l2 D4 pv) cy
        _=log (8/5:G)+1:=by
            rw[d6 (by norm_num) (f5 1).ne',j5]
        _<=((8/5:G)-1)+1:=by
            linarith[b7 (show (0:G)< 8/5 by norm_num)]
        _=8/5:=by ring
    have gp:(1:G)/((M-2:ℕ):G)<=1/6:=
      b0 (by norm_num) (by exact_mod_cast pw)
    linarith
def CP {X:ℕ} {l V:G} (L:AC X l V) (j:B L.J) (v:ℕ):Nj (AQ L j v):=by unfold AQ;refine c8 _ fun q _=>?_;refine e8.mul (Complex.continuous_exp.comp ?_);exact ((Complex.continuous_ofReal.neg.mul e8).mul e8)
def Cj {X:ℕ} {l V:G} (L:AC X l V) (j:B L.J):OL {t:G | BU L j t}:=by
 have G0:{t:G | BU L j t}=
    ⋂v∈AL L j,{t:G | ‖AQ L j v t‖ <=(AM L j v)^(-(L.α j))}:=by ext t;simp[BU]
 rw[G0];refine z8 _ fun v _=>?_;exact (isClosed_le (CP L j v).norm e8).measurableSet
def CO {X:ℕ} {l V:G} (L:AC X l V) (C R:G) (j:B L.J):OL (Aw L C R j):=by
 have G0:Aw L C R j=
    (OT C R∩{t:G | BU L j t})∩
      ⋂i∈univ.filter (fun i:B L.J=>i< j), {t:G | BU L i t}ᶜ:=by
  ext t
  simp only[Aw,Hp,Ig,Set.mem_iInter,a3,
    m4,t1,Set.mem_compl_iff]
  tauto
 rw[G0];refine (measurableSet_Icc.inter (Cj L j)).inter ?_;exact z8 _ fun i _=>(Cj L i).compl
theorem DG {X:ℕ} {l V:G} (L:AC X l V) (C R:G): OL (Bh L C R):=by
 have G0:Bh L C R=
    OT C R∩ ⋂j:B L.J,{t:G | BU L j t}ᶜ:=by ext t;simp[Bh]
 rw[G0];exact measurableSet_Icc.inter (MeasurableSet.iInter fun j=>(Cj L j).compl)
theorem DF {X:ℕ} {l V:G} (L:AC X l V) (C R:G):
  Bh L C R⊆OT C R:=
 fun _ ht=>ht.1
def EW {X:ℕ} {l V:G} (L:AC X l V) (C R:G): Set.Icc C R=(⋃j:B L.J,Aw L C R j)∪Bh L C R:=by
 ext t;simp only[Iv,ID];constructor
 · intro ht
   by_cases h: ∃j:B L.J,BU L j t
   · left
     let S:=univ.filter fun j:B L.J=>BU L j t
     have hS:S.Nonempty:=by obtain ⟨j,hj⟩ :=h;exact ⟨j,a3.mpr ⟨m4 j,hj⟩⟩
     let Kq:=S.min' hS
     have MR:=a3.mp (S.min'_mem hS)
     refine ⟨Kq,ht,MR.2,fun i hi yL=>?_⟩
     have rF:i∈S:=a3.mpr ⟨m4 i,yL⟩
     exact not_lt.mpr (S.min'_le i rF) hi
   · right
     push Not at h
     exact ⟨ht,h⟩
 · rintro (⟨j,hj⟩ | hu)
   · exact hj.1
   · exact hu.1
def EV {X:ℕ} {l V:G} (L:AC X l V) {C R:G} (hT:C<=R) {f:G->G} (hf:Nj f): ∫t in C..R,f t= (∑j:B L.J,∫t in Aw L C R j,f t)+ ∫t in Bh L C R,f t:=by
 rw[Gq hT,<-w4,
  EW L C R]
 have hint_Icc:OJ f (OT C R) volume:=
  hf.integrableOn_Icc
 have lm: ∀j:B L.J,
    OJ f (Aw L C R j) volume:=
  fun j=>hint_Icc.mono_set (fun _ ht=>ht.1)
 have rE:OJ f (Bh L C R) volume:=
  hint_Icc.mono_set (DF L C R)
 have dT:
    OJ f (⋃j:B L.J,Aw L C R j) volume:=by
  have G0:(⋃j:B L.J,Aw L C R j)= ⋃j∈(univ:OQ (B L.J)),
      Aw L C R j:=by simp
  rw[G0];exact integrableOn_finset_iUnion.mpr fun j _=>lm j
 have lH:Disjoint (⋃j:B L.J,Aw L C R j) (Bh L C R):=by rw[HI];intro t vm hUmem;rcases Set.mem_iUnion.mp vm with ⟨j,hj⟩;exact hUmem.2 j hj.2.1
 rw[n9 lH (DG L C R) dT rE];congr 1
 have oH:
    ((univ:OQ (B L.J)):Set (B L.J)).PairwiseDisjoint (Aw L C R):=by
  intro Nt _ Nu _ hne;rw[Function.onFun,HI];intro t O o;rcases x1 hne with hlt | hgt
  · exact o.2.2 Nt hlt O.2.1
  · exact O.2.2 Nu hgt o.2.1
 have G0:(⋃j:B L.J,Aw L C R j)=
    ⋃j∈(univ:OQ (B L.J)),Aw L C R j:=by simp
 rw[G0,n7 univ
  (fun j _=>CO L C R j) oH (fun j _=>lm j)]
def DE {H:ℕ} (hH:1<=H): exp (1/(H:G))-1<=2/(H:G):=by
 set x:G:=1/(H:G);have bu:0<=x:=by positivity
 have eF:x<=1:=by
  have gQ:(1:G)<=(H:G):=by exact_mod_cast hH
  exact OB gQ (by positivity)
 have uW:=convexOn_exp.2 (Set.mem_univ (0:G)) (Set.mem_univ (1:G))
  (show 0<=1-x by linarith) bu (by ring)
 simp only[r8,p0,s1,e3,exp_zero] at uW;have he3:exp 1<=3:=by linarith[i2]
 have nq:2/(H:G)=2*x:=by ring
 nlinarith
def EU (H:ℕ): 1-(exp (1/(H:G)))⁻¹<=1/(H:G):=by rw[<- exp_neg];linarith[f6 (-(1/(H:G)))]
def By {X:ℕ} {l:G} (Ja:0< l) (Jb:l< 1/4) (G5:16<=(X:G)^(l/4)): 4<=(X:G)^(l/8)/\ 256<=(X:G)^(l/2)/\ 256<=(X:G)/\ 256<=(X:G)^(1-l)/\ (X:G)^(l/8)<(X:G)^(1-l/2):=by
 have D7:(0:G)<(X:G):=by
  by_contra hle;push Not at hle;have hX0:X=0:=by have:(X:G)<=0:=hle;exact_mod_cast (le_antisymm this (Gk X))
  subst hX0;simp[s0 (show l/4≠0 by linarith)] at G5
  linarith
 have D8:(1:G)<=(X:G):=by
  have:1<=X:=by
    by_contra hlt;have:X=0:=by omega
    subst this;simp[s0 (show l/4≠0 by linarith)] at G5
    linarith
  exact_mod_cast this
 have h8:4<=(X:G)^(l/8):=by
  have hsq:((X:G)^(l/8))^2=(X:G)^(l/4):=by rw[<- b8,<-c7 D7.le];congr 1;ring
  nlinarith[a9 D7 (l/8)]
 have o:256<=(X:G)^(l/2):=by
  have hsq:((X:G)^(l/4))^2=(X:G)^(l/2):=by rw[<- b8,<-c7 D7.le];congr 1;ring
  nlinarith
 have W7:256<=(X:G):=by
  have O:(X:G)^(l/2)<=(X:G)^(1:G):=
    Ok D8 (by linarith)
  rw[c6] at O;linarith
 have vV:256<=(X:G)^(1-l):=by
  have O:(X:G)^(l/2)<=(X:G)^(1-l):=
    Ok D8 (by linarith)
  linarith
 have hlt:(X:G)^(l/8)<(X:G)^(1-l/2):=
  w5 (by linarith) (by linarith)
 exact ⟨h8,o,W7,vV,hlt⟩
noncomputable def Bp {X:ℕ} {l V:G} (L:AC X l V)
  (j:B L.J) (v:ℕ):OQ ℕ:=
 (Ioc ⌊(X:G)^(l/4)/AM L j v⌋₊
            ⌊(X:G)^(l/2)/AM L j v⌋₊).filter fun b=>
  (∀i:B L.J,i≠j->∃q':ℕ,q'.Prime/\L.P i< q'/\q'<=L.Q i/\q'∣b)/\
  (∀q':ℕ,q'.Prime->L.P L.y< q'->¬(q'^2∣b))
def Be {X:ℕ} {l V:G} (L:AC X l V) (j:B L.J) (b:ℕ):ℕ:=
 ((Ioc (L.P j) (L.Q j)).filter (fun q=>q.Prime/\q∣b)).card
noncomputable def AX {X:ℕ} {l V:G} (L:AC X l V)
  (j:B L.J) (v:ℕ) (m:ℕ):G:=
 if (X:G)/AM L j v<=(m:G)/\(m:G)<=4*(X:G)/AM L j v then
  ∑b∈(Bp L j v).filter (fun b=>b∣m/\(m/b).Prime),
    (1:G)/((Be L j b+1:ℕ):G)
 else 0
noncomputable def AS {X:ℕ} {l V:G} (L:AC X l V)
  (j:B L.J) (v:ℕ) (t:G):Z:=
 ∑m∈Icc 1 (4*X), ((AX L j v m/(m:G):G):Z)*
  OS (-(t:Z)*OR*(log (m:G):Z))
noncomputable def BD {X:ℕ} {l V:G} (L:AC X l V)
  (j:B L.J) (n:ℕ):G:=
 ∑q∈(Ioc (L.P j) (L.Q j)).filter (fun q=>q.Prime/\q∣n),
  AX L j (AR L j q) (n/q)
def Ci {X:ℕ} {l V:G} (L:AC X l V) (j:B L.J) (v m:ℕ):0<=AX L j v m:=by
 unfold AX;split_ifs
 · exact e6 fun _ _=>by positivity
 · exact u8
def Bg {X:ℕ} {l V:G} (L:AC X l V) (j:B L.J) (v m:ℕ) (hm:AX L j v m≠0): (X:G)/AM L j v<=(m:G)/\(m:G)<=4*(X:G)/AM L j v:=by
 unfold AX at hm;split_ifs at hm with h
 · exact h
 · exact absurd rfl hm
def Ch {X:ℕ} {l V:G} (L:AC X l V) (Ja:0< l) (Jb:l< 1/4) (G5:16<=(X:G)^(l/4)) (j:B L.J) {v:ℕ} (hv:v∈AL L j) {m:ℕ} (dL:(X:G)/AM L j v<=(m:G)) (gi:(m:G)<=4*(X:G)/AM L j v) {Kh Ki:ℕ} (LM:Kh∈Bp L j v) (LN:Ki∈Bp L j v) (KL:Kh∣m) (KM:Ki∣m) (Kn:(m/Kh).Prime) (KP:(m/Ki).Prime): Kh=Ki:=by
 obtain ⟨_,_,W7,vV,_⟩ :=By Ja Jb G5;have D7:(0:G)<(X:G):=by linarith
 have D0:(0:G)< AM L j v:=by
  have:=L.Ab j;have:=(BP L j hv).1;linarith[show (4:G)<=(L.P j:G) by exact_mod_cast L.Ab j]
 have P0:(4:G)<=AM L j v:=
  (by exact_mod_cast L.Ab j:(4:G)<=(L.P j:G)).trans (BP L j hv).1
 by_cases dE:m/Kh=m/Ki
 · have O:Kh*(m/Kh)=m:=Gn KL
   have o:Ki*(m/Ki)=m:=Gn KM
   rw[dE] at O
   exact He KP.pos (O.trans o.symm)
 · exfalso
   have lL:Od (m/Kh) (m/Ki):=(HW Kn KP).mpr dE
   have O3:(m/Kh)*(m/Ki)∣m:=
    lL.mul_dvd_of_dvd_of_dvd (HD KL) (HD KM)
   have U1:0< m:=by have O:(0:G)<(m:G):=a1 (l2 D7 D0) dL;exact_mod_cast O
   have O2:(((m/Kh:ℕ):G))*(((m/Ki:ℕ):G))<=(m:G):=by exact_mod_cast IQ U1 O3
   have dw: ∀b∈Bp L j v,b∣m->(X:G)^(1-l/2)<=((m/b:ℕ):G):=by
    intro b hb H7;have lS:=d7.mp (a3.mp hb).1;have bg:(0:G)<(b:G):=by exact_mod_cast (show 0< b by omega)
    have eh:(b:G)<=(X:G)^(l/2)/AM L j v:=
      (Nat.cast_le.mpr lS.2).trans (Gm (by positivity))
    have E8:((m/b:ℕ):G)=(m:G)/(b:G):=by exact_mod_cast Ht H7 bg.ne'
    rw[E8]
    calc
      (X:G)^(1-l/2)
        =((X:G)/AM L j v)/((X:G)^(l/2)/AM L j v):=by rw[k8 D7,c6];field_simp[D0.ne']
      _<=(m:G)/(b:G):=Nz (by positivity) dL bg eh
   have O:=dw Kh LM KL
   have o:=dw Ki LN KM
   have aP:(X:G)^(2-l)<=(((m/Kh:ℕ):G))*(((m/Ki:ℕ):G)):=by
    have F5:(X:G)^(2-l)=(X:G)^(1-l/2)*(X:G)^(1-l/2):=by rw[<- c2 D7];congr 1;ring
    rw[F5];exact b1 O o (by positivity) (by positivity)
   have hm_le_X:(m:G)<=(X:G):=by
    calc
      (m:G)<=4*(X:G)/AM L j v:=gi
      _<=4*(X:G)/4:=a5 (by positivity) (by norm_num) P0
      _=(X:G):=by ring
   have vh:(X:G)<(X:G)^(2-l):=by
    have C6:(X:G)^(2-l)=(X:G)^(1-l)*(X:G):=by rw[<- v2 D7.ne'];congr 1;ring
    rw[C6];nlinarith
   linarith
def Cg {X:ℕ} {l V:G} (L:AC X l V) (Ja:0< l) (Jb:l< 1/4) (G5:16<=(X:G)^(l/4)) (j:B L.J) {v:ℕ} (hv:v∈AL L j) (m:ℕ): AX L j v m<=1:=by
 unfold AX;split_ifs with h
 · let Oz:=(Bp L j v).filter (fun b=>b∣m/\(m/b).Prime)
   have N1:Oz.card<=1:=by
    rw[card_le_one];intro Kh LM Ki LN;simp only[Oz,a3] at LM LN
    exact Ch L Ja Jb G5 j hv h.1 h.2 LM.1 LN.1 LM.2.1 LN.2.1
      LM.2.2 LN.2.2
   calc
     ∑b∈Oz,(1:G)/((Be L j b+1:ℕ):G)
       <=∑_b∈Oz,(1:G):=by
         refine a2 fun b _=>?_
         exact OB (by exact_mod_cast (show 1<=Be L j b+1 by omega))
           (by positivity)
     _=(Oz.card:G):=by simp
     _<=1:=by exact_mod_cast N1
 · norm_num
def ET {X:ℕ} {l V:G} (L:AC X l V) (Ja:0< l) (Jb:l< 1/4) (G5:16<=(X:G)^(l/4)) (j:B L.J) (t:G): ∑v∈AL L j,AQ L j v t*AS L j v t= Al (fun n=>((BD L j n/(n:G):G):Z)) (12*X) t:=by
 obtain ⟨h8,_,W7,_,_⟩ :=By Ja Jb G5;have D7:(0:G)<(X:G):=by linarith
 have O:
    ∑v∈AL L j,AQ L j v t*AS L j v t=
      ∑q∈(Ioc (L.P j) (L.Q j)).filter OU,
        ((1/(q:G):G):Z)*
          OS (-(t:Z)*OR*(log (q:G):Z))*
          AS L j (AR L j q) t:=by
  calc
    ∑v∈AL L j,AQ L j v t*AS L j v t
      = ∑v∈AL L j,∑q∈BG L j v,
          ((1/(q:G):G):Z)*
            OS (-(t:Z)*OR*(log (q:G):Z))*
            AS L j v t:=by
          refine a0 rfl fun v _=>by rw[AQ,n8]
    _= ∑v∈AL L j,∑q∈BG L j v,
          ((1/(q:G):G):Z)*
            OS (-(t:Z)*OR*(log (q:G):Z))*
            AS L j (AR L j q) t:=by refine a0 rfl fun v _=>a0 rfl fun q hq=>?_;rw[(a3.mp hq).2.2]
    _= ∑q∈(AL L j).biUnion (BG L j),
          ((1/(q:G):G):Z)*
            OS (-(t:Z)*OR*(log (q:G):Z))*
            AS L j (AR L j q) t:=
          (sum_biUnion (EX L j)).symm
    _=_:=by rw[EY]
 rw[O]
 have o:
    ∀q∈(Ioc (L.P j) (L.Q j)).filter OU,
      ((1/(q:G):G):Z)*
        OS (-(t:Z)*OR*(log (q:G):Z))*
        AS L j (AR L j q) t=
      ∑n∈Icc 1 (12*X),
        if q∣n then
          ((AX L j (AR L j q) (n/q)/(n:G):G):Z)*
            OS (-(t:Z)*OR*(log (n:G):Z))
        else 0:=by
  intro q hq;have H5:q∈Ioc (L.P j) (L.Q j):=(a3.mp hq).1;have D5:q.Prime:=(a3.mp hq).2
  have G6:q∈BG L j (AR L j q):=
    a3.mpr ⟨H5,D5,rfl⟩
  obtain ⟨_,_,_,H8,T5⟩ :=BJ L j G6;have Q6:AR L j q∈AL L j:=CS L j H5
  have P0:(4:G)<=AM L j (AR L j q):=
    (by exact_mod_cast L.Ab j:(4:G)<=(L.P j:G)).trans
      (BP L j Q6).1
  have kk:AM L j (AR L j q)<=(X:G)^(l/8):=
    (BP L j Q6).2.trans (L.Bb j)
  have ea:exp (1/(L.H j:G))< 3:=by
    have gQ:(1:G)<=(L.H j:G):=by exact_mod_cast L.Ah j
    have O:exp (1/(L.H j:G))<=exp 1:=
      exp_le_exp.mpr (OB gQ (by positivity))
    linarith[i2]
  rw[AS,b5]
  have mR:
      ∑m∈Icc 1 (4*X),
        ((1/(q:G):G):Z)*
          OS (-(t:Z)*OR*(log (q:G):Z))*
          (((AX L j (AR L j q) m/(m:G):G):Z)*
            OS (-(t:Z)*OR*(log (m:G):Z)))=
      ∑m∈(Icc 1 (4*X)).filter (fun m=>AX L j (AR L j q) m≠0),
        ((AX L j (AR L j q) m/((q*m:ℕ):G):G):Z)*
          OS (-(t:Z)*OR*(log ((q*m:ℕ):G):Z)):=by
    rw[e7];refine a0 rfl fun m hm=>?_;by_cases hr:AX L j (AR L j q) m=0
    · simp[hr]
    · rw[f2 hr]
      have T6:(0:G)<(m:G):=by exact_mod_cast (d5.mp hm).1
      have dy:(0:G)<(q:G):=by exact_mod_cast D5.pos
      have Q4:log ((q*m:ℕ):G)=log (q:G)+log (m:G):=by rw[Gy,d6 dy.ne' T6.ne']
      have bf:((1/(q:G):G):Z)*((AX L j (AR L j q) m/(m:G):G):Z)=
          ((AX L j (AR L j q) m/((q*m:ℕ):G):G):Z):=by rw[<- IH];congr 1;rw[Gy];ring
      have E7:
          OS (-(t:Z)*OR*(log (q:G):Z))*
            OS (-(t:Z)*OR*(log (m:G):Z))=
          OS (-(t:Z)*OR*(log ((q*m:ℕ):G):Z)):=by rw[<- HP,Q4];congr 1;push_cast;ring
      calc
        ((1/(q:G):G):Z)*
            OS (-(t:Z)*OR*(log (q:G):Z))*
            (((AX L j (AR L j q) m/(m:G):G):Z)*
              OS (-(t:Z)*OR*(log (m:G):Z)))
          =(((1/(q:G):G):Z)*((AX L j (AR L j q) m/(m:G):G):Z))*
            (OS (-(t:Z)*OR*(log (q:G):Z))*
              OS (-(t:Z)*OR*(log (m:G):Z))):=by ring
        _=_:=by rw[bf,E7]
  have my:
      ∑n∈Icc 1 (12*X),
        (if q∣n then
          ((AX L j (AR L j q) (n/q)/(n:G):G):Z)*
            OS (-(t:Z)*OR*(log (n:G):Z))
        else 0)=
      ∑n∈(Icc 1 (12*X)).filter
          (fun n=>q∣n/\AX L j (AR L j q) (n/q)≠0),
        ((AX L j (AR L j q) (n/q)/(n:G):G):Z)*
          OS (-(t:Z)*OR*(log (n:G):Z)):=by rw[e7];refine a0 rfl fun n _=>?_;by_cases O:q∣n<;> by_cases o:AX L j (AR L j q) (n/q)=0<;> simp[O,o]
  rw[mR,my];refine sum_bij (fun m _=>q*m) ?_ ?_ ?_ ?_
  · intro m hm
    simp only[a3,d5] at hm⊢
    obtain ⟨⟨jB,_⟩,hr⟩ :=hm
    obtain ⟨P3,Q3⟩ :=Bg L j (AR L j q) m hr
    have ww:1<=q*m:=Hd D5.pos (by omega)
    have tP:q*m<=12*X:=by
      have hlt:((q*m:ℕ):G)< 12*(X:G):=by
        rw[Gy]
        calc
          (q:G)*(m:G)
            <=(q:G)*(4*(X:G)/AM L j (AR L j q)):=by gcongr
          _<(AM L j (AR L j q)*exp (1/(L.H j:G)))*
                (4*(X:G)/AM L j (AR L j q)):=by
              have pM:(0:G)< 4*(X:G)/AM L j (AR L j q):=
                l2 (by positivity) (by linarith)
              exact l0 T5 pM
          _=4*exp (1/(L.H j:G))*(X:G):=by
              field_simp[show AM L j (AR L j q)≠0 by linarith]
          _< 4*3*(X:G):=by nlinarith
          _=12*(X:G):=by ring
      have hlt_nat:q*m< 12*X:=by exact_mod_cast hlt
      omega
    refine ⟨⟨ww,tP⟩,f7 q m,?_⟩
    rwa[HZ m D5.pos]
  · intro KH _ KC _ h
    exact HO D5.pos h
  · intro n T
    simp only[a3,d5] at T
    obtain ⟨⟨_,_⟩,H7,hr⟩ :=T
    obtain ⟨P3,Q3⟩ :=Bg L j (AR L j q) (n/q) hr
    have wH:1<=n/q:=by
      have hge:(1:G)<=((n/q:ℕ):G):=by
        have O:(1:G)<=(X:G)/AM L j (AR L j q):=by
          rw[r2 (by linarith)]
          calc
            AM L j (AR L j q)<=(X:G)^(l/8):=kk
            _<=(X:G)^(1:G):=
              Ok (by linarith) (by linarith)
            _=(X:G):=c6 _
        linarith
      exact_mod_cast hge
    have wG:n/q<=4*X:=by
      have hle:((n/q:ℕ):G)<=4*(X:G):=by
        calc
          ((n/q:ℕ):G)<=4*(X:G)/AM L j (AR L j q):=Q3
          _<=4*(X:G)/4:=a5 (by positivity) (by norm_num) P0
          _<=4*(X:G):=by linarith
      exact_mod_cast hle
    exact ⟨n/q,a3.mpr ⟨d5.mpr ⟨wH,wG⟩,hr⟩,
      Gn H7⟩
  · intro m _
    rw[HZ m D5.pos]
 rw[a0 rfl o,g7];unfold Al;refine a0 rfl fun n _=>?_;dsimp only;unfold BD;rw[sum_div,IG,n8];rw[e7,e7];refine a0 rfl fun q _=>?_;by_cases ns:q.Prime<;> by_cases H7:q∣n<;> simp[ns,H7]
def ES {X:ℕ} {l V:G} (L:AC X l V)
  (j:B L.J) (n:ℕ):0<=BD L j n:=
 e6 fun _ _=>Ci L j _ _
def ER {X:ℕ} {l V:G} (L:AC X l V) (Ja:0< l) (Jb:l< 1/4) (G5:16<=(X:G)^(l/4)) (j:B L.J) (n:ℕ):BD L j n<=1:=by
 obtain ⟨_,o,W7,vV,_⟩ :=By Ja Jb G5;have D7:(0:G)<(X:G):=by linarith
 have ea:exp (1/(L.H j:G))< 3:=by
  have gQ:(1:G)<=(L.H j:G):=by exact_mod_cast L.Ah j
  have O:exp (1/(L.H j:G))<=exp 1:=
    exp_le_exp.mpr (OB gQ (by positivity))
  linarith[i2]
 let Qs:=(Ioc (L.P j) (L.Q j)).filter (fun q=>q.Prime/\q∣n);let L5:=Qs.filter (fun q=>AX L j (AR L j q) (n/q)≠0);have uX:BD L j n= ∑q∈L5,AX L j (AR L j q) (n/q):=by symm;dsimp only[L5];rw[e7];unfold BD;refine a0 rfl fun q _=>?_;by_cases h:AX L j (AR L j q) (n/q)=0<;> simp[h]
 rw[uX];rcases L5.eq_empty_or_nonempty with sP | ⟨LZ,Lz⟩
 · simp[sP]
 ·
  have P6: ∀q∈L5,
      ∃b∈Bp L j (AR L j q),
        b∣(n/q)/\((n/q)/b).Prime/\
        AX L j (AR L j q) (n/q)=(1:G)/((Be L j b+1:ℕ):G)/\
        (X:G)<=(n:G)/\(n:G)<=12*(X:G)/\
        ((q*b:ℕ):G)<=3*(X:G)^(l/2):=by
    intro q hq;have aO:=a3.mp hq;have tT:=a3.mp aO.1;have H5:=tT.1;have D5:=tT.2.1;have eW:=tT.2.2;have pX:=aO.2;obtain ⟨P3,Q3⟩ :=Bg L j (AR L j q) (n/q) pX;have Q6:=CS L j H5
    have G6:q∈BG L j (AR L j q):=
      a3.mpr ⟨H5,D5,rfl⟩
    obtain ⟨_,_,_,H8,T5⟩ :=BJ L j G6
    have D0:(0:G)< AM L j (AR L j q):=by
      have:=(BP L j Q6).1;have:(4:G)<=(L.P j:G):=by exact_mod_cast L.Ab j
      linarith
    let Oz:=(Bp L j (AR L j q)).filter (fun b=>b∣(n/q)/\((n/q)/b).Prime);have mX:Oz.Nonempty:=by by_contra R9;rw[y0] at R9;apply pX;unfold AX;rw[f2 ⟨P3,Q3⟩];simp[Oz,R9]
    obtain ⟨b,hb⟩ :=mX;have lS:=a3.mp hb
    have ai:Oz={b}:=by
      ext b';simp only[l4];constructor
      · intro zo
        have hb'_mem:=a3.mp zo
        exact Ch L Ja Jb G5 j Q6 P3 Q3
          hb'_mem.1 lS.1 hb'_mem.2.1 lS.2.1 hb'_mem.2.2 lS.2.2
      · rintro rfl;exact hb
    have kh:AX L j (AR L j q) (n/q)=(1:G)/((Be L j b+1:ℕ):G):=by unfold AX;rw[f2 ⟨P3,Q3⟩];change ∑x∈Oz,(1:G)/((Be L j x+1:ℕ):G)=_;rw[ai,o7]
    have J0:(n:G)=(q:G)*((n/q:ℕ):G):=by exact_mod_cast (Gn eW).symm
    have R0:(X:G)<=(n:G):=by
      rw[J0]
      calc
        (X:G)=AM L j (AR L j q)*
            ((X:G)/AM L j (AR L j q)):=by field_simp[D0.ne']
        _<=(q:G)*((n/q:ℕ):G):=
          b1 H8 P3 (by positivity) (by positivity)
    have aQ:(n:G)<=12*(X:G):=by
      rw[J0]
      calc
        (q:G)*((n/q:ℕ):G)
          <=(AM L j (AR L j q)*exp (1/(L.H j:G)))*
              (4*(X:G)/AM L j (AR L j q)):=
            b1 T5.le Q3 (by positivity) (by positivity)
        _=4*exp (1/(L.H j:G))*(X:G):=by field_simp[D0.ne']
        _<=4*3*(X:G):=by nlinarith
        _=12*(X:G):=by ring
    have qZ:((q*b:ℕ):G)<=3*(X:G)^(l/2):=by
      have va:(b:G)<=(X:G)^(l/2)/AM L j (AR L j q):=
        (Nat.cast_le.mpr (d7.mp (a3.mp lS.1).1).2).trans
          (Gm (by positivity))
      rw[Gy]
      calc
        (q:G)*(b:G)
          <=(AM L j (AR L j q)*exp (1/(L.H j:G)))*
              ((X:G)^(l/2)/AM L j (AR L j q)):=
            b1 T5.le va (by positivity) (by positivity)
        _=exp (1/(L.H j:G))*(X:G)^(l/2):=by field_simp[D0.ne']
        _<=3*(X:G)^(l/2):=by
            exact Om ea.le (by positivity)
    exact ⟨b,lS.1,lS.2.1,lS.2.2,kh,R0,aQ,qZ⟩
  obtain ⟨NH,_,MM,Mi,_,R0,aQ,Mg⟩ :=P6 LZ Lz;let KZ:ℕ:=LZ*NH;have MU:LZ∣n:=(a3.mp (a3.mp Lz).1).2.2;have Li:LZ.Prime:=(a3.mp (a3.mp Lz).1).2.1;have Kl:KZ∣n:=by obtain ⟨c,hc⟩ :=MM;refine ⟨c,?_⟩;have O:LZ*(n/LZ)=n:=Gn MU;rw[hc] at O;dsimp only[KZ];linarith
  have Lh:n/KZ=(n/LZ)/NH:=(Hr n LZ NH).symm
  have gb: ∀q∈L5,∀b∈Bp L j (AR L j q),
      b∣(n/q)->((n/q)/b).Prime->((q*b:ℕ):G)<=3*(X:G)^(l/2)->
      q*b=KZ:=by
    intro q hq b _ bh F N3;have eW:q∣n:=(a3.mp (a3.mp hq).1).2.2;have D5:q.Prime:=(a3.mp (a3.mp hq).1).2.1;have I7:q*b∣n:=by obtain ⟨c,hc⟩ :=bh;refine ⟨c,?_⟩;have O:q*(n/q)=n:=Gn eW;rw[hc] at O;linarith
    have bQ:n/(q*b)=(n/q)/b:=(Hr n q b).symm;by_cases dE:n/(q*b)=n/KZ
    · have O:(q*b)*(n/(q*b))=n:=Gn I7
      have o:KZ*(n/KZ)=n:=Gn Kl
      rw[dE] at O
      exact He (by rw[Lh];exact Mi.pos) (O.trans o.symm)
    · exfalso
      have tg:(n/(q*b)).Prime:=by rwa[bQ]
      have ri:(n/KZ).Prime:=by rwa[Lh]
      have lL:Od (n/(q*b)) (n/KZ):=(HW tg ri).mpr dE
      have O3:(n/(q*b))*(n/KZ)∣n:=
        lL.mul_dvd_of_dvd_of_dvd (HD I7) (HD Kl)
      have F3:0< n:=by exact_mod_cast (show (0:G)<(n:G) by linarith)
      have O2:(((n/(q*b):ℕ):G))*(((n/KZ:ℕ):G))<=(n:G):=by exact_mod_cast IQ F3 O3
      have K2: ∀a:ℕ,0< a->a∣n->(a:G)<=3*(X:G)^(l/2)->
          (1/3:G)*(X:G)^(1-l/2)<=((n/a:ℕ):G):=by
        intro a F4 vc xu;have oV:(0:G)<(a:G):=by exact_mod_cast F4
        have E8:((n/a:ℕ):G)=(n:G)/(a:G):=by exact_mod_cast Ht vc oV.ne'
        rw[E8]
        calc
          (1/3:G)*(X:G)^(1-l/2)
            =(X:G)/(3*(X:G)^(l/2)):=by rw[k8 D7,c6];ring
          _<=(n:G)/(a:G):=Nz (by positivity) R0 oV xu
      have F4:0< q*b:=Hd D5.pos (by
        by_contra h0;simp only[IS h0,Nat.div_zero] at F
        exact IE F)
      have ML:0< KZ:=Hd Li.pos (by
        by_contra h0;simp only[IS h0,Nat.div_zero] at Mi
        exact IE Mi)
      have O:=K2 (q*b) F4 I7 N3
      have o:=K2 KZ ML Kl Mg
      have aP:(1/9:G)*(X:G)^(2-l)<=
          (((n/(q*b):ℕ):G))*(((n/KZ:ℕ):G)):=by
        have F5:(1/9:G)*(X:G)^(2-l)=
            ((1/3:G)*(X:G)^(1-l/2))*((1/3:G)*(X:G)^(1-l/2)):=by
          have:(X:G)^(2-l)=(X:G)^(1-l/2)*(X:G)^(1-l/2):=by rw[<- c2 D7];congr 1;ring
          rw[this];ring
        rw[F5];exact b1 O o (by positivity) (by positivity)
      have vi:12*(X:G)<(1/9:G)*(X:G)^(2-l):=by
        have C6:(X:G)^(2-l)=(X:G)^(1-l)*(X:G):=by rw[<- v2 D7.ne'];congr 1;ring
        rw[C6];nlinarith
      linarith
  let KW:=(Ioc (L.P j) (L.Q j)).filter (fun q=>q.Prime/\q∣KZ);have C9:L5⊆KW:=by intro q hq;obtain ⟨b,hb,bh,F,_,_,_,N3⟩ :=P6 q hq;have G0:=gb q hq b hb bh F N3;have tT:=a3.mp (a3.mp hq).1;exact a3.mpr ⟨tT.1,tT.2.1,G0▸f7 q b⟩
  have Kt:0< KW.card:=by exact card_pos.mpr ⟨LZ,C9 Lz⟩
  have J6: ∀q∈L5,
      AX L j (AR L j q) (n/q)<=(1:G)/(KW.card:G):=by
    intro q hq;obtain ⟨b,hb,bh,F,kh,_,_,N3⟩ :=P6 q hq;have G0:=gb q hq b hb bh F N3;rw[kh];have D5:q.Prime:=(a3.mp (a3.mp hq).1).2.1
    have O8:KW.card<=Be L j b+1:=by
      have jU:KW⊆insert q ((Ioc (L.P j) (L.Q j)).filter (fun Oo=>Oo.Prime/\Oo∣b)):=by
        intro Oo hr;simp only[KW,a3,n1] at hr⊢;rw[<- G0] at hr;rcases hr.2.1.dvd_mul.mp hr.2.2 with wu | hrb
        · left;exact (Hc hr.2.1 D5).mp wu
        · right;exact ⟨hr.1,hr.2.1,hrb⟩
      exact (c9 jU).trans (card_insert_le _ _)
    exact b0 (by exact_mod_cast Kt) (by exact_mod_cast O8)
  calc
    ∑q∈L5,AX L j (AR L j q) (n/q)
      <=∑_q∈L5,(1:G)/(KW.card:G):=a2 J6
    _=(L5.card:G)/(KW.card:G):=by rw[e2,c5,A3]
    _<=(KW.card:G)/(KW.card:G):=by gcongr
    _=1:=div_self (by exact_mod_cast Kt.ne')
def EQ {X:ℕ} {l V:G} (L:AC X l V) (Ja:0< l) (Jb:l< 1/4) (G5:16<=(X:G)^(l/4)) (j:B L.J) {n:ℕ} (xS: ¬((X:G)<=(n:G)/\(n:G)<=(X:G)*exp (1/(L.H j:G)))) (xR: ¬(4*(X:G)/exp (1/(L.H j:G))<=(n:G)/\ (n:G)<=4*(X:G)*exp (1/(L.H j:G)))) (yr: ¬ ∃q:ℕ,q.Prime/\L.P j< q/\q<=L.Q j/\q^2∣n) (zN: ¬ ∃a:ℕ,(X:G)^(l/4)/exp (1/(L.H j:G))<=(a:G)/\ (a:G)<=(X:G)^(l/4)*exp (1/(L.H j:G))/\a∣n) (yq: ¬ ∃a:ℕ,(X:G)^(l/2)/exp (1/(L.H j:G))<=(a:G)/\ (a:G)<=(X:G)^(l/2)*exp (1/(L.H j:G))/\a∣n): BD L j n=AU L n:=by
 obtain ⟨_,_,W7,_,hlt_exp⟩ :=By Ja Jb G5;have D7:(0:G)<(X:G):=by linarith
 set Ow:G:=exp (1/(L.H j:G))
 have mY:1< Ow:=by
  have:0< 1/(L.H j:G):=by have:=L.Ah j;positivity
  exact one_lt_exp_iff.mpr this
 have hE_pos:0< Ow:=by linarith
 rcases t5 (n:G) (X:G) with bS | hn_geX
 · have nv:AU L n=0:=by
    unfold AU;rw[d8];intro h;have:(X:G)<=(n:G):=by exact_mod_cast (d5.mp h.1).1
    linarith
   have dl:BD L j n=0:=by
    unfold BD;refine n4 fun q hq=>?_;by_contra hr;obtain ⟨P3,_⟩ :=Bg L j (AR L j q) (n/q) hr;have aO:=a3.mp hq
    have G6:q∈BG L j (AR L j q):=
      a3.mpr ⟨aO.1,aO.2.1,rfl⟩
    obtain ⟨_,_,_,H8,_⟩ :=BJ L j G6
    have D0:(0:G)< AM L j (AR L j q):=by
      unfold AM;have:(4:G)<=(L.P j:G):=by exact_mod_cast L.Ab j
      linarith[b2 (L.P j:G) (exp ((AR L j q:G)/(L.H j:G)))]
    have J0:(n:G)=(q:G)*((n/q:ℕ):G):=by exact_mod_cast (Gn aO.2.2).symm
    have bT:(X:G)<=(n:G):=by
      rw[J0]
      calc
        (X:G)=AM L j (AR L j q)*
            ((X:G)/AM L j (AR L j q)):=by field_simp[D0.ne']
        _<=(q:G)*((n/q:ℕ):G):=
          b1 H8 P3 (by positivity) (by positivity)
    linarith
   rw[dl,nv]
 rcases t5 (4*(X:G)*Ow) (n:G) with kx | hn_le4E
 · have nv:AU L n=0:=by
    unfold AU;rw[d8];intro h;have O:(n:G)<=4*(X:G):=by exact_mod_cast (d5.mp h.1).2
    have o:4*(X:G)<=4*(X:G)*Ow:=by nlinarith
    linarith
   have dl:BD L j n=0:=by
    unfold BD;refine n4 fun q hq=>?_;by_contra hr;obtain ⟨_,Q3⟩ :=Bg L j (AR L j q) (n/q) hr;have aO:=a3.mp hq
    have G6:q∈BG L j (AR L j q):=
      a3.mpr ⟨aO.1,aO.2.1,rfl⟩
    obtain ⟨_,_,_,_,T5⟩ :=BJ L j G6
    have D0:(0:G)< AM L j (AR L j q):=by
      unfold AM;have:(4:G)<=(L.P j:G):=by exact_mod_cast L.Ab j
      linarith[b2 (L.P j:G) (exp ((AR L j q:G)/(L.H j:G)))]
    have J0:(n:G)=(q:G)*((n/q:ℕ):G):=by exact_mod_cast (Gn aO.2.2).symm
    have pZ:(n:G)<=4*(X:G)*Ow:=by
      rw[J0]
      calc
        (q:G)*((n/q:ℕ):G)
          <=(AM L j (AR L j q)*Ow)*
              (4*(X:G)/AM L j (AR L j q)):=
            b1 T5.le Q3 (by positivity) (by positivity)
        _=4*(X:G)*Ow:=by field_simp[D0.ne']
    linarith
   rw[dl,nv]
 have hn_gt_XE:(X:G)*Ow<(n:G):=by by_contra hle;push Not at hle;exact xS ⟨hn_geX,hle⟩
 have hn_lt_4XE:(n:G)< 4*(X:G)/Ow:=by by_contra hge;push Not at hge;exact xR ⟨hge,hn_le4E⟩
 have aS:n∈Icc X (4*X):=by
  refine d5.mpr ⟨by exact_mod_cast hn_geX,?_⟩
  have zS:(n:G)<=4*(X:G):=by
    have O:4*(X:G)/Ow<=4*(X:G):=
      l1 (by positivity) mY.le
    linarith
  exact_mod_cast zS
 by_cases hg: ∃a∈CL L,a∣n/\(n/a).Prime
 ·
  have tj:AU L n=1:=by unfold AU;rw[f2 ⟨aS,hg⟩]
  rw[tj];obtain ⟨a,W6,I7,C8⟩ :=hg;have P8:=a3.mp W6;have I8:=d7.mp P8.1;have cd:=P8.2.1;have jb:=P8.2.2
  have ma:(X:G)^(l/4)<(a:G):=
    (Go _).trans_le (by exact_mod_cast HJ I8.1)
  have lY:(a:G)<=(X:G)^(l/2):=
    (Nat.cast_le.mpr I8.2).trans (Gm (by positivity))
  have je:(X:G)^(l/4)*Ow<(a:G):=by
    by_contra hle;push Not at hle
    have O:(X:G)^(l/4)/Ow<=(a:G):=
      (l1 (by positivity) mY.le).trans ma.le
    exact zN ⟨a,O,hle,I7⟩
  have ha_lt_hiE:(a:G)<(X:G)^(l/2)/Ow:=by
    by_contra hge;push Not at hge
    have O:(a:G)<=(X:G)^(l/2)*Ow:=
      lY.trans (z3 (by positivity) mY.le)
    exact yq ⟨a,hge,O,I7⟩
  have vw:(Ioc (L.P j) (L.Q j)).filter (fun q=>q.Prime/\q∣n)=
      (Ioc (L.P j) (L.Q j)).filter (fun q=>q.Prime/\q∣a):=by
    ext q;simp only[a3];constructor
    · rintro ⟨dz,ns,yj⟩
      refine ⟨dz,ns,?_⟩
      have F5:a*(n/a)=n:=Gn I7
      rw[<- F5] at yj
      rcases ns.dvd_mul.mp yj with nt | hqp'
      · exact nt
      · exfalso
        have wx:q=n/a:=(Hc ns C8).mp hqp'
        have tQ:(q:G)<=(X:G)^(l/8):=
          (Nat.cast_le.mpr (d7.mp dz).2).trans (L.Bb j)
        have F4:(0:G)<(a:G):=
          A4 (by positivity:(0:G)<(X:G)^(l/4)) ma
        have kp:(X:G)^(1-l/2)<=((n/a:ℕ):G):=by
          have E8:((n/a:ℕ):G)=(n:G)/(a:G):=by exact_mod_cast Ht I7 F4.ne'
          rw[E8]
          calc
            (X:G)^(1-l/2)=(X:G)/(X:G)^(l/2):=by rw[k8 D7,c6]
            _<=(n:G)/(a:G):=Nz (by positivity) hn_geX F4 lY
        rw[wx] at tQ
        linarith
    · rintro ⟨dz,ns,nt⟩
      exact ⟨dz,ns,nt.trans I7⟩
  have aE: ∀q∈(Ioc (L.P j) (L.Q j)).filter (fun q=>q.Prime/\q∣a),
      AX L j (AR L j q) (n/q)=(1:G)/(Be L j a:G):=by
    intro q hq;have aO:=a3.mp hq;have H5:=aO.1;have D5:=aO.2.1;have J8:=aO.2.2;have U7:q∣n:=J8.trans I7;have Q6:=CS L j H5
    have G6:q∈BG L j (AR L j q):=
      a3.mpr ⟨H5,D5,rfl⟩
    obtain ⟨_,_,_,H8,T5⟩ :=BJ L j G6;set qv:G:=AM L j (AR L j q)
    have D0:(0:G)< qv:=by
      have:(4:G)<=(L.P j:G):=by exact_mod_cast L.Ab j
      linarith[(BP L j Q6).1]
    have eV:(0:G)<(q:G):=by exact_mod_cast D5.pos
    have gk:((n/q:ℕ):G)=(n:G)/(q:G):=by exact_mod_cast Ht U7 eV.ne'
    have dL:(X:G)/qv<=((n/q:ℕ):G):=by
      rw[gk]
      calc
        (X:G)/qv=((X:G)*Ow)/(qv*Ow):=by field_simp[hE_pos.ne',D0.ne']
        _<=(n:G)/(q:G):=Nz (by positivity) hn_gt_XE.le eV T5.le
    have gi:((n/q:ℕ):G)<=4*(X:G)/qv:=by
      rw[gk]
      calc
        (n:G)/(q:G)<=(4*(X:G)/Ow)/qv:=
          Nz (by positivity) hn_lt_4XE.le D0 H8
        _<=4*(X:G)/qv:=by
          have O:4*(X:G)/Ow<=4*(X:G):=l1 (by positivity) mY.le
          exact b3 O D0.le
    let b:ℕ:=a/q;have gD:(b:G)=(a:G)/(q:G):=by dsimp only[b];exact Ht J8 eV.ne'
    have gC:b∈Bp L j (AR L j q):=by
      refine a3.mpr ⟨d7.mpr ⟨?_,?_⟩,?_,?_⟩
      · have lU:(X:G)^(l/4)/qv<(b:G):=by
          rw[gD]
          calc
            (X:G)^(l/4)/qv=((X:G)^(l/4)*Ow)/(qv*Ow):=by field_simp[hE_pos.ne',D0.ne']
            _<=((X:G)^(l/4)*Ow)/(q:G):=
              a5 (by positivity) eV T5.le
            _<(a:G)/(q:G):=
              div_lt_div_of_pos_right je eV
        have am:(⌊(X:G)^(l/4)/qv⌋₊ :G)<(b:G):=
          (Gm (by positivity)).trans_lt lU
        exact_mod_cast am
      · have eh:(b:G)<=(X:G)^(l/2)/qv:=by
          rw[gD]
          calc
            (a:G)/(q:G)<=((X:G)^(l/2)/Ow)/qv:=
              Nz (by positivity) ha_lt_hiE.le D0 H8
            _<=(X:G)^(l/2)/qv:=
              b3 (l1 (by positivity) mY.le) D0.le
        exact Gt eh
      · intro i ba
        obtain ⟨q',bz,xA,xy,tW⟩ :=cd i
        have tV:q'≠q:=by
          intro G0;subst G0;rcases x1 ba with hlt | hgt
          · have:=L.At i j hlt
            have:=(d7.mp H5).1
            omega
          · have:=L.At j i hgt
            have:=(d7.mp H5).2
            omega
        have ra:q*b=a:=Gn J8
        rw[<- ra] at tW
        rcases bz.dvd_mul.mp tW with wA | hq'b
        · exact absurd ((Hc bz D5).mp wA) tV
        · exact ⟨q',bz,xA,xy,hq'b⟩
      · intro q' bz wh hsq
        exact jb q' bz wh (hsq.trans (HD J8))
    have ei:b∣n/q:=by
      obtain ⟨c,hc⟩ :=I7;have ra:q*b=a:=Gn J8;refine ⟨c,?_⟩;apply HO D5.pos
      calc
        q*(n/q)=n:=Gn U7
        _=a*c:=hc
        _=q*(b*c):=by rw[<- ra,p9]
    have gy:(n/q)/b=n/a:=by rw[Hr,Gn J8]
    have ai:(Bp L j (AR L j q)).filter (fun b'=>b'∣(n/q)/\((n/q)/b').Prime)={b}:=by
      ext b';simp only[a3,l4];constructor
      · rintro ⟨xs,xt,xr⟩
        exact Ch L Ja Jb G5 j Q6 dL gi xs gC
          xt ei xr (gy▸C8)
      · rintro rfl
        exact ⟨gC,ei,gy▸C8⟩
    have cB: ¬(q∣b):=by
      intro nO;have hq2_a:q^2∣a:=by obtain ⟨c,hc⟩ :=nO;have ra:q*b=a:=Gn J8;refine ⟨c,?_⟩;rw[<- ra,hc,sq];ring
      have dz:=d7.mp H5;exact yr ⟨q,D5,dz.1,dz.2,hq2_a.trans I7⟩
    have il:Be L j b+1=Be L j a:=by
      unfold Be
      have xa:
          (Ioc (L.P j) (L.Q j)).filter (fun Oo=>Oo.Prime/\Oo∣a)=
            insert q ((Ioc (L.P j) (L.Q j)).filter (fun Oo=>Oo.Prime/\Oo∣b)):=by
        have ra:q*b=a:=Gn J8;ext Oo;simp only[a3,n1];constructor
        · rintro ⟨ki,wa,yi⟩
          rw[<- ra] at yi
          rcases wa.dvd_mul.mp yi with wu | hrb
          · left;exact (Hc wa D5).mp wu
          · right;exact ⟨ki,wa,hrb⟩
        · rintro (rfl | ⟨ki,wa,hrb⟩)
          · exact ⟨H5,D5,J8⟩
          · exact ⟨ki,wa,hrb.trans (HD J8)⟩
      have P2:q∉(Ioc (L.P j) (L.Q j)).filter (fun Oo=>Oo.Prime/\Oo∣b):=by simp[cB]
      rw[xa,card_insert_of_notMem P2]
    unfold AX;rw[f2 ⟨dL,gi⟩,ai,o7,il]
  have homega_pos:0< Be L j a:=by obtain ⟨q,ns,zy,zw,nt⟩ :=cd j;exact card_pos.mpr ⟨q,a3.mpr ⟨d7.mpr ⟨zy,zw⟩,ns,nt⟩⟩
  unfold BD;rw[vw,a0 rfl aE,e2,c5];change (Be L j a:G)*((1:G)/(Be L j a:G))=1;exact mul_one_div_cancel (by exact_mod_cast homega_pos.ne')
 ·
  have nv:AU L n=0:=by unfold AU;rw[d8];intro h;exact hg h.2
  rw[nv];unfold BD;refine n4 fun q hq=>?_;by_contra hr;obtain ⟨P3,Q3⟩ :=Bg L j (AR L j q) (n/q) hr;have aO:=a3.mp hq;have H5:=aO.1;have D5:=aO.2.1;have U7:=aO.2.2
  have G6:q∈BG L j (AR L j q):=
    a3.mpr ⟨H5,D5,rfl⟩
  obtain ⟨_,_,_,H8,T5⟩ :=BJ L j G6;set qv:G:=AM L j (AR L j q)
  have D0:(0:G)< qv:=by
    dsimp only[qv];unfold AM;have:(4:G)<=(L.P j:G):=by exact_mod_cast L.Ab j
    linarith[b2 (L.P j:G) (exp ((AR L j q:G)/(L.H j:G)))]
  let Oz:=(Bp L j (AR L j q)).filter (fun b=>b∣(n/q)/\((n/q)/b).Prime);have mX:Oz.Nonempty:=by by_contra R9;rw[y0] at R9;apply hr;unfold AX;rw[f2 ⟨P3,Q3⟩];simp[Oz,R9]
  obtain ⟨b,hb⟩ :=mX;have lS:=a3.mp hb;have hb_g:=a3.mp lS.1;have hb_Ioc:=d7.mp hb_g.1;let a:ℕ:=q*b;have I7:a∣n:=by obtain ⟨c,hc⟩ :=lS.2.1;refine ⟨c,?_⟩;have O:q*(n/q)=n:=Gn U7;rw[hc] at O;dsimp only[a];linarith
  have C8:(n/a).Prime:=by rw[show n/a=(n/q)/b from (Hr n q b).symm];exact lS.2.2
  have W6:a∈CL L:=by
    refine a3.mpr ⟨d7.mpr ⟨?_,?_⟩,?_,?_⟩
    · have lU:(X:G)^(l/4)/qv<(b:G):=
        (Go _).trans_le (by exact_mod_cast HJ hb_Ioc.1)
      have ah:(X:G)^(l/4)<(a:G):=by
        rw[Gy]
        calc
          (X:G)^(l/4)=qv*((X:G)^(l/4)/qv):=by field_simp[D0.ne']
          _< qv*(b:G):=s6 lU D0
          _<=(q:G)*(b:G):=Om H8 (by positivity)
      have am:(⌊(X:G)^(l/4)⌋₊ :G)<(a:G):=
        (Gm (by positivity)).trans_lt ah
      exact_mod_cast am
    · have eh:(b:G)<=(X:G)^(l/2)/qv:=
        (Nat.cast_le.mpr hb_Ioc.2).trans (Gm (by positivity))
      have oW:(a:G)<=(X:G)^(l/2)*Ow:=by
        rw[Gy]
        calc
          (q:G)*(b:G)<=(qv*Ow)*((X:G)^(l/2)/qv):=
            b1 T5.le eh (by positivity) (by positivity)
          _=(X:G)^(l/2)*Ow:=by field_simp[D0.ne']
      have ha_lt_lo:(a:G)<(X:G)^(l/2)/Ow:=by by_contra hge;push Not at hge;exact yq ⟨a,hge,oW,I7⟩
      exact Gt (ha_lt_lo.le.trans (l1 (by positivity) mY.le))
    · intro i
      by_cases ba:i=j
      · subst ba
        exact ⟨q,D5,(d7.mp H5).1,(d7.mp H5).2,
          f7 q b⟩
      · obtain ⟨q',bz,xA,xy,hq'b⟩ :=hb_g.2.1 i ba
        exact ⟨q',bz,xA,xy,hq'b.trans (z5 b q)⟩
    · intro q' bz wh wB
      by_cases tO:q'=q
      · subst tO
        exact yr ⟨q',bz,(d7.mp H5).1,(d7.mp H5).2,
          wB.trans I7⟩
      · have lL:Od (q'^2) q:=
          ((HW bz D5).mpr tO).pow_left 2
        exact hb_g.2.2 q' bz wh (lL.dvd_of_dvd_mul_left wB)
  exact hg ⟨a,W6,I7,C8⟩
def Cf (N a:ℕ) (ha:1<=a): (#((Icc 1 N).filter fun n=>a∣n):G)<=(N:G)/(a:G):=by
 have F4:0< a:=by omega
 have N1: #((Icc 1 N).filter fun n=>a∣n)<=N/a:=by
  calc
    #((Icc 1 N).filter fun n=>a∣n)
      <=#(Icc 1 (N/a)):=by
        refine t0 (fun n=>n/a) ?_ ?_
        · intro n T
          simp only[i9,a3,d5] at T⊢
          refine ⟨?_,IW T.1.2⟩
          obtain ⟨k,rfl⟩ :=T.2
          have hk:1<=k:=by
            by_contra h0;simp only[IS (by omega: ¬0< k),p0] at T
            omega
          rwa[HZ k F4]
        · intro Mp Kx Mq Lg I6
          simp only[i9,a3] at Kx Lg
          dsimp only at I6
          have O:a*(Mp/a)=Mp:=Gn Kx.2
          have o:a*(Mq/a)=Mq:=Gn Lg.2
          rw[I6] at O
          exact O.symm.trans o
    _=N/a:=by rw[Hh];exact HN (N/a) 1
 exact (Nat.cast_le.mpr N1).trans Hl
def DD {X H P:ℕ} {A:G} (hH:1<=H) (hP:4<=P) (hA16:16<=A) (ym:(P:G)<=A): (#((Icc 1 (12*X)).filter fun n=> ∃a:ℕ,A/exp (1/(H:G))<=(a:G)/\ (a:G)<=A*exp (1/(H:G))/\a∣n):G)<= 24*(X:G)/(H:G)+120*(X:G)/(P:G):=by
 set Ow:G:=exp (1/(H:G));have mY:1< Ow:=one_lt_exp_iff.mpr (by positivity)
 have hE_lt3:Ow< 3:=by
  have gQ:(1:G)<=(H:G):=by exact_mod_cast hH
  have O:Ow<=exp 1:=exp_le_exp.mpr (OB gQ (by positivity))
  linarith[i2]
 let M:ℕ:= ⌈A/Ow⌉₊;let N:ℕ:= ⌊A*Ow⌋₊
 have hM6:6<=M:=by
  have hgt5:(5:G)< A/Ow:=by
    rw[OE (by linarith)]
    linarith
  have:(5:G)<(M:G):=hgt5.trans_le (HS _);have:5< M:=by exact_mod_cast this
  omega
 have C9:
    ((Icc 1 (12*X)).filter fun n=>
      ∃a:ℕ,A/Ow<=(a:G)/\(a:G)<=A*Ow/\a∣n)⊆
    (Ioc (M-1) N).biUnion fun a=>(Icc 1 (12*X)).filter (a∣ ·):=by
  intro n T;simp only[a3,t4,d7] at T⊢;obtain ⟨dK,a,dP,fi,H7⟩ :=T;have hMa:M<=a:=Nat.ceil_le.mpr dP;have zp:a<=N:=Gt fi;exact ⟨a,⟨by omega,zp⟩,dK,H7⟩
 have lQ:
    (#((Icc 1 (12*X)).filter fun n=>
      ∃a:ℕ,A/Ow<=(a:G)/\(a:G)<=A*Ow/\a∣n):G)<=
    12*(X:G)* ∑a∈Ioc (M-1) N,(1:G)/(a:G):=by
  have U9:
      #((Icc 1 (12*X)).filter fun n=>
        ∃a:ℕ,A/Ow<=(a:G)/\(a:G)<=A*Ow/\a∣n)<=
      ∑a∈Ioc (M-1) N,#((Icc 1 (12*X)).filter (a∣ ·)):=
    (c9 C9).trans m9
  calc
    (#((Icc 1 (12*X)).filter fun n=>
        ∃a:ℕ,A/Ow<=(a:G)/\(a:G)<=A*Ow/\a∣n):G)
      <=∑a∈Ioc (M-1) N,(#((Icc 1 (12*X)).filter (a∣ ·)):G):=by exact_mod_cast U9
    _<=∑a∈Ioc (M-1) N,(12*(X:G))/(a:G):=by
        refine a2 fun a ha=>?_;have vf:1<=a:=by have:=(d7.mp ha).1;omega
        simpa[Gy] using Cf (12*X) a vf
    _=12*(X:G)* ∑a∈Ioc (M-1) N,(1:G)/(a:G):=by
        rw[b5];refine a0 rfl fun a _=>by ring
 rcases t5 N (M-1) with zB | hMN
 · rw[g6 (by omega),l3,p0] at lQ
   exact lQ.trans (by positivity)
 · have qi:=Fk (M-1) N (by omega) hMN
   have hM1_ge:A/Ow-1<=((M-1:ℕ):G):=by
    rw[Gw (by omega),Hs]
    linarith[HS (A/Ow)]
   have jq:A/4<=((M-1:ℕ):G):=by
    have O:A/3<=A/Ow:=a5 (by linarith) (by linarith) hE_lt3.le
    linarith
   have px:(0:G)<((M-1:ℕ):G):=by linarith
   have D4:(0:G)<(N:G):=by exact_mod_cast (show 0< N by omega)
   have Z7:(0:G)<(P:G):=by exact_mod_cast (show 0< P by omega)
   have gp:(1:G)/((M-1:ℕ):G)<=4/(P:G):=by
    calc
      (1:G)/((M-1:ℕ):G)<=1/(A/4):=b0 (by linarith) jq
      _=4/A:=by ring
      _<=4/(P:G):=a5 (by norm_num) Z7 ym
   have hu_lt:Ow/A< 1/2:=by
    rw[OC (by linarith)];linarith
   have eC:0< 1-Ow/A:=by linarith
   have py:(A/Ow)*(1-Ow/A)<=((M-1:ℕ):G):=by
    have:(A/Ow)*(1-Ow/A)=A/Ow-1:=by field_simp[show A≠0 by linarith,show Ow≠0 by linarith]
    linarith
   have cy:(N:G)/((M-1:ℕ):G)<=Ow^2*(1-Ow/A)⁻¹:=by
    have mJ:(N:G)<=A*Ow:=Gm (by positivity)
    calc
      (N:G)/((M-1:ℕ):G)
        <=(A*Ow)/((A/Ow)*(1-Ow/A)):=
          Nz (by positivity) mJ (by positivity) py
      _=Ow^2*(1-Ow/A)⁻¹:=by
          field_simp[show A≠0 by linarith,show Ow≠0 by linarith,eC.ne']
   have hlog_inv:log ((1-Ow/A)⁻¹)<=6/(P:G):=by
    calc
      log ((1-Ow/A)⁻¹)<=(1-Ow/A)⁻¹-1:=
        b7 (inv_pos.mpr eC)
      _=(Ow/A)/(1-Ow/A):=by rw[eq_div_iff eC.ne',sub_mul,inv_mul_cancel₀ eC.ne',s5];ring
      _<=(Ow/A)/(1/2):=a5 (by positivity) (by norm_num) (by linarith)
      _=2*Ow/A:=by ring
      _<=6/A:=b3 (by linarith) (by linarith)
      _<=6/(P:G):=a5 (by norm_num) Z7 ym
   have D3:log ((N:G)/((M-1:ℕ):G))<=2/(H:G)+6/(P:G):=by
    calc
      log ((N:G)/((M-1:ℕ):G))
        <=log (Ow^2*(1-Ow/A)⁻¹):=a7 (l2 D4 px) cy
      _=2*log Ow+log ((1-Ow/A)⁻¹):=by
          rw[d6 (by positivity) (inv_pos.mpr eC).ne',f4]
          norm_num
      _=2/(H:G)+log ((1-Ow/A)⁻¹):=by simp only[Ow,j5];ring
      _<=2/(H:G)+6/(P:G):=by linarith
   have S3: ∑a∈Ioc (M-1) N,(1:G)/(a:G)<=2/(H:G)+10/(P:G):=by
    have xC:4/(P:G)+6/(P:G)=10/(P:G):=by ring
    linarith[qi,gp,D3,xC]
   calc
     (#((Icc 1 (12*X)).filter fun n=>
         ∃a:ℕ,A/Ow<=(a:G)/\(a:G)<=A*Ow/\a∣n):G)
       <=12*(X:G)* ∑a∈Ioc (M-1) N,(1:G)/(a:G):=lQ
     _<=12*(X:G)*(2/(H:G)+10/(P:G)):=by gcongr
     _=24*(X:G)/(H:G)+120*(X:G)/(P:G):=by ring
def EP {X:ℕ} {l V:G} (L:AC X l V) (Ja:0< l) (Jb:l< 1/4) (G5:16<=(X:G)^(l/4)) (j:B L.J): ∑n∈Icc 1 (12*X), ‖(((AU L n-BD L j n)/(n:G):G):Z)‖ ^2<= 266*(1/(L.H j:G)+1/(L.P j:G))/(X:G):=by
 obtain ⟨h8,o,W7,_,_⟩ :=By Ja Jb G5;have D7:(0:G)<(X:G):=by linarith
 have Z7:(0:G)<(L.P j:G):=by
  exact_mod_cast (show 0< L.P j by have:=L.Ab j;omega)
 have Ah:(0:G)<(L.H j:G):=by exact_mod_cast L.Ah j
 set Ow:G:=exp (1/(L.H j:G));have mY:1< Ow:=one_lt_exp_iff.mpr (by positivity)
 have mG:(L.P j:G)<=(X:G)^(l/4):=by
  calc
    (L.P j:G)<=(L.Q j:G):=by exact_mod_cast (L.CE j).le
    _<=(X:G)^(l/8):=L.Bb j
    _<=(X:G)^(l/4):=Ok (by linarith) (by linarith)
 have mH:(L.P j:G)<=(X:G)^(l/2):=
  mG.trans (Ok (by linarith) (by linarith))
 have po:(L.P j:G)<=(X:G):=
  mH.trans (by
    calc (X:G)^(l/2)<=(X:G)^(1:G):=
          Ok (by linarith) (by linarith)
      _=(X:G):=c6 _)
 have hone_le_XP:(1:G)<=(X:G)/(L.P j:G):=(r2 Z7).mpr po
 let wk:OQ ℕ:=
  (Icc 1 (12*X)).filter fun n=>(X:G)<=(n:G)/\(n:G)<=(X:G)*Ow
 let vX:OQ ℕ:=
  (Icc 1 (12*X)).filter fun n=>4*(X:G)/Ow<=(n:G)/\(n:G)<=4*(X:G)*Ow
 let B2:=(Icc 1 (12*X)).filter fun n=>
  ∃q:ℕ,q.Prime/\L.P j< q/\q<=L.Q j/\q^2∣n
 let B3:=(Icc 1 (12*X)).filter fun n=>
  ∃a:ℕ,(X:G)^(l/4)/Ow<=(a:G)/\(a:G)<=(X:G)^(l/4)*Ow/\a∣n
 let B4:=(Icc 1 (12*X)).filter fun n=>
  ∃a:ℕ,(X:G)^(l/2)/Ow<=(a:G)/\(a:G)<=(X:G)^(l/2)*Ow/\a∣n
 let pR:=(Icc 1 (12*X)).filter fun n=>AU L n≠BD L j n
 have jz: ∀n∈pR,(X:G)<=(n:G):=by
  intro n T;by_contra hlt;push Not at hlt;have hne:AU L n≠BD L j n:=(a3.mp T).2
  have nv:AU L n=0:=by
    unfold AU;rw[d8];intro h;have:(X:G)<=(n:G):=by exact_mod_cast (d5.mp h.1).1
    linarith
  have dl:BD L j n=0:=by
    unfold BD;refine n4 fun q hq=>?_;by_contra hr;obtain ⟨P3,_⟩ :=Bg L j (AR L j q) (n/q) hr;have aO:=a3.mp hq
    have G6:q∈BG L j (AR L j q):=
      a3.mpr ⟨aO.1,aO.2.1,rfl⟩
    obtain ⟨_,_,_,H8,_⟩ :=BJ L j G6
    have D0:(0:G)< AM L j (AR L j q):=by
      unfold AM;have:(4:G)<=(L.P j:G):=by exact_mod_cast L.Ab j
      linarith[b2 (L.P j:G) (exp ((AR L j q:G)/(L.H j:G)))]
    have J0:(n:G)=(q:G)*((n/q:ℕ):G):=by exact_mod_cast (Gn aO.2.2).symm
    have bT:(X:G)<=(n:G):=by
      rw[J0]
      calc
        (X:G)=AM L j (AR L j q)*
            ((X:G)/AM L j (AR L j q)):=by field_simp[D0.ne']
        _<=(q:G)*((n/q:ℕ):G):=
          b1 H8 P3 (by positivity) (by positivity)
    linarith
  exact hne (nv.trans dl.symm)
 have jy:pR⊆wk∪(vX∪(B2∪(B3∪B4))):=by
  intro n T;have aS:=(a3.mp T).1;have hne:=(a3.mp T).2;by_contra hnot
  simp only[i0,wk,vX,B2,B3,B4,a3,aS,t1,
    not_or] at hnot
  obtain ⟨yc,yb,ya,h3,h4⟩ :=hnot;exact hne (EQ L Ja Jb G5 j yc yb ya h3 h4).symm
 have hB1a_card:(wk.card:G)<=2*(X:G)/(L.H j:G)+(X:G)/(L.P j:G):=by
  have C9:wk⊆Icc X ⌊(X:G)*Ow⌋₊ :=by
    intro n T;obtain ⟨_,dP,fi⟩ :=a3.mp T;exact d5.mpr ⟨by exact_mod_cast dP,Gt fi⟩
  have hle:wk.card<=⌊(X:G)*Ow⌋₊ +1-X:=(c9 C9).trans_eq (Hh _ _);have hX_le_fl:X<=⌊(X:G)*Ow⌋₊ :=Gt (by nlinarith)
  have E8:(wk.card:G)<=(⌊(X:G)*Ow⌋₊ :G)+1-(X:G):=by
    have O:(wk.card:G)<=((⌊(X:G)*Ow⌋₊ +1-X:ℕ):G):=by exact_mod_cast hle
    rw[Gw (by omega),Ij,Hs] at O
    exact O
  have am:(⌊(X:G)*Ow⌋₊ :G)<=(X:G)*Ow:=Gm (by positivity)
  have zJ:Ow-1<=2/(L.H j:G):=DE (L.Ah j)
  have F5:(X:G)*(Ow-1)<=2*(X:G)/(L.H j:G):=by
    calc (X:G)*(Ow-1)<=(X:G)*(2/(L.H j:G)):=by gcongr
      _=2*(X:G)/(L.H j:G):=by ring
  linarith
 have hB1b_card:(vX.card:G)<=12*(X:G)/(L.H j:G)+(X:G)/(L.P j:G):=by
  have C9:vX⊆Icc ⌈4*(X:G)/Ow⌉₊ ⌊4*(X:G)*Ow⌋₊ :=by intro n T;obtain ⟨_,dP,fi⟩ :=a3.mp T;exact d5.mpr ⟨Nat.ceil_le.mpr dP,Gt fi⟩
  have hle:vX.card<=⌊4*(X:G)*Ow⌋₊ +1- ⌈4*(X:G)/Ow⌉₊ :=
    (c9 C9).trans_eq (Hh _ _)
  rcases t5 (⌊4*(X:G)*Ow⌋₊ +1) ⌈4*(X:G)/Ow⌉₊ with hlt | hge
  · have:vX.card=0:=by omega
    rw[this,HX];positivity
  · have E8:(vX.card:G)<=(⌊4*(X:G)*Ow⌋₊ :G)+1-(⌈4*(X:G)/Ow⌉₊ :G):=by
      have O:(vX.card:G)<=((⌊4*(X:G)*Ow⌋₊ +1- ⌈4*(X:G)/Ow⌉₊ :ℕ):G):=by exact_mod_cast hle
      rw[Gw hge,Ij,Hs] at O;exact O
    have am:(⌊4*(X:G)*Ow⌋₊ :G)<=4*(X:G)*Ow:=Gm (by positivity)
    have hcl:4*(X:G)/Ow<=(⌈4*(X:G)/Ow⌉₊ :G):=HS _
    have zJ:Ow-1<=2/(L.H j:G):=DE (L.Ah j)
    have hE2:1-Ow⁻¹<=1/(L.H j:G):=EU (L.H j)
    have hEdiff:4*(X:G)*Ow-4*(X:G)/Ow<=12*(X:G)/(L.H j:G):=by
      have H4:4*(X:G)*Ow-4*(X:G)/Ow=4*(X:G)*((Ow-1)+(1-Ow⁻¹)):=by rw[i7];ring
      rw[H4]
      calc
        4*(X:G)*((Ow-1)+(1-Ow⁻¹))
          <=4*(X:G)*(2/(L.H j:G)+1/(L.H j:G)):=by
            exact Ou (by linarith) (by positivity)
        _=12*(X:G)/(L.H j:G):=by ring
    linarith
 have hB2_card:(B2.card:G)<=24*(X:G)/(L.P j:G):=by
  let Ps:=(Ioc (L.P j) (L.Q j)).filter OU;have C9:B2⊆Ps.biUnion fun q=>(Icc 1 (12*X)).filter (q^2∣ ·):=by intro n T;simp only[B2,Ps,a3,t4,d7] at T⊢;obtain ⟨dK,q,ns,vu,wy,yT⟩ :=T;exact ⟨q,⟨⟨vu,wy⟩,ns⟩,dK,yT⟩
  have U9:B2.card<=∑q∈Ps,#((Icc 1 (12*X)).filter (q^2∣ ·)):=
    (c9 C9).trans m9
  calc
    (B2.card:G)<=∑q∈Ps,(#((Icc 1 (12*X)).filter (q^2∣ ·)):G):=by exact_mod_cast U9
    _<=∑q∈Ps,(12*(X:G))/((q:G)^2):=by refine a2 fun q hq=>?_;have tU:1<=q^2:=Is 2 q (a3.mp hq).2.pos;simpa[Gy,Nat.cast_pow] using Cf (12*X) (q^2) tU
    _=12*(X:G)* ∑q∈Ps,(1:G)/((q:G)^2):=by
      rw[b5];refine a0 rfl fun _ _=>by ring
    _<=12*(X:G)*(2/(L.P j:G)):=by
      gcongr;exact Fj (L.P j) (L.Q j) (by have:=L.Ab j;omega)
    _=24*(X:G)/(L.P j:G):=by ring
 have hB3_card:(B3.card:G)<=24*(X:G)/(L.H j:G)+120*(X:G)/(L.P j:G):=
  DD (L.Ah j) (L.Ab j) G5 mG
 have hB4_card:(B4.card:G)<=24*(X:G)/(L.H j:G)+120*(X:G)/(L.P j:G):=
  DD (L.Ah j) (L.Ab j) (by linarith) mH
 have hDiff_card:
    (pR.card:G)<=266*(1/(L.H j:G)+1/(L.P j:G))*(X:G):=by
  have U9:pR.card<=wk.card+vX.card+B2.card+B3.card+B4.card:=by
    calc
      pR.card<=(wk∪(vX∪(B2∪(B3∪B4)))).card:=c9 jy
      _<=wk.card+(vX∪(B2∪(B3∪B4))).card:=m7 _ _
      _<=wk.card+(vX.card+(B2∪(B3∪B4)).card):=by gcongr;exact m7 _ _
      _<=wk.card+(vX.card+(B2.card+(B3∪B4).card)):=by gcongr;exact m7 _ _
      _<=wk.card+(vX.card+(B2.card+(B3.card+B4.card))):=by gcongr;exact m7 _ _
      _=wk.card+vX.card+B2.card+B3.card+B4.card:=by omega
  have E8:(pR.card:G)<=
      (wk.card:G)+(vX.card:G)+(B2.card:G)+(B3.card:G)+(B4.card:G):=by exact_mod_cast U9
  have hHsum:2*(X:G)/(L.H j:G)+12*(X:G)/(L.H j:G)+
      24*(X:G)/(L.H j:G)+24*(X:G)/(L.H j:G)=
      62*(X:G)/(L.H j:G):=by ring
  have hPsum:(X:G)/(L.P j:G)+(X:G)/(L.P j:G)+24*(X:G)/(L.P j:G)+
      120*(X:G)/(L.P j:G)+120*(X:G)/(L.P j:G)=
      266*(X:G)/(L.P j:G):=by ring
  have h62:(62:G)*(X:G)/(L.H j:G)<=266*(X:G)/(L.H j:G):=by gcongr;norm_num
  have hring:
      266*(X:G)/(L.H j:G)+266*(X:G)/(L.P j:G)=
        266*(1/(L.H j:G)+1/(L.P j:G))*(X:G):=by ring
  linarith
 calc
   ∑n∈Icc 1 (12*X),
       ‖(((AU L n-BD L j n)/(n:G):G):Z)‖ ^2
     = ∑n∈pR,((AU L n-BD L j n)/(n:G))^2:=by
       rw[e7];refine a0 rfl fun n _=>?_;rw[Gl,c4,o5];by_cases h:AU L n=BD L j n
       · simp[h]
       · rw[f2 h]
   _<=∑_n∈pR,(1/(X:G)^2):=by
       refine a2 fun n T=>?_;have cb: |AU L n-BD L j n| <=1:=by rw[z7];have nv:=Co L n;have tj:=DP L n;have dl:=ES L j n;have cc:=ER L Ja Jb G5 j n;constructor<;> linarith
       have hn_geX:=jz n T
       have I6: |(AU L n-BD L j n)/(n:G)| <=1/(X:G):=by
         rw[s9,b9 (by linarith:(0:G)<(n:G))]
         exact Nz r6 cb D7 hn_geX
       have hsq:=OH (r5 _) I6 2;simpa[o5,w7] using hsq
   _=(pR.card:G)/(X:G)^2:=by rw[e2,c5,A3]
   _<=(266*(1/(L.H j:G)+1/(L.P j:G))*(X:G))/(X:G)^2:=by gcongr
   _=266*(1/(L.H j:G)+1/(L.P j:G))/(X:G):=by field_simp[D7.ne']
def EO {X:ℕ} {l V:G} (L:AC X l V) (hX:1<=X) (t:G): AN (AU L) X t= Al (fun n=>((AU L n/(n:G):G):Z)) (12*X) t:=by
 unfold AN Al
 have C9:Icc X (4*X)⊆Icc 1 (12*X):=
  t9 hX (by omega)
 rw[<- n0 C9];intro n _ hnot;have nv:AU L n=0:=by unfold AU;rw[d8];intro h;exact hnot h.1
 simp[nv]
def EN: ∀{m n:ℕ} (p:B m->ℕ) (q:B n->ℕ), (∀i,(p i).Prime)->(∀j,(q j).Prime)-> ∃f:B m->Option (B n), (∀KQ Kc j,f KQ=some j->f Kc=some j->KQ=Kc)/\ (∀i j,f i=some j->p i=q j)/\ Ob (∏i,p i) (∏j,q j)= (∏i,p i)* ∏j∈univ.filter (fun j=>∀i,f i≠some j),q j:=by
 intro m;induction m with
 | zero=>
  intro n p q _ _;refine ⟨Fin.elim0,fun KQ=>KQ.elim0,fun i=>i.elim0,?_⟩;simp
 | succ m ih=>
  intro n p q F hq;let p':B m->ℕ:=fun i=>p i.castSucc;obtain ⟨f',gv,lA,au⟩ :=ih p' q (fun i=>F i.castSucc) hq;let Oo:ℕ:=p (Fin.last m);have hr:Oo.Prime:=F (Fin.last m);let U':OQ (B n):=univ.filter (fun j=>∀i:B m,f' i≠some j);let P':ℕ:= ∏i:B m,p' i;let Q:ℕ:= ∏j:B n,q j;have eu:(∏i:B (m+1),p i)=P'*Oo:=Fin.prod_univ_castSucc p;have X4:0< P':=prod_pos fun i _=>(F i.castSucc).pos;by_cases fa: ∃Kq∈U',q Kq=Oo
  · obtain ⟨Kq,Lf,Mj⟩ :=fa
    have Kw: ∀i:B m,f' i≠some Kq:=(a3.mp Lf).2
    let f:B (m+1)->Option (B n):=Fin.snoc f' (some Kq)
    have bc: ∀KQ Kc j,f KQ=some j->f Kc=some j->KQ=Kc:=by
      intro KQ Kc j;refine Fin.lastCases ?_ (fun KJ=>?_) KQ<;> refine Fin.lastCases ?_ (fun Jm=>?_) Kc
      · intro _ _;rfl
      · intro O o
        simp only[f,Ix,Ha] at O o
        have hj:Kq=j:=Iq O
        subst hj
        exact absurd o (Kw Jm)
      · intro O o
        simp only[f,Ix,Ha] at O o
        have hj:Kq=j:=Iq o
        subst hj
        exact absurd O (Kw KJ)
      · intro O o
        simp only[f,Ha] at O o
        exact l9 Fin.castSucc (gv KJ Jm j O o)
    have T8: ∀i j,f i=some j->p i=q j:=by
      intro i j;refine Fin.lastCases ?_ (fun a=>?_) i
      · intro ba
        simp only[f,Ix] at ba
        have hj:Kq=j:=Iq ba
        subst hj
        exact Mj.symm
      · intro ba
        simp only[f,Ha] at ba
        exact lA a j ba
    have eo:univ.filter (fun j=>∀i:B (m+1),f i≠some j)=U'.erase Kq:=by
      ext j;simp only[a3,m4,t1,v7,U'];constructor
      · intro h
        refine ⟨?_,fun i=>by simpa[f] using h i.castSucc⟩
        intro hj
        subst hj
        exact h (Fin.last m) (by simp[f])
      · rintro ⟨hne,tM⟩ i
        refine Fin.lastCases ?_ (fun a=>?_) i
        · simp[f,Ir hne]
        · simpa[f] using tM a
    have ep:(∏j∈U',q j)=Oo* ∏j∈U'.erase Kq,q j:=by rw[<- mul_prod_erase U' q Lf,Mj]
    have cI:Ob (P'*Oo) Q=Ob P' Q:=by
      apply Nat.dvd_antisymm
      · refine IV ?_ (IK P' Q)
        rw[au,ep]
        exact ⟨∏j∈U'.erase Kq,q j,by ring⟩
      · exact IV ((f7 P' Oo).trans (Io _ _))
          (IK _ _)
    refine ⟨f,bc,T8,?_⟩
    rw[eu,eo,cI,au,ep]
    ring
  · push Not at fa
    let f:B (m+1)->Option (B n):=Fin.snoc f' none
    have bc: ∀KQ Kc j,f KQ=some j->f Kc=some j->KQ=Kc:=by
      intro KQ Kc j;refine Fin.lastCases ?_ (fun KJ=>?_) KQ<;> refine Fin.lastCases ?_ (fun Jm=>?_) Kc
      · intro _ _;rfl
      · intro O _;simp[f] at O
      · intro _ o;simp[f] at o
      · intro O o
        simp only[f,Ha] at O o
        exact l9 Fin.castSucc (gv KJ Jm j O o)
    have T8: ∀i j,f i=some j->p i=q j:=by
      intro i j;refine Fin.lastCases ?_ (fun a=>?_) i
      · intro ba;simp[f] at ba
      · intro ba
        simp only[f,Ha] at ba
        exact lA a j ba
    have eo:univ.filter (fun j=>∀i:B (m+1),f i≠some j)=U':=by
      ext j;simp only[a3,m4,t1,U'];constructor
      · intro h i
        simpa[f] using h i.castSucc
      · intro h i
        refine Fin.lastCases ?_ (fun a=>?_) i
        · simp[f]
        · simpa[f] using h a
    let M:ℕ:= ∏j∈U',q j
    have lL:Od Oo M:=by refine Nat.Coprime.prod_right fun j hj=>?_;exact (HW hr (hq j)).mpr (Ir (fa j hj))
    have cI:Ob (P'*Oo) Q=(P'*Oo)*M:=by
      apply Nat.dvd_antisymm
      · refine IV (f7 _ _) ?_
        have hQ_dvd:Q∣P'*M:=by rw[<- au];exact IK P' Q
        exact hQ_dvd.trans ⟨Oo,by ring⟩
      · have pm:P'*Oo∣Ob (P'*Oo) Q:=Io _ _
        obtain ⟨t,ht⟩ :=pm
        have gJ:P'*M∣Ob (P'*Oo) Q:=by
          rw[<- au]
          exact IV ((f7 P' Oo).trans (Io _ _))
            (IK _ _)
        rw[ht] at gJ
        have jp:M∣Oo*t:=by
          have O:P'*M∣P'*(Oo*t):=by simpa[p9] using gJ
          exact (Nat.mul_dvd_mul_iff_left X4).mp O
        have mL:M∣t:=lL.symm.dvd_of_dvd_mul_left jp
        obtain ⟨s,rfl⟩ :=mL
        exact ⟨s,by rw[ht];ring⟩
    refine ⟨f,bc,T8,?_⟩
    rw[eu,eo,cI]
def Ce {Op:Type*} [CommSemiring Op] {k:ℕ} (S:OQ ℕ) (g:B k->ℕ->Op): ∑q∈Og (fun _:B k=>S),∏j:B k,g j (q j)= ∏j:B k,∑Oo∈S,g j Oo:=by
 have O:(∏j:B k,∑Oo∈S,g j Oo)= ∏j:B k,∑Oo:S,g j Oo.1:=
  u7 rfl fun j _=>(sum_coe_sort S (g j)).symm
 rw[O,Fintype.prod_sum];symm;refine sum_bij (fun (q:B k->S) _ (j:B k)=>(q j).1) ?_ ?_ ?_ ?_
 · intro q _
   exact Fintype.mem_piFinset.mpr fun j=>(q j).2
 · intro q₁ _ q₂ _ h
   funext j
   exact Subtype.ext (congrFun h j)
 · intro q hq
   refine ⟨fun j=>⟨q j,Fintype.mem_piFinset.mp hq j⟩,m4 _,rfl⟩
 · intro _ _
   rfl
def DC (k:ℕ) (S:OQ ℕ)
  (es: ∀Oo∈S,Oo.Prime)
  (fy: ∑Oo∈S,(1:G)/(Oo:G)<=1):
  let Sk:=Og fun _:B k=>S
  ∑p∈Sk,∑q∈Sk,(1:G)/(Ob (∏i,p i) (∏j,q j):G)<=
    ((k+1:ℕ):G)^k:=by
 intro Sk
 let bt:OQ (B k->Option (B k)):=
  univ.filter fun f=>∀KQ Kc j,f KQ=some j->f Kc=some j->KQ=Kc
 let On:(B k->Option (B k))->OQ (B k):=
  fun f=>univ.filter fun j=>∀i:B k,f i≠some j
 have al: ∀p∈Sk,∀q∈Sk,
    (1:G)/(Ob (∏i,p i) (∏j,q j):G)<=
      ∑f∈bt,
        if (∀i j,f i=some j->p i=q j) then
          (1:G)/((∏i,(p i:G))* ∏j∈On f,(q j:G))
        else 0:=by
  intro p F q hq;have C8: ∀i,(p i).Prime:=fun i=>es (p i) (Fintype.mem_piFinset.mp F i);have D5: ∀j,(q j).Prime:=fun j=>es (q j) (Fintype.mem_piFinset.mp hq j);obtain ⟨Ms,MO,Mh,MP⟩ :=EN p q C8 D5;have MQ:Ms∈bt:=a3.mpr ⟨m4 Ms,MO⟩
  calc
    (1:G)/(Ob (∏i,p i) (∏j,q j):G)
      =(if (∀i j,Ms i=some j->p i=q j) then
          (1:G)/((∏i,(p i:G))* ∏j∈On Ms,(q j:G))
        else 0):=by rw[f2 Mh,MP];push_cast;rfl
    _<=∑f∈bt,
          (if (∀i j,f i=some j->p i=q j) then
            (1:G)/((∏i,(p i:G))* ∏j∈On f,(q j:G))
          else 0):=
        o8
          (f:=fun f=>if (∀i j,f i=some j->p i=q j) then
            (1:G)/((∏i,(p i:G))* ∏j∈On f,(q j:G)) else 0)
          (fun f _=>by split_ifs<;> positivity) MQ
 have K1: ∀f∈bt,∀p∈Sk,
    ∑q∈Sk,
      (if (∀i j,f i=some j->p i=q j) then
        (1:G)/((∏i,(p i:G))* ∏j∈On f,(q j:G))
      else 0)<=
      (1:G)/(∏i,(p i:G)):=by
  intro f hf p F;have bc:=(a3.mp hf).2
  let g:B k->ℕ->G:=fun j Oo=>
    if h: ∃i,f i=some j then (if Oo=p h.choose then 1 else 0)
    else (1:G)/(Oo:G)
  have M5: ∀q:B k->ℕ,
      (if (∀i j,f i=some j->p i=q j) then
        (1:G)/(∏j∈On f,(q j:G))
      else 0)= ∏j:B k,g j (q j):=by
    intro q;by_cases R7: ∀i j,f i=some j->p i=q j
    · rw[f2 R7,i3,<-v6]
      have C6:(∏j:B k,g j (q j))=
          (∏j∈On f,g j (q j))* ∏j∈(univ:OQ (B k))\On f,g j (q j):=by
        rw[<- prod_union disjoint_sdiff_self_right,
          union_sdiff_of_subset (subset_univ _)]
      rw[C6]
      have O: ∏j∈On f,g j (q j)= ∏j∈On f,((q j:G))⁻¹:=by
        refine u7 rfl fun j hj=>?_;have yW: ¬ ∃i,f i=some j:=by push Not;exact (a3.mp hj).2
        simp[g,yW,i3]
      have o: ∏j∈(univ:OQ (B k))\On f,g j (q j)=1:=by
        refine prod_eq_one fun j hj=>?_
        have cV: ∃i,f i=some j:=by
          have hnot:=(mem_sdiff.mp hj).2
          simp only[On,a3,m4,t1,not_forall,
            not_not] at hnot
          exact hnot
        have zI:q j=p cV.choose:=(R7 cV.choose j cV.choose_spec).symm;simp[g,cV,zI]
      rw[O,o,e3]
    · rw[d8 R7]
      push Not at R7
      obtain ⟨i,j,ba,hne⟩ :=R7
      symm
      refine prod_eq_zero (m4 j) ?_
      have cV: ∃i',f i'=some j:= ⟨i,ba⟩
      have zj:cV.choose=i:=bc cV.choose i j cV.choose_spec ba
      have wJ:q j≠p cV.choose:=by rw[zj];exact Ir hne
      simp[g,cV,wJ]
  have ia:
      ∑q∈Sk,
        (if (∀i j,f i=some j->p i=q j) then
          (1:G)/(∏j∈On f,(q j:G))
        else 0)<=1:=by
    simp_rw[M5];rw[Ce S g]
    calc
      ∏j:B k,∑Oo∈S,g j Oo
        <=∏_j:B k,(1:G):=by
          refine p5 (fun j _=>e6 fun Oo _=>?_) fun j _=>?_
          · dsimp only[g]
            split_ifs<;> positivity
          · by_cases cV: ∃i,f i=some j
            · have cE:p cV.choose∈S:=Fintype.mem_piFinset.mp F cV.choose
              have bJ: ∑Oo∈S,g j Oo=1:=by simp only[g,dif_pos cV];rw[A2 S (p cV.choose),f2 cE]
              exact bJ.le
            · have tC: ∑Oo∈S,g j Oo= ∑Oo∈S,(1:G)/(Oo:G):=by
                refine a0 rfl fun Oo _=>by simp[g,cV]
              rw[tC]
              exact fy
      _=1:=by simp
  have cU:
      ∑q∈Sk,
        (if (∀i j,f i=some j->p i=q j) then
          (1:G)/((∏i,(p i:G))* ∏j∈On f,(q j:G))
        else 0)=
      ((1:G)/(∏i,(p i:G)))*
        ∑q∈Sk,
          (if (∀i j,f i=some j->p i=q j) then
            (1:G)/(∏j∈On f,(q j:G))
          else 0):=by rw[b5];refine a0 rfl fun q _=>?_;split_ifs<;> ring
  rw[cU];have E6:0<=(1:G)/(∏i,(p i:G)):=by positivity
  calc
    ((1:G)/(∏i,(p i:G)))*_<=((1:G)/(∏i,(p i:G)))*1:=
      Ou ia E6
    _=(1:G)/(∏i,(p i:G)):=e3 _
 have ii: ∑p∈Sk,(1:G)/(∏i,(p i:G))<=1:=by
  have Q2: ∑p∈Sk,(1:G)/(∏i,(p i:G))=
      ∏_i:B k,∑Oo∈S,(1:G)/(Oo:G):=by
    rw[<- Ce S (fun (_:B k) (Oo:ℕ)=>(1:G)/(Oo:G))];refine a0 rfl fun p _=>?_;rw[i3,<-v6];refine u7 rfl fun i _=>by rw[i3]
  rw[Q2]
  calc
    ∏_i:B k,∑Oo∈S,(1:G)/(Oo:G)
      <=∏_i:B k,(1:G):=
        p5 (fun _ _=>e6 fun _ _=>by positivity)
          fun _ _=>fy
    _=1:=by simp
 have fG:(bt.card:G)<=((k+1:ℕ):G)^k:=by
  have O:bt.card<=Fintype.card (B k->Option (B k)):=
    card_le_univ bt
  have o:Fintype.card (B k->Option (B k))=(k+1)^k:=by simp[Fintype.card_option,Hi]
  exact_mod_cast (O.trans_eq o)
 calc
   ∑p∈Sk,∑q∈Sk,(1:G)/(Ob (∏i,p i) (∏j,q j):G)
     <=∑p∈Sk,∑q∈Sk,∑f∈bt,
         (if (∀i j,f i=some j->p i=q j) then
           (1:G)/((∏i,(p i:G))* ∏j∈On f,(q j:G))
         else 0):=
       a2 fun p F=>a2 fun q hq=>al p F q hq
   _= ∑f∈bt,∑p∈Sk,∑q∈Sk,
         (if (∀i j,f i=some j->p i=q j) then
           (1:G)/((∏i,(p i:G))* ∏j∈On f,(q j:G))
         else 0):=by
       calc
         ∑p∈Sk,∑q∈Sk,∑f∈bt,
             (if (∀i j,f i=some j->p i=q j) then
               (1:G)/((∏i,(p i:G))* ∏j∈On f,(q j:G))
             else 0)
           = ∑p∈Sk,∑f∈bt,∑q∈Sk,
               (if (∀i j,f i=some j->p i=q j) then
                 (1:G)/((∏i,(p i:G))* ∏j∈On f,(q j:G))
               else 0):=a0 rfl fun _ _=>g7
         _= ∑f∈bt,∑p∈Sk,∑q∈Sk,
               (if (∀i j,f i=some j->p i=q j) then
                 (1:G)/((∏i,(p i:G))* ∏j∈On f,(q j:G))
               else 0):=g7
   _<=∑_f∈bt,(1:G):=by refine a2 fun f hf=>?_;exact (a2 fun p F=>K1 f hf p F).trans ii
   _=(bt.card:G):=by simp
   _<=((k+1:ℕ):G)^k:=fG
def EM (a:ℕ->Z) (N:ℕ):Nj (Al a N):=by unfold Al;refine c8 _ fun _ _=>?_;refine e8.mul (Complex.continuous_exp.comp ?_);exact ((Complex.continuous_ofReal.neg.mul e8).mul e8)
def CN {X:ℕ} {l V:G} (L:AC X l V) (j:B L.J) (v:ℕ):Nj (AS L j v):=by unfold AS;refine c8 _ fun _ _=>?_;refine e8.mul (Complex.continuous_exp.comp ?_);exact ((Complex.continuous_ofReal.neg.mul e8).mul e8)
def Cd {S:Set G} {C R:G} (Jg:1<=C) (hT:C<=R) (hS:S⊆OT C R) {f:G->G} (S7:Nj f) (uL: ∀t,0<=f t): ∫t in S,f t<=∫t in (0:G)..R,f t:=by
 rw[Gq (by linarith)]
 have C9:S⊆OX 0 R:=fun t ht=>by
  have xJ:=hS ht;exact ⟨by linarith[xJ.1],xJ.2⟩
 exact l6
  ((S7.integrableOn_Icc).mono_set Ho)
  (Eventually.of_forall uL)
  (Eventually.of_forall C9)
def EL (a b:ℕ->Z) (N:ℕ) (t:G): Al a N t-Al b N t=Al (fun n=>a n-b n) N t:=by unfold Al;rw[<- j8];refine a0 rfl fun n _=>?_;ring
def EK {X:ℕ} {l V C R C2:G} (L:AC X l V) (N9:0< C2) (O5: ∀(Oy:G) (N:ℕ) (a:ℕ->Z),0< Oy->1<=N-> ∫t in (0:G)..Oy,‖Al a N t‖ ^2<= C2*(Oy+(N:G))* ∑n∈Icc 1 N,‖a n‖ ^2) (Ja:0< l) (Jb:l< 1/4) (G5:16<=(X:G)^(l/4)) (Jg:1<=C) (hT:C<=R) (K3:R<=(X:G)) (j:B L.J): ∫t in Aw L C R j, ‖AN (AU L) X t- ∑v∈AL L j,AQ L j v t*AS L j v t‖ ^2<= 3458*C2*(1/(L.H j:G)+1/(L.P j:G)):=by
 obtain ⟨_,_,W7,_,_⟩ :=By Ja Jb G5;have D7:(0:G)<(X:G):=by linarith
 have Q5:1<=X:=by
  have:(1:G)<=(X:G):=by linarith
  exact_mod_cast this
 let Y0:ℕ->Z:=fun n=>(((AU L n-BD L j n)/(n:G):G):Z)
 have G0: ∀t:G,
    AN (AU L) X t- ∑v∈AL L j,AQ L j v t*AS L j v t=
      Al Y0 (12*X) t:=by
  intro t
  rw[EO L Q5 t,ET L Ja Jb G5 j t,
    EL]
  unfold Al;refine a0 rfl fun n _=>?_;congr 1;dsimp only[Y0];push_cast;ring
 simp_rw[G0];have C9:Aw L C R j⊆OT C R:=fun _ ht=>ht.1
 have iA: ∫t in Aw L C R j,‖Al Y0 (12*X) t‖ ^2<=
    ∫t in (0:G)..R,‖Al Y0 (12*X) t‖ ^2:=
  Cd Jg hT C9
    (((EM Y0 (12*X)).norm).pow 2) (fun _=>a8 _)
 have uw:=O5 R (12*X) Y0 (by linarith) (by omega)
 have oo:=EP L Ja Jb G5 j;have ms:R+((12*X:ℕ):G)<=13*(X:G):=by push_cast;linarith
 calc
   ∫t in Aw L C R j,‖Al Y0 (12*X) t‖ ^2
     <=∫t in (0:G)..R,‖Al Y0 (12*X) t‖ ^2:=iA
   _<=C2*(R+((12*X:ℕ):G))*
         ∑n∈Icc 1 (12*X), ‖Y0 n‖ ^2:=uw
   _<=C2*(13*(X:G))*
         (266*(1/(L.H j:G)+1/(L.P j:G))/(X:G)):=by
       refine b1 (Ou ms N9.le) oo
         (e6 fun _ _=>a8 _) (by positivity)
   _=3458*C2*(1/(L.H j:G)+1/(L.P j:G)):=by field_simp[D7.ne'];ring
def EJ {X:ℕ} {l V C R C2:G} (L:AC X l V) (N9:0< C2) (O5: ∀(Oy:G) (N:ℕ) (a:ℕ->Z),0< Oy->1<=N-> ∫t in (0:G)..Oy,‖Al a N t‖ ^2<= C2*(Oy+(N:G))* ∑n∈Icc 1 N,‖a n‖ ^2) (Ja:0< l) (Jb:l< 1/4) (G5:16<=(X:G)^(l/4)) (Jg:1<=C) (hT:C<=R) (mt:R*(L.Q L.y:G)<=(X:G)) {v:ℕ} (hv:v∈AL L L.y): ∫t in (0:G)..R,‖AS L L.y v t‖ ^2<=20*C2:=by
 obtain ⟨_,_,W7,_,_⟩ :=By Ja Jb G5;have D7:(0:G)<(X:G):=by linarith
 set qv:G:=AM L L.y v;obtain ⟨vv,tN⟩ :=BP L L.y hv;have P0:(4:G)<=qv:=(by exact_mod_cast L.Ab L.y:(4:G)<=(L.P L.y:G)).trans vv
 have D0:(0:G)< qv:=by linarith
 have vn:R*qv<=(X:G):=
  (Ou tN (by linarith)).trans mt
 have hT_le_div:R<=(X:G)/qv:=(OD D0).mpr vn;let Mv:ℕ:= ⌊4*(X:G)/qv⌋₊
 have ps:1<=Mv:=by
  have h4:(4:G)<=4*(X:G)/qv:=by
    have:(1:G)<=(X:G)/qv:=by linarith
    rw[y2];linarith
  have:4<=Mv:=Gt h4;omega
 have mK:Mv<=4*X:=by
  have O:(Mv:G)<=4*(X:G)/qv:=Gm (by positivity)
  have o:4*(X:G)/qv<=(X:G):=by rw[OA D0];nlinarith
  have h3:(Mv:G)<=((4*X:ℕ):G):=by push_cast;linarith
  exact_mod_cast h3
 let aR:ℕ->Z:=fun m=>((AX L L.y v m/(m:G):G):Z)
 have vq: ∀t:G,AS L L.y v t=Al aR Mv t:=by
  intro t;unfold AS Al;symm;refine n0 (Icc_subset_Icc_right mK) ?_;intro m hm hnot;have dM:Mv< m:=by simp only[d5] at hm hnot;omega
  have hm_gt_real:4*(X:G)/qv<(m:G):=by
    have O:4*(X:G)/qv<(Mv:G)+1:=Go (4*(X:G)/qv);have o:(Mv:G)+1<=(m:G):=by exact_mod_cast HJ dM
    linarith
  have wb:AX L L.y v m=0:=by by_contra hne;have Q3:=(Bg L L.y v m hne).2;linarith
  simp[aR,wb]
 simp_rw[vq];have kz:=O5 R Mv aR (by linarith) ps
 have oo: ∑m∈Icc 1 Mv,‖aR m‖ ^2<=4*qv/(X:G):=by
  calc
    ∑m∈Icc 1 Mv,‖aR m‖ ^2
      <=∑_m∈Icc 1 Mv,(qv/(X:G))^2:=by
        refine a2 fun m _=>?_;dsimp only[aR];rw[Gl,c4,o5];by_cases wb:AX L L.y v m=0
        · simp[wb];positivity
        · obtain ⟨P3,_⟩ :=Bg L L.y v m wb
          have hr_nn:=Ci L L.y v m
          have qY:=Cg L Ja Jb G5 L.y hv m
          have U1:(0:G)<(m:G):=a1 (l2 D7 D0) P3
          have I6:AX L L.y v m/(m:G)<=qv/(X:G):=by
            calc
              AX L L.y v m/(m:G)
                <=1/((X:G)/qv):=
                  Nz r6 qY (l2 D7 D0) P3
              _=qv/(X:G):=by field_simp[D7.ne',D0.ne']
          exact OH (by positivity) I6 2
    _=(Mv:G)*(qv/(X:G))^2:=by rw[e2,Hh,HN,c5]
    _<=(4*(X:G)/qv)*(qv/(X:G))^2:=by
        exact Om (Gm (by positivity)) (a8 _)
    _=4*qv/(X:G):=by field_simp[D7.ne',D0.ne']
 have vo:R+(Mv:G)<=5*(X:G)/qv:=by
  have am:(Mv:G)<=4*(X:G)/qv:=Gm (by positivity)
  have aI:(X:G)/qv+4*(X:G)/qv=5*(X:G)/qv:=by ring
  linarith
 calc
   ∫t in (0:G)..R,‖Al aR Mv t‖ ^2
     <=C2*(R+(Mv:G))* ∑m∈Icc 1 Mv,‖aR m‖ ^2:=kz
   _<=C2*(5*(X:G)/qv)*(4*qv/(X:G)):=by
       refine b1 (Ou vo N9.le) oo
         (e6 fun _ _=>a8 _) (by positivity)
   _=20*C2:=by field_simp[D7.ne',D0.ne'];ring
def EI {X h:ℕ} {l V Y C3 C R C2:G} (L:AC X l V) (N9:0< C2) (O5: ∀(Oy:G) (N:ℕ) (a:ℕ->Z),0< Oy->1<=N-> ∫t in (0:G)..Oy,‖Al a N t‖ ^2<= C2*(Oy+(N:G))* ∑n∈Icc 1 N,‖a n‖ ^2) (Ja:0< l) (Jb:l< 1/4) (G5:16<=(X:G)^(l/4)) (Jg:1<=C) (hT:C<=R) (mt:R*(L.Q L.y:G)<=(X:G)) (hB:L.BW h Y C3): ∫t in Aw L C R L.y, ‖∑v∈AL L L.y,AQ L L.y v t*AS L L.y v t‖ ^2<= 20*C2*Y:=by
 let S:=Aw L C R L.y;have H6:S⊆OT C R:=fun _ ht=>ht.1
 have M0:(0:G)<(L.P L.y:G):=by
  exact_mod_cast (show 0< L.P L.y by have:=L.Ab L.y;omega)
 have hα0_pos:0< L.α L.y:=L.KB L.y
 have al: ∀t∈S,
    ‖∑v∈AL L L.y,AQ L L.y v t*AS L L.y v t‖ ^2<=
      ((AL L L.y).card:G)*(L.P L.y:G)^(-(2*L.α L.y))*
        ∑v∈AL L L.y,‖AS L L.y v t‖ ^2:=by
  intro t ht;have J1:BU L L.y t:=ht.2.1
  have O: ‖∑v∈AL L L.y,AQ L L.y v t*AS L L.y v t‖ <=
      ∑v∈AL L L.y,‖AQ L L.y v t‖ * ‖AS L L.y v t‖ :=by
    calc
      ‖∑v∈AL L L.y,AQ L L.y v t*AS L L.y v t‖
        <=∑v∈AL L L.y,‖AQ L L.y v t*AS L L.y v t‖ :=
          f0 _ _
      _= ∑v∈AL L L.y,‖AQ L L.y v t‖ * ‖AS L L.y v t‖ :=by refine a0 rfl fun v _=>d0 _ _
  have o:(∑v∈AL L L.y,‖AQ L L.y v t‖ * ‖AS L L.y v t‖)^2<=
      ((AL L L.y).card:G)*
        ∑v∈AL L L.y,(‖AQ L L.y v t‖ * ‖AS L L.y v t‖)^2:=by
    simpa using x9 (s:=AL L L.y)
      (f:=fun v=>‖AQ L L.y v t‖ * ‖AS L L.y v t‖)
  have h3: ∑v∈AL L L.y,(‖AQ L L.y v t‖ * ‖AS L L.y v t‖)^2<=
      (L.P L.y:G)^(-(2*L.α L.y))*
        ∑v∈AL L L.y,‖AS L L.y v t‖ ^2:=by
    rw[b5];refine a2 fun v hv=>?_;rw[m8]
    have xx: ‖AQ L L.y v t‖ <=(L.P L.y:G)^(-(L.α L.y)):=by
      calc
        ‖AQ L L.y v t‖ <=(AM L L.y v)^(-(L.α L.y)):=J1 v hv
        _<=(L.P L.y:G)^(-(L.α L.y)):=
            f8 M0 (BP L L.y hv).1 (by linarith)
    have sw: ‖AQ L L.y v t‖ ^2<=(L.P L.y:G)^(-(2*L.α L.y)):=by
      calc
        ‖AQ L L.y v t‖ ^2
          <=((L.P L.y:G)^(-(L.α L.y)))^2:=OH (d2 _) xx 2
        _=(L.P L.y:G)^(-(2*L.α L.y)):=by rw[<- b8,<-c7 M0.le];congr 1;push_cast;ring
    exact Om sw (a8 _)
  calc
    ‖∑v∈AL L L.y,AQ L L.y v t*AS L L.y v t‖ ^2
      <=(∑v∈AL L L.y,‖AQ L L.y v t‖ * ‖AS L L.y v t‖)^2:=
        OH (d2 _) O 2
    _<=((AL L L.y).card:G)*
          ∑v∈AL L L.y,(‖AQ L L.y v t‖ * ‖AS L L.y v t‖)^2:=o
    _<=((AL L L.y).card:G)*
          ((L.P L.y:G)^(-(2*L.α L.y))*
            ∑v∈AL L L.y,‖AS L L.y v t‖ ^2):=
        Ou h3 (Gk _)
    _=((AL L L.y).card:G)*(L.P L.y:G)^(-(2*L.α L.y))*
          ∑v∈AL L L.y,‖AS L L.y v t‖ ^2:=by ring
 have iY:Nj (fun t=>
    ‖∑v∈AL L L.y,AQ L L.y v t*AS L L.y v t‖ ^2):=by
  have aI:Nj (fun t=>
      ∑v∈AL L L.y,AQ L L.y v t*AS L L.y v t):=
    c8 _ fun v _=>(CP L L.y v).mul (CN L L.y v)
  exact (aI.norm).pow 2
 have cX: ∀v:ℕ,Nj (fun t=>‖AS L L.y v t‖ ^2):=
  fun v=>((CN L L.y v).norm).pow 2
 have iX:Nj (fun t=>
    ((AL L L.y).card:G)*(L.P L.y:G)^(-(2*L.α L.y))*
      ∑v∈AL L L.y,‖AS L L.y v t‖ ^2):=
  e8.mul (c8 _ fun v _=>cX v)
 have M1:
    ∫t in S,‖∑v∈AL L L.y,AQ L L.y v t*AS L L.y v t‖ ^2<=
      ∫t in S,((AL L L.y).card:G)*(L.P L.y:G)^(-(2*L.α L.y))*
        ∑v∈AL L L.y,‖AS L L.y v t‖ ^2:=by
  refine e4
    (iY.integrableOn_Icc.mono_set H6)
    (iX.integrableOn_Icc.mono_set H6)
    (CO L C R L.y) al
 have iD:
    ∫t in S,((AL L L.y).card:G)*(L.P L.y:G)^(-(2*L.α L.y))*
        ∑v∈AL L L.y,‖AS L L.y v t‖ ^2=
      ((AL L L.y).card:G)*(L.P L.y:G)^(-(2*L.α L.y))*
        ∑v∈AL L L.y,∫t in S,‖AS L L.y v t‖ ^2:=by rw[d9];congr 1;exact r4 _ fun v _=>(cX v).integrableOn_Icc.mono_set H6
 have qM: ∑v∈AL L L.y,∫t in S,‖AS L L.y v t‖ ^2<=
    ((AL L L.y).card:G)*(20*C2):=by
  calc
    ∑v∈AL L L.y,∫t in S,‖AS L L.y v t‖ ^2
      <=∑_v∈AL L L.y,(20*C2):=by
        refine a2 fun v hv=>?_
        exact (Cd Jg hT H6 (cX v)
          (fun _=>a8 _)).trans
          (EJ L N9 O5 Ja Jb G5 Jg hT mt hv)
    _=((AL L L.y).card:G)*(20*C2):=by rw[e2,c5]
 have lO:((AL L L.y).card:G)^2<=
    (L.H L.y:G)^2*(log (L.Q L.y:G)+1)^2:=by
  have O:=CT L L.y
  have o:((AL L L.y).card:G)^2<=(L.AP L.y)^2:=
    OH (Gk _) O 2
  simpa[AC.AP,m8] using o
 calc
   ∫t in S,‖∑v∈AL L L.y,AQ L L.y v t*AS L L.y v t‖ ^2
     <=((AL L L.y).card:G)*(L.P L.y:G)^(-(2*L.α L.y))*
         ∑v∈AL L L.y,∫t in S,‖AS L L.y v t‖ ^2:=by rw[<- iD];exact M1
   _<=((AL L L.y).card:G)*(L.P L.y:G)^(-(2*L.α L.y))*
         (((AL L L.y).card:G)*(20*C2)):=by
       exact Ou qM (by positivity)
   _=20*C2*(((AL L L.y).card:G)^2*
         (L.P L.y:G)^(-(2*L.α L.y))):=by ring
   _<=20*C2*((L.H L.y:G)^2*(log (L.Q L.y:G)+1)^2*
         (L.P L.y:G)^(-(2*L.α L.y))):=by gcongr
   _<=20*C2*Y:=by
       exact Ou hB.js (by positivity)
def DB {X:ℕ} {l V:G} (L:AC X l V) (j:B L.J) (w k:ℕ) (t:G): (AQ L j w t)^k= ∑p∈Og (fun _:B k=>BG L j w), ((1/((∏i:B k,p i:ℕ):G):G):Z)* OS (-(t:Z)*OR*(log ((∏i:B k,p i:ℕ):G):Z)):=by
 have O4:(AQ L j w t)^k= ∏_i:B k,AQ L j w t:=by rw[u6,w0,Hi]
 rw[O4];unfold AQ
 rw[<- Ce (BG L j w)
  (fun (_:B k) (q:ℕ)=>((1/(q:G):G):Z)*
    OS (-(t:Z)*OR*(log (q:G):Z)))]
 refine a0 rfl fun p F=>?_;rw[prod_mul_distrib,<-Complex.exp_sum];have I5: ∀i:B k,((p i:ℕ):G)≠0:=fun i=>by have L6:(p i).Prime:=(a3.mp (Fintype.mem_piFinset.mp F i)).2.1;exact_mod_cast L6.ne_zero
 congr 1
 · rw[<- Complex.ofReal_prod]
   congr 1
   rw[IA,i3,<-v6]
   refine u7 rfl fun i _=>by rw[i3]
 · congr 1
   rw[<- b5,IA,log_prod (fun i _=>I5 i),IG]
def EH {X h:ℕ} {l V Y C3 C R C2:G}
  (L:AC X l V)
  (N9:0< C2)
  (O5: ∀(Oy:G) (N:ℕ) (a:ℕ->Z),0< Oy->1<=N->
    ∫t in (0:G)..Oy,‖Al a N t‖ ^2<=
      C2*(Oy+(N:G))* ∑n∈Icc 1 N,‖a n‖ ^2)
  (Ja:0< l) (Jb:l< 1/4) (G5:16<=(X:G)^(l/4))
  (Jg:1<=C) (hT:C<=R) (K3:R<=(X:G))
  (hB:L.BW h Y C3)
  (j:B L.J) (hj:0< j.1)
  {v w:ℕ} (hv:v∈AL L j)
  (hw:w∈AL L ⟨j.1-1,Gx (HF _ _) j.isLt⟩):
  let D:B L.J:= ⟨j.1-1,Gx (HF _ _) j.isLt⟩
  let k:ℕ:= ⌊log (AM L j v)/log (AM L D w)⌋₊ +1
  ∫t in (0:G)..R,‖AS L j v t*(AQ L D w t)^k‖ ^2<=
    52*C2*(L.Q D:G)*((k+1:ℕ):G)^k:=by
 intro D k;obtain ⟨_,_,W7,_,_⟩ :=By Ja Jb G5;have D7:(0:G)<(X:G):=by linarith
 have J2:D< j:=by change j.1-1< j.1;omega
 set qv:G:=AM L j v;set qw:G:=AM L D w;obtain ⟨R8,cA⟩ :=BP L j hv;obtain ⟨N5,cz⟩ :=BP L D hw;have hQj'_lt_Pj:(L.Q D:G)<(L.P j:G):=by exact_mod_cast L.At D j J2
 have hPj'_ge4:(4:G)<=(L.P D:G):=by exact_mod_cast L.Ab D
 have nN:(4:G)<=qw:=hPj'_ge4.trans N5;have J7:(0:G)< qw:=by linarith
 have P0:(4:G)<=qv:=(by exact_mod_cast L.Ab j:(4:G)<=(L.P j:G)).trans R8
 have D0:(0:G)< qv:=by linarith
 have hlog_Pj'_gt1:1< log (L.P D:G):=Bl L D;have dN:1< log qw:=hlog_Pj'_gt1.trans_le (a7 (by linarith) N5)
 have E4:0< log qw:=by linarith
 have hlog_qv_gt1:1< log qv:=
  (Bl L j).trans_le (a7 (by linarith) R8)
 have aY:k<=L.AK j hj:=by
  dsimp only[k,AC.AK]
  have I6:log qv/log qw<=log (L.Q j:G)/log (L.P D:G):=by
    exact Nz (by linarith[CU L j]) (a7 D0 cA)
      (by linarith) (a7 (by linarith) N5)
  exact Hf (Nat.floor_mono I6) 1
 have iC:k<=L.H D:=aY.trans (hB.jX j hj)
 have hqv_lt_qwk:qv< qw^k:=by
  have hlt:log qv/log qw<(k:G):=by dsimp only[k];push_cast;exact Go _
  have M8:log qv<(k:G)*log qw:=(OC E4).mp hlt;rw[<- f4] at M8;exact (o0 D0 (j9 J7 k)).mp M8
 have O9:qw^k<=qv*(L.Q D:G):=by
  have am:(⌊log qv/log qw⌋₊ :G)<=log qv/log qw:=
    Gm (by positivity)
  have M9:(⌊log qv/log qw⌋₊ :G)*log qw<=log qv:=
    (OD E4).mp am
  rw[<- f4] at M9
  have J9:qw^ ⌊log qv/log qw⌋₊ <=qv:=
    (r3 (j9 J7 _) D0).mp M9
  calc
    qw^k=qw^ ⌊log qv/log qw⌋₊ *qw:=by dsimp only[k];rw[k9]
    _<=qv*(L.Q D:G):=b1 J9 cz J7.le D0.le
 set S:OQ ℕ:=BG L D w;set Sk:OQ (B k->ℕ):=Og fun _:B k=>S
 have hexp_k_lt3:exp ((k:G)/(L.H D:G))< 3:=by
  have T9:(0:G)<(L.H D:G):=by exact_mod_cast L.Ah D
  have iA:(k:G)/(L.H D:G)<=1:=
    (i6 T9).mpr (by exact_mod_cast iC)
  have:=exp_le_exp.mpr iA;linarith[i2]
 have Z3: ∀p∈Sk,
    qv<((∏i:B k,p i:ℕ):G)/\
    ((∏i:B k,p i:ℕ):G)<=3*qv*(L.Q D:G)/\
    1<=∏i:B k,p i:=by
  intro p F;have dD: ∀i:B k,p i∈S:=fun i=>Fintype.mem_piFinset.mp F i
  have dP:qw^k<=((∏i:B k,p i:ℕ):G):=by
    rw[IA]
    calc
      qw^k= ∏_i:B k,qw:=by rw[u6,w0,Hi]
      _<=∏i:B k,(p i:G):=
        p5 (fun _ _=>J7.le) fun i _=>(BJ L D (dD i)).2.2.2.1
  have fi:((∏i:B k,p i:ℕ):G)<=3*qv*(L.Q D:G):=by
    rw[IA]
    calc
      ∏i:B k,(p i:G)
        <=∏_i:B k,(qw*exp (1/(L.H D:G))):=
          p5 (fun i _=>by positivity) fun i _=>
            (BJ L D (dD i)).2.2.2.2.le
      _=qw^k*exp ((k:G)/(L.H D:G)):=by rw[u6,w0,Hi,m8,<-t8];congr 2;ring
      _<=(qv*(L.Q D:G))*3:=
          b1 O9 hexp_k_lt3.le (f5 _).le (by positivity)
      _=3*qv*(L.Q D:G):=by ring
  have I5:1<=∏i:B k,p i:=
    one_le_prod fun i _=>(BJ L D (dD i)).1.pos
  exact ⟨hqv_lt_qwk.trans_le dP,fi,I5⟩
 let G4:ℕ:=12*X*L.Q D
 have D4:1<=G4:=by
  have Q5:1<=X:=by exact_mod_cast (show (1:G)<=(X:G) by linarith)
  have xz:1<=L.Q D:=by have:=L.Ab D;have:=L.CE D;omega
  exact Hd (Hd (by omega) Q5) xz
 let cN:ℕ->G:=fun n=>
  ∑p∈Sk,if (∏i:B k,p i)∣n then AX L j v (n/ ∏i:B k,p i)/(n:G) else 0
 have M5: ∀t:G,
    AS L j v t*(AQ L D w t)^k=Al (fun n=>(cN n:Z)) G4 t:=by
  intro t;rw[DB L D w k t];unfold AS;rw[t2,g7]
  have K1: ∀p∈Sk,
      ∑m∈Icc 1 (4*X),
        (((AX L j v m/(m:G):G):Z)*
          OS (-(t:Z)*OR*(log (m:G):Z)))*
        (((1/((∏i:B k,p i:ℕ):G):G):Z)*
          OS (-(t:Z)*OR*(log ((∏i:B k,p i:ℕ):G):Z)))=
      ∑n∈Icc 1 G4,
        if (∏i:B k,p i)∣n then
          (((AX L j v (n/ ∏i:B k,p i)/(n:G):G):Z)*
            OS (-(t:Z)*OR*(log (n:G):Z)))
        else 0:=by
    intro p F;set d:ℕ:= ∏i:B k,p i;obtain ⟨_,uU,nw⟩ :=Z3 p F;have G9:0< d:=by omega
    have aE: ∀m∈Icc 1 (4*X),
        (((AX L j v m/(m:G):G):Z)*
          OS (-(t:Z)*OR*(log (m:G):Z)))*
        (((1/(d:G):G):Z)*
          OS (-(t:Z)*OR*(log (d:G):Z)))=
        (((AX L j v m/((m*d:ℕ):G):G):Z)*
          OS (-(t:Z)*OR*(log ((m*d:ℕ):G):Z))):=by
      intro m hm;have U1:(0:G)<(m:G):=by exact_mod_cast (show 0< m by have:=(d5.mp hm).1;omega)
      have hd_posr:(0:G)<(d:G):=by exact_mod_cast G9
      have E7:
          OS (-(t:Z)*OR*(log (m:G):Z))*
            OS (-(t:Z)*OR*(log (d:G):Z))=
          OS (-(t:Z)*OR*(log ((m*d:ℕ):G):Z)):=by rw[<- HP,Gy,d6 U1.ne' hd_posr.ne'];congr 1;push_cast;ring
      have qn:
          ((AX L j v m/(m:G):G):Z)*((1/(d:G):G):Z)=
            ((AX L j v m/((m*d:ℕ):G):G):Z):=by rw[<- IH];congr 1;rw[Gy];ring
      calc
        _=(((AX L j v m/(m:G):G):Z)*((1/(d:G):G):Z))*
              (OS (-(t:Z)*OR*(log (m:G):Z))*
                OS (-(t:Z)*OR*(log (d:G):Z))):=by ring
        _=_:=by rw[qn,E7]
    rw[a0 rfl aE]
    have ry:
        ∑m∈Icc 1 (4*X),
          (((AX L j v m/((m*d:ℕ):G):G):Z)*
            OS (-(t:Z)*OR*(log ((m*d:ℕ):G):Z)))=
        ∑m∈(Icc 1 (4*X)).filter (fun m=>AX L j v m≠0),
          (((AX L j v m/((m*d:ℕ):G):G):Z)*
            OS (-(t:Z)*OR*(log ((m*d:ℕ):G):Z))):=by rw[e7];refine a0 rfl fun m _=>?_;by_cases hr:AX L j v m=0<;> simp[hr]
    have qV:
        ∑n∈Icc 1 G4,
          (if d∣n then
            (((AX L j v (n/d)/(n:G):G):Z)*
              OS (-(t:Z)*OR*(log (n:G):Z)))
          else 0)=
        ∑n∈(Icc 1 G4).filter (fun n=>d∣n/\AX L j v (n/d)≠0),
          (((AX L j v (n/d)/(n:G):G):Z)*
            OS (-(t:Z)*OR*(log (n:G):Z))):=by
      rw[e7];refine a0 rfl fun n _=>?_;by_cases H7:d∣n
      · by_cases hr:AX L j v (n/d)=0<;> simp[H7,hr]
      · simp[H7]
    rw[ry,qV];refine sum_bij (fun m _=>m*d) ?_ ?_ ?_ ?_
    · intro m hm
      simp only[a3,d5] at hm⊢
      obtain ⟨⟨jB,_⟩,hr⟩ :=hm
      obtain ⟨_,Q3⟩ :=Bg L j v m hr
      have wR:1<=m*d:=Hd (by omega) G9
      have rp:m*d<=G4:=by
        have kg:((m*d:ℕ):G)<=(G4:G):=by
          rw[Gy]
          calc
            (m:G)*(d:G)
              <=(4*(X:G)/qv)*(3*qv*(L.Q D:G)):=
                b1 Q3 uU (by positivity) (by positivity)
            _=12*(X:G)*(L.Q D:G):=by field_simp[D0.ne'];ring
            _=(G4:G):=by dsimp only[G4];push_cast;ring
        exact_mod_cast kg
      refine ⟨⟨wR,rp⟩,z5 d m,?_⟩
      rwa[JM m G9]
    · intro KH _ KC _ h
      exact He G9 h
    · intro n T
      simp only[a3,d5] at T
      obtain ⟨⟨_,_⟩,H7,hr⟩ :=T
      obtain ⟨P3,Q3⟩ :=Bg L j v (n/d) hr
      have wL:1<=n/d:=by
        have kj:qv<=(X:G):=by
          calc
            qv<=(L.Q j:G):=cA
            _<=(X:G)^(l/8):=L.Bb j
            _<=(X:G)^(1:G):=Ok (by linarith) (by linarith)
            _=(X:G):=c6 _
        have O:(1:G)<=((n/d:ℕ):G):=
          ((r2 D0).mpr kj).trans P3
        exact_mod_cast O
      have wK:n/d<=4*X:=by
        have hle:((n/d:ℕ):G)<=4*(X:G):=by
          calc
            ((n/d:ℕ):G)<=4*(X:G)/qv:=Q3
            _<=4*(X:G)/4:=a5 (by positivity) (by norm_num) P0
            _<=4*(X:G):=by linarith
        exact_mod_cast hle
      exact ⟨n/d,a3.mpr ⟨d5.mpr ⟨wL,wK⟩,hr⟩,
        If H7⟩
    · intro m _
      rw[JM m G9]
  rw[a0 rfl K1,g7];unfold Al;refine a0 rfl fun n _=>?_;dsimp only[cN];rw[IG,n8];refine a0 rfl fun p _=>?_;by_cases H7:(∏i:B k,p i)∣n<;> simp[H7]
 simp_rw[M5]
 have oo: ∑n∈Icc 1 G4,‖(cN n:Z)‖ ^2<=
    (4/(X:G))*((k+1:ℕ):G)^k:=by
  have eO:
      ∑n∈Icc 1 G4,‖(cN n:Z)‖ ^2=
        ∑p∈Sk,∑q∈Sk,∑n∈Icc 1 G4,
          (if (∏i:B k,p i)∣n then AX L j v (n/ ∏i:B k,p i)/(n:G) else 0)*
          (if (∏i:B k,q i)∣n then AX L j v (n/ ∏i:B k,q i)/(n:G) else 0):=by
    calc
      ∑n∈Icc 1 G4,‖(cN n:Z)‖ ^2
        = ∑n∈Icc 1 G4,(cN n)^2:=by refine a0 rfl fun n _=>?_;rw[Gl,c4,o5]
      _= ∑n∈Icc 1 G4,∑p∈Sk,∑q∈Sk,
            (if (∏i:B k,p i)∣n then AX L j v (n/ ∏i:B k,p i)/(n:G) else 0)*
            (if (∏i:B k,q i)∣n then AX L j v (n/ ∏i:B k,q i)/(n:G) else 0):=by refine a0 rfl fun n _=>?_;dsimp only[cN];rw[sq,t2]
      _= ∑p∈Sk,∑n∈Icc 1 G4,∑q∈Sk,
            (if (∏i:B k,p i)∣n then AX L j v (n/ ∏i:B k,p i)/(n:G) else 0)*
            (if (∏i:B k,q i)∣n then AX L j v (n/ ∏i:B k,q i)/(n:G) else 0):=
          g7
      _= ∑p∈Sk,∑q∈Sk,∑n∈Icc 1 G4,
            (if (∏i:B k,p i)∣n then AX L j v (n/ ∏i:B k,p i)/(n:G) else 0)*
            (if (∏i:B k,q i)∣n then AX L j v (n/ ∏i:B k,q i)/(n:G) else 0):=
          a0 rfl fun _ _=>g7
  rw[eO]
  have dF: ∀p∈Sk,∀q∈Sk,
      ∑n∈Icc 1 G4,
        (if (∏i:B k,p i)∣n then AX L j v (n/ ∏i:B k,p i)/(n:G) else 0)*
        (if (∏i:B k,q i)∣n then AX L j v (n/ ∏i:B k,q i)/(n:G) else 0)<=
      (4/(X:G))*((1:G)/(Ob (∏i:B k,p i) (∏i:B k,q i):G)):=by
    intro p F q hq;set Jh:ℕ:= ∏i:B k,p i;set Jx:ℕ:= ∏i:B k,q i;set Jp:ℕ:=Ob Jh Jx;obtain ⟨Ld,_,hd₁_1⟩ :=Z3 p F;obtain ⟨_,_,hd₂_1⟩ :=Z3 q hq;have KD:(0:G)<(Jh:G):=by linarith
    have Ks:1<=Jp:=HM (Nat.lcm_ne_zero (by omega) (by omega))
    have Kd:(0:G)<(Jp:G):=by exact_mod_cast Ks
    let ck:OQ ℕ:=(Icc 1 G4).filter fun n=>
      Jh∣n/\Jx∣n/\AX L j v (n/Jh)≠0
    have cp:
        ∑n∈Icc 1 G4,
          (if Jh∣n then AX L j v (n/Jh)/(n:G) else 0)*
          (if Jx∣n then AX L j v (n/Jx)/(n:G) else 0)=
        ∑n∈ck,(AX L j v (n/Jh)/(n:G))*(AX L j v (n/Jx)/(n:G)):=by
      symm;dsimp only[ck];rw[e7];refine a0 rfl fun n _=>?_;by_cases O:Jh∣n
      · by_cases o:Jx∣n
        · by_cases hr:AX L j v (n/Jh)=0<;> simp[O,o,hr]
        · simp[O,o]
      · simp[O]
    rw[cp]
    have jw:ck⊆(Icc 1 ⌊4*(Jh:G)*(X:G)/qv⌋₊).filter (Jp∣ ·):=by
      intro n T;simp only[ck,a3,d5] at T⊢;obtain ⟨⟨qb,_⟩,LQ,NI,hr⟩ :=T;obtain ⟨_,Q3⟩ :=Bg L j v (n/Jh) hr;have J0:(n:G)=((n/Jh:ℕ):G)*(Jh:G):=by exact_mod_cast (If LQ).symm
      have aQ:(n:G)<=4*(Jh:G)*(X:G)/qv:=by
        rw[J0]
        calc
          ((n/Jh:ℕ):G)*(Jh:G)<=(4*(X:G)/qv)*(Jh:G):=
            Om Q3 KD.le
          _=4*(Jh:G)*(X:G)/qv:=by ring
      exact ⟨⟨qb,Gt aQ⟩,IV LQ NI⟩
    have fO:(ck.card:G)<=(4*(Jh:G)*(X:G)/qv)/(Jp:G):=by
      calc
        (ck.card:G)
          <=(#((Icc 1 ⌊4*(Jh:G)*(X:G)/qv⌋₊).filter (Jp∣ ·)):G):=by exact_mod_cast c9 jw
        _<=(⌊4*(Jh:G)*(X:G)/qv⌋₊ :G)/(Jp:G):=
            Cf _ Jp Ks
        _<=(4*(Jh:G)*(X:G)/qv)/(Jp:G):=by
            exact b3 (Gm (by positivity)) Kd.le
    calc
      ∑n∈ck,(AX L j v (n/Jh)/(n:G))*(AX L j v (n/Jx)/(n:G))
        <=∑_n∈ck,(qv/((Jh:G)*(X:G)))^2:=by
          refine a2 fun n T=>?_;obtain ⟨_,LQ,_,hr⟩ :=a3.mp T;obtain ⟨P3,_⟩ :=Bg L j v (n/Jh) hr;have J0:(n:G)=((n/Jh:ℕ):G)*(Jh:G):=by exact_mod_cast (If LQ).symm
          have R0:(Jh:G)*(X:G)/qv<=(n:G):=by
            rw[J0]
            calc
              (Jh:G)*(X:G)/qv=((X:G)/qv)*(Jh:G):=by ring
              _<=((n/Jh:ℕ):G)*(Jh:G):=Om P3 KD.le
          have F3:(0:G)<(n:G):=a1 (by positivity) R0
          have O:AX L j v (n/Jh)/(n:G)<=qv/((Jh:G)*(X:G)):=by
            calc
              AX L j v (n/Jh)/(n:G)
                <=1/((Jh:G)*(X:G)/qv):=
                  Nz r6 (Cg L Ja Jb G5 j hv _) (by positivity) R0
              _=qv/((Jh:G)*(X:G)):=by field_simp[D0.ne',KD.ne',D7.ne']
          have o:AX L j v (n/Jx)/(n:G)<=qv/((Jh:G)*(X:G)):=by
            calc
              AX L j v (n/Jx)/(n:G)
                <=1/((Jh:G)*(X:G)/qv):=
                  Nz r6 (Cg L Ja Jb G5 j hv _) (by positivity) R0
              _=qv/((Jh:G)*(X:G)):=by field_simp[D0.ne',KD.ne',D7.ne']
          rw[sq];exact b1 O o (f9 (Ci L j v _) F3.le) (by positivity)
      _=(ck.card:G)*(qv/((Jh:G)*(X:G)))^2:=by rw[e2,c5]
      _<=((4*(Jh:G)*(X:G)/qv)/(Jp:G))*(qv/((Jh:G)*(X:G)))^2:=
          Om fO (a8 _)
      _=(qv/(Jh:G))*((4/(X:G))*((1:G)/(Jp:G))):=by field_simp[D0.ne',KD.ne',D7.ne',Kd.ne']
      _<=1*((4/(X:G))*((1:G)/(Jp:G))):=by
          exact Om ((i6 KD).mpr Ld.le) (by positivity)
      _=(4/(X:G))*((1:G)/(Jp:G)):=s5 _
  calc
    ∑p∈Sk,∑q∈Sk,∑n∈Icc 1 G4,
        (if (∏i:B k,p i)∣n then AX L j v (n/ ∏i:B k,p i)/(n:G) else 0)*
        (if (∏i:B k,q i)∣n then AX L j v (n/ ∏i:B k,q i)/(n:G) else 0)
      <=∑p∈Sk,∑q∈Sk,
          (4/(X:G))*((1:G)/(Ob (∏i:B k,p i) (∏i:B k,q i):G)):=
        a2 fun p F=>a2 fun q hq=>dF p F q hq
    _=(4/(X:G))* ∑p∈Sk,∑q∈Sk,
          (1:G)/(Ob (∏i:B k,p i) (∏i:B k,q i):G):=by
        rw[b5];refine a0 rfl fun p _=>by rw[b5]
    _<=(4/(X:G))*((k+1:ℕ):G)^k:=by
        refine Ou ?_ (by positivity)
        exact DC k S
          (fun Oo hr=>(a3.mp hr).2.1)
          (DH L D w)
 have sy:(1:G)<=(L.Q D:G):=by
  have:=L.Ab D;have:=L.CE D;exact_mod_cast (show 1<=L.Q D by omega)
 have xw:R+(G4:G)<=13*(X:G)*(L.Q D:G):=by
  have X5:(G4:G)=12*(X:G)*(L.Q D:G):=by dsimp only[G4];push_cast;ring
  rw[X5];nlinarith
 calc
   ∫t in (0:G)..R,‖Al (fun n=>(cN n:Z)) G4 t‖ ^2
     <=C2*(R+(G4:G))* ∑n∈Icc 1 G4,‖(cN n:Z)‖ ^2:=
       O5 R G4 (fun n=>(cN n:Z)) (by linarith) D4
   _<=C2*(13*(X:G)*(L.Q D:G))*((4/(X:G))*((k+1:ℕ):G)^k):=
       b1 (Ou xw N9.le) oo
         (e6 fun _ _=>a8 _) (by positivity)
   _=52*C2*(L.Q D:G)*((k+1:ℕ):G)^k:=by field_simp[D7.ne'];ring
def EG {X h:ℕ} {l V Y C3 C R C2:G} (L:AC X l V) (N9:0< C2) (O5: ∀(Oy:G) (N:ℕ) (a:ℕ->Z),0< Oy->1<=N-> ∫t in (0:G)..Oy,‖Al a N t‖ ^2<= C2*(Oy+(N:G))* ∑n∈Icc 1 N,‖a n‖ ^2) (Ja:0< l) (Jb:l< 1/4) (Je:V< 1/20) (G5:16<=(X:G)^(l/4)) (Jg:1<=C) (hT:C<=R) (K3:R<=(X:G)) (hB:L.BW h Y C3) (j:B L.J) (hj:0< j.1): ∫t in Aw L C R j, ‖∑v∈AL L j,AQ L j v t*AS L j v t‖ ^2<= 52*C2*(Y/(2:G)^(j.1+1)):=by
 let D:B L.J:= ⟨j.1-1,Gx (HF _ _) j.isLt⟩;have J2:D< j:=by change j.1-1< j.1;omega
 let S:=Aw L C R j;have H6:S⊆OT C R:=fun _ ht=>ht.1
 let K9:ℕ->ℕ->ℕ:=fun v w=>
  ⌊log (AM L j v)/log (AM L D w)⌋₊ +1
 have Mx:0< L.α j-L.α D:=sub_pos.mpr (L.Ll D j J2);have hαj'_pos:0< L.α D:=L.KB D;have h2αj'_le1:2*L.α D<=1:=by linarith[L.KN D]
 have al: ∀t∈S,
    ‖∑v∈AL L j,AQ L j v t*AS L j v t‖ ^2<=
      ((AL L j).card:G)*
        ∑v∈AL L j,∑w∈AL L D,
          (AM L j v)^(-(2*L.α j))*
            (AM L D w)^(2*(K9 v w:G)*L.α D)*
            ‖AS L j v t*(AQ L D w t)^(K9 v w)‖ ^2:=by
  intro t ht;have J1:BU L j t:=ht.2.1;have Y8: ¬BU L D t:=ht.2.2 D J2;unfold BU at Y8;push Not at Y8;obtain ⟨Ju,Lk,fD⟩ :=Y8
  have Jq:(0:G)< AM L D Ju:=by
    have:(4:G)<=(L.P D:G):=by exact_mod_cast L.Ab D
    linarith[(BP L D Lk).1]
  have oa:1<(AM L D Ju)^(L.α D)* ‖AQ L D Ju t‖ :=by have I5:0<(AM L D Ju)^(L.α D):=a9 Jq _;have F5:=s6 fD I5;rw[<- c2 Jq,x8,u0] at F5;exact F5
  have dH: ∀v∈AL L j,
      (1:G)<=∑w∈AL L D,
        (AM L D w)^(2*(K9 v w:G)*L.α D)*
          ‖(AQ L D w t)^(K9 v w)‖ ^2:=by
    intro v _
    have O4:(1:G)<=((AM L D Ju)^(L.α D)* ‖AQ L D Ju t‖)^(2*K9 v Ju):=
      OG oa.le
    have H4:
        ((AM L D Ju)^(L.α D)* ‖AQ L D Ju t‖)^(2*K9 v Ju)=
          (AM L D Ju)^(2*(K9 v Ju:G)*L.α D)*
            ‖(AQ L D Ju t)^(K9 v Ju)‖ ^2:=by
      rw[m8,<-b8,<-c7 Jq.le,w9,<-y9];congr 1
      · congr 1;push_cast;ring
      · rw[f3]
    rw[H4] at O4
    refine O4.trans (o8
      (f:=fun w=>(AM L D w)^(2*(K9 v w:G)*L.α D)*
        ‖(AQ L D w t)^(K9 v w)‖ ^2) (fun w hw=>?_) Lk)
    have J7:(0:G)< AM L D w:=by
      have:(4:G)<=(L.P D:G):=by exact_mod_cast L.Ab D
      linarith[(BP L D hw).1]
    exact i4 (j7 J7.le _) (a8 _)
  have xn: ‖∑v∈AL L j,AQ L j v t*AS L j v t‖ <=
      ∑v∈AL L j,‖AQ L j v t‖ * ‖AS L j v t‖ :=
    (f0 _ _).trans_eq (a0 rfl fun _ _=>d0 _ _)
  have xm:(∑v∈AL L j,‖AQ L j v t‖ * ‖AS L j v t‖)^2<=
      ((AL L j).card:G)*
        ∑v∈AL L j,(‖AQ L j v t‖ * ‖AS L j v t‖)^2:=by
    simpa using x9 (s:=AL L j)
      (f:=fun v=>‖AQ L j v t‖ * ‖AS L j v t‖)
  calc
    ‖∑v∈AL L j,AQ L j v t*AS L j v t‖ ^2
      <=((AL L j).card:G)*
          ∑v∈AL L j,(‖AQ L j v t‖ * ‖AS L j v t‖)^2:=
        (OH (d2 _) xn 2).trans xm
    _<=((AL L j).card:G)*
          ∑v∈AL L j,∑w∈AL L D,
            (AM L j v)^(-(2*L.α j))*
              (AM L D w)^(2*(K9 v w:G)*L.α D)*
              ‖AS L j v t*(AQ L D w t)^(K9 v w)‖ ^2:=by
        refine Ou (a2 fun v hv=>?_) (Gk _)
        have D0:(0:G)< AM L j v:=by
          have:(4:G)<=(L.P j:G):=by exact_mod_cast L.Ab j
          linarith[(BP L j hv).1]
        have sw: ‖AQ L j v t‖ ^2<=(AM L j v)^(-(2*L.α j)):=by
          calc
            ‖AQ L j v t‖ ^2
              <=((AM L j v)^(-(L.α j)))^2:=
                OH (d2 _) (J1 v hv) 2
            _=(AM L j v)^(-(2*L.α j)):=by rw[<- b8,<-c7 D0.le];congr 1;push_cast;ring
        calc
          (‖AQ L j v t‖ * ‖AS L j v t‖)^2
            = ‖AQ L j v t‖ ^2* ‖AS L j v t‖ ^2:=m8 _ _ _
          _<=(AM L j v)^(-(2*L.α j))* ‖AS L j v t‖ ^2:=
              Om sw (a8 _)
          _=(AM L j v)^(-(2*L.α j))* ‖AS L j v t‖ ^2*1:=(e3 _).symm
          _<=(AM L j v)^(-(2*L.α j))* ‖AS L j v t‖ ^2*
                ∑w∈AL L D,
                  (AM L D w)^(2*(K9 v w:G)*L.α D)*
                    ‖(AQ L D w t)^(K9 v w)‖ ^2:=
              Ou (dH v hv) (by positivity)
          _= ∑w∈AL L D,
                (AM L j v)^(-(2*L.α j))*
                  (AM L D w)^(2*(K9 v w:G)*L.α D)*
                  ‖AS L j v t*(AQ L D w t)^(K9 v w)‖ ^2:=by rw[b5];refine a0 rfl fun w _=>?_;rw[d0,m8];ring
 have iY:Nj (fun t=>
    ‖∑v∈AL L j,AQ L j v t*AS L j v t‖ ^2):=by
  have aI:Nj (fun t=>∑v∈AL L j,AQ L j v t*AS L j v t):=
    c8 _ fun v _=>(CP L j v).mul (CN L j v)
  exact (aI.norm).pow 2
 have P7: ∀v w:ℕ,Nj (fun t=>
    ‖AS L j v t*(AQ L D w t)^(K9 v w)‖ ^2):=fun v w=>
  (((CN L j v).mul ((CP L D w).pow _)).norm).pow 2
 have iX:Nj (fun t=>
    ((AL L j).card:G)*
      ∑v∈AL L j,∑w∈AL L D,
        (AM L j v)^(-(2*L.α j))*
          (AM L D w)^(2*(K9 v w:G)*L.α D)*
          ‖AS L j v t*(AQ L D w t)^(K9 v w)‖ ^2):=
  e8.mul (c8 _ fun v _=>c8 _ fun w _=>
    e8.mul (P7 v w))
 have M1:
    ∫t in S,‖∑v∈AL L j,AQ L j v t*AS L j v t‖ ^2<=
      ((AL L j).card:G)*
        ∑v∈AL L j,∑w∈AL L D,
          (AM L j v)^(-(2*L.α j))*
            (AM L D w)^(2*(K9 v w:G)*L.α D)*
            ∫t in S,‖AS L j v t*(AQ L D w t)^(K9 v w)‖ ^2:=by
  have O:=e4
    ((iY.integrableOn_Icc (μ:=volume)).mono_set H6)
    ((iX.integrableOn_Icc (μ:=volume)).mono_set H6)
    (CO L C R j) al
  have o:
      ∫t in S,((AL L j).card:G)*
          ∑v∈AL L j,∑w∈AL L D,
            (AM L j v)^(-(2*L.α j))*
              (AM L D w)^(2*(K9 v w:G)*L.α D)*
              ‖AS L j v t*(AQ L D w t)^(K9 v w)‖ ^2=
        ((AL L j).card:G)*
          ∑v∈AL L j,∑w∈AL L D,
            (AM L j v)^(-(2*L.α j))*
              (AM L D w)^(2*(K9 v w:G)*L.α D)*
              ∫t in S,‖AS L j v t*(AQ L D w t)^(K9 v w)‖ ^2:=by
    rw[d9];congr 1
    have rC: ∀v w:ℕ,
        OJ
          (fun t=>(AM L j v)^(-(2*L.α j))*
            (AM L D w)^(2*(K9 v w:G)*L.α D)*
            ‖AS L j v t*(AQ L D w t)^(K9 v w)‖ ^2)
          S volume:=fun v w=>
      ((P7 v w).const_mul _).integrableOn_Icc.mono_set H6
    have rD: ∀v:ℕ,
        OJ
          (fun t=>∑w∈AL L D,
            (AM L j v)^(-(2*L.α j))*
              (AM L D w)^(2*(K9 v w:G)*L.α D)*
              ‖AS L j v t*(AQ L D w t)^(K9 v w)‖ ^2)
          S volume:=fun v=>
      (c8 _ fun w _=>(P7 v w).const_mul _).integrableOn_Icc.mono_set H6
    rw[r4 _ fun v _=>rD v];refine a0 rfl fun v _=>?_;rw[r4 _ fun w _=>rC v w];refine a0 rfl fun w _=>d9 _ _
  linarith
 have jQ: ∀v∈AL L j,∀w∈AL L D,
    (AM L j v)^(-(2*L.α j))*
      (AM L D w)^(2*(K9 v w:G)*L.α D)*
      ∫t in S,‖AS L j v t*(AQ L D w t)^(K9 v w)‖ ^2<=
    52*C2*
      (((L.AK j hj+1:ℕ):G)*(L.Q D:G)^2*
        (L.P j:G)^(-(L.α j-L.α D))):=by
  intro v hv w hw;set qv:G:=AM L j v;set qw:G:=AM L D w;set k:ℕ:=K9 v w;obtain ⟨R8,cA⟩ :=BP L j hv;obtain ⟨N5,cz⟩ :=BP L D hw
  have X2:(0:G)<(L.P j:G):=by
    exact_mod_cast (show 0< L.P j by have:=L.Ab j;omega)
  have X3:(0:G)<(L.P D:G):=by
    exact_mod_cast (show 0< L.P D by have:=L.Ab D;omega)
  have hQj'_ge1:(1:G)<=(L.Q D:G):=by
    have:=L.Ab D;have:=L.CE D;exact_mod_cast (show 1<=L.Q D by omega)
  have D0:(0:G)< qv:=a1 X2 R8;have J7:(0:G)< qw:=a1 X3 N5
  have E4:0< log qw:=
    a1 (by linarith[Bl L D]) (a7 X3 N5)
  have gq: ∫t in S,‖AS L j v t*(AQ L D w t)^k‖ ^2<=
      52*C2*(L.Q D:G)*((k+1:ℕ):G)^k:=
    (Cd Jg hT H6 (P7 v w)
      (fun _=>a8 _)).trans
      (EH L N9 O5 Ja Jb G5 Jg hT K3 hB j hj hv hw)
  have O9:qw^k<=qv*(L.Q D:G):=by
    have am:(⌊log qv/log qw⌋₊ :G)<=log qv/log qw:=
      Gm (by
        have:0< log qv:=a1 (by linarith[Bl L j])
          (a7 X2 R8)
        positivity)
    have M9:(⌊log qv/log qw⌋₊ :G)*log qw<=log qv:=
      (OD E4).mp am
    rw[<- f4] at M9
    have J9:qw^ ⌊log qv/log qw⌋₊ <=qv:=
      (r3 (j9 J7 _) D0).mp M9
    calc
      qw^k=qw^ ⌊log qv/log qw⌋₊ *qw:=by dsimp only[k,K9];rw[k9]
      _<=qv*(L.Q D:G):=b1 J9 cz J7.le D0.le
  have aN:qw^(2*(k:G)*L.α D)<=qv^(2*L.α D)*(L.Q D:G):=by
    calc
      qw^(2*(k:G)*L.α D)
        =(qw^k)^(2*L.α D):=by rw[<- b8,<-c7 J7.le];congr 1;ring
      _<=(qv*(L.Q D:G))^(2*L.α D):=
          e5 (pow_nonneg J7.le k) O9 (by positivity)
      _=qv^(2*L.α D)*(L.Q D:G)^(2*L.α D):=
          p1 D0.le (by positivity)
      _<=qv^(2*L.α D)*(L.Q D:G)^(1:G):=by gcongr
      _=qv^(2*L.α D)*(L.Q D:G):=by rw[c6]
  have aY:k<=L.AK j hj:=by
    dsimp only[k,K9,AC.AK]
    have I6:log qv/log qw<=log (L.Q j:G)/log (L.P D:G):=
      Nz (by linarith[CU L j])
        (a7 D0 cA)
        (by linarith[Bl L D]) (a7 X3 N5)
    exact Hf (Nat.floor_mono I6) 1
  have iB:((k+1:ℕ):G)^k<=
      ((L.AK j hj+1:ℕ):G)*qv^(L.α j-L.α D):=by
    have N0:(0:G)<((k+1:ℕ):G):=by positivity
    have kZ:((k+1:ℕ):G)^k=
        ((k+1:ℕ):G)*((k+1:ℕ):G)^ ⌊log qv/log qw⌋₊ :=by dsimp only[k,K9];rw[pow_succ']
    rw[kZ];have qk:((k+1:ℕ):G)<=((L.AK j hj+1:ℕ):G):=by exact_mod_cast Hf aY 1
    have uK:((k+1:ℕ):G)^ ⌊log qv/log qw⌋₊ <=qv^(L.α j-L.α D):=by
      have D3:log (((k+1:ℕ):G)^ ⌊log qv/log qw⌋₊)<=
          log (qv^(L.α j-L.α D)):=by
        rw[f4,k6 D0]
        have am:(⌊log qv/log qw⌋₊ :G)<=log qv/log qw:=
          Gm (by
            have:0< log qv:=a1 (by linarith[Bl L j])
              (a7 X2 R8)
            positivity)
        have rr:log ((k+1:ℕ):G)<=(L.α j-L.α D)*log qw:=by
          calc
            log ((k+1:ℕ):G)<=log ((L.AK j hj+1:ℕ):G):=
              a7 N0 qk
            _<=(L.α j-L.α D)*log (L.P D:G):=hB.cu j hj
            _<=(L.α j-L.α D)*log qw:=
              Ou (a7 X3 N5) Mx.le
        calc
          (⌊log qv/log qw⌋₊ :G)*log ((k+1:ℕ):G)
            <=(log qv/log qw)*((L.α j-L.α D)*log qw):=
              b1 am rr (d3 (by exact_mod_cast (show 1<=k+1 by omega)))
                (by
                  have:0< log qv:=a1 (by linarith[Bl L j])
                    (a7 X2 R8)
                  positivity)
          _=(L.α j-L.α D)*log qv:=by field_simp[E4.ne']
      exact (r3 (j9 N0 _) (a9 D0 _)).mp D3
    exact b1 qk uK (by positivity) (by positivity)
  have kl:
      qv^(-(2*L.α j))*qv^(2*L.α D)*qv^(L.α j-L.α D)=
        qv^(-(L.α j-L.α D)):=by rw[<- c2 D0,<-c2 D0];congr 1;ring
  have hqv_to_Pj:qv^(-(L.α j-L.α D))<=(L.P j:G)^(-(L.α j-L.α D)):=
    f8 X2 R8 (by linarith)
  calc
    qv^(-(2*L.α j))*qw^(2*(k:G)*L.α D)*
        ∫t in S,‖AS L j v t*(AQ L D w t)^k‖ ^2
      <=qv^(-(2*L.α j))*(qv^(2*L.α D)*(L.Q D:G))*
          (52*C2*(L.Q D:G)*(((L.AK j hj+1:ℕ):G)*qv^(L.α j-L.α D))):=by
        refine b1
          (Ou aN (j7 D0.le _))
          (gq.trans (Ou iB (by positivity)))
          (A7 (CO L C R j) fun _ _=>a8 _)
          (by positivity)
    _=52*C2*(((L.AK j hj+1:ℕ):G)*(L.Q D:G)^2*
          (qv^(-(2*L.α j))*qv^(2*L.α D)*qv^(L.α j-L.α D))):=by ring
    _=52*C2*(((L.AK j hj+1:ℕ):G)*(L.Q D:G)^2*
          qv^(-(L.α j-L.α D))):=by rw[kl]
    _<=52*C2*(((L.AK j hj+1:ℕ):G)*(L.Q D:G)^2*
          (L.P j:G)^(-(L.α j-L.α D))):=by gcongr
 have oR:=CT L j;have hcard_j':=CT L D
 calc
   ∫t in S,‖∑v∈AL L j,AQ L j v t*AS L j v t‖ ^2
     <=((AL L j).card:G)*
         ∑v∈AL L j,∑w∈AL L D,
           (AM L j v)^(-(2*L.α j))*
             (AM L D w)^(2*(K9 v w:G)*L.α D)*
             ∫t in S,‖AS L j v t*(AQ L D w t)^(K9 v w)‖ ^2:=M1
   _<=((AL L j).card:G)*
         ∑_v∈AL L j,∑_w∈AL L D,
           52*C2*(((L.AK j hj+1:ℕ):G)*(L.Q D:G)^2*
             (L.P j:G)^(-(L.α j-L.α D))):=by
       exact Ou
         (a2 fun v hv=>a2 fun w hw=>jQ v hv w hw)
         (Gk _)
   _=52*C2*((((AL L j).card:G)^2*((AL L D).card:G))*
         ((L.AK j hj+1:ℕ):G)*(L.Q D:G)^2*
         (L.P j:G)^(-(L.α j-L.α D))):=by simp only[e2,c5];ring
   _<=52*C2*(((L.AP j)^2*(L.AP D))*
         ((L.AK j hj+1:ℕ):G)*(L.Q D:G)^2*
         (L.P j:G)^(-(L.α j-L.α D))):=by
       have hsq:((AL L j).card:G)^2<=(L.AP j)^2:=
         OH (Gk _) oR 2
       gcongr
   _<=52*C2*(Y/(2:G)^(j.1+1)):=by
       exact Ou (hB.cv j hj) (by positivity)
def EF (J:ℕ): ∑j:B J,(1:G)/(2:G)^(j.1+1)<=1:=by
 have O: ∑j:B J,(1:G)/(2:G)^(j.1+1)=
    ∑k∈range J,(1/2:G)*((1/2:G)^k):=by rw[Iu (fun k=>(1:G)/(2:G)^(k+1))];refine a0 rfl fun k _=>?_;rw[pow_succ',one_div_pow];ring
 rw[O,<-b5,geom_sum_eq (by norm_num:(1/2:G)≠1)]
 have hpow_nn:(0:G)<=(1/2:G)^J:=by positivity
 have bN:(1/2:G)*(((1/2:G)^J-1)/(1/2-1))=1-(1/2:G)^J:=by ring
 linarith
theorem EE: ∃gU:G,0< gU/\ ∀{l V Y C3:G} {h X:ℕ} {C R:G} (L:AC X l V), 0< l->l< 1/4->0< V->V< 1/20-> 0< Y->Y< 1/4->1<=C3-> 1<=C->C<=R->R<=(X:G)-> R*(L.Q L.y:G)<=(X:G)-> 16<=(X:G)^(l/4)-> L.BW h Y C3-> ∫t in C..R,‖AN (AU L) X t‖ ^2<= gU*Y+ ∫t in Bh L C R,‖AN (AU L) X t‖ ^2:=by
 obtain ⟨C2,N9,O5⟩ :=FM;refine ⟨7060*C2,by positivity,?_⟩
 intro l V Y C3 h X C R L Ja Jb _ Je JY _ _ Jg hT K3 mt G5 hB
 have oO:Nj (fun t=>‖AN (AU L) X t‖ ^2):=by
  have O:Nj (AN (AU L) X):=by unfold AN;refine c8 _ fun _ _=>?_;refine e8.mul (Complex.continuous_exp.comp ?_);exact ((Complex.continuous_ofReal.neg.mul e8).mul e8)
  exact (O.norm).pow 2
 rw[EV L hT oO]
 have cx: ∀j:B L.J,
    ∫t in Aw L C R j,‖AN (AU L) X t‖ ^2<=
      6916*C2*(1/(L.H j:G)+1/(L.P j:G))+
        (if j.1=0 then 40*C2*Y else 104*C2*(Y/(2:G)^(j.1+1))):=by
  intro j;let A:G->Z:=fun t=>∑v∈AL L j,AQ L j v t*AS L j v t;let Ow:G->Z:=fun t=>AN (AU L) X t-A t
  have oP:Nj A:=
    c8 _ fun v _=>(CP L j v).mul (CN L j v)
  have hcont_F':Nj (AN (AU L) X):=by unfold AN;refine c8 _ fun _ _=>?_;refine e8.mul (Complex.continuous_exp.comp ?_);exact ((Complex.continuous_ofReal.neg.mul e8).mul e8)
  have hcont_E:Nj Ow:=hcont_F'.sub oP;have H6:Aw L C R j⊆OT C R:=fun _ ht=>ht.1
  have cm: ∀t:G,‖AN (AU L) X t‖ ^2<=2* ‖Ow t‖ ^2+2* ‖A t‖ ^2:=by
    intro t
    have O: ‖AN (AU L) X t‖ <=‖Ow t‖ + ‖A t‖ :=by
      have:AN (AU L) X t=Ow t+A t:=by dsimp only[Ow];ring
      rw[this];exact g9 _ _
    have o: ‖AN (AU L) X t‖ ^2<=(‖Ow t‖ + ‖A t‖)^2:=
      OH (d2 _) O 2
    nlinarith[a8 (‖Ow t‖ - ‖A t‖)]
  have hsplit_int:
      ∫t in Aw L C R j,‖AN (AU L) X t‖ ^2<=
        2*(∫t in Aw L C R j,‖Ow t‖ ^2)+
          2*(∫t in Aw L C R j,‖A t‖ ^2):=by
    have hintE:OJ (fun t=>‖Ow t‖ ^2) (Aw L C R j) volume:=
      ((hcont_E.norm).pow 2).integrableOn_Icc.mono_set H6
    have hintA:OJ (fun t=>‖A t‖ ^2) (Aw L C R j) volume:=
      ((oP.norm).pow 2).integrableOn_Icc.mono_set H6
    have K5:=e4
      (oO.integrableOn_Icc.mono_set H6)
      ((hintE.const_mul 2).add (hintA.const_mul 2))
      (CO L C R j) (fun t _=>cm t)
    simp only[Pi.add_apply] at K5
    rw[z4 (hintE.const_mul 2) (hintA.const_mul 2),
      d9,d9] at K5
    exact K5
  have uO:=EK L N9 O5 Ja Jb G5 Jg hT K3 j;by_cases eE:j.1=0
  · rw[f2 eE]
    have lf:j=L.y:=Hm eE
    subst lf
    have kE:=EI L N9 O5 Ja Jb G5 Jg hT mt hB
    linarith
  · rw[d8 eE]
    have cJ:0< j.1:=HM eE
    have kE:=EG L N9 O5 Ja Jb Je G5 Jg hT K3 hB j cJ
    linarith
 have hsum_bound:
    ∑j:B L.J,∫t in Aw L C R j,‖AN (AU L) X t‖ ^2<=7060*C2*Y:=by
  have O:
      ∑j:B L.J,∫t in Aw L C R j,‖AN (AU L) X t‖ ^2<=
        (∑j:B L.J,6916*C2*(1/(L.H j:G)+1/(L.P j:G)))+
        (∑j:B L.J,if j.1=0 then 40*C2*Y else 104*C2*(Y/(2:G)^(j.1+1))):=by rw[<- d1];exact a2 fun j _=>cx j
  have eb:
      ∑j:B L.J,6916*C2*(1/(L.H j:G)+1/(L.P j:G))<=6916*C2*Y:=by
    rw[<- b5];exact Ou hB.ew (by positivity)
  have hmain_sum:
      (∑j:B L.J,if j.1=0 then 40*C2*Y else 104*C2*(Y/(2:G)^(j.1+1)))<=
        144*C2*Y:=by
    have rf: ∀j:B L.J,
        (if j.1=0 then 40*C2*Y else 104*C2*(Y/(2:G)^(j.1+1)))<=
          (if j=L.y then 40*C2*Y else 0)+
            104*C2*Y*((1:G)/(2:G)^(j.1+1)):=by
      intro j;by_cases eE:j.1=0
      · have L9:j=L.y:=Hm eE
        rw[f2 eE,f2 L9]
        have:0<=104*C2*Y*((1:G)/(2:G)^(j.1+1)):=by positivity
        linarith
      · have wY:j≠L.y:=fun h=>eE (l9 Fin.val h)
        rw[d8 eE,d8 wY,s1]
        ring_nf
        rfl
    calc
      ∑j:B L.J,(if j.1=0 then 40*C2*Y else 104*C2*(Y/(2:G)^(j.1+1)))
        <=(∑j:B L.J,if j=L.y then 40*C2*Y else 0)+
            ∑j:B L.J,104*C2*Y*((1:G)/(2:G)^(j.1+1)):=by rw[<- d1];exact a2 fun j _=>rf j
      _=40*C2*Y+(104*C2*Y)* ∑j:B L.J,(1:G)/(2:G)^(j.1+1):=by rw[A2 univ L.y,f2 (m4 _),<-b5]
      _<=40*C2*Y+(104*C2*Y)*1:=by gcongr;exact EF L.J
      _=144*C2*Y:=by ring
  linarith
 linarith
def ED {X h:ℕ} {l V Y C3 C R H3:G}
  (L:AC X l V)
  (gS:0< H3)
  (lG: ∀(Oy:G) (N:ℕ) (a:ℕ->Z) (W:OQ G),
    1<=Oy->1<=N->BM W->(∀t∈W,|t| <=Oy)->
    ∑t∈W,‖Al a N t‖ ^2<=
      H3*(Oy+(N:G))*(1+(log (N:G))^2)* ∑n∈Icc 1 N,‖a n‖ ^2)
  (JZ:0< V) (Je:V< 1/20)
  (G5:16<=X)
  (Jg:1<=C) (hT:C<=R) (K3:R<=(X:G))
  (hB:L.BW h Y C3)
  {W:OQ G} (hW:BM W) (wg: ∀t∈W,t∈Bh L C R)
  {w:ℕ} (hw:w∈AL L L.Ax):
  let kw:ℕ:= ⌈log (X:G)/log (AM L L.Ax w)⌉₊
  ∑t∈W,‖(AQ L L.Ax w t)^kw‖ ^2<=
    40*H3*(L.Q L.Ax:G)*(log (X:G))^2*((kw+1:ℕ):G)^kw:=by
 intro kw;let E:=L.Ax;set qw:G:=AM L E w;obtain ⟨Z8,eU⟩ :=BP L E hw;have D7:(0:G)<(X:G):=by exact_mod_cast (show 0< X by omega)
 have av:(16:G)<=(X:G):=by exact_mod_cast G5
 have pp:(4:G)<=(L.P E:G):=by exact_mod_cast L.Ab E
 have nN:(4:G)<=qw:=pp.trans Z8;have J7:(0:G)< qw:=by linarith
 have hlog_PL_gt1:1< log (L.P E:G):=Bl L E
 have dN:1< log qw:=
  hlog_PL_gt1.trans_le (a7 (by linarith) Z8)
 have E4:0< log qw:=by linarith
 have hlog_X_gt1:1< log (X:G):=by
  have he:exp 1<(X:G):=by linarith[i2]
  have:=x2 (f5 1) he;rwa[j5] at this
 have op:1<=kw:=by
  have I5:0< log (X:G)/log qw:=l2 (by linarith) E4
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr I5).ne'
 have R3:kw<=L.Av:=by
  dsimp only[kw,AC.Av];refine Nat.ceil_mono ?_;exact a5 (by linarith) (by linarith) (a7 (by linarith) Z8)
 have kY:kw<=L.H E:=R3.trans hB.qG;have jh:(X:G)<=qw^kw:=by have hle:log (X:G)/log qw<=(kw:G):=HS _;have M9:log (X:G)<=(kw:G)*log qw:=(OA E4).mp hle;rw[<- f4] at M9;exact (r3 D7 (j9 J7 kw)).mp M9
 have O9:qw^kw<=(X:G)*(L.Q E:G):=by
  have cF:((kw-1:ℕ):G)< log (X:G)/log qw:=by by_contra hge;push Not at hge;have qo:kw<=kw-1:=Nat.ceil_le.mpr hge;omega
  have M8:((kw-1:ℕ):G)*log qw< log (X:G):=
    (OE E4).mp cF
  rw[<- f4] at M8
  have J9:qw^(kw-1)<=(X:G):=
    ((o0 (j9 J7 _) D7).mp M8).le
  calc
    qw^kw=qw^(kw-1)*qw:=by
      conv_lhs=>rw[show kw=(kw-1)+1 by omega,k9]
    _<=(X:G)*(L.Q E:G):=b1 J9 eU J7.le D7.le
 set S:OQ ℕ:=BG L E w;set Sk:OQ (B kw->ℕ):=Og fun _:B kw=>S
 have ea:exp ((kw:G)/(L.H E:G))< 3:=by
  have T9:(0:G)<(L.H E:G):=by exact_mod_cast L.Ah E
  have iA:(kw:G)/(L.H E:G)<=1:=(i6 T9).mpr (by exact_mod_cast kY)
  have:=exp_le_exp.mpr iA;linarith[i2]
 let D9:ℕ:=3*X*L.Q E;have gH:1<=L.Q E:=by have:=L.Ab E;have:=L.CE E;omega
 have D4:1<=D9:=Hd (Hd (by omega) (by omega)) gH
 have P1: ∀p∈Sk,
    (X:G)<=((∏i:B kw,p i:ℕ):G)/\
    ∏i:B kw,p i∈Icc 1 D9:=by
  intro p F;have dD: ∀i:B kw,p i∈S:=fun i=>Fintype.mem_piFinset.mp F i
  have dP:(X:G)<=((∏i:B kw,p i:ℕ):G):=by
    calc
      (X:G)<=qw^kw:=jh
      _= ∏_i:B kw,qw:=by rw[u6,w0,Hi]
      _<=∏i:B kw,(p i:G):=
        p5 (fun _ _=>J7.le) fun i _=>(BJ L E (dD i)).2.2.2.1
      _=((∏i:B kw,p i:ℕ):G):=by rw[IA]
  have fi:((∏i:B kw,p i:ℕ):G)<=(D9:G):=by
    rw[IA]
    calc
      ∏i:B kw,(p i:G)
        <=∏_i:B kw,(qw*exp (1/(L.H E:G))):=
          p5 (fun i _=>by positivity) fun i _=>
            (BJ L E (dD i)).2.2.2.2.le
      _=qw^kw*exp ((kw:G)/(L.H E:G)):=by rw[u6,w0,Hi,m8,<-t8];congr 2;ring
      _<=((X:G)*(L.Q E:G))*3:=
          b1 O9 ea.le (f5 _).le (by positivity)
      _=(D9:G):=by dsimp only[D9];push_cast;ring
  have nw:1<=∏i:B kw,p i:=
    one_le_prod fun i _=>(BJ L E (dD i)).1.pos
  exact ⟨dP,d5.mpr ⟨nw,by exact_mod_cast fi⟩⟩
 let aw:ℕ->Z:=fun n=>
  ((∑p∈Sk.filter (fun p=>∏i:B kw,p i=n), (1:G)/(n:G):G):Z)
 have mz: ∀t:G,(AQ L E w t)^kw=Al aw D9 t:=by intro t;rw[DB L E w kw t];rw[<- r9 (fun p F=>(P1 p F).2)];unfold Al;refine a0 rfl fun n _=>?_;dsimp only[aw];rw[IG,n8];refine a0 rfl fun p F=>?_;have G0:(∏i:B kw,p i)=n:=(a3.mp F).2;rw[G0]
 change ∑t∈W,‖(AQ L E w t)^kw‖ ^2<=_;simp_rw[mz]
 have sn: ∀t∈W,|t| <=R:=fun t ht=>by
  have xJ:=(wg t ht).1;rw[c1 (by linarith[xJ.1])]
  exact xJ.2
 have iT:=lG R D9 aw W (by linarith) D4 hW sn
 have oo: ∑n∈Icc 1 D9,‖aw n‖ ^2<=((kw+1:ℕ):G)^kw/(X:G):=by
  have H4:
      ∑n∈Icc 1 D9,‖aw n‖ ^2=
        ∑p∈Sk,∑q∈Sk,∑n∈Icc 1 D9,
          if (∏i:B kw,p i=n)/\(∏i:B kw,q i=n) then (1:G)/((n:G)^2) else 0:=by
    calc
      ∑n∈Icc 1 D9,‖aw n‖ ^2
        = ∑n∈Icc 1 D9,
            (∑p∈Sk.filter (fun p=>∏i:B kw,p i=n), (1:G)/(n:G))^2:=by refine a0 rfl fun n _=>?_;dsimp only[aw];rw[Gl,c4,o5]
      _= ∑n∈Icc 1 D9,∑p∈Sk,∑q∈Sk,
            if (∏i:B kw,p i=n)/\(∏i:B kw,q i=n) then (1:G)/((n:G)^2) else 0:=by
          refine a0 rfl fun n _=>?_;rw[sq,t2,e7];refine a0 rfl fun p _=>?_;by_cases F: ∏i:B kw,p i=n
          · rw[f2 F,e7]
            refine a0 rfl fun q _=>?_
            by_cases hq: ∏i:B kw,q i=n<;> simp[F,hq,sq]
          · rw[d8 F]
            symm
            refine n4 fun q _=>by simp[F]
      _= ∑p∈Sk,∑n∈Icc 1 D9,∑q∈Sk,
            if (∏i:B kw,p i=n)/\(∏i:B kw,q i=n) then (1:G)/((n:G)^2) else 0:=
          g7
      _= ∑p∈Sk,∑q∈Sk,∑n∈Icc 1 D9,
            if (∏i:B kw,p i=n)/\(∏i:B kw,q i=n) then (1:G)/((n:G)^2) else 0:=
          a0 rfl fun _ _=>g7
  rw[H4]
  have dF: ∀p∈Sk,∀q∈Sk,
      (∑n∈Icc 1 D9,
        if (∏i:B kw,p i=n)/\(∏i:B kw,q i=n) then (1:G)/((n:G)^2) else 0)<=
      (1/(X:G))*((1:G)/(Ob (∏i:B kw,p i) (∏i:B kw,q i):G)):=by
    intro p F q hq;set Jh:ℕ:= ∏i:B kw,p i;set Jx:ℕ:= ∏i:B kw,q i;by_cases G0:Jh=Jx
    · simp only[Ob];rw[G0,Nat.lcm_self]
      have MN:Jx∈Icc 1 D9:=(P1 q hq).2
      have LO:(X:G)<=(Jx:G):=(P1 q hq).1
      have MV:
          (∑n∈Icc 1 D9,if Jx=n/\Jx=n then (1:G)/((n:G)^2) else 0)=
            (1:G)/((Jx:G)^2):=by
        have R7: ∀n,(Jx=n/\Jx=n)↔n=Jx:=fun n=>by tauto
        simp_rw[R7];rw[A2 (Icc 1 D9) Jx,f2 MN]
      rw[MV]
      have hd₂_pos:(0:G)<(Jx:G):=a1 D7 LO
      calc
        (1:G)/((Jx:G)^2)=(1/(Jx:G))*(1/(Jx:G)):=by ring
        _<=(1/(X:G))*(1/(Jx:G)):=
          Om (b0 D7 LO) (by positivity)
    · have jC:
          ∑n∈Icc 1 D9,
            (if Jh=n/\Jx=n then (1:G)/((n:G)^2) else 0)=0:=by refine n4 fun n _=>?_;rw[d8];rintro ⟨rfl,o⟩;exact G0 o.symm
      rw[jC]
      positivity
  calc
    ∑p∈Sk,∑q∈Sk,∑n∈Icc 1 D9,
        (if (∏i:B kw,p i=n)/\(∏i:B kw,q i=n) then (1:G)/((n:G)^2) else 0)
      <=∑p∈Sk,∑q∈Sk,
          (1/(X:G))*((1:G)/(Ob (∏i:B kw,p i) (∏i:B kw,q i):G)):=
        a2 fun p F=>a2 fun q hq=>dF p F q hq
    _=(1/(X:G))* ∑p∈Sk,∑q∈Sk,
          (1:G)/(Ob (∏i:B kw,p i) (∏i:B kw,q i):G):=by
        rw[b5];refine a0 rfl fun _ _=>by rw[b5]
    _<=(1/(X:G))*((kw+1:ℕ):G)^kw:=by
        refine Ou ?_ (by positivity)
        exact DC kw S
          (fun Oo hr=>(a3.mp hr).2.1)
          (DH L E w)
    _=((kw+1:ℕ):G)^kw/(X:G):=by ring
 have mC:(L.Q E:G)<=(X:G):=by
  calc
    (L.Q E:G)<=(X:G)^(V/4):=hB.fC
    _<=(X:G)^(1:G):=Ok (by linarith) (by linarith)
    _=(X:G):=c6 _
 have xw:R+(D9:G)<=4*(X:G)*(L.Q E:G):=by
  have hQL1:(1:G)<=(L.Q E:G):=by exact_mod_cast gH
  have X5:(D9:G)=3*(X:G)*(L.Q E:G):=by dsimp only[D9];push_cast;ring
  rw[X5];nlinarith
 have up:1+(log (D9:G))^2<=10*(log (X:G))^2:=by
  have mI:(D9:G)<=(X:G)^3:=by
    have X5:(D9:G)=3*(X:G)*(L.Q E:G):=by dsimp only[D9];push_cast;ring
    rw[X5]
    have O:3*(X:G)*(L.Q E:G)<=3*(X:G)*(X:G):=
      Ou mC (by positivity)
    have o:3*(X:G)*(X:G)<=(X:G)^3:=by nlinarith
    linarith
  have D3:log (D9:G)<=3*log (X:G):=by
    calc
      log (D9:G)<=log ((X:G)^3):=
        a7 (by exact_mod_cast D4) mI
      _=3*log (X:G):=by rw[f4];norm_num
  have cG:0<=log (D9:G):=d3 (by exact_mod_cast D4)
  have hsq:(log (D9:G))^2<=(3*log (X:G))^2:=
    OH cG D3 2
  nlinarith
 calc
   ∑t∈W,‖Al aw D9 t‖ ^2
     <=H3*(R+(D9:G))*(1+(log (D9:G))^2)*
         ∑n∈Icc 1 D9,‖aw n‖ ^2:=iT
   _<=H3*(4*(X:G)*(L.Q E:G))*(10*(log (X:G))^2)*
         (((kw+1:ℕ):G)^kw/(X:G)):=by
       have O:H3*(R+(D9:G))*(1+(log (D9:G))^2)<=
           H3*(4*(X:G)*(L.Q E:G))*(10*(log (X:G))^2):=
         b1 (Ou xw gS.le) up (by positivity) (by positivity)
       exact b1 O oo (e6 fun _ _=>a8 _) (by positivity)
   _=40*H3*(L.Q E:G)*(log (X:G))^2*((kw+1:ℕ):G)^kw:=by field_simp[D7.ne'];ring
theorem EC {l V:G} (Ja:0< l) (Jb:l< 1/4) (JZ:0< V) (Je:V< 1/20): ∃KG:ℕ,∀(X h:ℕ) (Y C3 C R:G) (L:AC X l V), KG<=X->0< Y->Y< 1/4->1<=C3-> 1<=C->C<=R->R<=(X:G)-> L.BW h Y C3-> ∀W:OQ G,BM W->(∀t∈W,t∈Bh L C R)-> (W.card:G)<=(X:G)^(3*V):=by
 obtain ⟨H3,gS,lG⟩ :=FI;let MI:G:=max 4 (max ((160/V)^2) (10*(|log (40*H3)| +1)/V));refine ⟨⌈exp MI⌉₊,?_⟩;intro X h Y C3 C R L hX0 _ _ _ Jg hT K3 hB W hW wg;have LJ:4<=MI:=b2 _ _;have cf:exp MI<=(X:G):=(HS (exp MI)).trans (by exact_mod_cast hX0)
 have dc:(16:G)<=(X:G):=by
  have o:(2:G)<=exp 1:=by linarith[f6 (1:G)]
  have vW:(16:G)<=exp 4:=by
    calc
      (16:G)=(2:G)^4:=by norm_num
      _<=(exp 1)^4:=OH (by norm_num) o 4
      _=exp 4:=by rw[<- t8];norm_num
  exact vW.trans ((exp_le_exp.mpr LJ).trans cf)
 have G5:16<=X:=by exact_mod_cast dc
 have D7:(0:G)<(X:G):=by linarith
 set u:G:=log (X:G);have Ka:MI<=u:=by have:=a7 (f5 MI) cf;rwa[j5] at this
 have hu_ge4:4<=u:=LJ.trans Ka;have I4:0< u:=by linarith
 let E:=L.Ax;let K9:ℕ->ℕ:=fun w=>⌈u/log (AM L E w)⌉₊
 have al: ∀t∈W,
    (1:G)<=∑w∈AL L E,
      (AM L E w)^(2*(K9 w:G)*L.α E)*
        ‖(AQ L E w t)^(K9 w)‖ ^2:=by
  intro t ht;have hnot: ¬BU L E t:=(wg t ht).2 E;unfold BU at hnot;push Not at hnot;obtain ⟨Ju,Lk,fD⟩ :=hnot
  have Jq:(0:G)< AM L E Ju:=by
    have:(4:G)<=(L.P E:G):=by exact_mod_cast L.Ab E
    linarith[(BP L E Lk).1]
  have oa:1<(AM L E Ju)^(L.α E)* ‖AQ L E Ju t‖ :=by have I5:0<(AM L E Ju)^(L.α E):=a9 Jq _;have F5:=s6 fD I5;rw[<- c2 Jq,x8,u0] at F5;exact F5
  have O4:(1:G)<=((AM L E Ju)^(L.α E)* ‖AQ L E Ju t‖)^(2*K9 Ju):=
    OG oa.le
  have H4:
      ((AM L E Ju)^(L.α E)* ‖AQ L E Ju t‖)^(2*K9 Ju)=
        (AM L E Ju)^(2*(K9 Ju:G)*L.α E)*
          ‖(AQ L E Ju t)^(K9 Ju)‖ ^2:=by
    rw[m8,<-b8,<-c7 Jq.le,w9,<-y9];congr 1
    · congr 1;push_cast;ring
    · rw[f3]
  rw[H4] at O4
  refine O4.trans (o8
    (f:=fun w=>(AM L E w)^(2*(K9 w:G)*L.α E)*
      ‖(AQ L E w t)^(K9 w)‖ ^2) (fun w hw=>?_) Lk)
  have J7:(0:G)< AM L E w:=by
    have:(4:G)<=(L.P E:G):=by exact_mod_cast L.Ab E
    linarith[(BP L E hw).1]
  exact i4 (j7 J7.le _) (a8 _)
 have nG:40*H3*u^2*((L.Av+1:ℕ):G)^L.Av<=(X:G)^(V/5):=by
  have jP:(L.Av:G)<=2*u^((1:G)/10):=by
    have hlog_PL_pos:0< log (L.P E:G):=by linarith[Bl L E]
    have W0:u/log (L.P E:G)<=u^((1:G)/10):=by
      calc
        u/log (L.P E:G)<=u/u^((9:G)/10):=
          a5 I4.le (a9 I4 _) hB.jO
        _=u^(1:G)/u^((9:G)/10):=by rw[c6]
        _=u^((1:G)/10):=by rw[<- k8 I4];congr 1;norm_num
    have jK:(1:G)<=u^((1:G)/10):=
      n5 (by linarith) (by norm_num)
    have hceil_lt:(L.Av:G)< u/log (L.P E:G)+1:=
      JL (f9 I4.le hlog_PL_pos.le)
    linarith
  have gW:((L.Av+1:ℕ):G)<=3*u^((1:G)/10):=by
    have jK:(1:G)<=u^((1:G)/10):=
      n5 (by linarith) (by norm_num)
    push_cast;linarith
  have hlog_u2:log (u^2)<=10*u^((1:G)/5):=by
    have O:u=(u^((1:G)/5))^(5:G):=by rw[<- c7 I4.le];norm_num
    have hlog_u:log u<=5*u^((1:G)/5):=by
      conv_lhs=>rw[O]
      rw[k6 (a9 I4 _)];have hle:=b7 (a9 I4 ((1:G)/5));linarith
    rw[f4];push_cast;linarith
  have hlog_topK:log (((L.Av+1:ℕ):G)^L.Av)<=6*u^((1:G)/5):=by
    rw[f4]
    have J4:log ((L.Av+1:ℕ):G)<=3*u^((1:G)/10):=by
      calc
        log ((L.Av+1:ℕ):G)<=log (3*u^((1:G)/10)):=
          a7 (by positivity) gW
        _<=3*u^((1:G)/10)-1:=b7 (by positivity)
        _<=3*u^((1:G)/10):=by linarith
    calc
      (L.Av:G)*log ((L.Av+1:ℕ):G)
        <=(2*u^((1:G)/10))*(3*u^((1:G)/10)):=
          b1 jP J4 (d3 (by exact_mod_cast (show 1<=L.Av+1 by omega)))
            (by positivity)
      _=6*(u^((1:G)/10)*u^((1:G)/10)):=by ring
      _=6*u^((1:G)/5):=by rw[<- c2 I4];congr 2;norm_num
  have hlog_C:log (40*H3)<=(V/10)*u:=by
    have pU:10*(|log (40*H3)| +1)/V<=u:=
      (b4 _ _).trans ((b4 _ _).trans Ka)
    have F5:=(OA JZ).mp pU;have W4:log (40*H3)<=|log (40*H3)| :=A5 _;linarith
  have h16_le:16*u^((1:G)/5)<=(V/10)*u:=by
    have tv:(160/V)^2<=u:=
      (b2 _ _).trans ((b4 _ _).trans Ka)
    have tE:160/V<=u^((1:G)/2):=by
      have O:(160/V)^(2:G)<=u:=by exact_mod_cast tv
      have o:=e5 (by positivity) O (show (0:G)<=1/2 by norm_num)
      rw[<- c7 (by positivity)] at o
      norm_num at o;exact o
    have ic:u^((1:G)/2)<=u^((4:G)/5):=
      Ok (by linarith) (by norm_num)
    have I6:160/V<=u^((4:G)/5):=tE.trans ic;have F5:160<=V*u^((4:G)/5):=by have:=(OA JZ).mp I6;linarith
    have jJ:u=u^((4:G)/5)*u^((1:G)/5):=by rw[<- c2 I4];norm_num
    have Ao:160*u^((1:G)/5)<=V*u:=by
      calc
        160*u^((1:G)/5)<=(V*u^((4:G)/5))*u^((1:G)/5):=
          Om F5 (by positivity)
        _=V*(u^((4:G)/5)*u^((1:G)/5)):=by ring
        _=V*u:=by rw[<- jJ]
    linarith
  have kF:
      log (40*H3*u^2*((L.Av+1:ℕ):G)^L.Av)<=
        log ((X:G)^(V/5)):=by
    rw[k6 D7,
      d6 (by positivity) (by positivity),
      d6 (by positivity) (by positivity)]
    linarith
  exact (r3 (by positivity) (a9 D7 _)).mp kF
 have kc: ∀w∈AL L E,
    (AM L E w)^(2*(K9 w:G)*L.α E)*
      ∑t∈W,‖(AQ L E w t)^(K9 w)‖ ^2<=
    (X:G)^(2*V+V/40+V/4+V/5):=by
  intro w hw;set qw:G:=AM L E w;set kw:ℕ:=K9 w;obtain ⟨Z8,eU⟩ :=BP L E hw;have pp:(4:G)<=(L.P E:G):=by exact_mod_cast L.Ab E
  have J7:(0:G)< qw:=by linarith
  have E4:0< log qw:=
    a1 (by linarith[Bl L E]) (a7 (by linarith) Z8)
  have op:1<=kw:=by have I5:0< u/log qw:=l2 I4 E4;exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr I5).ne'
  have R3:kw<=L.Av:=by
    dsimp only[kw,K9,AC.Av];refine Nat.ceil_mono ?_
    exact a5 I4.le (by linarith[Bl L E])
      (a7 (by linarith) Z8)
  have O9:qw^kw<=(X:G)*(L.Q E:G):=by
    have cF:((kw-1:ℕ):G)< u/log qw:=by by_contra hge;push Not at hge;have:kw<=kw-1:=Nat.ceil_le.mpr hge;omega
    have M8:((kw-1:ℕ):G)*log qw< u:=(OE E4).mp cF;rw[<- f4] at M8
    have J9:qw^(kw-1)<=(X:G):=
      ((o0 (j9 J7 _) D7).mp M8).le
    calc
      qw^kw=qw^(kw-1)*qw:=by
        conv_lhs=>rw[show kw=(kw-1)+1 by omega,k9]
      _<=(X:G)*(L.Q E:G):=b1 J9 eU J7.le D7.le
  have aN:qw^(2*(kw:G)*L.α E)<=(X:G)^(2*V+V/40):=by
    have mg:(1:G)<=(X:G)*(L.Q E:G):=by
      have O:(4:G)<=(L.Q E:G):=by
        have:=L.Ab E;have:=L.CE E;exact_mod_cast (show 4<=L.Q E by omega)
      nlinarith
    calc
      qw^(2*(kw:G)*L.α E)
        =(qw^kw)^(2*L.α E):=by rw[<- b8,<-c7 J7.le];congr 1;ring
      _<=((X:G)*(L.Q E:G))^(2*L.α E):=
          e5 (pow_nonneg J7.le kw) O9 (by linarith[L.KB E])
      _<=((X:G)*(L.Q E:G))^(2*V):=
          Ok mg (by linarith[L.KN E])
      _<=((X:G)*(X:G)^(V/4))^(2*V):=
          e5 (by positivity)
            (Ou hB.fC D7.le) (by positivity)
      _=(X:G)^((1+V/4)*(2*V)):=by
          have O:(X:G)*(X:G)^(V/4)=(X:G)^(1+V/4):=by rw[c2 D7,c6]
          rw[O,<-c7 D7.le]
      _<=(X:G)^(2*V+V/40):=by
          refine Ok (by linarith) ?_
          nlinarith
  have dS:((kw+1:ℕ):G)^kw<=((L.Av+1:ℕ):G)^L.Av:=by
    have uZ:((kw+1:ℕ):G)<=((L.Av+1:ℕ):G):=by exact_mod_cast Hf R3 1
    calc
      ((kw+1:ℕ):G)^kw<=((L.Av+1:ℕ):G)^kw:=
        OH (by positivity) uZ kw
      _<=((L.Av+1:ℕ):G)^L.Av:=
        OI (by exact_mod_cast (show 1<=L.Av+1 by omega)) R3
  have oG:=ED L gS lG JZ Je G5 Jg hT K3 hB hW wg hw
  have qL:
      ∑t∈W,‖(AQ L E w t)^kw‖ ^2<=(X:G)^(V/4+V/5):=by
    calc
      ∑t∈W,‖(AQ L E w t)^kw‖ ^2
        <=40*H3*(L.Q E:G)*u^2*((kw+1:ℕ):G)^kw:=oG
      _=(L.Q E:G)*(40*H3*u^2*((kw+1:ℕ):G)^kw):=by ring
      _<=(X:G)^(V/4)*(40*H3*u^2*((L.Av+1:ℕ):G)^L.Av):=by
          refine b1 hB.fC ?_ (by positivity) (by positivity)
          exact Ou dS (by positivity)
      _<=(X:G)^(V/4)*(X:G)^(V/5):=
          Ou nG (by positivity)
      _=(X:G)^(V/4+V/5):=(c2 D7 _ _).symm
  calc
    qw^(2*(kw:G)*L.α E)* ∑t∈W,‖(AQ L E w t)^kw‖ ^2
      <=(X:G)^(2*V+V/40)*(X:G)^(V/4+V/5):=
        b1 aN qL (e6 fun _ _=>a8 _) (by positivity)
    _=(X:G)^(2*V+V/40+V/4+V/5):=by rw[<- c2 D7];congr 1;ring
 calc
   (W.card:G)
     = ∑_t∈W,(1:G):=by simp
   _<=∑t∈W,∑w∈AL L E,
         (AM L E w)^(2*(K9 w:G)*L.α E)*
           ‖(AQ L E w t)^(K9 w)‖ ^2:=a2 al
   _= ∑w∈AL L E,
         (AM L E w)^(2*(K9 w:G)*L.α E)*
           ∑t∈W,‖(AQ L E w t)^(K9 w)‖ ^2:=by
       rw[g7];refine a0 rfl fun w _=>by rw[b5]
   _<=∑_w∈AL L E,(X:G)^(2*V+V/40+V/4+V/5):=
       a2 kc
   _=((AL L E).card:G)*(X:G)^(2*V+V/40+V/4+V/5):=by rw[e2,c5]
   _<=(X:G)^(V/2)*(X:G)^(2*V+V/40+V/4+V/5):=by
       exact Om ((CT L E).trans hB.eH) (by positivity)
   _=(X:G)^(V/2+(2*V+V/40+V/4+V/5)):=
       (c2 D7 _ _).symm
   _<=(X:G)^(3*V):=by
       refine Ok (by linarith) ?_
       linarith
end Erdos1201.Ws54
namespace Erdos1201.Ws54
def CK (c:ℕ->G) (X:ℕ): Nj (AN c X):=by unfold AN;fun_prop
def DA (c:ℕ->G) (X:ℕ) (t:G):
  AN c X t=
    ∑n∈Icc X (4*X), ((c n/(n:G):G):Z)*AV t n:=
 rfl
def EB {X:ℕ} {l V:G} (L:AC X l V) (t:G): AN (AU L) X t=AN (Ai X l) X t-AN (Aa L) X t:=by
 simp only[DA,<-j8];refine a0 rfl fun n _=>?_;have C9:AU L n=Ai X l n-Aa L n:=by unfold Aa;ring
 rw[C9,sub_div];push_cast;ring
def EA (Oq w:Z): ‖Oq-w‖ ^2<=2* ‖Oq‖ ^2+2* ‖w‖ ^2:=by have cm: ‖Oq-w‖ <=‖Oq‖ + ‖w‖ :=g8 Oq w;have hsq: ‖Oq-w‖ ^2<=(‖Oq‖ + ‖w‖)^2:=OH (d2 _) cm 2;nlinarith[a8 (‖Oq‖ - ‖w‖)]
def Cz {Oz:G->Z} (hF:Nj Oz) {X:ℕ} (hX:1<=X) {C R:G} (Jg:1<=C) (K3:R<=(X:G)) {S:Set G} (gG:OL S) (H6:S⊆OT C R): ∃K4 N6:OQ G, BM K4/\BM N6/\ (∀t∈K4,t∈S)/\(∀t∈N6,t∈S)/\ ∫t in S,‖Oz t‖ ^2<= (∑t∈K4,‖Oz t‖ ^2)+(∑t∈N6,‖Oz t‖ ^2)+4/(X:G):=by
 have AG:(0:G)<(X:G):=by positivity
 let Os:OQ ℤ:=Icc ⌊C⌋ ⌊R⌋;let Sm:ℤ->Set G:=fun m=>S∩OY (m:G) ((m:G)+1)
 have eq: ∀m:ℤ,OL (Sm m):=
  fun m=>gG.inter k5
 have mu:Set.PairwiseDisjoint (Os:Set ℤ) Sm:=by intro KH _ KC _ hne;rw[Function.onFun,HI];intro t Jo Jr;have O: ⌊t⌋ =KH:=Int.floor_eq_iff.mpr ⟨Jo.2.1,Jo.2.2⟩;have o: ⌊t⌋ =KC:=Int.floor_eq_iff.mpr ⟨Jr.2.1,Jr.2.2⟩;exact hne (O.symm.trans o)
 have mv:S= ⋃m∈Os,Sm m:=by
  ext t;simp only[ID,Sm,Ig,Set.mem_Ico];constructor
  · intro ht
    have ht_Icc:=H6 ht
    refine ⟨⌊t⌋,?_,ht,JA t,IX t⟩
    rw[d5]
    exact ⟨Hu ht_Icc.1,Hu ht_Icc.2⟩
  · rintro ⟨_,_,ht,_,_⟩
    exact ht
 have lM:Nj (fun t:G=>‖Oz t‖ ^2):=(hF.norm).pow 2
 have gr: ∀m∈Os,OJ (fun t:G=>‖Oz t‖ ^2) (Sm m):=
  fun m _=>lM.integrableOn_Icc.mono_set (Set.inter_subset_left.trans H6)
 have hint_split: ∫t in S,‖Oz t‖ ^2= ∑m∈Os,∫t in Sm m,‖Oz t‖ ^2:=by
  conv_lhs=>rw[mv]
  exact n7 Os (fun m _=>eq m) mu gr
 let an:OQ ℤ:=Os.filter fun m=>(Sm m).Nonempty
 have os: ∑m∈Os,∫t in Sm m,‖Oz t‖ ^2= ∑m∈an,∫t in Sm m,‖Oz t‖ ^2:=by
  symm;refine n0 (e0 _ Os) fun m hm hnot=>?_;have rO:Sm m= ∅ :=by rw[Set.eq_empty_iff_forall_notMem];intro t ht;exact hnot (a3.mpr ⟨hm,⟨t,ht⟩⟩)
  simp[rO]
 have X8:Os.card<=X:=by
  have C9:Os⊆Icc (1:ℤ) (X:ℤ):=by
    intro m hm;rw[d5] at hm⊢;have O:(1:ℤ)<=⌊C⌋ :=Int.le_floor.mpr (by exact_mod_cast Jg)
    have o: ⌊R⌋ <=(X:ℤ):=by have:=Hu K3;rwa[Int.floor_natCast] at this
    omega
  have hle:=c9 C9;have hcard_Icc:(Icc (1:ℤ) (X:ℤ)).card=X:=by rw[Int.card_Icc];omega
  omega
 have hbdd_Icc:BddAbove ((fun t:G=>‖Oz t‖ ^2)'' OT C R):=
  (isCompact_Icc.image lM).bddAbove
 have lD: ∀m:ℤ,m∈an->
    ∃t∈Sm m,sSup ((fun x:G=>‖Oz x‖ ^2)'' Sm m)-1/(X:G)^2<=‖Oz t‖ ^2:=by
  intro m hm;have hne:(Sm m).Nonempty:=(a3.mp hm).2;have ou:((fun x:G=>‖Oz x‖ ^2)'' Sm m).Nonempty:=hne.image _
  have hlt:sSup ((fun x:G=>‖Oz x‖ ^2)'' Sm m)-1/(X:G)^2<
      sSup ((fun x:G=>‖Oz x‖ ^2)'' Sm m):=by
    have:(0:G)< 1/(X:G)^2:=by positivity
    linarith
  obtain ⟨Ov,hy,wl⟩ :=exists_lt_of_lt_csSup ou hlt;rcases hy with ⟨t,ht,rfl⟩;exact ⟨t,ht,a4 wl⟩
 let pt:ℤ->G:=fun m=>if hm:m∈an then (lD m hm).choose else 0
 have al: ∀m (hm:m∈an),pt m∈Sm m/\
    sSup ((fun x:G=>‖Oz x‖ ^2)'' Sm m)-1/(X:G)^2<=‖Oz (pt m)‖ ^2:=by intro m hm;simp only[pt,dif_pos hm];exact (lD m hm).choose_spec
 have ho: ∀m∈an,
    ∫t in Sm m,‖Oz t‖ ^2<=‖Oz (pt m)‖ ^2+1/(X:G)^2:=by
  intro m hm;have wT:m∈Os:=(a3.mp hm).1;have ⟨jS,ht_ge⟩ :=al m hm;let M:G:=sSup ((fun x:G=>‖Oz x‖ ^2)'' Sm m)
  have sf:BddAbove ((fun x:G=>‖Oz x‖ ^2)'' Sm m):=
    hbdd_Icc.mono (Set.image_mono (Set.inter_subset_left.trans H6))
  have qt: ∀t∈Sm m,‖Oz t‖ ^2<=M:=
    fun t ht=>le_csSup sf ⟨t,ht,rfl⟩
  have hM_nn:0<=M:=a6 (a8 _) (qt (pt m) jS)
  have fY:volume (Sm m)<=1:=by
    calc volume (Sm m)
        <=volume (OY (m:G) ((m:G)+1)):=
          measure_mono Set.inter_subset_right
      _=ENNReal.ofReal (((m:G)+1)-(m:G)):=volume_Ico
      _=1:=by simp
  have jI:volume (Sm m)≠ ⊤ :=
    ne_of_lt (g5 fY ENNReal.one_lt_top)
  have hvol_real:(volume (Sm m)).toReal<=1:=by simpa using ENNReal.toReal_mono ENNReal.one_ne_top fY
  have gq: ∫t in Sm m,‖Oz t‖ ^2<=∫_ in Sm m,M:=by
    refine e4 (gr m wT)
      (n2 (hs:=jI)) (eq m) qt
  rw[setIntegral_const,Measure.real_def,r8] at gq;have gK:(volume (Sm m)).toReal*M<=M:=by nlinarith
  have hM_pt:M<=‖Oz (pt m)‖ ^2+1/(X:G)^2:=by dsimp only[M];linarith
  linarith
 let fW:OQ ℤ:=an.filter Even;let np:OQ ℤ:=an.filter (fun m=>¬Even m);have ge:Oh pt (an:Set ℤ):=by intro KH KA KC KE G0;have O:=(al KH KA).1.2;have o:=(al KC KE).1.2;rw[G0] at O;have ql: ⌊pt KC⌋ =KH:=Int.floor_eq_iff.mpr ⟨O.1,O.2⟩;have uM: ⌊pt KC⌋ =KC:=Int.floor_eq_iff.mpr ⟨o.1,o.2⟩;exact ql.symm.trans uM
 let K4:OQ G:=fW.image pt;let N6:OQ G:=np.image pt
 have aC: ∀(J:OQ ℤ),J⊆an->
    (∀KH∈J,∀KC∈J,KH≠KC->KH+2<=KC\/KC+2<=KH)->
    BM (J.image pt):=by
  intro J hJ cw JV Jo JW Jr hne;rcases mem_image.mp Jo with ⟨KH,KA,rfl⟩;rcases mem_image.mp Jr with ⟨KC,KE,rfl⟩;have wQ:KH≠KC:=fun h=>hne (l9 pt h);have O:=(al KH (hJ KA)).1.2;have o:=(al KC (hJ KE)).1.2;rcases cw KH KA KC KE wQ with hle | hle
  · have wX:(KH:G)+2<=(KC:G):=by exact_mod_cast hle
    have G3:1<=pt KC-pt KH:=by linarith[O.2,o.1]
    rw[z6,c1 (by linarith)]
    exact G3
  · have wX:(KC:G)+2<=(KH:G):=by exact_mod_cast hle
    have G3:1<=pt KH-pt KC:=by linarith[O.1,o.2]
    rw[c1 (by linarith)]
    exact G3
 have pb:BM K4:=by refine aC fW (e0 _ _) fun KH KA KC KE hne=>?_;obtain ⟨Nv,Nb⟩ :=(a3.mp KA).2;obtain ⟨Nw,Nc⟩ :=(a3.mp KE).2;omega
 have sm:BM N6:=by refine aC np (e0 _ _) fun KH KA KC KE hne=>?_;obtain ⟨Nv,Nb⟩ :=Int.not_even_iff_odd.mp (a3.mp KA).2;obtain ⟨Nw,Nc⟩ :=Int.not_even_iff_odd.mp (a3.mp KE).2;omega
 have W9: ∀t∈K4,t∈S:=by intro t ht;rcases mem_image.mp ht with ⟨m,hm,rfl⟩;exact (al m (e0 _ _ hm)).1.1
 have W8: ∀t∈N6,t∈S:=by intro t ht;rcases mem_image.mp ht with ⟨m,hm,rfl⟩;exact (al m (e0 _ _ hm)).1.1
 refine ⟨K4,N6,pb,sm,W9,W8,?_⟩
 have nF: ∑t∈K4,‖Oz t‖ ^2= ∑m∈fW,‖Oz (pt m)‖ ^2:=
  s2 fun KH KA KC KE h=>
    ge (e0 _ _ KA) (e0 _ _ KE) h
 have nE: ∑t∈N6,‖Oz t‖ ^2= ∑m∈np,‖Oz (pt m)‖ ^2:=
  s2 fun KH KA KC KE h=>
    ge (e0 _ _ KA) (e0 _ _ KE) h
 have mU: ∑m∈an,‖Oz (pt m)‖ ^2=
    (∑m∈fW,‖Oz (pt m)‖ ^2)+(∑m∈np,‖Oz (pt m)‖ ^2):=
  (sum_filter_add_sum_filter_not an Even (fun m=>‖Oz (pt m)‖ ^2)).symm
 have lP:(an.card:G)<=(X:G):=by exact_mod_cast a6 (c9 (e0 _ Os)) X8
 have gx:(an.card:G)*(1/(X:G)^2)<=4/(X:G):=by
  calc (an.card:G)*(1/(X:G)^2)
      <=(X:G)*(1/(X:G)^2):=
        Om lP (by positivity)
    _=1/(X:G):=by field_simp[AG.ne']
    _<=4/(X:G):=by gcongr;norm_num
 calc ∫t in S,‖Oz t‖ ^2
     = ∑m∈an,∫t in Sm m,‖Oz t‖ ^2:=hint_split.trans os
   _<=∑m∈an,(‖Oz (pt m)‖ ^2+1/(X:G)^2):=a2 ho
   _=(∑m∈an,‖Oz (pt m)‖ ^2)+(an.card:G)*(1/(X:G)^2):=by rw[d1,e2,c5]
   _=(∑t∈K4,‖Oz t‖ ^2)+(∑t∈N6,‖Oz t‖ ^2)+
         (an.card:G)*(1/(X:G)^2):=by rw[mU,nF,nE]
   _<=(∑t∈K4,‖Oz t‖ ^2)+(∑t∈N6,‖Oz t‖ ^2)+4/(X:G):=by linarith
def Dz {ac F6 l V Y C R:G} {X:ℕ} (L:AC X l V) (On:Set G) (qz:0< ac) (mZ:0< F6) (xK: ∀(W:OQ G) (a:ℕ->Z), BM W->(∀JV∈W,∀JW∈W,|JV-JW| <=4*(X:G))-> ∑t∈W,‖∑n∈Icc X (4*X),a n*AV t n‖ ^2<= ac*((X:G)+(W.card:G)*(X:G)^((2:G)/3))* ∑n∈Icc X (4*X), ‖a n‖ ^2) (nd:(1/(X:G))* ∑n∈Icc X (4*X),Aa L n<=F6*Y) (mh:4<=X) (KN:3*V<=1/3) (Nl:0< Y) (Md:4/Y<=(X:G)) (Jg:1<=C) (K3:R<=(X:G)) (N4:OL On) (J3:On⊆OT C R) (S9: ∀W:OQ G,BM W->(∀t∈W,t∈On)-> (W.card:G)<=(X:G)^(3*V)): ∫t in On,‖AN (Aa L) X t‖ ^2<=(4*ac*F6+1)*Y:=by
 have Q5:1<=X:=by omega
 have AG:(0:G)<(X:G):=by positivity
 have D8:(1:G)<=(X:G):=by exact_mod_cast Q5
 obtain ⟨K4,N6,fw,fv,W9,W8,qm⟩ :=
  Cz (CK (Aa L) X)
    Q5 Jg K3 N4 J3
 let a:ℕ->Z:=fun n=>((Aa L n/(n:G):G):Z)
 have ja: ∑n∈Icc X (4*X), ‖a n‖ ^2<=F6*Y/(X:G):=by
  have M4: ∑n∈Icc X (4*X), ‖a n‖ ^2<=
      (1/(X:G)^2)* ∑n∈Icc X (4*X),Aa L n:=by
    rw[b5];refine a2 fun n T=>?_;have th:(X:G)<=(n:G):=Nat.cast_le.mpr (d5.mp T).1;have xd:0<=Aa L n:=CX L n;have hgb1:Aa L n<=1:=DN L n;have F3:(0:G)<(n:G):=a1 AG th;simp only[a,Gl,c4,o5,w7];have eN:(Aa L n)^2<=Aa L n:=by nlinarith
    have oJ:(X:G)^2<=(n:G)^2:=
      OH AG.le th 2
    calc (Aa L n)^2/(n:G)^2
        <=Aa L n/(n:G)^2:=b3 eN (a8 _)
      _<=Aa L n/(X:G)^2:=
          a5 xd (j9 AG 2) oJ
      _=1/(X:G)^2*Aa L n:=by ring
  calc ∑n∈Icc X (4*X), ‖a n‖ ^2
      <=(1/(X:G)^2)* ∑n∈Icc X (4*X),Aa L n:=M4
    _=(1/(X:G))*((1/(X:G))* ∑n∈Icc X (4*X),Aa L n):=by ring
    _<=(1/(X:G))*(F6*Y):=
        Ou nd (by positivity)
    _=F6*Y/(X:G):=by ring
 have en: ∀W:OQ G,BM W->(∀t∈W,t∈On)->
    ∑t∈W,‖AN (Aa L) X t‖ ^2<=2*ac*F6*Y:=by
  intro W gE Z6;have af: ∀JV∈W,∀JW∈W,|JV-JW| <=4*(X:G):=by intro JV Jo JW Jr;have O:=J3 (Z6 JV Jo);have o:=J3 (Z6 JW Jr);rw[z7];constructor<;> linarith[O.1,O.2,o.1,o.2]
  have hcard_term:(W.card:G)*(X:G)^((2:G)/3)<=(X:G):=by
    calc (W.card:G)*(X:G)^((2:G)/3)
        <=(X:G)^(3*V)*(X:G)^((2:G)/3):=
          Om (S9 W gE Z6) (by positivity)
      _=(X:G)^(3*V+(2:G)/3):=(c2 AG _ _).symm
      _<=(X:G)^(1:G):=
          Ok D8 (by linarith)
      _=(X:G):=c6 _
  have we:=xK W a gE af
  have cp: ∑t∈W,‖AN (Aa L) X t‖ ^2=
      ∑t∈W,‖∑n∈Icc X (4*X),a n*AV t n‖ ^2:=rfl
  rw[cp]
  calc ∑t∈W,‖∑n∈Icc X (4*X),a n*AV t n‖ ^2
      <=ac*((X:G)+(W.card:G)*(X:G)^((2:G)/3))*
          ∑n∈Icc X (4*X), ‖a n‖ ^2:=we
    _<=ac*(2*(X:G))*(F6*Y/(X:G)):=by
        apply b1
        · exact Ou (by linarith) qz.le
        · exact ja
        · exact e6 fun _ _=>a8 _
        · positivity
    _=2*ac*F6*Y:=by field_simp[AG.ne']
 have mj:=en K4 fw W9;have mi:=en N6 fv W8;have uO:4/(X:G)<=Y:=by rw[OA AG];have:=(OA Nl).mp Md;linarith
 linarith
noncomputable def BI (X:ℕ) (l:G):OQ ℕ:=
 (Ioc ⌊(X:G)^(1-l/2)/2⌋₊ ⌊8*(X:G)^(1-l/4)⌋₊).filter OU
noncomputable def BF (X:ℕ) (l:G) (p:ℕ):ℕ:=
 max ⌊(X:G)^(l/4)⌋₊ ((X-1)/p)
noncomputable def BT (X:ℕ) (l:G) (p:ℕ):ℕ:=
 min ⌊(X:G)^(l/2)⌋₊ (4*X/p)
def CM {X p a:ℕ} {l:G} (hX:1<=X) (F:0< p): a∈Ioc (BF X l p) (BT X l p)↔ a∈Ba X l/\a*p∈Icc X (4*X):=by
 simp only[d7,d5,Ba,BF,BT,max_lt_iff,x4];have dP:(X-1)/p< a↔X<=a*p:=by rw[IU F];omega
 have fi:a<=4*X/p↔a*p<=4*X:=HY F;tauto
def Dy {X n a:ℕ} {l:G} (AG:(0:G)<(X:G)) (T:n∈Icc X (4*X)) (ha:a∈Ba X l) (H7:a∣n) (F:(n/a).Prime): n/a∈BI X l:=by
 have P8:=d7.mp ha;have U4:0< a:=by omega
 have F4:(0:G)<(a:G):=by exact_mod_cast U4
 have ah:(X:G)^(l/4)<(a:G):=by
  have O:(X:G)^(l/4)<(⌊(X:G)^(l/4)⌋₊ :G)+1:=Go _;have o: ⌊(X:G)^(l/4)⌋₊ +1<=a:=P8.1;have h2R:(⌊(X:G)^(l/4)⌋₊ :G)+1<=(a:G):=by exact_mod_cast o
  linarith
 have N3:(a:G)<=(X:G)^(l/2):=
  (Nat.cast_le.mpr P8.2).trans (Gm (by positivity))
 have R0:(X:G)<=(n:G):=Nat.cast_le.mpr (d5.mp T).1;have aQ:(n:G)<=4*(X:G):=by exact_mod_cast (d5.mp T).2
 have E8:((n/a:ℕ):G)=(n:G)/(a:G):=by exact_mod_cast Ht H7 F4.ne'
 simp only[BI,a3,d7];refine ⟨⟨?_,?_⟩,F⟩
 · have hge:(X:G)^(1-l/2)<=((n/a:ℕ):G):=by
    rw[E8]
    calc (X:G)^(1-l/2)=(X:G)/(X:G)^(l/2):=by rw[k8 AG,c6]
      _<=(n:G)/(a:G):=Nz (by linarith) R0 F4 N3
   have am:(⌊(X:G)^(1-l/2)/2⌋₊ :G)<=(X:G)^(1-l/2)/2:=
    Gm (by positivity)
   have hpos_pow:0<(X:G)^(1-l/2):=a9 AG _
   exact_mod_cast (show (⌊(X:G)^(1-l/2)/2⌋₊ :G)<((n/a:ℕ):G) by linarith)
 · refine Gt ?_
   rw[E8]
   calc (n:G)/(a:G)
       <=4*(X:G)/(X:G)^(l/4):=
         Nz (by positivity) aQ (a9 AG _) ah.le
     _=4*(X:G)^(1-l/4):=by rw[k8 AG,c6,y2]
     _<=8*(X:G)^(1-l/4):=by
         have:0<=(X:G)^(1-l/4):=by positivity
         linarith
def Cy {X:ℕ} {l:G} (Ja:0< l) (Jb:l< 1/4) (mh:4<=(X:G)^(l/2)) (Q5:1<=X) (t:G): AN (Ai X l) X t= ∑p∈BI X l, ((1/(p:G):G):Z)*AV t p* ∑a∈Ioc (BF X l p) (BT X l p), ((1:G)/(a:G):Z)*AV t a:=by
 have AG:(0:G)<(X:G):=by positivity
 let Sn:OQ ℕ:=(Icc X (4*X)).filter fun n=>
  ∃a∈Ba X l,a∣n/\(n/a).Prime
 have mR:AN (Ai X l) X t=
    ∑n∈Sn,((1/(n:G):G):Z)*AV t n:=by
  rw[DA,e7];refine a0 rfl fun n T=>?_;unfold Ai;by_cases h: ∃a∈Ba X l,a∣n/\(n/a).Prime
  · rw[f2 ⟨T,h⟩,f2 h]
  · rw[d8 (fun h'=>h h'.2),d8 h]
    simp
 let yf:OQ (Σ _p:ℕ,ℕ):=
  (BI X l).sigma fun p=>Ioc (BF X l p) (BT X l p)
 have my:
    ∑p∈BI X l,
      ((1/(p:G):G):Z)*AV t p*
        ∑a∈Ioc (BF X l p) (BT X l p),
          ((1:G)/(a:G):Z)*AV t a=
    ∑x∈yf,((1/((x.2*x.1:ℕ):G):G):Z)*AV t (x.2*x.1):=by
  rw[sum_sigma];refine a0 rfl fun p F=>?_;have C8:p.Prime:=(a3.mp F).2;rw[b5];refine a0 rfl fun a ha=>?_;have I8:a∈Ba X l:=((CM Q5 C8.pos).mp ha).1;have vd:a≠0:=by have:=(d7.mp I8).1;omega
  rw[GT t vd C8.ne_zero,Gy];push_cast;ring
 rw[mR,my];symm;refine v1 (fun x:Σ _p:ℕ,ℕ=>x.2*x.1) ?_ ?_ ?_ ?_
 · intro ⟨p,a⟩ e
   simp only[yf,mem_sigma] at e
   have C8:p.Prime:=(a3.mp e.1).2
   have ⟨I8,oU⟩ :=(CM Q5 C8.pos).mp e.2
   have F4:0< a:=by have:=(d7.mp I8).1;omega
   refine a3.mpr ⟨oU,a,I8,f7 a p,?_⟩
   rwa[IR p F4]
 · intro ⟨ND,KJ⟩ Ky ⟨NE,Jm⟩ Kz G0
   simp only[yf,i9,mem_sigma] at Ky Kz
   dsimp only at G0
   have Kn:ND.Prime:=(a3.mp Ky.1).2
   have KP:NE.Prime:=(a3.mp Kz.1).2
   have ⟨LK,Kx⟩ :=(CM Q5 Kn.pos).mp Ky.2
   have ⟨LL,_⟩ :=(CM Q5 KP.pos).mp Kz.2
   have KS:0< KJ:=by have:=(d7.mp LK).1;omega
   have KT:0< Jm:=by have:=(d7.mp LL).1;omega
   have tu:=(Cl Ja Jb mh Kx).2 KJ LK Jm LL
    (f7 KJ ND)
    (by rw[G0];exact f7 Jm NE)
    (by rwa[IR ND KS])
    (by rw[G0,IR NE KT];exact KP)
   subst tu
   have bQ:ND=NE:=HO KS G0
   subst bQ
   rfl
 · intro n T
   simp only[Sn,i9,a3] at T
   obtain ⟨aS,a,I8,H7,F⟩ :=T
   have cD:n/a∈BI X l:=
    Dy AG aS I8 H7 F
   have lV:a*(n/a)=n:=Gn H7
   have P8:a∈Ioc (BF X l (n/a)) (BT X l (n/a)):=
    (CM Q5 F.pos).mpr ⟨I8,by rwa[lV]⟩
   exact ⟨⟨n/a,a⟩,i9.mpr (mem_sigma.mpr ⟨cD,P8⟩),lV⟩
 · intro _ _
   rfl
def Dx {l:G} (Ja:0< l) (Jb:l< 1/4): ∃ab:ℕ,∀X≥ ab, ∑p∈BI X l,(1:G)/(p:G)<=3:=by
 obtain ⟨z,BE,bm⟩ :=Dg
 have O:OO (fun X:ℕ=>(X:G)^(1-l/2)) atTop atTop:=
  (d4 (by linarith:(0:G)< 1-l/2)).comp c0
 have o:OO (fun X:ℕ=>log (X:G)) atTop atTop:=
  tendsto_log_atTop.comp c0
 have lF: ∀ᶠ X:ℕ in atTop,
    1<=X/\
    4<=(X:G)^(1-l/2)/\
    max (4*log 2) (max (log 8) (2*z))<=log (X:G):=by
  filter_upwards[u4 1,O.eventually_ge_atTop 4,
    o.eventually_ge_atTop (max (4*log 2) (max (log 8) (2*z)))]
    with X Q5 mh Q4
  exact ⟨Q5,mh,Q4⟩
 rw[s3] at lF;obtain ⟨ab,db⟩ :=lF;refine ⟨ab,fun X hX=>?_⟩;obtain ⟨Q5,hXpow,kL⟩ :=db X hX;have AG:(0:G)<(X:G):=by positivity
 have D8:(1:G)<=(X:G):=by exact_mod_cast Q5
 let Ov:G:=(X:G)^(1-l/2)/2;let x:G:=8*(X:G)^(1-l/4);have yg:2<=Ov:=by dsimp only[Ov];linarith
 have tm:Ov<=x:=by
  have O4:(X:G)^(1-l/2)<=(X:G)^(1-l/4):=
    Ok D8 (by linarith)
  dsimp only[Ov,x];linarith[a9 AG (1-l/4)]
 have hlog2_nn:0<=log 2:=d3 (by norm_num)
 have dO:0<=log 8:=d3 (by norm_num)
 have hlogX_ge_4log2:4*log 2<=log (X:G):=a6 (b2 _ _) kL
 have hlogX_ge_log8:log 8<=log (X:G):=
  a6 (a6 (b2 _ _) (b4 _ _)) kL
 have hlogX_ge_2CM:2*z<=log (X:G):=
  a6 (a6 (b4 _ _) (b4 _ _)) kL
 have AI:0< log (X:G):=by linarith
 have hlogy_ge:(1/2:G)*log (X:G)<=log Ov:=by
  have yt:log Ov=(1-l/2)*log (X:G)-log 2:=by
    dsimp only[Ov]
    rw[o1 (a9 AG _).ne' (by norm_num),
      k6 AG]
  rw[yt];nlinarith
 have hlogx_le:log x<=2*log (X:G):=by
  have tr:log x=log 8+(1-l/4)*log (X:G):=by
    dsimp only[x]
    rw[d6 (by norm_num) (a9 AG _).ne',
      k6 AG]
  rw[tr];nlinarith
 have Y9:0< log Ov:=j1 (by linarith)
 have is:0< log x:=j1 (by linarith)
 have hY:log x/log Ov<=4:=by rw[OA Y9];nlinarith
 have hlog_ratio_le:log (log x/log Ov)<=2:=by
  calc log (log x/log Ov)
      <=log 4:=a7 (l2 is Y9) hY
    _=log ((2:G)^(2:ℕ)):=by norm_num
    _=2*log 2:=by rw[f4];norm_num
    _<=2*(2-1):=by linarith[b7 (show (0:G)< 2 by norm_num)]
    _=2:=by norm_num
 have gx:z/log Ov<=1:=by rw[i6 Y9];linarith
 have hm:=(z7.mp (bm Ov x yg tm)).2;change ∑p∈(Ioc ⌊Ov⌋₊ ⌊x⌋₊).filter OU,(1:G)/(p:G)<=3;linarith
def Dw {a b:G} (ha:0< a) (W5:a<=b): ∫t in a..b,(1:G)/t^2=1/a-1/b:=by
 have F7: ∀x∈Set.uIcc a b,
    NX (fun u:G=>-(1/u)) (1/x^2) x:=by
  intro x e;rw[HL W5] at e;have bu:x≠0:=b6 (a1 ha e.1);have O:NX (fun u:G=>-(u⁻¹)) (-(-(x^2)⁻¹)) x:=(t7 bu).neg;have lw:(fun u:G=>-(1/u))=(fun u:G=>-(u⁻¹)):=by ext u;simp[i3]
  rw[lw];refine O.congr_deriv ?_;simp[i3]
 have Z2:Nx (fun t:G=>(1:G)/t^2) volume a b:=by apply HA W5;refine B1.div (p4.pow 2) fun x e=>?_;exact g0 2 (b6 (a1 ha e.1))
 rw[Gj F7 Z2];ring
def Dv (a b:G): ∫t in a..b,t^2=b^3/3-a^3/3:=by
 have F7: ∀x∈Set.uIcc a b,
    NX (fun u:G=>u^3/3) (x^2) x:=by
  intro x _;have O:NX (fun u:G=>u^3) (3*x^2) x:=by simpa using (x6 3 x)
  refine (O.div_const 3).congr_deriv ?_;ring
 have Z2:Nx (fun t:G=>t^2) volume a b:=
  (m6.pow 2).intervalIntegrable a b
 exact Gj F7 Z2
def Du {D6 l C R:G} {X:ℕ} (On:Set G) (Ja:0< l) (Jb:l< 1/4) (aj:0< D6) (bB: ∀(M N:ℕ) (t:G),1<=M->M<=N->t≠0-> ‖∑n∈Ioc M N,((1:G)/(n:G):Z)*AV t n‖ <= D6*(1/ |t| +(1+ |t|)/(M:G))) (I0:4<=(X:G)^(l/4)) (KR:C<=(X:G)^(l/8)) (H9: ∑p∈BI X l,(1:G)/(p:G)<=3) (Jg:1<=C) (N4:OL On) (J3:On⊆OT C R): ∫t in On∩Oe ((X:G)^(l/8)), ‖AN (Ai X l) X t‖ ^2<= 114*D6^2*(1/C):=by
 have D8:(1:G)<=(X:G):=by
  by_contra hlt;push Not at hlt
  have hX0:X=0:=by
    have:(X:G)< 1:=hlt;exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast this)
  subst hX0;simp[s0 (by linarith only[Ja]:l/4≠0)] at I0
  linarith only[I0]
 have Q5:1<=X:=by exact_mod_cast D8
 have AG:(0:G)<(X:G):=by linarith only[D8]
 have dd:4<=(X:G)^(l/2):=
  a6 I0 (Ok D8 (by linarith))
 set D2:G:=(X:G)^(l/8);have hT_cut_pos:0< D2:=a9 AG _;have Jl:0< C:=by linarith
 have al: ∀t∈OT C D2,
    ‖AN (Ai X l) X t‖ ^2<=
      18*D6^2*(1/t^2)+288*D6^2*(t^2/(X:G)^(l/2)):=by
  intro t ht;have ao:1<=t:=a6 Jg ht.1;have K7:0< t:=by linarith
  have K1: ∀p∈BI X l,
      ‖∑a∈Ioc (BF X l p) (BT X l p),
        ((1:G)/(a:G):Z)*AV t a‖ <=
      D6*(1/t+4*t/(X:G)^(l/4)):=by
    intro p _;by_cases hMN:BF X l p<=BT X l p
    · have cS:4<=⌊(X:G)^(l/4)⌋₊ :=Gt I0
      have hM_ge4:4<=BF X l p:=a6 cS (b2 _ _)
      have fH:(1/2:G)*(X:G)^(l/4)<=(BF X l p:G):=by
        have hlt:=Go ((X:G)^(l/4))
        have hle:(⌊(X:G)^(l/4)⌋₊ :G)<=(BF X l p:G):=
          Nat.cast_le.mpr (b2 _ _)
        linarith
      have Y3:=bB (BF X l p) (BT X l p) t (by omega) hMN K7.ne'
      rw[b9 K7] at Y3
      refine a6 Y3 ?_
      apply Ou _ aj.le
      have Y6:(1+t)/(BF X l p:G)<=4*t/(X:G)^(l/4):=by
        calc (1+t)/(BF X l p:G)
            <=(2*t)/((1/2:G)*(X:G)^(l/4)):=
              Nz (by linarith) (by linarith) (by positivity) fH
          _=4*t/(X:G)^(l/4):=by ring
      linarith
    · push Not at hMN
      rw[g6 hMN.le,l3,n6]
      positivity
  have gR: ‖AN (Ai X l) X t‖ <=
      3*D6*(1/t+4*t/(X:G)^(l/4)):=by
    rw[Cy Ja Jb dd Q5 t]
    calc ‖∑p∈BI X l,
            ((1/(p:G):G):Z)*AV t p*
              ∑a∈Ioc (BF X l p) (BT X l p),
                ((1:G)/(a:G):Z)*AV t a‖
        <=∑p∈BI X l,
            ‖((1/(p:G):G):Z)*AV t p*
              ∑a∈Ioc (BF X l p) (BT X l p),
                ((1:G)/(a:G):Z)*AV t a‖ :=f0 _ _
      _<=∑p∈BI X l,
            ((1:G)/(p:G))*(D6*(1/t+4*t/(X:G)^(l/4))):=by
          refine a2 fun p F=>?_
          rw[d0,d0,Gl,c4,
            c1 (by positivity:(0:G)<=1/(p:G)),Df,e3]
          exact Ou (K1 p F) (by positivity)
      _=(∑p∈BI X l,(1:G)/(p:G))*
            (D6*(1/t+4*t/(X:G)^(l/4))):=(n8 ..).symm
      _<=3*(D6*(1/t+4*t/(X:G)^(l/4))):=
          Om H9 (by positivity)
      _=3*D6*(1/t+4*t/(X:G)^(l/4)):=by ring
  have hsq: ‖AN (Ai X l) X t‖ ^2<=
      (3*D6*(1/t+4*t/(X:G)^(l/4)))^2:=
    OH (d2 _) gR 2
  have tY:((X:G)^(l/4))^2=(X:G)^(l/2):=by rw[<- b8,<-c7 AG.le];congr 1;ring
  have hsplit_sq:(1/t+4*t/(X:G)^(l/4))^2<=
      2*(1/t^2)+32*(t^2/(X:G)^(l/2)):=by
    have O:(1/t+4*t/(X:G)^(l/4))^2<=
        2*(1/t)^2+2*(4*t/(X:G)^(l/4))^2:=by nlinarith[a8 (1/t-4*t/(X:G)^(l/4))]
    have o:(1/t)^2=1/t^2:=by ring
    have h3:(4*t/(X:G)^(l/4))^2=16*(t^2/(X:G)^(l/2)):=by rw[w7,tY];ring
    linarith
  have h9:(3*D6*(1/t+4*t/(X:G)^(l/4)))^2=
      9*D6^2*(1/t+4*t/(X:G)^(l/4))^2:=by ring
  nlinarith[a8 D6]
 have U6:On∩Oe D2⊆OT C D2:=
  fun t ht=>⟨(J3 ht.1).1,ht.2⟩
 let g:G->G:=fun t=>
  18*D6^2*(1/t^2)+288*D6^2*(t^2/(X:G)^(l/2))
 have cP:Nm g (OT C D2):=by
  refine ContinuousOn.add ?_ ?_
  · refine B1.mul (B1.div (p4.pow 2) fun x e=>?_)
    exact g0 2 (b6 (a1 Jl e.1))
  · exact B1.mul ((p4.pow 2).div_const _)
 have fQ:OJ (fun t:G=>‖AN (Ai X l) X t‖ ^2)
    (On∩Oe D2):=
  (((CK (Ai X l) X).norm).pow 2).integrableOn_Icc.mono_set U6
 have fl:OJ g (OT C D2):=
  cP.integrableOn_Icc
 have M4: ∫t in On∩Oe D2,‖AN (Ai X l) X t‖ ^2<=
    ∫t in OT C D2,g t:=by
  calc ∫t in On∩Oe D2,‖AN (Ai X l) X t‖ ^2
      <=∫t in On∩Oe D2,g t:=
        e4 fQ (fl.mono_set U6)
          (N4.inter measurableSet_Iic) (fun t ht=>al t (U6 ht))
    _<=∫t in OT C D2,g t:=
        l6 fl
          (Eventually.of_forall fun t=>by dsimp only[g];positivity)
          (Eventually.of_forall U6)
 have cK: ∫t in OT C D2,g t<=114*D6^2*(1/C):=by
  rw[w4,<-Gq KR]
  have bZ:Nx (fun t:G=>18*D6^2*(1/t^2))
      volume C D2:=by apply HA KR;refine B1.mul (B1.div (p4.pow 2) fun x e=>?_);exact g0 2 (b6 (a1 Jl e.1))
  have bY:Nx (fun t:G=>288*D6^2*(t^2/(X:G)^(l/2)))
      volume C D2:=
    (e8.mul ((m6.pow 2).div_const _)).intervalIntegrable C D2
  change ∫t in C..D2,(18*D6^2*(1/t^2)+
      288*D6^2*(t^2/(X:G)^(l/2)))<=_
  rw[IB bZ bY,
    Gu,
    show (fun t:G=>288*D6^2*(t^2/(X:G)^(l/2)))=
      fun t:G=>(288*D6^2/(X:G)^(l/2))*t^2 by ext t;ring,
    Gu,
    Dw Jl KR,Dv C D2]
  have Q7:1/C-1/D2<=1/C:=by
    have:0<=1/D2:=by positivity
    linarith
  have pe:D2^3/(X:G)^(l/2)=1/D2:=by
    dsimp only[D2];have O:((X:G)^(l/8))^3=(X:G)^(3*l/8):=by rw[<- b8,<-c7 AG.le];congr 1;ring
    rw[O,<-k8 AG,show 3*l/8-l/2= -(l/8) by ring,
      o9 AG.le,i3]
  have Y6:(288*D6^2/(X:G)^(l/2))*(D2^3/3-C^3/3)<=
      96*D6^2*(1/C):=by
    have ap:D2^3/3-C^3/3<=D2^3/3:=by
      linarith[show (0:G)<=C^3/3 by positivity]
    have O:(288*D6^2/(X:G)^(l/2))*(D2^3/3-C^3/3)<=
        (288*D6^2/(X:G)^(l/2))*(D2^3/3):=
      Ou ap (by positivity)
    have o:(288*D6^2/(X:G)^(l/2))*(D2^3/3)=
        96*D6^2*(1/D2):=by
      calc (288*D6^2/(X:G)^(l/2))*(D2^3/3)
          =96*D6^2*(D2^3/(X:G)^(l/2)):=by ring
        _=96*D6^2*(1/D2):=by rw[pe]
    have h3:1/D2<=1/C:=b0 Jl KR;nlinarith[a8 D6]
  nlinarith[a8 D6]
 exact M4.trans cK
def Dt {X p:ℕ} {l:G} (F:2<=p) (am:16<=⌊(X:G)^(l/4)⌋₊) (hMN:BF X l p< BT X l p): BT X l p<=8*BF X l p:=by
 have F0:0< p:=by omega
 have pu:16<=BF X l p:=a6 am (b2 _ _);have hdiv_gt:16< 4*X/p:=g5 pu (a1 hMN (j6 _ _));have h17p:17*p<=4*X:=(HY F0).mp (by omega)
 have ij:p<=X-1:=by omega
 set q:ℕ:=(X-1)/p;have hq_ge1:1<=q:=(HY F0).mpr (by simpa using ij)
 have hX_le:X<=(q+1)*p:=by
  have od:p*q+(X-1)%p=X-1:=IC (X-1) p;have hlt:=Ic (X-1) F0;have:X-1<(q+1)*p:=by nlinarith
  omega
 have sX:4*X<=8*q*p:=by nlinarith
 have W0:4*X/p<=8*q:=Nat.div_le_of_le_mul (by rw[f3 p];exact sX)
 exact a6 (j6 _ _) (a6 W0 (JJ 8 (b4 _ _)))
def Ds {M N:ℕ} (yn:N<=8*M) (f:ℕ->Z): ∑a∈Ioc M N,f a= (∑a∈Ioc M (min N (2*M)),f a)+ (∑a∈Ioc (2*M) (min N (4*M)),f a)+ (∑a∈Ioc (4*M) (min N (8*M)),f a):=by
 have Y5:Ioc M N=
    (Ioc M (min N (2*M))∪Ioc (2*M) (min N (4*M)))∪
    Ioc (4*M) (min N (8*M)):=by ext a;simp only[d7,i0,x4];omega
 have nw:Disjoint (Ioc M (min N (2*M))) (Ioc (2*M) (min N (4*M))):=by rw[e9];intro a O o;simp only[d7,x4] at O o;omega
 have rW:Disjoint (Ioc M (min N (2*M))∪Ioc (2*M) (min N (4*M)))
    (Ioc (4*M) (min N (8*M))):=by rw[e9];intro a O o;simp only[i0,d7,x4] at O o;omega
 rw[Y5,j3 rW,j3 nw]
def Dr {l JX D6 H1:G} {Ox X A N':ℕ} {t:G} (Ja:0< l) (aj:0< D6) (ay:0< H1) (MX:0< JX) (X6:4/l+2<=(Ox:G)) (bB: ∀(M N:ℕ) (s:G),1<=M->M<=N->s≠0-> ‖∑n∈Ioc M N,((1:G)/(n:G):Z)*AV s n‖ <= D6*(1/ |s| +(1+ |s|)/(M:G))) (aA: ∀(KK M N:ℕ) (s:G), 4<=KK->KK<=M->M<=N->N<=2*KK-> (KK:G)^((1:G)/2)<=|s| ->|s| <=(KK:G)^Ox-> ‖∑n∈Ioc M N,((1:G)/(n:G):Z)*AV s n‖ <=H1*(KK:G)^(-JX)) (D8:(1:G)<=(X:G)) (bj:(2:G)^Ox<=(X:G)^(l/2)) (zQ:4<=A) (vO:A<=N') (vz:N'<=2*A) (nj:(1/2:G)*(X:G)^(l/4)<=(A:G)) (L3:(X:G)^(l/8)<=t) (M3:t<=(X:G)): ‖∑a∈Ioc A N',((1:G)/(a:G):Z)*AV t a‖ <= max (5*D6) (H1*(2:G)^JX)* (X:G)^(-(min (l/8) (l*JX/4))):=by
 have AG:(0:G)<(X:G):=by linarith
 have F8:(0:G)<(A:G):=by exact_mod_cast (by omega:0< A)
 have K7:0< t:=a1 (a9 AG _) L3;have ht_ge1:1<=t:=a6 (n5 D8 (by linarith)) L3
 set Jd:G:=min (l/8) (l*JX/4);set C7:G:=max (5*D6) (H1*(2:G)^JX);by_cases qF:t<(A:G)^((1:G)/2)
 · have Y3:=bB A N' t (by omega) vO K7.ne'
   rw[b9 K7] at Y3
   have O:1/t<=(X:G)^(-Jd):=by
    calc 1/t<=1/(X:G)^(l/8):=
          b0 (a9 AG _) L3
      _=(X:G)^(-(l/8)):=by rw[o9 AG.le,i3]
      _<=(X:G)^(-Jd):=
          Ok D8 (A8 (j2 _ _))
   have o:(1+t)/(A:G)<=4*(X:G)^(-Jd):=by
    have rj:1+t<=2*(A:G)^((1:G)/2):=by linarith
    have sW:(A:G)^((1:G)/2)/(A:G)=(A:G)^(-(1/2:G)):=by rw[i7,<-rpow_neg_one,<-c2 F8];congr 1;norm_num
    have ni:(A:G)^(-(1/2:G))<=2*(X:G)^(-(l/8)):=by
      have M4:(A:G)^(-(1/2:G))<=
          ((1/2:G)*(X:G)^(l/4))^(-(1/2:G)):=
        f8 (by positivity) nj (by norm_num)
      have jY:((1/2:G)*(X:G)^(l/4))^(-(1/2:G))=
          (2:G)^((1:G)/2)*(X:G)^(-(l/8)):=by
        rw[p1 (by norm_num) (by positivity),
          <-c7 AG.le,show (l/4)*(-(1/2:G))= -(l/8) by ring,
          i3,inv_rpow (by norm_num:(0:G)<=2),
          <-o9 (by norm_num:(0:G)<=2),z0]
      have sY:(2:G)^((1:G)/2)<=2:=by
        conv_rhs=>rw[<- c6 (2:G)]
        exact Ok (by norm_num) (by norm_num)
      calc (A:G)^(-(1/2:G))
          <=(2:G)^((1:G)/2)*(X:G)^(-(l/8)):=by linarith
        _<=2*(X:G)^(-(l/8)):=
            Om sY (by positivity)
    have hX_η:(X:G)^(-(l/8))<=(X:G)^(-Jd):=
      Ok D8 (A8 (j2 _ _))
    calc (1+t)/(A:G)
        <=(2*(A:G)^((1:G)/2))/(A:G):=
          b3 rj F8.le
      _=2*((A:G)^((1:G)/2)/(A:G)):=by ring
      _=2*(A:G)^(-(1/2:G)):=by rw[sW]
      _<=2*(2*(X:G)^(-(l/8))):=by linarith
      _<=4*(X:G)^(-Jd):=by linarith
   calc ‖∑a∈Ioc A N',((1:G)/(a:G):Z)*AV t a‖
       <=D6*(1/t+(1+t)/(A:G)):=Y3
     _<=D6*((X:G)^(-Jd)+4*(X:G)^(-Jd)):=
         Ou (e1 O o) aj.le
     _=5*D6*(X:G)^(-Jd):=by ring
     _<=C7*(X:G)^(-Jd):=
         Om (b2 _ _) (by positivity)
 · push Not at qF
   have qJ:(A:G)^((1:G)/2)<=|t| :=by rwa[b9 K7]
   have qK: |t| <=(A:G)^Ox:=by
    rw[b9 K7]
    have sG:1+l/2<=(Ox:G)*(l/4):=by
      have:=Om X6 (show (0:G)<=l/4 by linarith)
      have qq:(4/l+2)*(l/4)=1+l/2:=by field_simp[Ja.ne'];ring
      linarith
    have hpow_ge:(2:G)^Ox*(X:G)<=((X:G)^(l/4))^Ox:=by
      calc (2:G)^Ox*(X:G)
          <=(X:G)^(l/2)*(X:G):=
            Om bj AG.le
        _=(X:G)^(1+l/2):=by rw[add_comm,c2 AG,c6]
        _<=(X:G)^((Ox:G)*(l/4)):=
            Ok D8 sG
        _=((X:G)^(l/4))^Ox:=by rw[<- b8,<-c7 AG.le,f3]
    have el:(X:G)<=((1/2:G)*(X:G)^(l/4))^Ox:=by
      rw[m8,i3,inv_pow,<-div_eq_inv_mul,OD (by positivity)]
      linarith
    exact a6 M3 (a6 el (OH (by positivity) nj Ox))
   have Y3:=aA A A N' t zQ u8 vO vz qJ qK
   have ni:(A:G)^(-JX)<=(2:G)^JX*(X:G)^(-Jd):=by
    have O:(A:G)^(-JX)<=((1/2:G)*(X:G)^(l/4))^(-JX):=
      f8 (by positivity) nj (by linarith)
    have o:((1/2:G)*(X:G)^(l/4))^(-JX)=
        (2:G)^JX*(X:G)^(-(l*JX/4)):=by
      rw[p1 (by norm_num) (by positivity),
        <-c7 AG.le,show (l/4)*(-JX)= -(l*JX/4) by ring,
        i3,inv_rpow (by norm_num:(0:G)<=2),
        <-o9 (by norm_num:(0:G)<=2),z0]
    have h3:(X:G)^(-(l*JX/4))<=(X:G)^(-Jd):=
      Ok D8 (A8 (j6 _ _))
    calc (A:G)^(-JX)
        <=(2:G)^JX*(X:G)^(-(l*JX/4)):=by linarith
      _<=(2:G)^JX*(X:G)^(-Jd):=
          Ou h3 (by positivity)
   calc ‖∑a∈Ioc A N',((1:G)/(a:G):Z)*AV t a‖
       <=H1*(A:G)^(-JX):=Y3
     _<=H1*((2:G)^JX*(X:G)^(-Jd)):=
         Ou ni ay.le
     _=H1*(2:G)^JX*(X:G)^(-Jd):=by ring
     _<=C7*(X:G)^(-Jd):=
         Om (b4 _ _) (by positivity)
def Dq {l JX D6 H1:G} {Ox X:ℕ} {t:G} (Ja:0< l) (Jb:l< 1/4) (aj:0< D6) (ay:0< H1) (MX:0< JX) (X6:4/l+2<=(Ox:G)) (bB: ∀(M N:ℕ) (s:G),1<=M->M<=N->s≠0-> ‖∑n∈Ioc M N,((1:G)/(n:G):Z)*AV s n‖ <= D6*(1/ |s| +(1+ |s|)/(M:G))) (aA: ∀(KK M N:ℕ) (s:G), 4<=KK->KK<=M->M<=N->N<=2*KK-> (KK:G)^((1:G)/2)<=|s| ->|s| <=(KK:G)^Ox-> ‖∑n∈Ioc M N,((1:G)/(n:G):Z)*AV s n‖ <=H1*(KK:G)^(-JX)) (I0:16<=(X:G)^(l/4)) (bj:(2:G)^Ox<=(X:G)^(l/2)) (H9: ∑p∈BI X l,(1:G)/(p:G)<=3) (L3:(X:G)^(l/8)<=t) (M3:t<=(X:G)): ‖AN (Ai X l) X t‖ <= 9*max (5*D6) (H1*(2:G)^JX)* (X:G)^(-(min (l/8) (l*JX/4))):=by
 have D8:(1:G)<=(X:G):=by
  by_contra hlt;push Not at hlt;have hX0:X=0:=by exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast hlt)
  subst hX0;simp[s0 (by linarith:l/4≠0)] at I0
  linarith
 have Q5:1<=X:=by exact_mod_cast D8
 have dd:4<=(X:G)^(l/2):=
  a6 (by linarith:(4:G)<=(X:G)^(l/4))
    (Ok D8 (by linarith))
 set C7:G:=max (5*D6) (H1*(2:G)^JX);set Jd:G:=min (l/8) (l*JX/4);have ey:0<=C7:=a6 (by positivity) (b2 _ _)
 have K1: ∀p∈BI X l,
    ‖∑a∈Ioc (BF X l p) (BT X l p),
      ((1:G)/(a:G):Z)*AV t a‖ <=3*C7*(X:G)^(-Jd):=by
  intro p F;have ri:2<=p:=(a3.mp F).2.two_le;set M:=BF X l p;set N:=BT X l p;by_cases hMN:M< N
  · have qj:16<=⌊(X:G)^(l/4)⌋₊ :=Gt I0
    have hM16:16<=M:=a6 qj (b2 _ _)
    have vB:(1/2:G)*(X:G)^(l/4)<=(M:G):=by have hlt:=Go ((X:G)^(l/4));have hle:(⌊(X:G)^(l/4)⌋₊ :G)<=(M:G):=Nat.cast_le.mpr (b2 _ _);linarith
    have yn:N<=8*M:=Dt ri qj hMN
    rw[Ds yn]
    have eX: ∀A:ℕ,M<=A->
        ‖∑a∈Ioc A (min N (2*A)), ((1:G)/(a:G):Z)*AV t a‖ <=
          C7*(X:G)^(-Jd):=by
      intro A zD;by_cases hle:A<=min N (2*A)
      · exact Dr Ja aj ay MX X6 bB aA D8 bj
          (by omega) hle (j6 _ _)
          (a6 vB (Nat.cast_le.mpr zD)) L3 M3
      · push Not at hle
        rw[g6 hle.le,l3,n6]
        positivity
    have tg:=eX M u8
    have hp2': ‖∑a∈Ioc (2*M) (min N (4*M)),
        ((1:G)/(a:G):Z)*AV t a‖ <=C7*(X:G)^(-Jd):=by
      simpa[show 2*(2*M)=4*M by ring] using eX (2*M) (by omega)
    have hp3: ‖∑a∈Ioc (4*M) (min N (8*M)),
        ((1:G)/(a:G):Z)*AV t a‖ <=C7*(X:G)^(-Jd):=by
      simpa[show 2*(4*M)=8*M by ring] using eX (4*M) (by omega)
    have tz:=g9
      ((∑a∈Ioc M (min N (2*M)), ((1:G)/(a:G):Z)*AV t a)+
       ∑a∈Ioc (2*M) (min N (4*M)), ((1:G)/(a:G):Z)*AV t a)
      (∑a∈Ioc (4*M) (min N (8*M)), ((1:G)/(a:G):Z)*AV t a)
    have htri2:=g9
      (∑a∈Ioc M (min N (2*M)), ((1:G)/(a:G):Z)*AV t a)
      (∑a∈Ioc (2*M) (min N (4*M)), ((1:G)/(a:G):Z)*AV t a)
    linarith
  · push Not at hMN
    rw[g6 hMN,l3,n6]
    positivity
 rw[Cy Ja Jb dd Q5 t]
 calc ‖∑p∈BI X l,
         ((1/(p:G):G):Z)*AV t p*
           ∑a∈Ioc (BF X l p) (BT X l p),
             ((1:G)/(a:G):Z)*AV t a‖
     <=∑p∈BI X l,
         ‖((1/(p:G):G):Z)*AV t p*
           ∑a∈Ioc (BF X l p) (BT X l p),
             ((1:G)/(a:G):Z)*AV t a‖ :=f0 _ _
   _<=∑p∈BI X l,
         ((1:G)/(p:G))*(3*C7*(X:G)^(-Jd)):=by
       refine a2 fun p F=>?_
       rw[d0,d0,Gl,c4,
         c1 (by positivity:(0:G)<=1/(p:G)),Df,e3]
       exact Ou (K1 p F) (by positivity)
   _=(∑p∈BI X l,(1:G)/(p:G))*(3*C7*(X:G)^(-Jd)):=
       (n8 ..).symm
   _<=3*(3*C7*(X:G)^(-Jd)):=
       Om H9 (by positivity)
   _=9*C7*(X:G)^(-Jd):=by ring
def Dp {l V JX D6 H1 Y C R:G} {Ox X:ℕ} (On:Set G) (Ja:0< l) (Jb:l< 1/4) (aj:0< D6) (ay:0< H1) (MX:0< JX) (Nl:0< Y) (X6:4/l+2<=(Ox:G)) (KN:V<=min (l/8) (l*JX/4)/2) (bB: ∀(M N:ℕ) (s:G),1<=M->M<=N->s≠0-> ‖∑n∈Ioc M N,((1:G)/(n:G):Z)*AV s n‖ <= D6*(1/ |s| +(1+ |s|)/(M:G))) (aA: ∀(KK M N:ℕ) (s:G), 4<=KK->KK<=M->M<=N->N<=2*KK-> (KK:G)^((1:G)/2)<=|s| ->|s| <=(KK:G)^Ox-> ‖∑n∈Ioc M N,((1:G)/(n:G):Z)*AV s n‖ <=H1*(KK:G)^(-JX)) (I0:16<=(X:G)^(l/4)) (bj:(2:G)^Ox<=(X:G)^(l/2)) (me:4*(9*max (5*D6) (H1*(2:G)^JX))^2/Y<= (X:G)^(min (l/8) (l*JX/4)/2)) (Md:8/Y<=(X:G)) (H9: ∑p∈BI X l,(1:G)/(p:G)<=3) (Jg:1<=C) (K3:R<=(X:G)) (N4:OL On) (J3:On⊆OT C R) (S9: ∀W:OQ G,BM W->(∀t∈W,t∈On)-> (W.card:G)<=(X:G)^(3*V)): ∫t in On∩OW ((X:G)^(l/8)), ‖AN (Ai X l) X t‖ ^2<=Y:=by
 have D8:(1:G)<=(X:G):=by
  by_contra hlt;push Not at hlt;have hX0:X=0:=by exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast hlt)
  subst hX0;simp[s0 (by linarith only[Ja]:l/4≠0)] at I0
  linarith only[I0]
 have Q5:1<=X:=by exact_mod_cast D8
 have AG:(0:G)<(X:G):=by linarith only[D8]
 set D2:G:=(X:G)^(l/8);set Jd:G:=min (l/8) (l*JX/4);set C7:G:=max (5*D6) (H1*(2:G)^JX);have ey:0<=C7:=a6 (by positivity) (b2 _ _)
 obtain ⟨K4,N6,fw,fv,W9,W8,qm⟩ :=
  Cz (CK (Ai X l) X)
    Q5 Jg K3 (N4.inter j4)
    (Set.inter_subset_left.trans J3)
 have en: ∀W:OQ G,BM W->(∀t∈W,t∈On∩OW D2)->
    ∑t∈W,‖AN (Ai X l) X t‖ ^2<=
      (9*C7)^2*(X:G)^(-(Jd/2)):=by
  intro W gE Z6
  have al: ∀t∈W,‖AN (Ai X l) X t‖ ^2<=
      (9*C7)^2*(X:G)^(-(2*Jd)):=by
    intro t ht;have jS:=Z6 t ht;have L3:(X:G)^(l/8)<=t:=a4 jS.2;have M3:t<=(X:G):=a6 (J3 jS.1).2 K3
    have O:=Dq Ja Jb aj ay MX X6 bB aA
      I0 bj H9 L3 M3
    have hsq: ‖AN (Ai X l) X t‖ ^2<=
        (9*C7*(X:G)^(-Jd))^2:=
      OH (d2 _) O 2
    have O4:((X:G)^(-Jd))^2=(X:G)^(-(2*Jd)):=by rw[<- b8,<-c7 AG.le];congr 1;ring
    calc ‖AN (Ai X l) X t‖ ^2
        <=(9*C7*(X:G)^(-Jd))^2:=hsq
      _=(9*C7)^2*((X:G)^(-Jd))^2:=by ring
      _=(9*C7)^2*(X:G)^(-(2*Jd)):=by rw[O4]
  have N1:(W.card:G)<=(X:G)^(3*V):=
    S9 W gE fun t ht=>(Z6 t ht).1
  calc ∑t∈W,‖AN (Ai X l) X t‖ ^2
      <=∑_t∈W,((9*C7)^2*(X:G)^(-(2*Jd))):=a2 al
    _=(W.card:G)*((9*C7)^2*(X:G)^(-(2*Jd))):=by rw[e2,c5]
    _<=(X:G)^(3*V)*((9*C7)^2*(X:G)^(-(2*Jd))):=
        Om N1 (by positivity)
    _=(9*C7)^2*((X:G)^(3*V)*(X:G)^(-(2*Jd))):=by ring
    _=(9*C7)^2*(X:G)^(3*V-2*Jd):=by rw[<- c2 AG,t3]
    _<=(9*C7)^2*(X:G)^(-(Jd/2)):=
        Ou
          (Ok D8 (by linarith only[KN])) (by positivity)
 have mj:=en K4 fw W9;have mi:=en N6 fv W8
 have eI:2*((9*C7)^2*(X:G)^(-(Jd/2)))<=Y/2:=by
  have Mf:0<(X:G)^(Jd/2):=a9 AG _;have F5:4*(9*C7)^2<=Y*(X:G)^(Jd/2):=by simpa[f3] using (OA Nl).mp me
  rw[o9 AG.le,<-i7]
  have H4:2*((9*C7)^2/(X:G)^(Jd/2))=
      (2*(9*C7)^2)/(X:G)^(Jd/2):=by ring
  rw[H4,OA Mf];linarith only[F5]
 have gZ:4/(X:G)<=Y/2:=by rw[OA AG];have h8:8<=(X:G)*Y:=(OA Nl).mp Md;linarith only[h8]
 linarith only[qm,mj,mi,eI,gZ]
theorem Do {l:G} (Ja:0< l) (Jb:l< 1/4): ∃(V Y2:G),0< V/\V< 1/20/\0< Y2/\ ∀{Y C3 C:G},0< Y->Y< 1/4->1<=C3->1<=C-> ∃KG:ℕ,∀{X h:ℕ} {R:G} (L:AC X l V) (On:Set G), KG<=X->C<=R->R<=(X:G)-> L.BW h Y C3-> OL On->On⊆OT C R-> (∀W:OQ G,BM W->(∀t∈W,t∈On)-> (W.card:G)<=(X:G)^(3*V))-> ∫t in On,‖AN (AU L) X t‖ ^2<=Y2*(Y+1/C):=by
 let Ox:ℕ:= ⌈4/l⌉₊ +2;have xG:2<=Ox:=by omega
 have X6:4/l+2<=(Ox:G):=by have qo:4/l<=(⌈4/l⌉₊ :G):=HS (4/l);simp only[Ox,Ij,Nat.cast_ofNat];linarith
 obtain ⟨JX,H1,MX,zK,aA⟩ :=Fl Ox xG;obtain ⟨D6,aj,bB⟩ :=GM;obtain ⟨ac,qz,xK⟩ :=EZ;obtain ⟨F6,mZ,iN⟩ :=DM;obtain ⟨ab,db⟩ :=Dx Ja Jb;let Jd:G:=min (l/8) (l*JX/4);have hη₀_pos:0< Jd:=v8 (by linarith) (by positivity)
 let V:G:=min (1/30) (Jd/2);have KB:0< V:=v8 (by norm_num) (by linarith)
 have NN:V< 1/20:=g5 (j2 _ _) (by norm_num)
 have Mt:3*V<=1/3:=by have:V<=1/30:=j2 _ _;linarith
 have MW:V<=Jd/2:=j6 _ _;let Y2:G:=max (8*ac*F6+4) (228*D6^2);have na:0< Y2:=a1 (by positivity) (b2 _ _)
 refine ⟨V,Y2,KB,NN,na,?_⟩;intro Y C3 C JY LD _hK_cut Jg;let C7:G:=max (5*D6) (H1*(2:G)^JX)
 have htend_eps4:OO (fun X:ℕ=>(X:G)^(l/4)) atTop atTop:=
  (d4 (by linarith:(0:G)< l/4)).comp c0
 have htend_eps8:OO (fun X:ℕ=>(X:G)^(l/8)) atTop atTop:=
  (d4 (by linarith:(0:G)< l/8)).comp c0
 have htend_eps2:OO (fun X:ℕ=>(X:G)^(l/2)) atTop atTop:=
  (d4 (by linarith:(0:G)< l/2)).comp c0
 have Mk:OO (fun X:ℕ=>(X:G)^(Jd/2)) atTop atTop:=
  (d4 (by linarith:(0:G)< Jd/2)).comp c0
 have lF: ∀ᶠ X:ℕ in atTop,
    4<=X/\
    ab<=X/\
    8/Y<=(X:G)/\
    16<=(X:G)^(l/4)/\
    C<=(X:G)^(l/8)/\
    (2:G)^Ox<=(X:G)^(l/2)/\
    4*(9*C7)^2/Y<=(X:G)^(Jd/2):=by
  filter_upwards[u4 4,
    u4 ab,
    c0.eventually_ge_atTop (8/Y),
    htend_eps4.eventually_ge_atTop 16,
    htend_eps8.eventually_ge_atTop C,
    htend_eps2.eventually_ge_atTop ((2:G)^Ox),
    Mk.eventually_ge_atTop (4*(9*C7)^2/Y)]
    with X O o h3 h4 h5 h6 h7
  exact ⟨O,o,h3,h4,h5,h6,h7⟩
 rw[s3] at lF;obtain ⟨KG,Kv⟩ :=lF;refine ⟨KG,fun {X h R} L On hX _hT K3 hB N4 J3 S9=>?_⟩;obtain ⟨mh,sj,Me,I0,KR,bj,me⟩ :=Kv X hX;have H9: ∑p∈BI X l,(1:G)/(p:G)<=3:=db X sj
 have iG:OJ (fun t:G=>‖AN (AU L) X t‖ ^2) On:=
  (((CK (AU L) X).norm).pow 2).integrableOn_Icc.mono_set J3
 have hint_all:OJ (fun t:G=>‖AN (Ai X l) X t‖ ^2) On:=
  (((CK (Ai X l) X).norm).pow 2).integrableOn_Icc.mono_set J3
 have hint_bad:OJ (fun t:G=>‖AN (Aa L) X t‖ ^2) On:=
  (((CK (Aa L) X).norm).pow 2).integrableOn_Icc.mono_set J3
 have ds:
    ∫t in On,‖AN (AU L) X t‖ ^2<=
      2*(∫t in On,‖AN (Ai X l) X t‖ ^2)+
      2*(∫t in On,‖AN (Aa L) X t‖ ^2):=by
  have K5: ∫t in On,‖AN (AU L) X t‖ ^2<=
      ∫t in On,(2* ‖AN (Ai X l) X t‖ ^2+
        2* ‖AN (Aa L) X t‖ ^2):=by
    refine e4 iG
      ((hint_all.const_mul 2).add (hint_bad.const_mul 2)) N4 fun t _=>?_
    rw[EB L t];exact EA _ _
  rw[z4 (hint_all.const_mul 2) (hint_bad.const_mul 2),
    d9,d9] at K5
  exact K5
 have bF:(1/(X:G))* ∑n∈Icc X (4*X),Aa L n<=F6*Y:=
  iN L Ja Jb JY (by linarith) (by linarith) hB.BR hB.fz hB.pq
 have hBad_int: ∫t in On,‖AN (Aa L) X t‖ ^2<=(4*ac*F6+1)*Y:=
  Dz L On qz mZ
    (fun W a hW af=>xK X W a mh hW af)
    bF mh Mt JY
    (a6 (b3 (by norm_num) JY.le) Me)
    Jg K3 N4 J3 S9
 set D2:G:=(X:G)^(l/8)
 have ml:On=(On∩Oe D2)∪(On∩OW D2):=by
  ext t;simp only[Iv,Ig,Set.mem_Iic,JD];constructor
  · intro ht
    rcases x3 t D2 with hle | hgt
    · exact Or.inl ⟨ht,hle⟩
    · exact Or.inr ⟨ht,hgt⟩
  · rintro (⟨ht,_⟩ | ⟨ht,_⟩)<;> exact ht
 have pc:Disjoint (On∩Oe D2) (On∩OW D2):=by rw[HI];intro t ao tf;exact not_lt.mpr (Set.mem_Iic.mp ao.2) (Set.mem_Ioi.mp tf.2)
 have hAll_split:
    ∫t in On,‖AN (Ai X l) X t‖ ^2=
      (∫t in On∩Oe D2,‖AN (Ai X l) X t‖ ^2)+
      (∫t in On∩OW D2,‖AN (Ai X l) X t‖ ^2):=by
  conv_lhs=>rw[ml]
  exact n9 pc (N4.inter j4)
    (hint_all.mono_set JC) (hint_all.mono_set JC)
 have hAll_mid:
    ∫t in On∩Oe D2,‖AN (Ai X l) X t‖ ^2<=114*D6^2*(1/C):=
  Du On Ja Jb aj bB (by linarith) KR H9 Jg N4 J3
 have hAll_hi:
    ∫t in On∩OW D2,‖AN (Ai X l) X t‖ ^2<=Y:=
  Dp On Ja Jb aj zK MX JY X6 MW bB aA
    I0 bj me Me H9 Jg K3 N4 J3 S9
 have qA:8*ac*F6+4<=Y2:=b2 _ _;have zM:228*D6^2<=Y2:=b4 _ _;have Le:0<=1/C:=by positivity
 calc ∫t in On,‖AN (AU L) X t‖ ^2
     <=2*(∫t in On,‖AN (Ai X l) X t‖ ^2)+
         2*(∫t in On,‖AN (Aa L) X t‖ ^2):=ds
   _<=2*(114*D6^2*(1/C)+Y)+2*((4*ac*F6+1)*Y):=by linarith
   _=(8*ac*F6+4)*Y+(228*D6^2)*(1/C):=by ring
   _<=Y2*Y+Y2*(1/C):=
       e1 (Om qA JY.le)
         (Om zM Le)
   _=Y2*(Y+1/C):=by ring
end Erdos1201.Ws54
namespace Erdos1201.Ws54
def Dn {t:G} (cn:0<=t) (ao:t<=1/2): exp t<=1+2*t:=by
 have O:1-t<=exp (-t):=by have:=f6 (-t);linarith
 have I5:0< 1-t:=by linarith
 have hexp_pos:0< exp t:=f5 t
 have Q2:(1-t)*exp t<=1:=by
  calc (1-t)*exp t
      <=exp (-t)*exp t:=Om O hexp_pos.le
    _=exp (-t+t):=(u3 (-t) t).symm
    _=1:=by simp
 have dx:1<=(1-t)*(1+2*t):=by nlinarith
 have hle:(1-t)*exp t<=(1-t)*(1+2*t):=Q2.trans dx;exact le_of_mul_le_mul_left hle I5
def Dm {X h:ℕ} {l V:G} (L:AC X l V) (Ja:0< l) (Jb:l< 1/4) (hh:1<=h) (em:2*h<=X) (sk:4<=(X:G)^(l/2)) {n:ℕ} (T:n∈q1 X (4*h) l) {u:G} (hu:u∈OY (log (n:G)) (log ((n:G)+1))): AZ (AU L) X ((h:G)/(2*(X:G))) (exp u)=0:=by
 have hn_mem:=a3.mp T;have R1:=k0.mp hn_mem.1;have rl:=hn_mem.2
 have AG:(0:G)<(X:G):=by
  have:0< X:=by omega
  exact_mod_cast this
 have F3:(0:G)<(n:G):=by
  have:0< n:=by omega
  exact_mod_cast this
 have jG:(n:G)<=exp u:=by have:=exp_le_exp.mpr hu.1;rwa[g4 F3] at this
 have tq:exp u<(n:G)+1:=by
  have:=exp_lt_exp.mpr hu.2;rwa[g4 (by linarith)] at this
 set JT:G:=(h:G)/(2*(X:G));have LF:0<=JT:=by positivity
 have MY:JT<=1/2:=by
  dsimp only[JT];rw[OA (by positivity)]
  have h2h:(2*h:G)<=(X:G):=by exact_mod_cast em
  linarith
 unfold AZ
 suffices aI:
    ∑m∈(Icc X (4*X)).filter
      (fun (m:ℕ)=>exp u<(m:G)/\(m:G)<=exp u*exp JT),
      AU L m/(m:G)=0 by rw[aI,p0]
 refine n4 fun m hm=>?_;have hm_f:=a3.mp hm;have dM:exp u<(m:G):=hm_f.2.1;have ae:(m:G)<=exp u*exp JT:=hm_f.2.2;have hn_lt_m:n< m:=by have:(n:G)<(m:G):=g5 jG dM;exact_mod_cast this
 have hm_le_nk:m<=n+4*h:=by
  have E7:=Dn LF MY
  have O:exp u*exp JT<=((n:G)+1)*(1+2*JT):=by
    exact b1 tq.le E7 (f5 _).le (by linarith)
  have o:2*JT=(h:G)/(X:G):=by dsimp only[JT];field_simp
  have h3:((n:G)+1)*(1+2*JT)<=(n:G)+1+2*(h:G):=by
    rw[o]
    have rm:(n:G)+1<=2*(X:G):=by
      have:n+1<=2*X:=by omega
      exact_mod_cast this
    have I6:((n:G)+1)*((h:G)/(X:G))<=2*(h:G):=by
      calc ((n:G)+1)*((h:G)/(X:G))
          <=(2*(X:G))*((h:G)/(X:G)):=
            Om rm (by positivity)
        _=2*(h:G):=by field_simp
    linarith
  have h4:(m:G)<=(n:G)+4*(h:G):=by
    have hh_real:(1:G)<=(h:G):=by exact_mod_cast hh
    linarith
  have h5:(m:G)<=((n+4*h:ℕ):G):=by push_cast;linarith
  exact_mod_cast h5
 have oA:AU L m=0:=by
  by_contra hne
  have tj:AU L m=1:=by
    unfold AU at hne⊢;split_ifs at hne⊢
    · rfl
    · exact False.elim (hne rfl)
  obtain ⟨p,C8,Y7,pY⟩ :=Eo L Ja Jb sk tj;have lq:m-n<=4*h:=by omega
  have lW:n+(m-n)=m:=by omega
  have gf:=rl (m-n) lq p C8 (by rwa[lW])
  linarith
 rw[oA,zero_div]
def Dl {X:ℕ} {l V:G} (L:AC X l V) (δ x:G): AZ (AU L) X δ x=AZ (Ai X l) X δ x-AZ (Aa L) X δ x:=by unfold AZ;rw[<- mul_sub,<-j8];congr 1;refine a0 rfl fun n _=>?_;unfold Aa;ring
def Dk {X k:ℕ} {l V U μ cl:G}
  (L:AC X l V)
  (hX:1<=X) (LC:0< U) (NB:0< μ)
  (NY:(2:G)/U<=(X:G))
  (Q8: ∑m∈Icc X (4*X),Aa L m<=cl):
  let Y1:OQ ℕ:=(q1 X k l).filter fun n=>
    ∃u∈OY (log (n:G)) (log ((n:G)+1)),
      μ< AZ (Aa L) X U (exp u)
  (Y1.card:G)<=(5/μ)*cl:=by
 intro Y1;have AG:(0:G)<(X:G):=by exact_mod_cast hX
 have M4: ∀n∈Y1,
    μ*U*(X:G)<=
      ∑m∈Icc X (4*X),
        if (n:G)<(m:G)/\(m:G)<=((n:G)+1)*exp U
        then Aa L m else 0:=by
  intro n T;have wM:=a3.mp T;have R1:=k0.mp (a3.mp wM.1).1
  have F3:(0:G)<(n:G):=by
    have:0< n:=by omega
    exact_mod_cast this
  obtain ⟨u,hu,Mo⟩ :=wM.2;have jG:(n:G)<=exp u:=by have:=exp_le_exp.mpr hu.1;rwa[g4 F3] at this
  have tq:exp u<(n:G)+1:=by
    have:=exp_lt_exp.mpr hu.2;rwa[g4 (by linarith)] at this
  unfold AZ at Mo
  have F5:μ*U< ∑m∈(Icc X (4*X)).filter
      (fun (m:ℕ)=>exp u<(m:G)/\(m:G)<=exp u*exp U),
      Aa L m/(m:G):=by have O:=l0 Mo LC;rwa[i3,t6,div_mul_cancel₀ _ LC.ne'] at O
  have uv: ∑m∈(Icc X (4*X)).filter
      (fun (m:ℕ)=>exp u<(m:G)/\(m:G)<=exp u*exp U),
      Aa L m/(m:G)<=
    (1/(X:G))* ∑m∈Icc X (4*X),
      if (n:G)<(m:G)/\(m:G)<=((n:G)+1)*exp U
      then Aa L m else 0:=by
    rw[b5,e7];refine a2 fun m hm=>?_;have um:(X:G)<=(m:G):=by exact_mod_cast (d5.mp hm).1
    split_ifs with O o o
    · rw[i3,t6]
      exact a5 (CX L m) AG um
    · exfalso
      apply o
      exact ⟨g5 jG O.1,
        O.2.trans (Om tq.le (f5 _).le)⟩
    · exact i4 (by positivity) (CX L m)
    · simp
  have lN:=Om (F5.le.trans uv) AG.le
  have L0:(1/(X:G))*(∑m∈Icc X (4*X),
      if (n:G)<(m:G)/\(m:G)<=((n:G)+1)*exp U
      then Aa L m else 0)*(X:G)=
    ∑m∈Icc X (4*X),
      if (n:G)<(m:G)/\(m:G)<=((n:G)+1)*exp U
      then Aa L m else 0:=by field_simp
  linarith
 have hsum_all:
    (Y1.card:G)*(μ*U*(X:G))<=
      ∑m∈Icc X (4*X),
        (∑n∈Y1,
          if (n:G)<(m:G)/\(m:G)<=((n:G)+1)*exp U
          then Aa L m else 0):=by
  calc (Y1.card:G)*(μ*U*(X:G))
      = ∑_n∈Y1,(μ*U*(X:G)):=by rw[e2,c5]
    _<=∑n∈Y1,∑m∈Icc X (4*X),
          if (n:G)<(m:G)/\(m:G)<=((n:G)+1)*exp U
          then Aa L m else 0:=a2 M4
    _= ∑m∈Icc X (4*X),∑n∈Y1,
          if (n:G)<(m:G)/\(m:G)<=((n:G)+1)*exp U
          then Aa L m else 0:=g7
 have K1: ∀m∈Icc X (4*X),
    (∑n∈Y1,
      if (n:G)<(m:G)/\(m:G)<=((n:G)+1)*exp U
      then Aa L m else 0)<=
    (5*(X:G)*U)*Aa L m:=by
  intro m hm;rw[<- e7,e2,c5];refine Om ?_ (CX L m);set Ox:ℕ:= ⌊(m:G)*U⌋₊ +2
  have C9:Y1.filter (fun (n:ℕ)=>(n:G)<(m:G)/\(m:G)<=((n:G)+1)*exp U)⊆
      Ico (m-Ox) m:=by
    intro n T;have R7:=(a3.mp T).2;have hnm:n< m:=by exact_mod_cast R7.1
    have bd:1-U<=exp (-U):=by have:=f6 (-U);linarith
    have hm_le_n1:(m:G)*exp (-U)<=(n:G)+1:=by have O:=Om R7.2 (f5 (-U)).le;rw[p9,<-u3,x8,exp_zero,e3] at O;exact O
    have hm_sub:(m:G)-(m:G)*U<=(n:G)+1:=by
      have O:(m:G)*(1-U)<=(m:G)*exp (-U):=
        Ou bd (Gk m)
      linarith
    have qu:(m:G)*U+1<(Ox:G):=by dsimp only[Ox];have am:=Go ((m:G)*U);push_cast;linarith
    have ro:(m:G)-(n:G)<(Ox:G):=by linarith
    have hmn_nat:m-n< Ox:=by have E8:((m-n:ℕ):G)=(m:G)-(n:G):=Gw hnm.le;exact_mod_cast (E8.symm▸ro)
    exact k0.mpr ⟨by omega,hnm⟩
  have O8:(Y1.filter (fun (n:ℕ)=>
      (n:G)<(m:G)/\(m:G)<=((n:G)+1)*exp U)).card<=Ox:=by
    calc _<=(Ico (m-Ox) m).card:=c9 C9
      _=m-(m-Ox):=Nat.card_Ico _ _
      _<=Ox:=by omega
  have gN:(Ox:G)<=5*(X:G)*U:=by
    dsimp only[Ox];have am:(⌊(m:G)*U⌋₊ :G)<=(m:G)*U:=Gm (by positivity)
    have ae:(m:G)<=4*(X:G):=by exact_mod_cast (d5.mp hm).2
    have vT:2<=(X:G)*U:=by have:=(OA LC).mp NY;linarith
    have hmd:(m:G)*U<=4*(X:G)*U:=by nlinarith[ae,LC]
    push_cast;linarith
  exact (Nat.cast_le.mpr O8).trans gN
 have wp:(Y1.card:G)*(μ*U*(X:G))<=(5*(X:G)*U)*cl:=by
  calc (Y1.card:G)*(μ*U*(X:G))
      <=∑m∈Icc X (4*X), (5*(X:G)*U)*Aa L m:=
        hsum_all.trans (a2 K1)
    _=(5*(X:G)*U)* ∑m∈Icc X (4*X),Aa L m:=
        (b5 ..).symm
    _<=(5*(X:G)*U)*cl:=
        Ou Q8 (by positivity)
 have lJ:0< μ*U*(X:G):=by positivity
 rw[<- OD lJ] at wp;have tL:(5*(X:G)*U)*cl/(μ*U*(X:G))=(5/μ)*cl:=by field_simp
 linarith
def Dj {l V η C2 F6 gU Y2 μ E9 Y C U C3:G} {h X:ℕ} (L:AC X l V) (Ja:0< l) (Jb:l< 1/4) (ci:0< C2) (fI: ∀(Oy:G) (N:ℕ) (a:ℕ->Z),0< Oy->1<=N-> ∫t in (-Oy)..Oy,‖Al a N t‖ ^2<=C2*(Oy+(N:G))* ∑n∈Icc 1 N,‖a n‖ ^2) (NT:μ=l/32) (NB:0< μ) (nb:E9=(η/8)*μ^2) (LY:4*(gU+Y2)*Y<=E9/4) (LX:(5*F6*Y)/μ<=η/4) (Jl:0< C) (Kk:4*Y2*(1/C)<=E9/4) (Ji:0< U) (KU:U<=1/2) (Kb:4*(C^3*U^2)<=E9/4) (M7:0< C3) (fL:256*C2*(4/C3+4/C3^2)<=E9/4) (cM:1<=h) (av:16<=X) (em:2*h<=X) (KO:(h:G)/(2*U)<=(X:G)) (ax:C*(h:G)/C3<=(X:G)) (Ku:(2:G)/U<=(X:G)) (da:4<=(X:G)^(l/2)) (aa: ∫t in C..(C3*(X:G)/(h:G)), ‖AN (AU L) X t‖ ^2<= gU*Y+Y2*(Y+1/C)) (lu: ∀x:G,(X:G)<=x->x<=2*(X:G)-> AZ (Ai X l) X U x≥ l/16) (Q8: ∑m∈Icc X (4*X),Aa L m<=F6*Y*(X:G)): (#(q1 X (4*h) l):G)<=(η/2)*(X:G):=by
 have AG:(0:G)<(X:G):=by exact_mod_cast (show 0< X by omega)
 have cL:(0:G)<(h:G):=by exact_mod_cast (show 0< h by omega)
 let JT:G:=(h:G)/(2*(X:G));let R:G:=C3*(X:G)/(h:G);have Lu:0< JT:=by positivity
 have Kp:JT<=U:=by
  show (h:G)/(2*(X:G))<=U;rw[OA (by positivity)]
  have O:=(OA (show (0:G)< 2*U by positivity)).mp KO
  linarith[O]
 have Jn:C<=R:=by show C<=C3*(X:G)/(h:G);rw[OD cL];have O:=(OA M7).mp ax;linarith[O]
 have jm:
    ∫u in log (X:G)..Real.log (2*(X:G)),
      (AZ (AU L) X JT (exp u)-AZ (AU L) X U (exp u))^2<=E9:=by
  have hP:=Es ci
    (fun Oy N a hT hN=>by simpa[Al] using fI Oy N a hT hN)
    (AU L) X JT U C R (by omega) Lu Kp KU Jl Jn
    (Co L) (DP L)
  have qI:1/(R*JT^2*(X:G))<=4/C3:=by
    have G0:R*JT^2*(X:G)=C3*(h:G)/4:=by dsimp only[R,JT];field_simp;ring
    rw[G0]
    have O:C3/4<=C3*(h:G)/4:=by
      have ze:(1:G)<=(h:G):=by exact_mod_cast cM
      nlinarith[M7,ze]
    calc 1/(C3*(h:G)/4)
        <=1/(C3/4):=b0 (by positivity) O
      _=4/C3:=by field_simp
  have qH:1/(R*JT)^2=4/C3^2:=by
    have G0:R*JT=C3/2:=by dsimp only[R,JT];field_simp
    rw[G0];field_simp;ring
  have jR:
      256*C2*(1/(R*JT^2*(X:G))+1/(R*JT)^2)<=E9/4:=by
    calc 256*C2*(1/(R*JT^2*(X:G))+1/(R*JT)^2)
        <=256*C2*(4/C3+4/C3^2):=by
          rw[qH];exact Ou (e1 qI u8) (by positivity)
      _<=E9/4:=fL
  have kC:4*(∫t in C..R,‖AN (AU L) X t‖ ^2)<=E9/2:=by
    have O:4*(∫t in C..R,‖AN (AU L) X t‖ ^2)<=
        4*(gU+Y2)*Y+4*Y2*(1/C):=by
      have o:4*(gU*Y+Y2*(Y+1/C))=
          4*(gU+Y2)*Y+4*Y2*(1/C):=by ring
      linarith[aa,o]
    linarith[O,LY,Kk]
  linarith[hP,Kb,kC,jR]
 set Y1:OQ ℕ:=(q1 X (4*h) l).filter fun n=>
  ∃u∈OY (log (n:G)) (log ((n:G)+1)),
    μ< AZ (Aa L) X U (exp u)
 set dk:OQ ℕ:=(q1 X (4*h) l).filter fun n=>
  ∀u∈OY (log (n:G)) (log ((n:G)+1)),
    AZ (Aa L) X U (exp u)<=μ
 have ne:q1 X (4*h) l⊆dk∪Y1:=by
  intro n T;rw[i0]
  by_cases R7: ∃u∈OY (log (n:G)) (log ((n:G)+1)),
      μ< AZ (Aa L) X U (exp u)
  · right;exact a3.mpr ⟨T,R7⟩
  · left
    refine a3.mpr ⟨T,fun u hu=>?_⟩
    by_contra hgt
    exact R7 ⟨u,hu,z1 hgt⟩
 have fA:(dk.card:G)<=(η/4)*(X:G):=by
  have jV:dk⊆Ico X (2*X):=
    (e0 _ _).trans (e0 _ _)
  have fj: ∀n∈dk,∀u∈OY (log (n:G)) (log ((n:G)+1)),
      AZ (AU L) X JT (exp u)=0/\μ<=AZ (AU L) X U (exp u):=by
    intro n T u hu;have wM:=a3.mp T;have R1:=k0.mp (a3.mp wM.1).1;have jC:=Dm L Ja Jb cM em da wM.1 hu;have F3:(0:G)<(n:G):=by exact_mod_cast (show 0< n by omega)
    have ny:(X:G)<=exp u:=by
      have O:(n:G)<=exp u:=by have:=exp_le_exp.mpr hu.1;rwa[g4 F3] at this
      have o:(X:G)<=(n:G):=by exact_mod_cast R1.1
      linarith[O,o]
    have jF:exp u<=2*(X:G):=by
      have O:exp u<(n:G)+1:=by
        have:=exp_lt_exp.mpr hu.2;rwa[g4 (by linarith[F3])] at this
      have o:(n:G)+1<=2*(X:G):=by
        have:n+1<=2*X:=by omega
        exact_mod_cast this
      linarith[O,o]
    have uI:=lu (exp u) ny jF;have lt:AZ (Aa L) X U (exp u)<=μ:=wM.2 u hu;refine ⟨jC,?_⟩;rw[Dl];linarith[uI,lt,NT]
  have N1:=Er (AU L) X JT U E9 μ dk (by omega) NB
    jV jm fj
  have tL:(2*(X:G))*E9/μ^2=(η/4)*(X:G):=by rw[nb];field_simp;ring
  linarith[N1,tL]
 have jl:(Y1.card:G)<=(η/4)*(X:G):=by
  have O:=Dk (k:=4*h) L (by omega) Ji NB Ku Q8
  calc (Y1.card:G)
      <=(5/μ)*(F6*Y*(X:G)):=O
    _=((5*F6*Y)/μ)*(X:G):=by ring
    _<=(η/4)*(X:G):=Om LX AG.le
 have ag: #(q1 X (4*h) l)<=dk.card+Y1.card:=
  (c9 ne).trans (m7 _ _)
 have fs:(#(q1 X (4*h) l):G)<=(dk.card:G)+(Y1.card:G):=by exact_mod_cast ag
 linarith[fs,fA,jl]
theorem Di: ∀l:G,0< l->l< 1/4->∀η:G,0< η-> ∃k:ℕ,∃KG:ℕ,∀X≥ KG,(#(q1 X k l):G)<=(η/2)*(X:G):=by
 intro l Ja Jb η Mb;obtain ⟨C2,ci,fI⟩ :=Cs;obtain ⟨F6,hCbad,uH⟩ :=DM;obtain ⟨gU,wi,pj⟩ :=EE;obtain ⟨V,Y2,JZ,Je,hCU,mm⟩ :=Do Ja Jb;set μ:G:=l/32;have NB:0< μ:=by dsimp only[μ];positivity
 set E9:G:=(η/8)*μ^2;have qB:0< E9:=by dsimp only[E9];positivity
 set Y:G:=min (1/8) (min (E9/(16*(gU+Y2))) (η*μ/(20*F6)))
 have JY:0< Y:=by
  dsimp only[Y];exact v8 (by norm_num) (v8 (by positivity) (by positivity))
 have LD:Y< 1/4:=g5 (j2 _ _) (by norm_num)
 have LY:4*(gU+Y2)*Y<=E9/4:=by
  have O:Y<=E9/(16*(gU+Y2)):=
    (j6 _ _).trans (j2 _ _)
  have O7:0< 16*(gU+Y2):=by positivity
  have o:=(OD O7).mp O;linarith
 have LX:(5*F6*Y)/μ<=η/4:=by
  have O:Y<=η*μ/(20*F6):=
    (j6 _ _).trans (j6 _ _)
  have O7:0< 20*F6:=by positivity
  have o:=(OD O7).mp O;rw[OA NB];linarith
 set C:G:=max 1 (16*Y2/E9);have Kj:1<=C:=b2 _ _;have Jl:0< C:=by linarith
 have Kk:4*Y2*(1/C)<=E9/4:=by have O:16*Y2/E9<=C:=b4 _ _;have o:16*Y2<=C*E9:=(OA qB).mp O;rw[A3,OA Jl];linarith
 set U:G:=min (1/2) (sqrt (E9/(16*C^3)));have Ji:0< U:=v8 (by norm_num) (sqrt_pos.mpr (by positivity))
 have KU:U<=1/2:=j2 _ _
 have Kb:4*(C^3*U^2)<=E9/4:=by
  have O:U<=sqrt (E9/(16*C^3)):=j6 _ _
  have hsq:U^2<=E9/(16*C^3):=by
    calc U^2<=(sqrt (E9/(16*C^3)))^2:=
          OH Ji.le O 2
      _=E9/(16*C^3):=B5 (by positivity)
  have o:16*C^3*U^2<=E9:=by
    have:=(OD (show (0:G)< 16*C^3 by positivity)).mp hsq
    linarith
  linarith
 set C3:G:=max 1 (8192*C2/E9);have dh:1<=C3:=b2 _ _;have M7:0< C3:=by linarith
 have fL:256*C2*(4/C3+4/C3^2)<=E9/4:=by
  have O:8192*C2/E9<=C3:=b4 _ _;have o:8192*C2<=C3*E9:=(OA qB).mp O
  have eN:1/C3^2<=1/C3:=by
    have mS:C3<=C3^2:=by nlinarith
    exact b0 M7 mS
  have aI:4/C3+4/C3^2<=8/C3:=by
    have:4/C3^2<=4/C3:=by
      calc 4/C3^2=4*(1/C3^2):=by ring
        _<=4*(1/C3):=Ou eN (by norm_num)
        _=4/C3:=by ring
    have h8:4/C3+4/C3=8/C3:=by ring
    linarith
  calc 256*C2*(4/C3+4/C3^2)
      <=256*C2*(8/C3):=Ou aI (by positivity)
    _=(2048*C2)/C3:=by ring
    _<=E9/4:=by rw[OA M7];linarith
 obtain ⟨Lx,hh₀,on⟩ :=Ee Ja Jb JZ Je JY LD dh;set h:ℕ:=max Lx (max 100 ⌈C3⌉₊);have Lr:Lx<=h:=b2 _ _;have hh_ge100:100<=h:=(b2 100 _).trans (b4 _ _);have cM:1<=h:=by omega
 have pC:C3<=(h:G):=
  (HS C3).trans (by exact_mod_cast (b4 100 _).trans (b4 _ _))
 obtain ⟨Lb,MJ⟩ :=on h Lr;obtain ⟨LH,Ln⟩ :=El Ja Jb Ji KU;obtain ⟨Kr,Lc⟩ :=EC Ja Jb JZ Je;obtain ⟨Km,LP⟩ :=mm JY LD dh Kj
 have nU: ∀ᶠ X:ℕ in atTop,16<=(X:G)^(l/4):=
  ((d4 (by positivity:(0:G)< l/4)).comp
    c0).eventually_ge_atTop 16
 obtain ⟨Mc,MK⟩ :=s3.mp nU
 set La:ℕ:=
  max (max 16 (2*h))
    (max ⌈(h:G)/(2*U)⌉₊ (max ⌈C*(h:G)/C3⌉₊ ⌈(2:G)/U⌉₊))
 set KG:ℕ:=max (max Lb LH) (max (max Kr Km) (max Mc La));refine ⟨4*h,KG,fun X hX=>?_⟩;have sl:Lb<=X:=(b2 _ _).trans ((b2 _ _).trans hX);have oZ:LH<=X:=(b4 _ _).trans ((b2 _ _).trans hX)
 have mf:Kr<=X:=
  (b2 _ _).trans ((b2 _ _).trans ((b4 _ _).trans hX))
 have ji:Km<=X:=
  (b4 _ _).trans ((b2 _ _).trans ((b4 _ _).trans hX))
 have md:16<=(X:G)^(l/4):=
  MK X ((b2 _ _).trans ((b4 _ _).trans ((b4 _ _).trans hX)))
 have bi:La<=X:=
  (b4 _ _).trans ((b4 _ _).trans ((b4 _ _).trans hX))
 have av:16<=X:=(b2 _ _).trans ((b2 _ _).trans bi);have em:2*h<=X:=(b4 _ _).trans ((b2 _ _).trans bi)
 have KO:(h:G)/(2*U)<=(X:G):=
  (HS _).trans
    (by exact_mod_cast (b2 _ _).trans ((b4 _ _).trans bi))
 have ax:C*(h:G)/C3<=(X:G):=
  (HS _).trans
    (by exact_mod_cast ((b2 _ _).trans ((b4 _ _).trans ((b4 _ _).trans bi))))
 have Ku:(2:G)/U<=(X:G):=
  (HS _).trans
    (by exact_mod_cast ((b4 _ _).trans ((b4 _ _).trans ((b4 _ _).trans bi))))
 have AG:(0:G)<(X:G):=by exact_mod_cast (show 0< X by omega)
 have D8:(1:G)<=(X:G):=by exact_mod_cast (show 1<=X by omega)
 have cL:(0:G)<(h:G):=by exact_mod_cast (show 0< h by omega)
 have oY:4<=(X:G)^(l/4):=by linarith
 have da:4<=(X:G)^(l/2):=by
  have O:(X:G)^(l/4)<=(X:G)^(l/2):=
    Ok D8 (by linarith)
  linarith
 obtain ⟨L,hB⟩ :=MJ X sl;set R:G:=C3*(X:G)/(h:G);have Jn:C<=R:=by dsimp only[R];rw[OD cL];have O:=(OA M7).mp ax;linarith[O]
 have U5:R<=(X:G):=by dsimp only[R];rw[OA cL];nlinarith[pC,AG]
 have mo:R*(L.Q L.y:G)<=(X:G):=by
  dsimp only[R];have hQ:=hB.sz
  calc C3*(X:G)/(h:G)*(L.Q L.y:G)
      <=C3*(X:G)/(h:G)*((h:G)/C3):=
        Ou hQ (by positivity)
    _=(X:G):=by field_simp
 have aa:
    ∫t in C..R,‖AN (AU L) X t‖ ^2<=gU*Y+Y2*(Y+1/C):=by
  have O:=pj L Ja Jb JZ Je JY LD dh Kj Jn U5
    mo md hB
  have sp: ∀W:OQ G,BM W->(∀t∈W,t∈Bh L C R)->
      (W.card:G)<=(X:G)^(3*V):=
    Lc X h Y C3 C R L mf JY LD dh Kj Jn U5 hB
  have o:=LP L (Bh L C R) ji Jn U5 hB
    (DG L C R) (DF L C R) sp
  linarith[O,o]
 have Q8: ∑m∈Icc X (4*X),Aa L m<=F6*Y*(X:G):=by
  have O:=uH L Ja Jb JY (by linarith[LD]) oY hB.BR hB.fz hB.pq
  have o:=Om O AG.le
  have L0:(1/(X:G))*(∑m∈Icc X (4*X),Aa L m)*(X:G)=
      ∑m∈Icc X (4*X),Aa L m:=by field_simp
  linarith[o,L0]
 exact Dj L Ja Jb ci fI rfl NB rfl LY LX Jl Kk
  Ji KU Kb M7 fL cM av em KO ax Ku da
  aa (Ln X oZ) Q8
theorem Dh:
  ∀(l:G),l> 0->∀(η:EReal),η> 0->∃k:ℕ,
    atTop.liminf (fun x:ℕ=>
      (((OZ (· ∈q0 l k) x:G)/(x:G)):EReal))≥(1-η:EReal):=
 q9 Di
end Erdos1201.Ws54
open Erdos1201 Nat Filter Finset
open scoped Classical
open Erdos1201.Ws54
theorem OMA.solution:OMA.R_Erdos1201_erdos_1201_R2.H2:=by
 change ∀(l:G),l> 0->∀(m:ℕ),1<=m->∃k X:ℕ,∀x≥ X,
  (m-1)*x<=m*OZ (· ∈Erdos1201Set l k) x
 intro l NQ m hm
 have h: ∀(l:G),l> 0->∀(η:EReal),η> 0->∃k:ℕ,
    atTop.liminf (fun x:ℕ=>
      (((OZ (· ∈Erdos1201Set l k) x:G)/(x:G)):EReal))≥(1-η:EReal):=by
  intro l NQ η Mb;obtain ⟨k,hk⟩ :=Ws54.Dh l NQ η Mb;exact ⟨k,by simpa[Erdos1201.Ws54.q0,Erdos1201.Erdos1201Set] using hk⟩
 let η:EReal:=((1/(2*(m:G)):G):EReal)
 have Mb:0< η:=by
  dsimp[η];exact EReal.coe_pos.mpr (by positivity)
 obtain ⟨k,hk⟩ :=h l NQ η Mb;let b:EReal:=((1-(1:G)/(m:G):G):EReal);have Nr:(1:EReal)-η=((1-(1:G)/(2*(m:G)):G):EReal):=by dsimp[η]
 have lT:b<(1-η:EReal):=by
  rw[Nr]
  change ((1-(1:G)/(m:G):G):EReal)<
    ((1-(1:G)/(2*(m:G)):G):EReal)
  rw[JG];have T6:(0:G)< m:=by exact_mod_cast hm
  have O:(1:G)/(2*(m:G))< 1/(m:G):=by field_simp[T6.ne'];nlinarith[T6]
  linarith
 have xp:atTop.IsBoundedUnder (· ≥ ·)
    (fun x:ℕ=>(((OZ (· ∈Erdos1201Set l k) x:G)/(x:G)):EReal)):=by refine isBoundedUnder_of_eventually_ge (a:=(0:EReal)) ?_;filter_upwards with x;exact EReal.coe_nonneg.mpr (f9 (Gk _) (Gk _))
 have uY:b< atTop.liminf (fun x:ℕ=>
      (((OZ (· ∈Erdos1201Set l k) x:G)/(x:G)):EReal)):=
  a1 lT hk
 obtain ⟨X0,hX0⟩ :=s3.mp (eventually_lt_of_lt_liminf uY xp);refine ⟨k,max X0 1,?_⟩;intro x e;have bu:X0<=x:=a6 (b2 _ _) e;have eF:1<=x:=a6 (b4 _ _) e;have hlt:=hX0 x bu
 have kg:(1-(1:G)/(m:G))<
    (OZ (· ∈Erdos1201Set l k) x:G)/(x:G):=by dsimp[b] at hlt;exact EReal.coe_lt_coe_iff.mp hlt
 have T6:(0:G)< m:=by exact_mod_cast hm
 have tp:(0:G)< x:=by exact_mod_cast eF
 have wm:(x:G)≠0:=by positivity
 have hq:=l0 kg tp;field_simp[wm] at hq
 have hrealm:(((m-1)*x:ℕ):G)<
    ((m*OZ (· ∈Erdos1201Set l k) x:ℕ):G):=by
  have O:((m-1:ℕ):G)=(m:G)-1:=by rw[Gw hm,Hs]
  rw[Gy,Gy,O];exact hq
 exact_mod_cast hrealm.le
