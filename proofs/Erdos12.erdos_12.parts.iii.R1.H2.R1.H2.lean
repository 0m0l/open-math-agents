import OMAReductions.R_Erdos12_erdos_12_parts_iii_R1_H2_R1
import Mathlib
-- Root proof from proofs/Erdos12.erdos_12.parts.iii.lean on main (credit to its authors), final theorem dropped; new step proof at the end.
/-! Reciprocal sum convergence for good sets. -/
alias Qa:=Finset.mem_filter
alias Qb:=Real.rpow_mul
alias Qc:=Nat.le_of_dvd
alias Qd:=lt_of_lt_of_le
alias Qe:=Real.rpow_add
alias Qf:=Nat.pos_of_ne_zero
alias Qg:=abs_of_pos
alias Qh:=sq_nonneg
alias Qi:=Nat.mul_div_cancel'
alias Qj:=norm_sum_le
alias Qk:=abs_of_nonneg
alias Ql:=Nat.pow_le_pow_right
alias Qm:=Nat.mul_le_mul_right
alias Qn:=Real.rpow_lt_rpow_of_exponent_lt
alias Qo:=le_max_right
alias Qp:=Nat.lt_floor_add_one
alias Qq:=if_neg
alias Qr:=le_max_left
alias Qs:=Real.rpow_neg
alias Qt:=Nat.gcd_dvd_right
alias Qu:=Finset.card_le_card
alias Qv:=Finset.mem_singleton
alias Qw:=Nat.gcd_pos_of_pos_left
alias Qx:=Finset.prod_filter_mul_prod_filter_not
alias Qy:=Nat.mul_div_right
alias Qz:=Finset.sum_eq_zero
alias Q0:=if_pos
alias Q1:=Finset.sum_fiberwise_of_maps_to
alias Q2:=dvd_mul_right
alias Q3:=Nat.floor_le
alias Q4:=Finset.sum_insert
alias Q5:=div_le_one
alias Q6:=Nat.div_pos
alias Q7:=Nat.add_le_add_right
alias Q8:=Real.log_nonneg
alias Q9:=Finset.sum_sub_distrib
alias QA:=Nat.prime_dvd_prime_iff_eq
alias QB:=ArithmeticFunction.moebius_eq_or
alias QC:=Finset.prod_dvd_prod_of_subset
alias QD:=Finset.mem_range
alias QE:=Finset.mem_image
alias QF:=Nat.totient_pos
alias QG:=Nat.mul_pos
alias QH:=Int.emod_nonneg
alias QI:=mul_one_div_cancel
alias QJ:=Finset.sum_mul_sq_le_sq_mul_sq
alias QK:=Real.log_pos
alias QL:=Int.one_le_abs
alias QM:=le_trans
alias QN:=Finset.sum_filter_add_sum_filter_not
alias QO:=Nat.squarefree_mul_iff
alias QP:=Nat.le_floor
alias QQ:=Real.log_le_log
alias QR:=Nat.cast_prod
alias QS:=Real.mul_rpow
alias QT:=Nat.div_mul_cancel
alias QU:=mul_pos
alias QV:=Finset.single_le_sum
alias QW:=Nat.div_le_self
alias QX:=Finset.prod_coe_sort
alias QY:=Real.exp_pos
alias QZ:=Nat.mul_div_le
alias Za:=Finset.prod_pos
alias Zb:=Finset.mem_insert_of_mem
alias Zc:=one_div_mul_cancel
alias Zd:=Finset.dvd_prod_of_mem
alias Ze:=Complex.re_le_norm
alias Zf:=Finset.sum_image
alias Zg:=Int.mul_ediv_add_emod
alias Zh:=Real.rpow_le_rpow_of_nonpos
alias Zi:=Finset.prod_le_prod
alias Zj:=Nat.one_le_pow
alias Zk:=Nat.div_le_div_right
alias Zl:=Finset.disjoint_left
alias Zm:=sq_le_sq'
alias Zn:=Real.exists_rat_abs_sub_le_and_den_le
alias Zo:=Nat.gcd_dvd_left
alias Zp:=Finset.sum_eq_single
alias Zq:=Nat.add_le_add_left
alias Zr:=Real.sqrt_nonneg
alias Zs:=Nat.lt_pow_succ_log_self
alias Zt:=Real.sq_sqrt
alias Zu:=Nat.le_self_pow
alias Zv:=Nat.lcm_ne_zero
alias Zw:=Nat.prod_factorization_pow_eq_self
alias Zx:=Nat.mod_lt
alias Zy:=Nat.div_dvd_of_dvd
alias Zz:=zero_le_one
alias Z0:=Real.pi_pos
alias Z1:=Nat.pos_of_mem_divisors
alias Z2:=pow_pos
alias Z3:=mul_pow
alias Z4:=lt_trans
alias Z5:=lt_of_le_of_ne
alias Z6:=le_of_mul_le_mul_left
alias Z7:=Finset.prod_const
alias Z8:=Nat.mod_eq_of_lt
alias Z9:=Fintype.prod_sum
alias ZA:=Finset.mem_erase
alias ZB:=abs_sub_round
alias ZC:=Real.div_rpow
alias ZD:=le_antisymm
alias ZE:=Nat.totient_mul
alias ZF:=Nat.div_add_mod
alias ZG:=Nat.mul_le_mul_left
alias ZH:=le_refl
alias ZI:=Nat.cast_sub
alias ZJ:=Real.log_le_sub_one_of_pos
alias ZK:=Nat.coprime_primes
alias ZL:=Int.emod_lt_of_pos
alias ZM:=Finset.add_sum_erase
alias ZN:=ArithmeticFunction.moebius_ne_zero_iff_squarefree
alias ZO:=mul_le_mul_of_nonneg_left
alias ZP:=Nat.eq_of_mul_eq_mul_left
alias ZQ:=min_le_left
alias ZR:=geom_sum_eq
alias ZS:=Nat.zero_le
alias ZT:=Nat.le_ceil
alias ZU:=Finset.mem_insert_self
alias ZV:=Finset.prod_eq_zero
alias ZW:=pow_succ
alias ZX:=Real.one_le_rpow
alias ZY:=Nat.mem_divisors
alias ZZ:=Nat.le_mul_of_pos_right
alias Xa:=Nat.dvd_of_mem_divisors
alias Xb:=Finset.mem_sdiff
alias Xc:=Finset.sum_range_succ
alias Xd:=Finset.card_insert_le
alias Xe:=mul_sub
alias Xf:=mul_lt_mul_of_pos_left
alias Xg:=abs_lt
alias Xh:=Nat.sub_le
alias Xi:=Finset.filter_subset
alias Xj:=lt_or_gt_of_ne
alias Xk:=Real.rpow_zero
alias Xl:=Real.geom_mean_le_arith_mean2_weighted
alias Xm:=Finset.card_image_le
alias Xn:=norm_zero
alias Xo:=inv_pow
alias Xp:=Finset.sum_le_sum_of_subset_of_nonneg
alias Xq:=Finset.mem_of_mem_erase
alias Xr:=Finset.card_image_of_injective
alias Xs:=one_div_mul_one_div
alias Xt:=Nat.pow_log_le_self
alias Xu:=Nat.pow_le_pow_left
alias Xv:=Nat.lt_two_pow_self
alias Xw:=Finset.sum_product'
alias Xx:=Nat.squarefree_iff_prime_squarefree
alias Xy:=Finset.mem_powerset
alias Xz:=Finset.mem_attach
alias X0:=inv_nonneg
alias X1:=Real.sin_nonneg_of_nonneg_of_le_pi
alias X2:=zero_dvd_iff
alias X3:=dvd_mul_left
alias X4:=div_pos
alias X5:=Real.sqrt_le_sqrt
alias X6:=Rat.cast_def
alias X7:=Finset.sum_eq_zero_iff_of_nonneg
alias X8:=Finset.card_sdiff_add_card_inter
alias X9:=Finset.prod_insert
alias XA:=Nat.le_add_right
alias XB:=norm_sub_le
alias XC:=norm_add_le
alias XD:=Nat.zero_lt_one
alias XE:=Nat.lcm_dvd_mul
alias XF:=inv_inv
alias XG:=Real.log_pow
alias XH:=Finset.sum_subset
alias XI:=mul_le_mul_of_nonneg_right
alias XJ:=lt_of_le_of_lt
alias XK:=div_self
alias XL:=abs_of_neg
alias XM:=Nat.mul_lt_mul_of_pos_left
alias XN:=Nat.mul_le_mul
alias XO:=Nat.add_le_add
alias XP:=Finset.sum_bij
alias XQ:=Finset.mem_coe
alias XR:=Finset.inter_subset_right
alias XS:=Finset.abs_sum_le_sum_abs
alias XT:=sq_pos_of_pos
alias XU:=one_div_le_one_div_of_le
alias XV:=Real.pi_lt_d2
alias XW:=Nat.exists_prime_and_dvd
alias XX:=Int.cast_zero
alias XY:=pow_succ'
alias XZ:=mul_lt_mul''
alias Wa:=max_eq_right
alias Wb:=map_mul
alias Wc:=le_of_mul_le_mul_right
alias Wd:=inv_pos
alias We:=abs_sub_comm
alias Wg:=abs_sub_abs_le_abs_sub
alias Wh:=Nat.succ_pos
alias Wi:=Nat.dvd_of_mod_eq_zero
alias Wj:=Int.cast_neg
alias Wk:=Finset.prod_subset
alias Wl:=Nat.le_div_iff_mul_le
alias Wm:=Finset.sum_union_inter
alias Wn:=Finset.prod_singleton
alias Wo:=Finset.card_filter_le
alias Wq:=Real.rpow_def_of_pos
alias Wr:=Nat.le_succ
alias Ws:=Nat.le_log_of_pow_le
alias Wt:=Nat.cast_le
alias Wu:=Finset.sum_div
alias Wv:=Real.add_one_le_exp
alias Ww:=Real.abs_sin_le_abs
alias Wx:=Nat.div_mul_le_self
alias Wy:=Finset.prod_one_add
alias Wz:=one_div_mul_eq_div
alias W0:=not_lt
alias W1:=eq_div_iff
alias W2:=abs_le
alias W3:=Real.log_two_gt_d9
alias W4:=Real.exp_one_lt_d9
alias W5:=Nat.sub_add_cancel
alias W6:=Nat.log_mono_right
alias W7:=Nat.floor_le_of_le
alias W8:=Nat.factorial_succ
alias W9:=Nat.eq_zero_or_pos
alias WA:=Int.add_emod_right
alias WB:=Finset.one_le_prod
alias WC:=Real.rpow_eq_zero
alias WD:=Nat.dvd_lcm_right
alias WE:=Finset.sum_le_sum
alias WF:=norm_sub_norm_le
alias WG:=mul_dvd_mul_left
alias WH:=Real.rpow_le_one
alias WI:=Nat.dvd_lcm_left
alias WJ:=Nat.dvd_antisymm
alias WK:=Finset.sum_union
alias WL:=Finset.mem_sigma
open scoped BigOperators Classical
open Finset
namespace Erdos12ReciprocalProof
open Real (log exp sqrt pi rpow_mul rpow_add rpow_natCast rpow_one rpow_neg rpow_two div_rpow mul_rpow rpow_sub rpow_neg_one log_pos log_nonneg log_le_log log_pow exp_pos sqrt_pos sqrt_nonneg sq_sqrt sqrt_eq_rpow pi_pos)
open Complex (ofReal_add ofReal_mul ofReal_sub ofReal_div ofReal_one ofReal_zero ofReal_pow ofReal_sum ofReal_natCast norm_real conj_ofReal)
private abbrev mlml:=@ZO
private abbrev mlmr:=@XI
private abbrev dldr:=@div_le_div_of_nonneg_right
private abbrev dldl:=@div_le_div_of_nonneg_left
private abbrev odle:=@XU
private abbrev sls:=@WE
private abbrev slss:=@Xp
private abbrev snn:=@Finset.sum_nonneg
private abbrev rpnn:=@Real.rpow_nonneg
private abbrev rple:=@Real.rpow_le_rpow
private abbrev rppos:=@Real.rpow_pos_of_pos
private abbrev rplex:=@Real.rpow_le_rpow_of_exponent_le
private abbrev ncnn:=@Nat.cast_nonneg
private abbrev mnn:=@mul_nonneg
private abbrev dnn:=@div_nonneg
private abbrev pnn:=@pow_nonneg
private abbrev nrmnn:=@norm_nonneg
private abbrev ann:=@abs_nonneg
private abbrev plpl:=@pow_le_pow_left₀
private abbrev mlm:=@mul_le_mul
private abbrev ala:=@add_le_add
private abbrev scong:=@Finset.sum_congr
private abbrev pcong:=@Finset.prod_congr
private abbrev pnnf:=@Finset.prod_nonneg
private abbrev μM:=ArithmeticFunction.moebius
lemma prime_pow_div_dvd_factorial (n p:ℕ) : p^(n/p) ∣ n.factorial:=by
 induction n with
 | zero=>simp
 | succ k ih =>
  rw [W8,Nat.succ_div]
  split_ifs with hd
  ·
   rw [XY]
   exact mul_dvd_mul hd ih
  · exact dvd_mul_of_dvd_right ih (k+1)
lemma nat_prod_dvd_of_coprime {ι : Type*} (S : Finset ι) (f : ι→ℕ) (m:ℕ)
  (c8 : ∀ i∈S,∀ j∈S,i≠j→(f i).Coprime (f j))
  (b7 : ∀ i∈S,f i ∣ m) : (∏ i∈S,f i) ∣ m:=by
 induction S using Finset.induction_on with
 | empty=>simp
 | @insert a s ha ih =>
  rw [X9 ha]
  have h1 : f a ∣ m:=b7 a (ZU a s)
  have h2 : (∏ i∈s,f i) ∣ m :=
   ih (λ i hi j hj hij↦ c8 i (Zb hi) j (Zb hj) hij)
     (λ i hi↦ b7 i (Zb hi))
  have hca : (f a).Coprime (∏ i∈s,f i) :=
   Nat.Coprime.prod_right λ i hi ↦
    c8 a (ZU a s) i (Zb hi) (λ h↦ ha (h ▸ hi))
  exact hca.mul_dvd_of_dvd_of_dvd h1 h2
lemma prod_prime_pow_div_dvd_factorial (n:ℕ) :
  (∏ p∈(Icc 1 n).filter Nat.Prime,p^(n/p)) ∣ n.factorial:=by
 refine nat_prod_dvd_of_coprime _ _ _ ?_ (λ p _↦ prime_pow_div_dvd_factorial n p)
 intro p hp q hq u2
 exact ((ZK (Qa.mp hp).2 (Qa.mp hq).2).mpr u2).pow _ _
lemma factorial_le_pow_self (n:ℕ) : n.factorial≤ n^n:=by
 induction n with
 | zero=>simp
 | succ k ih =>
  rw [W8,XY]
  refine ZG (k+1) ?_
  exact ih.trans (Xu (Wr k) k)
lemma mertens_log_sum (n:ℕ) (hn : 2≤ n) :
  ∑ p∈(Icc 1 n).filter Nat.Prime,log p/p≤ log n+log 4:=by
 have i9 : (0:ℝ)< n:=by positivity
 have f7 : (∏ p∈(Icc 1 n).filter Nat.Prime,p^(n/p))≤ n^n :=
  (Qc (Nat.factorial_pos n) (prod_prime_pow_div_dvd_factorial n)).trans
   (factorial_le_pow_self n)
 have n7 : (0:ℝ)< ∏ p∈(Icc 1 n).filter Nat.Prime,((p:ℝ)^(n/p)):=by
  refine Za λ p hp↦ ?_
  have b6 : (0:ℝ)< p:=by exact_mod_cast (Qa.mp hp).2.pos
  positivity
 have e7 : log (∏ p∈(Icc 1 n).filter Nat.Prime,((p:ℝ)^(n/p))) ≤
   log ((n:ℝ)^n):=by
  refine QQ n7 ?_
  exact_mod_cast f7
 rw [Real.log_prod (λ p hp↦ by
  have b6 : (0:ℝ)< p:=by exact_mod_cast (Qa.mp hp).2.pos
  positivity)] at e7
 simp_rw [XG] at e7
 have z5 : ∑ p∈(Icc 1 n).filter Nat.Prime,((n:ℝ)/p - 1)*log p ≤
   (n:ℝ)*log n:=by
  refine QM (sls λ p hp↦ ?_) e7
  have nb:=(Qa.mp hp).2
  have gc : 0≤ log p:=Q8 (by exact_mod_cast nb.one_le)
  refine mlmr ?_ gc
  have bv : (n:ℝ)=((n/p:ℕ):ℝ)*p+((n % p:ℕ):ℝ):=by
   have:=ZF n p
   have t7 : (n:ℝ)=((p*(n/p)+n % p:ℕ):ℝ):=by exact_mod_cast this.symm
   push_cast at t7
   linarith
  have b6 : (0:ℝ)< p:=by exact_mod_cast nb.pos
  have f33 : ((n % p:ℕ):ℝ)< p:=by exact_mod_cast Zx n nb.pos
  rw [sub_le_iff_le_add,div_le_iff₀ b6]
  linarith
 have d0 : ∑ p∈(Icc 1 n).filter Nat.Prime,((n:ℝ)/p - 1)*log p =
   (n:ℝ)*(∑ p∈(Icc 1 n).filter Nat.Prime,log p/p) -
   ∑ p∈(Icc 1 n).filter Nat.Prime,log p:=by
  rw [mul_sum,← Q9]
  refine scong rfl λ p _↦ ?_
  ring
 have d83 : ∑ p∈(Icc 1 n).filter Nat.Prime,log p≤ log 4*n:=by
  have h1:=Chebyshev.theta_le_log4_mul_x (x:=(n:ℝ)) (by positivity)
  have h2 : Chebyshev.theta (n:ℝ)=∑ p∈(Icc 1 n).filter Nat.Prime,log p:=by
   rw [Chebyshev.theta,Nat.floor_natCast]
   refine scong ?_ (λ _ _↦ rfl)
   ext k
   simp only [mem_filter,mem_Ioc,mem_Icc]
   exact ⟨λ ⟨⟨h1,h2⟩,hp⟩↦ ⟨⟨by omega,h2⟩,hp⟩,
    λ ⟨⟨h1,h2⟩,hp⟩↦ ⟨⟨by omega,h2⟩,hp⟩⟩
  linarith
 rw [d0] at z5
 have w8 : (n:ℝ)*(∑ p∈(Icc 1 n).filter Nat.Prime,log p/p) ≤
   (n:ℝ)*(log n+log 4):=by
  linarith
 exact Z6 w8 i9
lemma inv_mul_log_le_sub_log_log (k:ℕ) (hk : 3≤ k) :
  (1:ℝ)/(k*log k)≤ log (log k) - log (log (k - 1:ℕ)):=by
 have ha : (2:ℝ)≤ ((k - 1:ℕ):ℝ):=by exact_mod_cast (show 2≤ k - 1 by omega)
 have m1 : ((k - 1:ℕ):ℝ)< (k:ℝ):=by exact_mod_cast (show k - 1< k by omega)
 have f9 : ∀ x∈Set.Icc ((k - 1:ℕ):ℝ) (k:ℝ),
   HasDerivAt (λ t↦ log (log t)) (1/(x*log x)) x:=by
  intro x hx
  have dr : 1< x:=by linarith [hx.1]
  have ix : x≠0:=by linarith
  have s9 : 0< log x:=QK dr
  have h1 : HasDerivAt log x⁻¹ x:=Real.hasDerivAt_log ix
  have h2 : HasDerivAt (λ t↦ log (log t)) ((log x)⁻¹*x⁻¹) x :=
   (Real.hasDerivAt_log s9.ne').comp x h1
  convert h2 using 1
  field_simp
 have au : ContinuousOn (λ t↦ log (log t)) (Set.Icc ((k - 1:ℕ):ℝ) (k:ℝ)) :=
  λ x hx↦ (f9 x hx).continuousAt.continuousWithinAt
 obtain ⟨c,hc,q9⟩:=exists_hasDerivAt_eq_slope (λ t↦ log (log t))
  (λ x↦ 1/(x*log x)) m1 au (λ x hx↦ f9 x (Set.Ioo_subset_Icc_self hx))
 have a2 : (k:ℝ) - ((k - 1:ℕ):ℝ)=1:=by
  have : (k:ℝ)=((k - 1:ℕ):ℝ)+1:=by exact_mod_cast (show k=k - 1+1 by omega)
  linarith
 rw [a2,div_one] at q9
 rw [← q9]
 have r8 : 0< c:=by linarith [hc.1]
 have q2 : 0< log c:=QK (by linarith [hc.1])
 have kj : c*log c≤ (k:ℝ)*log k :=
  mlm hc.2.le (QQ r8 hc.2.le) q2.le (by positivity)
 exact odle (QU r8 q2) kj
lemma inv_mul_log_sq_le_sub_inv_log (k:ℕ) (hk : 3≤ k) :
  (1:ℝ)/(k*(log k)^2)≤ (log (k - 1:ℕ))⁻¹ - (log k)⁻¹:=by
 have ha : (2:ℝ)≤ ((k - 1:ℕ):ℝ):=by exact_mod_cast (show 2≤ k - 1 by omega)
 have m1 : ((k - 1:ℕ):ℝ)< (k:ℝ):=by exact_mod_cast (show k - 1< k by omega)
 have f9 : ∀ x∈Set.Icc ((k - 1:ℕ):ℝ) (k:ℝ),
   HasDerivAt (λ t↦ -(log t)⁻¹) (1/(x*(log x)^2)) x:=by
  intro x hx
  have dr : 1< x:=by linarith [hx.1]
  have ix : x≠0:=by linarith
  have s9 : 0< log x:=QK dr
  have gy : log x≠0:=s9.ne'
  have h1 : HasDerivAt log x⁻¹ x:=Real.hasDerivAt_log ix
  have h2 : HasDerivAt (λ t↦ -(log t)⁻¹) (-(-x⁻¹/(log x)^2)) x :=
   (h1.inv gy).neg
  exact h2.congr_deriv (by field_simp)
 have au : ContinuousOn (λ t↦ -(log t)⁻¹) (Set.Icc ((k - 1:ℕ):ℝ) (k:ℝ)) :=
  λ x hx↦ (f9 x hx).continuousAt.continuousWithinAt
 obtain ⟨c,hc,q9⟩:=exists_hasDerivAt_eq_slope (λ t↦ -(log t)⁻¹)
  (λ x↦ 1/(x*(log x)^2)) m1 au (λ x hx↦ f9 x (Set.Ioo_subset_Icc_self hx))
 have a2 : (k:ℝ) - ((k - 1:ℕ):ℝ)=1:=by
  have : (k:ℝ)=((k - 1:ℕ):ℝ)+1:=by exact_mod_cast (show k=k - 1+1 by omega)
  linarith
 rw [a2,div_one] at q9
 have ve : (log (k - 1:ℕ))⁻¹ - (log k)⁻¹=1/(c*(log c)^2):=by linarith
 rw [ve]
 have r8 : 0< c:=by linarith [hc.1]
 have q2 : 0< log c:=QK (by linarith [hc.1])
 have kj : c*(log c)^2≤ (k:ℝ)*(log k)^2:=by
  refine mlm hc.2.le ?_ (Qh _) (by positivity)
  exact Zm (by linarith [QQ r8 hc.2.le]) (QQ r8 hc.2.le)
 exact odle (QU r8 (XT q2)) kj
lemma abel_sum_Icc_two (a b : ℕ→ℝ) (n:ℕ) (hn : 2≤ n) :
  ∑ k∈Icc 2 n,a k*b k =
   (∑ j∈Icc 2 n,a j)*b n +
   ∑ k∈Icc 2 (n - 1),(∑ j∈Icc 2 k,a j)*(b k - b (k+1)):=by
 induction n,hn using Nat.le_induction with
 | base=>simp
 | succ m hm ih =>
  have j7 : m+1 - 1=m:=by omega
  rw [j7]
  have um : Icc 2 (m+1)=insert (m+1) (Icc 2 m):=by ext x;simp only [mem_Icc,mem_insert];omega
  have er : m+1 ∉ Icc 2 m:=by simp
  have c14 : Icc 2 m=insert m (Icc 2 (m - 1)):=by ext x;simp only [mem_Icc,mem_insert];omega
  have y1 : m ∉ Icc 2 (m - 1):=by simp;omega
  have i8 : ∑ k∈Icc 2 m,(∑ j∈Icc 2 k,a j)*(b k - b (k+1)) =
    (∑ j∈Icc 2 m,a j)*(b m - b (m+1)) +
    ∑ k∈Icc 2 (m - 1),(∑ j∈Icc 2 k,a j)*(b k - b (k+1)):=by
   conv_lhs=>rw [c14,Q4 y1]
  rw [um,Q4 er,ih,Q4 er,i8]
  ring
lemma mertens_recip_sum (n:ℕ) (hn : 2≤ n) :
  ∑ p∈(Icc 1 n).filter Nat.Prime,(1:ℝ)/p≤ log (log n)+10:=by
 have c46 : 0< log 2:=QK (by norm_num)
 have d05 : (1:ℝ)/2< log 2:=by linarith [W3]
 have d04 : -1< log (log 2):=by
  have h1 : exp (-1)< log 2:=by
   have : exp (-1)< 1/2:=by
    rw [Real.exp_neg,inv_lt_iff_one_lt_mul₀ (QY 1)]
    linarith [Real.exp_one_gt_d9]
   linarith
  calc (-1:ℝ)=log (exp (-1)):=(Real.log_exp (-1)).symm
    _ < log (log 2):=Real.log_lt_log (QY _) h1
 by_cases hn2 : n=2
 ·
  subst hn2
  have i5 : (Icc 1 2).filter Nat.Prime={2}:=by decide
  rw [i5,Finset.sum_singleton]
  push_cast
  linarith
 have hn3 : 3≤ n:=by omega
 let a : ℕ→ℝ:=fun k=>if k.Prime then log k/k else 0
 let b : ℕ→ℝ:=fun k=>(log k)⁻¹
 have c3 : ∑ p∈(Icc 1 n).filter Nat.Prime,(1:ℝ)/p =
   ∑ k∈Icc 2 n,a k*b k:=by
  have a2 : (Icc 1 n).filter Nat.Prime=(Icc 2 n).filter Nat.Prime:=by
   ext k;simp only [mem_filter,mem_Icc]
   exact ⟨λ ⟨⟨_,j0⟩,hp⟩↦ ⟨⟨hp.two_le,j0⟩,hp⟩,
       λ ⟨⟨r4,j0⟩,hp⟩↦ ⟨⟨by omega,j0⟩,hp⟩⟩
  rw [a2,sum_filter]
  refine scong rfl λ k _↦ ?_
  simp only [a,b]
  split_ifs with hp
  ·
   have gy : log k≠0:=(QK (by exact_mod_cast hp.one_lt)).ne'
   field_simp
  · simp
 rw [c3,abel_sum_Icc_two a b n hn]
 have hB : ∀ k,2≤ k→∑ j∈Icc 2 k,a j≤ log k+log 4:=by
  intro k hk
  have a2 : ∑ j∈Icc 2 k,a j =
    ∑ p∈(Icc 1 k).filter Nat.Prime,log p/p:=by
   have i5 : (Icc 1 k).filter Nat.Prime=(Icc 2 k).filter Nat.Prime:=by
    ext j;simp only [mem_filter,mem_Icc]
    exact ⟨λ ⟨⟨_,ak⟩,hp⟩↦ ⟨⟨hp.two_le,ak⟩,hp⟩,
        λ ⟨⟨x8,ak⟩,hp⟩↦ ⟨⟨by omega,ak⟩,hp⟩⟩
   rw [i5,sum_filter]
  rw [a2]
  exact mertens_log_sum k hk
 have e41 : (∑ j∈Icc 2 n,a j)*b n≤ 3:=by
  have q1 : 0< log n:=QK (by exact_mod_cast (show 1< n by omega))
  have rh : log 2≤ log n:=QQ (by norm_num) (by exact_mod_cast hn)
  have h1:=hB n hn
  have ai : log 4=2*log 2:=by
   have : (4:ℝ)=2^2:=by norm_num
   rw [this,XG];ring
  calc (∑ j∈Icc 2 n,a j)*(log n)⁻¹
      ≤ (log n+log 4)*(log n)⁻¹ :=
        mlmr h1 (X0.mpr q1.le)
    _ = 1+2*(log 2/log n):=by rw [ai];field_simp
    _ ≤ 1+2*1:=by
        have : log 2/log n≤ 1:=(Q5 q1).mpr rh
        linarith
    _ = 3:=by ring
 have ie : ∀ k,2≤ k→0≤ b k - b (k+1) ∧
   b k - b (k+1)≤ 1/((k:ℝ)*(log k)^2):=by
  intro k hk
  have k3 : (0:ℝ)< k:=by positivity
  have n9 : 0< log k:=QK (by exact_mod_cast (show 1< k by omega))
  have jy : 0< log (k+1:ℕ) :=
   QK (by exact_mod_cast (show 1< k+1 by omega))
  have e7 : log k≤ log (k+1:ℕ) :=
   QQ k3 (by exact_mod_cast Wr k)
  refine ⟨sub_nonneg.mpr (inv_anti₀ n9 e7),?_⟩
  have a2 : b k - b (k+1)=(log (k+1:ℕ) - log k) /
    (log k*log (k+1:ℕ)):=by
   simp only [b];field_simp
  rw [a2]
  have nm : log (k+1:ℕ) - log k≤ 1/(k:ℝ):=by
   rw [← Real.log_div (by positivity) k3.ne']
   have h1 : ((k+1:ℕ):ℝ)/k=1+1/(k:ℝ):=by push_cast;field_simp
   rw [h1]
   exact (ZJ (by positivity)).trans (by linarith)
  have a45 : (log k)^2≤ log k*log (k+1:ℕ):=by
   rw [sq]
   exact mlml e7 n9.le
  calc (log (k+1:ℕ) - log k)/(log k*log (k+1:ℕ))
      ≤ (1/(k:ℝ))/(log k*log (k+1:ℕ)) :=
        dldr nm (QU n9 jy).le
    _ ≤ (1/(k:ℝ))/(log k)^2 :=
        dldl (by positivity) (XT n9) a45
    _ = 1/((k:ℝ)*(log k)^2):=by field_simp
 have d66 : ∑ k∈Icc 2 (n - 1),(∑ j∈Icc 2 k,a j)*(b k - b (k+1)) ≤
   log (log n)+7:=by
  have pr : Icc 2 (n - 1)=insert 2 (Icc 3 (n - 1)):=by ext x;simp only [mem_Icc,mem_insert];omega
  have y1 : 2 ∉ Icc 3 (n - 1):=by simp
  rw [pr,Q4 y1]
  have d84 : (∑ j∈Icc 2 2,a j)*(b 2 - b 3)≤ 1:=by
   have u5 : ∑ j∈Icc 2 2,a j=log 2/2:=by simp [a,Nat.prime_two]
   rw [u5]
   have nz:=(ie 2 le_rfl).2
   have b1 : (log 2/2)*(b 2 - b 3)≤ (log 2/2)*(1/(2*(log 2)^2)) :=
    mlml (by simpa using nz) (by positivity)
   have b28 : (log 2/2)*(1/(2*(log 2)^2))=1/(4*log 2):=by field_simp;ring
   rw [b28] at b1
   have h14 : 1/(4*log 2)≤ 1:=by rw [Q5 (by positivity)];linarith
   linarith
  have b19 : ∑ k∈Icc 3 (n - 1),(∑ j∈Icc 2 k,a j)*(b k - b (k+1)) ≤
    (log (log (n - 1:ℕ)) - log (log 2)) +
    log 4*((log 2)⁻¹ - (log (n - 1:ℕ))⁻¹):=by
   have c0 : ∀ k∈Icc 3 (n - 1),
     (∑ j∈Icc 2 k,a j)*(b k - b (k+1)) ≤
      (log (log k) - log (log (k - 1:ℕ))) +
      log 4*((log (k - 1:ℕ))⁻¹ - (log k)⁻¹):=by
    intro k hk
    have hk3 : 3≤ k:=(mem_Icc.mp hk).1
    have j0 : 2≤ k:=by omega
    have hd:=ie k j0
    have hBk:=hB k j0
    have h1 : (∑ j∈Icc 2 k,a j)*(b k - b (k+1)) ≤
      (log k+log 4)*(1/((k:ℝ)*(log k)^2)):=by
     have wa : 0≤ log k+log 4:=by
      have:=Q8 (show (1:ℝ)≤ k by exact_mod_cast (by omega : 1≤ k))
      have:=Q8 (show (1:ℝ)≤ 4 by norm_num)
      linarith
     exact (mlmr hBk hd.1).trans
      (mlml hd.2 wa)
    have n9 : 0< log k:=QK (by exact_mod_cast (by omega : 1< k))
    have h2 : (log k+log 4)*(1/((k:ℝ)*(log k)^2)) =
      1/((k:ℝ)*log k)+log 4*(1/((k:ℝ)*(log k)^2)):=by
     field_simp
    have h3:=inv_mul_log_le_sub_log_log k hk3
    have h4:=inv_mul_log_sq_le_sub_inv_log k hk3
    have a17 : 0≤ log 4:=Q8 (by norm_num)
    nlinarith
   refine (sls c0).trans ?_
   rw [sum_add_distrib,← mul_sum]
   have ga : ∀ (m:ℕ),2≤ m →
     ∑ k∈Icc 3 m,(log (log k) - log (log (k - 1:ℕ))) =
      log (log m) - log (log 2):=by
    intro m hm
    induction m,hm using Nat.le_induction with
    | base=>simp
    | succ r hr ih =>
     have k6 : Icc 3 (r+1)=insert (r+1) (Icc 3 r):=by ext x;simp only [mem_Icc,mem_insert];omega
     have ab : r+1 ∉ Icc 3 r:=by simp
     rw [k6,Q4 ab,ih]
     simp only [Nat.add_sub_cancel]
     ring
   have fz : ∀ (m:ℕ),2≤ m →
     ∑ k∈Icc 3 m,((log (k - 1:ℕ))⁻¹ - (log k)⁻¹) =
      (log 2)⁻¹ - (log m)⁻¹:=by
    intro m hm
    induction m,hm using Nat.le_induction with
    | base=>simp
    | succ r hr ih =>
     have k6 : Icc 3 (r+1)=insert (r+1) (Icc 3 r):=by ext x;simp only [mem_Icc,mem_insert];omega
     have ab : r+1 ∉ Icc 3 r:=by simp
     rw [k6,Q4 ab,ih]
     simp only [Nat.add_sub_cancel]
     ring
   rw [ga (n - 1) (by omega),fz (n - 1) (by omega)]
  have ai : log 4=2*log 2:=by
   have : (4:ℝ)=2^2:=by norm_num
   rw [this,XG];ring
  have c45 : log (log (n - 1:ℕ))≤ log (log n):=by
   refine QQ (QK (by exact_mod_cast (by omega : 1< n - 1))) ?_
   exact QQ (by exact_mod_cast (by omega : 0< n - 1))
    (by exact_mod_cast Xh n 1)
  have b10 : 0≤ (log (n - 1:ℕ))⁻¹ :=
   X0.mpr (Q8 (by exact_mod_cast (by omega : 1≤ n - 1)))
  have f03 : log 4*((log 2)⁻¹ - (log (n - 1:ℕ))⁻¹)≤ 2:=by
   rw [ai]
   have : 2*log 2*(log 2)⁻¹=2:=by field_simp
   nlinarith
  linarith
 linarith
lemma neg_log_one_sub_le (x:ℝ) (mb : 0≤ x) (n4 : x≤ 1/2) :
  -log (1 - x)≤ x+x^2:=by
 rcases eq_or_lt_of_le mb with rfl | tm
 · simp
 have f9 : ∀ t∈Set.Icc 0 x,
   HasDerivAt (λ u : ℝ↦ u+u^2+log (1 - u)) (1+2*t - (1 - t)⁻¹) t:=by
  intro t ht
  have cs : 1 - t≠0:=by linarith [ht.2]
  have b99 : HasDerivAt (λ u : ℝ↦ u+u^2) (1+2*t) t:=by
   have h1 : HasDerivAt (λ u : ℝ↦ u) 1 t:=hasDerivAt_id t
   have h2 : HasDerivAt (λ u : ℝ↦ u^2) (2*t) t:=by simpa using hasDerivAt_pow 2 t
   exact h1.add h2
  have b98 : HasDerivAt (λ u : ℝ↦ log (1 - u)) (-(1 - t)⁻¹) t:=by
   have a2 : HasDerivAt (λ u : ℝ↦ 1 - u) (-1) t:=by simpa using (hasDerivAt_id t).const_sub (1:ℝ)
   exact ((Real.hasDerivAt_log cs).comp t a2).congr_deriv (by ring)
  exact (b99.add b98).congr_deriv (by ring)
 have au : ContinuousOn (λ u : ℝ↦ u+u^2+log (1 - u)) (Set.Icc 0 x) :=
  λ t ht↦ (f9 t ht).continuousAt.continuousWithinAt
 obtain ⟨c,hc,q9⟩:=exists_hasDerivAt_eq_slope (λ u : ℝ↦ u+u^2+log (1 - u))
  (λ t↦ 1+2*t - (1 - t)⁻¹) tm au (λ t ht↦ f9 t (Set.Ioo_subset_Icc_self ht))
 have yh : 0≤ 1+2*c - (1 - c)⁻¹:=by
  have hc0 : 0< c:=hc.1
  have hc1 : c< 1/2:=Qd hc.2 n4
  have h1c : 0< 1 - c:=by linarith
  rw [sub_nonneg,inv_le_iff_one_le_mul₀ h1c]
  nlinarith
 have b17 : (0:ℝ)+0^2+log (1 - 0)=0:=by simp
 rw [b17,sub_zero,sub_zero,W1 tm.ne'] at q9
 have : 0≤ x+x^2+log (1 - x):=by nlinarith
 linarith
lemma sI2 (n:ℕ) : ∑ k∈Icc 2 n,(1:ℝ)/(k:ℝ)^2≤ 1:=by
 have c0 : ∀ k∈Icc 2 n,
   (1:ℝ)/(k:ℝ)^2≤ (1:ℝ)/((k - 1:ℕ):ℝ) - (1:ℝ)/(k:ℝ):=by
  intro k hk
  have j0 : 2≤ k:=(mem_Icc.mp hk).1
  have k3 : (0:ℝ)< k:=by positivity
  have t7 : ((k - 1:ℕ):ℝ)=(k:ℝ) - 1:=by
   have : (k:ℝ)=((k - 1:ℕ):ℝ)+1:=by exact_mod_cast (by omega : k=k - 1+1)
   linarith
  rw [t7]
  have a2 : (1:ℝ)/((k:ℝ) - 1) - 1/k=1/(((k:ℝ) - 1)*k):=by
   have a6 : (k:ℝ) - 1≠0:=by
    have : (2:ℝ)≤ k:=by exact_mod_cast j0
    linarith
   field_simp;ring
  rw [a2]
  have f43 : (2:ℝ)≤ k:=by exact_mod_cast j0
  refine odle (QU (by linarith) k3) ?_
  nlinarith
 refine (sls c0).trans ?_
 by_cases hn : n< 2
 ·
  have : Icc 2 n=∅:=Finset.Icc_eq_empty (by omega)
  rw [this];simp
 push Not at hn
 have pg : ∀ (m:ℕ),2≤ m →
   ∑ k∈Icc 2 m,((1:ℝ)/((k - 1:ℕ):ℝ) - (1:ℝ)/(k:ℝ))=1 - 1/(m:ℝ):=by
  intro m hm
  induction m,hm using Nat.le_induction with
  | base=>norm_num
  | succ r hr ih =>
   have k6 : Icc 2 (r+1)=insert (r+1) (Icc 2 r):=by ext x;simp only [mem_Icc,mem_insert];omega
   have ab : r+1 ∉ Icc 2 r:=by simp
   rw [k6,Q4 ab,ih]
   simp only [Nat.add_sub_cancel]
   ring
 rw [pg n hn]
 have : (0:ℝ)≤ 1/(n:ℝ):=by positivity
 linarith
lemma mert_le (n:ℕ) (hn : 2≤ n) :
  ∏ p∈(Icc 1 n).filter Nat.Prime,(1 - (1:ℝ)/p)⁻¹≤ exp 11*log n:=by
 have d2 : ∀ p∈(Icc 1 n).filter Nat.Prime,(0:ℝ)< (1 - (1:ℝ)/p)⁻¹:=by
  intro p hp
  have n8 : (2:ℝ)≤ p:=by exact_mod_cast (Qa.mp hp).2.two_le
  refine Wd.mpr ?_
  have : (1:ℝ)/p≤ 1/2:=odle (by norm_num) n8
  linarith
 have n7 : 0< ∏ p∈(Icc 1 n).filter Nat.Prime,(1 - (1:ℝ)/p)⁻¹ :=
  Za d2
 have e7 : log (∏ p∈(Icc 1 n).filter Nat.Prime,(1 - (1:ℝ)/p)⁻¹) ≤
   log (exp 11*log n):=by
  rw [Real.log_prod (λ p hp↦ (d2 p hp).ne')]
  have q1 : 0< log n:=QK (by exact_mod_cast (by omega : 1< n))
  rw [Real.log_mul (QY 11).ne' q1.ne',Real.log_exp]
  have h1 : ∑ p∈(Icc 1 n).filter Nat.Prime,log ((1 - (1:ℝ)/p)⁻¹) ≤
    ∑ p∈(Icc 1 n).filter Nat.Prime,((1:ℝ)/p+((1:ℝ)/p)^2):=by
   refine sls λ p hp↦ ?_
   rw [Real.log_inv]
   have n8 : (2:ℝ)≤ p:=by exact_mod_cast (Qa.mp hp).2.two_le
   exact neg_log_one_sub_le (1/p) (by positivity)
    (odle (by norm_num) n8)
  rw [sum_add_distrib] at h1
  have h2:=mertens_recip_sum n hn
  have h3 : ∑ p∈(Icc 1 n).filter Nat.Prime,((1:ℝ)/p)^2≤ 1:=by
   have a2 : (Icc 1 n).filter Nat.Prime⊆Icc 2 n:=by
    intro p hp
    simp only [mem_filter,mem_Icc] at hp ⊢
    exact ⟨hp.2.two_le,hp.1.2⟩
   refine (slss a2 (λ _ _ _↦ Qh _)).trans ?_
   have b9 : ∑ k∈Icc 2 n,((1:ℝ)/k)^2=∑ k∈Icc 2 n,(1:ℝ)/(k:ℝ)^2 :=
    scong rfl λ k _↦ by rw [div_pow,one_pow]
   rw [b9]
   exact sI2 n
  linarith
 have pu : 0< exp 11*log n :=
  QU (QY 11) (QK (by exact_mod_cast (by omega : 1< n)))
 exact (Real.log_le_log_iff n7 pu).mp e7
lemma prod_le_prod_of_subset_ge_one {ι : Type*} {s t : Finset ι} (hst : s⊆t)
  (f : ι→ℝ) (hf : ∀ x∈t,1≤ f x) : ∏ x∈s,f x≤ ∏ x∈t,f x:=by
 have c94 : ∀ u : Finset ι,(∀ x∈u,1≤ f x)→1≤ ∏ x∈u,f x:=by
  intro u
  induction u using Finset.induction_on with
  | empty=>intro _;simp
  | @insert a w ha ih =>
   intro hw
   rw [X9 ha]
   have h1:=hw a (ZU a w)
   have h2:=ih (λ x hx↦ hw x (Zb hx))
   nlinarith
 rw [← prod_sdiff hst]
 have h1 : 1≤ ∏ x∈t \ s,f x:=c94 (t \ s) λ x hx↦ hf x (Xb.mp hx).1
 have h2 : 0≤ ∏ x∈s,f x:=pnnf λ x hx↦ by linarith [hf x (hst hx)]
 nlinarith
lemma squarefree_totient_eq_prod {q : ℕ} (hq : Squarefree q) :
  (q.totient:ℝ)=∏ p∈q.primeFactors,((p:ℝ) - 1):=by
 rw [Nat.totient_eq_prod_factorization hq.ne_zero,Finsupp.prod,Nat.support_factorization,QR]
 refine pcong rfl λ p hp↦ ?_
 have a9:=Nat.prime_of_mem_primeFactors hp
 have b7:=Nat.dvd_of_mem_primeFactors hp
 have b4 : q.factorization p≤ 1:=by
  by_contra r5;push Not at r5
  have b2 : p*p ∣ q:=by rw [← sq];exact (a9.pow_dvd_iff_le_factorization hq.ne_zero).mpr r5
  exact a9.ne_one (Nat.isUnit_iff.mp (hq p b2))
 have k9 : 1≤ q.factorization p :=
  (a9.pow_dvd_iff_le_factorization hq.ne_zero).mp (by simpa using b7)
 have hfp : q.factorization p=1:=by omega
 rw [hfp,Nat.sub_self,pow_zero,one_mul]
 simpa using ZI (R:=ℝ) a9.one_le
lemma tpo_le (q:ℕ) (hq : Squarefree q) :
  (3:ℝ)^q.primeFactors.card/q.totient≤ 25/sqrt q:=by
 have a8 : 0< q:=Qf hq.ne_zero
 have mv:=squarefree_totient_eq_prod hq
 have bt : (q:ℝ)=∏ p∈q.primeFactors,(p:ℝ):=by rw [← QR,Nat.prod_primeFactors_of_squarefree hq]
 have jk : sqrt q=∏ p∈q.primeFactors,sqrt p:=by
  rw [bt]
  induction q.primeFactors using Finset.cons_induction with
  | empty=>simp
  | cons a s ha ih =>
   rw [Finset.prod_cons,Finset.prod_cons,Real.sqrt_mul (by positivity),ih]
 rw [div_le_div_iff₀ (by exact_mod_cast QF.mpr a8)
  (sqrt_pos.mpr (by exact_mod_cast a8))]
 rw [mv,jk]
 have h3 : (3:ℝ)^q.primeFactors.card=∏ _p∈q.primeFactors,(3:ℝ):=by simp [Z7]
 rw [h3,← prod_mul_distrib]
 have iz : ∀ p∈q.primeFactors,11≤ p→3*sqrt p≤ (p:ℝ) - 1:=by
  intro p _ c93
  have hp : (11:ℝ)≤ p:=by exact_mod_cast c93
  have b2 : (3*sqrt p)^2≤ ((p:ℝ) - 1)^2:=by rw [Z3,Zt (by positivity)];nlinarith
  nlinarith [Zr p]
 have d0 : ∏ p∈q.primeFactors,(3*sqrt p) =
   (∏ p∈q.primeFactors.filter (·< 11),(3*sqrt p)) *
   (∏ p∈q.primeFactors.filter (λ p↦ ¬p< 11),(3*sqrt p)) :=
  (Qx q.primeFactors (·< 11) _).symm
 have jg : ∏ p∈q.primeFactors,((p:ℝ) - 1) =
   (∏ p∈q.primeFactors.filter (·< 11),((p:ℝ) - 1)) *
   (∏ p∈q.primeFactors.filter (λ p↦ ¬p< 11),((p:ℝ) - 1)) :=
  (Qx q.primeFactors (·< 11) _).symm
 rw [d0,jg,← mul_assoc]
 refine mlm ?_ ?_ (pnnf λ p _↦ by positivity) ?_
 ·
  have a2 : q.primeFactors.filter (·< 11)⊆({2,3,5,7} : Finset ℕ):=by
   intro p hp
   have a9:=Nat.prime_of_mem_primeFactors (Qa.mp hp).1
   have b3:=(Qa.mp hp).2
   interval_cases p <;> first | (exfalso;revert a9;decide) | simp
  have jl : ∀ p∈({2,3,5,7} : Finset ℕ),(0:ℝ)< (p:ℝ) - 1:=by
   intro p hp;simp only [mem_insert,Qv] at hp
   rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have m6 : ∀ p∈({2,3,5,7} : Finset ℕ),(1:ℝ)≤ 3*sqrt p/((p:ℝ) - 1):=by
   intro p hp;simp only [mem_insert,Qv] at hp
   rcases hp with rfl | rfl | rfl | rfl
   · norm_num;nlinarith [Zr 2,Zt (show (0:ℝ)≤ 2 by norm_num)]
   · norm_num;nlinarith [Zr 3,Zt (show (0:ℝ)≤ 3 by norm_num)]
   · norm_num;nlinarith [Zr 5,Zt (show (0:ℝ)≤ 5 by norm_num)]
   · norm_num;nlinarith [Zr 7,Zt (show (0:ℝ)≤ 7 by norm_num)]
  have x1 : ∏ p∈q.primeFactors.filter (·< 11),(3*sqrt p/((p:ℝ) - 1))≤ 25:=by
   refine (prod_le_prod_of_subset_ge_one a2 _ m6).trans ?_
   have a00 : ∏ p∈({2,3,5,7} : Finset ℕ),(3*sqrt p/((p:ℝ) - 1)) =
     (27/16:ℝ)*(sqrt 2*sqrt 3*sqrt 5*sqrt 7):=by
    norm_num [X9,Wn];ring
   rw [a00]
   have b2 : (sqrt 2*sqrt 3*sqrt 5*sqrt 7)^2=210:=by
    have h2:=Zt (show (0:ℝ)≤ 2 by norm_num)
    have h3:=Zt (show (0:ℝ)≤ 3 by norm_num)
    have h5:=Zt (show (0:ℝ)≤ 5 by norm_num)
    have h7:=Zt (show (0:ℝ)≤ 7 by norm_num)
    nlinarith [Z3 (sqrt 2*sqrt 3*sqrt 5) (sqrt 7) 2,
     Z3 (sqrt 2*sqrt 3) (sqrt 5) 2,
     Z3 (sqrt 2) (sqrt 3) 2]
   have c76 : sqrt 2*sqrt 3*sqrt 5*sqrt 7≤ 14.5:=by nlinarith [Zr 2,Zr 3,Zr 5,Zr 7]
   linarith
  have e3 : 0< ∏ p∈q.primeFactors.filter (·< 11),((p:ℝ) - 1) :=
   Za λ p hp↦ jl p (a2 hp)
  rw [prod_div_distrib,div_le_iff₀ e3] at x1
  linarith
 ·
  refine Zi (λ p _↦ by positivity) λ p hp↦ ?_
  have b78 : 11≤ p:=by have:=(Qa.mp hp).2;omega
  exact iz p (Qa.mp hp).1 b78
 ·
  refine mnn (by norm_num) (pnnf λ p hp↦ ?_)
  have a9:=Nat.prime_of_mem_primeFactors (Qa.mp hp).1
  have : (1:ℝ)≤ p:=by exact_mod_cast a9.one_le
  linarith
lemma tpo_5 (q:ℕ) (hq : Squarefree q) :
  (3:ℝ)^q.primeFactors.card/q.totient≤ 5:=by
 have a8 : 0< q:=Qf hq.ne_zero
 rw [div_le_iff₀ (by exact_mod_cast QF.mpr a8),squarefree_totient_eq_prod hq]
 have h3 : (3:ℝ)^q.primeFactors.card=∏ _p∈q.primeFactors,(3:ℝ):=by simp [Z7]
 rw [h3]
 have d0 : ∏ p∈q.primeFactors,(3:ℝ) =
   (∏ p∈q.primeFactors.filter (·< 5),(3:ℝ)) *
   (∏ p∈q.primeFactors.filter (λ p↦ ¬p< 5),(3:ℝ)) :=
  (Qx q.primeFactors (·< 5) _).symm
 have pp : ∏ p∈q.primeFactors,((p:ℝ) - 1) =
   (∏ p∈q.primeFactors.filter (·< 5),((p:ℝ) - 1)) *
   (∏ p∈q.primeFactors.filter (λ p↦ ¬p< 5),((p:ℝ) - 1)) :=
  (Qx q.primeFactors (·< 5) _).symm
 rw [d0,pp,← mul_assoc]
 refine mlm ?_ ?_ (pnnf λ _ _↦ by norm_num) ?_
 ·
  have a2 : q.primeFactors.filter (·< 5)⊆({2,3} : Finset ℕ):=by
   intro p hp
   have a9:=Nat.prime_of_mem_primeFactors (Qa.mp hp).1
   have b3:=(Qa.mp hp).2
   interval_cases p <;> first | (exfalso;revert a9;decide) | simp
  have m6 : ∀ p∈({2,3} : Finset ℕ),(1:ℝ)≤ 3/((p:ℝ) - 1):=by
   intro p hp;simp only [mem_insert,Qv] at hp
   rcases hp with rfl | rfl <;> norm_num
  have f4 : ∏ p∈q.primeFactors.filter (·< 5),((3:ℝ)/((p:ℝ) - 1))≤ 5:=by
   refine (prod_le_prod_of_subset_ge_one a2 _ m6).trans ?_
   norm_num [X9,Wn]
  have e3 : 0< ∏ p∈q.primeFactors.filter (·< 5),((p:ℝ) - 1):=by
   refine Za λ p hp↦ ?_
   have c4:=a2 hp
   simp only [mem_insert,Qv] at c4
   rcases c4 with rfl | rfl <;> norm_num
  rw [prod_div_distrib,div_le_iff₀ e3] at f4
  linarith
 ·
  refine Zi (λ _ _↦ by norm_num) λ p hp↦ ?_
  have d16 : 5≤ p:=by have:=(Qa.mp hp).2;omega
  have : (5:ℝ)≤ p:=by exact_mod_cast d16
  linarith
 ·
  refine mnn (by norm_num) (pnnf λ p hp↦ ?_)
  have a9:=Nat.prime_of_mem_primeFactors (Qa.mp hp).1
  have : (1:ℝ)≤ p:=by exact_mod_cast a9.one_le
  linarith
lemma sum_le_euler_prod (P : Finset ℕ) (hP : ∀ p∈P,p.Prime) (E:ℕ)
  (f : ℕ→ℝ) (nx : ∀ n,0≤ f n) (hf1 : f 1=1)
  (b81 : ∀ a b,a.Coprime b→f (a*b)≤ f a*f b)
  (S : Finset ℕ)
  (hS : ∀ n∈S,0< n∧(∀ p∈n.primeFactors,p∈P)∧(∀ p∈P,n.factorization p≤ E)) :
  ∑ n∈S,f n≤ ∏ p∈P,∑ e∈range (E+1),f (p^e):=by
 induction P using Finset.induction_on generalizing S with
 | empty =>
  have hS1 : S⊆{1}:=by
   intro n hn
   have ⟨d2,mz,_⟩:=hS n hn
   rw [Qv]
   by_contra a6
   obtain ⟨p,hp,b7⟩:=XW a6
   have : p∈n.primeFactors:=Nat.mem_primeFactors.mpr ⟨hp,b7,d2.ne'⟩
   exact notMem_empty p (mz p this)
  refine (slss hS1 (λ _ _ _↦ nx _)).trans ?_
  simp [hf1]
 | @insert p Q hpQ ih =>
  have hp : p.Prime:=hP p (ZU p Q)
  have hQ : ∀ q∈Q,q.Prime:=fun q hq=>hP q (Zb hq)
  rw [X9 hpQ]
  let S_e (e:ℕ) : Finset ℕ:=(S.filter (λ n↦ n.factorization p=e)).image (λ n↦ n/p^e)
  have jm : ∑ n∈S,f n ≤
    ∑ e∈range (E+1),f (p^e)*∑ m∈S_e e,f m:=by
   have ez : ∑ n∈S,f n =
     ∑ e∈range (E+1),∑ n∈S.filter (λ n↦ n.factorization p=e),f n:=by
    rw [← Q1 (g:=fun n=>n.factorization p)]
    intro n hn
    exact QD.mpr (Nat.lt_succ_of_le ((hS n hn).2.2 p (ZU p Q)))
   rw [ez]
   refine sls λ e _↦ ?_
   rw [mul_sum]
   have t1 : Set.InjOn (λ n↦ n/p^e) (S.filter (λ n↦ n.factorization p=e) : Set ℕ):=by
    intro a ha b hb m1
    simp only [XQ,mem_filter] at ha hb
    dsimp only at m1
    have f0:=(hS a ha.1).1
    have r9:=(hS b hb.1).1
    have r7 : p^e ∣ a:=(hp.pow_dvd_iff_le_factorization f0.ne').mpr (by omega)
    have ig : p^e ∣ b:=(hp.pow_dvd_iff_le_factorization r9.ne').mpr (by omega)
    calc a=p^e*(a/p^e):=(Qi r7).symm
      _ = p^e*(b/p^e):=by rw [m1]
      _ = b:=Qi ig
   rw [Zf (λ a ha b hb h↦ t1 ha hb h)]
   refine sls λ n hn↦ ?_
   have hnS:=(Qa.mp hn).1
   have a6:=(Qa.mp hn).2
   have d2:=(hS n hnS).1
   have b7 : p^e ∣ n:=(hp.pow_dvd_iff_le_factorization d2.ne').mpr (by omega)
   have c8 : (p^e).Coprime (n/p^e):=by
    refine Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr ?_)
    intro hd
    have b1 : p^(e+1) ∣ n:=by
     rw [ZW,← Qi b7]
     exact WG (p^e) hd
    have b4:=(hp.pow_dvd_iff_le_factorization d2.ne').mp b1
    omega
   have b9 : n=p^e*(n/p^e):=(Qi b7).symm
   conv_lhs=>rw [b9]
   exact b81 (p^e) (n/p^e) c8
  refine jm.trans ?_
  rw [sum_mul]
  refine sls λ e _↦ ?_
  refine mlml ?_ (nx (p^e))
  refine ih hQ (S_e e) ?_
  intro m hm
  obtain ⟨n,hn,rfl⟩:=QE.mp hm
  have hnS:=(Qa.mp hn).1
  have a6:=(Qa.mp hn).2
  have ⟨i9,mz,g7⟩:=hS n hnS
  have b7 : p^e ∣ n:=(hp.pow_dvd_iff_le_factorization i9.ne').mpr (by omega)
  have c9 : 0< n/p^e:=Q6 (Qc i9 b7) (Z2 hp.pos e)
  have wc : ¬ p ∣ n/p^e:=by
   intro hd
   have b1 : p^(e+1) ∣ n:=by
    rw [ZW,← Qi b7]
    exact WG (p^e) hd
   have b4:=(hp.pow_dvd_iff_le_factorization i9.ne').mp b1
   omega
  refine ⟨c9,?_,?_⟩
  ·
   intro q hq
   have r2:=Nat.prime_of_mem_primeFactors hq
   have s7 : q ∣ n:=(Nat.dvd_of_mem_primeFactors hq).trans (Zy b7)
   have b44 : q∈insert p Q:=mz q (Nat.mem_primeFactors.mpr ⟨r2,s7,i9.ne'⟩)
   rcases mem_insert.mp b44 with rfl | mn
   · exact absurd (Nat.dvd_of_mem_primeFactors hq) wc
   · exact mn
  ·
   intro q mn
   have sb : (n/p^e).factorization q≤ n.factorization q :=
    (Nat.factorization_le_iff_dvd c9.ne' i9.ne').mpr (Zy b7) q
   exact sb.trans (g7 q (Zb mn))
lemma sq_norm_eq_mul_conj (z:ℂ) : ((‖z‖^2:ℝ):ℂ)=z*starRingEnd ℂ z:=by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,ofReal_pow]
noncomputable def eC (t:ℝ):ℂ:=
 Complex.exp (2*pi*Complex.I*t)
lemma eC0 : eC 0=1:=by simp [eC]
lemma eCa (x y:ℝ) : eC (x+y)=eC x*eC y:=by simp only [eC,ofReal_add,mul_add,Complex.exp_add]
lemma eCj (x:ℝ) : starRingEnd ℂ (eC x)=eC (-x):=by
 simp only [eC,Complex.ofReal_neg,mul_neg]
 rw [← Complex.exp_conj]
 congr 1
 simp [Complex.conj_I,conj_ofReal,map_ofNat]
lemma neC (t:ℝ) : ‖eC t‖=1:=by
 simp only [eC]
 have : (2*pi*Complex.I*(t:ℂ))=((2*pi*t:ℝ):ℂ)*Complex.I:=by push_cast;ring
 rw [this,Complex.norm_exp_ofReal_mul_I]
lemma eCi (k:ℤ) : eC (k:ℝ)=1:=by
 simp only [eC]
 have : (2*pi*Complex.I*((k:ℝ):ℂ))=(k:ℤ)*(2*pi*Complex.I):=by push_cast;ring
 rw [this,Complex.exp_int_mul_two_pi_mul_I]
lemma eCai (t:ℝ) (k:ℤ) : eC (t+k)=eC t:=by rw [eCa,eCi,mul_one]
lemma eCnm (n:ℕ) (t:ℝ) : eC (n*t)=(eC t)^n:=by
 induction n with
 | zero=>simp [eC0]
 | succ k ih =>
  push_cast
  rw [add_mul,one_mul,eCa,ih,ZW]
noncomputable def dI (t:ℝ):ℝ:= |t - round t|
lemma dI_nn (t:ℝ) : 0≤ dI t:=ann _
lemma dI_h (t:ℝ) : dI t≤ 1/2:=ZB t
lemma dI_asi (t:ℝ) (k:ℤ) : dI t≤ |t - k| := by
 unfold dI
 rcases eq_or_ne (round t) k with h | a6
 · rw [h]
 ·
  have m6 : (1:ℝ)≤ |((round t - k:ℤ):ℝ)| := by
   have : 1≤ |round t - k| := QL (sub_ne_zero.mpr a6)
   exact_mod_cast this
  have f06 : |t - round t| ≤ 1/2:=ZB t
  have f6 : |((round t - k:ℤ):ℝ)| ≤ |t - round t| + |t - k| := by
   have : ((round t - k:ℤ):ℝ)=(t - k) - (t - round t):=by push_cast;ring
   rw [this]
   calc |(t - k) - (t - round t)| ≤ |t - k| + |t - round t| := abs_sub _ _
     _ = |t - round t| + |t - k| := add_comm _ _
  linarith
lemma dI_ai (t:ℝ) (k:ℤ) : dI (t+k)=dI t:=by
 unfold dI
 rw [round_add_intCast]
 push_cast
 ring_nf
lemma dI_neg (t:ℝ) : dI (-t)=dI t:=by
 refine ZD ?_ ?_
 ·
  calc dI (-t)≤ |-t - (-(round t):ℤ)| := dI_asi (-t) (-round t)
    _ = |-(t - round t)| := by push_cast;ring_nf
    _ = dI t:=abs_neg _
 ·
  calc dI t≤ |t - (-(round (-t)):ℤ)| := dI_asi t (-round (-t))
    _ = |-(-t - round (-t))| := by push_cast;ring_nf
    _ = dI (-t):=abs_neg _
lemma dI_eqh {t : ℝ} (ht : |t| ≤ 1/2) : dI t = |t| := by
 refine ZD (by simpa using dI_asi t 0) ?_
 unfold dI
 rcases eq_or_ne (round t) 0 with h0 | a6
 · simp [h0]
 ·
  have m6 : (1:ℝ)≤ |(round t:ℝ)| := by
   have : 1≤ |round t| := QL a6
   exact_mod_cast this
  have f6 : |(round t:ℝ)| - |t| ≤ |t - round t| := by
   have:=Wg (round t:ℝ) t
   rw [We] at this
   exact this
  linarith
lemma dI_al (x y:ℝ) : dI (x+y)≤ dI x+dI y:=by
 calc dI (x+y)≤ |(x+y) - (round x+round y:ℤ)| :=
       dI_asi (x+y) (round x+round y)
   _ = |(x - round x)+(y - round y)| := by push_cast;ring_nf
   _ ≤ |x - round x| + |y - round y| := abs_add_le _ _
lemma norm_eChar_sub_one (x:ℝ) : ‖eC x - 1‖=2 * |Real.sin (pi*x)| := by
 have h1 : eC x - 1=eC (x/2)*(eC (x/2) - eC (-(x/2))):=by
  rw [Xe,← eCa,← eCa]
  have ha : x/2+x/2=x:=by ring
  have hb : x/2+-(x/2)=0:=by ring
  rw [ha,hb,eC0]
 rw [h1,norm_mul,neC,one_mul]
 have h2 : eC (x/2) - eC (-(x/2))=2*Complex.I*Real.sin (pi*x):=by
  have eb : (Real.sin (pi*x):ℂ) =
    (Complex.exp ((pi*x:ℂ)*Complex.I) -
     Complex.exp (-((pi*x:ℂ)*Complex.I)))/(2*Complex.I):=by
   rw [Complex.ofReal_sin,Complex.sin]
   have o0 : -(((pi*x:ℝ):ℂ)*Complex.I)=-((pi*x:ℝ):ℂ)*Complex.I:=by ring
   push_cast at o0 ⊢
   rw [← o0]
   have hI : Complex.I^2=-1:=Complex.I_sq
   have h2I : (2:ℂ)*Complex.I≠0:=by simp [Complex.I_ne_zero]
   field_simp
   linear_combination (Complex.exp (-(↑pi*↑x*Complex.I)) -
    Complex.exp (↑pi*↑x*Complex.I))*hI
  rw [eb]
  have uj : eC (x/2)=Complex.exp ((pi*x:ℂ)*Complex.I):=by simp only [eC];congr 1;push_cast;ring
  have u5 : eC (-(x/2))=Complex.exp (-((pi*x:ℂ)*Complex.I)):=by simp only [eC];congr 1;push_cast;ring
  rw [uj,u5]
  have h2I : (2:ℂ)*Complex.I≠0:=by simp [Complex.I_ne_zero]
  field_simp
 rw [h2,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_I,mul_one,norm_real,
  Real.norm_eq_abs]
lemma abs_sin_eq_abs_sin_abs (x:ℝ) : |Real.sin x| = abs (Real.sin |x|):=by
 rcases le_total 0 x with h | h
 · rw [Qk h]
 · rw [abs_of_nonpos h,Real.sin_neg,abs_neg]
lemma four_mul_distInt_le_norm_eChar_sub_one (t:ℝ) : 4*dI t≤ ‖eC t - 1‖:=by
 set u:=t - round t
 have w4 : |u| ≤ 1/2:=ZB t
 have he : eC t=eC u:=by
  have : t=u+(round t:ℤ):=by ring
  rw [this,eCai]
 rw [he,norm_eChar_sub_one]
 have c91 : |pi*u| ≤ pi/2:=by
  rw [abs_mul,Qg Z0]
  nlinarith [Z0]
 have eb : 2/pi * |pi*u| ≤ |Real.sin (pi*u)| := by
  rw [abs_sin_eq_abs_sin_abs]
  have gb : 0≤ Real.sin |pi*u| :=
   X1 (ann _) (by linarith [Z0])
  rw [Qk gb]
  exact Real.mul_le_sin (ann _) c91
 rw [abs_mul,Qg Z0] at eb
 have a02 : pi≠0:=Z0.ne'
 have : 2 * |u| ≤ |Real.sin (pi*u)| := by
  have b9 : 2/pi*(pi * |u|)=2 * |u| := by field_simp
  linarith
 change 4 * |u| ≤ 2 * |Real.sin (pi*u)|
 linarith
lemma norm_sum_eChar_range_le (a:ℤ) (L:ℕ) (t:ℝ) (ht : 0< dI t) :
  ‖∑ k∈range L,eC ((a+k:ℤ)*t)‖≤ 1/(2*dI t):=by
 have a6 : eC t≠1:=by
  intro h
  have:=four_mul_distInt_le_norm_eChar_sub_one t
  rw [h,sub_self,Xn] at this
  linarith
 have ap : ∑ k∈range L,eC ((a+k:ℤ)*t) =
   eC (a*t)*∑ k∈range L,(eC t)^k:=by
  rw [mul_sum]
  refine scong rfl λ k _↦ ?_
  push_cast
  rw [add_mul,eCa,eCnm]
 rw [ap,norm_mul,neC,one_mul,ZR a6,norm_div]
 have qn : ‖(eC t)^L - 1‖≤ 2:=by
  calc ‖(eC t)^L - 1‖≤ ‖(eC t)^L‖+‖(1:ℂ)‖:=XB _ _
    _ = 1^L+1:=by rw [norm_pow,neC,norm_one]
    _ = 2:=by norm_num
 have fb:=four_mul_distInt_le_norm_eChar_sub_one t
 calc ‖(eC t)^L - 1‖/‖eC t - 1‖
     ≤ 2/(4*dI t):=div_le_div₀ (by norm_num) qn (by positivity) fb
   _ = 1/(2*dI t):=by ring
lemma sum_eChar_div_nat (q:ℕ) (hq : 0< q) (n:ℤ) :
  ∑ a∈range q,eC ((a:ℝ)*n/q)=if (q:ℤ) ∣ n then (q:ℂ) else 0:=by
 split_ifs with hd
 ·
  obtain ⟨m,rfl⟩:=hd
  have c0 : ∀ a∈range q,eC ((a:ℝ)*((q:ℤ)*m:ℤ)/q)=1:=by
   intro a _
   have ek : (q:ℝ)≠0:=by positivity
   have b9 : (a:ℝ)*(((q:ℤ)*m:ℤ):ℝ)/q=((a*m:ℤ):ℝ):=by push_cast;field_simp
   rw [b9,eCi]
  rw [scong rfl c0]
  simp
 ·
  have a6 : eC ((n:ℝ)/q)≠1:=by
   intro h1
   have h0:=four_mul_distInt_le_norm_eChar_sub_one ((n:ℝ)/q)
   rw [h1,sub_self,Xn] at h0
   have oa : dI ((n:ℝ)/q)=0:=ZD (by linarith) (dI_nn _)
   unfold dI at oa
   rw [abs_eq_zero,sub_eq_zero] at oa
   have ek : (q:ℝ)≠0:=by positivity
   have b1 : (n:ℝ)=((round ((n:ℝ)/q)*(q:ℤ):ℤ):ℝ):=by
    push_cast
    exact (div_eq_iff ek).mp oa
   have hint : n=round ((n:ℝ)/q)*(q:ℤ):=by exact_mod_cast b1
   exact hd ⟨round ((n:ℝ)/q),by linarith⟩
  have c3 : ∑ a∈range q,eC ((a:ℝ)*n/q) =
    ∑ a∈range q,(eC ((n:ℝ)/q))^a:=by
   refine scong rfl λ a _↦ ?_
   rw [← eCnm]
   congr 1;ring
  rw [c3,ZR a6]
  have c1 : (eC ((n:ℝ)/q))^q=1:=by
   rw [← eCnm]
   have ek : (q:ℝ)≠0:=by positivity
   have : (q:ℝ)*((n:ℝ)/q)=(n:ℝ):=by field_simp
   rw [this,eCi]
  rw [c1,sub_self,zero_div]
noncomputable def fK (H:ℕ) (t:ℝ):ℝ:=
 if H=0 then 0 else (1/(H:ℝ))*‖∑ k∈range H,eC ((k:ℝ)*t)‖^2
lemma fejerK_nonneg (H:ℕ) (t:ℝ) : 0≤ fK H t:=by
 unfold fK
 split_ifs <;> positivity
lemma fejerK_zero (H:ℕ) (hH : 0< H) : fK H 0=H:=by
 unfold fK
 rw [Qq hH.ne']
 have f2 : ∑ k∈range H,eC ((k:ℝ)*0)=(H:ℂ):=by simp [eC0]
 rw [f2,Complex.norm_natCast]
 have hH' : (H:ℝ)≠0:=by positivity
 field_simp
lemma fejerK_le_inv_distInt_sq (H:ℕ) (hH : 0< H) (t:ℝ) (ht : 0< dI t) :
  fK H t≤ 1/(4*(H:ℝ)*(dI t)^2):=by
 unfold fK
 rw [Qq hH.ne']
 have t2 : ‖∑ k∈range H,eC ((k:ℝ)*t)‖≤ 1/(2*dI t):=by simpa using norm_sum_eChar_range_le 0 H t ht
 have b2 : ‖∑ k∈range H,eC ((k:ℝ)*t)‖^2≤ (1/(2*dI t))^2 :=
  Zm (by linarith [nrmnn (∑ k∈range H,eC ((k:ℝ)*t))]) t2
 calc (1/(H:ℝ))*‖∑ k∈range H,eC ((k:ℝ)*t)‖^2
     ≤ (1/(H:ℝ))*(1/(2*dI t))^2:=mlml b2 (by positivity)
   _ = 1/(4*(H:ℝ)*(dI t)^2):=by ring
lemma fejerK_eq_sum (H:ℕ) (hH : 0< H) (t:ℝ) :
  (fK H t:ℂ)=∑ h∈Finset.Ioo (-(H:ℤ)) (H:ℤ),
   ((1 - |(h:ℝ)| / (H:ℝ):ℝ):ℂ)*eC ((h:ℝ)*t):=by
 have d46 : (H:ℝ)≠0:=by positivity
 have qp : ((‖∑ k∈range H,eC ((k:ℝ)*t)‖^2:ℝ):ℂ) =
   ∑ a∈range H,∑ b∈range H,eC (((a:ℤ) - (b:ℤ):ℤ)*t):=by
  rw [sq_norm_eq_mul_conj]
  rw [map_sum,sum_mul]
  refine scong rfl λ a _↦ ?_
  rw [mul_sum]
  refine scong rfl λ b _↦ ?_
  rw [eCj,← eCa]
  congr 1;push_cast;ring
 unfold fK
 rw [Qq hH.ne',ofReal_mul,qp]
 rw [← Xw]
 have y2 : ∀ p∈range H ×ˢ range H,
   ((p.1:ℤ) - (p.2:ℤ))∈Finset.Ioo (-(H:ℤ)) (H:ℤ):=by
  intro ⟨a,b⟩ hp
  simp only [mem_product,mem_range,mem_Ioo] at hp ⊢
  omega
 rw [← Q1 y2]
 rw [mul_sum]
 refine scong rfl λ h hh↦ ?_
 have cg : ∑ p∈(range H ×ˢ range H).filter (λ p↦ (p.1:ℤ) - (p.2:ℤ)=h),
   eC (((p.1:ℤ) - (p.2:ℤ):ℤ)*t) =
   (((range H ×ˢ range H).filter (λ p↦ (p.1:ℤ) - (p.2:ℤ)=h)).card:ℂ) *
   eC ((h:ℝ)*t):=by
  rw [scong rfl (λ p hp↦ by
   have:=(Qa.mp hp).2
   rw [this])]
  simp [sum_const]
 rw [cg,← mul_assoc]
 congr 1
 have e5 : (((range H ×ˢ range H).filter
   (λ p↦ (p.1:ℤ) - (p.2:ℤ)=h)).card:ℝ)=(H:ℝ) - |(h:ℝ)| := by
  have hh1:=(mem_Ioo.mp hh).1
  have hh2:=(mem_Ioo.mp hh).2
  by_cases h0 : 0≤ h
  ·
   lift h to ℕ using h0
   have b3 : h< H:=by exact_mod_cast hh2
   have ch : (range H ×ˢ range H).filter (λ p↦ (p.1:ℤ) - (p.2:ℤ)=h) =
     (range (H - h)).image (λ b↦ (b+h,b)):=by
    ext ⟨a,b⟩
    simp only [mem_filter,mem_product,mem_range,mem_image]
    constructor
    ·
     rintro ⟨⟨ha,hb⟩,m1⟩
     exact ⟨b,by omega,Prod.ext (by omega) (by omega)⟩
    ·
     rintro ⟨b',hb',z8⟩
     injection z8 with h1 h2
     subst h1 h2
     exact ⟨⟨by omega,by omega⟩,by omega⟩
   rw [ch,Xr _ (λ x y yp↦ by injection yp)]
   rw [card_range]
   simp only [Int.cast_natCast,Qk (ncnn (α:=ℝ) h)]
   exact_mod_cast ZI b3.le
  ·
   push Not at h0
   have qs : 0≤ -h:=by omega
   lift (-h) to ℕ using qs with k hk
   have ew : h=-(k:ℤ):=by omega
   have b3 : k< H:=by omega
   have ch : (range H ×ˢ range H).filter (λ p↦ (p.1:ℤ) - (p.2:ℤ)=h) =
     (range (H - k)).image (λ a↦ (a,a+k)):=by
    ext ⟨a,b⟩
    simp only [mem_filter,mem_product,mem_range,mem_image]
    constructor
    ·
     rintro ⟨⟨ha,hb⟩,m1⟩
     exact ⟨a,by omega,Prod.ext (by omega) (by omega)⟩
    ·
     rintro ⟨a',ha',z8⟩
     injection z8 with h1 h2
     subst h1 h2
     exact ⟨⟨by omega,by omega⟩,by omega⟩
   rw [ch,Xr _ (λ x y yp↦ by injection yp)]
   rw [card_range,ew]
   simp only [Wj,Int.cast_natCast,abs_neg,Qk (ncnn (α:=ℝ) k)]
   exact_mod_cast ZI b3.le
 have a55 : (((range H ×ˢ range H).filter
   (λ p↦ (p.1:ℤ) - (p.2:ℤ)=h)).card:ℂ)=(((H:ℝ) - |(h:ℝ)|:ℝ):ℂ):=by
  exact_mod_cast e5
 rw [a55]
 have f21 : (H:ℂ)≠0:=by exact_mod_cast d46
 push_cast
 field_simp
lemma fejerK_ge_of_distInt_le (H:ℕ) (hH : 0< H) (t:ℝ)
  (ht : dI t≤ 1/(2*(H:ℝ))) : (H:ℝ)/3≤ fK H t:=by
 have g3 : (0:ℝ)< H:=by positivity
 set u:=t - round t
 have w4 : |u| ≤ 1/(2*(H:ℝ)):=ht
 have he : fK H t=fK H u:=by
  unfold fK
  split_ifs with h0
  · rfl
  ·
   congr 3
   refine scong rfl λ k _↦ ?_
   have hkt : (k:ℝ)*t=(k:ℝ)*u+(((k:ℤ)*round t:ℤ):ℝ):=by simp only [u];push_cast;ring
   rw [hkt,eCai]
 rw [he]
 by_cases cr : u=0
 · rw [cr,fejerK_zero H hH];linarith
 have a6 : eC u≠1:=by
  intro h1
  have:=four_mul_distInt_le_norm_eChar_sub_one u
  rw [h1,sub_self,Xn] at this
  have bk : |u| ≤ 1/2:=w4.trans (by
   have : (1:ℝ)≤ H:=by exact_mod_cast hH
   rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith)
  rw [dI_eqh bk] at this
  exact cr (abs_eq_zero.mp (ZD (by linarith) (ann u)))
 have i0 : ‖∑ k∈range H,eC ((k:ℝ)*u)‖ =
   |Real.sin (pi*H*u)| / |Real.sin (pi*u)| := by
  have h1 : ∑ k∈range H,eC ((k:ℝ)*u) =
    ∑ k∈range H,(eC u)^k :=
   scong rfl λ k _↦ eCnm k u
  rw [h1,ZR a6,norm_div,← eCnm,norm_eChar_sub_one ((H:ℝ)*u),
   norm_eChar_sub_one u]
  have o0 : pi*((H:ℝ)*u)=pi*H*u:=by ring
  rw [o0]
  ring
 unfold fK
 rw [Qq hH.ne',i0]
 have b52 : |pi*H*u| ≤ pi/2:=by
  rw [abs_mul,abs_mul,Qg Z0,Qg g3]
  calc pi*H * |u| ≤ pi*H*(1/(2*H)) :=
        mlml w4 (by positivity)
    _ = pi/2:=by field_simp
 have ps : 2*(H:ℝ) * |u| ≤ |Real.sin (pi*H*u)| := by
  rw [abs_sin_eq_abs_sin_abs]
  have f5 : 0≤ Real.sin |pi*H*u| :=
   X1 (ann _) (by linarith [Z0])
  rw [Qk f5]
  have b1:=Real.mul_le_sin (ann _) b52
  rw [abs_mul,abs_mul,Qg Z0,Qg g3] at b1 ⊢
  have a02 : pi≠0:=Z0.ne'
  have b9 : 2/pi*(pi*H * |u|)=2*H * |u| := by field_simp
  linarith
 have pt : |Real.sin (pi*u)| ≤ pi * |u| := by
  have:=Ww (x:=pi*u)
  rwa [abs_mul,Qg Z0] at this
 have ea : 0< |Real.sin (pi*u)| := by
  rw [abs_pos]
  have qf : 0< |pi*u| := by
   rw [abs_mul,Qg Z0]
   exact QU Z0 (abs_pos.mpr cr)
  have vw : |pi*u| < pi:=by
   rw [abs_mul,Qg Z0]
   have h1 : |u| ≤ 1/2:=w4.trans (by
    have : (1:ℝ)≤ H:=by exact_mod_cast hH
    rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith)
   nlinarith [Z0]
  intro h0
  have zi:=Real.sin_pos_of_pos_of_lt_pi qf vw
  have j4 : abs (Real.sin |pi*u|)=0:=by rw [← abs_sin_eq_abs_sin_abs,h0,abs_zero]
  rw [Qg zi] at j4
  linarith
 have zp : 2*(H:ℝ)/pi≤ |Real.sin (pi*H*u)| / |Real.sin (pi*u)| := by
  have o9 : 0< |u| := abs_pos.mpr cr
  calc 2*(H:ℝ)/pi=(2*(H:ℝ) * |u|)/(pi * |u|):=by field_simp
    _ ≤ |Real.sin (pi*H*u)| / |Real.sin (pi*u)| :=
        div_le_div₀ (by positivity) ps ea pt
 have c88 : 0≤ 2*(H:ℝ)/pi:=by positivity
 have b2 : (2*(H:ℝ)/pi)^2 ≤
   (|Real.sin (pi*H*u)| / |Real.sin (pi*u)|)^2 :=
  Zm (by linarith) zp
 have a03 : pi< 3.2:=Z4 XV (by norm_num)
 have tg : (1:ℝ)/3≤ 4/pi^2:=by
  rw [div_le_div_iff₀ (by norm_num) (XT Z0)]
  nlinarith [Z0]
 calc (H:ℝ)/3=(H:ℝ)*(1/3):=by ring
   _ ≤ (H:ℝ)*(4/pi^2):=mlml tg g3.le
   _ = (1/(H:ℝ))*(2*(H:ℝ)/pi)^2:=by field_simp;ring
   _ ≤ (1/(H:ℝ))*(|Real.sin (pi*H*u)| / |Real.sin (pi*u)|)^2 :=
       mlml b2 (by positivity)
lemma one_le_fejerK_of_distInt_le {δ : ℝ} (tj : 0< δ) (ti : δ≤ 1/4) (t:ℝ)
  (ht : dI t≤ δ) : 1≤ 12*δ*fK ⌊1/(2*δ)⌋₊ t:=by
 set H:=⌊1/(2*δ)⌋₊
 have cp : (2:ℝ)≤ 1/(2*δ):=by rw [le_div_iff₀ (by positivity)];linarith
 have hH2 : 2≤ H:=QP cp
 have g3 : 0< H:=by omega
 have u1 : (H:ℝ)≤ 1/(2*δ):=Q3 (by positivity)
 have un : 1/(4*δ)≤ (H:ℝ):=by
  have b3:=Qp (1/(2*δ))
  have h1 : 1≤ 1/(4*δ):=by rw [le_div_iff₀ (by positivity)];linarith
  have a2 : 1/(2*δ) - 1/(4*δ)=1/(4*δ):=by field_simp;ring
  linarith
 have htH : dI t≤ 1/(2*(H:ℝ)):=by
  refine ht.trans ?_
  rw [le_div_iff₀ (by positivity)]
  have : 2*δ*(H:ℝ)≤ 1:=by
   have:=mlml u1 (show (0:ℝ)≤ 2*δ by positivity)
   have a6 : (2*δ)≠0:=by positivity
   rwa [QI a6] at this
  linarith
 have r6:=fejerK_ge_of_distInt_le H g3 t htH
 calc (1:ℝ)=12*δ*(1/(4*δ)/3):=by field_simp;ring
   _ ≤ 12*δ*((H:ℝ)/3):=by gcongr
   _ ≤ 12*δ*fK H t:=mlml r6 (by positivity)
lemma min_one_inv_sq_le_dyadic_fejerK (N:ℕ) (hN : 1≤ N) (t:ℝ) :
  min (1:ℝ) (if dI t=0 then 1 else 1/((N:ℝ)*dI t)^2) ≤
   48*∑ j∈range (Nat.log 2 N+2),
    (4:ℝ)⁻¹^j*(fK (max 1 (N/2^j)) t/(max 1 (N/2^j):ℕ)):=by
 have dv : ∀ j,0≤ (4:ℝ)⁻¹^j*(fK (max 1 (N/2^j)) t/(max 1 (N/2^j):ℕ)) :=
  λ j↦ mnn (by positivity) (dnn (fejerK_nonneg _ _) (by positivity))
 by_cases q8 : dI t≤ 1/(2*(N:ℝ))
 ·
  have c4 : 0∈range (Nat.log 2 N+2):=QD.mpr (by omega)
  have h0 : max 1 (N/2^0)=N:=by simp [Wa hN]
  have hfj:=fejerK_ge_of_distInt_le N hN t q8
  have bo : (1:ℝ)/3 ≤
    (4:ℝ)⁻¹^0*(fK (max 1 (N/2^0)) t/(max 1 (N/2^0):ℕ)):=by
   rw [h0,pow_zero,one_mul,le_div_iff₀ (by positivity)]
   linarith
  have f2:=QV (λ j _↦ dv j) c4
  calc min (1:ℝ) (if dI t=0 then 1 else 1/((N:ℝ)*dI t)^2)
      ≤ 1:=ZQ _ _
    _ ≤ 48*(1/3):=by norm_num
    _ ≤ 48*_:=mlml (bo.trans f2) (by norm_num)
 ·
  push Not at q8
  have a3 : 0< dI t:=Z4 (by positivity) q8
  have xd : dI t≤ 1/2:=dI_h t
  set m:=⌊2*(N:ℝ)*dI t⌋₊
  have j7 : 1≤ m:=QP (by
   have : (1:ℝ)< 2*(N:ℝ)*dI t:=by rwa [div_lt_iff₀ (by positivity),mul_comm] at q8
   push_cast;linarith)
  have wi : m≤ N:=by
   refine W7 ?_
   have : 2*(N:ℝ)*dI t≤ N:=by nlinarith
   exact this
  set j:=Nat.log 2 m+1
  have a21 : j∈range (Nat.log 2 N+2):=by
   rw [mem_range]
   have : Nat.log 2 m≤ Nat.log 2 N:=W6 wi
   omega
  have b04 : 2^(j - 1)≤ m:=by
   simp only [j,Nat.add_sub_cancel]
   exact Xt 2 (by omega)
  have rd : m< 2^j:=Zs (by norm_num) m
  have e87 : 2*(N:ℝ)*dI t< (2^j:ℕ):=by
   have h1 : 2*(N:ℝ)*dI t< (m:ℝ)+1:=Qp _
   have h2 : m+1≤ 2^j:=rd
   have h3 : (m:ℝ)+1≤ (2^j:ℕ):=by exact_mod_cast h2
   linarith
  have d57 : (2^(j - 1):ℕ)≤ 2*(N:ℝ)*dI t:=by
   have h1 : (2^(j - 1):ℕ)≤ (m:ℝ):=by exact_mod_cast b04
   exact h1.trans (Q3 (by positivity))
  set Nj:=max 1 (N/2^j)
  have xt : 0< Nj:=Nat.lt_of_lt_of_le XD (Qr _ _)
  have se : dI t≤ 1/(2*(Nj:ℝ)):=by
   by_cases f4 : N/2^j=0
   ·
    have : Nj=1:=by simp [Nj,f4]
    rw [this];simpa using xd
   ·
    have a75 : Nj=N/2^j:=Wa (Qf f4)
    rw [a75,le_div_iff₀ (by positivity)]
    have b4 : (N/2^j:ℕ)*(2^j:ℕ)≤ N:=Wx N (2^j)
    have f42 : ((N/2^j:ℕ):ℝ)*(2^j:ℕ)≤ N:=by exact_mod_cast b4
    have d76 : (0:ℝ)< (2^j:ℕ):=by positivity
    nlinarith
  have hfj:=fejerK_ge_of_distInt_le Nj xt t se
  have bo : (1/3:ℝ)*(4:ℝ)⁻¹^j ≤
    (4:ℝ)⁻¹^j*(fK Nj t/(Nj:ℝ)):=by
   rw [mul_comm (1/3:ℝ)]
   refine mlml ?_ (by positivity)
   rw [le_div_iff₀ (by positivity)]
   linarith
  have f2:=QV (λ i _↦ dv i) a21
  have h4j : 1/((N:ℝ)*dI t)^2≤ 16*(4:ℝ)⁻¹^j:=by
   have c1 : (2^j:ℝ)=2*((2^(j - 1):ℕ):ℝ):=by
    have x8 : j=j - 1+1:=by omega
    conv_lhs=>rw [x8,XY]
    push_cast;ring
   have d02 : (2^j:ℝ)/4≤ (N:ℝ)*dI t:=by linarith
   have b2 : ((2^j:ℝ)/4)^2≤ ((N:ℝ)*dI t)^2 :=
    Zm (by linarith [QU (show (0:ℝ)< N by positivity) a3]) d02
   calc 1/((N:ℝ)*dI t)^2
       ≤ 1/((2^j:ℝ)/4)^2:=odle (by positivity) b2
     _ = 16*(4:ℝ)⁻¹^j:=by
         rw [Xo]
         have h4 : (4:ℝ)^j=(2^j:ℝ)^2:=by rw [← pow_mul,mul_comm,pow_mul];norm_num
         rw [h4];field_simp;ring
  have bw : min (1:ℝ) (if dI t=0 then 1 else 1/((N:ℝ)*dI t)^2) ≤
    16*(4:ℝ)⁻¹^j:=by
   rw [Qq a3.ne']
   exact (min_le_right _ _).trans h4j
  calc min (1:ℝ) (if dI t=0 then 1 else 1/((N:ℝ)*dI t)^2)
      ≤ 16*(4:ℝ)⁻¹^j:=bw
    _ = 48*((1/3:ℝ)*(4:ℝ)⁻¹^j):=by ring
    _ ≤ 48*_:=mlml (bo.trans f2) (by norm_num)
lemma sum_fejerK_separated {ι : Type*} (S : Finset ι) (θ : ι→ℝ) (N M:ℕ)
  (hN : 0< N) (hM : 0< M)
  (f3 : ∀ r∈S,∀ s∈S,r≠s→1/(N:ℝ)≤ dI (θ r - θ s))
  (r : ι) (hr : r∈S) :
  ∑ s∈S,fK M (θ r - θ s)≤ (M:ℝ)+4*(N:ℝ)^2/(M:ℝ):=by
 have d0 : ∑ s∈S,fK M (θ r - θ s) =
   fK M 0+∑ s∈S.erase r,fK M (θ r - θ s):=by
  rw [← ZM S (λ s↦ fK M (θ r - θ s)) hr,sub_self]
 rw [d0,fejerK_zero M hM]
 suffices b19 : ∑ s∈S.erase r,fK M (θ r - θ s)≤ 4*(N:ℝ)^2/(M:ℝ) by linarith
 let side (s : ι) : Bool:=decide (0≤ (θ r - θ s) - round (θ r - θ s))
 let bucket (s : ι):ℕ:= ⌊(N:ℝ)*dI (θ r - θ s)⌋₊
 have x9 : ∀ s∈S.erase r,1≤ bucket s:=by
  intro s hs
  have a6 : r≠s:=(ZA.mp hs).1.symm
  have zl:=f3 r hr s (Xq hs) a6
  refine QP ?_
  push_cast
  rwa [div_le_iff₀ (by positivity),mul_comm] at zl
 have t1 : Set.InjOn (λ s↦ (side s,bucket s)) (S.erase r : Set ι):=by
  intro s₁ p0 s₂ p9 b9
  have jh : side s₁=side s₂:=congrArg Prod.fst b9
  have uh : bucket s₁=bucket s₂:=congrArg Prod.snd b9
  by_contra a6
  set u₁:=(θ r - θ s₁) - round (θ r - θ s₁)
  set u₂:=(θ r - θ s₂) - round (θ r - θ s₂)
  have d25 : |u₁ - u₂| < 1/(N:ℝ):=by
   have f29 : (bucket s₁:ℝ)≤ (N:ℝ) * |u₁| := Q3 (mnn (by positivity) (ann _))
   have f30 : (N:ℝ) * |u₁| < (bucket s₁:ℝ)+1:=Qp _
   have f26 : (bucket s₁:ℝ)≤ (N:ℝ) * |u₂| := by rw [uh];exact Q3 (mnn (by positivity) (ann _))
   have f27 : (N:ℝ) * |u₂| < (bucket s₁:ℝ)+1:=by rw [uh];exact Qp _
   have c79 : (0≤ u₁∧0≤ u₂)∨(u₁< 0∧u₂< 0):=by
    simp only [side,decide_eq_decide] at jh
    by_cases h : 0≤ u₁
    · exact Or.inl ⟨h,jh.mp h⟩
    ·
     push Not at h
     exact Or.inr ⟨h,not_le.mp (λ h2↦ (not_le.mpr h) (jh.mpr h2))⟩
   have j4 : |u₁ - u₂| = abs (|u₁| - |u₂|):=by
    rcases c79 with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rw [Qk h1,Qk h2]
    · rw [XL h1,XL h2,show -u₁ - -u₂=-(u₁ - u₂) by ring,abs_neg]
   rw [j4,lt_div_iff₀ (by positivity),mul_comm]
   have qy : (N:ℝ)*abs (|u₁| - |u₂|)=abs ((N:ℝ) * |u₁| - (N:ℝ) * |u₂|):=by rw [← Xe,abs_mul,Qg (show (0:ℝ)< N by positivity)]
   rw [qy,Xg]
   constructor <;> linarith
  have d23 : dI (θ s₁ - θ s₂)≤ |u₁ - u₂| := by
   have c82 : θ s₁ - θ s₂=-(u₁ - u₂) - (round (θ r - θ s₁) - round (θ r - θ s₂):ℤ):=by simp only [u₁,u₂];push_cast;ring
   have : dI (θ s₁ - θ s₂)=dI (-(u₁ - u₂)):=by rw [c82,sub_eq_add_neg,← Wj,dI_ai]
   rw [this,dI_neg]
   exact (dI_asi (u₁ - u₂) 0).trans (by simp)
  have d91:=f3 s₁ (Xq p0) s₂ (Xq p9) a6
  linarith
 have c0 : ∀ s∈S.erase r,
   fK M (θ r - θ s)≤ ((N:ℝ)^2/(4*(M:ℝ)))*(1/((bucket s:ℝ)^2)):=by
  intro s hs
  have hb1:=x9 s hs
  have ug : (bucket s:ℝ)/(N:ℝ)≤ dI (θ r - θ s):=by
   rw [div_le_iff₀ (by positivity),mul_comm]
   exact Q3 (mnn (by positivity) (dI_nn _))
  have a3 : 0< dI (θ r - θ s) :=
   Qd (X4 (by exact_mod_cast hb1) (by positivity)) ug
  refine (fejerK_le_inv_distInt_sq M hM _ a3).trans ?_
  have e51 : (0:ℝ)≤ (bucket s:ℝ)/(N:ℝ):=by positivity
  have b2 : ((bucket s:ℝ)/(N:ℝ))^2≤ (dI (θ r - θ s))^2 :=
   Zm (by linarith) ug
  calc 1/(4*(M:ℝ)*(dI (θ r - θ s))^2)
      ≤ 1/(4*(M:ℝ)*((bucket s:ℝ)/(N:ℝ))^2) :=
        odle (by positivity) (mlml b2 (by positivity))
    _ = ((N:ℝ)^2/(4*(M:ℝ)))*(1/(bucket s:ℝ)^2):=by
        have : (bucket s:ℝ)≠0:=by exact_mod_cast (show bucket s≠0 by omega)
        field_simp
 refine (sls c0).trans ?_
 rw [← mul_sum]
 have so : ∀ s∈S.erase r,bucket s≤ N:=by
  intro s _
  refine W7 ?_
  have:=dI_h (θ r - θ s)
  nlinarith
 have a2 : (S.erase r).image (λ s↦ (side s,bucket s)) ⊆
   ({true,false} : Finset Bool) ×ˢ Icc 1 N:=by
  intro x hx
  obtain ⟨s,hs,rfl⟩:=QE.mp hx
  refine mem_product.mpr ⟨by cases side s <;> simp,mem_Icc.mpr ⟨x9 s hs,so s hs⟩⟩
 have pj : ∑ s∈S.erase r,(1:ℝ)/(bucket s:ℝ)^2≤ 4:=by
  have b9 : ∑ s∈S.erase r,(1:ℝ)/(bucket s:ℝ)^2 =
    ∑ p∈(S.erase r).image (λ s↦ (side s,bucket s)),(1:ℝ)/(p.2:ℝ)^2:=by
   rw [Zf (λ a ha b hb h↦ t1 ha hb h)]
  rw [b9]
  refine (slss a2 (λ _ _ _↦ by positivity)).trans ?_
  rw [Finset.sum_product]
  simp only [Q4,Finset.mem_singleton,Bool.true_eq_false,not_false_eq_true,
   Finset.sum_singleton]
  have um : ∑ k∈Icc 1 N,(1:ℝ)/(k:ℝ)^2≤ 2:=by
   have zi : Icc 1 N=insert 1 (Icc 2 N):=by ext x;simp only [mem_Icc,mem_insert];omega
   rw [zi,Q4 (by simp)]
   have:=sI2 N
   norm_num at this ⊢
   linarith
  linarith
 calc ((N:ℝ)^2/(4*(M:ℝ)))*∑ s∈S.erase r,(1:ℝ)/(bucket s:ℝ)^2
     ≤ ((N:ℝ)^2/(4*(M:ℝ)))*4:=mlml pj (by positivity)
   _ = (N:ℝ)^2/(M:ℝ):=by ring
   _ ≤ 4*(N:ℝ)^2/(M:ℝ):=by
       have d2 : (0:ℝ)≤ (N:ℝ)^2/(M:ℝ):=by positivity
       have h4 : 4*(N:ℝ)^2/(M:ℝ)=4*((N:ℝ)^2/(M:ℝ)):=by ring
       linarith
lemma fejer_large_sieve_dual {ι : Type*} (S : Finset ι) (θ : ι→ℝ) (c : ι→ℂ)
  (N M:ℕ) (hN : 0< N) (hM : 0< M)
  (f3 : ∀ r∈S,∀ s∈S,r≠s→1/(N:ℝ)≤ dI (θ r - θ s)) :
  ∑ n∈Finset.Ioo (-(M:ℤ)) (M:ℤ),
   (1 - |(n:ℝ)| / (M:ℝ))*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2 ≤
   ((M:ℝ)+4*(N:ℝ)^2/(M:ℝ))*∑ r∈S,‖c r‖^2:=by
 have e1 : ((∑ n∈Finset.Ioo (-(M:ℤ)) (M:ℤ),
   (1 - |(n:ℝ)| / (M:ℝ))*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2:ℝ):ℂ) =
   ∑ r∈S,∑ s∈S,c r*starRingEnd ℂ (c s)*(fK M (θ r - θ s):ℂ):=by
  rw [ofReal_sum]
  have g7 : ∀ n∈Finset.Ioo (-(M:ℤ)) (M:ℤ),
    (((1 - |(n:ℝ)| / (M:ℝ))*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2:ℝ):ℂ) =
    ∑ r∈S,∑ s∈S,c r*starRingEnd ℂ (c s) *
     ((((1 - |(n:ℝ)| / (M:ℝ)):ℝ):ℂ)*eC ((n:ℝ)*(θ r - θ s))):=by
   intro n _
   rw [ofReal_mul,sq_norm_eq_mul_conj,map_sum,sum_mul,mul_sum]
   refine scong rfl λ r _↦ ?_
   rw [mul_sum,mul_sum]
   refine scong rfl λ s _↦ ?_
   rw [Wb,eCj]
   have b1 : eC ((n:ℝ)*θ r)*eC (-((n:ℝ)*θ s))=eC ((n:ℝ)*(θ r - θ s)):=by rw [← eCa];congr 1;ring
   calc (((1 - |(n:ℝ)| / (M:ℝ)):ℝ):ℂ) *
         (c r*eC ((n:ℝ)*θ r)*(starRingEnd ℂ (c s)*eC (-((n:ℝ)*θ s))))
       = c r*starRingEnd ℂ (c s) *
         ((((1 - |(n:ℝ)| / (M:ℝ)):ℝ):ℂ)*(eC ((n:ℝ)*θ r)*eC (-((n:ℝ)*θ s)))):=by ring
     _ = _:=by rw [b1]
  rw [scong rfl g7]
  rw [sum_comm]
  refine scong rfl λ r _↦ ?_
  rw [sum_comm]
  refine scong rfl λ s _↦ ?_
  rw [← mul_sum,← fejerK_eq_sum M hM (θ r - θ s)]
 have wm : ∑ n∈Finset.Ioo (-(M:ℤ)) (M:ℤ),
   (1 - |(n:ℝ)| / (M:ℝ))*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2 ≤
   ∑ r∈S,∑ s∈S,‖c r‖*‖c s‖*fK M (θ r - θ s):=by
  have g5:=congrArg Complex.re e1
  simp only [Complex.ofReal_re] at g5
  rw [g5]
  calc (∑ r∈S,∑ s∈S,c r*starRingEnd ℂ (c s)*(fK M (θ r - θ s):ℂ)).re
      ≤ ‖∑ r∈S,∑ s∈S,c r*starRingEnd ℂ (c s)*(fK M (θ r - θ s):ℂ)‖ :=
        Ze _
    _ ≤ ∑ r∈S,‖∑ s∈S,c r*starRingEnd ℂ (c s)*(fK M (θ r - θ s):ℂ)‖ :=
        Qj _ _
    _ ≤ ∑ r∈S,∑ s∈S,‖c r*starRingEnd ℂ (c s)*(fK M (θ r - θ s):ℂ)‖ :=
        sls λ r _↦ Qj _ _
    _ = ∑ r∈S,∑ s∈S,‖c r‖*‖c s‖*fK M (θ r - θ s):=by
        refine scong rfl λ r _↦ scong rfl λ s _↦ ?_
        rw [norm_mul,norm_mul,RCLike.norm_conj,norm_real,Real.norm_eq_abs,
          Qk (fejerK_nonneg M _)]
 have zm : ∑ r∈S,∑ s∈S,‖c r‖*‖c s‖*fK M (θ r - θ s) ≤
   ∑ r∈S,‖c r‖^2*(∑ s∈S,fK M (θ r - θ s)):=by
  have h1 : ∑ r∈S,∑ s∈S,‖c r‖*‖c s‖*fK M (θ r - θ s) ≤
    ∑ r∈S,∑ s∈S,((‖c r‖^2+‖c s‖^2)/2)*fK M (θ r - θ s):=by
   refine sls λ r _↦ sls λ s _↦ ?_
   refine mlmr ?_ (fejerK_nonneg M _)
   nlinarith [Qh (‖c r‖ - ‖c s‖)]
  refine h1.trans (le_of_eq ?_)
  have c75 : ∀ r s,fK M (θ s - θ r)=fK M (θ r - θ s):=by
   intro r s
   unfold fK
   split_ifs with h0
   · rfl
   ·
    congr 2
    have av : (∑ k∈range M,eC ((k:ℝ)*(θ s - θ r))) =
      starRingEnd ℂ (∑ k∈range M,eC ((k:ℝ)*(θ r - θ s))):=by
     rw [map_sum]
     refine scong rfl λ k _↦ ?_
     rw [eCj];congr 1;ring
    rw [av,RCLike.norm_conj]
  have d0 : ∑ r∈S,∑ s∈S,((‖c r‖^2+‖c s‖^2)/2)*fK M (θ r - θ s) =
    (1/2)*(∑ r∈S,∑ s∈S,‖c r‖^2*fK M (θ r - θ s)) +
    (1/2)*(∑ r∈S,∑ s∈S,‖c s‖^2*fK M (θ r - θ s)):=by
   rw [mul_sum,mul_sum,← sum_add_distrib]
   refine scong rfl λ r _↦ ?_
   rw [mul_sum,mul_sum,← sum_add_distrib]
   refine scong rfl λ s _↦ ?_
   ring
  rw [d0]
  have h9 : ∑ r∈S,∑ s∈S,‖c s‖^2*fK M (θ r - θ s) =
    ∑ r∈S,∑ s∈S,‖c r‖^2*fK M (θ r - θ s):=by
   rw [sum_comm]
   refine scong rfl λ r _↦ scong rfl λ s _↦ ?_
   rw [c75]
  rw [h9]
  have ap : ∑ r∈S,∑ s∈S,‖c r‖^2*fK M (θ r - θ s) =
    ∑ r∈S,‖c r‖^2*∑ s∈S,fK M (θ r - θ s) :=
   scong rfl λ r _↦ (mul_sum _ _ _).symm
  rw [ap];ring
 refine (wm.trans zm).trans ?_
 rw [mul_sum]
 refine sls λ r hr↦ ?_
 rw [mul_comm (‖c r‖^2)]
 exact mlmr (sum_fejerK_separated S θ N M hN hM f3 r hr) (Qh _)
lemma large_sieve_dual_Ioo {ι : Type*} (S : Finset ι) (θ : ι→ℝ) (c : ι→ℂ)
  (N L:ℕ) (hN : 0< N) (hLN : L≤ N)
  (f3 : ∀ r∈S,∀ s∈S,r≠s→1/(N:ℝ)≤ dI (θ r - θ s)) :
  ∑ n∈Finset.Ioo (-(L:ℤ)) (L:ℤ),‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2 ≤
   12*(N:ℝ)*∑ r∈S,‖c r‖^2:=by
 have h2N : 0< 2*N:=by omega
 have h1 : ∑ n∈Finset.Ioo (-(L:ℤ)) (L:ℤ),‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2 ≤
   2*∑ n∈Finset.Ioo (-((2*N:ℕ):ℤ)) ((2*N:ℕ):ℤ),
    (1 - |(n:ℝ)| / ((2*N:ℕ):ℝ))*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2:=by
  rw [mul_sum]
  have a2 : Finset.Ioo (-(L:ℤ)) (L:ℤ) ⊆
    Finset.Ioo (-((2*N:ℕ):ℤ)) ((2*N:ℕ):ℤ):=by
   intro n hn;simp only [mem_Ioo] at hn ⊢;omega
  refine (sls λ n hn↦ ?_).trans
   (slss a2 λ n hn _↦ ?_)
  ·
   have c4:=mem_Ioo.mp hn
   have u3 : -(N:ℝ)≤ (n:ℝ):=by exact_mod_cast (by omega : -(N:ℤ)≤ n)
   have u4 : (n:ℝ)≤ (N:ℝ):=by exact_mod_cast (by omega : n≤ (N:ℤ))
   have j4 : |(n:ℝ)| ≤ (N:ℝ):=W2.mpr ⟨u3,u4⟩
   have hw : 1/2≤ 1 - |(n:ℝ)| / ((2*N:ℕ):ℝ):=by
    have h2 : |(n:ℝ)| / ((2*N:ℕ):ℝ)≤ 1/2:=by
     push_cast
     rw [div_le_iff₀ (by positivity)]
     linarith
    linarith
   nlinarith [Qh ‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖]
  ·
   have c4:=mem_Ioo.mp hn
   have u3 : -((2*N:ℕ):ℝ)≤ (n:ℝ):=by exact_mod_cast (by omega : -((2*N:ℕ):ℤ)≤ n)
   have u4 : (n:ℝ)≤ ((2*N:ℕ):ℝ):=by exact_mod_cast (by omega : n≤ ((2*N:ℕ):ℤ))
   have j4 : |(n:ℝ)| ≤ ((2*N:ℕ):ℝ):=W2.mpr ⟨u3,u4⟩
   have hw : 0≤ 1 - |(n:ℝ)| / ((2*N:ℕ):ℝ):=by
    have : |(n:ℝ)| / ((2*N:ℕ):ℝ)≤ 1:=(Q5 (by positivity)).mpr j4
    linarith
   exact mnn (by norm_num) (mnn hw (Qh _))
 have h2:=fejer_large_sieve_dual S θ c N (2*N) hN h2N f3
 have fe : ((2*N:ℕ):ℝ)+4*(N:ℝ)^2/((2*N:ℕ):ℝ)=4*(N:ℝ):=by
  push_cast
  have sx : (N:ℝ)≠0:=by positivity
  field_simp;ring
 rw [fe] at h2
 have f5 : 0≤ ∑ r∈S,‖c r‖^2:=snn λ _ _↦ Qh _
 nlinarith
lemma ls_prim {ι : Type*} (S : Finset ι) (θ : ι→ℝ) (a : ℕ→ℂ)
  (N Q:ℕ) (hN : 0< N) (hQ : 0< Q)
  (f3 : ∀ r∈S,∀ s∈S,r≠s→1/(Q:ℝ)≤ dI (θ r - θ s)) :
  ∑ r∈S,‖∑ n∈Icc N (2*N),a n*eC ((n:ℝ)*θ r)‖^2 ≤
   (4*(N:ℝ)+8*(Q:ℝ))*∑ n∈Icc N (2*N),‖a n‖^2:=by
 set F : ι→ℂ:=fun r=>∑ n∈Icc N (2*N),a n*eC ((n:ℝ)*θ r)
 set c : ι→ℂ:=fun r=>starRingEnd ℂ (F r)
 have i0 : ((∑ r∈S,‖F r‖^2:ℝ):ℂ) =
   ∑ n∈Icc N (2*N),a n*(∑ r∈S,c r*eC ((n:ℝ)*θ r)):=by
  rw [ofReal_sum]
  calc ∑ r∈S,((‖F r‖^2:ℝ):ℂ)
      = ∑ r∈S,F r*c r:=scong rfl λ r _↦ sq_norm_eq_mul_conj _
    _ = ∑ r∈S,∑ n∈Icc N (2*N),a n*(c r*eC ((n:ℝ)*θ r)):=by
        refine scong rfl λ r _↦ ?_
        simp only [F,sum_mul]
        refine scong rfl λ n _↦ by ring
    _ = ∑ n∈Icc N (2*N),a n*(∑ r∈S,c r*eC ((n:ℝ)*θ r)):=by
        rw [sum_comm]
        refine scong rfl λ n _↦ (mul_sum _ _ _).symm
 have ij : (∑ r∈S,‖F r‖^2)^2 ≤
   (∑ n∈Icc N (2*N),‖a n‖^2) *
   (∑ n∈Icc N (2*N),‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2):=by
  have g5:=congrArg Complex.re i0
  simp only [Complex.ofReal_re] at g5
  have b4 : ∑ r∈S,‖F r‖^2 ≤
    ∑ n∈Icc N (2*N),‖a n‖*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖:=by
   rw [g5]
   calc (∑ n∈Icc N (2*N),a n*∑ r∈S,c r*eC ((n:ℝ)*θ r)).re
       ≤ ‖∑ n∈Icc N (2*N),a n*∑ r∈S,c r*eC ((n:ℝ)*θ r)‖ :=
         Ze _
     _ ≤ ∑ n∈Icc N (2*N),‖a n*∑ r∈S,c r*eC ((n:ℝ)*θ r)‖ :=
         Qj _ _
     _ = ∑ n∈Icc N (2*N),‖a n‖*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖ :=
         scong rfl λ _ _↦ norm_mul _ _
  have f5 : 0≤ ∑ r∈S,‖F r‖^2:=snn λ _ _↦ Qh _
  exact (Zm (by linarith) b4).trans (QJ _ _ _)
 set c' : ι→ℂ:=fun r=>c r*eC ((N:ℝ)*θ r)
 set M_f:ℕ:= max (2*N) (2*Q)
 have ya : 2*N≤ M_f:=Qr _ _
 have xz : 2*Q≤ M_f:=Qo _ _
 have c10 : M_f≤ 2*N+2*Q:=max_le (by omega) (by omega)
 have a81 : 0< M_f:=by omega
 have ec : ∑ n∈Icc N (2*N),‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2 ≤
   2*∑ k∈Finset.Ioo (-(M_f:ℤ)) (M_f:ℤ),
    (1 - |(k:ℝ)| / (M_f:ℝ))*‖∑ r∈S,c' r*eC ((k:ℝ)*θ r)‖^2:=by
  have c3 : ∑ n∈Icc N (2*N),‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2 =
    ∑ k∈Icc (0:ℤ) (N:ℤ),‖∑ r∈S,c' r*eC ((k:ℝ)*θ r)‖^2:=by
   refine XP (λ n _↦ ((n - N:ℕ):ℤ)) ?_ ?_ ?_ ?_
   · intro n hn;simp only [mem_Icc] at hn ⊢;omega
   · intro n₁ gt n₂ gs h;simp only [mem_Icc] at gt gs;omega
   ·
    intro k hk
    simp only [mem_Icc] at hk
    refine ⟨N+k.toNat,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
   ·
    intro n hn
    congr 2
    refine scong rfl λ r _↦ ?_
    have hnN : N≤ n:=(mem_Icc.mp hn).1
    simp only [c',mul_assoc]
    congr 1
    rw [← eCa]
    congr 1
    have : ((n - N:ℕ):ℝ)=(n:ℝ) - N:=ZI hnN
    push_cast;rw [this];ring
  rw [c3,mul_sum]
  have a2 : Icc (0:ℤ) (N:ℤ)⊆Finset.Ioo (-(M_f:ℤ)) (M_f:ℤ):=by intro k hk;simp only [mem_Icc,mem_Ioo] at hk ⊢;omega
  refine (sls λ k hk↦ ?_).trans
   (slss a2 λ k hk _↦ ?_)
  ·
   have uc:=mem_Icc.mp hk
   have j4 : |(k:ℝ)| ≤ N:=by rw [Qk (by exact_mod_cast uc.1)];exact_mod_cast uc.2
   have d39 : 2*(N:ℝ)≤ (M_f:ℝ):=by exact_mod_cast ya
   have hw : 1/2≤ 1 - |(k:ℝ)| / (M_f:ℝ):=by
    have : |(k:ℝ)| / (M_f:ℝ)≤ 1/2:=by rw [div_le_iff₀ (by positivity)];linarith
    linarith
   nlinarith [Qh ‖∑ r∈S,c' r*eC ((k:ℝ)*θ r)‖]
  ·
   have uc:=mem_Ioo.mp hk
   have u3 : -(M_f:ℝ)≤ (k:ℝ):=by exact_mod_cast (by omega : -(M_f:ℤ)≤ k)
   have u4 : (k:ℝ)≤ (M_f:ℝ):=by exact_mod_cast (by omega : k≤ (M_f:ℤ))
   have j4 : |(k:ℝ)| ≤ (M_f:ℝ):=W2.mpr ⟨u3,u4⟩
   have hw : 0≤ 1 - |(k:ℝ)| / (M_f:ℝ):=by
    have : |(k:ℝ)| / (M_f:ℝ)≤ 1:=(Q5 (by positivity)).mpr j4
    linarith
   exact mnn (by norm_num) (mnn hw (Qh _))
 have b87:=fejer_large_sieve_dual S θ c' Q M_f hQ a81 f3
 have sn : ∑ r∈S,‖c' r‖^2=∑ r∈S,‖F r‖^2:=by
  refine scong rfl λ r _↦ ?_
  simp only [c',c,norm_mul,neC,mul_one,RCLike.norm_conj]
 rw [sn] at b87
 have c54 : 2*((M_f:ℝ)+4*(Q:ℝ)^2/(M_f:ℝ))≤ 4*(N:ℝ)+8*(Q:ℝ):=by
  have e62 : (M_f:ℝ)≤ 2*(N:ℝ)+2*(Q:ℝ):=by exact_mod_cast c10
  have d38 : 2*(Q:ℝ)≤ (M_f:ℝ):=by exact_mod_cast xz
  have f4 : 4*(Q:ℝ)^2/(M_f:ℝ)≤ 2*(Q:ℝ):=by
   rw [div_le_iff₀ (by positivity)]
   nlinarith
  linarith
 have e9 : (∑ r∈S,‖F r‖^2)^2 ≤
   (∑ n∈Icc N (2*N),‖a n‖^2) *
   ((4*(N:ℝ)+8*(Q:ℝ))*∑ r∈S,‖F r‖^2):=by
  refine ij.trans (mlml ?_ (snn λ _ _↦ Qh _))
  refine ec.trans ?_
  nlinarith [snn (s:=S) (f:=fun r=>‖F r‖^2) (λ _ _↦ Qh _)]
 by_cases hF0 : ∑ r∈S,‖F r‖^2=0
 ·
  rw [hF0]
  exact mnn (by positivity) (snn λ _ _↦ Qh _)
 ·
  have f22 : 0< ∑ r∈S,‖F r‖^2 :=
   Z5 (snn λ _ _↦ Qh _) (Ne.symm hF0)
  nlinarith
noncomputable def sG (D:ℕ):ℝ:=
 ∑ r∈(Icc 1 D).filter Squarefree,(1:ℝ)/r.totient
lemma sG_ge1 (D:ℕ) (hD : 1≤ D) : 1≤ sG D:=by
 unfold sG
 have h1 : 1∈(Icc 1 D).filter Squarefree:=by simp [mem_filter,mem_Icc,hD]
 have b4:=QV (f:=fun r : ℕ=>(1:ℝ)/r.totient)
  (λ _ _↦ by positivity) h1
 simpa using b4
lemma sG_pos (D:ℕ) (hD : 1≤ D) : 0< sG D :=
 Qd zero_lt_one (sG_ge1 D hD)
def rad (n:ℕ):ℕ:= ∏ p∈n.primeFactors,p
lemma rad_squarefree (n:ℕ) : Squarefree (rad n):=by
 unfold rad
 rw [Xx]
 intro p hp gq
 have c4 : ∀ q∈n.primeFactors,Nat.Prime q:=fun q hq=>Nat.prime_of_mem_primeFactors hq
 by_cases a01 : p∈n.primeFactors
 ·
  rw [← Finset.mul_prod_erase n.primeFactors (λ q↦ q) a01] at gq
  have hd : p ∣ ∏ q∈n.primeFactors.erase p,q:=(mul_dvd_mul_iff_left hp.ne_zero).mp gq
  obtain ⟨q,hq,g2⟩:=(hp.prime.dvd_finsetProd_iff _).mp hd
  have r2:=c4 q (Xq hq)
  have v3 : p=q:=(QA hp r2).mp g2
  exact (ZA.mp hq).1 v3.symm
 ·
  have hd : p ∣ ∏ q∈n.primeFactors,q:=(Q2 p p).trans gq
  obtain ⟨q,hq,g2⟩:=(hp.prime.dvd_finsetProd_iff _).mp hd
  have v3:=(QA hp (c4 q hq)).mp g2
  exact a01 (v3 ▸ hq)
lemma rad_dvd (n:ℕ) : rad n ∣ n:=Nat.prod_primeFactors_dvd n
lemma rad_pos (n:ℕ) : 0< rad n:=by
 unfold rad
 exact Za λ p hp↦ (Nat.prime_of_mem_primeFactors hp).pos
lemma rad_primeFactors (n:ℕ) : (rad n).primeFactors=n.primeFactors:=by
 ext p
 simp only [Nat.mem_primeFactors]
 constructor
 ·
  rintro ⟨hp,hd,_⟩
  obtain ⟨q,hq,g2⟩:=(hp.prime.dvd_finsetProd_iff _).mp hd
  have v3:=(QA hp (Nat.prime_of_mem_primeFactors hq)).mp g2
  rw [v3]
  exact Nat.mem_primeFactors.mp hq
 ·
  intro hp
  have c4 : p∈n.primeFactors:=Nat.mem_primeFactors.mpr hp
  exact ⟨hp.1,Zd (λ q↦ q) c4,(rad_pos n).ne'⟩
lemma selbergG_ge_log (D:ℕ) (hD : 1≤ D) : log D≤ sG D:=by
 have y4 : log D≤ ∑ n∈Icc 1 D,(1:ℝ)/n:=by
  have h1:=log_add_one_le_harmonic D
  push_cast at h1
  have h2 : log D≤ log ((D:ℝ)+1) :=
   QQ (by positivity) (by linarith)
  have h3 : (harmonic D:ℝ)=∑ n∈Icc 1 D,(1:ℝ)/n:=by rw [harmonic_eq_sum_Icc];push_cast;simp only [one_div]
  linarith
 refine y4.trans ?_
 have y2 : ∀ n∈Icc 1 D,rad n∈(Icc 1 D).filter Squarefree:=by
  intro n hn
  have hn1:=(mem_Icc.mp hn).1
  have hnD:=(mem_Icc.mp hn).2
  refine Qa.mpr ⟨mem_Icc.mpr ⟨rad_pos n,?_⟩,rad_squarefree n⟩
  exact (Qc (by omega) (rad_dvd n)).trans hnD
 rw [← Q1 y2]
 unfold sG
 refine sls λ r hr↦ ?_
 have dg:=(Qa.mp hr).2
 have eh : 0< r:=(mem_Icc.mp (Qa.mp hr).1).1
 let M_r : Finset ℕ:=((Icc 1 D).filter (λ n↦ rad n=r)).image (λ n↦ n/r)
 have t1 : Set.InjOn (λ n↦ n/r) (((Icc 1 D).filter (λ n↦ rad n=r)) : Set ℕ):=by
  intro a ha b hb m1
  simp only [XQ,mem_filter] at ha hb
  dsimp only at m1
  have r7 : r ∣ a:=ha.2 ▸ rad_dvd a
  have ig : r ∣ b:=hb.2 ▸ rad_dvd b
  calc a=r*(a/r):=(Qi r7).symm
    _ = r*(b/r):=by rw [m1]
    _ = b:=Qi ig
 have cg : ∑ n∈(Icc 1 D).filter (λ n↦ rad n=r),(1:ℝ)/n =
   ((1:ℝ)/r)*∑ m∈M_r,(1:ℝ)/m:=by
  rw [mul_sum,Zf (λ a ha b hb h↦ t1 ha hb h)]
  refine scong rfl λ n hn↦ ?_
  have aq : r ∣ n:=(Qa.mp hn).2 ▸ rad_dvd n
  have t7 : (n:ℝ)=(r:ℝ)*((n/r:ℕ):ℝ):=by exact_mod_cast (Qi aq).symm
  rw [t7];ring
 rw [cg]
 have w1 : ∑ m∈M_r,(1:ℝ)/m ≤
   ∏ p∈r.primeFactors,∑ e∈range (D+1),(1:ℝ)/(p^e:ℕ):=by
  refine sum_le_euler_prod r.primeFactors (λ p hp↦ Nat.prime_of_mem_primeFactors hp) D
   (λ m↦ (1:ℝ)/m) (λ _↦ by positivity) (by simp) ?_ M_r ?_
  · intro a b _;push_cast;ring_nf;exact le_rfl
  ·
   intro m hm
   obtain ⟨n,hn,rfl⟩:=QE.mp hm
   have cu:=(Qa.mp hn).1
   have zq:=(Qa.mp hn).2
   have i9 : 0< n:=(mem_Icc.mp cu).1
   have aq : r ∣ n:=zq ▸ rad_dvd n
   have c9 : 0< n/r:=Q6 (Qc i9 aq) eh
   refine ⟨c9,?_,?_⟩
   ·
    intro p hp
    have a9:=Nat.prime_of_mem_primeFactors hp
    have b53 : p ∣ n:=(Nat.dvd_of_mem_primeFactors hp).trans (Zy aq)
    have : p∈n.primeFactors:=Nat.mem_primeFactors.mpr ⟨a9,b53,i9.ne'⟩
    rw [← zq,rad_primeFactors]
    exact this
   ·
    intro p hp
    have a9:=Nat.prime_of_mem_primeFactors hp
    have c1 : p^(n/r).factorization p≤ n/r :=
     Qc c9 (Nat.ordProj_dvd (n/r) p)
    have m4 : (n/r).factorization p< p^(n/r).factorization p :=
     Nat.lt_pow_self a9.one_lt
    have d09 : n/r≤ n:=QW n r
    have d08 : n≤ D:=(mem_Icc.mp cu).2
    omega
 have t2 : ∏ p∈r.primeFactors,∑ e∈range (D+1),(1:ℝ)/(p^e:ℕ) ≤
   ∏ p∈r.primeFactors,((p:ℝ)/((p:ℝ) - 1)):=by
  refine Zi (λ _ _↦ snn λ _ _↦ by positivity) λ p hp↦ ?_
  have a9:=Nat.prime_of_mem_primeFactors hp
  have o4 : (1:ℝ)< p:=by exact_mod_cast a9.one_lt
  have c3 : ∑ e∈range (D+1),(1:ℝ)/(p^e:ℕ) =
    ∑ e∈range (D+1),((1:ℝ)/p)^e :=
   scong rfl λ e _↦ by push_cast;rw [one_div_pow]
  rw [c3,ZR (by
   have : (1:ℝ)/p< 1:=(div_lt_one (by positivity)).mpr o4
   linarith)]
  have e3 : 0< 1 - (1:ℝ)/p:=by
   have : (1:ℝ)/p< 1:=(div_lt_one (by positivity)).mpr o4
   linarith
  have vz : 1 - ((1:ℝ)/p)^(D+1)≤ 1:=by
   have : (0:ℝ)≤ ((1:ℝ)/p)^(D+1):=by positivity
   linarith
  have b35 : ((((1:ℝ)/p)^(D+1) - 1)/((1:ℝ)/p - 1)) =
    (1 - ((1:ℝ)/p)^(D+1))/(1 - (1:ℝ)/p):=by
   rw [show ((1:ℝ)/p)^(D+1) - 1=-(1 - ((1:ℝ)/p)^(D+1)) by ring,
     show (1:ℝ)/p - 1=-(1 - (1:ℝ)/p) by ring,neg_div_neg_eq]
  rw [b35]
  calc (1 - ((1:ℝ)/p)^(D+1))/(1 - (1:ℝ)/p)
      ≤ 1/(1 - (1:ℝ)/p):=dldr vz e3.le
    _ = (p:ℝ)/((p:ℝ) - 1):=by
        have c89 : (p:ℝ)≠0:=by positivity
        have b56 : (p:ℝ) - 1≠0:=by linarith
        field_simp
 have j3 : ((1:ℝ)/r)*∏ p∈r.primeFactors,((p:ℝ)/((p:ℝ) - 1)) =
   (1:ℝ)/r.totient:=by
  rw [prod_div_distrib,← squarefree_totient_eq_prod dg]
  have vi : ∏ p∈r.primeFactors,(p:ℝ)=(r:ℝ):=by rw [← QR,Nat.prod_primeFactors_of_squarefree dg]
  rw [vi]
  have f32 : (r:ℝ)≠0:=by positivity
  have f01 : (r.totient:ℝ)≠0:=by exact_mod_cast (QF.mpr eh).ne'
  field_simp
 calc ((1:ℝ)/r)*∑ m∈M_r,(1:ℝ)/m
     ≤ ((1:ℝ)/r)*∏ p∈r.primeFactors,((p:ℝ)/((p:ℝ) - 1)) :=
       mlml (w1.trans t2) (by positivity)
   _ = (1:ℝ)/r.totient:=j3
noncomputable def selbergZ (D r:ℕ):ℝ:=
 if r∈(Icc 1 D).filter Squarefree then
  (μM r:ℝ)/(r.totient*sG D)
 else 0
noncomputable def sL (D d:ℕ):ℝ:=
 if d∈(Icc 1 D).filter Squarefree then
  (d:ℝ)*∑ r∈(Icc 1 D).filter (λ r↦ d ∣ r),
   (μM (r/d):ℝ)*selbergZ D r
 else 0
lemma selbergLam_eq_zero_of_not_mem (D d:ℕ) (hd : d ∉ (Icc 1 D).filter Squarefree) :
  sL D d=0:=by
 simp [sL,hd]
lemma selbergLam_formula (D d:ℕ) (hd : d∈(Icc 1 D).filter Squarefree) :
  sL D d =
   (μM d:ℝ)*((d:ℝ)/d.totient)/sG D *
   ∑ m∈(Icc 1 (D/d)).filter (λ m↦ Squarefree m∧d.Coprime m),
    (1:ℝ)/m.totient:=by
 have dn:=(Qa.mp hd).2
 have a3 : 0< d:=(mem_Icc.mp (Qa.mp hd).1).1
 unfold sL
 rw [Q0 hd]
 have i0 : ∑ r∈(Icc 1 D).filter (λ r↦ d ∣ r),
   (μM (r/d):ℝ)*selbergZ D r =
   ∑ m∈(Icc 1 (D/d)).filter (λ m↦ Squarefree m∧d.Coprime m),
    (μM d:ℝ)/(d.totient*m.totient*sG D):=by
  have i5 : ∑ r∈(Icc 1 D).filter (λ r↦ d ∣ r),
    (μM (r/d):ℝ)*selbergZ D r =
    ∑ r∈((Icc 1 D).filter (λ r↦ d ∣ r)).filter Squarefree,
     (μM (r/d):ℝ)*selbergZ D r:=by
   symm
   refine XH (Xi _ _) ?_
   intro r hr b32
   have qo : ¬ Squarefree r:=fun b2=>b32 (Qa.mpr ⟨hr,b2⟩)
   have cq : selbergZ D r=0:=by unfold selbergZ;rw [Qq];intro hm;exact qo (Qa.mp hm).2
   rw [cq,mul_zero]
  rw [i5]
  refine XP (λ r _↦ r/d) ?_ ?_ ?_ ?_
  ·
   intro r hr
   have v0:=(Qa.mp hr).1
   have b2:=(Qa.mp hr).2
   have k6:=(Qa.mp v0).1
   have b7:=(Qa.mp v0).2
   have b1 : d*(r/d)=r:=Qi b7
   have c9 : 0< r/d:=Q6 (Qc (mem_Icc.mp k6).1 b7) a3
   have i3 : r/d≤ D/d:=Zk (mem_Icc.mp k6).2
   have c8 : d.Coprime (r/d):=(QO.mp (b1.symm ▸ b2)).1
   have es : Squarefree (r/d):=(QO.mp (b1.symm ▸ b2)).2.2
   exact Qa.mpr ⟨mem_Icc.mpr ⟨c9,i3⟩,es,c8⟩
  ·
   intro r₁ hr₁ r₂ hr₂ h
   have ii:=(Qa.mp (Qa.mp hr₁).1).2
   have nz:=(Qa.mp (Qa.mp hr₂).1).2
   calc r₁=d*(r₁/d):=(Qi ii).symm
     _ = d*(r₂/d):=by rw [h]
     _ = r₂:=Qi nz
  ·
   intro m hm
   have eu:=(Qa.mp hm).1
   have ⟨es,c8⟩:=(Qa.mp hm).2
   have a44 : d*m≤ D:=by
    have:=ZG d (mem_Icc.mp eu).2
    exact this.trans (QZ D d)
   have xa : 1≤ d*m:=QG a3 (mem_Icc.mp eu).1
   have a43 : Squarefree (d*m):=QO.mpr ⟨c8,dn,es⟩
   refine ⟨d*m,Qa.mpr ⟨Qa.mpr ⟨mem_Icc.mpr ⟨xa,a44⟩,Q2 d m⟩,a43⟩,?_⟩
   exact Qy m a3
  ·
   intro r hr
   have v0:=(Qa.mp hr).1
   have b2:=(Qa.mp hr).2
   have k6:=(Qa.mp v0).1
   have b7:=(Qa.mp v0).2
   have b1 : d*(r/d)=r:=Qi b7
   have c8 : d.Coprime (r/d):=(QO.mp (b1.symm ▸ b2)).1
   have es : Squarefree (r/d):=(QO.mp (b1.symm ▸ b2)).2.2
   have hrz : selbergZ D r=(μM r:ℝ)/(r.totient*sG D):=by unfold selbergZ;rw [Q0 (Qa.mpr ⟨k6,b2⟩)]
   have y0 : (r.totient:ℝ)=(d.totient:ℝ)*((r/d).totient:ℝ):=by exact_mod_cast (b1 ▸ ZE c8)
   have ni : (μM r:ℝ) =
     (μM d:ℝ)*(μM (r/d):ℝ):=by
    exact_mod_cast (b1 ▸ ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime c8)
   have jq : (μM (r/d):ℝ)^2=1:=by
    have nc:=QB (r/d)
    have a6 : μM (r/d)≠0 :=
     ZN.mpr es
    rcases nc with h0 | h1 | j7
    · exact absurd h0 a6
    · simp [h1]
    · simp [j7]
   rw [hrz,y0,ni]
   calc (μM (r/d):ℝ) *
         ((μM d:ℝ)*(μM (r/d):ℝ) /
           ((d.totient:ℝ)*((r/d).totient:ℝ)*sG D))
       = (μM (r/d):ℝ)^2 *
         ((μM d:ℝ)/((d.totient:ℝ)*((r/d).totient:ℝ)*sG D)):=by ring
     _ = (μM d:ℝ)/((d.totient:ℝ)*((r/d).totient:ℝ)*sG D):=by rw [jq,one_mul]
 rw [i0,mul_sum,mul_sum]
 refine scong rfl λ m _↦ ?_
 ring
lemma sL_1 (D:ℕ) (hD : 1≤ D) : sL D 1=1:=by
 have h1 : 1∈(Icc 1 D).filter Squarefree:=by simp [mem_filter,mem_Icc,hD]
 rw [selbergLam_formula D 1 h1]
 have i5 : (Icc 1 (D/1)).filter (λ m↦ Squarefree m∧Nat.Coprime 1 m) =
   (Icc 1 D).filter Squarefree:=by
  ext m;simp [Nat.coprime_one_left_eq_true]
 rw [i5]
 have b21 : ∑ m∈(Icc 1 D).filter Squarefree,(1:ℝ)/m.totient=sG D:=rfl
 rw [b21]
 have hG:=(sG_pos D hD).ne'
 simp only [ArithmeticFunction.moebius_apply_one,Int.cast_one,Nat.totient_one,Nat.cast_one,
  div_one,mul_one]
 field_simp
lemma squarefree_div_totient_eq_sum_divisors (d:ℕ) (hd : Squarefree d) :
  (d:ℝ)/d.totient=∑ u∈d.divisors,(1:ℝ)/u.totient:=by
 have a3 : 0< d:=Qf hd.ne_zero
 have i2 : (d:ℝ)/d.totient=∏ p∈d.primeFactors,(1+(1:ℝ)/((p:ℝ) - 1)):=by
  rw [squarefree_totient_eq_prod hd]
  have cj : (d:ℝ)=∏ p∈d.primeFactors,(p:ℝ):=by rw [← QR,Nat.prod_primeFactors_of_squarefree hd]
  rw [cj,← prod_div_distrib]
  refine pcong rfl λ p hp↦ ?_
  have o4 : (1:ℝ)< p:=by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have a6 : (p:ℝ) - 1≠0:=by linarith
  field_simp;ring
 rw [i2,Wy]
 refine XP (λ s _↦ ∏ p∈s,p) ?_ ?_ ?_ ?_
 ·
  intro s hs
  have a2:=Xy.mp hs
  refine ZY.mpr ⟨?_,hd.ne_zero⟩
  rw [← Nat.prod_primeFactors_of_squarefree hd]
  exact QC _ _ id a2
 ·
  intro s₁ p0 s₂ p9 j3
  have b26:=Xy.mp p0
  have je:=Xy.mp p9
  ext p
  have a7 : ∀ s⊆d.primeFactors,p∈s↔p.Prime∧p ∣ ∏ q∈s,q:=by
   intro s a2
   constructor
   ·
    intro ms
    exact ⟨Nat.prime_of_mem_primeFactors (a2 ms),Zd (λ q↦ q) ms⟩
   ·
    rintro ⟨hp,b7⟩
    obtain ⟨q,hq,g2⟩:=(hp.prime.dvd_finsetProd_iff _).mp b7
    have r2:=Nat.prime_of_mem_primeFactors (a2 hq)
    have:=(QA hp r2).mp g2
    exact this ▸ hq
  rw [a7 s₁ b26,a7 s₂ je,j3]
 ·
  intro u hu
  have ge:=Xa hu
  have iy : Squarefree u:=hd.squarefree_of_dvd ge
  refine ⟨u.primeFactors,Xy.mpr (Nat.primeFactors_mono ge hd.ne_zero),?_⟩
  exact Nat.prod_primeFactors_of_squarefree iy
 ·
  intro s hs
  have a2:=Xy.mp hs
  have b2 : Squarefree (∏ p∈s,p) :=
   hd.squarefree_of_dvd (by
    rw [← Nat.prod_primeFactors_of_squarefree hd]
    exact QC _ _ id a2)
  have mz : (∏ p∈s,p).primeFactors=s:=by
   ext p
   have d2 : 0< ∏ q∈s,q :=
    Za λ q hq↦ (Nat.prime_of_mem_primeFactors (a2 hq)).pos
   simp only [Nat.mem_primeFactors]
   constructor
   ·
    rintro ⟨hp,b7,_⟩
    obtain ⟨q,hq,g2⟩:=(hp.prime.dvd_finsetProd_iff _).mp b7
    have:=(QA hp (Nat.prime_of_mem_primeFactors (a2 hq))).mp g2
    exact this ▸ hq
   ·
    intro ms
    exact ⟨Nat.prime_of_mem_primeFactors (a2 ms),Zd (λ q↦ q) ms,d2.ne'⟩
  rw [squarefree_totient_eq_prod b2,mz,prod_div_distrib,prod_const_one]
lemma asL_le1 (D d:ℕ) (hD : 1≤ D) : |sL D d| ≤ 1:=by
 by_cases hd : d∈(Icc 1 D).filter Squarefree
 ·
  rw [selbergLam_formula D d hd]
  have dn:=(Qa.mp hd).2
  have j2:=sG_pos D hD
  have e24 : |(μM d:ℝ)| ≤ 1:=by
   rcases QB d with h | h | h <;> simp [h]
  have bm : 0≤ ∑ m∈(Icc 1 (D/d)).filter (λ m↦ Squarefree m∧d.Coprime m),
    (1:ℝ)/m.totient:=snn λ _ _↦ by positivity
  have f7 : ((d:ℝ)/d.totient) *
    ∑ m∈(Icc 1 (D/d)).filter (λ m↦ Squarefree m∧d.Coprime m),
     (1:ℝ)/m.totient≤ sG D:=by
   rw [squarefree_div_totient_eq_sum_divisors d dn,sum_mul]
   simp_rw [mul_sum]
   rw [← Xw]
   let P_d:=d.divisors ×ˢ (Icc 1 (D/d)).filter (λ m↦ Squarefree m∧d.Coprime m)
   have t1 : Set.InjOn (λ p : ℕ × ℕ↦ p.1*p.2) (P_d : Set (ℕ × ℕ)):=by
    intro ⟨u₁,m₁⟩ h1 ⟨u₂,m₂⟩ h2 b9
    simp only [XQ,P_d,mem_product,Nat.mem_divisors,mem_filter] at h1 h2
    dsimp only at b9
    have f15 : u₁.Coprime m₁:=h1.2.2.2.coprime_dvd_left h1.1.1
    have f14 : u₂.Coprime m₂:=h2.2.2.2.coprime_dvd_left h2.1.1
    have a51 : u₁.Coprime m₂:=h2.2.2.2.coprime_dvd_left h1.1.1
    have a50 : u₂.Coprime m₁:=h1.2.2.2.coprime_dvd_left h2.1.1
    have yw : u₁ ∣ u₂:=a51.dvd_of_dvd_mul_right (b9 ▸ Q2 u₁ m₁)
    have c72 : u₂ ∣ u₁:=a50.dvd_of_dvd_mul_right (b9.symm ▸ Q2 u₂ m₂)
    have hu : u₁=u₂:=WJ yw c72
    have o9 : 0< u₁:=Qf (λ h0↦ by simp [h0] at h1)
    have hm : m₁=m₂:=ZP o9 (hu ▸ b9)
    exact Prod.ext hu hm
   have c0 : ∀ p∈P_d,(1:ℝ)/p.1.totient*((1:ℝ)/p.2.totient) =
     (1:ℝ)/(p.1*p.2).totient:=by
    intro ⟨u,m⟩ hp
    simp only [P_d,mem_product,Nat.mem_divisors,mem_filter] at hp
    have c8 : u.Coprime m:=hp.2.2.2.coprime_dvd_left hp.1.1
    rw [ZE c8];push_cast;ring
   have wz : ∑ p∈P_d,(1:ℝ)/p.1.totient*((1:ℝ)/p.2.totient) =
     ∑ r∈P_d.image (λ p↦ p.1*p.2),(1:ℝ)/r.totient:=by
    rw [Zf (λ a ha b hb h↦ t1 ha hb h)]
    exact scong rfl c0
   rw [wz]
   refine slss ?_ (λ _ _ _↦ by positivity)
   intro r hr
   obtain ⟨⟨u,m⟩,hp,rfl⟩:=QE.mp hr
   simp only [P_d,mem_product,Nat.mem_divisors,mem_filter,mem_Icc] at hp
   have o9 : 0< u:=Qf (λ h0↦ by rw [h0,X2] at hp;exact hp.1.2 hp.1.1)
   have w4 : u≤ d:=Qc (Qf hp.1.2) hp.1.1
   have yu : u*m≤ D:=(XN w4 hp.2.1.2).trans (QZ D d)
   have c8 : u.Coprime m:=hp.2.2.2.coprime_dvd_left hp.1.1
   have iy : Squarefree u:=dn.squarefree_of_dvd hp.1.1
   have yt : Squarefree (u*m):=QO.mpr ⟨c8,iy,hp.2.2.1⟩
   exact Qa.mpr ⟨mem_Icc.mpr ⟨QG o9 hp.2.1.1,yu⟩,yt⟩
  have w8 : |(μM d:ℝ)*((d:ℝ)/d.totient)/sG D *
    ∑ m∈(Icc 1 (D/d)).filter (λ m↦ Squarefree m∧d.Coprime m),(1:ℝ)/m.totient| ≤ 1:=by
   have g5 : (μM d:ℝ)*((d:ℝ)/d.totient)/sG D *
     ∑ m∈(Icc 1 (D/d)).filter (λ m↦ Squarefree m∧d.Coprime m),(1:ℝ)/m.totient =
     (μM d:ℝ)*((((d:ℝ)/d.totient) *
      ∑ m∈(Icc 1 (D/d)).filter (λ m↦ Squarefree m∧d.Coprime m),(1:ℝ)/m.totient) /
      sG D):=by ring
   rw [g5,abs_mul,Qk (dnn (mnn (by positivity) bm) j2.le)]
   have f4 : (((d:ℝ)/d.totient) *
     ∑ m∈(Icc 1 (D/d)).filter (λ m↦ Squarefree m∧d.Coprime m),(1:ℝ)/m.totient) /
     sG D≤ 1:=(Q5 j2).mpr f7
   nlinarith [ann (μM d:ℝ)]
  exact w8
 · rw [selbergLam_eq_zero_of_not_mem D d hd,abs_zero];norm_num
lemma sum_selbergLam_div_eq_selbergZ (D r:ℕ) (hr : 1≤ r) :
  ∑ d∈(Icc 1 D).filter (λ d↦ r ∣ d),sL D d/d=selbergZ D r:=by
 have h1 : ∑ d∈(Icc 1 D).filter (λ d↦ r ∣ d),sL D d/d =
   ∑ d∈(Icc 1 D).filter (λ d↦ r ∣ d),
    ∑ t∈(Icc 1 D).filter (λ t↦ d ∣ t),
     (μM (t/d):ℝ)*selbergZ D t:=by
  refine scong rfl λ d hd↦ ?_
  have hdI:=(Qa.mp hd).1
  have a3 : (0:ℝ)< d:=by exact_mod_cast (mem_Icc.mp hdI).1
  by_cases b2 : Squarefree d
  ·
   unfold sL
   rw [Q0 (Qa.mpr ⟨hdI,b2⟩)]
   field_simp
  ·
   rw [selbergLam_eq_zero_of_not_mem D d (λ h↦ b2 (Qa.mp h).2),zero_div]
   symm
   refine Qz λ t ht↦ ?_
   have hdt:=(Qa.mp ht).2
   have c73 : selbergZ D t=0:=by
    unfold selbergZ;rw [Qq]
    intro c4
    exact b2 ((Qa.mp c4).2.squarefree_of_dvd hdt)
   rw [c73,mul_zero]
 rw [h1]
 have h9 : ∑ d∈(Icc 1 D).filter (λ d↦ r ∣ d),
   ∑ t∈(Icc 1 D).filter (λ t↦ d ∣ t),
    (μM (t/d):ℝ)*selbergZ D t =
   ∑ t∈(Icc 1 D).filter (λ t↦ r ∣ t),
    (∑ d∈(Icc 1 D).filter (λ d↦ r ∣ d∧d ∣ t),
     (μM (t/d):ℝ))*selbergZ D t:=by
  have hl : ∀ d∈(Icc 1 D).filter (λ d↦ r ∣ d),
    ∑ t∈(Icc 1 D).filter (λ t↦ d ∣ t),
     (μM (t/d):ℝ)*selbergZ D t =
    ∑ t∈Icc 1 D,if d ∣ t then (μM (t/d):ℝ)*selbergZ D t else 0 :=
   λ d _↦ sum_filter _ _
  have b48 : ∑ d∈Icc 1 D,
    (if r ∣ d then ∑ t∈Icc 1 D,
     if d ∣ t then (μM (t/d):ℝ)*selbergZ D t else 0 else 0) =
    ∑ d∈Icc 1 D,∑ t∈Icc 1 D,
     if r ∣ d then (if d ∣ t then (μM (t/d):ℝ)*selbergZ D t else 0) else 0 :=
   scong rfl λ d _↦ by split_ifs <;> simp
  rw [scong rfl hl,sum_filter,b48,sum_comm]
  have v0 : ∑ t∈Icc 1 D,∑ d∈Icc 1 D,
    (if r ∣ d then (if d ∣ t then (μM (t/d):ℝ)*selbergZ D t else 0) else 0) =
    ∑ t∈(Icc 1 D).filter (λ t↦ r ∣ t),
     ∑ d∈(Icc 1 D).filter (λ d↦ r ∣ d∧d ∣ t),
      (μM (t/d):ℝ)*selbergZ D t:=by
   rw [sum_filter]
   refine scong rfl λ t _↦ ?_
   split_ifs with z6
   ·
    rw [sum_filter]
    refine scong rfl λ d _↦ ?_
    by_cases h1 : r ∣ d <;> by_cases h2 : d ∣ t <;> simp [h1,h2]
   ·
    refine Qz λ d _↦ ?_
    split_ifs with h1 h2
    · exact absurd (h1.trans h2) z6
    · rfl
    · rfl
  rw [v0]
  refine scong rfl λ t _↦ (sum_mul _ _ _).symm
 rw [h9]
 have e2 : ∀ t∈(Icc 1 D).filter (λ t↦ r ∣ t),
   ∑ d∈(Icc 1 D).filter (λ d↦ r ∣ d∧d ∣ t),
    (μM (t/d):ℝ)=if t=r then 1 else 0:=by
  intro t ht
  have htI:=(Qa.mp ht).1
  have z6:=(Qa.mp ht).2
  have u7 : 0< t:=(mem_Icc.mp htI).1
  have y7 : ∑ d∈(Icc 1 D).filter (λ d↦ r ∣ d∧d ∣ t),
    (μM (t/d):ℝ) =
    ∑ u∈(t/r).divisors,(μM u:ℝ):=by
   refine XP (λ d _↦ t/d) ?_ ?_ ?_ ?_
   ·
    intro d hd
    have ⟨hrd,hdt⟩:=(Qa.mp hd).2
    have a3 : 0< d:=(mem_Icc.mp (Qa.mp hd).1).1
    have uv : 0< t/r:=Q6 (Qc u7 z6) hr
    refine ZY.mpr ⟨?_,uv.ne'⟩
    obtain ⟨a,rfl⟩:=hrd
    obtain ⟨b,hb⟩:=hdt
    have f0 : 0< a:=Qf (λ h0↦ by simp [h0] at a3)
    have b91 : t/(r*a)=b:=by rw [hb];exact Qy b (QG hr f0)
    have b90 : t/r=a*b:=by rw [hb,mul_assoc];exact Qy (a*b) hr
    rw [b91,b90]
    exact X3 b a
   ·
    intro d₁ hd₁ d₂ hd₂ h
    have h1:=(Qa.mp hd₁).2.2
    have h2:=(Qa.mp hd₂).2.2
    have b07 : 0< t/d₁:=Q6 (Qc u7 h1) (mem_Icc.mp (Qa.mp hd₁).1).1
    have b60 : d₁*(t/d₁)=t:=Qi h1
    have ua : d₂*(t/d₂)=t:=Qi h2
    rw [← h] at ua
    exact Nat.eq_of_mul_eq_mul_right b07 (b60.trans ua.symm)
   ·
    intro u hu
    have ge:=Xa hu
    have o9 : 0< u:=Qf (λ h0↦ by
     rw [h0,X2] at ge
     exact (Q6 (Qc u7 z6) hr).ne' ge)
    obtain ⟨a,ha⟩:=ge
    have tp : t=(r*a)*u:=by
     have:=(Qi z6).symm
     rw [ha] at this
     linarith
    have f0 : 0< a:=by
     rcases W9 a with rfl | d2
     · simp at tp;omega
     · exact d2
    have gj : 1≤ r*a:=QG hr f0
    have zr : r*a≤ D :=
     (Qc u7 ⟨u,tp⟩).trans (mem_Icc.mp htI).2
    refine ⟨r*a,Qa.mpr ⟨mem_Icc.mpr ⟨gj,zr⟩,Q2 r a,⟨u,tp⟩⟩,?_⟩
    rw [tp]
    exact Qy u gj
   · intro _ _;rfl
  rw [y7]
  have wd : ∑ u∈(t/r).divisors,(μM u:ℤ)=if t/r=1 then 1 else 0:=by
   have hz:=congrArg (λ f↦ f (t/r)) ArithmeticFunction.moebius_mul_coe_zeta
   rw [ArithmeticFunction.mul_apply,ArithmeticFunction.one_apply,
     Nat.sum_divisorsAntidiagonal (f:=fun x y=>μM x*(ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)] at hz
   rw [← hz]
   refine scong rfl λ d hd↦ ?_
   have a3 : 0< t/r/d :=
    Q6 (Qc (Q6 (Qc u7 z6) hr) (Xa hd))
     (Z1 hd)
   simp [ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply,a3.ne']
  have t7 : ∑ u∈(t/r).divisors,(μM u:ℝ) =
    ((∑ u∈(t/r).divisors,(μM u:ℤ):ℤ):ℝ):=by push_cast;rfl
  rw [t7,wd]
  have v6 : t/r=1↔t=r:=by
   constructor
   ·
    intro h1;calc t=r*(t/r):=(Qi z6).symm
     _ = r:=by rw [h1,mul_one]
   · rintro rfl;exact Nat.div_self hr
  by_cases b9 : t=r
  · rw [Q0 b9,Q0 (v6.mpr b9)];norm_num
  · rw [Qq b9,Qq (mt v6.mp b9)];norm_num
 rw [scong rfl (λ t ht↦ by rw [e2 t ht])]
 by_cases hrD : r≤ D
 ·
  have b34 : r∈(Icc 1 D).filter (λ t↦ r ∣ t) :=
   Qa.mpr ⟨mem_Icc.mpr ⟨hr,hrD⟩,dvd_refl r⟩
  rw [Zp r]
  · simp
  · intro t _ a6;simp [a6]
  · intro j4;exact absurd b34 j4
 ·
  have z3 : ∀ t∈(Icc 1 D).filter (λ t↦ r ∣ t),
    (if t=r then (1:ℝ) else 0)*selbergZ D t=0:=by
   intro t ht
   have htD:=(mem_Icc.mp (Qa.mp ht).1).2
   have a6 : t≠r:=by omega
   simp [a6]
  rw [Qz z3]
  unfold selbergZ
  rw [Qq]
  intro c4
  exact hrD (mem_Icc.mp (Qa.mp c4).1).2
noncomputable def sN (D n:ℕ):ℝ:=
 sG D*(∑ d∈(Icc 1 D).filter (λ d↦ d ∣ n),sL D d)^2
lemma sN_nn (D n:ℕ) (hD : 1≤ D) : 0≤ sN D n :=
 mnn (sG_pos D hD).le (Qh _)
lemma sN_sift (D n:ℕ) (hD : 1≤ D) (hn : 1≤ n)
  (i1 : ∀ p∈n.primeFactors,D< p) : sN D n=sG D:=by
 unfold sN
 have i5 : (Icc 1 D).filter (λ d↦ d ∣ n)={1}:=by
  ext d
  simp only [mem_filter,mem_Icc,Qv]
  constructor
  ·
   rintro ⟨⟨ii,hdD⟩,aq⟩
   by_contra a6
   obtain ⟨p,hp,o2⟩:=XW a6
   have hpn : p ∣ n:=o2.trans aq
   have a7 : p∈n.primeFactors:=Nat.mem_primeFactors.mpr ⟨hp,hpn,by omega⟩
   have r5:=i1 p a7
   have b4 : p≤ d:=Qc (by omega) o2
   omega
  ·
   rintro rfl
   exact ⟨⟨le_rfl,hD⟩,one_dvd n⟩
 rw [i5,Finset.sum_singleton,sL_1 D hD,one_pow,mul_one]
lemma sN_exp (D n:ℕ) :
  sN D n=sG D *
   ∑ a∈Icc 1 D,∑ b∈Icc 1 D,
    if Nat.lcm a b ∣ n then sL D a*sL D b else 0:=by
 unfold sN
 congr 1
 rw [sq,sum_filter,sum_mul]
 refine scong rfl λ a _↦ ?_
 rw [mul_sum]
 by_cases ha : a ∣ n
 ·
  rw [Q0 ha]
  refine scong rfl λ b _↦ ?_
  by_cases hb : b ∣ n
  · simp [hb,Nat.lcm_dvd ha hb]
  ·
   have ae : ¬ Nat.lcm a b ∣ n:=fun h=>hb ((WD a b).trans h)
   simp [hb,ae]
 ·
  rw [Qq ha]
  refine scong rfl λ b _↦ ?_
  have ae : ¬ Nat.lcm a b ∣ n:=fun h=>ha ((WI a b).trans h)
  simp [ae]
noncomputable def sS (D q:ℕ):ℝ:=
 ∑ a∈Icc 1 D,∑ b∈Icc 1 D,
  if q ∣ Nat.lcm a b then sL D a*sL D b/(Nat.lcm a b:ℝ) else 0
lemma sS_0nsq (D q:ℕ) (hq : ¬ Squarefree q) : sS D q=0:=by
 unfold sS
 refine Qz λ a ha↦ Qz λ b hb↦ ?_
 split_ifs with b7
 ·
  by_cases q4 : Squarefree a
  ·
   by_cases q3 : Squarefree b
   ·
    exfalso
    have wn : Squarefree (Nat.lcm a b):=by
     rw [Xx]
     intro p hp gq
     have w9 : Nat.lcm a b≠0:=Zv q4.ne_zero q3.ne_zero
     have cp : 2≤ (Nat.lcm a b).factorization p :=
      (hp.pow_dvd_iff_le_factorization w9).mp (by rwa [sq])
     rw [Nat.factorization_lcm q4.ne_zero q3.ne_zero,Finsupp.sup_apply] at cp
     rcases le_max_iff.mp cp with h | h
     ·
      exact hp.ne_one (Nat.isUnit_iff.mp (q4 p (by
       rw [← sq];exact (hp.pow_dvd_iff_le_factorization q4.ne_zero).mpr h)))
     ·
      exact hp.ne_one (Nat.isUnit_iff.mp (q3 p (by
       rw [← sq];exact (hp.pow_dvd_iff_le_factorization q3.ne_zero).mpr h)))
    exact hq (wn.squarefree_of_dvd b7)
   · rw [selbergLam_eq_zero_of_not_mem D b (λ h↦ q3 (Qa.mp h).2),mul_zero,zero_div]
  · rw [selbergLam_eq_zero_of_not_mem D a (λ h↦ q4 (Qa.mp h).2),zero_mul,zero_div]
 · rfl
lemma gcd_indicator_lcm_identity (q a b:ℕ) (hq : Squarefree q) (ha : Squarefree a) (hb : Squarefree b) :
  (if q ∣ Nat.lcm a b then (Nat.gcd a b:ℝ) else 0) =
   (∑ g∈(Nat.gcd a b).divisors.filter (λ g↦ g.Coprime q),(g.totient:ℝ)) *
   ∏ p∈q.primeFactors,
    ((if p ∣ a then (1:ℝ) else 0)+(if p ∣ b then (1:ℝ) else 0) +
     ((p:ℝ) - 2)*(if p ∣ a then (1:ℝ) else 0)*(if p ∣ b then (1:ℝ) else 0)):=by
 set m:=Nat.gcd a b
 have js : Squarefree m:=ha.squarefree_of_dvd (Zo a b)
 have c9 : 0< m:=Qf js.ne_zero
 have f0 : 0< a:=Qf ha.ne_zero
 have r9 : 0< b:=Qf hb.ne_zero
 have w9 : Nat.lcm a b≠0:=Zv ha.ne_zero hb.ne_zero
 by_cases b7 : q ∣ Nat.lcm a b
 ·
  rw [Q0 b7]
  set m_cop:=∏ p∈m.primeFactors.filter (λ p↦ p ∉ q.primeFactors),p
  set m_q:=∏ p∈m.primeFactors.filter (λ p↦ p∈q.primeFactors),p
  have dl : m=m_cop*m_q:=by
   rw [← Nat.prod_primeFactors_of_squarefree js]
   exact (Qx m.primeFactors (λ p↦ p ∉ q.primeFactors) id).symm
    |>.trans (by simp [m_cop,m_q])
  have d9 : m.divisors.filter (λ g↦ g.Coprime q)=m_cop.divisors:=by
   have ju : 0< m_cop :=
    Za λ p hp↦ (Nat.prime_of_mem_primeFactors (Qa.mp hp).1).pos
   have jv : m_cop ∣ m:=⟨m_q,dl⟩
   have jw : m_cop.Coprime q:=by
    refine Nat.Coprime.prod_left λ p hp↦ ?_
    have a9:=Nat.prime_of_mem_primeFactors (Qa.mp hp).1
    have b57:=(Qa.mp hp).2
    refine a9.coprime_iff_not_dvd.mpr λ u2↦ b57 ?_
    exact Nat.mem_primeFactors.mpr ⟨a9,u2,hq.ne_zero⟩
   ext g
   simp only [mem_filter,Nat.mem_divisors]
   constructor
   ·
    rintro ⟨⟨hgm,_⟩,v8⟩
    have an : Squarefree g:=js.squarefree_of_dvd hgm
    refine ⟨?_,ju.ne'⟩
    rw [← Nat.prod_primeFactors_of_squarefree an]
    refine QC _ _ id ?_
    intro p hp
    have a9:=Nat.prime_of_mem_primeFactors hp
    have hpg : p ∣ g:=Nat.dvd_of_mem_primeFactors hp
    refine Qa.mpr ⟨Nat.mem_primeFactors.mpr ⟨a9,hpg.trans hgm,c9.ne'⟩,?_⟩
    intro u2
    have a04 : p ∣ q:=Nat.dvd_of_mem_primeFactors u2
    have h1 : p ∣ Nat.gcd g q:=Nat.dvd_gcd hpg a04
    rw [v8.gcd_eq_one] at h1
    exact a9.ne_one (Nat.dvd_one.mp h1)
   ·
    rintro ⟨hgd,_⟩
    exact ⟨⟨hgd.trans jv,c9.ne'⟩,jw.coprime_dvd_left hgd⟩
  have pl : (∑ g∈m.divisors.filter (λ g↦ g.Coprime q),(g.totient:ℝ))=(m_cop:ℝ):=by
   rw [d9]
   exact_mod_cast Nat.sum_totient m_cop
  have bt : ∏ p∈q.primeFactors,
    ((if p ∣ a then (1:ℝ) else 0)+(if p ∣ b then (1:ℝ) else 0) +
     ((p:ℝ) - 2)*(if p ∣ a then (1:ℝ) else 0)*(if p ∣ b then (1:ℝ) else 0))=(m_q:ℝ):=by
   have c0 : ∀ p∈q.primeFactors,
      ((if p ∣ a then (1:ℝ) else 0)+(if p ∣ b then (1:ℝ) else 0) +
       ((p:ℝ) - 2)*(if p ∣ a then (1:ℝ) else 0)*(if p ∣ b then (1:ℝ) else 0)) =
      if p ∣ m then (p:ℝ) else 1:=by
    intro p hp
    have a9:=Nat.prime_of_mem_primeFactors hp
    have a07 : p ∣ Nat.lcm a b:=(Nat.dvd_of_mem_primeFactors hp).trans b7
    have nc : p ∣ a∨p ∣ b:=by
      have:=(a07.trans (XE a b))
      exact a9.dvd_mul.mp this
    by_cases o3 : p ∣ a <;> by_cases r3 : p ∣ b
    ·
      have z7 : p ∣ m:=Nat.dvd_gcd o3 r3
      simp [o3,r3,z7];ring
    ·
      have z7 : ¬ p ∣ m:=fun h=>r3 (h.trans (Qt a b))
      simp [o3,r3,z7]
    ·
      have z7 : ¬ p ∣ m:=fun h=>o3 (h.trans (Zo a b))
      simp [o3,r3,z7]
    · exfalso;rcases nc with h | h <;> contradiction
   rw [pcong rfl c0,Finset.prod_ite,prod_const_one,mul_one]
   have ry : q.primeFactors.filter (λ p↦ p ∣ m)=m.primeFactors.filter (λ p↦ p∈q.primeFactors):=by
    ext p
    simp only [mem_filter,Nat.mem_primeFactors]
    exact ⟨λ ⟨⟨hp,u2,o1⟩,z7⟩↦ ⟨⟨hp,z7,c9.ne'⟩,hp,u2,o1⟩,
        λ ⟨⟨hp,z7,_⟩,_,u2,o1⟩↦ ⟨⟨hp,u2,o1⟩,z7⟩⟩
   rw [ry]
   simp [m_q,QR]
  rw [pl,bt]
  exact_mod_cast dl
 ·
  rw [Qq b7]
  have j1 : ∃ p∈q.primeFactors,¬ p ∣ a∧¬ p ∣ b:=by
   by_contra k5
   push Not at k5
   have s7 : q ∣ Nat.lcm a b:=by
    rw [← Nat.prod_primeFactors_of_squarefree hq]
    refine nat_prod_dvd_of_coprime _ _ _ ?_ ?_
    ·
      intro p hp r hr tw
      exact (ZK (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hr)).mpr tw
    ·
      intro p hp
      by_cases o3 : p ∣ a
      · exact o3.trans (WI a b)
      · exact (k5 p hp o3).trans (WD a b)
   exact b7 s7
  obtain ⟨p,hp,o3,r3⟩:=j1
  have z3 : ∏ r∈q.primeFactors,
    ((if r ∣ a then (1:ℝ) else 0)+(if r ∣ b then (1:ℝ) else 0) +
     ((r:ℝ) - 2)*(if r ∣ a then (1:ℝ) else 0)*(if r ∣ b then (1:ℝ) else 0))=0:=by
   refine ZV hp ?_
   simp [o3,r3]
  rw [z3,mul_zero]
lemma selbergS_one (D:ℕ) (hD : 1≤ D) : sS D 1=1/sG D:=by
 unfold sS
 have h1 : ∀ a∈Icc 1 D,∀ b∈Icc 1 D,
   (if 1 ∣ Nat.lcm a b then sL D a*sL D b/(Nat.lcm a b:ℝ) else 0) =
   ∑ g∈Icc 1 D,(g.totient:ℝ) *
    (if g ∣ a then sL D a/(a:ℝ) else 0) *
    (if g ∣ b then sL D b/(b:ℝ) else 0):=by
  intro a ha b hb
  rw [Q0 (one_dvd _)]
  have f0 : 0< a:=(mem_Icc.mp ha).1
  have r9 : 0< b:=(mem_Icc.mp hb).1
  have ck : (Nat.gcd a b:ℝ)/((a:ℝ)*b)=1/(Nat.lcm a b:ℝ):=by
   have b1 : (Nat.gcd a b:ℝ)*(Nat.lcm a b:ℝ)=(a:ℝ)*b:=by exact_mod_cast Nat.gcd_mul_lcm a b
   have w9 : (Nat.lcm a b:ℝ)≠0:=by exact_mod_cast Zv f0.ne' r9.ne'
   have ui : (a:ℝ)≠0:=by positivity
   have b96 : (b:ℝ)≠0:=by positivity
   field_simp
   linarith
  have y0 : (Nat.gcd a b:ℝ)=∑ g∈Icc 1 D,
    if g ∣ a∧g ∣ b then (g.totient:ℝ) else 0:=by
   have a2 : (Nat.gcd a b).divisors=(Icc 1 D).filter (λ g↦ g ∣ a∧g ∣ b):=by
    ext g
    simp only [Nat.mem_divisors,mem_filter,mem_Icc,Nat.dvd_gcd_iff]
    constructor
    ·
     rintro ⟨⟨p6,v9⟩,a6⟩
     have ey : 0< g:=Qf (λ h0↦ by rw [h0,X2] at p6;omega)
     have kd : g≤ D:=(Qc f0 p6).trans (mem_Icc.mp ha).2
     exact ⟨⟨ey,kd⟩,p6,v9⟩
    ·
     rintro ⟨_,p6,v9⟩
     exact ⟨⟨p6,v9⟩,(Qw b f0).ne'⟩
   rw [← sum_filter,← a2]
   exact_mod_cast (Nat.sum_totient (Nat.gcd a b)).symm
  calc sL D a*sL D b/(Nat.lcm a b:ℝ)
      = sL D a*sL D b*(1/(Nat.lcm a b:ℝ)):=by ring
    _ = sL D a*sL D b*((Nat.gcd a b:ℝ)/((a:ℝ)*b)):=by rw [← ck]
    _ = (Nat.gcd a b:ℝ)*(sL D a/a)*(sL D b/b):=by ring
    _ = (∑ g∈Icc 1 D,if g ∣ a∧g ∣ b then (g.totient:ℝ) else 0) *
        (sL D a/a)*(sL D b/b):=by rw [y0]
    _ = ∑ g∈Icc 1 D,(g.totient:ℝ) *
        (if g ∣ a then sL D a/a else 0) *
        (if g ∣ b then sL D b/b else 0):=by
        rw [sum_mul,sum_mul]
        refine scong rfl λ g _↦ ?_
        by_cases p6 : g ∣ a <;> by_cases v9 : g ∣ b <;> simp [p6,v9]
 rw [scong rfl λ a ha↦ scong rfl λ b hb↦ h1 a ha b hb]
 have h9 : ∑ a∈Icc 1 D,∑ b∈Icc 1 D,∑ g∈Icc 1 D,
   (g.totient:ℝ)*(if g ∣ a then sL D a/a else 0) *
    (if g ∣ b then sL D b/b else 0) =
   ∑ g∈Icc 1 D,(g.totient:ℝ) *
    (∑ a∈(Icc 1 D).filter (λ a↦ g ∣ a),sL D a/a) *
    (∑ b∈(Icc 1 D).filter (λ b↦ g ∣ b),sL D b/b):=by
  calc ∑ a∈Icc 1 D,∑ b∈Icc 1 D,∑ g∈Icc 1 D,
        (g.totient:ℝ)*(if g ∣ a then sL D a/a else 0) *
          (if g ∣ b then sL D b/b else 0)
      = ∑ a∈Icc 1 D,∑ g∈Icc 1 D,∑ b∈Icc 1 D,
        (g.totient:ℝ)*(if g ∣ a then sL D a/a else 0) *
          (if g ∣ b then sL D b/b else 0) :=
        scong rfl λ a _↦ sum_comm
    _ = ∑ g∈Icc 1 D,∑ a∈Icc 1 D,∑ b∈Icc 1 D,
        (g.totient:ℝ)*(if g ∣ a then sL D a/a else 0) *
          (if g ∣ b then sL D b/b else 0):=sum_comm
    _ = _:=by
        refine scong rfl λ g _↦ ?_
        simp_rw [← mul_sum]
        rw [← sum_mul,← mul_sum,sum_filter]
 rw [h9]
 have bl : ∀ g∈Icc 1 D,
   (g.totient:ℝ) *
    (∑ a∈(Icc 1 D).filter (λ a↦ g ∣ a),sL D a/a) *
    (∑ b∈(Icc 1 D).filter (λ b↦ g ∣ b),sL D b/b) =
   if Squarefree g then (1:ℝ)/(g.totient*(sG D)^2) else 0:=by
  intro g hg
  have nu : 1≤ g:=(mem_Icc.mp hg).1
  rw [sum_selbergLam_div_eq_selbergZ D g nu]
  unfold selbergZ
  by_cases b2 : Squarefree g
  ·
   rw [Q0 (Qa.mpr ⟨hg,b2⟩),Q0 b2]
   have jq : (μM g:ℝ)^2=1:=by
    have a6:=ZN.mpr b2
    rcases QB g with h0 | h1 | j7
    · exact absurd h0 a6
    · simp [h1]
    · simp [j7]
   have d69 : (g.totient:ℝ)≠0:=by exact_mod_cast (QF.mpr nu).ne'
   have uo : sG D≠0:=(sG_pos D hD).ne'
   calc (g.totient:ℝ)*((μM g:ℝ)/((g.totient:ℝ)*sG D)) *
         ((μM g:ℝ)/((g.totient:ℝ)*sG D))
       = (μM g:ℝ)^2/((g.totient:ℝ)*sG D^2):=by field_simp
     _ = 1/((g.totient:ℝ)*sG D^2):=by rw [jq]
  · rw [Qq (λ h↦ b2 (Qa.mp h).2),Qq b2];ring
 rw [scong rfl bl,← sum_filter]
 have ap : ∑ g∈(Icc 1 D).filter Squarefree,(1:ℝ)/(g.totient*sG D^2) =
   (∑ g∈(Icc 1 D).filter Squarefree,(1:ℝ)/g.totient)/sG D^2:=by
  rw [Wu]
  refine scong rfl λ g _↦ by ring
 rw [ap]
 change sG D/sG D^2=1/sG D
 have uo : sG D≠0:=(sG_pos D hD).ne'
 field_simp
lemma selbergS_eq_sum_fin3 (D q:ℕ) (hq : Squarefree q) :
  sS D q =
   ∑ f : q.primeFactors→Fin 3,
    (∏ p∈(Finset.univ : Finset q.primeFactors).filter (λ p↦ f p=2),((p.1:ℝ) - 2)) *
    ∑ g∈(Icc 1 D).filter (λ g↦ g.Coprime q),
     (g.totient:ℝ) *
     selbergZ D (g*∏ p∈(Finset.univ : Finset q.primeFactors).filter (λ p↦ f p=0∨f p=2),p.1) *
     selbergZ D (g*∏ p∈(Finset.univ : Finset q.primeFactors).filter (λ p↦ f p=1∨f p=2),p.1):=by
 let term (a b:ℕ) (p : q.primeFactors) (k : Fin 3):ℝ:=
  match k with
  | ⟨0,_⟩=>if p.1 ∣ a then 1 else 0
  | ⟨1,_⟩=>if p.1 ∣ b then 1 else 0
  | ⟨2,_⟩=>if p.1 ∣ a∧p.1 ∣ b then (p.1:ℝ) - 2 else 0
 let Af (f : q.primeFactors→Fin 3):ℕ:=
  ∏ p∈(Finset.univ : Finset q.primeFactors).filter (λ p↦ f p=0∨f p=2),p.1
 let Bf (f : q.primeFactors→Fin 3):ℕ:=
  ∏ p∈(Finset.univ : Finset q.primeFactors).filter (λ p↦ f p=1∨f p=2),p.1
 let cf (f : q.primeFactors→Fin 3):ℝ:=
  ∏ p∈(Finset.univ : Finset q.primeFactors).filter (λ p↦ f p=2),((p.1:ℝ) - 2)
 have v1 : q=∏ p∈(Finset.univ : Finset q.primeFactors),p.1 :=
  (Nat.prod_primeFactors_of_squarefree hq).symm.trans
   (QX q.primeFactors (λ p↦ p)).symm
 have m8 : ∀ (S : Finset q.primeFactors),(∏ p∈S,p.1) ∣ q:=fun S=>by
  calc ∏ p∈S,p.1 ∣ ∏ p∈(Finset.univ : Finset q.primeFactors),p.1 :=
        QC _ _ (λ p : q.primeFactors↦ p.1) (subset_univ S)
    _ = q:=v1.symm
 have w3 : ∀ f,Af f ∣ q:=fun f=>m8 _
 have w2 : ∀ f,Bf f ∣ q:=fun f=>m8 _
 have x6 : ∀ f,0< Af f:=fun f =>
  Za λ p _↦ (Nat.prime_of_mem_primeFactors p.2).pos
 have x5 : ∀ f,0< Bf f:=fun f =>
  Za λ p _↦ (Nat.prime_of_mem_primeFactors p.2).pos
 have k4 : ∀ (S : Finset q.primeFactors) (x:ℕ),
   (∏ p∈S,p.1) ∣ x↔∀ p∈S,p.1 ∣ x:=by
  intro S x
  constructor
  · intro h p hp;exact (Zd (λ r : q.primeFactors↦ r.1) hp).trans h
  ·
   intro k5
   refine nat_prod_dvd_of_coprime S (λ r↦ r.1) x ?_ k5
   intro p _ r _ a6
   have nb:=Nat.prime_of_mem_primeFactors p.2
   have hr':=Nat.prime_of_mem_primeFactors r.2
   exact (ZK nb hr').mpr (λ b9↦ a6 (Subtype.ext b9))
 have jj : ∀ (a b:ℕ) (f : q.primeFactors→Fin 3),
   ∏ p : q.primeFactors,term a b p (f p) =
   if Af f ∣ a∧Bf f ∣ b then cf f else 0:=by
  intro a b f
  by_cases fv : Af f ∣ a∧Bf f ∣ b
  ·
   rw [Q0 fv]
   have hA:=(k4 _ a).mp fv.1
   have hB:=(k4 _ b).mp fv.2
   have c71 : ∀ p : q.primeFactors,term a b p (f p)=if f p=2 then (p.1:ℝ) - 2 else 1:=by
    intro p
    by_cases h0 : f p=0
    ·
     have o3 : p.1 ∣ a:=hA p (Qa.mpr ⟨mem_univ p,Or.inl h0⟩)
     rw [h0];simp [term,o3]
    ·
     by_cases h1 : f p=1
     ·
       have r3 : p.1 ∣ b:=hB p (Qa.mpr ⟨mem_univ p,Or.inl h1⟩)
       rw [h1];simp [term,r3]
     ·
       have h2 : f p=2:=Fin.ext (by
         have b3:=(f p).isLt
         have hv0 : (f p).val≠0:=fun h=>h0 (Fin.ext h)
         have tn : (f p).val≠1:=fun h=>h1 (Fin.ext h)
         omega)
       have o3 : p.1 ∣ a:=hA p (Qa.mpr ⟨mem_univ p,Or.inr h2⟩)
       have r3 : p.1 ∣ b:=hB p (Qa.mpr ⟨mem_univ p,Or.inr h2⟩)
       rw [h2];simp [term,o3,r3]
   rw [pcong rfl λ p _↦ c71 p,Finset.prod_ite,prod_const_one,mul_one]
  ·
   rw [Qq fv]
   have j1 : ∃ p : q.primeFactors,term a b p (f p)=0:=by
    by_contra k5
    push Not at k5
    apply fv
    constructor
    ·
     rw [k4]
     intro p hp
     have a6:=k5 p
     rcases (Qa.mp hp).2 with h0 | h2
     · simp only [term,h0] at a6;by_contra hna;simp [hna] at a6
     · simp only [term,h2] at a6;by_contra hna;simp [hna] at a6
    ·
     rw [k4]
     intro p hp
     have a6:=k5 p
     rcases (Qa.mp hp).2 with h1 | h2
     · simp only [term,h1] at a6;by_contra hnb;simp [hnb] at a6
     · simp only [term,h2] at a6;by_contra hnb;simp [hnb] at a6
   obtain ⟨p,gr⟩:=j1
   exact ZV (mem_univ p) gr
 change sS D q =
   ∑ f : q.primeFactors→Fin 3,cf f *
    ∑ g∈(Icc 1 D).filter (λ g↦ g.Coprime q),
     (g.totient:ℝ)*selbergZ D (g*Af f)*selbergZ D (g*Bf f)
 unfold sS
 have pe : ∀ a∈Icc 1 D,∀ b∈Icc 1 D,
   (if q ∣ Nat.lcm a b then sL D a*sL D b/(Nat.lcm a b:ℝ) else 0) =
   ∑ f : q.primeFactors→Fin 3,cf f *
    ∑ g∈(Icc 1 D).filter (λ g↦ g.Coprime q),
     (g.totient:ℝ) *
     (if g*Af f ∣ a then sL D a/a else 0) *
     (if g*Bf f ∣ b then sL D b/b else 0):=by
  intro a ha b hb
  by_cases q4 : Squarefree a
  ·
   by_cases q3 : Squarefree b
   ·
    have f0 : 0< a:=(mem_Icc.mp ha).1
    have r9 : 0< b:=(mem_Icc.mp hb).1
    have ck : (Nat.gcd a b:ℝ)/((a:ℝ)*b)=1/(Nat.lcm a b:ℝ):=by
     have b1 : (Nat.gcd a b:ℝ)*(Nat.lcm a b:ℝ)=(a:ℝ)*b:=by exact_mod_cast Nat.gcd_mul_lcm a b
     have w9 : (Nat.lcm a b:ℝ)≠0:=by exact_mod_cast Zv f0.ne' r9.ne'
     have ui : (a:ℝ)≠0:=by positivity
     have b96 : (b:ℝ)≠0:=by positivity
     field_simp;linarith
    have hid:=gcd_indicator_lcm_identity q a b hq q4 q3
    have mu : ∏ p∈q.primeFactors,
       ((if p ∣ a then (1:ℝ) else 0)+(if p ∣ b then (1:ℝ) else 0) +
        ((p:ℝ) - 2)*(if p ∣ a then (1:ℝ) else 0)*(if p ∣ b then (1:ℝ) else 0)) =
       ∑ f : q.primeFactors→Fin 3,if Af f ∣ a∧Bf f ∣ b then cf f else 0:=by
     have xi : ∏ p∈q.primeFactors,
         ((if p ∣ a then (1:ℝ) else 0)+(if p ∣ b then (1:ℝ) else 0) +
          ((p:ℝ) - 2)*(if p ∣ a then (1:ℝ) else 0)*(if p ∣ b then (1:ℝ) else 0)) =
         ∏ p : q.primeFactors,∑ k : Fin 3,term a b p k:=by
       rw [← Finset.prod_attach q.primeFactors]
       refine pcong rfl λ p _↦ ?_
       rw [Fin.sum_univ_three]
       simp only [term]
       by_cases o3 : p.1 ∣ a <;> by_cases r3 : p.1 ∣ b <;> simp [o3,r3]
     rw [xi,Z9]
     exact scong rfl λ f _↦ jj a b f
    have a28 : ∑ g∈(Nat.gcd a b).divisors.filter (λ g↦ g.Coprime q),(g.totient:ℝ) =
       ∑ g∈(Icc 1 D).filter (λ g↦ g.Coprime q),
         if g ∣ a∧g ∣ b then (g.totient:ℝ) else 0:=by
     rw [← sum_filter]
     refine scong ?_ λ _ _↦ rfl
     ext g
     simp only [mem_filter,Nat.mem_divisors,mem_Icc,Nat.dvd_gcd_iff]
     constructor
     ·
       rintro ⟨⟨⟨p6,v9⟩,_⟩,v8⟩
       have ey : 0< g:=Qf (λ h0↦ by rw [h0,X2] at p6;omega)
       have kd : g≤ D:=(Qc f0 p6).trans (mem_Icc.mp ha).2
       exact ⟨⟨⟨ey,kd⟩,v8⟩,p6,v9⟩
     ·
       rintro ⟨⟨_,v8⟩,p6,v9⟩
       exact ⟨⟨⟨p6,v9⟩,(Qw b f0).ne'⟩,v8⟩
    have e1 : (if q ∣ Nat.lcm a b then sL D a*sL D b/(Nat.lcm a b:ℝ) else 0) =
       (if q ∣ Nat.lcm a b then (Nat.gcd a b:ℝ) else 0) *
       (sL D a/a)*(sL D b/b):=by
     split_ifs
     ·
       calc sL D a*sL D b/(Nat.lcm a b:ℝ)
           = sL D a*sL D b*(1/(Nat.lcm a b:ℝ)):=by ring
         _ = sL D a*sL D b*((Nat.gcd a b:ℝ)/((a:ℝ)*b)):=by rw [← ck]
         _ = (Nat.gcd a b:ℝ)*(sL D a/a)*(sL D b/b):=by ring
     · ring
    rw [e1,hid,mu,a28]
    rw [mul_sum,sum_mul,sum_mul]
    refine scong rfl λ f _↦ ?_
    rw [sum_mul,sum_mul,sum_mul,mul_sum]
    refine scong rfl λ g hg↦ ?_
    have v8:=(Qa.mp hg).2
    have kh : g.Coprime (Af f):=v8.coprime_dvd_right (w3 f)
    have kg : g.Coprime (Bf f):=v8.coprime_dvd_right (w2 f)
    have b89 : g*Af f ∣ a↔g ∣ a∧Af f ∣ a :=
     ⟨λ h↦ ⟨(Q2 g _).trans h,(X3 _ g).trans h⟩,
      λ ⟨h1,h2⟩↦ kh.mul_dvd_of_dvd_of_dvd h1 h2⟩
    have b88 : g*Bf f ∣ b↔g ∣ b∧Bf f ∣ b :=
     ⟨λ h↦ ⟨(Q2 g _).trans h,(X3 _ g).trans h⟩,
      λ ⟨h1,h2⟩↦ kg.mul_dvd_of_dvd_of_dvd h1 h2⟩
    by_cases p6 : g ∣ a <;> by_cases v9 : g ∣ b <;>
     by_cases hAa : Af f ∣ a <;> by_cases hBb : Bf f ∣ b <;>
     simp [b89,b88,p6,v9,hAa,hBb,mul_assoc,mul_left_comm,mul_comm]
   ·
    have hb0 : sL D b=0 :=
     selbergLam_eq_zero_of_not_mem D b (λ h↦ q3 (Qa.mp h).2)
    simp [hb0]
  ·
   have oe : sL D a=0 :=
    selbergLam_eq_zero_of_not_mem D a (λ h↦ q4 (Qa.mp h).2)
   simp [oe]
 rw [scong rfl λ a ha↦ scong rfl λ b hb↦ pe a ha b hb]
 have u8 : ∑ a∈Icc 1 D,∑ b∈Icc 1 D,∑ f : q.primeFactors→Fin 3,
   cf f*∑ g∈(Icc 1 D).filter (λ g↦ g.Coprime q),
    (g.totient:ℝ)*(if g*Af f ∣ a then sL D a/a else 0) *
     (if g*Bf f ∣ b then sL D b/b else 0) =
   ∑ f : q.primeFactors→Fin 3,cf f *
    ∑ g∈(Icc 1 D).filter (λ g↦ g.Coprime q),(g.totient:ℝ) *
     (∑ a∈(Icc 1 D).filter (λ a↦ g*Af f ∣ a),sL D a/a) *
     (∑ b∈(Icc 1 D).filter (λ b↦ g*Bf f ∣ b),sL D b/b):=by
  calc _ = ∑ a∈Icc 1 D,∑ f : q.primeFactors→Fin 3,∑ b∈Icc 1 D,
        cf f*∑ g∈(Icc 1 D).filter (λ g↦ g.Coprime q),
          (g.totient:ℝ)*(if g*Af f ∣ a then sL D a/a else 0) *
            (if g*Bf f ∣ b then sL D b/b else 0) :=
        scong rfl λ a _↦ sum_comm
    _ = ∑ f : q.primeFactors→Fin 3,∑ a∈Icc 1 D,∑ b∈Icc 1 D,
        cf f*∑ g∈(Icc 1 D).filter (λ g↦ g.Coprime q),
          (g.totient:ℝ)*(if g*Af f ∣ a then sL D a/a else 0) *
            (if g*Bf f ∣ b then sL D b/b else 0):=sum_comm
    _ = ∑ f : q.primeFactors→Fin 3,cf f *
        ∑ a∈Icc 1 D,∑ b∈Icc 1 D,
          ∑ g∈(Icc 1 D).filter (λ g↦ g.Coprime q),
            (g.totient:ℝ)*(if g*Af f ∣ a then sL D a/a else 0) *
              (if g*Bf f ∣ b then sL D b/b else 0):=by
        refine scong rfl λ f _↦ ?_
        simp_rw [← mul_sum]
    _ = _:=by
        refine scong rfl λ f _↦ ?_
        congr 1
        calc _ = ∑ a∈Icc 1 D,∑ g∈(Icc 1 D).filter (λ g↦ g.Coprime q),
              ∑ b∈Icc 1 D,(g.totient:ℝ) *
                (if g*Af f ∣ a then sL D a/a else 0) *
                (if g*Bf f ∣ b then sL D b/b else 0) :=
              scong rfl λ a _↦ sum_comm
          _ = ∑ g∈(Icc 1 D).filter (λ g↦ g.Coprime q),
              ∑ a∈Icc 1 D,∑ b∈Icc 1 D,(g.totient:ℝ) *
                (if g*Af f ∣ a then sL D a/a else 0) *
                (if g*Bf f ∣ b then sL D b/b else 0):=sum_comm
          _ = _:=by
              refine scong rfl λ g _↦ ?_
              simp_rw [← mul_sum]
              rw [← sum_mul,← mul_sum,sum_filter,sum_filter]
 rw [u8]
 refine scong rfl λ f _↦ ?_
 congr 1
 refine scong rfl λ g hg↦ ?_
 have nu : 1≤ g:=(mem_Icc.mp (Qa.mp hg).1).1
 rw [sum_selbergLam_div_eq_selbergZ D (g*Af f) (QG nu (x6 f)),
   sum_selbergLam_div_eq_selbergZ D (g*Bf f) (QG nu (x5 f))]
lemma asS_le (D q:ℕ) (hD : 1≤ D) (hq : Squarefree q) :
  |sS D q| ≤ (3:ℝ)^q.primeFactors.card/(q.totient*sG D):=by
 let Af (f : q.primeFactors→Fin 3):ℕ:=
  ∏ p∈(Finset.univ : Finset q.primeFactors).filter (λ p↦ f p=0∨f p=2),p.1
 let Bf (f : q.primeFactors→Fin 3):ℕ:=
  ∏ p∈(Finset.univ : Finset q.primeFactors).filter (λ p↦ f p=1∨f p=2),p.1
 let Wf (f : q.primeFactors→Fin 3):ℕ:=
  ∏ p∈(Finset.univ : Finset q.primeFactors).filter (λ p↦ f p=2),p.1
 let cf (f : q.primeFactors→Fin 3):ℝ:=
  ∏ p∈(Finset.univ : Finset q.primeFactors).filter (λ p↦ f p=2),((p.1:ℝ) - 2)
 have v1 : q=∏ p∈(Finset.univ : Finset q.primeFactors),p.1 :=
  (Nat.prod_primeFactors_of_squarefree hq).symm.trans
   (QX q.primeFactors (λ p↦ p)).symm
 have m8 : ∀ (S : Finset q.primeFactors),(∏ p∈S,p.1) ∣ q:=fun S=>by
  calc ∏ p∈S,p.1 ∣ ∏ p∈(Finset.univ : Finset q.primeFactors),p.1 :=
        QC _ _ (λ p : q.primeFactors↦ p.1) (subset_univ S)
    _ = q:=v1.symm
 have w3 : ∀ f,Af f ∣ q:=fun f=>m8 _
 have w2 : ∀ f,Bf f ∣ q:=fun f=>m8 _
 have x6 : ∀ f,0< Af f:=fun f =>
  Za λ p _↦ (Nat.prime_of_mem_primeFactors p.2).pos
 have x5 : ∀ f,0< Bf f:=fun f =>
  Za λ p _↦ (Nat.prime_of_mem_primeFactors p.2).pos
 have xm : ∀ f,0< Wf f:=fun f =>
  Za λ p _↦ (Nat.prime_of_mem_primeFactors p.2).pos
 have b0 : 0< sG D:=sG_pos D hD
 have vx : ∀ (S : Finset q.primeFactors),
   (∏ p∈S,p.1).primeFactors=S.image (λ p : q.primeFactors↦ p.1):=by
  intro S
  have d2 : 0< ∏ p∈S,p.1 :=
   Za λ p _↦ (Nat.prime_of_mem_primeFactors p.2).pos
  ext r
  simp only [Nat.mem_primeFactors,mem_image]
  constructor
  ·
   rintro ⟨hr,b36,_⟩
   obtain ⟨p,hpS,hrp⟩:=(hr.prime.dvd_finsetProd_iff _).mp b36
   have ef:=(QA hr (Nat.prime_of_mem_primeFactors p.2)).mp hrp
   exact ⟨p,hpS,ef.symm⟩
  ·
   rintro ⟨p,hpS,rfl⟩
   exact ⟨Nat.prime_of_mem_primeFactors p.2,
    Zd (λ x : q.primeFactors↦ x.1) hpS,d2.ne'⟩
 have s5 : ∀ (S : Finset q.primeFactors),
   ((∏ p∈S,p.1).totient:ℝ)=∏ p∈S,((p.1:ℝ) - 1):=by
  intro S
  have c77 : Squarefree (∏ p∈S,p.1):=hq.squarefree_of_dvd (m8 S)
  rw [squarefree_totient_eq_prod c77,vx S,
    Finset.prod_image (λ x _ y _ h↦ Subtype.ext h)]
 rw [selbergS_eq_sum_fin3 D q hq]
 have sp : ∀ f : q.primeFactors→Fin 3,
   |cf f*∑ g∈(Icc 1 D).filter (λ g↦ g.Coprime q),
    (g.totient:ℝ)*selbergZ D (g*Af f)*selbergZ D (g*Bf f)| ≤
   1/(q.totient*sG D):=by
  intro f
  have ud : ∀ p : q.primeFactors,f p=0∨f p=1∨f p=2:=fun p=>by
   have b3:=(f p).isLt
   have nc : (f p).val=0∨(f p).val=1∨(f p).val=2:=by omega
   rcases nc with h | h | h
   · exact Or.inl (Fin.ext h)
   · exact Or.inr (Or.inl (Fin.ext h))
   · exact Or.inr (Or.inr (Fin.ext h))
  have my : ((Af f).totient:ℝ)*((Bf f).totient:ℝ)=(q.totient:ℝ)*((Wf f).totient:ℝ):=by
   rw [s5,s5,s5,squarefree_totient_eq_prod hq,
     ← QX q.primeFactors (λ p↦ (p:ℝ) - 1)]
   have hU : ((Finset.univ : Finset q.primeFactors).filter (λ p↦ f p=0∨f p=2)) ∪
     ((Finset.univ : Finset q.primeFactors).filter (λ p↦ f p=1∨f p=2)) =
     (Finset.univ : Finset q.primeFactors):=by
    ext p;simp only [mem_univ,mem_union,mem_filter,true_and,iff_true]
    rcases ud p with h | h | h <;> simp [h]
   have hI : ((Finset.univ : Finset q.primeFactors).filter (λ p↦ f p=0∨f p=2)) ∩
     ((Finset.univ : Finset q.primeFactors).filter (λ p↦ f p=1∨f p=2)) =
     (Finset.univ : Finset q.primeFactors).filter (λ p↦ f p=2):=by
    ext p;simp only [mem_inter,mem_filter,mem_univ,true_and]
    rcases ud p with h | h | h <;> simp [h]
   have b1:=Finset.prod_union_inter
    (s₁:=(Finset.univ : Finset q.primeFactors).filter (λ p↦ f p=0∨f p=2))
    (s₂:=(Finset.univ : Finset q.primeFactors).filter (λ p↦ f p=1∨f p=2))
    (f:=fun p : q.primeFactors=>(p.1:ℝ) - 1)
   rw [hU,hI] at b1
   exact b1.symm
  have a53 : |cf f| ≤ ((Wf f).totient:ℝ):=by
   rw [s5]
   simp only [cf]
   rw [Finset.abs_prod]
   refine Zi (λ _ _↦ ann _) λ p _↦ ?_
   have n8 : (2:ℝ)≤ p.1:=by exact_mod_cast (Nat.prime_of_mem_primeFactors p.2).two_le
   rw [Qk (by linarith)]
   linarith
  have bl : ∀ g∈(Icc 1 D).filter (λ g↦ g.Coprime q),
    |(g.totient:ℝ)*selbergZ D (g*Af f)*selbergZ D (g*Bf f)| ≤
    if Squarefree g then
     (1:ℝ)/(g.totient*((Af f).totient:ℝ)*((Bf f).totient:ℝ)*sG D^2)
    else 0:=by
   intro g hg
   have hgI:=(Qa.mp hg).1
   have v8:=(Qa.mp hg).2
   have kh : g.Coprime (Af f):=v8.coprime_dvd_right (w3 f)
   have kg : g.Coprime (Bf f):=v8.coprime_dvd_right (w2 f)
   by_cases an : Squarefree g
   ·
    rw [Q0 an]
    have c49 : (0:ℝ)< g.totient:=by exact_mod_cast QF.mpr (mem_Icc.mp hgI).1
    have c68 : (0:ℝ)< (Af f).totient:=by exact_mod_cast QF.mpr (x6 f)
    have c66 : (0:ℝ)< (Bf f).totient:=by exact_mod_cast QF.mpr (x5 f)
    have hZA : |selbergZ D (g*Af f)| ≤ 1/((g.totient:ℝ)*((Af f).totient:ℝ)*sG D):=by
     unfold selbergZ
     split_ifs with hm
     ·
      rw [ZE kh,abs_div]
      have ni : |(μM (g*Af f):ℝ)| ≤ 1:=by
       rcases QB (g*Af f) with h | h | h <;> simp [h]
      have e3 : 0< (g.totient:ℝ)*((Af f).totient:ℝ)*sG D:=by positivity
      push_cast;rw [Qg e3]
      exact dldr ni e3.le
     · rw [abs_zero];positivity
    have hZB : |selbergZ D (g*Bf f)| ≤ 1/((g.totient:ℝ)*((Bf f).totient:ℝ)*sG D):=by
     unfold selbergZ
     split_ifs with hm
     ·
      rw [ZE kg,abs_div]
      have ni : |(μM (g*Bf f):ℝ)| ≤ 1:=by
       rcases QB (g*Bf f) with h | h | h <;> simp [h]
      have e3 : 0< (g.totient:ℝ)*((Bf f).totient:ℝ)*sG D:=by positivity
      push_cast;rw [Qg e3]
      exact dldr ni e3.le
     · rw [abs_zero];positivity
    rw [abs_mul,abs_mul,Qk (ncnn _)]
    calc (g.totient:ℝ) * |selbergZ D (g*Af f)| * |selbergZ D (g*Bf f)|
        ≤ (g.totient:ℝ)*(1/((g.totient:ℝ)*((Af f).totient:ℝ)*sG D)) *
          (1/((g.totient:ℝ)*((Bf f).totient:ℝ)*sG D)):=by
          gcongr
      _ = 1/((g.totient:ℝ)*((Af f).totient:ℝ)*((Bf f).totient:ℝ)*sG D^2):=by field_simp
   ·
    rw [Qq an]
    have hZ0 : selbergZ D (g*Af f)=0:=by
     unfold selbergZ;rw [Qq]
     intro hm;exact an ((Qa.mp hm).2.squarefree_of_dvd (Q2 g _))
    simp [hZ0]
  rw [abs_mul]
  have m2 : |∑ g∈(Icc 1 D).filter (λ g↦ g.Coprime q),
    (g.totient:ℝ)*selbergZ D (g*Af f)*selbergZ D (g*Bf f)| ≤
    1/(((Af f).totient:ℝ)*((Bf f).totient:ℝ)*sG D):=by
   calc |∑ g∈(Icc 1 D).filter (λ g↦ g.Coprime q),
         (g.totient:ℝ)*selbergZ D (g*Af f)*selbergZ D (g*Bf f)|
       ≤ ∑ g∈(Icc 1 D).filter (λ g↦ g.Coprime q),
         |(g.totient:ℝ)*selbergZ D (g*Af f)*selbergZ D (g*Bf f)| :=
         XS _ _
     _ ≤ ∑ g∈(Icc 1 D).filter (λ g↦ g.Coprime q),
         if Squarefree g then
           (1:ℝ)/(g.totient*((Af f).totient:ℝ)*((Bf f).totient:ℝ)*sG D^2)
         else 0:=sls bl
     _ = ∑ g∈((Icc 1 D).filter (λ g↦ g.Coprime q)).filter Squarefree,
         (1:ℝ)/(g.totient*((Af f).totient:ℝ)*((Bf f).totient:ℝ)*sG D^2):=by
         rw [← sum_filter]
     _ ≤ ∑ g∈(Icc 1 D).filter Squarefree,
         (1:ℝ)/(g.totient*((Af f).totient:ℝ)*((Bf f).totient:ℝ)*sG D^2):=by
         refine slss ?_ (λ _ _ _↦ by positivity)
         intro g hg;simp only [mem_filter] at hg ⊢;exact ⟨hg.1.1,hg.2⟩
     _ = sG D/(((Af f).totient:ℝ)*((Bf f).totient:ℝ)*sG D^2):=by
         unfold sG;rw [Wu]
         refine scong rfl λ g _↦ by ring
     _ = 1/(((Af f).totient:ℝ)*((Bf f).totient:ℝ)*sG D):=by
         have uo:=b0.ne'
         have f24 : ((Af f).totient:ℝ)≠0:=by exact_mod_cast (QF.mpr (x6 f)).ne'
         have f23 : ((Bf f).totient:ℝ)≠0:=by exact_mod_cast (QF.mpr (x5 f)).ne'
         field_simp
  have c03 : ((Wf f).totient:ℝ)≠0:=by exact_mod_cast (QF.mpr (xm f)).ne'
  calc |cf f| * |∑ g∈(Icc 1 D).filter (λ g↦ g.Coprime q),
          (g.totient:ℝ)*selbergZ D (g*Af f)*selbergZ D (g*Bf f)|
      ≤ ((Wf f).totient:ℝ)*(1/(((Af f).totient:ℝ)*((Bf f).totient:ℝ)*sG D)) :=
        mlm a53 m2 (ann _) (ncnn _)
    _ = ((Wf f).totient:ℝ)*(1/((q.totient:ℝ)*((Wf f).totient:ℝ)*sG D)):=by rw [my]
    _ = 1/((q.totient:ℝ)*sG D):=by
        rw [show ((Wf f).totient:ℝ)*(1/((q.totient:ℝ)*((Wf f).totient:ℝ)*sG D)) =
            (((Wf f).totient:ℝ)/((Wf f).totient:ℝ))*(1/((q.totient:ℝ)*sG D)) by ring,
            XK c03,one_mul]
 calc |∑ f : q.primeFactors→Fin 3,cf f *
         ∑ g∈(Icc 1 D).filter (λ g↦ g.Coprime q),
           (g.totient:ℝ)*selbergZ D (g*Af f)*selbergZ D (g*Bf f)|
     ≤ ∑ f : q.primeFactors→Fin 3,
         |cf f*∑ g∈(Icc 1 D).filter (λ g↦ g.Coprime q),
           (g.totient:ℝ)*selbergZ D (g*Af f)*selbergZ D (g*Bf f)| :=
       XS _ _
   _ ≤ ∑ _f : q.primeFactors→Fin 3,(1:ℝ)/(q.totient*sG D) :=
       sls λ f _↦ sp f
   _ = (3:ℝ)^q.primeFactors.card/(q.totient*sG D):=by
       rw [sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
         Fintype.card_coe,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
       ring
lemma norm_eChar_sub_eChar_le (x y:ℝ) : ‖eC x - eC y‖≤ 2*pi * |x - y| := by
 have h1 : eC x - eC y=eC y*(eC (x - y) - 1):=by rw [Xe,mul_one,← eCa];congr 1;ring
 rw [h1,norm_mul,neC,one_mul,norm_eChar_sub_one]
 have eb:=Ww (x:=pi*(x - y))
 rw [abs_mul,Qg Z0] at eb
 linarith
lemma norm_sum_dvd_eChar_sub_div_le (M d:ℕ) (hd : 1≤ d) (β:ℝ) :
  ‖(∑ n∈(Icc M (2*M)).filter (λ n↦ d ∣ n),eC ((n:ℝ)*β)) -
   (1/(d:ℂ))*(∑ n∈Icc M (2*M),eC ((n:ℝ)*β))‖ ≤
   2+4*pi*(M:ℝ) * |β| + 2*pi*(d:ℝ) * |β| := by
 have a3 : (0:ℝ)< d:=by positivity
 have hdC : (d:ℂ)≠0:=by exact_mod_cast a3.ne'
 set S_d:=(Icc M (2*M)).filter (λ n↦ d ∣ n)
 set B:=S_d.biUnion (λ m↦ Ico m (m+d))
 have t5 : (S_d : Set ℕ).PairwiseDisjoint (λ m↦ Ico m (m+d)):=by
  intro m₁ nh m₂ ng a6
  dsimp only [Function.onFun]
  rw [Zl]
  intro x n4 q7
  have h1:=mem_Ico.mp n4
  have h2:=mem_Ico.mp q7
  obtain ⟨k₁,rfl⟩:=(Qa.mp nh).2
  obtain ⟨k₂,rfl⟩:=(Qa.mp ng).2
  have hk : k₁≠k₂:=fun h=>a6 (by rw [h])
  rcases Xj hk with b3 | r5
  ·
   have : d*k₁+d≤ d*k₂:=by nlinarith
   omega
  ·
   have : d*k₂+d≤ d*k₁:=by nlinarith
   omega
 have u8 : ‖(d:ℂ)*(∑ m∈S_d,eC ((m:ℝ)*β)) - ∑ n∈B,eC ((n:ℝ)*β)‖ ≤
   (S_d.card:ℝ)*(d:ℝ)*(2*pi*(d:ℝ) * |β|):=by
  rw [sum_biUnion t5,mul_sum,← Q9]
  calc ‖∑ m∈S_d,((d:ℂ)*eC ((m:ℝ)*β) - ∑ n∈Ico m (m+d),eC ((n:ℝ)*β))‖
      ≤ ∑ m∈S_d,‖(d:ℂ)*eC ((m:ℝ)*β) - ∑ n∈Ico m (m+d),eC ((n:ℝ)*β)‖ :=
        Qj _ _
    _ ≤ ∑ _m∈S_d,(d:ℝ)*(2*pi*(d:ℝ) * |β|):=by
        refine sls λ m _↦ ?_
        have e5 : (Ico m (m+d)).card=d:=by simp
        have ic : (d:ℂ)*eC ((m:ℝ)*β)=∑ _n∈Ico m (m+d),eC ((m:ℝ)*β):=by rw [sum_const,e5,nsmul_eq_mul]
        rw [ic,← Q9]
        calc ‖∑ n∈Ico m (m+d),(eC ((m:ℝ)*β) - eC ((n:ℝ)*β))‖
            ≤ ∑ n∈Ico m (m+d),‖eC ((m:ℝ)*β) - eC ((n:ℝ)*β)‖ :=
              Qj _ _
          _ ≤ ∑ _n∈Ico m (m+d),(2*pi*(d:ℝ) * |β|):=by
              refine sls λ n hn↦ ?_
              refine (norm_eChar_sub_eChar_le _ _).trans ?_
              have i3 : m≤ n:=(mem_Ico.mp hn).1
              have ag : n< m+d:=(mem_Ico.mp hn).2
              have j4 : |(m:ℝ)*β - (n:ℝ)*β| ≤ (d:ℝ) * |β| := by
                rw [← sub_mul,abs_mul]
                refine mlmr ?_ (ann β)
                have hmR : (m:ℝ)≤ n:=by exact_mod_cast i3
                have hnR : (n:ℝ)< (m:ℝ)+d:=by exact_mod_cast ag
                rw [We,Qk (by linarith)]
                linarith
              nlinarith [Z0]
          _ = (d:ℝ)*(2*pi*(d:ℝ) * |β|):=by rw [sum_const,e5,nsmul_eq_mul]
    _ = (S_d.card:ℝ)*((d:ℝ)*(2*pi*(d:ℝ) * |β|)):=by rw [sum_const,nsmul_eq_mul]
    _ = _:=by ring
 have ft : (B \ Icc M (2*M)).card≤ d:=by
  have a2 : B \ Icc M (2*M)⊆Ioc (2*M) (2*M+d):=by
   intro n hn
   obtain ⟨hB,jp⟩:=Xb.mp hn
   obtain ⟨m,hm,ab⟩:=mem_biUnion.mp hB
   have eu:=mem_Icc.mp (Qa.mp hm).1
   have c98:=mem_Ico.mp ab
   refine mem_Ioc.mpr ⟨?_,by omega⟩
   by_contra b4;push Not at b4
   exact jp (mem_Icc.mpr ⟨by omega,b4⟩)
  exact (Qu a2).trans (by simp)
 have d45 : (Icc M (2*M) \ B).card≤ d:=by
  have a2 : Icc M (2*M) \ B⊆Ico M (M+d):=by
   intro n hn
   obtain ⟨hI,dk⟩:=Xb.mp hn
   have hI':=mem_Icc.mp hI
   refine mem_Ico.mpr ⟨hI'.1,?_⟩
   by_contra k9;push Not at k9
   set m:=d*(n/d)
   have i3 : m≤ n:=QZ n d
   have ag : n< m+d:=by
    have:=ZF n d
    have:=Zx n (by omega : 0< d)
    omega
   have jt : M≤ m:=by omega
   have a14 : m∈S_d:=Qa.mpr ⟨mem_Icc.mpr ⟨jt,by omega⟩,Q2 d _⟩
   exact dk (mem_biUnion.mpr ⟨m,a14,mem_Ico.mpr ⟨i3,ag⟩⟩)
  exact (Qu a2).trans (by simp)
 have dy : ‖(∑ n∈B,eC ((n:ℝ)*β)) - ∑ n∈Icc M (2*M),eC ((n:ℝ)*β)‖≤ 2*(d:ℝ):=by
  have f9 : (∑ n∈B,eC ((n:ℝ)*β)) - ∑ n∈Icc M (2*M),eC ((n:ℝ)*β) =
    (∑ n∈B \ Icc M (2*M),eC ((n:ℝ)*β)) -
    (∑ n∈Icc M (2*M) \ B,eC ((n:ℝ)*β)):=by
   have h1 : ∑ n∈B \ (B ∩ Icc M (2*M)),eC ((n:ℝ)*β) +
     ∑ n∈B ∩ Icc M (2*M),eC ((n:ℝ)*β)=∑ n∈B,eC ((n:ℝ)*β) :=
    sum_sdiff inter_subset_left
   have h2 : ∑ n∈Icc M (2*M) \ (Icc M (2*M) ∩ B),eC ((n:ℝ)*β) +
     ∑ n∈Icc M (2*M) ∩ B,eC ((n:ℝ)*β)=∑ n∈Icc M (2*M),eC ((n:ℝ)*β) :=
    sum_sdiff inter_subset_left
   rw [sdiff_inter_self_left] at h1 h2
   rw [inter_comm] at h2
   linear_combination -h1+h2
  rw [f9]
  calc ‖(∑ n∈B \ Icc M (2*M),eC ((n:ℝ)*β)) -
          (∑ n∈Icc M (2*M) \ B,eC ((n:ℝ)*β))‖
      ≤ ‖∑ n∈B \ Icc M (2*M),eC ((n:ℝ)*β)‖ +
        ‖∑ n∈Icc M (2*M) \ B,eC ((n:ℝ)*β)‖:=XB _ _
    _ ≤ (B \ Icc M (2*M)).card+(Icc M (2*M) \ B).card:=by
        gcongr
        ·
          calc ‖∑ n∈B \ Icc M (2*M),eC ((n:ℝ)*β)‖
              ≤ ∑ _n∈B \ Icc M (2*M),‖eC ((_:ℝ)*β)‖:=Qj _ _
            _ = _:=by simp [neC]
        ·
          calc ‖∑ n∈Icc M (2*M) \ B,eC ((n:ℝ)*β)‖
              ≤ ∑ _n∈Icc M (2*M) \ B,‖eC ((_:ℝ)*β)‖:=Qj _ _
            _ = _:=by simp [neC]
    _ ≤ (d:ℝ)+(d:ℝ):=by gcongr
    _ = 2*(d:ℝ):=by ring
 have fl : (S_d.card:ℝ)*(d:ℝ)≤ 2*(M:ℝ)+(d:ℝ):=by
  have a2 : S_d⊆(Icc (M/d) (2*M/d)).image (λ k↦ d*k):=by
   intro m hm
   have eu:=mem_Icc.mp (Qa.mp hm).1
   obtain ⟨k,rfl⟩:=(Qa.mp hm).2
   refine QE.mpr ⟨k,mem_Icc.mpr ⟨?_,?_⟩,rfl⟩
   ·
    have h1 : d*(M/d)≤ d*k:=(QZ M d).trans eu.1
    exact Nat.le_of_mul_le_mul_left h1 hd
   · exact (Qy k hd) ▸ Zk eu.2
  have g9 : S_d.card≤ 2*M/d - M/d+1:=by
   refine (Qu a2).trans ((Finset.card_image_le).trans ?_)
   rw [Nat.card_Icc];omega
  have p3 : S_d.card*d≤ 2*M+d:=by
   have h1 : (2*M/d - M/d)*d≤ 2*M:=by
    calc (2*M/d - M/d)*d≤ (2*M/d)*d:=Qm d (Xh _ _)
      _ = d*(2*M/d):=Nat.mul_comm _ _
      _ ≤ 2*M:=QZ (2*M) d
   calc S_d.card*d≤ (2*M/d - M/d+1)*d:=Qm d g9
     _ = (2*M/d - M/d)*d+d:=by ring
     _ ≤ 2*M+d:=by omega
  exact_mod_cast p3
 have e9 : ‖(d:ℂ)*((∑ m∈S_d,eC ((m:ℝ)*β)) -
   (1/(d:ℂ))*(∑ n∈Icc M (2*M),eC ((n:ℝ)*β)))‖ ≤
   (d:ℝ)*(2+4*pi*(M:ℝ) * |β| + 2*pi*(d:ℝ) * |β|):=by
  have c3 : (d:ℂ)*((∑ m∈S_d,eC ((m:ℝ)*β)) -
    (1/(d:ℂ))*(∑ n∈Icc M (2*M),eC ((n:ℝ)*β))) =
    ((d:ℂ)*(∑ m∈S_d,eC ((m:ℝ)*β)) - ∑ n∈B,eC ((n:ℝ)*β)) +
    ((∑ n∈B,eC ((n:ℝ)*β)) - ∑ n∈Icc M (2*M),eC ((n:ℝ)*β)):=by
   rw [Xe,← mul_assoc,QI hdC,one_mul];ring
  rw [c3]
  refine (XC _ _).trans ((ala u8 dy).trans ?_)
  have e13 : 0≤ 2*pi*(d:ℝ) * |β| := by positivity
  nlinarith
 rw [norm_mul,Complex.norm_natCast] at e9
 exact Z6 e9 a3
lemma distInt_mul_rat_add_ge (d q:ℕ) (a:ℤ) (β:ℝ)
  (hq : 1≤ q) (c8 : Int.gcd a q=1) (v2 : ¬ q ∣ d)
  (ny : (d:ℝ) * |β| ≤ 1/(4*(q:ℝ))) :
  3/(4*(q:ℝ))≤ dI ((d:ℝ)*((a:ℝ)/q+β)):=by
 have a8 : (0:ℝ)< q:=by positivity
 have r7 : 1/(q:ℝ)≤ dI ((d:ℝ)*((a:ℝ)/q)):=by
  unfold dI
  set r:=round ((d:ℝ)*((a:ℝ)/q))
  have a6 : (d:ℤ)*a - r*(q:ℤ)≠0:=by
   intro h0
   have mm : (q:ℤ) ∣ (d:ℤ)*a:=⟨r,by linarith⟩
   have sl : IsCoprime (q:ℤ) a:=by
    have h1 : (Int.gcd a q:ℤ)=1:=by exact_mod_cast c8
    have h2:=Int.gcd_eq_gcd_ab a q
    rw [h1] at h2
    exact ⟨Int.gcdB a q,Int.gcdA a q,by linarith⟩
   exact v2 (Int.ofNat_dvd.mp (sl.dvd_of_dvd_mul_right mm))
  have m6 : (1:ℝ)≤ |(((d:ℤ)*a - r*(q:ℤ):ℤ):ℝ)| := by exact_mod_cast QL a6
  have c3 : (d:ℝ)*((a:ℝ)/q) - (r:ℝ)=(((d:ℤ)*a - r*(q:ℤ):ℤ):ℝ)/(q:ℝ):=by push_cast;field_simp
  rw [c3,abs_div,Qg a8]
  exact dldr m6 a8.le
 have ig : dI ((d:ℝ)*β)≤ 1/(4*(q:ℝ)):=by
  calc dI ((d:ℝ)*β)≤ |(d:ℝ)*β - (0:ℤ)| := dI_asi _ 0
    _ = (d:ℝ) * |β| := by simp [abs_mul]
    _ ≤ 1/(4*(q:ℝ)):=ny
 have f6:=dI_al ((d:ℝ)*((a:ℝ)/q+β)) (-((d:ℝ)*β))
 have o0 : (d:ℝ)*((a:ℝ)/q+β)+-((d:ℝ)*β)=(d:ℝ)*((a:ℝ)/q):=by ring
 rw [o0,dI_neg] at f6
 have e02 : 1/(q:ℝ) - 1/(4*(q:ℝ))=3/(4*(q:ℝ)):=by ring
 linarith
lemma norm_sum_Icc_dvd_eChar_le (A B d:ℕ) (hd : 1≤ d) (α:ℝ)
  (ar : 0< dI ((d:ℝ)*α)) :
  ‖∑ n∈(Icc A B).filter (λ n↦ d ∣ n),eC ((n:ℝ)*α)‖ ≤
   1/(2*dI ((d:ℝ)*α)):=by
 set k0:=(A+d - 1)/d
 set k1:=B/d
 have aj : ∀ k,A≤ d*k→k0≤ k:=by
  intro k hAk
  have b3 : A+d - 1< (k+1)*d:=by rw [add_mul,one_mul,mul_comm];omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).mpr b3)
 have ot : A≤ d*k0:=by
  have ic:=ZF (A+d - 1) d
  change d*k0+(A+d - 1) % d=A+d - 1 at ic
  have bv:=Zx (A+d - 1) hd
  omega
 have y7 : ∑ n∈(Icc A B).filter (λ n↦ d ∣ n),eC ((n:ℝ)*α) =
   ∑ j∈range (k1+1 - k0),eC (((k0:ℤ)+(j:ℤ):ℤ)*((d:ℝ)*α)):=by
  refine XP (λ n _↦ n/d - k0) ?_ ?_ ?_ ?_
  ·
   intro n hn
   have cu:=mem_Icc.mp (Qa.mp hn).1
   obtain ⟨k,rfl⟩:=(Qa.mp hn).2
   have ub : d*k/d=k:=Qy k hd
   have b75 : k0≤ k:=aj k cu.1
   have b73 : k≤ k1:=ub ▸ Zk cu.2
   rw [ub,mem_range];omega
  ·
   intro n₁ gt n₂ gs h
   obtain ⟨k₁,rfl⟩:=(Qa.mp gt).2
   obtain ⟨k₂,rfl⟩:=(Qa.mp gs).2
   have e29 : k0≤ k₁:=aj k₁ (mem_Icc.mp (Qa.mp gt).1).1
   have e28 : k0≤ k₂:=aj k₂ (mem_Icc.mp (Qa.mp gs).1).1
   rw [Qy _ hd,Qy _ hd] at h
   have : k₁=k₂:=by omega
   rw [this]
  ·
   intro j hj
   have hj':=QD.mp hj
   have jt : A≤ d*(k0+j):=ot.trans (ZG d (XA k0 j))
   have i3 : d*(k0+j)≤ B:=(ZG d (by omega : k0+j≤ k1)).trans (QZ B d)
   refine ⟨d*(k0+j),Qa.mpr ⟨mem_Icc.mpr ⟨jt,i3⟩,Q2 d _⟩,?_⟩
   rw [Qy _ hd];omega
  ·
   intro n hn
   obtain ⟨k,rfl⟩:=(Qa.mp hn).2
   have b75 : k0≤ k:=aj k (mem_Icc.mp (Qa.mp hn).1).1
   rw [Qy _ hd]
   congr 1
   have fh : ((k0:ℤ)+((k - k0:ℕ):ℤ):ℝ)=(k:ℝ):=by exact_mod_cast (by omega : k0+(k - k0)=k)
   push_cast at fh ⊢
   rw [fh];ring
 rw [y7]
 exact norm_sum_eChar_range_le (k0:ℤ) (k1+1 - k0) ((d:ℝ)*α) ar
noncomputable def nHI (D M:ℕ) (α:ℝ):ℂ:=
 ∑ n∈Icc M (2*M),(sN D n:ℂ)*eC ((n:ℝ)*α)
lemma nHI_sub (D M q:ℕ) (a:ℤ) (β:ℝ)
  (hD : 1≤ D) (hq : 1≤ q) (c8 : Int.gcd a q=1)
  (hβ : (D:ℝ)^2 * |β| ≤ 1/(4*(q:ℝ))) :
  ‖nHI D M ((a:ℝ)/q+β) -
   ((sG D*sS D q:ℝ):ℂ)*∑ n∈Icc M (2*M),eC ((n:ℝ)*β)‖ ≤
   sG D*(D:ℝ)^2*((q:ℝ)+2+4*pi*(M:ℝ) * |β| + 2*pi*(D:ℝ)^2 * |β|):=by
 have j2 : 0< sG D:=sG_pos D hD
 have a8 : (0:ℝ)< q:=by positivity
 have g7 : nHI D M ((a:ℝ)/q+β) =
   (sG D:ℂ)*∑ u∈Icc 1 D,∑ v∈Icc 1 D,
    ((sL D u*sL D v:ℝ):ℂ) *
    ∑ n∈(Icc M (2*M)).filter (λ n↦ Nat.lcm u v ∣ n),
      eC ((n:ℝ)*((a:ℝ)/q+β)):=by
  unfold nHI
  have g5 : ∀ n∈Icc M (2*M),
    (sN D n:ℂ)*eC ((n:ℝ)*((a:ℝ)/q+β)) =
    (sG D:ℂ)*∑ u∈Icc 1 D,∑ v∈Icc 1 D,
      ((sL D u*sL D v:ℝ):ℂ) *
       (if Nat.lcm u v ∣ n then eC ((n:ℝ)*((a:ℝ)/q+β)) else 0):=by
   intro n _
   rw [sN_exp,ofReal_mul,mul_assoc]
   congr 1
   rw [ofReal_sum,sum_mul]
   refine scong rfl λ u _↦ ?_
   rw [ofReal_sum,sum_mul]
   refine scong rfl λ v _↦ ?_
   split_ifs <;> push_cast <;> ring
  rw [scong rfl g5,← mul_sum]
  congr 1
  rw [sum_comm]
  refine scong rfl λ u _↦ ?_
  rw [sum_comm]
  refine scong rfl λ v _↦ ?_
  rw [← mul_sum,sum_filter]
 have nk : ((sG D*sS D q:ℝ):ℂ)*∑ n∈Icc M (2*M),eC ((n:ℝ)*β) =
   (sG D:ℂ)*∑ u∈Icc 1 D,∑ v∈Icc 1 D,
    ((sL D u*sL D v:ℝ):ℂ) *
    (if q ∣ Nat.lcm u v then (1/(Nat.lcm u v:ℂ))*∑ n∈Icc M (2*M),eC ((n:ℝ)*β) else 0):=by
  unfold sS
  rw [ofReal_mul,mul_assoc]
  congr 1
  rw [ofReal_sum,sum_mul]
  refine scong rfl λ u _↦ ?_
  rw [ofReal_sum,sum_mul]
  refine scong rfl λ v _↦ ?_
  split_ifs <;> push_cast <;> ring
 rw [g7,nk,← Xe,norm_mul,norm_real,Real.norm_eq_abs,Qg j2]
 rw [← Q9]
 have c0 : ∀ u∈Icc 1 D,∀ v∈Icc 1 D,
   ‖((sL D u*sL D v:ℝ):ℂ) *
    ((∑ n∈(Icc M (2*M)).filter (λ n↦ Nat.lcm u v ∣ n),eC ((n:ℝ)*((a:ℝ)/q+β))) -
     (if q ∣ Nat.lcm u v then (1/(Nat.lcm u v:ℂ))*∑ n∈Icc M (2*M),eC ((n:ℝ)*β) else 0))‖ ≤
   (q:ℝ)+2+4*pi*(M:ℝ) * |β| + 2*pi*(D:ℝ)^2 * |β| := by
  intro u hu v hv
  set d:=Nat.lcm u v
  have yx:=(mem_Icc.mp hu).1
  have tn:=(mem_Icc.mp hv).1
  have yv:=(mem_Icc.mp hu).2
  have yr:=(mem_Icc.mp hv).2
  have a3 : 1≤ d:=Qf (Zv (by omega) (by omega))
  have kf : d≤ D*D :=
   (Qc (QG yx tn) (XE u v)).trans (XN yv yr)
  have fd : (d:ℝ)≤ (D:ℝ)^2:=by rw [sq];exact_mod_cast kf
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_mul]
  have b8 : |sL D u| * |sL D v| ≤ 1:=by
   have h1:=asL_le1 D u hD
   have h2:=asL_le1 D v hD
   nlinarith [ann (sL D u),ann (sL D v)]
  refine (mlmr b8 (nrmnn _)).trans ?_
  rw [one_mul]
  by_cases v2 : q ∣ d
  ·
   rw [Q0 v2]
   have en : ∀ n∈(Icc M (2*M)).filter (λ n↦ d ∣ n),
      eC ((n:ℝ)*((a:ℝ)/q+β))=eC ((n:ℝ)*β):=by
    intro n hn
    have hqn : q ∣ n:=v2.trans (Qa.mp hn).2
    obtain ⟨k,rfl⟩:=hqn
    have c3 : ((q*k:ℕ):ℝ)*((a:ℝ)/q+β)=((q*k:ℕ):ℝ)*β+((k*a:ℤ):ℝ):=by push_cast;field_simp;ring
    rw [c3,eCai]
   rw [scong rfl en]
   refine (norm_sum_dvd_eChar_sub_div_le M d a3 β).trans ?_
   have : 2*pi*(d:ℝ) * |β| ≤ 2*pi*(D:ℝ)^2 * |β| := by gcongr
   linarith
  ·
   rw [Qq v2,sub_zero]
   have ny : (d:ℝ) * |β| ≤ 1/(4*(q:ℝ)) :=
    (mlmr fd (ann β)).trans hβ
   have ar : 3/(4*(q:ℝ))≤ dI ((d:ℝ)*((a:ℝ)/q+β)) :=
    distInt_mul_rat_add_ge d q a β hq c8 v2 ny
   have g8 : 0< dI ((d:ℝ)*((a:ℝ)/q+β)):=Qd (by positivity) ar
   refine (norm_sum_Icc_dvd_eChar_le M (2*M) d a3 ((a:ℝ)/q+β) g8).trans ?_
   have d32 : 1/(2*dI ((d:ℝ)*((a:ℝ)/q+β)))≤ (q:ℝ):=by
    calc 1/(2*dI ((d:ℝ)*((a:ℝ)/q+β)))
        ≤ 1/(2*(3/(4*(q:ℝ)))) :=
          odle (by positivity) (by linarith)
      _ = 2/3*(q:ℝ):=by field_simp;ring
      _ ≤ (q:ℝ):=by linarith
   have ts : (0:ℝ)≤ 2+4*pi*(M:ℝ) * |β| + 2*pi*(D:ℝ)^2 * |β| := by positivity
   linarith
 have jc : ‖∑ u∈Icc 1 D,∑ v∈Icc 1 D,
   ((sL D u*sL D v:ℝ):ℂ) *
    ((∑ n∈(Icc M (2*M)).filter (λ n↦ Nat.lcm u v ∣ n),eC ((n:ℝ)*((a:ℝ)/q+β))) -
     (if q ∣ Nat.lcm u v then (1/(Nat.lcm u v:ℂ))*∑ n∈Icc M (2*M),eC ((n:ℝ)*β) else 0))‖ ≤
   (D:ℝ)^2*((q:ℝ)+2+4*pi*(M:ℝ) * |β| + 2*pi*(D:ℝ)^2 * |β|):=by
  calc _ ≤ ∑ u∈Icc 1 D,‖∑ v∈Icc 1 D,_‖:=Qj _ _
    _ ≤ ∑ u∈Icc 1 D,∑ v∈Icc 1 D,‖_‖:=sls λ _ _↦ Qj _ _
    _ ≤ ∑ _u∈Icc 1 D,∑ _v∈Icc 1 D,
          ((q:ℝ)+2+4*pi*(M:ℝ) * |β| + 2*pi*(D:ℝ)^2 * |β|) :=
        sls λ u hu↦ sls λ v hv↦ c0 u hu v hv
    _ = (D:ℝ)^2*((q:ℝ)+2+4*pi*(M:ℝ) * |β| + 2*pi*(D:ℝ)^2 * |β|):=by simp [sum_const,Nat.card_Icc];ring
 have vd : ∑ u∈Icc 1 D,∑ v∈Icc 1 D,
   ((sL D u*sL D v:ℝ):ℂ) *
    ((∑ n∈(Icc M (2*M)).filter (λ n↦ Nat.lcm u v ∣ n),eC ((n:ℝ)*((a:ℝ)/q+β))) -
     (if q ∣ Nat.lcm u v then (1/(Nat.lcm u v:ℂ))*∑ n∈Icc M (2*M),eC ((n:ℝ)*β) else 0)) =
   ∑ u∈Icc 1 D,(∑ v∈Icc 1 D,((sL D u*sL D v:ℝ):ℂ) *
    ∑ n∈(Icc M (2*M)).filter (λ n↦ Nat.lcm u v ∣ n),eC ((n:ℝ)*((a:ℝ)/q+β)) -
    ∑ v∈Icc 1 D,((sL D u*sL D v:ℝ):ℂ) *
    if q ∣ Nat.lcm u v then (1/(Nat.lcm u v:ℂ))*∑ n∈Icc M (2*M),eC ((n:ℝ)*β) else 0):=by
  refine scong rfl λ u _↦ ?_
  rw [← Q9]
  exact scong rfl λ v _↦ Xe _ _ _
 rw [← vd]
 rw [mul_assoc]
 exact mlml jc j2.le
noncomputable def triWeight (N n:ℕ):ℝ:=
 if N=0 then 0 else ((range N).filter (λ k↦ k≤ n∧n - k≤ 2*N)).card/(N:ℝ)
lemma triWeight_nonneg (N n:ℕ) : 0≤ triWeight N n:=by unfold triWeight;split_ifs <;> positivity
lemma triWeight_le_one (N n:ℕ) : triWeight N n≤ 1:=by
 unfold triWeight
 split_ifs with h0
 · norm_num
 ·
  rw [Q5 (by positivity)]
  exact_mod_cast (Wo _ _).trans (by simp)
lemma triWeight_eq_one_of_mem_Icc (N n:ℕ) (hN : 1≤ N) (hn : n∈Icc N (2*N)) :
  triWeight N n=1:=by
 unfold triWeight
 rw [Qq (by omega)]
 have hn':=mem_Icc.mp hn
 have i5 : (range N).filter (λ k↦ k≤ n∧n - k≤ 2*N)=range N:=by ext k;simp only [mem_filter,mem_range,and_iff_left_iff_imp];omega
 rw [i5,card_range,XK (by positivity)]
lemma sum_triWeight_eChar (N:ℕ) (hN : 1≤ N) (β:ℝ) :
  ∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β) =
   (1/(N:ℂ))*(∑ a∈Icc 0 (2*N),eC ((a:ℝ)*β)) *
    (∑ k∈range N,eC ((k:ℝ)*β)):=by
 have i2 : (∑ a∈Icc 0 (2*N),eC ((a:ℝ)*β)) *
   (∑ k∈range N,eC ((k:ℝ)*β)) =
   ∑ p∈Icc 0 (2*N) ×ˢ range N,eC (((p.1+p.2:ℕ):ℝ)*β):=by
  rw [Finset.sum_mul_sum,← Xw]
  refine scong rfl λ ⟨a,k⟩ _↦ ?_
  rw [← eCa];congr 1;push_cast;ring
 rw [mul_assoc,i2]
 have y2 : ∀ p∈Icc 0 (2*N) ×ˢ range N,p.1+p.2∈Icc 0 (3*N):=by intro ⟨a,k⟩ hp;simp only [mem_product,mem_Icc,mem_range] at hp ⊢;omega
 rw [← Q1 y2,mul_sum]
 refine scong rfl λ n hn↦ ?_
 have ez : ∑ p∈(Icc 0 (2*N) ×ˢ range N).filter (λ p↦ p.1+p.2=n),
   eC (((p.1+p.2:ℕ):ℝ)*β) =
   (((range N).filter (λ k↦ k≤ n∧n - k≤ 2*N)).card:ℂ)*eC ((n:ℝ)*β):=by
  rw [scong rfl (λ p hp↦ by rw [(Qa.mp hp).2]),sum_const,nsmul_eq_mul]
  congr 1
  have y7 : ((Icc 0 (2*N) ×ˢ range N).filter (λ p↦ p.1+p.2=n)).card =
    ((range N).filter (λ k↦ k≤ n∧n - k≤ 2*N)).card:=by
   refine Finset.card_bij (λ p _↦ p.2) ?_ ?_ ?_
   ·
    intro ⟨a,k⟩ hp
    simp only [mem_filter,mem_product,mem_Icc,mem_range] at hp ⊢
    omega
   ·
    intro ⟨a₁,k₁⟩ h1 ⟨a₂,k₂⟩ h2 hk
    simp only [mem_filter] at h1 h2
    dsimp only at hk
    exact Prod.ext (by omega) hk
   ·
    intro k hk
    simp only [mem_filter,mem_range] at hk
    exact ⟨(n - k,k),Qa.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ZS _,hk.2.2⟩,
     QD.mpr hk.1⟩,by omega⟩,rfl⟩
  exact_mod_cast y7
 rw [ez,← mul_assoc]
 congr 1
 unfold triWeight
 rw [Qq (by omega)]
 push_cast;ring
lemma norm_sum_triWeight_eChar_le (N:ℕ) (hN : 1≤ N) (β:ℝ) :
  ‖∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖ ≤
   3*(N:ℝ)*min (1:ℝ) (if dI β=0 then 1 else 1/((N:ℝ)*dI β)^2):=by
 have h1 : ‖∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖≤ 3*(N:ℝ):=by
  rw [sum_triWeight_eChar N hN β,norm_mul,norm_mul,norm_div,norm_one,Complex.norm_natCast]
  have hb1 : ‖∑ a∈Icc 0 (2*N),eC ((a:ℝ)*β)‖≤ 3*(N:ℝ):=by
   calc _ ≤ ∑ _a∈Icc 0 (2*N),‖eC ((_:ℝ)*β)‖:=Qj _ _
     _ = (2*N+1:ℕ):=by simp [neC]
     _ ≤ 3*(N:ℝ):=by push_cast;linarith [show (1:ℝ)≤ N by exact_mod_cast hN]
  have hb2 : ‖∑ k∈range N,eC ((k:ℝ)*β)‖≤ (N:ℝ):=by
   calc _ ≤ ∑ _k∈range N,‖eC ((_:ℝ)*β)‖:=Qj _ _
     _ = (N:ℝ):=by simp [neC]
  calc (1/(N:ℝ))*‖∑ a∈Icc 0 (2*N),eC ((a:ℝ)*β)‖ *
        ‖∑ k∈range N,eC ((k:ℝ)*β)‖
      ≤ (1/(N:ℝ))*(3*(N:ℝ))*(N:ℝ):=by gcongr
    _ = 3*(N:ℝ):=by field_simp
 by_cases h0 : dI β=0
 · simp [h0,h1]
 ·
  rw [Qq h0]
  have a3 : 0< dI β:=Z5 (dI_nn β) (Ne.symm h0)
  have h2 : ‖∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖ ≤
    3*(N:ℝ)*(1/((N:ℝ)*dI β)^2):=by
   rw [sum_triWeight_eChar N hN β,norm_mul,norm_mul,norm_div,norm_one,Complex.norm_natCast]
   have k6 : ∑ a∈Icc 0 (2*N),eC ((a:ℝ)*β) =
     ∑ k∈range (2*N+1),eC (((0:ℤ)+(k:ℤ):ℤ)*β):=by
    refine scong ?_ λ k _↦ by simp
    ext k;simp only [mem_Icc,mem_range];omega
   have hb1 : ‖∑ a∈Icc 0 (2*N),eC ((a:ℝ)*β)‖≤ 1/(2*dI β):=by rw [k6];exact norm_sum_eChar_range_le 0 (2*N+1) β a3
   have hb2 : ‖∑ k∈range N,eC ((k:ℝ)*β)‖≤ 1/(2*dI β):=by simpa using norm_sum_eChar_range_le 0 N β a3
   calc (1/(N:ℝ))*‖∑ a∈Icc 0 (2*N),eC ((a:ℝ)*β)‖ *
         ‖∑ k∈range N,eC ((k:ℝ)*β)‖
       ≤ (1/(N:ℝ))*(1/(2*dI β))*(1/(2*dI β)):=by gcongr
     _ = (1/4)*((N:ℝ)*(1/((N:ℝ)*dI β)^2)):=by
         have sx : (N:ℝ)≠0:=by positivity
         have f45 : dI β≠0:=a3.ne'
         field_simp;ring
     _ ≤ 3*(N:ℝ)*(1/((N:ℝ)*dI β)^2):=by
         have : (0:ℝ)≤ (N:ℝ)*(1/((N:ℝ)*dI β)^2):=by positivity
         linarith
  rw [mul_min_of_nonneg _ _ (by positivity)]
  exact le_min (by linarith) h2
noncomputable def nHT (D N:ℕ) (α:ℝ):ℂ:=
 ∑ n∈Icc 0 (3*N),((triWeight N n*sN D n:ℝ):ℂ)*eC ((n:ℝ)*α)
lemma abs_triWeight_sub_le (N m n:ℕ) (hN : 1≤ N) (hmn : m≤ n) :
  |triWeight N m - triWeight N n| ≤ ((n - m:ℕ):ℝ)/(N:ℝ):=by
 have a4 : (0:ℝ)< N:=by positivity
 unfold triWeight
 rw [Qq (by omega),Qq (by omega),← sub_div,abs_div,Qg a4]
 refine dldr ?_ a4.le
 set A:=(range N).filter (λ k↦ k≤ m∧m - k≤ 2*N)
 set B:=(range N).filter (λ k↦ k≤ n∧n - k≤ 2*N)
 have fv : (A \ B).card≤ n - m:=by
  have a2 : A \ B⊆Ico (m - 2*N) (n - 2*N):=by
   intro k hk
   obtain ⟨hA,dk⟩:=Xb.mp hk
   simp only [A,B,mem_filter,mem_range] at hA dk
   refine mem_Ico.mpr ⟨by omega,?_⟩
   by_contra k9;push Not at k9
   exact dk ⟨hA.1,by omega,by omega⟩
  exact (Qu a2).trans (by simp;omega)
 have hBA : (B \ A).card≤ n - m:=by
  have a2 : B \ A⊆Ioc m n:=by
   intro k hk
   obtain ⟨hB,ty⟩:=Xb.mp hk
   simp only [A,B,mem_filter,mem_range] at hB ty
   refine mem_Ioc.mpr ⟨?_,hB.2.1⟩
   by_contra b4;push Not at b4
   exact ty ⟨hB.1,b4,by omega⟩
  exact (Qu a2).trans (by simp)
 have h1 : (A.card:ℝ) - (B.card:ℝ)≤ ((n - m:ℕ):ℝ):=by
  have p3 : A.card≤ B.card+(A \ B).card:=by
   have:=X8 A B
   have:=Qu (XR (s₁:=A) (s₂:=B))
   omega
  have : A.card≤ B.card+(n - m):=p3.trans (Zq fv _)
  have hR : (A.card:ℝ)≤ (B.card:ℝ)+((n - m:ℕ):ℝ):=by exact_mod_cast this
  linarith
 have h2 : (B.card:ℝ) - (A.card:ℝ)≤ ((n - m:ℕ):ℝ):=by
  have p3 : B.card≤ A.card+(B \ A).card:=by
   have:=X8 B A
   have:=Qu (XR (s₁:=B) (s₂:=A))
   omega
  have : B.card≤ A.card+(n - m):=p3.trans (Zq hBA _)
  have hR : (B.card:ℝ)≤ (A.card:ℝ)+((n - m:ℕ):ℝ):=by exact_mod_cast this
  linarith
 exact W2.mpr ⟨by linarith,h1⟩
lemma norm_sum_triWeight_dvd_sub_div_le (N d:ℕ) (hN : 1≤ N) (hd : 1≤ d) (β:ℝ) :
  ‖(∑ n∈(Icc 0 (3*N)).filter (λ n↦ d ∣ n),(triWeight N n:ℂ)*eC ((n:ℝ)*β)) -
   (1/(d:ℂ))*∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖ ≤
   12+30*(N:ℝ) * |β| + 10*(d:ℝ) * |β| := by
 set S_d:=(Icc 0 (3*N)).filter (λ n↦ d ∣ n)
 by_cases hdN : N< d
 ·
  have a69 : S_d.card≤ 4:=by
   have a2 : S_d⊆(range 4).image (λ k↦ d*k):=by
    intro m hm
    obtain ⟨k,rfl⟩:=(Qa.mp hm).2
    have hm2:=(mem_Icc.mp (Qa.mp hm).1).2
    refine QE.mpr ⟨k,QD.mpr ?_,rfl⟩
    nlinarith
   exact (Qu a2).trans (Xm.trans (by simp))
  have h1 : ‖∑ n∈S_d,(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖≤ 4:=by
   calc _ ≤ ∑ n∈S_d,‖(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖:=Qj _ _
     _ ≤ ∑ _n∈S_d,(1:ℝ):=by
         refine sls λ n _↦ ?_
         rw [norm_mul,norm_real,Real.norm_eq_abs,Qk (triWeight_nonneg N n),
           neC,mul_one]
         exact triWeight_le_one N n
     _ = (S_d.card:ℝ):=by simp
     _ ≤ 4:=by exact_mod_cast a69
  have h2 : ‖(1/(d:ℂ))*∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖≤ 4:=by
   rw [norm_mul,norm_div,norm_one,Complex.norm_natCast]
   have f2 : ‖∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖≤ 3*(N:ℝ)+1:=by
    calc _ ≤ ∑ n∈Icc 0 (3*N),‖(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖:=Qj _ _
      _ ≤ ∑ _n∈Icc 0 (3*N),(1:ℝ):=by
          refine sls λ n _↦ ?_
          rw [norm_mul,norm_real,Real.norm_eq_abs,Qk (triWeight_nonneg N n),
            neC,mul_one]
          exact triWeight_le_one N n
      _ = (3*N+1:ℕ):=by simp
      _ = 3*(N:ℝ)+1:=by push_cast;ring
   calc (1/(d:ℝ))*‖∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖
       ≤ (1/(d:ℝ))*(3*(N:ℝ)+1):=mlml f2 (by positivity)
     _ ≤ 4:=by
         rw [Wz,div_le_iff₀ (by positivity)]
         have : (N:ℝ)+1≤ d:=by exact_mod_cast hdN
         linarith [show (1:ℝ)≤ N by exact_mod_cast hN]
  have a2 : ‖(∑ n∈S_d,(triWeight N n:ℂ)*eC ((n:ℝ)*β)) -
    (1/(d:ℂ))*∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖≤ 8 :=
   (XB _ _).trans (by linarith)
  have c39 : (0:ℝ)≤ 30*(N:ℝ) * |β| + 10*(d:ℝ) * |β| := by positivity
  linarith
 push Not at hdN
 set B:=S_d.biUnion (λ m↦ Ico m (m+d))
 have t5 : (S_d : Set ℕ).PairwiseDisjoint (λ m↦ Ico m (m+d)):=by
  intro m₁ nh m₂ ng a6
  dsimp only [Function.onFun]
  rw [Zl]
  intro x n4 q7
  have h1:=mem_Ico.mp n4;have h2:=mem_Ico.mp q7
  obtain ⟨k₁,rfl⟩:=(Qa.mp nh).2
  obtain ⟨k₂,rfl⟩:=(Qa.mp ng).2
  have hk : k₁≠k₂:=fun h=>a6 (by rw [h])
  rcases Xj hk with b3 | r5 <;> nlinarith
 have ta : Icc 0 (3*N)⊆B:=by
  intro n hn
  have hn':=mem_Icc.mp hn
  set m:=d*(n/d)
  have i3 : m≤ n:=QZ n d
  have ag : n< m+d:=by
   have:=ZF n d;have:=Zx n hd;omega
  exact mem_biUnion.mpr ⟨m,Qa.mpr ⟨mem_Icc.mpr ⟨ZS _,by omega⟩,Q2 d _⟩,
   mem_Ico.mpr ⟨i3,ag⟩⟩
 have ft : (B \ Icc 0 (3*N)).card≤ d:=by
  have a2 : B \ Icc 0 (3*N)⊆Ioc (3*N) (3*N+d):=by
   intro n hn
   obtain ⟨hB,jp⟩:=Xb.mp hn
   obtain ⟨m,hm,ab⟩:=mem_biUnion.mp hB
   have eu:=mem_Icc.mp (Qa.mp hm).1
   have c98:=mem_Ico.mp ab
   refine mem_Ioc.mpr ⟨?_,by omega⟩
   by_contra b4;push Not at b4
   exact jp (mem_Icc.mpr ⟨ZS _,b4⟩)
  exact (Qu a2).trans (by simp)
 have fl : (S_d.card:ℝ)*(d:ℝ)≤ 3*(N:ℝ)+(d:ℝ):=by
  have a2 : S_d⊆(range (3*N/d+1)).image (λ k↦ d*k):=by
   intro m hm
   obtain ⟨k,rfl⟩:=(Qa.mp hm).2
   have hm2:=(mem_Icc.mp (Qa.mp hm).1).2
   refine QE.mpr ⟨k,QD.mpr ?_,rfl⟩
   have : k≤ 3*N/d:=(Qy k hd) ▸ Zk hm2
   omega
  have hc : S_d.card≤ 3*N/d+1 :=
   (Qu a2).trans (Xm.trans (by simp))
  have p3 : S_d.card*d≤ 3*N+d:=by
   calc S_d.card*d≤ (3*N/d+1)*d:=Qm d hc
     _ = d*(3*N/d)+d:=by ring
     _ ≤ 3*N+d:=Q7 (QZ (3*N) d) d
  exact_mod_cast p3
 have u8 : ‖(d:ℂ)*(∑ m∈S_d,(triWeight N m:ℂ)*eC ((m:ℝ)*β)) -
   ∑ n∈B,(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖ ≤
   (S_d.card:ℝ)*(d:ℝ)*((d:ℝ)/(N:ℝ)+2*pi*(d:ℝ) * |β|):=by
  rw [sum_biUnion t5,mul_sum,← Q9]
  calc _ ≤ ∑ m∈S_d,‖(d:ℂ)*((triWeight N m:ℂ)*eC ((m:ℝ)*β)) -
        ∑ n∈Ico m (m+d),(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖:=Qj _ _
    _ ≤ ∑ _m∈S_d,(d:ℝ)*((d:ℝ)/(N:ℝ)+2*pi*(d:ℝ) * |β|):=by
        refine sls λ m _↦ ?_
        have e5 : (Ico m (m+d)).card=d:=by simp
        have ic : (d:ℂ)*((triWeight N m:ℂ)*eC ((m:ℝ)*β)) =
            ∑ _n∈Ico m (m+d),(triWeight N m:ℂ)*eC ((m:ℝ)*β):=by
          rw [sum_const,e5,nsmul_eq_mul]
        rw [ic,← Q9]
        calc _ ≤ ∑ n∈Ico m (m+d),
              ‖(triWeight N m:ℂ)*eC ((m:ℝ)*β) - (triWeight N n:ℂ)*eC ((n:ℝ)*β)‖ :=
              Qj _ _
          _ ≤ ∑ _n∈Ico m (m+d),((d:ℝ)/(N:ℝ)+2*pi*(d:ℝ) * |β|):=by
              refine sls λ n hn↦ ?_
              have hmn : m≤ n:=(mem_Ico.mp hn).1
              have b3 : n< m+d:=(mem_Ico.mp hn).2
              have d0 : (triWeight N m:ℂ)*eC ((m:ℝ)*β) -
                  (triWeight N n:ℂ)*eC ((n:ℝ)*β) =
                  ((triWeight N m - triWeight N n:ℝ):ℂ)*eC ((m:ℝ)*β) +
                  (triWeight N n:ℂ)*(eC ((m:ℝ)*β) - eC ((n:ℝ)*β)):=by
                push_cast;ring
              rw [d0]
              refine (XC _ _).trans (ala ?_ ?_)
              ·
                rw [norm_mul,norm_real,Real.norm_eq_abs,neC,mul_one]
                refine (abs_triWeight_sub_le N m n hN hmn).trans ?_
                exact dldr (by exact_mod_cast (show n - m≤ d by omega)) (by positivity)
              ·
                rw [norm_mul,norm_real,Real.norm_eq_abs,Qk (triWeight_nonneg N n)]
                calc triWeight N n*‖eC ((m:ℝ)*β) - eC ((n:ℝ)*β)‖
                    ≤ 1*(2*pi * |(m:ℝ)*β - (n:ℝ)*β|) :=
                      mlm (triWeight_le_one N n) (norm_eChar_sub_eChar_le _ _) (nrmnn _) (by norm_num)
                  _ = 2*pi * |(m:ℝ) - n| * |β| := by rw [one_mul,← sub_mul,abs_mul];ring
                  _ ≤ 2*pi*(d:ℝ) * |β| := by
                      have f38 : (m:ℝ)≤ n:=by exact_mod_cast hmn
                      have f40 : (n:ℝ)< (m:ℝ)+d:=by exact_mod_cast b3
                      have j4 : |(m:ℝ) - n| ≤ d:=by
                        rw [We,Qk (by linarith)]
                        linarith
                      gcongr
          _ = (d:ℝ)*((d:ℝ)/(N:ℝ)+2*pi*(d:ℝ) * |β|):=by rw [sum_const,e5,nsmul_eq_mul]
    _ = (S_d.card:ℝ)*(d:ℝ)*((d:ℝ)/(N:ℝ)+2*pi*(d:ℝ) * |β|):=by rw [sum_const,nsmul_eq_mul];ring
 have dy : ‖(∑ n∈B,(triWeight N n:ℂ)*eC ((n:ℝ)*β)) -
   ∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖≤ (d:ℝ):=by
  rw [← sum_sdiff ta,add_sub_cancel_right]
  calc _ ≤ ∑ n∈B \ Icc 0 (3*N),‖(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖ :=
        Qj _ _
    _ ≤ ∑ _n∈B \ Icc 0 (3*N),(1:ℝ):=by
        refine sls λ n _↦ ?_
        rw [norm_mul,norm_real,Real.norm_eq_abs,Qk (triWeight_nonneg N n),
          neC,mul_one]
        exact triWeight_le_one N n
    _ = (B \ Icc 0 (3*N)).card:=by simp
    _ ≤ (d:ℝ):=by exact_mod_cast ft
 have e9 : ‖(d:ℂ)*((∑ n∈S_d,(triWeight N n:ℂ)*eC ((n:ℝ)*β)) -
   (1/(d:ℂ))*∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β))‖ ≤
   (d:ℝ)*(12+30*(N:ℝ) * |β| + 10*(d:ℝ) * |β|):=by
  have hdC : (d:ℂ)≠0:=by exact_mod_cast (by omega : d≠0)
  have c3 : (d:ℂ)*((∑ n∈S_d,(triWeight N n:ℂ)*eC ((n:ℝ)*β)) -
    (1/(d:ℂ))*∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β)) =
    ((d:ℂ)*(∑ m∈S_d,(triWeight N m:ℂ)*eC ((m:ℝ)*β)) -
     ∑ n∈B,(triWeight N n:ℂ)*eC ((n:ℝ)*β)) +
    ((∑ n∈B,(triWeight N n:ℂ)*eC ((n:ℝ)*β)) -
     ∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β)):=by
   rw [Xe,← mul_assoc,QI hdC,one_mul]
   ring
  rw [c3]
  refine (XC _ _).trans ((ala u8 dy).trans ?_)
  have a03 : pi< 3.2:=Z4 XV (by norm_num)
  have oh : (0:ℝ)< N:=by positivity
  have f46 : (d:ℝ)/(N:ℝ)≤ 1:=(Q5 oh).mpr (by exact_mod_cast hdN)
  have h1 : (S_d.card:ℝ)*(d:ℝ)*((d:ℝ)/(N:ℝ)+2*pi*(d:ℝ) * |β|) ≤
    (3*(N:ℝ)+(d:ℝ))*((d:ℝ)/(N:ℝ)+2*pi*(d:ℝ) * |β|) :=
   mlmr fl (by positivity)
  have h2 : (3*(N:ℝ)+(d:ℝ))*((d:ℝ)/(N:ℝ))=3*(d:ℝ)+(d:ℝ)*((d:ℝ)/(N:ℝ)):=by field_simp
  have h3 : (3*(N:ℝ)+(d:ℝ))*(2*pi*(d:ℝ) * |β|) =
    (d:ℝ)*(6*pi*(N:ℝ) * |β| + 2*pi*(d:ℝ) * |β|):=by ring
  have h4 : 6*pi*(N:ℝ) * |β| ≤ 30*(N:ℝ) * |β| := by nlinarith [mnn oh.le (ann β)]
  have h5 : 2*pi*(d:ℝ) * |β| ≤ 10*(d:ℝ) * |β| := by nlinarith [mnn (show (0:ℝ)≤ (d:ℝ) by positivity) (ann β)]
  nlinarith
 rw [norm_mul,Complex.norm_natCast] at e9
 exact Z6 e9 (by positivity)
lemma norm_nuHatTri_le_of_rat (D N q:ℕ) (a:ℤ) (β:ℝ)
  (hD : 1≤ D) (hN : 1≤ N) (hq : 1≤ q) (c8 : Int.gcd a q=1)
  (hβ : (D:ℝ)^2 * |β| ≤ 1/(4*(q:ℝ))) :
  ‖nHT D N ((a:ℝ)/q+β)‖ ≤
   3*(N:ℝ)*(sG D * |sS D q|) *
    min (1:ℝ) (if dI β=0 then 1 else 1/((N:ℝ)*dI β)^2) +
   sG D*(D:ℝ)^2*(4*(q:ℝ)+12+30*(N:ℝ) * |β| + 10*(D:ℝ)^2 * |β|):=by
 have j2 : 0< sG D:=sG_pos D hD
 suffices f9 : ‖nHT D N ((a:ℝ)/q+β) -
   ((sG D*sS D q:ℝ):ℂ) *
    ∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖ ≤
   sG D*(D:ℝ)^2*(4*(q:ℝ)+12+30*(N:ℝ) * |β| + 10*(D:ℝ)^2 * |β|) by
  have f6:=XC
   (nHT D N ((a:ℝ)/q+β) - ((sG D*sS D q:ℝ):ℂ) *
    ∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β))
   (((sG D*sS D q:ℝ):ℂ) *
    ∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β))
  rw [sub_add_cancel] at f6
  refine f6.trans ?_
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_mul,Qg j2]
  have rc:=norm_sum_triWeight_eChar_le N hN β
  have b1 : sG D * |sS D q| *
    ‖∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β)‖ ≤
    3*(N:ℝ)*(sG D * |sS D q|) *
      min (1:ℝ) (if dI β=0 then 1 else 1/((N:ℝ)*dI β)^2):=by
   have:=mlml rc (mnn j2.le (ann (sS D q)))
   linarith
  linarith
 have g7 : nHT D N ((a:ℝ)/q+β) -
   ((sG D*sS D q:ℝ):ℂ) *
    ∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β) =
   (sG D:ℂ)*∑ u∈Icc 1 D,∑ v∈Icc 1 D,
    ((sL D u*sL D v:ℝ):ℂ) *
    ((∑ n∈(Icc 0 (3*N)).filter (λ n↦ Nat.lcm u v ∣ n),
       (triWeight N n:ℂ)*eC ((n:ℝ)*((a:ℝ)/q+β))) -
     (if q ∣ Nat.lcm u v then (1/(Nat.lcm u v:ℂ)) *
       ∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β) else 0)):=by
  have h1 : nHT D N ((a:ℝ)/q+β) =
    (sG D:ℂ)*∑ u∈Icc 1 D,∑ v∈Icc 1 D,
      ((sL D u*sL D v:ℝ):ℂ) *
      ∑ n∈(Icc 0 (3*N)).filter (λ n↦ Nat.lcm u v ∣ n),
       (triWeight N n:ℂ)*eC ((n:ℝ)*((a:ℝ)/q+β)):=by
   unfold nHT
   have g5 : ∀ n∈Icc 0 (3*N),
      ((triWeight N n*sN D n:ℝ):ℂ)*eC ((n:ℝ)*((a:ℝ)/q+β)) =
      (sG D:ℂ)*∑ u∈Icc 1 D,∑ v∈Icc 1 D,
       ((sL D u*sL D v:ℝ):ℂ) *
        (if Nat.lcm u v ∣ n then (triWeight N n:ℂ)*eC ((n:ℝ)*((a:ℝ)/q+β)) else 0):=by
    intro n _
    rw [sN_exp]
    have hsw : triWeight N n*(sG D*∑ a∈Icc 1 D,∑ b∈Icc 1 D,
        if Nat.lcm a b ∣ n then sL D a*sL D b else 0) =
       sG D*(triWeight N n*∑ a∈Icc 1 D,∑ b∈Icc 1 D,
        if Nat.lcm a b ∣ n then sL D a*sL D b else 0):=by ring
    rw [hsw,ofReal_mul,ofReal_mul,mul_assoc]
    congr 1
    rw [ofReal_sum,mul_sum,sum_mul]
    refine scong rfl λ u _↦ ?_
    rw [ofReal_sum,mul_sum,sum_mul]
    refine scong rfl λ v _↦ ?_
    split_ifs <;> push_cast <;> ring
   rw [scong rfl g5,← mul_sum]
   congr 1
   rw [sum_comm]
   refine scong rfl λ u _↦ ?_
   rw [sum_comm]
   refine scong rfl λ v _↦ ?_
   rw [← mul_sum,sum_filter]
  have h2 : ((sG D*sS D q:ℝ):ℂ) *
    ∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β) =
    (sG D:ℂ)*∑ u∈Icc 1 D,∑ v∈Icc 1 D,
      ((sL D u*sL D v:ℝ):ℂ) *
      (if q ∣ Nat.lcm u v then (1/(Nat.lcm u v:ℂ)) *
       ∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β) else 0):=by
   unfold sS
   rw [ofReal_mul,mul_assoc]
   congr 1
   rw [ofReal_sum,sum_mul]
   refine scong rfl λ u _↦ ?_
   rw [ofReal_sum,sum_mul]
   refine scong rfl λ v _↦ ?_
   split_ifs <;> push_cast <;> ring
  rw [h1,h2,← Xe]
  congr 1
  rw [← Q9]
  refine scong rfl λ u _↦ ?_
  rw [← Q9]
  refine scong rfl λ v _↦ (Xe _ _ _).symm
 rw [g7,norm_mul,norm_real,Real.norm_eq_abs,Qg j2,mul_assoc]
 refine mlml ?_ j2.le
 have c0 : ∀ u∈Icc 1 D,∀ v∈Icc 1 D,
   ‖((sL D u*sL D v:ℝ):ℂ) *
    ((∑ n∈(Icc 0 (3*N)).filter (λ n↦ Nat.lcm u v ∣ n),
       (triWeight N n:ℂ)*eC ((n:ℝ)*((a:ℝ)/q+β))) -
     (if q ∣ Nat.lcm u v then (1/(Nat.lcm u v:ℂ)) *
       ∑ n∈Icc 0 (3*N),(triWeight N n:ℂ)*eC ((n:ℝ)*β) else 0))‖ ≤
   4*(q:ℝ)+12+30*(N:ℝ) * |β| + 10*(D:ℝ)^2 * |β| := by
  intro u hu v hv
  set d:=Nat.lcm u v
  have yx:=(mem_Icc.mp hu).1
  have tn:=(mem_Icc.mp hv).1
  have yv:=(mem_Icc.mp hu).2
  have yr:=(mem_Icc.mp hv).2
  have a3 : 1≤ d:=Qf (Zv (by omega) (by omega))
  have kf : d≤ D*D :=
   (Qc (QG yx tn) (XE u v)).trans (XN yv yr)
  have fd : (d:ℝ)≤ (D:ℝ)^2:=by rw [sq];exact_mod_cast kf
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_mul]
  have b8 : |sL D u| * |sL D v| ≤ 1:=by
   have h1:=asL_le1 D u hD
   have h2:=asL_le1 D v hD
   nlinarith [ann (sL D u),ann (sL D v)]
  refine (mlmr b8 (nrmnn _)).trans ?_
  rw [one_mul]
  by_cases v2 : q ∣ d
  ·
   rw [Q0 v2]
   have en : ∀ n∈(Icc 0 (3*N)).filter (λ n↦ d ∣ n),
      (triWeight N n:ℂ)*eC ((n:ℝ)*((a:ℝ)/q+β)) =
      (triWeight N n:ℂ)*eC ((n:ℝ)*β):=by
    intro n hn
    obtain ⟨k,rfl⟩:=v2.trans (Qa.mp hn).2
    congr 1
    have c3 : ((q*k:ℕ):ℝ)*((a:ℝ)/q+β)=((q*k:ℕ):ℝ)*β+((k*a:ℤ):ℝ):=by push_cast;field_simp;ring
    rw [c3,eCai]
   rw [scong rfl en]
   refine (norm_sum_triWeight_dvd_sub_div_le N d hN a3 β).trans ?_
   have : 10*(d:ℝ) * |β| ≤ 10*(D:ℝ)^2 * |β| := by gcongr
   have tv : (0:ℝ)≤ 4*(q:ℝ):=by positivity
   linarith
  ·
   rw [Qq v2,sub_zero]
   have ny : (d:ℝ) * |β| ≤ 1/(4*(q:ℝ)) :=
    (mlmr fd (ann β)).trans hβ
   have ar : 3/(4*(q:ℝ))≤ dI ((d:ℝ)*((a:ℝ)/q+β)) :=
    distInt_mul_rat_add_ge d q a β hq c8 v2 ny
   have g8 : 0< dI ((d:ℝ)*((a:ℝ)/q+β)):=Qd (by positivity) ar
   have pv : ∑ n∈(Icc 0 (3*N)).filter (λ n↦ d ∣ n),
      (triWeight N n:ℂ)*eC ((n:ℝ)*((a:ℝ)/q+β)) =
      (1/(N:ℂ))*∑ r∈range N,
       ∑ n∈(Icc r (r+2*N)).filter (λ n↦ d ∣ n),
        eC ((n:ℝ)*((a:ℝ)/q+β)):=by
    have ux : ∀ n∈(Icc 0 (3*N)).filter (λ n↦ d ∣ n),
       (triWeight N n:ℂ)*eC ((n:ℝ)*((a:ℝ)/q+β)) =
       (1/(N:ℂ))*∑ r∈range N,
        if r≤ n∧n≤ r+2*N then eC ((n:ℝ)*((a:ℝ)/q+β)) else 0:=by
      intro n _
      unfold triWeight
      rw [Qq (by omega),← sum_filter,sum_const,nsmul_eq_mul]
      have fa : (range N).filter (λ r↦ r≤ n∧n≤ r+2*N) =
        (range N).filter (λ k↦ k≤ n∧n - k≤ 2*N):=by
       ext k;simp only [mem_filter,mem_range];omega
      rw [fa];push_cast;ring
    rw [scong rfl ux,← mul_sum,sum_comm]
    congr 1
    refine scong rfl λ r hr↦ ?_
    have hrN:=QD.mp hr
    rw [← sum_filter]
    refine scong ?_ λ _ _↦ rfl
    ext n;simp only [mem_filter,mem_Icc];omega
   rw [pv,norm_mul,norm_div,norm_one,Complex.norm_natCast]
   have ru : ∀ r∈range N,
      ‖∑ n∈(Icc r (r+2*N)).filter (λ n↦ d ∣ n),
       eC ((n:ℝ)*((a:ℝ)/q+β))‖≤ (q:ℝ):=by
    intro r _
    refine (norm_sum_Icc_dvd_eChar_le r (r+2*N) d a3 ((a:ℝ)/q+β) g8).trans ?_
    calc 1/(2*dI ((d:ℝ)*((a:ℝ)/q+β)))
        ≤ 1/(2*(3/(4*(q:ℝ)))) :=
          odle (by positivity) (by linarith)
      _ = 2/3*(q:ℝ):=by field_simp;ring
      _ ≤ (q:ℝ):=by linarith
   calc (1/(N:ℝ))*‖∑ r∈range N,_‖
       ≤ (1/(N:ℝ))*∑ r∈range N,‖_‖:=mlml (Qj _ _) (by positivity)
     _ ≤ (1/(N:ℝ))*∑ _r∈range N,(q:ℝ) :=
         mlml (sls ru) (by positivity)
     _ = (q:ℝ):=by rw [sum_const,card_range,nsmul_eq_mul];field_simp
     _ ≤ 4*(q:ℝ)+12+30*(N:ℝ) * |β| + 10*(D:ℝ)^2 * |β| := by
         have : (0:ℝ)≤ 30*(N:ℝ) * |β| + 10*(D:ℝ)^2 * |β| := by positivity
         linarith
 calc ‖∑ u∈Icc 1 D,∑ v∈Icc 1 D,_‖
     ≤ ∑ u∈Icc 1 D,‖∑ v∈Icc 1 D,_‖:=Qj _ _
   _ ≤ ∑ u∈Icc 1 D,∑ v∈Icc 1 D,‖_‖:=sls λ _ _↦ Qj _ _
   _ ≤ ∑ _u∈Icc 1 D,∑ _v∈Icc 1 D,
         (4*(q:ℝ)+12+30*(N:ℝ) * |β| + 10*(D:ℝ)^2 * |β|) :=
       sls λ u hu↦ sls λ v hv↦ c0 u hu v hv
   _ = (D:ℝ)^2*(4*(q:ℝ)+12+30*(N:ℝ) * |β| + 10*(D:ℝ)^2 * |β|):=by simp [sum_const,Nat.card_Icc];ring
lemma selbergG_le_mertens (D:ℕ) (hD : 2≤ D) : sG D≤ exp 11*log D:=by
 unfold sG
 let P_D:=(Icc 1 D).filter Nat.Prime
 have w1 : ∑ r∈(Icc 1 D).filter Squarefree,(1:ℝ)/r.totient ≤
   ∏ p∈P_D,∑ e∈range 2,(1:ℝ)/(p^e).totient:=by
  refine sum_le_euler_prod P_D (λ p hp↦ (Qa.mp hp).2) 1
   (λ m↦ (1:ℝ)/m.totient) (λ _↦ by positivity) (by simp) ?_
   ((Icc 1 D).filter Squarefree) ?_
  · intro a b c8;rw [ZE c8];push_cast;ring_nf;exact le_rfl
  ·
   intro r hr
   have gk:=mem_Icc.mp (Qa.mp hr).1
   have dg:=(Qa.mp hr).2
   refine ⟨gk.1,?_,?_⟩
   ·
    intro p hp
    have a9:=Nat.prime_of_mem_primeFactors hp
    have b4:=(Qc gk.1 (Nat.dvd_of_mem_primeFactors hp)).trans gk.2
    exact Qa.mpr ⟨mem_Icc.mpr ⟨a9.pos,b4⟩,a9⟩
   ·
    intro p hp
    have a9:=(Qa.mp hp).2
    by_contra r5;push Not at r5
    have cp : 2≤ r.factorization p:=by omega
    have gq : p*p ∣ r:=by rw [← sq];exact (a9.pow_dvd_iff_le_factorization (by omega)).mpr cp
    exact a9.ne_one (Nat.isUnit_iff.mp (dg p gq))
 have j3 : ∏ p∈P_D,∑ e∈range 2,(1:ℝ)/(p^e).totient =
   ∏ p∈P_D,(1 - (1:ℝ)/p)⁻¹:=by
  refine pcong rfl λ p hp↦ ?_
  have a9:=(Qa.mp hp).2
  have o4 : (1:ℝ)< p:=by exact_mod_cast a9.one_lt
  rw [Xc,Finset.sum_range_one,pow_zero,pow_one,
   Nat.totient_one,Nat.totient_prime a9]
  have a2 : ((p - 1:ℕ):ℝ)=(p:ℝ) - 1:=by
   have h1 : 1≤ p:=a9.pos
   exact_mod_cast ZI (R:=ℝ) h1
  rw [a2]
  have c89 : (p:ℝ)≠0:=by positivity
  have b56 : (p:ℝ) - 1≠0:=by linarith
  field_simp;ring
 calc ∑ r∈(Icc 1 D).filter Squarefree,(1:ℝ)/r.totient
     ≤ ∏ p∈P_D,∑ e∈range 2,(1:ℝ)/(p^e).totient:=w1
   _ = ∏ p∈(Icc 1 D).filter Nat.Prime,(1 - (1:ℝ)/p)⁻¹:=j3
   _ ≤ exp 11*log D:=mert_le D hD
lemma rlog_rp {x ε : ℝ} (hx : 1≤ x) (hε : 0< ε) :
  log x≤ x^ε/ε:=by
 have kz : 0< x:=by linarith
 have h1 : log (x^ε)≤ x^ε - 1:=ZJ (rppos kz ε)
 rw [Real.log_rpow kz] at h1
 rw [le_div_iff₀ hε]
 linarith
lemma fejerK_add_int (M:ℕ) (t:ℝ) (k:ℤ) : fK M (t+k)=fK M t:=by
 unfold fK
 have f2 : ∑ j∈range M,eC ((j:ℝ)*(t+k)) =
   ∑ j∈range M,eC ((j:ℝ)*t):=by
  refine scong rfl λ j _↦ ?_
  rw [mul_add,show (j:ℝ)*(k:ℝ)=(((j:ℤ)*k:ℤ):ℝ) by push_cast;ring,eCai]
 rw [f2]
noncomputable def wQ (Q n:ℕ):ℝ:=
 ∑ q∈(Icc 1 Q).filter (λ q↦ Squarefree q∧q ∣ n),
  (q:ℝ)*(3:ℝ)^q.primeFactors.card/(q.totient:ℝ)
lemma wQ_nonneg (Q n:ℕ) : 0≤ wQ Q n :=
 snn λ _ _↦ by positivity
lemma wQ_zero_le (Q:ℕ) : wQ Q 0≤ 5*(Q:ℝ)^2:=by
 unfold wQ
 calc ∑ q∈(Icc 1 Q).filter (λ q↦ Squarefree q∧q ∣ 0),
       (q:ℝ)*(3:ℝ)^q.primeFactors.card/(q.totient:ℝ)
     ≤ ∑ _q∈(Icc 1 Q).filter (λ q↦ Squarefree q∧q ∣ 0),5*(Q:ℝ):=by
       refine sls λ q hq↦ ?_
       have el:=mem_Icc.mp (Qa.mp hq).1
       have c83:=(Qa.mp hq).2.1
       have h5:=tpo_5 q c83
       have mn : (q:ℝ)≤ Q:=by exact_mod_cast el.2
       calc (q:ℝ)*(3:ℝ)^q.primeFactors.card/(q.totient:ℝ)
           = (q:ℝ)*((3:ℝ)^q.primeFactors.card/(q.totient:ℝ)):=by ring
         _ ≤ (Q:ℝ)*5:=mlm mn h5 (by positivity) (by positivity)
         _ = 5*(Q:ℝ):=by ring
   _ = (((Icc 1 Q).filter (λ q↦ Squarefree q∧q ∣ 0)).card:ℝ)*(5*(Q:ℝ)):=by rw [sum_const,nsmul_eq_mul]
   _ ≤ (Q:ℝ)*(5*(Q:ℝ)):=by
       have e5 : ((Icc 1 Q).filter (λ q↦ Squarefree q∧q ∣ 0)).card≤ Q:=by
         refine (Wo _ _).trans ?_
         simp
       exact mlmr (by exact_mod_cast e5) (by positivity)
   _ = 5*(Q:ℝ)^2:=by ring
lemma sum_wQ_pow_eight_le (Q L:ℕ) (hQ : 2≤ Q) :
  ∑ n∈Icc 1 L,(wQ Q n)^8≤ (L:ℝ)*(exp 11*log Q)^((7:ℝ)^8):=by
 set S_Q:=(Icc 1 Q).filter Squarefree
 set P_Q:=(Icc 1 Q).filter Nat.Prime
 set F_Q:=Fintype.piFinset (λ _ : Fin 8↦ S_Q)
 let g (q:ℕ):ℝ:= (q:ℝ)*(3:ℝ)^q.primeFactors.card/(q.totient:ℝ)
 have b79 : ∀ q,0≤ g q:=fun q=>by positivity
 have a33 : ∀ n∈Icc 1 L,
   (wQ Q n)^8=∑ f∈F_Q,if (Finset.univ : Finset (Fin 8)).lcm f ∣ n then ∏ i : Fin 8,g (f i) else 0:=by
  intro n _
  have hw : wQ Q n=∑ q∈S_Q,if q ∣ n then g q else 0:=by
   unfold wQ
   rw [← sum_filter]
   refine scong ?_ λ _ _↦ rfl
   ext q;simp only [S_Q,mem_filter];tauto
  rw [hw]
  calc (∑ q∈S_Q,if q ∣ n then g q else 0)^8
      = ∏ _i : Fin 8,∑ q∈S_Q,if q ∣ n then g q else 0:=by rw [Z7,Finset.card_univ,Fintype.card_fin]
    _ = ∑ f∈F_Q,∏ i : Fin 8,(if f i ∣ n then g (f i) else 0) :=
          Finset.prod_univ_sum (t:=fun _ : Fin 8=>S_Q) (f:=fun _ q=>if q ∣ n then g q else 0)
    _ = ∑ f∈F_Q,if (Finset.univ : Finset (Fin 8)).lcm f ∣ n then ∏ i : Fin 8,g (f i) else 0:=by
          refine scong rfl λ f _↦ ?_
          by_cases k5 : ∀ i : Fin 8,f i ∣ n
          ·
            have d11 : (Finset.univ : Finset (Fin 8)).lcm f ∣ n:=Finset.lcm_dvd λ i _↦ k5 i
            rw [Q0 d11]
            exact pcong rfl λ i _↦ Q0 (k5 i)
          ·
            have ae : ¬ (Finset.univ : Finset (Fin 8)).lcm f ∣ n:=fun h =>
              k5 λ i↦ (Finset.dvd_lcm (mem_univ i)).trans h
            rw [Qq ae]
            push Not at k5
            obtain ⟨i,hi⟩:=k5
            exact ZV (mem_univ i) (Qq hi)
 have gz : ∀ f∈F_Q,
   (Finset.univ : Finset (Fin 8)).lcm f=∏ p∈P_Q.filter (λ p↦ ∃ i : Fin 8,p ∣ f i),p:=by
  intro f hf
  have nw : ∀ i,f i∈S_Q:=fun i=>(Fintype.mem_piFinset.mp hf) i
  refine WJ ?_ ?_
  ·
   refine Finset.lcm_dvd λ i _↦ ?_
   have nt:=mem_Icc.mp (Qa.mp (nw i)).1
   have am:=(Qa.mp (nw i)).2
   rw [← Nat.prod_primeFactors_of_squarefree am]
   refine QC _ _ id ?_
   intro p hp
   have a9:=Nat.prime_of_mem_primeFactors hp
   have o2:=Nat.dvd_of_mem_primeFactors hp
   exact Qa.mpr ⟨Qa.mpr ⟨mem_Icc.mpr ⟨a9.pos,(Qc nt.1 o2).trans nt.2⟩,a9⟩,⟨i,o2⟩⟩
  ·
   refine nat_prod_dvd_of_coprime _ id _ ?_ ?_
   ·
    intro p hp r hr a6
    exact (ZK (Qa.mp (Qa.mp hp).1).2
     (Qa.mp (Qa.mp hr).1).2).mpr a6
   ·
    intro p hp
    obtain ⟨i,hpi⟩:=(Qa.mp hp).2
    exact hpi.trans (Finset.dvd_lcm (mem_univ i))
 have zf : ∑ n∈Icc 1 L,(wQ Q n)^8 ≤
   (L:ℝ)*∑ f∈F_Q,(1/(((Finset.univ : Finset (Fin 8)).lcm f:ℕ):ℝ))*∏ i : Fin 8,g (f i):=by
  rw [scong rfl a33,sum_comm,mul_sum]
  refine sls λ f hf↦ ?_
  set m:=(Finset.univ : Finset (Fin 8)).lcm f
  have c9 : 0< m:=by
   rw [show m=∏ p∈P_Q.filter (λ p↦ ∃ i : Fin 8,p ∣ f i),p from gz f hf]
   exact Za λ p hp↦ (Qa.mp (Qa.mp hp).1).2.pos
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have e5 : ((Icc 1 L).filter (λ n↦ m ∣ n)).card≤ L/m:=by
   have a2 : (Icc 1 L).filter (λ n↦ m ∣ n)⊆(Icc 1 (L/m)).image (λ k↦ m*k):=by
    intro n hn
    have cu:=mem_Icc.mp (Qa.mp hn).1
    obtain ⟨k,rfl⟩:=(Qa.mp hn).2
    have r4 : 1≤ k:=Qf (λ h0↦ by simp [h0] at cu)
    have j0 : k≤ L/m:=(Qy k c9) ▸ Zk cu.2
    exact QE.mpr ⟨k,mem_Icc.mpr ⟨r4,j0⟩,rfl⟩
   exact (Qu a2).trans (Xm.trans (by simp))
  have a54 : (((Icc 1 L).filter (λ n↦ m ∣ n)).card:ℝ)≤ (L:ℝ)/(m:ℝ):=by
   calc (((Icc 1 L).filter (λ n↦ m ∣ n)).card:ℝ)≤ ((L/m:ℕ):ℝ):=by exact_mod_cast e5
     _ ≤ (L:ℝ)/(m:ℝ):=by
         rw [le_div_iff₀ (by positivity)]
         exact_mod_cast Wx L m
  calc (((Icc 1 L).filter (λ n↦ m ∣ n)).card:ℝ)*∏ i : Fin 8,g (f i)
      ≤ ((L:ℝ)/(m:ℝ))*∏ i : Fin 8,g (f i) :=
        mlmr a54 (pnnf λ _ _↦ b79 _)
    _ = (L:ℝ)*(1/(m:ℝ)*∏ i : Fin 8,g (f i)):=by ring
 let localTerm (p:ℕ) (I : Finset (Fin 8)):ℝ:=
  if I=∅ then 1 else (1/(p:ℝ))*(3*(p:ℝ)/((p:ℝ) - 1))^I.card
 have nl : ∀ p∈P_Q,∀ I : Finset (Fin 8),0≤ localTerm p I:=fun p hp I=>by
  have o4 : (1:ℝ)< p:=by exact_mod_cast (Qa.mp hp).2.one_lt
  unfold localTerm;split_ifs
  · norm_num
  ·
   have : (0:ℝ)< (p:ℝ) - 1:=by linarith
   positivity
 let Φ (f : Fin 8→ℕ) (p : P_Q) : Finset (Fin 8):=(Finset.univ : Finset (Fin 8)).filter (λ i↦ p.1 ∣ f i)
 have yn : Set.InjOn Φ (F_Q : Set (Fin 8→ℕ)):=by
  intro f₁ hf₁ f₂ hf₂ b9
  ext i
  have h1:=Fintype.mem_piFinset.mp hf₁ i
  have h2:=Fintype.mem_piFinset.mp hf₂ i
  have bn:=(Qa.mp h1).2
  have dz:=(Qa.mp h2).2
  have eo : (f₁ i).primeFactors=(f₂ i).primeFactors:=by
   ext p
   simp only [Nat.mem_primeFactors]
   constructor
   ·
    rintro ⟨hp,o2,_⟩
    have na : p∈P_Q:=Qa.mpr ⟨mem_Icc.mpr ⟨hp.pos,
     (Qc (mem_Icc.mp (Qa.mp h1).1).1 o2).trans (mem_Icc.mp (Qa.mp h1).1).2⟩,hp⟩
    have c4 : i∈Φ f₁ ⟨p,na⟩:=Qa.mpr ⟨mem_univ i,o2⟩
    rw [congrFun b9 ⟨p,na⟩] at c4
    exact ⟨hp,(Qa.mp c4).2,dz.ne_zero⟩
   ·
    rintro ⟨hp,o2,_⟩
    have na : p∈P_Q:=Qa.mpr ⟨mem_Icc.mpr ⟨hp.pos,
     (Qc (mem_Icc.mp (Qa.mp h2).1).1 o2).trans (mem_Icc.mp (Qa.mp h2).1).2⟩,hp⟩
    have c4 : i∈Φ f₂ ⟨p,na⟩:=Qa.mpr ⟨mem_univ i,o2⟩
    rw [← congrFun b9 ⟨p,na⟩] at c4
    exact ⟨hp,(Qa.mp c4).2,bn.ne_zero⟩
  rw [← Nat.prod_primeFactors_of_squarefree bn,← Nat.prod_primeFactors_of_squarefree dz,eo]
 have ym : ∀ f∈F_Q,
   (1/(((Finset.univ : Finset (Fin 8)).lcm f:ℕ):ℝ))*∏ i : Fin 8,g (f i) =
   ∏ p : P_Q,localTerm p.1 (Φ f p):=by
  intro f hf
  have nw : ∀ i,f i∈S_Q:=fun i=>Fintype.mem_piFinset.mp hf i
  have h1 : ∏ p : P_Q,localTerm p.1 (Φ f p) =
    (∏ p : P_Q,if Φ f p=∅ then (1:ℝ) else 1/(p.1:ℝ)) *
    (∏ p : P_Q,(3*(p.1:ℝ)/((p.1:ℝ) - 1))^(Φ f p).card):=by
   rw [← prod_mul_distrib]
   refine pcong rfl λ p _↦ ?_
   unfold localTerm
   by_cases ci : Φ f p=∅
   · simp [ci]
   · rw [Qq ci,Qq ci]
  have wh : ∏ p : P_Q,(if Φ f p=∅ then (1:ℝ) else 1/(p.1:ℝ)) =
    1/(((Finset.univ : Finset (Fin 8)).lcm f:ℕ):ℝ):=by
   rw [gz f hf,QR]
   have i5 : 1/(∏ p∈P_Q.filter (λ p↦ ∃ i : Fin 8,p ∣ f i),(p:ℝ)) =
     ∏ p∈P_Q,if (∃ i : Fin 8,p ∣ f i) then (1/(p:ℝ)) else 1:=by
    rw [Finset.prod_ite,prod_const_one,mul_one,prod_div_distrib,prod_const_one]
   rw [i5,← QX P_Q (λ p↦ if (∃ i : Fin 8,p ∣ f i) then (1/(p:ℝ)) else 1)]
   refine pcong rfl λ p _↦ ?_
   have v6 : Φ f p=∅↔¬ ∃ i : Fin 8,p.1 ∣ f i:=by simp [Φ,Finset.eq_empty_iff_forall_notMem]
   by_cases j1 : ∃ i : Fin 8,p.1 ∣ f i
   · rw [Q0 j1,Qq (mt v6.mp (not_not.mpr j1))]
   · rw [Qq j1,Q0 (v6.mpr j1)]
  have wr : ∏ p : P_Q,(3*(p.1:ℝ)/((p.1:ℝ) - 1))^(Φ f p).card =
    ∏ i : Fin 8,g (f i):=by
   have c1 : ∀ p : P_Q,(3*(p.1:ℝ)/((p.1:ℝ) - 1))^(Φ f p).card =
     ∏ i : Fin 8,if p.1 ∣ f i then 3*(p.1:ℝ)/((p.1:ℝ) - 1) else 1:=fun p=>by
    rw [Finset.prod_ite,prod_const_one,mul_one,Z7]
   rw [pcong rfl λ p _↦ c1 p,Finset.prod_comm]
   refine pcong rfl λ i _↦ ?_
   have nt:=mem_Icc.mp (Qa.mp (nw i)).1
   have am:=(Qa.mp (nw i)).2
   rw [QX P_Q (λ p↦ if p ∣ f i then 3*(p:ℝ)/((p:ℝ) - 1) else 1),
     Finset.prod_ite,prod_const_one,mul_one]
   have eo : P_Q.filter (λ p↦ p ∣ f i)=(f i).primeFactors:=by
    ext p;simp only [P_Q,mem_filter,mem_Icc,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨_,hp⟩,o2⟩;exact ⟨hp,o2,am.ne_zero⟩
    · rintro ⟨hp,o2,_⟩;exact ⟨⟨⟨hp.pos,(Qc nt.1 o2).trans nt.2⟩,hp⟩,o2⟩
   rw [eo]
   simp only [g]
   have hfi : (f i:ℝ)=∏ p∈(f i).primeFactors,(p:ℝ):=by rw [← QR,Nat.prod_primeFactors_of_squarefree am]
   rw [squarefree_totient_eq_prod am,hfi,prod_div_distrib,prod_mul_distrib,Z7]
   ring
  rw [h1,wh,wr]
 have w1 : ∑ f∈F_Q,(1/(((Finset.univ : Finset (Fin 8)).lcm f:ℕ):ℝ))*∏ i : Fin 8,g (f i) ≤
   ∏ p∈P_Q,∑ I : Finset (Fin 8),localTerm p I:=by
  rw [scong rfl ym]
  have d13 : ∑ f∈F_Q,∏ p : P_Q,localTerm p.1 (Φ f p) =
    ∑ ψ∈F_Q.image Φ,∏ p : P_Q,localTerm p.1 (ψ p) :=
   (Zf (f:=fun ψ : P_Q→Finset (Fin 8)=>∏ p : P_Q,localTerm p.1 (ψ p))
    (λ a ha b hb h↦ yn ha hb h)).symm
  rw [d13]
  have a2 : ∑ ψ∈F_Q.image Φ,∏ p : P_Q,localTerm p.1 (ψ p) ≤
    ∑ ψ : P_Q→Finset (Fin 8),∏ p : P_Q,localTerm p.1 (ψ p) :=
   slss (subset_univ _) λ ψ _ _ ↦
    pnnf λ p _↦ nl p.1 p.2 (ψ p)
  refine a2.trans ?_
  rw [← Z9,QX P_Q (λ p↦ ∑ I : Finset (Fin 8),localTerm p I)]
 set E8:ℝ:= (7:ℝ)^8
 have oo : 0≤ E8:=by positivity
 have a19 : ∀ p∈P_Q,∑ I : Finset (Fin 8),localTerm p I≤ ((1 - (1:ℝ)/p)⁻¹)^E8:=by
  intro p hp
  have a9:=(Qa.mp hp).2
  have n8 : (2:ℝ)≤ p:=by exact_mod_cast a9.two_le
  have b80 : 3*(p:ℝ)/((p:ℝ) - 1)≤ 6:=by rw [div_le_iff₀ (by linarith)];linarith
  have b22 : ∑ I : Finset (Fin 8),(6:ℝ)^I.card=E8:=by
   have h1 : ∑ I∈(Finset.univ : Finset (Fin 8)).powerset,(6:ℝ)^I.card=(1+6:ℝ)^8:=by
    have:=Wy (s:=(Finset.univ : Finset (Fin 8))) (f:=fun _=>(6:ℝ))
    rw [Z7,Finset.card_univ,Fintype.card_fin] at this
    rw [this]
    refine scong rfl λ I _↦ by rw [Z7]
   rw [Finset.powerset_univ] at h1
   rw [h1];simp only [E8];norm_num
  have d0 : ∑ I : Finset (Fin 8),localTerm p I≤ 1+E8/(p:ℝ):=by
   rw [← ZM _ _ (mem_univ (∅ : Finset (Fin 8)))]
   have h0 : localTerm p ∅=1:=by simp [localTerm]
   rw [h0]
   refine ala le_rfl ?_
   calc ∑ I∈Finset.univ.erase (∅ : Finset (Fin 8)),localTerm p I
       ≤ ∑ I∈Finset.univ.erase (∅ : Finset (Fin 8)),(1/(p:ℝ))*(6:ℝ)^I.card:=by
         refine sls λ I hI↦ ?_
         have a6 : I≠∅:=(ZA.mp hI).1
         simp only [localTerm,Qq a6]
         refine mlml ?_ (by positivity)
         exact plpl (dnn (by positivity) (by linarith)) b80 I.card
     _ ≤ ∑ I : Finset (Fin 8),(1/(p:ℝ))*(6:ℝ)^I.card :=
         slss (erase_subset _ _) λ _ _ _↦ by positivity
     _ = (1/(p:ℝ))*∑ I : Finset (Fin 8),(6:ℝ)^I.card:=(mul_sum _ _ _).symm
     _ = E8/(p:ℝ):=by rw [b22];ring
  have da : 0< 1 - (1:ℝ)/p:=by
   have : 1/(p:ℝ)≤ 1/2:=odle (by norm_num) n8
   linarith
  have bz : 1/(p:ℝ)≤ log ((1 - (1:ℝ)/p)⁻¹):=by
   rw [Real.log_inv]
   have b4:=ZJ da
   linarith
  calc ∑ I : Finset (Fin 8),localTerm p I
      ≤ 1+E8/(p:ℝ):=d0
    _ ≤ exp (E8/(p:ℝ)):=by linarith [Wv (E8/(p:ℝ))]
    _ ≤ exp (E8*log ((1 - (1:ℝ)/p)⁻¹)):=by
        refine Real.exp_le_exp.mpr ?_
        have:=mlml bz oo
        linarith [show E8/(p:ℝ)=E8*(1/(p:ℝ)) by ring]
    _ = ((1 - (1:ℝ)/p)⁻¹)^E8:=by rw [Wq (Wd.mpr da),mul_comm]
 have f7 : ∏ p∈P_Q,∑ I : Finset (Fin 8),localTerm p I≤ (exp 11*log Q)^E8:=by
  have ib : ∀ p∈P_Q,0≤ (1 - (1:ℝ)/p)⁻¹:=fun p hp=>by
   have n8 : (2:ℝ)≤ p:=by exact_mod_cast (Qa.mp hp).2.two_le
   have : 1/(p:ℝ)≤ 1/2:=odle (by norm_num) n8
   exact X0.mpr (by linarith)
  calc ∏ p∈P_Q,∑ I : Finset (Fin 8),localTerm p I
      ≤ ∏ p∈P_Q,((1 - (1:ℝ)/p)⁻¹)^E8 :=
        Zi (λ p hp↦ snn λ I _↦ nl p hp I) a19
    _ = (∏ p∈P_Q,(1 - (1:ℝ)/p)⁻¹)^E8:=Real.finsetProd_rpow P_Q _ ib E8
    _ ≤ (exp 11*log Q)^E8 :=
        rple (pnnf ib) (mert_le Q hQ) oo
 exact zf.trans (mlml (w1.trans f7) (ncnn L))
noncomputable def bourgainPsi (Q₁ M:ℕ) (α:ℝ):ℝ:=
 ∑ q∈(Icc 1 Q₁).filter Squarefree,
  ((3:ℝ)^q.primeFactors.card/(q.totient:ℝ)) *
   ∑ a∈range q,fK M (α - (a:ℝ)/q)/(M:ℝ)
lemma bourgainPsi_nonneg (Q₁ M:ℕ) (α:ℝ) : 0≤ bourgainPsi Q₁ M α :=
 snn λ _ _ ↦
  mnn (by positivity) (snn λ _ _↦ dnn (fejerK_nonneg _ _) (by positivity))
lemma bg_psi_eq {ι : Type*} (S : Finset ι) (θ : ι→ℝ) (Q₁ M:ℕ) (hM : 1≤ M) :
  ∑ r∈S,∑ s∈S,bourgainPsi Q₁ M (θ r - θ s) =
   (1/(M:ℝ))*∑ n∈Finset.Ioo (-(M:ℤ)) (M:ℤ),
    (1 - |(n:ℝ)| / (M:ℝ))*wQ Q₁ n.natAbs*‖∑ r∈S,eC ((n:ℝ)*θ r)‖^2:=by
 have a1 : 0< M:=hM
 suffices hC : ((∑ r∈S,∑ s∈S,bourgainPsi Q₁ M (θ r - θ s):ℝ):ℂ) =
   (((1/(M:ℝ))*∑ n∈Finset.Ioo (-(M:ℤ)) (M:ℤ),
    (1 - |(n:ℝ)| / (M:ℝ))*wQ Q₁ n.natAbs*‖∑ r∈S,eC ((n:ℝ)*θ r)‖^2:ℝ):ℂ) by
  exact Complex.ofReal_injective hC
 have r6 : ∀ q : ℕ,1≤ q→∀ r s,
   ((∑ a∈range q,fK M (θ r - θ s - (a:ℝ)/q)/(M:ℝ):ℝ):ℂ) =
   (1/(M:ℂ))*∑ n∈Finset.Ioo (-(M:ℤ)) (M:ℤ),
    ((1 - |(n:ℝ)| / (M:ℝ):ℝ):ℂ)*(if q ∣ n.natAbs then (q:ℂ) else 0) *
    (eC ((n:ℝ)*θ r)*starRingEnd ℂ (eC ((n:ℝ)*θ s))):=by
  intro q hq r s
  rw [ofReal_sum]
  have c0 : ∀ a∈range q,
    ((fK M (θ r - θ s - (a:ℝ)/q)/(M:ℝ):ℝ):ℂ) =
    (1/(M:ℂ))*∑ n∈Finset.Ioo (-(M:ℤ)) (M:ℤ),
     ((1 - |(n:ℝ)| / (M:ℝ):ℝ):ℂ) *
     (eC ((n:ℝ)*θ r)*starRingEnd ℂ (eC ((n:ℝ)*θ s))) *
     eC (((-n:ℤ):ℝ)*(a:ℝ)/(q:ℝ)):=by
   intro a _
   rw [ofReal_div,fejerK_eq_sum M a1,ofReal_natCast,div_eq_mul_inv,mul_comm,
     ← one_div]
   congr 1
   refine scong rfl λ n _↦ ?_
   rw [mul_assoc]
   congr 1
   rw [eCj,← eCa,← eCa]
   congr 1;push_cast;ring
  rw [scong rfl c0,← mul_sum,sum_comm]
  congr 1
  refine scong rfl λ n _↦ ?_
  rw [← mul_sum]
  have zd : ∑ a∈range q,eC (((-n:ℤ):ℝ)*(a:ℝ)/(q:ℝ)) =
    if q ∣ n.natAbs then (q:ℂ) else 0:=by
   have hs:=sum_eChar_div_nat q hq (-n)
   have wy : ∑ a∈range q,eC (((-n:ℤ):ℝ)*(a:ℝ)/(q:ℝ)) =
     ∑ a∈range q,eC ((a:ℝ)*((-n:ℤ):ℝ)/(q:ℝ)) :=
    scong rfl λ a _↦ by congr 1;ring
   rw [wy,hs]
   have v6 : (q:ℤ) ∣ -n↔q ∣ n.natAbs:=by rw [dvd_neg,Int.ofNat_dvd_left]
   by_cases h : q ∣ n.natAbs
   · rw [Q0 (v6.mpr h),Q0 h]
   · rw [Qq (mt v6.mp h),Qq h]
  rw [zd];ring
 have vs : ∀ r s,((bourgainPsi Q₁ M (θ r - θ s):ℝ):ℂ) =
   (1/(M:ℂ))*∑ n∈Finset.Ioo (-(M:ℤ)) (M:ℤ),
    ((1 - |(n:ℝ)| / (M:ℝ):ℝ):ℂ)*(wQ Q₁ n.natAbs:ℂ) *
    (eC ((n:ℝ)*θ r)*starRingEnd ℂ (eC ((n:ℝ)*θ s))):=by
  intro r s
  unfold bourgainPsi
  rw [ofReal_sum]
  have g5 : ∀ q∈(Icc 1 Q₁).filter Squarefree,
    ((((3:ℝ)^q.primeFactors.card/(q.totient:ℝ)) *
     ∑ a∈range q,fK M (θ r - θ s - (a:ℝ)/q)/(M:ℝ):ℝ):ℂ) =
    (1/(M:ℂ))*∑ n∈Finset.Ioo (-(M:ℤ)) (M:ℤ),
     ((1 - |(n:ℝ)| / (M:ℝ):ℝ):ℂ) *
     (if q ∣ n.natAbs then (((q:ℝ)*(3:ℝ)^q.primeFactors.card/(q.totient:ℝ):ℝ):ℂ) else 0) *
     (eC ((n:ℝ)*θ r)*starRingEnd ℂ (eC ((n:ℝ)*θ s))):=by
   intro q hq
   have c5 : 1≤ q:=(mem_Icc.mp (Qa.mp hq).1).1
   rw [ofReal_mul,r6 q c5 r s,← mul_assoc,mul_comm _ (1/(M:ℂ)),mul_assoc,mul_sum]
   congr 1
   refine scong rfl λ n _↦ ?_
   split_ifs <;> push_cast <;> ring
  rw [scong rfl g5,← mul_sum,sum_comm]
  congr 1
  refine scong rfl λ n _↦ ?_
  have hwC : (wQ Q₁ n.natAbs:ℂ) =
    ∑ q∈(Icc 1 Q₁).filter Squarefree,
     if q ∣ n.natAbs then (((q:ℝ)*(3:ℝ)^q.primeFactors.card/(q.totient:ℝ):ℝ):ℂ) else 0:=by
   unfold wQ
   rw [ofReal_sum,← sum_filter]
   refine scong ?_ λ _ _↦ rfl
   ext q;simp only [mem_filter];tauto
  rw [hwC,mul_sum,sum_mul]
 rw [ofReal_sum]
 simp_rw [ofReal_sum,vs]
 simp_rw [← mul_sum]
 rw [ofReal_mul,ofReal_div,ofReal_one,ofReal_natCast,ofReal_sum]
 congr 1
 calc ∑ r∈S,∑ s∈S,∑ n∈Finset.Ioo (-(M:ℤ)) (M:ℤ),
       ((1 - |(n:ℝ)| / (M:ℝ):ℝ):ℂ)*(wQ Q₁ n.natAbs:ℂ) *
       (eC ((n:ℝ)*θ r)*starRingEnd ℂ (eC ((n:ℝ)*θ s)))
     = ∑ r∈S,∑ n∈Finset.Ioo (-(M:ℤ)) (M:ℤ),∑ s∈S,
       ((1 - |(n:ℝ)| / (M:ℝ):ℝ):ℂ)*(wQ Q₁ n.natAbs:ℂ) *
       (eC ((n:ℝ)*θ r)*starRingEnd ℂ (eC ((n:ℝ)*θ s))) :=
       scong rfl λ _ _↦ sum_comm
   _ = ∑ n∈Finset.Ioo (-(M:ℤ)) (M:ℤ),∑ r∈S,∑ s∈S,
       ((1 - |(n:ℝ)| / (M:ℝ):ℝ):ℂ)*(wQ Q₁ n.natAbs:ℂ) *
       (eC ((n:ℝ)*θ r)*starRingEnd ℂ (eC ((n:ℝ)*θ s))):=sum_comm
   _ = ∑ n∈Finset.Ioo (-(M:ℤ)) (M:ℤ),
       (((1 - |(n:ℝ)| / (M:ℝ))*wQ Q₁ n.natAbs*‖∑ r∈S,eC ((n:ℝ)*θ r)‖^2:ℝ):ℂ):=by
       refine scong rfl λ n _↦ ?_
       simp_rw [← mul_sum]
       rw [ofReal_mul,ofReal_mul,sq_norm_eq_mul_conj,map_sum,sum_mul]
lemma bg_psi_le {ι : Type*} (S : Finset ι) (θ : ι→ℝ) (N M Q₁:ℕ)
  (hM : 1≤ M) (ip : M≤ N) (hQ₁ : 2≤ Q₁)
  (f3 : ∀ r∈S,∀ s∈S,r≠s→1/(N:ℝ)≤ dI (θ r - θ s)) :
  ∑ r∈S,∑ s∈S,bourgainPsi Q₁ M (θ r - θ s) ≤
   (wQ Q₁ 0/(M:ℝ))*(S.card:ℝ)^2 +
   2*(12*(N:ℝ)/(M:ℝ))^((7:ℝ)/8)*(S.card:ℝ)^((9:ℝ)/8) *
    (exp 11*log Q₁)^((7^8:ℝ)/8):=by
 rw [bg_psi_eq S θ Q₁ M hM]
 set G : ℤ→ℂ:=fun n=>∑ r∈S,eC ((n:ℝ)*θ r)
 have hG0 : ‖G 0‖^2=(S.card:ℝ)^2:=by simp [G,eC0]
 have c16 : ∀ k : ℕ,‖G (-(k:ℤ))‖^2=‖G (k:ℤ)‖^2:=fun k=>by
  have av : G (-(k:ℤ))=starRingEnd ℂ (G (k:ℤ)):=by
   simp only [G,map_sum]
   refine scong rfl λ r _↦ ?_
   rw [eCj];congr 1;push_cast;ring
  rw [av,RCLike.norm_conj]
 have d0 : ∑ n∈Finset.Ioo (-(M:ℤ)) (M:ℤ),
   (1 - |(n:ℝ)| / (M:ℝ))*wQ Q₁ n.natAbs*‖G n‖^2 =
   wQ Q₁ 0*(S.card:ℝ)^2 +
   2*∑ k∈Icc 1 (M - 1),(1 - (k:ℝ)/(M:ℝ))*wQ Q₁ k*‖G (k:ℤ)‖^2:=by
  have kw : (0:ℤ)∈Finset.Ioo (-(M:ℤ)) (M:ℤ):=mem_Ioo.mpr ⟨by omega,by omega⟩
  rw [← ZM _ _ kw]
  have q8 : (1 - |((0:ℤ):ℝ)| / (M:ℝ))*wQ Q₁ (0:ℤ).natAbs*‖G 0‖^2 =
    wQ Q₁ 0*(S.card:ℝ)^2:=by
   simp [hG0]
  rw [q8]
  congr 1
  let posS : Finset ℤ:=(Icc 1 (M - 1)).image (λ k : ℕ↦ (k:ℤ))
  let negS : Finset ℤ:=(Icc 1 (M - 1)).image (λ k : ℕ↦ -(k:ℤ))
  have t5 : Disjoint posS negS:=by
   rw [Zl]
   intro x n4 q7
   obtain ⟨k1,r4,rfl⟩:=QE.mp n4
   obtain ⟨k2,j0,h2⟩:=QE.mp q7
   have:=(mem_Icc.mp r4).1;have:=(mem_Icc.mp j0).1;omega
  have dt : (Finset.Ioo (-(M:ℤ)) (M:ℤ)).erase 0=posS ∪ negS:=by
   ext x
   simp only [mem_erase,mem_Ioo,mem_union,posS,negS,mem_image,mem_Icc]
   constructor
   ·
    rintro ⟨mb,u3,u4⟩
    by_cases d2 : 0< x
    · left;exact ⟨x.toNat,⟨by omega,by omega⟩,by omega⟩
    · right;exact ⟨(-x).toNat,⟨by omega,by omega⟩,by omega⟩
   · rintro (⟨k,⟨r4,j0⟩,rfl⟩ | ⟨k,⟨r4,j0⟩,rfl⟩) <;> omega
  rw [dt,WK t5]
  have vv : ∑ n∈posS,(1 - |(n:ℝ)| / (M:ℝ))*wQ Q₁ n.natAbs*‖G n‖^2 =
    ∑ k∈Icc 1 (M - 1),(1 - (k:ℝ)/(M:ℝ))*wQ Q₁ k*‖G (k:ℤ)‖^2:=by
   rw [Zf (λ a _ b _ h↦ by omega)]
   refine scong rfl λ k _↦ by simp
  have wb : ∑ n∈negS,(1 - |(n:ℝ)| / (M:ℝ))*wQ Q₁ n.natAbs*‖G n‖^2 =
    ∑ k∈Icc 1 (M - 1),(1 - (k:ℝ)/(M:ℝ))*wQ Q₁ k*‖G (k:ℤ)‖^2:=by
   rw [Zf (λ a _ b _ h↦ by omega)]
   refine scong rfl λ k _↦ by simp [c16 k]
  rw [vv,wb];ring
 rw [d0,mul_add]
 have pb : (1/(M:ℝ))*(wQ Q₁ 0*(S.card:ℝ)^2)=(wQ Q₁ 0/(M:ℝ))*(S.card:ℝ)^2:=by ring
 rw [pb]
 refine ala le_rfl ?_
 set U:=∑ k∈Icc 1 (M - 1),wQ Q₁ k*‖G (k:ℤ)‖^2
 set A:=∑ k∈Icc 1 (M - 1),‖G (k:ℤ)‖^2
 set B:=∑ k∈Icc 1 (M - 1),(wQ Q₁ k)^8
 have f09 : ∑ k∈Icc 1 (M - 1),(1 - (k:ℝ)/(M:ℝ))*wQ Q₁ k*‖G (k:ℤ)‖^2≤ U:=by
  refine sls λ k _↦ ?_
  have f05 : 0≤ (k:ℝ)/(M:ℝ):=by positivity
  have hw : 0≤ wQ Q₁ k*‖G (k:ℤ)‖^2:=mnn (wQ_nonneg Q₁ k) (Qh _)
  nlinarith
 have f17 : 0≤ U:=snn λ k _↦ mnn (wQ_nonneg Q₁ k) (Qh _)
 have dp : 0≤ A:=snn λ _ _↦ Qh _
 have c23 : 0≤ B:=snn λ _ _↦ pnn (wQ_nonneg Q₁ _) 8
 have hU8 : U^8≤ A^7*(S.card:ℝ)^2*B:=by
  set U2:=∑ k∈Icc 1 (M - 1),(wQ Q₁ k)^2*‖G (k:ℤ)‖^2
  set U4:=∑ k∈Icc 1 (M - 1),(wQ Q₁ k)^4*‖G (k:ℤ)‖^2
  set U8:=∑ k∈Icc 1 (M - 1),(wQ Q₁ k)^8*‖G (k:ℤ)‖^2
  have d29 : U^2≤ A*U2:=by
   have:=QJ (Icc 1 (M - 1))
    (λ k↦ ‖G (k:ℤ)‖) (λ k↦ wQ Q₁ k*‖G (k:ℤ)‖)
   have e1 : ∑ k∈Icc 1 (M - 1),‖G (k:ℤ)‖*(wQ Q₁ k*‖G (k:ℤ)‖)=U :=
    scong rfl λ _ _↦ by ring
   have i8 : ∑ k∈Icc 1 (M - 1),(wQ Q₁ k*‖G (k:ℤ)‖)^2=U2 :=
    scong rfl λ _ _↦ by ring
   rw [e1,i8] at this;exact this
  have d28 : U2^2≤ A*U4:=by
   have:=QJ (Icc 1 (M - 1))
    (λ k↦ ‖G (k:ℤ)‖) (λ k↦ (wQ Q₁ k)^2*‖G (k:ℤ)‖)
   have e1 : ∑ k∈Icc 1 (M - 1),‖G (k:ℤ)‖*((wQ Q₁ k)^2*‖G (k:ℤ)‖)=U2 :=
    scong rfl λ _ _↦ by ring
   have i8 : ∑ k∈Icc 1 (M - 1),((wQ Q₁ k)^2*‖G (k:ℤ)‖)^2=U4 :=
    scong rfl λ _ _↦ by ring
   rw [e1,i8] at this;exact this
  have d27 : U4^2≤ A*U8:=by
   have:=QJ (Icc 1 (M - 1))
    (λ k↦ ‖G (k:ℤ)‖) (λ k↦ (wQ Q₁ k)^4*‖G (k:ℤ)‖)
   have e1 : ∑ k∈Icc 1 (M - 1),‖G (k:ℤ)‖*((wQ Q₁ k)^4*‖G (k:ℤ)‖)=U4 :=
    scong rfl λ _ _↦ by ring
   have i8 : ∑ k∈Icc 1 (M - 1),((wQ Q₁ k)^4*‖G (k:ℤ)‖)^2=U8 :=
    scong rfl λ _ _↦ by ring
   rw [e1,i8] at this;exact this
  have a66 : U8≤ (S.card:ℝ)^2*B:=by
   rw [mul_sum]
   refine sls λ k _↦ ?_
   have n3 : ‖G (k:ℤ)‖≤ S.card:=by
    calc ‖∑ r∈S,eC (((k:ℤ):ℝ)*θ r)‖
        ≤ ∑ r∈S,‖eC (((k:ℤ):ℝ)*θ r)‖:=Qj _ _
      _ = S.card:=by simp [neC]
   have f49 : ‖G (k:ℤ)‖^2≤ (S.card:ℝ)^2 :=
    Zm (by linarith [nrmnn (G (k:ℤ))]) n3
   nlinarith [pnn (wQ_nonneg Q₁ k) 8]
  calc U^8=(U^2)^4:=by ring
    _ ≤ (A*U2)^4:=plpl (Qh U) d29 4
    _ = A^4*(U2^2)^2:=by ring
    _ ≤ A^4*(A*U4)^2:=mlml (plpl (Qh U2) d28 2) (pnn dp 4)
    _ = A^6*U4^2:=by ring
    _ ≤ A^6*(A*U8):=mlml d27 (pnn dp 6)
    _ = A^7*U8:=by ring
    _ ≤ A^7*((S.card:ℝ)^2*B):=mlml a66 (pnn dp 7)
    _ = A^7*(S.card:ℝ)^2*B:=by ring
 have ku : A≤ 12*(N:ℝ)*(S.card:ℝ):=by
  have gw:=large_sieve_dual_Ioo S θ (λ _↦ (1:ℂ)) N M (by omega) ip f3
  simp only [one_mul,norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one] at gw
  have a2 : (Icc 1 (M - 1)).image (λ k : ℕ↦ (k:ℤ))⊆Finset.Ioo (-(M:ℤ)) (M:ℤ):=by
   intro x hx;obtain ⟨k,hk,rfl⟩:=QE.mp hx
   have:=mem_Icc.mp hk;exact mem_Ioo.mpr ⟨by omega,by omega⟩
  have c25 : A=∑ n∈(Icc 1 (M - 1)).image (λ k : ℕ↦ (k:ℤ)),‖G n‖^2:=by rw [Zf (λ a _ b _ h↦ by omega)]
  rw [c25]
  exact (slss a2 λ _ _ _↦ Qh _).trans gw
 have c24 : B≤ (M:ℝ)*(exp 11*log Q₁)^((7:ℝ)^8):=by
  refine (sum_wQ_pow_eight_le Q₁ (M - 1) hQ₁).trans ?_
  have m3 : 0≤ log Q₁:=Q8 (by exact_mod_cast (by omega : 1≤ Q₁))
  refine mlmr ?_ (rpnn (mnn (QY 11).le m3) _)
  exact_mod_cast Xh M 1
 have m3 : 0≤ log Q₁:=Q8 (by exact_mod_cast (by omega : 1≤ Q₁))
 have kt : 0≤ exp 11*log Q₁:=mnn (QY 11).le m3
 have f00 : ((1/(M:ℝ))*U)^8 ≤
   ((12*(N:ℝ)/(M:ℝ))^((7:ℝ)/8)*(S.card:ℝ)^((9:ℝ)/8) *
    (exp 11*log Q₁)^((7^8:ℝ)/8))^8:=by
  have c06 : ((12*(N:ℝ)/(M:ℝ))^((7:ℝ)/8)*(S.card:ℝ)^((9:ℝ)/8) *
    (exp 11*log Q₁)^((7^8:ℝ)/8))^8 =
    (12*(N:ℝ)/(M:ℝ))^7*(S.card:ℝ)^9*(exp 11*log Q₁)^((7:ℝ)^8):=by
   rw [Z3,Z3]
   have ha : ((12*(N:ℝ)/(M:ℝ))^((7:ℝ)/8))^(8:ℕ)=(12*(N:ℝ)/(M:ℝ))^7:=by
    rw [← rpow_natCast,← Qb (by positivity)]
    norm_num
   have hb : ((S.card:ℝ)^((9:ℝ)/8))^(8:ℕ)=(S.card:ℝ)^9:=by
    rw [← rpow_natCast,← Qb (by positivity)]
    norm_num
   have hc : ((exp 11*log Q₁)^((7^8:ℝ)/8))^(8:ℕ) =
     (exp 11*log Q₁)^((7:ℝ)^8):=by
    rw [← rpow_natCast,← Qb kt]
    congr 1;push_cast;ring
   rw [ha,hb,hc]
  rw [c06]
  have f47 : (M:ℝ)≠0:=by positivity
  calc ((1/(M:ℝ))*U)^8=(1/(M:ℝ)^8)*U^8:=by ring
    _ ≤ (1/(M:ℝ)^8)*(A^7*(S.card:ℝ)^2*B) :=
        mlml hU8 (by positivity)
    _ ≤ (1/(M:ℝ)^8)*((12*(N:ℝ)*(S.card:ℝ))^7*(S.card:ℝ)^2 *
          ((M:ℝ)*(exp 11*log Q₁)^((7:ℝ)^8))):=by
        refine mlml ?_ (by positivity)
        exact mlm (mlmr (plpl dp ku 7) (Qh _))
          c24 c23 (by positivity)
    _ = (12*(N:ℝ)/(M:ℝ))^7*(S.card:ℝ)^9*(exp 11*log Q₁)^((7:ℝ)^8):=by field_simp
 have f31 : (1/(M:ℝ))*U ≤
   (12*(N:ℝ)/(M:ℝ))^((7:ℝ)/8)*(S.card:ℝ)^((9:ℝ)/8) *
    (exp 11*log Q₁)^((7^8:ℝ)/8):=by
  by_contra b3;push Not at b3
  have r5:=pow_lt_pow_left₀ b3 (by positivity) (by norm_num : 8≠0)
  linarith
 calc (1/(M:ℝ))*(2*∑ k∈Icc 1 (M - 1),(1 - (k:ℝ)/(M:ℝ))*wQ Q₁ k*‖G (k:ℤ)‖^2)
     = 2*((1/(M:ℝ))*∑ k∈Icc 1 (M - 1),(1 - (k:ℝ)/(M:ℝ))*wQ Q₁ k*‖G (k:ℤ)‖^2):=by ring
   _ ≤ 2*((1/(M:ℝ))*U):=by gcongr
   _ ≤ 2*((12*(N:ℝ)/(M:ℝ))^((7:ℝ)/8)*(S.card:ℝ)^((9:ℝ)/8) *
         (exp 11*log Q₁)^((7^8:ℝ)/8)):=by gcongr
   _ = _:=by ring
noncomputable def sieveD (N:ℕ):ℕ:= Nat.floor ((N:ℝ)^((1:ℝ)/40))
noncomputable def bN0:ℕ:=
 max (2^80)
  (max (Nat.ceil ((2940*exp 11)^(60:ℕ)))
   (max (Nat.ceil (((32:ℝ)*(200:ℝ)^(20:ℕ))^(15:ℕ)))
    (Nat.ceil (((100000:ℝ)*(5760256:ℝ)^(2:ℕ)*(200:ℝ)^(100:ℕ))^(2:ℕ)))))
lemma bN0_ge : 2^80≤ bN0:=Qr _ _
lemma sD_bd (N:ℕ) (hN : 2^80≤ N) :
  2≤ sieveD N ∧
  (sieveD N:ℝ)≤ (N:ℝ)^((1:ℝ)/40) ∧
  (N:ℝ)^((1:ℝ)/40)≤ 2*(sieveD N:ℝ) ∧
  (1/80:ℝ)*log N≤ sG (sieveD N) ∧
  sG (sieveD N)≤ exp 11*log N:=by
 have a4 : (0:ℝ)< N:=by positivity
 have a76 : ((2:ℝ)^80)≤ (N:ℝ):=by exact_mod_cast hN
 have a98 : (4:ℝ)≤ (N:ℝ)^((1:ℝ)/40):=by
  have h2 : ((2:ℝ)^80)^((1:ℝ)/40)=4:=by
   rw [← rpow_natCast,← Qb (by norm_num)]
   norm_num
  rw [← h2]
  exact rple (by positivity) a76 (by norm_num)
 have hD4 : 4≤ sieveD N:=QP a98
 have s2 : 2≤ sieveD N:=by omega
 have e0 : (sieveD N:ℝ)≤ (N:ℝ)^((1:ℝ)/40):=Q3 (by positivity)
 have uq : (N:ℝ)^((1:ℝ)/40)≤ 2*(sieveD N:ℝ):=by
  have b3:=Qp ((N:ℝ)^((1:ℝ)/40))
  change (N:ℝ)^((1:ℝ)/40)< (sieveD N:ℝ)+1 at b3
  have h1 : (1:ℝ)≤ (sieveD N:ℝ):=by exact_mod_cast (by omega : 1≤ sieveD N)
  linarith
 have bz : (1/80:ℝ)*log N≤ sG (sieveD N):=by
  have h1:=selbergG_ge_log (sieveD N) (by omega)
  have kb : log 2≤ (1/80:ℝ)*log N:=by
   have h80 : (80:ℝ)*log 2≤ log N:=by
    calc (80:ℝ)*log 2=((80:ℕ):ℝ)*log 2:=by norm_num
      _ = log ((2:ℝ)^(80:ℕ)):=(XG 2 80).symm
      _ ≤ log N:=QQ (by positivity) a76
   linarith
  have b65 : log ((N:ℝ)^((1:ℝ)/40))≤ log (2*(sieveD N:ℝ)) :=
   QQ (by positivity) uq
  rw [Real.log_rpow a4,Real.log_mul (by norm_num) (by positivity)] at b65
  linarith
 have e7 : sG (sieveD N)≤ exp 11*log N:=by
  refine (selbergG_le_mertens (sieveD N) s2).trans ?_
  refine mlml ?_ (QY 11).le
  refine QQ (by positivity) ?_
  calc (sieveD N:ℝ)≤ (N:ℝ)^((1:ℝ)/40):=e0
    _ ≤ (N:ℝ)^(1:ℝ):=rplex (by exact_mod_cast (by omega : 1≤ N)) (by norm_num)
    _ = (N:ℝ):=rpow_one _
 exact ⟨s2,e0,uq,bz,e7⟩
lemma div_max_one_div_pow_two_le (N j:ℕ) (_hN : 1≤ N) :
  (N:ℝ)/((max 1 (N/2^j):ℕ):ℝ)≤ 2*(2:ℝ)^j:=by
 by_cases h0 : N/2^j=0
 ·
  have b3 : N< 2^j:=(Nat.div_eq_zero_iff_lt (by positivity)).mp h0
  have ra : max 1 (N/2^j)=1:=by simp [h0]
  rw [ra,Nat.cast_one,div_one]
  have hR : (N:ℝ)< (2:ℝ)^j:=by exact_mod_cast b3
  linarith [show (0:ℝ)≤ (2:ℝ)^j by positivity]
 ·
  have d2 : 1≤ N/2^j:=Qf h0
  have ra : max 1 (N/2^j)=N/2^j:=Wa d2
  rw [ra,div_le_iff₀ (by positivity)]
  have p3 : N≤ 2*2^j*(N/2^j):=by
   have ic:=ZF N (2^j)
   have bv:=Zx N (show 0< 2^j by positivity)
   have h1 : 2^j*(N/2^j+1)≤ 2*2^j*(N/2^j):=by nlinarith
   nlinarith
  exact_mod_cast p3
lemma norm_nuHatTri_div_le_bourgain (N Q₁:ℕ) (hN : bN0≤ N) (hQ₁ : 2≤ Q₁) (α:ℝ) :
  ‖nHT (sieveD N) N α‖/(N:ℝ) ≤
   144*∑ j∈range (Nat.log 2 N+2),
    (4:ℝ)⁻¹^j*bourgainPsi Q₁ (max 1 (N/2^j)) α +
   75/sqrt Q₁+(N:ℝ)^(-(1:ℝ)/6):=by
 have j5 : 2^80≤ N:=bN0_ge.trans hN
 have a4 : (0:ℝ)< N:=by positivity
 have q5 : (1:ℝ)≤ N:=by exact_mod_cast (by omega : 1≤ N)
 set D:=sieveD N
 obtain ⟨s2,e0,_,_,n3⟩:=sD_bd N j5
 set Q₀:=Nat.floor ((N:ℝ)^((1:ℝ)/4))
 have e58 : 4≤ Q₀:=QP (by
  have h2 : ((2:ℝ)^80)^((1:ℝ)/4)=2^20:=by rw [← rpow_natCast,← Qb (by norm_num)];norm_num
  have b4 : ((2:ℝ)^80)^((1:ℝ)/4)≤ (N:ℝ)^((1:ℝ)/4) :=
   rple (by positivity) (by exact_mod_cast j5) (by norm_num)
  linarith [show (4:ℝ)≤ (2:ℝ)^20 by norm_num])
 obtain ⟨r,py,b37⟩:=Zn α (show 0< Q₀ by omega)
 set a:ℤ:= r.num
 set q:ℕ:= r.den
 set β:ℝ:= α - (a:ℝ)/q
 have c5 : 1≤ q:=r.pos
 have a8 : (0:ℝ)< q:=by positivity
 have c8 : Int.gcd a q=1:=r.reduced
 have vh : (r:ℝ)=(a:ℝ)/q:=by rw [X6]
 have b15 : α=(a:ℝ)/q+β:=by ring
 have e4 : |β| ≤ 1/((N:ℝ)^((1:ℝ)/4)*q):=by
  have h1 : |β| ≤ 1/(((Q₀:ℝ)+1)*q):=by simpa [β,vh] using py
  have b3 : (N:ℝ)^((1:ℝ)/4)< (Q₀:ℝ)+1:=Qp _
  refine h1.trans (odle (by positivity) ?_)
  nlinarith
 have ir : (D:ℝ)^2≤ (N:ℝ)^((1:ℝ)/20):=by
  calc (D:ℝ)^2≤ ((N:ℝ)^((1:ℝ)/40))^2:=plpl (by positivity) e0 2
    _ = (N:ℝ)^((1:ℝ)/20):=by rw [← rpow_natCast,← Qb a4.le];norm_num
 have a78 : (4:ℝ)≤ (N:ℝ)^((1:ℝ)/5):=by
  have h2 : ((2:ℝ)^80)^((1:ℝ)/5)=2^16:=by rw [← rpow_natCast,← Qb (by norm_num)];norm_num
  have b4 : ((2:ℝ)^80)^((1:ℝ)/5)≤ (N:ℝ)^((1:ℝ)/5) :=
   rple (by positivity) (by exact_mod_cast j5) (by norm_num)
  linarith [show (4:ℝ)≤ (2:ℝ)^16 by norm_num]
 have a88 : (D:ℝ)^2 * |β| ≤ 1/(4*(q:ℝ)):=by
  calc (D:ℝ)^2 * |β| ≤ (N:ℝ)^((1:ℝ)/20)*(1/((N:ℝ)^((1:ℝ)/4)*q)) :=
        mlm ir e4 (ann β) (by positivity)
    _ = 1/((N:ℝ)^((1:ℝ)/5)*q):=by
        have b1 : (N:ℝ)^((1:ℝ)/20)*(N:ℝ)^((1:ℝ)/5)=(N:ℝ)^((1:ℝ)/4):=by rw [← Qe a4];norm_num
        have h1 : (N:ℝ)^((1:ℝ)/20)≠0:=(rppos a4 _).ne'
        have h2 : (N:ℝ)^((1:ℝ)/5)≠0:=(rppos a4 _).ne'
        have h3 : (N:ℝ)^((1:ℝ)/4)≠0:=(rppos a4 _).ne'
        rw [← b1];field_simp
    _ ≤ 1/(4*(q:ℝ)):=odle (by positivity) (by nlinarith)
 have w8:=norm_nuHatTri_le_of_rat D N q a β (by omega) (by omega) c5 c8 a88
 rw [← b15] at w8
 have ww : sG D*(D:ℝ)^2*(4*(q:ℝ)+12+30*(N:ℝ) * |β| + 10*(D:ℝ)^2 * |β|)/(N:ℝ) ≤
   (N:ℝ)^(-(1:ℝ)/6):=by
  have m9 : (q:ℝ)≤ (N:ℝ)^((1:ℝ)/4) :=
   (by exact_mod_cast b37 : (q:ℝ)≤ Q₀).trans (Q3 (by positivity))
  have c09 : (N:ℝ)^((1:ℝ)/4)≤ (N:ℝ)^((3:ℝ)/4) :=
   rplex q5 (by norm_num)
  have d61 : (1:ℝ)≤ (N:ℝ)^((3:ℝ)/4) :=
   ZX q5 (by norm_num)
  have hNβ : (N:ℝ) * |β| ≤ (N:ℝ)^((3:ℝ)/4):=by
   have p2 : (1:ℝ)≤ q:=by exact_mod_cast c5
   have z2 : |β| ≤ 1/(N:ℝ)^((1:ℝ)/4) :=
    e4.trans (odle (by positivity) (by nlinarith [rppos a4 ((1:ℝ)/4)]))
   calc (N:ℝ) * |β| ≤ (N:ℝ)*(1/(N:ℝ)^((1:ℝ)/4)):=mlml z2 a4.le
     _ = ((N:ℝ)^((3:ℝ)/4)*(N:ℝ)^((1:ℝ)/4))*(1/(N:ℝ)^((1:ℝ)/4)):=by
         have h34 : (N:ℝ)^((3:ℝ)/4)*(N:ℝ)^((1:ℝ)/4)=(N:ℝ):=by rw [← Qe a4];norm_num
         rw [h34]
     _ = (N:ℝ)^((3:ℝ)/4):=by
         have a6 : (N:ℝ)^((1:ℝ)/4)≠0:=(rppos a4 _).ne'
         field_simp
  have d75 : (D:ℝ)^2 * |β| ≤ 1:=by
   have p2 : (1:ℝ)≤ q:=by exact_mod_cast c5
   refine a88.trans ?_
   rw [Q5 (by positivity)];linarith
  have e16 : 4*(q:ℝ)+12+30*(N:ℝ) * |β| + 10*(D:ℝ)^2 * |β| ≤ 56*(N:ℝ)^((3:ℝ)/4):=by linarith
  have ka : log N≤ 60*(N:ℝ)^((1:ℝ)/60):=by
   have:=rlog_rp q5 (by norm_num : (0:ℝ)< 1/60)
   linarith
  have a77 : 2940*exp 11≤ (N:ℝ)^((1:ℝ)/60):=by
   have t6 : (2940*exp 11)^(60:ℕ)≤ (N:ℝ):=by
    have h1 : Nat.ceil ((2940*exp 11)^(60:ℕ))≤ N :=
     ((Qr _ _).trans (Qo _ _)).trans hN
    exact (ZT _).trans (by exact_mod_cast h1)
   calc 2940*exp 11=((2940*exp 11)^(60:ℕ))^((1:ℝ)/60):=by
         rw [← rpow_natCast,← Qb (by positivity)];norm_num
     _ ≤ (N:ℝ)^((1:ℝ)/60):=rple (by positivity) t6 (by norm_num)
  have d49 : 10*((D:ℝ)^2 * |β|)≤ 3:=by
   have p2 : (1:ℝ)≤ q:=by exact_mod_cast c5
   have : 1/(4*(q:ℝ))≤ 1/4:=odle (by norm_num) (by linarith)
   linarith
  have qg : 4*(q:ℝ)+12+30*(N:ℝ) * |β| + 10*(D:ℝ)^2 * |β| ≤ 49*(N:ℝ)^((3:ℝ)/4):=by linarith
  calc sG D*(D:ℝ)^2*(4*(q:ℝ)+12+30*(N:ℝ) * |β| + 10*(D:ℝ)^2 * |β|)/(N:ℝ)
      ≤ (exp 11*(60*(N:ℝ)^((1:ℝ)/60)))*(N:ℝ)^((1:ℝ)/20)*(49*(N:ℝ)^((3:ℝ)/4))/(N:ℝ):=by
        refine dldr ?_ a4.le
        refine mlm (mlm (n3.trans (mlml ka (QY 11).le))
          ir (by positivity) (by positivity)) qg (by positivity) (by positivity)
    _ = (2940*exp 11)*((N:ℝ)^((1:ℝ)/60)*(N:ℝ)^((1:ℝ)/20)*(N:ℝ)^((3:ℝ)/4)/(N:ℝ)):=by ring
    _ ≤ (N:ℝ)^((1:ℝ)/60)*((N:ℝ)^((1:ℝ)/60)*(N:ℝ)^((1:ℝ)/20)*(N:ℝ)^((3:ℝ)/4)/(N:ℝ)) :=
        mlmr a77 (by positivity)
    _ = (N:ℝ)^(-(1:ℝ)/6):=by
        rw [← Qe a4,← Qe a4]
        rw [mul_div_assoc',← Qe a4]
        conv_lhs=>rhs;rw [← rpow_one (N:ℝ)]
        rw [← rpow_sub a4]
        congr 1;norm_num
 have rb : 3*(sG D * |sS D q|) *
   min (1:ℝ) (if dI β=0 then 1 else 1/((N:ℝ)*dI β)^2) ≤
   144*∑ j∈range (Nat.log 2 N+2),
    (4:ℝ)⁻¹^j*bourgainPsi Q₁ (max 1 (N/2^j)) α+75/sqrt Q₁:=by
  have bm : 0≤ 144*∑ j∈range (Nat.log 2 N+2),
    (4:ℝ)⁻¹^j*bourgainPsi Q₁ (max 1 (N/2^j)) α :=
   mnn (by norm_num) (snn λ _ _↦ mnn (by positivity) (bourgainPsi_nonneg _ _ _))
  by_cases b2 : Squarefree q
  ·
   have hS:=asS_le D q (by omega) b2
   have up : sG D * |sS D q| ≤ (3:ℝ)^q.primeFactors.card/(q.totient:ℝ):=by
    have b0:=sG_pos D (by omega)
    calc sG D * |sS D q|
        ≤ sG D*((3:ℝ)^q.primeFactors.card/(q.totient*sG D)) :=
          mlml hS b0.le
      _ = (3:ℝ)^q.primeFactors.card/(q.totient:ℝ):=by
          have a6:=b0.ne';field_simp
   by_cases m9 : q≤ Q₁
   ·
    have p1 : q∈(Icc 1 Q₁).filter Squarefree :=
     Qa.mpr ⟨mem_Icc.mpr ⟨c5,m9⟩,b2⟩
    set a':ℕ:= (a % (q:ℤ)).toNat
    have fk : a'< q:=by
     have h1 : 0≤ a % (q:ℤ):=QH a (by exact_mod_cast (by omega : q≠0))
     have h2 : a % (q:ℤ)< (q:ℤ):=ZL a (by exact_mod_cast c5)
     omega
    have xl : a'∈range q:=QD.mpr fk
    have nv : ∀ M,fK M β=fK M (α - (a':ℝ)/q):=fun M=>by
     have bv : (a':ℤ)=a % (q:ℤ):=Int.toNat_of_nonneg (QH a (by exact_mod_cast (by omega : q≠0)))
     have f4 : (a:ℤ)=(q:ℤ)*(a/(q:ℤ))+(a':ℤ):=by rw [bv];exact (Zg a (q:ℤ)).symm
     have ec : α - (a':ℝ)/q=β+((a/(q:ℤ):ℤ):ℝ):=by
      have ue : (a:ℝ)=(q:ℝ)*((a/(q:ℤ):ℤ):ℝ)+(a':ℝ):=by exact_mod_cast f4
      have ek : (q:ℝ)≠0:=a8.ne'
      simp only [β]
      rw [ue];field_simp;ring
     rw [ec,fejerK_add_int]
    have b85:=min_one_inv_sq_le_dyadic_fejerK N (by omega) β
    have vr : ∀ j,
      ((3:ℝ)^q.primeFactors.card/(q.totient:ℝ)) *
       (fK (max 1 (N/2^j)) β/((max 1 (N/2^j):ℕ):ℝ)) ≤
      bourgainPsi Q₁ (max 1 (N/2^j)) α:=fun j=>by
     unfold bourgainPsi
     set Nj:=max 1 (N/2^j)
     have e2 : fK Nj β/(Nj:ℝ) ≤
       ∑ r∈range q,fK Nj (α - (r:ℝ)/q)/(Nj:ℝ):=by
      rw [nv Nj]
      exact QV (f:=fun r : ℕ=>fK Nj (α - (r:ℝ)/q)/(Nj:ℝ))
       (λ _ _↦ dnn (fejerK_nonneg _ _) (ncnn _)) xl
     have b1:=mlml e2 (show (0:ℝ)≤ (3:ℝ)^q.primeFactors.card/q.totient by positivity)
     exact b1.trans (QV
      (f:=fun q' : ℕ=>((3:ℝ)^q'.primeFactors.card/(q'.totient:ℝ)) *
       ∑ r∈range q',fK Nj (α - (r:ℝ)/q')/(Nj:ℝ))
      (λ _ _↦ mnn (by positivity)
       (snn λ _ _↦ dnn (fejerK_nonneg _ _) (ncnn _))) p1)
    have h1 : 3*(sG D * |sS D q|) *
      min (1:ℝ) (if dI β=0 then 1 else 1/((N:ℝ)*dI β)^2) ≤
      144*∑ j∈range (Nat.log 2 N+2),
       (4:ℝ)⁻¹^j*bourgainPsi Q₁ (max 1 (N/2^j)) α:=by
     have we : 0≤ min (1:ℝ) (if dI β=0 then 1 else 1/((N:ℝ)*dI β)^2) :=
      le_min (by norm_num) (by split_ifs <;> positivity)
     calc 3*(sG D * |sS D q|) *
           min (1:ℝ) (if dI β=0 then 1 else 1/((N:ℝ)*dI β)^2)
         ≤ 3*((3:ℝ)^q.primeFactors.card/(q.totient:ℝ)) *
           (48*∑ j∈range (Nat.log 2 N+2),
             (4:ℝ)⁻¹^j*(fK (max 1 (N/2^j)) β/((max 1 (N/2^j):ℕ):ℝ))) :=
           mlm (mlml up (by norm_num)) b85 we (by positivity)
       _ = 144*∑ j∈range (Nat.log 2 N+2),
             (4:ℝ)⁻¹^j*(((3:ℝ)^q.primeFactors.card/(q.totient:ℝ)) *
               (fK (max 1 (N/2^j)) β/((max 1 (N/2^j):ℕ):ℝ))):=by
           rw [show 3*((3:ℝ)^q.primeFactors.card/(q.totient:ℝ)) *
               (48*∑ j∈range (Nat.log 2 N+2),
                 (4:ℝ)⁻¹^j*(fK (max 1 (N/2^j)) β/((max 1 (N/2^j):ℕ):ℝ))) =
               144*(((3:ℝ)^q.primeFactors.card/(q.totient:ℝ)) *
                 ∑ j∈range (Nat.log 2 N+2),
                   (4:ℝ)⁻¹^j*(fK (max 1 (N/2^j)) β/((max 1 (N/2^j):ℕ):ℝ))) by ring]
           congr 1;rw [mul_sum]
           refine scong rfl λ j _↦ by ring
       _ ≤ 144*∑ j∈range (Nat.log 2 N+2),
             (4:ℝ)⁻¹^j*bourgainPsi Q₁ (max 1 (N/2^j)) α:=by
           refine mlml (sls λ j _↦ ?_) (by norm_num)
           exact mlml (vr j) (by positivity)
    linarith [show (0:ℝ)≤ 75/sqrt Q₁ by positivity]
   ·
    push Not at m9
    have h3:=tpo_le q b2
    have b27 : sqrt Q₁≤ sqrt q:=X5 (by exact_mod_cast m9.le)
    have h25 : (3:ℝ)^q.primeFactors.card/(q.totient:ℝ)≤ 25/sqrt Q₁ :=
     h3.trans (dldl (by norm_num) (sqrt_pos.mpr (by positivity)) b27)
    have b62 : min (1:ℝ) (if dI β=0 then 1 else 1/((N:ℝ)*dI β)^2)≤ 1:=ZQ _ _
    have h1 : 3*(sG D * |sS D q|) *
      min (1:ℝ) (if dI β=0 then 1 else 1/((N:ℝ)*dI β)^2)≤ 75/sqrt Q₁:=by
     calc _ ≤ 3*(25/sqrt Q₁)*1 :=
           mlm (mlml (up.trans h25) (by norm_num)) b62
             (le_min (by norm_num) (by split_ifs <;> positivity)) (by positivity)
       _ = 75/sqrt Q₁:=by ring
    linarith
  ·
   rw [sS_0nsq D q b2,abs_zero,mul_zero,mul_zero,zero_mul]
   linarith [show (0:ℝ)≤ 75/sqrt Q₁ by positivity]
 calc ‖nHT D N α‖/(N:ℝ)
     ≤ (3*(N:ℝ)*(sG D * |sS D q|) *
         min (1:ℝ) (if dI β=0 then 1 else 1/((N:ℝ)*dI β)^2) +
         sG D*(D:ℝ)^2*(4*(q:ℝ)+12+30*(N:ℝ) * |β| + 10*(D:ℝ)^2 * |β|))/(N:ℝ) :=
       dldr w8 a4.le
   _ = 3*(sG D * |sS D q|) *
         min (1:ℝ) (if dI β=0 then 1 else 1/((N:ℝ)*dI β)^2) +
       sG D*(D:ℝ)^2*(4*(q:ℝ)+12+30*(N:ℝ) * |β| + 10*(D:ℝ)^2 * |β|)/(N:ℝ):=by
       have sx : (N:ℝ)≠0:=a4.ne'
       field_simp
   _ ≤ (144*∑ j∈range (Nat.log 2 N+2),
         (4:ℝ)⁻¹^j*bourgainPsi Q₁ (max 1 (N/2^j)) α+75/sqrt Q₁) +
       (N:ℝ)^(-(1:ℝ)/6):=ala rb ww
   _ = _:=by ring
lemma csG_le (N:ℕ) (hN : bN0≤ N)
  (Q : Finset ℕ) (f1 : Q⊆Icc N (2*N))
  (i1 : ∀ q∈Q,∀ p∈q.primeFactors,sieveD N< p) :
  (Q.card:ℝ)*sG (sieveD N)≤ 4*(N:ℝ):=by
 have j5 : 2^80≤ N:=bN0_ge.trans hN
 have a4 : (0:ℝ)< N:=by positivity
 set D:=sieveD N
 obtain ⟨s2,e0,_,_,n3⟩:=sD_bd N j5
 have b25 : Q⊆Icc 0 (3*N):=fun q hq=>by
  have:=mem_Icc.mp (f1 hq);exact mem_Icc.mpr ⟨ZS _,by omega⟩
 have m2 : (Q.card:ℝ)*sG D≤ ‖nHT D N 0‖:=by
  have g5 : (nHT D N 0).re=∑ n∈Icc 0 (3*N),triWeight N n*sN D n:=by
   unfold nHT
   simp [eC0]
  calc (Q.card:ℝ)*sG D
      = ∑ _q∈Q,sG D:=by rw [sum_const,nsmul_eq_mul]
    _ = ∑ q∈Q,triWeight N q*sN D q:=by
        refine scong rfl λ q hq↦ ?_
        have el:=f1 hq
        have c5 : 1≤ q:=by have:=(mem_Icc.mp el).1;omega
        rw [triWeight_eq_one_of_mem_Icc N q (by omega) el,
            sN_sift D q (by omega) c5 (i1 q hq),one_mul]
    _ ≤ ∑ n∈Icc 0 (3*N),triWeight N n*sN D n :=
        slss b25 λ n _ _ ↦
          mnn (triWeight_nonneg N n) (sN_nn D n (by omega))
    _ = (nHT D N 0).re:=g5.symm
    _ ≤ ‖nHT D N 0‖:=Ze _
 have h0:=norm_nuHatTri_le_of_rat D N 1 0 0 (by omega) (by omega) le_rfl (by simp) (by simp)
 have oa : dI 0=0:=by unfold dI;simp
 simp only [XX,Nat.cast_one,zero_div,add_zero,oa,↓reduceIte,
  min_self,mul_one,abs_zero,mul_zero,selbergS_one D (by omega)] at h0
 have b0:=sG_pos D (by omega)
 have c17 : sG D * |(1:ℝ)/sG D| = 1:=by rw [Qg (one_div_pos.mpr b0),QI b0.ne']
 rw [c17,mul_one] at h0
 have d20 : sG D*(D:ℝ)^2*16≤ (N:ℝ):=by
  have f50 : (D:ℝ)^2≤ (N:ℝ)^((1:ℝ)/20):=by
   calc (D:ℝ)^2≤ ((N:ℝ)^((1:ℝ)/40))^2:=plpl (by positivity) e0 2
     _ = (N:ℝ)^((1:ℝ)/20):=by rw [← rpow_natCast,← Qb a4.le];norm_num
  have ka : log N≤ 60*(N:ℝ)^((1:ℝ)/60):=by
   have:=rlog_rp (show (1:ℝ)≤ N by exact_mod_cast (by omega : 1≤ N)) (by norm_num : (0:ℝ)< 1/60)
   linarith
  have a77 : 2940*exp 11≤ (N:ℝ)^((1:ℝ)/60):=by
   have t6 : (2940*exp 11)^(60:ℕ)≤ (N:ℝ):=by
    have h1 : Nat.ceil ((2940*exp 11)^(60:ℕ))≤ N :=
     ((Qr _ _).trans (Qo _ _)).trans hN
    exact (ZT _).trans (by exact_mod_cast h1)
   calc 2940*exp 11=((2940*exp 11)^(60:ℕ))^((1:ℝ)/60):=by
         rw [← rpow_natCast,← Qb (by positivity)];norm_num
     _ ≤ (N:ℝ)^((1:ℝ)/60):=rple (by positivity) t6 (by norm_num)
  have q5 : (1:ℝ)≤ N:=by exact_mod_cast (by omega : 1≤ N)
  calc sG D*(D:ℝ)^2*16
      ≤ (exp 11*(60*(N:ℝ)^((1:ℝ)/60)))*(N:ℝ)^((1:ℝ)/20)*16:=by gcongr;exact n3.trans (mlml ka (QY 11).le)
    _ = (960*exp 11)*((N:ℝ)^((1:ℝ)/60)*(N:ℝ)^((1:ℝ)/20)):=by ring
    _ ≤ (N:ℝ)^((1:ℝ)/60)*((N:ℝ)^((1:ℝ)/60)*(N:ℝ)^((1:ℝ)/20)):=by
        refine mlmr ?_ (by positivity)
        linarith [QY 11]
    _ = (N:ℝ)^((1:ℝ)/12):=by rw [← Qe a4,← Qe a4];congr 1;norm_num
    _ ≤ (N:ℝ)^(1:ℝ):=rplex q5 (by norm_num)
    _ = (N:ℝ):=rpow_one _
 calc (Q.card:ℝ)*sG D≤ ‖nHT D N 0‖:=m2
   _ ≤ 3*(N:ℝ)+sG D*(D:ℝ)^2*(4*1+12+0+0):=by linarith
   _ = 3*(N:ℝ)+sG D*(D:ℝ)^2*16:=by ring
   _ ≤ 4*(N:ℝ):=by linarith
noncomputable def bourgainClvl:ℝ:=
 max (48*exp 11*4)
  ((110592:ℝ)^2*(exp 11*(100*(7^8:ℝ)))^((7^8:ℝ)/7)*5760256*4)
lemma bourgainClvl_pos : 0< bourgainClvl:=by
 unfold bourgainClvl
 exact Qd (by positivity) (Qr _ _)
lemma bg_lvlf (R lam:ℝ) (Q₁:ℕ) (az : 0< R) (b8 : 0< lam)
  (m5 : lam≤ 4) (x2 : 2≤ Q₁) (ba : (Q₁:ℝ)≤ 5760256/lam^4)
  (gu : R^2*lam^2 ≤
   110592*R^((9:ℝ)/8)*(exp 11*log Q₁)^((7^8:ℝ)/8)) :
  R≤ bourgainClvl*lam^(-(12:ℝ)/5):=by
 have jz : 0< log Q₁:=QK (by exact_mod_cast (by omega : 1< Q₁))
 have x4 : 0< exp 11*log Q₁:=QU (QY 11) jz
 have d34 : R^((7:ℝ)/8) ≤
   110592*lam^(-2:ℝ)*(exp 11*log Q₁)^((7^8:ℝ)/8):=by
  have xp : R^2=R^((9:ℝ)/8)*R^((7:ℝ)/8):=by rw [← Qe az];norm_num
  have su : 0< R^((9:ℝ)/8):=rppos az _
  have h1 : R^((7:ℝ)/8)*lam^2 ≤
    110592*(exp 11*log Q₁)^((7^8:ℝ)/8):=by
   have h2 : R^((9:ℝ)/8)*(R^((7:ℝ)/8)*lam^2) ≤
     R^((9:ℝ)/8)*(110592*(exp 11*log Q₁)^((7^8:ℝ)/8)):=by
    linarith [show R^2*lam^2=R^((9:ℝ)/8)*(R^((7:ℝ)/8)*lam^2) by
     rw [xp];ring]
   exact Z6 h2 su
  have np : (lam^2)⁻¹=lam^(-2:ℝ):=by rw [← rpow_natCast,← Qs b8.le];norm_num
  calc R^((7:ℝ)/8)=(R^((7:ℝ)/8)*lam^2)*(lam^2)⁻¹:=by field_simp
    _ ≤ (110592*(exp 11*log Q₁)^((7^8:ℝ)/8))*(lam^2)⁻¹ :=
        mlmr h1 (X0.mpr (Qh lam))
    _ = 110592*lam^(-2:ℝ)*(exp 11*log Q₁)^((7^8:ℝ)/8):=by rw [np];ring
 have a72 : R ≤
   (110592:ℝ)^2*lam^(-(16:ℝ)/7)*(exp 11*log Q₁)^((7^8:ℝ)/7):=by
  have h1:=rple (rpnn az.le _) d34 (by norm_num : (0:ℝ)≤ 8/7)
  rw [← Qb az.le,show ((7:ℝ)/8)*(8/7)=1 by norm_num,rpow_one] at h1
  rw [QS (mnn (by norm_num) (rpnn b8.le _)) (rpnn x4.le _),
    QS (by norm_num) (rpnn b8.le _),
    ← Qb b8.le,← Qb x4.le] at h1
  have d62 : (110592:ℝ)^((8:ℝ)/7)≤ (110592:ℝ)^(2:ℕ):=by
   rw [← rpow_natCast]
   exact rplex (by norm_num) (by norm_num)
  have he1 : (-2:ℝ)*(8/7)=-(16:ℝ)/7:=by norm_num
  have he2 : ((7^8:ℝ)/8)*(8/7)=(7^8:ℝ)/7:=by ring
  rw [he1,he2] at h1
  refine h1.trans ?_
  exact mlmr (mlmr d62 (rpnn b8.le _))
   (rpnn x4.le _)
 set ε:ℝ:= 1/(100*(7^8:ℝ))
 have yk : 0< ε:=by simp only [ε];positivity
 have nn : log Q₁≤ (100*(7^8:ℝ))*(Q₁:ℝ)^ε:=by
  have:=rlog_rp (show (1:ℝ)≤ Q₁ by exact_mod_cast (by omega : 1≤ Q₁)) yk
  calc log Q₁≤ (Q₁:ℝ)^ε/ε:=this
    _ = (100*(7^8:ℝ))*(Q₁:ℝ)^ε:=by simp only [ε];field_simp
 have bg : 0≤ exp 11*(100*(7^8:ℝ)):=by positivity
 have c20 : (exp 11*log Q₁)^((7^8:ℝ)/7) ≤
   (exp 11*(100*(7^8:ℝ)))^((7^8:ℝ)/7)*5760256*lam^(-(4:ℝ)/700):=by
  calc (exp 11*log Q₁)^((7^8:ℝ)/7)
      ≤ (exp 11*((100*(7^8:ℝ))*(Q₁:ℝ)^ε))^((7^8:ℝ)/7) :=
        rple x4.le (mlml nn (QY 11).le) (by positivity)
    _ = ((exp 11*(100*(7^8:ℝ)))*(Q₁:ℝ)^ε)^((7^8:ℝ)/7):=by congr 1;ring
    _ = (exp 11*(100*(7^8:ℝ)))^((7^8:ℝ)/7)*((Q₁:ℝ)^ε)^((7^8:ℝ)/7) :=
        QS bg (rpnn (ncnn Q₁) _)
    _ = (exp 11*(100*(7^8:ℝ)))^((7^8:ℝ)/7)*(Q₁:ℝ)^((1:ℝ)/700):=by
        rw [← Qb (ncnn Q₁)]
        congr 2;simp only [ε];ring
    _ ≤ (exp 11*(100*(7^8:ℝ)))^((7^8:ℝ)/7)*(5760256/lam^4)^((1:ℝ)/700) :=
        mlml (rple (ncnn Q₁) ba (by norm_num))
          (rpnn bg _)
    _ ≤ (exp 11*(100*(7^8:ℝ)))^((7^8:ℝ)/7)*(5760256*lam^(-(4:ℝ)/700)):=by
        refine mlml ?_ (rpnn bg _)
        rw [ZC (by norm_num) (pnn b8.le 4)]
        have d53 : (5760256:ℝ)^((1:ℝ)/700)≤ 5760256:=by
          calc (5760256:ℝ)^((1:ℝ)/700)≤ (5760256:ℝ)^(1:ℝ) :=
                rplex (by norm_num) (by norm_num)
            _ = 5760256:=rpow_one _
        have wo : ((lam^4)^((1:ℝ)/700))⁻¹=lam^(-(4:ℝ)/700):=by
          rw [← rpow_natCast,← Qb b8.le,← Qs b8.le]
          congr 1;norm_num
        rw [div_eq_mul_inv,wo]
        exact mlmr d53 (rpnn b8.le _)
    _ = _:=by ring
 have kc : lam^(-(16:ℝ)/7)*lam^(-(4:ℝ)/700)≤ 4*lam^(-(12:ℝ)/5):=by
  rw [← Qe b8]
  have m4 : (lam/4)^((76:ℝ)/700)≤ 1 :=
   WH (dnn b8.le (by norm_num)) ((Q5 (by norm_num)).mpr m5) (by norm_num)
  have h4 : (4:ℝ)^((76:ℝ)/700)≤ 4:=by
   calc (4:ℝ)^((76:ℝ)/700)≤ (4:ℝ)^(1:ℝ):=rplex (by norm_num) (by norm_num)
     _ = 4:=rpow_one 4
  have nq : lam^((76:ℝ)/700)≤ 4:=by
   rw [ZC b8.le (by norm_num)] at m4
   have:=(Q5 (rppos (by norm_num : (0:ℝ)< 4) _)).mp m4
   linarith
  calc lam^(-(16:ℝ)/7+-(4:ℝ)/700)
      = lam^((76:ℝ)/700)*lam^(-(12:ℝ)/5):=by rw [← Qe b8];congr 1;norm_num
    _ ≤ 4*lam^(-(12:ℝ)/5):=mlmr nq (rpnn b8.le _)
 calc R
     ≤ (110592:ℝ)^2*lam^(-(16:ℝ)/7) *
         ((exp 11*(100*(7^8:ℝ)))^((7^8:ℝ)/7)*5760256*lam^(-(4:ℝ)/700)) :=
       a72.trans (mlml c20 (mnn (by norm_num) (rpnn b8.le _)))
   _ = (110592:ℝ)^2*(exp 11*(100*(7^8:ℝ)))^((7^8:ℝ)/7)*5760256 *
         (lam^(-(16:ℝ)/7)*lam^(-(4:ℝ)/700)):=by ring
   _ ≤ (110592:ℝ)^2*(exp 11*(100*(7^8:ℝ)))^((7^8:ℝ)/7)*5760256 *
         (4*lam^(-(12:ℝ)/5)) :=
       mlml kc (mnn (mnn (by norm_num) (rpnn bg _)) (by norm_num))
   _ = ((110592:ℝ)^2*(exp 11*(100*(7^8:ℝ)))^((7^8:ℝ)/7)*5760256*4) *
         lam^(-(12:ℝ)/5):=by ring
   _ ≤ bourgainClvl*lam^(-(12:ℝ)/5) :=
       mlmr (Qo _ _) (rpnn b8.le _)
lemma bg_cs {ι : Type*} (N D:ℕ) (hN : 1≤ N) (hD : 2≤ D)
  (Q : Finset ℕ) (f1 : Q⊆Icc N (2*N))
  (i1 : ∀ q∈Q,∀ p∈q.primeFactors,D< p)
  (fm : (Q.card:ℝ)*sG D≤ 4*(N:ℝ))
  (S : Finset ι) (θ : ι→ℝ) (lam:ℝ) (b8 : 0< lam)
  (hS : ∀ r∈S,lam≤ ‖((sG D/(N:ℝ):ℝ):ℂ)*∑ q∈Q,eC ((q:ℝ)*θ r)‖) :
  ((S.card:ℝ)*lam)^2≤ 4*∑ r∈S,∑ s∈S,‖nHT D N (θ r - θ s)‖/(N:ℝ):=by
 have a4 : (0:ℝ)< N:=by positivity
 have b0 : 0< sG D:=sG_pos D (by omega)
 let z : ι→ℂ:=fun r=>((sG D/(N:ℝ):ℝ):ℂ)*∑ q∈Q,eC ((q:ℝ)*θ r)
 let c : ι→ℂ:=fun r=>if z r=0 then 1 else ((‖z r‖:ℝ):ℂ)/z r
 have ik : ∀ r∈S,‖c r‖=1:=fun r hr=>by
  have cq : z r≠0:=by intro h0;have:=hS r hr;simp only [z,h0,Xn] at this;linarith
  simp only [c,Qq cq,norm_div,norm_real,Real.norm_eq_abs,Qg (norm_pos_iff.mpr cq)]
  exact XK (norm_pos_iff.mpr cq).ne'
 have a56 : ∀ r∈S,c r*z r=((‖z r‖:ℝ):ℂ):=fun r hr=>by
  have cq : z r≠0:=by intro h0;have:=hS r hr;simp only [z,h0,Xn] at this;linarith
  simp only [c,Qq cq]
  exact div_mul_cancel₀ _ cq
 have d07 : (S.card:ℝ)*lam≤ (1/(N:ℝ))*∑ q∈Q,sG D*‖∑ r∈S,c r*eC ((q:ℝ)*θ r)‖:=by
  have h1 : (S.card:ℝ)*lam≤ ∑ r∈S,‖z r‖:=by
   rw [← nsmul_eq_mul,← sum_const]
   exact sls λ r hr↦ hS r hr
  have i0 : ((∑ r∈S,‖z r‖:ℝ):ℂ) =
    ((1/(N:ℝ):ℝ):ℂ)*∑ q∈Q,(sG D:ℂ)*∑ r∈S,c r*eC ((q:ℝ)*θ r):=by
   rw [ofReal_sum]
   calc ∑ r∈S,((‖z r‖:ℝ):ℂ)
       = ∑ r∈S,c r*z r:=scong rfl λ r hr↦ (a56 r hr).symm
     _ = ∑ r∈S,∑ q∈Q,((1/(N:ℝ):ℝ):ℂ)*((sG D:ℂ)*(c r*eC ((q:ℝ)*θ r))):=by
         refine scong rfl λ r _↦ ?_
         simp only [z,mul_sum]
         refine scong rfl λ q _↦ by push_cast;ring
     _ = ∑ q∈Q,∑ r∈S,((1/(N:ℝ):ℝ):ℂ)*((sG D:ℂ)*(c r*eC ((q:ℝ)*θ r))) :=
         sum_comm
     _ = ((1/(N:ℝ):ℝ):ℂ)*∑ q∈Q,(sG D:ℂ)*∑ r∈S,c r*eC ((q:ℝ)*θ r):=by
         rw [mul_sum]
         refine scong rfl λ q _↦ ?_
         rw [mul_sum,mul_sum]
  have g5:=congrArg Complex.re i0
  simp only [Complex.ofReal_re] at g5
  refine h1.trans ?_
  rw [g5]
  calc (((1/(N:ℝ):ℝ):ℂ)*∑ q∈Q,(sG D:ℂ)*∑ r∈S,c r*eC ((q:ℝ)*θ r)).re
      ≤ ‖((1/(N:ℝ):ℝ):ℂ)*∑ q∈Q,(sG D:ℂ)*∑ r∈S,c r*eC ((q:ℝ)*θ r)‖ :=
        Ze _
    _ = (1/(N:ℝ))*‖∑ q∈Q,(sG D:ℂ)*∑ r∈S,c r*eC ((q:ℝ)*θ r)‖:=by rw [norm_mul,norm_real,Real.norm_eq_abs,Qg (one_div_pos.mpr a4)]
    _ ≤ (1/(N:ℝ))*∑ q∈Q,‖(sG D:ℂ)*∑ r∈S,c r*eC ((q:ℝ)*θ r)‖ :=
        mlml (Qj _ _) (by positivity)
    _ = (1/(N:ℝ))*∑ q∈Q,sG D*‖∑ r∈S,c r*eC ((q:ℝ)*θ r)‖:=by
        congr 1;refine scong rfl λ q _↦ ?_
        rw [norm_mul,norm_real,Real.norm_eq_abs,Qg b0]
 have b2 : ((S.card:ℝ)*lam)^2 ≤
   ((Q.card:ℝ)*sG D/(N:ℝ)) *
   ((1/(N:ℝ))*∑ n∈Icc 0 (3*N),
    triWeight N n*sN D n*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2):=by
  have ij:=QJ Q
   (λ _↦ sqrt (sG D))
   (λ q↦ sqrt (sG D)*‖∑ r∈S,c r*eC ((q:ℝ)*θ r)‖)
  have h1 : ∑ q∈Q,sqrt (sG D)*(sqrt (sG D)*‖∑ r∈S,c r*eC ((q:ℝ)*θ r)‖) =
    ∑ q∈Q,sG D*‖∑ r∈S,c r*eC ((q:ℝ)*θ r)‖ :=
   scong rfl λ q _↦ by rw [← mul_assoc,Real.mul_self_sqrt b0.le]
  have h2 : ∑ _q∈Q,(sqrt (sG D))^2=(Q.card:ℝ)*sG D:=by rw [sum_const,nsmul_eq_mul,Zt b0.le]
  have h3 : ∑ q∈Q,(sqrt (sG D)*‖∑ r∈S,c r*eC ((q:ℝ)*θ r)‖)^2 ≤
    ∑ n∈Icc 0 (3*N),triWeight N n*sN D n*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2:=by
   have d21 : ∑ q∈Q,(sqrt (sG D)*‖∑ r∈S,c r*eC ((q:ℝ)*θ r)‖)^2 =
     ∑ q∈Q,triWeight N q*sN D q*‖∑ r∈S,c r*eC ((q:ℝ)*θ r)‖^2:=by
    refine scong rfl λ q hq↦ ?_
    have el:=f1 hq
    have c5 : 1≤ q:=by have:=(mem_Icc.mp el).1;omega
    rw [Z3,Zt b0.le,triWeight_eq_one_of_mem_Icc N q (by omega) el,
      sN_sift D q (by omega) c5 (i1 q hq),one_mul]
   rw [d21]
   refine slss (λ q hq↦ by
    have:=mem_Icc.mp (f1 hq);exact mem_Icc.mpr ⟨ZS _,by omega⟩)
    λ n _ _↦ mnn (mnn (triWeight_nonneg N n) (sN_nn D n (by omega))) (Qh _)
  rw [h1,h2] at ij
  have bm : 0≤ (1/(N:ℝ))*∑ q∈Q,sG D*‖∑ r∈S,c r*eC ((q:ℝ)*θ r)‖ :=
   mnn (by positivity) (snn λ _ _↦ mnn b0.le (nrmnn _))
  have d89 : 0≤ (S.card:ℝ)*lam:=by positivity
  calc ((S.card:ℝ)*lam)^2
      ≤ ((1/(N:ℝ))*∑ q∈Q,sG D*‖∑ r∈S,c r*eC ((q:ℝ)*θ r)‖)^2 :=
        Zm (by linarith) d07
    _ = (1/(N:ℝ)^2)*(∑ q∈Q,sG D*‖∑ r∈S,c r*eC ((q:ℝ)*θ r)‖)^2:=by ring
    _ ≤ (1/(N:ℝ)^2)*(((Q.card:ℝ)*sG D) *
          ∑ n∈Icc 0 (3*N),triWeight N n*sN D n*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2) :=
        mlml (ij.trans (mlml h3 (by positivity))) (by positivity)
    _ = ((Q.card:ℝ)*sG D/(N:ℝ)) *
          ((1/(N:ℝ))*∑ n∈Icc 0 (3*N),
            triWeight N n*sN D n*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2):=by ring
 have g7 : (1/(N:ℝ))*∑ n∈Icc 0 (3*N),
    triWeight N n*sN D n*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2 ≤
   ∑ r∈S,∑ s∈S,‖nHT D N (θ r - θ s)‖/(N:ℝ):=by
  have hC : ((∑ n∈Icc 0 (3*N),
     triWeight N n*sN D n*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2:ℝ):ℂ) =
    ∑ r∈S,∑ s∈S,c r*starRingEnd ℂ (c s)*nHT D N (θ r - θ s):=by
   rw [ofReal_sum]
   calc ∑ n∈Icc 0 (3*N),
         ((triWeight N n*sN D n*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2:ℝ):ℂ)
       = ∑ n∈Icc 0 (3*N),∑ r∈S,∑ s∈S,
           c r*starRingEnd ℂ (c s)*(((triWeight N n*sN D n:ℝ):ℂ)*eC ((n:ℝ)*(θ r - θ s))):=by
         refine scong rfl λ n _↦ ?_
         rw [ofReal_mul,sq_norm_eq_mul_conj,map_sum,sum_mul]
         simp_rw [mul_sum]
         refine scong rfl λ r _↦ scong rfl λ s _↦ ?_
         rw [Wb,eCj]
         have he : eC ((n:ℝ)*θ r)*eC (-((n:ℝ)*θ s))=eC ((n:ℝ)*(θ r - θ s)):=by rw [← eCa];congr 1;ring
         calc ((triWeight N n*sN D n:ℝ):ℂ) *
               (c r*eC ((n:ℝ)*θ r)*(starRingEnd ℂ (c s)*eC (-((n:ℝ)*θ s))))
             = c r*starRingEnd ℂ (c s)*(((triWeight N n*sN D n:ℝ):ℂ) *
                 (eC ((n:ℝ)*θ r)*eC (-((n:ℝ)*θ s)))):=by ring
           _ = c r*starRingEnd ℂ (c s)*(((triWeight N n*sN D n:ℝ):ℂ) *
                 eC ((n:ℝ)*(θ r - θ s))):=by rw [he]
     _ = ∑ r∈S,∑ n∈Icc 0 (3*N),∑ s∈S,
           c r*starRingEnd ℂ (c s)*(((triWeight N n*sN D n:ℝ):ℂ)*eC ((n:ℝ)*(θ r - θ s))) :=
         sum_comm
     _ = ∑ r∈S,∑ s∈S,∑ n∈Icc 0 (3*N),
           c r*starRingEnd ℂ (c s)*(((triWeight N n*sN D n:ℝ):ℂ)*eC ((n:ℝ)*(θ r - θ s))) :=
         scong rfl λ _ _↦ sum_comm
     _ = ∑ r∈S,∑ s∈S,c r*starRingEnd ℂ (c s)*nHT D N (θ r - θ s):=by
         refine scong rfl λ r _↦ scong rfl λ s _↦ ?_
         unfold nHT;rw [← mul_sum]
  have g5:=congrArg Complex.re hC
  simp only [Complex.ofReal_re] at g5
  have b4 : ∑ n∈Icc 0 (3*N),
     triWeight N n*sN D n*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2 ≤
    ∑ r∈S,∑ s∈S,‖nHT D N (θ r - θ s)‖:=by
   rw [g5]
   calc (∑ r∈S,∑ s∈S,c r*starRingEnd ℂ (c s)*nHT D N (θ r - θ s)).re
       ≤ ‖∑ r∈S,∑ s∈S,c r*starRingEnd ℂ (c s)*nHT D N (θ r - θ s)‖:=Ze _
     _ ≤ ∑ r∈S,‖∑ s∈S,c r*starRingEnd ℂ (c s)*nHT D N (θ r - θ s)‖:=Qj _ _
     _ ≤ ∑ r∈S,∑ s∈S,‖c r*starRingEnd ℂ (c s)*nHT D N (θ r - θ s)‖ :=
         sls λ _ _↦ Qj _ _
     _ = ∑ r∈S,∑ s∈S,‖nHT D N (θ r - θ s)‖:=by
         refine scong rfl λ r hr↦ scong rfl λ s hs↦ ?_
         rw [norm_mul,norm_mul,RCLike.norm_conj,ik r hr,ik s hs,one_mul,one_mul]
  calc (1/(N:ℝ))*∑ n∈Icc 0 (3*N),
        triWeight N n*sN D n*‖∑ r∈S,c r*eC ((n:ℝ)*θ r)‖^2
      ≤ (1/(N:ℝ))*∑ r∈S,∑ s∈S,‖nHT D N (θ r - θ s)‖ :=
        mlml b4 (by positivity)
    _ = ∑ r∈S,∑ s∈S,‖nHT D N (θ r - θ s)‖/(N:ℝ):=by
        rw [mul_sum]
        refine scong rfl λ r _↦ ?_
        rw [mul_sum]
        refine scong rfl λ s _↦ by ring
 have h4 : (Q.card:ℝ)*sG D/(N:ℝ)≤ 4:=(div_le_iff₀ a4).mpr fm
 refine b2.trans (mlm h4 g7 ?_ (by norm_num))
 exact mnn (by positivity) (snn λ n _ ↦
  mnn (mnn (triWeight_nonneg N n) (sN_nn D n (by omega))) (Qh _))
lemma bg_lvl {ι : Type*} (N:ℕ) (hN : bN0≤ N)
  (Q : Finset ℕ) (f1 : Q⊆Icc N (2*N))
  (i1 : ∀ q∈Q,∀ p∈q.primeFactors,sieveD N< p)
  (S : Finset ι) (θ : ι→ℝ)
  (f3 : ∀ r∈S,∀ s∈S,r≠s→1/(N:ℝ)≤ dI (θ r - θ s))
  (lam:ℝ) (b8 : 0< lam)
  (hS : ∀ r∈S,lam≤ ‖((sG (sieveD N)/(N:ℝ):ℝ):ℂ)*∑ q∈Q,eC ((q:ℝ)*θ r)‖) :
  (S.card:ℝ)≤ bourgainClvl*lam^(-(12:ℝ)/5):=by
 by_cases hS0 : S.card=0
 ·
  rw [hS0,Nat.cast_zero]
  exact mnn bourgainClvl_pos.le (rpnn b8.le _)
 have c04 : 0< S.card:=Qf hS0
 have xo : (0:ℝ)< S.card:=by positivity
 have j5 : 2^80≤ N:=bN0_ge.trans hN
 have a4 : (0:ℝ)< N:=by positivity
 have q5 : (1:ℝ)≤ N:=by exact_mod_cast (by omega : 1≤ N)
 set D:=sieveD N
 obtain ⟨s2,_,_,_,n3⟩:=sD_bd N j5
 have b0 : 0< sG D:=sG_pos D (by omega)
 have fm:=csG_le N hN Q f1 i1
 obtain ⟨r0,tt⟩:=card_pos.mp c04
 have m5 : lam≤ 4:=by
  have hr:=hS r0 tt
  rw [norm_mul,norm_real,Real.norm_eq_abs,Qg (X4 b0 a4)] at hr
  have f6 : ‖∑ q∈Q,eC ((q:ℝ)*θ r0)‖≤ Q.card:=by
   calc _ ≤ ∑ _q∈Q,‖eC ((_:ℝ)*θ r0)‖:=Qj _ _
     _ = Q.card:=by simp [neC]
  calc lam≤ (sG D/(N:ℝ))*‖∑ q∈Q,eC ((q:ℝ)*θ r0)‖:=hr
    _ ≤ (sG D/(N:ℝ))*Q.card:=mlml f6 (by positivity)
    _ = ((Q.card:ℝ)*sG D)/(N:ℝ):=by ring
    _ ≤ (4*(N:ℝ))/(N:ℝ):=dldr fm a4.le
    _ = 4:=by field_simp
 have e8 : 0< log N:=QK (by exact_mod_cast (by omega : 1< N))
 by_cases aw : lam≤ (log N)^(-10:ℝ)
 ·
  let a : ℕ→ℂ:=fun n=>if n∈Q then ((sG D/(N:ℝ):ℝ):ℂ) else 0
  have gw:=ls_prim S θ a N N (by omega) (by omega) f3
  have fi : ∀ r∈S,∑ n∈Icc N (2*N),a n*eC ((n:ℝ)*θ r) =
    ((sG D/(N:ℝ):ℝ):ℂ)*∑ q∈Q,eC ((q:ℝ)*θ r):=fun r _=>by
   simp only [a,ite_mul,zero_mul,← sum_filter]
   have fa : (Icc N (2*N)).filter (λ n↦ n∈Q)=Q:=by ext n;simp only [mem_filter];exact ⟨λ h↦ h.2,λ h↦ ⟨f1 h,h⟩⟩
   rw [fa,mul_sum]
  have ko : ∑ n∈Icc N (2*N),‖a n‖^2=(Q.card:ℝ)*(sG D/(N:ℝ))^2:=by
   have c0 : ∀ n∈Icc N (2*N),‖a n‖^2=if n∈Q then (sG D/(N:ℝ))^2 else 0:=fun n _=>by
    simp only [a];split_ifs
    · rw [norm_real,Real.norm_eq_abs,Qg (X4 b0 a4)]
    · simp
   rw [scong rfl c0,← sum_filter]
   have fa : (Icc N (2*N)).filter (λ n↦ n∈Q)=Q:=by ext n;simp only [mem_filter];exact ⟨λ h↦ h.2,λ h↦ ⟨f1 h,h⟩⟩
   rw [fa,sum_const,nsmul_eq_mul]
  have e1 : (S.card:ℝ)*lam^2≤ ∑ r∈S,‖∑ n∈Icc N (2*N),a n*eC ((n:ℝ)*θ r)‖^2:=by
   rw [← nsmul_eq_mul,← sum_const]
   refine sls λ r hr↦ ?_
   rw [fi r hr]
   exact Zm (by linarith [nrmnn (((sG D/(N:ℝ):ℝ):ℂ)*∑ q∈Q,eC ((q:ℝ)*θ r))]) (hS r hr)
  have a71 : (S.card:ℝ)*lam^2≤ 48*exp 11*log N:=by
   calc (S.card:ℝ)*lam^2
       ≤ (4*(N:ℝ)+8*(N:ℝ))*((Q.card:ℝ)*(sG D/(N:ℝ))^2):=by rw [← ko];exact e1.trans gw
     _ = 12*((Q.card:ℝ)*sG D/(N:ℝ))*sG D:=by
         have sx:=a4.ne';field_simp;ring
     _ ≤ 12*4*(exp 11*log N):=by
         have f4 : (Q.card:ℝ)*sG D/(N:ℝ)≤ 4:=(div_le_iff₀ a4).mpr fm
         exact mlm (mlml f4 (by norm_num)) n3 b0.le (by norm_num)
     _ = 48*exp 11*log N:=by ring
  have ri : log N≤ lam^(-(1:ℝ)/10):=by
   have h1 : lam^((1:ℝ)/10)≤ ((log N)^(-10:ℝ))^((1:ℝ)/10) :=
    rple b8.le aw (by norm_num)
   rw [← Qb e8.le] at h1
   norm_num at h1
   rw [rpow_neg_one] at h1
   have vu : lam^(-(1:ℝ)/10)=1/lam^((1:ℝ)/10):=by rw [neg_div,Qs b8.le,← one_div]
   rw [vu,le_div_iff₀ (rppos b8 _)]
   calc log N*lam^((1:ℝ)/10)≤ log N*(log N)⁻¹ :=
         mlml h1 e8.le
     _ = 1:=mul_inv_cancel₀ e8.ne'
  have rp : lam^(-(21:ℝ)/10)≤ 4*lam^(-(12:ℝ)/5):=by
   have m4 : (lam/4)^((3:ℝ)/10)≤ 1 :=
    WH (by positivity) ((Q5 (by norm_num)).mpr m5) (by norm_num)
   have h4 : (4:ℝ)^((3:ℝ)/10)≤ 4:=by
    calc (4:ℝ)^((3:ℝ)/10)≤ (4:ℝ)^(1:ℝ):=rplex (by norm_num) (by norm_num)
      _ = 4:=rpow_one 4
   have d0 : lam^((3:ℝ)/10)≤ 4:=by
    rw [ZC b8.le (by norm_num)] at m4
    have:=(Q5 (rppos (by norm_num : (0:ℝ)< 4) _)).mp m4
    linarith
   calc lam^(-(21:ℝ)/10)=lam^((3:ℝ)/10)*lam^(-(12:ℝ)/5):=by
         rw [← Qe b8];congr 1;norm_num
     _ ≤ 4*lam^(-(12:ℝ)/5):=mlmr d0 (rpnn b8.le _)
  have hR : (S.card:ℝ)≤ 48*exp 11*lam^(-(21:ℝ)/10):=by
   have rq : (lam^2)⁻¹=lam^(-2:ℝ):=by rw [← rpow_natCast,← Qs b8.le];norm_num
   calc (S.card:ℝ)=((S.card:ℝ)*lam^2)*(lam^2)⁻¹:=by field_simp
     _ ≤ (48*exp 11*log N)*(lam^2)⁻¹:=mlmr a71 (by positivity)
     _ ≤ (48*exp 11*lam^(-(1:ℝ)/10))*lam^(-2:ℝ):=by
         rw [rq]
         exact mlmr (mlml ri (by positivity)) (rpnn b8.le _)
     _ = 48*exp 11*(lam^(-(1:ℝ)/10)*lam^(-2:ℝ)):=by ring
     _ = 48*exp 11*lam^(-(21:ℝ)/10):=by rw [← Qe b8];congr 2;norm_num
  calc (S.card:ℝ)≤ 48*exp 11*lam^(-(21:ℝ)/10):=hR
    _ ≤ 48*exp 11*(4*lam^(-(12:ℝ)/5)):=mlml rp (by positivity)
    _ = (48*exp 11*4)*lam^(-(12:ℝ)/5):=by ring
    _ ≤ bourgainClvl*lam^(-(12:ℝ)/5) :=
        mlmr (Qr _ _) (rpnn b8.le _)
 ·
  push Not at aw
  have a48 : ((S.card:ℝ)*lam)^2≤ 4*∑ r∈S,∑ s∈S,‖nHT D N (θ r - θ s)‖/(N:ℝ) :=
   bg_cs N D (by omega) s2 Q f1 i1 fm S θ lam b8 hS
  set Q₁:=Nat.ceil ((5760000:ℝ)/lam^4)
  have bb : (5760000:ℝ)/lam^4≤ Q₁:=ZT _
  have x2 : 2≤ Q₁:=by
   have b68 : lam^4≤ 256:=by
    calc lam^4≤ 4^4:=plpl b8.le m5 4
      _ = 256:=by norm_num
   have d33 : (2:ℝ)≤ (5760000:ℝ)/lam^4:=by rw [le_div_iff₀ (Z2 b8 4)];linarith
   exact_mod_cast d33.trans bb
  have ba : (Q₁:ℝ)≤ 5760256/lam^4:=by
   have b3 : (Q₁:ℝ)< (5760000:ℝ)/lam^4+1:=Nat.ceil_lt_add_one (by positivity)
   have b68 : lam^4≤ 256:=by
    calc lam^4≤ 4^4:=plpl b8.le m5 4
      _ = 256:=by norm_num
   have h1 : (1:ℝ)≤ 256/lam^4:=(le_div_iff₀ (Z2 b8 4)).mpr (by linarith)
   have fh : (5760000:ℝ)/lam^4+256/lam^4=5760256/lam^4:=by ring
   linarith
  have p5 : lam⁻¹≤ (log N)^(10:ℕ):=by
   have h1 : (log N)^(-10:ℝ)=((log N)^(10:ℕ))⁻¹:=by rw [← rpow_natCast,← Qs e8.le];norm_num
   rw [h1] at aw
   have b51 : 0< ((log N)^(10:ℕ))⁻¹:=Wd.mpr (Z2 e8 10)
   have:=inv_anti₀ b51 aw.le
   rwa [XF] at this
  have kr : (Q₁:ℝ)≤ 5760256*(log N)^(40:ℕ):=by
   calc (Q₁:ℝ)≤ 5760256/lam^4:=ba
     _ = 5760256*(lam⁻¹)^4:=by rw [Xo,div_eq_mul_inv]
     _ ≤ 5760256*((log N)^(10:ℕ))^4 :=
         mlml (plpl (by positivity) p5 4) (by norm_num)
     _ = 5760256*(log N)^(40:ℕ):=by ring
  have pm : ∑ r∈S,∑ s∈S,‖nHT D N (θ r - θ s)‖/(N:ℝ) ≤
    144*(4*wQ Q₁ 0/(N:ℝ)*(S.card:ℝ)^2 +
     96*(S.card:ℝ)^((9:ℝ)/8)*(exp 11*log Q₁)^((7^8:ℝ)/8)) +
    (S.card:ℝ)^2*(75/sqrt Q₁+(N:ℝ)^(-(1:ℝ)/6)):=by
   set C_err:ℝ:= 75/sqrt Q₁+(N:ℝ)^(-(1:ℝ)/6)
   have x7 : ∑ r∈S,∑ s∈S,‖nHT D N (θ r - θ s)‖/(N:ℝ) ≤
     ∑ r∈S,∑ s∈S,(144*∑ j∈range (Nat.log 2 N+2),
       (4:ℝ)⁻¹^j*bourgainPsi Q₁ (max 1 (N/2^j)) (θ r - θ s)+C_err) :=
    sls λ r _↦ sls λ s _↦ by
     simpa only [D,C_err,add_assoc] using norm_nuHatTri_div_le_bourgain N Q₁ hN x2 (θ r - θ s)
   refine x7.trans ?_
   simp_rw [sum_add_distrib]
   have ki : ∑ _r∈S,∑ _s∈S,C_err=(S.card:ℝ)^2*C_err:=by simp [sum_const,nsmul_eq_mul];ring
   rw [ki]
   refine ala ?_ le_rfl
   have h9 : ∑ r∈S,∑ s∈S,144*∑ j∈range (Nat.log 2 N+2),
      (4:ℝ)⁻¹^j*bourgainPsi Q₁ (max 1 (N/2^j)) (θ r - θ s) =
     144*∑ j∈range (Nat.log 2 N+2),(4:ℝ)⁻¹^j *
      ∑ r∈S,∑ s∈S,bourgainPsi Q₁ (max 1 (N/2^j)) (θ r - θ s):=by
    simp_rw [← mul_sum]
    congr 1
    calc ∑ r∈S,∑ s∈S,∑ j∈range (Nat.log 2 N+2),
          (4:ℝ)⁻¹^j*bourgainPsi Q₁ (max 1 (N/2^j)) (θ r - θ s)
        = ∑ r∈S,∑ j∈range (Nat.log 2 N+2),∑ s∈S,
          (4:ℝ)⁻¹^j*bourgainPsi Q₁ (max 1 (N/2^j)) (θ r - θ s) :=
          scong rfl λ _ _↦ sum_comm
      _ = ∑ j∈range (Nat.log 2 N+2),∑ r∈S,∑ s∈S,
          (4:ℝ)⁻¹^j*bourgainPsi Q₁ (max 1 (N/2^j)) (θ r - θ s):=sum_comm
      _ = _:=by
          refine scong rfl λ j _↦ ?_
          simp_rw [← mul_sum]
   rw [h9]
   refine mlml ?_ (by norm_num)
   have a27 : ∑ j∈range (Nat.log 2 N+2),((2:ℝ)⁻¹)^j≤ 2:=by
    rw [ZR (by norm_num : (2:ℝ)⁻¹≠1)]
    have f5 : (0:ℝ)≤ ((2:ℝ)⁻¹)^(Nat.log 2 N+2):=by positivity
    have qn : (((2:ℝ)⁻¹)^(Nat.log 2 N+2) - 1)/((2:ℝ)⁻¹ - 1) =
      2*(1 - ((2:ℝ)⁻¹)^(Nat.log 2 N+2)):=by ring
    linarith only [f5,qn]
   have uy : ∀ j∈range (Nat.log 2 N+2),
     (4:ℝ)⁻¹^j*∑ r∈S,∑ s∈S,bourgainPsi Q₁ (max 1 (N/2^j)) (θ r - θ s) ≤
     ((2:ℝ)⁻¹)^j*(2*wQ Q₁ 0/(N:ℝ)*(S.card:ℝ)^2 +
      48*(S.card:ℝ)^((9:ℝ)/8)*(exp 11*log Q₁)^((7^8:ℝ)/8)):=by
    intro j _
    set M:=max 1 (N/2^j)
    have fo : 1≤ M:=Qr _ _
    have ip : M≤ N:=max_le (by omega) (QW N _)
    have c87:=bg_psi_le S θ N M Q₁ fo ip x2 f3
    have hNM : (N:ℝ)/(M:ℝ)≤ 2*(2:ℝ)^j:=div_max_one_div_pow_two_le N j (by omega)
    have a06 : (4:ℝ)⁻¹^j*(wQ Q₁ 0/(M:ℝ))≤ ((2:ℝ)⁻¹)^j*(2*wQ Q₁ 0/(N:ℝ)):=by
     have h1M : 1/(M:ℝ)≤ 2*(2:ℝ)^j/(N:ℝ):=by
      rw [div_le_div_iff₀ (by positivity) a4,one_mul]
      exact (div_le_iff₀ (by positivity)).mp hNM
     have h42 : (4:ℝ)⁻¹^j*(2:ℝ)^j=((2:ℝ)⁻¹)^j:=by rw [← Z3];congr 1;norm_num
     calc (4:ℝ)⁻¹^j*(wQ Q₁ 0/(M:ℝ))
         = (4:ℝ)⁻¹^j*wQ Q₁ 0*(1/(M:ℝ)):=by ring
       _ ≤ (4:ℝ)⁻¹^j*wQ Q₁ 0*(2*(2:ℝ)^j/(N:ℝ)) :=
           mlml h1M (mnn (by positivity) (wQ_nonneg _ _))
       _ = ((4:ℝ)⁻¹^j*(2:ℝ)^j)*(2*wQ Q₁ 0/(N:ℝ)):=by ring
       _ = ((2:ℝ)⁻¹)^j*(2*wQ Q₁ 0/(N:ℝ)):=by rw [h42]
    have a05 : (4:ℝ)⁻¹^j*(2*(12*(N:ℝ)/(M:ℝ))^((7:ℝ)/8))≤ ((2:ℝ)⁻¹)^j*48:=by
     have bj : (12*(N:ℝ)/(M:ℝ))^((7:ℝ)/8)≤ (24:ℝ)*(2:ℝ)^j:=by
      calc (12*(N:ℝ)/(M:ℝ))^((7:ℝ)/8)
          = (12*((N:ℝ)/(M:ℝ)))^((7:ℝ)/8):=by ring_nf
        _ ≤ (24*(2:ℝ)^j)^((7:ℝ)/8) :=
            rple (by positivity) (by linarith) (by norm_num)
        _ ≤ (24*(2:ℝ)^j)^(1:ℝ) :=
            rplex (by
              have : (1:ℝ)≤ (2:ℝ)^j:=one_le_pow₀ (by norm_num)
              linarith) (by norm_num)
        _ = 24*(2:ℝ)^j:=rpow_one _
     have h42 : (4:ℝ)⁻¹^j*(2:ℝ)^j=((2:ℝ)⁻¹)^j:=by rw [← Z3];congr 1;norm_num
     calc (4:ℝ)⁻¹^j*(2*(12*(N:ℝ)/(M:ℝ))^((7:ℝ)/8))
         ≤ (4:ℝ)⁻¹^j*(2*(24*(2:ℝ)^j)) :=
           mlml (mlml bj (by norm_num)) (by positivity)
       _ = ((4:ℝ)⁻¹^j*(2:ℝ)^j)*48:=by ring
       _ = ((2:ℝ)⁻¹)^j*48:=by rw [h42]
    have v4 : 0≤ log Q₁:=Q8 (by exact_mod_cast (by omega : 1≤ Q₁))
    have kt : 0≤ (S.card:ℝ)^((9:ℝ)/8)*(exp 11*log Q₁)^((7^8:ℝ)/8) :=
     mnn (rpnn (ncnn _) _) (rpnn (mnn (QY 11).le v4) _)
    calc (4:ℝ)⁻¹^j*∑ r∈S,∑ s∈S,bourgainPsi Q₁ M (θ r - θ s)
        ≤ (4:ℝ)⁻¹^j*((wQ Q₁ 0/(M:ℝ))*(S.card:ℝ)^2 +
            2*(12*(N:ℝ)/(M:ℝ))^((7:ℝ)/8)*(S.card:ℝ)^((9:ℝ)/8) *
              (exp 11*log Q₁)^((7^8:ℝ)/8)) :=
          mlml c87 (by positivity)
      _ = ((4:ℝ)⁻¹^j*(wQ Q₁ 0/(M:ℝ)))*(S.card:ℝ)^2 +
          ((4:ℝ)⁻¹^j*(2*(12*(N:ℝ)/(M:ℝ))^((7:ℝ)/8))) *
            ((S.card:ℝ)^((9:ℝ)/8)*(exp 11*log Q₁)^((7^8:ℝ)/8)):=by ring
      _ ≤ (((2:ℝ)⁻¹)^j*(2*wQ Q₁ 0/(N:ℝ)))*(S.card:ℝ)^2 +
          (((2:ℝ)⁻¹)^j*48) *
            ((S.card:ℝ)^((9:ℝ)/8)*(exp 11*log Q₁)^((7^8:ℝ)/8)) :=
          ala (mlmr a06 (Qh _))
            (mlmr a05 kt)
      _ = _:=by ring
   calc ∑ j∈range (Nat.log 2 N+2),
         (4:ℝ)⁻¹^j*∑ r∈S,∑ s∈S,bourgainPsi Q₁ (max 1 (N/2^j)) (θ r - θ s)
       ≤ ∑ j∈range (Nat.log 2 N+2),
           ((2:ℝ)⁻¹)^j*(2*wQ Q₁ 0/(N:ℝ)*(S.card:ℝ)^2 +
             48*(S.card:ℝ)^((9:ℝ)/8)*(exp 11*log Q₁)^((7^8:ℝ)/8)) :=
         sls uy
     _ = (∑ j∈range (Nat.log 2 N+2),((2:ℝ)⁻¹)^j) *
           (2*wQ Q₁ 0/(N:ℝ)*(S.card:ℝ)^2 +
             48*(S.card:ℝ)^((9:ℝ)/8)*(exp 11*log Q₁)^((7^8:ℝ)/8)) :=
         (sum_mul _ _ _).symm
     _ ≤ 2*(2*wQ Q₁ 0/(N:ℝ)*(S.card:ℝ)^2 +
           48*(S.card:ℝ)^((9:ℝ)/8)*(exp 11*log Q₁)^((7^8:ℝ)/8)):=by
         refine mlmr a27 ?_
         have v4 : 0≤ log Q₁:=Q8 (by exact_mod_cast (by omega : 1≤ Q₁))
         exact add_nonneg (mnn (dnn (mnn (by norm_num) (wQ_nonneg _ _)) a4.le) (Qh _))
           (mnn (mnn (by norm_num) (rpnn (ncnn _) _))
             (rpnn (mnn (QY 11).le v4) _))
     _ = 4*wQ Q₁ 0/(N:ℝ)*(S.card:ℝ)^2 +
           96*(S.card:ℝ)^((9:ℝ)/8)*(exp 11*log Q₁)^((7^8:ℝ)/8):=by ring
  have b84 : 4*(75/sqrt Q₁)≤ lam^2/8:=by
   have c78 : 2400/lam^2≤ sqrt Q₁:=by
    calc 2400/lam^2=sqrt ((2400/lam^2)^2):=(Real.sqrt_sq (by positivity)).symm
      _ = sqrt ((5760000:ℝ)/lam^4):=by congr 1;ring
      _ ≤ sqrt Q₁:=X5 bb
   calc 4*(75/sqrt Q₁)=300/sqrt Q₁:=by ring
     _ ≤ 300/(2400/lam^2):=dldl (by norm_num) (by positivity) c78
     _ = lam^2/8:=by field_simp;ring
  have b83 : 4*(N:ℝ)^(-(1:ℝ)/6)≤ lam^2/8:=by
   have e26 : (log N)^(20:ℕ)≤ (200:ℝ)^(20:ℕ)*(N:ℝ)^((1:ℝ)/10):=by
    have hl:=rlog_rp q5 (by norm_num : (0:ℝ)< 1/200)
    have hNp : ((N:ℝ)^((1:ℝ)/200))^(20:ℕ)=(N:ℝ)^((1:ℝ)/10):=by rw [← rpow_natCast,← Qb a4.le];norm_num
    calc (log N)^(20:ℕ)≤ ((N:ℝ)^((1:ℝ)/200)/(1/200))^(20:ℕ) :=
          plpl e8.le hl 20
      _ = (200:ℝ)^(20:ℕ)*((N:ℝ)^((1:ℝ)/200))^(20:ℕ):=by ring
      _ = (200:ℝ)^(20:ℕ)*(N:ℝ)^((1:ℝ)/10):=by rw [hNp]
   have a78 : (32:ℝ)*(200:ℝ)^(20:ℕ)≤ (N:ℝ)^((1:ℝ)/15):=by
    set K:ℝ:= (32:ℝ)*(200:ℝ)^(20:ℕ)
    have t6 : K^(15:ℕ)≤ (N:ℝ):=by
     have h1 : Nat.ceil (K^(15:ℕ))≤ N :=
      ((Qr _ _).trans ((Qo _ _).trans (Qo _ _))).trans hN
     exact (ZT _).trans (by exact_mod_cast h1)
    calc K=(K^(15:ℕ))^((1:ℝ)/15):=by
          rw [← rpow_natCast,← Qb (by positivity)];norm_num
      _ ≤ (N:ℝ)^((1:ℝ)/15):=rple (by positivity) t6 (by norm_num)
   have h32 : 32*(log N)^(20:ℕ)≤ (N:ℝ)^((1:ℝ)/6):=by
    calc 32*(log N)^(20:ℕ)≤ (32*(200:ℝ)^(20:ℕ))*(N:ℝ)^((1:ℝ)/10):=by linarith
      _ ≤ (N:ℝ)^((1:ℝ)/15)*(N:ℝ)^((1:ℝ)/10):=mlmr a78 (by positivity)
      _ = (N:ℝ)^((1:ℝ)/6):=by rw [← Qe a4];norm_num
   have y5 : ((log N)^(20:ℕ))⁻¹≤ lam^2:=by
    have al : (lam^2)⁻¹≤ (log N)^(20:ℕ):=by
     calc (lam^2)⁻¹=(lam⁻¹)^2:=(Xo lam 2).symm
       _ ≤ ((log N)^(10:ℕ))^2:=plpl (by positivity) p5 2
       _ = (log N)^(20:ℕ):=by ring
    have:=inv_anti₀ (Wd.mpr (Z2 b8 2)) al
    rwa [XF] at this
   have f4 : (N:ℝ)^(-(1:ℝ)/6)=((N:ℝ)^((1:ℝ)/6))⁻¹:=by rw [neg_div,Qs a4.le]
   rw [f4]
   calc 4*((N:ℝ)^((1:ℝ)/6))⁻¹≤ 4*(32*(log N)^(20:ℕ))⁻¹ :=
         mlml (inv_anti₀ (by positivity) h32) (by norm_num)
     _ = ((log N)^(20:ℕ))⁻¹/8:=by ring
     _ ≤ lam^2/8:=dldr y5 (by norm_num)
  have b82 : 4*(144*(4*wQ Q₁ 0/(N:ℝ)))≤ lam^2/8:=by
   have wl : (log N)^(100:ℕ)≤ (200:ℝ)^(100:ℕ)*(N:ℝ)^((1:ℝ)/2):=by
    have hl:=rlog_rp q5 (by norm_num : (0:ℝ)< 1/200)
    have hNp : ((N:ℝ)^((1:ℝ)/200))^(100:ℕ)=(N:ℝ)^((1:ℝ)/2):=by rw [← rpow_natCast,← Qb a4.le];norm_num
    calc (log N)^(100:ℕ)≤ ((N:ℝ)^((1:ℝ)/200)/(1/200))^(100:ℕ) :=
          plpl e8.le hl 100
      _ = (200:ℝ)^(100:ℕ)*((N:ℝ)^((1:ℝ)/200))^(100:ℕ):=by ring
      _ = (200:ℝ)^(100:ℕ)*(N:ℝ)^((1:ℝ)/2):=by rw [hNp]
   have d37 : (100000:ℝ)*(5760256:ℝ)^(2:ℕ)*(200:ℝ)^(100:ℕ)≤ (N:ℝ)^((1:ℝ)/2):=by
    set K:ℝ:= (100000:ℝ)*(5760256:ℝ)^(2:ℕ)*(200:ℝ)^(100:ℕ)
    have t6 : K^(2:ℕ)≤ (N:ℝ):=by
     have h1 : Nat.ceil (K^(2:ℕ))≤ N :=
      ((Qo _ _).trans ((Qo _ _).trans (Qo _ _))).trans hN
     exact (ZT _).trans (by exact_mod_cast h1)
    calc K=(K^(2:ℕ))^((1:ℝ)/2):=by
          rw [← rpow_natCast,← Qb (by positivity)];norm_num
      _ ≤ (N:ℝ)^((1:ℝ)/2):=rple (by positivity) t6 (by norm_num)
   have b94 : 100000*(5760256:ℝ)^2*(log N)^(100:ℕ)≤ (N:ℝ):=by
    calc 100000*(5760256:ℝ)^2*(log N)^(100:ℕ)
        ≤ (100000*(5760256:ℝ)^2*(200:ℝ)^(100:ℕ))*(N:ℝ)^((1:ℝ)/2):=by
          have:=mlml wl (show (0:ℝ)≤ 100000*(5760256:ℝ)^2 by positivity)
          linarith
      _ ≤ (N:ℝ)^((1:ℝ)/2)*(N:ℝ)^((1:ℝ)/2):=mlmr d37 (by positivity)
      _ = (N:ℝ):=by rw [← Qe a4];norm_num
   have y5 : ((log N)^(20:ℕ))⁻¹≤ lam^2:=by
    have al : (lam^2)⁻¹≤ (log N)^(20:ℕ):=by
     calc (lam^2)⁻¹=(lam⁻¹)^2:=(Xo lam 2).symm
       _ ≤ ((log N)^(10:ℕ))^2:=plpl (by positivity) p5 2
       _ = (log N)^(20:ℕ):=by ring
    have:=inv_anti₀ (Wd.mpr (Z2 b8 2)) al
    rwa [XF] at this
   have f18 : (Q₁:ℝ)^2≤ (5760256:ℝ)^2*(log N)^(80:ℕ):=by
    calc (Q₁:ℝ)^2≤ (5760256*(log N)^(40:ℕ))^2:=plpl (by positivity) kr 2
      _ = (5760256:ℝ)^2*(log N)^(80:ℕ):=by ring
   calc 4*(144*(4*wQ Q₁ 0/(N:ℝ)))
       ≤ 4*(144*(4*(5*(Q₁:ℝ)^2)/(N:ℝ))):=by gcongr;exact wQ_zero_le Q₁
     _ = 11520*(Q₁:ℝ)^2/(N:ℝ):=by ring
     _ ≤ 11520*((5760256:ℝ)^2*(log N)^(80:ℕ))/(N:ℝ):=by gcongr
     _ ≤ (100000/8)*(5760256:ℝ)^2*(log N)^(80:ℕ)/(N:ℝ):=by
         have f5 : (0:ℝ)≤ (5760256:ℝ)^2*(log N)^(80:ℕ)/(N:ℝ):=by positivity
         have h1 : 11520*((5760256:ℝ)^2*(log N)^(80:ℕ))/(N:ℝ) =
             11520*((5760256:ℝ)^2*(log N)^(80:ℕ)/(N:ℝ)):=by ring
         have h2 : (100000/8)*(5760256:ℝ)^2*(log N)^(80:ℕ)/(N:ℝ) =
             (100000/8)*((5760256:ℝ)^2*(log N)^(80:ℕ)/(N:ℝ)):=by ring
         rw [h1,h2];nlinarith
     _ ≤ ((log N)^(20:ℕ))⁻¹/8:=by
         rw [div_le_div_iff₀ a4 (by norm_num)]
         have a96 : (log N)^(80:ℕ)*(log N)^(20:ℕ)=(log N)^(100:ℕ):=by ring
         have a6 : (log N)^(20:ℕ)≠0:=(Z2 e8 20).ne'
         have b1 : 100000*(5760256:ℝ)^2*(log N)^(80:ℕ)*(log N)^(20:ℕ)≤ (N:ℝ):=by rw [mul_assoc,a96];exact b94
         calc 100000/8*(5760256:ℝ)^2*(log N)^(80:ℕ)*8
             = 100000*(5760256:ℝ)^2*(log N)^(80:ℕ):=by ring
           _ ≤ (N:ℝ)/(log N)^(20:ℕ):=(le_div_iff₀ (Z2 e8 20)).mpr b1
           _ = ((log N)^(20:ℕ))⁻¹*(N:ℝ):=by rw [div_eq_mul_inv,mul_comm]
     _ ≤ lam^2/8:=dldr y5 (by norm_num)
  have gu : (S.card:ℝ)^2*lam^2 ≤
    110592*(S.card:ℝ)^((9:ℝ)/8)*(exp 11*log Q₁)^((7^8:ℝ)/8):=by
   have e9:=a48.trans (mlml pm (by norm_num))
   have zh : ((S.card:ℝ)*lam)^2=(S.card:ℝ)^2*lam^2:=by ring
   rw [zh] at e9
   have y6 : 4*(144*(4*wQ Q₁ 0/(N:ℝ)))+4*(75/sqrt Q₁)+4*(N:ℝ)^(-(1:ℝ)/6) ≤
     (1/2)*lam^2:=by linarith only [b84,b83,b82,Qh lam]
   have a36 : (S.card:ℝ)^2*(4*(144*(4*wQ Q₁ 0/(N:ℝ)))+4*(75/sqrt Q₁)+4*(N:ℝ)^(-(1:ℝ)/6)) ≤
     (1/2)*((S.card:ℝ)^2*lam^2):=by
    have h1:=mlml y6 (Qh (S.card:ℝ))
    linarith only [h1]
   linarith only [e9,a36]
  exact bg_lvlf (S.card:ℝ) lam Q₁ xo b8 m5 x2 ba gu
noncomputable def bCr:ℝ:=
 bourgainClvl*16/(1 - (2:ℝ)^(-(1:ℝ)/10))
lemma bCr_pos : 0< bCr:=by
 unfold bCr
 have b3 : (2:ℝ)^(-(1:ℝ)/10)< 1:=by
  calc (2:ℝ)^(-(1:ℝ)/10)< (2:ℝ)^(0:ℝ):=Qn (by norm_num) (by norm_num)
    _ = 1:=Xk 2
 exact X4 (QU bourgainClvl_pos (by norm_num)) (by linarith)
lemma bg_rest {ι : Type*} (N:ℕ) (hN : bN0≤ N)
  (Q : Finset ℕ) (f1 : Q⊆Icc N (2*N))
  (i1 : ∀ q∈Q,∀ p∈q.primeFactors,sieveD N< p)
  (S : Finset ι) (θ : ι→ℝ)
  (f3 : ∀ r∈S,∀ s∈S,r≠s→1/(N:ℝ)≤ dI (θ r - θ s)) :
  ∑ r∈S,‖((sG (sieveD N)/(N:ℝ):ℝ):ℂ)*∑ q∈Q,eC ((q:ℝ)*θ r)‖^((5:ℝ)/2) ≤
   bCr:=by
 have j5 : 2^80≤ N:=bN0_ge.trans hN
 have a4 : (0:ℝ)< N:=by positivity
 set D:=sieveD N
 obtain ⟨s2,_,_,_,_⟩:=sD_bd N j5
 have b0 : 0< sG D:=sG_pos D (by omega)
 have fm:=csG_le N hN Q f1 i1
 let x : ι→ℝ:=fun r=>‖((sG D/(N:ℝ):ℝ):ℂ)*∑ q∈Q,eC ((q:ℝ)*θ r)‖
 have yq : ∀ r∈S,x r≤ 4:=fun r _=>by
  simp only [x,norm_mul,norm_real,Real.norm_eq_abs,Qg (X4 b0 a4)]
  have f6 : ‖∑ q∈Q,eC ((q:ℝ)*θ r)‖≤ Q.card:=by
   calc _ ≤ ∑ _q∈Q,‖eC ((_:ℝ)*θ r)‖:=Qj _ _
     _ = Q.card:=by simp [neC]
  calc (sG D/(N:ℝ))*‖∑ q∈Q,eC ((q:ℝ)*θ r)‖
      ≤ (sG D/(N:ℝ))*Q.card:=mlml f6 (by positivity)
    _ = ((Q.card:ℝ)*sG D)/(N:ℝ):=by ring
    _ ≤ (4*(N:ℝ))/(N:ℝ):=dldr fm a4.le
    _ = 4:=by field_simp
 set Spos:=S.filter (λ r↦ 0< x r)
 have a42 : ∑ r∈S,(x r)^((5:ℝ)/2)=∑ r∈Spos,(x r)^((5:ℝ)/2):=by
  symm
  refine XH (Xi _ _) λ r hr c6↦ ?_
  have mb : x r=0:=ZD (W0.mp λ hp↦ c6 (Qa.mpr ⟨hr,hp⟩)) (nrmnn _)
  rw [mb,Real.zero_rpow (by norm_num)]
 rw [show (∑ r∈S,‖((sG D/(N:ℝ):ℝ):ℂ)*∑ q∈Q,eC ((q:ℝ)*θ r)‖^((5:ℝ)/2)) =
   ∑ r∈Spos,(x r)^((5:ℝ)/2) from a42]
 by_cases ci : Spos=∅
 · rw [ci,Finset.sum_empty];exact bCr_pos.le
 have a6 : Spos.Nonempty:=Finset.nonempty_iff_ne_empty.mpr ci
 obtain ⟨rmin,b33,bw⟩:=Spos.exists_min_image x a6
 have ky : 0< x rmin:=(Qa.mp b33).2
 obtain ⟨K_max,a84⟩:=exists_nat_gt (4/x rmin)
 have rg : ∀ r∈Spos,4*((2:ℝ)⁻¹)^(K_max+1)< x r:=fun r hr=>by
  have hxr : x rmin≤ x r:=bw r hr
  have k8 : (K_max:ℝ)< (2:ℝ)^(K_max+1):=by
   have : K_max< 2^(K_max+1):=(Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
   exact_mod_cast this
  have b3 : 4/x rmin< (2:ℝ)^(K_max+1):=a84.trans k8
  have h1 : 4*((2:ℝ)⁻¹)^(K_max+1)< x rmin:=by
   rw [Xo,← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
   have:=(div_lt_iff₀ ky).mp b3
   linarith
  exact h1.trans_le hxr
 let bucket (k:ℕ) : Finset ι :=
  Spos.filter (λ r↦ 4*((2:ℝ)⁻¹)^(k+1)< x r∧x r≤ 4*((2:ℝ)⁻¹)^k)
 have d30 : Spos⊆(range (K_max+1)).biUnion bucket:=by
  intro r hr
  have j1 : ∃ k≤ K_max,4*((2:ℝ)⁻¹)^(k+1)< x r:=⟨K_max,le_rfl,rg r hr⟩
  set k:=Nat.find j1
  have ho:=Nat.find_spec j1
  have b73 : k≤ K_max:=ho.1
  have b74 : 4*((2:ℝ)⁻¹)^(k+1)< x r:=ho.2
  have rr : x r≤ 4*((2:ℝ)⁻¹)^k:=by
   rcases W9 k with ns | b69
   · rw [ns,pow_zero,mul_one];exact yq r (Qa.mp hr).1
   ·
    have c6:=Nat.find_min j1 (show k - 1< k by omega)
    push Not at c6
    have b4:=c6 (by omega)
    rwa [W5 b69] at b4
  exact mem_biUnion.mpr ⟨k,QD.mpr (by omega),Qa.mpr ⟨hr,b74,rr⟩⟩
 have dx : ∑ r∈Spos,(x r)^((5:ℝ)/2) ≤
   ∑ k∈range (K_max+1),∑ r∈bucket k,(x r)^((5:ℝ)/2):=by
  have kn : ∀ s : Finset ℕ,∑ r∈s.biUnion bucket,(x r)^((5:ℝ)/2) ≤
    ∑ k∈s,∑ r∈bucket k,(x r)^((5:ℝ)/2):=by
   intro s
   induction s using Finset.induction_on with
   | empty=>simp
   | insert a s ha ih =>
    rw [Finset.biUnion_insert,Q4 ha]
    have hu:=Wm (s₁:=bucket a) (s₂:=s.biUnion bucket) (f:=fun r=>(x r)^((5:ℝ)/2))
    have f5 : 0≤ ∑ r∈bucket a ∩ s.biUnion bucket,(x r)^((5:ℝ)/2) :=
     snn λ _ _↦ rpnn (nrmnn _) _
    linarith
  calc ∑ r∈Spos,(x r)^((5:ℝ)/2)
      ≤ ∑ r∈(range (K_max+1)).biUnion bucket,(x r)^((5:ℝ)/2) :=
        slss d30 λ _ _ _↦ rpnn (nrmnn _) _
    _ ≤ ∑ k∈range (K_max+1),∑ r∈bucket k,(x r)^((5:ℝ)/2):=kn _
 have km : ∀ k∈range (K_max+1),
   ∑ r∈bucket k,(x r)^((5:ℝ)/2) ≤
   bourgainClvl*16*((2:ℝ)^(-(1:ℝ)/10))^k:=by
  intro k _
  set lamk:ℝ:= 4*((2:ℝ)⁻¹)^(k+1)
  have v5 : 0< lamk:=by positivity
  have e5:=bg_lvl N hN Q f1 i1 (bucket k) θ
   (λ r hr s hs a6↦ f3 r (Qa.mp (Qa.mp hr).1).1 s (Qa.mp (Qa.mp hs).1).1 a6)
   lamk v5 (λ r hr↦ (Qa.mp hr).2.1.le)
  have ys : ∀ r∈bucket k,(x r)^((5:ℝ)/2)≤ (2*lamk)^((5:ℝ)/2):=fun r hr=>by
   have h1:=(Qa.mp hr).2.2
   have h2 : 4*((2:ℝ)⁻¹)^k=2*lamk:=by simp only [lamk,ZW];ring
   rw [h2] at h1
   exact rple (nrmnn _) h1 (by norm_num)
  have mx : lamk^(-(12:ℝ)/5)*(2*lamk)^((5:ℝ)/2)≤ 16*((2:ℝ)^(-(1:ℝ)/10))^k:=by
   rw [QS (by norm_num) v5.le]
   have h25 : (2:ℝ)^((5:ℝ)/2)*(4:ℝ)^((1:ℝ)/10)≤ 16:=by
    have h1 : (2:ℝ)^((5:ℝ)/2)≤ 8:=by
     calc (2:ℝ)^((5:ℝ)/2)≤ (2:ℝ)^(3:ℝ):=rplex (by norm_num) (by norm_num)
       _ = 8:=by norm_num
    have h2 : (4:ℝ)^((1:ℝ)/10)≤ 2:=by
     calc (4:ℝ)^((1:ℝ)/10)≤ (4:ℝ)^((1:ℝ)/2):=rplex (by norm_num) (by norm_num)
       _ = 2:=by rw [← sqrt_eq_rpow];norm_num
    calc (2:ℝ)^((5:ℝ)/2)*(4:ℝ)^((1:ℝ)/10)
        ≤ 8*2:=mlm h1 h2 (rpnn (by norm_num) _) (by norm_num)
      _ = 16:=by norm_num
   have ro : lamk^((1:ℝ)/10)≤ (4:ℝ)^((1:ℝ)/10)*((2:ℝ)^(-(1:ℝ)/10))^k:=by
    simp only [lamk]
    rw [QS (by norm_num) (by positivity)]
    refine mlml ?_ (rpnn (by norm_num) _)
    rw [← rpow_natCast,← Qb (by positivity)]
    have b95 : ((2:ℝ)⁻¹)^(((k+1:ℕ):ℝ)*((1:ℝ)/10)) =
      (2:ℝ)^(-(1:ℝ)/10)*((2:ℝ)^(-(1:ℝ)/10))^k:=by
     rw [Real.inv_rpow (by norm_num),← Qs (by norm_num),
       ← rpow_natCast,← Qb (by norm_num),← Qe (by norm_num)]
     congr 1;push_cast;ring
    rw [b95]
    have jx : (2:ℝ)^(-(1:ℝ)/10)≤ 1:=by
     calc (2:ℝ)^(-(1:ℝ)/10)≤ (2:ℝ)^(0:ℝ):=rplex (by norm_num) (by norm_num)
       _ = 1:=Xk 2
    calc (2:ℝ)^(-(1:ℝ)/10)*((2:ℝ)^(-(1:ℝ)/10))^k
        ≤ 1*((2:ℝ)^(-(1:ℝ)/10))^k:=mlmr jx (by positivity)
      _ = ((2:ℝ)^(-(1:ℝ)/10))^k:=one_mul _
   calc lamk^(-(12:ℝ)/5)*((2:ℝ)^((5:ℝ)/2)*lamk^((5:ℝ)/2))
       = (2:ℝ)^((5:ℝ)/2)*(lamk^(-(12:ℝ)/5)*lamk^((5:ℝ)/2)):=by ring
     _ = (2:ℝ)^((5:ℝ)/2)*lamk^((1:ℝ)/10):=by rw [← Qe v5];congr 2;norm_num
     _ ≤ (2:ℝ)^((5:ℝ)/2)*((4:ℝ)^((1:ℝ)/10)*((2:ℝ)^(-(1:ℝ)/10))^k) :=
         mlml ro (rpnn (by norm_num) _)
     _ = ((2:ℝ)^((5:ℝ)/2)*(4:ℝ)^((1:ℝ)/10))*((2:ℝ)^(-(1:ℝ)/10))^k:=by ring
     _ ≤ 16*((2:ℝ)^(-(1:ℝ)/10))^k:=mlmr h25 (by positivity)
  calc ∑ r∈bucket k,(x r)^((5:ℝ)/2)
      ≤ ∑ _r∈bucket k,(2*lamk)^((5:ℝ)/2):=sls ys
    _ = ((bucket k).card:ℝ)*(2*lamk)^((5:ℝ)/2):=by rw [sum_const,nsmul_eq_mul]
    _ ≤ (bourgainClvl*lamk^(-(12:ℝ)/5))*(2*lamk)^((5:ℝ)/2) :=
        mlmr e5 (rpnn (by positivity) _)
    _ = bourgainClvl*(lamk^(-(12:ℝ)/5)*(2*lamk)^((5:ℝ)/2)):=by ring
    _ ≤ bourgainClvl*(16*((2:ℝ)^(-(1:ℝ)/10))^k) :=
        mlml mx bourgainClvl_pos.le
    _ = bourgainClvl*16*((2:ℝ)^(-(1:ℝ)/10))^k:=by ring
 set ρ:ℝ:= (2:ℝ)^(-(1:ℝ)/10)
 have b11 : 0≤ ρ:=rpnn (by norm_num) _
 have yj : ρ< 1:=by
  calc ρ< (2:ℝ)^(0:ℝ):=Qn (by norm_num) (by norm_num)
    _ = 1:=Xk 2
 have t2 : ∑ k∈range (K_max+1),ρ^k≤ 1/(1 - ρ):=by
  rw [ZR yj.ne]
  rw [show (ρ^(K_max+1) - 1)/(ρ - 1)=(1 - ρ^(K_max+1))/(1 - ρ) by
   rw [show ρ^(K_max+1) - 1=-(1 - ρ^(K_max+1)) by ring,
     show ρ - 1=-(1 - ρ) by ring,neg_div_neg_eq]]
  exact dldr (by linarith [pnn b11 (K_max+1)]) (by linarith)
 calc ∑ r∈Spos,(x r)^((5:ℝ)/2)
     ≤ ∑ k∈range (K_max+1),∑ r∈bucket k,(x r)^((5:ℝ)/2):=dx
   _ ≤ ∑ k∈range (K_max+1),(bourgainClvl*16*ρ^k):=sls km
   _ = bourgainClvl*16*∑ k∈range (K_max+1),ρ^k:=(mul_sum _ _ _).symm
   _ ≤ bourgainClvl*16*(1/(1 - ρ)):=mlml t2 (mnn bourgainClvl_pos.le (by norm_num))
   _ = bCr:=by unfold bCr;ring
lemma fh_rp {ι : Type*} (T : Finset ι) (u v : ι→ℝ)
  (hu : ∀ i∈T,0≤ u i) (hv : ∀ i∈T,0≤ v i)
  (p q:ℝ) (hp : 1< p) (hq : 1< q) (u2 : 1/p+1/q=1) :
  ∑ i∈T,u i*v i ≤
   (∑ i∈T,(u i)^p)^(1/p)*(∑ i∈T,(v i)^q)^(1/q):=by
 have gr : 0< p:=by linarith
 have o1 : 0< q:=by linarith
 set Ap:=∑ i∈T,(u i)^p
 set Bq:=∑ i∈T,(v i)^q
 have fu : 0≤ Ap:=snn λ i hi↦ rpnn (hu i hi) _
 have fs : 0≤ Bq:=snn λ i hi↦ rpnn (hv i hi) _
 set A:=Ap^(1/p)
 set B:=Bq^(1/q)
 by_cases a94 : Ap=0
 ·
  have cr : ∀ i∈T,u i=0:=fun i hi=>by
   have h0:=(X7 (λ j hj↦ rpnn (hu j hj) p)).mp a94 i hi
   exact (WC (hu i hi) gr.ne').mp h0
  have e1 : ∑ i∈T,u i*v i=0:=Qz λ i hi↦ by rw [cr i hi,zero_mul]
  rw [e1];exact mnn (rpnn fu _) (rpnn fs _)
 by_cases a91 : Bq=0
 ·
  have hv0 : ∀ i∈T,v i=0:=fun i hi=>by
   have h0:=(X7 (λ j hj↦ rpnn (hv j hj) q)).mp a91 i hi
   exact (WC (hv i hi) o1.ne').mp h0
  have e1 : ∑ i∈T,u i*v i=0:=Qz λ i hi↦ by rw [hv0 i hi,mul_zero]
  rw [e1];exact mnn (rpnn fu _) (rpnn fs _)
 have co : 0< Ap:=Z5 fu (Ne.symm a94)
 have cn : 0< Bq:=Z5 fs (Ne.symm a91)
 have bi : 0< A:=rppos co _
 have bh : 0< B:=rppos cn _
 have a95 : A^p=Ap:=by simp only [A];rw [← Qb co.le,Zc gr.ne',rpow_one]
 have a92 : B^q=Bq:=by simp only [B];rw [← Qb cn.le,Zc o1.ne',rpow_one]
 have c0 : ∀ i∈T,(u i/A)*(v i/B)≤ (1/p)*(u i/A)^p+(1/q)*(v i/B)^q:=by
  intro i hi
  have h1:=Xl (by positivity : 0≤ 1/p) (by positivity : 0≤ 1/q)
   (rpnn (dnn (hu i hi) bi.le) p)
   (rpnn (dnn (hv i hi) bh.le) q) u2
  rw [← Qb (dnn (hu i hi) bi.le),QI gr.ne',rpow_one,
    ← Qb (dnn (hv i hi) bh.le),QI o1.ne',rpow_one] at h1
  exact h1
 have f2:=sls c0
 have cb : ∑ i∈T,(u i/A)*(v i/B)=(∑ i∈T,u i*v i)/(A*B):=by
  rw [Wu]
  refine scong rfl λ _ _↦ by ring
 have r1 : ∑ i∈T,((1/p)*(u i/A)^p+(1/q)*(v i/B)^q)=1:=by
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have h1 : ∑ i∈T,(u i/A)^p=1:=by
   calc ∑ i∈T,(u i/A)^p
       = ∑ i∈T,(u i)^p/A^p:=scong rfl λ i hi↦ ZC (hu i hi) bi.le p
     _ = Ap/A^p:=(Wu _ _ _).symm
     _ = 1:=by rw [a95,XK co.ne']
  have h2 : ∑ i∈T,(v i/B)^q=1:=by
   calc ∑ i∈T,(v i/B)^q
       = ∑ i∈T,(v i)^q/B^q:=scong rfl λ i hi↦ ZC (hv i hi) bh.le q
     _ = Bq/B^q:=(Wu _ _ _).symm
     _ = 1:=by rw [a92,XK cn.ne']
  rw [h1,h2,mul_one,mul_one,u2]
 rw [cb,r1] at f2
 exact (Q5 (QU bi bh)).mp f2
noncomputable def pM0:ℕ:= max bN0 ((2^16)^100)
lemma card_sq_le_sum_eChar_sq_mod_prime (p:ℕ) (hp : p.Prime) (hp3 : 3≤ p)
  (Q : Finset ℕ) (sv : ∀ q∈Q,p< q) (xs : ∀ q∈Q,q.Prime)
  (i4 : ∀ q₁∈Q,∀ q₂∈Q,p ∣ q₁+q₂→q₁=q₂) :
  (Q.card:ℝ)^2 ≤
   ∑ a∈Icc 1 (p - 1),‖∑ q∈Q,eC ((q:ℝ)*((a:ℝ)/(p:ℝ)))‖^2:=by
 have af : ∀ q₁∈Q,∀ q₂∈Q,¬ ((p:ℤ) ∣ ((q₁+q₂:ℕ):ℤ)):=by
  intro q₁ g1 q₂ i7 hd
  have aq : p ∣ q₁+q₂:=by exact_mod_cast hd
  have b9 : q₁=q₂:=i4 q₁ g1 q₂ i7 aq
  subst b9
  have h2q : p ∣ 2*q₁:=by simpa [two_mul] using aq
  rcases hp.dvd_mul.mp h2q with h2 | hq
  · have:=Qc (by omega) h2;omega
  ·
   rcases (xs q₁ g1).eq_one_or_self_of_dvd p hq with h1 | df
   · exact hp.ne_one h1
   · have:=sv q₁ g1;omega
 have z4 : ∑ a∈range p,(∑ q∈Q,eC ((q:ℝ)*((a:ℝ)/(p:ℝ))))^2=0:=by
  calc ∑ a∈range p,(∑ q∈Q,eC ((q:ℝ)*((a:ℝ)/(p:ℝ))))^2
      = ∑ a∈range p,∑ q₁∈Q,∑ q₂∈Q,
          eC ((a:ℝ)*(((q₁+q₂:ℕ):ℤ):ℝ)/(p:ℝ)):=by
        refine scong rfl λ a _↦ ?_
        rw [sq,sum_mul]
        refine scong rfl λ q₁ _↦ ?_
        rw [mul_sum]
        refine scong rfl λ q₂ _↦ ?_
        rw [← eCa];congr 1;push_cast;ring
    _ = ∑ q₁∈Q,∑ a∈range p,∑ q₂∈Q,
          eC ((a:ℝ)*(((q₁+q₂:ℕ):ℤ):ℝ)/(p:ℝ)):=sum_comm
    _ = ∑ q₁∈Q,∑ q₂∈Q,∑ a∈range p,
          eC ((a:ℝ)*(((q₁+q₂:ℕ):ℤ):ℝ)/(p:ℝ)) :=
        scong rfl λ _ _↦ sum_comm
    _ = ∑ q₁∈Q,∑ q₂∈Q,(0:ℂ):=by
        refine scong rfl λ q₁ g1↦ scong rfl λ q₂ i7↦ ?_
        rw [sum_eChar_div_nat p hp.pos ((q₁+q₂:ℕ):ℤ),Qq (af q₁ g1 q₂ i7)]
    _ = 0:=by simp
 have eg : range p=insert 0 (Icc 1 (p - 1)):=by ext a;simp only [mem_range,mem_insert,mem_Icc];omega
 have kv : (0:ℕ) ∉ Icc 1 (p - 1):=by simp
 rw [eg,Q4 kv] at z4
 have oe : (∑ q∈Q,eC ((q:ℝ)*(((0:ℕ):ℝ)/(p:ℝ))))^2=((Q.card:ℝ)^2:ℂ):=by simp [eC0]
 rw [oe] at z4
 have b9 : ((Q.card:ℝ)^2:ℂ) =
   -(∑ a∈Icc 1 (p - 1),(∑ q∈Q,eC ((q:ℝ)*((a:ℝ)/(p:ℝ))))^2) :=
  eq_neg_of_add_eq_zero_left z4
 calc (Q.card:ℝ)^2
     = ‖(((Q.card:ℝ)^2:ℝ):ℂ)‖:=by rw [norm_real,Real.norm_eq_abs,Qk (Qh _)]
   _ = ‖-(∑ a∈Icc 1 (p - 1),(∑ q∈Q,eC ((q:ℝ)*((a:ℝ)/(p:ℝ))))^2)‖:=by rw [← b9];norm_cast
   _ = ‖∑ a∈Icc 1 (p - 1),(∑ q∈Q,eC ((q:ℝ)*((a:ℝ)/(p:ℝ))))^2‖:=norm_neg _
   _ ≤ ∑ a∈Icc 1 (p - 1),‖(∑ q∈Q,eC ((q:ℝ)*((a:ℝ)/(p:ℝ))))^2‖:=Qj _ _
   _ = ∑ a∈Icc 1 (p - 1),‖∑ q∈Q,eC ((q:ℝ)*((a:ℝ)/(p:ℝ)))‖^2:=by
       refine scong rfl λ _ _↦ norm_pow _ 2
lemma prime_frac_sep (M:ℕ) (hM : 1≤ M) (P : Finset ℕ)
  (hP : P⊆(Icc M (2*M)).filter Nat.Prime) :
  let S : Finset (Σ _ : ℕ,ℕ):=P.sigma (λ p↦ Icc 1 (p - 1))
  let θ : (Σ _ : ℕ,ℕ)→ℝ:=fun x=>(x.2:ℝ)/(x.1:ℝ)
  ∀ r∈S,∀ s∈S,r≠s→1/((4*M^2:ℕ):ℝ)≤ dI (θ r - θ s):=by
 intro S θ r hr s hs a6
 rcases r with ⟨p₁,a₁⟩
 rcases s with ⟨p₂,a₂⟩
 have gp:=Qa.mp (hP (WL.mp hr).1)
 have go:=Qa.mp (hP (WL.mp hs).1)
 have mq : p₁.Prime:=gp.2
 have hp₂ : p₂.Prime:=go.2
 have zz:=mem_Icc.mp gp.1
 have zy:=mem_Icc.mp go.1
 have a61:=mem_Icc.mp (WL.mp hr).2
 have a59:=mem_Icc.mp (WL.mp hs).2
 dsimp only at a61 a59
 have af : ¬ ((p₁*p₂:ℤ) ∣ (a₁:ℤ)*p₂ - (a₂:ℤ)*p₁):=by
  intro hd
  by_cases v3 : p₁=p₂
  ·
   subst v3
   have h1 : (p₁:ℤ) ∣ (a₁:ℤ) - (a₂:ℤ):=by
    obtain ⟨k,hk⟩:=hd
    refine ⟨k,?_⟩
    have gr : (p₁:ℤ)≠0:=by exact_mod_cast mq.ne_zero
    nlinarith
   have b59 : a₁≠a₂:=fun h=>a6 (by subst h;rfl)
   obtain ⟨k,hk⟩:=h1
   have ns : k≠0:=fun h=>b59 (by rw [h,mul_zero] at hk;omega)
   have b3 : |(a₁:ℤ) - (a₂:ℤ)| < (p₁:ℤ):=by rw [Xg];constructor <;> omega
   have k9 : (p₁:ℤ)≤ |(a₁:ℤ) - (a₂:ℤ)| := by
    rw [hk,abs_mul,Qg (by exact_mod_cast mq.pos)]
    have : (1:ℤ)≤ |k| := QL ns
    nlinarith
   omega
  ·
   have vq : (p₁:ℤ) ∣ (a₁:ℤ)*p₂:=by
    have h1 : (p₁:ℤ) ∣ (a₁:ℤ)*p₂ - (a₂:ℤ)*p₁:=(Q2 _ _).trans hd
    have h2 : (p₁:ℤ) ∣ (a₂:ℤ)*p₁:=X3 _ _
    have:=dvd_add h1 h2
    simpa using this
   have vp : p₁ ∣ a₁*p₂:=by exact_mod_cast vq
   rcases mq.dvd_mul.mp vp with r7 | hdp
   · have:=Qc (by omega) r7;omega
   ·
    rcases hp₂.eq_one_or_self_of_dvd p₁ hdp with h1 | df
    · exact mq.ne_one h1
    · exact v3 df
 unfold dI
 set k:ℤ:= round (θ ⟨p₁,a₁⟩ - θ ⟨p₂,a₂⟩)
 have vy : (a₁:ℤ)*p₂ - (a₂:ℤ)*p₁ - k*(p₁*p₂:ℤ)≠0:=by
  intro h0
  apply af
  exact ⟨k,by linarith⟩
 have qm : (1:ℝ)≤ |(((a₁:ℤ)*p₂ - (a₂:ℤ)*p₁ - k*(p₁*p₂:ℤ):ℤ):ℝ)| := by exact_mod_cast QL vy
 have bs : (0:ℝ)< p₁:=by exact_mod_cast mq.pos
 have br : (0:ℝ)< p₂:=by exact_mod_cast hp₂.pos
 have sh : θ ⟨p₁,a₁⟩ - θ ⟨p₂,a₂⟩ - (k:ℝ) =
   (((a₁:ℤ)*p₂ - (a₂:ℤ)*p₁ - k*(p₁*p₂:ℤ):ℤ):ℝ)/((p₁:ℝ)*p₂):=by
  simp only [θ];push_cast;field_simp
 rw [sh,abs_div,Qg (QU bs br)]
 have xb : (p₁:ℝ)*p₂≤ ((4*M^2:ℕ):ℝ):=by
  have : p₁*p₂≤ 4*M^2:=by nlinarith [zz.2,zy.2]
  exact_mod_cast this
 calc 1/((4*M^2:ℕ):ℝ)
     ≤ 1/((p₁:ℝ)*p₂):=odle (QU bs br) xb
   _ ≤ |(((a₁:ℤ)*p₂ - (a₂:ℤ)*p₁ - k*(p₁*p₂:ℤ):ℤ):ℝ)| / ((p₁:ℝ)*p₂) :=
       dldr qm (QU bs br).le
noncomputable def fRpC:ℝ:= (80:ℝ)^((5:ℝ)/2)*2*bCr
lemma fRpC_pos : 0< fRpC:=by
 unfold fRpC
 exact QU (QU (rppos (by norm_num) _) (by norm_num)) bCr_pos
lemma far_rep (M N:ℕ) (hM : pM0≤ M) (sa : 4*M^2≤ N)
  (P Q : Finset ℕ)
  (hP : P⊆(Icc M (2*M)).filter Nat.Prime)
  (hQ : Q⊆(Icc N (2*N)).filter Nat.Prime)
  (i4 : ∀ p∈P,∀ q₁∈Q,∀ q₂∈Q,p ∣ q₁+q₂→q₁=q₂) :
  ((P.card:ℝ)*log M/(M:ℝ))*((Q.card:ℝ)*log N/(N:ℝ))^((5:ℝ)/2) ≤
   fRpC*log M/(M:ℝ)^((3:ℝ)/4):=by
 have d1 : bN0≤ M:=(Qr _ _).trans hM
 have oi : (2^16)^100≤ M:=(Qo _ _).trans hM
 have fo : 1≤ M:=by
  have : 1≤ (2^16)^100:=Zj 100 (2^16) (by norm_num)
  omega
 have ip : M≤ N:=by
  have b2 : M≤ M^2:=Zu (by norm_num) M
  omega
 have bc : bN0≤ N:=d1.trans ip
 have j5 : 2^80≤ N:=bN0_ge.trans bc
 have a1 : (0:ℝ)< M:=by positivity
 have a4 : (0:ℝ)< N:=by positivity
 have p4 : 0≤ log M:=Q8 (by exact_mod_cast fo)
 have y3 : 0≤ log N:=Q8 (by exact_mod_cast (fo.trans ip))
 set D:=sieveD N
 obtain ⟨_,e0,_,k7,_⟩:=sD_bd N j5
 have b0 : 0< sG D:=sG_pos D (by
  have:=(sD_bd N j5).1;omega)
 have f1 : Q⊆Icc N (2*N):=fun q hq=>(Qa.mp (hQ hq)).1
 have i1 : ∀ q∈Q,∀ r∈q.primeFactors,D< r:=by
  intro q hq r hr
  have p1:=Qa.mp (hQ hq)
  have ef : r=q:=by rw [p1.2.primeFactors] at hr;exact Qv.mp hr
  subst ef
  have hDN : (D:ℝ)< (N:ℝ):=by
   have c08 : (1:ℝ)< (N:ℝ):=by
    have : 1< 2^80:=by norm_num
    exact_mod_cast (Qd this j5)
   calc (D:ℝ)≤ (N:ℝ)^((1:ℝ)/40):=e0
     _ < (N:ℝ)^(1:ℝ):=Qn c08 (by norm_num)
     _ = (N:ℝ):=rpow_one _
  have c21 : D< N:=by exact_mod_cast hDN
  exact Qd c21 (mem_Icc.mp p1.1).1
 set S : Finset (Σ _ : ℕ,ℕ):=P.sigma (λ p↦ Icc 1 (p - 1))
 set θ : (Σ _ : ℕ,ℕ)→ℝ:=fun x=>(x.2:ℝ)/(x.1:ℝ)
 have f3 : ∀ r∈S,∀ s∈S,r≠s→1/(N:ℝ)≤ dI (θ r - θ s):=by
  intro r hr s hs a6
  have h1:=prime_frac_sep M fo P hP r hr s hs a6
  have h2 : 1/(N:ℝ)≤ 1/((4*M^2:ℕ):ℝ) :=
   odle (by positivity) (by exact_mod_cast sa)
  exact h2.trans h1
 have ts:=bg_rest N bc Q f1 i1 S θ f3
 have mw : ∀ p∈P,
   ((sG D/(N:ℝ))*(Q.card:ℝ))^((5:ℝ)/2) ≤
   (2*(M:ℝ)^((1:ℝ)/4)) *
    ∑ a∈Icc 1 (p - 1),
     ‖((sG D/(N:ℝ):ℝ):ℂ)*∑ q∈Q,eC ((q:ℝ)*((a:ℝ)/(p:ℝ)))‖^((5:ℝ)/2):=by
  intro p hp
  have a7:=Qa.mp (hP hp)
  have hp3 : 3≤ p:=by
   have h3M : 3≤ M:=by
    have : 3≤ (2^16)^100:=by
     calc 3≤ 2^16:=by norm_num
       _ ≤ (2^16)^100:=Zu (by norm_num) (2^16)
    omega
   exact h3M.trans (mem_Icc.mp a7.1).1
  have sv : ∀ q∈Q,p< q:=fun q hq=>by
   have ql : p≤ 2*M:=(mem_Icc.mp a7.1).2
   have hqN : N≤ q:=(mem_Icc.mp (Qa.mp (hQ hq)).1).1
   have b2 : M≤ M^2:=Zu (by norm_num) M
   omega
  have d35 : ∀ q∈Q,q.Prime:=fun q hq=>(Qa.mp (hQ hq)).2
  have aa:=card_sq_le_sum_eChar_sq_mod_prime p a7.2 hp3 Q sv d35 (i4 p hp)
  let F : ℕ→ℝ:=fun a =>
   ‖((sG D/(N:ℝ):ℝ):ℂ)*∑ q∈Q,eC ((q:ℝ)*((a:ℝ)/(p:ℝ)))‖
  have c18 : ((sG D/(N:ℝ))*(Q.card:ℝ))^2≤ ∑ a∈Icc 1 (p - 1),(F a)^2:=by
   have hsc:=mlml aa (Qh (sG D/(N:ℝ)))
   rw [mul_sum] at hsc
   have i8 : ∑ a∈Icc 1 (p - 1),(sG D/(N:ℝ))^2 *
      ‖∑ q∈Q,eC ((q:ℝ)*((a:ℝ)/(p:ℝ)))‖^2 =
     ∑ a∈Icc 1 (p - 1),(F a)^2:=by
    refine scong rfl λ a _↦ ?_
    simp only [F,norm_mul,norm_real,Real.norm_eq_abs,Qg (X4 b0 a4),Z3]
   rw [i8] at hsc
   linarith [show ((sG D/(N:ℝ))*(Q.card:ℝ))^2 =
    (sG D/(N:ℝ))^2*(Q.card:ℝ)^2 by ring]
  have ce:=fh_rp (Icc 1 (p - 1)) (λ a↦ (F a)^2) (λ _↦ (1:ℝ))
   (λ _ _↦ Qh _) (λ _ _↦ Zz) ((5:ℝ)/4) 5 (by norm_num) (by norm_num) (by norm_num)
  simp only [mul_one,Real.one_rpow,sum_const,nsmul_eq_mul] at ce
  have d48 : ∑ a∈Icc 1 (p - 1),((F a)^2)^((5:ℝ)/4) =
    ∑ a∈Icc 1 (p - 1),(F a)^((5:ℝ)/2):=by
   refine scong rfl λ a _↦ ?_
   rw [← rpow_natCast,← Qb (nrmnn _)]
   congr 1;norm_num
  rw [d48] at ce
  have e9 : ((sG D/(N:ℝ))*(Q.card:ℝ))^2 ≤
    (∑ a∈Icc 1 (p - 1),(F a)^((5:ℝ)/2))^(1/((5:ℝ)/4)) *
    (((Icc 1 (p - 1)).card:ℝ)^(1/(5:ℝ))):=c18.trans ce
  have c1:=rple (Qh _) e9 (by norm_num : (0:ℝ)≤ 5/4)
  rw [← rpow_natCast,← Qb (mnn (dnn b0.le a4.le) (ncnn _)),
    QS (rpnn (snn λ _ _↦ rpnn (nrmnn _) _) _)
     (rpnn (ncnn _) _),
    ← Qb (snn λ _ _↦ rpnn (nrmnn _) _),
    ← Qb (ncnn _)] at c1
  have he1 : ((2:ℕ):ℝ)*((5:ℝ)/4)=(5:ℝ)/2:=by norm_num
  have he2 : 1/((5:ℝ)/4)*((5:ℝ)/4)=1:=by norm_num
  have he3 : 1/(5:ℝ)*((5:ℝ)/4)=(1:ℝ)/4:=by norm_num
  rw [he1,he2,he3,rpow_one] at c1
  have g9 : ((Icc 1 (p - 1)).card:ℝ)≤ 2*(M:ℝ):=by
   have : (Icc 1 (p - 1)).card≤ 2*M:=by rw [Nat.card_Icc];have:=(mem_Icc.mp a7.1).2;omega
   exact_mod_cast this
  have kk : ((Icc 1 (p - 1)).card:ℝ)^((1:ℝ)/4)≤ 2*(M:ℝ)^((1:ℝ)/4):=by
   calc ((Icc 1 (p - 1)).card:ℝ)^((1:ℝ)/4)
       ≤ (2*(M:ℝ))^((1:ℝ)/4):=rple (ncnn _) g9 (by norm_num)
     _ = (2:ℝ)^((1:ℝ)/4)*(M:ℝ)^((1:ℝ)/4):=QS (by norm_num) a1.le
     _ ≤ 2*(M:ℝ)^((1:ℝ)/4):=by
         refine mlmr ?_ (rpnn a1.le _)
         calc (2:ℝ)^((1:ℝ)/4)≤ (2:ℝ)^(1:ℝ):=rplex (by norm_num) (by norm_num)
           _ = 2:=rpow_one 2
  calc ((sG D/(N:ℝ))*(Q.card:ℝ))^((5:ℝ)/2)
      ≤ (∑ a∈Icc 1 (p - 1),(F a)^((5:ℝ)/2))*((Icc 1 (p - 1)).card:ℝ)^((1:ℝ)/4):=c1
    _ ≤ (∑ a∈Icc 1 (p - 1),(F a)^((5:ℝ)/2))*(2*(M:ℝ)^((1:ℝ)/4)) :=
        mlml kk (snn λ _ _↦ rpnn (nrmnn _) _)
    _ = (2*(M:ℝ)^((1:ℝ)/4))*∑ a∈Icc 1 (p - 1),(F a)^((5:ℝ)/2):=mul_comm _ _
 have jd:=sls mw
 rw [sum_const,nsmul_eq_mul,← mul_sum] at jd
 have zj : ∑ p∈P,∑ a∈Icc 1 (p - 1),
    ‖((sG D/(N:ℝ):ℝ):ℂ)*∑ q∈Q,eC ((q:ℝ)*((a:ℝ)/(p:ℝ)))‖^((5:ℝ)/2) =
   ∑ r∈S,‖((sG D/(N:ℝ):ℝ):ℂ)*∑ q∈Q,eC ((q:ℝ)*θ r)‖^((5:ℝ)/2):=by
  rw [sum_sigma]
 rw [zj] at jd
 have hPQ : (P.card:ℝ)*((sG D/(N:ℝ))*(Q.card:ℝ))^((5:ℝ)/2) ≤
   2*(M:ℝ)^((1:ℝ)/4)*bCr :=
  jd.trans (mlml ts (by positivity))
 have ss : ((Q.card:ℝ)*log N/(N:ℝ))^((5:ℝ)/2) ≤
   (80:ℝ)^((5:ℝ)/2)*((sG D/(N:ℝ))*(Q.card:ℝ))^((5:ℝ)/2):=by
  have h1 : (Q.card:ℝ)*log N/(N:ℝ)≤ 80*((sG D/(N:ℝ))*(Q.card:ℝ)):=by
   have b1 : (Q.card:ℝ)*(1/80*log N)≤ (Q.card:ℝ)*sG D :=
    mlml k7 (ncnn _)
   have f4:=dldr b1 a4.le
   linarith [show (Q.card:ℝ)*(1/80*log N)/(N:ℝ)=((Q.card:ℝ)*log N/(N:ℝ))/80 by ring,
        show (Q.card:ℝ)*sG D/(N:ℝ)=(sG D/(N:ℝ))*(Q.card:ℝ) by ring]
  calc ((Q.card:ℝ)*log N/(N:ℝ))^((5:ℝ)/2)
      ≤ (80*((sG D/(N:ℝ))*(Q.card:ℝ)))^((5:ℝ)/2) :=
        rple (by positivity) h1 (by norm_num)
    _ = (80:ℝ)^((5:ℝ)/2)*((sG D/(N:ℝ))*(Q.card:ℝ))^((5:ℝ)/2) :=
        QS (by norm_num) (mnn (dnn b0.le a4.le) (ncnn _))
 have xu : (M:ℝ)^((1:ℝ)/4)/(M:ℝ)=1/(M:ℝ)^((3:ℝ)/4):=by
  rw [div_eq_div_iff a1.ne' (rppos a1 _).ne',one_mul,← Qe a1]
  norm_num
 calc ((P.card:ℝ)*log M/(M:ℝ))*((Q.card:ℝ)*log N/(N:ℝ))^((5:ℝ)/2)
     = (log M/(M:ℝ))*((P.card:ℝ)*((Q.card:ℝ)*log N/(N:ℝ))^((5:ℝ)/2)):=by ring
   _ ≤ (log M/(M:ℝ))*((P.card:ℝ)*((80:ℝ)^((5:ℝ)/2)*((sG D/(N:ℝ))*(Q.card:ℝ))^((5:ℝ)/2))) :=
       mlml (mlml ss (ncnn _)) (dnn p4 a1.le)
   _ = (log M/(M:ℝ))*(80:ℝ)^((5:ℝ)/2)*((P.card:ℝ)*((sG D/(N:ℝ))*(Q.card:ℝ))^((5:ℝ)/2)):=by ring
   _ ≤ (log M/(M:ℝ))*(80:ℝ)^((5:ℝ)/2)*(2*(M:ℝ)^((1:ℝ)/4)*bCr) :=
       mlml hPQ (mnn (dnn p4 a1.le) (rpnn (by norm_num) _))
   _ = fRpC*log M*((M:ℝ)^((1:ℝ)/4)/(M:ℝ)):=by unfold fRpC;ring
   _ = fRpC*log M/(M:ℝ)^((3:ℝ)/4):=by rw [xu];ring
lemma med_rep (M N:ℕ) (hM : pM0≤ M)
  (w6 : (M:ℝ)^((101:ℝ)/100)≤ (N:ℝ)) (w7 : N≤ 4*M^2)
  (P Q : Finset ℕ)
  (hP : P⊆(Icc M (2*M)).filter Nat.Prime)
  (hQ : Q⊆(Icc N (2*N)).filter Nat.Prime)
  (i4 : ∀ p∈P,∀ q₁∈Q,∀ q₂∈Q,p ∣ q₁+q₂→q₁=q₂) :
  ((P.card:ℝ)*log M/(M:ℝ))*((Q.card:ℝ)*log N/(N:ℝ)) ≤
   144*(log M)^2*(M:ℝ)^(-(1:ℝ)/100):=by
 have oi : (2^16)^100≤ M:=(Qo _ _).trans hM
 have hM4 : 4≤ M:=by
  have : 4≤ (2^16)^100:=by
   calc 4≤ 2^16:=by norm_num
     _ ≤ (2^16)^100:=Zu (by norm_num) (2^16)
  omega
 have a1 : (0:ℝ)< M:=by positivity
 have c11 : (2:ℝ)< (M:ℝ)^((1:ℝ)/100):=by
  have j6 : ((2^16:ℕ):ℝ)^(100:ℕ)≤ (M:ℝ):=by exact_mod_cast (Qo _ _).trans hM
  have h1:=rple (by positivity) j6 (by norm_num : (0:ℝ)≤ 1/100)
  rw [← rpow_natCast,← Qb (by positivity)] at h1
  have c1 : ((2^16:ℕ):ℝ)^(((100:ℕ):ℝ)*((1:ℝ)/100))=(2^16:ℝ):=by push_cast;norm_num
  rw [c1] at h1
  have : (2:ℝ)< (2^16:ℝ):=by norm_num
  linarith
 have d58 : 2*M< N:=by
  have h1 : (2:ℝ)*(M:ℝ)< (N:ℝ):=by
   calc (2:ℝ)*(M:ℝ)< (M:ℝ)^((1:ℝ)/100)*(M:ℝ):=mul_lt_mul_of_pos_right c11 a1
     _ = (M:ℝ)^((101:ℝ)/100):=by
         nth_rw 2 [← rpow_one (M:ℝ)]
         rw [← Qe a1];norm_num
     _ ≤ (N:ℝ):=w6
  exact_mod_cast h1
 have a4 : (0:ℝ)< N:=by exact_mod_cast (by omega : 0< N)
 have p4 : 0≤ log M:=Q8 (by exact_mod_cast (by omega : 1≤ M))
 by_cases hQ0 : Q.card=0
 · rw [hQ0];simp;positivity
 have uk : (0:ℝ)< Q.card:=by exact_mod_cast Qf hQ0
 set S : Finset (Σ _ : ℕ,ℕ):=P.sigma (λ p↦ Icc 1 (p - 1))
 set θ : (Σ _ : ℕ,ℕ)→ℝ:=fun x=>(x.2:ℝ)/(x.1:ℝ)
 have f3:=prime_frac_sep M (by omega) P hP
 let a : ℕ→ℂ:=fun n=>if n∈Q then 1 else 0
 have th : 0< 4*M^2:=QU (by norm_num) (Z2 (by omega : 0< M) 2)
 have gw:=ls_prim S θ a N (4*M^2) (by omega) th f3
 have fi : ∀ r∈S,∑ n∈Icc N (2*N),a n*eC ((n:ℝ)*θ r) =
   ∑ q∈Q,eC ((q:ℝ)*θ r):=fun r _=>by
  simp only [a,ite_mul,one_mul,zero_mul,← sum_filter]
  congr 1;ext q;simp only [mem_filter]
  exact ⟨λ h↦ h.2,λ h↦ ⟨(Qa.mp (hQ h)).1,h⟩⟩
 have ko : ∑ n∈Icc N (2*N),‖a n‖^2=(Q.card:ℝ):=by
  have h1 : ∑ n∈Icc N (2*N),‖a n‖^2=∑ _n∈(Icc N (2*N)).filter (·∈Q),(1:ℝ):=by
   rw [sum_filter]
   refine scong rfl λ n _↦ by simp only [a];split_ifs <;> simp
  rw [h1,sum_const,nsmul_eq_mul,mul_one]
  congr 2;ext q;simp only [mem_filter]
  exact ⟨λ h↦ h.2,λ h↦ ⟨(Qa.mp (hQ h)).1,h⟩⟩
 have vg : ∑ r∈S,‖∑ q∈Q,eC ((q:ℝ)*θ r)‖^2≤ 48*(M:ℝ)^2*(Q.card:ℝ):=by
  have h1 : ∑ r∈S,‖∑ q∈Q,eC ((q:ℝ)*θ r)‖^2 ≤
    (4*(N:ℝ)+8*((4*M^2:ℕ):ℝ))*(Q.card:ℝ):=by
   rw [← ko]
   calc ∑ r∈S,‖∑ q∈Q,eC ((q:ℝ)*θ r)‖^2
       = ∑ r∈S,‖∑ n∈Icc N (2*N),a n*eC ((n:ℝ)*θ r)‖^2 :=
         scong rfl λ r hr↦ by rw [fi r hr]
     _ ≤ _:=gw
  have h4N : (N:ℝ)≤ 4*(M:ℝ)^2:=by exact_mod_cast w7
  have fg : 4*(N:ℝ)+8*((4*M^2:ℕ):ℝ)≤ 48*(M:ℝ)^2:=by push_cast;linarith
  exact h1.trans (mlmr fg uk.le)
 have ca : (P.card:ℝ)*(Q.card:ℝ)^2≤ ∑ r∈S,‖∑ q∈Q,eC ((q:ℝ)*θ r)‖^2:=by
  have f2:=sls λ p hp ↦
   card_sq_le_sum_eChar_sq_mod_prime p (Qa.mp (hP hp)).2
    (by have:=(mem_Icc.mp (Qa.mp (hP hp)).1).1;omega)
    Q (λ q hq↦ by
     have ql:=(mem_Icc.mp (Qa.mp (hP hp)).1).2
     have hqN:=(mem_Icc.mp (Qa.mp (hQ hq)).1).1
     omega)
    (λ q hq↦ (Qa.mp (hQ hq)).2) (i4 p hp)
  rw [sum_const,nsmul_eq_mul] at f2
  simpa only [S,θ,sum_sigma] using f2
 have hPQ : (P.card:ℝ)*(Q.card:ℝ)≤ 48*(M:ℝ)^2:=by
  have h1 : (P.card:ℝ)*(Q.card:ℝ)*(Q.card:ℝ)≤ 48*(M:ℝ)^2*(Q.card:ℝ):=by linarith [ca.trans vg]
  exact Wc h1 uk
 have rl : log N≤ 3*log M:=by
  have d36 : (N:ℝ)≤ (M:ℝ)^(3:ℕ):=by
   have hM3 : 4*M^2≤ M^3:=by
    calc 4*M^2≤ M*M^2:=Qm _ hM4
      _ = M^3:=by ring
   exact_mod_cast w7.trans hM3
  calc log N≤ log ((M:ℝ)^(3:ℕ)):=QQ a4 d36
    _ = 3*log M:=by rw [XG];norm_num
 have sz : (M:ℝ)/(N:ℝ)≤ (M:ℝ)^(-(1:ℝ)/100):=by
  rw [div_le_iff₀ a4,neg_div,Qs a1.le]
  calc (M:ℝ)=(M:ℝ)^(-(1:ℝ)/100)*(M:ℝ)^((101:ℝ)/100):=by
        rw [← Qe a1];norm_num
    _ = ((M:ℝ)^((1:ℝ)/100))⁻¹*(M:ℝ)^((101:ℝ)/100):=by rw [neg_div,Qs a1.le]
    _ ≤ ((M:ℝ)^((1:ℝ)/100))⁻¹*(N:ℝ) :=
        mlml w6 (X0.mpr (rpnn a1.le _))
 have y3 : 0≤ log N:=Q8 (by exact_mod_cast (by omega : 1≤ N))
 calc ((P.card:ℝ)*log M/(M:ℝ))*((Q.card:ℝ)*log N/(N:ℝ))
     = ((P.card:ℝ)*(Q.card:ℝ))*(log M*log N/((M:ℝ)*(N:ℝ))):=by ring
   _ ≤ (48*(M:ℝ)^2)*(log M*log N/((M:ℝ)*(N:ℝ))) :=
       mlmr hPQ (dnn (mnn p4 y3) (QU a1 a4).le)
   _ = 48*log M*log N*((M:ℝ)/(N:ℝ)):=by field_simp
   _ ≤ 48*log M*(3*log M)*(M:ℝ)^(-(1:ℝ)/100) :=
       mlm (mlml rl (mnn (by norm_num) p4))
         sz (dnn a1.le a4.le) (by positivity)
   _ = 144*(log M)^2*(M:ℝ)^(-(1:ℝ)/100):=by ring
lemma sI34 (n:ℕ) :
  ∑ k∈Icc 1 n,(k:ℝ)^(-(3:ℝ)/4)≤ 4*(n:ℝ)^((1:ℝ)/4):=by
 have z5 : ∀ k : ℕ,1≤ k →
   (k:ℝ)^(-(3:ℝ)/4)≤ 4*((k:ℝ)^((1:ℝ)/4) - ((k - 1:ℕ):ℝ)^((1:ℝ)/4)):=by
  intro k hk
  have k3 : (0:ℝ)< k:=by exact_mod_cast hk
  have a20 : ((k - 1:ℕ):ℝ)=(k:ℝ) - 1:=by simpa using (ZI hk : ((k - 1:ℕ):ℝ)=(k:ℝ) - (1:ℕ))
  have b97:=Xl (by norm_num : (0:ℝ)≤ 1/4)
   (by norm_num : (0:ℝ)≤ 3/4) (ncnn (k - 1)) k3.le (by norm_num)
  rw [a20] at b97
  have f9 : (1:ℝ)≤ 4*((k:ℝ) - ((k - 1:ℕ):ℝ)^((1:ℝ)/4)*(k:ℝ)^((3:ℝ)/4)):=by rw [a20];linarith
  have rs : 0< (k:ℝ)^((3:ℝ)/4):=rppos k3 _
  have qs : (k:ℝ)^(-(3:ℝ)/4)=1/(k:ℝ)^((3:ℝ)/4):=by rw [neg_div,Qs k3.le,one_div]
  rw [qs,div_le_iff₀ rs]
  have i2 : 4*((k:ℝ)^((1:ℝ)/4) - ((k - 1:ℕ):ℝ)^((1:ℝ)/4))*(k:ℝ)^((3:ℝ)/4) =
    4*((k:ℝ) - ((k - 1:ℕ):ℝ)^((1:ℝ)/4)*(k:ℝ)^((3:ℝ)/4)):=by
   have r4 : (k:ℝ)^((1:ℝ)/4)*(k:ℝ)^((3:ℝ)/4)=(k:ℝ):=by rw [← Qe k3];norm_num
   linarith [show 4*((k:ℝ)^((1:ℝ)/4) - ((k - 1:ℕ):ℝ)^((1:ℝ)/4))*(k:ℝ)^((3:ℝ)/4) =
    4*((k:ℝ)^((1:ℝ)/4)*(k:ℝ)^((3:ℝ)/4) - ((k - 1:ℕ):ℝ)^((1:ℝ)/4)*(k:ℝ)^((3:ℝ)/4)) by ring]
  linarith
 induction n with
 | zero=>simp
 | succ m ih =>
  have k6 : Icc 1 (m+1)=insert (m+1) (Icc 1 m):=by ext x;simp only [mem_Icc,mem_insert];omega
  have c6 : m+1 ∉ Icc 1 m:=by simp
  rw [k6,Q4 c6]
  have h1:=z5 (m+1) (by omega)
  simp only [Nat.add_sub_cancel] at h1
  linarith
noncomputable def c34:ℝ:=
 ∏ p∈(Icc 1 84).filter Nat.Prime,max 1 (3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1))
lemma c34_ge_one : 1≤ c34:=by
 unfold c34
 exact WB λ _ _↦ Qr _ _
lemma tpo_rp (q:ℕ) (hq : 1≤ q) (b2 : Squarefree q) :
  (3:ℝ)^q.primeFactors.card/(q.totient:ℝ)≤ c34*(q:ℝ)^(-(3:ℝ)/4):=by
 have a8 : (0:ℝ)< q:=by exact_mod_cast hq
 have qa : 0< (q:ℝ)^((3:ℝ)/4):=rppos a8 _
 rw [neg_div,Qs a8.le,← div_eq_mul_inv,le_div_iff₀ qa]
 have y0:=squarefree_totient_eq_prod b2
 have v1 : (q:ℝ)=∏ p∈q.primeFactors,(p:ℝ):=by rw [← QR];exact_mod_cast (Nat.prod_primeFactors_of_squarefree b2).symm
 have c84 : (q:ℝ)^((3:ℝ)/4)=∏ p∈q.primeFactors,(p:ℝ)^((3:ℝ)/4):=by rw [v1,← Real.finsetProd_rpow _ _ (λ _ _↦ ncnn _)]
 have e1 : (3:ℝ)^q.primeFactors.card/(q.totient:ℝ)*(q:ℝ)^((3:ℝ)/4) =
   ∏ p∈q.primeFactors,(3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1)):=by
  rw [y0,c84,← Z7 (b:=(3:ℝ))]
  rw [div_mul_eq_mul_div,← prod_mul_distrib,← prod_div_distrib]
 rw [e1]
 set S_lo:=q.primeFactors.filter (·≤ 84)
 set S_hi:=q.primeFactors.filter (λ p↦ ¬ p≤ 84)
 have d0 : ∏ p∈q.primeFactors,(3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1)) =
   (∏ p∈S_lo,(3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1))) *
   (∏ p∈S_hi,(3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1))) :=
  (Qx q.primeFactors (·≤ 84) _).symm
 rw [d0]
 have ex : ∏ p∈S_hi,(3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1))≤ 1:=by
  refine prod_le_one (λ p hp↦ ?_) (λ p hp↦ ?_)
  ·
   have n8 : (2:ℝ)≤ p:=by exact_mod_cast (Nat.prime_of_mem_primeFactors (Qa.mp hp).1).two_le
   exact dnn (mnn (by norm_num) (rpnn (by linarith) _)) (by linarith)
  ·
   have f36 : (85:ℝ)≤ p:=by exact_mod_cast (by have:=(Qa.mp hp).2;omega : 85≤ p)
   rw [Q5 (by linarith)]
   have dj : (3*(p:ℝ)^((3:ℝ)/4))^(4:ℕ)≤ ((p:ℝ) - 1)^(4:ℕ):=by
    have h1 : (3*(p:ℝ)^((3:ℝ)/4))^(4:ℕ)=81*(p:ℝ)^(3:ℕ):=by
     rw [Z3,← rpow_natCast ((p:ℝ)^((3:ℝ)/4)),← Qb (by linarith)]
     norm_num
    rw [h1]
    have f9 : ((p:ℝ) - 1)^(4:ℕ) - 81*(p:ℝ)^(3:ℕ) =
      (p:ℝ)^(3:ℕ)*((p:ℝ) - 85)+6*(p:ℝ)^2 - 4*(p:ℝ)+1:=by ring
    have e19 : 0≤ (p:ℝ)^(3:ℕ)*((p:ℝ) - 85):=mnn (by positivity) (by linarith)
    nlinarith
   by_contra b3;push Not at b3
   have r5:=pow_lt_pow_left₀ b3 (by linarith) (by norm_num : 4≠0)
   linarith
 have no : ∏ p∈S_lo,(3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1))≤ c34:=by
  have a2 : S_lo⊆(Icc 1 84).filter Nat.Prime:=fun p hp=>by
   have o4:=Qa.mp hp
   have tw:=Nat.prime_of_mem_primeFactors o4.1
   exact Qa.mpr ⟨mem_Icc.mpr ⟨tw.one_le,o4.2⟩,tw⟩
  have f7 : ∏ p∈S_lo,max 1 (3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1))≤ c34:=by
   unfold c34
   rw [← prod_sdiff a2]
   have h1 : 1≤ ∏ p∈((Icc 1 84).filter Nat.Prime) \ S_lo,
     max 1 (3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1)):=WB λ _ _↦ Qr _ _
   have h2 : 0≤ ∏ p∈S_lo,max 1 (3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1)) :=
    pnnf λ _ _↦ QM Zz (Qr _ _)
   nlinarith
  calc ∏ p∈S_lo,(3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1))
      ≤ ∏ p∈S_lo,max 1 (3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1)):=by
        refine Zi (λ p hp↦ ?_) (λ _ _↦ Qo _ _)
        have n8 : (2:ℝ)≤ p:=by exact_mod_cast (Nat.prime_of_mem_primeFactors (Qa.mp hp).1).two_le
        exact dnn (mnn (by norm_num) (rpnn (by linarith) _)) (by linarith)
    _ ≤ c34:=f7
 have ev : 0≤ ∏ p∈S_lo,(3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1)) :=
  pnnf λ p hp↦ by
   have n8 : (2:ℝ)≤ p:=by exact_mod_cast (Nat.prime_of_mem_primeFactors (Qa.mp hp).1).two_le
   exact dnn (mnn (by norm_num) (rpnn (by linarith) _)) (by linarith)
 calc (∏ p∈S_lo,(3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1))) *
       (∏ p∈S_hi,(3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1)))
     ≤ (∏ p∈S_lo,(3*(p:ℝ)^((3:ℝ)/4)/((p:ℝ) - 1)))*1:=mlml ex ev
   _ ≤ c34:=by linarith
noncomputable def divC18:ℝ:= (20:ℝ)^(256:ℝ)
lemma divC18_pos : 0< divC18:=rppos (by norm_num) _
lemma card_divisors_le_rpow (q:ℕ) (hq : 1≤ q) :
  (q.divisors.card:ℝ)≤ divC18*(q:ℝ)^((1:ℝ)/8):=by
 have o1 : q≠0:=by omega
 have a8 : (0:ℝ)< q:=by exact_mod_cast hq
 have d9 : (q.divisors.card:ℝ)=∏ p∈q.primeFactors,((q.factorization p:ℝ)+1):=by
  have h1:=Nat.card_divisors o1
  rw [h1,QR]
  refine pcong rfl λ p _↦ by push_cast;rfl
 have vm : (q:ℝ)=∏ p∈q.primeFactors,(p:ℝ)^(q.factorization p):=by
  have h1:=Zw o1
  rw [Finsupp.prod,Nat.support_factorization] at h1
  exact_mod_cast h1.symm
 have c85 : (q:ℝ)^((1:ℝ)/8)=∏ p∈q.primeFactors,((p:ℝ)^((1:ℝ)/8))^(q.factorization p):=by
  rw [vm,← Real.finsetProd_rpow _ _ (λ _ _↦ pnn (ncnn _) _)]
  refine pcong rfl λ p _↦ ?_
  rw [← rpow_natCast,← Qb (ncnn _),mul_comm,
    Qb (ncnn _),rpow_natCast]
 rw [← div_le_iff₀ (rppos a8 _),d9,c85,← prod_div_distrib]
 set S_lo:=q.primeFactors.filter (·< 256)
 set S_hi:=q.primeFactors.filter (λ p↦ ¬ p< 256)
 rw [← Qx q.primeFactors (·< 256)]
 have ex : ∏ p∈S_hi,(((q.factorization p:ℝ)+1)/((p:ℝ)^((1:ℝ)/8))^(q.factorization p))≤ 1:=by
  refine prod_le_one (λ _ _↦ by positivity) (λ p hp↦ ?_)
  have b55 : (256:ℝ)≤ (p:ℝ):=by exact_mod_cast (by have:=(Qa.mp hp).2;omega : 256≤ p)
  have c92 : (2:ℝ)≤ (p:ℝ)^((1:ℝ)/8):=by
   have d59 : (256:ℝ)^((1:ℝ)/8)=2:=by
    rw [show (256:ℝ)=(2:ℝ)^(8:ℕ) by norm_num,← rpow_natCast,← Qb (by norm_num)]
    norm_num
   rw [← d59]
   exact rple (by norm_num) b55 (by norm_num)
  have vt : ((q.factorization p:ℝ)+1)≤ ((p:ℝ)^((1:ℝ)/8))^(q.factorization p):=by
   have h2k : q.factorization p+1≤ 2^(q.factorization p):=Nat.lt_two_pow_self
   calc ((q.factorization p:ℝ)+1)≤ (2:ℝ)^(q.factorization p):=by exact_mod_cast h2k
     _ ≤ ((p:ℝ)^((1:ℝ)/8))^(q.factorization p):=plpl (by norm_num) c92 _
  exact (Q5 (Z2 (by linarith) _)).mpr vt
 have kb : (1:ℝ)/2≤ log 2:=by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have f08 : exp 1< 4:=Z4 W4 (by norm_num)
  have b2 : (exp ((1:ℝ)/2))^2=exp 1:=by rw [sq,← Real.exp_add];norm_num
  nlinarith [QY ((1:ℝ)/2)]
 have no : ∏ p∈S_lo,(((q.factorization p:ℝ)+1)/((p:ℝ)^((1:ℝ)/8))^(q.factorization p))≤ divC18:=by
  have c0 : ∀ p∈S_lo,
    ((q.factorization p:ℝ)+1)/((p:ℝ)^((1:ℝ)/8))^(q.factorization p)≤ 20:=by
   intro p hp
   have n8 : (2:ℝ)≤ (p:ℝ):=by exact_mod_cast (Nat.prime_of_mem_primeFactors (Qa.mp hp).1).two_le
   set k:=q.factorization p
   have d60 : (2:ℝ)^((1:ℝ)/8)≤ (p:ℝ)^((1:ℝ)/8) :=
    rple (by norm_num) n8 (by norm_num)
   have d73 : 1+(k:ℝ)/16≤ ((p:ℝ)^((1:ℝ)/8))^k:=by
    have h1 : 1+(k:ℝ)/16≤ exp ((k:ℝ)*(log 2/8)):=by
     have:=Wv ((k:ℝ)*(log 2/8))
     have hkm : (k:ℝ)/16≤ (k:ℝ)*(log 2/8):=by nlinarith [ncnn (α:=ℝ) k]
     linarith
    have h2 : exp ((k:ℝ)*(log 2/8))=((2:ℝ)^((1:ℝ)/8))^k:=by
     rw [← rpow_natCast,← Qb (by norm_num),Wq (by norm_num : (0:ℝ)< 2)]
     congr 1;ring
    calc 1+(k:ℝ)/16≤ ((2:ℝ)^((1:ℝ)/8))^k:=by linarith
      _ ≤ ((p:ℝ)^((1:ℝ)/8))^k:=plpl (by positivity) d60 k
   rw [div_le_iff₀ (by linarith [ncnn (α:=ℝ) k])]
   nlinarith [ncnn (α:=ℝ) k]
  have g9 : S_lo.card≤ 256:=by
   calc S_lo.card≤ (range 256).card :=
         Qu (λ p hp↦ QD.mpr (Qa.mp hp).2)
     _ = 256:=card_range 256
  calc ∏ p∈S_lo,(((q.factorization p:ℝ)+1)/((p:ℝ)^((1:ℝ)/8))^(q.factorization p))
      ≤ ∏ _p∈S_lo,(20:ℝ):=Zi (λ _ _↦ by positivity) c0
    _ = (20:ℝ)^S_lo.card:=Z7 _
    _ = (20:ℝ)^(S_lo.card:ℝ):=(rpow_natCast 20 _).symm
    _ ≤ divC18:=rplex (by norm_num) (by exact_mod_cast g9)
 have ev : 0≤ ∏ p∈S_lo,(((q.factorization p:ℝ)+1)/((p:ℝ)^((1:ℝ)/8))^(q.factorization p)) :=
  pnnf λ _ _↦ by positivity
 calc (∏ p∈S_lo,_)*(∏ p∈S_hi,_)≤ (∏ p∈S_lo,_)*1:=mlml ex ev
   _ ≤ divC18:=by linarith
noncomputable def Wp (K p s:ℕ):ℝ:=
 (1/(((K/4)*p:ℕ):ℝ)) *
  ∑ a∈Icc 1 ((K/4)*p),∑ b∈Icc ((K/4)*p) (4*K*p),
   if a+b=s then (1:ℝ) else 0
lemma Wp_nonneg (K p s:ℕ) : 0≤ Wp K p s:=by
 unfold Wp
 refine mnn (by positivity) (snn λ _ _↦ snn λ _ _↦ ?_)
 split_ifs <;> norm_num
lemma Wp_le_one (K p s:ℕ) (hK : 64≤ K) (hp : 1≤ p) : Wp K p s≤ 1:=by
 unfold Wp
 set L₁:=(K/4)*p
 have oj : 1≤ L₁:=QG (by omega) hp
 have s1 : (0:ℝ)< L₁:=by exact_mod_cast oj
 have e2 : ∀ a∈Icc 1 L₁,
   ∑ b∈Icc L₁ (4*K*p),(if a+b=s then (1:ℝ) else 0)≤ 1:=fun a _=>by
  by_cases c4 : a≤ s∧s - a∈Icc L₁ (4*K*p)
  ·
   have f2 : ∑ b∈Icc L₁ (4*K*p),(if a+b=s then (1:ℝ) else 0)=1:=by
    rw [Zp (s - a)]
    · rw [Q0 (by omega)]
    · intro b _ a6;rw [Qq (by omega)]
    · intro c6;exact absurd c4.2 c6
   linarith
  ·
   have f2 : ∑ b∈Icc L₁ (4*K*p),(if a+b=s then (1:ℝ) else 0)=0:=by
    refine Qz λ b hb↦ Qq λ m1↦ c4 ⟨by omega,by rwa [show s - a=b by omega]⟩
   linarith
 calc (1/(L₁:ℝ))*∑ a∈Icc 1 L₁,∑ b∈Icc L₁ (4*K*p),(if a+b=s then (1:ℝ) else 0)
     ≤ (1/(L₁:ℝ))*∑ _a∈Icc 1 L₁,(1:ℝ) :=
       mlml (sls e2) (by positivity)
   _ = (1/(L₁:ℝ))*(L₁:ℝ):=by rw [sum_const,Nat.card_Icc];simp
   _ = 1:=Zc s1.ne'
lemma Wp_eq_one (K p s:ℕ) (hK : 64≤ K) (hp : 1≤ p) (u3 : K*p≤ s) (u4 : s≤ 4*K*p) :
  Wp K p s=1:=by
 unfold Wp
 set L₁:=(K/4)*p
 have oj : 1≤ L₁:=QG (by omega) hp
 have s1 : (0:ℝ)< L₁:=by exact_mod_cast oj
 have f53 : 2*L₁≤ K*p:=by
  have : 2*(K/4)≤ K:=by omega
  calc 2*L₁=(2*(K/4))*p:=by ring
    _ ≤ K*p:=Qm p this
 have e2 : ∀ a∈Icc 1 L₁,
   ∑ b∈Icc L₁ (4*K*p),(if a+b=s then (1:ℝ) else 0)=1:=fun a ha=>by
  have kp:=mem_Icc.mp ha
  have c4 : s - a∈Icc L₁ (4*K*p):=mem_Icc.mpr ⟨by omega,by omega⟩
  rw [Zp (s - a)]
  · rw [Q0 (by omega)]
  · intro b _ a6;rw [Qq (by omega)]
  · intro c6;exact absurd c4 c6
 rw [scong rfl e2,sum_const,Nat.card_Icc]
 simp [s1.ne']
lemma Wp_eq_zero_of_gt (K p s:ℕ) (_hK : 64≤ K) (hs : 5*K*p< s) : Wp K p s=0:=by
 unfold Wp
 have z4 : ∑ a∈Icc 1 ((K/4)*p),∑ b∈Icc ((K/4)*p) (4*K*p),
   (if a+b=s then (1:ℝ) else 0)=0:=by
  refine Qz λ a ha↦ Qz λ b hb↦ Qq ?_
  have u5:=(mem_Icc.mp ha).2
  have hb2:=(mem_Icc.mp hb).2
  have a83 : (K/4)*p≤ K*p:=Qm p (QW K 4)
  have h5 : K*p+4*K*p=5*K*p:=by ring
  omega
 rw [z4,mul_zero]
noncomputable def WpHat (K p:ℕ) (ξ:ℝ):ℂ:=
 ∑ s∈Icc 1 (5*K*p),(Wp K p s:ℂ)*eC ((s:ℝ)*ξ)
lemma WpHat_eq_sum_of_le (K p B:ℕ) (hK : 64≤ K) (hB : 5*K*p≤ B) (ξ:ℝ) :
  ∑ s∈Icc 1 B,(Wp K p s:ℂ)*eC ((s:ℝ)*ξ)=WpHat K p ξ:=by
 unfold WpHat
 symm
 refine XH (λ s hs↦ mem_Icc.mpr ⟨(mem_Icc.mp hs).1,(mem_Icc.mp hs).2.trans hB⟩) ?_
 intro s hs c6
 have r5 : 5*K*p< s:=by
  have:=mem_Icc.mp hs
  by_contra b4;push Not at b4
  exact c6 (mem_Icc.mpr ⟨this.1,b4⟩)
 rw [Wp_eq_zero_of_gt K p s hK r5,ofReal_zero,zero_mul]
lemma WpHat_eq_prod (K p:ℕ) (_hK : 64≤ K) (_hp : 1≤ p) (ξ:ℝ) :
  WpHat K p ξ=(1/(((K/4)*p:ℕ):ℂ)) *
   (∑ a∈Icc 1 ((K/4)*p),eC ((a:ℝ)*ξ)) *
   (∑ b∈Icc ((K/4)*p) (4*K*p),eC ((b:ℝ)*ξ)):=by
 unfold WpHat Wp
 set L₁:=(K/4)*p
 have a83 : L₁≤ K*p:=Qm p (QW K 4)
 have c3 : ∑ s∈Icc 1 (5*K*p),
    (((1/(L₁:ℝ))*∑ a∈Icc 1 L₁,∑ b∈Icc L₁ (4*K*p),
      if a+b=s then (1:ℝ) else 0:ℝ):ℂ)*eC ((s:ℝ)*ξ) =
   (1/(L₁:ℂ))*∑ s∈Icc 1 (5*K*p),
    ∑ a∈Icc 1 L₁,∑ b∈Icc L₁ (4*K*p),
     (if a+b=s then eC ((s:ℝ)*ξ) else 0):=by
  rw [mul_sum]
  refine scong rfl λ s _↦ ?_
  rw [ofReal_mul,ofReal_div,ofReal_one,ofReal_natCast,
    mul_assoc,ofReal_sum,sum_mul]
  congr 1
  refine scong rfl λ a _↦ ?_
  rw [ofReal_sum,sum_mul]
  refine scong rfl λ b _↦ ?_
  split_ifs <;> simp
 rw [c3,sum_comm]
 have h9 : ∑ a∈Icc 1 L₁,∑ s∈Icc 1 (5*K*p),
    ∑ b∈Icc L₁ (4*K*p),(if a+b=s then eC ((s:ℝ)*ξ) else 0) =
   ∑ a∈Icc 1 L₁,∑ b∈Icc L₁ (4*K*p),
    eC ((a:ℝ)*ξ)*eC ((b:ℝ)*ξ):=by
  refine scong rfl λ a ha↦ ?_
  rw [sum_comm]
  refine scong rfl λ b hb↦ ?_
  have kp:=mem_Icc.mp ha
  have f16:=mem_Icc.mp hb
  have h5 : K*p+4*K*p=5*K*p:=by ring
  have c4 : a+b∈Icc 1 (5*K*p):=mem_Icc.mpr ⟨by omega,by omega⟩
  rw [Zp (a+b)]
  · rw [Q0 rfl,← eCa];congr 1;push_cast;ring
  · intro s _ a6;exact Qq (Ne.symm a6)
  · intro c6;exact absurd c4 c6
 rw [h9]
 have i2 : ∑ a∈Icc 1 L₁,∑ b∈Icc L₁ (4*K*p),
    eC ((a:ℝ)*ξ)*eC ((b:ℝ)*ξ) =
   (∑ a∈Icc 1 L₁,eC ((a:ℝ)*ξ)) *
   (∑ b∈Icc L₁ (4*K*p),eC ((b:ℝ)*ξ)):=by
  rw [sum_mul]
  refine scong rfl λ a _↦ (mul_sum _ _ _).symm
 rw [i2,← mul_assoc]
lemma norm_WpHat_le_trivial (K p:ℕ) (hK : 64≤ K) (hp : 1≤ p) (ξ:ℝ) :
  ‖WpHat K p ξ‖≤ 4*(K:ℝ)*(p:ℝ):=by
 rw [WpHat_eq_prod K p hK hp ξ,norm_mul,norm_mul]
 set L₁:=(K/4)*p
 have oj : 1≤ L₁:=QG (by omega) hp
 have s1 : (0:ℝ)< L₁:=by exact_mod_cast oj
 have h1 : ‖(1:ℂ)/(L₁:ℂ)‖=1/(L₁:ℝ):=by rw [norm_div,norm_one,Complex.norm_natCast]
 have h2 : ‖∑ a∈Icc 1 L₁,eC ((a:ℝ)*ξ)‖≤ (L₁:ℝ):=by
  calc _ ≤ ∑ _a∈Icc 1 L₁,‖eC ((_:ℝ)*ξ)‖:=Qj _ _
    _ = (L₁:ℝ):=by simp [neC,Nat.card_Icc]
 have h3 : ‖∑ b∈Icc L₁ (4*K*p),eC ((b:ℝ)*ξ)‖≤ 4*(K:ℝ)*(p:ℝ):=by
  have e5 : (Icc L₁ (4*K*p)).card≤ 4*K*p:=by rw [Nat.card_Icc];omega
  calc _ ≤ ∑ _b∈Icc L₁ (4*K*p),‖eC ((_:ℝ)*ξ)‖:=Qj _ _
    _ = ((Icc L₁ (4*K*p)).card:ℝ):=by simp [neC]
    _ ≤ 4*(K:ℝ)*(p:ℝ):=by exact_mod_cast e5
 rw [h1]
 calc 1/(L₁:ℝ)*‖∑ a∈Icc 1 L₁,eC ((a:ℝ)*ξ)‖ *
       ‖∑ b∈Icc L₁ (4*K*p),eC ((b:ℝ)*ξ)‖
     ≤ 1/(L₁:ℝ)*(L₁:ℝ)*(4*(K:ℝ)*(p:ℝ)) :=
       mlm (mlml h2 (by positivity)) h3 (nrmnn _) (by positivity)
   _ = 4*(K:ℝ)*(p:ℝ):=by field_simp
lemma norm_sum_Icc_eChar_le (a b:ℕ) (ξ:ℝ) (hξ : 0< dI ξ) :
  ‖∑ n∈Icc a b,eC ((n:ℝ)*ξ)‖≤ 1/(2*dI ξ):=by
 by_cases m1 : b< a
 ·
  have : Icc a b=∅:=Finset.Icc_eq_empty_of_lt m1
  rw [this,Finset.sum_empty,Xn];positivity
 push Not at m1
 have c3 : ∑ n∈Icc a b,eC ((n:ℝ)*ξ) =
   ∑ k∈range (b+1 - a),eC ((((a:ℤ)+(k:ℤ):ℤ):ℝ)*ξ):=by
  refine XP (λ n _↦ n - a) (λ n hn↦ QD.mpr (by have:=mem_Icc.mp hn;omega))
   (λ n₁ gt n₂ gs h↦ by have:=mem_Icc.mp gt;have:=mem_Icc.mp gs;omega)
   (λ k hk↦ ⟨a+k,mem_Icc.mpr ⟨by omega,by have:=QD.mp hk;omega⟩,by omega⟩)
   (λ n hn↦ by
    have:=(mem_Icc.mp hn).1
    congr 1;congr 1
    exact_mod_cast (by omega : (n:ℤ)=(a:ℤ)+((n - a:ℕ):ℤ)))
 rw [c3]
 exact norm_sum_eChar_range_le (a:ℤ) (b+1 - a) ξ hξ
lemma norm_WpHat_le_inv_distSq (K p:ℕ) (hK : 64≤ K) (hp : 1≤ p) (ξ:ℝ) (hξ : 0< dI ξ) :
  ‖WpHat K p ξ‖≤ 2/((K:ℝ)*(p:ℝ)*(dI ξ)^2):=by
 rw [WpHat_eq_prod K p hK hp ξ,norm_mul,norm_mul]
 set L₁:=(K/4)*p
 have e64 : (K:ℝ)*(p:ℝ)/8≤ (L₁:ℝ):=by
  have h1 : K≤ 8*(K/4):=by omega
  have h2 : K*p≤ 8*L₁:=by
   calc K*p≤ (8*(K/4))*p:=Qm p h1
     _ = 8*L₁:=by ring
  have h3 : (K:ℝ)*(p:ℝ)≤ 8*(L₁:ℝ):=by exact_mod_cast h2
  linarith
 have s1 : (0:ℝ)< L₁:=by
  have : 0< (K:ℝ)*(p:ℝ)/8:=by positivity
  linarith
 have h1 : ‖(1:ℂ)/(L₁:ℂ)‖=1/(L₁:ℝ):=by rw [norm_div,norm_one,Complex.norm_natCast]
 have h2:=norm_sum_Icc_eChar_le 1 L₁ ξ hξ
 have h3:=norm_sum_Icc_eChar_le L₁ (4*K*p) ξ hξ
 rw [h1]
 calc 1/(L₁:ℝ)*‖∑ a∈Icc 1 L₁,eC ((a:ℝ)*ξ)‖ *
       ‖∑ b∈Icc L₁ (4*K*p),eC ((b:ℝ)*ξ)‖
     ≤ 1/(L₁:ℝ)*(1/(2*dI ξ))*(1/(2*dI ξ)) :=
       mlm (mlml h2 (by positivity)) h3 (nrmnn _) (by positivity)
   _ = 1/(4*(L₁:ℝ)*(dI ξ)^2):=by ring
   _ ≤ 1/(4*((K:ℝ)*(p:ℝ)/8)*(dI ξ)^2) :=
       odle (by positivity) (by nlinarith [Qh (dI ξ)])
   _ = 2/((K:ℝ)*(p:ℝ)*(dI ξ)^2):=by ring
noncomputable def D_trig (K M:ℕ) (P : Finset ℕ) (θ:ℝ):ℂ:=
 ∑ s∈Icc 1 (10*K*M),
  ((∑ p∈P,((if p ∣ s then (1:ℝ) else 0) - 1/(p:ℝ))*Wp K p s:ℝ):ℂ)*eC ((s:ℝ)*θ)
lemma D_trig_eq_sum_WpHat (K M:ℕ) (hK : 64≤ K) (hM : 1≤ M) (P : Finset ℕ)
  (hP : P⊆Icc M (2*M)) (θ:ℝ) :
  D_trig K M P θ=∑ p∈P,(1/(p:ℂ))*∑ a∈Icc 1 (p - 1),WpHat K p (θ - (a:ℝ)/(p:ℝ)):=by
 unfold D_trig
 have e2 : ∀ s∈Icc 1 (10*K*M),
   ((∑ p∈P,((if p ∣ s then (1:ℝ) else 0) - 1/(p:ℝ))*Wp K p s:ℝ):ℂ)*eC ((s:ℝ)*θ) =
   ∑ p∈P,(1/(p:ℂ))*∑ a∈Icc 1 (p - 1),
    (Wp K p s:ℂ)*eC ((s:ℝ)*(θ - (a:ℝ)/(p:ℝ))):=by
  intro s _
  rw [ofReal_sum,sum_mul]
  refine scong rfl λ p hp↦ ?_
  have o4 : 1≤ p:=by have:=(mem_Icc.mp (hP hp)).1;omega
  have b6 : (0:ℝ)< p:=by exact_mod_cast o4
  have e17 : (p:ℂ)≠0:=by exact_mod_cast (by omega : p≠0)
  have aa : ∑ a∈Icc 1 (p - 1),eC (-((s:ℝ)*(a:ℝ)/(p:ℝ))) =
    (if p ∣ s then (p:ℂ) else 0) - 1:=by
   have ao:=sum_eChar_div_nat p o4 (-(s:ℤ))
   have eg : range p=insert 0 (Icc 1 (p - 1)):=by ext a;simp only [mem_range,mem_insert,mem_Icc];omega
   have kv : (0:ℕ) ∉ Icc 1 (p - 1):=by simp
   rw [eg,Q4 kv] at ao
   have oe : eC (((0:ℕ):ℝ)*((-(s:ℤ):ℤ):ℝ)/(p:ℝ))=1:=by simp [eC0]
   rw [oe] at ao
   have i0 : ∑ a∈Icc 1 (p - 1),eC ((a:ℝ)*((-(s:ℤ):ℤ):ℝ)/(p:ℝ)) =
     ∑ a∈Icc 1 (p - 1),eC (-((s:ℝ)*(a:ℝ)/(p:ℝ))) :=
    scong rfl λ a _↦ by congr 1;push_cast;ring
   rw [i0] at ao
   have b7 : ((p:ℤ) ∣ -(s:ℤ))↔p ∣ s:=by rw [dvd_neg];exact_mod_cast Iff.rfl
   simp only [b7] at ao
   exact eq_sub_of_add_eq' ao
  have fg : (((if p ∣ s then (1:ℝ) else 0) - 1/(p:ℝ):ℝ):ℂ) =
    (1/(p:ℂ))*∑ a∈Icc 1 (p - 1),eC (-((s:ℝ)*(a:ℝ)/(p:ℝ))):=by
   rw [aa]
   split_ifs
   · push_cast;field_simp
   · push_cast;field_simp;ring
  calc ((((if p ∣ s then (1:ℝ) else 0) - 1/(p:ℝ))*Wp K p s:ℝ):ℂ)*eC ((s:ℝ)*θ)
      = ((((if p ∣ s then (1:ℝ) else 0) - 1/(p:ℝ):ℝ):ℂ))*((Wp K p s:ℂ)*eC ((s:ℝ)*θ)):=by rw [ofReal_mul];ring
    _ = (1/(p:ℂ))*(∑ a∈Icc 1 (p - 1),eC (-((s:ℝ)*(a:ℝ)/(p:ℝ)))) *
          ((Wp K p s:ℂ)*eC ((s:ℝ)*θ)):=by rw [fg]
    _ = (1/(p:ℂ))*∑ a∈Icc 1 (p - 1),
          (Wp K p s:ℂ)*eC ((s:ℝ)*(θ - (a:ℝ)/(p:ℝ))):=by
        rw [mul_assoc,sum_mul]
        congr 1
        refine scong rfl λ a _↦ ?_
        have he : eC (-((s:ℝ)*(a:ℝ)/(p:ℝ)))*eC ((s:ℝ)*θ) =
            eC ((s:ℝ)*(θ - (a:ℝ)/(p:ℝ))):=by
          rw [← eCa];congr 1;ring
        calc eC (-((s:ℝ)*(a:ℝ)/(p:ℝ)))*((Wp K p s:ℂ)*eC ((s:ℝ)*θ))
            = (Wp K p s:ℂ)*(eC (-((s:ℝ)*(a:ℝ)/(p:ℝ)))*eC ((s:ℝ)*θ)):=by ring
          _ = (Wp K p s:ℂ)*eC ((s:ℝ)*(θ - (a:ℝ)/(p:ℝ))):=by rw [he]
 rw [scong rfl e2,sum_comm]
 refine scong rfl λ p hp↦ ?_
 rw [← mul_sum]
 congr 1
 rw [sum_comm]
 refine scong rfl λ a _↦ ?_
 have ql : p≤ 2*M:=(mem_Icc.mp (hP hp)).2
 exact WpHat_eq_sum_of_le K p (10*K*M) hK (by nlinarith) _
lemma n_orth (K M:ℕ) (hK : 64≤ K) (hM : pM0≤ M)
  (P Q : Finset ℕ)
  (hP : P⊆(Icc M (2*M)).filter Nat.Prime)
  (hQ : Q⊆(Icc (K*M) (2*(K*M))).filter Nat.Prime)
  (i4 : ∀ p∈P,∀ q₁∈Q,∀ q₂∈Q,p ∣ q₁+q₂→q₁=q₂) :
  (Q.card:ℝ)^2*((P.card:ℝ)/(2*(M:ℝ))) ≤
   (1/((64*K*M:ℕ):ℝ))*∑ j∈range (64*K*M),
    ‖∑ q∈Q,eC ((q:ℝ)*((j:ℝ)/((64*K*M:ℕ):ℝ)))‖^2 *
     ‖D_trig K M P ((j:ℝ)/((64*K*M:ℕ):ℝ))‖:=by
 set L:=64*K*M
 have oi : (2^16)^100≤ M:=(Qo _ _).trans hM
 have hM3 : 3≤ M:=by
  have : 3≤ (2^16)^100:=by
   calc 3≤ 2^16:=by norm_num
     _ ≤ (2^16)^100:=Zu (by norm_num) (2^16)
  omega
 have d4 : 0< L:=by positivity
 have g4 : (0:ℝ)< L:=by positivity
 have af : ∀ p∈P,∀ q₁∈Q,∀ q₂∈Q,¬ (p ∣ q₁+q₂):=by
  intro p hp q₁ g1 q₂ i7 hd
  have a7:=Qa.mp (hP hp)
  have gl:=Qa.mp (hQ g1)
  have b9:=i4 p hp q₁ g1 q₂ i7 hd
  subst b9
  have h2q : p ∣ 2*q₁:=by simpa [two_mul] using hd
  rcases a7.2.dvd_mul.mp h2q with h2 | hq
  · have:=(mem_Icc.mp a7.1).1;have:=Qc (by omega) h2;omega
  ·
   rcases gl.2.eq_one_or_self_of_dvd p hq with h1 | df
   · exact a7.2.ne_one h1
   ·
    have ql:=(mem_Icc.mp a7.1).2
    have f34:=(mem_Icc.mp gl.1).1
    have : 2*M< K*M:=by nlinarith
    omega
 set coeff : ℕ→ℝ:=fun s=>∑ p∈P,((if p ∣ s then (1:ℝ) else 0) - 1/(p:ℝ))*Wp K p s
 have hid : (1/(L:ℂ))*∑ j∈range L,
    (∑ q∈Q,eC ((q:ℝ)*((j:ℝ)/(L:ℝ))))^2 *
     starRingEnd ℂ (D_trig K M P ((j:ℝ)/(L:ℝ))) =
   -(((Q.card:ℝ)^2*∑ p∈P,(1/(p:ℝ)):ℝ):ℂ):=by
  have g7 : ∑ j∈range L,
     (∑ q∈Q,eC ((q:ℝ)*((j:ℝ)/(L:ℝ))))^2 *
      starRingEnd ℂ (D_trig K M P ((j:ℝ)/(L:ℝ))) =
    ∑ q₁∈Q,∑ q₂∈Q,∑ s∈Icc 1 (10*K*M),
     (coeff s:ℂ)*∑ j∈range L,
      eC ((j:ℝ)*((((q₁+q₂:ℕ):ℤ) - (s:ℤ):ℤ):ℝ)/(L:ℝ)):=by
   have c0 : ∀ j∈range L,
     (∑ q∈Q,eC ((q:ℝ)*((j:ℝ)/(L:ℝ))))^2 *
      starRingEnd ℂ (D_trig K M P ((j:ℝ)/(L:ℝ))) =
     ∑ q₁∈Q,∑ q₂∈Q,∑ s∈Icc 1 (10*K*M),
      (coeff s:ℂ)*eC ((j:ℝ)*((((q₁+q₂:ℕ):ℤ) - (s:ℤ):ℤ):ℝ)/(L:ℝ)):=by
    intro j _
    rw [sq,sum_mul,sum_mul]
    refine scong rfl λ q₁ _↦ ?_
    rw [mul_sum,sum_mul]
    refine scong rfl λ q₂ _↦ ?_
    unfold D_trig
    rw [map_sum,mul_sum]
    refine scong rfl λ s _↦ ?_
    rw [Wb,conj_ofReal,eCj]
    have he : eC ((q₁:ℝ)*((j:ℝ)/(L:ℝ)))*eC ((q₂:ℝ)*((j:ℝ)/(L:ℝ))) *
      eC (-((s:ℝ)*((j:ℝ)/(L:ℝ)))) =
      eC ((j:ℝ)*((((q₁+q₂:ℕ):ℤ) - (s:ℤ):ℤ):ℝ)/(L:ℝ)):=by
     rw [← eCa,← eCa];congr 1;push_cast;ring
    calc eC ((q₁:ℝ)*((j:ℝ)/(L:ℝ)))*eC ((q₂:ℝ)*((j:ℝ)/(L:ℝ))) *
          ((coeff s:ℂ)*eC (-((s:ℝ)*((j:ℝ)/(L:ℝ)))))
        = (coeff s:ℂ)*(eC ((q₁:ℝ)*((j:ℝ)/(L:ℝ)))*eC ((q₂:ℝ)*((j:ℝ)/(L:ℝ))) *
            eC (-((s:ℝ)*((j:ℝ)/(L:ℝ))))):=by ring
      _ = _:=by rw [he]
   rw [scong rfl c0,sum_comm]
   refine scong rfl λ q₁ _↦ ?_
   rw [sum_comm]
   refine scong rfl λ q₂ _↦ ?_
   rw [sum_comm]
   refine scong rfl λ s _↦ (mul_sum _ _ _).symm
  rw [g7]
  have e2 : ∀ q₁∈Q,∀ q₂∈Q,
    ∑ s∈Icc 1 (10*K*M),(coeff s:ℂ) *
     ∑ j∈range L,eC ((j:ℝ)*((((q₁+q₂:ℕ):ℤ) - (s:ℤ):ℤ):ℝ)/(L:ℝ)) =
    (L:ℂ)*(-((∑ p∈P,1/(p:ℝ):ℝ):ℂ)):=by
   intro q₁ g1 q₂ i7
   have ej:=mem_Icc.mp (Qa.mp (hQ g1)).1
   have ei:=mem_Icc.mp (Qa.mp (hQ i7)).1
   have c4 : q₁+q₂∈Icc 1 (10*K*M):=mem_Icc.mpr ⟨by nlinarith,by nlinarith⟩
   rw [Zp (q₁+q₂)]
   ·
    rw [sum_eChar_div_nat L d4,Q0 (by simp)]
    have ij : coeff (q₁+q₂)=-(∑ p∈P,1/(p:ℝ)):=by
     simp only [coeff,← Finset.sum_neg_distrib]
     refine scong rfl λ p hp↦ ?_
     have f8:=mem_Icc.mp (Qa.mp (hP hp)).1
     have hwp:=Wp_eq_one K p (q₁+q₂) hK (by omega) (by nlinarith) (by nlinarith)
     rw [Qq (af p hp q₁ g1 q₂ i7),hwp];ring
    rw [ij,Complex.ofReal_neg];ring
   ·
    intro s hs a6
    rw [sum_eChar_div_nat L d4,Qq]
    · ring
    ·
     intro hd
     obtain ⟨t,ht⟩:=hd
     have b30:=mem_Icc.mp hs
     have q8 : t=0:=by
      by_contra du
      have h1 : (1:ℤ)≤ |t| := QL du
      have j4 : (L:ℤ)≤ |(L:ℤ)*t| := by rw [abs_mul,Qg (by exact_mod_cast d4)];nlinarith
      have b3 : |(((q₁+q₂:ℕ):ℤ) - (s:ℤ))| < (L:ℤ):=by
       have f35 : (((q₁+q₂:ℕ):ℤ))≤ 4*(K:ℤ)*(M:ℤ):=by
        have : q₁+q₂≤ 4*K*M:=by nlinarith [ej.2,ei.2]
        exact_mod_cast this
       have e99 : (s:ℤ)≤ 10*(K:ℤ)*(M:ℤ):=by exact_mod_cast b30.2
       have ul : (L:ℤ)=64*(K:ℤ)*(M:ℤ):=by simp only [L];push_cast;ring
       have d74 : (0:ℤ)< (K:ℤ)*(M:ℤ):=by positivity
       rw [Xg];constructor <;> nlinarith
      linarith [show |(((q₁+q₂:ℕ):ℤ) - (s:ℤ))| = |(L:ℤ)*t| by rw [ht]]
     rw [q8,mul_zero] at ht
     exact a6 (by omega)
   · intro c6;exact absurd c4 c6
  have b20 : ∑ q₁∈Q,∑ q₂∈Q,∑ s∈Icc 1 (10*K*M),(coeff s:ℂ) *
     ∑ j∈range L,eC ((j:ℝ)*((((q₁+q₂:ℕ):ℤ) - (s:ℤ):ℤ):ℝ)/(L:ℝ)) =
    (L:ℂ)*(-(((Q.card:ℝ)^2*∑ p∈P,(1/(p:ℝ)):ℝ):ℂ)):=by
   rw [scong rfl λ q₁ g1↦ scong rfl λ q₂ i7↦ e2 q₁ g1 q₂ i7]
   simp only [sum_const,nsmul_eq_mul,ofReal_mul,ofReal_pow,ofReal_natCast]
   ring
  rw [b20]
  have f48 : (L:ℂ)≠0:=by exact_mod_cast d4.ne'
  field_simp
 have qq : (Q.card:ℝ)^2*∑ p∈P,(1/(p:ℝ)) ≤
   (1/(L:ℝ))*∑ j∈range L,
    ‖∑ q∈Q,eC ((q:ℝ)*((j:ℝ)/(L:ℝ)))‖^2*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖:=by
  have h1:=congrArg norm hid
  rw [norm_neg,norm_real,Real.norm_eq_abs,
    Qk (mnn (Qh _) (snn λ _ _↦ by positivity))] at h1
  rw [← h1,norm_mul,norm_div,norm_one,Complex.norm_natCast]
  refine mlml ?_ (by positivity)
  calc ‖∑ j∈range L,(∑ q∈Q,eC ((q:ℝ)*((j:ℝ)/(L:ℝ))))^2 *
          starRingEnd ℂ (D_trig K M P ((j:ℝ)/(L:ℝ)))‖
      ≤ ∑ j∈range L,‖(∑ q∈Q,eC ((q:ℝ)*((j:ℝ)/(L:ℝ))))^2 *
          starRingEnd ℂ (D_trig K M P ((j:ℝ)/(L:ℝ)))‖:=Qj _ _
    _ = ∑ j∈range L,‖∑ q∈Q,eC ((q:ℝ)*((j:ℝ)/(L:ℝ)))‖^2 *
          ‖D_trig K M P ((j:ℝ)/(L:ℝ))‖:=by
        refine scong rfl λ j _↦ by rw [norm_mul,norm_pow,RCLike.norm_conj]
 have c07 : (P.card:ℝ)/(2*(M:ℝ))≤ ∑ p∈P,(1/(p:ℝ)):=by
  calc (P.card:ℝ)/(2*(M:ℝ))=∑ _p∈P,(1/(2*(M:ℝ))):=by
        rw [sum_const,nsmul_eq_mul];ring
    _ ≤ ∑ p∈P,(1/(p:ℝ)):=sls λ p hp↦ by
        have f8:=mem_Icc.mp (Qa.mp (hP hp)).1
        exact odle (by exact_mod_cast (by omega : 0< p)) (by exact_mod_cast f8.2)
 exact (mlml c07 (Qh _)).trans qq
noncomputable def nCC:ℝ:= 80*(36+1+24*c34+48*c34*divC18+2400)
lemma nCC_pos : 0< nCC:=by
 unfold nCC
 have hc:=c34_ge_one
 have hd:=divC18_pos
 nlinarith
lemma nHI_mb (M q m:ℕ) (a:ℤ) (θ β:ℝ)
  (hM : pM0≤ M) (c5 : 1≤ q) (m9 : q≤ ⌊(M:ℝ)^((1:ℝ)/2)⌋₊)
  (c8 : Int.gcd a q=1) (s3 : β=θ - (a:ℝ)/(q:ℝ))
  (e4 : |β| ≤ 1/((q:ℝ)*(M:ℝ)^((1:ℝ)/2)))
  (j7 : 1≤ m) (i3 : (m:ℝ)≤ (M:ℝ)^((1:ℝ)/50)) :
  let D:=sieveD M
  ‖nHI D M ((m:ℝ)*θ)‖ ≤
   (sG D * |sS D (q/Nat.gcd m q)|) *
    ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((m:ℝ)*β))‖ +
   sG D*(D:ℝ)^2*(30*(M:ℝ)^((1:ℝ)/2)*(m:ℝ)):=by
 intro D
 have d1 : bN0≤ M:=(Qr _ _).trans hM
 have d6 : 2^80≤ M:=bN0_ge.trans d1
 have d3 : 1< M:=Qd (by norm_num : 1< 2^80) d6
 have a1 : (0:ℝ)< M:=by exact_mod_cast (by omega : 0< M)
 have e6 : (1:ℝ)≤ M:=by exact_mod_cast (by omega : 1≤ M)
 have a8 : (0:ℝ)< q:=by exact_mod_cast c5
 obtain ⟨s2,e0,_,_,_⟩:=sD_bd M d6
 have b0 : 0< sG D:=sG_pos D (by omega)
 have p7 : (D:ℝ)^2≤ (M:ℝ)^((1:ℝ)/20):=by
  calc (D:ℝ)^2≤ ((M:ℝ)^((1:ℝ)/40))^2:=plpl (ncnn _) e0 2
    _ = (M:ℝ)^((1:ℝ)/20):=by rw [← rpow_natCast,← Qb a1.le];norm_num
 set d:=Nat.gcd m q
 have a3 : 0< d:=Qw q j7
 set q':=q/d
 have s8 : 1≤ q':=Q6 (Qc c5 (Qt m q)) a3
 set a':ℤ:= ((m/d:ℕ):ℤ)*a
 have b92 : Int.gcd a' q'=1:=by
  have hc1 : (m/d).Coprime q':=Nat.coprime_div_gcd_div_gcd a3
  have hc2 : a.natAbs.Coprime q' :=
   (Nat.Coprime.symm (by simpa [Int.gcd] using c8)).coprime_dvd_left (Zy (Qt m q)) |>.symm
  have ha' : a'.natAbs=(m/d)*a.natAbs:=by simp only [a'];rw [Int.natAbs_mul,Int.natAbs_natCast]
  rw [Int.gcd,ha']
  exact (hc1.mul_left hc2).gcd_eq_one
 have o0 : (m:ℝ)*θ=(a':ℝ)/(q':ℝ)+(m:ℝ)*β:=by
  have si : d*q'=q:=Qi (Qt m q)
  have sj : d*(m/d)=m:=Qi (Zo m q)
  have f12 : (d:ℝ)≠0:=by exact_mod_cast a3.ne'
  have e08 : (q':ℝ)≠0:=by exact_mod_cast (by omega : q'≠0)
  have w5 : (q:ℝ)=(d:ℝ)*(q':ℝ):=by exact_mod_cast si.symm
  have dl : (m:ℝ)=(d:ℝ)*((m/d:ℕ):ℝ):=by exact_mod_cast sj.symm
  have ax : (a':ℝ)=((m/d:ℕ):ℝ)*(a:ℝ):=by simp only [a',Int.cast_mul,Int.cast_natCast]
  rw [s3,ax,w5,dl];field_simp;ring
 have pa : (D:ℝ)^2 * |(m:ℝ)*β| ≤ 1/(4*(q':ℝ)):=by
  have xy : (4:ℝ)*(M:ℝ)^((1:ℝ)/20)*(M:ℝ)^((1:ℝ)/50)≤ (M:ℝ)^((1:ℝ)/2):=by
   have h1 : (4:ℝ)≤ (M:ℝ)^((43:ℝ)/100):=by
    have j6 : ((2^16:ℕ):ℝ)^(100:ℕ)≤ (M:ℝ):=by exact_mod_cast (Qo _ _).trans hM
    have c1:=rple (by positivity) j6 (by norm_num : (0:ℝ)≤ 43/100)
    rw [← rpow_natCast,← Qb (by positivity)] at c1
    have k9 : ((2^16:ℕ):ℝ)^(1:ℝ)≤ ((2^16:ℕ):ℝ)^(((100:ℕ):ℝ)*((43:ℝ)/100)) :=
     rplex (by norm_num) (by norm_num)
    rw [rpow_one] at k9
    have a98 : (4:ℝ)≤ ((2^16:ℕ):ℝ):=by norm_num
    linarith
   calc (4:ℝ)*(M:ℝ)^((1:ℝ)/20)*(M:ℝ)^((1:ℝ)/50)
       ≤ (M:ℝ)^((43:ℝ)/100)*(M:ℝ)^((1:ℝ)/20)*(M:ℝ)^((1:ℝ)/50) :=
         mlmr (mlmr h1 (rpnn a1.le _)) (rpnn a1.le _)
     _ = (M:ℝ)^((1:ℝ)/2):=by rw [← Qe a1,← Qe a1];congr 1;norm_num
  have c86 : (q':ℝ)≤ (q:ℝ):=by exact_mod_cast QW q d
  rw [abs_mul,Qk (ncnn m)]
  calc (D:ℝ)^2*((m:ℝ) * |β|)
      ≤ (M:ℝ)^((1:ℝ)/20)*((M:ℝ)^((1:ℝ)/50)*(1/((q:ℝ)*(M:ℝ)^((1:ℝ)/2)))) :=
        mlm p7 (mlm i3 e4 (ann _) (by positivity)) (by positivity) (by positivity)
    _ ≤ 1/(4*(q:ℝ)):=by
        rw [le_div_iff₀ (by positivity)]
        have a6 : (q:ℝ)*(M:ℝ)^((1:ℝ)/2)≠0:=by positivity
        calc (M:ℝ)^((1:ℝ)/20)*((M:ℝ)^((1:ℝ)/50)*(1/((q:ℝ)*(M:ℝ)^((1:ℝ)/2))))*(4*(q:ℝ))
            = (4*(M:ℝ)^((1:ℝ)/20)*(M:ℝ)^((1:ℝ)/50))/(M:ℝ)^((1:ℝ)/2):=by field_simp
          _ ≤ 1:=(Q5 (rppos a1 _)).mpr xy
    _ ≤ 1/(4*(q':ℝ)):=odle (by positivity) (by linarith)
 have s0:=nHI_sub D M q' a' ((m:ℝ)*β) (by omega) s8 b92 pa
 rw [← o0] at s0
 have wx : (q':ℝ)+2+4*pi*(M:ℝ) * |(m:ℝ)*β| + 2*pi*(D:ℝ)^2 * |(m:ℝ)*β| ≤
   30*(M:ℝ)^((1:ℝ)/2)*(m:ℝ):=by
  have e09 : (q':ℝ)≤ (M:ℝ)^((1:ℝ)/2) :=
   ((Wt (α:=ℝ)).mpr ((QW q d).trans m9)).trans (Q3 (by positivity))
  have d01 : (1:ℝ)≤ (m:ℝ):=by exact_mod_cast j7
  have d40 : (1:ℝ)≤ (M:ℝ)^((1:ℝ)/2):=ZX e6 (by norm_num)
  have a80 : (M:ℝ) * |(m:ℝ)*β| ≤ (M:ℝ)^((1:ℝ)/2)*(m:ℝ):=by
   rw [abs_mul,Qk (ncnn m)]
   have p2 : (1:ℝ)≤ q:=by exact_mod_cast c5
   have z2 : |β| ≤ 1/(M:ℝ)^((1:ℝ)/2):=e4.trans
    (odle (rppos a1 _)
     (by nlinarith [rppos a1 ((1:ℝ)/2)]))
   calc (M:ℝ)*((m:ℝ) * |β|)
       ≤ (M:ℝ)*((m:ℝ)*(1/(M:ℝ)^((1:ℝ)/2))) :=
         mlml (mlml z2 (ncnn m)) a1.le
     _ = ((M:ℝ)/(M:ℝ)^((1:ℝ)/2))*(m:ℝ):=by ring
     _ = (M:ℝ)^((1:ℝ)/2)*(m:ℝ):=by congr 1;rw [div_eq_iff (rppos a1 _).ne',← Qe a1];norm_num
  have te : (D:ℝ)^2≤ (M:ℝ):=p7.trans (by
   calc (M:ℝ)^((1:ℝ)/20)≤ (M:ℝ)^(1:ℝ):=rplex e6 (by norm_num)
     _ = (M:ℝ):=rpow_one _)
  have e14 : pi< 4:=Z4 XV (by norm_num)
  have c22 : (D:ℝ)^2 * |(m:ℝ)*β| ≤ (M:ℝ)^((1:ℝ)/2)*(m:ℝ) :=
   (mlmr te (ann _)).trans a80
  have tg : 4*pi*((M:ℝ) * |(m:ℝ)*β|)≤ 16*((M:ℝ)^((1:ℝ)/2)*(m:ℝ)) :=
   mlm (by linarith) a80 (by positivity) (by norm_num)
  have d56 : 2*pi*((D:ℝ)^2 * |(m:ℝ)*β|)≤ 8*((M:ℝ)^((1:ℝ)/2)*(m:ℝ)) :=
   mlm (by linarith) c22 (by positivity) (by norm_num)
  have xv : (1:ℝ)≤ (M:ℝ)^((1:ℝ)/2)*(m:ℝ):=by nlinarith
  have zx : (q':ℝ)≤ (M:ℝ)^((1:ℝ)/2)*(m:ℝ):=by nlinarith
  linarith only [tg,d56,xv,zx]
 have f6:=WF (nHI D M ((m:ℝ)*θ))
  (((sG D*sS D q':ℝ):ℂ)*∑ n∈Icc M (2*M),eC ((n:ℝ)*((m:ℝ)*β)))
 rw [norm_mul,norm_real,Real.norm_eq_abs,abs_mul,Qg b0] at f6
 have sd:=mlml wx (mnn b0.le (Qh (D:ℝ)))
 linarith only [s0,f6,sd]
lemma cpf_st (K M q:ℕ) (a:ℤ) (θ β:ℝ)
  (hK : 64≤ K) (hM : pM0≤ M) (d7 : (K:ℝ)≤ (M:ℝ)^((1:ℝ)/100))
  (P : Finset ℕ) (hP : P⊆(Icc M (2*M)).filter Nat.Prime)
  (c5 : 1≤ q) (m9 : q≤ ⌊(M:ℝ)^((1:ℝ)/2)⌋₊) (c8 : Int.gcd a q=1)
  (s3 : β=θ - (a:ℝ)/(q:ℝ))
  (e4 : |β| ≤ 1/((q:ℝ)*(M:ℝ)^((1:ℝ)/2))) :
  let δ:ℝ:= (K:ℝ)^(-(1:ℝ)/3)
  let H:ℕ:= ⌊1/(2*δ)⌋₊
  let D:ℕ:= sieveD M
  ((P.filter (λ p : ℕ↦ dI ((p:ℝ)*θ)≤ δ)).card:ℝ)*sG D ≤
   37*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ) +
   24*δ*∑ h∈Icc 1 (H - 1),
    (sG D * |sS D (q/Nat.gcd h q)|) *
     ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((h:ℝ)*β))‖:=by
 intro δ H D
 have d1 : bN0≤ M:=(Qr _ _).trans hM
 have d6 : 2^80≤ M:=bN0_ge.trans d1
 have d3 : 1< M:=Qd (by norm_num : 1< 2^80) d6
 have a1 : (0:ℝ)< M:=by exact_mod_cast (by omega : 0< M)
 have e6 : (1:ℝ)≤ M:=by exact_mod_cast (by omega : 1≤ M)
 have b5 : 0< log M:=QK (by exact_mod_cast d3)
 have a5 : (0:ℝ)< K:=by positivity
 have u0 : (64:ℝ)≤ K:=by exact_mod_cast hK
 have a8 : (0:ℝ)< q:=by exact_mod_cast c5
 have g6 : 0< δ:=rppos a5 _
 have dq : δ≤ 1/4:=by
  have fw : (64:ℝ)^(-(1:ℝ)/3)=1/4:=by
   rw [show (64:ℝ)=(4:ℝ)^(3:ℕ) by norm_num,← rpow_natCast,
     ← Qb (by norm_num),show ((3:ℕ):ℝ)*(-(1:ℝ)/3)=-1 by norm_num,
     rpow_neg_one,one_div]
  rw [← fw];exact Zh (by norm_num) u0 (by norm_num)
 have ol : 2≤ H:=QP (show (2:ℝ)≤ 1/(2*δ) by rw [le_div_iff₀ (by positivity)];linarith)
 have u1 : (H:ℝ)≤ 1/(2*δ):=Q3 (by positivity)
 have q6 : δ*(H:ℝ)≤ 1/2:=by
  have:=mlml u1 g6.le
  have a6 : δ≠0:=g6.ne'
  calc δ*(H:ℝ)≤ δ*(1/(2*δ)):=this
    _ = 1/2:=by field_simp
 have g0 : 1/δ=(K:ℝ)^((1:ℝ)/3):=by simp only [δ,neg_div,Qs a5.le,one_div,XF]
 have o8 : (H:ℝ)≤ (M:ℝ)^((1:ℝ)/300):=by
  have y9 : (K:ℝ)^((1:ℝ)/3)≤ (M:ℝ)^((1:ℝ)/300):=by
   have h1:=rple a5.le d7 (by norm_num : (0:ℝ)≤ 1/3)
   rw [← Qb a1.le] at h1
   simpa only [show ((1:ℝ)/100)*((1:ℝ)/3)=(1:ℝ)/300 by norm_num] using h1
  calc (H:ℝ)≤ (1/δ)/2:=by linarith [show 1/(2*δ)=(1/δ)/2 by ring]
    _ ≤ (K:ℝ)^((1:ℝ)/3):=by rw [g0];linarith [rpnn a5.le ((1:ℝ)/3)]
    _ ≤ (M:ℝ)^((1:ℝ)/300):=y9
 obtain ⟨s2,e0,_,_,n3⟩:=sD_bd M d6
 have b0 : 0< sG D:=sG_pos D (by omega)
 have j8 : D< M:=by
  have : (D:ℝ)< M:=calc (D:ℝ)≤ (M:ℝ)^((1:ℝ)/40):=e0
   _ < (M:ℝ)^(1:ℝ):=Qn (by exact_mod_cast d3) (by norm_num)
   _ = M:=rpow_one _
  exact_mod_cast this
 have p7 : (D:ℝ)^2≤ (M:ℝ)^((1:ℝ)/20):=by
  calc (D:ℝ)^2≤ ((M:ℝ)^((1:ℝ)/40))^2:=plpl (ncnn _) e0 2
    _ = (M:ℝ)^((1:ℝ)/20):=by rw [← rpow_natCast,← Qb a1.le];norm_num
 have ke : ((P.filter (λ p : ℕ↦ dI ((p:ℝ)*θ)≤ δ)).card:ℝ)*sG D ≤
   12*δ*(‖nHI D M 0‖+2*∑ h∈Icc 1 (H - 1),‖nHI D M ((h:ℝ)*θ)‖):=by
  have h1 : ((P.filter (λ p : ℕ↦ dI ((p:ℝ)*θ)≤ δ)).card:ℝ)*sG D ≤
    ∑ n∈Icc M (2*M),sN D n*(12*δ*fK H ((n:ℝ)*θ)):=by
   have a2 : P.filter (λ p : ℕ↦ dI ((p:ℝ)*θ)≤ δ)⊆Icc M (2*M) :=
    λ p hp↦ (Qa.mp (hP (Qa.mp hp).1)).1
   calc ((P.filter (λ p : ℕ↦ dI ((p:ℝ)*θ)≤ δ)).card:ℝ)*sG D
       = ∑ _p∈P.filter (λ p : ℕ↦ dI ((p:ℝ)*θ)≤ δ),sG D:=by rw [sum_const,nsmul_eq_mul]
     _ ≤ ∑ p∈P.filter (λ p : ℕ↦ dI ((p:ℝ)*θ)≤ δ),
           sN D p*(12*δ*fK H ((p:ℝ)*θ)):=by
         refine sls λ p hp↦ ?_
         have ep:=Qa.mp hp
         have a7:=Qa.mp (hP ep.1)
         have bp : ∀ r∈p.primeFactors,D< r:=fun r hr=>by
           rw [a7.2.primeFactors] at hr;rw [Qv.mp hr]
           exact Qd j8 (mem_Icc.mp a7.1).1
         have jo:=sN_sift D p (by omega) a7.2.one_le bp
         have hfk:=one_le_fejerK_of_distInt_le g6 dq ((p:ℝ)*θ) ep.2
         rw [jo];nlinarith
     _ ≤ ∑ n∈Icc M (2*M),sN D n*(12*δ*fK H ((n:ℝ)*θ)) :=
         slss a2 λ n _ _ ↦
           mnn (sN_nn D n (by omega)) (mnn (by positivity) (fejerK_nonneg H _))
  have h2C : ((∑ n∈Icc M (2*M),sN D n*fK H ((n:ℝ)*θ):ℝ):ℂ) =
    ∑ h∈Finset.Ioo (-(H:ℤ)) (H:ℤ),((1 - |(h:ℝ)| / (H:ℝ):ℝ):ℂ)*nHI D M ((h:ℝ)*θ):=by
   rw [ofReal_sum]
   calc ∑ n∈Icc M (2*M),((sN D n*fK H ((n:ℝ)*θ):ℝ):ℂ)
       = ∑ n∈Icc M (2*M),∑ h∈Finset.Ioo (-(H:ℤ)) (H:ℤ),
           ((1 - |(h:ℝ)| / (H:ℝ):ℝ):ℂ)*((sN D n:ℂ)*eC ((n:ℝ)*((h:ℝ)*θ))):=by
         refine scong rfl λ n _↦ ?_
         rw [ofReal_mul,fejerK_eq_sum H (by omega),mul_sum]
         refine scong rfl λ h _↦ ?_
         have : (h:ℝ)*((n:ℝ)*θ)=(n:ℝ)*((h:ℝ)*θ):=by ring
         rw [this];ring
     _ = ∑ h∈Finset.Ioo (-(H:ℤ)) (H:ℤ),∑ n∈Icc M (2*M),
           ((1 - |(h:ℝ)| / (H:ℝ):ℝ):ℂ)*((sN D n:ℂ)*eC ((n:ℝ)*((h:ℝ)*θ))) :=
         sum_comm
     _ = _:=scong rfl λ h _↦ by unfold nHI;rw [← mul_sum]
  have h2 : ∑ n∈Icc M (2*M),sN D n*fK H ((n:ℝ)*θ) ≤
    ‖nHI D M 0‖+2*∑ h∈Icc 1 (H - 1),‖nHI D M ((h:ℝ)*θ)‖:=by
   have g5:=congrArg Complex.re h2C
   simp only [Complex.ofReal_re] at g5
   rw [g5]
   have b4 : (∑ h∈Finset.Ioo (-(H:ℤ)) (H:ℤ),
      ((1 - |(h:ℝ)| / (H:ℝ):ℝ):ℂ)*nHI D M ((h:ℝ)*θ)).re ≤
     ∑ h∈Finset.Ioo (-(H:ℤ)) (H:ℤ),‖nHI D M ((h:ℝ)*θ)‖:=by
    calc _ ≤ ‖∑ h∈Finset.Ioo (-(H:ℤ)) (H:ℤ),
            ((1 - |(h:ℝ)| / (H:ℝ):ℝ):ℂ)*nHI D M ((h:ℝ)*θ)‖:=Ze _
      _ ≤ ∑ h∈Finset.Ioo (-(H:ℤ)) (H:ℤ),
            ‖((1 - |(h:ℝ)| / (H:ℝ):ℝ):ℂ)*nHI D M ((h:ℝ)*θ)‖:=Qj _ _
      _ ≤ ∑ h∈Finset.Ioo (-(H:ℤ)) (H:ℤ),‖nHI D M ((h:ℝ)*θ)‖:=by
          refine sls λ h hh↦ ?_
          rw [norm_mul,norm_real,Real.norm_eq_abs]
          have c4:=mem_Ioo.mp hh
          have xj : |(h:ℝ)| ≤ (H:ℝ):=W2.mpr ⟨by exact_mod_cast (by omega : -(H:ℤ)≤ h),by exact_mod_cast (by omega : h≤ H)⟩
          have hw1 : |1 - |(h:ℝ)| / (H:ℝ)| ≤ 1:=by
            have d71 : 0≤ |(h:ℝ)| / (H:ℝ):=by positivity
            have x1 : |(h:ℝ)| / (H:ℝ)≤ 1:=(Q5 (by positivity)).mpr xj
            rw [Qk (by linarith)];linarith
          calc |1 - |(h:ℝ)| / (H:ℝ)| * ‖nHI D M ((h:ℝ)*θ)‖
              ≤ 1*‖nHI D M ((h:ℝ)*θ)‖:=mlmr hw1 (nrmnn _)
            _ = ‖nHI D M ((h:ℝ)*θ)‖:=one_mul _
   refine b4.trans ?_
   have kw : (0:ℤ)∈Finset.Ioo (-(H:ℤ)) (H:ℤ):=mem_Ioo.mpr ⟨by omega,by omega⟩
   rw [← ZM _ _ kw]
   simp only [XX,zero_mul]
   refine ala le_rfl ?_
   let posS : Finset ℤ:=(Icc 1 (H - 1)).image (λ k : ℕ↦ (k:ℤ))
   let negS : Finset ℤ:=(Icc 1 (H - 1)).image (λ k : ℕ↦ -(k:ℤ))
   have t5 : Disjoint posS negS:=Zl.mpr λ x n4 q7↦ by
    obtain ⟨k1,r4,rfl⟩:=QE.mp n4
    obtain ⟨k2,j0,h2⟩:=QE.mp q7
    have:=(mem_Icc.mp r4).1;have:=(mem_Icc.mp j0).1;omega
   have dt : (Finset.Ioo (-(H:ℤ)) (H:ℤ)).erase 0=posS ∪ negS:=by
    ext x;simp only [mem_erase,mem_Ioo,mem_union,posS,negS,mem_image,mem_Icc]
    constructor
    ·
     rintro ⟨mb,u3,u4⟩
     by_cases hp : 0< x
     · left;exact ⟨x.toNat,⟨by omega,by omega⟩,by omega⟩
     · right;exact ⟨(-x).toNat,⟨by omega,by omega⟩,by omega⟩
    · rintro (⟨k,⟨r4,j0⟩,rfl⟩ | ⟨k,⟨r4,j0⟩,rfl⟩) <;> omega
   have nf : ∀ k : ℕ,‖nHI D M (-(k:ℝ)*θ)‖=‖nHI D M ((k:ℝ)*θ)‖:=fun k=>by
    have hc : nHI D M (-(k:ℝ)*θ)=starRingEnd ℂ (nHI D M ((k:ℝ)*θ)):=by
     unfold nHI;rw [map_sum]
     refine scong rfl λ n _↦ ?_
     rw [Wb,conj_ofReal,eCj];congr 2;ring
    rw [hc,RCLike.norm_conj]
   rw [dt,WK t5,
     Zf (λ a _ b _ h↦ by omega),
     Zf (λ a _ b _ h↦ by omega)]
   simp only [Wj,Int.cast_natCast,nf]
   linarith
  have wt : ∑ n∈Icc M (2*M),sN D n*(12*δ*fK H ((n:ℝ)*θ)) =
    12*δ*∑ n∈Icc M (2*M),sN D n*fK H ((n:ℝ)*θ):=by
   rw [mul_sum];refine scong rfl λ _ _↦ by ring
  rw [wt] at h1
  exact h1.trans (mlml h2 (by positivity))
 have sy : (1000:ℝ)*exp 11*log M*(M:ℝ)^((1:ℝ)/20)≤ (M:ℝ)^((1:ℝ)/4):=by
  have y4:=rlog_rp e6 (by norm_num : (0:ℝ)< 1/20)
  have j6 : ((2^16:ℕ):ℝ)^(100:ℕ)≤ (M:ℝ):=by exact_mod_cast (Qo _ _).trans hM
  have d41 : (2:ℝ)^(160:ℕ)≤ (M:ℝ)^((3:ℝ)/20):=by
   have h1:=rple (by positivity) j6 (by norm_num : (0:ℝ)≤ 3/20)
   rw [← rpow_natCast,← Qb (by positivity)] at h1
   have c1 : ((2^16:ℕ):ℝ)^(((100:ℕ):ℝ)*((3:ℝ)/20))=(2:ℝ)^(240:ℕ):=by
    rw [show ((2^16:ℕ):ℝ)=(2:ℝ)^(16:ℕ) by norm_num,← rpow_natCast,
      ← Qb (by norm_num)]
    norm_num
   rw [c1] at h1
   have b4 : (2:ℝ)^(160:ℕ)≤ (2:ℝ)^(240:ℕ):=pow_le_pow_right₀ (by norm_num) (by norm_num)
   linarith
  have e44 : exp 11≤ (3:ℝ)^(11:ℕ):=by
   rw [show (11:ℝ)=((11:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
   exact plpl (QY 1).le (Z4 W4 (by norm_num)).le 11
  have fe : (1000:ℝ)*exp 11*20≤ (2:ℝ)^(160:ℕ):=by
   have f52 : (3:ℝ)^(11:ℕ)≤ (2:ℝ)^(100:ℕ):=by norm_num
   have f28 : (1000:ℝ)*(2:ℝ)^(100:ℕ)*20≤ (2:ℝ)^(160:ℕ):=by norm_num
   nlinarith
  calc (1000:ℝ)*exp 11*log M*(M:ℝ)^((1:ℝ)/20)
      ≤ (1000:ℝ)*exp 11*((M:ℝ)^((1:ℝ)/20)/(1/20))*(M:ℝ)^((1:ℝ)/20):=by
        have:=mlml y4 (by positivity : 0≤ (1000:ℝ)*exp 11)
        exact mlmr this (rpnn a1.le _)
    _ = ((1000:ℝ)*exp 11*20)*((M:ℝ)^((1:ℝ)/20)*(M:ℝ)^((1:ℝ)/20)):=by ring
    _ ≤ (M:ℝ)^((3:ℝ)/20)*((M:ℝ)^((1:ℝ)/20)*(M:ℝ)^((1:ℝ)/20)) :=
        mlmr (fe.trans d41) (by positivity)
    _ = (M:ℝ)^((1:ℝ)/4):=by rw [← Qe a1,← Qe a1];congr 1;norm_num
 have c95 : ‖nHI D M 0‖≤ 3*(M:ℝ):=by
  have s0:=nHI_sub D M 1 0 0 (by omega) le_rfl (by simp) (by simp)
  simp only [XX,Nat.cast_one,div_one,add_zero,abs_zero,mul_zero,eC0,
   sum_const,Nat.card_Icc,nsmul_eq_mul,mul_one,selbergS_one D (by omega)] at s0
  have hG1 : sG D*(1/sG D)=1:=QI b0.ne'
  rw [hG1,ofReal_one,one_mul] at s0
  have e5 : ‖(((2*M+1 - M:ℕ):ℂ))‖≤ 2*(M:ℝ):=by rw [Complex.norm_natCast];exact_mod_cast (by omega : 2*M+1 - M≤ 2*M)
  have d20 : sG D*(D:ℝ)^2*3≤ (M:ℝ):=by
   have yb : (M:ℝ)^((1:ℝ)/4)≤ (M:ℝ):=by
    calc (M:ℝ)^((1:ℝ)/4)≤ (M:ℝ)^(1:ℝ):=rplex e6 (by norm_num)
      _ = (M:ℝ):=rpow_one _
   calc sG D*(D:ℝ)^2*3
       ≤ (exp 11*log M)*(M:ℝ)^((1:ℝ)/20)*3 :=
         mlmr (mlm n3 p7 (Qh _) (by positivity)) (by norm_num)
     _ ≤ (1000:ℝ)*exp 11*log M*(M:ℝ)^((1:ℝ)/20):=by
         have : 0≤ exp 11*log M*(M:ℝ)^((1:ℝ)/20):=by positivity
         linarith
     _ ≤ (M:ℝ)^((1:ℝ)/4):=sy
     _ ≤ (M:ℝ):=yb
  have f6:=WF (nHI D M 0) (((2*M+1 - M:ℕ):ℂ))
  linarith
 have uz : ∀ h∈Icc 1 (H - 1),
   ‖nHI D M ((h:ℝ)*θ)‖ ≤
    (sG D * |sS D (q/Nat.gcd h q)|) *
     ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((h:ℝ)*β))‖ +
    sG D*(D:ℝ)^2*(30*(M:ℝ)^((1:ℝ)/2)*(H:ℝ)):=by
  intro h hh
  have dm:=mem_Icc.mp hh
  have ia : (h:ℝ)≤ (H:ℝ):=by exact_mod_cast (by omega : h≤ H)
  have wq : (h:ℝ)≤ (M:ℝ)^((1:ℝ)/50) :=
   (ia.trans o8).trans (rplex e6 (by norm_num))
  have h1:=nHI_mb M q h a θ β hM c5 m9 c8 s3 e4 dm.1 wq
  dsimp only at h1
  refine h1.trans (ala le_rfl ?_)
  exact mlml (mlml ia (by positivity)) (mnn b0.le (Qh _))
 have gd : 24*δ*∑ _h∈Icc 1 (H - 1),
    sG D*(D:ℝ)^2*(30*(M:ℝ)^((1:ℝ)/2)*(H:ℝ)) ≤
   (K:ℝ)^(-(1:ℝ)/24)*(M:ℝ):=by
  rw [sum_const,Nat.card_Icc,nsmul_eq_mul]
  have d43 : (M:ℝ)^(-(1:ℝ)/5)≤ (K:ℝ)^(-(1:ℝ)/24):=by
   have h1 : (K:ℝ)^((1:ℝ)/24)≤ (M:ℝ)^((1:ℝ)/5):=by
    calc (K:ℝ)^((1:ℝ)/24)≤ ((M:ℝ)^((1:ℝ)/100))^((1:ℝ)/24) :=
          rple a5.le d7 (by norm_num)
      _ = (M:ℝ)^((1:ℝ)/2400):=by rw [← Qb a1.le];norm_num
      _ ≤ (M:ℝ)^((1:ℝ)/5):=rplex e6 (by norm_num)
   rw [neg_div,Qs a1.le,neg_div,Qs a5.le]
   exact inv_anti₀ (rppos a5 _) h1
  calc 24*δ*(((H - 1+1 - 1:ℕ):ℝ)*(sG D*(D:ℝ)^2*(30*(M:ℝ)^((1:ℝ)/2)*(H:ℝ))))
      ≤ 24*δ*((H:ℝ)*((exp 11*log M)*(M:ℝ)^((1:ℝ)/20)*(30*(M:ℝ)^((1:ℝ)/2)*(M:ℝ)^((1:ℝ)/300)))):=by
        refine mlml (mlm (by exact_mod_cast (by omega : H - 1+1 - 1≤ H)) ?_ (by positivity) (by positivity)) (by positivity)
        exact mlm (mlm n3 p7 (Qh _) (by positivity))
          (mlml o8 (by positivity)) (by positivity) (by positivity)
    _ = (δ*(H:ℝ))*(720*exp 11*log M*(M:ℝ)^((1:ℝ)/20)) *
          ((M:ℝ)^((1:ℝ)/2)*(M:ℝ)^((1:ℝ)/300)):=by ring
    _ ≤ (1/2)*(M:ℝ)^((1:ℝ)/4)*((M:ℝ)^((1:ℝ)/2)*(M:ℝ)^((1:ℝ)/300)):=by
        have d52 : 720*exp 11*log M*(M:ℝ)^((1:ℝ)/20)≤ (M:ℝ)^((1:ℝ)/4):=by
          have : 0≤ exp 11*log M*(M:ℝ)^((1:ℝ)/20):=by positivity
          linarith
        exact mlmr (mlm q6 d52 (by positivity) (by norm_num)) (by positivity)
    _ ≤ (M:ℝ)^((4:ℝ)/5):=by
        have f5 : 0≤ (M:ℝ)^((1:ℝ)/4)*((M:ℝ)^((1:ℝ)/2)*(M:ℝ)^((1:ℝ)/300)) :=
          mnn (rpnn a1.le _) (mnn (rpnn a1.le _) (rpnn a1.le _))
        have m4 : (1/2)*(M:ℝ)^((1:ℝ)/4)*((M:ℝ)^((1:ℝ)/2)*(M:ℝ)^((1:ℝ)/300)) ≤
            (M:ℝ)^((1:ℝ)/4)*((M:ℝ)^((1:ℝ)/2)*(M:ℝ)^((1:ℝ)/300)):=by
          linarith only [f5]
        have c1 : (M:ℝ)^((1:ℝ)/4)*((M:ℝ)^((1:ℝ)/2)*(M:ℝ)^((1:ℝ)/300)) =
            (M:ℝ)^((226:ℝ)/300):=by
          rw [← Qe a1,← Qe a1];congr 1;norm_num
        have g7 : (M:ℝ)^((226:ℝ)/300)≤ (M:ℝ)^((4:ℝ)/5) :=
          rplex e6 (by norm_num)
        linarith only [m4,c1,g7]
    _ = (M:ℝ)^(-(1:ℝ)/5)*(M:ℝ):=by
        nth_rw 3 [← rpow_one (M:ℝ)]
        rw [← Qe a1];congr 1;norm_num
    _ ≤ (K:ℝ)^(-(1:ℝ)/24)*(M:ℝ):=mlmr d43 a1.le
 have kx : δ≤ (K:ℝ)^(-(1:ℝ)/24) :=
  rplex (by linarith) (by norm_num)
 have b09 : 12*δ*‖nHI D M 0‖≤ 36*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ):=by
  calc 12*δ*‖nHI D M 0‖≤ 12*δ*(3*(M:ℝ)):=mlml c95 (by positivity)
    _ = 36*δ*(M:ℝ):=by ring
    _ ≤ 36*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ) :=
        mlmr (mlml kx (by norm_num)) a1.le
 have pc : 2*∑ h∈Icc 1 (H - 1),‖nHI D M ((h:ℝ)*θ)‖ ≤
   2*(∑ h∈Icc 1 (H - 1),
    (sG D * |sS D (q/Nat.gcd h q)|) *
     ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((h:ℝ)*β))‖ +
    ∑ _h∈Icc 1 (H - 1),
     sG D*(D:ℝ)^2*(30*(M:ℝ)^((1:ℝ)/2)*(H:ℝ))):=by
  rw [← sum_add_distrib]
  exact mlml (sls uz) (by norm_num)
 have h1:=ke.trans (mlml (ala le_rfl pc) (by positivity))
 linarith only [h1,b09,gd]
lemma sdg_rp (q B:ℕ) (c5 : 1≤ q) :
  ∑ m∈Icc 1 B,((q/Nat.gcd m q:ℕ):ℝ)^(-(3:ℝ)/4) ≤
   divC18*(B:ℝ)*(q:ℝ)^(-(5:ℝ)/8):=by
 have a8 : (0:ℝ)< q:=by exact_mod_cast c5
 have c3 : ∑ m∈Icc 1 B,((q/Nat.gcd m q:ℕ):ℝ)^(-(3:ℝ)/4) =
   (q:ℝ)^(-(3:ℝ)/4)*∑ m∈Icc 1 B,(Nat.gcd m q:ℝ)^((3:ℝ)/4):=by
  rw [mul_sum]
  refine scong rfl λ m hm↦ ?_
  have a3 : 0< Nat.gcd m q:=Qw q (mem_Icc.mp hm).1
  have d9 : ((q/Nat.gcd m q:ℕ):ℝ)=(q:ℝ)/(Nat.gcd m q:ℝ):=by
   rw [W1 (by exact_mod_cast a3.ne')]
   exact_mod_cast QT (Qt m q)
  rw [d9,ZC a8.le (by exact_mod_cast a3.le),div_eq_mul_inv,
    ← Qs (by exact_mod_cast a3.le)]
  congr 2;norm_num
 rw [c3]
 have w0 : ∑ m∈Icc 1 B,(Nat.gcd m q:ℝ)^((3:ℝ)/4) ≤
   ∑ d∈q.divisors,(d:ℝ)^((3:ℝ)/4)*(((Icc 1 B).filter (λ m↦ d ∣ m)).card:ℝ):=by
  have b4 : ∑ m∈Icc 1 B,(Nat.gcd m q:ℝ)^((3:ℝ)/4) ≤
    ∑ m∈Icc 1 B,∑ d∈q.divisors,if d ∣ m then (d:ℝ)^((3:ℝ)/4) else 0:=by
   refine sls λ m _↦ ?_
   have fc : Nat.gcd m q∈q.divisors:=ZY.mpr ⟨Qt m q,by omega⟩
   have h1:=QV (f:=fun d=>if d ∣ m then (d:ℝ)^((3:ℝ)/4) else 0)
    (λ d _↦ by split_ifs <;> positivity) fc
   rwa [Q0 (Zo m q)] at h1
  refine b4.trans ?_
  rw [sum_comm]
  refine sls λ d _↦ ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
 have oc : ∀ d∈q.divisors,(((Icc 1 B).filter (λ m↦ d ∣ m)).card:ℝ)≤ (B:ℝ)/(d:ℝ):=by
  intro d hd
  have a3 : 0< d:=Z1 hd
  have a2 : (Icc 1 B).filter (λ m↦ d ∣ m)⊆(Icc 1 (B/d)).image (λ k↦ d*k):=by
   intro m hm
   have j7:=Qa.mp hm
   have n0:=mem_Icc.mp j7.1
   obtain ⟨k,hk⟩:=j7.2
   refine QE.mpr ⟨k,mem_Icc.mpr ⟨?_,?_⟩,hk.symm⟩
   ·
    by_contra h0
    push Not at h0
    have ns : k=0:=by omega
    subst ns;rw [mul_zero] at hk;omega
   · exact (Wl a3).mpr (by rw [mul_comm];omega)
  have hc : ((Icc 1 B).filter (λ m↦ d ∣ m)).card≤ B/d:=by
   calc _ ≤ ((Icc 1 (B/d)).image (λ k↦ d*k)).card:=Qu a2
     _ ≤ (Icc 1 (B/d)).card:=Finset.card_image_le
     _ = B/d:=by rw [Nat.card_Icc,Nat.add_sub_cancel]
  calc (((Icc 1 B).filter (λ m↦ d ∣ m)).card:ℝ)
      ≤ ((B/d:ℕ):ℝ):=by exact_mod_cast hc
    _ ≤ (B:ℝ)/(d:ℝ):=Nat.cast_div_le
 have zc : ∑ d∈q.divisors,(d:ℝ)^((3:ℝ)/4)*(((Icc 1 B).filter (λ m↦ d ∣ m)).card:ℝ) ≤
   (B:ℝ)*(q.divisors.card:ℝ):=by
  calc _ ≤ ∑ d∈q.divisors,(d:ℝ)^((3:ℝ)/4)*((B:ℝ)/(d:ℝ)) :=
        sls λ d hd↦ mlml (oc d hd) (rpnn (ncnn _) _)
    _ ≤ ∑ _d∈q.divisors,(B:ℝ):=sls λ d hd↦ by
        have ii : (1:ℝ)≤ d:=by exact_mod_cast Z1 hd
        have d26 : (d:ℝ)^((3:ℝ)/4)≤ (d:ℝ):=by
          calc (d:ℝ)^((3:ℝ)/4)≤ (d:ℝ)^(1:ℝ):=rplex ii (by norm_num)
            _ = (d:ℝ):=rpow_one _
        rw [mul_div_assoc',div_le_iff₀ (by linarith),mul_comm (B:ℝ) (d:ℝ)]
        exact mlmr d26 (ncnn B)
    _ = (B:ℝ)*(q.divisors.card:ℝ):=by rw [sum_const,nsmul_eq_mul,mul_comm]
 calc (q:ℝ)^(-(3:ℝ)/4)*∑ m∈Icc 1 B,(Nat.gcd m q:ℝ)^((3:ℝ)/4)
     ≤ (q:ℝ)^(-(3:ℝ)/4)*((B:ℝ)*(divC18*(q:ℝ)^((1:ℝ)/8))) :=
       mlml ((w0.trans zc).trans
         (mlml (card_divisors_le_rpow q c5) (ncnn B))) (rpnn a8.le _)
   _ = divC18*(B:ℝ)*((q:ℝ)^(-(3:ℝ)/4)*(q:ℝ)^((1:ℝ)/8)):=by ring
   _ = divC18*(B:ℝ)*(q:ℝ)^(-(5:ℝ)/8):=by rw [← Qe a8];congr 2;norm_num
lemma cpf_mn (K M q:ℕ) (a:ℤ) (θ β:ℝ)
  (hK : 64≤ K) (hM : pM0≤ M) (d7 : (K:ℝ)≤ (M:ℝ)^((1:ℝ)/100))
  (hθ : 1/(4*(M:ℝ))≤ dI θ)
  (c5 : 1≤ q) (s3 : β=θ - (a:ℝ)/(q:ℝ))
  (e4 : |β| ≤ 1/((q:ℝ)*(M:ℝ)^((1:ℝ)/2)))
  (ur : ¬ (2≤ q∧(q:ℝ)≤ ((⌊1/(2*(K:ℝ)^(-(1:ℝ)/3))⌋₊:ℕ):ℝ)^((1:ℝ)/2) ∧
   |β| ≤ 1/(10*(q:ℝ)*(M:ℝ)))) :
  let δ:ℝ:= (K:ℝ)^(-(1:ℝ)/3)
  let H:ℕ:= ⌊1/(2*δ)⌋₊
  let D:ℕ:= sieveD M
  24*δ*∑ h∈Icc 1 (H - 1),
   (sG D * |sS D (q/Nat.gcd h q)|) *
    ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((h:ℝ)*β))‖ ≤
   (24*c34+48*c34*divC18+2400)*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ):=by
 intro δ H D
 have d1 : bN0≤ M:=(Qr _ _).trans hM
 have d6 : 2^80≤ M:=bN0_ge.trans d1
 have a1 : (0:ℝ)< M:=by exact_mod_cast (by omega : 0< M)
 have e6 : (1:ℝ)≤ M:=by exact_mod_cast (by omega : 1≤ M)
 have a5 : (0:ℝ)< K:=by positivity
 have u0 : (64:ℝ)≤ K:=by exact_mod_cast hK
 have a8 : (0:ℝ)< q:=by exact_mod_cast c5
 have g6 : 0< δ:=rppos a5 _
 have dq : δ≤ 1/4:=by
  have fw : (64:ℝ)^(-(1:ℝ)/3)=1/4:=by
   rw [show (64:ℝ)=(4:ℝ)^(3:ℕ) by norm_num,← rpow_natCast,
     ← Qb (by norm_num),show ((3:ℕ):ℝ)*(-(1:ℝ)/3)=-1 by norm_num,
     rpow_neg_one,one_div]
  rw [← fw];exact Zh (by norm_num) u0 (by norm_num)
 have ol : 2≤ H:=QP (show (2:ℝ)≤ 1/(2*δ) by rw [le_div_iff₀ (by positivity)];linarith)
 have u1 : (H:ℝ)≤ 1/(2*δ):=Q3 (by positivity)
 have un : 1/(4*δ)≤ (H:ℝ):=by
  have b3:=Qp (1/(2*δ))
  have h1 : 1≤ 1/(4*δ):=by rw [le_div_iff₀ (by positivity)];linarith
  have a2 : 1/(2*δ) - 1/(4*δ)=1/(4*δ):=by field_simp;ring
  linarith
 have q6 : δ*(H:ℝ)≤ 1/2:=by
  have:=mlml u1 g6.le
  have a6 : δ≠0:=g6.ne'
  calc δ*(H:ℝ)≤ δ*(1/(2*δ)):=this
    _ = 1/2:=by field_simp
 have g0 : 1/δ=(K:ℝ)^((1:ℝ)/3):=by simp only [δ,neg_div,Qs a5.le,one_div,XF]
 have o8 : (H:ℝ)≤ (M:ℝ)^((1:ℝ)/300):=by
  have y9 : (K:ℝ)^((1:ℝ)/3)≤ (M:ℝ)^((1:ℝ)/300):=by
   have h1:=rple a5.le d7 (by norm_num : (0:ℝ)≤ 1/3)
   rw [← Qb a1.le] at h1
   simpa only [show ((1:ℝ)/100)*((1:ℝ)/3)=(1:ℝ)/300 by norm_num] using h1
  calc (H:ℝ)≤ (1/δ)/2:=by linarith [show 1/(2*δ)=(1/δ)/2 by ring]
    _ ≤ (K:ℝ)^((1:ℝ)/3):=by rw [g0];linarith [rpnn a5.le ((1:ℝ)/3)]
    _ ≤ (M:ℝ)^((1:ℝ)/300):=y9
 obtain ⟨s2,_,_,_,_⟩:=sD_bd M d6
 have b0 : 0< sG D:=sG_pos D (by omega)
 have d8 : 0≤ c34:=QM Zz c34_ge_one
 have fq : ∀ n : ℕ,1≤ n→sG D * |sS D n| ≤ c34*(n:ℝ)^(-(3:ℝ)/4):=fun n hn=>by
  by_cases b2 : Squarefree n
  ·
   have h1:=asS_le D n (by omega) b2
   have h2:=tpo_rp n hn b2
   have h3 : sG D * |sS D n| ≤ (3:ℝ)^n.primeFactors.card/(n.totient:ℝ):=by
    have b1:=mlml h1 b0.le
    have c3 : sG D*((3:ℝ)^n.primeFactors.card/((n.totient:ℝ)*sG D)) =
      (3:ℝ)^n.primeFactors.card/(n.totient:ℝ):=by field_simp [b0.ne']
    linarith
   exact h3.trans h2
  ·
   rw [sS_0nsq D n b2,abs_zero,mul_zero]
   exact mnn d8 (rpnn (ncnn n) _)
 have tc : ∀ n : ℕ,1≤ n→sG D * |sS D n| ≤ 5:=fun n hn=>by
  by_cases b2 : Squarefree n
  ·
   have h1:=asS_le D n (by omega) b2
   have h2:=tpo_5 n b2
   have h3 : sG D * |sS D n| ≤ (3:ℝ)^n.primeFactors.card/(n.totient:ℝ):=by
    have b1:=mlml h1 b0.le
    have c3 : sG D*((3:ℝ)^n.primeFactors.card/((n.totient:ℝ)*sG D)) =
      (3:ℝ)^n.primeFactors.card/(n.totient:ℝ):=by field_simp [b0.ne']
    linarith
   exact h3.trans h2
  · rw [sS_0nsq D n b2,abs_zero,mul_zero];norm_num
 have j9 : ∀ x : ℝ,‖∑ n∈Icc M (2*M),eC ((n:ℝ)*x)‖≤ 2*(M:ℝ):=fun x=>by
  calc ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*x)‖
      ≤ ∑ _n∈Icc M (2*M),‖eC ((_:ℝ)*x)‖:=Qj _ _
    _ = ((Icc M (2*M)).card:ℝ):=by simp [neC]
    _ ≤ 2*(M:ℝ):=by rw [Nat.card_Icc];exact_mod_cast (by omega : 2*M+1 - M≤ 2*M)
 by_cases hB1 : (M:ℝ)^((1:ℝ)/4)< (q:ℝ)
 ·
  have pf : ∀ h∈Icc 1 (H - 1),
    (sG D * |sS D (q/Nat.gcd h q)|) *
     ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((h:ℝ)*β))‖ ≤
    2*c34*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ):=by
   intro h hh
   have dm:=mem_Icc.mp hh
   set d:=Nat.gcd h q
   have a3 : 0< d:=Qw q (by omega)
   have xc : (d:ℝ)≤ (H:ℝ):=by exact_mod_cast (Qc (by omega) (Zo h q)).trans (by omega : h≤ H)
   have s8 : 1≤ q/d:=Q6 (Qc c5 (Qt h q)) a3
   have zw : (M:ℝ)^((1:ℝ)/5)≤ ((q/d:ℕ):ℝ):=by
    have b1 : ((q/d:ℕ):ℝ)*(d:ℝ)=(q:ℝ):=by exact_mod_cast QT (Qt h q)
    rw [← mul_le_mul_iff_of_pos_right (show (0:ℝ)< d by exact_mod_cast a3),b1]
    calc (M:ℝ)^((1:ℝ)/5)*(d:ℝ)
        ≤ (M:ℝ)^((1:ℝ)/5)*(M:ℝ)^((1:ℝ)/300) :=
          mlml (xc.trans o8) (rpnn a1.le _)
      _ = (M:ℝ)^((61:ℝ)/300):=by rw [← Qe a1];congr 1;norm_num
      _ ≤ (M:ℝ)^((1:ℝ)/4):=rplex e6 (by norm_num)
      _ ≤ (q:ℝ):=hB1.le
   have qb : ((q/d:ℕ):ℝ)^(-(3:ℝ)/4)≤ (K:ℝ)^(-(1:ℝ)/24):=by
    have h1 : (K:ℝ)^((1:ℝ)/24)≤ ((q/d:ℕ):ℝ)^((3:ℝ)/4):=by
     calc (K:ℝ)^((1:ℝ)/24)≤ ((M:ℝ)^((1:ℝ)/100))^((1:ℝ)/24) :=
           rple a5.le d7 (by norm_num)
       _ = (M:ℝ)^((1:ℝ)/2400):=by rw [← Qb a1.le];norm_num
       _ ≤ (M:ℝ)^((3:ℝ)/20):=rplex e6 (by norm_num)
       _ = ((M:ℝ)^((1:ℝ)/5))^((3:ℝ)/4):=by rw [← Qb a1.le];congr 1;norm_num
       _ ≤ ((q/d:ℕ):ℝ)^((3:ℝ)/4):=rple (by positivity) zw (by norm_num)
    rw [neg_div,Qs (by positivity),neg_div,Qs a5.le]
    exact inv_anti₀ (rppos a5 _) h1
   calc (sG D * |sS D (q/d)|)*‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((h:ℝ)*β))‖
       ≤ (c34*((q/d:ℕ):ℝ)^(-(3:ℝ)/4))*(2*(M:ℝ)) :=
         mlm (fq (q/d) s8) (j9 _) (nrmnn _)
           (mnn d8 (rpnn (ncnn _) _))
     _ ≤ (c34*(K:ℝ)^(-(1:ℝ)/24))*(2*(M:ℝ)) :=
         mlmr (mlml qb d8) (by positivity)
     _ = 2*c34*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ):=by ring
  calc 24*δ*∑ h∈Icc 1 (H - 1),
          (sG D * |sS D (q/Nat.gcd h q)|) *
            ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((h:ℝ)*β))‖
      ≤ 24*δ*∑ _h∈Icc 1 (H - 1),(2*c34*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ)) :=
        mlml (sls pf) (by positivity)
    _ = 24*δ*(((H - 1:ℕ):ℝ)*(2*c34*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ))):=by rw [sum_const,Nat.card_Icc,nsmul_eq_mul,show H - 1+1 - 1=H - 1 by omega]
    _ ≤ 24*(1/2)*(2*c34*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ)):=by
        have hH1 : ((H - 1:ℕ):ℝ)≤ (H:ℝ):=by exact_mod_cast Xh H 1
        have h1 : δ*((H - 1:ℕ):ℝ)≤ 1/2:=(mlml hH1 g6.le).trans q6
        have b93 : 0≤ 2*c34*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ) :=
          mnn (mnn (mnn (by norm_num) d8) (rpnn a5.le _)) a1.le
        have h2:=mlmr (mlml h1 (by norm_num : (0:ℝ)≤ 24)) b93
        linarith only [h2]
    _ = 24*c34*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ):=by ring
    _ ≤ (24*c34+48*c34*divC18+2400)*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ):=by
        have d2 : 0≤ 48*c34*divC18:=mnn (mnn (by norm_num) d8) divC18_pos.le
        refine mlmr (mlmr (by linarith only [d2]) (rpnn a5.le _)) a1.le
 push Not at hB1
 by_cases us : (H:ℝ)^((1:ℝ)/2)< (q:ℝ)
 ·
  have pk : ∑ h∈Icc 1 (H - 1),((q/Nat.gcd h q:ℕ):ℝ)^(-(3:ℝ)/4) ≤
    divC18*(H:ℝ)*(q:ℝ)^(-(5:ℝ)/8) :=
   (sdg_rp q (H - 1) c5).trans
    (mlmr (mlml (by exact_mod_cast Xh H 1) divC18_pos.le)
     (rpnn a8.le _))
  have vn : (q:ℝ)^(-(5:ℝ)/8)≤ 2*(K:ℝ)^(-(1:ℝ)/24):=by
   have g3 : (0:ℝ)< H:=by exact_mod_cast (by omega : 0< H)
   have cm : (K:ℝ)^((1:ℝ)/3)/4≤ (H:ℝ):=by rw [← g0];linarith [show 1/(4*δ)=(1/δ)/4 by ring]
   have h1 : (K:ℝ)^((1:ℝ)/24)/2≤ (q:ℝ)^((5:ℝ)/8):=by
    have c1 : ((K:ℝ)^((1:ℝ)/3)/4)^((5:ℝ)/16)≤ (q:ℝ)^((5:ℝ)/8):=by
     calc ((K:ℝ)^((1:ℝ)/3)/4)^((5:ℝ)/16)
         ≤ (H:ℝ)^((5:ℝ)/16):=rple (by positivity) cm (by norm_num)
       _ = ((H:ℝ)^((1:ℝ)/2))^((5:ℝ)/8):=by rw [← Qb g3.le];norm_num
       _ ≤ (q:ℝ)^((5:ℝ)/8):=rple (by positivity) us.le (by norm_num)
    rw [ZC (by positivity) (by norm_num),← Qb a5.le] at c1
    have h4 : (4:ℝ)^((5:ℝ)/16)≤ 2:=by
     calc (4:ℝ)^((5:ℝ)/16)≤ (4:ℝ)^((1:ℝ)/2):=rplex (by norm_num) (by norm_num)
       _ = 2:=by rw [← sqrt_eq_rpow];norm_num
    have bd : (K:ℝ)^((1:ℝ)/24)≤ (K:ℝ)^((1:ℝ)/3*((5:ℝ)/16)) :=
     rplex (by linarith) (by norm_num)
    calc (K:ℝ)^((1:ℝ)/24)/2
        ≤ (K:ℝ)^((1:ℝ)/3*((5:ℝ)/16))/(4:ℝ)^((5:ℝ)/16) :=
          div_le_div₀ (by positivity) bd (by positivity) h4
      _ ≤ (q:ℝ)^((5:ℝ)/8):=c1
   rw [neg_div,Qs a8.le,neg_div,Qs a5.le]
   have cd:=inv_anti₀ (by positivity : 0< (K:ℝ)^((1:ℝ)/24)/2) h1
   rw [inv_div,div_eq_mul_inv (2:ℝ)] at cd
   exact cd
  calc 24*δ*∑ h∈Icc 1 (H - 1),
          (sG D * |sS D (q/Nat.gcd h q)|) *
            ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((h:ℝ)*β))‖
      ≤ 24*δ*∑ h∈Icc 1 (H - 1),
          (c34*((q/Nat.gcd h q:ℕ):ℝ)^(-(3:ℝ)/4))*(2*(M:ℝ)):=by
        refine mlml (sls λ h hh↦ ?_) (by positivity)
        have s8 : 1≤ q/Nat.gcd h q :=
          Q6 (Qc c5 (Qt h q)) (Qw q (by have:=(mem_Icc.mp hh).1;omega))
        exact mlm (fq _ s8) (j9 _) (nrmnn _)
          (mnn d8 (rpnn (ncnn _) _))
    _ = 48*c34*(M:ℝ)*δ*∑ h∈Icc 1 (H - 1),((q/Nat.gcd h q:ℕ):ℝ)^(-(3:ℝ)/4):=by rw [← sum_mul,← mul_sum];ring
    _ ≤ 48*c34*(M:ℝ)*δ*(divC18*(H:ℝ)*(q:ℝ)^(-(5:ℝ)/8)) :=
        mlml pk (mnn (mnn (mnn (by norm_num) d8) a1.le) g6.le)
    _ = 48*c34*divC18*(δ*(H:ℝ))*(q:ℝ)^(-(5:ℝ)/8)*(M:ℝ):=by ring
    _ ≤ 48*c34*divC18*(1/2)*(2*(K:ℝ)^(-(1:ℝ)/24))*(M:ℝ):=by
        have ou : 0≤ 48*c34*divC18:=mnn (mnn (by norm_num) d8) divC18_pos.le
        exact mlmr
          (mlm (mlml q6 ou) vn (rpnn a8.le _)
            (mnn ou (by norm_num)))
          a1.le
    _ = 48*c34*divC18*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ):=by ring
    _ ≤ (24*c34+48*c34*divC18+2400)*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ):=by
        refine mlmr (mlmr (by linarith only [d8]) (rpnn a5.le _)) a1.le
 push Not at us
 have b14 : 1/(10*(q:ℝ)*(M:ℝ))< |β| := by
  by_cases ji : q=1
  ·
   have m7 : dI θ = |β| := by
    have h1 : θ=(a:ℝ)+β:=by rw [s3,ji,Nat.cast_one,div_one];ring
    have uu : |β| ≤ 1/2:=e4.trans (by
     have h2M : (2:ℝ)≤ (M:ℝ)^((1:ℝ)/2):=by
      have h4M : 4≤ M:=QM (by norm_num : 4≤ 2^80) d6
      have h4:=rple (by norm_num) (show (4:ℝ)≤ (M:ℝ) by exact_mod_cast h4M) (by norm_num : (0:ℝ)≤ 1/2)
      rwa [← sqrt_eq_rpow,show sqrt 4=2 by norm_num] at h4
     rw [ji,Nat.cast_one,one_mul]
     exact odle (by norm_num) h2M)
    rw [h1,add_comm,dI_ai,dI_eqh uu]
   rw [ji,Nat.cast_one,mul_one,← m7]
   have f25 : 1/(10*(M:ℝ))< 1/(4*(M:ℝ)) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
   linarith
  ·
   have gn : 2≤ q:=by omega
   by_contra b4;push Not at b4
   exact ur ⟨gn,us,b4⟩
 have mc : ∀ h∈Icc 1 (H - 1),
   (sG D * |sS D (q/Nat.gcd h q)|) *
    ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((h:ℝ)*β))‖ ≤
   25*(q:ℝ)*(M:ℝ)*(h:ℝ)^(-(3:ℝ)/4):=by
  intro h hh
  have dm:=mem_Icc.mp hh
  have v7 : (0:ℝ)< h:=by exact_mod_cast (by omega : 0< h)
  have a26 : (1:ℝ)≤ h:=by exact_mod_cast dm.1
  have s8 : 1≤ q/Nat.gcd h q :=
   Q6 (Qc c5 (Qt h q)) (Qw q (by omega))
  have rv : |(h:ℝ)*β| ≤ 1/2:=by
   rw [abs_mul,Qg v7]
   have b77 : (h:ℝ)≤ (M:ℝ)^((1:ℝ)/300) :=
    (show (h:ℝ)≤ (H:ℝ) by exact_mod_cast (by omega : h≤ H)).trans o8
   have p2 : (1:ℝ)≤ q:=by exact_mod_cast c5
   have z2 : |β| ≤ 1/(M:ℝ)^((1:ℝ)/2):=e4.trans
    (odle (rppos a1 _)
     (by nlinarith only [p2,rppos a1 ((1:ℝ)/2)]))
   have h2M : (2:ℝ)*(M:ℝ)^((1:ℝ)/300)≤ (M:ℝ)^((1:ℝ)/2):=by
    have h1 : (2:ℝ)≤ (M:ℝ)^((149:ℝ)/300):=by
     have j6 : ((2^16:ℕ):ℝ)^(100:ℕ)≤ (M:ℝ):=by exact_mod_cast (Qo _ _).trans hM
     have:=rple (by positivity) j6 (by norm_num : (0:ℝ)≤ 149/300)
     rw [← rpow_natCast,← Qb (by positivity)] at this
     have k9 : ((2^16:ℕ):ℝ)^(1:ℝ)≤ ((2^16:ℕ):ℝ)^(((100:ℕ):ℝ)*((149:ℝ)/300)) :=
      rplex (by norm_num) (by norm_num)
     rw [rpow_one] at k9
     have : (2:ℝ)≤ ((2^16:ℕ):ℝ):=by norm_num
     linarith
    calc (2:ℝ)*(M:ℝ)^((1:ℝ)/300)≤ (M:ℝ)^((149:ℝ)/300)*(M:ℝ)^((1:ℝ)/300) :=
          mlmr h1 (rpnn a1.le _)
      _ = (M:ℝ)^((1:ℝ)/2):=by rw [← Qe a1];congr 1;norm_num
   calc (h:ℝ) * |β| ≤ (M:ℝ)^((1:ℝ)/300)*(1/(M:ℝ)^((1:ℝ)/2)) :=
         mlm b77 z2 (ann _) (by positivity)
     _ ≤ 1/2:=by rw [mul_one_div,div_le_iff₀ (rppos a1 _)];linarith
  have t4 : (h:ℝ)/(10*(q:ℝ)*(M:ℝ))< dI ((h:ℝ)*β):=by
   rw [dI_eqh rv,abs_mul,Qg v7]
   have:=Xf b14 v7
   linarith [show (h:ℝ)*(1/(10*(q:ℝ)*(M:ℝ)))=(h:ℝ)/(10*(q:ℝ)*(M:ℝ)) by ring]
  have m2:=norm_sum_Icc_eChar_le M (2*M) ((h:ℝ)*β) (Z4 (by positivity) t4)
  have cc : 1/(2*dI ((h:ℝ)*β))≤ 5*(q:ℝ)*(M:ℝ)*(h:ℝ)^(-(3:ℝ)/4):=by
   have h1 : 1/(2*dI ((h:ℝ)*β))≤ 5*(q:ℝ)*(M:ℝ)/(h:ℝ):=by
    have b4:=odle (by positivity : 0< 2*((h:ℝ)/(10*(q:ℝ)*(M:ℝ))))
     (show 2*((h:ℝ)/(10*(q:ℝ)*(M:ℝ)))≤ 2*dI ((h:ℝ)*β) by linarith)
    calc 1/(2*dI ((h:ℝ)*β))≤ 1/(2*((h:ℝ)/(10*(q:ℝ)*(M:ℝ)))):=b4
      _ = 5*(q:ℝ)*(M:ℝ)/(h:ℝ):=by field_simp;ring
   have h2 : 1/(h:ℝ)≤ (h:ℝ)^(-(3:ℝ)/4):=by
    rw [neg_div,Qs v7.le,one_div]
    exact inv_anti₀ (rppos v7 _) (by
     calc (h:ℝ)^((3:ℝ)/4)≤ (h:ℝ)^(1:ℝ):=rplex a26 (by norm_num)
       _ = (h:ℝ):=rpow_one _)
   calc 1/(2*dI ((h:ℝ)*β))≤ 5*(q:ℝ)*(M:ℝ)*(1/(h:ℝ)):=by linarith [show 5*(q:ℝ)*(M:ℝ)/(h:ℝ)=5*(q:ℝ)*(M:ℝ)*(1/(h:ℝ)) by ring]
     _ ≤ 5*(q:ℝ)*(M:ℝ)*(h:ℝ)^(-(3:ℝ)/4):=mlml h2 (by positivity)
  calc (sG D * |sS D (q/Nat.gcd h q)|) *
        ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((h:ℝ)*β))‖
      ≤ 5*(5*(q:ℝ)*(M:ℝ)*(h:ℝ)^(-(3:ℝ)/4)) :=
        mlm (tc _ s8) (m2.trans cc) (nrmnn _) (by norm_num)
    _ = 25*(q:ℝ)*(M:ℝ)*(h:ℝ)^(-(3:ℝ)/4):=by ring
 have g3 : (0:ℝ)< H:=by exact_mod_cast (by omega : 0< H)
 have tb : (H:ℝ)^(-(1:ℝ)/4)≤ 2*(K:ℝ)^(-(1:ℝ)/24):=by
  have cm : (K:ℝ)^((1:ℝ)/3)/4≤ (H:ℝ):=by rw [← g0];linarith [show 1/(4*δ)=(1/δ)/4 by ring]
  have h1 : (K:ℝ)^((1:ℝ)/24)/2≤ (H:ℝ)^((1:ℝ)/4):=by
   have c1:=rple (by positivity) cm (by norm_num : (0:ℝ)≤ 1/4)
   rw [ZC (by positivity) (by norm_num),← Qb a5.le] at c1
   have h4 : (4:ℝ)^((1:ℝ)/4)≤ 2:=by
    calc (4:ℝ)^((1:ℝ)/4)≤ (4:ℝ)^((1:ℝ)/2):=rplex (by norm_num) (by norm_num)
      _ = 2:=by rw [← sqrt_eq_rpow];norm_num
   have bd : (K:ℝ)^((1:ℝ)/24)≤ (K:ℝ)^((1:ℝ)/3*((1:ℝ)/4)) :=
    rplex (by linarith) (by norm_num)
   exact (div_le_div₀ (by positivity) bd (by positivity) h4).trans c1
  rw [neg_div,Qs g3.le,neg_div,Qs a5.le]
  have cd:=inv_anti₀ (by positivity : 0< (K:ℝ)^((1:ℝ)/24)/2) h1
  rwa [inv_div,div_eq_mul_inv (2:ℝ)] at cd
 calc 24*δ*∑ h∈Icc 1 (H - 1),
         (sG D * |sS D (q/Nat.gcd h q)|) *
           ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((h:ℝ)*β))‖
     ≤ 24*δ*∑ h∈Icc 1 (H - 1),(25*(q:ℝ)*(M:ℝ)*(h:ℝ)^(-(3:ℝ)/4)) :=
       mlml (sls mc) (by positivity)
   _ = 600*δ*(q:ℝ)*(M:ℝ)*∑ h∈Icc 1 (H - 1),(h:ℝ)^(-(3:ℝ)/4):=by rw [← mul_sum];ring
   _ ≤ 600*δ*(H:ℝ)^((1:ℝ)/2)*(M:ℝ)*(4*((H - 1:ℕ):ℝ)^((1:ℝ)/4)) :=
       mlm (mlmr (mlml us (by positivity)) a1.le)
         (sI34 (H - 1)) (snn λ _ _↦ rpnn (ncnn _) _) (by positivity)
   _ ≤ 600*δ*(H:ℝ)^((1:ℝ)/2)*(M:ℝ)*(4*(H:ℝ)^((1:ℝ)/4)):=by
       refine mlml (mlml ?_ (by norm_num)) (by positivity)
       exact rple (ncnn _) (by exact_mod_cast Xh H 1) (by norm_num)
   _ = 2400*(δ*(H:ℝ))*(H:ℝ)^(-(1:ℝ)/4)*(M:ℝ):=by
       have c15 : (H:ℝ)^((1:ℝ)/2)*(H:ℝ)^((1:ℝ)/4)=(H:ℝ)*(H:ℝ)^(-(1:ℝ)/4):=by
         nth_rw 3 [← rpow_one (H:ℝ)]
         rw [← Qe g3,← Qe g3];congr 1;norm_num
       rw [show 600*δ*(H:ℝ)^((1:ℝ)/2)*(M:ℝ)*(4*(H:ℝ)^((1:ℝ)/4)) =
         2400*δ*((H:ℝ)^((1:ℝ)/2)*(H:ℝ)^((1:ℝ)/4))*(M:ℝ) by ring,c15];ring
   _ ≤ 2400*(1/2)*(2*(K:ℝ)^(-(1:ℝ)/24))*(M:ℝ) :=
       mlmr (mlm (mlml q6 (by norm_num)) tb
         (rpnn g3.le _) (by norm_num)) a1.le
   _ = 2400*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ):=by ring
   _ ≤ (24*c34+48*c34*divC18+2400)*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ):=by
       have d2 : 0≤ 48*c34*divC18:=mnn (mnn (by norm_num) d8) divC18_pos.le
       refine mlmr (mlmr (by linarith only [d8,d2]) (rpnn a5.le _)) a1.le
lemma cpd_le (K M:ℕ) (hK : 64≤ K) (hM : pM0≤ M)
  (d7 : (K:ℝ)≤ (M:ℝ)^((1:ℝ)/100))
  (P : Finset ℕ) (hP : P⊆(Icc M (2*M)).filter Nat.Prime)
  (θ:ℝ) (hθ : 1/(4*(M:ℝ))≤ dI θ) :
  ((P.filter (λ p : ℕ↦ dI ((p:ℝ)*θ)≤ (K:ℝ)^(-(1:ℝ)/3))).card:ℝ) ≤
   nCC*(K:ℝ)^(-(1:ℝ)/24)*((M:ℝ)/log M):=by
 have d1 : bN0≤ M:=(Qr _ _).trans hM
 have d6 : 2^80≤ M:=bN0_ge.trans d1
 have d3 : 1< M:=Qd (by norm_num : 1< 2^80) d6
 have a1 : (0:ℝ)< M:=by exact_mod_cast (by omega : 0< M)
 have e6 : (1:ℝ)≤ M:=by exact_mod_cast (by omega : 1≤ M)
 have b5 : 0< log M:=QK (by exact_mod_cast d3)
 have a5 : (0:ℝ)< K:=by positivity
 have u0 : (64:ℝ)≤ K:=by exact_mod_cast hK
 set δ:ℝ:= (K:ℝ)^(-(1:ℝ)/3)
 have g6 : 0< δ:=rppos a5 _
 have dq : δ≤ 1/4:=by
  have fw : (64:ℝ)^(-(1:ℝ)/3)=1/4:=by
   rw [show (64:ℝ)=(4:ℝ)^(3:ℕ) by norm_num,← rpow_natCast,
     ← Qb (by norm_num),show ((3:ℕ):ℝ)*(-(1:ℝ)/3)=-1 by norm_num,
     rpow_neg_one,one_div]
  rw [← fw]
  exact Zh (by norm_num) u0 (by norm_num)
 set H:ℕ:= ⌊1/(2*δ)⌋₊
 have ol : 2≤ H:=QP (show (2:ℝ)≤ 1/(2*δ) by rw [le_div_iff₀ (by positivity)];linarith)
 have u1 : (H:ℝ)≤ 1/(2*δ):=Q3 (by positivity)
 have un : 1/(4*δ)≤ (H:ℝ):=by
  have b3:=Qp (1/(2*δ))
  have h1 : 1≤ 1/(4*δ):=by rw [le_div_iff₀ (by positivity)];linarith
  have a2 : 1/(2*δ) - 1/(4*δ)=1/(4*δ):=by field_simp;ring
  linarith
 have q6 : δ*(H:ℝ)≤ 1/2:=by
  have:=mlml u1 g6.le
  have a6 : δ≠0:=g6.ne'
  calc δ*(H:ℝ)≤ δ*(1/(2*δ)):=this
    _ = 1/2:=by field_simp
 have g0 : 1/δ=(K:ℝ)^((1:ℝ)/3):=by simp only [δ,neg_div,Qs a5.le,one_div,XF]
 have o8 : (H:ℝ)≤ (M:ℝ)^((1:ℝ)/300):=by
  have y9 : (K:ℝ)^((1:ℝ)/3)≤ (M:ℝ)^((1:ℝ)/300):=by
   have h1:=rple a5.le d7 (by norm_num : (0:ℝ)≤ 1/3)
   rw [← Qb a1.le] at h1
   simpa only [show ((1:ℝ)/100)*((1:ℝ)/3)=(1:ℝ)/300 by norm_num] using h1
  calc (H:ℝ)≤ (1/δ)/2:=by linarith [show 1/(2*δ)=(1/δ)/2 by ring]
    _ ≤ (K:ℝ)^((1:ℝ)/3):=by rw [g0];linarith [rpnn a5.le ((1:ℝ)/3)]
    _ ≤ (M:ℝ)^((1:ℝ)/300):=y9
 set Q₀:ℕ:= ⌊(M:ℝ)^((1:ℝ)/2)⌋₊
 have cl : 0< Q₀:=Qd XD
  (QP (show ((1:ℕ):ℝ)≤ (M:ℝ)^((1:ℝ)/2) by simp;exact ZX e6 (by norm_num)))
 obtain ⟨r,ml,mj⟩:=Zn θ cl
 set q:ℕ:= r.den
 set a:ℤ:= r.num
 set β:ℝ:= θ - (a:ℝ)/(q:ℝ)
 have c5 : 1≤ q:=r.pos
 have a8 : (0:ℝ)< q:=by exact_mod_cast c5
 have c8 : Int.gcd a q=1:=r.reduced
 have dh : (r:ℝ)=(a:ℝ)/(q:ℝ):=X6 r
 have e4 : |β| ≤ 1/((q:ℝ)*(M:ℝ)^((1:ℝ)/2)):=by
  have b3 : (M:ℝ)^((1:ℝ)/2)< (Q₀:ℝ)+1:=Qp _
  calc |β| = |θ - (r:ℝ)| := by rw [dh]
    _ ≤ 1/(((Q₀:ℝ)+1)*(q:ℝ)):=ml
    _ ≤ 1/((M:ℝ)^((1:ℝ)/2)*(q:ℝ)) :=
        odle (by positivity) (mlmr b3.le a8.le)
    _ = 1/((q:ℝ)*(M:ℝ)^((1:ℝ)/2)):=by ring
 by_cases ur : 2≤ q∧(q:ℝ)≤ (H:ℝ)^((1:ℝ)/2) ∧ |β| ≤ 1/(10*(q:ℝ)*(M:ℝ))
 ·
  rcases ur with ⟨gn,vk,oz⟩
  have a38 : P.filter (λ p : ℕ↦ dI ((p:ℝ)*θ)≤ δ)=∅:=by
   rw [filter_eq_empty_iff]
   intro p hp
   push Not
   have a7:=Qa.mp (hP hp)
   have f8:=mem_Icc.mp a7.1
   have d68 : q< M:=by
    have yc : (M:ℝ)^((1:ℝ)/2)< (M:ℝ):=by
     calc (M:ℝ)^((1:ℝ)/2)< (M:ℝ)^(1:ℝ) :=
           Qn (by exact_mod_cast d3) (by norm_num)
       _ = (M:ℝ):=rpow_one _
    have hqR : (q:ℝ)≤ (M:ℝ)^((1:ℝ)/2) :=
     ((Wt (α:=ℝ)).mpr mj).trans (Q3 (by positivity))
    exact_mod_cast (XJ hqR yc)
   have qt : ¬ (q ∣ p):=by
    intro hd
    rcases a7.2.eq_one_or_self_of_dvd q hd with h1 | df <;> omega
   have qv : ¬ ((q:ℤ) ∣ (p:ℤ)*a):=by
    intro hd
    have p3 : q ∣ p*a.natAbs:=by
     have:=Int.natAbs_dvd_natAbs.mpr hd
     simpa [Int.natAbs_mul] using this
    have sk : q.Coprime a.natAbs:=Nat.Coprime.symm (by simpa [Int.gcd] using c8)
    exact qt (sk.dvd_of_dvd_mul_right p3)
   have f13 : 1/(q:ℝ)≤ dI ((p:ℝ)*((a:ℝ)/(q:ℝ))):=by
    unfold dI
    set k:ℤ:= round ((p:ℝ)*((a:ℝ)/(q:ℝ)))
    have a6 : (p:ℤ)*a - k*(q:ℤ)≠0:=fun h0=>qv ⟨k,by linarith⟩
    have m6 : (1:ℝ)≤ |(((p:ℤ)*a - k*(q:ℤ):ℤ):ℝ)| := by exact_mod_cast QL a6
    have b9 : (p:ℝ)*((a:ℝ)/(q:ℝ)) - (k:ℝ)=(((p:ℤ)*a - k*(q:ℤ):ℤ):ℝ)/(q:ℝ):=by push_cast;field_simp
    rw [b9,abs_div,Qg a8]
    exact dldr m6 a8.le
   have e10 : |(p:ℝ)*β| ≤ 1/(5*(q:ℝ)):=by
    rw [abs_mul,Qk (ncnn p)]
    calc (p:ℝ) * |β| ≤ (2*(M:ℝ))*(1/(10*(q:ℝ)*(M:ℝ))) :=
          mlm (by exact_mod_cast f8.2) oz (ann _) (by positivity)
      _ = 1/(5*(q:ℝ)):=by field_simp;ring
   have f11 : 4/(5*(q:ℝ))≤ dI ((p:ℝ)*θ):=by
    have f6:=dI_al ((p:ℝ)*θ) (-((p:ℝ)*β))
    have f2 : (p:ℝ)*θ+-((p:ℝ)*β)=(p:ℝ)*((a:ℝ)/(q:ℝ)):=by simp only [β];ring
    rw [f2,dI_neg] at f6
    have d72 : dI ((p:ℝ)*β)≤ |(p:ℝ)*β| := by
     by_cases bj : |(p:ℝ)*β| ≤ 1/2
     · rw [dI_eqh bj]
     · exact (ZB _).trans (by linarith)
    linarith [show 1/(q:ℝ) - 1/(5*(q:ℝ))=4/(5*(q:ℝ)) by field_simp;ring]
   have e03 : (q:ℝ)≤ (K:ℝ)^((1:ℝ)/6):=by
    calc (q:ℝ)≤ (H:ℝ)^((1:ℝ)/2):=vk
      _ ≤ ((K:ℝ)^((1:ℝ)/3))^((1:ℝ)/2):=by
          refine rple (ncnn _) ?_ (by norm_num)
          calc (H:ℝ)≤ (1/δ)/2:=by linarith [show 1/(2*δ)=(1/δ)/2 by ring]
            _ ≤ (K:ℝ)^((1:ℝ)/3):=by rw [g0];linarith [rpnn a5.le ((1:ℝ)/3)]
      _ = (K:ℝ)^((1:ℝ)/6):=by rw [← Qb a5.le];norm_num
   have d44 : (2:ℝ)≤ (K:ℝ)^((1:ℝ)/6):=by
    have fw : (64:ℝ)^((1:ℝ)/6)=2:=by
     rw [show (64:ℝ)=(2:ℝ)^(6:ℕ) by norm_num,← rpow_natCast,← Qb (by norm_num)]
     norm_num
    rw [← fw];exact rple (by norm_num) u0 (by norm_num)
   have e97 : δ< 4/(5*(q:ℝ)):=by
    have y9 : (K:ℝ)^((1:ℝ)/3)=(K:ℝ)^((1:ℝ)/6)*(K:ℝ)^((1:ℝ)/6):=by rw [← Qe a5];norm_num
    have b13 : δ=1/((K:ℝ)^((1:ℝ)/6)*(K:ℝ)^((1:ℝ)/6)):=by rw [← y9,← g0,one_div_one_div]
    rw [b13,div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [rppos a5 ((1:ℝ)/6)]
   linarith
  rw [a38,card_empty,Nat.cast_zero]
  exact mnn (mnn nCC_pos.le (rpnn a5.le _)) (dnn a1.le b5.le)
 set D:=sieveD M
 obtain ⟨_,_,_,k7,_⟩:=sD_bd M d6
 have r6:=cpf_st K M q a θ β hK hM d7 P hP c5 mj c8 rfl e4
 have ay:=cpf_mn K M q a θ β hK hM d7 hθ c5 rfl e4 ur
 dsimp only at r6 ay
 have e9 : ((P.filter (λ p : ℕ↦ dI ((p:ℝ)*θ)≤ δ)).card:ℝ)*sG D ≤
   (36+1+24*c34+48*c34*divC18+2400)*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ):=by
  dsimp only [δ,D]
  linarith only [r6,ay]
 have a30 : ((P.filter (λ p : ℕ↦ dI ((p:ℝ)*θ)≤ δ)).card:ℝ)*(1/80*log M) ≤
   (36+1+24*c34+48*c34*divC18+2400)*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ) :=
  (mlml k7 (ncnn _)).trans e9
 rw [show nCC*(K:ℝ)^(-(1:ℝ)/24)*((M:ℝ)/log M) =
   (nCC*(K:ℝ)^(-(1:ℝ)/24)*(M:ℝ))/log M by ring,
   le_div_iff₀ b5]
 unfold nCC
 linarith only [a30]
noncomputable def nLC:ℝ:= 10240+640+4*nCC
lemma nLC_pos : 0< nLC:=by unfold nLC;linarith [nCC_pos]
lemma norm_D_trig_le (K M:ℕ) (hK : 64≤ K) (hM : pM0≤ M)
  (d7 : (K:ℝ)≤ (M:ℝ)^((1:ℝ)/100))
  (P : Finset ℕ) (hP : P⊆(Icc M (2*M)).filter Nat.Prime) (θ:ℝ) :
  ‖D_trig K M P θ‖≤ nLC*(K:ℝ)^(-(1:ℝ)/24)*((K:ℝ)*(M:ℝ)/log M):=by
 have d1 : bN0≤ M:=(Qr _ _).trans hM
 have d6 : 2^80≤ M:=bN0_ge.trans d1
 have d3 : 1< M:=Qd (by norm_num : 1< 2^80) d6
 have a1 : (0:ℝ)< M:=by exact_mod_cast (by omega : 0< M)
 have a5 : (0:ℝ)< K:=by positivity
 have u0 : (64:ℝ)≤ K:=by exact_mod_cast hK
 have b5 : 0< log M:=QK (by exact_mod_cast d3)
 have n2 : P⊆Icc M (2*M):=fun p hp=>(Qa.mp (hP hp)).1
 have x3 : (P.card:ℝ)≤ 320*((M:ℝ)/log M):=by
  obtain ⟨_,e0,_,k7,_⟩:=sD_bd M d6
  have j8 : sieveD M< M:=by
   have : (sieveD M:ℝ)< M:=calc (sieveD M:ℝ)≤ (M:ℝ)^((1:ℝ)/40):=e0
    _ < (M:ℝ)^(1:ℝ):=Qn (by exact_mod_cast d3) (by norm_num)
    _ = M:=rpow_one _
   exact_mod_cast this
  have u9 : ∀ p∈P,∀ r∈p.primeFactors,sieveD M< r:=fun p hp r hr=>by
   have a7:=Qa.mp (hP hp)
   rw [a7.2.primeFactors] at hr;rw [Qv.mp hr]
   exact Qd j8 (mem_Icc.mp a7.1).1
  have og:=csG_le M d1 P n2 u9
  have h1:=(mlml k7 (ncnn P.card)).trans og
  rw [show 320*((M:ℝ)/log M)=(320*(M:ℝ))/log M by ring,le_div_iff₀ b5]
  linarith
 have gf : ∀ p∈P,
   let a₀:ℕ:= (round ((p:ℝ)*θ) % (p:ℤ)).toNat
   (1/(p:ℝ))*∑ a∈(Icc 1 (p - 1)).erase a₀,‖WpHat K p (θ - (a:ℝ)/(p:ℝ))‖≤ 32/(K:ℝ):=by
  intro p hp a₀
  have a7:=Qa.mp (hP hp)
  have b6 : 0< p:=a7.2.pos
  have o5 : (0:ℝ)< p:=by exact_mod_cast b6
  let m : ℕ→ℕ:=fun a=>min ((a+p - a₀) % p) ((a₀+p - a) % p)
  have e53 : a₀< p:=by
   have h1 : 0≤ round ((p:ℝ)*θ) % (p:ℤ):=QH _ (by exact_mod_cast b6.ne')
   have h2 : round ((p:ℝ)*θ) % (p:ℤ)< (p:ℤ):=ZL _ (by exact_mod_cast b6)
   omega
  have gv : ∀ a∈(Icc 1 (p - 1)).erase a₀,
    1≤ m a∧(m a:ℝ)/(2*(p:ℝ))≤ dI (θ - (a:ℝ)/(p:ℝ)):=by
   intro a ha
   have ui : a≠a₀:=(ZA.mp ha).1
   have kp:=mem_Icc.mp (ZA.mp ha).2
   have j7 : 1≤ m a:=by
    have h1 : 0< (a+p - a₀) % p:=by
     have : ¬ p ∣ (a+p - a₀):=fun ⟨k,hk⟩=>by
      have b3 : a+p - a₀< 2*p:=by omega
      have j0 : k< 2:=by nlinarith
      have : k=0∨k=1:=by omega
      rcases this with rfl | rfl <;> omega
     exact Qf (mt Wi this)
    have h2 : 0< (a₀+p - a) % p:=by
     have : ¬ p ∣ (a₀+p - a):=fun ⟨k,hk⟩=>by
      have b3 : a₀+p - a< 2*p:=by omega
      have j0 : k< 2:=by nlinarith
      have : k=0∨k=1:=by omega
      rcases this with rfl | rfl <;> omega
     exact Qf (mt Wi this)
    exact le_min h1 h2
   refine ⟨j7,?_⟩
   set k:=round ((p:ℝ)*θ)
   set u:=(p:ℝ)*θ - (k:ℝ)
   have hu : |u| ≤ 1/2:=ZB _
   set r:=round (θ - (a:ℝ)/(p:ℝ))
   have o0 : (p:ℝ)*(θ - (a:ℝ)/(p:ℝ) - (r:ℝ))=((k - (a:ℤ) - (p:ℤ)*r:ℤ):ℝ)+u:=by simp only [u];push_cast;field_simp;ring
   set z:ℤ:= k - (a:ℤ) - (p:ℤ)*r
   have nr : k % (p:ℤ)=(a₀:ℤ):=by
    have f5 : 0≤ k % (p:ℤ):=QH _ (by exact_mod_cast b6.ne')
    exact (Int.toNat_of_nonneg f5).symm
   have e98 : (m a:ℝ)≤ |(z:ℝ)| := by
    have bv : z % (p:ℤ)=((a₀+p - a) % p:ℕ):=by
     have h1 : z % (p:ℤ)=((a₀:ℤ)+(p:ℤ) - (a:ℤ)) % (p:ℤ):=by
      simp only [z]
      rw [Int.sub_emod,Int.mul_emod_right,sub_zero,Int.emod_emod,Int.sub_emod,nr]
      have : ((a₀:ℤ)+(p:ℤ) - (a:ℤ)) % (p:ℤ)=((a₀:ℤ) - (a:ℤ)) % (p:ℤ):=by rw [show (a₀:ℤ)+(p:ℤ) - (a:ℤ)=((a₀:ℤ) - (a:ℤ))+(p:ℤ) by ring,WA]
      rw [this,Int.sub_emod];simp only [Int.emod_emod,← Int.sub_emod]
     rw [h1]
     have f5 : (a₀:ℤ)+(p:ℤ) - (a:ℤ)=((a₀+p - a:ℕ):ℤ):=by omega
     rw [f5];exact_mod_cast rfl
    have yo : (m a:ℤ)≤ |z| := by
     by_cases dd : 0≤ z
     ·
      rw [Qk dd]
      have d9 : (p:ℤ)*(z/(p:ℤ))+z % (p:ℤ)=z:=Zg z (p:ℤ)
      have tv : 0≤ z/(p:ℤ):=Int.ediv_nonneg dd (by omega)
      by_cases o1 : z/(p:ℤ)=0
      ·
       rw [o1,mul_zero,zero_add,bv] at d9
       have : (m a:ℤ)≤ ((a₀+p - a) % p:ℕ):=by exact_mod_cast min_le_right _ _
       omega
      ·
       have b4 : (p:ℤ)≤ z:=by
        have bq:=QH z (show (p:ℤ)≠0 by exact_mod_cast b6.ne')
        have c5 : (1:ℤ)≤ z/(p:ℤ):=by omega
        have bu : (0:ℤ)< (p:ℤ):=by exact_mod_cast b6
        nlinarith only [d9,bq,c5,bu]
       have b64 : (m a:ℤ)≤ (p:ℤ):=by
        have : m a≤ (a+p - a₀) % p:=ZQ _ _
        have : (a+p - a₀) % p< p:=Zx _ b6
        omega
       omega
     ·
      push Not at dd
      rw [XL dd]
      have qr : (-z) % (p:ℤ)=((a+p - a₀) % p:ℕ):=by
       have h1 : (-z) % (p:ℤ)=((a:ℤ)+(p:ℤ) - (a₀:ℤ)) % (p:ℤ):=by
        have b16 : -z=(a:ℤ) - k+(p:ℤ)*r:=by simp only [z];ring
        rw [b16,Int.add_emod,Int.mul_emod_right,add_zero,Int.emod_emod,Int.sub_emod,nr]
        have : ((a:ℤ)+(p:ℤ) - (a₀:ℤ)) % (p:ℤ)=((a:ℤ) - (a₀:ℤ)) % (p:ℤ):=by rw [show (a:ℤ)+(p:ℤ) - (a₀:ℤ)=((a:ℤ) - (a₀:ℤ))+(p:ℤ) by ring,WA]
        rw [this,Int.sub_emod];simp only [Int.emod_emod,← Int.sub_emod]
       rw [h1]
       have f5 : (a:ℤ)+(p:ℤ) - (a₀:ℤ)=((a+p - a₀:ℕ):ℤ):=by omega
       rw [f5];exact_mod_cast rfl
      have d9 : (p:ℤ)*((-z)/(p:ℤ))+(-z) % (p:ℤ)=-z:=Zg (-z) (p:ℤ)
      have tv : 0≤ (-z)/(p:ℤ):=Int.ediv_nonneg (by omega) (by omega)
      by_cases o1 : (-z)/(p:ℤ)=0
      ·
       rw [o1,mul_zero,zero_add,qr] at d9
       have : (m a:ℤ)≤ ((a+p - a₀) % p:ℕ):=by exact_mod_cast ZQ _ _
       omega
      ·
       have b4 : (p:ℤ)≤ -z:=by
        have bq:=QH (-z) (show (p:ℤ)≠0 by exact_mod_cast b6.ne')
        have c5 : (1:ℤ)≤ (-z)/(p:ℤ):=by omega
        have bu : (0:ℤ)< (p:ℤ):=by exact_mod_cast b6
        nlinarith only [d9,bq,c5,bu]
       have b64 : (m a:ℤ)≤ (p:ℤ):=by
        have : m a≤ (a+p - a₀) % p:=ZQ _ _
        have : (a+p - a₀) % p< p:=Zx _ b6
        omega
       omega
    exact_mod_cast yo
   have xk : (m a:ℝ)/2≤ |(p:ℝ)*(θ - (a:ℝ)/(p:ℝ) - (r:ℝ))| := by
    rw [o0]
    have f6:=Wg (z:ℝ) (-u)
    rw [sub_neg_eq_add,abs_neg] at f6
    have d01 : (1:ℝ)≤ m a:=by exact_mod_cast j7
    linarith
   unfold dI
   rw [abs_mul,Qg o5] at xk
   rw [div_le_iff₀ (by positivity)]
   linarith
  have pd : ∀ a∈(Icc 1 (p - 1)).erase a₀,
    (1/(p:ℝ))*‖WpHat K p (θ - (a:ℝ)/(p:ℝ))‖≤ 8/((K:ℝ)*(m a:ℝ)^2):=by
   intro a ha
   obtain ⟨j7,hmd⟩:=gv a ha
   have c9 : (0:ℝ)< m a:=by exact_mod_cast j7
   have g8 : 0< dI (θ - (a:ℝ)/(p:ℝ)):=Qd (by positivity) hmd
   have hw:=norm_WpHat_le_inv_distSq K p hK b6 _ g8
   have b2 : ((m a:ℝ)/(2*(p:ℝ)))^2≤ (dI (θ - (a:ℝ)/(p:ℝ)))^2 :=
    Zm (by linarith [show 0≤ (m a:ℝ)/(2*(p:ℝ)) by positivity]) hmd
   calc (1/(p:ℝ))*‖WpHat K p (θ - (a:ℝ)/(p:ℝ))‖
       ≤ (1/(p:ℝ))*(2/((K:ℝ)*(p:ℝ)*(dI (θ - (a:ℝ)/(p:ℝ)))^2)) :=
         mlml hw (by positivity)
     _ ≤ (1/(p:ℝ))*(2/((K:ℝ)*(p:ℝ)*((m a:ℝ)/(2*(p:ℝ)))^2)) :=
         mlml (dldl (by norm_num) (by positivity)
           (mlml b2 (by positivity))) (by positivity)
     _ = 8/((K:ℝ)*(m a:ℝ)^2):=by field_simp;ring
  rw [mul_sum]
  have b23:=sls pd
  have w0 : ∑ a∈(Icc 1 (p - 1)).erase a₀,8/((K:ℝ)*(m a:ℝ)^2) ≤
    ∑ k∈Icc 1 p,16/((K:ℝ)*(k:ℝ)^2):=by
   have y2 : ∀ a∈(Icc 1 (p - 1)).erase a₀,m a∈Icc 1 p:=fun a ha=>by
    refine mem_Icc.mpr ⟨(gv a ha).1,?_⟩
    exact (ZQ _ _).trans (Zx _ b6).le
   have hby:=Q1 y2 (λ a↦ 8/((K:ℝ)*(m a:ℝ)^2))
   rw [← hby]
   refine sls λ k hk↦ ?_
   have od : (((Icc 1 (p - 1)).erase a₀).filter (λ a↦ m a=k)).card≤ 2:=by
    have a2 : ((Icc 1 (p - 1)).erase a₀).filter (λ a↦ m a=k) ⊆
      {(a₀+k) % p,(a₀+p - k % p) % p}:=by
     intro a ha
     have uj:=Qa.mp ha
     have kp:=mem_Icc.mp (ZA.mp uj.1).2
     have f39 : min ((a+p - a₀) % p) ((a₀+p - a) % p)=k:=uj.2
     simp only [mem_insert,Qv]
     rcases min_cases ((a+p - a₀) % p) ((a₀+p - a) % p) with ⟨hL,_⟩ | ⟨hR,_⟩
     ·
      left
      have h1 : (a+p - a₀) % p=k:=by omega
      have h2 : a % p=(a₀+k) % p:=by
       rw [← h1,Nat.add_mod,Nat.mod_mod,← Nat.add_mod]
       have : a₀+(a+p - a₀)=a+p:=by omega
       rw [this,Nat.add_mod_right]
      rwa [Z8 (by omega)] at h2
     ·
      right
      have h1 : (a₀+p - a) % p=k:=by omega
      have b72 : k< p:=by rw [← h1];exact Zx _ b6
      have h2 : a % p=(a₀+p - k % p) % p:=by
       rw [Z8 b72,← h1]
       by_cases b4 : a≤ a₀
       ·
        have : (a₀+p - a) % p=a₀ - a:=by
         rw [show a₀+p - a=(a₀ - a)+p by omega,Nat.add_mod_right,Z8 (by omega)]
        rw [this,show a₀+p - (a₀ - a)=a+p by omega,Nat.add_mod_right]
       ·
        have : (a₀+p - a) % p=a₀+p - a:=Z8 (by omega)
        rw [this,show a₀+p - (a₀+p - a)=a by omega]
      rwa [Z8 (by omega)] at h2
    exact (Qu a2).trans card_le_two
   have ff : ∑ a∈((Icc 1 (p - 1)).erase a₀).filter (λ a↦ m a=k),
      8/((K:ℝ)*(m a:ℝ)^2) =
     ((((Icc 1 (p - 1)).erase a₀).filter (λ a↦ m a=k)).card:ℝ) *
      (8/((K:ℝ)*(k:ℝ)^2)):=by
    rw [scong rfl λ a ha↦ by rw [(Qa.mp ha).2],sum_const,nsmul_eq_mul]
   rw [ff]
   calc _ ≤ 2*(8/((K:ℝ)*(k:ℝ)^2)) :=
         mlmr (by exact_mod_cast od) (by positivity)
     _ = 16/((K:ℝ)*(k:ℝ)^2):=by ring
  have a23 : ∑ k∈Icc 1 p,(1:ℝ)/((k:ℝ)^2)≤ 2:=by
   have ja : ∀ n : ℕ,∑ k∈Icc 1 (n+1),(1:ℝ)/((k:ℝ)^2)≤ 2 - 1/((n+1:ℕ):ℝ):=by
    intro n
    induction n with
    | zero=>simp;norm_num
    | succ j ihj =>
     have hI : Icc 1 (j+1+1)=insert (j+2) (Icc 1 (j+1)):=by ext x;simp only [mem_Icc,mem_insert];omega
     rw [hI,Q4 (by simp)]
     have x8 : (1:ℝ)≤ (j+1:ℕ):=by exact_mod_cast (by omega : 1≤ j+1)
     have z5 : (1:ℝ)/((j+2:ℕ):ℝ)^2≤ 1/((j+1:ℕ):ℝ) - 1/((j+2:ℕ):ℝ):=by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
     linarith
   have h1:=ja (p - 1)
   have b54 : p - 1+1=p:=by omega
   rw [b54] at h1
   linarith [show (0:ℝ)≤ 1/(p:ℝ) by positivity]
  refine b23.trans (w0.trans ?_)
  have c3 : ∑ k∈Icc 1 p,16/((K:ℝ)*(k:ℝ)^2) =
    (16/(K:ℝ))*∑ k∈Icc 1 p,(1:ℝ)/((k:ℝ)^2):=by
   rw [mul_sum];refine scong rfl λ _ _↦ by ring
  rw [c3]
  calc (16/(K:ℝ))*∑ k∈Icc 1 p,(1:ℝ)/((k:ℝ)^2)
      ≤ (16/(K:ℝ))*2:=mlml a23 (by positivity)
    _ = 32/(K:ℝ):=by ring
 rw [D_trig_eq_sum_WpHat K M hK (by omega) P n2 θ]
 have nd : ‖∑ p∈P,(1/(p:ℂ))*∑ a∈Icc 1 (p - 1),WpHat K p (θ - (a:ℝ)/(p:ℝ))‖ ≤
   ∑ p∈P,(1/(p:ℝ))*∑ a∈Icc 1 (p - 1),‖WpHat K p (θ - (a:ℝ)/(p:ℝ))‖:=by
  calc _ ≤ ∑ p∈P,‖(1/(p:ℂ))*∑ a∈Icc 1 (p - 1),WpHat K p (θ - (a:ℝ)/(p:ℝ))‖:=Qj _ _
    _ ≤ ∑ p∈P,(1/(p:ℝ))*∑ a∈Icc 1 (p - 1),‖WpHat K p (θ - (a:ℝ)/(p:ℝ))‖:=by
        refine sls λ p _↦ ?_
        rw [norm_mul,norm_div,norm_one,Complex.norm_natCast]
        exact mlml (Qj _ _) (by positivity)
 refine nd.trans ?_
 have iq : (1:ℝ)/(K:ℝ)≤ (K:ℝ)^(-(1:ℝ)/24)*(K:ℝ):=by
  have h1 : (K:ℝ)^((1:ℝ)/24)≤ (K:ℝ)^(2:ℕ):=by rw [← rpow_natCast];exact rplex (by linarith) (by norm_num)
  rw [neg_div,Qs a5.le,div_le_iff₀ a5,mul_assoc,← sq,inv_mul_eq_div,
    one_le_div (rppos a5 _)]
  exact h1
 by_cases hA : dI θ< 1/(4*(M:ℝ))
 ·
  have vb : ∀ p∈P,
    (1/(p:ℝ))*∑ a∈Icc 1 (p - 1),‖WpHat K p (θ - (a:ℝ)/(p:ℝ))‖≤ 32/(K:ℝ):=by
   intro p hp
   have f8:=mem_Icc.mp (Qa.mp (hP hp)).1
   set k:=round θ
   have mr : |(p:ℝ)*θ - ((p:ℤ)*k:ℤ)| < 1/2:=by
    have : (p:ℝ)*θ - ((p:ℤ)*k:ℤ)=(p:ℝ)*(θ - k):=by push_cast;ring
    rw [this,abs_mul,Qk (ncnn p)]
    have hpk : |θ - k| = dI θ:=rfl
    rw [hpk]
    calc (p:ℝ)*dI θ≤ (2*(M:ℝ))*dI θ :=
          mlmr (by exact_mod_cast f8.2) (dI_nn _)
      _ < (2*(M:ℝ))*(1/(4*(M:ℝ))):=Xf hA (by positivity)
      _ = 1/2:=by field_simp;ring
   have st : (round ((p:ℝ)*θ) % (p:ℤ)).toNat=0:=by
    have ef : round ((p:ℝ)*θ)=(p:ℤ)*k:=by
     rw [round_eq]
     exact Int.floor_eq_iff.mpr ⟨by linarith [(Xg.mp mr).1],by linarith [(Xg.mp mr).2]⟩
    rw [ef,Int.mul_emod_right];rfl
   have b58 : (round ((p:ℝ)*θ) % (p:ℤ)).toNat ∉ Icc 1 (p - 1):=by rw [st];simp
   have h1:=gf p hp
   dsimp only at h1
   rwa [Finset.erase_eq_of_notMem b58] at h1
  calc ∑ p∈P,(1/(p:ℝ))*∑ a∈Icc 1 (p - 1),‖WpHat K p (θ - (a:ℝ)/(p:ℝ))‖
      ≤ ∑ _p∈P,(32/(K:ℝ)):=sls vb
    _ = (P.card:ℝ)*(32/(K:ℝ)):=by rw [sum_const,nsmul_eq_mul]
    _ ≤ (320*((M:ℝ)/log M))*(32/(K:ℝ)) :=
        mlmr x3 (by positivity)
    _ = 10240*(1/(K:ℝ))*((M:ℝ)/log M):=by ring
    _ ≤ 10240*((K:ℝ)^(-(1:ℝ)/24)*(K:ℝ))*((M:ℝ)/log M) :=
        mlmr (mlml iq (by norm_num)) (by positivity)
    _ = 10240*(K:ℝ)^(-(1:ℝ)/24)*((K:ℝ)*(M:ℝ)/log M):=by ring
    _ ≤ nLC*(K:ℝ)^(-(1:ℝ)/24)*((K:ℝ)*(M:ℝ)/log M):=by
        unfold nLC
        have:=nCC_pos
        refine mlmr (mlmr (by linarith) (rpnn a5.le _)) (by positivity)
 ·
  push Not at hA
  set δ:ℝ:= (K:ℝ)^(-(1:ℝ)/3)
  have yd : (K:ℝ)^(-(1:ℝ)/3)≤ (K:ℝ)^(-(1:ℝ)/24)*(K:ℝ):=by
   have h1 : (K:ℝ)^(-(1:ℝ)/3)≤ (K:ℝ)^(-(1:ℝ)/24) :=
    rplex (by linarith) (by norm_num)
   have f20 : (1:ℝ)≤ K:=by linarith
   nlinarith [rpnn a5.le (-(1:ℝ)/24)]
  have va : ∀ p∈P,
    (1/(p:ℝ))*∑ a∈Icc 1 (p - 1),‖WpHat K p (θ - (a:ℝ)/(p:ℝ))‖ ≤
     32/(K:ℝ)+2*(K:ℝ)^(-(1:ℝ)/3) +
     (if dI ((p:ℝ)*θ)≤ δ then 4*(K:ℝ) else 0):=by
   intro p hp
   have a7:=Qa.mp (hP hp)
   have b6 : 0< p:=a7.2.pos
   have o5 : (0:ℝ)< p:=by exact_mod_cast b6
   set a₀:ℕ:= (round ((p:ℝ)*θ) % (p:ℤ)).toNat
   have ht:=gf p hp
   dsimp only at ht
   by_cases il : a₀∈Icc 1 (p - 1)
   ·
    rw [← ZM _ _ il,mul_add]
    have e54 : (1/(p:ℝ))*‖WpHat K p (θ - (a₀:ℝ)/(p:ℝ))‖ ≤
      2*(K:ℝ)^(-(1:ℝ)/3)+(if dI ((p:ℝ)*θ)≤ δ then 4*(K:ℝ) else 0):=by
     split_ifs with tz
     ·
      have b18:=norm_WpHat_le_trivial K p hK b6 (θ - (a₀:ℝ)/(p:ℝ))
      have h1 : (1/(p:ℝ))*‖WpHat K p (θ - (a₀:ℝ)/(p:ℝ))‖≤ 4*(K:ℝ):=by
       calc (1/(p:ℝ))*‖WpHat K p (θ - (a₀:ℝ)/(p:ℝ))‖
           ≤ (1/(p:ℝ))*(4*(K:ℝ)*(p:ℝ)):=mlml b18 (by positivity)
         _ = 4*(K:ℝ):=by field_simp
      linarith [rpnn a5.le (-(1:ℝ)/3)]
     ·
      push Not at tz
      have m7 : dI (θ - (a₀:ℝ)/(p:ℝ))=dI ((p:ℝ)*θ)/(p:ℝ):=by
       set k:=round ((p:ℝ)*θ)
       set u:=(p:ℝ)*θ - (k:ℝ)
       have f4 : k=(p:ℤ)*(k/(p:ℤ))+(a₀:ℤ):=by
        have f5 : 0≤ k % (p:ℤ):=QH _ (by exact_mod_cast b6.ne')
        have h1:=Zg k (p:ℤ)
        have h2 : (a₀:ℤ)=k % (p:ℤ):=Int.toNat_of_nonneg f5
        linarith
       have o0 : θ - (a₀:ℝ)/(p:ℝ)=u/(p:ℝ)+((k/(p:ℤ):ℤ):ℝ):=by
        have ue : (k:ℝ)=(p:ℝ)*((k/(p:ℤ):ℤ):ℝ)+(a₀:ℝ):=by exact_mod_cast f4
        simp only [u];field_simp;linarith
       have bk : |u/(p:ℝ)| ≤ 1/2:=by
        rw [abs_div,Qg o5]
        have yw : |u| ≤ 1/2:=ZB _
        have o4 : (1:ℝ)≤ p:=by exact_mod_cast b6
        rw [div_le_iff₀ o5];linarith
       rw [o0,dI_ai,dI_eqh bk,abs_div,Qg o5]
       rfl
      have t4 : δ/(p:ℝ)< dI (θ - (a₀:ℝ)/(p:ℝ)):=by rw [m7];exact div_lt_div_of_pos_right tz o5
      have g8 : 0< dI (θ - (a₀:ℝ)/(p:ℝ)):=Z4 (by positivity) t4
      have hw:=norm_WpHat_le_inv_distSq K p hK b6 _ g8
      have b2 : (δ/(p:ℝ))^2≤ (dI (θ - (a₀:ℝ)/(p:ℝ)))^2 :=
       Zm (by linarith [show 0≤ δ/(p:ℝ) by positivity]) t4.le
      have c70 : (K:ℝ)*δ^2=(K:ℝ)^((1:ℝ)/3):=by
       simp only [δ];rw [← rpow_natCast,← Qb a5.le]
       nth_rw 1 [← rpow_one (K:ℝ)]
       rw [← Qe a5];congr 1;norm_num
      have cd : 2/((K:ℝ)^((1:ℝ)/3))=2*(K:ℝ)^(-(1:ℝ)/3):=by rw [neg_div,Qs a5.le,div_eq_mul_inv]
      calc (1/(p:ℝ))*‖WpHat K p (θ - (a₀:ℝ)/(p:ℝ))‖
          ≤ (1/(p:ℝ))*(2/((K:ℝ)*(p:ℝ)*(dI (θ - (a₀:ℝ)/(p:ℝ)))^2)) :=
            mlml hw (by positivity)
        _ ≤ (1/(p:ℝ))*(2/((K:ℝ)*(p:ℝ)*(δ/(p:ℝ))^2)) :=
            mlml (dldl (by norm_num) (by positivity)
              (mlml b2 (by positivity))) (by positivity)
        _ = 2/((K:ℝ)*δ^2):=by field_simp
        _ = 2*(K:ℝ)^(-(1:ℝ)/3)+0:=by rw [c70,cd,add_zero]
    linarith
   ·
    rw [← Finset.erase_eq_of_notMem il]
    have e33 : 0≤ (if dI ((p:ℝ)*θ)≤ δ then 4*(K:ℝ) else 0):=by split_ifs <;> positivity
    linarith [rpnn a5.le (-(1:ℝ)/3)]
  have d31:=cpd_le K M hK hM d7 P hP θ hA
  calc ∑ p∈P,(1/(p:ℝ))*∑ a∈Icc 1 (p - 1),‖WpHat K p (θ - (a:ℝ)/(p:ℝ))‖
      ≤ ∑ p∈P,(32/(K:ℝ)+2*(K:ℝ)^(-(1:ℝ)/3) +
          (if dI ((p:ℝ)*θ)≤ δ then 4*(K:ℝ) else 0)):=sls va
    _ = (P.card:ℝ)*(32/(K:ℝ))+(P.card:ℝ)*(2*(K:ℝ)^(-(1:ℝ)/3)) +
          4*(K:ℝ)*((P.filter (λ p : ℕ↦ dI ((p:ℝ)*θ)≤ δ)).card:ℝ):=by
        rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,
            nsmul_eq_mul,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul]
        ring
    _ ≤ (320*((M:ℝ)/log M))*(32/(K:ℝ)) +
          (320*((M:ℝ)/log M))*(2*(K:ℝ)^(-(1:ℝ)/3)) +
          4*(K:ℝ)*(nCC*(K:ℝ)^(-(1:ℝ)/24)*((M:ℝ)/log M)) :=
        ala (ala (mlmr x3 (by positivity))
          (mlmr x3 (by positivity)))
          (mlml d31 (by positivity))
    _ ≤ 10240*((K:ℝ)^(-(1:ℝ)/24)*(K:ℝ))*((M:ℝ)/log M) +
          640*((K:ℝ)^(-(1:ℝ)/24)*(K:ℝ))*((M:ℝ)/log M) +
          4*nCC*(K:ℝ)^(-(1:ℝ)/24)*((K:ℝ)*(M:ℝ)/log M):=by
        have h1 : (320*((M:ℝ)/log M))*(32/(K:ℝ)) ≤
            10240*((K:ℝ)^(-(1:ℝ)/24)*(K:ℝ))*((M:ℝ)/log M):=by
          have:=mlmr (mlml iq (by norm_num : (0:ℝ)≤ 10240))
            (dnn a1.le b5.le)
          linarith [show (320*((M:ℝ)/log M))*(32/(K:ℝ)) =
            10240*(1/(K:ℝ))*((M:ℝ)/log M) by ring]
        have h2 : (320*((M:ℝ)/log M))*(2*(K:ℝ)^(-(1:ℝ)/3)) ≤
            640*((K:ℝ)^(-(1:ℝ)/24)*(K:ℝ))*((M:ℝ)/log M):=by
          have:=mlmr (mlml yd (by norm_num : (0:ℝ)≤ 640))
            (dnn a1.le b5.le)
          linarith [show (320*((M:ℝ)/log M))*(2*(K:ℝ)^(-(1:ℝ)/3)) =
            640*(K:ℝ)^(-(1:ℝ)/3)*((M:ℝ)/log M) by ring]
        have h3 : 4*(K:ℝ)*(nCC*(K:ℝ)^(-(1:ℝ)/24)*((M:ℝ)/log M)) =
            4*nCC*(K:ℝ)^(-(1:ℝ)/24)*((K:ℝ)*(M:ℝ)/log M):=by ring
        linarith only [h1,h2,h3]
    _ = nLC*(K:ℝ)^(-(1:ℝ)/24)*((K:ℝ)*(M:ℝ)/log M):=by unfold nLC;ring
lemma sI32 (n:ℕ) :
  ∑ k∈Icc 1 n,(k:ℝ)^(-(3:ℝ)/2)≤ 3:=by
 have ja : ∀ m : ℕ,∑ k∈Icc 1 (m+1),(k:ℝ)^(-(3:ℝ)/2)≤ 3 - 2/sqrt ((m+1:ℕ):ℝ):=by
  intro m
  induction m with
  | zero=>simp;norm_num
  | succ j ih =>
   have hI : Icc 1 (j+1+1)=insert (j+2) (Icc 1 (j+1)):=by ext x;simp only [mem_Icc,mem_insert];omega
   rw [hI,Q4 (by simp)]
   have x8 : (0:ℝ)< ((j+1:ℕ):ℝ):=by positivity
   have ak : (0:ℝ)< ((j+2:ℕ):ℝ):=by positivity
   have mg : 0< sqrt ((j+1:ℕ):ℝ):=sqrt_pos.mpr x8
   have mf : 0< sqrt ((j+2:ℕ):ℝ):=sqrt_pos.mpr ak
   have c1 : ((j+2:ℕ):ℝ)^(-(3:ℝ)/2)=1/(((j+2:ℕ):ℝ)*sqrt ((j+2:ℕ):ℝ)):=by
    rw [neg_div,Qs ak.le,sqrt_eq_rpow,one_div]
    congr 1;nth_rw 2 [← rpow_one ((j+2:ℕ):ℝ)];rw [← Qe ak];congr 1;norm_num
   have z5 : ((j+2:ℕ):ℝ)^(-(3:ℝ)/2) ≤
     2/sqrt ((j+1:ℕ):ℝ) - 2/sqrt ((j+2:ℕ):ℝ):=by
    rw [c1,div_sub_div _ _ mg.ne' mf.ne',div_le_div_iff₀ (by positivity) (by positivity)]
    have sg : (sqrt ((j+2:ℕ):ℝ) - sqrt ((j+1:ℕ):ℝ)) *
      (sqrt ((j+2:ℕ):ℝ)+sqrt ((j+1:ℕ):ℝ))=1:=by
     have h1 : (sqrt ((j+2:ℕ):ℝ))^2=((j+2:ℕ):ℝ):=Zt ak.le
     have h2 : (sqrt ((j+1:ℕ):ℝ))^2=((j+1:ℕ):ℝ):=Zt x8.le
     have hd : ((j+2:ℕ):ℝ) - ((j+1:ℕ):ℝ)=1:=by push_cast;ring
     nlinarith only [h1,h2,hd]
    have m2 : sqrt ((j+1:ℕ):ℝ)*(sqrt ((j+2:ℕ):ℝ)+sqrt ((j+1:ℕ):ℝ)) ≤
      2*((j+2:ℕ):ℝ):=by
     have m4 : sqrt ((j+1:ℕ):ℝ)≤ sqrt ((j+2:ℕ):ℝ) :=
      X5 (by exact_mod_cast (by omega : j+1≤ j+2))
     have h1 : (sqrt ((j+2:ℕ):ℝ))^2=((j+2:ℕ):ℝ):=Zt ak.le
     have h2 : (sqrt ((j+1:ℕ):ℝ))^2=((j+1:ℕ):ℝ):=Zt x8.le
     have h3 : ((j+1:ℕ):ℝ)≤ ((j+2:ℕ):ℝ):=by exact_mod_cast (by omega : j+1≤ j+2)
     nlinarith only [m4,h1,h2,h3,mg,mf]
    have b1:=mlmr m2 mf.le
    have qe : 0< sqrt ((j+2:ℕ):ℝ)+sqrt ((j+1:ℕ):ℝ):=by linarith
    have f7 : 1*(sqrt ((j+1:ℕ):ℝ)*sqrt ((j+2:ℕ):ℝ)) *
       (sqrt ((j+2:ℕ):ℝ)+sqrt ((j+1:ℕ):ℝ)) ≤
      (2*sqrt ((j+2:ℕ):ℝ) - 2*sqrt ((j+1:ℕ):ℝ)) *
       (((j+2:ℕ):ℝ)*sqrt ((j+2:ℕ):ℝ)) *
       (sqrt ((j+2:ℕ):ℝ)+sqrt ((j+1:ℕ):ℝ)):=by
     have i8 : (2*sqrt ((j+2:ℕ):ℝ) - 2*sqrt ((j+1:ℕ):ℝ)) *
        (((j+2:ℕ):ℝ)*sqrt ((j+2:ℕ):ℝ)) *
        (sqrt ((j+2:ℕ):ℝ)+sqrt ((j+1:ℕ):ℝ)) =
       2*((sqrt ((j+2:ℕ):ℝ) - sqrt ((j+1:ℕ):ℝ)) *
        (sqrt ((j+2:ℕ):ℝ)+sqrt ((j+1:ℕ):ℝ))) *
        (((j+2:ℕ):ℝ)*sqrt ((j+2:ℕ):ℝ)):=by ring
     rw [i8,sg]
     linarith only [b1]
    rw [mul_comm (sqrt ((j+1:ℕ):ℝ)) 2]
    exact Wc f7 qe
   linarith
 cases n with
 | zero=>simp
 | succ m=>linarith [ja m,show (0:ℝ)≤ 2/sqrt ((m+1:ℕ):ℝ) by positivity]
lemma p4_eq (L B:ℕ) (hL : 1≤ L) (hBL : 2*B< L) (c : ℕ→ℝ) :
  (1/(L:ℝ))*∑ j∈range L,
    ‖∑ s∈Icc 1 B,(c s:ℂ)*eC ((s:ℝ)*((j:ℝ)/(L:ℝ)))‖^4 =
   ∑ s₁∈Icc 1 B,∑ s₂∈Icc 1 B,∑ s₃∈Icc 1 B,∑ s₄∈Icc 1 B,
    if s₁+s₂=s₃+s₄ then c s₁*c s₂*c s₃*c s₄ else 0:=by
 have d4 : 0< L:=by omega
 have c12 : (L:ℂ)≠0:=by exact_mod_cast d4.ne'
 set P : ℕ→ℂ:=fun j=>∑ s∈Icc 1 B,(c s:ℂ)*eC ((s:ℝ)*((j:ℝ)/(L:ℝ)))
 have hC : (((1/(L:ℝ))*∑ j∈range L,‖P j‖^4:ℝ):ℂ) =
   (((∑ s₁∈Icc 1 B,∑ s₂∈Icc 1 B,∑ s₃∈Icc 1 B,∑ s₄∈Icc 1 B,
     if s₁+s₂=s₃+s₄ then c s₁*c s₂*c s₃*c s₄ else 0:ℝ):ℂ)):=by
  rw [ofReal_mul,ofReal_div,ofReal_one,ofReal_natCast,ofReal_sum]
  have wp : ∀ j∈range L,
    ((‖P j‖^4:ℝ):ℂ) =
    ∑ s₁∈Icc 1 B,∑ s₂∈Icc 1 B,∑ s₃∈Icc 1 B,∑ s₄∈Icc 1 B,
     ((c s₁*c s₂*c s₃*c s₄:ℝ):ℂ) *
      eC ((j:ℝ)*((((s₁+s₂:ℕ):ℤ) - ((s₃+s₄:ℕ):ℤ):ℤ):ℝ)/(L:ℝ)):=by
   intro j _
   have dj : ((‖P j‖^4:ℝ):ℂ)=P j*P j*starRingEnd ℂ (P j)*starRingEnd ℂ (P j):=by
    have h1 : ‖P j‖^4=(‖P j‖^2)^2:=by ring
    rw [h1,ofReal_pow,sq_norm_eq_mul_conj];ring
   rw [dj]
   have av : starRingEnd ℂ (P j)=∑ s∈Icc 1 B,(c s:ℂ)*eC (-((s:ℝ)*((j:ℝ)/(L:ℝ)))):=by
    simp only [P,map_sum]
    refine scong rfl λ s _↦ by rw [Wb,conj_ofReal,eCj]
   rw [av];simp only [P]
   rw [mul_assoc,mul_assoc,sum_mul]
   refine scong rfl λ s₁ _↦ ?_
   rw [sum_mul,mul_sum]
   refine scong rfl λ s₂ _↦ ?_
   rw [sum_mul,mul_sum,mul_sum]
   refine scong rfl λ s₃ _↦ ?_
   rw [mul_sum,mul_sum,mul_sum]
   refine scong rfl λ s₄ _↦ ?_
   have he : eC ((s₁:ℝ)*((j:ℝ)/(L:ℝ)))*eC ((s₂:ℝ)*((j:ℝ)/(L:ℝ))) *
     eC (-((s₃:ℝ)*((j:ℝ)/(L:ℝ))))*eC (-((s₄:ℝ)*((j:ℝ)/(L:ℝ)))) =
     eC ((j:ℝ)*((((s₁+s₂:ℕ):ℤ) - ((s₃+s₄:ℕ):ℤ):ℤ):ℝ)/(L:ℝ)):=by
    rw [← eCa,← eCa,← eCa];congr 1;push_cast;ring
   rw [← he];push_cast;ring
  rw [scong rfl wp,sum_comm]
  have h9 : ∑ s₁∈Icc 1 B,∑ j∈range L,∑ s₂∈Icc 1 B,
     ∑ s₃∈Icc 1 B,∑ s₄∈Icc 1 B,
      ((c s₁*c s₂*c s₃*c s₄:ℝ):ℂ) *
       eC ((j:ℝ)*((((s₁+s₂:ℕ):ℤ) - ((s₃+s₄:ℕ):ℤ):ℤ):ℝ)/(L:ℝ)) =
    ∑ s₁∈Icc 1 B,∑ s₂∈Icc 1 B,∑ s₃∈Icc 1 B,∑ s₄∈Icc 1 B,
     ((c s₁*c s₂*c s₃*c s₄:ℝ):ℂ) *
      ∑ j∈range L,
       eC ((j:ℝ)*((((s₁+s₂:ℕ):ℤ) - ((s₃+s₄:ℕ):ℤ):ℤ):ℝ)/(L:ℝ)):=by
   refine scong rfl λ s₁ _↦ ?_
   rw [sum_comm]
   refine scong rfl λ s₂ _↦ ?_
   rw [sum_comm]
   refine scong rfl λ s₃ _↦ ?_
   rw [sum_comm]
   refine scong rfl λ s₄ _↦ (mul_sum _ _ _).symm
  rw [h9,mul_sum]
  simp_rw [ofReal_sum]
  refine scong rfl λ s₁ p0↦ ?_
  rw [mul_sum]
  refine scong rfl λ s₂ p9↦ ?_
  rw [mul_sum]
  refine scong rfl λ s₃ ct↦ ?_
  rw [mul_sum]
  refine scong rfl λ s₄ md↦ ?_
  rw [sum_eChar_div_nat L d4]
  have b7 : ((L:ℤ) ∣ (((s₁+s₂:ℕ):ℤ) - ((s₃+s₄:ℕ):ℤ)))↔s₁+s₂=s₃+s₄:=by
   constructor
   ·
    rintro ⟨t,ht⟩
    have h1:=mem_Icc.mp p0;have h2:=mem_Icc.mp p9
    have h3:=mem_Icc.mp ct;have h4:=mem_Icc.mp md
    have q8 : t=0:=by
     by_contra du
     have h1t : (1:ℤ)≤ |t| := QL du
     have j4 : (L:ℤ)≤ |(L:ℤ)*t| := by rw [abs_mul,Qg (by exact_mod_cast d4)];nlinarith
     have b3 : |(((s₁+s₂:ℕ):ℤ) - ((s₃+s₄:ℕ):ℤ))| < (L:ℤ):=by rw [Xg];constructor <;> omega
     linarith [show |(((s₁+s₂:ℕ):ℤ) - ((s₃+s₄:ℕ):ℤ))| = |(L:ℤ)*t| by rw [ht]]
    rw [q8,mul_zero] at ht;omega
   · intro h;rw [h,sub_self];exact dvd_zero _
  simp only [b7]
  split_ifs
  · push_cast;field_simp [c12]
  · simp
 exact_mod_cast hC
lemma p4_mo (L B:ℕ) (hL : 1≤ L) (hBL : 2*B< L) (c₁ c₂ : ℕ→ℝ)
  (h0 : ∀ s∈Icc 1 B,0≤ c₁ s) (b4 : ∀ s∈Icc 1 B,c₁ s≤ c₂ s) :
  (1/(L:ℝ))*∑ j∈range L,
    ‖∑ s∈Icc 1 B,(c₁ s:ℂ)*eC ((s:ℝ)*((j:ℝ)/(L:ℝ)))‖^4 ≤
   (1/(L:ℝ))*∑ j∈range L,
    ‖∑ s∈Icc 1 B,(c₂ s:ℂ)*eC ((s:ℝ)*((j:ℝ)/(L:ℝ)))‖^4:=by
 rw [p4_eq L B hL hBL c₁,p4_eq L B hL hBL c₂]
 refine sls λ s₁ p0↦ sls λ s₂ p9 ↦
  sls λ s₃ ct↦ sls λ s₄ md↦ ?_
 split_ifs
 ·
  exact mlm (mlm (mlm (b4 s₁ p0) (b4 s₂ p9) (h0 s₂ p9) ((h0 s₁ p0).trans (b4 s₁ p0)))
   (b4 s₃ ct) (h0 s₃ ct) (mnn ((h0 s₁ p0).trans (b4 s₁ p0)) ((h0 s₂ p9).trans (b4 s₂ p9))))
   (b4 s₄ md) (h0 s₄ md) (mnn (mnn ((h0 s₁ p0).trans (b4 s₁ p0)) ((h0 s₂ p9).trans (b4 s₂ p9)))
    ((h0 s₃ ct).trans (b4 s₃ ct)))
 · exact ZH 0
lemma Fnu_pt (K M q:ℕ) (a:ℤ) (θ β:ℝ)
  (hK : 64≤ K) (hM : pM0≤ M) (d7 : (K:ℝ)≤ (M:ℝ)^((1:ℝ)/100))
  (c5 : 1≤ q) (m9 : q≤ ⌊(M:ℝ)^((1:ℝ)/2)⌋₊) (c8 : Int.gcd a q=1)
  (s3 : β=θ - (a:ℝ)/(q:ℝ)) (e4 : |β| ≤ 1/((q:ℝ)*(M:ℝ)^((1:ℝ)/2))) :
  let D:=sieveD M
  let r:ℕ:= ⌊((64*K*M:ℕ):ℝ) * |β|⌋₊
  ‖∑ m∈Icc 1 (10*K),nHI D M ((m:ℝ)*θ)‖/sG D ≤
   (256*c34*divC18)*((K:ℝ)*(M:ℝ)/sG D)*(q:ℝ)^(-(5:ℝ)/8) *
    ((r+1:ℕ):ℝ)^(-(3:ℝ)/4)+(M:ℝ)^((3:ℝ)/5):=by
 intro D r
 have d1 : bN0≤ M:=(Qr _ _).trans hM
 have d6 : 2^80≤ M:=bN0_ge.trans d1
 have d3 : 1< M:=Qd (by norm_num : 1< 2^80) d6
 have a1 : (0:ℝ)< M:=by exact_mod_cast (by omega : 0< M)
 have e6 : (1:ℝ)≤ M:=by exact_mod_cast (by omega : 1≤ M)
 have a5 : (0:ℝ)< K:=by positivity
 have a8 : (0:ℝ)< q:=by exact_mod_cast c5
 obtain ⟨s2,e0,_,_,_⟩:=sD_bd M d6
 have b0 : 0< sG D:=sG_pos D (by omega)
 have p7 : (D:ℝ)^2≤ (M:ℝ)^((1:ℝ)/20):=by
  calc (D:ℝ)^2≤ ((M:ℝ)^((1:ℝ)/40))^2:=plpl (ncnn _) e0 2
    _ = (M:ℝ)^((1:ℝ)/20):=by rw [← rpow_natCast,← Qb a1.le];norm_num
 have db : (10*K:ℝ)≤ (M:ℝ)^((1:ℝ)/50):=by
  have d63 : (10:ℝ)≤ (M:ℝ)^((1:ℝ)/100):=by
   have j6 : ((2^16:ℕ):ℝ)^(100:ℕ)≤ (M:ℝ):=by exact_mod_cast (Qo _ _).trans hM
   have c1:=rple (by positivity) j6 (by norm_num : (0:ℝ)≤ 1/100)
   rw [← rpow_natCast,← Qb (by positivity)] at c1
   have k9 : ((2^16:ℕ):ℝ)^(((100:ℕ):ℝ)*((1:ℝ)/100))=(2^16:ℝ):=by push_cast;norm_num
   rw [k9] at c1
   have : (10:ℝ)≤ (2^16:ℝ):=by norm_num
   linarith
  calc (10*K:ℝ)≤ (M:ℝ)^((1:ℝ)/100)*(M:ℝ)^((1:ℝ)/100) :=
        mlm d63 d7 a5.le (by positivity)
    _ = (M:ℝ)^((1:ℝ)/50):=by rw [← Qe a1];congr 1;norm_num
 have c0 : ∀ m∈Icc 1 (10*K),
   ‖nHI D M ((m:ℝ)*θ)‖/sG D ≤
    (c34/sG D)*((q/Nat.gcd m q:ℕ):ℝ)^(-(3:ℝ)/4) *
     ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((m:ℝ)*β))‖ +
    (D:ℝ)^2*(30*(M:ℝ)^((1:ℝ)/2)*(10*(K:ℝ))):=by
  intro m hm
  have n0:=mem_Icc.mp hm
  have cv : (m:ℝ)≤ 10*(K:ℝ):=by exact_mod_cast n0.2
  have h1:=nHI_mb M q m a θ β hM c5 m9 c8 s3 e4 n0.1 (cv.trans db)
  dsimp only at h1
  have f4:=dldr h1 b0.le
  have up : sG D * |sS D (q/Nat.gcd m q)| / sG D ≤
    (c34/sG D)*((q/Nat.gcd m q:ℕ):ℝ)^(-(3:ℝ)/4):=by
   have s8 : 1≤ q/Nat.gcd m q:=Q6 (Qc c5 (Qt m q)) (Qw q n0.1)
   rw [mul_div_cancel_left₀ _ b0.ne']
   by_cases b2 : Squarefree (q/Nat.gcd m q)
   ·
    have mg:=asS_le D (q/Nat.gcd m q) (by omega) b2
    have mf:=tpo_rp (q/Nat.gcd m q) s8 b2
    have c3 : (3:ℝ)^(q/Nat.gcd m q).primeFactors.card/(((q/Nat.gcd m q).totient:ℝ)*sG D) =
      ((3:ℝ)^(q/Nat.gcd m q).primeFactors.card/((q/Nat.gcd m q).totient:ℝ))/sG D:=by ring
    rw [c3] at mg
    calc |sS D (q/Nat.gcd m q)| ≤ _:=mg
      _ ≤ (c34*((q/Nat.gcd m q:ℕ):ℝ)^(-(3:ℝ)/4))/sG D:=dldr mf b0.le
      _ = (c34/sG D)*((q/Nat.gcd m q:ℕ):ℝ)^(-(3:ℝ)/4):=by ring
   ·
    rw [sS_0nsq D _ b2,abs_zero]
    exact mnn (dnn (QM Zz c34_ge_one) b0.le) (rpnn (ncnn _) _)
  have a35 : sG D*(D:ℝ)^2*(30*(M:ℝ)^((1:ℝ)/2)*(m:ℝ))/sG D ≤
    (D:ℝ)^2*(30*(M:ℝ)^((1:ℝ)/2)*(10*(K:ℝ))):=by
   rw [show sG D*(D:ℝ)^2*(30*(M:ℝ)^((1:ℝ)/2)*(m:ℝ))/sG D =
    (D:ℝ)^2*(30*(M:ℝ)^((1:ℝ)/2)*(m:ℝ)) by field_simp [b0.ne']]
   exact mlml (mlml cv (by positivity)) (Qh _)
  rw [add_div,mul_div_right_comm] at f4
  exact f4.trans (ala (mlmr up (nrmnn _)) a35)
 have y6 : ∑ _m∈Icc 1 (10*K),(D:ℝ)^2*(30*(M:ℝ)^((1:ℝ)/2)*(10*(K:ℝ))) ≤
   (M:ℝ)^((3:ℝ)/5):=by
  rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  have c28 : (3000:ℝ)≤ (M:ℝ)^((3:ℝ)/100):=by
   have j6 : ((2^16:ℕ):ℝ)^(100:ℕ)≤ (M:ℝ):=by exact_mod_cast (Qo _ _).trans hM
   have c1:=rple (by positivity) j6 (by norm_num : (0:ℝ)≤ 3/100)
   rw [← rpow_natCast,← Qb (by positivity)] at c1
   have k9 : ((2^16:ℕ):ℝ)^(1:ℝ)≤ ((2^16:ℕ):ℝ)^(((100:ℕ):ℝ)*((3:ℝ)/100)) :=
    rplex (by norm_num) (by norm_num)
   rw [rpow_one] at k9
   have : (3000:ℝ)≤ ((2^16:ℕ):ℝ):=by norm_num
   linarith
  have hK2 : (K:ℝ)^2≤ (M:ℝ)^((1:ℝ)/50):=by
   calc (K:ℝ)^2≤ ((M:ℝ)^((1:ℝ)/100))^2:=plpl a5.le d7 2
     _ = (M:ℝ)^((1:ℝ)/50):=by rw [← rpow_natCast,← Qb a1.le];norm_num
  calc ((10*K:ℕ):ℝ)*((D:ℝ)^2*(30*(M:ℝ)^((1:ℝ)/2)*(10*(K:ℝ))))
      = 3000*(K:ℝ)^2*(D:ℝ)^2*(M:ℝ)^((1:ℝ)/2):=by push_cast;ring
    _ ≤ (M:ℝ)^((3:ℝ)/100)*(M:ℝ)^((1:ℝ)/50)*(M:ℝ)^((1:ℝ)/20)*(M:ℝ)^((1:ℝ)/2) :=
        mlmr (mlm (mlm c28 hK2 (Qh _) (by positivity)) p7 (Qh _) (by positivity))
          (rpnn a1.le _)
    _ = (M:ℝ)^((3:ℝ)/5):=by rw [← Qe a1,← Qe a1,← Qe a1];congr 1;norm_num
 have j9 : ∀ x : ℝ,‖∑ n∈Icc M (2*M),eC ((n:ℝ)*x)‖≤ 2*(M:ℝ):=fun x=>by
  calc _ ≤ ∑ _n∈Icc M (2*M),‖eC ((_:ℝ)*x)‖:=Qj _ _
    _ = ((Icc M (2*M)).card:ℝ):=by simp [neC]
    _ ≤ 2*(M:ℝ):=by rw [Nat.card_Icc];exact_mod_cast (by omega : 2*M+1 - M≤ 2*M)
 have nj : ∑ m∈Icc 1 (10*K),
    ((q/Nat.gcd m q:ℕ):ℝ)^(-(3:ℝ)/4) *
     ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((m:ℝ)*β))‖ ≤
   (256*divC18)*((K:ℝ)*(M:ℝ))*(q:ℝ)^(-(5:ℝ)/8)*((r+1:ℕ):ℝ)^(-(3:ℝ)/4):=by
  by_cases tt : r=0
  ·
   rw [tt,zero_add,Nat.cast_one,Real.one_rpow,mul_one]
   have h1:=sdg_rp q (10*K) c5
   calc ∑ m∈Icc 1 (10*K),((q/Nat.gcd m q:ℕ):ℝ)^(-(3:ℝ)/4) *
           ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((m:ℝ)*β))‖
       ≤ ∑ m∈Icc 1 (10*K),((q/Nat.gcd m q:ℕ):ℝ)^(-(3:ℝ)/4)*(2*(M:ℝ)) :=
         sls λ m _↦ mlml (j9 _) (rpnn (ncnn _) _)
     _ = (2*(M:ℝ))*∑ m∈Icc 1 (10*K),((q/Nat.gcd m q:ℕ):ℝ)^(-(3:ℝ)/4):=by rw [← sum_mul,mul_comm]
     _ ≤ (2*(M:ℝ))*(divC18*((10*K:ℕ):ℝ)*(q:ℝ)^(-(5:ℝ)/8)) :=
         mlml h1 (by positivity)
     _ = (20*divC18)*((K:ℝ)*(M:ℝ))*(q:ℝ)^(-(5:ℝ)/8):=by push_cast;ring
     _ ≤ (256*divC18)*((K:ℝ)*(M:ℝ))*(q:ℝ)^(-(5:ℝ)/8):=by
         have f5 : 0≤ divC18*((K:ℝ)*(M:ℝ))*(q:ℝ)^(-(5:ℝ)/8) :=
           mnn (mnn divC18_pos.le (by positivity)) (rpnn a8.le _)
         linarith only [f5]
  ·
   have v0 : 1≤ r:=Qf tt
   have tl : ((r+1:ℕ):ℝ)/(128*(K:ℝ)*(M:ℝ))≤ |β| := by
    have hfl : (r:ℝ)≤ ((64*K*M:ℕ):ℝ) * |β| := Q3 (by positivity)
    have d67 : ((r+1:ℕ):ℝ)≤ 2*(r:ℝ):=by exact_mod_cast (by omega : r+1≤ 2*r)
    rw [div_le_iff₀ (by positivity)]
    push_cast at hfl;linarith
   have yl : 0< |β| := Qd (by positivity) tl
   have b49 : ∀ m∈Icc 1 (10*K),
     ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((m:ℝ)*β))‖ ≤
      32*(K:ℝ)^((3:ℝ)/4)*(M:ℝ)*((r+1:ℕ):ℝ)^(-(3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4):=by
    intro m hm
    have n0:=mem_Icc.mp hm
    have c9 : (0:ℝ)< m:=by exact_mod_cast n0.1
    have qw : |(m:ℝ)*β| ≤ 1/2:=by
     rw [abs_mul,Qg c9]
     have i3 : (m:ℝ)≤ (M:ℝ)^((1:ℝ)/50):=(by exact_mod_cast n0.2 : (m:ℝ)≤ 10*K).trans db
     have p2 : (1:ℝ)≤ q:=by exact_mod_cast c5
     have z2 : |β| ≤ 1/(M:ℝ)^((1:ℝ)/2):=e4.trans
      (odle (rppos a1 _) (by nlinarith only [p2,rppos a1 ((1:ℝ)/2)]))
     have h2M : (2:ℝ)*(M:ℝ)^((1:ℝ)/50)≤ (M:ℝ)^((1:ℝ)/2):=by
      have h1 : (2:ℝ)≤ (M:ℝ)^((12:ℝ)/25):=by
       have j6 : ((2^16:ℕ):ℝ)^(100:ℕ)≤ (M:ℝ):=by exact_mod_cast (Qo _ _).trans hM
       have c1:=rple (by positivity) j6 (by norm_num : (0:ℝ)≤ 12/25)
       rw [← rpow_natCast,← Qb (by positivity)] at c1
       have k9 : ((2^16:ℕ):ℝ)^(1:ℝ)≤ ((2^16:ℕ):ℝ)^(((100:ℕ):ℝ)*((12:ℝ)/25)) :=
        rplex (by norm_num) (by norm_num)
       rw [rpow_one] at k9
       have : (2:ℝ)≤ ((2^16:ℕ):ℝ):=by norm_num
       linarith
      calc (2:ℝ)*(M:ℝ)^((1:ℝ)/50)≤ (M:ℝ)^((12:ℝ)/25)*(M:ℝ)^((1:ℝ)/50) :=
            mlmr h1 (rpnn a1.le _)
        _ = (M:ℝ)^((1:ℝ)/2):=by rw [← Qe a1];congr 1;norm_num
     calc (m:ℝ) * |β| ≤ (M:ℝ)^((1:ℝ)/50)*(1/(M:ℝ)^((1:ℝ)/2)) :=
           mlm i3 z2 (ann _) (by positivity)
       _ ≤ 1/2:=by rw [mul_one_div,div_le_iff₀ (rppos a1 _)];linarith
    have m7 : dI ((m:ℝ)*β)=(m:ℝ) * |β| := by rw [dI_eqh qw,abs_mul,Qg c9]
    have hY : ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((m:ℝ)*β))‖ ≤
      64*(K:ℝ)*(M:ℝ)/((m:ℝ)*((r+1:ℕ):ℝ)):=by
     have h1:=norm_sum_Icc_eChar_le M (2*M) ((m:ℝ)*β) (by rw [m7];exact QU c9 yl)
     rw [m7] at h1
     refine h1.trans ?_
     rw [div_le_div_iff₀ (by positivity) (by positivity)]
     have h2:=mlml tl (show (0:ℝ)≤ 128*(K:ℝ)*(M:ℝ)*(m:ℝ) by positivity)
     have e1 : 128*(K:ℝ)*(M:ℝ)*(m:ℝ)*(((r+1:ℕ):ℝ)/(128*(K:ℝ)*(M:ℝ))) =
       (m:ℝ)*((r+1:ℕ):ℝ):=by field_simp
     linarith
    set X:=‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((m:ℝ)*β))‖
    have a65 : X≤ 2*(M:ℝ):=j9 _
    have c02 : X=X^((1:ℝ)/4)*X^((3:ℝ)/4):=by
     by_cases hX0 : X=0
     · simp [hX0]
     ·
      have c00 : 0< X:=Z5 (nrmnn _) (Ne.symm hX0)
      rw [← Qe c00];norm_num
    have c29 : (2:ℝ)^((1:ℝ)/4)*(64:ℝ)^((3:ℝ)/4)≤ 32:=by
     rw [show (64:ℝ)=(2:ℝ)^(6:ℕ) by norm_num,← rpow_natCast,← Qb (by norm_num),
       ← Qe (by norm_num)]
     calc (2:ℝ)^((1:ℝ)/4+((6:ℕ):ℝ)*((3:ℝ)/4))
         ≤ (2:ℝ)^(5:ℝ):=rplex (by norm_num) (by norm_num)
       _ = 32:=by norm_num
    calc X=X^((1:ℝ)/4)*X^((3:ℝ)/4):=c02
      _ ≤ (2*(M:ℝ))^((1:ℝ)/4)*(64*(K:ℝ)*(M:ℝ)/((m:ℝ)*((r+1:ℕ):ℝ)))^((3:ℝ)/4) :=
          mlm (rple (nrmnn _) a65 (by norm_num))
            (rple (nrmnn _) hY (by norm_num)) (rpnn (nrmnn _) _) (by positivity)
      _ = ((2:ℝ)^((1:ℝ)/4)*(64:ℝ)^((3:ℝ)/4)) *
            (K:ℝ)^((3:ℝ)/4)*(M:ℝ)*((r+1:ℕ):ℝ)^(-(3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4):=by
          rw [QS (by norm_num) a1.le,ZC (by positivity) (by positivity),
              QS (by positivity) a1.le,QS (by norm_num) a5.le,
              QS c9.le (by positivity),
              neg_div,Qs (by positivity),Qs c9.le]
          have fo : (M:ℝ)^((1:ℝ)/4)*(M:ℝ)^((3:ℝ)/4)=(M:ℝ):=by rw [← Qe a1];norm_num
          have d9 : ((64:ℝ)^((3:ℝ)/4)*(K:ℝ)^((3:ℝ)/4)*(M:ℝ)^((3:ℝ)/4)) /
                ((m:ℝ)^((3:ℝ)/4)*((r+1:ℕ):ℝ)^((3:ℝ)/4)) =
              (64:ℝ)^((3:ℝ)/4)*(K:ℝ)^((3:ℝ)/4)*(M:ℝ)^((3:ℝ)/4) *
                (((r+1:ℕ):ℝ)^((3:ℝ)/4))⁻¹*((m:ℝ)^((3:ℝ)/4))⁻¹:=by
            rw [div_eq_mul_inv,mul_inv];ring
          rw [d9]
          calc (2:ℝ)^((1:ℝ)/4)*(M:ℝ)^((1:ℝ)/4) *
                ((64:ℝ)^((3:ℝ)/4)*(K:ℝ)^((3:ℝ)/4)*(M:ℝ)^((3:ℝ)/4) *
                  (((r+1:ℕ):ℝ)^((3:ℝ)/4))⁻¹*((m:ℝ)^((3:ℝ)/4))⁻¹)
              = ((2:ℝ)^((1:ℝ)/4)*(64:ℝ)^((3:ℝ)/4))*(K:ℝ)^((3:ℝ)/4) *
                  ((M:ℝ)^((1:ℝ)/4)*(M:ℝ)^((3:ℝ)/4)) *
                  (((r+1:ℕ):ℝ)^((3:ℝ)/4))⁻¹*((m:ℝ)^((3:ℝ)/4))⁻¹:=by ring
            _ = _:=by rw [fo]
      _ ≤ 32*(K:ℝ)^((3:ℝ)/4)*(M:ℝ)*((r+1:ℕ):ℝ)^(-(3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4):=by
          have pw : 0≤ (K:ℝ)^((3:ℝ)/4)*(M:ℝ)*((r+1:ℕ):ℝ)^(-(3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4):=by positivity
          have h1:=mlmr c29 pw
          linarith only [h1]
   have zb : ∑ m∈Icc 1 (10*K),
      ((q/Nat.gcd m q:ℕ):ℝ)^(-(3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4) ≤
     8*divC18*(K:ℝ)^((1:ℝ)/4)*(q:ℝ)^(-(5:ℝ)/8):=by
    have c3 : ∑ m∈Icc 1 (10*K),
       ((q/Nat.gcd m q:ℕ):ℝ)^(-(3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4) =
      (q:ℝ)^(-(3:ℝ)/4)*∑ m∈Icc 1 (10*K),
       (Nat.gcd m q:ℝ)^((3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4):=by
     rw [mul_sum]
     refine scong rfl λ m hm↦ ?_
     have a3 : 0< Nat.gcd m q:=Qw q (mem_Icc.mp hm).1
     have d9 : ((q/Nat.gcd m q:ℕ):ℝ)=(q:ℝ)/(Nat.gcd m q:ℝ):=by
      rw [W1 (by exact_mod_cast a3.ne')]
      exact_mod_cast QT (Qt m q)
     rw [d9,ZC a8.le (by exact_mod_cast a3.le),div_eq_mul_inv,
       ← Qs (by exact_mod_cast a3.le),show -(-(3:ℝ)/4)=(3:ℝ)/4 by norm_num]
     ring
    rw [c3]
    have w0 : ∑ m∈Icc 1 (10*K),(Nat.gcd m q:ℝ)^((3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4) ≤
      ∑ d∈q.divisors,∑ u∈Icc 1 (10*K/d),(u:ℝ)^(-(3:ℝ)/4):=by
     have h1 : ∑ m∈Icc 1 (10*K),(Nat.gcd m q:ℝ)^((3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4) ≤
       ∑ m∈Icc 1 (10*K),∑ d∈q.divisors,
        if d ∣ m then (d:ℝ)^((3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4) else 0:=by
      refine sls λ m _↦ ?_
      have fc : Nat.gcd m q∈q.divisors:=ZY.mpr ⟨Qt m q,by omega⟩
      have de:=QV
       (f:=fun d=>if d ∣ m then (d:ℝ)^((3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4) else 0)
       (λ d _↦ by split_ifs <;> positivity) fc
      rwa [Q0 (Zo m q)] at de
     refine h1.trans ?_
     rw [sum_comm]
     refine sls λ d hd↦ ?_
     have a3 : 0< d:=Z1 hd
     have o7 : (0:ℝ)< d:=by exact_mod_cast a3
     rw [← sum_filter]
     have a2 : (Icc 1 (10*K)).filter (λ m↦ d ∣ m) ⊆
       (Icc 1 (10*K/d)).image (λ u↦ d*u):=by
      intro m hm
      have j7:=Qa.mp hm
      have n0:=mem_Icc.mp j7.1
      obtain ⟨u,hu⟩:=j7.2
      refine QE.mpr ⟨u,mem_Icc.mpr ⟨?_,?_⟩,hu.symm⟩
      ·
       by_contra h0;push Not at h0
       have cr : u=0:=by omega
       subst cr;rw [mul_zero] at hu;omega
      · exact (Wl a3).mpr (by rw [mul_comm];omega)
     calc ∑ m∈(Icc 1 (10*K)).filter (λ m↦ d ∣ m),
             (d:ℝ)^((3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4)
         ≤ ∑ m∈(Icc 1 (10*K/d)).image (λ u↦ d*u),
             (d:ℝ)^((3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4) :=
           slss a2 λ _ _ _↦ by positivity
       _ = ∑ u∈Icc 1 (10*K/d),(u:ℝ)^(-(3:ℝ)/4):=by
           rw [Zf (λ a _ b _ h↦ ZP a3 h)]
           refine scong rfl λ u hu↦ ?_
           have o9 : (0:ℝ)< u:=by exact_mod_cast (mem_Icc.mp hu).1
           rw [Nat.cast_mul,QS o7.le o9.le,← mul_assoc,
               ← Qe o7,show ((3:ℝ)/4)+(-(3:ℝ)/4)=0 by norm_num,
               Xk,one_mul]
    have za : ∑ d∈q.divisors,∑ u∈Icc 1 (10*K/d),(u:ℝ)^(-(3:ℝ)/4) ≤
      8*(K:ℝ)^((1:ℝ)/4)*(q.divisors.card:ℝ):=by
     calc _ ≤ ∑ d∈q.divisors,4*((10*K/d:ℕ):ℝ)^((1:ℝ)/4) :=
           sls λ d _↦ sI34 (10*K/d)
       _ ≤ ∑ _d∈q.divisors,8*(K:ℝ)^((1:ℝ)/4):=sls λ d _↦ by
           have x1 : ((10*K/d:ℕ):ℝ)≤ 16*(K:ℝ):=by
             have : 10*K/d≤ 16*K:=(QW (10*K) d).trans (by omega)
             exact_mod_cast this
           calc 4*((10*K/d:ℕ):ℝ)^((1:ℝ)/4)
               ≤ 4*(16*(K:ℝ))^((1:ℝ)/4) :=
                 mlml (rple (ncnn _) x1 (by norm_num)) (by norm_num)
             _ = 4*((16:ℝ)^((1:ℝ)/4)*(K:ℝ)^((1:ℝ)/4)):=by rw [QS (by norm_num) a5.le]
             _ = 8*(K:ℝ)^((1:ℝ)/4):=by
                 have h16 : (16:ℝ)^((1:ℝ)/4)=2:=by rw [show (16:ℝ)=(2:ℝ)^(4:ℕ) by norm_num,← rpow_natCast,← Qb (by norm_num)];norm_num
                 rw [h16];ring
       _ = 8*(K:ℝ)^((1:ℝ)/4)*(q.divisors.card:ℝ):=by rw [sum_const,nsmul_eq_mul,mul_comm]
    calc (q:ℝ)^(-(3:ℝ)/4)*∑ m∈Icc 1 (10*K),(Nat.gcd m q:ℝ)^((3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4)
        ≤ (q:ℝ)^(-(3:ℝ)/4)*(8*(K:ℝ)^((1:ℝ)/4)*(divC18*(q:ℝ)^((1:ℝ)/8))) :=
          mlml ((w0.trans za).trans
            (mlml (card_divisors_le_rpow q c5) (by positivity))) (rpnn a8.le _)
      _ = 8*divC18*(K:ℝ)^((1:ℝ)/4)*((q:ℝ)^(-(3:ℝ)/4)*(q:ℝ)^((1:ℝ)/8)):=by ring
      _ = 8*divC18*(K:ℝ)^((1:ℝ)/4)*(q:ℝ)^(-(5:ℝ)/8):=by rw [← Qe a8];congr 2;norm_num
   calc ∑ m∈Icc 1 (10*K),((q/Nat.gcd m q:ℕ):ℝ)^(-(3:ℝ)/4) *
           ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((m:ℝ)*β))‖
       ≤ ∑ m∈Icc 1 (10*K),((q/Nat.gcd m q:ℕ):ℝ)^(-(3:ℝ)/4) *
           (32*(K:ℝ)^((3:ℝ)/4)*(M:ℝ)*((r+1:ℕ):ℝ)^(-(3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4)) :=
         sls λ m hm↦ mlml (b49 m hm) (rpnn (ncnn _) _)
     _ = (32*(K:ℝ)^((3:ℝ)/4)*(M:ℝ)*((r+1:ℕ):ℝ)^(-(3:ℝ)/4)) *
           ∑ m∈Icc 1 (10*K),((q/Nat.gcd m q:ℕ):ℝ)^(-(3:ℝ)/4)*(m:ℝ)^(-(3:ℝ)/4):=by
         rw [mul_sum];refine scong rfl λ _ _↦ by ring
     _ ≤ (32*(K:ℝ)^((3:ℝ)/4)*(M:ℝ)*((r+1:ℕ):ℝ)^(-(3:ℝ)/4)) *
           (8*divC18*(K:ℝ)^((1:ℝ)/4)*(q:ℝ)^(-(5:ℝ)/8)) :=
         mlml zb (by positivity)
     _ = (256*divC18)*((K:ℝ)^((3:ℝ)/4)*(K:ℝ)^((1:ℝ)/4))*(M:ℝ) *
           (q:ℝ)^(-(5:ℝ)/8)*((r+1:ℕ):ℝ)^(-(3:ℝ)/4):=by ring
     _ = (256*divC18)*((K:ℝ)*(M:ℝ))*(q:ℝ)^(-(5:ℝ)/8)*((r+1:ℕ):ℝ)^(-(3:ℝ)/4):=by rw [← Qe a5,show ((3:ℝ)/4+(1:ℝ)/4)=1 by norm_num,rpow_one];ring
 have f6 : ‖∑ m∈Icc 1 (10*K),nHI D M ((m:ℝ)*θ)‖/sG D ≤
   ∑ m∈Icc 1 (10*K),‖nHI D M ((m:ℝ)*θ)‖/sG D:=by
  rw [← Wu]
  exact dldr (Qj _ _) b0.le
 refine f6.trans ((sls c0).trans ?_)
 rw [sum_add_distrib]
 refine ala ?_ y6
 have d8 : 0≤ c34/sG D:=dnn (QM Zz c34_ge_one) b0.le
 calc ∑ m∈Icc 1 (10*K),(c34/sG D)*((q/Nat.gcd m q:ℕ):ℝ)^(-(3:ℝ)/4) *
         ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((m:ℝ)*β))‖
     = (c34/sG D)*∑ m∈Icc 1 (10*K),((q/Nat.gcd m q:ℕ):ℝ)^(-(3:ℝ)/4) *
         ‖∑ n∈Icc M (2*M),eC ((n:ℝ)*((m:ℝ)*β))‖:=by
       rw [mul_sum];refine scong rfl λ _ _↦ by ring
   _ ≤ (c34/sG D)*((256*divC18)*((K:ℝ)*(M:ℝ))*(q:ℝ)^(-(5:ℝ)/8) *
         ((r+1:ℕ):ℝ)^(-(3:ℝ)/4)):=mlml nj d8
   _ = (256*c34*divC18)*((K:ℝ)*(M:ℝ)/sG D)*(q:ℝ)^(-(5:ℝ)/8) *
         ((r+1:ℕ):ℝ)^(-(3:ℝ)/4):=by ring
noncomputable def n4C:ℝ:=
 8*(1000*(320:ℝ)^4+12*(256*c34*divC18*80)^4+64)
lemma n4C_pos : 0< n4C:=by
 unfold n4C
 have hc:=QM Zz c34_ge_one
 have hd:=divC18_pos.le
 have h1 : 0≤ 12*(256*c34*divC18*80)^4:=mnn (by norm_num) (pnn (by nlinarith) 4)
 linarith
lemma fm_Fnu (K M:ℕ) (hK : 64≤ K) (hM : pM0≤ M)
  (d7 : (K:ℝ)≤ (M:ℝ)^((1:ℝ)/100)) :
  let L:=64*K*M
  let D:=sieveD M
  (1/(L:ℝ))*∑ j∈range L,
    (‖∑ m∈Icc 1 (10*K),nHI D M ((m:ℝ)*((j:ℝ)/(L:ℝ)))‖/sG D)^4 ≤
   (12*(256*c34*divC18*80)^4+64)*((K:ℝ)*(M:ℝ))^3/(log M)^4:=by
 intro L D
 have d1 : bN0≤ M:=(Qr _ _).trans hM
 have d6 : 2^80≤ M:=bN0_ge.trans d1
 have d3 : 1< M:=Qd (by norm_num : 1< 2^80) d6
 have a1 : (0:ℝ)< M:=by exact_mod_cast (by omega : 0< M)
 have e6 : (1:ℝ)≤ M:=by exact_mod_cast (by omega : 1≤ M)
 have a5 : (0:ℝ)< K:=by positivity
 have d4 : 0< L:=by dsimp only [L];exact QG (QG (by norm_num) (by omega)) (by omega)
 have g4 : (0:ℝ)< L:=by exact_mod_cast d4
 have b5 : 0< log M:=QK (by exact_mod_cast d3)
 obtain ⟨s2,_,_,k7,_⟩:=sD_bd M d6
 have b0 : 0< sG D:=sG_pos D (by omega)
 have d8 : 0≤ c34:=QM Zz c34_ge_one
 set Q₀:ℕ:= ⌊(M:ℝ)^((1:ℝ)/2)⌋₊
 have cl : 0< Q₀:=Qd XD
  (QP (show ((1:ℕ):ℝ)≤ (M:ℝ)^((1:ℝ)/2) by simp;exact ZX e6 (by norm_num)))
 have d24 : ∀ j : ℕ,∃ r : ℚ,|((j:ℝ)/(L:ℝ)) - (r:ℝ)| ≤ 1/(((Q₀:ℝ)+1)*(r.den:ℝ))∧r.den≤ Q₀ :=
  λ j↦ Zn ((j:ℝ)/(L:ℝ)) cl
 choose rj s6 gi using d24
 let key : ℕ→ℕ × ℕ × ℕ:=fun j =>
  ((rj j).den,((rj j).num % ((rj j).den:ℤ)).toNat,⌊(L:ℝ) * |((j:ℝ)/(L:ℝ)) - ((rj j):ℝ)|⌋₊)
 set C0:ℝ:= 256*c34*divC18*80
 have or : 0≤ C0:=mnn (mnn (mnn (by norm_num) d8) divC18_pos.le) (by norm_num)
 have b50 : ∀ j∈range L,
   (‖∑ m∈Icc 1 (10*K),nHI D M ((m:ℝ)*((j:ℝ)/(L:ℝ)))‖/sG D)^4 ≤
    8*(C0*((K:ℝ)*(M:ℝ)/log M))^4 *
     ((key j).1:ℝ)^(-(5:ℝ)/2)*(((key j).2.2+1:ℕ):ℝ)^(-3:ℝ) +
    8*(M:ℝ)^((12:ℝ)/5):=by
  intro j _
  set q:=(rj j).den;set a:=(rj j).num;set β:=(j:ℝ)/(L:ℝ) - (a:ℝ)/(q:ℝ)
  have c5 : 1≤ q:=(rj j).pos
  have a8 : (0:ℝ)< q:=by exact_mod_cast c5
  have dh : ((rj j):ℝ)=(a:ℝ)/(q:ℝ):=X6 (rj j)
  have e4 : |β| ≤ 1/((q:ℝ)*(M:ℝ)^((1:ℝ)/2)):=by
   have b3 : (M:ℝ)^((1:ℝ)/2)< (Q₀:ℝ)+1:=Qp _
   calc |β| = |(j:ℝ)/(L:ℝ) - ((rj j):ℝ)| := by rw [dh]
     _ ≤ 1/(((Q₀:ℝ)+1)*(q:ℝ)):=s6 j
     _ ≤ 1/((M:ℝ)^((1:ℝ)/2)*(q:ℝ)) :=
         odle (by positivity) (mlmr b3.le a8.le)
     _ = 1/((q:ℝ)*(M:ℝ)^((1:ℝ)/2)):=by ring
  have x7:=Fnu_pt K M q a ((j:ℝ)/(L:ℝ)) β hK hM d7 c5 (gi j) (rj j).reduced rfl e4
  dsimp only at x7
  have b71 : (key j).1=q:=rfl
  have b70 : (key j).2.2=⌊(L:ℝ) * |β|⌋₊:=by simp only [key,β,dh]
  have d47 : (K:ℝ)*(M:ℝ)/sG D≤ 80*((K:ℝ)*(M:ℝ)/log M):=by
   rw [show 80*((K:ℝ)*(M:ℝ)/log M)=(K:ℝ)*(M:ℝ)/(1/80*log M) by ring]
   exact dldl (by positivity) (by positivity) k7
  have c01 : ‖∑ m∈Icc 1 (10*K),nHI D M ((m:ℝ)*((j:ℝ)/(L:ℝ)))‖/sG D ≤
    (C0*((K:ℝ)*(M:ℝ)/log M))*(q:ℝ)^(-(5:ℝ)/8)*(((key j).2.2+1:ℕ):ℝ)^(-(3:ℝ)/4) +
    (M:ℝ)^((3:ℝ)/5):=by
   refine x7.trans (ala ?_ le_rfl)
   rw [b70]
   have h1:=mlml d47 (mnn (mnn (by norm_num : (0:ℝ)≤ 256) d8) divC18_pos.le)
   have h2:=mlmr
    (mlmr h1 (rpnn a8.le (-(5:ℝ)/8)))
    (rpnn (ncnn (⌊(L:ℝ) * |β|⌋₊+1)) (-(3:ℝ)/4))
   linarith only [h2,show (256*c34*divC18)*(80*((K:ℝ)*(M:ℝ)/log M))*(q:ℝ)^(-(5:ℝ)/8) *
     (((⌊(L:ℝ) * |β|⌋₊+1:ℕ):ℝ)^(-(3:ℝ)/4)) =
    (C0*((K:ℝ)*(M:ℝ)/log M))*(q:ℝ)^(-(5:ℝ)/8) *
     (((⌊(L:ℝ) * |β|⌋₊+1:ℕ):ℝ)^(-(3:ℝ)/4)) by dsimp only [C0];ring]
  set A:=(C0*((K:ℝ)*(M:ℝ)/log M))*(q:ℝ)^(-(5:ℝ)/8)*(((key j).2.2+1:ℕ):ℝ)^(-(3:ℝ)/4)
  set E:=(M:ℝ)^((3:ℝ)/5)
  have dj : (A+E)^4≤ 8*(A^4+E^4):=by
   have bn : (A+E)^2≤ 2*(A^2+E^2):=by nlinarith only [Qh (A - E)]
   have dz : (A^2+E^2)^2≤ 2*(A^4+E^4):=by nlinarith only [Qh (A^2 - E^2)]
   have n8:=plpl (Qh (A+E)) bn 2
   nlinarith only [n8,dz]
  have hA4 : A^4=(C0*((K:ℝ)*(M:ℝ)/log M))^4 *
    (q:ℝ)^(-(5:ℝ)/2)*(((key j).2.2+1:ℕ):ℝ)^(-3:ℝ):=by
   simp only [A,Z3]
   have hq4 : ((q:ℝ)^(-(5:ℝ)/8))^(4:ℕ)=(q:ℝ)^(-(5:ℝ)/2):=by rw [← rpow_natCast,← Qb a8.le];congr 1;norm_num
   have hr4 : ((((key j).2.2+1:ℕ):ℝ)^(-(3:ℝ)/4))^(4:ℕ)=(((key j).2.2+1:ℕ):ℝ)^(-3:ℝ):=by rw [← rpow_natCast,← Qb (ncnn _)];congr 1;norm_num
   rw [hq4,hr4]
  have hE4 : E^4=(M:ℝ)^((12:ℝ)/5):=by simp only [E];rw [← rpow_natCast,← Qb a1.le];congr 1;norm_num
  have rn:=(plpl (dnn (nrmnn _) b0.le) c01 4).trans dj
  rw [hA4,hE4] at rn;rw [b71];linarith only [rn]
 let T_keys : Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 Q₀).biUnion λ q↦ (range q).biUnion λ a' ↦
   (range L).image λ rk↦ (q,a',rk)
 have b63 : ∀ j∈range L,key j∈T_keys:=by
  intro j _
  simp only [T_keys,mem_biUnion,mem_Icc,mem_range,mem_image,key]
  refine ⟨(rj j).den,⟨(rj j).pos,gi j⟩,((rj j).num % ((rj j).den:ℤ)).toNat,?_,
   ⌊(L:ℝ) * |((j:ℝ)/(L:ℝ)) - ((rj j):ℝ)|⌋₊,?_,rfl⟩
  ·
   have h1:=QH (rj j).num (show ((rj j).den:ℤ)≠0 by exact_mod_cast (rj j).pos.ne')
   have h2:=ZL (rj j).num (show (0:ℤ)< ((rj j).den:ℤ) by exact_mod_cast (rj j).pos)
   omega
  ·
   have b3 : |((j:ℝ)/(L:ℝ)) - ((rj j):ℝ)| < 1:=by
    have h1:=s6 j
    have hQ1 : (2:ℝ)≤ (Q₀:ℝ)+1:=by exact_mod_cast (by omega : 2≤ Q₀+1)
    have p2 : (1:ℝ)≤ ((rj j).den:ℝ):=by exact_mod_cast (rj j).pos
    have fb : (2:ℝ)≤ ((Q₀:ℝ)+1)*((rj j).den:ℝ):=by nlinarith only [hQ1,p2]
    have b4 : 1/(((Q₀:ℝ)+1)*((rj j).den:ℝ))≤ 1/2:=odle (by norm_num) fb
    linarith only [h1,b4]
   exact (Nat.floor_lt (mnn g4.le (ann _))).mpr
    (by simpa only [mul_one] using Xf b3 g4)
 have rz : ∀ t∈T_keys,((range L).filter (λ j↦ key j=t)).card≤ 12:=by
  intro ⟨q,a',rk⟩ _
  let x0:ℝ:= (L:ℝ)*(a':ℝ)/(q:ℝ)
  let pts : Finset ℝ:={x0+(rk:ℝ),x0 - (rk:ℝ) - 1,x0+(L:ℝ)+(rk:ℝ),
   x0+(L:ℝ) - (rk:ℝ) - 1,x0 - (L:ℝ)+(rk:ℝ),x0 - (L:ℝ) - (rk:ℝ) - 1}
  let cand : Finset ℕ:=pts.biUnion λ y↦ {⌊y⌋.toNat,⌊y⌋.toNat+1}
  have kl : cand.card≤ 12:=by
   calc cand.card≤ ∑ _y∈pts,2:=card_biUnion_le.trans (sls λ _ _↦ card_le_two)
     _ = pts.card*2:=by rw [sum_const,smul_eq_mul]
     _ ≤ 6*2:=Qm 2 (by
         exact Xd _ _ |>.trans (Q7
           (Xd _ _ |>.trans (Q7
             (Xd _ _ |>.trans (Q7
               (Xd _ _ |>.trans (Q7
                 (Xd _ _ |>.trans (Q7 (by simp) 1)) 1)) 1)) 1)) 1))
     _ = 12:=by norm_num
  refine (Qu ?_).trans kl
  intro j hj
  have x8:=Qa.mp hj
  have hjL:=QD.mp x8.1
  have ew:=x8.2
  have w5 : (rj j).den=q:=congrArg Prod.fst ew
  have ax : ((rj j).num % ((rj j).den:ℤ)).toNat=a':=congrArg (λ p↦ p.2.1) ew
  have mi : ⌊(L:ℝ) * |((j:ℝ)/(L:ℝ)) - ((rj j):ℝ)|⌋₊=rk:=congrArg (λ p↦ p.2.2) ew
  have a8 : 0< q:=by rw [← w5];exact (rj j).pos
  have gm : (0:ℝ)< q:=by exact_mod_cast a8
  set a:=(rj j).num
  set β:=(j:ℝ)/(L:ℝ) - ((rj j):ℝ)
  have tk : |β| < 1/2:=by
   have h1:=s6 j
   have hQ2 : (3:ℝ)≤ (Q₀:ℝ)+1:=by
    have h4M : 4≤ M:=QM (by norm_num : 4≤ 2^80) d6
    have h2 : (2:ℝ)≤ (M:ℝ)^((1:ℝ)/2):=by
     have:=rple (by norm_num) (show (4:ℝ)≤ M by exact_mod_cast h4M) (by norm_num : (0:ℝ)≤ 1/2)
     rwa [← sqrt_eq_rpow,show sqrt 4=2 by norm_num] at this
    have f19 : 2≤ Q₀:=QP (show ((2:ℕ):ℝ)≤ (M:ℝ)^((1:ℝ)/2) by simpa using h2)
    exact_mod_cast (by omega : 3≤ Q₀+1)
   have p2 : (1:ℝ)≤ ((rj j).den:ℝ):=by exact_mod_cast (rj j).pos
   have fb : (3:ℝ)≤ ((Q₀:ℝ)+1)*((rj j).den:ℝ):=by nlinarith only [hQ2,p2]
   have b4 : 1/(((Q₀:ℝ)+1)*((rj j).den:ℝ))≤ 1/3:=odle (by norm_num) fb
   linarith only [h1,b4]
  set t:ℤ:= a/(q:ℤ)
  have t8 : a=(q:ℤ)*t+(a':ℤ):=by
   have f5:=QH a (show (q:ℤ)≠0 by exact_mod_cast a8.ne')
   have h1:=Zg a (q:ℤ)
   have h2 : (a':ℤ)=a % (q:ℤ):=by rw [← ax,w5];exact Int.toNat_of_nonneg f5
   linarith only [h1,h2]
  have c2 : (j:ℝ)=x0+(t:ℝ)*(L:ℝ)+(L:ℝ)*β:=by
   have zs : ((rj j):ℝ)=(a:ℝ)/(q:ℝ):=by rw [X6,w5]
   have haR : (a:ℝ)=(q:ℝ)*(t:ℝ)+(a':ℝ):=by exact_mod_cast t8
   simp only [β,zs,x0];rw [haR];field_simp;ring
  have fk : (a':ℝ)< (q:ℝ):=by
   have h1:=ZL a (show (0:ℤ)< (q:ℤ) by exact_mod_cast a8)
   have f5:=QH a (show (q:ℤ)≠0 by exact_mod_cast a8.ne')
   have : a'< q:=by rw [← ax,w5];omega
   exact_mod_cast this
  have ma : 0≤ x0∧x0< (L:ℝ):=by
   refine ⟨dnn (mnn g4.le (ncnn _)) gm.le,?_⟩
   simp only [x0];rw [div_lt_iff₀ gm];nlinarith only [g4,fk]
  have a22 : (j:ℝ)< (L:ℝ):=by exact_mod_cast hjL
  have dw : t=0∨t=1∨t=-1:=by
   have rf : |(t:ℝ)| < 2:=by
    rw [Xg]
    have z2:=(Xg.mp tk).1;have hβ2:=(Xg.mp tk).2
    have hj0 : (0:ℝ)≤ j:=ncnn j
    constructor <;> nlinarith only [c2,ma.1,ma.2,a22,hj0,z2,hβ2,g4]
   have htZ : |t| < 2:=by exact_mod_cast rf
   rcases Xg.mp htZ with ⟨h1,h2⟩
   omega
  have n5 : (rk:ℝ)≤ (L:ℝ) * |β| := by rw [← mi];exact Q3 (mnn g4.le (ann _))
  have n6 : (L:ℝ) * |β| < (rk:ℝ)+1:=by rw [← mi];exact Qp _
  have o6 : ∀ y∈pts,y≤ (j:ℝ)→(j:ℝ)≤ y+1→j∈cand:=fun y hy u3 u4=>by
   refine mem_biUnion.mpr ⟨y,hy,?_⟩
   simp only [mem_insert,Qv]
   have a29 : (⌊y⌋:ℝ)≤ y:=Int.floor_le y
   have a15 : y< (⌊y⌋:ℝ)+1:=Int.lt_floor_add_one y
   have d18 : ⌊y⌋≤ (j:ℤ):=by exact_mod_cast (a29.trans u3)
   have c48 : (j:ℤ)< ⌊y⌋+2:=by exact_mod_cast (show (j:ℝ)< (⌊y⌋:ℝ)+2 by linarith only [a15,u4])
   omega
  by_cases iw : 0≤ β
  ·
   rw [Qk iw] at n5 n6
   rcases dw with ht | ht | ht
   · rw [ht] at c2;exact o6 (x0+rk) (by simp [pts]) (by push_cast at c2;linarith only [c2,n5]) (by push_cast at c2;linarith only [c2,n6])
   · rw [ht] at c2;exact o6 (x0+L+rk) (by simp [pts]) (by push_cast at c2;linarith only [c2,n5]) (by push_cast at c2;linarith only [c2,n6])
   · rw [ht] at c2;exact o6 (x0 - L+rk) (by simp [pts]) (by push_cast at c2;linarith only [c2,n5]) (by push_cast at c2;linarith only [c2,n6])
  ·
   push Not at iw
   rw [XL iw] at n5 n6
   rcases dw with ht | ht | ht
   · rw [ht] at c2;exact o6 (x0 - rk - 1) (by simp [pts]) (by push_cast at c2;linarith only [c2,n6]) (by push_cast at c2;linarith only [c2,n5])
   · rw [ht] at c2;exact o6 (x0+L - rk - 1) (by simp [pts]) (by push_cast at c2;linarith only [c2,n6]) (by push_cast at c2;linarith only [c2,n5])
   · rw [ht] at c2;exact o6 (x0 - L - rk - 1) (by simp [pts]) (by push_cast at c2;linarith only [c2,n6]) (by push_cast at c2;linarith only [c2,n5])
 have me:=sls b50
 rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at me
 have jr : ∑ j∈range L,
    8*(C0*((K:ℝ)*(M:ℝ)/log M))^4 *
     ((key j).1:ℝ)^(-(5:ℝ)/2)*(((key j).2.2+1:ℕ):ℝ)^(-3:ℝ) ≤
   768*(C0*((K:ℝ)*(M:ℝ)/log M))^4:=by
  rw [← Q1 b63]
  have uw : ∀ t∈T_keys,
    ∑ j∈(range L).filter (λ j↦ key j=t),
     8*(C0*((K:ℝ)*(M:ℝ)/log M))^4 *
      ((key j).1:ℝ)^(-(5:ℝ)/2)*(((key j).2.2+1:ℕ):ℝ)^(-3:ℝ) ≤
    96*(C0*((K:ℝ)*(M:ℝ)/log M))^4 *
     (t.1:ℝ)^(-(5:ℝ)/2)*((t.2.2+1:ℕ):ℝ)^(-3:ℝ):=by
   intro t ht
   have ff : ∑ j∈(range L).filter (λ j↦ key j=t),
      8*(C0*((K:ℝ)*(M:ℝ)/log M))^4 *
       ((key j).1:ℝ)^(-(5:ℝ)/2)*(((key j).2.2+1:ℕ):ℝ)^(-3:ℝ) =
     ((((range L).filter (λ j↦ key j=t)).card:ℝ)) *
      (8*(C0*((K:ℝ)*(M:ℝ)/log M))^4 *
       (t.1:ℝ)^(-(5:ℝ)/2)*((t.2.2+1:ℕ):ℝ)^(-3:ℝ)):=by
    rw [scong rfl λ j hj↦ by rw [(Qa.mp hj).2],sum_const,nsmul_eq_mul]
   rw [ff]
   have f5 : 0≤ 8*(C0*((K:ℝ)*(M:ℝ)/log M))^4 *
     (t.1:ℝ)^(-(5:ℝ)/2)*((t.2.2+1:ℕ):ℝ)^(-3:ℝ) :=
    mnn (mnn (mnn (by norm_num) (pnn (mnn or (by positivity)) 4))
     (rpnn (ncnn _) _)) (rpnn (ncnn _) _)
   calc _ ≤ 12*(8*(C0*((K:ℝ)*(M:ℝ)/log M))^4 *
           (t.1:ℝ)^(-(5:ℝ)/2)*((t.2.2+1:ℕ):ℝ)^(-3:ℝ)) :=
         mlmr (by exact_mod_cast rz t ht) f5
     _ = _:=by ring
  refine (sls uw).trans ?_
  have kn : ∀ {α β : Type} [DecidableEq β] (S : Finset α) (f : α→Finset β) (g : β→ℝ),
    (∀ b,0≤ g b)→∑ b∈S.biUnion f,g b≤ ∑ a∈S,∑ b∈f a,g b:=by
   intro α β _ S f g hg
   induction S using Finset.induction_on with
   | empty=>simp
   | @insert a s ha ih =>
    rw [Finset.biUnion_insert,Q4 ha]
    have hu:=Wm (s₁:=f a) (s₂:=s.biUnion f) (f:=g)
    have hi : 0≤ ∑ b∈f a ∩ s.biUnion f,g b:=snn λ b _↦ hg b
    linarith
  have ze : ∑ t∈T_keys,(t.1:ℝ)^(-(5:ℝ)/2)*((t.2.2+1:ℕ):ℝ)^(-3:ℝ)≤ 8:=by
   have h1:=kn (Icc 1 Q₀)
    (λ q : ℕ↦ (range q).biUnion λ a' : ℕ↦ (range L).image λ rk : ℕ↦ (q,a',rk))
    (λ t : ℕ × ℕ × ℕ↦ (t.1:ℝ)^(-(5:ℝ)/2)*((t.2.2+1:ℕ):ℝ)^(-3:ℝ)) (λ _↦ by positivity)
   refine h1.trans ?_
   have h2 : ∑ q∈Icc 1 Q₀,∑ t∈(range q).biUnion (λ a' : ℕ↦ (range L).image λ rk : ℕ↦ (q,a',rk)),
      (t.1:ℝ)^(-(5:ℝ)/2)*((t.2.2+1:ℕ):ℝ)^(-3:ℝ) ≤
     (∑ q∈Icc 1 Q₀,(q:ℝ)^(-(3:ℝ)/2)) *
     (∑ rk∈range L,((rk+1:ℕ):ℝ)^(-3:ℝ)):=by
    rw [sum_mul]
    refine sls λ q hq↦ ?_
    have a8 : (0:ℝ)< q:=by exact_mod_cast (mem_Icc.mp hq).1
    have e2:=kn (range q) (λ a' : ℕ↦ (range L).image λ rk : ℕ↦ (q,a',rk))
     (λ t : ℕ × ℕ × ℕ↦ (t.1:ℝ)^(-(5:ℝ)/2)*((t.2.2+1:ℕ):ℝ)^(-3:ℝ)) (λ _↦ by positivity)
    refine e2.trans ?_
    have him : ∀ a'∈range q,
      ∑ t∈(range L).image (λ rk↦ (q,a',rk)),
       (t.1:ℝ)^(-(5:ℝ)/2)*((t.2.2+1:ℕ):ℝ)^(-3:ℝ) =
      (q:ℝ)^(-(5:ℝ)/2)*∑ rk∈range L,((rk+1:ℕ):ℝ)^(-3:ℝ):=fun a' _=>by
     rw [Zf (λ x _ y _ h↦ by injection h with _ h2;injection h2),mul_sum]
    rw [scong rfl him,sum_const,card_range,nsmul_eq_mul,← mul_assoc]
    have b43 : (q:ℝ)*(q:ℝ)^(-(5:ℝ)/2)=(q:ℝ)^(-(3:ℝ)/2):=by nth_rw 1 [← rpow_one (q:ℝ)];rw [← Qe a8];congr 1;norm_num
    rw [b43]
   have vf : ∑ rk∈range L,((rk+1:ℕ):ℝ)^(-3:ℝ)≤ 2:=by
    have c3 : ∑ rk∈range L,((rk+1:ℕ):ℝ)^(-3:ℝ) =
      ∑ k∈Icc 1 L,(k:ℝ)^(-3:ℝ):=by
     refine XP (λ rk _↦ rk+1) (λ rk hrk↦ mem_Icc.mpr ⟨by omega,by have:=QD.mp hrk;omega⟩)
      (λ _ _ _ _ h↦ by omega) (λ k hk↦ ⟨k - 1,QD.mpr (by have:=mem_Icc.mp hk;omega),by have:=(mem_Icc.mp hk).1;omega⟩)
      (λ _ _↦ rfl)
    rw [c3]
    have hI1 : Icc 1 L=insert 1 (Icc 2 L):=by ext k;simp only [mem_Icc,mem_insert];omega
    rw [hI1,Q4 (by simp)]
    have al : ∑ k∈Icc 2 L,(k:ℝ)^(-3:ℝ)≤ ∑ k∈Icc 2 L,(1:ℝ)/((k:ℝ)^2) :=
     sls λ k hk↦ by
      have r4 : (1:ℝ)≤ k:=by exact_mod_cast (by have:=(mem_Icc.mp hk).1;omega : 1≤ k)
      calc (k:ℝ)^(-3:ℝ)≤ (k:ℝ)^(-2:ℝ):=rplex r4 (by norm_num)
        _ = 1/((k:ℝ)^2):=by rw [Qs (by linarith),rpow_two,one_div]
    have h2L:=sI2 L
    have h1 : ((1:ℕ):ℝ)^(-3:ℝ)=1:=by norm_num
    linarith only [al,h2L,h1]
   refine h2.trans ?_
   calc _ ≤ 3*2:=mlm (sI32 Q₀) vf
         (snn λ _ _↦ rpnn (ncnn _) _) (by norm_num)
     _ ≤ 8:=by norm_num
  have wu : ∑ t∈T_keys,96*(C0*((K:ℝ)*(M:ℝ)/log M))^4 *
     (t.1:ℝ)^(-(5:ℝ)/2)*((t.2.2+1:ℕ):ℝ)^(-3:ℝ) =
    96*(C0*((K:ℝ)*(M:ℝ)/log M))^4 *
     ∑ t∈T_keys,(t.1:ℝ)^(-(5:ℝ)/2)*((t.2.2+1:ℕ):ℝ)^(-3:ℝ):=by
   rw [mul_sum];refine scong rfl λ _ _↦ by ring
  rw [wu]
  calc _ ≤ 96*(C0*((K:ℝ)*(M:ℝ)/log M))^4*8 :=
        mlml ze (mnn (by norm_num) (pnn (mnn or (by positivity)) 4))
    _ = 768*(C0*((K:ℝ)*(M:ℝ)/log M))^4:=by ring
 have a37 : 8*(M:ℝ)^((12:ℝ)/5)≤ 64*((K:ℝ)*(M:ℝ))^3/(log M)^4:=by
  have ai : (log M)^4≤ (M:ℝ)^((3:ℝ)/5):=by
   have hl:=rlog_rp e6 (by norm_num : (0:ℝ)< 1/20)
   have h16 : (160000:ℝ)≤ (M:ℝ)^((2:ℝ)/5):=by
    have j6 : ((2^16:ℕ):ℝ)^(100:ℕ)≤ (M:ℝ):=by exact_mod_cast (Qo _ _).trans hM
    have c1:=rple (by positivity) j6 (by norm_num : (0:ℝ)≤ 2/5)
    rw [← rpow_natCast,← Qb (by positivity)] at c1
    have k9 : ((2^16:ℕ):ℝ)^(2:ℝ)≤ ((2^16:ℕ):ℝ)^(((100:ℕ):ℝ)*((2:ℝ)/5)) :=
     rplex (by norm_num) (by norm_num)
    have : (160000:ℝ)≤ ((2^16:ℕ):ℝ)^(2:ℝ):=by norm_num
    linarith
   calc (log M)^4≤ ((M:ℝ)^((1:ℝ)/20)/(1/20))^4:=plpl b5.le hl 4
     _ = 160000*((M:ℝ)^((1:ℝ)/20))^(4:ℕ):=by ring
     _ = 160000*(M:ℝ)^((1:ℝ)/5):=by congr 1;rw [← rpow_natCast,← Qb a1.le];norm_num
     _ ≤ (M:ℝ)^((2:ℝ)/5)*(M:ℝ)^((1:ℝ)/5):=mlmr h16 (rpnn a1.le _)
     _ = (M:ℝ)^((3:ℝ)/5):=by rw [← Qe a1];congr 1;norm_num
  rw [le_div_iff₀ (Z2 b5 4)]
  have hK3 : (1:ℝ)≤ (K:ℝ)^3:=one_le_pow₀ (by exact_mod_cast (by omega : 1≤ K))
  calc 8*(M:ℝ)^((12:ℝ)/5)*(log M)^4
      ≤ 8*(M:ℝ)^((12:ℝ)/5)*(M:ℝ)^((3:ℝ)/5):=mlml ai (by positivity)
    _ = 8*(M:ℝ)^3:=by rw [mul_assoc,← Qe a1];norm_num
    _ ≤ 64*((K:ℝ)^3*(M:ℝ)^3):=by nlinarith only [hK3,pnn a1.le 3]
    _ = 64*((K:ℝ)*(M:ℝ))^3:=by ring
 calc (1/(L:ℝ))*∑ j∈range L,
         (‖∑ m∈Icc 1 (10*K),nHI D M ((m:ℝ)*((j:ℝ)/(L:ℝ)))‖/sG D)^4
     ≤ (1/(L:ℝ))*(768*(C0*((K:ℝ)*(M:ℝ)/log M))^4+(L:ℝ)*(8*(M:ℝ)^((12:ℝ)/5))) :=
       mlml (me.trans (ala jr le_rfl)) (by positivity)
   _ = 12*C0^4*((K:ℝ)*(M:ℝ))^3/(log M)^4+8*(M:ℝ)^((12:ℝ)/5):=by
       have ul : (L:ℝ)=64*(K:ℝ)*(M:ℝ):=by simp only [L];push_cast;ring
       rw [mul_add,← mul_assoc (1/(L:ℝ)) (L:ℝ),Zc g4.ne',one_mul,ul]
       field_simp;ring
   _ ≤ 12*C0^4*((K:ℝ)*(M:ℝ))^3/(log M)^4+64*((K:ℝ)*(M:ℝ))^3/(log M)^4 :=
       ala le_rfl a37
   _ = (12*(256*c34*divC18*80)^4+64)*((K:ℝ)*(M:ℝ))^3/(log M)^4:=by simp only [C0];ring
lemma fm_Dt (K M:ℕ) (hK : 64≤ K) (hM : pM0≤ M)
  (d7 : (K:ℝ)≤ (M:ℝ)^((1:ℝ)/100))
  (P : Finset ℕ) (hP : P⊆(Icc M (2*M)).filter Nat.Prime) :
  (1/((64*K*M:ℕ):ℝ))*∑ j∈range (64*K*M),
    ‖D_trig K M P ((j:ℝ)/((64*K*M:ℕ):ℝ))‖^4 ≤
   n4C*((K:ℝ)*(M:ℝ))^3/(log M)^4:=by
 set L:=64*K*M
 have d1 : bN0≤ M:=(Qr _ _).trans hM
 have d6 : 2^80≤ M:=bN0_ge.trans d1
 have d3 : 1< M:=Qd (by norm_num : 1< 2^80) d6
 have a1 : (0:ℝ)< M:=by exact_mod_cast (by omega : 0< M)
 have e6 : (1:ℝ)≤ M:=by exact_mod_cast (by omega : 1≤ M)
 have a5 : (0:ℝ)< K:=by positivity
 have d4 : 0< L:=by positivity
 have g4 : (0:ℝ)< L:=by exact_mod_cast d4
 have b5 : 0< log M:=QK (by exact_mod_cast d3)
 set D:=sieveD M
 obtain ⟨s2,e0,_,k7,_⟩:=sD_bd M d6
 have b0 : 0< sG D:=sG_pos D (by omega)
 have j8 : D< M:=by
  have : (D:ℝ)< M:=calc (D:ℝ)≤ (M:ℝ)^((1:ℝ)/40):=e0
   _ < (M:ℝ)^(1:ℝ):=Qn (by exact_mod_cast d3) (by norm_num)
   _ = M:=rpow_one _
  exact_mod_cast this
 have n2 : P⊆Icc M (2*M):=fun p hp=>(Qa.mp (hP hp)).1
 have x3 : (P.card:ℝ)≤ 320*((M:ℝ)/log M):=by
  have u9 : ∀ p∈P,∀ r∈p.primeFactors,D< r:=fun p hp r hr=>by
   have a7:=Qa.mp (hP hp)
   rw [a7.2.primeFactors] at hr;rw [Qv.mp hr]
   exact Qd j8 (mem_Icc.mp a7.1).1
  have og:=csG_le M d1 P n2 u9
  have h1:=(mlml k7 (ncnn P.card)).trans og
  rw [show 320*((M:ℝ)/log M)=(320*(M:ℝ))/log M by ring,le_div_iff₀ b5]
  linarith
 let of : ℕ→ℝ:=fun s=>∑ p∈P,(if p ∣ s then (1:ℝ) else 0)*Wp K p s
 let m_c : ℕ→ℝ:=fun s=>∑ p∈P,(1/(p:ℝ))*Wp K p s
 let H_t : ℝ→ℂ:=fun θ=>∑ s∈Icc 1 (10*K*M),(of s:ℂ)*eC ((s:ℝ)*θ)
 let M_a : ℝ→ℂ:=fun θ=>∑ s∈Icc 1 (10*K*M),(m_c s:ℂ)*eC ((s:ℝ)*θ)
 have pq : ∀ θ : ℝ,‖D_trig K M P θ‖^4≤ 8*(‖H_t θ‖^4+‖M_a θ‖^4):=fun θ=>by
  have b9 : D_trig K M P θ=H_t θ - M_a θ:=by
   unfold D_trig
   simp only [H_t,M_a,← Q9]
   refine scong rfl λ s _↦ ?_
   rw [← sub_mul,← ofReal_sub]
   congr 2;simp only [of,m_c,← Q9]
   refine scong rfl λ _ _↦ by ring
  rw [b9]
  have h1 : ‖H_t θ - M_a θ‖≤ ‖H_t θ‖+‖M_a θ‖:=XB _ _
  have c1 : ‖H_t θ - M_a θ‖^4≤ (‖H_t θ‖+‖M_a θ‖)^4:=plpl (nrmnn _) h1 4
  have ha:=nrmnn (H_t θ);have hb:=nrmnn (M_a θ)
  have h8 : (‖H_t θ‖+‖M_a θ‖)^4≤ 8*(‖H_t θ‖^4+‖M_a θ‖^4):=by
   have bn : (‖H_t θ‖+‖M_a θ‖)^2≤ 2*(‖H_t θ‖^2+‖M_a θ‖^2):=by nlinarith [Qh (‖H_t θ‖ - ‖M_a θ‖)]
   have dz : (‖H_t θ‖^2+‖M_a θ‖^2)^2≤ 2*(‖H_t θ‖^4+‖M_a θ‖^4):=by nlinarith [Qh (‖H_t θ‖^2 - ‖M_a θ‖^2)]
   nlinarith [plpl (by positivity) bn 2]
  exact c1.trans h8
 have a82 : (1/(L:ℝ))*∑ j∈range L,‖M_a ((j:ℝ)/(L:ℝ))‖^4 ≤
   1000*(320:ℝ)^4*((K:ℝ)*(M:ℝ))^3/(log M)^4:=by
  rw [p4_eq L (10*K*M) d4 (by dsimp only [L];nlinarith) m_c]
  have ah : ∀ s,m_c s≤ 320/log M:=fun s=>by
   have h1 : m_c s≤ (P.card:ℝ)/(M:ℝ):=by
    calc m_c s≤ ∑ _p∈P,(1/(M:ℝ)):=sls λ p hp↦ by
          have o4 : 1≤ p:=by have:=(mem_Icc.mp (n2 hp)).1;omega
          have hpM : (M:ℝ)≤ p:=by exact_mod_cast (mem_Icc.mp (n2 hp)).1
          calc (1/(p:ℝ))*Wp K p s≤ (1/(p:ℝ))*1:=mlml (Wp_le_one K p s hK o4) (by positivity)
            _ = 1/(p:ℝ):=mul_one _
            _ ≤ 1/(M:ℝ):=odle a1 hpM
      _ = (P.card:ℝ)/(M:ℝ):=by rw [sum_const,nsmul_eq_mul];ring
   refine h1.trans ?_
   rw [div_le_div_iff₀ a1 b5]
   have:=(le_div_iff₀ b5).mp (show (P.card:ℝ)≤ (320*(M:ℝ))/log M by linarith [show 320*((M:ℝ)/log M)=(320*(M:ℝ))/log M by ring])
   linarith
  have et : ∀ s,0≤ m_c s:=fun s=>snn λ p _↦ mnn (by positivity) (Wp_nonneg K p s)
  have e2 : ∀ s₁∈Icc 1 (10*K*M),∀ s₂∈Icc 1 (10*K*M),
    ∀ s₃∈Icc 1 (10*K*M),
    ∑ s₄∈Icc 1 (10*K*M),(if s₁+s₂=s₃+s₄ then m_c s₁*m_c s₂*m_c s₃*m_c s₄ else 0) ≤
    (320/log M)^4:=by
   intro s₁ _ s₂ _ s₃ _
   by_cases c4 : s₃≤ s₁+s₂∧s₁+s₂ - s₃∈Icc 1 (10*K*M)
   ·
    rw [Zp (s₁+s₂ - s₃)]
    ·
     rw [Q0 (by omega)]
     have h4:=plpl (by positivity) (ZH (320/log M)) 4
     have i2 : m_c s₁*m_c s₂*m_c s₃*m_c (s₁+s₂ - s₃) ≤
         (320/log M)*(320/log M)*(320/log M)*(320/log M) :=
       mlm (mlm (mlm (ah s₁) (ah s₂) (et s₂) (by positivity))
         (ah s₃) (et s₃) (by positivity)) (ah _) (et _) (by positivity)
     linarith [show (320/log M)^4=(320/log M)*(320/log M)*(320/log M)*(320/log M) by ring]
    · intro s₄ _ a6;exact Qq (by omega)
    · intro c6;exact absurd c4.2 c6
   ·
    rw [Qz λ s₄ md↦ Qq λ b9↦ c4 ⟨by omega,by rwa [show s₁+s₂ - s₃=s₄ by omega]⟩]
    positivity
  calc ∑ s₁∈Icc 1 (10*K*M),∑ s₂∈Icc 1 (10*K*M),∑ s₃∈Icc 1 (10*K*M),
          ∑ s₄∈Icc 1 (10*K*M),(if s₁+s₂=s₃+s₄ then m_c s₁*m_c s₂*m_c s₃*m_c s₄ else 0)
      ≤ ∑ _s₁∈Icc 1 (10*K*M),∑ _s₂∈Icc 1 (10*K*M),∑ _s₃∈Icc 1 (10*K*M),
          (320/log M)^4 :=
        sls λ s₁ p0↦ sls λ s₂ p9↦ sls λ s₃ ct↦ e2 s₁ p0 s₂ p9 s₃ ct
    _ = ((10*K*M:ℕ):ℝ)^3*(320/log M)^4:=by simp only [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul];ring
    _ = 1000*(320:ℝ)^4*((K:ℝ)*(M:ℝ))^3/(log M)^4:=by push_cast;ring
 let b_c : ℕ→ℝ:=fun s =>
  (1/sG D)*∑ m∈Icc 1 (10*K),∑ n∈Icc M (2*M),
   if m*n=s then sN D n else 0
 let n1 : ℕ→ℝ:=fun s=>if s≤ 10*K*M then of s else 0
 have a85 : ∀ θ : ℝ,H_t θ=∑ s∈Icc 1 (20*K*M),(n1 s:ℂ)*eC ((s:ℝ)*θ):=fun θ=>by
  simp only [H_t]
  have a57 : ∑ s∈Icc 1 (10*K*M),(of s:ℂ)*eC ((s:ℝ)*θ) =
    ∑ s∈Icc 1 (10*K*M),(n1 s:ℂ)*eC ((s:ℝ)*θ) :=
   scong rfl λ s hs↦ by simp [n1,(mem_Icc.mp hs).2]
  rw [a57]
  refine XH (λ s hs↦ mem_Icc.mpr ⟨(mem_Icc.mp hs).1,by have:=(mem_Icc.mp hs).2;nlinarith⟩) ?_
  intro s hs c6
  have r5 : ¬ s≤ 10*K*M:=fun b4=>c6 (mem_Icc.mpr ⟨(mem_Icc.mp hs).1,b4⟩)
  simp [n1,Qq r5]
 have yg : ∀ θ : ℝ,
   ∑ s∈Icc 1 (20*K*M),(b_c s:ℂ)*eC ((s:ℝ)*θ) =
   (1/(sG D:ℂ))*∑ m∈Icc 1 (10*K),nHI D M ((m:ℝ)*θ):=fun θ=>by
  have xh : ∀ s∈Icc 1 (20*K*M),
    (b_c s:ℂ)*eC ((s:ℝ)*θ) =
    (1/(sG D:ℂ)) *
     ((∑ m∈Icc 1 (10*K),∑ n∈Icc M (2*M),
       ((if m*n=s then sN D n else 0:ℝ):ℂ))*eC ((s:ℝ)*θ)):=fun s _=>by
   simp only [b_c,ofReal_mul,ofReal_div,ofReal_one,ofReal_sum,mul_assoc]
  rw [scong rfl xh,← mul_sum]
  congr 1
  simp_rw [sum_mul]
  rw [sum_comm]
  refine scong rfl λ m hm↦ ?_
  rw [sum_comm]
  unfold nHI
  refine scong rfl λ n hn↦ ?_
  have n0:=mem_Icc.mp hm;have f02:=mem_Icc.mp hn
  have c4 : m*n∈Icc 1 (20*K*M):=mem_Icc.mpr ⟨QG n0.1 (by omega),by nlinarith⟩
  rw [Zp (m*n)]
  · rw [Q0 rfl];congr 1;push_cast;ring
  · intro s _ a6;rw [Qq (Ne.symm a6),ofReal_zero,zero_mul]
  · intro c6;exact absurd c4 c6
 have a64 : ∀ s∈Icc 1 (20*K*M),n1 s≤ b_c s:=fun s hs=>by
  by_cases zn : s≤ 10*K*M
  ·
   simp only [n1,Q0 zn,of,b_c]
   rw [mul_sum]
   have h1 : ∑ p∈P,(if p ∣ s then (1:ℝ) else 0)*Wp K p s ≤
     ∑ p∈P,if p ∣ s then (1:ℝ) else 0:=sls λ p hp↦ by
    split_ifs
    ·
     have o4 : 1≤ p:=by have:=(mem_Icc.mp (n2 hp)).1;omega
     linarith [Wp_le_one K p s hK o4]
    · simp
   refine h1.trans ?_
   rw [← sum_filter]
   have zg : P.filter (λ p↦ p ∣ s)⊆Icc M (2*M):=fun p hp=>n2 (Qa.mp hp).1
   calc ∑ _p∈P.filter (λ p↦ p ∣ s),(1:ℝ)
       ≤ ∑ p∈P.filter (λ p↦ p ∣ s),
           (1/sG D)*∑ m∈Icc 1 (10*K),if m*p=s then sN D p else 0:=by
         refine sls λ p hp↦ ?_
         have ep:=Qa.mp hp
         have a7:=Qa.mp (hP ep.1)
         have f8:=mem_Icc.mp a7.1
         have bp : ∀ r∈p.primeFactors,D< r:=fun r hr=>by
           rw [a7.2.primeFactors] at hr;rw [Qv.mp hr]
           exact Qd j8 f8.1
         have jo:=sN_sift D p (by omega) a7.2.one_le bp
         obtain ⟨m0,hm0⟩:=ep.2
         have wj : m0∈Icc 1 (10*K):=by
           refine mem_Icc.mpr ⟨?_,?_⟩
           ·
             by_contra h0;push Not at h0;have : m0=0:=by omega
             subst this;simp at hm0;have:=(mem_Icc.mp hs).1;omega
           ·
             have : p*m0≤ 10*K*M:=by linarith
             have : M*m0≤ 10*K*M:=(Qm m0 f8.1).trans this
             nlinarith
         have de:=QV (f:=fun m=>if m*p=s then sN D p else 0)
           (λ m _↦ by split_ifs;exact sN_nn D p (by omega);exact ZH 0) wj
         rw [Q0 (by linarith)] at de
         have b1:=mlml de (show 0≤ 1/sG D by positivity)
         nth_rw 1 [jo] at b1
         rw [Zc b0.ne'] at b1
         exact b1
     _ ≤ ∑ n∈Icc M (2*M),
           (1/sG D)*∑ m∈Icc 1 (10*K),if m*n=s then sN D n else 0 :=
         slss zg λ n _ _ ↦
           mnn (by positivity) (snn λ _ _↦ by split_ifs;exact sN_nn D n (by omega);exact ZH 0)
     _ = ∑ m∈Icc 1 (10*K),(1/sG D)*∑ n∈Icc M (2*M),if m*n=s then sN D n else 0:=by simp_rw [← mul_sum];rw [sum_comm]
  ·
   simp only [n1,Qq zn,b_c]
   exact mnn (by positivity) (snn λ _ _↦ snn λ n _↦ by
    split_ifs;exact sN_nn D n (by omega);exact ZH 0)
 have ks : (1/(L:ℝ))*∑ j∈range L,‖H_t ((j:ℝ)/(L:ℝ))‖^4 ≤
   (1/(L:ℝ))*∑ j∈range L,
    (‖∑ m∈Icc 1 (10*K),nHI D M ((m:ℝ)*((j:ℝ)/(L:ℝ)))‖/sG D)^4:=by
  have b61:=p4_mo L (20*K*M) d4 (by dsimp only [L];nlinarith) n1 b_c
   (λ s _↦ by simp only [n1];split_ifs;exact snn λ p _↦ mnn (by split_ifs <;> norm_num) (Wp_nonneg K p s);exact ZH 0)
   a64
  have e1 : ∀ j∈range L,‖H_t ((j:ℝ)/(L:ℝ))‖^4 =
    ‖∑ s∈Icc 1 (20*K*M),(n1 s:ℂ)*eC ((s:ℝ)*((j:ℝ)/(L:ℝ)))‖^4:=fun j _=>by
   rw [a85]
  have i8 : ∀ j∈range L,
    ‖∑ s∈Icc 1 (20*K*M),(b_c s:ℂ)*eC ((s:ℝ)*((j:ℝ)/(L:ℝ)))‖^4 =
    (‖∑ m∈Icc 1 (10*K),nHI D M ((m:ℝ)*((j:ℝ)/(L:ℝ)))‖/sG D)^4:=fun j _=>by
   rw [yg,norm_mul,norm_div,norm_one,norm_real,Real.norm_eq_abs,Qg b0,Wz]
  rw [scong rfl e1]
  refine b61.trans_eq ?_
  congr 1;exact scong rfl i8
 have om:=fm_Fnu K M hK hM d7
 dsimp only at om
 have jb : (1/(L:ℝ))*∑ j∈range L,‖D_trig K M P ((j:ℝ)/(L:ℝ))‖^4 ≤
   8*((1/(L:ℝ))*∑ j∈range L,‖H_t ((j:ℝ)/(L:ℝ))‖^4 +
      (1/(L:ℝ))*∑ j∈range L,‖M_a ((j:ℝ)/(L:ℝ))‖^4):=by
  have h1:=mlml
   (sls (s:=range L) λ j _↦ pq ((j:ℝ)/(L:ℝ)))
   (dnn Zz g4.le)
  rw [← mul_sum,sum_add_distrib] at h1
  linarith only [h1]
 refine jb.trans ?_
 have e9:=ala (ks.trans om) a82
 calc 8*((1/(L:ℝ))*∑ j∈range L,‖H_t ((j:ℝ)/(L:ℝ))‖^4 +
           (1/(L:ℝ))*∑ j∈range L,‖M_a ((j:ℝ)/(L:ℝ))‖^4)
     ≤ 8*((12*(256*c34*divC18*80)^4+64)*((K:ℝ)*(M:ℝ))^3/(log M)^4 +
            1000*(320:ℝ)^4*((K:ℝ)*(M:ℝ))^3/(log M)^4) :=
       mlml e9 (by norm_num)
   _ = n4C*((K:ℝ)*(M:ℝ))^3/(log M)^4:=by unfold n4C;ring
noncomputable def nRpC:ℝ:=
 12800*(nLC*bCr+(bCr)^((3:ℝ)/4)*(n4C)^((1:ℝ)/4))
lemma near_rep (K M:ℕ) (hK : 64≤ K) (hM : pM0≤ M)
  (d7 : (K:ℝ)≤ (M:ℝ)^((1:ℝ)/100))
  (P Q : Finset ℕ)
  (hP : P⊆(Icc M (2*M)).filter Nat.Prime)
  (hQ : Q⊆(Icc (K*M) (2*(K*M))).filter Nat.Prime)
  (i4 : ∀ p∈P,∀ q₁∈Q,∀ q₂∈Q,p ∣ q₁+q₂→q₁=q₂) :
  ((P.card:ℝ)*log M/(M:ℝ)) *
    ((Q.card:ℝ)*log ((K*M:ℕ):ℝ)/((K*M:ℕ):ℝ))^2 ≤
   nRpC*(K:ℝ)^(-(1:ℝ)/120):=by
 set N:=K*M
 set L:=64*K*M
 have d1 : bN0≤ M:=(Qr _ _).trans hM
 have d6 : 2^80≤ M:=bN0_ge.trans d1
 have d3 : 1< M:=Qd (by norm_num : 1< 2^80) d6
 have a1 : (0:ℝ)< M:=by exact_mod_cast (by omega : 0< M)
 have a5 : (0:ℝ)< K:=by positivity
 have io : M≤ N:=Nat.le_mul_of_pos_left M (by omega)
 have bc : bN0≤ N:=d1.trans io
 have j5 : 2^80≤ N:=bN0_ge.trans bc
 have a4 : (0:ℝ)< N:=by positivity
 have d4 : (0:ℝ)< L:=by positivity
 have b5 : 0< log M:=QK (by exact_mod_cast d3)
 have y3 : 0≤ log N:=Q8 (by exact_mod_cast (by omega : 1≤ N))
 set DN:=sieveD N
 obtain ⟨f51,a87,_,a86,_⟩:=sD_bd N j5
 have yf : 0< sG DN:=sG_pos DN (by omega)
 let fQ : ℕ→ℝ:=fun j =>
  ‖((sG DN/(N:ℝ):ℝ):ℂ)*∑ q∈Q,eC ((q:ℝ)*((j:ℝ)/(L:ℝ)))‖
 have ee : ∑ j∈range L,(fQ j)^((5:ℝ)/2)≤ 64*bCr:=by
  have f1 : Q⊆Icc N (2*N):=fun q hq=>(Qa.mp (hQ hq)).1
  have zk : ∀ q∈Q,∀ r∈q.primeFactors,DN< r:=fun q hq r hr=>by
   have p1:=Qa.mp (hQ hq)
   rw [p1.2.primeFactors] at hr;rw [Qv.mp hr]
   have td : (DN:ℝ)< N:=calc (DN:ℝ)≤ (N:ℝ)^((1:ℝ)/40):=a87
    _ < (N:ℝ)^(1:ℝ):=Qn (by exact_mod_cast (Qd d3 io)) (by norm_num)
    _ = N:=rpow_one _
   exact Qd (by exact_mod_cast td) (mem_Icc.mp p1.1).1
  have jm : ∑ j∈range L,(fQ j)^((5:ℝ)/2) =
    ∑ r∈range 64,∑ m∈range N,(fQ (64*m+r))^((5:ℝ)/2):=by
   have c13 : L=64*N:=by dsimp only [L,N];ring
   rw [c13]
   have d12 : ∀ n : ℕ,∑ j∈range (64*n),(fQ j)^((5:ℝ)/2) =
     ∑ r∈range 64,∑ m∈range n,(fQ (64*m+r))^((5:ℝ)/2):=by
    intro n;induction n with
    | zero=>simp
    | succ k ih =>
     rw [Nat.mul_succ,sum_range_add,ih]
     have b24 : ∀ r : ℕ,∑ m∈range (k+1),(fQ (64*m+r))^((5:ℝ)/2) =
       (∑ m∈range k,(fQ (64*m+r))^((5:ℝ)/2))+(fQ (64*k+r))^((5:ℝ)/2) :=
      λ r↦ Xc _ k
     rw [scong rfl λ r _↦ b24 r,sum_add_distrib]
   exact d12 N
  rw [jm]
  calc ∑ r∈range 64,∑ m∈range N,(fQ (64*m+r))^((5:ℝ)/2)
      ≤ ∑ _r∈range 64,bCr:=sls λ r _↦ by
        let θr : ℕ→ℝ:=fun m=>((64*m+r:ℕ):ℝ)/(L:ℝ)
        have f3 : ∀ m₁∈range N,∀ m₂∈range N,m₁≠m₂→1/(N:ℝ)≤ dI (θr m₁ - θr m₂):=by
          intro m₁ nh m₂ ng a6
          have h1:=QD.mp nh;have h2:=QD.mp ng
          have f9 : θr m₁ - θr m₂=(((m₁:ℤ) - (m₂:ℤ):ℤ):ℝ)/(N:ℝ):=by
            have fp : (L:ℝ)=64*(N:ℝ):=by simp only [L,N];push_cast;ring
            simp only [θr,fp];push_cast;field_simp;ring
          rw [f9]
          unfold dI
          set k:=round ((((m₁:ℤ) - (m₂:ℤ):ℤ):ℝ)/(N:ℝ))
          have c99 : (m₁:ℤ) - (m₂:ℤ) - k*(N:ℤ)≠0:=by
            intro h0
            have b7 : (N:ℤ) ∣ (m₁:ℤ) - (m₂:ℤ):=⟨k,by linarith⟩
            obtain ⟨t,ht⟩:=b7
            have q8 : t=0:=by
              by_contra du
              have : (1:ℤ)≤ |t| := QL du
              have : (N:ℤ)≤ |(N:ℤ)*t| := by rw [abs_mul,Qg (by exact_mod_cast (by omega : 0< N))];nlinarith
              have : |(m₁:ℤ) - (m₂:ℤ)| < (N:ℤ):=by rw [Xg];constructor <;> omega
              linarith [show |(m₁:ℤ) - (m₂:ℤ)| = |(N:ℤ)*t| by rw [ht]]
            rw [q8,mul_zero] at ht;exact a6 (by omega)
          have m6 : (1:ℝ)≤ |(((m₁:ℤ) - (m₂:ℤ) - k*(N:ℤ):ℤ):ℝ)| := by exact_mod_cast QL c99
          have b9 : (((m₁:ℤ) - (m₂:ℤ):ℤ):ℝ)/(N:ℝ) - (k:ℝ) =
              (((m₁:ℤ) - (m₂:ℤ) - k*(N:ℤ):ℤ):ℝ)/(N:ℝ):=by push_cast;field_simp
          rw [b9,abs_div,Qg a4]
          exact dldr m6 a4.le
        exact bg_rest N bc Q f1 zk (range N) θr f3
    _ = 64*bCr:=by rw [sum_const,card_range,nsmul_eq_mul];norm_num
 have eq : ((P.card:ℝ)/(2*(M:ℝ)))*((sG DN/(N:ℝ))*(Q.card:ℝ))^2 ≤
   (1/(L:ℝ))*∑ j∈range L,(fQ j)^2*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖:=by
  have aa:=n_orth K M hK hM P Q hP hQ i4
  have b1:=mlml aa (Qh (sG DN/(N:ℝ)))
  have cb : (sG DN/(N:ℝ))^2*((Q.card:ℝ)^2*((P.card:ℝ)/(2*(M:ℝ)))) =
    ((P.card:ℝ)/(2*(M:ℝ)))*((sG DN/(N:ℝ))*(Q.card:ℝ))^2:=by ring
  have r1 : (sG DN/(N:ℝ))^2 *
     ((1/(L:ℝ))*∑ j∈range L,
      ‖∑ q∈Q,eC ((q:ℝ)*((j:ℝ)/(L:ℝ)))‖^2*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖) =
    (1/(L:ℝ))*∑ j∈range L,(fQ j)^2*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖:=by
   rw [← mul_assoc,mul_comm ((sG DN/(N:ℝ))^2) (1/(L:ℝ)),mul_assoc,mul_sum]
   congr 1;refine scong rfl λ j _↦ ?_
   simp only [fQ,norm_mul,norm_real,Real.norm_eq_abs,Qg (X4 yf a4),Z3]
   ring
  linarith only [b1,cb,r1]
 set η:ℝ:= (K:ℝ)^(-(1:ℝ)/15)
 have u6 : 0< η:=rppos a5 _
 set Maj:=(range L).filter (λ j↦ η< fQ j)
 set Min:=(range L).filter (λ j↦ ¬ η< fQ j)
 have jf : ∑ j∈range L,(fQ j)^2*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖ =
   (∑ j∈Maj,(fQ j)^2*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖) +
   (∑ j∈Min,(fQ j)^2*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖) :=
  (QN (range L) (λ j↦ η< fQ j) _).symm
 have xx : (1/(L:ℝ))*∑ j∈Maj,(fQ j)^2*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖ ≤
   (nLC*bCr/log M)*(K:ℝ)^(-(1:ℝ)/120):=by
  have x7 : ∀ j∈Maj,(fQ j)^2*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖ ≤
    (nLC*(K:ℝ)^(-(1:ℝ)/24)*((K:ℝ)*(M:ℝ)/log M)) *
     (η^(-(1:ℝ)/2)*(fQ j)^((5:ℝ)/2)):=fun j hj=>by
   have a31 : η< fQ j:=(Qa.mp hj).2
   have t3 : 0< fQ j:=Z4 u6 a31
   have b66:=norm_D_trig_le K M hK hM d7 P hP ((j:ℝ)/(L:ℝ))
   have hf2 : (fQ j)^2≤ η^(-(1:ℝ)/2)*(fQ j)^((5:ℝ)/2):=by
    have h1 : (fQ j)^(-(1:ℝ)/2)≤ η^(-(1:ℝ)/2) :=
     Zh u6 a31.le (by norm_num)
    calc (fQ j)^2=(fQ j)^(-(1:ℝ)/2)*(fQ j)^((5:ℝ)/2):=by
          rw [← Qe t3];norm_num
      _ ≤ η^(-(1:ℝ)/2)*(fQ j)^((5:ℝ)/2):=mlmr h1 (rpnn t3.le _)
   have b1:=mlm hf2 b66 (nrmnn _) (mnn (rpnn u6.le _) (rpnn t3.le _))
   linarith only [b1]
  have pn : ∑ j∈Maj,(fQ j)^((5:ℝ)/2)≤ 64*bCr :=
   (slss (Xi _ _) λ _ _ _↦ rpnn (nrmnn _) _).trans ee
  have bd : (K:ℝ)^(-(1:ℝ)/24)*η^(-(1:ℝ)/2)=(K:ℝ)^(-(1:ℝ)/120):=by simp only [η];rw [← Qb a5.le,← Qe a5];congr 1;norm_num
  have fp : (L:ℝ)=64*(K:ℝ)*(M:ℝ):=by simp only [L];push_cast;ring
  calc (1/(L:ℝ))*∑ j∈Maj,(fQ j)^2*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖
      ≤ (1/(L:ℝ))*((nLC*(K:ℝ)^(-(1:ℝ)/24)*((K:ℝ)*(M:ℝ)/log M)) *
          (η^(-(1:ℝ)/2)*∑ j∈Maj,(fQ j)^((5:ℝ)/2))):=by
        refine mlml ((sls x7).trans_eq ?_) (by positivity)
        rw [← mul_sum,← mul_sum]
    _ ≤ (1/(L:ℝ))*((nLC*(K:ℝ)^(-(1:ℝ)/24)*((K:ℝ)*(M:ℝ)/log M)) *
          (η^(-(1:ℝ)/2)*(64*bCr))) :=
        mlml (mlml (mlml pn (rpnn u6.le _))
          (mnn (mnn nLC_pos.le (rpnn a5.le _)) (by positivity))) (by positivity)
    _ = (nLC*bCr/log M)*((K:ℝ)^(-(1:ℝ)/24)*η^(-(1:ℝ)/2)):=by rw [fp];field_simp
    _ = (nLC*bCr/log M)*(K:ℝ)^(-(1:ℝ)/120):=by rw [bd]
 have xw : (1/(L:ℝ))*∑ j∈Min,(fQ j)^2*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖ ≤
   ((bCr)^((3:ℝ)/4)*(n4C)^((1:ℝ)/4)/log M)*(K:ℝ)^(-(1:ℝ)/120):=by
  have x7 : ∀ j∈Min,(fQ j)^2*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖ ≤
    η^((1:ℝ)/8)*((fQ j)^((15:ℝ)/8)*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖):=fun j hj=>by
   have d17 : fQ j≤ η:=le_of_not_gt (Qa.mp hj).2
   have hf2 : (fQ j)^2≤ η^((1:ℝ)/8)*(fQ j)^((15:ℝ)/8):=by
    by_cases nx : fQ j=0
    · simp [nx]
    ·
     have t3 : 0< fQ j:=Z5 (nrmnn _) (Ne.symm nx)
     calc (fQ j)^2=(fQ j)^((1:ℝ)/8)*(fQ j)^((15:ℝ)/8):=by rw [← Qe t3];norm_num
       _ ≤ η^((1:ℝ)/8)*(fQ j)^((15:ℝ)/8) :=
           mlmr (rple t3.le d17 (by norm_num)) (rpnn t3.le _)
   have b1:=mlmr hf2 (nrmnn (D_trig K M P ((j:ℝ)/(L:ℝ))))
   linarith only [b1]
  have ce:=fh_rp (range L) (λ j↦ (fQ j)^((15:ℝ)/8))
   (λ j↦ ‖D_trig K M P ((j:ℝ)/(L:ℝ))‖)
   (λ _ _↦ rpnn (nrmnn _) _) (λ _ _↦ nrmnn _)
   ((4:ℝ)/3) 4 (by norm_num) (by norm_num) (by norm_num)
  have h15 : ∑ j∈range L,((fQ j)^((15:ℝ)/8))^((4:ℝ)/3) =
    ∑ j∈range L,(fQ j)^((5:ℝ)/2) :=
   scong rfl λ j _↦ by rw [← Qb (nrmnn _)];congr 1;norm_num
  have h4D : ∑ j∈range L,‖D_trig K M P ((j:ℝ)/(L:ℝ))‖^(4:ℝ) =
    ∑ j∈range L,‖D_trig K M P ((j:ℝ)/(L:ℝ))‖^(4:ℕ) :=
   scong rfl λ j _↦ rpow_natCast _ 4
  rw [h15,h4D,show (1:ℝ)/((4:ℝ)/3)=(3:ℝ)/4 by norm_num] at ce
  have c27:=fm_Dt K M hK hM d7 P hP
  have c26 : ∑ j∈range L,‖D_trig K M P ((j:ℝ)/(L:ℝ))‖^(4:ℕ) ≤
    (L:ℝ)*(n4C*((K:ℝ)*(M:ℝ))^3/(log M)^4):=by
   have b1:=mlml c27 d4.le
   rwa [← mul_assoc,QI d4.ne',one_mul] at b1
  have c69 : η^((1:ℝ)/8)=(K:ℝ)^(-(1:ℝ)/120):=by simp only [η];rw [← Qb a5.le];congr 1;norm_num
  have po : ∑ j∈Min,(fQ j)^((15:ℝ)/8)*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖ ≤
    ∑ j∈range L,(fQ j)^((15:ℝ)/8)*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖ :=
   slss (Xi _ _) λ _ _ _↦ mnn (rpnn (nrmnn _) _) (nrmnn _)
  have fp : (L:ℝ)=64*((K:ℝ)*(M:ℝ)):=by simp only [L];push_cast;ring
  calc (1/(L:ℝ))*∑ j∈Min,(fQ j)^2*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖
      ≤ (1/(L:ℝ))*(η^((1:ℝ)/8)*∑ j∈Min,(fQ j)^((15:ℝ)/8)*‖D_trig K M P ((j:ℝ)/(L:ℝ))‖):=by
        refine mlml ((sls x7).trans_eq ?_) (by positivity)
        rw [← mul_sum]
    _ ≤ (1/(L:ℝ))*(η^((1:ℝ)/8)*((64*bCr)^((3:ℝ)/4) *
          ((L:ℝ)*(n4C*((K:ℝ)*(M:ℝ))^3/(log M)^4))^((1:ℝ)/4))):=by
        refine mlml (mlml ((po.trans ce).trans ?_) (rpnn u6.le _)) (by positivity)
        exact mlm (rple (snn λ _ _↦ rpnn (nrmnn _) _) ee (by norm_num))
          (rple (snn λ _ _↦ pnn (nrmnn _) 4) c26 (by norm_num))
          (rpnn (snn λ _ _↦ pnn (nrmnn _) 4) _)
          (rpnn (mnn (by norm_num) bCr_pos.le) _)
    _ = ((bCr)^((3:ℝ)/4)*(n4C)^((1:ℝ)/4)/log M)*(K:ℝ)^(-(1:ℝ)/120):=by
        rw [c69,QS (by norm_num) bCr_pos.le,
            QS d4.le (dnn (mnn n4C_pos.le (by positivity)) (by positivity)),
            ZC (mnn n4C_pos.le (by positivity)) (by positivity),
            QS n4C_pos.le (by positivity),
            ← rpow_natCast ((K:ℝ)*(M:ℝ)),← Qb (by positivity),
            ← rpow_natCast (log M),← Qb b5.le]
        have h41 : ((4:ℕ):ℝ)*((1:ℝ)/4)=1:=by norm_num
        have h34 : ((3:ℕ):ℝ)*((1:ℝ)/4)=(3:ℝ)/4:=by norm_num
        rw [h41,h34,rpow_one]
        have ok : (1/(L:ℝ))*((64:ℝ)^((3:ℝ)/4)*((L:ℝ)^((1:ℝ)/4)*((K:ℝ)*(M:ℝ))^((3:ℝ)/4)))=1:=by
          have a97 : (64:ℝ)^((3:ℝ)/4)*((K:ℝ)*(M:ℝ))^((3:ℝ)/4)=(L:ℝ)^((3:ℝ)/4):=by rw [fp,← QS (by norm_num) (mnn a5.le a1.le)]
          calc (1/(L:ℝ))*((64:ℝ)^((3:ℝ)/4)*((L:ℝ)^((1:ℝ)/4)*((K:ℝ)*(M:ℝ))^((3:ℝ)/4)))
              = (1/(L:ℝ))*((L:ℝ)^((1:ℝ)/4)*((64:ℝ)^((3:ℝ)/4)*((K:ℝ)*(M:ℝ))^((3:ℝ)/4))):=by ring
            _ = (1/(L:ℝ))*((L:ℝ)^((1:ℝ)/4)*(L:ℝ)^((3:ℝ)/4)):=by rw [a97]
            _ = (1/(L:ℝ))*(L:ℝ):=by rw [← Qe d4];norm_num
            _ = 1:=Zc d4.ne'
        calc (1/(L:ℝ))*((K:ℝ)^(-(1:ℝ)/120)*((64:ℝ)^((3:ℝ)/4)*bCr^((3:ℝ)/4) *
              ((L:ℝ)^((1:ℝ)/4)*(n4C^((1:ℝ)/4)*((K:ℝ)*(M:ℝ))^((3:ℝ)/4)/log M))))
            = ((1/(L:ℝ))*((64:ℝ)^((3:ℝ)/4)*((L:ℝ)^((1:ℝ)/4)*((K:ℝ)*(M:ℝ))^((3:ℝ)/4)))) *
              ((bCr^((3:ℝ)/4)*n4C^((1:ℝ)/4)/log M)*(K:ℝ)^(-(1:ℝ)/120)):=by ring
          _ = _:=by rw [ok,one_mul]
 have e9 : ((P.card:ℝ)/(2*(M:ℝ)))*((sG DN/(N:ℝ))*(Q.card:ℝ))^2 ≤
   ((nLC*bCr+bCr^((3:ℝ)/4)*n4C^((1:ℝ)/4))/log M) *
    (K:ℝ)^(-(1:ℝ)/120):=by
  rw [jf,mul_add] at eq
  have fh:=ala xx xw
  have c3 : nLC*bCr/log M*(K:ℝ)^(-(1:ℝ)/120) +
     bCr^((3:ℝ)/4)*n4C^((1:ℝ)/4)/log M*(K:ℝ)^(-(1:ℝ)/120) =
    ((nLC*bCr+bCr^((3:ℝ)/4)*n4C^((1:ℝ)/4))/log M) *
     (K:ℝ)^(-(1:ℝ)/120):=by ring
  linarith only [eq,fh,c3]
 have sr : ((Q.card:ℝ)*log N/(N:ℝ))^2≤ 6400*((sG DN/(N:ℝ))*(Q.card:ℝ))^2:=by
  have h1 : (Q.card:ℝ)*log N/(N:ℝ)≤ 80*((sG DN/(N:ℝ))*(Q.card:ℝ)):=by
   have b1:=mlml a86 (ncnn Q.card)
   have f4:=dldr b1 a4.le
   linarith [show (Q.card:ℝ)*(1/80*log N)/(N:ℝ)=((Q.card:ℝ)*log N/(N:ℝ))/80 by ring,
        show (Q.card:ℝ)*sG DN/(N:ℝ)=(sG DN/(N:ℝ))*(Q.card:ℝ) by ring]
  have b2:=plpl (by positivity) h1 2
  linarith [show (80*((sG DN/(N:ℝ))*(Q.card:ℝ)))^2=6400*((sG DN/(N:ℝ))*(Q.card:ℝ))^2 by ring]
 have qx:=mlml e9 (mnn (by norm_num : (0:ℝ)≤ 12800) b5.le)
 have ca : ((P.card:ℝ)*log M/(M:ℝ))*((Q.card:ℝ)*log N/(N:ℝ))^2 ≤
   12800*log M*(((P.card:ℝ)/(2*(M:ℝ)))*((sG DN/(N:ℝ))*(Q.card:ℝ))^2):=by
  have h1:=mlml sr (dnn (mnn (ncnn P.card) b5.le) a1.le)
  linarith only [h1,show ((P.card:ℝ)*log M/(M:ℝ))*(6400*((sG DN/(N:ℝ))*(Q.card:ℝ))^2) =
   12800*log M*(((P.card:ℝ)/(2*(M:ℝ)))*((sG DN/(N:ℝ))*(Q.card:ℝ))^2) by ring]
 have r1 : 12800*log M *
    (((nLC*bCr+bCr^((3:ℝ)/4)*n4C^((1:ℝ)/4))/log M) *
     (K:ℝ)^(-(1:ℝ)/120)) =
   nRpC*(K:ℝ)^(-(1:ℝ)/120):=by
  unfold nRpC;field_simp [b5.ne']
 linarith only [ca,qx,r1]
noncomputable def pR0:ℕ:= Nat.log 2 pM0+1
lemma primeChainM0_le_two_pow_R0 : pM0≤ 2^pR0 :=
 (Zs (by norm_num : 1< 2) pM0).le
lemma primeChainR0_ge_two : 2≤ pR0:=by
 have h4 : 2^2≤ 2^pR0:=by
  have h1 : 4≤ (2^16)^100 :=
   QM (by norm_num : 4≤ 2^16) (Zu (by norm_num) (2^16))
  exact h1.trans ((Qo _ _).trans primeChainM0_le_two_pow_R0)
 exact (Nat.pow_le_pow_iff_right (by norm_num : 1< 2)).mp h4
lemma pdd_le (M:ℕ) (hM : pM0≤ M) (P : Finset ℕ)
  (hP : P⊆(Icc M (2*M)).filter Nat.Prime) :
  (P.card:ℝ)*log M/(M:ℝ)≤ 320:=by
 have d1 : bN0≤ M:=(Qr _ _).trans hM
 have d6 : 2^80≤ M:=bN0_ge.trans d1
 have d3 : 1< M:=Qd (by norm_num : 1< 2^80) d6
 have a1 : (0:ℝ)< M:=by exact_mod_cast (by omega : 0< M)
 set D:=sieveD M
 obtain ⟨_,e0,_,k7,_⟩:=sD_bd M d6
 have j8 : D< M:=by
  have : (D:ℝ)< M:=calc (D:ℝ)≤ (M:ℝ)^((1:ℝ)/40):=e0
   _ < (M:ℝ)^(1:ℝ):=Qn (by exact_mod_cast d3) (by norm_num)
   _ = M:=rpow_one _
  exact_mod_cast this
 have n2 : P⊆Icc M (2*M):=fun p hp=>(Qa.mp (hP hp)).1
 have u9 : ∀ p∈P,∀ q∈p.primeFactors,D< q:=fun p hp q hq=>by
  have a7:=Qa.mp (hP hp)
  rw [a7.2.primeFactors] at hq;rw [Qv.mp hq]
  exact Qd j8 (mem_Icc.mp a7.1).1
 have og:=csG_le M d1 P n2 u9
 have h1:=(mlml k7 (ncnn P.card)).trans og
 rw [div_le_iff₀ a1]
 linarith
lemma sum_succ_mul_inv_two_pow_le (n:ℕ) :
  ∑ t∈range n,((t+1:ℕ):ℝ)*((2:ℝ)⁻¹)^t≤ 4:=by
 have b9 : ∀ m : ℕ,∑ t∈range m,((t+1:ℕ):ℝ)*((2:ℝ)⁻¹)^t =
   4 - ((2*m+4:ℕ):ℝ)*((2:ℝ)⁻¹)^m:=by
  intro m;induction m with
  | zero=>norm_num
  | succ k ih =>
   rw [Xc,ih,ZW]
   push_cast;ring
 rw [b9 n]
 have f5 : (0:ℝ)≤ ((2*n+4:ℕ):ℝ)*((2:ℝ)⁻¹)^n:=by positivity
 linarith
noncomputable def pBkC:ℕ:=
 768+2*(⌊4*fRpC⌋₊+1)+120*(⌊nRpC⌋₊+1)+5008
noncomputable def pChC:ℝ:= 1280*(pBkC:ℝ)
lemma pc_bd (P : ℕ→Finset ℕ)
  (hP : ∀ r,P r⊆(Icc (2^r) (2^(r+1) - 1)).filter Nat.Prime)
  (i4 : ∀ r s,r< s→∀ p∈P r,∀ q₁∈P s,∀ q₂∈P s,p ∣ q₁+q₂→q₁=q₂)
  (R:ℕ) :
  ∑ r∈Icc pR0 R,
   ((P r).card:ℝ)*log ((2^r:ℕ):ℝ)/((2^r:ℕ):ℝ)≤ pChC:=by
 let δ : ℕ→ℝ:=fun r=>((P r).card:ℝ)*log ((2^r:ℕ):ℝ)/((2^r:ℕ):ℝ)
 have y8 : ∀ r,P r⊆(Icc (2^r) (2*2^r)).filter Nat.Prime:=fun r p hp=>by
  have h:=Qa.mp (hP r hp)
  have hb:=mem_Icc.mp h.1
  refine Qa.mpr ⟨mem_Icc.mpr ⟨hb.1,?_⟩,h.2⟩
  have : 2^(r+1)=2*2^r:=by ring
  omega
 have b12 : ∀ r∈Icc pR0 R,δ r≤ 320:=fun r hr =>
  pdd_le (2^r)
   (primeChainM0_le_two_pow_R0.trans (Ql (by norm_num) (mem_Icc.mp hr).1))
   (P r) (y8 r)
 have iv : ∀ r∈Icc pR0 R,0≤ δ r:=fun r _=>by
  dsimp only [δ]
  have h1 : (1:ℝ)≤ ((2^r:ℕ):ℝ):=by exact_mod_cast Zj r 2 (by norm_num)
  exact dnn (mnn (ncnn _) (Q8 h1)) (by positivity)
 have k8 : ∀ k : ℕ,((2^k:ℕ):ℝ)=(2:ℝ)^(k:ℝ):=fun k=>by
  rw [Nat.cast_pow,Nat.cast_ofNat,rpow_natCast]
 set C_far:ℕ:= ⌊4*fRpC⌋₊+1
 set C_near:ℕ:= ⌊nRpC⌋₊+1
 have tf : 4*fRpC≤ (2:ℝ)^(C_far:ℝ):=by
  have h1 : 4*fRpC≤ (C_far:ℝ):=by dsimp only [C_far];push_cast;exact (Qp _).le
  have h2 : C_far≤ 2^C_far:=Xv.le
  exact h1.trans (by rw [← k8];exact_mod_cast h2)
 have oq : nRpC≤ (2:ℝ)^(C_near:ℝ):=by
  have h1 : nRpC≤ (C_near:ℝ):=by dsimp only [C_near];push_cast;exact (Qp _).le
  have h2 : C_near≤ 2^C_near:=Xv.le
  exact h1.trans (by rw [← k8];exact_mod_cast h2)
 let J : ℕ→Finset ℕ:=fun t =>
  (Icc pR0 R).filter (λ r↦ 320*((2:ℝ)⁻¹)^(t+1)< δ r∧δ r≤ 320*((2:ℝ)⁻¹)^t)
 have ye : ∀ t : ℕ,(J t).card≤ pBkC*(t+1):=by
  intro t
  set A_cut:ℕ:= max (8*(t+1)+2*C_far) (400*(t+1)+5000)
  set J_lo:=(J t).filter (λ r↦ r≤ A_cut)
  set J_hi:=(J t).filter (λ r↦ ¬ r≤ A_cut)
  have d0 : (J t).card=J_lo.card+J_hi.card:=by
   have h:=QN (J t) (λ r↦ r≤ A_cut) (λ _↦ (1:ℕ))
   simpa only [sum_const,smul_eq_mul,mul_one] using h.symm
  have rm : J_lo.card≤ A_cut+1:=by
   have a2 : J_lo⊆Icc 0 A_cut:=fun r hr=>mem_Icc.mpr ⟨ZS r,(Qa.mp hr).2⟩
   exact (Qu a2).trans (by rw [Nat.card_Icc];omega)
  have rx : J_hi.card≤ 360*(t+1)+120*C_near+7:=by
   by_cases a6 : J_hi.Nonempty
   ·
    set r₀:=J_hi.min' a6
    set r₁:=J_hi.max' a6
    have gh : r₀∈J_hi:=min'_mem J_hi a6
    have gg : r₁∈J_hi:=max'_mem J_hi a6
    have a2 : J_hi⊆Icc r₀ r₁:=fun r hr=>mem_Icc.mpr ⟨min'_le J_hi r hr,Finset.le_max' J_hi r hr⟩
    have g9 : J_hi.card≤ r₁ - r₀+1:=(Qu a2).trans (by rw [Nat.card_Icc];omega)
    by_cases b3 : r₀< r₁
    ·
     have tq:=(Qa.mp gh).1
     have b31:=(Qa.mp gg).1
     have mh : A_cut< r₀:=by have:=(Qa.mp gh).2;omega
     have zo : pR0≤ r₀:=(mem_Icc.mp (Qa.mp tq).1).1
     have t9 : pM0≤ 2^r₀ :=
      primeChainM0_le_two_pow_R0.trans (Ql (by norm_num) zo)
     have tj : (2:ℝ)^(-((t+1:ℕ):ℝ))< δ r₀:=by
      have h1:=(Qa.mp tq).2.1
      have h2 : ((2:ℝ)⁻¹)^(t+1)=(2:ℝ)^(-((t+1:ℕ):ℝ)):=by rw [Qs (by norm_num),rpow_natCast,Xo]
      have d2 : (0:ℝ)< ((2:ℝ)⁻¹)^(t+1):=by positivity
      linarith
     have ti : (2:ℝ)^(-((t+1:ℕ):ℝ))< δ r₁:=by
      have h1:=(Qa.mp b31).2.1
      have h2 : ((2:ℝ)⁻¹)^(t+1)=(2:ℝ)^(-((t+1:ℕ):ℝ)):=by rw [Qs (by norm_num),rpow_natCast,Xo]
      have d2 : (0:ℝ)< ((2:ℝ)⁻¹)^(t+1):=by positivity
      linarith
     have c7 : (0:ℝ)< (2:ℝ):=by norm_num
     have z0 : (1:ℝ)≤ ((2^r₀:ℕ):ℝ):=by exact_mod_cast Zj r₀ 2 (by norm_num)
     have p8 : (0:ℝ)< ((2^r₀:ℕ):ℝ):=by linarith
     have c97 : ¬ (2*r₀+2≤ r₁):=by
      intro sa
      have d54 : 4*(2^r₀)^2≤ 2^r₁:=by
       have : 4*(2^r₀)^2=2^(2*r₀+2):=by ring
       rw [this];exact Ql (by norm_num) sa
      have px:=far_rep (2^r₀) (2^r₁) t9 d54 (P r₀) (P r₁) (y8 r₀) (y8 r₁) (i4 r₀ r₁ b3)
      have e1 : (2:ℝ)^(-4*((t+1:ℕ):ℝ))< δ r₀*(δ r₁)^((5:ℝ)/2):=by
       have h1 : ((2:ℝ)^(-((t+1:ℕ):ℝ)))^((5:ℝ)/2)< (δ r₁)^((5:ℝ)/2) :=
        Real.rpow_lt_rpow (rpnn c7.le _) ti (by norm_num)
       have i2 : (2:ℝ)^(-((t+1:ℕ):ℝ))*((2:ℝ)^(-((t+1:ℕ):ℝ)))^((5:ℝ)/2) <
         δ r₀*(δ r₁)^((5:ℝ)/2) :=
        XZ tj h1 (rpnn c7.le _) (rpnn (rpnn c7.le _) _)
       have g7 : (2:ℝ)^(-4*((t+1:ℕ):ℝ)) ≤
         (2:ℝ)^(-((t+1:ℕ):ℝ))*((2:ℝ)^(-((t+1:ℕ):ℝ)))^((5:ℝ)/2):=by
        rw [← Qb c7.le,← Qe c7]
        exact rplex (by norm_num) (by linarith [show (0:ℝ)≤ ((t+1:ℕ):ℝ) by positivity])
       exact XJ g7 i2
      have i8 : fRpC*log ((2^r₀:ℕ):ℝ)/((2^r₀:ℕ):ℝ)^((3:ℝ)/4) ≤
        (2:ℝ)^(-4*((t+1:ℕ):ℝ)):=by
       have y4:=rlog_rp z0 (by norm_num : (0:ℝ)< 1/4)
       have f4 : log ((2^r₀:ℕ):ℝ)/((2^r₀:ℕ):ℝ)^((3:ℝ)/4) ≤
         4*(2:ℝ)^(-(r₀:ℝ)/2):=by
        calc log ((2^r₀:ℕ):ℝ)/((2^r₀:ℕ):ℝ)^((3:ℝ)/4)
            ≤ (((2^r₀:ℕ):ℝ)^((1:ℝ)/4)/(1/4))/((2^r₀:ℕ):ℝ)^((3:ℝ)/4) :=
              dldr y4 (rpnn p8.le _)
          _ = 4*(((2^r₀:ℕ):ℝ)^((1:ℝ)/4)/((2^r₀:ℕ):ℝ)^((3:ℝ)/4)):=by ring
          _ = 4*(2:ℝ)^(-(r₀:ℝ)/2):=by
              congr 1;rw [← rpow_sub p8,k8,← Qb c7.le]
              congr 1;ring
       have ed : 8*(t+1)+2*C_far≤ r₀:=QM (Qr _ _) mh.le
       have c81 : 8*((t+1:ℕ):ℝ)+2*(C_far:ℝ)≤ (r₀:ℝ):=by exact_mod_cast ed
       calc fRpC*log ((2^r₀:ℕ):ℝ)/((2^r₀:ℕ):ℝ)^((3:ℝ)/4)
           = fRpC*(log ((2^r₀:ℕ):ℝ)/((2^r₀:ℕ):ℝ)^((3:ℝ)/4)):=by ring
         _ ≤ fRpC*(4*(2:ℝ)^(-(r₀:ℝ)/2)) :=
             mlml f4 fRpC_pos.le
         _ = (4*fRpC)*(2:ℝ)^(-(r₀:ℝ)/2):=by ring
         _ ≤ (2:ℝ)^(C_far:ℝ)*(2:ℝ)^(-(r₀:ℝ)/2) :=
             mlmr tf (rpnn c7.le _)
         _ = (2:ℝ)^((C_far:ℝ)+-(r₀:ℝ)/2):=(Qe c7 _ _).symm
         _ ≤ (2:ℝ)^(-4*((t+1:ℕ):ℝ)) :=
             rplex (by norm_num) (by linarith)
      dsimp only [δ] at e1;linarith
     have c96 : ¬ (101*r₀≤ 100*r₁):=by
      intro d00
      have w7 : 2^r₁≤ 4*(2^r₀)^2:=by
       have : 4*(2^r₀)^2=2^(2*r₀+2):=by ring
       rw [this];exact Ql (by norm_num) (by omega)
      have w6 : ((2^r₀:ℕ):ℝ)^((101:ℝ)/100)≤ ((2^r₁:ℕ):ℝ):=by
       rw [k8 r₀,k8 r₁,← Qb c7.le]
       refine rplex (by norm_num) ?_
       have h1 : (101:ℝ)*(r₀:ℝ)≤ 100*(r₁:ℝ):=by exact_mod_cast d00
       linarith
      have px:=med_rep (2^r₀) (2^r₁) t9 w6 w7 (P r₀) (P r₁) (y8 r₀) (y8 r₁) (i4 r₀ r₁ b3)
      have e1 : (2:ℝ)^(-2*((t+1:ℕ):ℝ))< δ r₀*δ r₁:=by
       have i2:=XZ tj ti (rpnn c7.le _) (rpnn c7.le _)
       have g7 : (2:ℝ)^(-2*((t+1:ℕ):ℝ))=(2:ℝ)^(-((t+1:ℕ):ℝ))*(2:ℝ)^(-((t+1:ℕ):ℝ)):=by rw [← Qe c7];congr 1;ring
       linarith
      have i8 : 144*(log ((2^r₀:ℕ):ℝ))^2*((2^r₀:ℕ):ℝ)^(-(1:ℝ)/100) ≤
        (2:ℝ)^(-2*((t+1:ℕ):ℝ)):=by
       have y4:=rlog_rp z0 (by norm_num : (0:ℝ)< 1/400)
       have kb : (log ((2^r₀:ℕ):ℝ))^2≤ 160000*((2^r₀:ℕ):ℝ)^((1:ℝ)/200):=by
        have b2:=plpl (Q8 z0) y4 2
        calc (log ((2^r₀:ℕ):ℝ))^2
            ≤ (((2^r₀:ℕ):ℝ)^((1:ℝ)/400)/(1/400))^2:=b2
          _ = 160000*(((2^r₀:ℕ):ℝ)^((1:ℝ)/400))^(2:ℕ):=by ring
          _ = 160000*((2^r₀:ℕ):ℝ)^((1:ℝ)/200):=by congr 1;rw [← rpow_natCast,← Qb p8.le];norm_num
       have ed : 400*(t+1)+5000≤ r₀:=QM (Qo _ _) mh.le
       have c81 : 400*((t+1:ℕ):ℝ)+5000≤ (r₀:ℝ):=by exact_mod_cast ed
       calc 144*(log ((2^r₀:ℕ):ℝ))^2*((2^r₀:ℕ):ℝ)^(-(1:ℝ)/100)
           ≤ 144*(160000*((2^r₀:ℕ):ℝ)^((1:ℝ)/200))*((2^r₀:ℕ):ℝ)^(-(1:ℝ)/100) :=
             mlmr (mlml kb (by norm_num)) (rpnn p8.le _)
         _ = 23040000*(((2^r₀:ℕ):ℝ)^((1:ℝ)/200)*((2^r₀:ℕ):ℝ)^(-(1:ℝ)/100)):=by ring
         _ = 23040000*(2:ℝ)^(-(r₀:ℝ)/200):=by congr 1;rw [← Qe p8,k8,← Qb c7.le];congr 1;ring
         _ ≤ (2:ℝ)^(25:ℝ)*(2:ℝ)^(-(r₀:ℝ)/200) :=
             mlmr (by norm_num) (rpnn c7.le _)
         _ = (2:ℝ)^((25:ℝ)+-(r₀:ℝ)/200):=(Qe c7 _ _).symm
         _ ≤ (2:ℝ)^(-2*((t+1:ℕ):ℝ)) :=
             rplex (by norm_num) (by linarith)
      dsimp only [δ] at e1;linarith
     have f44 : r₁ - r₀< 360*(t+1)+120*C_near+6:=by
      by_contra k9;push Not at k9
      set K:=2^(r₁ - r₀)
      have d42 : 64≤ K:=by
       have : 2^6≤ 2^(r₁ - r₀):=Ql (by norm_num) (by omega)
       simpa using this
      have hKM : K*2^r₀=2^r₁:=by dsimp only [K];rw [← pow_add,W5 b3.le]
      have d7 : (K:ℝ)≤ ((2^r₀:ℕ):ℝ)^((1:ℝ)/100):=by
       dsimp only [K];rw [k8 (r₁ - r₀),k8 r₀,← Qb c7.le]
       refine rplex (by norm_num) ?_
       have h1 : 100*(r₁ - r₀)≤ r₀:=by omega
       have h2 : (100:ℝ)*((r₁ - r₀:ℕ):ℝ)≤ (r₀:ℝ):=by exact_mod_cast h1
       linarith
      have hQ : P r₁⊆(Icc (K*2^r₀) (2*(K*2^r₀))).filter Nat.Prime:=by rw [hKM];exact y8 r₁
      have px:=near_rep K (2^r₀) d42 t9 d7 (P r₀) (P r₁) (y8 r₀) hQ (i4 r₀ r₁ b3)
      rw [hKM] at px
      have e1 : (2:ℝ)^(-3*((t+1:ℕ):ℝ))< δ r₀*(δ r₁)^2:=by
       have b2 : ((2:ℝ)^(-((t+1:ℕ):ℝ)))^2< (δ r₁)^2 :=
        pow_lt_pow_left₀ ti (rpnn c7.le _) (by norm_num)
       have i2:=XZ tj b2 (rpnn c7.le _) (Qh _)
       have g7 : (2:ℝ)^(-3*((t+1:ℕ):ℝ)) =
         (2:ℝ)^(-((t+1:ℕ):ℝ))*((2:ℝ)^(-((t+1:ℕ):ℝ)))^2:=by
        rw [← rpow_natCast,← Qb c7.le,← Qe c7];congr 1;push_cast;ring
       linarith
      have i8 : nRpC*(K:ℝ)^(-(1:ℝ)/120)≤ (2:ℝ)^(-3*((t+1:ℕ):ℝ)):=by
       have f07 : 360*((t+1:ℕ):ℝ)+120*(C_near:ℝ)≤ ((r₁ - r₀:ℕ):ℝ):=by exact_mod_cast (by omega : 360*(t+1)+120*C_near≤ r₁ - r₀)
       calc nRpC*(K:ℝ)^(-(1:ℝ)/120)
           = nRpC*(2:ℝ)^(-((r₁ - r₀:ℕ):ℝ)/120):=by dsimp only [K];rw [k8,← Qb c7.le];congr 2;ring
         _ ≤ (2:ℝ)^(C_near:ℝ)*(2:ℝ)^(-((r₁ - r₀:ℕ):ℝ)/120) :=
             mlmr oq (rpnn c7.le _)
         _ = (2:ℝ)^((C_near:ℝ)+-((r₁ - r₀:ℕ):ℝ)/120):=(Qe c7 _ _).symm
         _ ≤ (2:ℝ)^(-3*((t+1:ℕ):ℝ)) :=
             rplex (by norm_num) (by linarith)
      dsimp only [δ] at e1;linarith
     omega
    ·
     have b9 : r₀=r₁:=ZD (min'_le J_hi r₁ gg) (W0.mp b3)
     omega
   · rw [not_nonempty_iff_eq_empty.mp a6,card_empty];omega
  have ku : A_cut≤ (408+2*C_far+5000)*(t+1):=by
   have cs : 1≤ t+1:=Wh t
   have h1 : 8*(t+1)+2*C_far≤ (408+2*C_far+5000)*(t+1) :=
    (Zq (ZZ (2*C_far) cs) (8*(t+1))).trans
     (by rw [← Nat.add_mul];exact Qm (t+1) (Nat.le_trans (Q7 (by norm_num : 8≤ 408) _) (XA _ _)))
   have h2 : 400*(t+1)+5000≤ (408+2*C_far+5000)*(t+1) :=
    (Zq (ZZ 5000 cs) (400*(t+1))).trans
     (by rw [← Nat.add_mul];exact Qm (t+1) (Q7 (Nat.le_trans (by norm_num : 400≤ 408) (XA _ _)) 5000))
   exact max_le h1 h2
  have d14 : 360*(t+1)+120*C_near+7≤ (360+120*C_near+7)*(t+1):=by
   have cs : 1≤ t+1:=Wh t
   calc 360*(t+1)+120*C_near+7
       = 360*(t+1)+(120*C_near+7):=by rw [Nat.add_assoc]
     _ ≤ 360*(t+1)+(120*C_near+7)*(t+1):=Zq (ZZ _ cs) _
     _ = (360+120*C_near+7)*(t+1):=by ring
  have f2 : (J t).card≤ (408+2*C_far+5000+1+360+120*C_near+7)*(t+1):=by
   calc (J t).card=J_lo.card+J_hi.card:=d0
     _ ≤ (A_cut+1)+(360*(t+1)+120*C_near+7):=XO rm rx
     _ ≤ ((408+2*C_far+5000)*(t+1)+1*(t+1))+(360+120*C_near+7)*(t+1) :=
         XO (XO ku (by omega : 1≤ 1*(t+1))) d14
     _ = (408+2*C_far+5000+1+360+120*C_near+7)*(t+1):=by ring
  have xf : 408+2*C_far+5000+1+360+120*C_near+7=pBkC:=by unfold pBkC;dsimp only [C_far,C_near];ring
  rwa [xf] at f2
 have d19 : ∀ r∈(Icc pR0 R).filter (λ r↦ 0< δ r),
   ∃ t : ℕ,320*((2:ℝ)⁻¹)^(t+1)< δ r:=fun r hr=>by
  have d2 : 0< δ r:=(Qa.mp hr).2
  obtain ⟨t,ht⟩:=exists_pow_lt_of_lt_one (show (0:ℝ)< δ r/320 by positivity) (by norm_num : (2:ℝ)⁻¹< 1)
  refine ⟨t,?_⟩
  have c1 : ((2:ℝ)⁻¹)^(t+1)≤ ((2:ℝ)⁻¹)^t:=by rw [ZW];nlinarith [pnn (by norm_num : (0:ℝ)≤ (2:ℝ)⁻¹) t]
  have b3 : ((2:ℝ)⁻¹)^(t+1)< δ r/320:=XJ c1 ht
  linarith
 choose tr htr using d19
 set T:ℕ:= ((Icc pR0 R).filter (λ r↦ 0< δ r)).attach.sup (λ r↦ tr r.1 r.2)
 have a49 : (Icc pR0 R).filter (λ r↦ 0< δ r)⊆(range (T+1)).biUnion J:=by
  intro r hr
  have gk:=(Qa.mp hr).1
  have a16 : 320*((2:ℝ)⁻¹)^(T+1)< δ r:=by
   have f41 : tr r hr≤ T:=le_sup
    (f:=fun x : {x // x∈(Icc pR0 R).filter (λ r↦ 0< δ r)}=>tr x.1 x.2)
    (Xz _ ⟨r,hr⟩)
   have c1 : ((2:ℝ)⁻¹)^(T+1)≤ ((2:ℝ)⁻¹)^(tr r hr+1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
   linarith [htr r hr]
  have j1 : ∃ t : ℕ,320*((2:ℝ)⁻¹)^(t+1)< δ r:=⟨T,a16⟩
  classical
  set t0:=Nat.find j1
  have yy : 320*((2:ℝ)⁻¹)^(t0+1)< δ r:=Nat.find_spec j1
  have c74 : t0≤ T:=Nat.find_min' j1 a16
  have yz : δ r≤ 320*((2:ℝ)⁻¹)^t0:=by
   cases q8 : t0 with
   | zero=>simpa using b12 r gk
   | succ k =>
    have c6:=Nat.find_min j1 (show k< t0 by omega)
    push Not at c6;exact c6
  exact mem_biUnion.mpr ⟨t0,QD.mpr (by omega),Qa.mpr ⟨gk,yy,yz⟩⟩
 have xg : ∀ (S : Finset ℕ),∑ r∈S.biUnion J,δ r≤ ∑ t∈S,∑ r∈J t,δ r:=by
  intro S
  induction S using Finset.induction_on with
  | empty=>simp
  | @insert t s ht ih =>
   rw [Finset.biUnion_insert,Q4 ht]
   have hu:=Wm (s₁:=J t) (s₂:=s.biUnion J) (f:=δ)
   have hi : 0≤ ∑ r∈J t ∩ s.biUnion J,δ r :=
    snn λ r hr↦ iv r (Qa.mp (mem_inter.mp hr).1).1
   linarith
 have ph : ∑ r∈Icc pR0 R,δ r =
   ∑ r∈(Icc pR0 R).filter (λ r↦ 0< δ r),δ r:=by
  symm
  refine XH (Xi _ _) λ r hr c6↦ ?_
  have d10 : δ r≤ 0:=W0.mp (λ h↦ c6 (Qa.mpr ⟨hr,h⟩))
  exact ZD d10 (iv r hr)
 calc ∑ r∈Icc pR0 R,δ r
     = ∑ r∈(Icc pR0 R).filter (λ r↦ 0< δ r),δ r:=ph
   _ ≤ ∑ r∈(range (T+1)).biUnion J,δ r :=
       slss a49 λ r hr _↦ by
         obtain ⟨t,_,z6⟩:=mem_biUnion.mp hr
         exact iv r (Qa.mp z6).1
   _ ≤ ∑ t∈range (T+1),∑ r∈J t,δ r:=xg (range (T+1))
   _ ≤ ∑ t∈range (T+1),((J t).card:ℝ)*(320*((2:ℝ)⁻¹)^t) :=
       sls λ t _↦ (sls λ r hr↦ (Qa.mp hr).2.2).trans_eq
         (by rw [sum_const,nsmul_eq_mul])
   _ ≤ ∑ t∈range (T+1),((pBkC:ℝ)*((t+1:ℕ):ℝ))*(320*((2:ℝ)⁻¹)^t) :=
       sls λ t _↦ mlmr (by exact_mod_cast ye t) (by positivity)
   _ = 320*(pBkC:ℝ)*∑ t∈range (T+1),((t+1:ℕ):ℝ)*((2:ℝ)⁻¹)^t:=by rw [mul_sum];refine scong rfl λ _ _↦ by ring
   _ ≤ 320*(pBkC:ℝ)*4 :=
       mlml (sum_succ_mul_inv_two_pow_le (T+1)) (by positivity)
   _ = pChC:=by unfold pChC;ring
def lpf (a:ℕ):ℕ:=
 if h : a.primeFactors.Nonempty then a.primeFactors.max' h else 0
lemma lpf_mem_primeFactors {a : ℕ} (ha : 2≤ a) : lpf a∈a.primeFactors:=by
 have a6 : a.primeFactors.Nonempty:=Nat.nonempty_primeFactors.mpr (by omega)
 simp only [lpf,dif_pos a6]
 exact max'_mem _ a6
lemma le_lpf_of_mem_primeFactors {a q : ℕ} (hq : q∈a.primeFactors) : q≤ lpf a:=by
 have a6 : a.primeFactors.Nonempty:=⟨q,hq⟩
 simp only [lpf,dif_pos a6]
 exact Finset.le_max' _ q hq
lemma sum_inv_le_euler_prod (P : Finset ℕ) (hP : ∀ p∈P,p.Prime)
  (S : Finset ℕ) (hS : ∀ n∈S,0< n∧∀ p∈n.primeFactors,p∈P) :
  ∑ n∈S,(1:ℝ)/(n:ℝ)≤ ∏ p∈P,(1 - (1:ℝ)/(p:ℝ))⁻¹:=by
 set E:=S.sup id
 have a70 : ∀ n∈S,0< n∧(∀ p∈n.primeFactors,p∈P)∧(∀ p∈P,n.factorization p≤ E):=fun n hn=>by
  refine ⟨(hS n hn).1,(hS n hn).2,λ p hp↦ ?_⟩
  have a9:=hP p hp
  have b7 : p^n.factorization p ∣ n:=Nat.ordProj_dvd n p
  have m4 : p^n.factorization p≤ n:=Qc (hS n hn).1 b7
  have d09 : n.factorization p≤ 2^n.factorization p:=Xv.le
  have d08 : 2^n.factorization p≤ p^n.factorization p:=Xu a9.two_le _
  have rn : n≤ E:=le_sup (f:=id) hn
  omega
 have h1:=sum_le_euler_prod P hP E (λ n↦ (1:ℝ)/(n:ℝ))
  (λ _↦ by positivity) (by norm_num)
  (λ a b _↦ by push_cast;rw [Xs]) S a70
 refine h1.trans (Zi (λ _ _↦ snn λ _ _↦ by positivity) λ p hp↦ ?_)
 have n8 : (2:ℝ)≤ (p:ℝ):=by exact_mod_cast (hP p hp).two_le
 have o1 : (0:ℝ)≤ (1:ℝ)/(p:ℝ):=by positivity
 have c5 : (1:ℝ)/(p:ℝ)≤ 1/2:=odle (by norm_num) n8
 have t2 : ∀ m : ℕ,(1 - (1:ℝ)/(p:ℝ))*∑ e∈range m,((1:ℝ)/(p:ℝ))^e =
   1 - ((1:ℝ)/(p:ℝ))^m:=by
  intro m;induction m with
  | zero=>simp
  | succ k ih=>rw [Xc,mul_add,ih,ZW];ring
 have b9 : ∑ e∈range (E+1),(1:ℝ)/((p^e:ℕ):ℝ) =
   ∑ e∈range (E+1),((1:ℝ)/(p:ℝ))^e :=
  scong rfl λ e _↦ by rw [Nat.cast_pow,one_div_pow]
 rw [b9]
 have d2 : 0< 1 - (1:ℝ)/(p:ℝ):=by linarith
 rw [← mul_le_mul_iff_of_pos_left d2,t2 (E+1),mul_inv_cancel₀ d2.ne']
 linarith [pnn o1 (E+1)]
lemma gsf_le (A : Set ℕ) (hA : Erdos12.IsGood A) (F_sf : Finset ℕ)
  (cy : (F_sf : Set ℕ)⊆A)
  (fr : ∀ a∈F_sf,2≤ a∧2^pR0≤ lpf a∧¬ (lpf a)^2 ∣ a) :
  ∑ a∈F_sf,(1:ℝ)/(a:ℝ)≤ 2*exp 11*(2*pChC+320*640^2):=by
 set P_all : Finset ℕ:=F_sf.biUnion Nat.primeFactors
 set E:ℕ:= F_sf.sup id+1
 set R:ℕ:= Nat.log 2 (F_sf.sup id)+1
 have h6 : ∀ q∈P_all,q.Prime:=fun q hq=>by
  obtain ⟨_,_,g2⟩:=mem_biUnion.mp hq
  exact Nat.prime_of_mem_primeFactors g2
 let Ω:=P_all→Fin (E+1)
 let wQ : ℕ→Fin (E+1)→ℝ:=fun q k =>
  if (k:ℕ)< E then (1 - (1:ℝ)/(q:ℝ))*((1:ℝ)/(q:ℝ))^(k:ℕ)
  else ((1:ℝ)/(q:ℝ))^E
 have ds : ∀ q : P_all,∀ k : Fin (E+1),0≤ wQ q.1 k:=fun q k=>by
  have gn : (2:ℝ)≤ (q.1:ℝ):=by exact_mod_cast (h6 q.1 q.2).two_le
  have h1 : (1:ℝ)/(q.1:ℝ)≤ 1/2:=odle (by norm_num) gn
  dsimp only [wQ];split_ifs
  · exact mnn (by linarith) (by positivity)
  · positivity
 have s4 : ∀ q : P_all,∑ k : Fin (E+1),wQ q.1 k=1:=fun q=>by
  rw [Fin.sum_univ_castSucc]
  have b67 : wQ q.1 (Fin.last E)=((1:ℝ)/(q.1:ℝ))^E:=by simp [wQ]
  rw [b67]
  have b76 : ∑ k : Fin E,wQ q.1 k.castSucc=∑ k∈range E,(((1:ℝ)/(q.1:ℝ))^k - ((1:ℝ)/(q.1:ℝ))^(k+1)):=by
   rw [← Fin.sum_univ_eq_sum_range]
   refine scong rfl λ k _↦ ?_
   simp only [wQ,Fin.val_castSucc,Q0 k.isLt,ZW];ring
  have pg : ∀ m : ℕ,∑ k∈range m,(((1:ℝ)/(q.1:ℝ))^k - ((1:ℝ)/(q.1:ℝ))^(k+1)) =
    1 - ((1:ℝ)/(q.1:ℝ))^m:=by
   intro m;induction m with
   | zero=>simp
   | succ j ih=>rw [Xc,ih];ring
  rw [b76,pg E];ring
 have fy : ∀ q : P_all,∑ k : Fin (E+1),(if 1≤ (k:ℕ) then wQ q.1 k else 0)=(1:ℝ)/(q.1:ℝ):=fun q=>by
  have h0 : wQ q.1 0=1 - (1:ℝ)/(q.1:ℝ):=by
   have c19 : 0< E:=Wh _
   simp [wQ,c19]
  have y0:=s4 q
  rw [← ZM _ _ (mem_univ (0 : Fin (E+1))),h0] at y0
  have b9 : ∑ k : Fin (E+1),(if 1≤ (k:ℕ) then wQ q.1 k else 0) =
    ∑ k∈Finset.univ.erase (0 : Fin (E+1)),wQ q.1 k:=by
   rw [← sum_filter]
   refine scong ?_ λ _ _↦ rfl
   ext k
   simp only [mem_filter,mem_univ,true_and,mem_erase,and_true,ne_eq,Fin.ext_iff]
   exact Nat.one_le_iff_ne_zero
  rw [b9];linarith
 let μ : Ω→ℝ:=fun ω=>∏ q : P_all,wQ q.1 (ω q)
 have z1 : ∀ ω : Ω,0≤ μ ω:=fun ω=>pnnf λ q _↦ ds q (ω q)
 have ut : ∑ ω : Ω,μ ω=1:=by
  have h:=(Z9 (λ (q : P_all) (k : Fin (E+1))↦ wQ q.1 k)).symm
  simpa only [μ,s4,prod_const_one] using h
 let D_lt : Ω→ℕ→ℕ:=fun ω B=>∏ q∈P_all.attach.filter (λ q↦ q.1< B),q.1^(ω q:ℕ)
 have op : ∀ ω B,0< D_lt ω B:=fun ω B =>
  Za λ q _↦ Z2 (h6 q.1 q.2).pos _
 have wf : ∀ a∈F_sf,
   (1:ℝ)/(a:ℝ) ≤
    2*exp 11*(log ((2^(Nat.log 2 (lpf a)):ℕ):ℝ)/((2^(Nat.log 2 (lpf a)):ℕ):ℝ)) *
     ∑ ω : Ω,(if D_lt ω (lpf a)=a/lpf a then μ ω else 0):=by
  intro a ha
  have ⟨u5,qk,qo⟩:=fr a ha
  set p:=lpf a
  set d:=a/p
  set r:=Nat.log 2 p
  have a7 : p∈a.primeFactors:=lpf_mem_primeFactors u5
  have d5 : p.Prime:=Nat.prime_of_mem_primeFactors a7
  have z9 : p ∣ a:=Nat.dvd_of_mem_primeFactors a7
  have t8 : d*p=a:=QT z9
  have a3 : 0< d:=Q6 (Qc (by omega) z9) d5.pos
  have qu : ¬ p ∣ d:=fun b7=>qo (by rw [← t8,sq];exact mul_dvd_mul_right b7 p)
  have uf : ∀ q∈d.primeFactors,q∈P_all∧q< p:=fun q hq=>by
   have g2:=Nat.prime_of_mem_primeFactors hq
   have s7 : q ∣ a:=(Nat.dvd_of_mem_primeFactors hq).trans (by rw [← t8];exact Q2 d p)
   have hqa : q∈a.primeFactors:=Nat.mem_primeFactors.mpr ⟨g2,s7,by omega⟩
   have hqP : q∈P_all:=mem_biUnion.mpr ⟨a,ha,hqa⟩
   have zu : q≤ p:=le_lpf_of_mem_primeFactors hqa
   have ek : q≠p:=fun b9=>qu (b9 ▸ Nat.dvd_of_mem_primeFactors hq)
   exact ⟨hqP,by omega⟩
  have cx : ∀ q : P_all,d.factorization q.1< E:=fun q=>by
   have g2:=h6 q.1 q.2
   have h1 : q.1^d.factorization q.1≤ d:=Qc a3 (Nat.ordProj_dvd d q.1)
   have h2 : d.factorization q.1< 2^d.factorization q.1:=Nat.lt_two_pow_self
   have h3 : 2^d.factorization q.1≤ q.1^d.factorization q.1:=Xu g2.two_le _
   have h4 : d≤ a:=QW a p
   have h5 : a≤ F_sf.sup id:=le_sup (f:=id) ha
   dsimp only [E];omega
  let f_a : P_all→Fin (E+1)→ℝ:=fun q k =>
   if q.1< p then (if (k:ℕ)=d.factorization q.1 then wQ q.1 k else 0) else wQ q.1 k
  have j3 : ∀ ω : Ω,∏ q : P_all,f_a q (ω q)≤ if D_lt ω p=d then μ ω else 0:=fun ω=>by
   by_cases hev : ∀ q : P_all,q.1< p→(ω q:ℕ)=d.factorization q.1
   ·
    have bf : D_lt ω p=d:=by
     have h1 : D_lt ω p=∏ q∈P_all.filter (·< p),q^d.factorization q:=by
      dsimp only [D_lt]
      rw [pcong rfl λ q hq↦ by rw [hev q (Qa.mp hq).2]]
      refine prod_bij (λ q _↦ q.1)
       (λ q hq↦ Qa.mpr ⟨q.2,(Qa.mp hq).2⟩)
       (λ q₁ _ q₂ _ h↦ Subtype.ext h)
       (λ q hq↦ ⟨⟨q,(Qa.mp hq).1⟩,Qa.mpr ⟨Xz _ _,(Qa.mp hq).2⟩,rfl⟩)
       (λ _ _↦ rfl)
     rw [h1]
     have a2 : d.primeFactors⊆P_all.filter (·< p):=fun q hq =>
      Qa.mpr (uf q hq)
     have h2 : ∏ q∈P_all.filter (·< p),q^d.factorization q =
       ∏ q∈d.primeFactors,q^d.factorization q:=by
      symm
      refine Wk a2 λ q _ c6↦ ?_
      have h0 : d.factorization q=0:=Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using c6)
      rw [h0,pow_zero]
     rw [h2]
     exact Zw a3.ne'
    rw [Q0 bf]
    refine Zi (λ q _↦ by dsimp only [f_a];split_ifs <;> first | exact ds q (ω q) | exact ZH 0) λ q _↦ ?_
    dsimp only [f_a];split_ifs <;> first | exact le_rfl | exact ds q (ω q)
   ·
    push Not at hev
    obtain ⟨q0,mo,zv⟩:=hev
    have z3 : ∏ q : P_all,f_a q (ω q)=0 :=
     ZV (mem_univ q0) (by simp [f_a,mo,zv])
    rw [z3];split_ifs;exact z1 ω;exact ZH 0
  have vc : ∑ ω : Ω,∏ q : P_all,f_a q (ω q) =
    (∏ q∈P_all.filter (·< p),(1 - (1:ℝ)/(q:ℝ)))*((1:ℝ)/(d:ℝ)):=by
   rw [← Z9]
   have c0 : ∀ q : P_all,∑ k : Fin (E+1),f_a q k =
     if q.1< p then (1 - (1:ℝ)/(q.1:ℝ))*((1:ℝ)/(q.1:ℝ))^d.factorization q.1 else 1:=fun q=>by
    by_cases b3 : q.1< p
    ·
     simp only [f_a,Q0 b3]
     let k0 : Fin (E+1):=⟨d.factorization q.1,Nat.lt_succ_of_lt (cx q)⟩
     rw [Zp k0]
     · simp [k0,wQ,cx q]
     · intro k _ a6;rw [Qq (λ h↦ a6 (Fin.ext h))]
     · intro h;exact absurd (mem_univ k0) h
    · simp only [f_a,Qq b3];exact s4 q
   rw [pcong rfl λ q _↦ c0 q,← prod_filter]
   have y7 : ∏ q∈Finset.univ.filter (λ q : P_all↦ q.1< p),
      (1 - (1:ℝ)/(q.1:ℝ))*((1:ℝ)/(q.1:ℝ))^d.factorization q.1 =
     ∏ q∈P_all.filter (·< p),(1 - (1:ℝ)/(q:ℝ))*((1:ℝ)/(q:ℝ))^d.factorization q :=
    prod_bij (λ q _↦ q.1)
     (λ q hq↦ Qa.mpr ⟨q.2,(Qa.mp hq).2⟩)
     (λ q₁ _ q₂ _ h↦ Subtype.ext h)
     (λ q hq↦ ⟨⟨q,(Qa.mp hq).1⟩,Qa.mpr ⟨mem_univ _,(Qa.mp hq).2⟩,rfl⟩)
     (λ _ _↦ rfl)
   rw [y7,prod_mul_distrib]
   congr 1
   have a2 : d.primeFactors⊆P_all.filter (·< p):=fun q hq=>Qa.mpr (uf q hq)
   have h2 : ∏ q∈P_all.filter (·< p),((1:ℝ)/(q:ℝ))^d.factorization q =
     ∏ q∈d.primeFactors,((1:ℝ)/(q:ℝ))^d.factorization q:=by
    symm
    refine Wk a2 λ q _ c6↦ ?_
    have h0 : d.factorization q=0:=Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using c6)
    rw [h0,pow_zero]
   rw [h2]
   have h3 : ∏ q∈d.primeFactors,((1:ℝ)/(q:ℝ))^d.factorization q =
     1/((∏ q∈d.primeFactors,q^d.factorization q:ℕ):ℝ):=by
    rw [QR,one_div,← prod_inv_distrib]
    refine pcong rfl λ q _↦ by rw [Nat.cast_pow,one_div,Xo]
   have cj : ∏ q∈d.primeFactors,q^d.factorization q=d :=
    Zw a3.ne'
   rw [h3,cj]
  have qz : 1/(exp 11*log p)≤ ∏ q∈P_all.filter (·< p),(1 - (1:ℝ)/(q:ℝ)):=by
   have a2 : P_all.filter (·< p)⊆(Icc 1 p).filter Nat.Prime:=fun q hq=>by
    have h1:=Qa.mp hq
    have g2:=h6 q h1.1
    exact Qa.mpr ⟨mem_Icc.mpr ⟨g2.one_le,h1.2.le⟩,g2⟩
   have d2 : ∀ q∈(Icc 1 p).filter Nat.Prime,(0:ℝ)< 1 - (1:ℝ)/(q:ℝ):=fun q hq=>by
    have gn : (2:ℝ)≤ (q:ℝ):=by exact_mod_cast (Qa.mp hq).2.two_le
    have : (1:ℝ)/(q:ℝ)≤ 1/2:=odle (by norm_num) gn
    linarith
   have m4 : ∀ q∈(Icc 1 p).filter Nat.Prime,1 - (1:ℝ)/(q:ℝ)≤ 1:=fun q _=>by
    have : (0:ℝ)≤ (1:ℝ)/(q:ℝ):=by positivity
    linarith
   have qc : ∏ q∈(Icc 1 p).filter Nat.Prime,(1 - (1:ℝ)/(q:ℝ)) ≤
     ∏ q∈P_all.filter (·< p),(1 - (1:ℝ)/(q:ℝ)):=by
    rw [← prod_sdiff a2]
    have b29 : ∏ q∈(Icc 1 p).filter Nat.Prime \ P_all.filter (·< p),(1 - (1:ℝ)/(q:ℝ))≤ 1 :=
     prod_le_one (λ q hq↦ (d2 q (Xb.mp hq).1).le)
      (λ q hq↦ m4 q (Xb.mp hq).1)
    have f5 : 0≤ ∏ q∈P_all.filter (·< p),(1 - (1:ℝ)/(q:ℝ)) :=
     pnnf λ q hq↦ (d2 q (a2 hq)).le
    nlinarith
   have f04:=mert_le p d5.two_le
   have n7 : 0< ∏ q∈(Icc 1 p).filter Nat.Prime,(1 - (1:ℝ)/(q:ℝ)) :=
    Za d2
   have cc : (∏ q∈(Icc 1 p).filter Nat.Prime,(1 - (1:ℝ)/(q:ℝ)))⁻¹≤ exp 11*log p:=by rwa [← prod_inv_distrib]
   have h1 : 1/(exp 11*log p)≤ ∏ q∈(Icc 1 p).filter Nat.Prime,(1 - (1:ℝ)/(q:ℝ)):=by
    rw [one_div,inv_le_comm₀ (QU (QY 11) (QK (by exact_mod_cast d5.one_lt))) n7]
    exact cc
   exact h1.trans qc
  have qd : (1/(exp 11*log p))*(1/(d:ℝ)) ≤
    ∑ ω : Ω,(if D_lt ω p=d then μ ω else 0):=by
   calc (1/(exp 11*log p))*(1/(d:ℝ))
       ≤ (∏ q∈P_all.filter (·< p),(1 - (1:ℝ)/(q:ℝ)))*(1/(d:ℝ)) :=
         mlmr qz (by positivity)
     _ = ∑ ω : Ω,∏ q : P_all,f_a q (ω q):=vc.symm
     _ ≤ ∑ ω : Ω,(if D_lt ω p=d then μ ω else 0):=sls λ ω _↦ j3 ω
  have b38 : pR0≤ r:=Ws (by norm_num) qk
  have v0 : 1≤ r:=QM (by have:=primeChainR0_ge_two;omega) b38
  have fx : 2^r≤ p:=Xt 2 d5.ne_zero
  have c41 : p< 2^(r+1):=Zs (by norm_num) p
  have qj : p≤ (2^r)^2:=by
   have h1 : 2^(r+1)≤ (2^r)^2:=by
    rw [XY,sq]
    exact Qm (2^r) (QM (by norm_num : 2≤ 2^1) (Ql (by norm_num) v0))
   omega
  have i6 : (0:ℝ)< ((2^r:ℕ):ℝ):=by positivity
  have b6 : (0:ℝ)< (p:ℝ):=by exact_mod_cast d5.pos
  have o7 : (0:ℝ)< (d:ℝ):=by exact_mod_cast a3
  have cw : 0< log p:=QK (by exact_mod_cast d5.one_lt)
  have d03 : log p≤ 2*log ((2^r:ℕ):ℝ):=by
   calc log p≤ log (((2^r:ℕ):ℝ)^(2:ℕ)) :=
         QQ b6 (by exact_mod_cast qj)
     _ = 2*log ((2^r:ℕ):ℝ):=by rw [XG];norm_num
  have s9 : 0< log ((2^r:ℕ):ℝ):=by
   have : (1:ℝ)< ((2^r:ℕ):ℝ):=by
    have b3 : 1< 2^r:=Qd (by norm_num : 1< 2^1) (Ql (by norm_num) v0)
    exact_mod_cast b3
   exact QK this
  have haR : (a:ℝ)=(d:ℝ)*(p:ℝ):=by exact_mod_cast t8.symm
  have a52 : (1:ℝ)/(a:ℝ) ≤
    2*exp 11*(log ((2^r:ℕ):ℝ)/((2^r:ℕ):ℝ)) *
     ((1/(exp 11*log p))*(1/(d:ℝ))):=by
   rw [haR]
   have h1 : (p:ℝ)⁻¹≤ (((2^r:ℕ):ℝ))⁻¹:=inv_anti₀ i6 (by exact_mod_cast fx)
   have h2 : (1:ℝ)≤ 2*log ((2^r:ℕ):ℝ)/log p:=by rw [le_div_iff₀ cw];linarith
   have h3 : (1:ℝ)/((d:ℝ)*(p:ℝ))≤ (1/(d:ℝ))*(1/((2^r:ℕ):ℝ)):=by rw [Xs];exact odle (QU o7 i6) (mlml (by exact_mod_cast fx) o7.le)
   have h4:=mlm h2 h3 (by positivity) (by positivity)
   have wv : exp 11≠0:=(QY 11).ne'
   have b9 : (2*log ((2^r:ℕ):ℝ)/log p)*((1/(d:ℝ))*(1/((2^r:ℕ):ℝ))) =
     2*exp 11*(log ((2^r:ℕ):ℝ)/((2^r:ℕ):ℝ)) *
      ((1/(exp 11*log p))*(1/(d:ℝ))):=by
    field_simp [wv,cw.ne',i6.ne',o7.ne']
   linarith [h4,b9]
  exact a52.trans (mlml qd (by positivity))
 let Q_r : ℕ→Finset P_all:=fun r=>P_all.attach.filter (λ q↦ 2^r≤ q.1∧q.1< 2^(r+1))
 let t_r : Ω→ℕ→ℕ:=fun ω r=>((Q_r r).filter (λ q↦ 1≤ (ω q:ℕ))).card
 let S_r : Ω→ℕ→Finset ℕ:=fun ω r =>
  ((Icc (2^r) (2^(r+1) - 1)).filter Nat.Prime).filter (λ p↦ D_lt ω p*p∈F_sf)
 let S0 : Ω→ℕ→Finset ℕ:=fun ω r=>(S_r ω r).filter (λ p↦ D_lt ω p=D_lt ω (2^r))
 let S1 : Ω→ℕ→Finset ℕ:=fun ω r=>(S_r ω r).filter (λ p↦ D_lt ω p=D_lt ω (2^(r+1)))
 let P_star : Ω→ℕ→Finset ℕ:=fun ω r =>
  if r∈Icc pR0 R∧t_r ω r≤ 1 then
   (if (S1 ω r).card≤ (S0 ω r).card then S0 ω r else S1 ω r)
  else ∅
 have dc : ∀ ω : Ω,∀ r∈Icc pR0 R,t_r ω r≤ 1 →
   ((S_r ω r).card:ℝ)≤ 2*((P_star ω r).card:ℝ):=by
  intro ω r hr cs
  have a2 : S_r ω r⊆S0 ω r ∪ S1 ω r:=by
   intro p hp
   have a7:=Qa.mp (Qa.mp hp).1
   have f8:=mem_Icc.mp a7.1
   have tx : p< 2^(r+1):=by have : 1≤ 2^(r+1):=Zj _ 2 (by norm_num);omega
   by_cases j1 : ∃ q∈Q_r r,q.1< p∧1≤ (ω q:ℕ)
   ·
    obtain ⟨q0,b47,mo,vo⟩:=j1
    have bf : D_lt ω p=D_lt ω (2^(r+1)):=by
     dsimp only [D_lt]
     refine Wk (λ q hq↦ Qa.mpr ⟨(Qa.mp hq).1,Z4 (Qa.mp hq).2 tx⟩) ?_
     intro q hq c6
     have di : q.1< 2^(r+1):=(Qa.mp hq).2
     have vl : p≤ q.1:=W0.mp (λ b3↦ c6 (Qa.mpr ⟨Xz _ _,b3⟩))
     have pz : q∈Q_r r:=Qa.mpr ⟨Xz _ _,QM f8.1 vl,di⟩
     have b45 : q≠q0:=fun b9=>by subst b9;omega
     have yi : (ω q:ℕ)=0:=by
      by_contra f37
      have m6 : 1≤ (ω q:ℕ):=by omega
      have z8 : ({q0,q} : Finset P_all)⊆(Q_r r).filter (λ x↦ 1≤ (ω x:ℕ)):=by
       intro x hx;simp only [mem_insert,Qv] at hx
       rcases hx with rfl | rfl
       · exact Qa.mpr ⟨b47,vo⟩
       · exact Qa.mpr ⟨pz,m6⟩
      have od : 2≤ t_r ω r:=by
       have h1:=Qu z8
       rw [card_pair (Ne.symm b45)] at h1;exact h1
      omega
     rw [yi,pow_zero]
    exact mem_union_right _ (Qa.mpr ⟨hp,bf⟩)
   ·
    push Not at j1
    have bf : D_lt ω p=D_lt ω (2^r):=by
     dsimp only [D_lt];symm
     refine Wk (λ q hq↦ Qa.mpr ⟨(Qa.mp hq).1,Qd (Qa.mp hq).2 f8.1⟩) ?_
     intro q hq c6
     have di : q.1< p:=(Qa.mp hq).2
     have b46 : 2^r≤ q.1:=W0.mp (λ b3↦ c6 (Qa.mpr ⟨Xz _ _,b3⟩))
     have pz : q∈Q_r r:=Qa.mpr ⟨Xz _ _,b46,Z4 di tx⟩
     have jx:=j1 q pz di
     have yi : (ω q:ℕ)=0:=by omega
     rw [yi,pow_zero]
    exact mem_union_left _ (Qa.mpr ⟨hp,bf⟩)
  have e5 : (S_r ω r).card≤ 2*(P_star ω r).card:=by
   have hu:=(Qu a2).trans (card_union_le _ _)
   dsimp only [P_star]
   rw [Q0 ⟨hr,cs⟩]
   split_ifs <;> omega
  exact_mod_cast e5
 have fn : ∀ ω : Ω,
   ∑ r∈Icc pR0 R,
    ((P_star ω r).card:ℝ)*log ((2^r:ℕ):ℝ)/((2^r:ℕ):ℝ)≤ pChC:=by
  intro ω
  refine pc_bd (P_star ω) ?_ ?_ R
  ·
   intro r p hp
   dsimp only [P_star] at hp
   split_ifs at hp with h1 h2
   · exact (Qa.mp (Qa.mp hp).1).1
   · exact (Qa.mp (Qa.mp hp).1).1
   · exact absurd hp (notMem_empty p)
  ·
   intro r s hrs p hp q₁ g1 q₂ i7 b7
   have d15 : ∀ k x,x∈P_star ω k →
     ∃ B : ℕ,(B=2^k∨B=2^(k+1))∧x∈Icc (2^k) (2^(k+1) - 1) ∧
      D_lt ω x=D_lt ω B∧D_lt ω B*x∈A:=by
    intro k x hx
    dsimp only [P_star] at hx
    split_ifs at hx with h1 h2
    ·
     have n4:=Qa.mp hx;have q7:=Qa.mp n4.1
     refine ⟨2^k,Or.inl rfl,(Qa.mp q7.1).1,n4.2,cy ?_⟩
     rw [← n4.2];exact q7.2
    ·
     have n4:=Qa.mp hx;have q7:=Qa.mp n4.1
     refine ⟨2^(k+1),Or.inr rfl,(Qa.mp q7.1).1,n4.2,cy ?_⟩
     rw [← n4.2];exact q7.2
    · exact absurd hx (notMem_empty x)
   obtain ⟨B_r,a90,f8,_,hAp⟩:=d15 r p hp
   have vj : ∃ B_s : ℕ,(B_s=2^s∨B_s=2^(s+1)) ∧
     q₁∈Icc (2^s) (2^(s+1) - 1)∧q₂∈Icc (2^s) (2^(s+1) - 1) ∧
     D_lt ω B_s*q₁∈A∧D_lt ω B_s*q₂∈A:=by
    dsimp only [P_star] at g1 i7
    split_ifs at g1 i7 with h1 h2
    ·
     have oy:=Qa.mp g1;have ox:=Qa.mp oy.1
     have ow:=Qa.mp i7;have ov:=Qa.mp ow.1
     exact ⟨2^s,Or.inl rfl,(Qa.mp ox.1).1,(Qa.mp ov.1).1,
      cy (oy.2 ▸ ox.2),cy (ow.2 ▸ ov.2)⟩
    ·
     have oy:=Qa.mp g1;have ox:=Qa.mp oy.1
     have ow:=Qa.mp i7;have ov:=Qa.mp ow.1
     exact ⟨2^(s+1),Or.inr rfl,(Qa.mp ox.1).1,(Qa.mp ov.1).1,
      cy (oy.2 ▸ ox.2),cy (ow.2 ▸ ov.2)⟩
    · exact absurd g1 (notMem_empty q₁)
   obtain ⟨B_s,a89,ej,ei,d51,d50⟩:=vj
   have os : B_r≤ B_s:=by
    have h1 : 2^(r+1)≤ 2^s:=Ql (by norm_num) (by omega)
    have h2 : 2^r≤ 2^(r+1):=Ql (by norm_num) (by omega)
    have h3 : 2^s≤ 2^(s+1):=Ql (by norm_num) (by omega)
    rcases a90 with rfl | rfl <;> rcases a89 with rfl | rfl <;> omega
   have be : D_lt ω B_r ∣ D_lt ω B_s :=
    QC _ _ _ λ q hq ↦
     Qa.mpr ⟨(Qa.mp hq).1,Qd (Qa.mp hq).2 os⟩
   have iu : 0< D_lt ω B_r:=op ω B_r
   have it : 0< D_lt ω B_s:=op ω B_s
   have cz : D_lt ω B_r≤ D_lt ω B_s:=Qc it be
   have qi : p< q₁:=by
    have h1:=(mem_Icc.mp f8).2;have h2:=(mem_Icc.mp ej).1
    have h3 : 2^(r+1)≤ 2^s:=Ql (by norm_num) (by omega)
    have h4 : 1≤ 2^(r+1):=Zj _ 2 (by norm_num)
    omega
   have qh : p< q₂:=by
    have h1:=(mem_Icc.mp f8).2;have h2:=(mem_Icc.mp ei).1
    have h3 : 2^(r+1)≤ 2^s:=Ql (by norm_num) (by omega)
    have h4 : 1≤ 2^(r+1):=Zj _ 2 (by norm_num)
    omega
   have jx : D_lt ω B_r*p< D_lt ω B_s*q₁ :=
    Qd (XM qi iu) (Qm q₁ cz)
   have rf : D_lt ω B_r*p< D_lt ω B_s*q₂ :=
    Qd (XM qh iu) (Qm q₂ cz)
   have b86 : D_lt ω B_r*p ∣ D_lt ω B_s*q₁+D_lt ω B_s*q₂:=by
    rw [← mul_add]
    exact mul_dvd_mul be b7
   have d22:=hA.2 (D_lt ω B_r*p) hAp (D_lt ω B_s*q₁) d51 (D_lt ω B_s*q₂) d50 b86 jx rf
   exact ZP it d22
 have xe : ∀ r∈Icc pR0 R,
   ∑ ω : Ω,(if 2≤ t_r ω r then μ ω else 0)≤ (640:ℝ)^2*((1:ℝ)/(r:ℝ)^2):=by
  intro r hr
  have x7 : ∀ ω : Ω,(if 2≤ t_r ω r then μ ω else 0) ≤
    ∑ q₁∈Q_r r,∑ q₂∈(Q_r r).erase q₁,(if 1≤ (ω q₁:ℕ)∧1≤ (ω q₂:ℕ) then μ ω else 0):=fun ω=>by
   by_cases h2 : 2≤ t_r ω r
   ·
    rw [Q0 h2]
    set S:=(Q_r r).filter (λ q↦ 1≤ (ω q:ℕ))
    have hSc : S.card=t_r ω r:=rfl
    have c05 : S.Nonempty:=card_pos.mp (by omega)
    obtain ⟨q₁,g1⟩:=c05
    have a68 : (S.erase q₁).Nonempty:=card_pos.mp (by rw [card_erase_of_mem g1];omega)
    obtain ⟨q₂,i7⟩:=a68
    have b41 : q₁∈Q_r r:=(Qa.mp g1).1
    have b42 : 1≤ (ω q₁:ℕ):=(Qa.mp g1).2
    have zt : q₂≠q₁:=(ZA.mp i7).1
    have tu : q₂∈S:=(ZA.mp i7).2
    have b39 : q₂∈(Q_r r).erase q₁:=ZA.mpr ⟨zt,(Qa.mp tu).1⟩
    have b40 : 1≤ (ω q₂:ℕ):=(Qa.mp tu).2
    have h1 : μ ω≤ ∑ q₂'∈(Q_r r).erase q₁,(if 1≤ (ω q₁:ℕ)∧1≤ (ω q₂':ℕ) then μ ω else 0):=by
     have hs:=QV
      (f:=fun q₂'=>if 1≤ (ω q₁:ℕ)∧1≤ (ω q₂':ℕ) then μ ω else 0)
      (λ _ _↦ by split_ifs;exact z1 ω;exact ZH 0) b39
     rwa [Q0 ⟨b42,b40⟩] at hs
    have h2':=QV
     (f:=fun q₁'=>∑ q₂'∈(Q_r r).erase q₁',(if 1≤ (ω q₁':ℕ)∧1≤ (ω q₂':ℕ) then μ ω else 0))
     (λ _ _↦ snn λ _ _↦ by split_ifs;exact z1 ω;exact ZH 0) b41
    exact h1.trans h2'
   ·
    rw [Qq h2]
    exact snn λ _ _↦ snn λ _ _↦ by split_ifs;exact z1 ω;exact ZH 0
  have jn : ∀ q₁∈Q_r r,∀ q₂∈(Q_r r).erase q₁,
    ∑ ω : Ω,(if 1≤ (ω q₁:ℕ)∧1≤ (ω q₂:ℕ) then μ ω else 0) =
     ((1:ℝ)/(q₁.1:ℝ))*((1:ℝ)/(q₂.1:ℝ)):=fun q₁ _ q₂ i7=>by
   have a6 : q₁≠q₂:=(ZA.mp i7).1.symm
   let g : P_all→Fin (E+1)→ℝ:=fun q k =>
    if q=q₁∨q=q₂ then (if 1≤ (k:ℕ) then wQ q.1 k else 0) else wQ q.1 k
   have c0 : ∀ ω : Ω,(if 1≤ (ω q₁:ℕ)∧1≤ (ω q₂:ℕ) then μ ω else 0)=∏ q : P_all,g q (ω q):=fun ω=>by
    by_cases bj : 1≤ (ω q₁:ℕ)∧1≤ (ω q₂:ℕ)
    ·
     rw [Q0 bj]
     refine pcong rfl λ q _↦ ?_
     dsimp only [g];split_ifs with hq b3
     · rfl
     · exfalso;rcases hq with rfl | rfl;exact b3 bj.1;exact b3 bj.2
     · rfl
    ·
     rw [Qq bj];symm
     by_cases h1 : 1≤ (ω q₁:ℕ)
     ·
      have h2 : ¬ 1≤ (ω q₂:ℕ):=fun h=>bj ⟨h1,h⟩
      exact ZV (mem_univ q₂) (by simp [g,h2])
     · exact ZV (mem_univ q₁) (by simp [g,h1])
   rw [scong rfl λ ω _↦ c0 ω,← Z9]
   have sc : ∀ q : P_all,∑ k : Fin (E+1),g q k =
     if q=q₁∨q=q₂ then (1:ℝ)/(q.1:ℝ) else 1:=fun q=>by
    dsimp only [g];split_ifs with hq
    · exact fy q
    · exact s4 q
   rw [pcong rfl λ q _↦ sc q,← prod_filter]
   have c80 : Finset.univ.filter (λ q : P_all↦ q=q₁∨q=q₂)={q₁,q₂}:=by ext q;simp
   rw [c80,prod_pair a6]
  have xq : ∑ q∈Q_r r,(1:ℝ)/(q.1:ℝ)≤ 640/(r:ℝ):=by
   set Qr_nat : Finset ℕ:=(Q_r r).image Subtype.val
   have xr : Qr_nat⊆(Icc (2^r) (2*2^r)).filter Nat.Prime:=fun q hq=>by
    obtain ⟨⟨q',hq'P⟩,hq'mem,rfl⟩:=QE.mp hq
    have hb:=(Qa.mp hq'mem).2
    have h2r : 2^(r+1)=2*2^r:=by ring
    exact Qa.mpr ⟨mem_Icc.mpr ⟨hb.1,by omega⟩,h6 q' hq'P⟩
   have t9 : pM0≤ 2^r :=
    primeChainM0_le_two_pow_R0.trans (Ql (by norm_num) (mem_Icc.mp hr).1)
   have f10:=pdd_le (2^r) t9 Qr_nat xr
   have sm : (Q_r r).card=Qr_nat.card :=
    (Xr _ Subtype.val_injective).symm
   have d98 : 2≤ r:=QM primeChainR0_ge_two (mem_Icc.mp hr).1
   have eh : (0:ℝ)< (r:ℝ):=by exact_mod_cast (by omega : 0< r)
   have d06 : (1:ℝ)/2≤ log 2:=by linarith [W3]
   have a18 : (r:ℝ)/2≤ log ((2^r:ℕ):ℝ):=by rw [Nat.cast_pow,Nat.cast_ofNat,XG];nlinarith
   have i6 : (0:ℝ)< ((2^r:ℕ):ℝ):=by positivity
   calc ∑ q∈Q_r r,(1:ℝ)/(q.1:ℝ)
       ≤ ∑ _q∈Q_r r,(1:ℝ)/((2^r:ℕ):ℝ) :=
         sls λ q hq↦ odle i6 (by exact_mod_cast (Qa.mp hq).2.1)
     _ = ((Qr_nat.card:ℝ)/((2^r:ℕ):ℝ)):=by rw [sum_const,nsmul_eq_mul,sm];ring
     _ ≤ 320/log ((2^r:ℕ):ℝ):=by
         rw [le_div_iff₀ (by linarith)];linarith [show (Qr_nat.card:ℝ)/((2^r:ℕ):ℝ)*log ((2^r:ℕ):ℝ) =
           (Qr_nat.card:ℝ)*log ((2^r:ℕ):ℝ)/((2^r:ℕ):ℝ) by ring]
     _ ≤ 320/((r:ℝ)/2):=dldl (by norm_num) (by positivity) a18
     _ = 640/(r:ℝ):=by ring
  calc ∑ ω : Ω,(if 2≤ t_r ω r then μ ω else 0)
      ≤ ∑ ω : Ω,∑ q₁∈Q_r r,∑ q₂∈(Q_r r).erase q₁,(if 1≤ (ω q₁:ℕ)∧1≤ (ω q₂:ℕ) then μ ω else 0) :=
        sls λ ω _↦ x7 ω
    _ = ∑ q₁∈Q_r r,∑ q₂∈(Q_r r).erase q₁,∑ ω : Ω,(if 1≤ (ω q₁:ℕ)∧1≤ (ω q₂:ℕ) then μ ω else 0):=by rw [sum_comm];refine scong rfl λ _ _↦ sum_comm
    _ = ∑ q₁∈Q_r r,∑ q₂∈(Q_r r).erase q₁,((1:ℝ)/(q₁.1:ℝ))*((1:ℝ)/(q₂.1:ℝ)) :=
        scong rfl λ q₁ g1↦ scong rfl λ q₂ i7↦ jn q₁ g1 q₂ i7
    _ ≤ ∑ q₁∈Q_r r,∑ q₂∈Q_r r,((1:ℝ)/(q₁.1:ℝ))*((1:ℝ)/(q₂.1:ℝ)) :=
        sls λ q₁ _↦ slss (erase_subset _ _) λ _ _ _↦ by positivity
    _ = (∑ q∈Q_r r,(1:ℝ)/(q.1:ℝ))^2:=by rw [sq,sum_mul];refine scong rfl λ _ _↦ (mul_sum _ _ _).symm
    _ ≤ (640/(r:ℝ))^2:=plpl (snn λ _ _↦ by positivity) xq 2
    _ = (640:ℝ)^2*((1:ℝ)/(r:ℝ)^2):=by ring
 have rt : ∀ ω : Ω,
   ∑ a∈F_sf,(log ((2^(Nat.log 2 (lpf a)):ℕ):ℝ)/((2^(Nat.log 2 (lpf a)):ℕ):ℝ)) *
     (if D_lt ω (lpf a)=a/lpf a then (1:ℝ) else 0) ≤
    2*pChC+∑ r∈Icc pR0 R,(if 2≤ t_r ω r then (320:ℝ) else 0):=by
  intro ω
  have wg : ∀ a∈F_sf,Nat.log 2 (lpf a)∈Icc pR0 R:=fun a ha=>by
   have ⟨u5,qk,_⟩:=fr a ha
   have u3 : pR0≤ Nat.log 2 (lpf a):=Ws (by norm_num) qk
   have c90 : lpf a≤ F_sf.sup id :=
    (Qc (by omega) (Nat.dvd_of_mem_primeFactors (lpf_mem_primeFactors u5))).trans (le_sup (f:=id) ha)
   have u4 : Nat.log 2 (lpf a)≤ R:=(W6 c90).trans (Wr _)
   exact mem_Icc.mpr ⟨u3,u4⟩
  rw [← Q1 wg]
  have ws : ∀ r∈Icc pR0 R,
    ∑ a∈F_sf.filter (λ a↦ Nat.log 2 (lpf a)=r),
      (log ((2^(Nat.log 2 (lpf a)):ℕ):ℝ)/((2^(Nat.log 2 (lpf a)):ℕ):ℝ)) *
       (if D_lt ω (lpf a)=a/lpf a then (1:ℝ) else 0) ≤
     2*(((P_star ω r).card:ℝ)*log ((2^r:ℕ):ℝ)/((2^r:ℕ):ℝ)) +
      (if 2≤ t_r ω r then (320:ℝ) else 0):=by
   intro r hr
   have i6 : (0:ℝ)< ((2^r:ℕ):ℝ):=by positivity
   have m3 : 0≤ log ((2^r:ℕ):ℝ) :=
    Q8 (by exact_mod_cast Zj r 2 (by norm_num))
   have c3 : ∑ a∈F_sf.filter (λ a↦ Nat.log 2 (lpf a)=r),
      (log ((2^(Nat.log 2 (lpf a)):ℕ):ℝ)/((2^(Nat.log 2 (lpf a)):ℕ):ℝ)) *
       (if D_lt ω (lpf a)=a/lpf a then (1:ℝ) else 0) =
     (((F_sf.filter (λ a↦ Nat.log 2 (lpf a)=r)).filter (λ a↦ D_lt ω (lpf a)=a/lpf a)).card:ℝ) *
      log ((2^r:ℕ):ℝ)/((2^r:ℕ):ℝ):=by
    rw [scong rfl λ a ha↦ by rw [(Qa.mp ha).2]]
    rw [← mul_sum,← sum_filter,sum_const,nsmul_eq_mul];ring
   rw [c3]
   have g9 : ((F_sf.filter (λ a↦ Nat.log 2 (lpf a)=r)).filter (λ a↦ D_lt ω (lpf a)=a/lpf a)).card ≤
     (S_r ω r).card:=by
    refine card_le_card_of_injOn lpf ?_ ?_
    ·
     intro a ha
     simp only [XQ,S_r,mem_filter] at ha ⊢
     have ⟨⟨haF,hlog_eq⟩,hDeq⟩:=ha
     have u5:=(fr a haF).1
     have a7:=lpf_mem_primeFactors u5
     have d5:=Nat.prime_of_mem_primeFactors a7
     have z9:=Nat.dvd_of_mem_primeFactors a7
     have b02 : 2^r≤ lpf a:=by rw [← hlog_eq];exact Xt 2 d5.ne_zero
     have b3 : lpf a< 2^(r+1):=by rw [← hlog_eq];exact Zs (by norm_num) (lpf a)
     have i2 : D_lt ω (lpf a)*lpf a=a:=by rw [hDeq];exact QT z9
     exact ⟨⟨mem_Icc.mpr ⟨b02,by omega⟩,d5⟩,i2.symm ▸ haF⟩
    ·
     intro a₁ ha₁ a₂ ha₂ b9
     simp only [XQ,mem_filter] at ha₁ ha₂
     have ii:=Nat.dvd_of_mem_primeFactors (lpf_mem_primeFactors (fr a₁ ha₁.1.1).1)
     have nz:=Nat.dvd_of_mem_primeFactors (lpf_mem_primeFactors (fr a₂ ha₂.1.1).1)
     calc a₁=(a₁/lpf a₁)*lpf a₁:=(QT ii).symm
       _ = D_lt ω (lpf a₁)*lpf a₁:=by rw [← ha₁.2]
       _ = D_lt ω (lpf a₂)*lpf a₂:=by rw [b9]
       _ = (a₂/lpf a₂)*lpf a₂:=by rw [ha₂.2]
       _ = a₂:=QT nz
   have a67 : (((F_sf.filter (λ a↦ Nat.log 2 (lpf a)=r)).filter (λ a↦ D_lt ω (lpf a)=a/lpf a)).card:ℝ) *
      log ((2^r:ℕ):ℝ)/((2^r:ℕ):ℝ) ≤
     ((S_r ω r).card:ℝ)*log ((2^r:ℕ):ℝ)/((2^r:ℕ):ℝ) :=
    dldr (mlmr (by exact_mod_cast g9) m3) i6.le
   refine a67.trans ?_
   by_cases ht2 : 2≤ t_r ω r
   ·
    rw [Q0 ht2]
    have t9 : pM0≤ 2^r :=
     primeChainM0_le_two_pow_R0.trans (Ql (by norm_num) (mem_Icc.mp hr).1)
    have xn : S_r ω r⊆(Icc (2^r) (2*2^r)).filter Nat.Prime:=fun p hp=>by
     have h:=Qa.mp (Qa.mp hp).1
     have hb:=mem_Icc.mp h.1
     have h2r : 2^(r+1)=2*2^r:=by ring
     exact Qa.mpr ⟨mem_Icc.mpr ⟨hb.1,by omega⟩,h.2⟩
    have d55:=pdd_le (2^r) t9 (S_r ω r) xn
    have f5 : 0≤ 2*(((P_star ω r).card:ℝ)*log ((2^r:ℕ):ℝ)/((2^r:ℕ):ℝ)) :=
     mnn (by norm_num) (dnn (mnn (ncnn _) m3) i6.le)
    linarith only [d55,f5]
   ·
    rw [Qq ht2,add_zero]
    have h2P:=dc ω r hr (by omega)
    have b1:=dldr (mlmr h2P m3) i6.le
    linarith [show 2*((P_star ω r).card:ℝ)*log ((2^r:ℕ):ℝ)/((2^r:ℕ):ℝ) =
     2*(((P_star ω r).card:ℝ)*log ((2^r:ℕ):ℝ)/((2^r:ℕ):ℝ)) by ring]
  calc ∑ r∈Icc pR0 R,
          ∑ a∈F_sf.filter (λ a↦ Nat.log 2 (lpf a)=r),
            (log ((2^(Nat.log 2 (lpf a)):ℕ):ℝ)/((2^(Nat.log 2 (lpf a)):ℕ):ℝ)) *
              (if D_lt ω (lpf a)=a/lpf a then (1:ℝ) else 0)
      ≤ ∑ r∈Icc pR0 R,
          (2*(((P_star ω r).card:ℝ)*log ((2^r:ℕ):ℝ)/((2^r:ℕ):ℝ)) +
            (if 2≤ t_r ω r then (320:ℝ) else 0)):=sls ws
    _ = 2*(∑ r∈Icc pR0 R,
            ((P_star ω r).card:ℝ)*log ((2^r:ℕ):ℝ)/((2^r:ℕ):ℝ)) +
          ∑ r∈Icc pR0 R,(if 2≤ t_r ω r then (320:ℝ) else 0):=by
        rw [sum_add_distrib,← mul_sum]
    _ ≤ 2*pChC+∑ r∈Icc pR0 R,(if 2≤ t_r ω r then (320:ℝ) else 0) :=
        ala (mlml (fn ω) (by norm_num)) le_rfl
 have ob : ∑ ω : Ω,μ ω*∑ r∈Icc pR0 R,(if 2≤ t_r ω r then (320:ℝ) else 0) ≤
   320*640^2:=by
  have h9 : ∑ ω : Ω,μ ω*∑ r∈Icc pR0 R,(if 2≤ t_r ω r then (320:ℝ) else 0) =
    ∑ r∈Icc pR0 R,320*∑ ω : Ω,(if 2≤ t_r ω r then μ ω else 0):=by
   simp_rw [mul_sum]
   rw [sum_comm]
   refine scong rfl λ r _↦ ?_
   refine scong rfl λ ω _↦ by split_ifs <;> ring
  rw [h9]
  have je : Icc pR0 R⊆Icc 2 R:=fun r hr =>
   mem_Icc.mpr ⟨QM primeChainR0_ge_two (mem_Icc.mp hr).1,(mem_Icc.mp hr).2⟩
  calc ∑ r∈Icc pR0 R,320*∑ ω : Ω,(if 2≤ t_r ω r then μ ω else 0)
      ≤ ∑ r∈Icc pR0 R,320*((640:ℝ)^2*((1:ℝ)/(r:ℝ)^2)) :=
        sls λ r hr↦ mlml (xe r hr) (by norm_num)
    _ = 320*(640:ℝ)^2*∑ r∈Icc pR0 R,(1:ℝ)/(r:ℝ)^2:=by rw [mul_sum];refine scong rfl λ _ _↦ by ring
    _ ≤ 320*(640:ℝ)^2*∑ r∈Icc 2 R,(1:ℝ)/(r:ℝ)^2 :=
        mlml (slss je λ _ _ _↦ by positivity) (by norm_num)
    _ ≤ 320*(640:ℝ)^2*1:=mlml (sI2 R) (by norm_num)
    _ = 320*640^2:=by ring
 calc ∑ a∈F_sf,(1:ℝ)/(a:ℝ)
     ≤ ∑ a∈F_sf,2*exp 11 *
         (log ((2^(Nat.log 2 (lpf a)):ℕ):ℝ)/((2^(Nat.log 2 (lpf a)):ℕ):ℝ)) *
         ∑ ω : Ω,(if D_lt ω (lpf a)=a/lpf a then μ ω else 0):=sls wf
   _ = 2*exp 11*∑ ω : Ω,μ ω *
         ∑ a∈F_sf,(log ((2^(Nat.log 2 (lpf a)):ℕ):ℝ)/((2^(Nat.log 2 (lpf a)):ℕ):ℝ)) *
           (if D_lt ω (lpf a)=a/lpf a then (1:ℝ) else 0):=by
       rw [mul_sum]
       have h1 : ∀ a∈F_sf,
           2*exp 11*(log ((2^(Nat.log 2 (lpf a)):ℕ):ℝ)/((2^(Nat.log 2 (lpf a)):ℕ):ℝ)) *
               ∑ ω : Ω,(if D_lt ω (lpf a)=a/lpf a then μ ω else 0) =
           ∑ ω : Ω,2*exp 11*(μ ω *
             ((log ((2^(Nat.log 2 (lpf a)):ℕ):ℝ)/((2^(Nat.log 2 (lpf a)):ℕ):ℝ)) *
               (if D_lt ω (lpf a)=a/lpf a then (1:ℝ) else 0))):=fun a _=>by
         rw [mul_sum];refine scong rfl λ ω _↦ by split_ifs <;> ring
       rw [scong rfl h1,sum_comm]
       refine scong rfl λ ω _↦ ?_
       rw [mul_sum,mul_sum]
   _ ≤ 2*exp 11*∑ ω : Ω,μ ω *
         (2*pChC+∑ r∈Icc pR0 R,(if 2≤ t_r ω r then (320:ℝ) else 0)) :=
       mlml (sls λ ω _↦ mlml (rt ω) (z1 ω)) (by positivity)
   _ = 2*exp 11*((∑ ω : Ω,μ ω)*(2*pChC) +
         ∑ ω : Ω,μ ω*∑ r∈Icc pR0 R,(if 2≤ t_r ω r then (320:ℝ) else 0)):=by
       congr 1;simp_rw [mul_add];rw [sum_add_distrib,← sum_mul]
   _ ≤ 2*exp 11*(2*pChC+320*640^2):=by
       rw [ut,one_mul]
       exact mlml (ala le_rfl ob) (by positivity)
noncomputable def erdos12TotalC:ℝ:=
 1+(∏ p∈(Icc 1 (2^pR0)).filter Nat.Prime,(1 - (1:ℝ)/(p:ℝ))⁻¹) +
  6*exp 11+2*exp 11*(2*pChC+320*640^2)
lemma good_finset_recip_sum_le (A : Set ℕ) (hA : Erdos12.IsGood A) (F : Finset ℕ) (cy : (F : Set ℕ)⊆A) :
  ∑ a∈F,(1:ℝ)/(a:ℝ)≤ erdos12TotalC:=by
 set F_lt2:=F.filter (·< 2)
 set F_ge2:=F.filter (λ a↦ ¬ a< 2)
 have d65 : ∑ a∈F,(1:ℝ)/(a:ℝ) =
   (∑ a∈F_lt2,(1:ℝ)/(a:ℝ))+(∑ a∈F_ge2,(1:ℝ)/(a:ℝ)) :=
  (QN F (·< 2) _).symm
 have d70 : ∑ a∈F_lt2,(1:ℝ)/(a:ℝ)≤ 1:=by
  have a2 : F_lt2⊆({0,1} : Finset ℕ):=fun a ha=>by
   have:=(Qa.mp ha).2;simp only [mem_insert,Qv];omega
  exact (slss a2 λ _ _ _↦ by positivity).trans (by norm_num)
 set F_lo:=F_ge2.filter (λ a↦ lpf a< 2^pR0)
 set F_hi:=F_ge2.filter (λ a↦ ¬ lpf a< 2^pR0)
 set F_sq:=F_hi.filter (λ a↦ (lpf a)^2 ∣ a)
 set F_sf:=F_hi.filter (λ a↦ ¬ (lpf a)^2 ∣ a)
 have d64 : ∑ a∈F_ge2,(1:ℝ)/(a:ℝ) =
   (∑ a∈F_lo,(1:ℝ)/(a:ℝ))+(∑ a∈F_sq,(1:ℝ)/(a:ℝ))+(∑ a∈F_sf,(1:ℝ)/(a:ℝ)):=by
  rw [← QN F_ge2 (λ a↦ lpf a< 2^pR0),
    ← QN F_hi (λ a↦ (lpf a)^2 ∣ a),add_assoc]
 have no : ∑ a∈F_lo,(1:ℝ)/(a:ℝ) ≤
   ∏ p∈(Icc 1 (2^pR0)).filter Nat.Prime,(1 - (1:ℝ)/(p:ℝ))⁻¹:=by
  refine sum_inv_le_euler_prod ((Icc 1 (2^pR0)).filter Nat.Prime) (λ p hp↦ (Qa.mp hp).2) F_lo ?_
  intro a ha
  have u5 : 2≤ a:=by have:=(Qa.mp (Qa.mp ha).1).2;omega
  have wk : lpf a< 2^pR0:=(Qa.mp ha).2
  refine ⟨by omega,λ q hq↦ ?_⟩
  have g2:=Nat.prime_of_mem_primeFactors hq
  exact Qa.mpr ⟨mem_Icc.mpr ⟨g2.one_le,QM (le_lpf_of_mem_primeFactors hq) wk.le⟩,g2⟩
 have d88 : ∑ a∈F_sq,(1:ℝ)/(a:ℝ)≤ 6*exp 11:=by
  set P_sq:=F_sq.image lpf
  rw [← Q1 (g:=lpf) (λ a ha↦ mem_image_of_mem lpf ha)]
  have ez : ∀ p∈P_sq,
    ∑ a∈F_sq.filter (λ a↦ lpf a=p),(1:ℝ)/(a:ℝ)≤ 2*exp 11*(p:ℝ)^(-(3:ℝ)/2):=by
   intro p hp
   obtain ⟨a0,fj,rfl⟩:=QE.mp hp
   have kq : 2≤ a0:=by have:=(Qa.mp (Qa.mp (Qa.mp fj).1).1).2;omega
   have d5 : (lpf a0).Prime:=Nat.prime_of_mem_primeFactors (lpf_mem_primeFactors kq)
   set Fp:=F_sq.filter (λ a↦ lpf a=lpf a0)
   set Mp:=Fp.image (λ a↦ a/(lpf a0)^2)
   have t1 : Set.InjOn (λ a↦ a/(lpf a0)^2) (Fp : Set ℕ):=fun a ha b hb m1=>by
    simp only [XQ,Fp,mem_filter] at ha hb
    dsimp only at m1
    have r7 : (lpf a0)^2 ∣ a:=ha.2 ▸ (Qa.mp ha.1).2
    have ig : (lpf a0)^2 ∣ b:=hb.2 ▸ (Qa.mp hb.1).2
    calc a=(lpf a0)^2*(a/(lpf a0)^2):=(Qi r7).symm
      _ = (lpf a0)^2*(b/(lpf a0)^2):=by rw [m1]
      _ = b:=Qi ig
   have sc : ∑ a∈Fp,(1:ℝ)/(a:ℝ)=(1/((lpf a0:ℝ)^2))*∑ m∈Mp,(1:ℝ)/(m:ℝ):=by
    rw [Zf (λ a ha b hb h↦ t1 ha hb h),mul_sum]
    refine scong rfl λ a ha↦ ?_
    have r7 : (lpf a0)^2 ∣ a:=(Qa.mp ha).2 ▸ (Qa.mp (Qa.mp ha).1).2
    have t8 : (a:ℝ)=((lpf a0:ℝ)^2)*((a/(lpf a0)^2:ℕ):ℝ):=by exact_mod_cast (Qi r7).symm
    rw [t8,Xs]
   rw [sc]
   have a79 : ∑ m∈Mp,(1:ℝ)/(m:ℝ)≤ exp 11*log (lpf a0):=by
    refine (sum_inv_le_euler_prod ((Icc 1 (lpf a0)).filter Nat.Prime) (λ q hq↦ (Qa.mp hq).2) Mp ?_).trans
     (mert_le (lpf a0) d5.two_le)
    intro m hm
    obtain ⟨a,ha,rfl⟩:=QE.mp hm
    have u5 : 2≤ a:=by have:=(Qa.mp (Qa.mp (Qa.mp (Qa.mp ha).1).1).1).2;omega
    have gx : lpf a=lpf a0:=(Qa.mp ha).2
    have r7 : (lpf a0)^2 ∣ a:=gx ▸ (Qa.mp (Qa.mp ha).1).2
    have c9 : 0< a/(lpf a0)^2:=Q6 (Qc (by omega) r7) (Z2 d5.pos 2)
    refine ⟨c9,λ q hq↦ ?_⟩
    have g2:=Nat.prime_of_mem_primeFactors hq
    have s7 : q ∣ a:=(Nat.dvd_of_mem_primeFactors hq).trans (Zy r7)
    have zu : q≤ lpf a0:=gx ▸ le_lpf_of_mem_primeFactors (Nat.mem_primeFactors.mpr ⟨g2,s7,by omega⟩)
    exact Qa.mpr ⟨mem_Icc.mpr ⟨g2.one_le,zu⟩,g2⟩
   have b6 : (0:ℝ)< (lpf a0:ℝ):=by exact_mod_cast d5.pos
   have a08 : (1:ℝ)≤ (lpf a0:ℝ):=by exact_mod_cast d5.one_le
   have e7 : log (lpf a0)≤ 2*(lpf a0:ℝ)^((1:ℝ)/2):=by
    have h:=rlog_rp a08 (by norm_num : (0:ℝ)< 1/2)
    linarith [show (lpf a0:ℝ)^((1:ℝ)/2)/(1/2)=2*(lpf a0:ℝ)^((1:ℝ)/2) by ring]
   calc (1/((lpf a0:ℝ)^2))*∑ m∈Mp,(1:ℝ)/(m:ℝ)
       ≤ (1/((lpf a0:ℝ)^2))*(exp 11*(2*(lpf a0:ℝ)^((1:ℝ)/2))) :=
         mlml (a79.trans (mlml e7 (QY 11).le)) (by positivity)
     _ = 2*exp 11*((lpf a0:ℝ)^((1:ℝ)/2)/(lpf a0:ℝ)^(2:ℝ)):=by rw [rpow_two];ring
     _ = 2*exp 11*(lpf a0:ℝ)^(-(3:ℝ)/2):=by congr 1;rw [← rpow_sub b6];congr 1;norm_num
  have sw : P_sq⊆Icc 1 (P_sq.sup id):=fun p hp=>by
   obtain ⟨a0,fj,rfl⟩:=QE.mp hp
   have kq : 2≤ a0:=by have:=(Qa.mp (Qa.mp (Qa.mp fj).1).1).2;omega
   exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (lpf_mem_primeFactors kq)).one_le,le_sup (f:=id) hp⟩
  calc ∑ p∈P_sq,∑ a∈F_sq.filter (λ a↦ lpf a=p),(1:ℝ)/(a:ℝ)
      ≤ ∑ p∈P_sq,2*exp 11*(p:ℝ)^(-(3:ℝ)/2):=sls ez
    _ = 2*exp 11*∑ p∈P_sq,(p:ℝ)^(-(3:ℝ)/2):=(mul_sum _ _ _).symm
    _ ≤ 2*exp 11*∑ k∈Icc 1 (P_sq.sup id),(k:ℝ)^(-(3:ℝ)/2) :=
        mlml (slss sw λ _ _ _↦ rpnn (ncnn _) _) (by positivity)
    _ ≤ 2*exp 11*3:=mlml (sI32 _) (by positivity)
    _ = 6*exp 11:=by ring
 have d90 : ∑ a∈F_sf,(1:ℝ)/(a:ℝ)≤ 2*exp 11*(2*pChC+320*640^2):=by
  refine gsf_le A hA F_sf ?_ ?_
  ·
   intro a ha
   exact cy (Qa.mp (Qa.mp (Qa.mp ha).1).1).1
  ·
   intro a ha
   have h1:=Qa.mp ha
   have h2:=Qa.mp h1.1
   have h3:=Qa.mp h2.1
   exact ⟨by omega,by omega,h1.2⟩
 unfold erdos12TotalC
 linarith
end Erdos12ReciprocalProof

theorem OMA.solution : OMA.R_Erdos12_erdos_12_parts_iii_R1_H2_R1.H2 := by
 intro A hA
 obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ F : Finset ℕ, (F : Set ℕ) ⊆ A → ∑ a ∈ F, (1:ℝ)/a ≤ C := by
  by_cases hi : A.Infinite
  · refine ⟨_, Erdos12ReciprocalProof.good_finset_recip_sum_le A ⟨hi, λ a ha b hb c hc hd h1 h2 ↦ ?_⟩⟩
    by_contra hn
    rcases Xj hn with h | h
    · exact hA a ha b hb c hc h1 h hd
    · exact hA a ha c hc b hb h2 h (by rwa [Nat.add_comm])
  · have hf := Set.not_infinite.mp hi
    refine ⟨∑ a ∈ hf.toFinset, (1:ℝ)/a, λ F hF ↦ Xp
      (by intro x hx; simpa using hF hx) λ _ _ _ ↦ by positivity⟩
 refine ⟨⌈2*C⌉₊, λ K ↦ ?_⟩
 set b : ℕ → Finset ℕ := λ k ↦ (Ico (2^k) (2^(k+1))).filter (· ∈ A) with hb
 have hd : Set.PairwiseDisjoint (↑(range K) : Set ℕ) b := by
  intro i _ j _ hij
  show Disjoint (b i) (b j)
  rw [Zl]
  intro n h1 h2
  simp only [hb, mem_filter, mem_Ico] at h1 h2
  rcases Xj hij with h | h
  · have : 2^(i+1) ≤ 2^j := Ql (by norm_num) h
    omega
  · have : 2^(j+1) ≤ 2^i := Ql (by norm_num) h
    omega
 have hS := hC ((range K).biUnion b) (by
  intro n hn
  rw [XQ, mem_biUnion] at hn
  obtain ⟨k, _, hk⟩ := hn
  simp only [hb, mem_filter] at hk
  exact hk.2)
 rw [sum_biUnion hd] at hS
 have ht : ∀ k ∈ range K, ((b k).card:ℝ) * 2^(K-k) ≤ 2^(K+1) * ∑ a ∈ b k, (1:ℝ)/a := by
  intro k hk
  have uc := QD.mp hk
  have hl := Finset.card_nsmul_le_sum (b k) (λ a : ℕ ↦ (1:ℝ)/a) (1/(2:ℝ)^(k+1)) λ a ha ↦ by
   simp only [hb, mem_filter, mem_Ico] at ha
   have h1 : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
   have h2 : (2:ℝ)^k ≤ a := by exact_mod_cast ha.1.1
   have h3 : (a:ℝ) < 2^(k+1) := by exact_mod_cast ha.1.2
   exact XU (by linarith) h3.le
  rw [nsmul_eq_mul] at hl
  have hp : (2:ℝ)^(K-k) * 2^(k+1) = 2^(K+1) := by rw [← pow_add]; congr 1; omega
  have hv : (2:ℝ)^(k+1) * (1/2^(k+1)) = 1 := by field_simp
  calc ((b k).card:ℝ) * 2^(K-k) = (b k).card * 2^(K-k) * (2^(k+1) * (1/2^(k+1))) := by rw [hv, mul_one]
   _ = (2^(K-k) * 2^(k+1)) * ((b k).card * (1/2^(k+1))) := by ring
   _ = 2^(K+1) * ((b k).card * (1/(2:ℝ)^(k+1))) := by rw [hp]
   _ ≤ _ := ZO hl (by positivity)
 have hr : ∑ k ∈ range K, ((b k).card:ℝ) * 2^(K-k) ≤ (⌈2*C⌉₊:ℝ) * 2^K :=
  calc _ ≤ ∑ k ∈ range K, (2:ℝ)^(K+1) * ∑ a ∈ b k, (1:ℝ)/a := WE ht
   _ = 2^(K+1) * ∑ k ∈ range K, ∑ a ∈ b k, (1:ℝ)/a := by rw [mul_sum]
   _ ≤ 2^(K+1) * C := ZO hS (by positivity)
   _ = (2*C) * 2^K := by ring
   _ ≤ _ := XI (ZT _) (by positivity)
 have hn : ((∑ k ∈ range K, (b k).card * 2^(K-k) : ℕ) : ℝ) ≤ ((⌈2*C⌉₊ * 2^K : ℕ) : ℝ) := by
  push_cast; exact hr
 exact Wt.mp hn
