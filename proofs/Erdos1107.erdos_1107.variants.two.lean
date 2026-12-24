import FormalConjectures.ErdosProblems.«1107»
import Mathlib

alias Qa:=mul_le_mul_of_nonneg_right
alias Qb:=Finset.sum_congr
alias Qc:=Finset.mem_filter
alias Qd:=mul_le_mul_of_nonneg_left
alias Qe:=Nat.pos_of_ne_zero
alias Qf:=jacobiSym.quadratic_reciprocity_one_mod_four
alias Qg:=sq_nonneg
alias Qh:=Nat.Prime.coprime_iff_not_dvd
alias Qi:=Nat.mem_divisors
alias Qj:=dvd_mul_of_dvd_right
alias Qk:=Nat.prime_dvd_prime_iff_eq
alias Ql:=jacobiSym.at_neg_one
alias Qm:=Nat.odd_iff
alias Qn:=Nat.prime_two
alias Qo:=Real.mul_self_sqrt
alias Qp:=Real.sqrt_pos
alias Qq:=dvd_mul_of_dvd_left
alias Qr:=mul_nonneg
alias Qs:=Finset.mem_range
alias Qt:=Nat.pos_of_dvd_of_pos
alias Qu:=pow_ne_zero
alias Qv:=Nat.even_or_odd
alias Qw:=Complex.continuous_re
alias Qx:=LSeries.term_of_ne_zero
alias Qy:=Finset.sum_le_sum
alias Qz:=Finset.sum_nonneg
alias Q0:=Finset.sum_eq_single
alias Q1:=Nat.gcd_dvd_right
alias Q2:=pow_dvd_pow_of_dvd
alias Q3:=jacobiSym.mod_left'
alias Q4:=Nat.mul_le_mul_left
alias Q5:=Nat.div_add_mod
alias Q6:=padicValNat.eq_zero_of_not_dvd
alias Q7:=ZMod.exists_sq_eq_neg_one_iff
alias Q8:=Summable.of_norm_bounded
alias Q9:=Nat.squarefree_iff_prime_squarefree
alias QA:=Finset.sum_eq_zero
alias QB:=Nat.mul_div_cancel_left
alias QC:=Nat.mod_eq_of_lt
alias QD:=abs_of_nonneg
alias QE:=Real.rpow_le_rpow_of_exponent_le
alias QF:=MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
alias QG:=mul_nonneg_of_nonpos_of_nonpos
alias QH:=jacobiSym.at_two
alias QI:=Int.gcd_dvd_left
alias QJ:=Int.mul_ediv_cancel_left
alias QK:=Nat.prime_iff_prime_int
alias QL:=Int.emod_eq_emod_iff_emod_sub_eq_zero
alias QM:=if_neg
alias QN:=Real.rpow_le_rpow_of_nonpos
alias QO:=Nat.squarefree_mul_iff
alias QP:=Real.sqrt_mul
alias QQ:=Nat.le_of_dvd
alias QR:=Finset.sum_image
alias QS:=jacobiSym.one_left
alias QT:=Finset.sum_mul
alias QU:=Finset.filter_eq_empty_iff
alias QV:=sq_eq_sq_iff_eq_or_eq_neg
alias QW:=Nat.cast_nonneg
alias QX:=sq_pos_of_ne_zero
alias QY:=dvd_pow_self
alias QZ:=ZMod.inv_mul_of_unit
alias Za:=Int.gcd_dvd_right
alias Zb:=Nat.pow_right_injective
alias Zc:=Finset.sum_bij
alias Zd:=Finset.mem_coe
alias Ze:=Dvd.dvd.mul_left
alias Zf:=Filter.Eventually.of_forall
alias Zg:=legendreSym.eq_one_iff
alias Zh:=abs_le
alias Zi:=Matrix.det_fin_two
alias Zj:=Convex.linear_preimage
alias Zk:=Complex.abs_re_le_norm
alias Zl:=abs_of_nonpos
alias Zm:=Finset.mem_product
alias Zn:=two_ne_zero
alias Zo:=summable_nat_add_iff
alias Zp:=div_eq_mul_inv
alias Zq:=ZMod.mul_inv_of_unit
alias Zr:=Nat.eq_sq_add_sq_iff
alias Zs:=Finset.mul_sum
alias Zt:=continuous_const
alias Zu:=Nat.forall_exists_prime_gt_and_eq_mod
alias Zv:=Nat.mul_div_cancel'
alias Zw:=MulChar.map_nonunit
alias Zx:=Finset.sum_range_reflect
alias Zy:=tendsto_zero_iff_norm_tendsto_zero
alias Zz:=if_pos
alias Z0:=div_mul_eq_mul_div
alias Z1:=Nat.mul_mod
alias Z2:=Int.emod_eq_zero_of_dvd
alias Z3:=jacobiSym.eq_zero_iff_not_coprime
alias Z4:=norm_tsum_le_tsum_norm
alias Z5:=Int.gcd_eq_gcd_ab
alias Z6:=Int.cast_neg
alias Z7:=Int.eq_one_of_dvd_one
alias Z8:=mul_nonpos_of_nonneg_of_nonpos
alias Z9:=abs_nonneg
alias ZA:=Finset.card_bij
alias ZB:=Nat.pow_le_pow_left
alias ZC:=Real.sq_sqrt
alias ZD:=Finset.mem_union
alias ZE:=sub_eq_add_neg
alias ZF:=Real.sqrt_le_sqrt
alias ZG:=Real.sqrt_eq_rpow
alias ZH:=Real.rpow_le_rpow
alias ZI:=Nat.mul_pos
alias ZJ:=Nat.dvd_sub
alias ZK:=Nat.Prime.dvd_mul
alias ZL:=MulChar.one_apply
alias ZM:=Finset.sum_subset
alias ZN:=Finset.sum_insert
alias ZO:=Real.rpow_add
alias ZP:=Nat.dvd_prime
alias ZQ:=Nat.gcd_dvd_left
alias ZR:=Nat.dvd_antisymm
alias ZS:=Finset.sum_union
alias ZT:=Finset.card_eq_sum_card_fiberwise
alias ZU:=Nat.dvd_of_mod_eq_zero
alias ZV:=Multiset.mem_singleton
alias ZW:=Int.add_emod
alias ZX:=EuclideanSpace.norm_eq
alias ZY:=Nat.gcd_eq_left
alias ZZ:=lt_mul_of_one_lt_left
alias Xa:=Nat.le_div_iff_mul_le
alias Xb:=Function.update_of_ne
alias Xc:=Submodule.mem_span_range_iff_exists_fun
alias Xd:=eq_zero_of_ne_zero_of_mul_left_eq_zero
alias Xe:=Real.rpow_def_of_pos
alias Xf:=Nat.mul_le_mul_right
alias Xg:=Nat.dvd_gcd
alias Xh:=Matrix.det_fin_three
alias Xi:=Finset.disjoint_left
alias Xj:=Finset.card_image_le
alias Xk:=left_ne_zero_of_mul
alias Xl:=Real.rpow_neg
alias Xm:=Real.mul_rpow
alias Xn:=Nat.cast_zero
alias Xo:=Nat.add_assoc
alias Xp:=tendsto_const_nhds
alias Xq:=abs_of_pos
alias Xr:=Nat.sub_add_cancel
alias Xs:=Nat.mod_lt
alias Xt:=Nat.eq_zero_or_pos
alias Xu:=MulChar.pow_apply'
alias Xv:=Int.emod_lt_of_pos
alias Xw:=dif_pos
alias Xx:=Nat.add_comm
alias Xy:=MulChar.mul_apply
alias Xz:=Finset.prod_congr
alias X0:=Dvd.dvd.mul_right
alias X1:=mul_nonpos_of_nonpos_of_nonneg
alias X2:=jacobiSym.sq_one
alias X3:=Sigma.mk.inj_iff
alias X4:=Real.pi_gt_three
alias X5:=Real.one_sub_inv_le_log_of_pos
alias X6:=sub_eq_zero
alias X7:=Nat.div_pos
alias X8:=Finset.card_le_card
alias X9:=mul_self_nonneg
alias XA:=Nat.pow_dvd_pow_iff_le_right
alias XB:=Int.emod_nonneg
alias XC:=Finset.sum_comm
alias XD:=dvd_pow
alias XE:=sub_nonneg
alias XF:=div_le_div_of_nonneg_right
alias XG:=Nat.mul_div_le
alias XH:=Matrix.det_mul
alias XI:=EuclideanSpace.volume_ball
alias XJ:=Nat.coprime_mul_iff_right
alias XK:=Finset.abs_sum_le_sum_abs
alias XL:=le_of_tendsto_of_tendsto
alias XM:=Real.sqrt_div
alias XN:=Finset.card_union_le
alias XO:=DifferentiableOn.fun_sum
alias XP:=squeeze_zero
alias XQ:=one_add_mul_sub_le_pow
alias XR:=abs_mul
alias XS:=Real.log_pos
alias XT:=Nat.succ_pos
alias XU:=Nat.even_mul_succ_self
alias XV:=Nat.divisors_prime_pow
alias XW:=Nat.cast_sub
alias XX:=Finset.sum_sub_distrib
alias XY:=Finset.sum_range_succ'
alias XZ:=padicValNat.prime_pow
alias Wa:=le_mul_of_one_le_left
alias Wb:=and_iff_right_iff_imp
alias Wc:=Real.sqrt_lt_sqrt_iff
alias Wd:=Nat.sq_mul_squarefree
alias We:=Int.mul_ediv_add_emod
alias Wf:=Int.emod_add_mul_ediv
alias Wg:=Finset.card_singleton
alias Wh:=sub_ne_zero
alias Wi:=norm_sub_le
alias Wj:=norm_add_le
alias Wk:=neg_eq_zero
alias Wl:=jacobiSym.at_neg_two
alias Wm:=convex_ball
alias Wn:=abs_eq_zero
alias Wo:=Real.rpow_pos_of_pos
alias Wp:=Nat.zero_le
alias Wq:=Nat.div_lt_of_lt_mul
alias Wr:=Nat.coprime_one_left
alias Ws:=Nat.Coprime.mul_left
alias Wt:=HasDerivAt.const_mul
alias Wu:=Function.update_self
alias Wv:=Finset.mem_singleton
alias Ww:=tendsto_nhds_unique
alias Wx:=Real.sqrt_sq_eq_abs
alias Wy:=Nat.div_mul_le_self
alias Wz:=Matrix.one_apply_ne
alias W0:=Finset.map_eq_image
alias W1:=Finset.card_product
alias W2:=ZMod.val_injective
alias W4:=Nat.add_sub_cancel
alias W5:=Int.mul_emod_right
alias W6:=jacobiSym.ne_zero
alias W7:=inv_pos
alias W8:=Nat.card_divisors
alias W9:=Multiset.sum_cons
alias WA:=Finset.sum_filter
alias WB:=Finset.card_sigma
alias WC:=heq_eq_eq
alias WD:=decide_eq_decide
alias WE:=Real.one_lt_rpow
alias WF:=Nat.succ_ne_zero
alias WG:=Nat.divisors_one
alias WH:=Nat.ModEq.gcd_eq
alias WI:=Int.gcd_mul_left
alias WJ:=Fintype.card_fin
alias WK:=Finset.prod_mul_distrib
alias WL:=Finset.mem_image
namespace OMA.R_Erdos940_erdos_940_variants_three_powerful_R2
open Filter Finset
def H1:Prop:=∀ᶠ s:ℕ in atTop,Squarefree s →
  ∃ S:Multiset ℕ,S.card ≤ 3∧(∀ t∈S,Nat.Full 2 t)∧s=S.sum
def H2:Prop :=
  let R (x:ℕ):=∃ S:Multiset ℕ,S.card ≤ 3∧(∀ t∈S,Nat.Full 2 t)∧x=S.sum
  ∀ s:ℕ,Squarefree s → ¬ R s → ∀ᶠ p:ℕ in atTop,p.Prime → R (s*p^2)
def H3:Prop :=
  let R (x:ℕ):=∃ S:Multiset ℕ,S.card ≤ 3∧(∀ t∈S,Nat.Full 2 t)∧x=S.sum
  ∀ s p:ℕ,Squarefree s → p.Prime → ¬ R (s*p^2) → ∃ e:ℕ,R (s*(p^e)^2)
lemma kernel_decomposition (n:ℕ) (hn:0 < n):∃ s m:ℕ,Squarefree s∧n=s*m^2:=by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs:Squarefree n
    · exact ⟨n,1,hs,by simp⟩
    · rw [Q9] at hs
      push Not at hs
      obtain ⟨p,hp,a,ha⟩:=hs
      have pw:0 < a:=by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ha; omega
      have b7:a < n:=by
        rw [ha]
        exact ZZ pw (one_lt_mul_of_lt_of_le hp.one_lt hp.one_lt.le)
      obtain ⟨s,m,hs,hm⟩:=ih a b7 pw
      exact ⟨s,p*m,hs,by rw [ha,hm]; ring⟩
lemma full_mul_square {n:ℕ} (h:Nat.Full 2 n) (m:ℕ):Nat.Full 2 (n*m^2):=by
  intro p hp
  obtain ⟨pp,hd,hn⟩:=Nat.mem_primeFactors.mp hp
  rcases pp.dvd_mul.mp hd with hd|hd
  · exact Qq (h p (Nat.mem_primeFactors.mpr ⟨pp,hd,Xk hn⟩)) _
  · exact Qj (Q2 (pp.dvd_of_dvd_pow hd) 2) _
lemma scale_rep (x m:ℕ) (h:∃ S:Multiset ℕ,S.card ≤ 3 ∧
    (∀ t∈S,Nat.Full 2 t)∧x=S.sum) :
    ∃ S:Multiset ℕ,S.card ≤ 3∧(∀ t∈S,Nat.Full 2 t)∧x*m^2=S.sum:=by
  obtain ⟨S,hS,hf,rfl⟩:=h
  refine ⟨S.map (· * m^2),by simpa using hS,?_,?_⟩
  · intro t ht
    obtain ⟨a,ha,rfl⟩:=Multiset.mem_map.mp ht
    exact full_mul_square (hf a ha) m
  · simpa using (Multiset.sum_map_mul_right (s:=S) (f:=id) (a:=m^2)).symm
lemma eventual_of_prime_tests (P:ℕ → Prop) (up:∀ a b,a∣b → P a → P b)
    (primes:∀ᶠ p:ℕ in atTop,p.Prime → P p)
    (towers:∀ p:ℕ,p.Prime → ∃ e:ℕ,P (p^e)):∀ᶠ m:ℕ in atTop,P m:=by
  classical
  obtain ⟨B,hB⟩:=eventually_atTop.mp primes
  let S:=(range B).filter Nat.Prime
  have exp:∀ p∈S,∃ e:ℕ,P (p^e):=fun p hp => towers p (Qc.mp hp).2
  choose e he using exp
  let f (p:ℕ):=if hp:p∈S then e p hp else 0
  let limit:=∏ p∈S,p^(f p)
  filter_upwards [eventually_gt_atTop limit] with m hm
  by_contra z5
  have jd:m ≠ 0:=by omega
  have sub:m.primeFactors ⊆ S:=by
    intro p hp
    obtain ⟨pp,hd,_⟩:=Nat.mem_primeFactors.mp hp
    exact Qc.mpr ⟨Qs.mpr (by
      by_contra! h
      exact z5 (up _ _ hd (hB p h pp))),pp⟩
  have powbound (p) (hp:p∈m.primeFactors):m.factorization p ≤ f p:=by
    by_contra! h
    have hit:P (p^(f p)):=by simpa [f,sub hp] using he p (sub hp)
    exact z5 (up _ _ ((pow_dvd_pow p h.le).trans (Nat.ordProj_dvd m p)) hit)
  have hd:m∣limit:=by
    calc
      m = ∏ p∈m.primeFactors,p^m.factorization p:=Nat.prod_primeFactors_pow_factorization jd
      _ ∣ ∏ p∈m.primeFactors,p^f p:=Finset.prod_dvd_prod_of_dvd _ _ (λ p hp ↦ pow_dvd_pow p (powbound p hp))
      _ ∣ limit:=Finset.prod_dvd_prod_of_subset _ _ _ sub
  have b8:0 < limit:=Finset.prod_pos λ p hp ↦ pow_pos (Qc.mp hp).2.pos _
  exact (not_le_of_gt hm) (QQ b8 hd)
theorem main:H1 → H2 → H3 → ∀ᶠ x:ℕ in Filter.atTop,∃ S:Multiset ℕ,S.card ≤ 3∧(∀ s∈S,(2).Full s)∧x=S.sum:=by
  classical
  intro h1 h2 h3
  let R (x:ℕ):=∃ S:Multiset ℕ,S.card ≤ 3∧(∀ t∈S,Nat.Full 2 t)∧x=S.sum
  have fixed (s:ℕ) (hs:Squarefree s):∀ᶠ m:ℕ in atTop,R (s*m^2):=by
    by_cases hr:R s
    · exact Zf (λ m ↦ scale_rep s m hr)
    apply eventual_of_prime_tests (λ m ↦ R (s*m^2)) _ (h2 s hs hr)
    · intro p hp
      by_cases dx:R (s*p^2)
      · exact ⟨1,by simpa using dx⟩
      · exact h3 s p hs hp dx
    · rintro a b ⟨u,rfl⟩ ha
      simpa [mul_pow,mul_assoc] using scale_rep _ u ha
  obtain ⟨T,hT⟩:=eventually_atTop.mp h1
  have small (s) (_:s∈range T):∀ᶠ n:ℕ in atTop,Squarefree s →
      ∀ m:ℕ,n=s*m^2 → R n:=by
    by_cases hs:Squarefree s
    · obtain ⟨k,hk⟩:=eventually_atTop.mp (fixed s hs)
      filter_upwards [eventually_gt_atTop (s*k^2)] with n hn _ m he
      subst n
      apply hk
      by_contra! h
      exact (not_le_of_gt hn) (Q4 _ (ZB h.le 2))
    · exact Zf λ _ h ↦ (hs h).elim
  filter_upwards [(eventually_all_finset (range T)).mpr small,eventually_gt_atTop 0] with n q0 hn
  obtain ⟨s,m,hs,he⟩:=kernel_decomposition n hn
  by_cases st:s < T
  · exact q0 s (Qs.mpr st) hs m he
  · rw [he]
    exact scale_rep _ _ (hT s (by omega) hs)
end OMA.R_Erdos940_erdos_940_variants_three_powerful_R2

namespace OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1
def H1:Prop:=∀ n:ℕ,(∀ a b:ℕ,n ≠ 4^a*(8*b+7)) →
  ∃ x y z:ℕ,n=x^2+y^2+z^2
def H2:Prop :=
  let R (x:ℕ):=∃ S:Multiset ℕ,S.card ≤ 3∧(∀ t∈S,Nat.Full 2 t)∧x=S.sum
  ∀ s p:ℕ,Squarefree s → p.Prime → s % 8=7 → p % 8=1 → ¬ R (s*p^2) →
    ∃ e:ℕ,R (s*(p^e)^2)
lemma full_cube_sq (q x:ℕ):Nat.Full 2 (q^3*x^2):=by
  intro r hr
  obtain ⟨dx,hd,_⟩:=Nat.mem_primeFactors.mp hr
  rcases dx.dvd_mul.mp hd with h | h
  · exact Qq
      ((Q2 (dx.dvd_of_dvd_pow h) 2).trans (pow_dvd_pow q (by norm_num))) _
  · exact Qj (Q2 (dx.dvd_of_dvd_pow h) 2) _
lemma rep3 (c n x y z:ℕ) (h:n=x^2+y^2+z^2) :
    ∃ S:Multiset ℕ,S.card ≤ 3∧(∀ t∈S,Nat.Full 2 t)∧c^3*n=S.sum:=by
  refine ⟨c^3*x^2 ::ₘ c^3*y^2 ::ₘ c^3*z^2 ::ₘ 0,by simp,?_,?_⟩
  · intro t ht
    simp only [Multiset.mem_cons,Multiset.notMem_zero,or_false] at ht
    rcases ht with rfl | rfl | rfl <;> exact full_cube_sq _ _
  · subst h
    simp only [W9,Multiset.sum_zero]
    ring
theorem main:H1 → H2 → OMA.R_Erdos940_erdos_940_variants_three_powerful_R2.H3:=by
  intro h1 h2
  unfold H2 at h2
  unfold OMA.R_Erdos940_erdos_940_variants_three_powerful_R2.H3
  dsimp only at h2 ⊢
  intro s p hs hp hR
  have e2:(2:ℕ)^2=4:=by norm_num
  have key:∃ a b:ℕ,s*p^2=4^a*(8*b+7):=by
    by_contra a4
    push_neg at a4
    obtain ⟨x,y,z,h⟩:=h1 _ a4
    obtain ⟨S,x3,x2,x1⟩:=rep3 1 _ x y z h
    exact hR ⟨S,x3,x2,by rw [← x1]; ring⟩
  obtain ⟨a,b,a5⟩:=key
  have hs4:¬ 4∣s:=by
    rintro ⟨k,hk⟩
    have:=hs 2 ⟨k,by omega⟩
    simp at this
  rcases hp.eq_two_or_odd with rfl | c2
  ·
    rw [e2] at a5
    have iv:s  % 8=7:=by
      rcases a with _ | a
      · rw [pow_zero,one_mul] at a5; omega
      · have aw:s=4^a*(8*b+7) :=
          Nat.eq_of_mul_eq_mul_right (by norm_num:0 < 4) (by rw [a5,pow_succ]; ring)
        rcases a with _ | a
        · rw [pow_zero,one_mul] at aw; omega
        · exact absurd ⟨4^a*(8*b+7),by rw [aw,pow_succ]; ring⟩ hs4
    have a4:∀  a' b':ℕ,8*s ≠ 4^a'*(8*b'+7):=by
      intro a' b' h
      rcases a' with _ | _ | a'
      · rw [pow_zero,one_mul] at h; omega
      · rw [zero_add,pow_one] at h; omega
      · obtain ⟨k,hk⟩:∃ k,4^(a'+1+1)*(8*b'+7)=16*k :=
          ⟨4^a'*(8*b'+7),by ring⟩
        rw [hk] at h; omega
    obtain ⟨x,y,z,h⟩:=h1 _ a4
    obtain ⟨S,x3,x2,x1⟩:=rep3 2 _ x y z h
    exact ⟨3,S,x3,x2,by rw [← x1]; ring⟩
  ·
    have bg:p % 8=1∨p % 8=3∨p % 8=5∨p % 8=7:=by omega
    have a7:p^2 % 8=1:=by
      rcases bg with h | h | h | h <;> simp [Nat.pow_mod,h]
    have c72:(s*p^2) % 8=s % 8:=by
      rw [Z1,a7,mul_one,Nat.mod_mod]
    have iv:s % 8=7:=by
      rcases a with _ | a
      · rw [pow_zero,one_mul] at a5; omega
      · have h4:4∣s*p^2:=⟨4^a*(8*b+7),by rw [a5,pow_succ]; ring⟩
        omega
    by_cases h1p:p % 8=1
    · exact h2 s p hs hp iv h1p hR
    · have hc:p % 8=3∨p % 8=5∨p % 8=7:=by omega
      have hm:(s*p^3) % 8=5∨(s*p^3) % 8=3∨(s*p^3) % 8=1:=by
        rcases hc with h | h | h
        · left; simp [Z1,Nat.pow_mod,iv,h]
        · right; left; simp [Z1,Nat.pow_mod,iv,h]
        · right; right; simp [Z1,Nat.pow_mod,iv,h]
      have a4:∀ a' b':ℕ,s*p^3 ≠ 4^a'*(8*b'+7):=by
        intro a' b' h
        rcases a' with _ | a'
        · rw [pow_zero,one_mul] at h; omega
        · have h4:4∣s*p^3:=⟨4^a'*(8*b'+7),by rw [h,pow_succ]; ring⟩
          omega
      obtain ⟨x,y,z,h⟩:=h1 _ a4
      obtain ⟨S,x3,x2,x1⟩:=rep3 p _ x y z h
      exact ⟨3,S,x3,x2,by rw [← x1]; ring⟩
end OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1

namespace OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1_H2_R1
def H1:Prop :=
  (∀ s p:ℕ,Squarefree s → p.Prime → s % 8=7 → p % 8=1 →
    (∀ a₁ b₁ a₂ b₂ a₃ b₃:ℕ,
      a₁^2*b₁^3+a₂^2*b₂^3+a₃^2*b₃^3 ≠ s*p^2) →
    ∃ e a₁ b₁ a₂ b₂ a₃ b₃:ℕ,
      a₁^2*b₁^3+a₂^2*b₂^3+a₃^2*b₃^3=s*(p^e)^2) →
  (
    let R (x:ℕ):=∃ S:Multiset ℕ,S.card ≤ 3∧(∀ t∈S,Nat.Full 2 t)∧x=S.sum
    ∀ s p:ℕ,Squarefree s → p.Prime → s % 8=7 → p % 8=1 → ¬ R (s*p^2) →
      ∃ e:ℕ,R (s*(p^e)^2)
  )
def H2:Prop :=
  ∀ s p:ℕ,Squarefree s → p.Prime → s % 8=7 → p % 8=1 →
    (∀ a₁ b₁ a₂ b₂ a₃ b₃:ℕ,
      a₁^2*b₁^3+a₂^2*b₂^3+a₃^2*b₃^3 ≠ s*p^2) →
    ∃ e a₁ b₁ a₂ b₂ a₃ b₃:ℕ,
      a₁^2*b₁^3+a₂^2*b₂^3+a₃^2*b₃^3=s*(p^e)^2
theorem main:H1 → H2 →
    OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1.H2 :=
  λ h1 h2 ↦ h1 h2
end OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1_H2_R1

section
namespace Erdos940PrimeMultipliers
def Representable (n:ℕ):Prop:=∃ S:Multiset ℕ,S.card ≤ 3 ∧
  (∀ t∈S,Nat.Full 2 t)∧n=S.sum
theorem full_pow {x k:ℕ} (hk:2 ≤ k):Nat.Full 2 (x^k):=by
  intro p hp
  obtain ⟨q4,a3,_⟩:=Nat.mem_primeFactors.mp hp
  exact (pow_dvd_pow p hk).trans (Q2 (q4.dvd_of_dvd_pow a3) k)
theorem full_mul {x y:ℕ} (hx:Nat.Full 2 x) (hy:Nat.Full 2 y) :
    Nat.Full 2 (x*y):=by
  intro p hp
  obtain ⟨q4,a3,a4⟩:=Nat.mem_primeFactors.mp hp
  rcases q4.dvd_mul.mp a3 with h | h
  · exact Qq (hx p (Nat.mem_primeFactors.mpr ⟨q4,h,Xk a4⟩)) _
  · exact Qj (hy p (Nat.mem_primeFactors.mpr ⟨q4,h,right_ne_zero_of_mul a4⟩)) _
theorem representable_add_add {x y z:ℕ} (hx:Nat.Full 2 x) (hy:Nat.Full 2 y)
    (hz:Nat.Full 2 z):Representable (x+y+z):=by
  refine ⟨x ::ₘ y ::ₘ {z},by simp,?_,by simp [add_assoc]⟩
  intro t ht
  simp only [Multiset.mem_cons,ZV] at ht
  rcases ht with rfl | rfl | rfl
  · exact hx
  · exact hy
  · exact hz
theorem representable_diagonal {a b c x y z:ℕ} (ha:Nat.Full 2 a)
    (hb:Nat.Full 2 b) (hc:Nat.Full 2 c) :
    Representable (a*x^2+b*y^2+c*z^2) :=
  representable_add_add (full_mul ha (full_pow le_rfl)) (full_mul hb (full_pow le_rfl))
    (full_mul hc (full_pow le_rfl))
theorem representable_of_int_diagonal {n:ℕ} {a b c:ℕ} {x y z:ℤ}
    (ha:Nat.Full 2 a) (hb:Nat.Full 2 b) (hc:Nat.Full 2 c)
    (h:(n:ℤ)=a*x^2+b*y^2+c*z^2):Representable n:=by
  have h':n=a*x.natAbs^2+b*y.natAbs^2+c*z.natAbs^2:=by
    apply Int.ofNat_inj.mp
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Int.natAbs_sq] using h
  rw [h']
  exact representable_diagonal ha hb hc
end Erdos940PrimeMultipliers
namespace ThreeSquaresDirichlet
structure Form where
  a:ℤ
  b:ℤ
  c:ℤ
  e:ℤ
  f:ℤ
  g:ℤ
namespace Form
def eval (F:Form) (x y z:ℤ):ℤ :=
  F.a*x^2+F.b*y^2+F.c*z^2+2*F.e*x*y+2*F.f*x*z+2*F.g*y*z
def determinant (F:Form):ℤ :=
  F.a*F.b*F.c-F.a*F.g^2-F.b*F.f^2-F.c*F.e^2+2*F.e*F.f*F.g
def trace (F:Form):ℤ:=F.a+F.b+F.c
def Valid (n:ℤ) (F:Form):Prop :=
  F.determinant=1 ∧
  (∀ x y z:ℤ,x ≠ 0∨y ≠ 0∨z ≠ 0 → 0 < F.eval x y z) ∧
  ∃ x y z:ℤ,n=F.eval x y z
theorem valid_pos {n:ℤ} {F:Form} (h:F.Valid n):0 < F.a∧0 < F.b∧0 < F.c:=by
  have h₁:=h.2.1 1 0 0 (by simp)
  have h₂:=h.2.1 0 1 0 (by simp)
  have h₃:=h.2.1 0 0 1 (by simp)
  simpa [eval] using And.intro h₁ (And.intro h₂ h₃)
def swap12 (F:Form):Form:=⟨F.b,F.a,F.c,F.e,F.g,F.f⟩
def swap23 (F:Form):Form:=⟨F.a,F.c,F.b,F.f,F.e,F.g⟩
def shear (F:Form) (u v:ℤ):Form :=
  ⟨F.a,F.b,F.eval u v 1,F.e,F.f+F.a*u+F.e*v,F.g+F.e*u+F.b*v⟩
theorem swap12_valid {n:ℤ} {F:Form} (h:F.Valid n):F.swap12.Valid n:=by
  have he (x y z:ℤ):F.swap12.eval x y z=F.eval y x z:=by simp [swap12,eval]; ring
  refine ⟨?_,?_,?_⟩
  · calc
      F.swap12.determinant=F.determinant:=by simp [swap12,determinant]; ring
      _ = 1:=h.1
  · intro x y z c0
    rw [he]
    apply h.2.1
    tauto
  · obtain ⟨x,y,z,a0⟩:=h.2.2
    exact ⟨y,x,z,by simpa only [he] using a0⟩
theorem swap23_valid {n:ℤ} {F:Form} (h:F.Valid n):F.swap23.Valid n:=by
  have he (x y z:ℤ):F.swap23.eval x y z=F.eval x z y:=by simp [swap23,eval]; ring
  refine ⟨?_,?_,?_⟩
  · calc
      F.swap23.determinant=F.determinant:=by simp [swap23,determinant]; ring
      _ = 1:=h.1
  · intro x y z c0
    rw [he]
    apply h.2.1
    tauto
  · obtain ⟨x,y,z,a0⟩:=h.2.2
    exact ⟨x,z,y,by simpa only [he] using a0⟩
theorem shear_valid {n:ℤ} {F:Form} (h:F.Valid n) (u v:ℤ):(F.shear u v).Valid n:=by
  have he (x y z:ℤ):(F.shear u v).eval x y z=F.eval (x+u*z) (y+v*z) z:=by
    simp [shear,eval]
    ring
  refine ⟨?_,?_,?_⟩
  · calc
      (F.shear u v).determinant=F.determinant:=by simp [shear,determinant,eval]; ring
      _ = 1:=h.1
  · intro x y z c0
    rw [he]
    apply h.2.1
    by_cases hz:z=0
    · simpa [hz] using c0
    · exact Or.inr (Or.inr hz)
  · obtain ⟨x,y,z,a0⟩:=h.2.2
    refine ⟨x-u*z,y-v*z,z,?_⟩
    simpa only [he,sub_add_cancel] using a0
def Minimal (n:ℤ) (F:Form):Prop:=F.Valid n ∧ ∀ G:Form,G.Valid n → F.trace ≤ G.trace
theorem exists_minimal {n:ℤ} {F:Form} (h:F.Valid n):∃ G:Form,G.Minimal n:=by
  classical
  let P (k:ℕ):=∃ G:Form,G.Valid n∧G.trace.toNat=k
  have hP:∃ k,P k:=⟨F.trace.toNat,F,h,rfl⟩
  obtain ⟨G,hG,m3⟩:=Nat.find_spec hP
  refine ⟨G,hG,λ K hK ↦ ?_⟩
  have hk:Nat.find hP ≤ K.trace.toNat:=Nat.find_min' hP ⟨K,hK,rfl⟩
  rw [← m3] at hk
  have hGp:=valid_pos hG
  have hKp:=valid_pos hK
  unfold trace at *
  omega
theorem minimal_swap12 {n:ℤ} {F:Form} (h:F.Minimal n):F.swap12.Minimal n:=by
  refine ⟨swap12_valid h.1,λ G hG ↦ ?_⟩
  simpa [trace,swap12,add_comm F.b F.a] using h.2 G hG
theorem minimal_swap23 {n:ℤ} {F:Form} (h:F.Minimal n):F.swap23.Minimal n:=by
  refine ⟨swap23_valid h.1,λ G hG ↦ ?_⟩
  simpa [trace,swap23,add_right_comm F.a F.c F.b] using h.2 G hG
theorem exists_ordered_minimal {n:ℤ} {F:Form} (h:F.Minimal n) :
    ∃ G:Form,G.Minimal n∧G.a ≤ G.b∧G.b ≤ G.c:=by
  by_cases a5:F.a ≤ F.b
  · by_cases d3:F.b ≤ F.c
    · exact ⟨F,h,a5,d3⟩
    by_cases j3:F.a ≤ F.c
    · exact ⟨F.swap23,minimal_swap23 h,j3,by exact le_of_not_ge d3⟩
    · exact ⟨F.swap23.swap12,minimal_swap12 (minimal_swap23 h),by exact le_of_not_ge j3,a5⟩
  · by_cases j3:F.a ≤ F.c
    · exact ⟨F.swap12,minimal_swap12 h,by exact le_of_not_ge a5,j3⟩
    by_cases d3:F.b ≤ F.c
    · exact ⟨F.swap12.swap23,minimal_swap23 (minimal_swap12 h),d3,by exact le_of_not_ge j3⟩
    · exact ⟨F.swap12.swap23.swap12,minimal_swap12 (minimal_swap23 (minimal_swap12 h)),
        by exact le_of_not_ge d3,by exact le_of_not_ge a5⟩
theorem minimal_shear {n:ℤ} {F:Form} (h:F.Minimal n) (u v:ℤ) :
    0 ≤ F.a*u^2+F.b*v^2+2*F.e*u*v+2*F.f*u+2*F.g*v:=by
  have hl:=h.2 (F.shear u v) (shear_valid h.1 u v)
  simp only [trace,shear,eval,mul_one] at hl
  linarith
theorem minor_bounds {n:ℤ} {F:Form} (h:F.Minimal n) :
    2*|F.e| ≤ F.a∧2*|F.f| ≤ F.a∧2*|F.g| ≤ F.b:=by
  have hf {G:Form} (hG:G.Minimal n):2*|G.f| ≤ G.a:=by
    have hp:=minimal_shear hG 1 0
    have hm:=minimal_shear hG (-1) 0
    simp at hp hm
    rcases le_total 0 G.f with q1 | q1
    · rw [QD q1]; linarith
    · rw [Zl q1]; linarith
  have hg:=minimal_shear h 0 1
  have ul:=minimal_shear h 0 (-1)
  refine ⟨hf (minimal_swap23 h),hf h,?_⟩
  simp at hg ul
  rcases le_total 0 F.g with q1 | q1
  · rw [QD q1]; linarith
  · rw [Zl q1]; linarith
theorem negative_cross_bound {n:ℤ} {F:Form} (h:F.Minimal n)
    (oh:F.e*F.f*F.g < 0):2*(|F.e|+|F.f|+|F.g|) ≤ F.a+F.b:=by
  rcases le_total 0 F.f with hf | hf <;> rcases le_total 0 F.g with hg | hg
  · have he:F.e ≤ 0:=by
      by_contra! hh
      exact oh.not_ge (Qr (Qr hh.le hf) hg)
    have hx:=minimal_shear h (-1) (-1)
    rw [Zl he,QD hf,QD hg]
    norm_num at hx
    linarith
  · have he:0 ≤ F.e:=by
      by_contra! hh
      exact oh.not_ge (QG (X1 hh.le hf) hg)
    have hx:=minimal_shear h (-1) 1
    rw [QD he,QD hf,Zl hg]
    norm_num at hx
    linarith
  · have he:0 ≤ F.e:=by
      by_contra! hh
      exact oh.not_ge (Qr (QG hh.le hf) hg)
    have hx:=minimal_shear h 1 (-1)
    rw [QD he,Zl hf,QD hg]
    norm_num at hx
    linarith
  · have he:F.e ≤ 0:=by
      by_contra! hh
      exact oh.not_ge (QG (Z8 hh.le hf) hg)
    have hx:=minimal_shear h 1 1
    rw [Zl he,Zl hf,Zl hg]
    norm_num at hx
    linarith
theorem determinant_lower {n:ℤ} {F:Form} (h:F.Minimal n) (a5:F.a ≤ F.b)
    (d3:F.b ≤ F.c):F.a*F.b*F.c ≤ 4*F.determinant:=by
  obtain ⟨ha,hb,hc⟩:=valid_pos h.1
  obtain ⟨he,hf,hg⟩:=minor_bounds h
  generalize ag:|F.e| = E at he
  generalize pg:|F.f| = D at hf
  generalize pf:|F.g| = C at hg
  have hE:0 ≤ E:=ag ▸ Z9 _
  have hD:0 ≤ D:=pg ▸ Z9 _
  have hC:0 ≤ C:=pf ▸ Z9 _
  have w0:E^2=F.e^2:=by rw [← ag,sq_abs]
  have jq:D^2=F.f^2:=by rw [← pg,sq_abs]
  have jm:C^2=F.g^2:=by rw [← pf,sq_abs]
  by_cases q1:0 ≤ F.e*F.f*F.g
  · have hE':=Qa he (Qr hE hc.le)
    have wb:=Qa hf (Qr hD hb.le)
    have hC':=Qa hg (Qr hC ha.le)
    have hEe:=Qa (he.trans a5) (Qr ha.le hc.le)
    have hDd:=Qa (hf.trans (a5.trans d3)) (Qr ha.le hb.le)
    have hCc:=Qa (hg.trans d3) (Qr ha.le hb.le)
    dsimp [determinant]
    nlinarith only [hE',wb,hC',hEe,hDd,hCc,w0,jq,jm,
      congrArg (F.c * ·) w0,congrArg (F.b * ·) jq,congrArg (F.a * ·) jm,q1]
  · have ht:=negative_cross_bound h (lt_of_not_ge q1)
    rw [ag,pg,pf] at ht
    have hs:E*D*C = -(F.e*F.f*F.g):=by rw [← ag,← pg,← pf,← XR,← XR,abs_of_neg (lt_of_not_ge q1)]
    have h₁:=Qa he (Qr hE hc.le)
    have h₂:=Qa hf (Qr hD hb.le)
    have h₂':=Qa d3 (Qr ha.le hD)
    have h₃:=Qa hg (Qr hC ha.le)
    have h₄:=Qa he (Qr hD hC)
    have h₅:=Qa hf (Qr ha.le hC)
    have h₆:=Qa a5 (Qr ha.le hC)
    have h₇:=Qa d3 (Qr ha.le hC)
    have h₈:=Qa ht (Qr ha.le hc.le)
    have h₉:=Qa hg (Qr ha.le hc.le)
    have h₁₀:=Qa a5 (Qr ha.le hc.le)
    dsimp [determinant]
    nlinarith only [h₁,h₂,h₂',h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,hs,
      congrArg (F.c * ·) w0,congrArg (F.b * ·) jq,congrArg (F.a * ·) jm]
theorem three_squares_of_valid {n:ℤ} {F:Form} (h:F.Valid n) :
    ∃ x y z:ℤ,n=x^2+y^2+z^2:=by
  obtain ⟨F',hF'⟩:=exists_minimal h
  obtain ⟨G,hG,a5,d3⟩:=exists_ordered_minimal hF'
  have hD:=determinant_lower hG a5 d3
  rw [hG.1.1] at hD
  obtain ⟨ha,hb,hc⟩:=valid_pos hG.1
  have t1:G.a=1:=by
    by_contra! s9
    have cy:2 ≤ G.a:=by omega
    have ht:=mul_le_mul (mul_le_mul cy (cy.trans a5) (by decide) ha.le)
      (cy.trans (a5.trans d3)) (by decide) (Qr ha.le hb.le)
    norm_num at ht hD
    linarith
  obtain ⟨he,hf,hg⟩:=minor_bounds hG
  have ph:G.e=0:=by rw [t1] at he; exact Wn.mp (le_antisymm (by omega) (Z9 _))
  have hf0:G.f=0:=by rw [t1] at hf; exact Wn.mp (le_antisymm (by omega) (Z9 _))
  have hd:G.b*G.c-G.g^2=1:=by simpa [determinant,t1,ph,hf0] using hG.1.1
  have r1:G.b=1:=by
    by_contra! hnb
    have cw:2 ≤ G.b:=by omega
    have d08:4 ≤ G.b*G.c:=by
      simpa using mul_le_mul cw (cw.trans d3) (by decide:0 ≤ (2:ℤ)) hb.le
    have hsq:=mul_le_mul (hg.trans d3) hg (by positivity:0 ≤ 2*|G.g|) hc.le
    rw [mul_comm G.c G.b] at hsq
    have a44:(2*|G.g|)*(2*|G.g|)=4*G.g^2:=by
      calc
        _ = 4*|G.g|^2:=by ring
        _ = _:=by rw [sq_abs]
    rw [a44] at hsq
    linarith
  have uk:G.g=0:=by rw [r1] at hg; exact Wn.mp (le_antisymm (by omega) (Z9 _))
  have ct:G.c=1:=by simpa [r1,uk] using hd
  obtain ⟨x,y,z,c0⟩:=hG.1.2.2
  exact ⟨x,y,z,by simpa [eval,t1,r1,ct,ph,hf0,uk] using c0⟩
end Form
end ThreeSquaresDirichlet
namespace ThreeSquaresDirichlet
open scoped NumberTheorySymbols
private theorem prime_progression {a n m:ℕ} (hn:0 < n) (hm:m=4∨m=8)
    (ha:Odd a) (ki:IsCoprime (a:ℤ) n) (b01:a < m*n) :
    ∃ p:ℕ,p.Prime∧p ≡ a [MOD m]∧p=a+m*n*(p/(m*n)):=by
  have hc:a.Coprime m:=by
    rcases hm with rfl | rfl
    · exact ha.coprime_two_right.pow_right 2
    · exact ha.coprime_two_right.pow_right 3
  have jd:0 < m:=by omega
  obtain ⟨p,_,b6,hp⟩:=Nat.forall_exists_prime_gt_and_modEq 2
    (mul_pos jd hn).ne' (hc.mul_right ki.natCoprime)
  refine ⟨p,b6,hp.of_dvd (dvd_mul_right m n),?_⟩
  have br:p % (m*n)=a:=(show p % (m*n)=a % (m*n) from hp).trans (QC b01)
  simpa only [br] using (Nat.mod_add_div p (m*n)).symm
private theorem prime_root {p d:ℕ} (hp:p.Prime) (h:J(-(d:ℤ) | p)=1) :
    ∃ e:ℤ,(p:ℤ)∣e^2+d:=by
  let _:Fact p.Prime:=⟨hp⟩
  obtain ⟨x,hx⟩:=ZMod.isSquare_of_jacobiSym_eq_one h
  obtain ⟨e,rfl⟩:=ZMod.intCast_surjective x
  refine ⟨e,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  push_cast at hx ⊢
  linear_combination -hx
private theorem jacobi_congr_neg_one {a b:ℕ} (h:(b:ℤ)∣(a:ℤ)+1) :
    J(a | b)=J(-1 | b):=by
  apply Q3
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  simpa only [sub_neg_eq_add] using h
private theorem choose_d12 {n:ℕ} (h₄:n % 4=1∨n % 4=2) :
    ∃ D:ℕ,0 < D∧0 < (D:ℤ)*n-1 ∧ ∃ E:ℤ,(D:ℤ)*n-1∣E^2+D:=by
  have hn:0 < n:=by omega
  let a:=2*n-1
  have ha:Odd a:=by rw [Qm]; dsimp [a]; omega
  have ag:(a:ℤ)=2*(n:ℤ)-1:=by dsimp [a]; omega
  have ki:IsCoprime (a:ℤ) n:=⟨-1,2,by linarith⟩
  obtain ⟨p,b6,bg,fr⟩:=prime_progression hn (m:=8) (by decide) ha ki (by dsimp [a]; omega)
  let e:=1+4*(p/(8*n))
  have he4:e % 4=1:=by dsimp [e]; omega
  have yp:Odd e:=by rw [Qm]; omega
  have a61:p % 8=1∨p % 8=3:=by
    change p % 8=a % 8 at bg
    dsimp [a] at bg
    omega
  have o5:Odd p:=by rw [Qm]; omega
  have fp:(p:ℤ)+1=(2*(e:ℤ))*n:=by
    have hh:(p:ℤ)=(a:ℤ)+8*(n:ℤ)*(p/(8*n):ℕ):=by exact_mod_cast fr
    rw [hh,ag]
    dsimp [e]
    ring
  have hj:J(e | p)=1:=by
    rw [Qf he4 o5,jacobi_congr_neg_one,
      Ql yp,ZMod.χ₄_nat_one_mod_four he4]
    exact ⟨2*n,by linarith⟩
  have k8:J(-2 | p)=1:=by
    rw [Wl o5,ZMod.χ₈'_nat_eq_if_mod_eight]
    rcases a61 with g9 | g9 <;> simp [g9,Qm.mp o5]
  have m4:J(-((2*e:ℕ):ℤ) | p)=1:=by
    push_cast
    rw [← neg_mul,jacobiSym.mul_left,k8,hj,one_mul]
  obtain ⟨z,hz⟩:=prime_root b6 m4
  have b3:(2*(e:ℤ))*n-1=p:=by linarith
  refine ⟨2*e,by dsimp [e]; omega,?_,z,?_⟩
  · push_cast
    rw [b3]
    exact_mod_cast b6.pos
  · push_cast at hz ⊢
    simpa only [b3] using hz
private theorem choose_d3 {n:ℕ} (h₈:n % 8=3) :
    ∃ D:ℕ,0 < D∧0 < (D:ℤ)*n-1 ∧ ∃ E:ℤ,(D:ℤ)*n-1∣E^2+D:=by
  have hn:0 < n:=by omega
  let a:=(5*n-1)/2
  have ha:Odd a:=by rw [Qm]; dsimp [a]; omega
  have ag:2*(a:ℤ)=5*(n:ℤ)-1:=by dsimp [a]; omega
  have ki:IsCoprime (a:ℤ) n:=⟨-2,5,by linarith⟩
  obtain ⟨p,b6,s8,fr⟩:=prime_progression hn (m:=4) (by decide) ha ki (by dsimp [a]; omega)
  let k:=p/(4*n)
  let d:=5+8*k
  have hd8:d % 8=5:=by dsimp [d]; omega
  have ei:d % 4=1:=by omega
  have gm:Odd d:=by rw [Qm]; omega
  have a62:p % 4=3:=by
    change p % 4=a % 4 at s8
    dsimp [a] at s8
    omega
  have o5:Odd p:=by rw [Qm]; omega
  have fp:2*(p:ℤ)+1=(d:ℤ)*n:=by
    have hh:(p:ℤ)=(a:ℤ)+4*(n:ℤ)*(k:ℤ):=by exact_mod_cast fr
    have g8:(d:ℤ)=5+8*(k:ℤ):=by exact_mod_cast (show d=5+8*k from rfl)
    rw [g8]
    conv_lhs => rw [hh]
    nlinarith only [ag]
  have k8:J(-1 | d)=1:=by rw [Ql gm,ZMod.χ₄_nat_one_mod_four ei]
  have a39:J(2 | d) = -1:=by
    rw [QH gm,ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hd8,Qm.mp gm]
  have hj:J(d | p) = -1:=by
    rw [Qf ei o5]
    have eq:=jacobi_congr_neg_one (a:=2*p) (b:=d) ⟨n,by push_cast; exact fp⟩
    rw [Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,a39,k8] at eq
    linarith
  have m4:J(-(d:ℤ) | p)=1:=by
    rw [jacobiSym.neg _ o5,ZMod.χ₄_nat_three_mod_four a62,hj]
    norm_num
  obtain ⟨z,hz⟩:=prime_root b6 m4
  let z':=if z % 2=1 then z else z+p
  have hzo:z' % 2=1:=by
    have hpo:p % 2=1:=by omega
    dsimp [z']
    split <;> omega
  have h2:(2:ℤ)∣z'^2+d:=by
    apply Int.dvd_iff_emod_eq_zero.mpr
    have hdo:((d:ℤ) % 2)=1:=by omega
    rw [ZW,pow_two,Int.mul_emod,hzo,hdo]
    decide
  have hpz:(z':ZMod p)=z:=by dsimp [z']; split <;> simp
  have ft:(p:ℤ)∣z'^2+d:=by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hz ⊢
    push_cast at hz ⊢
    rwa [hpz]
  have hcp:IsCoprime (2:ℤ) p:=o5.coprime_two_right.symm.isCoprime
  have b3:(d:ℤ)*n-1=2*p:=by linarith
  refine ⟨d,by dsimp [d]; omega,?_,z',?_⟩
  · rw [b3]
    exact mul_pos (by decide) (by exact_mod_cast b6.pos)
  · rw [b3]
    exact hcp.mul_dvd h2 ft
private theorem valid_of_root {n d:ℕ} (hd:0 < d) (hb:0 < (d:ℤ)*n-1)
    {e:ℤ} (he:(d:ℤ)*n-1∣e^2+d):∃ F:Form,F.Valid n:=by
  let b:ℤ:=(d:ℤ)*n-1
  obtain ⟨a,gy⟩:=he
  have f6:0 < b:=hb
  have g8:0 < (d:ℤ):=by exact_mod_cast hd
  have a5:a*b-e^2=d:=by change e^2+(d:ℤ)=b*a at gy; nlinarith only [gy]
  have ha:0 < a:=by
    by_contra! g9
    nlinarith only [X1 g9 f6.le,Qg e,a5,g8]
  let F:Form:=⟨a,b,n,e,1,0⟩
  have pt:b=(d:ℤ)*n-1:=rfl
  have d8:F.determinant=1:=by
    calc
      F.determinant=(a*b-e^2)*n-b:=by dsimp [F,Form.determinant]; ring
      _ = 1:=by rw [a5,pt]; ring
  refine ⟨F,d8,?_,0,0,1,by simp [F,Form.eval]⟩
  intro x y z or
  have s3:a*(d:ℤ)*F.eval x y z =
      (d:ℤ)*(a*x+e*y+z)^2+((d:ℤ)*y-e*z)^2+a*z^2:=by
    dsimp [F,Form.eval]
    linear_combination ((d:ℤ)*y^2+z^2)*a5+a*(d:ℤ)*z^2*pt
  have b8:0   < (d:ℤ)*(a*x+e*y+z)^2+((d:ℤ)*y-e*z)^2+a*z^2:=by
    by_cases hz:z=0
    · subst z
      by_cases hy:y=0
      · subst y
        have hx:x ≠ 0:=by tauto
        simp only [mul_zero,add_zero,sub_zero,zero_pow (by decide:(2:ℕ) ≠ 0)]
        exact mul_pos g8 (QX (mul_ne_zero ha.ne' hx))
      · have b8:=QX (mul_ne_zero g8.ne' hy)
        have a64:=Qr g8.le (Qg (a*x+e*y))
        simp at ⊢
        linarith
    · have b8:=mul_pos ha (QX hz)
      have a64:=Qr g8.le (Qg (a*x+e*y+z))
      linarith [Qg ((d:ℤ)*y-e*z)]
  rw [← s3] at b8
  by_contra! hv
  exact b8.not_ge (Z8 (Qr ha.le g8.le) hv)
theorem three_squares {n:ℕ} (h4:n % 4 ≠ 0) (h8:n % 8 ≠ 7) :
    ∃ x y z:ℤ,(n:ℤ)=x^2+y^2+z^2:=by
  have h:∃ D:ℕ,0 < D∧0 < (D:ℤ)*n-1 ∧ ∃ E:ℤ,(D:ℤ)*n-1∣E^2+D:=by
    by_cases h':n % 8=3
    · exact choose_d3 h'
    · exact choose_d12 (by omega)
  obtain ⟨D,hd,hB,E,he⟩:=h
  obtain ⟨F,hF⟩:=valid_of_root hd hB he
  exact Form.three_squares_of_valid hF
end ThreeSquaresDirichlet
namespace Erdos940Rotation
abbrev Vec (R:Type*):=R × R × R
abbrev Quat (R:Type*):=R × R × R × R
def vnorm {R:Type*} [CommRing R] (v:Vec R):R :=
  v.1^2+v.2.1^2+v.2.2^2
def qnorm {R:Type*} [CommRing R] (q:Quat R):R :=
  q.1^2+vnorm q.2
def vmap {R S:Type*} (f:R → S) (v:Vec R):Vec S:=(f v.1,f v.2.1,f v.2.2)
def qmap {R S:Type*} (f:R → S) (q:Quat R):Quat S:=(f q.1,vmap f q.2)
def rotation {R:Type*} [CommRing R] (q:Quat R) (t:Vec R):Vec R :=
  let (a,b,c,d):=q
  let (x,y,z):=t
  ((a^2+b^2-c^2-d^2)*x+2*(b*c-a*d)*y+2*(b*d+a*c)*z,
   2*(b*c+a*d)*x+(a^2-b^2+c^2-d^2)*y+2*(c*d-a*b)*z,
   2*(b*d-a*c)*x+2*(c*d+a*b)*y+(a^2-b^2-c^2+d^2)*z)
theorem rotation_norm {R:Type*} [CommRing R] (q:Quat R) (v:Vec R) :
    vnorm (rotation q v)=qnorm q^2*vnorm v:=by
  rcases q with ⟨a,b,c,d⟩
  rcases v with ⟨x,y,z⟩
  simp only [rotation,qnorm,vnorm]
  ring
theorem rotation_scale {R:Type*} [CommRing R] (q:Quat R) (v:Vec R) (r:R) :
    rotation q (vmap (r * ·) v)=vmap (r * ·) (rotation q v):=by
  rcases q with ⟨a,b,c,d⟩
  rcases v with ⟨x,y,z⟩
  simp only [rotation,vmap,Prod.mk.injEq]
  constructor <;> [ring; constructor <;> ring]
def vp {R:Type*} (v:Vec R) (i:Fin 6):Vec R :=
  let (x,y,z):=v
  match i.val with
  | 0 => (x,y,z) | 1 => (x,z,y) | 2 => (y,x,z) | 3 => (y,z,x) | 4 => (z,x,y) | _ => (z,y,x)
def qi {R:Type*} (x:R) (v:Vec R) (i:Fin 4):Quat R :=
  let (a,b,c):=v
  match i.val with
  | 0 => (x,a,b,c) | 1 => (a,x,b,c) | 2 => (a,b,x,c) | _ => (a,b,c,x)
def vs {R:Type*} [Neg R] (v:Vec R) (b:Fin 8):Vec R :=
  (if b.val % 2=0 then v.1 else -v.1,
   if b.val/2 % 2=0 then v.2.1 else -v.2.1,
   if b.val/4=0 then v.2.2 else -v.2.2)
def twist {R:Type*} [Neg R] (x:R) (v:Vec R) (i:Fin 4) (j:Fin 6) (b:Fin 8):Quat R :=
  let q:=qi x (vp v j) i
  (q.1,vs q.2 b)
theorem vp_norm {R:Type*} [CommRing R] (v:Vec R) (i:Fin 6):vnorm (vp v i)=vnorm v:=by
  rcases v with ⟨a,b,c⟩
  fin_cases i <;> simp [vp,vnorm] <;> ring
theorem qi_norm {R:Type*} [CommRing R] (x:R) (v:Vec R) (i:Fin 4) :
    qnorm (qi x v i)=x^2+vnorm v:=by
  rcases v with ⟨a,b,c⟩
  fin_cases i <;> simp [qi,qnorm,vnorm] <;> ring
theorem vs_norm {R:Type*} [CommRing R] (v:Vec R) (b:Fin 8):vnorm (vs v b)=vnorm v:=by
  simp only [vs,vnorm,apply_ite (·^(2:ℕ)),neg_sq,ite_self]
theorem twist_norm {R:Type*} [CommRing R] (x:R) (v:Vec R) (i:Fin 4) (j:Fin 6) (b:Fin 8) :
    qnorm (twist x v i j b)=x^2+vnorm v:=by
  have hx:qnorm (twist x v i j b)=qnorm (qi x (vp v j) i):=by
    simp only [twist,qnorm,vs_norm]
  rw [hx,qi_norm,vp_norm]
theorem vp_map {R S:Type*} (f:R → S) (v:Vec R) (i:Fin 6) :
    vmap f (vp v i)=vp (vmap f v) i:=by
  rcases v with ⟨a,b,c⟩
  fin_cases i <;> rfl
theorem qi_map {R S:Type*} (f:R → S) (x:R) (v:Vec R) (i:Fin 4) :
    qmap f (qi x v i)=qi (f x) (vmap f v) i:=by
  rcases v with ⟨a,b,c⟩
  fin_cases i <;> rfl
theorem vs_map {R S:Type*} [Neg R] [Neg S] (f:R → S) (hf:∀ a,f (-a) = -f a)
    (v:Vec R) (b:Fin 8):vmap f (vs v b)=vs (vmap f v) b:=by
  simp only [vs,vmap,apply_ite f,hf]
theorem twist_map {R S:Type*} [Neg R] [Neg S] (f:R → S) (hf:∀ a,f (-a) = -f a)
    (x:R) (v:Vec R) (i:Fin 4) (j:Fin 6) (b:Fin 8) :
    qmap f (twist x v i j b)=twist (f x) (vmap f v) i j b:=by
  unfold twist
  rw [← vp_map,← qi_map]
  rcases qi x (vp v j) i with ⟨w,a⟩
  simp [qmap,vs_map f hf]
theorem rotation_cast {m:ℕ} (q:Quat ℤ) (v:Vec ℤ) :
    vmap (Int.cast:ℤ → ZMod m) (rotation q v) =
      rotation (qmap (Int.cast:ℤ → ZMod m) q) (vmap (Int.cast:ℤ → ZMod m) v):=by
  rcases q with ⟨a,b,c,d⟩
  rcases v with ⟨x,y,z⟩
  simp [rotation,qmap,vmap]
def key (i:Fin 7):Vec (ZMod 25) :=
  match i.val with
  | 0 => (5,1,2) | 1 => (5,1,7) | 2 => (5,1,12) | 3 => (5,1,17) | 4 => (5,1,22)
  | 5 => (5,5,5) | _ => (5,5,10)
def dist (x:ZMod 25):ℕ:=min x.val (25-x.val)
def vdist (v:Vec (ZMod 25)):Vec ℕ:=vmap dist v
def orientCheck (a b c:Fin 13):Bool :=
  (List.finRange 7).any λ i ↦ (List.finRange 13).any λ r ↦
    r.val % 5 != 0 && (List.finRange 6).any λ j ↦
      decide (vdist (vmap ((r.val:ZMod 25) * ·) (key i))=vp (a.val,b.val,c.val) j)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem orient_complete (a b c:Fin 13) (ha:0 < a.val) (a5:a ≤ b) (d3:b ≤ c)
    (h:(a.val^2+b.val^2+c.val^2) % 5=0):orientCheck a b c=true:=by
  revert b c ha
  fin_cases a <;> decide +kernel
def chosen (i:Fin 7) (p:Fin 25):ℕ :=
  let j:=(p.val/5)*4+p.val % 5-1
  match i.val with
  | 0 | 4 => [2,2,2,4,3,1,1,1,1,4,1,2,1,1,2,1,1,1,1,1][j]!
  | 1 => [2,2,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1][j]!
  | 2 => [2,2,6,3,1,3,3,1,1,1,1,5,3,2,1,1,2,1,1,1][j]!
  | 3 => [2,2,1,3,1,1,1,4,7,1,1,1,1,3,5,1,2,1,2,1][j]!
  | _ => [4,2,1,3,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2][j]!
theorem chosen_le (i:Fin 7) (p:Fin 25):chosen i p ≤ 12:=by
  revert p
  fin_cases i <;> decide +kernel
def zeroCoord {R:Type*} [Zero R] (v:Vec R):Prop:=v.1=0∨v.2.1=0∨v.2.2=0
def goodCheck (d:ℕ) (w:Vec (ZMod 25)) (v:Vec (ZMod 25)):Bool :=
  (List.finRange 4).any λ i ↦ (List.finRange 6).any λ j ↦ (List.finRange 8).any λ b ↦
    let u:=rotation (twist (d:ZMod 25) w i j b) v
    u.1 == 0 || u.2.1 == 0 || u.2.2 == 0
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem good_complete (k:Fin 7) (p:Fin 25) (a b c:Fin 13) (hp:p.val % 5 ≠ 0)
    (a5:a ≤ b) (d3:b ≤ c)
    (hn:((chosen k p)^2+a.val^2+b.val^2+c.val^2) % 25=p.val) :
    goodCheck (chosen k p) (a.val,b.val,c.val) (key k)=true:=by
  revert a b c
  fin_cases k <;> fin_cases p <;> decide +kernel
end Erdos940Rotation
namespace Erdos940Rotation
abbrev res (v:Vec ℤ):=vmap (Int.cast:ℤ → ZMod 25) v
abbrev natRes (v:Vec ℕ):=vmap (Nat.cast:ℕ → ZMod 25) v
theorem dist_le (x:ZMod 25):dist x < 13:=by
  revert x
  decide +kernel
theorem dist_sign (x:ZMod 25):x=(dist x:ZMod 25) ∨ -x=(dist x:ZMod 25):=by
  revert x
  decide +kernel
theorem sorted3 (v:Vec ℕ):∃ j:Fin 6,
    (vp v j).1 ≤ (vp v j).2.1∧(vp v j).2.1 ≤ (vp v j).2.2:=by
  rcases v with ⟨a,b,c⟩
  by_cases a5:a ≤ b
  · by_cases d3:b ≤ c
    · exact ⟨0,a5,d3⟩
    by_cases j3:a ≤ c
    · exact ⟨1,j3,by change c ≤ b; omega⟩
    · exact ⟨4,by change c ≤ a; omega,a5⟩
  · by_cases j3:a ≤ c
    · exact ⟨2,by change b ≤ a; omega,j3⟩
    by_cases d3:b ≤ c
    · exact ⟨3,d3,by change c ≤ a; omega⟩
    · exact ⟨5,by change c ≤ b; omega,by change b ≤ a; omega⟩
private theorem lift_dist (x:ℤ):∃ y:ℤ,y^2=x^2 ∧
    (y:ZMod 25)=(dist (x:ZMod 25):ZMod 25):=by
  rcases dist_sign (x:ZMod 25) with h | h
  · exact ⟨x,rfl,h⟩
  · exact ⟨-x,neg_sq _,by simpa only [Z6] using h⟩
theorem sorted_residues (v:Vec ℤ):∃ (w:Vec ℤ) (a b c:Fin 13),
    vnorm w=vnorm v∧a ≤ b∧b ≤ c∧res w=natRes (a.val,b.val,c.val):=by
  rcases v with ⟨x,y,z⟩
  obtain ⟨x',hx,hxc⟩:=lift_dist x
  obtain ⟨y',hy,hyc⟩:=lift_dist y
  obtain ⟨z',hz,hzc⟩:=lift_dist z
  let w:Vec ℤ:=(x',y',z')
  let t:Vec ℕ:=(dist (x:ZMod 25),dist (y:ZMod 25),dist (z:ZMod 25))
  have hvt:res w=natRes t:=by simp [w,t,vmap,hxc,hyc,hzc]
  have hvn:vnorm w=vnorm (x,y,z):=by simp [w,vnorm,hx,hy,hz]
  obtain ⟨j,a5,d3⟩:=sorted3 t
  let t':=vp t j
  have hh:t'.1 < 13∧t'.2.1 < 13∧t'.2.2 < 13:=by
    fin_cases j <;> simp [t',t,vp,dist_le]
  refine ⟨vp w j,⟨t'.1,hh.1⟩,⟨t'.2.1,hh.2.1⟩,⟨t'.2.2,hh.2.2⟩,?_,a5,d3,?_⟩
  · rw [vp_norm,hvn]
  · simp only [vp_map,hvt]
    rw [← vp_map]
private theorem align_dist (x:ℤ) (y:ZMod 25) (h:(x:ZMod 25)=(dist y:ZMod 25)) :
    ∃ t:ℤ,t^2=x^2∧(t:ZMod 25)=y:=by
  rcases dist_sign y with hy | hy
  · exact ⟨x,rfl,h.trans hy.symm⟩
  · refine ⟨-x,neg_sq _,?_⟩
    rw [Z6,h,← hy,neg_neg]
theorem align_vector (w:Vec ℤ) (t:Vec (ZMod 25)) (h:res w=natRes (vdist t)) :
    ∃ w':Vec ℤ,vnorm w'=vnorm w∧res w'=t:=by
  rcases w with ⟨x,y,z⟩
  rcases t with ⟨a,b,c⟩
  simp only [vmap,vdist,Prod.mk.injEq] at h
  obtain ⟨x',hx,ip⟩:=align_dist x a h.1
  obtain ⟨y',hy,rh⟩:=align_dist y b h.2.1
  obtain ⟨z',hz,p7⟩:=align_dist z c h.2.2
  exact ⟨(x',y',z'),by simp [vnorm,hx,hy,hz],by simp [vmap,ip,rh,p7]⟩
theorem vnorm_cast {m:ℕ} (w:Vec ℤ):((vnorm w:ℤ):ZMod m) =
    vnorm (vmap (Int.cast:ℤ → ZMod m) w):=by
  rcases w with ⟨x,y,z⟩
  simp [vnorm,vmap]
theorem vnorm_natCast {m:ℕ} (a b c:ℕ):((a^2+b^2+c^2:ℕ):ZMod m) =
    vnorm (vmap (Nat.cast:ℕ → ZMod m) (a,b,c)):=by
  simp [vnorm,vmap]
theorem orient_exists {s:ℕ} {w:Vec ℤ} (hw:vnorm w=5*(s:ℤ))
    {a b c:Fin 13} (ha:0 < a.val) (a5:a ≤ b) (d3:b ≤ c)
    (hr:res w=natRes (a.val,b.val,c.val)) :
    ∃ (w':Vec ℤ) (k:Fin 7) (r:ZMod 25),
      vnorm w'=vnorm w∧res w'=vmap (r * ·) (key k):=by
  have a6:(((a.val^2+b.val^2+c.val^2:ℕ):ZMod 25))=((5*s:ℕ):ZMod 25):=by
    calc
      _ = vnorm (natRes (a.val,b.val,c.val)):=vnorm_natCast _ _ _
      _ = vnorm (res w):=congrArg vnorm hr.symm
      _ = ((vnorm w:ℤ):ZMod 25):=(vnorm_cast w).symm
      _ = _:=by rw [hw]; push_cast; rfl
  have h5:=((ZMod.natCast_eq_natCast_iff _ _ _).mp a6).of_dvd (by decide:5∣25)
  change (a.val^2+b.val^2+c.val^2)%5=(5*s)%5 at h5
  rw [Nat.mul_mod_right] at h5
  have ht:=orient_complete a b c ha a5 d3 h5
  simp only [orientCheck,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,
    decide_eq_true_eq] at ht
  obtain ⟨k,r,_,j,hj⟩:=ht
  let target:=vmap ((r.val:ZMod 25) * ·) (key k)
  have hvp:res (vp w j)=natRes (vdist target):=by
    change vdist target=vp (a.val,b.val,c.val) j at hj
    rw [hj]
    exact (vp_map (Int.cast:ℤ → ZMod 25) w j).trans
      ((congrArg (λ w ↦ vp w j) hr).trans (vp_map (Nat.cast:ℕ → ZMod 25) _ j).symm)
  obtain ⟨w',hw',a35⟩:=align_vector (vp w j) target hvp
  exact ⟨w',k,r.val,hw'.trans (vp_norm w j),a35⟩
theorem lift_exponent {d p:ℕ} (hd:d ≤ 12) (hp:p % 2=1) (bu:7569 < p) :
    ∃ D:ℕ,D^2 ≤ p∧D ≡ d [MOD 25]∧(p-D^2)%4 ≠ 0∧(p-D^2)%8 ≠ 7:=by
  let k:=if p%8=7 then (1+d)%2 else (4-d%4)%4
  let D:=d+25*k
  have hk:k ≤ 3:=by dsimp [k]; split <;> omega
  have hD:D ≤ 87:=by dsimp [D]; omega
  have hD2:D^2 ≤ p:=le_trans (ZB hD 2) (by norm_num; omega)
  have d1:=Xr hD2
  have hre:(((p-D^2)%8)+(D^2%8))%8=p%8:=by rw [← Nat.add_mod,d1]
  refine ⟨D,hD2,by show D%25=d%25; dsimp [D]; omega,?_⟩
  by_cases su:p%8=7
  · have c82:D%2=1:=by dsimp [D,k]; simp [su]; omega
    have wa:D^2%8=1:=by
      rw [Nat.pow_mod]
      have h:D%8=1∨D%8=3∨D%8=5∨D%8=7:=by omega
      rcases h with h | h | h | h <;> norm_num [h]
    rw [wa,su] at hre
    omega
  · have hD4:D%4=0:=by dsimp [D,k]; simp [su]; omega
    have wa:D^2%8=0:=by
      rw [Nat.pow_mod]
      have h:D%8=0∨D%8=4:=by omega
      rcases h with h | h <;> norm_num [h]
    rw [wa,add_zero,Nat.mod_mod] at hre
    omega
theorem zero_scaled (v:Vec (ZMod 25)) (r:ZMod 25) (h:zeroCoord v) :
    zeroCoord (vmap (r * ·) v):=by
  rcases h with h | h | h
  · exact Or.inl (by simp [vmap,h])
  · exact Or.inr (Or.inl (by simp [vmap,h]))
  · exact Or.inr (Or.inr (by simp [vmap,h]))
theorem rotated_vector
    (three:∀ n:ℕ,n%4 ≠ 0 → n%8 ≠ 7 → ∃ x y z:ℤ,(n:ℤ)=x^2+y^2+z^2)
    {s p:ℕ} (hp:p%2=1) (hp5:p%5 ≠ 0) (bu:7569 < p)
    (v:Vec ℤ) (hv:vnorm v=5*(s:ℤ)) :
    ∃ w:Vec ℤ,vnorm w=5*((s*p^2:ℕ):ℤ)∧zeroCoord (res w):=by
  obtain ⟨u,a,b,c,hu,a5,d3,iq⟩:=sorted_residues v
  rw [hv] at hu
  by_cases hz:zeroCoord (res u)
  · let w:=vmap ((p:ℤ) * ·) u
    refine ⟨w,?_,?_⟩
    · calc
        vnorm w=(p:ℤ)^2*vnorm u:=by simp only [vnorm,vmap,w]; ring
        _ = _:=by rw [hu]; push_cast; ring
    · have hr:res w=vmap ((p:ZMod 25) * ·) (res u):=by
        simp [w,vmap]
      rw [hr]
      exact zero_scaled _ _ hz
  have ha:0 < a.val:=by
    by_contra! hn
    have hae:a.val=0:=by omega
    apply hz
    exact Or.inl (by simp [iq,vmap,hae])
  obtain ⟨u',i,r,z8,a38⟩:=orient_exists hu ha a5 d3 iq
  let p':Fin 25:=⟨p%25,Xs _ (by decide)⟩
  let d:=chosen i p'
  have hd:d ≤ 12:=chosen_le i p'
  obtain ⟨D,hD,b14,wy,wx⟩:=lift_exponent hd hp bu
  obtain ⟨x,y,z,c0⟩:=three (p-D^2) wy wx
  obtain ⟨W,a',b',c',hW,gy,a99,hWr⟩:=sorted_residues (x,y,z)
  have hWn:vnorm W=((p-D^2:ℕ):ℤ):=hW.trans c0.symm
  have aa:(d:ZMod 25)=(D:ZMod 25):=(ZMod.natCast_eq_natCast_iff _ _ _).mpr b14.symm
  have hqn:(D:ℤ)^2+vnorm W=p:=by rw [hWn]; push_cast [XW hD]; ring
  have b4:(d^2+a'.val^2+b'.val^2+c'.val^2)%25=p'.val:=by
    change _ = p%25
    apply (ZMod.natCast_eq_natCast_iff' _ _ 25).mp
    simp only [Nat.cast_add,Nat.cast_pow]
    rw [aa]
    have h:((vnorm W:ℤ):ZMod 25)=vnorm (natRes (a'.val,b'.val,c'.val)) :=
      (vnorm_cast W).trans (congrArg vnorm hWr)
    have hh:=congrArg (λ n:ℤ ↦ (n:ZMod 25)) hqn
    push_cast at hh
    change ((vnorm W:ℤ):ZMod 25)=(a'.val:ZMod 25)^2+(b'.val:ZMod 25)^2 +
      (c'.val:ZMod 25)^2 at h
    linear_combination hh-h
  have hpu:p'.val % 5 ≠ 0:=by dsimp [p']; omega
  have pe:=good_complete i p' a' b' c' hpu gy a99 b4
  simp only [goodCheck,List.any_eq_true,List.mem_finRange,true_and,Bool.or_eq_true,beq_iff_eq] at pe
  obtain ⟨j,k,e,he⟩:=pe
  let q:=twist (D:ℤ) W j k e
  let q':=twist (d:ZMod 25) (natRes (a'.val,b'.val,c'.val)) j k e
  have p7:zeroCoord (rotation q' (key i)):=by
    simpa only [zeroCoord,or_assoc,q',d,natRes,vmap] using he
  have hqc:qmap (Int.cast:ℤ → ZMod 25) q=q':=by
    dsimp only [q,q']
    rw [twist_map (Int.cast:ℤ → ZMod 25) (λ x ↦ Z6 x),Int.cast_natCast]
    change twist (D:ZMod 25) (res W) j k e = _
    rw [hWr,← aa]
  refine ⟨rotation q u',?_,?_⟩
  · rw [rotation_norm,twist_norm,hqn,z8,hu]
    push_cast
    ring
  · have pr:res (rotation q u')=rotation (qmap (Int.cast:ℤ → ZMod 25) q) (res u') :=
      rotation_cast q u'
    rw [pr,hqc,a38,rotation_scale]
    exact zero_scaled _ _ p7
end Erdos940Rotation
namespace Erdos940PrimeMultipliers
open Erdos940Rotation
theorem representable_of_five_norm {n:ℕ} {x y z:ℤ}
    (hn:x^2+y^2+z^2=5*(n:ℤ)) (hz:(z:ZMod 25)=0):Representable n:=by
  obtain ⟨w,hw⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd z 25).mp hz
  have ec:=congrArg (λ a:ℤ ↦ (a:ZMod 5)) hn
  rw [hw] at ec
  push_cast at ec
  have h0:(x:ZMod 5)^2+(y:ZMod 5)^2=0:=by
    have h5:(5:ZMod 5)=0:=by decide
    have h25:(25:ZMod 5)=0:=by decide
    simpa only [h25,h5,zero_mul,zero_pow (by decide:(2:ℕ) ≠ 0),add_zero] using ec
  have hm:((x:ZMod 5)+2*(y:ZMod 5))*((x:ZMod 5)-2*(y:ZMod 5))=0:=by
    calc
      _ = (x:ZMod 5)^2-4*(y:ZMod 5)^2:=by ring
      _ = (x:ZMod 5)^2+(y:ZMod 5)^2:=by rw [show (4:ZMod 5) = -1 by decide]; ring
      _ = 0:=h0
  let _:Fact (Nat.Prime 5):=⟨Nat.prime_five⟩
  have hy:∃ Y:ℤ,Y^2=y^2∧((x:ZMod 5)+2*(Y:ZMod 5))=0:=by
    rcases mul_eq_zero.mp hm with h | h
    · exact ⟨y,rfl,h⟩
    · exact ⟨-y,neg_sq _,by simpa only [Z6,mul_neg,← ZE] using h⟩
  obtain ⟨Y,hY,hYc⟩:=hy
  have zo:(5:ℤ)∣x+2*Y:=by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (x+2*Y) 5).mp
    push_cast
    exact hYc
  obtain ⟨a,ha⟩:=zo
  let b:=2*a-Y
  have hb:2*x-Y=5*b:=by dsimp [b]; linarith only [ha]
  have a0:25*(a^2+b^2)=5*(x^2+Y^2):=by
    calc
      _ = (5*a)^2+(5*b)^2:=by ring
      _ = _:=by rw [← ha,← hb]; ring
  have q6:(n:ℤ)=a^2+b^2+125*w^2:=by
    rw [hw] at hn
    push_cast at hn
    nlinarith only [a0,hn,hY]
  exact representable_of_int_diagonal (Nat.Full.one_right 2) (Nat.Full.one_right 2)
    (full_pow (x:=5) (k:=3) (by decide)) (by simpa using q6)
theorem representable_of_zero_coord {n:ℕ} {v:Vec ℤ} (hv:vnorm v=5*(n:ℤ))
    (hz:zeroCoord (res v)):Representable n:=by
  rcases v with ⟨x,y,z⟩
  change x^2+y^2+z^2=5*(n:ℤ) at hv
  rcases hz with hx | hy | hz
  · exact representable_of_five_norm (x:=y) (y:=z) (by linarith only [hv]) hx
  · exact representable_of_five_norm (x:=x) (y:=z) (by linarith only [hv]) hy
  · exact representable_of_five_norm hv hz
end Erdos940PrimeMultipliers
open Erdos940PrimeMultipliers Erdos940Rotation
theorem E940asm.h2:OMA.R_Erdos940_erdos_940_variants_three_powerful_R2.H2:=by
  intro s hs z5
  apply Filter.eventually_atTop.mpr
  refine ⟨7570,λ p bu hp ↦ ?_⟩
  change Representable (s*p^2)
  by_cases h7:s % 8=7
  · have c85:(5*s)%8=3:=by omega
    obtain ⟨x,y,z,hsq⟩:=ThreeSquaresDirichlet.three_squares (n:=5*s) (by omega) (by omega)
    have hv:vnorm (x,y,z)=5*(s:ℤ):=by
      simpa only [vnorm,Nat.cast_mul,Nat.cast_ofNat] using hsq.symm
    have a7:p % 2=1:=Qm.mp (hp.odd_of_ne_two (by omega))
    have hp5:p % 5 ≠ 0:=by
      intro h
      have he:=(Qk Nat.prime_five hp).mp (ZU h)
      omega
    obtain ⟨v,o7,hz⟩:=rotated_vector (λ _ ↦ ThreeSquaresDirichlet.three_squares)
      a7 hp5 (by omega) (x,y,z) hv
    exact representable_of_zero_coord o7 hz
  · exfalso
    apply z5
    change Representable s
    have h4:s % 4 ≠ 0:=by
      intro h
      exact (Q9.mp hs) 2 Qn (ZU h)
    obtain ⟨x,y,z,hn⟩:=ThreeSquaresDirichlet.three_squares h4 h7
    exact representable_of_int_diagonal (Nat.Full.one_right 2) (Nat.Full.one_right 2)
      (Nat.Full.one_right 2) (by simpa using hn)

end
section
open Matrix
namespace ThreeSquares
def IsSum3Sq (n:ℤ):Prop:=∃ x y z:ℤ,x^2+y^2+z^2=n
theorem IsSum3Sq.mul_sq {n:ℤ} (k:ℤ) (h:IsSum3Sq n) :
    IsSum3Sq (k^2*n):=by
  obtain ⟨x,y,z,c0⟩:=h
  exact ⟨k*x,k*y,k*z,by linear_combination (k^2)*c0⟩
lemma odd_sq_mod8 {k:ℕ} (hk:¬ 2∣k):k^2 % 8=1:=by
  obtain ⟨j,hj⟩:∃ j,k=2*j+1:=⟨k/2,by omega⟩
  obtain ⟨t,ht⟩:∃ t,j*(j+1)=2*t:=(XU j).exists_two_nsmul _
  have:k^2=8*t+1:=by grind
  omega
theorem isSum3Sq_of_core
    (core:∀ m:ℕ,Squarefree m →
      (m % 8=1∨m % 8=2∨m % 8=3∨m % 8=5∨m % 8=6) →
      IsSum3Sq (m:ℤ)) :
    ∀ n:ℕ,0 < n → (∀ a b:ℕ,n ≠ 4^a*(8*b+7)) →
      IsSum3Sq (n:ℤ):=by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn g5
    by_cases h4:4∣n
    · obtain ⟨m,rfl⟩:=h4
      have hm:IsSum3Sq (m:ℤ) :=
        IH m (by omega) (by omega)
          (λ a b a5 ↦ g5 (a+1) b (by rw [a5]; ring))
      obtain ⟨x,y,z,c0⟩:=hm
      exact ⟨2*x,2*y,2*z,by push_cast; linear_combination (4:ℤ)*c0⟩
    · by_cases h8:n % 8=7
      · exact absurd (by omega:n=4^0*(8*(n/8)+7))
          (g5 0 (n/8))
      ·
        obtain ⟨m,k,i1,d7⟩:=Wd n
        have jh:¬ 2∣k:=by
          intro ⟨j,hj⟩
          exact h4 ⟨j^2*m,by subst hj; rw [← i1]; ring⟩
        have yf:k^2 % 8=1:=odd_sq_mod8 jh
        have xx:m % 8=n % 8:=by
          have h1:n % 8=k^2 % 8*(m % 8) % 8:=by
            rw [← Z1,i1]
          grind
        have gt:IsSum3Sq (m:ℤ):=by grind
        have:=gt.mul_sq (k:ℤ)
        rwa [show ((k:ℤ))^2*(m:ℤ)=((n:ℕ):ℤ) by
          rw [← i1]; push_cast; ring] at this
end ThreeSquares
namespace Dirichlet
open Finset Function
end Dirichlet
namespace Ankeny
def formR (m c b t x y z:ℤ):ℤ:=t*(c*x+b*y)+m*z
def formPsi (c b h' x y:ℤ):ℤ:=c*x^2+2*b*x*y+h'*y^2
def formQ (m c b h' t x y z:ℤ):ℤ :=
  formR m c b t x y z^2+formPsi c b h' x y
theorem c_mul_formPsi {m c b h':ℤ} (b0:c*h'=b^2+m) (x y:ℤ) :
    c*formPsi c b h' x y=(c*x+b*y)^2+m*y^2:=by
  unfold formPsi
  linear_combination y^2*b0
theorem formPsi_nonneg {m c b h':ℤ} (hc:0 < c) (hm:0 < m)
    (b0:c*h'=b^2+m) (x y:ℤ):0 ≤ formPsi c b h' x y:=by
  have h:=c_mul_formPsi b0 x y
  nlinarith [Qg (c*x+b*y),Qg y]
theorem formPsi_pos {m c b h':ℤ} (hc:0 < c) (hm:0 < m)
    (b0:c*h'=b^2+m) {x y:ℤ} (hxy:x ≠ 0∨y ≠ 0) :
    0 < formPsi c b h' x y:=by
  have h:=c_mul_formPsi b0 x y
  by_cases hy:y=0
  · subst hy
    have hx:x ≠ 0:=by omega
    have h2:0 < (c*x)^2:=by positivity
    nlinarith [h]
  · have dr:0 < y^2:=by
      rcases lt_or_gt_of_ne hy with h' | h' <;> nlinarith
    nlinarith [h,Qg (c*x+b*y),mul_pos hm dr]
theorem formQ_pos {m c b h' t:ℤ} (hc:0 < c) (hm:0 < m)
    (b0:c*h'=b^2+m) {x y z:ℤ}
    (c0:¬(x=0∧y=0∧z=0)) :
    0 < formQ m c b h' t x y z:=by
  by_cases hxy:x=0∧y=0
  · obtain ⟨rfl,rfl⟩:=hxy
    have hz:z ≠ 0:=fun hz => c0 ⟨rfl,rfl,hz⟩
    have hQ:formQ m c b h' t 0 0 z=(m*z)^2:=by simp [formQ,formR,formPsi]
    rw [hQ]
    have td:m*z ≠ 0:=mul_ne_zero hm.ne' hz
    rcases lt_or_gt_of_ne td with h' | h' <;> nlinarith
  · have kv:x ≠ 0∨y ≠ 0:=by tauto
    have h1:=formPsi_pos hc hm b0 kv
    have h2:=Qg (formR m c b t x y z)
    unfold formQ
    linarith
theorem m_dvd_formQ {m c b h' t:ℤ} (b0:c*h'=b^2+m)
    (k9:m∣c*t^2+1) (d2:IsCoprime c m) (x y z:ℤ) :
    m∣formQ m c b h' t x y z:=by
  obtain ⟨k,hk⟩:=k9
  have a8:m∣c*formQ m c b h' t x y z:=by
    refine ⟨k*(c*x+b*y)^2+2*c*t*(c*x+b*y)*z
      + c*m*z^2+y^2,?_⟩
    unfold formQ formR formPsi
    grind
  exact d2.symm.dvd_of_dvd_mul_left a8
theorem eq_of_dvd_of_lt_two_mul {m v:ℤ} (hm:0 < m) (hv:m∣v)
    (h0:0 < v) (h2:v < 2*m):v=m:=by
  obtain ⟨k,rfl⟩:=hv
  have h1:1 ≤ k:=by nlinarith
  have jh:k < 2:=by nlinarith
  have hk:k=1:=by omega
  rw [hk,mul_one]
theorem formQ_eq_m {m c b h' t:ℤ} (hc:0 < c) (hm:0 < m)
    (b0:c*h'=b^2+m) (k9:m∣c*t^2+1) (d2:IsCoprime c m)
    {x y z:ℤ} (a4:¬(x=0∧y=0∧z=0))
    (b7:formQ m c b h' t x y z < 2*m) :
    formQ m c b h' t x y z=m :=
  eq_of_dvd_of_lt_two_mul hm (m_dvd_formQ b0 k9 d2 x y z)
    (formQ_pos hc hm b0 a4) b7
theorem even_padicValNat_of_not_isSquare {p m:ℕ} [hp:Fact p.Prime]
    (sx:¬ IsSquare (-(m:ZMod p))) :
    ∀ N a b:ℕ,N=a^2+m*b^2 → N ≠ 0 → Even (padicValNat p N):=by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro a b hN eu
    by_cases bf:p∣N
    · have v6:p∣b:=by
        by_contra v6
        apply sx
        have i2:(b:ZMod p) ≠ 0:=fun i2 =>
          v6 ((CharP.cast_eq_zero_iff (ZMod p) p b).mp i2)
        have c8:((a:ZMod p))^2+(m:ZMod p)*((b:ZMod p))^2=0:=by
          have h1:((N:ℕ):ZMod p)=0:=(CharP.cast_eq_zero_iff _ p N).mpr bf
          rw [hN] at h1
          grind
        refine ⟨(a:ZMod p)*((b:ZMod p))⁻¹,?_⟩
        field_simp
        linear_combination -c8
      have op:p∣a:=by
        have tk:p∣m*b^2:=Ze (XD v6 Zn) m
        have cy:p∣a^2:=by
          have b3:=ZJ bf tk
          have a0:N-m*b^2=a^2:=by omega
          rwa [a0] at b3
        exact hp.out.dvd_of_dvd_pow cy
      obtain ⟨a',rfl⟩:=op
      obtain ⟨b',rfl⟩:=v6
      have k2:N=p^2*(a'^2+m*b'^2):=by rw [hN]; ring
      have u5:a'^2+m*b'^2 ≠ 0:=by
        intro h0
        rw [h0,mul_zero] at k2
        exact eu k2
      have a58:2 ≤ p:=hp.out.two_le
      have b7:a'^2+m*b'^2 < N:=by
        have h1:0 < a'^2+m*b'^2:=Qe u5
        have s8:4 ≤ p^2:=by nlinarith
        nlinarith [k2,h1,s8]
      have a7:p^2 ≠ 0:=Qu 2 hp.out.pos.ne'
      have i3:padicValNat p N
          = 2+padicValNat p (a'^2+m*b'^2):=by
        rw [k2,padicValNat.mul a7 u5,XZ]
      rw [i3]
      exact Even.add ⟨1,rfl⟩ (IH _ b7 a' b' rfl u5)
    · rw [Q6 bf]
      exact Even.zero
theorem core_of_minkowski_point
    {m:ℕ} (hm:0 < m) (d7:Squarefree m)
    {q:ℕ} (hq:q.Prime) (b5:q % 4=1)
    {δ c b h' t:ℤ} (hδ:δ=1∨δ=2) (cn:c=δ*q)
    (b0:c*h'=b^2+(m:ℤ))
    (k9:(m:ℤ)∣c*t^2+1)
    (d2:IsCoprime c (m:ℤ))
    (dh:∀ p:ℕ,p.Prime → p∣m → p ≠ 2 → IsSquare ((-c:ℤ):ZMod p))
    {x y z:ℤ} (a4:¬(x=0∧y=0∧z=0))
    (b7:formQ (m:ℤ) c b h' t x y z < 2*m) :
    ThreeSquares.IsSum3Sq (m:ℤ):=by
  have hc:0 < c:=by grind
  have q7:(0:ℤ) < (m:ℤ):=by exact_mod_cast hm
  have hQm:=formQ_eq_m hc q7 b0 k9 d2 a4 b7
  have w5:=c_mul_formPsi b0 x y
  have rj:0 ≤ formPsi c b h' x y:=formPsi_nonneg hc q7 b0 x y
  set v:ℤ:=formPsi c b h' x y with hvd
  set R₁:ℤ:=formR (m:ℤ) c b t x y z with hRd
  have hv:R₁^2+v=(m:ℤ):=by tauto
  have vj:((v.toNat:ℕ):ℤ)=v:=Int.toNat_of_nonneg rj
  have nw:∃   X Y:ℕ,v.toNat=X^2+Y^2:=by
    rw [Zr]
    intro p o6 mv
    have b6:p.Prime:=Nat.prime_of_mem_primeFactors o6
    haveI:Fact p.Prime:=⟨b6⟩
    have sp:p∣v.toNat:=Nat.dvd_of_mem_primeFactors o6
    have es:v.toNat ≠ 0:=(Nat.mem_primeFactors.mp o6).2.2
    have a7:p ≠ 2:=by omega
    have sg:p ≠ q:=by omega
    have k6:Prime ((p:ℕ):ℤ):=QK.mp b6
    have t3:((p:ℕ):ℤ)∣v:=by
      have h:=Int.natCast_dvd_natCast.mpr sp
      grind
    have aa:¬  ((p:ℕ):ℤ)∣c:=by
      rw [cn]
      intro a8
      rcases k6.dvd_mul.mp a8 with cg | jx
      · rcases hδ with h1 | h1 <;> rw [h1] at cg
        · exact k6.not_unit (isUnit_of_dvd_one cg)
        · have r6:p∣2:=by exact_mod_cast cg
          exact a7 ((Qk b6 Qn).mp r6)
      · have ok:p∣q:=by exact_mod_cast jx
        exact sg ((Qk b6 hq).mp ok)
    have a59:((c:ℤ):ZMod p) ≠ 0:=by
      intro h0
      exact aa ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
    by_cases i8:p∣m
    ·
      exfalso
      have bc:((p:ℕ):ℤ)∣(m:ℤ):=Int.natCast_dvd_natCast.mpr i8
      have sr:((p:ℕ):ℤ)∣R₁:=by
        refine k6.dvd_of_dvd_pow (n:=2) ?_
        have vo:R₁^2=(m:ℤ)-v:=by rw [← hv]; ring
        rw [vo]
        exact dvd_sub bc t3
      have ss:((p:ℕ):ℤ)∣(c*x+b*y):=by
        refine k6.dvd_of_dvd_pow (n:=2) ?_
        have we:(c*x+b*y)^2=c*v-(m:ℤ)*y^2:=by omega
        rw [we]
        exact dvd_sub (Ze t3 c) (X0 bc (y^2))
      obtain ⟨m₁,i9⟩:=i8
      have a57:¬ p∣m₁:=by
        rintro ⟨k,hk⟩
        have hu:=Nat.isUnit_iff.mp (d7 p ⟨k,by rw [i9,hk]; ring⟩)
        omega
      obtain ⟨R',et⟩:=sr
      obtain ⟨A',wf⟩:=ss
      have y8:(m:ℤ)=((p:ℕ):ℤ)*((m₁:ℕ):ℤ):=by omega
      have bb:((p:ℕ):ℤ) ≠ 0:=by omega
      have i5:(c-y^2)*((m₁:ℕ):ℤ)
          = ((p:ℕ):ℤ)*(c*R'^2+A'^2):=by
        refine mul_left_cancel₀ bb ?_
        linear_combination (-c)*hv+w5+(c*(R₁+((p:ℕ):ℤ)*R'))*et
          + ((c*x+b*y)+((p:ℕ):ℤ)*A')*wf
          + (-(c-y^2))*y8
      have w3:((p:ℕ):ℤ)∣(c-y^2):=by
        rcases k6.dvd_mul.mp ⟨c*R'^2+A'^2,i5⟩ with h | h
        · exact h
        · omega
      have md:IsSquare ((c:ℤ):ZMod p):=by
        have h0:((c-y^2:ℤ):ZMod p)=0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr w3
        push_cast at h0
        exact ⟨((y:ℤ):ZMod p),by linear_combination h0⟩
      have fm:IsSquare ((-c:ℤ):ZMod p):=dh p b6 ⟨m₁,i9⟩ a7
      have p9:IsSquare (-1:ZMod p):=by
        have b2:=fm.mul md.inv
        grind
      rw [Q7] at p9
      exact p9 mv
    ·
      have a66:((m:ℕ):ZMod p) ≠ 0:=by
        intro h0
        exact i8 ((CharP.cast_eq_zero_iff (ZMod p) p m).mp h0)
      have mx:¬   IsSquare (-((m:ℕ)):ZMod p):=by
        intro hsq
        have t2:IsSquare ((m:ℕ):ZMod p):=by
          have kw:((v:ℤ):ZMod p)=0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr t3
          have a6:=congrArg (λ w:ℤ ↦ (w:ZMod p)) hv
          push_cast at a6
          rw [kw] at a6
          exact ⟨((R₁:ℤ):ZMod p),by linear_combination -a6⟩
        have t4:IsSquare (-1:ZMod p):=by
          have b2:=hsq.mul t2.inv
          grind
        rw [Q7] at t4
        omega
      have nt:c.natAbs*v.toNat
          = (c*x+b*y).natAbs^2+m*y.natAbs^2:=by
        have a6:((c.natAbs*v.toNat:ℕ):ℤ)
            = (((c*x+b*y).natAbs^2+m*y.natAbs^2:ℕ):ℤ):=by
          push_cast
          rw [QD hc.le,sq_abs,sq_abs,vj]
          linarith [w5]
        exact_mod_cast a6
      have r0:c.natAbs ≠ 0:=by omega
      have ba:c.natAbs*v.toNat ≠ 0:=Nat.mul_ne_zero r0 es
      have d6:=even_padicValNat_of_not_isSquare mx
        (c.natAbs*v.toNat) (c*x+b*y).natAbs y.natAbs nt ba
      have bd:¬ p∣c.natAbs:=by
        intro a8
        exact aa (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr a8))
      rw [padicValNat.mul r0 es,
        Q6 bd,zero_add] at d6
      exact d6
  obtain ⟨X,Y,hXY⟩:=nw
  refine ⟨R₁,X,Y,?_⟩
  have kx:v=(X:ℤ)^2+(Y:ℤ)^2:=by linarith
  linarith [hv,kx]
theorem exists_prime_delta (m₀:ℕ) (tb:0 < m₀) (c2:¬ 2∣m₀)
    (δ:ℕ) (hδ:δ=1∨δ=2) (r:ℕ) (hr:r=1∨r=5) (N₀:ℕ) :
    ∃ q:ℕ,q.Prime∧N₀ < q∧q % 8=r∧(m₀:ℤ)∣(δ:ℤ)*q+1:=by
  haveI:NeZero m₀:=⟨tb.ne'⟩
  haveI:NeZero (8*m₀):=⟨by positivity⟩
  have wg:Nat.Coprime 8 m₀:=by
    have h2:Nat.Coprime 2 m₀:=(Qh Qn).mpr c2
    have h8:=h2.pow_left 3
    omega
  have rb:IsUnit ((δ:ℕ):ZMod m₀):=by
    rcases hδ with h1 | h1 <;> subst h1
    · simp
    · rw [Nat.cast_ofNat]
      refine (ZMod.isUnit_iff_coprime 2 m₀).mpr ?_
      exact (Qh Qn).mpr c2
  have hru:IsUnit ((r:ℕ):ZMod 8):=by
    rcases hr with h1 | h1 <;> subst h1
    · simp
    · decide
  set w:ZMod m₀:=-(((δ:ℕ):ZMod m₀))⁻¹ with hw
  have hwu:IsUnit w:=by
    rw [hw]
    have b2:(-((((δ:ℕ):ZMod m₀)))⁻¹)*(-(((δ:ℕ):ZMod m₀)))=1:=by grind [neg_mul_neg,mul_comm,Zq]
    exact ⟨⟨_,_,b2,by rwa [mul_comm] at b2⟩,rfl⟩
  set e2:=ZMod.chineseRemainder wg with w0
  set α:ZMod (8*m₀):=e2.symm (((r:ℕ):ZMod 8),w) with hα
  have aq:IsUnit α:=by grind [Prod.isUnit_iff,IsUnit.map]
  obtain ⟨q,j4,f9,mq⟩:=Zu aq N₀
  have c4:((q:ZMod 8),(q:ZMod m₀))=(((r:ℕ):ZMod 8),w):=by
    have h1:e2 ((q:ℕ):ZMod (8*m₀))=(((r:ℕ):ZMod 8),w):=by aesop
    rw [map_natCast] at h1
    omega
  have i0:q % 8=r:=by
    have h1:(q:ZMod 8)=((r:ℕ):ZMod 8):=(Prod.mk.injEq _ _ _ _).mp c4 |>.1
    have h2:q % 8=r % 8:=(ZMod.natCast_eq_natCast_iff' q r 8).mp h1
    omega
  have mo:(m₀:ℤ)∣(δ:ℤ)*q+1:=by
    have h1:(q:ZMod m₀)=w:=(Prod.mk.injEq _ _ _ _).mp c4 |>.2
    have h2:(((δ:ℤ)*q+1:ℤ):ZMod m₀)=0:=by
      push_cast
      rw [h1,hw]
      have:=Zq _ rb
      grind
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m₀).mp h2
  exact ⟨q,f9,j4,i0,mo⟩
open scoped NumberTheorySymbols in
theorem jacobi_chain_odd {m:ℕ} (c7:m % 2=1)
    {δ q:ℕ} (b5:q % 4=1) (a9:q % 2=1)
    (k4:(δ=1∧m % 4=1)∨(δ=2∧m % 8=3))
    (c5:(m:ℤ)∣(δ:ℤ)*q+1) :
    J((-(m:ℤ)) | q)=1:=by
  have c9:Odd m:=Qm.mpr c7
  have g0:Odd q:=Qm.mpr a9
  have h1:J((-(m:ℤ)) | q)=J((-1:ℤ) | q)*J(((m:ℕ):ℤ) | q):=by grind [jacobiSym.mul_left]
  have h2:J((-1:ℤ) | q)=1:=by
    rw [Ql g0,ZMod.χ₄_nat_eq_if_mod_four]
    omega
  have h3:J(((m:ℕ):ℤ) | q)=J(((q:ℕ):ℤ) | m) :=
    (Qf b5 c9).symm
  have al:Int.gcd ((δ:ℕ):ℤ) m=1:=by aesop
  have h4:J(((δ:ℕ):ℤ) | m)*J(((q:ℕ):ℤ) | m)=J((-1:ℤ) | m):=by
    rw [← jacobiSym.mul_left]
    refine Q3 ?_
    have m0:(((δ:ℕ):ℤ)*((q:ℕ):ℤ)) ≡ (-1:ℤ) [ZMOD (m:ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show (((δ:ℕ):ℤ)*((q:ℕ):ℤ))-(-1)=(δ:ℤ)*q+1 by ring]
        exact c5))
    exact m0
  have hsq:=X2 al
  have h5 : J(((q:ℕ):ℤ) | m)
      = J(((δ:ℕ):ℤ) | m)*J((-1:ℤ) | m):=by
    calc J(((q:ℕ):ℤ) | m)
        = J(((δ:ℕ):ℤ) | m)^2*J(((q:ℕ):ℤ) | m):=by rw [hsq,one_mul]
      _ = J(((δ:ℕ):ℤ) | m)
          * (J(((δ:ℕ):ℤ) | m)*J(((q:ℕ):ℤ) | m)):=by ring
      _ = J(((δ:ℕ):ℤ) | m)*J((-1:ℤ) | m):=by rw [h4]
  rcases k4 with ⟨h6,j0⟩ | ⟨h6,tn⟩ <;> subst h6
  · have e1:J(((1:ℕ):ℤ) | m)=1:=by
      norm_num [QS]
    have e2:J((-1:ℤ) | m)=1:=by
      rw [Ql c9,ZMod.χ₄_nat_eq_if_mod_four]
      simp [c7,j0]
    rw [h1,h2,h3,h5,e1,e2]
    norm_num
  · have j0:m % 4=3:=by omega
    have e1:J(((2:ℕ):ℤ) | m) = -1:=by
      rw [show ((2:ℕ):ℤ)=(2:ℤ) by norm_num,
        QH c9,ZMod.χ₈_nat_eq_if_mod_eight]
      omega
    have e2:J((-1:ℤ) | m) = -1:=by
      rw [Ql c9,ZMod.χ₄_nat_eq_if_mod_four]
      omega
    rw [h1,h2,h3,h5,e1,e2]
    norm_num
open scoped NumberTheorySymbols in
theorem jacobi_chain_even {m₀:ℕ} (t7:m₀ % 2=1)
    {q:ℕ} (a9:q % 2=1) (b5:q % 4=1)
    (k1:(m₀ % 4=1∧q % 8=1)∨(m₀ % 4=3∧q % 8=5))
    (c5:(m₀:ℤ)∣(q:ℤ)+1) :
    J((-((2*m₀:ℕ):ℤ)) | q)=1:=by
  have c9:Odd m₀:=Qm.mpr t7
  have g0:Odd q:=Qm.mpr a9
  have h1:J((-((2*m₀:ℕ):ℤ)) | q)
      = J((-1:ℤ) | q)*(J((2:ℤ) | q)*J(((m₀:ℕ):ℤ) | q)):=by
    rw [← jacobiSym.mul_left,← jacobiSym.mul_left]
    congr 1
    push_cast
    ring
  have h2:J((-1:ℤ) | q)=1:=by
    rw [Ql g0,ZMod.χ₄_nat_eq_if_mod_four]
    omega
  have h3:J(((m₀:ℕ):ℤ) | q)=J(((q:ℕ):ℤ) | m₀) :=
    (Qf b5 c9).symm
  have h4:J(((q:ℕ):ℤ) | m₀)=J((-1:ℤ) | m₀):=by
    refine Q3 ?_
    have m0:(((q:ℕ):ℤ)) ≡ (-1:ℤ) [ZMOD (m₀:ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show (((q:ℕ):ℤ))-(-1)=(q:ℤ)+1 by ring]
        exact c5))
    exact m0
  rcases k1 with ⟨j0,i0⟩ | ⟨j0,i0⟩
  · have e1:J((2:ℤ) | q)=1:=by
      rw [QH g0,ZMod.χ₈_nat_eq_if_mod_eight]
      simp [a9,i0]
    have e2:J((-1:ℤ) | m₀)=1:=by
      rw [Ql c9,ZMod.χ₄_nat_eq_if_mod_four]
      simp [t7,j0]
    rw [h1,h2,h3,h4,e1,e2]
    norm_num
  · have e1:J((2:ℤ) | q) = -1:=by
      rw [QH g0,ZMod.χ₈_nat_eq_if_mod_eight]
      simp [a9,i0]
    have e2:J((-1:ℤ) | m₀) = -1:=by
      rw [Ql c9,ZMod.χ₄_nat_eq_if_mod_four]
      simp [t7,j0]
    rw [h1,h2,h3,h4,e1,e2]
    norm_num
theorem exists_b_h' {m q:ℕ} [Fact q.Prime] (a9:q % 2=1)
    {δ:ℕ} (hδ:δ=1∨δ=2) (tc:δ=2 → m % 2=1)
    (hsq:IsSquare (-((m:ℕ):ZMod q))) :
    ∃ b h':ℤ,((δ:ℤ)*q)*h'=b^2+(m:ℤ):=by
  obtain ⟨r,hr⟩:=hsq
  have cu:(q:ℤ)∣((r.val:ℤ))^2+m:=by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
    push_cast at hr ⊢
    rw [ZMod.natCast_rightInverse r]
    grind
  rcases hδ with h1 | h1 <;> subst h1
  · obtain ⟨h',ca⟩:=cu
    refine ⟨(r.val:ℤ),h',?_⟩
    push_cast
    linarith [ca]
  · have c7  := tc  rfl
    set b:ℤ:=if 2∣(r.val:ℤ) then (r.val:ℤ)+q else (r.val:ℤ) with hb
    have iy:(q:ℤ)∣b^2+m:=by
      rw [hb]
      split_ifs with h
      · have t8:((r.val:ℤ)+q)^2+m
            = ((r.val:ℤ)^2+m)+(q:ℤ)*(2*r.val+q):=by ring
        rw [t8]
        exact dvd_add cu (Dvd.intro _ rfl)
      · exact cu
    have r5:(2:ℤ)∣b^2+m:=by
      obtain ⟨k,hk⟩:∃ k,b=2*k+1:=⟨(b-1)/2,by omega⟩
      obtain ⟨j,hj⟩:∃ j,(m:ℤ)=2*j+1:=⟨((m:ℤ)-1)/2,by omega⟩
      exact ⟨2*k^2+2*k+j+1,by rw [hk,hj]; ring⟩
    have a1:IsCoprime (2:ℤ) (q:ℤ):=by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hc:Nat.Coprime 2 q :=
        (Qh Qn).mpr (by omega)
      simpa [Int.gcd] using hc
    obtain ⟨h',ca⟩:=a1.mul_dvd r5 iy
    refine ⟨b,h',?_⟩
    push_cast
    linarith [ca]
theorem exists_ankeny_data {m:ℕ} (hm:0 < m)
    (b4:m % 8=1∨m % 8=2∨m % 8=3∨m % 8=5∨m % 8=6) :
    ∃ (q:ℕ) (δ c b h' t:ℤ),
      q.Prime∧q % 4=1∧(δ=1∨δ=2)∧c=δ*q ∧
      c*h'=b^2+(m:ℤ)∧((m:ℤ)∣c*t^2+1) ∧
      IsCoprime c (m:ℤ) ∧
      (∀ p:ℕ,p.Prime → p∣m → p ≠ 2 → IsSquare ((-c:ℤ):ZMod p)):=by
  by_cases y5:m % 2=1
  ·
    set δN:ℕ:=if m % 8=3 then 2 else 1 with hδN
    have o0:δN=1∨δN=2:=by grind
    obtain ⟨q,f9,j4,i0,c5⟩ :=
      exists_prime_delta m hm (by omega) δN o0 1 (Or.inl rfl) m
    haveI:Fact q.Prime:=⟨f9⟩
    have b5:q % 4=1:=by omega
    have a9:q % 2=1:=by omega
    have k4:(δN=1∧m % 4=1)∨(δN=2∧m % 8=3):=by grind
    have hJ:=jacobi_chain_odd y5 b5 a9 k4 c5
    have hsq:IsSquare (-((m:ℕ):ZMod q)):=by
      have hs:=ZMod.isSquare_of_jacobiSym_eq_one hJ
      push_cast at hs
      omega
    obtain ⟨b,h',b0⟩:=exists_b_h' a9 o0 (λ _ ↦ y5) hsq
    have s7:Nat.Coprime q m:=by
      have g7:(Nat.gcd q m:ℤ)∣(δN:ℤ)*q+1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Q1 q m)) c5
      have j2:(Nat.gcd q m:ℤ)∣(δN:ℤ)*q :=
        Ze (Int.natCast_dvd_natCast.mpr (ZQ q m)) _
      have cm:(Nat.gcd q m:ℤ)∣1:=by
        have b3:=dvd_sub g7 j2
        grind
      have ei:(Nat.gcd q m:ℤ)=1 :=
        Z7 (by positivity) cm
      omega
    have al:Nat.Coprime δN m:=by
      rcases o0 with h1 | h1 <;> rw [h1]
      · exact Wr m
      · exact (Qh Qn).mpr (by omega)
    have d2:IsCoprime ((δN:ℤ)*q) ((m:ℕ):ℤ):=by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have a6:((δN:ℤ)*q)=(((δN*q:ℕ)):ℤ):=by push_cast; ring
      rw [a6,Int.gcd_natCast_natCast]
      exact Ws al s7
    refine ⟨q,(δN:ℤ),(δN:ℤ)*q,b,h',1,f9,b5,?_,rfl,b0,?_,d2,?_⟩
    · omega
    · grind
    · intro p b6 i8 a7
      have c3:((p:ℕ):ℤ)∣(δN:ℤ)*q+1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr i8) c5
      have h0:(((δN:ℤ)*q+1:ℤ):ZMod p)=0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr c3
      refine ⟨1,?_⟩
      push_cast at h0 ⊢
      linear_combination -h0
  ·
    have bn:(m/2) % 2=1:=by omega
    have bm:0 < m/2:=by omega
    have c7:m=2*(m/2):=by omega
    set r:ℕ:=if m % 8=2 then 1 else 5 with wz
    have mn:r=1∨r=5:=by grind
    obtain ⟨q,f9,j4,i0,c5⟩ :=
      exists_prime_delta (m/2) bm (by omega) 1 (Or.inl rfl) r mn m
    haveI:Fact q.Prime:=⟨f9⟩
    have b5:q % 4=1:=by omega
    have a9:q % 2=1:=by omega
    have o4:((m/2:ℕ):ℤ)∣(q:ℤ)+1:=by grind
    have k1:((m/2) % 4=1∧q % 8=1)∨((m/2) % 4=3∧q % 8=5):=by grind
    have hJ:=jacobi_chain_even bn a9 b5 k1 o4
    have vw:jacobiSym (-(m:ℤ)) q=1:=by grind
    have hsq:IsSquare (-((m:ℕ):ZMod q)):=by
      have hs:=ZMod.isSquare_of_jacobiSym_eq_one vw
      push_cast at hs
      omega
    obtain ⟨b,h',b0⟩ :=
      exists_b_h' a9 (Or.inl rfl) (λ h ↦ absurd h (by norm_num)) hsq
    have gb:(m:ℤ)∣(q:ℤ)+1:=by
      have dj:(2:ℤ)∣(q:ℤ)+1:=by omega
      have gu:IsCoprime (2:ℤ) ((m/2:ℕ):ℤ):=by
        rw [Int.isCoprime_iff_gcd_eq_one,
          show (2:ℤ)=((2:ℕ):ℤ) by norm_num,Int.gcd_natCast_natCast]
        exact (Qh Qn).mpr (by omega)
      have b2:=gu.mul_dvd dj o4
      grind
    have s7:Nat.Coprime q m:=by
      have g7:(Nat.gcd q m:ℤ)∣(q:ℤ)+1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Q1 q m)) gb
      have j2:(Nat.gcd q m:ℤ)∣(q:ℤ) :=
        Int.natCast_dvd_natCast.mpr (ZQ q m)
      have cm:(Nat.gcd q m:ℤ)∣1:=by
        have b3:=dvd_sub g7 j2
        grind
      have ei:(Nat.gcd q m:ℤ)=1 :=
        Z7 (by positivity) cm
      omega
    have d2:IsCoprime ((1:ℤ)*q) ((m:ℕ):ℤ):=by grind [Int.isCoprime_iff_gcd_eq_one,one_mul,Int.gcd_natCast_natCast]
    refine ⟨q,1,(1:ℤ)*q,b,h',1,f9,b5,Or.inl rfl,rfl,?_,?_,d2,?_⟩
    · omega
    · grind
    · intro p b6 i8 a7
      have ms:p∣m/2:=by
        rcases (ZK b6).mp (c7 ▸ i8) with h | h
        · exact absurd ((Qk b6 Qn).mp h) a7
        · exact h
      have c3:((p:ℕ):ℤ)∣(q:ℤ)+1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr ms) o4
      have h0:(((q:ℤ)+1:ℤ):ZMod p)=0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr c3
      refine ⟨1,?_⟩
      push_cast at h0 ⊢
      linear_combination -h0
def MinkowskiPoint:Prop :=
  ∀ m c b h' t:ℤ,0 < m → 0 < c → c*h'=b^2+m →
    ∃ x y z:ℤ,¬(x=0∧y=0∧z=0)∧formQ m c b h' t x y z < 2*m
theorem isSum3Sq_of_minkowskiPoint (W3:MinkowskiPoint) :
    ∀ n:ℕ,0 < n → (∀ a b:ℕ,n ≠ 4^a*(8*b+7)) →
      ThreeSquares.IsSum3Sq (n:ℤ):=by
  refine ThreeSquares.isSum3Sq_of_core ?_
  intro m d7 b4
  have hm:0 < m:=Qe (by rintro rfl; omega)
  obtain ⟨q,δ,c,b,h',t,f9,b5,hδ,cn,b0,k9,d2,dh⟩ :=
    exists_ankeny_data hm b4
  have hc:0 < c:=by grind
  obtain ⟨x,y,z,a4,b7⟩ :=
    W3 ((m:ℕ):ℤ) c b h' t (by exact_mod_cast hm) hc b0
  exact core_of_minkowski_point hm d7 f9 b5 hδ cn b0 k9 d2 dh a4 b7
end Ankeny
open Matrix
namespace Ankeny
lemma gamma_five_half:Real.Gamma ((3:ℝ)/2+1)=3/4*Real.sqrt Real.pi:=by
  rw [Real.Gamma_add_one (by norm_num),show ((3:ℝ)/2)=1/2+1 by norm_num,
    Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq]
  ring
lemma sqrt_pi_pos:0 < Real.sqrt Real.pi :=
  Qp.mpr Real.pi_pos
lemma volume_const_gt {m:ℝ} (hm:0 < m) :
    8 * (m*Real.sqrt m)
      < Real.sqrt (2*m)^3
        * (Real.sqrt Real.pi^3/Real.Gamma ((3:ℝ)/2+1)):=by
  have oi:0 < Real.sqrt m:=Qp.mpr hm
  have v1:0 < Real.sqrt 2:=Qp.mpr (by norm_num)
  have hsπ:=sqrt_pi_pos
  have di:Real.sqrt (2*m)=Real.sqrt 2*Real.sqrt m :=
    QP (by norm_num) m
  have tg:Real.sqrt m*Real.sqrt m=m:=Qo hm.le
  have x7:Real.sqrt 2*Real.sqrt 2=2:=Qo (by norm_num)
  have qz:Real.sqrt Real.pi*Real.sqrt Real.pi=Real.pi :=
    Qo Real.pi_pos.le
  have ra:(3:ℝ) < Real.pi:=X4
  have mg:(1:ℝ) < Real.sqrt 2:=by nlinarith
  have nj:Real.sqrt Real.pi^3/(3/4*Real.sqrt Real.pi)
      = 4/3*Real.pi:=by
    rw [div_eq_iff (by positivity)]
    linear_combination Real.sqrt Real.pi*qz
  have s4:(Real.sqrt 2*Real.sqrt m)^3
      = 2*Real.sqrt 2*(m*Real.sqrt m):=by
    linear_combination (Real.sqrt 2*Real.sqrt m^3)*x7
      + (2*Real.sqrt 2*Real.sqrt m)*tg
  rw [gamma_five_half,di,nj,s4,
    show 2*Real.sqrt 2*(m*Real.sqrt m)*(4/3*Real.pi)
      = 2*Real.sqrt 2*(4/3*Real.pi)*(m*Real.sqrt m) by ring]
  refine mul_lt_mul_of_pos_right ?_ (mul_pos hm oi)
  nlinarith [ra,mg,v1]
noncomputable def matM (m c b t:ℝ):Matrix (Fin 3) (Fin 3) ℝ :=
  !![t * c,t*b,m;
     Real.sqrt c,b/Real.sqrt c,0;
     0,Real.sqrt (m/c),0]
lemma matM_entries (m c b t:ℝ) (w:Fin 3 → ℝ) :
    (matM m c b t).mulVec w 0=t*c*w 0+t*b*w 1+m*w 2
    ∧ (matM m c b t).mulVec w 1
        = Real.sqrt c*w 0+b/Real.sqrt c*w 1
    ∧ (matM m c b t).mulVec w 2=Real.sqrt (m/c)*w 1:=by
  refine ⟨?_,?_,?_⟩ <;>
    simp [matM,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
lemma matM_det {m c b t:ℝ} (hc:0 < c) :
    (matM m c b t).det=m*Real.sqrt m:=by
  have h1:Real.sqrt c*Real.sqrt (m/c)=Real.sqrt m:=by
    rw [← QP hc.le,mul_div_cancel₀ _ hc.ne']
  rw [matM,Xh]
  simp only [Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.head_cons,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_fin_const,
    Matrix.cons_val_fin_one,Matrix.of_apply]
  linear_combination m*h1
lemma matM_normsq {m c b h' t:ℝ} (hm:0 < m) (hc:0 < c)
    (b0:c*h'=b^2+m) (w:Fin 3 → ℝ) :
    ((matM m c b t).mulVec w 0)^2+((matM m c b t).mulVec w 1)^2
      + ((matM m c b t).mulVec w 2)^2
      = (t*(c*w 0+b*w 1)+m*w 2)^2
        + (c*w 0^2+2*b*w 0*w 1+h'*w 1^2):=by
  obtain ⟨e0,e1,e2⟩:=matM_entries m c b t w
  rw [e0,e1,e2]
  set sc:ℝ:=Real.sqrt c with rt
  set u:ℝ:=Real.sqrt (m/c) with fe
  have iu:sc*sc=c:=Qo hc.le
  have hu:u*u*c=m:=by
    rw [fe,Qo (by positivity)]
    grind
  have vd:b/sc=b*sc/c:=by grind
  rw [vd]
  field_simp
  ring_nf
  linear_combination (w 1^2*c)*hu+((c*w 0+b*w 1)^2)*iu
    + (-(c*w 1^2))*b0
open MeasureTheory in
theorem exists_int_point {m c b h' t:ℝ} (hm:0 < m) (hc:0 < c)
    (b0:c*h'=b^2+m) :
    ∃ n : Fin 3 → ℤ,¬(n 0=0∧n 1=0∧n 2=0) ∧
      (t * (c * (n 0:ℝ)+b*(n 1:ℝ))+m*(n 2:ℝ))^2
        + (c * (n 0:ℝ)^2+2*b*(n 0:ℝ)*(n 1:ℝ)
            + h'*(n 1:ℝ)^2) < 2*m:=by
  classical
  have t2:0 < Real.sqrt m:=Qp.mpr hm
  have di:(0:ℝ) < 2*m:=by linarith
  have v2:(0:ℝ) < Real.sqrt (2*m):=Qp.mpr di
  have d8:LinearMap.det (Matrix.toLin' (matM m c b t))=m*Real.sqrt m:=by
    rw [LinearMap.det_toLin']
    exact matM_det hc
  have f5:(0:ℝ) < m*Real.sqrt m:=mul_pos hm t2
  have ck:LinearMap.det (Matrix.toLin' (matM m c b t)) ≠ 0:=by grind
  have n5:{v:Fin      3 → ℝ | v 0^2+v 1^2+v 2^2 < 2*m}
      = (WithLp.toLp 2:(Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
          Metric.ball 0 (Real.sqrt (2*m)):=by
    ext v
    simp only [Set.mem_setOf_eq,Set.mem_preimage,Metric.mem_ball,dist_zero_right]
    rw [ZX]
    have z3:∀ i:Fin 3,
        ‖(WithLp.toLp 2 v:EuclideanSpace ℝ (Fin 3)) i‖ = |v i|:=fun i => rfl
    simp only [z3,Fin.sum_univ_three,sq_abs]
    rw [Wc (by positivity)]
  have au:volume {v:Fin 3 → ℝ | v 0^2+v 1^2+v 2^2 < 2*m}
      = volume (Metric.ball (0:EuclideanSpace ℝ (Fin 3)) (Real.sqrt (2*m))):=by
    rw [n5]
    exact (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      measurableSet_ball.nullMeasurableSet
  have y0:Convex ℝ {v:Fin 3 → ℝ | v 0^2+v 1^2+v 2^2 < 2*m}:=by
    rw [n5]
    exact Zj
      (f:=(WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap)
      (Wm 0 _)
  set S:Set (Fin 3 → ℝ) :=
    ⇑(Matrix.toLin' (matM m c b t)) ⁻¹'
      {v:Fin 3 → ℝ | v 0^2+v 1^2+v 2^2 < 2*m} with x0
  have r3:Convex ℝ S :=
    Zj y0 (Matrix.toLin' (matM m c b t))
  have r2:∀ x∈S,-x∈S:=by simp_all [map_neg]
  have w9:volume    S
      = ENNReal.ofReal ((m*Real.sqrt m)⁻¹)
        * volume (Metric.ball (0:EuclideanSpace ℝ (Fin 3)) (Real.sqrt (2*m))):=by
    rw [x0,Measure.addHaar_preimage_linearMap volume ck,d8,
      au,Xq (W7.mpr f5)]
  have gk:=ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) volume
  have fd:volume    (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3)))=1:=by
    rw [ZSpan.volume_fundamentalDomain]
    have t4:(Matrix.of ⇑(Pi.basisFun ℝ (Fin 3)))
        = (1:Matrix (Fin 3) (Fin 3) ℝ):=by
      ext i j
      simp [Pi.basisFun_apply,Pi.single_apply,Matrix.one_apply,eq_comm]
    rw [t4,Matrix.det_one]
    simp
  have u1:volume       (Metric.ball (0:EuclideanSpace ℝ (Fin 3))
        (Real.sqrt (2*m)))
      = ENNReal.ofReal (Real.sqrt (2*m)^3
          * (Real.sqrt Real.pi^3/Real.Gamma ((3:ℝ)/2+1))):=by
    rw [XI]
    rw [← ENNReal.ofReal_pow v2.le,← ENNReal.ofReal_mul (by positivity)]
    norm_num [WJ]
  have gh:volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3)))
      * 2^Module.finrank ℝ (Fin 3 → ℝ) < volume S:=by
    rw [fd,one_mul,w9,u1,← ENNReal.ofReal_mul (by positivity)]
    have fq:Module.finrank ℝ (Fin 3 → ℝ)=3:=by
      simp
    rw [fq,show ((2:ENNReal)^3)=ENNReal.ofReal 8 by
      rw [show (8:ℝ)=2^3 by norm_num,ENNReal.ofReal_pow (by norm_num)]
      norm_num]
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have a77:=volume_const_gt hm
    rw [lt_inv_mul_iff₀ f5]
    linarith
  haveI:Countable
      ↥(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3)))).toAddSubgroup :=
    (inferInstance :
      Countable ↥(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3)))))
  obtain ⟨x,p3,io⟩ :=
    QF
      gk r2 r3 gh
  have fc:(x:Fin 3 → ℝ)
      ∈ Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3))):=by
    have:=x.2
    rwa [Submodule.mem_toAddSubgroup] at this
  obtain ⟨n,hn⟩:=(Xc ℤ).mp fc
  have j6:∀ j,(x:Fin 3 → ℝ) j=(n j:ℝ):=by
    intro j
    rw [← hn]
    simp [Pi.single_apply]
  refine ⟨n,?_,?_⟩
  · rintro ⟨h0,h1,h2⟩
    apply p3
    have no:(x:Fin 3 → ℝ)=0:=by
      funext j
      rw [j6 j]
      fin_cases j <;> simp [h0,h1,h2]
    exact (ZeroMemClass.coe_eq_zero).mp no
  · have o1:=io
    rw [x0,Set.mem_preimage,Matrix.toLin'_apply,Set.mem_setOf_eq] at o1
    rw [matM_normsq hm hc b0] at o1
    rw [j6 0,j6 1,j6 2] at o1
    exact o1
theorem minkowskiPoint_holds:MinkowskiPoint:=by
  intro m c b h' t hm hc b0
  have ee:(0:ℝ) < (m:ℝ):=by exact_mod_cast hm
  have uz:(0:ℝ) < (c:ℝ):=by exact_mod_cast hc
  have np:(c:ℝ)*(h':ℝ)=(b:ℝ)^2+(m:ℝ):=by exact_mod_cast b0
  obtain ⟨n,t0,my⟩:=exists_int_point (t:=(t:ℝ)) ee uz np
  refine ⟨n 0,n 1,n 2,t0,?_⟩
  have a6:((formQ m c b h' t (n 0) (n 1) (n 2):ℤ):ℝ)
      < (((2:ℤ)*m:ℤ):ℝ):=by
    unfold formQ formR formPsi
    push_cast
    ring_nf
    ring_nf at my
    linarith
  exact_mod_cast a6
theorem sum_three_squares (n:ℕ) (hn:0 < n)
    (g5:∀ a b:ℕ,n ≠ 4^a*(8*b+7)) :
    ∃ x y z:ℤ,x^2+y^2+z^2=(n:ℤ) :=
  isSum3Sq_of_minkowskiPoint minkowskiPoint_holds n hn g5
end Ankeny
theorem natural940a (n:ℕ) (h:∀ a b:ℕ,n ≠ 4^a*(8*b+7)) :
    ∃ x y z:ℕ,n=x^2+y^2+z^2:=by
  rcases Xt n with rfl | hn
  · exact ⟨0,0,0,by decide⟩
  obtain ⟨x,y,z,he⟩:=Ankeny.sum_three_squares n hn h
  refine ⟨x.natAbs,y.natAbs,z.natAbs,?_⟩
  zify [Int.natCast_natAbs,sq_abs]
  exact he.symm
theorem E940asm.h31:OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1.H1:=natural940a

end
section
namespace Erdos940BridgeH1
theorem full_sq_cube (a b:ℕ):Nat.Full 2 (a^2*b^3):=by
  intro p hp
  have b6:p.Prime:=Nat.prime_of_mem_primeFactors hp
  have c3:p∣a^2*b^3:=Nat.dvd_of_mem_primeFactors hp
  rcases (ZK b6).mp c3 with h | h
  · have ha:p∣a:=b6.dvd_of_dvd_pow h
    exact X0 (Q2 ha 2) _
  · have hb:p∣b:=b6.dvd_of_dvd_pow h
    have h3:p^2∣b^3 :=
      (pow_dvd_pow p (by norm_num:2 ≤ 3)).trans (Q2 hb 3)
    exact Ze h3 _
theorem witness (x y z:ℕ) (a₁ b₁ a₂ b₂ a₃ b₃:ℕ)
    (hx:x=a₁^2*b₁^3) (hy:y=a₂^2*b₂^3) (hz:z=a₃^2*b₃^3) :
    ∃ S:Multiset ℕ,Multiset.card S ≤ 3∧(∀ t∈S,Nat.Full 2 t)∧x+y+z=S.sum:=by
  refine ⟨x ::ₘ y ::ₘ {z},?_,?_,?_⟩
  · simp
  · intro t ht
    simp only [Multiset.mem_cons,ZV] at ht
    rcases ht with rfl | rfl | rfl
    · rw [hx]; exact full_sq_cube _ _
    · rw [hy]; exact full_sq_cube _ _
    · rw [hz]; exact full_sq_cube _ _
  · simp only [W9,Multiset.sum_singleton]
    ring
end Erdos940BridgeH1
theorem E940asm.h3121:OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1_H2_R1.H1:=by
  unfold OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1_H2_R1.H1
  intro h2
  dsimp only
  intro s p hs hp hs8 bg ov
  have a63:∀ a₁ b₁ a₂ b₂ a₃ b₃:ℕ,
      a₁^2*b₁^3+a₂^2*b₂^3+a₃^2*b₃^3 ≠ s*p^2:=by
    intro a₁ b₁ a₂ b₂ a₃ b₃ a0
    apply ov
    obtain ⟨S,x3,x2,x1⟩:=Erdos940BridgeH1.witness _ _ _ a₁ b₁ a₂ b₂ a₃ b₃ rfl rfl rfl
    exact ⟨S,x3,x2,by rw [← a0,x1]⟩
  obtain ⟨e,a₁,b₁,a₂,b₂,a₃,b₃,a0⟩:=h2 s p hs hp hs8 bg a63
  obtain ⟨S,x3,x2,x1⟩:=Erdos940BridgeH1.witness _ _ _ a₁ b₁ a₂ b₂ a₃ b₃ rfl rfl rfl
  exact ⟨e,S,x3,x2,by rw [← a0,x1]⟩

end
section
namespace Nat
private theorem ankeny_lattice_value_eq {m k:ℕ} (hm:0 < m) (hk:0 < k)
    (i1:m∣k+1) {b:ℤ} (hb:(k:ℤ)∣b^2+(m:ℤ))
    {R X T:ℤ} (a4:¬ (R=0∧X=0∧T=0))
    (vr:(m:ℤ)∣R-X) (vh:(k:ℤ)∣X-b*T)
    (b7:(k:ℤ)*R^2+X^2+(m:ℤ)*T^2 < 2*(m:ℤ)*(k:ℤ)) :
    (k:ℤ)*R^2+X^2+(m:ℤ)*T^2=(m:ℤ)*(k:ℤ):=by
  have q7:(0:ℤ) < (m:ℤ):=by exact_mod_cast hm
  have oz:(0:ℤ) < (k:ℤ):=by exact_mod_cast hk
  have b04:(0:ℤ) ≤ (k:ℤ)*R^2+X^2+(m:ℤ)*T^2:=by
    positivity
  have b05:(k:ℤ)*R^2+X^2+(m:ℤ)*T^2  ≠ 0:=by
    intro es
    have e1:(0:ℤ) ≤ (k:ℤ)*R^2:=by positivity
    have e2:(0:ℤ) ≤ X^2:=by positivity
    have e3:(0:ℤ) ≤ (m:ℤ)*T^2:=by positivity
    have g1:(k:ℤ)*R^2=0:=le_antisymm (by linarith) e1
    have g2:X^2=0:=le_antisymm (by linarith) e2
    have g3:(m:ℤ)*T^2=0:=le_antisymm (by linarith) e3
    obtain ⟨hR,hX,hT⟩:(k:ℤ)*R^2=0∧X^2=0∧(m:ℤ)*T^2=0 :=
      ⟨g1,g2,g3⟩
    have vt:R=0:=by
      by_contra hR
      have xg:(0:ℤ) < (k:ℤ)*R^2 :=
        mul_pos oz (QX hR)
      linarith
    have px:X=0:=by
      by_contra hX
      have b8:(0:ℤ) < X^2:=QX hX
      linarith
    have py:T=0:=by
      by_contra hT
      have xg:(0:ℤ) < (m:ℤ)*T^2 :=
        mul_pos q7 (QX hT)
      linarith
    exact a4 ⟨vt,px,py⟩
  have c78:(0:ℤ) < (k:ℤ)*R^2+X^2+(m:ℤ)*T^2 :=
    lt_of_le_of_ne b04 (Ne.symm b05)
  have hX:b*T ≡ X [ZMOD (k:ℤ)]:=Int.modEq_iff_dvd.mpr vh
  have hkV:(k:ℤ)∣(k:ℤ)*R^2+X^2+(m:ℤ)*T^2:=by
    have e1:(b*T)^2 ≡ X^2 [ZMOD (k:ℤ)]:=hX.pow 2
    have e2:(b*T)^2+(m:ℤ)*T^2 ≡ X^2+(m:ℤ)*T^2
        [ZMOD (k:ℤ)]:=e1.add_right _
    have hrr:(b*T)^2+(m:ℤ)*T^2=(b^2+(m:ℤ))*T^2:=by
      ring
    rw [hrr] at e2
    have c8:(b^2+(m:ℤ))*T^2 ≡ 0 [ZMOD (k:ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (Qq hb _)
    have m4:X^2+(m:ℤ)*T^2 ≡ 0 [ZMOD (k:ℤ)]:=e2.symm.trans c8
    have a8:(k:ℤ)∣X^2+(m:ℤ)*T^2:=by
      have h:=m4.dvd
      rwa [zero_sub,dvd_neg] at h
    have h1:(k:ℤ)∣(k:ℤ)*R^2:=dvd_mul_right _ _
    have h:=h1.add a8
    rwa [← add_assoc] at h
  have hR:X ≡ R [ZMOD (m:ℤ)]:=Int.modEq_iff_dvd.mpr vr
  have hmV:(m:ℤ)∣(k:ℤ)*R^2+X^2+(m:ℤ)*T^2:=by
    have e1:(k:ℤ)*X^2 ≡ (k:ℤ)*R^2 [ZMOD (m:ℤ)] :=
      (Int.ModEq.refl _).mul (hR.pow 2)
    have ga:(k:ℤ)*X^2+X^2 ≡ (k:ℤ)*R^2+X^2
        [ZMOD (m:ℤ)]:=e1.add (Int.ModEq.refl _)
    have ww:(k:ℤ)*X^2+X^2=((k:ℤ)+1)*X^2:=by ring
    rw [ww] at ga
    have tx:((k:ℤ)+1)*X^2 ≡ 0 [ZMOD (m:ℤ)]:=by
      have a6:(m:ℤ)∣((k:ℤ)+1):=by exact_mod_cast i1
      exact Int.modEq_zero_iff_dvd.mpr (Qq a6 _)
    have m4:(k:ℤ)*R^2+X^2 ≡ 0 [ZMOD (m:ℤ)] :=
      ga.symm.trans tx
    have a8:(m:ℤ)∣(k:ℤ)*R^2+X^2:=by
      have h:=m4.dvd
      rwa [zero_sub,dvd_neg] at h
    have h2:(m:ℤ)∣(m:ℤ)*T^2:=dvd_mul_right _ _
    exact a8.add h2
  have a80:IsCoprime (m:ℤ) (k:ℤ):=by
    obtain ⟨t,ht⟩:=i1
    refine ⟨(t:ℤ),-1,?_⟩
    have h2:((k+1:ℕ):ℤ)=((m*t:ℕ):ℤ):=by exact_mod_cast ht
    push_cast at h2
    linear_combination -h2
  have a67:(m:ℤ)*(k:ℤ)
      ∣ (k:ℤ)*R^2+X^2+(m:ℤ)*T^2:=a80.mul_dvd hmV hkV
  have th:(0:ℤ) < (m:ℤ)*(k:ℤ):=mul_pos q7 oz
  obtain ⟨j,hj⟩:=a67
  have c75:0 < j:=by
    by_contra h
    push Not at h
    have d0:(m:ℤ)*(k:ℤ)*j ≤ 0 :=
      Z8 (le_of_lt th) h
    linarith
  have d05:j  < 2:=by
    by_contra h
    push Not at h
    have d0:2*((m:ℤ)*(k:ℤ))  ≤ (m:ℤ)*(k:ℤ)*j:=by
      calc 2*((m:ℤ)*(k:ℤ))=((m:ℤ)*(k:ℤ))*2:=by ring
        _ ≤ ((m:ℤ)*(k:ℤ))*j :=
          Qd h (le_of_lt th)
    linarith
  have hj1:j=1:=by omega
  rw [hj1,mul_one] at hj
  exact hj
private theorem even_padicValInt_sq_add_mul_sq_of_not_isSquare {p:ℕ} [Fact p.Prime]
    {d:ℤ} (hd:¬ IsSquare (-(d:ZMod p))) (X T:ℤ) :
    Even (padicValInt p (X^2+d*T^2)):=by
  have a7:1 < p:=(Fact.out:p.Prime).one_lt
  have so:_root_.Prime (p:ℤ):=QK.mp (Fact.out:p.Prime)
  have key : ∀ N : ℕ,∀ X T:ℤ,X.natAbs+T.natAbs=N →
      Even (padicValInt p (X^2+d*T^2)):=by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro X T hNT
      by_cases h0:X^2+d*T^2=0
      · rw [h0,padicValInt.zero]
        exact ⟨0,rfl⟩
      by_cases a8:(p:ℤ)∣X^2+d*T^2
      · have hT:(p:ℤ)∣T:=by
          by_contra hT
          have hTz:(T:ZMod p) ≠ 0:=fun hz =>
            hT ((ZMod.intCast_zmod_eq_zero_iff_dvd T p).mp hz)
          have a6:(X:ZMod p)^2+(d:ZMod p)*(T:ZMod p)^2=0:=by
            have h:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr a8
            push_cast at h
            exact h
          set x:ZMod p:=(X:ZMod p) with hx
          set t:ZMod p:=(T:ZMod p) with ht
          set δ:ZMod p:=(d:ZMod p) with hδ
          have ds:x^2 = -(δ*t^2):=by linear_combination a6
          have e2:(t⁻¹)^2*t^2=1:=by
            rw [← mul_pow,inv_mul_cancel₀ hTz,one_pow]
          have e3:-(δ*t^2)*(t⁻¹)^2 = -δ:=by
            have e4:-(δ*t^2)*(t⁻¹)^2 = -δ*((t⁻¹)^2*t^2):=by
              ring
            rw [e4,e2,mul_one]
          have hsq:-(δ)=(x*t⁻¹)*(x*t⁻¹):=by
            have e:(x*t⁻¹)*(x*t⁻¹)=x^2*(t⁻¹)^2:=by ring
            rw [e,ds,e3]
          exact hd ⟨x*t⁻¹,hsq⟩
        have hT2:(p:ℤ)∣d*T^2 :=
          Qj (XD hT Zn) _
        have vi:(p:ℤ)∣X^2:=(dvd_add_left hT2).mp a8
        have hX:(p:ℤ)∣X:=so.dvd_of_dvd_pow vi
        obtain ⟨X',ep⟩:=hX
        obtain ⟨T',vl⟩:=hT
        have eh:X^2+d*T^2
            = (p:ℤ)^2*(X'^2+d*T'^2):=by
          rw [ep,vl]
          ring
        have dd:X'^2+d*T'^2 ≠ 0:=by
          intro j5
          apply h0
          rw [eh,j5,mul_zero]
        have b6:padicValInt p ((p:ℤ)^2)=2:=by
          have h1:(p:ℤ)^2=(p:ℤ)*(p:ℤ):=by ring
          have jb:(p:ℤ) ≠ 0:=by
            have:=a7
            omega
          rw [h1,padicValInt.mul jb jb,padicValInt.self a7]
        have i3:padicValInt p (X^2+d*T^2)
            = 2+padicValInt p (X'^2+d*T'^2):=by
          rw [eh,padicValInt.mul (by positivity) dd,b6]
        have eX:X.natAbs=p*X'.natAbs:=by
          rw [ep,Int.natAbs_mul,Int.natAbs_natCast]
        have eT:T.natAbs=p*T'.natAbs:=by
          rw [vl,Int.natAbs_mul,Int.natAbs_natCast]
        have d10:X'.natAbs ≤ X.natAbs:=by
          rw [eX]
          exact Wa (Wp _) a7.le
        have d11:T'.natAbs ≤ T.natAbs:=by
          rw [eT]
          exact Wa (Wp _) a7.le
        have xt:X ≠ 0∨T ≠ 0:=by
          by_contra j5
          push Not at j5
          apply h0
          rw [j5.1,j5.2]
          simp
        have a72:X'.natAbs+T'.natAbs  < N:=by
          have b03:X  ≠ 0 → X'.natAbs < X.natAbs:=by
            intro mz
            have xr:X' ≠ 0:=by
              intro j5
              apply mz
              rw [ep,j5,mul_zero]
            rw [eX]
            have b8:0 < X'.natAbs:=Int.natAbs_pos.mpr xr
            calc X'.natAbs=1*X'.natAbs:=(one_mul _).symm
              _ < p*X'.natAbs:=by
                rw [one_mul]
                exact ZZ b8 a7
          have b06:T  ≠ 0 → T'.natAbs < T.natAbs:=by
            intro na
            have xs:T' ≠ 0:=by
              intro j5
              apply na
              rw [vl,j5,mul_zero]
            rw [eT]
            have b8:0 < T'.natAbs:=Int.natAbs_pos.mpr xs
            calc T'.natAbs=1*T'.natAbs:=(one_mul _).symm
              _ < p*T'.natAbs:=by
                rw [one_mul]
                exact ZZ b8 a7
          rcases xt with mz | na
          · have:=b03 mz
            omega
          · have:=b06 na
            omega
        have ihE:=ih _ a72 X' T' rfl
        rw [i3]
        obtain ⟨r,hr⟩:=ihE
        exact ⟨r+1,by omega⟩
      · rw [padicValInt.eq_zero_of_not_dvd a8]
        exact ⟨0,rfl⟩
  exact key _ X T rfl
private theorem ankeny_exists_two_sq_of_rep {m k:ℕ} (hm:Squarefree m)
    (hk:0 < k) (i1:m∣k+1)
    (jg:∀ p:ℕ,p.Prime → p∣k → p % 4 ≠ 3)
    {R X T:ℤ} {N:ℕ} (kl:(m:ℤ)=R^2+(N:ℤ))
    (n4:(k:ℤ)*(N:ℤ)=X^2+(m:ℤ)*T^2) :
    ∃ a c:ℕ,N=a^2+c^2:=by
  by_cases eu:N=0
  · subst eu
    exact ⟨0,0,by simp⟩
  rw [Zr]
  intro q hq b5
  have a2:q.Prime:=Nat.prime_of_mem_primeFactors hq
  have ix:q∣N:=Nat.dvd_of_mem_primeFactors hq
  have:Fact q.Prime:=⟨a2⟩
  have sn:_root_.Prime (q:ℤ):=QK.mp a2
  have sd:(q:ℤ)∣(N:ℤ):=by exact_mod_cast ix
  have hq0:(q:ℤ) ≠ 0:=by exact_mod_cast a2.ne_zero
  by_cases s7:(q:ℤ)∣(m:ℤ)
  ·
    have sb:q∣m:=Int.natCast_dvd_natCast.mp s7
    have a54:q∣k+1:=dvd_trans sb i1
    rcases sb with ⟨m₁,i9⟩
    have a53:¬ q∣m₁:=by
      intro hd
      obtain ⟨t,ht⟩:=hd
      have hqq:q*q∣m:=⟨t,by rw [i9,ht]; ring⟩
      exact (Q9.mp hm) q a2 hqq
    have hR2:(q:ℤ)∣R^2:=by
      have e:R^2=(m:ℤ)-(N:ℤ):=by omega
      rw [e]
      obtain ⟨a,ha⟩:=s7
      obtain ⟨b,hb⟩:=sd
      exact ⟨a-b,by linear_combination ha-hb⟩
    have hR:(q:ℤ)∣R:=sn.dvd_of_dvd_pow hR2
    have vi:(q:ℤ)∣X^2:=by
      have e:X^2=(k:ℤ)*(N:ℤ)-(m:ℤ)*T^2:=by omega
      rw [e]
      obtain ⟨a,ha⟩:=Qj sd ((k:ℤ))
      obtain ⟨b,hb⟩:=Qj s7 (T^2)
      exact ⟨a-b,by linear_combination ha-hb⟩
    have hX:(q:ℤ)∣X:=sn.dvd_of_dvd_pow vi
    obtain ⟨R₁,hR₁⟩:=hR
    obtain ⟨X₁,hX₁⟩:=hX
    obtain ⟨N₁,hN₁⟩:=ix
    have a3:(k:ℤ)*(N₁:ℤ)=(q:ℤ)*X₁^2+(m₁:ℤ)*T^2:=by
      have h:=n4
      rw [hN₁,i9,hX₁] at h
      push_cast at h
      have h2:((k:ℤ)*(N₁:ℤ))*(q:ℤ)
          = ((q:ℤ)*X₁^2+(m₁:ℤ)*T^2)*(q:ℤ):=by
        linear_combination h
      exact mul_right_cancel₀ hq0 h2
    have hNm:(N₁:ℤ)=(m₁:ℤ)-(q:ℤ)*R₁^2:=by
      have h:=kl
      rw [hN₁,i9,hR₁] at h
      push_cast at h
      have a93:((m₁:ℤ)-(N₁:ℤ))*(q:ℤ)
          = ((q:ℤ)*R₁^2)*(q:ℤ):=by
        linear_combination h
      have c77:=mul_right_cancel₀ hq0 a93
      omega
    have pk:(k:ZMod q)*((N₁:ℕ):ZMod q)
        = ((m₁:ℕ):ZMod q)*(T:ZMod q)^2:=by
      have h:=congrArg (λ z:ℤ ↦ (z:ZMod q)) a3
      simpa using h
    have b09:((N₁:ℕ):ZMod q)=((m₁:ℕ):ZMod q):=by
      have h:=congrArg (λ z:ℤ ↦ (z:ZMod q)) hNm
      simpa using h
    rw [b09] at pk
    have a70:((m₁:ℕ):ZMod q) ≠ 0:=by
      intro hz
      apply a53
      have p7:((((m₁:ℕ)):ℤ):ZMod q)=0:=by exact_mod_cast hz
      have a8:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp p7
      exact Int.natCast_dvd_natCast.mp a8
    have hkT:(k:ZMod q)=(T:ZMod q)^2:=by
      have h:=pk
      rw [mul_comm ((m₁:ℕ):ZMod q) _] at h
      exact mul_right_cancel₀ a70 h
    have p4:((k:ℕ):ZMod q) = -1:=by
      have a8:(q:ℤ)∣((k:ℕ):ℤ)+1:=by exact_mod_cast a54
      have hz:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr a8
      have z7:((k:ℕ):ZMod q)+1=0:=by
        simpa using hz
      linear_combination z7
    have a42:IsSquare (-1:ZMod q):=⟨(T:ZMod q),by rw [← p4,hkT,pow_two]⟩
    exact absurd b5 (Q7.mp a42)
  ·
    have a52:¬ q∣m:=fun hd => s7 (by exact_mod_cast hd)
    have hqk:¬ q∣k:=fun hd => (jg q a2 hd) b5
    have hNq:((N:ℕ):ZMod q)=0:=by
      have h:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr sd
      exact_mod_cast h
    have vm:((m:ℕ):ZMod q)=(R:ZMod q)^2+((N:ℕ):ZMod q):=by
      have h:=congrArg (λ z:ℤ ↦ (z:ZMod q)) kl
      simpa using h
    have xn:¬    IsSquare (-((((m:ℕ)):ℤ):ZMod q)):=by
      intro hs
      have hRz:(R:ZMod q) ≠ 0:=by
        intro hz
        apply a52
        have h:((m:ℕ):ZMod q)=0:=by
          rw [vm,hz,hNq]
          simp
        have h':((((m:ℕ)):ℤ):ZMod q)=0:=by exact_mod_cast h
        have a8:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'
        exact Int.natCast_dvd_natCast.mp a8
      obtain ⟨s,hs⟩:=hs
      have b08:(R:ZMod q)^2=((((m:ℕ)):ℤ):ZMod q):=by
        have h:=vm
        rw [hNq,add_zero] at h
        exact_mod_cast h.symm
      have rs:(-1:ZMod   q)
          = (s*(R:ZMod q)⁻¹)*(s*(R:ZMod q)⁻¹):=by
        have eR:(R:ZMod q)*(R:ZMod q)⁻¹ = 1:=mul_inv_cancel₀ hRz
        have e:(s*(R:ZMod q)⁻¹)*(s*(R:ZMod q)⁻¹)
            = (s*s)*((R:ZMod q)⁻¹ * (R:ZMod q)⁻¹):=by ring
        have e3:((R:ZMod q)⁻¹ * (R:ZMod q)⁻¹)*(R:ZMod q)^2=1:=by
          have e4:((R:ZMod q)⁻¹ * (R:ZMod q)⁻¹)*(R:ZMod q)^2
              = ((R:ZMod q)*(R:ZMod q)⁻¹)^2:=by ring
          rw [e4,eR,one_pow]
        have e6:-((R:ZMod q)^2)*((R:ZMod q)⁻¹ * (R:ZMod q)⁻¹)
            = -1:=by
          have e7:-((R:ZMod q)^2)*((R:ZMod q)⁻¹ * (R:ZMod q)⁻¹)
              = -(((R:ZMod q)⁻¹ * (R:ZMod q)⁻¹)*(R:ZMod q)^2):=by
            ring
          rw [e7,e3]
        rw [e,← hs,← b08]
        exact e6.symm
      exact (Q7.mp ⟨_,rs⟩) b5
    have b2:padicValInt q ((k:ℤ)*(N:ℤ))
        = padicValNat q k+padicValNat q N:=by
      have af:(k:ℤ) ≠ 0:=by
        have:=hk
        omega
      have b10:(N:ℤ) ≠ 0:=by
        have:=eu
        omega
      rw [padicValInt.mul af b10,padicValInt.of_nat,padicValInt.of_nat]
    have d6:=even_padicValInt_sq_add_mul_sq_of_not_isSquare (p:=q) xn X T
    rw [← n4,b2,Q6 hqk,zero_add] at d6
    exact d6
private theorem isSquare_neg_of_one_mod_four_case {q m:ℕ} [Fact q.Prime]
    (hq:q % 4=1) (hm:m % 4=1) (a8:m∣q+1) :
    IsSquare (-((m:ℕ):ZMod q))∧(-((m:ℕ):ZMod q)) ≠ 0:=by
  have a2:q.Prime:=Fact.out
  have a9:Odd q:=Qm.mpr (by omega)
  have j7:Odd m:=Qm.mpr (by omega)
  have ew:=a2.two_le
  have q3:((m:ℕ):ZMod q) ≠ 0:=by
    intro hz
    have w1:(q:ℤ)∣((m:ℕ):ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by exact_mod_cast hz)
    have w2:q∣m:=Int.natCast_dvd_natCast.mp w1
    obtain ⟨s,hs⟩:=a8
    rcases w2 with ⟨t,ht⟩
    have ay:q∣q+1:=⟨t*s,by rw [hs,ht]; ring⟩
    have v4:(q:ℤ)∣(q:ℤ)+1:=by exact_mod_cast ay
    have az:(q:ℤ)∣1:=by
      obtain ⟨a,ha⟩:=v4
      exact ⟨a-1,by linear_combination ha⟩
    have iz:q∣1:=Int.natCast_dvd_natCast.mp az
    have d0:=QQ (by norm_num:0 < 1) iz
    omega
  have b4:(q:ℤ) % ((m:ℕ):ℤ)=(-1:ℤ) % ((m:ℕ):ℤ):=by
    rw [QL]
    have a6:((m:ℕ):ℤ)∣(q:ℤ)+1:=by exact_mod_cast a8
    have h0:((q:ℤ)+1) % ((m:ℕ):ℤ)=0:=Z2 a6
    have a0:(q:ℤ)-(-1)=(q:ℤ)+1:=by ring
    rw [a0]
    exact h0
  have s5:ZMod.χ₄ (↑q:ZMod 4)=1:=ZMod.χ₄_nat_one_mod_four hq
  have yy:ZMod.χ₄ (↑m:ZMod 4)=1:=ZMod.χ₄_nat_one_mod_four hm
  have g4:legendreSym q (-((m:ℕ):ℤ))=1:=by
    rw [jacobiSym.legendreSym.to_jacobiSym,jacobiSym.neg _ a9,s5,one_mul,
      Qf hm a9,
      Q3 b4,Ql j7,yy]
  have bj:(Int.cast (-((m:ℕ):ℤ)):ZMod q) ≠ 0:=by
    intro h
    apply q3
    have h3:=h
    simp only [Z6,Int.cast_natCast,Wk] at h3
    exact h3
  have hsq:IsSquare (-((m:ℕ):ZMod q)):=by
    have h:=(Zg q bj).mp g4
    simpa using h
  exact ⟨hsq,by simpa using q3⟩
private theorem isSquare_neg_of_three_mod_eight_case {q m:ℕ} [Fact q.Prime]
    (hq:q % 4=1) (hm:m % 8=3) (a8:m∣2*q+1) :
    IsSquare (-((m:ℕ):ZMod q))∧(-((m:ℕ):ZMod q)) ≠ 0:=by
  have a2:q.Prime:=Fact.out
  have a9:Odd q:=Qm.mpr (by omega)
  have j7:Odd m:=Qm.mpr (by omega)
  have ew:=a2.two_le
  have q3:((m:ℕ):ZMod q) ≠ 0:=by
    intro hz
    have w1:(q:ℤ)∣((m:ℕ):ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by exact_mod_cast hz)
    have w2:q∣m:=Int.natCast_dvd_natCast.mp w1
    obtain ⟨s,hs⟩:=a8
    rcases w2 with ⟨t,ht⟩
    have ay:q∣2*q+1:=⟨t*s,by rw [hs,ht]; ring⟩
    have v4:(q:ℤ)∣2*(q:ℤ)+1:=by exact_mod_cast ay
    have az:(q:ℤ)∣1:=by
      obtain ⟨a,ha⟩:=v4
      exact ⟨a-2,by linear_combination ha⟩
    have iz:q∣1:=Int.natCast_dvd_natCast.mp az
    have d0:=QQ (by norm_num:0 < 1) iz
    omega
  have xv:(-2*(q:ℤ)) % ((m:ℕ):ℤ)=(1:ℤ) % ((m:ℕ):ℤ):=by
    rw [QL]
    have w3:((m:ℕ):ℤ)∣(-2*(q:ℤ))-1:=by
      have a6:((m:ℕ):ℤ)∣2*(q:ℤ)+1:=by exact_mod_cast a8
      obtain ⟨a,ha⟩:=a6
      exact ⟨-a,by linear_combination -ha⟩
    exact Z2 w3
  have s5:ZMod.χ₄ (↑q:ZMod 4)=1:=ZMod.χ₄_nat_one_mod_four hq
  have yz:ZMod.χ₈' (↑m:ZMod 8)=1:=by
    rw [ZMod.χ₈'_nat_eq_if_mod_eight,QM (by omega:¬ m % 2=0),
      Zz (Or.inr hm)]
  have hJq:jacobiSym ((q:ℤ)) m=1:=by
    have wj:jacobiSym (-2*(q:ℤ)) m=1:=by
      rw [Q3 xv,QS]
    have c4:=jacobiSym.mul_left (-2:ℤ) ((q:ℤ)) m
    have xq:jacobiSym (-2:ℤ) m=1:=by
      rw [Wl j7]
      exact yz
    rw [c4,xq,one_mul] at wj
    exact wj
  have g4:legendreSym q (-((m:ℕ):ℤ))=1:=by
    rw [jacobiSym.legendreSym.to_jacobiSym,jacobiSym.neg _ a9,s5,one_mul,
      (Qf hq j7).symm,hJq]
  have bj:(Int.cast (-((m:ℕ):ℤ)):ZMod q) ≠ 0:=by
    intro h
    apply q3
    have h3:=h
    simp only [Z6,Int.cast_natCast,Wk] at h3
    exact h3
  have hsq:IsSquare (-((m:ℕ):ZMod q)):=by
    have h:=(Zg q bj).mp g4
    simpa using h
  exact ⟨hsq,by simpa using q3⟩
private theorem isSquare_neg_of_two_mod_four_case {q m:ℕ} [Fact q.Prime]
    (hm:m % 4=2) (a8:m∣q+1) (i0:q % 8=(m-1) % 8) :
    q % 4=1∧IsSquare (-((m:ℕ):ZMod q))
      ∧ (-((m:ℕ):ZMod q)) ≠ 0:=by
  have a2:q.Prime:=Fact.out
  have b5:q % 4=1:=by omega
  have a9:Odd q:=Qm.mpr (by omega)
  have ti:Even m:=Nat.even_iff.mpr (by omega)
  obtain ⟨m',br⟩:=ti
  have c7:m=2*m':=by omega
  have bq:Odd m':=by
    rw [Qm]
    omega
  have ew:=a2.two_le
  have q3:((m:ℕ):ZMod q) ≠ 0:=by
    intro hz
    have w1:(q:ℤ)∣((m:ℕ):ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by exact_mod_cast hz)
    have w2:q∣m:=Int.natCast_dvd_natCast.mp w1
    obtain ⟨s,hs⟩:=a8
    rcases w2 with ⟨t,ht⟩
    have ay:q∣q+1:=⟨t*s,by rw [hs,ht]; ring⟩
    have v4:(q:ℤ)∣(q:ℤ)+1:=by exact_mod_cast ay
    have az:(q:ℤ)∣1:=by
      obtain ⟨a,ha⟩:=v4
      exact ⟨a-1,by linear_combination ha⟩
    have iz:q∣1:=Int.natCast_dvd_natCast.mp az
    have d0:=QQ (by norm_num:0 < 1) iz
    omega
  have q7:((m:ℕ):ℤ)=2*((m':ℕ):ℤ):=by exact_mod_cast c7
  have xw:(q:ℤ) % ((m':ℕ):ℤ)=(-1:ℤ) % ((m':ℕ):ℤ):=by
    rw [QL]
    have yq:m'∣q+1 :=
      dvd_trans ⟨2,by rw [c7]; ring⟩ a8
    have a6:((m':ℕ):ℤ)∣(q:ℤ)+1:=by exact_mod_cast yq
    have h0:((q:ℤ)+1) % ((m':ℕ):ℤ)=0:=Z2 a6
    have a0:(q:ℤ)-(-1)=(q:ℤ)+1:=by ring
    rw [a0]
    exact h0
  have e1:(-((m:ℕ):ℤ)) = -(2*((m':ℕ):ℤ)):=by rw [q7]
  have s5:ZMod.χ₄ (↑q:ZMod 4)=1:=ZMod.χ₄_nat_one_mod_four b5
  have g4:legendreSym   q (-((m:ℕ):ℤ))=1:=by
    rw [jacobiSym.legendreSym.to_jacobiSym,e1,jacobiSym.neg _ a9,
      jacobiSym.mul_left,QH a9,
      (Qf b5 bq).symm,
      Q3 xw,Ql bq]
    have h2:m' % 2=1:=Qm.mp bq
    have a71:m' % 4=1∨m' % 4=3:=by omega
    rcases a71 with h1 | h3
    · have e41:ZMod.χ₄ (↑q:ZMod 4)=1:=s5
      have e81:ZMod.χ₈ (↑q:ZMod 8)=1:=by
        have c91:q % 8=1:=by omega
        rw [ZMod.χ₈_nat_eq_if_mod_eight,QM (by omega:¬ q % 2=0),
          Zz (by omega:q % 8=1∨q % 8=7)]
      have e4m:ZMod.χ₄ (↑m':ZMod 4)=1:=ZMod.χ₄_nat_one_mod_four h1
      rw [e41,e81,e4m]
      norm_num
    · have e41:ZMod.χ₄ (↑q:ZMod 4)=1:=s5
      have e85:ZMod.χ₈ (↑q:ZMod 8) = -1:=by
        have c90:q % 8=5:=by omega
        rw [ZMod.χ₈_nat_eq_if_mod_eight,QM (by omega:¬ q % 2=0),
          QM (by omega:¬ (q % 8=1∨q % 8=7))]
      have e4m:ZMod.χ₄ (↑m':ZMod 4) = -1:=by
        rw [ZMod.χ₄_nat_eq_if_mod_four,QM (by omega:¬ m' % 2=0),
          QM (by omega:¬ m' % 4=1)]
      rw [e41,e85,e4m]
      norm_num
  have bj:(Int.cast (-((m:ℕ):ℤ)):ZMod q) ≠ 0:=by
    intro h
    apply q3
    have h3:=h
    simp only [Z6,Int.cast_natCast,Wk] at h3
    exact h3
  have hsq:IsSquare (-((m:ℕ):ZMod q)):=by
    have h:=(Zg q bj).mp g4
    simpa using h
  exact ⟨b5,hsq,by simpa using q3⟩
private theorem ankeny_coprime_aux {a n:ℕ} (c2:Odd a)
    (a1:Nat.Coprime a n):Nat.Coprime a (4*n):=by
  have h2:Nat.Coprime a 2:=by
    obtain ⟨t,ht⟩:=c2
    have u0:IsCoprime (((a:ℕ)):ℤ) (((2:ℕ)):ℤ):=by
      refine ⟨1,-(t:ℤ),?_⟩
      have htZ:((a:ℕ):ℤ)=2*(t:ℤ)+1:=by exact_mod_cast ht
      omega
    have h:=Int.isCoprime_iff_nat_coprime.mp u0
    simpa using h
  have h4:Nat.Coprime a 4:=by
    have h:=XJ.mpr ⟨h2,h2⟩
    rwa [show (2:ℕ)*2=4 from rfl] at h
  exact XJ.mpr ⟨h4,a1⟩
private theorem ankeny_dirichlet_prime {m a:ℕ} (hm:0 < m)
    (a1:Nat.Coprime a (4*m)) :
    ∃ q:ℕ,q.Prime∧(4*m) < q∧q % (4*m)=a % (4*m):=by
  have a4:NeZero (4*m):=⟨by omega⟩
  have o2:IsUnit ((a:ℕ):ZMod (4*m)) :=
    (ZMod.isUnit_iff_coprime a (4*m)).mpr a1
  obtain ⟨q,j4,a2,mq⟩ :=
    Zu (q:=4*m) o2 (4*m)
  exact ⟨q,a2,j4,
    (ZMod.natCast_eq_natCast_iff' q a (4*m)).mp mq⟩
private theorem ankeny_sq_root_mod {q m:ℕ} [NeZero q]
    (hsq:IsSquare (-((m:ℕ):ZMod q))) :
    ∃ b₀:ℤ,(q:ℤ)∣b₀^2+(m:ℤ):=by
  obtain ⟨s,hs⟩:=hsq
  refine ⟨((s.val:ℕ):ℤ),?_⟩
  have a43:(((s.val:ℕ)):ZMod q)=s:=ZMod.natCast_zmod_val s
  have a6:(s^2+((m:ℕ):ZMod q))=0:=by
    rw [pow_two,← hs,neg_add_cancel]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_add,Int.cast_pow,Int.cast_natCast,a43]
  exact a6
private theorem volume_setOf_sum_sq_lt_fin_three {r:ℝ} (hr:0 < r) :
    MeasureTheory.volume {x:Fin 3 → ℝ | ∑ i,(x i)^2 < r^2}
        = ENNReal.ofReal r^3*ENNReal.ofReal (Real.pi*4/3)
    ∧ Convex ℝ {x:Fin 3 → ℝ | ∑ i,(x i)^2 < r^2}
    ∧ (∀ x ∈ {x:Fin 3 → ℝ | ∑ i,(x i)^2 < r^2},
      -x ∈ {x:Fin 3 → ℝ | ∑ i,(x i)^2 < r^2})
    ∧ IsOpen {x:Fin 3 → ℝ | ∑ i,(x i)^2 < r^2}:=by
  have bo:∀   x:Fin 3 → ℝ,
      (∑ i,(x i)^2 < r^2)
        ↔ WithLp.toLp 2 x∈Metric.ball (0:EuclideanSpace ℝ (Fin 3)) r:=by
    intro x
    rw [Metric.mem_ball,_root_.dist_zero_right,ZX]
    simp only [Real.norm_eq_abs,sq_abs,Fin.sum_univ_three]
    rw [Real.sqrt_lt' hr]
  have o3:{x:Fin 3 → ℝ | ∑ i,(x i)^2 < r^2}
      = WithLp.toLp 2 ⁻¹' Metric.ball (0:EuclideanSpace ℝ (Fin 3)) r:=by
    ext x
    simp only [Set.mem_preimage]
    exact bo x
  have ao:MeasureTheory.volume {x:Fin 3 → ℝ | ∑ i,(x i)^2 < r^2}
      = ENNReal.ofReal r^3*ENNReal.ofReal (Real.pi*4/3):=by
    rw [o3,(PiLp.volume_preserving_toLp (ι:=Fin 3)).measure_preimage
      measurableSet_ball.nullMeasurableSet]
    exact EuclideanSpace.volume_ball_fin_three _ _
  have yv:Convex ℝ {x:Fin 3 → ℝ | ∑ i,(x i)^2 < r^2}:=by
    rw [o3]
    exact Zj (Wm _ _)
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  have wq:∀ x ∈ {x:Fin 3 → ℝ | ∑ i,(x i)^2 < r^2},
      -x ∈ {x:Fin 3 → ℝ | ∑ i,(x i)^2 < r^2}:=by
    intro x hx
    change ∑ i,((-x) i)^2 < r^2
    simp only [Pi.neg_apply,neg_sq]
    exact hx
  have xl:IsOpen {x:Fin 3 → ℝ | ∑ i,(x i)^2 < r^2}:=by
    rw [o3]
    exact Continuous.isOpen_preimage (PiLp.continuous_toLp 2 _) _ Metric.isOpen_ball
  exact ⟨ao,yv,wq,xl⟩
private theorem exists_int_ne_zero_sum_sq_mulVec_lt
    (M:Matrix (Fin 3) (Fin 3) ℝ) (d8:M.det ≠ 0)
    (r:ℝ) (hr:0 < r)
    (ao:8 * |M.det| < (Real.pi*4/3)*r^3) :
    ∃ u:Fin 3 → ℤ,u ≠ 0 ∧
      ∑ i,((M.mulVec (λ i ↦ ((u i:ℤ):ℝ))) i)^2 < r^2:=by
  obtain ⟨zn,wd,wc,-⟩:=volume_setOf_sum_sq_lt_fin_three hr
  set f:(Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ):=Matrix.toLin' M with hf
  set S:Set (Fin 3 → ℝ):=f ⁻¹' {x | ∑ i,(x i)^2 < r^2} with hS
  have r3:Convex ℝ S:=wd.linear_preimage f
  have r2:∀ x∈S,-x∈S:=by
    intro x hx
    have ip:f x ∈ {x:Fin 3 → ℝ | ∑ i,(x i)^2 < r^2}:=hx
    have k8:f (-x) ∈ {x:Fin 3 → ℝ | ∑ i,(x i)^2 < r^2}:=by
      rw [map_neg]
      exact wc _ ip
    exact k8
  have aj:LinearMap.det f ≠ 0:=by
    rw [hf,LinearMap.det_toLin']
    exact d8
  have w9:MeasureTheory.volume S=ENNReal.ofReal (|M.det|⁻¹) *
      (ENNReal.ofReal r^3*ENNReal.ofReal (Real.pi*4/3)):=by
    rw [hS,
      MeasureTheory.Measure.addHaar_preimage_linearMap MeasureTheory.volume aj,
      zn]
    congr 1
    rw [hf,LinearMap.det_toLin',abs_inv]
  have zl:MeasureTheory.volume
      (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3)))=1:=by
    rw [ZSpan.fundamentalDomain_pi_basisFun,Real.volume_pi_Ico]
    simp
  have m4:Module.finrank ℝ (Fin 3 → ℝ)=3:=by simp
  have ie:0 < |M.det|:=abs_pos.mpr d8
  have a75:MeasureTheory.volume  (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2^Module.finrank ℝ (Fin 3 → ℝ) < MeasureTheory.volume S:=by
    rw [zl,m4,one_mul]
    have h2:(2:ENNReal)^3=ENNReal.ofReal 8:=by
      rw [show (8:ℝ)=2^3 by norm_num,
        ENNReal.ofReal_pow (show (0:ℝ) ≤ 2 by norm_num),ENNReal.ofReal_ofNat]
    rw [h2,w9,← ENNReal.ofReal_pow hr.le,
      ← ENNReal.ofReal_mul (by positivity:(0:ℝ) ≤ r^3),
      ← ENNReal.ofReal_mul (by positivity:(0:ℝ) ≤ |M.det|⁻¹),
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have b2:=mul_lt_mul_of_pos_right ao (W7.mpr ie)
    have bv:(8:ℝ)=8 * |M.det| * |M.det|⁻¹:=by field_simp
    rw [bv]
    linear_combination b2
  have : Countable
      ↥((Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup) :=
    inferInstanceAs
      (Countable ↥(Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))))
  obtain ⟨x,p3,io⟩ :=
    QF
      (ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) MeasureTheory.volume)
      r2 r3 a75
  have ny:(↑x:Fin 3 → ℝ) ∈
      Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))) :=
    x.2
  rw [Module.Basis.mem_span_iff_repr_mem] at ny
  choose u hu using ny
  have b17:∀ n:ℤ,(algebraMap ℤ ℝ) n=(((n:ℤ)):ℝ):=fun n => by simp
  have z8:∀ i,(((u i:ℤ)):ℝ)=(↑x:Fin 3 → ℝ) i:=by
    intro i
    have h1:=hu i
    rw [Pi.basisFun_repr,b17] at h1
    exact h1
  refine ⟨u,?_,?_⟩
  · intro ir
    apply p3
    have il:(↑x:Fin 3 → ℝ)=0:=by
      funext i
      have h1:u i=0:=by simp [ir]
      simp only [← z8 i,h1,Int.cast_zero,Pi.zero_apply]
    exact Subtype.ext (by simpa using il)
  · have hM:M.mulVec (λ i ↦ ((u i:ℤ):ℝ))=f (↑x:Fin 3 → ℝ):=by
      rw [hf,Matrix.toLin'_apply]
      congr 1
      funext i
      exact z8 i
    rw [hM]
    simpa [hS] using io
private theorem ankeny_exists_small_lattice_point {m k:ℕ} (hm:0 < m) (hk:0 < k)
    (b:ℤ) :
    ∃ R X T:ℤ,¬ (R=0∧X=0∧T=0)∧(m:ℤ)∣R-X∧(k:ℤ)∣X-b*T ∧
      (k:ℤ)*R^2+X^2+(m:ℤ)*T^2 < 2*(m:ℤ)*(k:ℤ):=by
  have ee:(0:ℝ) < (m:ℝ):=by exact_mod_cast hm
  have ub:(0:ℝ) < (k:ℝ):=by exact_mod_cast hk
  set M:Matrix (Fin 3) (Fin 3) ℝ :=
    !![Real.sqrt (k:ℝ)*(m:ℝ),Real.sqrt (k:ℝ)*(k:ℝ),
        Real.sqrt (k:ℝ)*((b:ℤ):ℝ);
       0,(k:ℝ),((b:ℤ):ℝ);
       0,0,Real.sqrt (m:ℝ)] with hM
  set r:ℝ:=Real.sqrt (2*(m:ℝ)*(k:ℝ)) with ax
  have ry:0 < r:=by
    rw [ax]
    exact Qp.mpr (by positivity)
  have pl:M.det
      = Real.sqrt (k:ℝ)*(m:ℝ)*((k:ℝ)*Real.sqrt (m:ℝ)):=by
    rw [Xh,hM]
    simp only [Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,
      Matrix.cons_val_fin_one,Matrix.cons_val_one,Matrix.cons_val]
    ring
  have hsk:(0:ℝ) < Real.sqrt (k:ℝ):=Qp.mpr ub
  have oi:(0:ℝ) < Real.sqrt (m:ℝ):=Qp.mpr ee
  have f5:0 < M.det:=by
    rw [pl]
    positivity
  have d8:M.det ≠ 0:=ne_of_gt f5
  have hsq:Real.sqrt (k:ℝ)*Real.sqrt (m:ℝ)
      = Real.sqrt ((m:ℝ)*(k:ℝ)):=by
    rw [mul_comm ((m:ℝ)) ((k:ℝ))]
    exact (QP ub.le _).symm
  have me:Real.sqrt (2*(m:ℝ)*(k:ℝ))
      = Real.sqrt 2*Real.sqrt ((m:ℝ)*(k:ℝ)):=by
    rw [show 2*(m:ℝ)*(k:ℝ)=2*((m:ℝ)*(k:ℝ)) by ring,
      QP (show (0:ℝ) ≤ 2 by norm_num)]
  have zu:(1:ℝ) < Real.sqrt 2:=by
    rw [Real.lt_sqrt (show (0:ℝ) ≤ 1 by norm_num)]
    norm_num
  have h8:(8:ℝ) < Real.pi*4/3*2*Real.sqrt 2:=by
    have hpi:=X4
    have h3:(3:ℝ) < Real.pi*Real.sqrt 2:=by
      nlinarith [hpi,zu,Real.pi_pos,
        Qp.mpr (show (0:ℝ) < 2 by norm_num)]
    linarith
  have v3:r^2=2*(m:ℝ)*(k:ℝ):=by
    rw [ax]
    exact ZC (by positivity)
  have ao:8   * |M.det| < (Real.pi*4/3)*r^3:=by
    have e1:|M.det|
        = (m:ℝ)*(k:ℝ)*Real.sqrt ((m:ℝ)*(k:ℝ)):=by
      have e1':Real.sqrt (k:ℝ)*(m:ℝ)*((k:ℝ)*Real.sqrt (m:ℝ))
          = (m:ℝ)*(k:ℝ)*(Real.sqrt (k:ℝ)*Real.sqrt (m:ℝ)):=by ring
      rw [Xq f5,pl,e1',hsq]
    have e2:r^3
        = 2 * ((m:ℝ)*(k:ℝ))
          * (Real.sqrt 2*Real.sqrt ((m:ℝ)*(k:ℝ))):=by
      have er3:r^3=r^2*r:=by ring
      rw [er3,v3,ax,me]
      ring
    have hP:(0:ℝ) < (m:ℝ)*(k:ℝ)*Real.sqrt ((m:ℝ)*(k:ℝ)):=by
      positivity
    have xy:=mul_lt_mul_of_pos_left h8 hP
    rw [e1,e2]
    linear_combination xy
  obtain ⟨u,ir,rk⟩:=exists_int_ne_zero_sum_sq_mulVec_lt M d8 r ry ao
  set T:ℤ:=u 2 with hT
  set X:ℤ:=(k:ℤ)*u 1+b*u 2 with hX
  set R:ℤ:=(m:ℤ)*u 0+X with hR
  have e0:(M.mulVec (λ i ↦ ((u i:ℤ):ℝ))) 0
      = Real.sqrt (k:ℝ)*((R:ℤ):ℝ):=by
    rw [hR,hX]
    push_cast
    rw [hM]
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.of_apply,
      Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_fin_one,
      Matrix.cons_val_one,Matrix.cons_val]
    ring
  have e1:(M.mulVec (λ i ↦ ((u i:ℤ):ℝ))) 1=((X:ℤ):ℝ):=by
    rw [hX]
    push_cast
    rw [hM]
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.of_apply,
      Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_fin_one,
      Matrix.cons_val_one,Matrix.cons_val]
    ring
  have e2:(M.mulVec (λ i ↦ ((u i:ℤ):ℝ))) 2
      = Real.sqrt (m:ℝ)*((T:ℤ):ℝ):=by
    rw [hT,hM]
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.of_apply,
      Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_fin_one,
      Matrix.cons_val_one,Matrix.cons_val]
    ring
  have a76:Real.sqrt (k:ℝ)^2=(k:ℝ):=ZC ub.le
  have nd:Real.sqrt (m:ℝ)^2=(m:ℝ):=ZC ee.le
  rw [Fin.sum_univ_three,e0,e1,e2,mul_pow,mul_pow,a76,nd,v3] at rk
  have hint:(k:ℤ)*R^2+X^2+(m:ℤ)*T^2
      < 2*(m:ℤ)*(k:ℤ):=by
    exact_mod_cast rk
  have ys:(m:ℤ)∣R-X:=⟨u 0,by rw [hR]; ring⟩
  have yr:(k:ℤ)∣X-b*T:=⟨u 1,by rw [hX,hT]; ring⟩
  have a4:¬  (R=0∧X=0∧T=0):=by
    rintro ⟨vt,px,py⟩
    apply ir
    have af:(k:ℤ) ≠ 0:=by exact_mod_cast hk.ne'
    have jd:(m:ℤ) ≠ 0:=by exact_mod_cast hm.ne'
    have ar:u 2=0:=by
      rw [hT] at py
      exact py
    have hu1:u 1=0:=by
      have ep:(k:ℤ)*u 1+b*u 2=0:=by
        rw [← hX]
        exact px
      rw [ar,mul_zero,add_zero] at ep
      exact Xd af ep
    have a37:u 0=0:=by
      have et:(m:ℤ)*u 0+X=0:=by
        rw [← hR]
        exact vt
      rw [px,add_zero] at et
      exact Xd jd et
    funext i
    fin_cases i
    · simpa using a37
    · simpa using hu1
    · simpa using ar
  exact ⟨R,X,T,a4,ys,yr,hint⟩
private theorem ankeny_exists_three_sq_of_aux {m k:ℕ} (hm:Squarefree m)
    (hk:0 < k) (i1:m∣k+1) {b:ℤ} (hb:(k:ℤ)∣b^2+(m:ℤ))
    (jg:∀ p:ℕ,p.Prime → p∣k → p % 4 ≠ 3) :
    ∃ x y z:ℕ,x^2+y^2+z^2=m:=by
  have m8:0 < m:=Qe hm.ne_zero
  obtain ⟨R,X,T,a4,vr,vh,b7⟩ :=
    ankeny_exists_small_lattice_point m8 hk b
  have i3:=ankeny_lattice_value_eq m8 hk i1 hb a4 vr vh b7
  have q7:(0:ℤ) < (m:ℤ):=by exact_mod_cast m8
  have oz:(0:ℤ) < (k:ℤ):=by exact_mod_cast hk
  have vn:R^2 ≤ (m:ℤ):=by
    have h1:(k:ℤ)*R^2 ≤ (k:ℤ)*(m:ℤ):=by
      have ea:(0:ℤ) ≤ X^2+(m:ℤ)*T^2:=by positivity
      linarith
    exact le_of_mul_le_mul_left h1 oz
  have hsq:((((R.natAbs^2:ℕ))):ℤ)=R^2:=by
    exact_mod_cast Int.natAbs_sq R
  have pz:R.natAbs^2 ≤ m:=by
    have h2:(((R.natAbs^2:ℕ)):ℤ) ≤ ((m:ℕ):ℤ):=by
      rw [hsq]
      exact vn
    exact_mod_cast h2
  set N:ℕ:=m-R.natAbs^2 with hN
  have c79:R.natAbs^2+N=m:=Nat.add_sub_cancel' pz
  have kl:(m:ℤ)=R^2+(N:ℤ):=by
    have h2:(N:ℤ)=(m:ℤ)-R^2:=by
      rw [hN,XW pz,hsq]
    linarith
  have n4:(k:ℤ)*(N:ℤ)=X^2+(m:ℤ)*T^2:=by
    linear_combination -i3-(k:ℤ)*kl
  obtain ⟨a,c,j3⟩:=ankeny_exists_two_sq_of_rep hm hk i1 jg kl n4
  exact ⟨R.natAbs,a,c,by omega⟩
private theorem ankeny_exists_aux_modulus {m:ℕ} (hm:0 < m)
    (b4:m % 8=1∨m % 8=2∨m % 8=3∨m % 8=5∨m % 8=6) :
    ∃ k:ℕ,0 < k ∧ ∃ b:ℤ,m∣k+1∧(k:ℤ)∣b^2+(m:ℤ)
      ∧ ∀ p:ℕ,p.Prime → p∣k → p % 4 ≠ 3:=by
  have k1:m % 4=1∨m % 4=2∨m % 8=3:=by omega
  rcases k1 with h4 | h4 | h8
  ·
    have v8:1 ≤ m:=by omega
    have c2:Odd (2*m-1):=Qm.mpr (by omega)
    have w6:Nat.Coprime (2*m-1) m:=by
      have haZ:(((2*m-1:ℕ)):ℤ)=2*(m:ℤ)-1:=by omega
      have u0:IsCoprime (((2*m-1:ℕ)):ℤ) (((m:ℕ)):ℤ):=⟨-1,2,by omega⟩
      have h:=Int.isCoprime_iff_nat_coprime.mp u0
      simpa using h
    have a1:=ankeny_coprime_aux c2 w6
    obtain ⟨q,a2,j4,d5⟩:=ankeny_dirichlet_prime hm a1
    have kk:(2*m-1) % 4=1:=by omega
    have w7:2*m-1 < 4*m:=by omega
    rw [QC w7] at d5
    have b5:q % 4=1:=by
      have a3:=Q5 q (4*m)
      rw [d5] at a3
      have hq:q=(2*m-1)+4*(m*(q/(4*m))):=by
        linear_combination -a3
      rw [hq,Nat.add_mul_mod_self_left,kk]
    have j9:m∣q+1:=by
      have a3:=Q5 q (4*m)
      rw [d5] at a3
      refine ⟨4*(q/(4*m))+2,?_⟩
      calc q+1=(4*m*(q/(4*m))+(2*m-1))+1:=by omega
        _ = 4*m*(q/(4*m))+2*m:=by
          rw [add_assoc,Xr (by omega:1 ≤ 2*m)]
        _ = m*(4*(q/(4*m))+2):=by ring
    have:Fact q.Prime:=⟨a2⟩
    have:NeZero q:=⟨a2.ne_zero⟩
    obtain ⟨hsq,a4⟩:=isSquare_neg_of_one_mod_four_case b5 h4 j9
    obtain ⟨b₀,i2⟩:=ankeny_sq_root_mod hsq
    refine ⟨q,a2.pos,b₀,j9,i2,?_⟩
    intro p k3 q5
    have h2:=k3.two_le
    rcases (ZP a2).mp q5 with h | h
    · omega
    · rw [h]
      omega
  ·
    have c7:2 ≤ m:=by omega
    have c2:Odd (m-1):=Qm.mpr (by omega)
    have w6:Nat.Coprime (m-1) m:=by
      have haZ:(((m-1:ℕ)):ℤ)=(m:ℤ)-1:=by omega
      have u0:IsCoprime (((m-1:ℕ)):ℤ) (((m:ℕ)):ℤ):=⟨-1,1,by omega⟩
      have h:=Int.isCoprime_iff_nat_coprime.mp u0
      simpa using h
    have a1:=ankeny_coprime_aux c2 w6
    obtain ⟨q,a2,j4,d5⟩:=ankeny_dirichlet_prime hm a1
    have kk:(m-1) % 4=1:=by omega
    have w7:m-1 < 4*m:=by omega
    rw [QC w7] at d5
    have b5:q % 4=1:=by
      have a3:=Q5 q (4*m)
      rw [d5] at a3
      have hq:q=(m-1)+4*(m*(q/(4*m))):=by
        linear_combination -a3
      rw [hq,Nat.add_mul_mod_self_left,kk]
    have j9:m∣q+1:=by
      have a3:=Q5 q (4*m)
      rw [d5] at a3
      refine ⟨4*(q/(4*m))+1,?_⟩
      calc q+1=(4*m*(q/(4*m))+(m-1))+1:=by omega
        _ = 4*m*(q/(4*m))+m:=by
          rw [add_assoc,Xr (by omega:1 ≤ m)]
        _ = m*(4*(q/(4*m))+1):=by ring
    have i0:q  % 8=(m-1) % 8:=by
      have a3:=Q5 q (4*m)
      rw [d5] at a3
      have e8:8*((m/2)*(q/(4*m)))=4*(m*(q/(4*m))):=by
        have yb:m=2*(m/2):=by omega
        calc 8*((m/2)*(q/(4*m)))
            = 4*((2*(m/2))*(q/(4*m))):=by ring
          _ = 4*(m*(q/(4*m))):=by rw [← yb]
      have hq:q=(m-1)+8*((m/2)*(q/(4*m))):=by
        linear_combination -a3-e8
      rw [hq,Nat.add_mul_mod_self_left]
    have:Fact q.Prime:=⟨a2⟩
    have:NeZero q:=⟨a2.ne_zero⟩
    obtain ⟨c92,hsq,a4⟩:=isSquare_neg_of_two_mod_four_case h4 j9 i0
    obtain ⟨b₀,i2⟩:=ankeny_sq_root_mod hsq
    refine ⟨q,a2.pos,b₀,j9,i2,?_⟩
    intro p k3 q5
    have h2:=k3.two_le
    rcases (ZP a2).mp q5 with h | h
    · omega
    · rw [h]
      omega
  ·
    have j7:Odd m:=Qm.mpr (by omega)
    have c2:Odd ((m-1)/2):=Qm.mpr (by omega)
    have w6:Nat.Coprime ((m-1)/2) m:=by
      have haZ:2*((((m-1)/2:ℕ)):ℤ)=(m:ℤ)-1:=by omega
      have u0:IsCoprime ((((m-1)/2:ℕ)):ℤ) (((m:ℕ)):ℤ):=⟨-2,1,by omega⟩
      have h:=Int.isCoprime_iff_nat_coprime.mp u0
      simpa only [Int.natAbs_natCast] using h
    have a1:=ankeny_coprime_aux c2 w6
    obtain ⟨q,a2,j4,d5⟩:=ankeny_dirichlet_prime hm a1
    have kk:((m-1)/2) % 4=1:=by omega
    have w7:(m-1)/2 < 4*m:=by omega
    rw [QC w7] at d5
    have b5:q % 4=1:=by
      have a3:=Q5 q (4*m)
      rw [d5] at a3
      have hq:q=((m-1)/2)+4*(m*(q/(4*m))):=by
        linear_combination -a3
      rw [hq,Nat.add_mul_mod_self_left,kk]
    have j9:m∣2*q+1:=by
      have a3:=Q5 q (4*m)
      rw [d5] at a3
      have e:2*((m-1)/2)+1=m:=by omega
      refine ⟨8*(q/(4*m))+1,?_⟩
      calc 2*q+1=2*(4*m*(q/(4*m))+(m-1)/2)+1:=by
            omega
        _ = 8*m*(q/(4*m))+(2*((m-1)/2)+1):=by ring
        _ = 8*m*(q/(4*m))+m:=by rw [e]
        _ = m*(8*(q/(4*m))+1):=by ring
    have:Fact q.Prime:=⟨a2⟩
    have:NeZero q:=⟨a2.ne_zero⟩
    obtain ⟨hsq,a4⟩:=isSquare_neg_of_three_mod_eight_case b5 h8 j9
    obtain ⟨b₀,i2⟩:=ankeny_sq_root_mod hsq
    have a9:Odd q:=Qm.mpr (by omega)
    obtain ⟨tq,rm⟩:=a9
    have sa:Odd (((q:ℕ)):ℤ):=⟨(tq:ℤ),by exact_mod_cast rm⟩
    obtain ⟨tm,htm⟩:=j7
    have jc:Odd (((m:ℕ)):ℤ):=⟨(tm:ℤ),by exact_mod_cast htm⟩
    have v5:0 < q:=a2.pos
    have kc:IsCoprime (((2:ℕ)):ℤ) (((q:ℕ)):ℤ):=⟨-tq,1,by omega⟩
    have pj:∀    p:ℕ,p.Prime → p∣2*q → p % 4 ≠ 3:=by
      intro p k3 q5
      have h2:=k3.two_le
      rcases (ZK k3).mp q5 with h | h
      · rcases (ZP Qn).mp h with h1 | r6
        · omega
        · rw [r6]
          decide
      · rcases (ZP a2).mp h with h1 | r6
        · omega
        · rw [r6]
          omega
    by_cases ak:Odd b₀
    · have p1:(2:ℤ)∣b₀^2+(m:ℤ):=by
        have y2:Odd (b₀^2):=by
          rw [pow_two]
          exact ak.mul ak
        have cd:Even (b₀^2+(m:ℤ)):=y2.add_odd jc
        obtain ⟨r,hr⟩:=cd
        exact ⟨r,by omega⟩
      have ew:(((2*q:ℕ)):ℤ)∣b₀^2+(m:ℤ):=by
        have h:=kc.mul_dvd p1 i2
        have e:(((2*q:ℕ)):ℤ)=((2:ℕ):ℤ)*(((q:ℕ)):ℤ):=by simp
        rw [e]
        exact h
      exact ⟨2*q,mul_pos (by norm_num) a2.pos,b₀,j9,ew,pj⟩
    · have d6:Even    b₀:=Int.not_odd_iff_even.mp ak
      have kg:Odd (b₀+((q:ℕ):ℤ)):=d6.add_odd sa
      have iy:(q:ℤ)∣(b₀+((q:ℕ):ℤ))^2+(m:ℤ):=by
        have e:(b₀+((q:ℕ):ℤ))^2+(m:ℤ)
            = (b₀^2+(m:ℤ))+(q:ℤ)*(2*b₀+(q:ℤ)):=by ring
        rw [e]
        exact dvd_add i2 (dvd_mul_right _ _)
      have p1:(2:ℤ)∣(b₀+((q:ℕ):ℤ))^2+(m:ℤ):=by
        have y2:Odd ((b₀+((q:ℕ):ℤ))^2):=by
          rw [pow_two]
          exact kg.mul kg
        have cd:Even ((b₀+((q:ℕ):ℤ))^2+(m:ℤ)) :=
          y2.add_odd jc
        obtain ⟨r,hr⟩:=cd
        exact ⟨r,by omega⟩
      have ew:(((2*q:ℕ)):ℤ)∣(b₀+((q:ℕ):ℤ))^2+(m:ℤ):=by
        have h:=kc.mul_dvd p1 iy
        have e:(((2*q:ℕ)):ℤ)=((2:ℕ):ℤ)*(((q:ℕ)):ℤ):=by simp
        rw [e]
        exact h
      exact ⟨2*q,mul_pos (by norm_num) a2.pos,b₀+((q:ℕ):ℤ),j9,ew,pj⟩
private theorem exists_three_sq_of_squarefree_of_mod_eight_ne_seven {m:ℕ}
    (hm:Squarefree m) (h7:m % 8 ≠ 7) :
    ∃ x y z:ℕ,x^2+y^2+z^2=m:=by
  have m8:0 < m:=Qe hm.ne_zero
  have h4:¬ 4∣m:=by
    intro a8
    have x7:2*2∣m:=by
      have wi:(4:ℕ)=2*2:=rfl
      rwa [wi] at a8
    exact (Q9.mp hm) 2 Qn x7
  have b4:m % 8=1∨m % 8=2∨m % 8=3∨m % 8=5∨m % 8=6:=by
    have h8:m % 8 < 8:=Xs _ (by norm_num)
    have h0:m % 8 ≠ 0:=by
      intro h0
      apply h4
      have c76:8∣m:=ZU h0
      omega
    have wi:m % 8 ≠ 4:=by
      intro wi
      apply h4
      have a3:=Q5 m 8
      omega
    omega
  obtain ⟨k,hk,b,i1,hb,jg⟩:=ankeny_exists_aux_modulus m8 b4
  exact ankeny_exists_three_sq_of_aux hm hk i1 hb jg
private theorem odd_mod_eight {c:ℕ} (h:Odd c) :
    c % 8=1∨c % 8=3∨c % 8=5∨c % 8=7:=by
  obtain ⟨t,ht⟩:=h
  omega
theorem exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven
    (n:Nat)
    (h:¬ ∃ a b:Nat,n=4^a*(8*b+7)) :
    ∃ x y z:Nat,x^2+y^2+z^2=n:=by
  rcases Xt n with rfl | hn
  · exact ⟨0,0,0,by simp⟩
  obtain ⟨e,n',hn4,fy⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 4 (by norm_num)
  have ta:0 < n':=Qe λ h0 ↦ hn.ne' (by rw [fy,h0,mul_zero])
  obtain ⟨m,c,m8,hc,d2,nd⟩:=Nat.sq_mul_squarefree_of_pos ta
  have yx:Odd c:=by
    by_contra j5
    rw [Nat.not_odd_iff_even] at j5
    obtain ⟨t,ht⟩:=j5
    apply hn4
    have h4c:4∣c^2:=⟨t*t,by rw [ht]; ring⟩
    have a94:c^2∣n':=⟨m,d2.symm⟩
    exact dvd_trans h4c a94
  have cs:c^2 % 8=1:=by
    have xm:=odd_mod_eight yx
    rw [Nat.pow_mod]
    rcases xm with h | h | h | h <;> rw [h]
  have sy:n' % 8=m % 8:=by
    have e:(c^2*m) % 8=m % 8:=by
      rw [Z1,cs,Nat.one_mul]
      omega
    rwa [d2] at e
  have tp:m % 8 ≠ 7:=by
    intro tp
    apply h
    have c94:n' % 8=7:=sy.trans tp
    have a65:n'=8*(n'/8)+7:=by omega
    refine ⟨e,n'/8,?_⟩
    rw [fy,← a65]
  obtain ⟨x,y,z,c0⟩ :=
    exists_three_sq_of_squarefree_of_mod_eight_ne_seven nd tp
  have h4e:(4:ℕ)^e=(2^e)^2:=by
    have g1:(4:ℕ)^e=2^(2*e):=by
      rw [show (4:ℕ)=2^2 by norm_num,← pow_mul]
    have g2:(2^e)^2=2^(e*2):=by
      rw [← pow_mul]
    rw [g1,g2,mul_comm e 2]
  have m4:(2^e*c*x)^2+(2^e*c*y)^2+(2^e*c*z)^2
      = 4^e*n':=by
    rw [← d2,← c0,h4e]
    ring
  refine ⟨2^e*c*x,2^e*c*y,2^e*c*z,?_⟩
  rw [fy]
  exact m4
end Nat
namespace PowerfulShell
private lemma threeSq (n:ℕ) (hn:n % 8=3∨n % 8=5∨n % 8=1) :
    ∃ x y z:ℤ,x^2+y^2+z^2=n:=by
  have q6:¬  ∃ i j:ℕ,n=4^i*(8*j+7):=by
    rintro ⟨i,j,rfl⟩
    cases i with
    | zero => simp only [pow_zero,one_mul] at hn; omega
    | succ i =>
      have:4∣4^(i+1)*(8*j+7) :=
        Qq (QY 4 (by omega)) _
      omega
  obtain ⟨x,y,z,h⟩:=Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven n q6
  exact ⟨x,y,z,by exact_mod_cast h⟩
private lemma five_dvd (x:ℤ):(x:ZMod 5)=0↔(5:ℤ)∣x :=
  ZMod.intCast_zmod_eq_zero_iff_dvd x 5
private lemma permute (a b c m:ℤ)
    (h:a^2+b^2+c^2=m) (hm:(m:ZMod 5) ≠ 0) :
    ∃ u v w:ℤ,u^2+v^2+w^2=m ∧
      (u:ZMod 5)^2+(v:ZMod 5)^2 ≠ 0:=by
  have hh:=congrArg (λ r:ℤ ↦ (r:ZMod 5)) h
  push_cast at hh
  rw [← hh] at hm
  have check:∀ i j k:ZMod 5,i+j+k ≠ 0 → i+j ≠ 0∨i+k ≠ 0∨j+k ≠ 0 :=
    by decide
  rcases check _ _ _ hm with h1 | h2 | h3
  · exact ⟨a,b,c,h,h1⟩
  · exact ⟨a,c,b,by linarith,h2⟩
  · exact ⟨b,c,a,by linarith,h3⟩
private lemma auxiliary (p:ℕ) (hp:13 ≤ p) (c2:Odd p) (h5:¬ 5∣p) :
    ∃ t a b c:ℤ,t^2+25*(a^2+b^2+c^2)=(p:ℤ)^2 ∧
      (t:ZMod 5) ≠ 0∧(a:ZMod 5)^2+(b:ZMod 5)^2 ≠ 0:=by
  obtain ⟨k,hk⟩:=c2
  let m:=2*p-25
  have hm:m+25=2*p:=by unfold m; omega
  have tn:m % 8=5∨m % 8=1:=by omega
  have hm5:((m:ℤ):ZMod 5) ≠ 0:=by
    push_cast
    rw [Ne,ZMod.natCast_eq_zero_iff]; omega
  obtain ⟨x,y,z,h⟩:=threeSq m (.inr tn)
  obtain ⟨a,b,c,h',a5⟩:=permute x y z _ h hm5
  refine ⟨(p:ℤ)-25,a,b,c,?_,?_,a5⟩
  · rw [h']
    have br:(m:ℤ)+25=2*(p:ℤ):=by exact_mod_cast hm
    linear_combination 25*br
  · rw [Ne,five_dvd]; omega
private lemma reorder (x y z s:ℤ) (h:x^2+y^2+z^2=5*s) :
    ∃ X Y q:ℤ,X^2+Y^2+(5*q)^2=5*s:=by
  have hh:=congrArg (λ r:ℤ ↦ (r:ZMod 5)) h
  push_cast at hh
  rw [show (5:ZMod 5)=0 by decide,zero_mul] at hh
  have h0:∀ i j k:ZMod 5,i^2+j^2+k^2=0 → i=0∨j=0∨k=0:=by
    decide
  rcases h0 _ _ _ hh with hx | hy | hz
  · obtain ⟨q,rfl⟩:=(five_dvd x).mp hx
    exact ⟨y,z,q,by linarith⟩
  · obtain ⟨q,rfl⟩:=(five_dvd y).mp hy
    exact ⟨x,z,q,by linarith⟩
  · obtain ⟨q,rfl⟩:=(five_dvd z).mp hz
    exact ⟨x,y,q,h⟩
private lemma prepare (x y q s:ℤ) (h:x^2+y^2+(5*q)^2=5*s) :
    ∃ X Y Q:ℤ,X^2+Y^2+(5*Q)^2=5*s ∧
      ((X:ZMod 5) ≠ 0∨5∣Q):=by
  by_cases hx:(x:ZMod 5)=0
  · by_cases hy:(y:ZMod 5)=0
    · obtain ⟨u,rfl⟩:=(five_dvd x).mp hx
      obtain ⟨v,rfl⟩:=(five_dvd y).mp hy
      by_cases hu:5∣u
      · exact ⟨5*v,5*q,u,by linarith,.inr hu⟩
      by_cases h':(5:ℤ)∣3*u+4*v
      · refine ⟨3*u-4*v,4*u+3*v,q,?_,.inl ?_⟩
        · linarith
        · rw [Ne,five_dvd]; omega
      · refine ⟨3*u+4*v,4*u-3*v,q,?_,.inl ?_⟩
        · linarith
        · exact mt (five_dvd _).mp h'
    · exact ⟨y,x,q,by linarith,.inl hy⟩
  · exact ⟨x,y,q,h,.inl hx⟩
private lemma quarter_turns (a b x y q:ZMod 5)
    (a5:a^2+b^2 ≠ 0)
    (hxy:x^2+y^2=0) (hx:x ≠ 0) (hq:q ≠ 0) :
    q+2*(a*y-b*x)=0∨q-2*(a*y-b*x)=0 ∨
    q+2*(b*y+a*x)=0∨q-2*(b*y+a*x)=0:=by
  have check:∀ d e r:ZMod 5,d^2+e^2=0 → (d ≠ 0∨e ≠ 0) → r ≠ 0 →
      r+2*d=0∨r-2*d=0∨r+2*e=0∨r-2*e=0:=by decide
  apply check _ _ _ _ _ hq
  · rw [show (a*y-b*x)^2+(b*y+a*x)^2 =
        (a^2+b^2)*(x^2+y^2) by ring,hxy,mul_zero]
  · by_contra! h
    apply (by decide:∀ i j:ZMod 5,i ≠ 0 → j ≠ 0 → i*j ≠ 0) _ _ a5 hx
    rw [show (a^2+b^2)*x=a*(b*y+a*x)-b*(a*y-b*x) by ring,
      h.1,h.2,mul_zero,mul_zero,sub_zero]
private lemma choose_turn (a b x y q:ℤ)
    (a5:(a:ZMod 5)^2+(b:ZMod 5)^2 ≠ 0)
    (hxy:(x:ZMod 5)^2+(y:ZMod 5)^2=0)
    (hx:(x:ZMod 5) ≠ 0) (hq:¬ 5∣q) :
    ∃ A B:ℤ,A^2+B^2=a^2+b^2∧5∣q+2*(A*y-B*x):=by
  rcases quarter_turns _ _ _ _ q a5 hxy hx (mt (five_dvd q).mp hq) with h | h | h | h
  · refine ⟨a,b,rfl,?_⟩
    rw [← five_dvd]; push_cast; exact h
  · refine ⟨-a,-b,by ring,?_⟩
    rw [← five_dvd]; push_cast; linear_combination h
  · refine ⟨b,-a,by ring,?_⟩
    rw [← five_dvd]; push_cast; linear_combination h
  · refine ⟨-b,a,by ring,?_⟩
    rw [← five_dvd]; push_cast; linear_combination h
private lemma rotate (t a b c x y q:ℤ)
    (ht:5∣t*q+2*(a*y-b*x)) :
    ∃ X Y W:ℤ,X^2+Y^2+(25*W)^2 =
      (x^2+y^2+(5*q)^2)*(t^2+25*(a^2+b^2+c^2))^2:=by
  let R:=a^2+b^2+c^2
  let D:=t^2-25*R
  let E:=a*x+b*y+c*(5*q)
  let X:=D*x+50*a*E+10*t*(b*(5*q)-c*y)
  let Y:=D*y+50*b*E+10*t*(c*x-a*(5*q))
  let Z:=D*(5*q)+50*c*E+10*t*(a*y-b*x)
  obtain ⟨k,hk⟩:=ht
  have hd:25∣Z:=by
    refine ⟨t*k-5*R*q+2*c*E,?_⟩
    unfold Z D
    linear_combination 5*t*hk
  obtain ⟨w,hw⟩:=hd
  refine ⟨X,Y,w,?_⟩
  rw [← hw]
  unfold X Y Z D E R
  ring
private lemma scaled (s p:ℕ) (hs:s % 8=7)
    (hp:13 ≤ p) (c2:Odd p) (wh:¬ 5∣p) :
    ∃ X Y W:ℤ,X^2+Y^2+(25*W)^2 =
      5*(s:ℤ)*((p:ℤ)^2)^2:=by
  have h5s:(5*s) % 8=3:=by omega
  obtain ⟨u,v,w,hw⟩:=threeSq _ (.inl h5s)
  push_cast at hw
  obtain ⟨x₀,y₀,q₀,h₀⟩:=reorder _ _ _ _ hw
  obtain ⟨x,y,q,h,hq⟩:=prepare _ _ _ _ h₀
  by_cases h5:5∣q
  · obtain ⟨r,rfl⟩:=h5
    let m:=(p:ℤ)^2
    refine ⟨x*m,y*m,r*m,?_⟩
    rw [← h]
    change _ = _ * m^2
    ring
  have hxy:=congrArg (λ r:ℤ ↦ (r:ZMod 5)) h
  push_cast at hxy
  rw [show (5:ZMod 5)=0 by decide,zero_mul,zero_mul,zero_pow (by decide),add_zero] at hxy
  obtain ⟨t,a,b,c,hm,ht5,a5⟩:=auxiliary p hp c2 wh
  have rm:¬ 5∣t*q:=by
    rw [← five_dvd,Int.cast_mul]
    exact (by decide:∀ i j:ZMod 5,i ≠ 0 → j ≠ 0 → i*j ≠ 0) _ _ ht5
      (mt (five_dvd q).mp h5)
  obtain ⟨A,B,hAB,ht⟩:=choose_turn a b x y (t*q) a5 hxy (hq.resolve_right h5) rm
  obtain ⟨X,Y,W,fo⟩:=rotate t A B c x y q ht
  rw [h,hAB,hm] at fo
  exact ⟨X,Y,W,fo⟩
private lemma divide_five (x y:ℤ) (h:5∣x^2+y^2) :
    ∃ u v:ℤ,x^2+y^2=5*(u^2+v^2):=by
  have hh:=(five_dvd _).mpr h
  push_cast at hh
  have check:∀ i j:ZMod 5,i^2+j^2=0 →
      2*i+j=0∨2*i-j=0:=by decide
  have choice:∃ z:ℤ,z^2=y^2∧5∣2*x+z:=by
    rcases check _ _ hh with hp | hm
    · refine ⟨y,rfl,?_⟩
      rw [← five_dvd]; push_cast; exact hp
    · refine ⟨-y,by ring,?_⟩
      rw [← five_dvd]; push_cast; rw [← ZE]; exact hm
  obtain ⟨z,hz,hu⟩:=choice
  have hv:5∣x-2*z:=by omega
  obtain ⟨u,hu⟩:=hu
  obtain ⟨v,hv⟩:=hv
  refine ⟨u,v,?_⟩
  rw [← hz]
  apply mul_left_cancel₀ (by decide:(5:ℤ) ≠ 0)
  calc 5*(x^2+z^2)=(2*x+z)^2+(x-2*z)^2:=by ring
    _ = _:=by rw [hu,hv]; ring
theorem representation (s p:ℕ) (hs:s % 8=7)
    (hp:13 ≤ p) (c2:Odd p) (wh:¬ 5∣p) :
    ∃ u v w:ℕ,u^2+v^2+w^2*5^3=s*(p^2)^2:=by
  obtain ⟨x,y,w,hw⟩:=scaled s p hs hp c2 wh
  have hd:5∣x^2+y^2:=by
    refine ⟨(s:ℤ)*((p:ℤ)^2)^2-125*w^2,?_⟩
    linear_combination hw
  obtain ⟨u,v,oa⟩:=divide_five x y hd
  refine ⟨u.natAbs,v.natAbs,w.natAbs,?_⟩
  apply Int.ofNat_inj.mp
  push_cast
  simp only [sq_abs]
  rw [oa] at hw
  apply mul_left_cancel₀ (by decide:(5:ℤ) ≠ 0)
  linear_combination hw
end PowerfulShell
theorem E940asm.h3122:OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1_H2_R1.H2:=by
  intro s p _ hp hs bg _
  have h9:p ≠ 9:=by rintro rfl; norm_num at hp
  have a7:=hp.two_le
  have h5:¬ 5∣p:=by
    intro hd
    rcases (ZP hp).mp hd with hh | hh <;> omega
  have c2:Odd p:=⟨p/2,by omega⟩
  obtain ⟨u,v,w,h⟩:=PowerfulShell.representation s p hs (by omega) c2 h5
  exact ⟨2,u,1,v,1,w,5,by simpa only [one_pow,mul_one] using h⟩

end
section
namespace FiveAdicLegendre
open Matrix
namespace ThreeSquares
private def IsSum3Sq (n:ℤ):Prop:=∃ x y z:ℤ,x^2+y^2+z^2=n
theorem IsSum3Sq.mul_sq {n:ℤ} (k:ℤ) (h:IsSum3Sq n) :
    IsSum3Sq (k^2*n):=by
  obtain ⟨x,y,z,c0⟩:=h
  exact ⟨k*x,k*y,k*z,by linear_combination (k^2)*c0⟩
lemma odd_sq_mod8 {k:ℕ} (hk:¬ 2∣k):k^2 % 8=1:=by
  obtain ⟨j,hj⟩:∃ j,k=2*j+1:=⟨k/2,by omega⟩
  obtain ⟨t,ht⟩:∃ t,j*(j+1)=2*t:=(XU j).exists_two_nsmul _
  have:k^2=8*t+1:=by grind
  omega
theorem isSum3Sq_of_core
    (core:∀ m:ℕ,Squarefree m →
      (m % 8=1∨m % 8=2∨m % 8=3∨m % 8=5∨m % 8=6) →
      IsSum3Sq (m:ℤ)) :
    ∀ n:ℕ,0 < n → (∀ a b:ℕ,n ≠ 4^a*(8*b+7)) →
      IsSum3Sq (n:ℤ):=by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn g5
    by_cases h4:4∣n
    · obtain ⟨m,rfl⟩:=h4
      have hm:IsSum3Sq (m:ℤ) :=
        IH m (by omega) (by omega)
          (λ a b a5 ↦ g5 (a+1) b (by rw [a5]; ring))
      obtain ⟨x,y,z,c0⟩:=hm
      exact ⟨2*x,2*y,2*z,by push_cast; linear_combination (4:ℤ)*c0⟩
    · by_cases h8:n % 8=7
      · exact absurd (by omega:n=4^0*(8*(n/8)+7))
          (g5 0 (n/8))
      ·
        obtain ⟨m,k,i1,d7⟩:=Wd n
        have jh:¬ 2∣k:=by
          intro ⟨j,hj⟩
          exact h4 ⟨j^2*m,by subst hj; rw [← i1]; ring⟩
        have yf:k^2 % 8=1:=odd_sq_mod8 jh
        have xx:m % 8=n % 8:=by
          have h1:n % 8=k^2 % 8*(m % 8) % 8:=by
            rw [← Z1,i1]
          grind
        have gt:IsSum3Sq (m:ℤ):=by grind
        have:=gt.mul_sq (k:ℤ)
        rwa [show ((k:ℤ))^2*(m:ℤ)=((n:ℕ):ℤ) by
          rw [← i1]; push_cast; ring] at this
end ThreeSquares
namespace Dirichlet
open Finset Function
end Dirichlet
namespace Ankeny
private def formR (m c b t x y z:ℤ):ℤ:=t*(c*x+b*y)+m*z
private def formPsi (c b h' x y:ℤ):ℤ:=c*x^2+2*b*x*y+h'*y^2
private def formQ (m c b h' t x y z:ℤ):ℤ :=
  formR m c b t x y z^2+formPsi c b h' x y
theorem c_mul_formPsi {m c b h':ℤ} (b0:c*h'=b^2+m) (x y:ℤ) :
    c*formPsi c b h' x y=(c*x+b*y)^2+m*y^2:=by
  unfold formPsi
  linear_combination y^2*b0
theorem formPsi_nonneg {m c b h':ℤ} (hc:0 < c) (hm:0 < m)
    (b0:c*h'=b^2+m) (x y:ℤ):0 ≤ formPsi c b h' x y:=by
  have h:=c_mul_formPsi b0 x y
  nlinarith [Qg (c*x+b*y),Qg y]
theorem formPsi_pos {m c b h':ℤ} (hc:0 < c) (hm:0 < m)
    (b0:c*h'=b^2+m) {x y:ℤ} (hxy:x ≠ 0∨y ≠ 0) :
    0 < formPsi c b h' x y:=by
  have h:=c_mul_formPsi b0 x y
  by_cases hy:y=0
  · subst hy
    have hx:x ≠ 0:=by omega
    have h2:0 < (c*x)^2:=by positivity
    nlinarith [h]
  · have dr:0 < y^2:=by
      rcases lt_or_gt_of_ne hy with h' | h' <;> nlinarith
    nlinarith [h,Qg (c*x+b*y),mul_pos hm dr]
theorem formQ_pos {m c b h' t:ℤ} (hc:0 < c) (hm:0 < m)
    (b0:c*h'=b^2+m) {x y z:ℤ}
    (c0:¬(x=0∧y=0∧z=0)) :
    0 < formQ m c b h' t x y z:=by
  by_cases hxy:x=0∧y=0
  · obtain ⟨rfl,rfl⟩:=hxy
    have hz:z ≠ 0:=fun hz => c0 ⟨rfl,rfl,hz⟩
    have hQ:formQ m c b h' t 0 0 z=(m*z)^2:=by simp [formQ,formR,formPsi]
    rw [hQ]
    have td:m*z ≠ 0:=mul_ne_zero hm.ne' hz
    rcases lt_or_gt_of_ne td with h' | h' <;> nlinarith
  · have kv:x ≠ 0∨y ≠ 0:=by tauto
    have h1:=formPsi_pos hc hm b0 kv
    have h2:=Qg (formR m c b t x y z)
    unfold formQ
    linarith
theorem m_dvd_formQ {m c b h' t:ℤ} (b0:c*h'=b^2+m)
    (k9:m∣c*t^2+1) (d2:IsCoprime c m) (x y z:ℤ) :
    m∣formQ m c b h' t x y z:=by
  obtain ⟨k,hk⟩:=k9
  have a8:m∣c*formQ m c b h' t x y z:=by
    refine ⟨k*(c*x+b*y)^2+2*c*t*(c*x+b*y)*z
      + c*m*z^2+y^2,?_⟩
    unfold formQ formR formPsi
    grind
  exact d2.symm.dvd_of_dvd_mul_left a8
theorem eq_of_dvd_of_lt_two_mul {m v:ℤ} (hm:0 < m) (hv:m∣v)
    (h0:0 < v) (h2:v < 2*m):v=m:=by
  obtain ⟨k,rfl⟩:=hv
  have h1:1 ≤ k:=by nlinarith
  have jh:k < 2:=by nlinarith
  have hk:k=1:=by omega
  rw [hk,mul_one]
theorem formQ_eq_m {m c b h' t:ℤ} (hc:0 < c) (hm:0 < m)
    (b0:c*h'=b^2+m) (k9:m∣c*t^2+1) (d2:IsCoprime c m)
    {x y z:ℤ} (a4:¬(x=0∧y=0∧z=0))
    (b7:formQ m c b h' t x y z < 2*m) :
    formQ m c b h' t x y z=m :=
  eq_of_dvd_of_lt_two_mul hm (m_dvd_formQ b0 k9 d2 x y z)
    (formQ_pos hc hm b0 a4) b7
theorem even_padicValNat_of_not_isSquare {p m:ℕ} [hp:Fact p.Prime]
    (sx:¬ IsSquare (-(m:ZMod p))) :
    ∀ N a b:ℕ,N=a^2+m*b^2 → N ≠ 0 → Even (padicValNat p N):=by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro a b hN eu
    by_cases bf:p∣N
    · have v6:p∣b:=by
        by_contra v6
        apply sx
        have i2:(b:ZMod p) ≠ 0:=fun i2 =>
          v6 ((CharP.cast_eq_zero_iff (ZMod p) p b).mp i2)
        have c8:((a:ZMod p))^2+(m:ZMod p)*((b:ZMod p))^2=0:=by
          have h1:((N:ℕ):ZMod p)=0:=(CharP.cast_eq_zero_iff _ p N).mpr bf
          rw [hN] at h1
          grind
        refine ⟨(a:ZMod p)*((b:ZMod p))⁻¹,?_⟩
        field_simp
        linear_combination -c8
      have op:p∣a:=by
        have tk:p∣m*b^2:=Ze (XD v6 Zn) m
        have cy:p∣a^2:=by
          have b3:=ZJ bf tk
          have a0:N-m*b^2=a^2:=by omega
          rwa [a0] at b3
        exact hp.out.dvd_of_dvd_pow cy
      obtain ⟨a',rfl⟩:=op
      obtain ⟨b',rfl⟩:=v6
      have k2:N=p^2*(a'^2+m*b'^2):=by rw [hN]; ring
      have u5:a'^2+m*b'^2 ≠ 0:=by
        intro h0
        rw [h0,mul_zero] at k2
        exact eu k2
      have a58:2 ≤ p:=hp.out.two_le
      have b7:a'^2+m*b'^2 < N:=by
        have h1:0 < a'^2+m*b'^2:=Qe u5
        have s8:4 ≤ p^2:=by nlinarith
        nlinarith [k2,h1,s8]
      have a7:p^2 ≠ 0:=Qu 2 hp.out.pos.ne'
      have i3:padicValNat p N
          = 2+padicValNat p (a'^2+m*b'^2):=by
        rw [k2,padicValNat.mul a7 u5,XZ]
      rw [i3]
      exact Even.add ⟨1,rfl⟩ (IH _ b7 a' b' rfl u5)
    · rw [Q6 bf]
      exact Even.zero
theorem core_of_minkowski_point
    {m:ℕ} (hm:0 < m) (d7:Squarefree m)
    {q:ℕ} (hq:q.Prime) (b5:q % 4=1)
    {δ c b h' t:ℤ} (hδ:δ=1∨δ=2) (cn:c=δ*q)
    (b0:c*h'=b^2+(m:ℤ))
    (k9:(m:ℤ)∣c*t^2+1)
    (d2:IsCoprime c (m:ℤ))
    (dh:∀ p:ℕ,p.Prime → p∣m → p ≠ 2 → IsSquare ((-c:ℤ):ZMod p))
    {x y z:ℤ} (a4:¬(x=0∧y=0∧z=0))
    (b7:formQ (m:ℤ) c b h' t x y z < 2*m) :
    ThreeSquares.IsSum3Sq (m:ℤ):=by
  have hc:0 < c:=by grind
  have q7:(0:ℤ) < (m:ℤ):=by exact_mod_cast hm
  have hQm:=formQ_eq_m hc q7 b0 k9 d2 a4 b7
  have w5:=c_mul_formPsi b0 x y
  have rj:0 ≤ formPsi c b h' x y:=formPsi_nonneg hc q7 b0 x y
  set v:ℤ:=formPsi c b h' x y with hvd
  set R₁:ℤ:=formR (m:ℤ) c b t x y z with hRd
  have hv:R₁^2+v=(m:ℤ):=by tauto
  have vj:((v.toNat:ℕ):ℤ)=v:=Int.toNat_of_nonneg rj
  have nw:∃   X Y:ℕ,v.toNat=X^2+Y^2:=by
    rw [Zr]
    intro p o6 mv
    have b6:p.Prime:=Nat.prime_of_mem_primeFactors o6
    haveI:Fact p.Prime:=⟨b6⟩
    have sp:p∣v.toNat:=Nat.dvd_of_mem_primeFactors o6
    have es:v.toNat ≠ 0:=(Nat.mem_primeFactors.mp o6).2.2
    have a7:p ≠ 2:=by omega
    have sg:p ≠ q:=by omega
    have k6:Prime ((p:ℕ):ℤ):=QK.mp b6
    have t3:((p:ℕ):ℤ)∣v:=by
      have h:=Int.natCast_dvd_natCast.mpr sp
      grind
    have aa:¬  ((p:ℕ):ℤ)∣c:=by
      rw [cn]
      intro a8
      rcases k6.dvd_mul.mp a8 with cg | jx
      · rcases hδ with h1 | h1 <;> rw [h1] at cg
        · exact k6.not_unit (isUnit_of_dvd_one cg)
        · have r6:p∣2:=by exact_mod_cast cg
          exact a7 ((Qk b6 Qn).mp r6)
      · have ok:p∣q:=by exact_mod_cast jx
        exact sg ((Qk b6 hq).mp ok)
    have a59:((c:ℤ):ZMod p) ≠ 0:=by
      intro h0
      exact aa ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
    by_cases i8:p∣m
    ·
      exfalso
      have bc:((p:ℕ):ℤ)∣(m:ℤ):=Int.natCast_dvd_natCast.mpr i8
      have sr:((p:ℕ):ℤ)∣R₁:=by
        refine k6.dvd_of_dvd_pow (n:=2) ?_
        have vo:R₁^2=(m:ℤ)-v:=by rw [← hv]; ring
        rw [vo]
        exact dvd_sub bc t3
      have ss:((p:ℕ):ℤ)∣(c*x+b*y):=by
        refine k6.dvd_of_dvd_pow (n:=2) ?_
        have we:(c*x+b*y)^2=c*v-(m:ℤ)*y^2:=by omega
        rw [we]
        exact dvd_sub (Ze t3 c) (X0 bc (y^2))
      obtain ⟨m₁,i9⟩:=i8
      have a57:¬ p∣m₁:=by
        rintro ⟨k,hk⟩
        have hu:=Nat.isUnit_iff.mp (d7 p ⟨k,by rw [i9,hk]; ring⟩)
        omega
      obtain ⟨R',et⟩:=sr
      obtain ⟨A',wf⟩:=ss
      have y8:(m:ℤ)=((p:ℕ):ℤ)*((m₁:ℕ):ℤ):=by omega
      have bb:((p:ℕ):ℤ) ≠ 0:=by omega
      have i5:(c-y^2)*((m₁:ℕ):ℤ)
          = ((p:ℕ):ℤ)*(c*R'^2+A'^2):=by
        refine mul_left_cancel₀ bb ?_
        linear_combination (-c)*hv+w5+(c*(R₁+((p:ℕ):ℤ)*R'))*et
          + ((c*x+b*y)+((p:ℕ):ℤ)*A')*wf
          + (-(c-y^2))*y8
      have w3:((p:ℕ):ℤ)∣(c-y^2):=by
        rcases k6.dvd_mul.mp ⟨c*R'^2+A'^2,i5⟩ with h | h
        · exact h
        · omega
      have md:IsSquare ((c:ℤ):ZMod p):=by
        have h0:((c-y^2:ℤ):ZMod p)=0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr w3
        push_cast at h0
        exact ⟨((y:ℤ):ZMod p),by linear_combination h0⟩
      have fm:IsSquare ((-c:ℤ):ZMod p):=dh p b6 ⟨m₁,i9⟩ a7
      have p9:IsSquare (-1:ZMod p):=by
        have b2:=fm.mul md.inv
        grind
      rw [Q7] at p9
      exact p9 mv
    ·
      have a66:((m:ℕ):ZMod p) ≠ 0:=by
        intro h0
        exact i8 ((CharP.cast_eq_zero_iff (ZMod p) p m).mp h0)
      have mx:¬   IsSquare (-((m:ℕ)):ZMod p):=by
        intro hsq
        have t2:IsSquare ((m:ℕ):ZMod p):=by
          have kw:((v:ℤ):ZMod p)=0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr t3
          have a6:=congrArg (λ w:ℤ ↦ (w:ZMod p)) hv
          push_cast at a6
          rw [kw] at a6
          exact ⟨((R₁:ℤ):ZMod p),by linear_combination -a6⟩
        have t4:IsSquare (-1:ZMod p):=by
          have b2:=hsq.mul t2.inv
          grind
        rw [Q7] at t4
        omega
      have nt:c.natAbs*v.toNat
          = (c*x+b*y).natAbs^2+m*y.natAbs^2:=by
        have a6:((c.natAbs*v.toNat:ℕ):ℤ)
            = (((c*x+b*y).natAbs^2+m*y.natAbs^2:ℕ):ℤ):=by
          push_cast
          rw [QD hc.le,sq_abs,sq_abs,vj]
          linarith [w5]
        exact_mod_cast a6
      have r0:c.natAbs ≠ 0:=by omega
      have ba:c.natAbs*v.toNat ≠ 0:=Nat.mul_ne_zero r0 es
      have d6:=even_padicValNat_of_not_isSquare mx
        (c.natAbs*v.toNat) (c*x+b*y).natAbs y.natAbs nt ba
      have bd:¬ p∣c.natAbs:=by
        intro a8
        exact aa (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr a8))
      rw [padicValNat.mul r0 es,
        Q6 bd,zero_add] at d6
      exact d6
  obtain ⟨X,Y,hXY⟩:=nw
  refine ⟨R₁,X,Y,?_⟩
  have kx:v=(X:ℤ)^2+(Y:ℤ)^2:=by linarith
  linarith [hv,kx]
theorem exists_prime_delta (m₀:ℕ) (tb:0 < m₀) (c2:¬ 2∣m₀)
    (δ:ℕ) (hδ:δ=1∨δ=2) (r:ℕ) (hr:r=1∨r=5) (N₀:ℕ) :
    ∃ q:ℕ,q.Prime∧N₀ < q∧q % 8=r∧(m₀:ℤ)∣(δ:ℤ)*q+1:=by
  haveI:NeZero m₀:=⟨tb.ne'⟩
  haveI:NeZero (8*m₀):=⟨by positivity⟩
  have wg:Nat.Coprime 8 m₀:=by
    have h2:Nat.Coprime 2 m₀:=(Qh Qn).mpr c2
    have h8:=h2.pow_left 3
    omega
  have rb:IsUnit ((δ:ℕ):ZMod m₀):=by
    rcases hδ with h1 | h1 <;> subst h1
    · simp
    · rw [Nat.cast_ofNat]
      refine (ZMod.isUnit_iff_coprime 2 m₀).mpr ?_
      exact (Qh Qn).mpr c2
  have hru:IsUnit ((r:ℕ):ZMod 8):=by
    rcases hr with h1 | h1 <;> subst h1
    · simp
    · decide
  set w:ZMod m₀:=-(((δ:ℕ):ZMod m₀))⁻¹ with hw
  have hwu:IsUnit w:=by
    rw [hw]
    have b2:(-((((δ:ℕ):ZMod m₀)))⁻¹)*(-(((δ:ℕ):ZMod m₀)))=1:=by grind [neg_mul_neg,mul_comm,Zq]
    exact ⟨⟨_,_,b2,by rwa [mul_comm] at b2⟩,rfl⟩
  set e2:=ZMod.chineseRemainder wg with w0
  set α:ZMod (8*m₀):=e2.symm (((r:ℕ):ZMod 8),w) with hα
  have aq:IsUnit α:=by grind [Prod.isUnit_iff,IsUnit.map]
  obtain ⟨q,j4,f9,mq⟩:=Zu aq N₀
  have c4:((q:ZMod 8),(q:ZMod m₀))=(((r:ℕ):ZMod 8),w):=by
    have h1:e2 ((q:ℕ):ZMod (8*m₀))=(((r:ℕ):ZMod 8),w):=by aesop
    rw [map_natCast] at h1
    omega
  have i0:q % 8=r:=by
    have h1:(q:ZMod 8)=((r:ℕ):ZMod 8):=(Prod.mk.injEq _ _ _ _).mp c4 |>.1
    have h2:q % 8=r % 8:=(ZMod.natCast_eq_natCast_iff' q r 8).mp h1
    omega
  have mo:(m₀:ℤ)∣(δ:ℤ)*q+1:=by
    have h1:(q:ZMod m₀)=w:=(Prod.mk.injEq _ _ _ _).mp c4 |>.2
    have h2:(((δ:ℤ)*q+1:ℤ):ZMod m₀)=0:=by
      push_cast
      rw [h1,hw]
      have:=Zq _ rb
      grind
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m₀).mp h2
  exact ⟨q,f9,j4,i0,mo⟩
open scoped NumberTheorySymbols in
theorem jacobi_chain_odd {m:ℕ} (c7:m % 2=1)
    {δ q:ℕ} (b5:q % 4=1) (a9:q % 2=1)
    (k4:(δ=1∧m % 4=1)∨(δ=2∧m % 8=3))
    (c5:(m:ℤ)∣(δ:ℤ)*q+1) :
    J((-(m:ℤ)) | q)=1:=by
  have c9:Odd m:=Qm.mpr c7
  have g0:Odd q:=Qm.mpr a9
  have h1:J((-(m:ℤ)) | q)=J((-1:ℤ) | q)*J(((m:ℕ):ℤ) | q):=by grind [jacobiSym.mul_left]
  have h2:J((-1:ℤ) | q)=1:=by
    rw [Ql g0,ZMod.χ₄_nat_eq_if_mod_four]
    omega
  have h3:J(((m:ℕ):ℤ) | q)=J(((q:ℕ):ℤ) | m) :=
    (Qf b5 c9).symm
  have al:Int.gcd ((δ:ℕ):ℤ) m=1:=by aesop
  have h4:J(((δ:ℕ):ℤ) | m)*J(((q:ℕ):ℤ) | m)=J((-1:ℤ) | m):=by
    rw [← jacobiSym.mul_left]
    refine Q3 ?_
    have m0:(((δ:ℕ):ℤ)*((q:ℕ):ℤ)) ≡ (-1:ℤ) [ZMOD (m:ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show (((δ:ℕ):ℤ)*((q:ℕ):ℤ))-(-1)=(δ:ℤ)*q+1 by ring]
        exact c5))
    exact m0
  have hsq:=X2 al
  have h5 : J(((q:ℕ):ℤ) | m)
      = J(((δ:ℕ):ℤ) | m)*J((-1:ℤ) | m):=by
    calc J(((q:ℕ):ℤ) | m)
        = J(((δ:ℕ):ℤ) | m)^2*J(((q:ℕ):ℤ) | m):=by rw [hsq,one_mul]
      _ = J(((δ:ℕ):ℤ) | m)
          * (J(((δ:ℕ):ℤ) | m)*J(((q:ℕ):ℤ) | m)):=by ring
      _ = J(((δ:ℕ):ℤ) | m)*J((-1:ℤ) | m):=by rw [h4]
  rcases k4 with ⟨h6,j0⟩ | ⟨h6,tn⟩ <;> subst h6
  · have e1:J(((1:ℕ):ℤ) | m)=1:=by
      norm_num [QS]
    have e2:J((-1:ℤ) | m)=1:=by
      rw [Ql c9,ZMod.χ₄_nat_eq_if_mod_four]
      simp [c7,j0]
    rw [h1,h2,h3,h5,e1,e2]
    norm_num
  · have j0:m % 4=3:=by omega
    have e1:J(((2:ℕ):ℤ) | m) = -1:=by
      rw [show ((2:ℕ):ℤ)=(2:ℤ) by norm_num,
        QH c9,ZMod.χ₈_nat_eq_if_mod_eight]
      omega
    have e2:J((-1:ℤ) | m) = -1:=by
      rw [Ql c9,ZMod.χ₄_nat_eq_if_mod_four]
      omega
    rw [h1,h2,h3,h5,e1,e2]
    norm_num
open scoped NumberTheorySymbols in
theorem jacobi_chain_even {m₀:ℕ} (t7:m₀ % 2=1)
    {q:ℕ} (a9:q % 2=1) (b5:q % 4=1)
    (k1:(m₀ % 4=1∧q % 8=1)∨(m₀ % 4=3∧q % 8=5))
    (c5:(m₀:ℤ)∣(q:ℤ)+1) :
    J((-((2*m₀:ℕ):ℤ)) | q)=1:=by
  have c9:Odd m₀:=Qm.mpr t7
  have g0:Odd q:=Qm.mpr a9
  have h1:J((-((2*m₀:ℕ):ℤ)) | q)
      = J((-1:ℤ) | q)*(J((2:ℤ) | q)*J(((m₀:ℕ):ℤ) | q)):=by
    rw [← jacobiSym.mul_left,← jacobiSym.mul_left]
    congr 1
    push_cast
    ring
  have h2:J((-1:ℤ) | q)=1:=by
    rw [Ql g0,ZMod.χ₄_nat_eq_if_mod_four]
    omega
  have h3:J(((m₀:ℕ):ℤ) | q)=J(((q:ℕ):ℤ) | m₀) :=
    (Qf b5 c9).symm
  have h4:J(((q:ℕ):ℤ) | m₀)=J((-1:ℤ) | m₀):=by
    refine Q3 ?_
    have m0:(((q:ℕ):ℤ)) ≡ (-1:ℤ) [ZMOD (m₀:ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show (((q:ℕ):ℤ))-(-1)=(q:ℤ)+1 by ring]
        exact c5))
    exact m0
  rcases k1 with ⟨j0,i0⟩ | ⟨j0,i0⟩
  · have e1:J((2:ℤ) | q)=1:=by
      rw [QH g0,ZMod.χ₈_nat_eq_if_mod_eight]
      simp [a9,i0]
    have e2:J((-1:ℤ) | m₀)=1:=by
      rw [Ql c9,ZMod.χ₄_nat_eq_if_mod_four]
      simp [t7,j0]
    rw [h1,h2,h3,h4,e1,e2]
    norm_num
  · have e1:J((2:ℤ) | q) = -1:=by
      rw [QH g0,ZMod.χ₈_nat_eq_if_mod_eight]
      simp [a9,i0]
    have e2:J((-1:ℤ) | m₀) = -1:=by
      rw [Ql c9,ZMod.χ₄_nat_eq_if_mod_four]
      simp [t7,j0]
    rw [h1,h2,h3,h4,e1,e2]
    norm_num
theorem exists_b_h' {m q:ℕ} [Fact q.Prime] (a9:q % 2=1)
    {δ:ℕ} (hδ:δ=1∨δ=2) (tc:δ=2 → m % 2=1)
    (hsq:IsSquare (-((m:ℕ):ZMod q))) :
    ∃ b h':ℤ,((δ:ℤ)*q)*h'=b^2+(m:ℤ):=by
  obtain ⟨r,hr⟩:=hsq
  have cu:(q:ℤ)∣((r.val:ℤ))^2+m:=by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
    push_cast at hr ⊢
    rw [ZMod.natCast_rightInverse r]
    grind
  rcases hδ with h1 | h1 <;> subst h1
  · obtain ⟨h',ca⟩:=cu
    refine ⟨(r.val:ℤ),h',?_⟩
    push_cast
    linarith [ca]
  · have c7  := tc  rfl
    set b:ℤ:=if 2∣(r.val:ℤ) then (r.val:ℤ)+q else (r.val:ℤ) with hb
    have iy:(q:ℤ)∣b^2+m:=by
      rw [hb]
      split_ifs with h
      · have t8:((r.val:ℤ)+q)^2+m
            = ((r.val:ℤ)^2+m)+(q:ℤ)*(2*r.val+q):=by ring
        rw [t8]
        exact dvd_add cu (Dvd.intro _ rfl)
      · exact cu
    have r5:(2:ℤ)∣b^2+m:=by
      obtain ⟨k,hk⟩:∃ k,b=2*k+1:=⟨(b-1)/2,by omega⟩
      obtain ⟨j,hj⟩:∃ j,(m:ℤ)=2*j+1:=⟨((m:ℤ)-1)/2,by omega⟩
      exact ⟨2*k^2+2*k+j+1,by rw [hk,hj]; ring⟩
    have a1:IsCoprime (2:ℤ) (q:ℤ):=by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hc:Nat.Coprime 2 q :=
        (Qh Qn).mpr (by omega)
      simpa [Int.gcd] using hc
    obtain ⟨h',ca⟩:=a1.mul_dvd r5 iy
    refine ⟨b,h',?_⟩
    push_cast
    linarith [ca]
theorem exists_ankeny_data {m:ℕ} (hm:0 < m)
    (b4:m % 8=1∨m % 8=2∨m % 8=3∨m % 8=5∨m % 8=6) :
    ∃ (q:ℕ) (δ c b h' t:ℤ),
      q.Prime∧q % 4=1∧(δ=1∨δ=2)∧c=δ*q ∧
      c*h'=b^2+(m:ℤ)∧((m:ℤ)∣c*t^2+1) ∧
      IsCoprime c (m:ℤ) ∧
      (∀ p:ℕ,p.Prime → p∣m → p ≠ 2 → IsSquare ((-c:ℤ):ZMod p)):=by
  by_cases y5:m % 2=1
  ·
    set δN:ℕ:=if m % 8=3 then 2 else 1 with hδN
    have o0:δN=1∨δN=2:=by grind
    obtain ⟨q,f9,j4,i0,c5⟩ :=
      exists_prime_delta m hm (by omega) δN o0 1 (Or.inl rfl) m
    haveI:Fact q.Prime:=⟨f9⟩
    have b5:q % 4=1:=by omega
    have a9:q % 2=1:=by omega
    have k4:(δN=1∧m % 4=1)∨(δN=2∧m % 8=3):=by grind
    have hJ:=jacobi_chain_odd y5 b5 a9 k4 c5
    have hsq:IsSquare (-((m:ℕ):ZMod q)):=by
      have hs:=ZMod.isSquare_of_jacobiSym_eq_one hJ
      push_cast at hs
      omega
    obtain ⟨b,h',b0⟩:=exists_b_h' a9 o0 (λ _ ↦ y5) hsq
    have s7:Nat.Coprime q m:=by
      have g7:(Nat.gcd q m:ℤ)∣(δN:ℤ)*q+1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Q1 q m)) c5
      have j2:(Nat.gcd q m:ℤ)∣(δN:ℤ)*q :=
        Ze (Int.natCast_dvd_natCast.mpr (ZQ q m)) _
      have cm:(Nat.gcd q m:ℤ)∣1:=by
        have b3:=dvd_sub g7 j2
        grind
      have ei:(Nat.gcd q m:ℤ)=1 :=
        Z7 (by positivity) cm
      omega
    have al:Nat.Coprime δN m:=by
      rcases o0 with h1 | h1 <;> rw [h1]
      · exact Wr m
      · exact (Qh Qn).mpr (by omega)
    have d2:IsCoprime ((δN:ℤ)*q) ((m:ℕ):ℤ):=by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have a6:((δN:ℤ)*q)=(((δN*q:ℕ)):ℤ):=by push_cast; ring
      rw [a6,Int.gcd_natCast_natCast]
      exact Ws al s7
    refine ⟨q,(δN:ℤ),(δN:ℤ)*q,b,h',1,f9,b5,?_,rfl,b0,?_,d2,?_⟩
    · omega
    · grind
    · intro p b6 i8 a7
      have c3:((p:ℕ):ℤ)∣(δN:ℤ)*q+1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr i8) c5
      have h0:(((δN:ℤ)*q+1:ℤ):ZMod p)=0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr c3
      refine ⟨1,?_⟩
      push_cast at h0 ⊢
      linear_combination -h0
  ·
    have bn:(m/2) % 2=1:=by omega
    have bm:0 < m/2:=by omega
    have c7:m=2*(m/2):=by omega
    set r:ℕ:=if m % 8=2 then 1 else 5 with wz
    have mn:r=1∨r=5:=by grind
    obtain ⟨q,f9,j4,i0,c5⟩ :=
      exists_prime_delta (m/2) bm (by omega) 1 (Or.inl rfl) r mn m
    haveI:Fact q.Prime:=⟨f9⟩
    have b5:q % 4=1:=by omega
    have a9:q % 2=1:=by omega
    have o4:((m/2:ℕ):ℤ)∣(q:ℤ)+1:=by grind
    have k1:((m/2) % 4=1∧q % 8=1)∨((m/2) % 4=3∧q % 8=5):=by grind
    have hJ:=jacobi_chain_even bn a9 b5 k1 o4
    have vw:jacobiSym (-(m:ℤ)) q=1:=by grind
    have hsq:IsSquare (-((m:ℕ):ZMod q)):=by
      have hs:=ZMod.isSquare_of_jacobiSym_eq_one vw
      push_cast at hs
      omega
    obtain ⟨b,h',b0⟩ :=
      exists_b_h' a9 (Or.inl rfl) (λ h ↦ absurd h (by norm_num)) hsq
    have gb:(m:ℤ)∣(q:ℤ)+1:=by
      have dj:(2:ℤ)∣(q:ℤ)+1:=by omega
      have gu:IsCoprime (2:ℤ) ((m/2:ℕ):ℤ):=by
        rw [Int.isCoprime_iff_gcd_eq_one,
          show (2:ℤ)=((2:ℕ):ℤ) by norm_num,Int.gcd_natCast_natCast]
        exact (Qh Qn).mpr (by omega)
      have b2:=gu.mul_dvd dj o4
      grind
    have s7:Nat.Coprime q m:=by
      have g7:(Nat.gcd q m:ℤ)∣(q:ℤ)+1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Q1 q m)) gb
      have j2:(Nat.gcd q m:ℤ)∣(q:ℤ) :=
        Int.natCast_dvd_natCast.mpr (ZQ q m)
      have cm:(Nat.gcd q m:ℤ)∣1:=by
        have b3:=dvd_sub g7 j2
        grind
      have ei:(Nat.gcd q m:ℤ)=1 :=
        Z7 (by positivity) cm
      omega
    have d2:IsCoprime ((1:ℤ)*q) ((m:ℕ):ℤ):=by grind [Int.isCoprime_iff_gcd_eq_one,one_mul,Int.gcd_natCast_natCast]
    refine ⟨q,1,(1:ℤ)*q,b,h',1,f9,b5,Or.inl rfl,rfl,?_,?_,d2,?_⟩
    · omega
    · grind
    · intro p b6 i8 a7
      have ms:p∣m/2:=by
        rcases (ZK b6).mp (c7 ▸ i8) with h | h
        · exact absurd ((Qk b6 Qn).mp h) a7
        · exact h
      have c3:((p:ℕ):ℤ)∣(q:ℤ)+1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr ms) o4
      have h0:(((q:ℤ)+1:ℤ):ZMod p)=0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr c3
      refine ⟨1,?_⟩
      push_cast at h0 ⊢
      linear_combination -h0
private def MinkowskiPoint:Prop :=
  ∀ m c b h' t:ℤ,0 < m → 0 < c → c*h'=b^2+m →
    ∃ x y z:ℤ,¬(x=0∧y=0∧z=0)∧formQ m c b h' t x y z < 2*m
theorem isSum3Sq_of_minkowskiPoint (W3:MinkowskiPoint) :
    ∀ n:ℕ,0 < n → (∀ a b:ℕ,n ≠ 4^a*(8*b+7)) →
      ThreeSquares.IsSum3Sq (n:ℤ):=by
  refine ThreeSquares.isSum3Sq_of_core ?_
  intro m d7 b4
  have hm:0 < m:=Qe (by rintro rfl; omega)
  obtain ⟨q,δ,c,b,h',t,f9,b5,hδ,cn,b0,k9,d2,dh⟩ :=
    exists_ankeny_data hm b4
  have hc:0 < c:=by grind
  obtain ⟨x,y,z,a4,b7⟩ :=
    W3 ((m:ℕ):ℤ) c b h' t (by exact_mod_cast hm) hc b0
  exact core_of_minkowski_point hm d7 f9 b5 hδ cn b0 k9 d2 dh a4 b7
end Ankeny
open Matrix
namespace Ankeny
lemma gamma_five_half:Real.Gamma ((3:ℝ)/2+1)=3/4*Real.sqrt Real.pi:=by
  rw [Real.Gamma_add_one (by norm_num),show ((3:ℝ)/2)=1/2+1 by norm_num,
    Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq]
  ring
lemma sqrt_pi_pos:0 < Real.sqrt Real.pi :=
  Qp.mpr Real.pi_pos
lemma volume_const_gt {m:ℝ} (hm:0 < m) :
    8 * (m*Real.sqrt m)
      < Real.sqrt (2*m)^3
        * (Real.sqrt Real.pi^3/Real.Gamma ((3:ℝ)/2+1)):=by
  have oi:0 < Real.sqrt m:=Qp.mpr hm
  have v1:0 < Real.sqrt 2:=Qp.mpr (by norm_num)
  have hsπ:=sqrt_pi_pos
  have di:Real.sqrt (2*m)=Real.sqrt 2*Real.sqrt m :=
    QP (by norm_num) m
  have tg:Real.sqrt m*Real.sqrt m=m:=Qo hm.le
  have x7:Real.sqrt 2*Real.sqrt 2=2:=Qo (by norm_num)
  have qz:Real.sqrt Real.pi*Real.sqrt Real.pi=Real.pi :=
    Qo Real.pi_pos.le
  have ra:(3:ℝ) < Real.pi:=X4
  have mg:(1:ℝ) < Real.sqrt 2:=by nlinarith
  have nj:Real.sqrt Real.pi^3/(3/4*Real.sqrt Real.pi)
      = 4/3*Real.pi:=by
    rw [div_eq_iff (by positivity)]
    linear_combination Real.sqrt Real.pi*qz
  have s4:(Real.sqrt 2*Real.sqrt m)^3
      = 2*Real.sqrt 2*(m*Real.sqrt m):=by
    linear_combination (Real.sqrt 2*Real.sqrt m^3)*x7
      + (2*Real.sqrt 2*Real.sqrt m)*tg
  rw [gamma_five_half,di,nj,s4,
    show 2*Real.sqrt 2*(m*Real.sqrt m)*(4/3*Real.pi)
      = 2*Real.sqrt 2*(4/3*Real.pi)*(m*Real.sqrt m) by ring]
  refine mul_lt_mul_of_pos_right ?_ (mul_pos hm oi)
  nlinarith [ra,mg,v1]
private noncomputable def matM (m c b t:ℝ):Matrix (Fin 3) (Fin 3) ℝ :=
  !![t * c,t*b,m;
     Real.sqrt c,b/Real.sqrt c,0;
     0,Real.sqrt (m/c),0]
lemma matM_entries (m c b t:ℝ) (w:Fin 3 → ℝ) :
    (matM m c b t).mulVec w 0=t*c*w 0+t*b*w 1+m*w 2
    ∧ (matM m c b t).mulVec w 1
        = Real.sqrt c*w 0+b/Real.sqrt c*w 1
    ∧ (matM m c b t).mulVec w 2=Real.sqrt (m/c)*w 1:=by
  refine ⟨?_,?_,?_⟩ <;>
    simp [matM,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
lemma matM_det {m c b t:ℝ} (hc:0 < c) :
    (matM m c b t).det=m*Real.sqrt m:=by
  have h1:Real.sqrt c*Real.sqrt (m/c)=Real.sqrt m:=by
    rw [← QP hc.le,mul_div_cancel₀ _ hc.ne']
  rw [matM,Xh]
  simp only [Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.head_cons,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_fin_const,
    Matrix.cons_val_fin_one,Matrix.of_apply]
  linear_combination m*h1
lemma matM_normsq {m c b h' t:ℝ} (hm:0 < m) (hc:0 < c)
    (b0:c*h'=b^2+m) (w:Fin 3 → ℝ) :
    ((matM m c b t).mulVec w 0)^2+((matM m c b t).mulVec w 1)^2
      + ((matM m c b t).mulVec w 2)^2
      = (t*(c*w 0+b*w 1)+m*w 2)^2
        + (c*w 0^2+2*b*w 0*w 1+h'*w 1^2):=by
  obtain ⟨e0,e1,e2⟩:=matM_entries m c b t w
  rw [e0,e1,e2]
  set sc:ℝ:=Real.sqrt c with rt
  set u:ℝ:=Real.sqrt (m/c) with fe
  have iu:sc*sc=c:=Qo hc.le
  have hu:u*u*c=m:=by
    rw [fe,Qo (by positivity)]
    grind
  have vd:b/sc=b*sc/c:=by grind
  rw [vd]
  field_simp
  ring_nf
  linear_combination (w 1^2*c)*hu+((c*w 0+b*w 1)^2)*iu
    + (-(c*w 1^2))*b0
open MeasureTheory in
theorem exists_int_point {m c b h' t:ℝ} (hm:0 < m) (hc:0 < c)
    (b0:c*h'=b^2+m) :
    ∃ n : Fin 3 → ℤ,¬(n 0=0∧n 1=0∧n 2=0) ∧
      (t * (c * (n 0:ℝ)+b*(n 1:ℝ))+m*(n 2:ℝ))^2
        + (c * (n 0:ℝ)^2+2*b*(n 0:ℝ)*(n 1:ℝ)
            + h'*(n 1:ℝ)^2) < 2*m:=by
  classical
  have t2:0 < Real.sqrt m:=Qp.mpr hm
  have di:(0:ℝ) < 2*m:=by linarith
  have v2:(0:ℝ) < Real.sqrt (2*m):=Qp.mpr di
  have d8:LinearMap.det (Matrix.toLin' (matM m c b t))=m*Real.sqrt m:=by
    rw [LinearMap.det_toLin']
    exact matM_det hc
  have f5:(0:ℝ) < m*Real.sqrt m:=mul_pos hm t2
  have ck:LinearMap.det (Matrix.toLin' (matM m c b t)) ≠ 0:=by grind
  have n5:{v:Fin      3 → ℝ | v 0^2+v 1^2+v 2^2 < 2*m}
      = (WithLp.toLp 2:(Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
          Metric.ball 0 (Real.sqrt (2*m)):=by
    ext v
    simp only [Set.mem_setOf_eq,Set.mem_preimage,Metric.mem_ball,dist_zero_right]
    rw [ZX]
    have z3:∀ i:Fin 3,
        ‖(WithLp.toLp 2 v:EuclideanSpace ℝ (Fin 3)) i‖ = |v i|:=fun i => rfl
    simp only [z3,Fin.sum_univ_three,sq_abs]
    rw [Wc (by positivity)]
  have au:volume {v:Fin 3 → ℝ | v 0^2+v 1^2+v 2^2 < 2*m}
      = volume (Metric.ball (0:EuclideanSpace ℝ (Fin 3)) (Real.sqrt (2*m))):=by
    rw [n5]
    exact (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      measurableSet_ball.nullMeasurableSet
  have y0:Convex ℝ {v:Fin 3 → ℝ | v 0^2+v 1^2+v 2^2 < 2*m}:=by
    rw [n5]
    exact Zj
      (f:=(WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap)
      (Wm 0 _)
  set S:Set (Fin 3 → ℝ) :=
    ⇑(Matrix.toLin' (matM m c b t)) ⁻¹'
      {v:Fin 3 → ℝ | v 0^2+v 1^2+v 2^2 < 2*m} with x0
  have r3:Convex ℝ S :=
    Zj y0 (Matrix.toLin' (matM m c b t))
  have r2:∀ x∈S,-x∈S:=by simp_all [map_neg]
  have w9:volume    S
      = ENNReal.ofReal ((m*Real.sqrt m)⁻¹)
        * volume (Metric.ball (0:EuclideanSpace ℝ (Fin 3)) (Real.sqrt (2*m))):=by
    rw [x0,Measure.addHaar_preimage_linearMap volume ck,d8,
      au,Xq (W7.mpr f5)]
  have gk:=ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) volume
  have fd:volume    (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3)))=1:=by
    rw [ZSpan.volume_fundamentalDomain]
    have t4:(Matrix.of ⇑(Pi.basisFun ℝ (Fin 3)))
        = (1:Matrix (Fin 3) (Fin 3) ℝ):=by
      ext i j
      simp [Pi.basisFun_apply,Pi.single_apply,Matrix.one_apply,eq_comm]
    rw [t4,Matrix.det_one]
    simp
  have u1:volume       (Metric.ball (0:EuclideanSpace ℝ (Fin 3))
        (Real.sqrt (2*m)))
      = ENNReal.ofReal (Real.sqrt (2*m)^3
          * (Real.sqrt Real.pi^3/Real.Gamma ((3:ℝ)/2+1))):=by
    rw [XI]
    rw [← ENNReal.ofReal_pow v2.le,← ENNReal.ofReal_mul (by positivity)]
    norm_num [WJ]
  have gh:volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3)))
      * 2^Module.finrank ℝ (Fin 3 → ℝ) < volume S:=by
    rw [fd,one_mul,w9,u1,← ENNReal.ofReal_mul (by positivity)]
    have fq:Module.finrank ℝ (Fin 3 → ℝ)=3:=by
      simp
    rw [fq,show ((2:ENNReal)^3)=ENNReal.ofReal 8 by
      rw [show (8:ℝ)=2^3 by norm_num,ENNReal.ofReal_pow (by norm_num)]
      norm_num]
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have a77:=volume_const_gt hm
    rw [lt_inv_mul_iff₀ f5]
    linarith
  haveI:Countable
      ↥(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3)))).toAddSubgroup :=
    (inferInstance :
      Countable ↥(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3)))))
  obtain ⟨x,p3,io⟩ :=
    QF
      gk r2 r3 gh
  have fc:(x:Fin 3 → ℝ)
      ∈ Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3))):=by
    have:=x.2
    rwa [Submodule.mem_toAddSubgroup] at this
  obtain ⟨n,hn⟩:=(Xc ℤ).mp fc
  have j6:∀ j,(x:Fin 3 → ℝ) j=(n j:ℝ):=by
    intro j
    rw [← hn]
    simp [Pi.single_apply]
  refine ⟨n,?_,?_⟩
  · rintro ⟨h0,h1,h2⟩
    apply p3
    have no:(x:Fin 3 → ℝ)=0:=by
      funext j
      rw [j6 j]
      fin_cases j <;> simp [h0,h1,h2]
    exact (ZeroMemClass.coe_eq_zero).mp no
  · have o1:=io
    rw [x0,Set.mem_preimage,Matrix.toLin'_apply,Set.mem_setOf_eq] at o1
    rw [matM_normsq hm hc b0] at o1
    rw [j6 0,j6 1,j6 2] at o1
    exact o1
theorem minkowskiPoint_holds:MinkowskiPoint:=by
  intro m c b h' t hm hc b0
  have ee:(0:ℝ) < (m:ℝ):=by exact_mod_cast hm
  have uz:(0:ℝ) < (c:ℝ):=by exact_mod_cast hc
  have np:(c:ℝ)*(h':ℝ)=(b:ℝ)^2+(m:ℝ):=by exact_mod_cast b0
  obtain ⟨n,t0,my⟩:=exists_int_point (t:=(t:ℝ)) ee uz np
  refine ⟨n 0,n 1,n 2,t0,?_⟩
  have a6:((formQ m c b h' t (n 0) (n 1) (n 2):ℤ):ℝ)
      < (((2:ℤ)*m:ℤ):ℝ):=by
    unfold formQ formR formPsi
    push_cast
    ring_nf
    ring_nf at my
    linarith
  exact_mod_cast a6
theorem sum_three_squares (n:ℕ) (hn:0 < n)
    (g5:∀ a b:ℕ,n ≠ 4^a*(8*b+7)) :
    ∃ x y z:ℤ,x^2+y^2+z^2=(n:ℤ) :=
  isSum3Sq_of_minkowskiPoint minkowskiPoint_holds n hn g5
end Ankeny
theorem natural940 (n:ℕ) (h:∀ a b:ℕ,n ≠ 4^a*(8*b+7)) :
    ∃ x y z:ℕ,n=x^2+y^2+z^2:=by
  rcases Xt n with rfl | hn
  · exact ⟨0,0,0,by decide⟩
  obtain ⟨x,y,z,he⟩:=Ankeny.sum_three_squares n hn h
  refine ⟨x.natAbs,y.natAbs,z.natAbs,?_⟩
  zify [Int.natCast_natAbs,sq_abs]
  exact he.symm
end FiveAdicLegendre
section LowerBlock
section ModQuaternionLift
open Finset BigOperators
namespace E940.QuaternionLift
structure HQ where
  a:ℤ
  b:ℤ
  c:ℤ
  d:ℤ
  par:(a-b) % 2=0∧(a-c) % 2=0∧(a-d) % 2=0
namespace HQ
lemma ext {p q:HQ} (ha:p.a=q.a) (hb:p.b=q.b) (hc:p.c=q.c) (hd:p.d=q.d) :
    p=q:=by
  cases p; cases q; dsimp at ha hb hc hd; subst ha hb hc hd; rfl
instance:DecidableEq HQ:=fun p q =>
  if h:p.a=q.a∧p.b=q.b∧p.c=q.c∧p.d=q.d then
    isTrue (HQ.ext h.1 h.2.1 h.2.2.1 h.2.2.2)
  else
    isFalse λ a0 ↦ h ⟨congrArg HQ.a a0,congrArg HQ.b a0,congrArg HQ.c a0,congrArg HQ.d a0⟩
lemma mul_par_aux (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂:ℤ)
    (h₁:(a₁-b₁) % 2=0∧(a₁-c₁) % 2=0∧(a₁-d₁) % 2=0)
    (h₂:(a₂-b₂) % 2=0∧(a₂-c₂) % 2=0∧(a₂-d₂) % 2=0) :
    let x:=(a₁*a₂-b₁*b₂-c₁*c₂-d₁*d₂)/2
    let y:=(a₁*b₂+b₁*a₂+c₁*d₂-d₁*c₂)/2
    let z:=(a₁*c₂-b₁*d₂+c₁*a₂+d₁*b₂)/2
    let w:=(a₁*d₂+b₁*c₂-c₁*b₂+d₁*a₂)/2
    2*x=a₁*a₂-b₁*b₂-c₁*c₂-d₁*d₂ ∧
    2*y=a₁*b₂+b₁*a₂+c₁*d₂-d₁*c₂ ∧
    2*z=a₁*c₂-b₁*d₂+c₁*a₂+d₁*b₂ ∧
    2*w=a₁*d₂+b₁*c₂-c₁*b₂+d₁*a₂ ∧
    (x-y) % 2=0∧(x-z) % 2=0∧(x-w) % 2=0:=by
  set r₁:=(b₁-a₁)/2
  set r₂:=(c₁-a₁)/2
  set r₃:=(d₁-a₁)/2
  set s₁:=(b₂-a₂)/2
  set s₂:=(c₂-a₂)/2
  set s₃:=(d₂-a₂)/2
  have el:b₁=a₁+2*r₁:=by omega
  have pq:c₁=a₁+2*r₂:=by omega
  have q8:d₁=a₁+2*r₃:=by omega
  have ek:b₂=a₂+2*s₁:=by omega
  have po:c₂=a₂+2*s₂:=by omega
  have g6:d₂=a₂+2*s₃:=by omega
  have e1:a₁*a₂-b₁*b₂-c₁*c₂-d₁*d₂ =
      2*(-(a₁*a₂)-a₁*(s₁+s₂+s₃)-a₂*(r₁+r₂+r₃)-2*(r₁*s₁+r₂*s₂+r₃*s₃)):=by
    rw [el,pq,q8,ek,po,g6]; ring
  have e2:a₁*b₂+b₁*a₂+c₁*d₂-d₁*c₂ =
      2*(a₁*a₂+a₁*(s₁+s₃-s₂)+a₂*(r₁+r₂-r₃)+2*(r₂*s₃-r₃*s₂)):=by
    rw [el,pq,q8,ek,po,g6]; ring
  have e3:a₁*c₂-b₁*d₂+c₁*a₂+d₁*b₂ =
      2*(a₁*a₂+a₁*(s₂+s₁-s₃)+a₂*(r₂+r₃-r₁)+2*(r₃*s₁-r₁*s₃)):=by
    rw [el,pq,q8,ek,po,g6]; ring
  have e4:a₁*d₂+b₁*c₂-c₁*b₂+d₁*a₂ =
      2*(a₁*a₂+a₁*(s₃+s₂-s₁)+a₂*(r₃+r₁-r₂)+2*(r₁*s₂-r₂*s₁)):=by
    rw [el,pq,q8,ek,po,g6]; ring
  dsimp only
  rw [e1,e2,e3,e4]
  refine ⟨by omega,by omega,by omega,by omega,?_,?_,?_⟩
  · rw [QJ _ (by decide),QJ _ (by decide)]
    have b3:-(a₁*a₂)-a₁*(s₁+s₂+s₃)-a₂*(r₁+r₂+r₃)-2*(r₁*s₁+r₂*s₂+r₃*s₃) -
        (a₁*a₂+a₁*(s₁+s₃-s₂)+a₂*(r₁+r₂-r₃)+2*(r₂*s₃-r₃*s₂)) =
        2*(-(a₁*a₂)-a₁*(s₁+s₃)-a₂*(r₁+r₂)-(r₁*s₁+r₂*s₂+r₃*s₃+r₂*s₃-r₃*s₂)):=by ring
    rw [b3]; omega
  · rw [QJ _ (by decide),QJ _ (by decide)]
    have b3:-(a₁*a₂)-a₁*(s₁+s₂+s₃)-a₂*(r₁+r₂+r₃)-2*(r₁*s₁+r₂*s₂+r₃*s₃) -
        (a₁*a₂+a₁*(s₂+s₁-s₃)+a₂*(r₂+r₃-r₁)+2*(r₃*s₁-r₁*s₃)) =
        2*(-(a₁*a₂)-a₁*(s₁+s₂)-a₂*(r₂+r₃)-(r₁*s₁+r₂*s₂+r₃*s₃+r₃*s₁-r₁*s₃)):=by ring
    rw [b3]; omega
  · rw [QJ _ (by decide),QJ _ (by decide)]
    have b3:-(a₁*a₂)-a₁*(s₁+s₂+s₃)-a₂*(r₁+r₂+r₃)-2*(r₁*s₁+r₂*s₂+r₃*s₃) -
        (a₁*a₂+a₁*(s₃+s₂-s₁)+a₂*(r₃+r₁-r₂)+2*(r₁*s₂-r₂*s₁)) =
        2*(-(a₁*a₂)-a₁*(s₂+s₃)-a₂*(r₁+r₃)-(r₁*s₁+r₂*s₂+r₃*s₃+r₁*s₂-r₂*s₁)):=by ring
    rw [b3]; omega
def zero:HQ:=⟨0,0,0,0,by omega⟩
def one:HQ:=⟨2,0,0,0,by omega⟩
def neg (q:HQ):HQ:=⟨-q.a,-q.b,-q.c,-q.d,by have:=q.par; omega⟩
def add (p q:HQ):HQ:=⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d,by have:=p.par; have:=q.par; omega⟩
def sub (p q:HQ):HQ:=⟨p.a-q.a,p.b-q.b,p.c-q.c,p.d-q.d,by have:=p.par; have:=q.par; omega⟩
def mul (p q:HQ):HQ :=
  ⟨(p.a*q.a-p.b*q.b-p.c*q.c-p.d*q.d)/2,
   (p.a*q.b+p.b*q.a+p.c*q.d-p.d*q.c)/2,
   (p.a*q.c-p.b*q.d+p.c*q.a+p.d*q.b)/2,
   (p.a*q.d+p.b*q.c-p.c*q.b+p.d*q.a)/2,
   let h:=mul_par_aux p.a p.b p.c p.d q.a q.b q.c q.d p.par q.par
   ⟨h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩⟩
def conj (q:HQ):HQ:=⟨q.a,-q.b,-q.c,-q.d,by have:=q.par; omega⟩
def ofInt (n:ℤ):HQ:=⟨2*n,0,0,0,by omega⟩
def ofVec (x y z:ℤ):HQ:=⟨0,2*x,2*y,2*z,by omega⟩
instance:Zero HQ:=⟨zero⟩
instance:One HQ:=⟨one⟩
instance:Neg HQ:=⟨neg⟩
instance:Add HQ:=⟨add⟩
instance:Sub HQ:=⟨sub⟩
instance:Mul HQ:=⟨mul⟩
@[simp] lemma zero_a:(0:HQ).a=0:=rfl
@[simp] lemma zero_b:(0:HQ).b=0:=rfl
@[simp] lemma zero_c:(0:HQ).c=0:=rfl
@[simp] lemma zero_d:(0:HQ).d=0:=rfl
@[simp] lemma one_a:(1:HQ).a=2:=rfl
@[simp] lemma one_b:(1:HQ).b=0:=rfl
@[simp] lemma one_c:(1:HQ).c=0:=rfl
@[simp] lemma one_d:(1:HQ).d=0:=rfl
@[simp] lemma add_a (p q:HQ):(p+q).a=p.a+q.a:=rfl
@[simp] lemma add_b (p q:HQ):(p+q).b=p.b+q.b:=rfl
@[simp] lemma add_c (p q:HQ):(p+q).c=p.c+q.c:=rfl
@[simp] lemma add_d (p q:HQ):(p+q).d=p.d+q.d:=rfl
@[simp] lemma sub_a (p q:HQ):(p-q).a=p.a-q.a:=rfl
@[simp] lemma sub_b (p q:HQ):(p-q).b=p.b-q.b:=rfl
@[simp] lemma sub_c (p q:HQ):(p-q).c=p.c-q.c:=rfl
@[simp] lemma sub_d (p q:HQ):(p-q).d=p.d-q.d:=rfl
@[simp] lemma neg_a (q:HQ):(-q).a = -q.a:=rfl
@[simp] lemma neg_b (q:HQ):(-q).b = -q.b:=rfl
@[simp] lemma neg_c (q:HQ):(-q).c = -q.c:=rfl
@[simp] lemma neg_d (q:HQ):(-q).d = -q.d:=rfl
@[simp] lemma conj_a (q:HQ):(conj q).a=q.a:=rfl
@[simp] lemma conj_b (q:HQ):(conj q).b = -q.b:=rfl
@[simp] lemma conj_c (q:HQ):(conj q).c = -q.c:=rfl
@[simp] lemma conj_d (q:HQ):(conj q).d = -q.d:=rfl
@[simp] lemma ofInt_a (n:ℤ):(ofInt n).a=2*n:=rfl
@[simp] lemma ofInt_b (n:ℤ):(ofInt n).b=0:=rfl
@[simp] lemma ofInt_c (n:ℤ):(ofInt n).c=0:=rfl
@[simp] lemma ofInt_d (n:ℤ):(ofInt n).d=0:=rfl
lemma two_mul_a (p q:HQ):2*(p*q).a=p.a*q.a-p.b*q.b-p.c*q.c-p.d*q.d :=
  (mul_par_aux p.a p.b p.c p.d q.a q.b q.c q.d p.par q.par).1
lemma two_mul_b (p q:HQ):2*(p*q).b=p.a*q.b+p.b*q.a+p.c*q.d-p.d*q.c :=
  (mul_par_aux p.a p.b p.c p.d q.a q.b q.c q.d p.par q.par).2.1
lemma two_mul_c (p q:HQ):2*(p*q).c=p.a*q.c-p.b*q.d+p.c*q.a+p.d*q.b :=
  (mul_par_aux p.a p.b p.c p.d q.a q.b q.c q.d p.par q.par).2.2.1
lemma two_mul_d (p q:HQ):2*(p*q).d=p.a*q.d+p.b*q.c-p.c*q.b+p.d*q.a :=
  (mul_par_aux p.a p.b p.c p.d q.a q.b q.c q.d p.par q.par).2.2.2.1
lemma mul_assoc' (p q r:HQ):(p*q)*r=p*(q*r):=by
  apply HQ.ext
  · linarith [show 4*((p*q)*r).a=4*(p*(q*r)).a by
      linear_combination 2*(two_mul_a (p*q) r)-2*(two_mul_a p (q*r))
        + r.a*two_mul_a p q-r.b*two_mul_b p q-r.c*two_mul_c p q-r.d*two_mul_d p q
        - p.a*two_mul_a q r+p.b*two_mul_b q r+p.c*two_mul_c q r+p.d*two_mul_d q r]
  · linarith [show 4*((p*q)*r).b=4*(p*(q*r)).b by
      linear_combination 2*(two_mul_b (p*q) r)-2*(two_mul_b p (q*r))
        + r.b*two_mul_a p q+r.a*two_mul_b p q+r.d*two_mul_c p q-r.c*two_mul_d p q
        - p.a*two_mul_b q r-p.b*two_mul_a q r-p.c*two_mul_d q r+p.d*two_mul_c q r]
  · linarith [show 4*((p*q)*r).c=4*(p*(q*r)).c by
      linear_combination 2*(two_mul_c (p*q) r)-2*(two_mul_c p (q*r))
        + r.c*two_mul_a p q-r.d*two_mul_b p q+r.a*two_mul_c p q+r.b*two_mul_d p q
        - p.a*two_mul_c q r+p.b*two_mul_d q r-p.c*two_mul_a q r-p.d*two_mul_b q r]
  · linarith [show 4*((p*q)*r).d=4*(p*(q*r)).d by
      linear_combination 2*(two_mul_d (p*q) r)-2*(two_mul_d p (q*r))
        + r.d*two_mul_a p q+r.c*two_mul_b p q-r.b*two_mul_c p q+r.a*two_mul_d p q
        - p.a*two_mul_d q r-p.b*two_mul_c q r+p.c*two_mul_b q r-p.d*two_mul_a q r]
instance:Ring HQ where
  add_assoc p q r:=by apply HQ.ext <;> simp [add_assoc]
  zero_add q:=by apply HQ.ext <;> simp
  add_zero q:=by apply HQ.ext <;> simp
  nsmul:=nsmulRec
  add_comm p q:=by apply HQ.ext <;> simp [add_comm]
  zsmul:=zsmulRec
  neg_add_cancel q:=by apply HQ.ext <;> simp
  sub_eq_add_neg p q:=by apply HQ.ext <;> simp [ZE]
  mul_assoc:=mul_assoc'
  one_mul q:=by
    apply HQ.ext
    · have h:=two_mul_a 1 q; simp at h; linarith
    · have h:=two_mul_b 1 q; simp at h; linarith
    · have h:=two_mul_c 1 q; simp at h; linarith
    · have h:=two_mul_d 1 q; simp at h; linarith
  mul_one q:=by
    apply HQ.ext
    · have h:=two_mul_a q 1; simp at h; linarith
    · have h:=two_mul_b q 1; simp at h; linarith
    · have h:=two_mul_c q 1; simp at h; linarith
    · have h:=two_mul_d q 1; simp at h; linarith
  left_distrib p q r:=by
    apply HQ.ext
    · have h1:=two_mul_a p (q+r); have h2:=two_mul_a p q; have h3:=two_mul_a p r; simp at h1 ⊢; linarith
    · have h1:=two_mul_b p (q+r); have h2:=two_mul_b p q; have h3:=two_mul_b p r; simp at h1 ⊢; linarith
    · have h1:=two_mul_c p (q+r); have h2:=two_mul_c p q; have h3:=two_mul_c p r; simp at h1 ⊢; linarith
    · have h1:=two_mul_d p (q+r); have h2:=two_mul_d p q; have h3:=two_mul_d p r; simp at h1 ⊢; linarith
  right_distrib p q r:=by
    apply HQ.ext
    · have h1:=two_mul_a (p+q) r; have h2:=two_mul_a p r; have h3:=two_mul_a q r; simp at h1 ⊢; linarith
    · have h1:=two_mul_b (p+q) r; have h2:=two_mul_b p r; have h3:=two_mul_b q r; simp at h1 ⊢; linarith
    · have h1:=two_mul_c (p+q) r; have h2:=two_mul_c p r; have h3:=two_mul_c q r; simp at h1 ⊢; linarith
    · have h1:=two_mul_d (p+q) r; have h2:=two_mul_d p r; have h3:=two_mul_d q r; simp at h1 ⊢; linarith
  zero_mul q:=by
    apply HQ.ext
    · have h:=two_mul_a 0 q; simp at h ⊢; linarith
    · have h:=two_mul_b 0 q; simp at h ⊢; linarith
    · have h:=two_mul_c 0 q; simp at h ⊢; linarith
    · have h:=two_mul_d 0 q; simp at h ⊢; linarith
  mul_zero q:=by
    apply HQ.ext
    · have h:=two_mul_a q 0; simp at h ⊢; linarith
    · have h:=two_mul_b q 0; simp at h ⊢; linarith
    · have h:=two_mul_c q 0; simp at h ⊢; linarith
    · have h:=two_mul_d q 0; simp at h ⊢; linarith
def normZ (q:HQ):ℤ:=(q.a^2+q.b^2+q.c^2+q.d^2)/4
def norm (q:HQ):ℕ:=(normZ q).toNat
lemma four_mul_normZ (q:HQ):4*normZ q=q.a^2+q.b^2+q.c^2+q.d^2:=by
  have h:=q.par
  dsimp only [normZ]
  have a3:(4:ℤ)∣q.a^2+q.b^2+q.c^2+q.d^2:=by
    refine ⟨q.a^2+q.a*((q.b-q.a)/2+(q.c-q.a)/2+(q.d-q.a)/2) +
      ((q.b-q.a)/2)^2+((q.c-q.a)/2)^2+((q.d-q.a)/2)^2,?_⟩
    have hb:q.b=q.a+2*((q.b-q.a)/2):=by omega
    have hc:q.c=q.a+2*((q.c-q.a)/2):=by omega
    have hd:q.d=q.a+2*((q.d-q.a)/2):=by omega
    conv_lhs => rw [hb,hc,hd]
    ring
  exact Int.mul_ediv_cancel' a3
lemma normZ_nonneg (q:HQ):0 ≤ normZ q:=by
  have h:=four_mul_normZ q
  nlinarith [Qg q.a,Qg q.b,Qg q.c,Qg q.d]
lemma norm_coe (q:HQ):(norm q:ℤ)=normZ q :=
  Int.toNat_of_nonneg (normZ_nonneg q)
lemma four_mul_norm (q:HQ):4*(norm q:ℤ)=q.a^2+q.b^2+q.c^2+q.d^2:=by
  rw [norm_coe,four_mul_normZ]
lemma norm_eq_zero_iff (q:HQ):norm q=0↔q=0:=by
  constructor
  · intro h
    have h4:=four_mul_norm q
    rw [h] at h4
    simp only [Xn,mul_zero] at h4
    apply HQ.ext <;> simp <;> nlinarith [Qg q.a,Qg q.b,Qg q.c,Qg q.d]
  · rintro rfl; simp [norm,normZ]
lemma norm_mul (p q:HQ):norm (p*q)=norm p*norm q:=by
  suffices h:16*(norm (p*q):ℤ)=16*((norm p*norm q:ℕ):ℤ) by
    exact_mod_cast (mul_left_cancel₀ (by decide:(16:ℤ) ≠ 0) h)
  push_cast
  have h1:=four_mul_norm (p*q)
  have h2:=four_mul_norm p
  have h3:=four_mul_norm q
  have ha:=two_mul_a p q
  have hb:=two_mul_b p q
  have hc:=two_mul_c p q
  have hd:=two_mul_d p q
  linear_combination 4*h1-4*(norm q:ℤ)*h2-(p.a^2+p.b^2+p.c^2+p.d^2)*h3
    + (2*(p*q).a+(p.a*q.a-p.b*q.b-p.c*q.c-p.d*q.d))*ha
    + (2*(p*q).b+(p.a*q.b+p.b*q.a+p.c*q.d-p.d*q.c))*hb
    + (2*(p*q).c+(p.a*q.c-p.b*q.d+p.c*q.a+p.d*q.b))*hc
    + (2*(p*q).d+(p.a*q.d+p.b*q.c-p.c*q.b+p.d*q.a))*hd
lemma conj_conj (q:HQ):conj (conj q)=q:=by apply HQ.ext <;> simp
lemma conj_mul (p q:HQ):conj (p*q)=conj q*conj p:=by
  apply HQ.ext
  · have h1:=two_mul_a p q; have h2:=two_mul_a (conj q) (conj p); simp at h2 ⊢; linarith
  · have h1:=two_mul_b p q; have h2:=two_mul_b (conj q) (conj p); simp at h2 ⊢; linarith
  · have h1:=two_mul_c p q; have h2:=two_mul_c (conj q) (conj p); simp at h2 ⊢; linarith
  · have h1:=two_mul_d p q; have h2:=two_mul_d (conj q) (conj p); simp at h2 ⊢; linarith
lemma conj_add (p q:HQ):conj (p+q)=conj p+conj q:=by apply HQ.ext <;> simp [add_comm]
lemma norm_conj (q:HQ):norm (conj q)=norm q:=by
  suffices h:4*(norm (conj q):ℤ)=4*(norm q:ℤ) by
    exact_mod_cast (mul_left_cancel₀ (by decide:(4:ℤ) ≠ 0) h)
  rw [four_mul_norm,four_mul_norm]; simp
lemma ofInt_mul (n:ℤ) (q:HQ):ofInt n*q = ⟨n*q.a,n*q.b,n*q.c,n*q.d,by
    have:=q.par
    have h1:n*q.a-n*q.b=n*(q.a-q.b):=by ring
    have h2:n*q.a-n*q.c=n*(q.a-q.c):=by ring
    have h3:n*q.a-n*q.d=n*(q.a-q.d):=by ring
    rw [h1,h2,h3]; simp [Int.mul_emod,this]⟩:=by
  apply HQ.ext
  · have h:=two_mul_a (ofInt n) q; simp at h ⊢; linarith
  · have h:=two_mul_b (ofInt n) q; simp at h ⊢; linarith
  · have h:=two_mul_c (ofInt n) q; simp at h ⊢; linarith
  · have h:=two_mul_d (ofInt n) q; simp at h ⊢; linarith
lemma mul_ofInt (q:HQ) (n:ℤ):q*ofInt n=ofInt n*q:=by
  apply HQ.ext
  · have h1:=two_mul_a q (ofInt n); have h2:=two_mul_a (ofInt n) q; simp at h1 h2; linarith
  · have h1:=two_mul_b q (ofInt n); have h2:=two_mul_b (ofInt n) q; simp at h1 h2; linarith
  · have h1:=two_mul_c q (ofInt n); have h2:=two_mul_c (ofInt n) q; simp at h1 h2; linarith
  · have h1:=two_mul_d q (ofInt n); have h2:=two_mul_d (ofInt n) q; simp at h1 h2; linarith
lemma conj_mul_self (q:HQ):conj q*q=ofInt (norm q:ℤ):=by
  apply HQ.ext
  · have h1:=two_mul_a (conj q) q; have h2:=four_mul_norm q; simp at h1 ⊢; linarith
  · have h1:=two_mul_b (conj q) q; simp at h1 ⊢; linarith
  · have h1:=two_mul_c (conj q) q; simp at h1 ⊢; linarith
  · have h1:=two_mul_d (conj q) q; simp at h1 ⊢; linarith
lemma mul_conj_self (q:HQ):q*conj q=ofInt (norm q:ℤ):=by
  have:=conj_mul_self (conj q)
  rw [conj_conj,norm_conj] at this
  exact this
lemma norm_ofInt (n:ℕ):norm (ofInt (n:ℤ))=n^2:=by
  suffices h:4*(norm (ofInt (n:ℤ)):ℤ)=4*((n^2:ℕ):ℤ) by
    exact_mod_cast (mul_left_cancel₀ (by decide:(4:ℤ) ≠ 0) h)
  rw [four_mul_norm]; simp; ring
lemma norm_ofVec (x y z:ℤ):(norm (ofVec x y z):ℤ)=x^2+y^2+z^2:=by
  have h:=four_mul_norm (ofVec x y z)
  have ha:(ofVec x y z).a=0:=rfl
  have hb:(ofVec x y z).b=2*x:=rfl
  have hc:(ofVec x y z).c=2*y:=rfl
  have hd:(ofVec x y z).d=2*z:=rfl
  rw [ha,hb,hc,hd] at h
  linarith
lemma ofInt_one:ofInt 1=1:=by apply HQ.ext <;> simp
lemma norm_one:norm (1:HQ)=1:=by
  rw [← ofInt_one]
  simpa using norm_ofInt 1
lemma conj_ofInt (n:ℤ):conj (ofInt n)=ofInt n:=by apply HQ.ext <;> simp
lemma conj_zero:conj 0=0:=by apply HQ.ext <;> simp
lemma ofInt_mul_ofInt (m n:ℤ):ofInt m*ofInt n=ofInt (m*n):=by
  rw [ofInt_mul]; apply HQ.ext <;> simp; ring
lemma mul_left_cancel_of_ne_zero {a b c:HQ} (ha:a ≠ 0) (h:a*b=a*c):b=c:=by
  have h1:conj a*(a*b)=conj a*(a*c):=congrArg (conj a * ·) h
  rw [← mul_assoc,← mul_assoc,conj_mul_self,ofInt_mul,ofInt_mul] at h1
  have s9:(norm a:ℤ) ≠ 0:=by
    intro hz
    exact ha ((norm_eq_zero_iff a).mp (by exact_mod_cast hz))
  apply HQ.ext
  · exact mul_left_cancel₀ s9 (congrArg HQ.a h1)
  · exact mul_left_cancel₀ s9 (congrArg HQ.b h1)
  · exact mul_left_cancel₀ s9 (congrArg HQ.c h1)
  · exact mul_left_cancel₀ s9 (congrArg HQ.d h1)
lemma mul_right_cancel_of_ne_zero {a b c:HQ} (ha:a ≠ 0) (h:b*a=c*a):b=c:=by
  have h1:(b*a)*conj a=(c*a)*conj a:=congrArg (· * conj a) h
  rw [mul_assoc,mul_assoc,mul_conj_self,mul_ofInt,mul_ofInt,ofInt_mul,ofInt_mul] at h1
  have s9:(norm a:ℤ) ≠ 0:=by
    intro hz
    exact ha ((norm_eq_zero_iff a).mp (by exact_mod_cast hz))
  apply HQ.ext
  · exact mul_left_cancel₀ s9 (congrArg HQ.a h1)
  · exact mul_left_cancel₀ s9 (congrArg HQ.b h1)
  · exact mul_left_cancel₀ s9 (congrArg HQ.c h1)
  · exact mul_left_cancel₀ s9 (congrArg HQ.d h1)
private lemma nearest_two_mul (u m:ℤ) (hm:0 < m) :
    ∃ k:ℤ,-m ≤ u-2*m*k∧u-2*m*k ≤ m:=by
  set k:=(u+m)/(2*m)
  have h1:(2*m)*k+(u+m) % (2*m)=u+m:=We (u+m) (2*m)
  have h2:(u+m) % (2*m) < 2*m:=Xv _ (by omega)
  have h3:0 ≤ (u+m) % (2*m):=XB _ (by omega)
  exact ⟨k,by nlinarith,by nlinarith⟩
theorem right_euclid (x y:HQ) (hy:y ≠ 0) :
    ∃ q r:HQ,x=y*q+r∧norm r < norm y:=by
  set m:ℤ:=(norm y:ℤ)
  have hm:0 < m:=by
    have h0:norm y ≠ 0:=fun h => hy ((norm_eq_zero_iff y).mp h)
    dsimp only [m]; exact_mod_cast Qe h0
  set u:=conj y*x
  obtain ⟨k₀,d04,d03⟩:=nearest_two_mul u.a m hm
  obtain ⟨k₁,d02,d01⟩:=nearest_two_mul u.b m hm
  obtain ⟨k₂,d00,c99⟩:=nearest_two_mul u.c m hm
  obtain ⟨k₃,c98,c97⟩:=nearest_two_mul u.d m hm
  by_cases u3:(u.a-2*m*k₀)^2+(u.b-2*m*k₁)^2 +
      (u.c-2*m*k₂)^2+(u.d-2*m*k₃)^2 < 4*m^2
  · let q:HQ:=⟨2*k₀,2*k₁,2*k₂,2*k₃,by omega⟩
    refine ⟨q,x-y*q,by abel,?_⟩
    have b2:conj y*(x-y*q)=u-ofInt m*q:=by
      rw [mul_sub,← mul_assoc,conj_mul_self]
    have sy:(norm (conj y*(x-y*q)):ℤ)=m*(norm (x-y*q):ℤ):=by
      rw [norm_mul,norm_conj]; push_cast; rfl
    have b7:4*(m*(norm (x-y*q):ℤ)) < 4*m^2:=by
      rw [← sy,b2,four_mul_norm,ofInt_mul]
      simp only [sub_a,sub_b,sub_c,sub_d,q]
      linarith
    have tr:(norm (x-y*q):ℤ) < m:=by nlinarith
    dsimp only [m] at tr
    exact_mod_cast tr
  · have ru:(u.a-2*m*k₀)^2 ≤ m^2:=by nlinarith
    have iw:(u.b-2*m*k₁)^2 ≤ m^2:=by nlinarith
    have v1:(u.c-2*m*k₂)^2 ≤ m^2:=by nlinarith
    have zw:(u.d-2*m*k₃)^2 ≤ m^2:=by nlinarith
    have ph:(u.a-2*m*k₀)^2=m^2:=by linarith
    have uq:(u.b-2*m*k₁)^2=m^2:=by linarith
    have w0:(u.c-2*m*k₂)^2=m^2:=by linarith
    have he3:(u.d-2*m*k₃)^2=m^2:=by linarith
    have hd:∀ (t k:ℤ),(t-2*m*k)^2=m^2 → ∃ s:ℤ,s % 2=1∧t=m*s:=by
      intro t k ht
      rcases QV.mp ht with h | h
      · exact ⟨2*k+1,by omega,by linarith⟩
      · exact ⟨2*k-1,by omega,by linarith⟩
    obtain ⟨s₀,hs₀,hu₀⟩:=hd u.a k₀ ph
    obtain ⟨s₁,hs₁,hu₁⟩:=hd u.b k₁ uq
    obtain ⟨s₂,hs₂,hu₂⟩:=hd u.c k₂ w0
    obtain ⟨s₃,hs₃,hu₃⟩:=hd u.d k₃ he3
    let q:HQ:=⟨s₀,s₁,s₂,s₃,by omega⟩
    have huq:u=ofInt m*q:=by
      rw [ofInt_mul]; apply HQ.ext <;> simp [q,hu₀,hu₁,hu₂,hu₃]
    have hxy:x=y*q:=by
      apply mul_left_cancel_of_ne_zero (a:=conj y)
      · intro h; exact hy (by have:=congrArg conj h; simpa [conj_conj,conj_zero] using this)
      · rw [← mul_assoc,conj_mul_self,← huq]
    refine ⟨q,0,by simp [hxy],?_⟩
    rw [show norm 0=0 from (norm_eq_zero_iff 0).mpr rfl]
    dsimp only [m] at hm
    exact_mod_cast hm
def leftDvd (q w:HQ):Prop:=∃ a:HQ,w=q*a
lemma right_ideal_gcd (q₁ q₂:HQ) (h:q₁ ≠ 0∨q₂ ≠ 0) :
    ∃ g x y:HQ,g=q₁*x+q₂*y∧leftDvd g q₁∧leftDvd g q₂:=by
  classical
  let S:Set ℕ:={k:ℕ | 0 < k ∧ ∃ x y:HQ,norm (q₁*x+q₂*y)=k}
  have dd:S.Nonempty:=by
    rcases h with h₁ | h₂
    · refine ⟨norm q₁,Qe (λ hz ↦ h₁ ((norm_eq_zero_iff _).mp hz)),1,0,by simp⟩
    · refine ⟨norm q₂,Qe (λ hz ↦ h₂ ((norm_eq_zero_iff _).mp hz)),0,1,by simp⟩
  set k:=Nat.find dd
  obtain ⟨r9,x,y,hxy⟩:=Nat.find_spec dd
  set g:=q₁*x+q₂*y
  have a82:g ≠ 0:=fun hz => by rw [hz,(norm_eq_zero_iff 0).mpr rfl] at hxy; omega
  have a3:∀   z:HQ,(∃ u v:HQ,z=q₁*u+q₂*v) → leftDvd g z:=by
    rintro z ⟨u,v,rfl⟩
    obtain ⟨t,r,rl,c89⟩:=right_euclid (q₁*u+q₂*v) g a82
    have q2:r=0:=by
      by_contra a48
      have v2:0 < norm r:=Qe (λ hz ↦ a48 ((norm_eq_zero_iff _).mp hz))
      have wv:norm r∈S:=by
        refine ⟨v2,u-x*t,v-y*t,?_⟩
        have a49:r=q₁*(u-x*t)+q₂*(v-y*t):=by
          have:r=(q₁*u+q₂*v)-g*t:=eq_sub_of_add_eq' rl.symm
          rw [this]; dsimp only [g]; noncomm_ring
        rw [← a49]
      exact absurd (Nat.find_min' dd wv) (by omega)
    rw [q2,add_zero] at rl
    exact ⟨t,rl⟩
  exact ⟨g,x,y,rfl,a3 q₁ ⟨1,0,by simp⟩,a3 q₂ ⟨0,1,by simp⟩⟩
noncomputable def rep3Z (m:ℕ):Finset (ℤ × ℤ × ℤ) :=
  let box:=Finset.Icc (-(m:ℤ)) (m:ℤ)
  (box ×ˢ (box ×ˢ box)).filter λ v ↦ v.1^2+v.2.1^2+v.2.2^2=(m:ℤ)
lemma mem_rep3Z_iff (m:ℕ) (v:ℤ × ℤ × ℤ) :
    v∈rep3Z m↔v.1^2+v.2.1^2+v.2.2^2=(m:ℤ):=by
  simp only [rep3Z,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,Wb]
  intro h
  have h1:-(m:ℤ) ≤ v.1∧v.1 ≤ (m:ℤ):=by
    have hsq:v.1^2 ≤ (m:ℤ):=by nlinarith [Qg v.2.1,Qg v.2.2]
    exact ⟨by nlinarith [Qg (v.1+1)],by nlinarith [Qg (v.1-1)]⟩
  have h2:-(m:ℤ) ≤ v.2.1∧v.2.1 ≤ (m:ℤ):=by
    have hsq:v.2.1^2 ≤ (m:ℤ):=by nlinarith [Qg v.1,Qg v.2.2]
    exact ⟨by nlinarith [Qg (v.2.1+1)],by nlinarith [Qg (v.2.1-1)]⟩
  have h3:-(m:ℤ) ≤ v.2.2∧v.2.2 ≤ (m:ℤ):=by
    have hsq:v.2.2^2 ≤ (m:ℤ):=by nlinarith [Qg v.1,Qg v.2.1]
    exact ⟨by nlinarith [Qg (v.2.2+1)],by nlinarith [Qg (v.2.2-1)]⟩
  exact ⟨h1,h2,h3⟩
end HQ
end E940.QuaternionLift
end ModQuaternionLift
section ModSiegel
open Complex Real Filter Topology Finset BigOperators
open scoped ComplexOrder
namespace E940.Siegel
lemma norm_char_partialSum_le {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (hχ:χ ≠ 1) (N:ℕ) :
    ‖∑ k∈Finset.Icc 1 N,χ k‖ ≤ (q:ℝ):=by
  have v5:0 < q:=NeZero.pos q
  have c8:∑ j:ZMod q,χ j=0:=χ.sum_eq_zero_of_ne_one hχ
  have ve:∀     m:ℕ,∑ k∈Finset.Ico (m*q+1) ((m+1)*q+1),χ k=0:=by
    intro m
    have hmq:(m+1)*q=m*q+q:=by ring
    have cv:∑ k∈Finset.Ico (m*q+1) ((m+1)*q+1),χ k =
        ∑ r∈Finset.range q,χ ((m*q+1+r:ℕ):ZMod q):=by
      refine Zc (λ k _ ↦ k-(m*q+1)) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
      · intro a ha b hb a5; rw [Finset.mem_Ico] at ha hb; omega
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨m*q+1+r,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
      · intro k hk; rw [Finset.mem_Ico] at hk
        congr 1; congr 1; omega
    rw [cv]
    have k5:∑     r∈Finset.range q,χ ((m*q+1+r:ℕ):ZMod q) =
        ∑ j:ZMod q,χ j:=by
      have a0:(λ r:ℕ ↦ χ ((m*q+1+r:ℕ):ZMod q)) =
          (λ r:ℕ ↦ χ ((r+1:ℕ):ZMod q)):=by
        ext r; congr 1; push_cast; simp [add_comm]
      rw [a0,← Finset.sum_coe_sort (Finset.range q)]
      refine Fintype.sum_equiv
        (Equiv.ofBijective (λ r:Finset.range q ↦ ((r.1+1:ℕ):ZMod q)) ?_)
        _ _ (λ _ ↦ rfl)
      constructor
      · intro a b a5
        have ha:=Qs.mp a.2
        have hb:=Qs.mp b.2
        have b4:(a.1+1) % q=(b.1+1) % q :=
          (ZMod.natCast_eq_natCast_iff' (a.1+1) (b.1+1) q).mp a5
        apply Subtype.ext
        by_cases t1:a.1+1=q
        · by_cases r1:b.1+1=q
          · omega
          · rw [t1,Nat.mod_self,QC (by omega)] at b4; omega
        · by_cases r1:b.1+1=q
          · rw [r1,Nat.mod_self,QC (by omega)] at b4; omega
          · rw [QC (by omega),QC (by omega)] at b4; omega
      · intro z
        by_cases hz:z.val=0
        · refine ⟨⟨q-1,Qs.mpr (by omega)⟩,?_⟩
          dsimp only
          rw [show q-1+1=q by omega,ZMod.natCast_self]
          exact ((ZMod.val_eq_zero z).mp hz).symm
        · refine ⟨⟨z.val-1,Qs.mpr (by have:=z.val_lt; omega)⟩,?_⟩
          dsimp only
          rw [show z.val-1+1=z.val by omega,ZMod.natCast_zmod_val]
    rw [k5,c8]
  have yk:∀    M:ℕ,∑ k∈Finset.Ico 1 (M*q+1),χ k=0:=by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hmq:(M+1)*q=M*q+q:=by ring
      have c4:Finset.Ico 1 ((M+1)*q+1) =
          Finset.Ico 1 (M*q+1) ∪ Finset.Ico (M*q+1) ((M+1)*q+1):=by
        ext x; simp only [Finset.mem_Ico,ZD]; omega
      rw [c4,ZS (Finset.Ico_disjoint_Ico_consecutive 1 (M*q+1) ((M+1)*q+1)),
        ih,ve M,add_zero]
  set M:=N/q with zj
  have a3:N=M*q+N % q:=by
    rw [zj,mul_comm]
    exact (Q5 N q).symm
  have b84:N % q < q:=Xs N v5
  have dg:Finset.Icc 1 N=Finset.Ico 1 (N+1):=rfl
  have c4:Finset.Ico 1 (N+1)=Finset.Ico 1 (M*q+1) ∪ Finset.Ico (M*q+1) (N+1):=by
    ext x; simp only [Finset.mem_Ico,ZD]; omega
  rw [dg,c4,ZS (Finset.Ico_disjoint_Ico_consecutive 1 (M*q+1) (N+1)),
    yk M,zero_add]
  calc ‖∑ k∈Finset.Ico (M*q+1) (N+1),χ k‖
      ≤ ∑ k∈Finset.Ico (M*q+1) (N+1),‖χ k‖:=norm_sum_le _ _
    _ ≤ ∑ _k∈Finset.Ico (M*q+1) (N+1),(1:ℝ) :=
        Qy λ k _ ↦ χ.norm_le_one _
    _ = ((Finset.Ico (M*q+1) (N+1)).card:ℝ):=by simp
    _ ≤ (q:ℝ):=by
        rw [Nat.card_Ico]
        exact_mod_cast (show N+1-(M*q+1) ≤ q by omega)
lemma norm_cpow_neg_sub_le (n:ℕ) (s:ℂ) (hs:0 < s.re) :
    ‖((n+1:ℕ):ℂ)^(-s)-((n+2:ℕ):ℂ)^(-s)‖ ≤
      ‖s‖ * ((n+1:ℝ)^(-(s.re+1))):=by
  let f:ℝ → ℂ:=fun t => (t:ℂ)^(-s)
  have a45:-s ≠ 0:=by
    intro h
    have:=congrArg Complex.re h
    simp at this
    linarith
  have i6:∀ t∈Set.Icc ((n+1:ℝ)) ((n+2:ℝ)),
      HasDerivAt f ((-s)*(t:ℂ)^(-s-1)) t:=by
    intro t ht
    have ff:0 < t:=by linarith [ht.1,show (0:ℝ) < (n+1:ℝ) by positivity]
    have h1:=hasDerivAt_ofReal_cpow_const (x:=t) ff.ne' (r:=-s) a45
    simpa [f,mul_comm] using h1
  have f1:∀ t∈Set.Icc ((n+1:ℝ)) ((n+2:ℝ)),
      ‖(-s)*(t:ℂ)^(-s-1)‖ ≤ ‖s‖ * ((n+1:ℝ)^(-(s.re+1))):=by
    intro t ht
    have ff:0 < t:=by linarith [ht.1,show (0:ℝ) < (n+1:ℝ) by positivity]
    rw [norm_mul,norm_neg,Complex.norm_cpow_eq_rpow_re_of_pos ff]
    simp only [sub_re,neg_re,one_re]
    have t8:-s.re-1 = -(s.re+1):=by ring
    rw [t8]
    refine Qd ?_ (norm_nonneg s)
    exact QN (by positivity) ht.1 (by linarith)
  have nc:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (λ t ht ↦ (i6 t ht).hasDerivWithinAt) f1 (convex_Icc _ _)
    (Set.right_mem_Icc.mpr (by linarith:(n+1:ℝ) ≤ n+2))
    (Set.left_mem_Icc.mpr (by linarith:(n+1:ℝ) ≤ n+2))
  have h1:f (n+1:ℝ)=((n+1:ℕ):ℂ)^(-s):=by simp [f]
  have h2:f (n+2:ℝ)=((n+2:ℕ):ℂ)^(-s):=by simp [f]
  rw [h1,h2] at nc
  have w4:‖(n+1:ℝ)-(n+2:ℝ)‖ = 1:=by
    rw [show (n+1:ℝ)-(n+2:ℝ) = -1 by ring,norm_neg,norm_one]
  rw [w4,mul_one] at nc
  exact nc
lemma abel_partial_sum {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (s:ℂ) (N:ℕ) :
    ∑ n ∈ Finset.range N,(∑ k∈Finset.Icc 1 (n+1),χ k) *
        (((n+1:ℕ):ℂ)^(-s)-((n+2:ℕ):ℂ)^(-s)) =
      (∑ k∈Finset.Icc 1 N,χ k*((k:ℂ)^(-s))) -
        (∑ k∈Finset.Icc 1 N,χ k)*(((N+1:ℕ):ℂ)^(-s)):=by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    have dg:Finset.Icc 1 (N+1)=insert (N+1) (Finset.Icc 1 N):=by
      ext x; simp only [Finset.mem_Icc,Finset.mem_insert]; omega
    have dy:N+1 ∉ Finset.Icc 1 N:=by simp
    rw [dg,ZN dy,ZN dy]
    ring
lemma summable_nat_add_one_rpow_neg {p:ℝ} (hp:1 < p) :
    Summable (λ n:ℕ ↦ ((n+1:ℝ)^(-p))):=by
  have h1:Summable (λ n:ℕ ↦ ((n:ℝ)^(-p))):=by
    rw [Real.summable_nat_rpow]; linarith
  have h2:=(Zo 1).mpr h1
  simpa [Nat.cast_add,Nat.cast_one] using h2
lemma hasSum_inv_sub_inv_shift (c:ℕ) :
    HasSum (λ n:ℕ ↦ (((n+c+1:ℝ)⁻¹)-((n+c+2:ℝ)⁻¹))) (((c+1:ℝ)⁻¹)):=by
  have dz:∀ n:ℕ,0 ≤ (((n+c+1:ℝ)⁻¹)-((n+c+2:ℝ)⁻¹)):=fun n =>
    XE.mpr (inv_anti₀ (by positivity) (by linarith))
  rw [hasSum_iff_tendsto_nat_of_nonneg dz]
  have fv:∀ N:ℕ,∑ n∈Finset.range N,(((n+c+1:ℝ)⁻¹)-((n+c+2:ℝ)⁻¹)) =
      ((c+1:ℝ)⁻¹)-((N+c+1:ℝ)⁻¹):=by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ,ih]
      push_cast; ring
  simp_rw [fv]
  have bt:Tendsto (λ N:ℕ ↦ ((N+c+1:ℝ)⁻¹)) atTop (𝓝 0):=by
    refine tendsto_inv_atTop_zero.comp ?_
    have h1:Tendsto (λ N:ℕ ↦ (N:ℝ)+((c:ℝ)+1)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    convert h1 using 1; ext N; ring
  simpa using Xp.sub bt
lemma LFunction_eq_abel_tsum {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (hχ:χ ≠ 1)
    {s:ℂ} (hs:0 < s.re) :
    DirichletCharacter.LFunction χ s =
      ∑' n:ℕ,(∑ k∈Finset.Icc 1 (n+1),χ k) *
        (((n+1:ℕ):ℂ)^(-s)-((n+2:ℕ):ℂ)^(-s)):=by
  let S:ℕ → ℂ:=fun n => ∑ k∈Finset.Icc 1 (n+1),χ k
  let term:ℕ → ℂ → ℂ:=fun n z => S n*(((n+1:ℕ):ℂ)^(-z)-((n+2:ℕ):ℂ)^(-z))
  let g:ℂ → ℂ:=fun z => ∑' n:ℕ,term n z
  have s6:∀          (n:ℕ) (z:ℂ),0 < z.re →
      ‖term n z‖ ≤ (q:ℝ) * ‖z‖ * ((n+1:ℝ)^(-(z.re+1))):=by
    intro n z hz
    dsimp only [term,S]
    rw [norm_mul]
    have h1:=norm_char_partialSum_le χ hχ (n+1)
    have h2:=norm_cpow_neg_sub_le n z hz
    calc ‖∑ k∈Finset.Icc 1 (n+1),χ k‖ * ‖((n+1:ℕ):ℂ)^(-z)-((n+2:ℕ):ℂ)^(-z)‖
        ≤ (q:ℝ)*(‖z‖ * ((n+1:ℝ)^(-(z.re+1)))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (q:ℝ) * ‖z‖ * ((n+1:ℝ)^(-(z.re+1))):=by ring
  let U:Set ℂ:={z:ℂ | 0 < z.re}
  have m6:IsOpen U:=isOpen_lt Zt Qw
  have gz:TendstoLocallyUniformlyOn    (λ N z ↦ ∑ n∈Finset.range N,term n z) g atTop U:=by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact m6]
    intro K hKU r4
    rcases K.eq_empty_or_nonempty with rfl | df
    · simp [tendstoUniformlyOn_empty]
    obtain ⟨z₀,kt,u6⟩:=r4.exists_isMinOn df Qw.continuousOn
    obtain ⟨z₁,a32,am⟩:=r4.exists_isMaxOn df continuous_norm.continuousOn
    set δ:=z₀.re
    have hδ:0 < δ:=hKU kt
    set R:=‖z₁‖
    have ia:Summable (λ n:ℕ ↦ (q:ℝ)*R*((n+1:ℝ)^(-(δ+1)))) :=
      (summable_nat_add_one_rpow_neg (by linarith)).mul_left _
    refine tendstoUniformlyOn_tsum_nat ia λ n z dp ↦ ?_
    have hzδ:δ ≤ z.re:=u6 dp
    have hzR:‖z‖ ≤ R:=am dp
    calc ‖term n z‖ ≤ (q:ℝ) * ‖z‖ * ((n+1:ℝ)^(-(z.re+1))) :=
          s6 n z (lt_of_lt_of_le hδ hzδ)
      _ ≤ (q:ℝ)*R*((n+1:ℝ)^(-(δ+1))):=by
          refine mul_le_mul (Qd hzR (by positivity))
            (QE (by linarith [QW (α:=ℝ) n]) (by linarith))
            (by positivity) (by positivity)
  have uu:∀ N:ℕ,DifferentiableOn ℂ (λ z ↦ ∑ n∈Finset.range N,term n z) U:=by
    intro N
    refine XO λ n _ ↦ ?_
    refine (differentiableOn_const _).mul (DifferentiableOn.sub ?_ ?_)
    · intro z _
      have h1:0 < (((n+1:ℕ):ℂ)).re:=by simp; positivity
      exact ((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl h1)).differentiableWithinAt
    · intro z _
      have h2:0 < (((n+2:ℕ):ℂ)).re:=by simp; positivity
      exact ((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl h2)).differentiableWithinAt
  have ci:DifferentiableOn ℂ g U :=
    gz.differentiableOn (Zf uu) m6
  have cf:∀     z:ℂ,1 < z.re → DirichletCharacter.LFunction χ z=g z:=by
    intro z hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
    have fk:Summable (LSeries.term (λ n:ℕ ↦ χ n) z) :=
      DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz
    have ai:Tendsto (λ N:ℕ ↦ ∑ k∈Finset.range (N+1),LSeries.term (λ n:ℕ ↦ χ n) z k)
        atTop (𝓝 (LSeries (λ n:ℕ ↦ χ n) z)) :=
      (fk.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have fl:Summable (λ n:ℕ ↦ term n z) :=
      Q8                       ((summable_nat_add_one_rpow_neg (by linarith:1 < z.re+1)).mul_left ((q:ℝ) * ‖z‖))
        (λ n ↦ s6 n z (by linarith))
    have mh:∀       N:ℕ,∑ n∈Finset.range N,term n z =
        (∑ k∈Finset.range (N+1),LSeries.term (λ n:ℕ ↦ χ n) z k) -
          (∑ k∈Finset.Icc 1 N,χ k)*(((N+1:ℕ):ℂ)^(-z)):=by
      intro N
      rw [abel_partial_sum χ z N]
      congr 1
      have h0:Finset.range (N+1)=insert 0 (Finset.Icc 1 N):=by
        ext k; simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Icc]; omega
      rw [h0,ZN (by simp),LSeries.term_zero,zero_add]
      refine Qb rfl λ k hk ↦ ?_
      have af:k ≠ 0:=by rw [Finset.mem_Icc] at hk; omega
      rw [Qx af,cpow_neg,Zp]
    have mj:Tendsto   (λ N:ℕ ↦ (∑ k∈Finset.Icc 1 N,χ k)*(((N+1:ℕ):ℂ)^(-z)))
        atTop (𝓝 0):=by
      rw [Zy]
      refine XP (g:=fun N:ℕ => (q:ℝ)*(((N+1:ℕ):ℝ)^(-z.re)))
        (λ _ ↦ norm_nonneg _) (λ N ↦ ?_) ?_
      · rw [norm_mul,Complex.norm_natCast_cpow_of_pos (XT N),neg_re]
        exact Qa (norm_char_partialSum_le χ hχ N) (by positivity)
      · have d4:Tendsto (λ N:ℕ ↦ ((N+1:ℕ):ℝ)^(-z.re)) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by linarith:0 < z.re)).comp
            ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1))
        simpa using d4.const_mul (q:ℝ)
    have jf:Tendsto (λ N:ℕ ↦ ∑ n∈Finset.range N,term n z)
        atTop (𝓝 (LSeries (λ n:ℕ ↦ χ n) z-0)):=by
      simpa only [← mh] using ai.sub mj
    rw [sub_zero] at jf
    exact Ww jf fl.hasSum.tendsto_sum_nat
  have db:IsPreconnected U:=Convex.isPreconnected λ x hx y hy a b ha hb a5 ↦ by
    simp only [U,Set.mem_ofPred_eq,add_re,real_smul,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at hx hy ⊢
    rcases lt_or_eq_of_le ha with g9 | rfl <;> nlinarith
  have b16:AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) U :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd m6
  have b15:AnalyticOnNhd ℂ g U:=ci.analyticOnNhd m6
  have x6:Set.EqOn (DirichletCharacter.LFunction χ) g U:=by
    refine b16.eqOn_of_preconnected_of_eventuallyEq b15 db (show (2:ℂ)∈U by simp [U]) ?_
    have bo:{z:ℂ | 1 < z.re} ∈ 𝓝 (2:ℂ) :=
      (isOpen_lt Zt Qw).mem_nhds (by simp)
    filter_upwards [bo] with z hz
    exact cf z hz
  exact x6 hs
lemma tsum_rpow_neg_three_halves_le :
    ∑' n:ℕ,((n+1:ℝ)^(-(3/2:ℝ))) ≤ 3:=by
  have d1:Summable (λ n:ℕ ↦ ((n+1:ℝ)^(-(3/2:ℝ)))) :=
    summable_nat_add_one_rpow_neg (by norm_num)
  have f8:∀    n:ℕ,((n+2:ℝ)^(-(3/2:ℝ))) ≤
      2*((n+1:ℝ)^(-(1/2:ℝ))-(n+2:ℝ)^(-(1/2:ℝ))):=by
    intro n
    have ha:(0:ℝ) < n+1:=by positivity
    have hb:(0:ℝ) < n+2:=by positivity
    have rs:0 < Real.sqrt (n+1):=Qp.mpr ha
    have me:0 < Real.sqrt (n+2):=Qp.mpr hb
    have oj:(n+1:ℝ)^(-(1/2:ℝ))=(Real.sqrt (n+1))⁻¹:=by
      rw [Xl ha.le,ZG]
    have v3:(n+2:ℝ)^(-(1/2:ℝ))=(Real.sqrt (n+2))⁻¹:=by
      rw [Xl hb.le,ZG]
    have hr3:(n+2:ℝ)^(-(3/2:ℝ))=((n+2)*Real.sqrt (n+2))⁻¹:=by
      rw [Xl hb.le,show (3/2:ℝ)=1+1/2 by norm_num,
        ZO hb,Real.rpow_one,ZG]
    rw [oj,v3,hr3]
    have i6:(Real.sqrt (n+1))⁻¹ - (Real.sqrt (n+2))⁻¹ =
        1/(Real.sqrt (n+1)*Real.sqrt (n+2)*(Real.sqrt (n+1)+Real.sqrt (n+2))):=by
      have qh:Real.sqrt (n+2)^2-Real.sqrt (n+1)^2=1:=by
        rw [ZC hb.le,ZC ha.le]; ring
      field_simp
      nlinarith [qh]
    rw [i6]
    have tv:Real.sqrt (n+1) ≤ Real.sqrt (n+2):=ZF (by linarith)
    have d06:Real.sqrt  (n+1)*Real.sqrt (n+2)*(Real.sqrt (n+1)+Real.sqrt (n+2)) ≤
        2*((n+2)*Real.sqrt (n+2)):=by
      have v1:Real.sqrt (n+2)*Real.sqrt (n+2)=n+2:=Qo hb.le
      have fs:Real.sqrt (n+1)*(Real.sqrt (n+1)+Real.sqrt (n+2)) ≤ 2*(n+2):=by
        have iw:Real.sqrt (n+1)*Real.sqrt (n+1)=n+1:=Qo ha.le
        nlinarith [tv,iw,v1]
      calc Real.sqrt (n+1)*Real.sqrt (n+2)*(Real.sqrt (n+1)+Real.sqrt (n+2))
          = Real.sqrt (n+1)*(Real.sqrt (n+1)+Real.sqrt (n+2))*Real.sqrt (n+2):=by ring
        _ ≤ 2*(n+2)*Real.sqrt (n+2):=Qa fs me.le
        _ = 2*((n+2)*Real.sqrt (n+2)):=by ring
    rw [inv_eq_one_div,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have fv:∀    N:ℕ,∑ n∈Finset.range (N+1),((n+1:ℝ)^(-(3/2:ℝ))) ≤ 3:=by
    intro N
    rw [XY]
    simp only [Xn,zero_add,Real.one_rpow]
    have oe:∑    n∈Finset.range N,((n+2:ℝ)^(-(3/2:ℝ))) ≤
        2*(1-((N+1:ℝ)^(-(1/2:ℝ)))):=by
      calc ∑ n∈Finset.range N,((n+2:ℝ)^(-(3/2:ℝ)))
          ≤ ∑ n∈Finset.range N,2*((n+1:ℝ)^(-(1/2:ℝ))-(n+2:ℝ)^(-(1/2:ℝ))) :=
            Qy λ n _ ↦ f8 n
        _ = 2 * ∑ n∈Finset.range N,((n+1:ℝ)^(-(1/2:ℝ))-(n+2:ℝ)^(-(1/2:ℝ))):=by
            rw [Zs]
        _ = 2*(1-((N+1:ℝ)^(-(1/2:ℝ)))):=by
            congr 1
            induction N with
            | zero => simp
            | succ N ih => rw [Finset.sum_range_succ,ih]; push_cast; ring
    have dz:(0:ℝ) ≤ (N+1:ℝ)^(-(1/2:ℝ)):=by positivity
    have i4:∑ k∈Finset.range N,(((k+1:ℕ):ℝ)+1)^(-(3/2:ℝ)) =
        ∑ n∈Finset.range N,((n+2:ℝ)^(-(3/2:ℝ))):=by
      refine Qb rfl λ k _ ↦ ?_; push_cast; ring_nf
    rw [i4]; linarith
  exact le_of_tendsto ((d1.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))
    (Zf fv)
lemma norm_LFunction_le_of_re_ge_half {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (hχ:χ ≠ 1)
    {s:ℂ} (hs:(1/2:ℝ) ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 3*(q:ℝ) * ‖s‖:=by
  rw [LFunction_eq_abel_tsum χ hχ (by linarith)]
  have d1:Summable (λ n:ℕ ↦ (q:ℝ) * ‖s‖ * ((n+1:ℝ)^(-(3/2:ℝ)))) :=
    (summable_nat_add_one_rpow_neg (by norm_num)).mul_left _
  have f1:∀     n:ℕ,‖(∑ k∈Finset.Icc 1 (n+1),χ k) *
      (((n+1:ℕ):ℂ)^(-s)-((n+2:ℕ):ℂ)^(-s))‖ ≤
      (q:ℝ) * ‖s‖ * ((n+1:ℝ)^(-(3/2:ℝ))):=by
    intro n
    rw [norm_mul]
    have h1:=norm_char_partialSum_le χ hχ (n+1)
    have h2:=norm_cpow_neg_sub_le n s (by linarith)
    have h3:((n+1:ℝ)^(-(s.re+1))) ≤ ((n+1:ℝ)^(-(3/2:ℝ))) :=
      QE (by linarith [QW (α:=ℝ) n]) (by linarith)
    calc ‖∑ k∈Finset.Icc 1 (n+1),χ k‖ * ‖((n+1:ℕ):ℂ)^(-s)-((n+2:ℕ):ℂ)^(-s)‖
        ≤ (q:ℝ)*(‖s‖ * ((n+1:ℝ)^(-(s.re+1)))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ ≤ (q:ℝ)*(‖s‖ * ((n+1:ℝ)^(-(3/2:ℝ)))):=by gcongr
      _ = (q:ℝ) * ‖s‖ * ((n+1:ℝ)^(-(3/2:ℝ))):=by ring
  have ab:Summable (λ n:ℕ ↦ ‖(∑ k∈Finset.Icc 1 (n+1),χ k) *
      (((n+1:ℕ):ℂ)^(-s)-((n+2:ℕ):ℂ)^(-s))‖) :=
    Summable.of_nonneg_of_le (λ _ ↦ norm_nonneg _) f1 d1
  calc ‖∑' n:ℕ,(∑ k∈Finset.Icc 1 (n+1),χ k) *
          (((n+1:ℕ):ℂ)^(-s)-((n+2:ℕ):ℂ)^(-s))‖
      ≤ ∑' n:ℕ,‖(∑ k∈Finset.Icc 1 (n+1),χ k) *
          (((n+1:ℕ):ℂ)^(-s)-((n+2:ℕ):ℂ)^(-s))‖ :=
        Z4 ab
    _ ≤ ∑' n:ℕ,(q:ℝ) * ‖s‖ * ((n+1:ℝ)^(-(3/2:ℝ))) :=
        ab.tsum_le_tsum f1 d1
    _ = (q:ℝ) * ‖s‖ * ∑' n:ℕ,((n+1:ℝ)^(-(3/2:ℝ))):=tsum_mul_left
    _ ≤ (q:ℝ) * ‖s‖ * 3:=Qd tsum_rpow_neg_three_halves_le (by positivity)
    _ = 3*(q:ℝ) * ‖s‖:=by ring
lemma harmonic_le_one_add_log (N:ℕ) (hN:0 < N) :
    ∑ k∈Finset.Icc 1 N,((k:ℝ)⁻¹) ≤ 1+Real.log (N:ℝ):=by
  induction N with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hm:0 < m+1:=XT m
      have dg:Finset.Icc 1 (m+2)=insert (m+2) (Finset.Icc 1 (m+1)):=by
        ext x; simp only [Finset.mem_Icc,Finset.mem_insert]; omega
      rw [dg,ZN (by simp)]
      have h1:=ih hm
      have c96:((m+2:ℝ)⁻¹) ≤ Real.log (m+2:ℝ)-Real.log (m+1:ℝ):=by
        rw [← Real.log_div (by positivity) (by positivity)]
        have b3:=X5
          (div_pos (by positivity:(0:ℝ) < m+2) (by positivity:(0:ℝ) < m+1))
        have a0:1-((m+2:ℝ)/(m+1:ℝ))⁻¹ = (m+2:ℝ)⁻¹:=by field_simp; ring
        linarith
      have a6:((m+1+1:ℕ):ℝ)=(m:ℝ)+2:=by push_cast; ring
      have cq:((m+1:ℕ):ℝ)=(m:ℝ)+1:=by push_cast; ring
      rw [a6]
      rw [cq] at h1
      linarith
lemma norm_LFunction_one_le {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (hχ:χ ≠ 1) :
    ‖DirichletCharacter.LFunction χ 1‖ ≤ 3+Real.log (q:ℝ):=by
  have v5:0 < q:=NeZero.pos q
  rw [LFunction_eq_abel_tsum χ hχ (by simp)]
  let f:ℕ → ℂ:=fun n => (∑ k∈Finset.Icc 1 (n+1),χ k) *
    (((n+1:ℕ):ℂ)^(-(1:ℂ))-((n+2:ℕ):ℂ)^(-(1:ℂ)))
  have cc:∀       n:ℕ,‖f n‖ ≤ (q:ℝ)*(((n+1:ℝ)⁻¹)-((n+2:ℝ)⁻¹)):=by
    intro n
    dsimp only [f]
    rw [norm_mul]
    have i6:((n+1:ℕ):ℂ)^(-(1:ℂ))-((n+2:ℕ):ℂ)^(-(1:ℂ)) =
        ((((n+1:ℝ)⁻¹ - (n+2:ℝ)⁻¹:ℝ)):ℂ):=by
      simp only [cpow_neg_one,ofReal_sub,ofReal_inv,ofReal_add,ofReal_natCast,ofReal_one,
        Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      norm_num
    have ea:0 ≤ (n+1:ℝ)⁻¹ - (n+2:ℝ)⁻¹ :=
      XE.mpr (inv_anti₀ (by positivity) (by linarith))
    rw [i6,Complex.norm_real,Real.norm_of_nonneg ea]
    exact Qa (norm_char_partialSum_le χ hχ (n+1)) ea
  have u9:HasSum (λ n:ℕ ↦ (((n+1:ℝ)⁻¹)-((n+2:ℝ)⁻¹))) 1:=by
    simpa using hasSum_inv_sub_inv_shift 0
  have jp:Summable f:=Q8 (u9.summable.mul_left _) cc
  rw [← jp.sum_add_tsum_nat_add q]
  have gj:∑    n∈Finset.range q,f n =
      (∑ k∈Finset.Icc 1 q,χ k*((k:ℂ)^(-(1:ℂ)))) -
        (∑ k∈Finset.Icc 1 q,χ k)*(((q+1:ℕ):ℂ)^(-(1:ℂ))) :=
    abel_partial_sum χ 1 q
  have gi:‖∑         n∈Finset.range q,f n‖ ≤ (1+Real.log (q:ℝ))+1:=by
    rw [gj]
    refine (Wi _ _).trans (add_le_add ?_ ?_)
    · calc ‖∑ k∈Finset.Icc 1 q,χ k*((k:ℂ)^(-(1:ℂ)))‖
          ≤ ∑ k∈Finset.Icc 1 q,‖χ k*((k:ℂ)^(-(1:ℂ)))‖:=norm_sum_le _ _
        _ ≤ ∑ k∈Finset.Icc 1 q,((k:ℝ)⁻¹):=by
            refine Qy λ k hk ↦ ?_
            rw [norm_mul,cpow_neg_one,norm_inv,Complex.norm_natCast]
            exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
        _ ≤ 1+Real.log (q:ℝ):=harmonic_le_one_add_log q v5
    · rw [norm_mul,cpow_neg_one,norm_inv,Complex.norm_natCast,Nat.cast_add,Nat.cast_one]
      calc ‖∑ k∈Finset.Icc 1 q,χ k‖ * ((q:ℝ)+1)⁻¹
          ≤ (q:ℝ)*((q:ℝ)+1)⁻¹ :=
            Qa (norm_char_partialSum_le χ hχ q) (by positivity)
        _ ≤ 1:=by rw [mul_inv_le_iff₀ (by positivity)]; linarith
  have fg:‖∑'         n:ℕ,f (n+q)‖ ≤ 1:=by
    have v0:Summable (λ n:ℕ ↦ f (n+q)):=(Zo q).mpr jp
    have dw:=hasSum_inv_sub_inv_shift q
    have nr:∀ n:ℕ,‖f (n+q)‖ ≤ (q:ℝ)*(((n+q+1:ℝ)⁻¹)-((n+q+2:ℝ)⁻¹)):=by
      intro n
      have h:=cc (n+q)
      have uq:((n+q:ℕ):ℝ)+1=(n:ℝ)+(q:ℝ)+1:=by push_cast; ring
      have w0:((n+q:ℕ):ℝ)+2=(n:ℝ)+(q:ℝ)+2:=by push_cast; ring
      rwa [uq,w0] at h
    calc ‖∑' n:ℕ,f (n+q)‖
        ≤ ∑' n:ℕ,‖f (n+q)‖:=Z4 v0.norm
      _ ≤ ∑' n:ℕ,(q:ℝ)*(((n+q+1:ℝ)⁻¹)-((n+q+2:ℝ)⁻¹)) :=
          v0.norm.tsum_le_tsum nr (dw.summable.mul_left _)
      _ = (q:ℝ)*((q+1:ℝ)⁻¹):=by rw [tsum_mul_left,dw.tsum_eq]
      _ ≤ 1:=by rw [mul_inv_le_iff₀ (by positivity)]; linarith
  calc ‖(∑ n∈Finset.range q,f n) + ∑' n:ℕ,f (n+q)‖
      ≤ ‖∑ n∈Finset.range q,f n‖ + ‖∑' n:ℕ,f (n+q)‖:=Wj _ _
    _ ≤ ((1+Real.log (q:ℝ))+1)+1:=add_le_add gi fg
    _ = 3+Real.log (q:ℝ):=by ring
lemma real_char_im_eq_zero {q:ℕ} {χ:DirichletCharacter ℂ q} (i7:χ^2=1) (k:ZMod q) :
    (χ k).im=0∧((χ k).re=0∨(χ k).re=1∨(χ k).re = -1):=by
  have hsq:χ k^2=0∨χ k^2=1:=by
    by_cases hu:IsUnit k
    · right
      have h1:(χ^2) k=(1:DirichletCharacter ℂ q) k:=congrFun (congrArg DFunLike.coe i7) k
      rw [Xu χ (by norm_num:(2:ℕ) ≠ 0),ZL hu] at h1
      exact h1
    · left
      rw [Zw χ hu]; simp
  rcases hsq with h0 | h1
  · have hz:χ k=0:=sq_eq_zero_iff.mp h0
    simp [hz]
  · rcases sq_eq_one_iff.mp h1 with h | h <;> simp [h]
lemma LFunction_im_eq_zero_of_real {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ ≠ 1) (i7:χ^2=1) {x:ℝ} (hx:0 < x) :
    (DirichletCharacter.LFunction χ (x:ℂ)).im=0:=by
  rw [LFunction_eq_abel_tsum χ hχ (by simpa using hx)]
  have u8:∀ n:ℕ,(((∑ k∈Finset.Icc 1 (n+1),χ k) *
      (((n+1:ℕ):ℂ)^(-(x:ℂ))-((n+2:ℕ):ℂ)^(-(x:ℂ))))).im=0:=by
    intro n
    have hS:(∑ k∈Finset.Icc 1 (n+1),χ k).im=0:=by
      rw [Complex.im_sum]
      exact QA λ k _ ↦ (real_char_im_eq_zero i7 _).1
    have ct:(((n+1:ℕ):ℂ)^(-(x:ℂ))).im=0:=by
      rw [← ofReal_natCast,← ofReal_neg,← ofReal_cpow (by positivity),ofReal_im]
    have cs:(((n+2:ℕ):ℂ)^(-(x:ℂ))).im=0:=by
      rw [← ofReal_natCast,← ofReal_neg,← ofReal_cpow (by positivity),ofReal_im]
    rw [Complex.mul_im,Complex.sub_im,hS,ct,cs]; ring
  have d1:Summable   (λ n:ℕ ↦ (∑ k∈Finset.Icc 1 (n+1),χ k) *
      (((n+1:ℕ):ℂ)^(-(x:ℂ))-((n+2:ℕ):ℂ)^(-(x:ℂ)))):=by
    refine Q8 ((summable_nat_add_one_rpow_neg (by linarith:1 < x+1)).mul_left ((q:ℝ) * ‖(x:ℂ)‖)) ?_
    intro n
    rw [norm_mul]
    have h1:=norm_char_partialSum_le χ hχ (n+1)
    have h2:=norm_cpow_neg_sub_le n (x:ℂ) (by simpa using hx)
    simp only [ofReal_re] at h2
    calc _ ≤ (q:ℝ)*(‖(x:ℂ)‖ * ((n+1:ℝ)^(-(x+1)))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = _:=by ring
  rw [Complex.im_tsum d1]
  simp_rw [u8]
  simp
lemma LFunction_re_pos_of_one_le {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ ≠ 1) (i7:χ^2=1) {x:ℝ} (hx:1 ≤ x) :
    0 < (DirichletCharacter.LFunction χ (x:ℂ)).re:=by
  have om:0    < (DirichletCharacter.LFunction χ (3:ℂ)).re:=by
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by norm_num)]
    have d1:Summable (LSeries.term (λ n:ℕ ↦ χ n) 3) :=
      DirichletCharacter.LSeriesSummable_of_one_lt_re χ (by norm_num)
    rw [LSeries,← d1.sum_add_tsum_nat_add 2]
    have gj:∑ n∈Finset.range 2,LSeries.term (λ n:ℕ ↦ χ n) 3 n=1:=by
      rw [Finset.sum_range_succ,Finset.sum_range_one,LSeries.term_zero,zero_add,
        Qx one_ne_zero]
      simp
    rw [gj,add_re,one_re]
    have fh:‖∑'    n:ℕ,LSeries.term (λ n:ℕ ↦ χ n) 3 (n+2)‖ ≤ 1/2:=by
      have k5:Summable (λ n:ℕ ↦ LSeries.term (λ n:ℕ ↦ χ n) 3 (n+2)) :=
        (Zo 2).mpr d1
      have u9:HasSum (λ n:ℕ ↦ (((n+1:ℝ)⁻¹)-((n+2:ℝ)⁻¹))) 1:=by
        simpa using hasSum_inv_sub_inv_shift 0
      have hb:∀ n:ℕ,‖LSeries.term (λ n:ℕ ↦ χ n) 3 (n+2)‖ ≤
          (1/2:ℝ)*(((n+1:ℝ)⁻¹)-((n+2:ℝ)⁻¹)):=by
        intro n
        rw [Qx (by omega),norm_div,Complex.norm_natCast_cpow_of_pos (by omega)]
        have h3:((3:ℂ).re)=3:=by norm_num
        rw [h3]
        have h1:‖χ (n+2:ℕ)‖ ≤ 1:=χ.norm_le_one _
        have h2:((n+2:ℕ):ℝ)^(3:ℝ)=((n+2:ℝ)^3):=by
          push_cast; exact Real.rpow_natCast _ 3
        rw [h2]
        have f8:(1:ℝ)/((n+2:ℝ)^3) ≤ (1/2:ℝ)*(((n+1:ℝ)⁻¹)-((n+2:ℝ)⁻¹)):=by
          have b3:((n+1:ℝ)⁻¹)-((n+2:ℝ)⁻¹)=1/((n+1:ℝ)*(n+2:ℝ)):=by
            field_simp; ring
          rw [b3,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
          have d07:2*((n+1:ℝ)*(n+2)) ≤ (n+2:ℝ)^3:=by
            have hsq:0 ≤ (n:ℝ)^2:=Qg _
            have ea:(0:ℝ) ≤ n:=QW n
            nlinarith
          linarith
        exact (XF h1 (by positivity)).trans f8
      calc ‖∑' n:ℕ,LSeries.term (λ n:ℕ ↦ χ n) 3 (n+2)‖
          ≤ ∑' n:ℕ,‖LSeries.term (λ n:ℕ ↦ χ n) 3 (n+2)‖:=Z4 k5.norm
        _ ≤ ∑' n:ℕ,(1/2:ℝ)*(((n+1:ℝ)⁻¹)-((n+2:ℝ)⁻¹)) :=
            k5.norm.tsum_le_tsum hb (u9.summable.mul_left _)
        _ = (1/2:ℝ) * ∑' n:ℕ,(((n+1:ℝ)⁻¹)-((n+2:ℝ)⁻¹)):=tsum_mul_left
        _ = 1/2:=by rw [u9.tsum_eq,mul_one]
    have rv:|(∑' n:ℕ,LSeries.term (λ n:ℕ ↦ χ n) 3 (n+2)).re| ≤ 1/2 :=
      (Zk _).trans fh
    linarith [(Zh.mp rv).1]
  have a4:∀ t:ℝ,1 ≤ t → (DirichletCharacter.LFunction χ (t:ℂ)).re ≠ 0:=by
    intro t ht c8
    have pb:(DirichletCharacter.LFunction χ (t:ℂ)).im=0 :=
      LFunction_im_eq_zero_of_real hχ i7 (by linarith)
    have h0:DirichletCharacter.LFunction χ (t:ℂ)=0:=Complex.ext c8 pb
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ:=χ) (Or.inl hχ) (by simpa using ht) h0
  by_contra d0
  push Not at d0
  have b7:(DirichletCharacter.LFunction χ (x:ℂ)).re < 0:=lt_of_le_of_ne d0 (a4 x hx)
  let g:ℝ → ℝ:=fun t => (DirichletCharacter.LFunction χ (t:ℂ)).re
  have n0:Continuous g :=
    Qw.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal)
  rcases le_total x 3 with hx3 | h3x
  · have ig:(0:ℝ)∈Set.Icc (g x) (g 3):=⟨b7.le,om.le⟩
    obtain ⟨t,ht,m3⟩:=intermediate_value_Icc hx3 n0.continuousOn ig
    exact a4 t (le_trans hx ht.1) m3
  · have ig:(0:ℝ)∈Set.Icc (g x) (g 3):=⟨b7.le,om.le⟩
    obtain ⟨t,ht,m3⟩:=intermediate_value_Icc' h3x n0.continuousOn ig
    exact a4 t (by linarith [ht.1]) m3
lemma riemannZeta_neg_of_Ioo {x:ℝ} (p3:0 < x) (an:x < 1) :
    (riemannZeta (x:ℂ)).im=0∧(riemannZeta (x:ℂ)).re < 0:=by
  let Φ:ZMod 2 → ℂ:=fun j => if j=0 then -1 else 1
  have wr:∑ j:ZMod 2,Φ j=0:=by
    rw [show (Finset.univ:Finset (ZMod 2)) = {0,1} by decide,Finset.sum_pair (by decide)]
    simp [Φ]
  have jz:Differentiable ℂ (ZMod.LFunction Φ):=fun s =>
    ZMod.differentiableAt_LFunction Φ s (Or.inr wr)
  have fp:∀   s:ℂ,1 < s.re → ZMod.LFunction Φ s=(1-(2:ℂ)^(1-s))*riemannZeta s:=by
    intro s hs
    rw [ZMod.LFunction_eq_LSeries Φ hs,← LSeries_one_eq_riemannZeta hs]
    have og:LSeriesSummable (1:ℕ → ℂ) s:=LSeriesSummable_one_iff.mpr hs
    have ma:∀       n:ℕ,LSeries.term (λ k:ℕ ↦ Φ k) s n =
        LSeries.term 1 s n-2*(if 2∣n then LSeries.term 1 s n else 0):=by
      intro n
      by_cases hn:n=0
      · subst hn; simp [LSeries.term_zero]
      · simp only [Qx hn,Pi.one_apply,Φ]
        by_cases h2:2∣n
        · have hz:(n:ZMod 2)=0:=(ZMod.natCast_eq_zero_iff n 2).mpr h2
          simp [h2,hz]; ring
        · have hz:(n:ZMod 2) ≠ 0:=fun h => h2 ((ZMod.natCast_eq_zero_iff n 2).mp h)
          simp [h2,hz]
    have js:∑'        n:ℕ,(if 2∣n then LSeries.term 1 s n else 0) =
        (2:ℂ)^(-s)*LSeries 1 s:=by
      have a0  : (∑' n:ℕ,if 2∣n then LSeries.term 1 s n else 0) =
          ∑' m:ℕ,LSeries.term 1 s (2*m):=by
        refine tsum_eq_tsum_of_ne_zero_bij (λ m ↦ 2*m.1) ?_ ?_ ?_
        · intro a b a5; dsimp only at a5; exact Subtype.ext (by omega)
        · intro n hn
          simp only [Function.mem_support,ne_eq] at hn
          by_cases h2:2∣n
          · obtain ⟨m,rfl⟩:=h2
            have hm:LSeries.term 1 s (2*m) ≠ 0:=by
              simpa [dvd_mul_right] using hn
            exact ⟨⟨m,hm⟩,rfl⟩
          · simp [h2] at hn
        · intro m; simp [dvd_mul_right]
      rw [a0,LSeries,← tsum_mul_left]
      congr 1; ext m
      by_cases hm:m=0
      · subst hm; simp [LSeries.term_zero]
      · rw [Qx (by omega),Qx hm]
        simp only [Pi.one_apply,Nat.cast_mul,Nat.cast_ofNat]
        have yu:((2:ℂ)*(m:ℂ))^s=(2:ℂ)^s*(m:ℂ)^s:=by
          have:=Complex.mul_cpow_ofReal_nonneg (a:=(2:ℝ)) (b:=(m:ℝ)) (by norm_num) (by positivity) (r:=s)
          simpa using this
        rw [yu,cpow_neg]
        ring
    have qf:Summable (λ n:ℕ ↦ if 2∣n then LSeries.term 1 s n else 0) :=
      Q8 og.norm (λ n ↦ by split_ifs <;> simp)
    rw [LSeries,show (λ n ↦ LSeries.term (λ k:ℕ ↦ Φ k) s n) =
        (λ n ↦ LSeries.term 1 s n-2*(if 2∣n then LSeries.term 1 s n else 0)) from funext ma,
      og.tsum_sub (qf.mul_left 2),tsum_mul_left,js]
    have zr:(2:ℂ)^(1-s)=2*(2:ℂ)^(-s):=by
      rw [ZE,Complex.cpow_add _ _ (by norm_num),cpow_one]
    rw [zr,LSeries]; ring
  have ml:∀       s:ℂ,s ≠ 1 → ZMod.LFunction Φ s=(1-(2:ℂ)^(1-s))*riemannZeta s:=by
    let U:Set ℂ:={s:ℂ | s ≠ 1}
    have m6:IsOpen U:=isOpen_ne
    have db:IsPreconnected U :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (1:ℂ)).isPreconnected
    have nv:AnalyticOnNhd ℂ (ZMod.LFunction Φ) U:=jz.differentiableOn.analyticOnNhd m6
    have nu:AnalyticOnNhd   ℂ (λ s ↦ (1-(2:ℂ)^(1-s))*riemannZeta s) U:=by
      refine DifferentiableOn.analyticOnNhd ?_ m6
      intro s hs
      have h1:DifferentiableAt ℂ (λ z:ℂ ↦ 1-(2:ℂ)^(1-z)) s :=
        (differentiableAt_const 1).sub ((differentiableAt_const (2:ℂ)).cpow
          ((differentiableAt_const 1).sub differentiableAt_id) (Or.inl (by norm_num)))
      exact (h1.mul (differentiableAt_riemannZeta hs)).differentiableWithinAt
    have x6:Set.EqOn (ZMod.LFunction Φ) (λ s ↦ (1-(2:ℂ)^(1-s))*riemannZeta s) U:=by
      refine nv.eqOn_of_preconnected_of_eventuallyEq nu db (show (2:ℂ) ≠ 1 by norm_num) ?_
      have bo:{z:ℂ | 1 < z.re} ∈ 𝓝 (2:ℂ) :=
        (isOpen_lt Zt Qw).mem_nhds (by simp)
      filter_upwards [bo] with z hz
      exact fp z hz
    exact λ s hs ↦ x6 hs
  have ce:(ZMod.LFunction       Φ (x:ℂ)).im=0∧0 < (ZMod.LFunction Φ (x:ℂ)).re:=by
    let g:ℂ → ℂ:=fun z => ∑' m:ℕ,(((2*m+1:ℕ):ℂ)^(-z)-((2*m+2:ℕ):ℂ)^(-z))
    let V:Set ℂ:={z:ℂ | 0 < z.re}
    have w8:IsOpen V:=isOpen_lt Zt Qw
    have x9:∀      (m:ℕ) (z:ℂ),0 < z.re →
        ‖((2*m+1:ℕ):ℂ)^(-z)-((2*m+2:ℕ):ℂ)^(-z)‖ ≤
          ‖z‖ * ((2*m+1:ℝ)^(-(z.re+1))):=fun m z hz => by
      simpa [Nat.cast_add,Nat.cast_mul] using norm_cpow_neg_sub_le (2*m) z hz
    have gz    : TendstoLocallyUniformlyOn (λ N z ↦ ∑ m∈Finset.range N,
        (((2*m+1:ℕ):ℂ)^(-z)-((2*m+2:ℕ):ℂ)^(-z))) g atTop V:=by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact w8]
      intro K hKV r4
      rcases K.eq_empty_or_nonempty with rfl | df
      · simp [tendstoUniformlyOn_empty]
      obtain ⟨z₀,kt,u6⟩:=r4.exists_isMinOn df Qw.continuousOn
      obtain ⟨z₁,a32,am⟩:=r4.exists_isMaxOn df continuous_norm.continuousOn
      set δ:=z₀.re
      have hδ:0 < δ:=hKV kt
      have ia:Summable (λ m:ℕ ↦ ‖z₁‖ * ((m+1:ℝ)^(-(δ+1)))) :=
        (summable_nat_add_one_rpow_neg (by linarith)).mul_left _
      refine tendstoUniformlyOn_tsum_nat ia λ m z dp ↦ ?_
      calc ‖((2 * m + 1:ℕ):ℂ)^(-z)-((2*m+2:ℕ):ℂ)^(-z)‖
          ≤ ‖z‖ * ((2*m+1:ℝ)^(-(z.re+1))):=x9 m z (lt_of_lt_of_le hδ (u6 dp))
        _ ≤ ‖z₁‖ * ((m+1:ℝ)^(-(δ+1))):=by
            refine mul_le_mul (am dp) ?_ (by positivity) (norm_nonneg _)
            calc ((2 * m+1:ℝ)^(-(z.re+1)))
                ≤ ((2*m+1:ℝ)^(-(δ+1))) :=
                  QE                               (by linarith [QW              (α:=ℝ) m])
                    (by have d0:z₀.re ≤ z.re:=u6 dp; dsimp only [δ]; linarith)
              _ ≤ ((m+1:ℝ)^(-(δ+1))) :=
                  QN (by positivity) (by linarith) (by linarith)
    have ci:DifferentiableOn     ℂ g V:=by
      refine gz.differentiableOn (Zf λ N ↦ ?_) w8
      refine XO λ m _ ↦ DifferentiableOn.sub ?_ ?_
      · intro z _; exact ((differentiableAt_const _).cpow differentiableAt_id.neg
          (Or.inl (by simp; positivity:0 < (((2*m+1:ℕ):ℂ)).re))).differentiableWithinAt
      · intro z _; exact ((differentiableAt_const _).cpow differentiableAt_id.neg
          (Or.inl (by simp; positivity:0 < (((2*m+2:ℕ):ℂ)).re))).differentiableWithinAt
    have cf:∀     z:ℂ,1 < z.re → ZMod.LFunction Φ z=g z:=by
      intro z hz
      rw [ZMod.LFunction_eq_LSeries Φ hz]
      have fk:=ZMod.LSeriesSummable_of_one_lt_re Φ hz
      have ai:Tendsto (λ N:ℕ ↦ ∑ k∈Finset.range (2*N+1),LSeries.term (λ n:ℕ ↦ Φ n) z k)
          atTop (𝓝 (LSeries (λ n:ℕ ↦ Φ n) z)) :=
        (fk.hasSum.tendsto_sum_nat).comp (tendsto_atTop_mono (λ N ↦ show N ≤ 2*N+1 by omega) tendsto_id)
      have fl:Summable (λ m:ℕ ↦ ((2*m+1:ℕ):ℂ)^(-z)-((2*m+2:ℕ):ℂ)^(-z)):=by
        refine Q8 ((summable_nat_add_one_rpow_neg (by linarith:1 < z.re+1)).mul_left ‖z‖) ?_
        intro m
        refine (x9 m z (by linarith)).trans (Qd ?_ (norm_nonneg z))
        exact QN (by positivity) (by linarith) (by linarith)
      have fw:∀    N:ℕ,∑ k∈Finset.range (2*N+1),LSeries.term (λ n:ℕ ↦ Φ n) z k =
          ∑ m∈Finset.range N,(((2*m+1:ℕ):ℂ)^(-z)-((2*m+2:ℕ):ℂ)^(-z)):=by
        intro N
        induction N with
        | zero => simp [LSeries.term_zero]
        | succ N ih =>
          rw [show 2*(N+1)+1=(2*N+1)+1+1 by omega,
            Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ]
          have h1:LSeries.term (λ n:ℕ ↦ Φ n) z (2*N+1)=((2*N+1:ℕ):ℂ)^(-z):=by
            rw [Qx (by omega)]
            have u7:((2*N+1:ℕ):ZMod 2) ≠ 0:=by
              rw [ne_eq,ZMod.natCast_eq_zero_iff]; omega
            dsimp only [Φ]
            rw [QM u7,cpow_neg,one_div]
          have h2:LSeries.term (λ n:ℕ ↦ Φ n) z (2*N+1+1) = -((2*N+2:ℕ):ℂ)^(-z):=by
            rw [show 2*N+1+1=2*N+2 by omega,Qx (by omega)]
            have z7:((2*N+2:ℕ):ZMod 2)=0:=by
              rw [ZMod.natCast_eq_zero_iff]; omega
            dsimp only [Φ]
            rw [Zz z7,cpow_neg,neg_div,one_div]
          rw [h1,h2]; ring
      simp_rw [fw] at ai
      exact Ww ai fl.hasSum.tendsto_sum_nat
    have vk:IsPreconnected V:=Convex.isPreconnected λ a ha b hb u v hu hv oa ↦ by
      simp only [V,Set.mem_ofPred_eq,add_re,real_smul,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at ha hb ⊢
      rcases lt_or_eq_of_le hu with z8 | rfl <;> nlinarith
    have b13:ZMod.LFunction  Φ (x:ℂ)=g (x:ℂ):=by
      have x6:=(jz.differentiableOn.analyticOnNhd w8).eqOn_of_preconnected_of_eventuallyEq
        (ci.analyticOnNhd w8) vk (show (2:ℂ)∈V by simp [V])
        (Filter.eventually_of_mem ((isOpen_lt Zt Qw).mem_nhds (by simp))
          λ z hz ↦ cf z hz)
      exact x6 (show (x:ℂ)∈V by simpa [V] using p3)
    rw [b13]
    have fj:Summable (λ m:ℕ ↦ ((2*m+1:ℕ):ℂ)^(-(x:ℂ))-((2*m+2:ℕ):ℂ)^(-(x:ℂ))):=by
      refine Q8 ((summable_nat_add_one_rpow_neg (by linarith:1 < x+1)).mul_left ‖(x:ℂ)‖) ?_
      intro m
      refine (x9 m (x:ℂ) (by simpa using p3)).trans (Qd ?_ (norm_nonneg _))
      simp only [ofReal_re]
      exact QN (by positivity) (by linarith) (by linarith)
    have y3:∀ m:ℕ,(((2*m+1:ℕ):ℂ)^(-(x:ℂ))-((2*m+2:ℕ):ℂ)^(-(x:ℂ))) =
        ((((2*m+1:ℝ)^(-x)-(2*m+2:ℝ)^(-x):ℝ)):ℂ):=by
      intro m
      rw [← ofReal_natCast,← ofReal_natCast,← ofReal_neg,← ofReal_cpow (by positivity),
        ← ofReal_cpow (by positivity),← ofReal_sub]
      push_cast; rfl
    have z9:∀ m:ℕ,0 < ((2*m+1:ℝ)^(-x)-(2*m+2:ℝ)^(-x)):=by
      intro m
      rw [sub_pos]
      exact Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (by linarith)
    constructor
    · rw [Complex.im_tsum fj]
      simp_rw [y3,ofReal_im]
      simp
    · rw [Complex.re_tsum fj]
      have y1:Summable (λ m:ℕ ↦ ((2*m+1:ℝ)^(-x)-(2*m+2:ℝ)^(-x))):=by
        have:=Complex.reCLM.summable fj
        simp_rw [Complex.reCLM_apply,y3,ofReal_re] at this
        exact this
      have wp:(∑' m:ℕ,((((2*m+1:ℕ):ℂ)^(-(x:ℂ))-((2*m+2:ℕ):ℂ)^(-(x:ℂ)))).re) =
          ∑' m:ℕ,((2*m+1:ℝ)^(-x)-(2*m+2:ℝ)^(-x)):=by
        congr 1; ext m; rw [y3,ofReal_re]
      rw [wp]
      exact y1.tsum_pos (λ m ↦ (z9 m).le) 0 (z9 0)
  have a34:(x:ℂ) ≠ 1:=by exact_mod_cast an.ne
  have a0:=ml (x:ℂ) a34
  have cb:(1-(2:ℂ)^(1-(x:ℂ)))=((1-(2:ℝ)^(1-x):ℝ):ℂ):=by
    rw [← ofReal_one,← ofReal_sub,show (2:ℂ)=((2:ℝ):ℂ) by norm_num,
      ← ofReal_cpow (by norm_num:(0:ℝ) ≤ 2),ofReal_sub,ofReal_one]
  have a89:1-(2:ℝ)^(1-x) < 0:=by
    have:(1:ℝ) < (2:ℝ)^(1-x):=WE (by norm_num) (by linarith)
    linarith
  rw [cb] at a0
  have bw:=congrArg Complex.im a0
  have rx:=congrArg Complex.re a0
  simp only [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,mul_re,sub_zero] at bw rx
  rw [ce.1] at bw
  have ku:(riemannZeta (x:ℂ)).im=0:=by
    rcases mul_eq_zero.mp bw.symm with h | h
    · linarith
    · exact h
  have x8:(riemannZeta (x:ℂ)).re < 0:=by nlinarith [ce.2]
  exact ⟨ku,x8⟩
noncomputable def zetaTimesSubOne (z:ℂ):ℂ :=
  Function.update (λ w:ℂ ↦ (w-1)*riemannZeta w) 1 1 z
lemma differentiable_zetaTimesSubOne:Differentiable ℂ zetaTimesSubOne:=by
  have n0:ContinuousAt zetaTimesSubOne 1:=by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have b9:zetaTimesSubOne =ᶠ[𝓝[≠] (1:ℂ)] λ w ↦ (w-1)*riemannZeta w:=by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact Xb hw _ _
    have od:Tendsto zetaTimesSubOne (𝓝[≠] (1:ℂ)) (𝓝 1) :=
      riemannZeta_residue_one.congr' b9.symm
    rw [Metric.tendsto_nhdsWithin_nhds] at od
    obtain ⟨δ,hδ,zb⟩:=od ε hε
    refine ⟨δ,hδ,λ w hw ↦ ?_⟩
    rw [show zetaTimesSubOne 1=1 from Wu 1 1 _]
    by_cases h1:w=1
    · subst h1; simp [zetaTimesSubOne,hε]
    · exact zb h1 hw
  have nn:DifferentiableOn ℂ zetaTimesSubOne (Set.univ \ {1}):=by
    intro z hz
    have a4:z ≠ 1:=by simpa using hz.2
    have b9:zetaTimesSubOne =ᶠ[𝓝 z] λ w ↦ (w-1)*riemannZeta w:=by
      filter_upwards [isOpen_ne.mem_nhds a4] with w hw
      exact Xb hw _ _
    have hd:DifferentiableAt ℂ (λ w ↦ (w-1)*riemannZeta w) z :=
      (differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta a4)
    exact (hd.congr_of_eventuallyEq b9).differentiableWithinAt
  have qp:DifferentiableOn ℂ zetaTimesSubOne Set.univ :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff Filter.univ_mem).mp ⟨nn,n0⟩
  exact differentiableOn_univ.mp qp
lemma zetaTimesSubOne_one:zetaTimesSubOne 1=1:=Wu 1 1 _
lemma zetaTimesSubOne_ne_one {z:ℂ} (hz:z ≠ 1) :
    zetaTimesSubOne z=(z-1)*riemannZeta z:=Xb hz _ _
lemma exists_zeta_sphere_bound :
    ∃ C₀:ℝ,1 ≤ C₀ ∧ ∀ z∈Metric.sphere (2:ℂ) (3/2:ℝ),‖riemannZeta z‖ ≤ C₀:=by
  have n1:IsCompact (Metric.sphere (2:ℂ) (3/2:ℝ)):=isCompact_sphere _ _
  have a4:(Metric.sphere (2:ℂ) (3/2:ℝ)).Nonempty :=
    NormedSpace.sphere_nonempty.mpr (by norm_num)
  have n0:ContinuousOn (λ z ↦ ‖riemannZeta z‖) (Metric.sphere (2:ℂ) (3/2:ℝ)):=by
    refine ContinuousOn.norm λ z hz ↦ ?_
    have u7:z ≠ 1:=by
      intro h
      rw [h,Metric.mem_sphere,dist_eq_norm] at hz
      norm_num at hz
    exact (differentiableAt_riemannZeta u7).continuousAt.continuousWithinAt
  obtain ⟨z₀,_,a68⟩:=n1.exists_isMaxOn a4 n0
  exact ⟨max 1 ‖riemannZeta z₀‖,le_max_left _ _,λ z hz ↦ (a68 hz).trans (le_max_right _ _)⟩
lemma conv4_prime_pow_nonneg (x y:ℝ) (hx:x=0∨x=1∨x = -1) (hy:y=0∨y=1∨y = -1)
    (k:ℕ) :
    0 ≤ ∑ a∈Finset.range (k+1),∑ b∈Finset.range (k+1-a),
      ∑ c∈Finset.range (k+1-a-b),x^a*y^b*(x*y)^c:=by
  have wk:∀   m:ℕ,0 ≤ ∑ j∈Finset.range (m+1),(-1:ℝ)^j:=by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rcases Qv m with ⟨r,rfl⟩ | ⟨r,rfl⟩
      · have:∑ j∈Finset.range (r+r+1+1),(-1:ℝ)^j=0:=by
          clear ih
          induction r with
          | zero => simp [Finset.sum_range_succ]
          | succ r ih' =>
            rw [show (r+1)+(r+1)+1+1=(r+r+1+1)+1+1 by omega,
              Finset.sum_range_succ,Finset.sum_range_succ,ih']
            have h1:(-1:ℝ)^(r+r+1+1)=1:=by
              rw [show r+r+1+1=2*(r+1) by omega,pow_mul]; norm_num
            have h2:(-1:ℝ)^(r+r+1+1+1) = -1:=by
              rw [pow_succ,h1]; norm_num
            linarith
        linarith
      · rw [Finset.sum_range_succ]
        have h1:(-1:ℝ)^(2*r+1+1)=1:=by
          rw [show 2*r+1+1=2*(r+1) by omega,pow_mul]; norm_num
        linarith
  have kz:∀       m:ℕ,
      (∑ b∈Finset.range (m+1),∑ c∈Finset.range (m+1-b),(-1:ℝ)^(b+c)) =
        if Even m then ((m/2+1:ℕ):ℝ) else -((m/2+1:ℕ):ℝ):=by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have c4:(∑     b∈Finset.range (m+2),∑ c∈Finset.range (m+2-b),(-1:ℝ)^(b+c)) =
          (∑ b∈Finset.range (m+1),∑ c∈Finset.range (m+1-b),(-1:ℝ)^(b+c)) +
          ((m+2:ℕ):ℝ)*(-1:ℝ)^(m+1):=by
        rw [Finset.sum_range_succ]
        have ye:∑ c∈Finset.range (m+2-(m+1)),(-1:ℝ)^((m+1)+c)=(-1:ℝ)^(m+1):=by
          rw [show m+2-(m+1)=1 by omega]; simp
        rw [ye]
        have uf:∑ b∈Finset.range (m+1),∑ c∈Finset.range (m+2-b),(-1:ℝ)^(b+c) =
            (∑ b∈Finset.range (m+1),∑ c∈Finset.range (m+1-b),(-1:ℝ)^(b+c)) +
            ∑ _b∈Finset.range (m+1),(-1:ℝ)^(m+1):=by
          rw [← Finset.sum_add_distrib]
          refine Qb rfl λ b hb ↦ ?_
          rw [Finset.mem_range] at hb
          rw [show m+2-b=(m+1-b)+1 by omega,Finset.sum_range_succ]
          congr 1; congr 1; omega
        rw [uf,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        push_cast; ring
      rw [c4,ih]
      rcases Qv m with ⟨r,rfl⟩ | ⟨r,rfl⟩
      · have b9:Even (r+r):=⟨r,rfl⟩
        have c1:¬ Even (r+r+1):=by intro ⟨t,ht⟩; omega
        rw [Zz b9,QM c1]
        have hp:(-1:ℝ)^(r+r+1) = -1:=by
          rw [pow_succ,show r+r=2*r by omega,pow_mul]; norm_num
        rw [hp,show (r+r)/2=r by omega,show (r+r+1)/2=r by omega]
        push_cast; ring
      · have c1:¬ Even (2*r+1):=by intro ⟨t,ht⟩; omega
        have b9:Even (2*r+1+1):=⟨r+1,by omega⟩
        rw [QM c1,Zz b9]
        have hp:(-1:ℝ)^(2*r+1+1)=1:=by
          rw [show 2*r+1+1=2*(r+1) by omega,pow_mul]; norm_num
        rw [hp,show (2*r+1)/2=r by omega,show (2*r+1+1)/2=r+1 by omega]
        push_cast; ring
  have n3:∀          n:ℕ,
      0 ≤ ∑ a∈Finset.range (n+1),∑ b∈Finset.range (n+1-a),
        ∑ c∈Finset.range (n+1-a-b),(-1:ℝ)^(b+c):=by
    intro n
    have i4:(∑   a∈Finset.range (n+1),∑ b∈Finset.range (n+1-a),
        ∑ c∈Finset.range (n+1-a-b),(-1:ℝ)^(b+c)) =
        ∑ m ∈ Finset.range (n+1),
          (if Even m then ((m/2+1:ℕ):ℝ) else -((m/2+1:ℕ):ℝ)):=by
      rw [← Zx (λ m ↦
        if Even m then ((m/2+1:ℕ):ℝ) else -((m/2+1:ℕ):ℝ)) (n+1)]
      refine Qb rfl λ a ha ↦ ?_
      rw [Finset.mem_range] at ha
      have hm:n+1-1-a=n-a:=by omega
      rw [hm,← kz (n-a)]
      have a74:n-a+1=n+1-a:=by omega
      rw [a74]
    rw [i4]
    have i3:∀   n:ℕ,(∑ m∈Finset.range (n+1),
        (if Even m then ((m/2+1:ℕ):ℝ) else -((m/2+1:ℕ):ℝ))) =
        if Even n then ((n/2+1:ℕ):ℝ) else 0:=by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ,ih]
        rcases Qv m with ⟨r,rfl⟩ | ⟨r,rfl⟩
        · have b9:Even (r+r):=⟨r,rfl⟩
          have c1:¬ Even (r+r+1):=by intro ⟨t,ht⟩; omega
          simp only [b9,c1,↓reduceIte,show (r+r)/2=r by omega,show (r+r+1)/2=r by omega]
          ring
        · have c1:¬ Even (2*r+1):=by intro ⟨t,ht⟩; omega
          have b9:Even (2*r+1+1):=⟨r+1,by omega⟩
          simp only [b9,c1,↓reduceIte]
          ring
    rw [i3 n]
    split_ifs <;> positivity
  have m9:∀        f:ℕ → ℕ → ℕ → ℝ,
      (∑ a∈Finset.range (k+1),∑ b∈Finset.range (k+1-a),
        ∑ c∈Finset.range (k+1-a-b),f a b c) =
      ∑ p ∈ ((Finset.range (k+1) ×ˢ Finset.range (k+1)) ×ˢ Finset.range (k+1)).filter
        (λ p ↦ p.1.1+p.1.2+p.2 ≤ k),f p.1.1 p.1.2 p.2:=by
    intro f
    rw [WA,Finset.sum_product,Finset.sum_product]
    refine Qb rfl λ a ha ↦ ?_
    rw [Finset.mem_range] at ha
    rw [← ZM (show Finset.range (k+1-a) ⊆ Finset.range (k+1) by
      intro x hx; rw [Finset.mem_range] at hx ⊢; omega)]
    · refine Qb rfl λ b hb ↦ ?_
      rw [Finset.mem_range] at hb
      rw [← ZM (show Finset.range (k+1-a-b) ⊆ Finset.range (k+1) by
        intro x hx; rw [Finset.mem_range] at hx ⊢; omega)]
      · refine Qb rfl λ c hc ↦ ?_
        rw [Finset.mem_range] at hc
        dsimp only; rw [if_pos (by omega)]
      · intro c hc ec
        rw [Finset.mem_range] at hc ec
        dsimp only; rw [if_neg (by omega)]
    · intro b hb hnb
      rw [Finset.mem_range] at hb hnb
      refine QA λ c _ ↦ by dsimp only; rw [if_neg (by omega)]
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · refine Qz λ a _ ↦ Qz λ b _ ↦ Qz λ c _ ↦ by positivity
  · refine Qz λ a _ ↦ Qz λ b _ ↦ Qz λ c _ ↦ by positivity
  · have i4:(∑ a∈Finset.range (k+1),∑ b∈Finset.range (k+1-a),
        ∑ c∈Finset.range (k+1-a-b),(0:ℝ)^a*(-1:ℝ)^b*(0 * -1:ℝ)^c) =
        ∑ b∈Finset.range (k+1),(-1:ℝ)^b:=by
      rw [Q0 0]
      · simp only [pow_zero,one_mul,Nat.sub_zero,zero_mul]
        refine Qb rfl λ b hb ↦ ?_
        rw [Q0 0]
        · simp
        · intro c _ vb; simp [zero_pow vb]
        · intro h0; exfalso; apply h0; rw [Finset.mem_range] at hb ⊢; omega
      · intro a _ pw
        refine QA λ b _ ↦ QA λ c _ ↦ by simp [zero_pow pw]
      · intro h0; exfalso; exact h0 (Qs.mpr (XT k))
    rw [i4]; exact wk k
  · refine Qz λ a _ ↦ Qz λ b _ ↦ Qz λ c _ ↦ by positivity
  · refine Qz λ a _ ↦ Qz λ b _ ↦ Qz λ c _ ↦ by positivity
  ·
    convert n3 k using 1
    refine Qb rfl λ a _ ↦ Qb rfl λ b _ ↦ Qb rfl λ c _ ↦ ?_
    rw [one_pow,one_mul,one_mul,pow_add]
  ·
    have i4:(∑ a∈Finset.range (k+1),∑ b∈Finset.range (k+1-a),
        ∑ c∈Finset.range (k+1-a-b),(-1:ℝ)^a*(0:ℝ)^b*(-1*0:ℝ)^c) =
        ∑ a∈Finset.range (k+1),(-1:ℝ)^a:=by
      refine Qb rfl λ a ha ↦ ?_
      rw [Q0 0]
      · simp only [pow_zero,mul_one,Nat.sub_zero,mul_zero]
        rw [Q0 0]
        · simp
        · intro c _ vb; simp [zero_pow vb]
        · intro h0; exfalso; apply h0; rw [Finset.mem_range] at ha ⊢; omega
      · intro b _ i2
        refine QA λ c _ ↦ by simp [zero_pow i2]
      · intro h0; exfalso; apply h0; rw [Finset.mem_range] at ha ⊢; omega
    rw [i4]; exact wk k
  ·
    have fi:(∑    a∈Finset.range (k+1),∑ b∈Finset.range (k+1-a),
        ∑ c∈Finset.range (k+1-a-b),(-1:ℝ)^a*(1:ℝ)^b*(-1*1:ℝ)^c) =
        ∑ a ∈ Finset.range (k+1),∑ b∈Finset.range (k+1-a),
          ∑ c∈Finset.range (k+1-a-b),(-1:ℝ)^(b+c):=by
      rw [m9,m9]
      refine Zc (λ p _ ↦ ((p.1.2,p.1.1),p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hp ⊢; omega
      · intro p₁ _ p₂ _ a0
        rcases p₁ with ⟨⟨a₁,b₁⟩,c₁⟩; rcases p₂ with ⟨⟨a₂,b₂⟩,c₂⟩
        simp only [Prod.mk.injEq] at a0
        obtain ⟨⟨rfl,rfl⟩,rfl⟩:=a0; rfl
      · intro q hq
        simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hq
        exact ⟨((q.1.2,q.1.1),q.2),by simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range]; omega,rfl⟩
      · intro p _; simp [pow_add]
    rw [fi]; exact n3 k
  ·
    have fo:(∑   a∈Finset.range (k+1),∑ b∈Finset.range (k+1-a),
        ∑ c∈Finset.range (k+1-a-b),(-1:ℝ)^a*(-1:ℝ)^b*(-1 * -1:ℝ)^c) =
        ∑ a ∈ Finset.range (k+1),∑ b∈Finset.range (k+1-a),
          ∑ c∈Finset.range (k+1-a-b),(-1:ℝ)^(b+c):=by
      rw [m9,m9]
      refine Zc (λ p _ ↦ ((p.2,p.1.1),p.1.2)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hp ⊢; omega
      · intro p₁ _ p₂ _ a0
        rcases p₁ with ⟨⟨a₁,b₁⟩,c₁⟩; rcases p₂ with ⟨⟨a₂,b₂⟩,c₂⟩
        simp only [Prod.mk.injEq] at a0
        obtain ⟨⟨rfl,rfl⟩,rfl⟩:=a0; rfl
      · intro q hq
        simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hq
        exact ⟨((q.1.2,q.2),q.1.1),by simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range]; omega,rfl⟩
      · intro p _; simp [show (-1:ℝ) * -1=1 by norm_num,pow_add]
    rw [fo]; exact n3 k
private noncomputable def charToAF {N:ℕ} (χ:DirichletCharacter ℂ N):ArithmeticFunction ℂ :=
  ⟨λ n ↦ if n=0 then 0 else χ n,by simp⟩
private lemma charToAF_isMultiplicative {N:ℕ} (χ:DirichletCharacter ℂ N) :
    (charToAF χ).IsMultiplicative:=by
  refine ⟨by simp [charToAF],λ {m n} _ ↦ ?_⟩
  by_cases hm:m=0
  · subst hm; simp [charToAF]
  · by_cases hn:n=0
    · subst hn; simp [charToAF]
    · have hmn:m*n ≠ 0:=mul_ne_zero hm hn
      simp [charToAF,hm,hn,hmn,map_mul]
private lemma charToAF_LSeries_eq {N:ℕ} (χ:DirichletCharacter ℂ N) (z:ℂ) :
    LSeries (charToAF χ ·) z=LSeries (λ n:ℕ ↦ χ n) z:=by
  refine LSeries_congr ?_ z
  intro n hn
  simp [charToAF,hn]
private lemma charToAF_LSeriesSummable {N:ℕ} [NeZero N] (χ:DirichletCharacter ℂ N)
    {z:ℂ} (hz:1 < z.re):LSeriesSummable (charToAF χ ·) z:=by
  refine (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz).congr λ n ↦ ?_
  by_cases hn:n=0
  · subst hn; simp [LSeries.term_zero]
  · simp [charToAF,hn]
private noncomputable def estChi3 {q₁ q₂:ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁:DirichletCharacter ℂ q₁) (χ₂:DirichletCharacter ℂ q₂) :
    DirichletCharacter ℂ (q₁*q₂) :=
  DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁ *
  DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂
private noncomputable def estConv {q₁ q₂:ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁:DirichletCharacter ℂ q₁) (χ₂:DirichletCharacter ℂ q₂) :
    ArithmeticFunction ℂ :=
  (ArithmeticFunction.zeta:ArithmeticFunction ℂ) *
    charToAF χ₁*charToAF χ₂*charToAF (estChi3 χ₁ χ₂)
private lemma zetaAF_LSeriesSummable {z:ℂ} (hz:1 < z.re) :
    LSeriesSummable (λ n ↦ (ArithmeticFunction.zeta:ArithmeticFunction ℂ) n) z:=by
  refine (LSeriesSummable_one_iff.mpr hz).congr λ n ↦ ?_
  by_cases hn:n=0
  · subst hn; simp [LSeries.term_zero]
  · simp [Qx hn,ArithmeticFunction.zeta_apply,hn,one_div]
private lemma zetaAF_LSeries_eq {z:ℂ} (hz:1 < z.re) :
    LSeries (λ n ↦ (ArithmeticFunction.zeta:ArithmeticFunction ℂ) n) z=riemannZeta z:=by
  rw [← LSeries_one_eq_riemannZeta hz]
  refine LSeries_congr ?_ z
  intro n hn
  simp [ArithmeticFunction.zeta_apply,hn]
private lemma estChi3_prime {q₁ q₂:ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁:DirichletCharacter ℂ q₁) (χ₂:DirichletCharacter ℂ q₂)
    {p:ℕ} (hp:p.Prime) :
    estChi3 χ₁ χ₂ p=χ₁ p*χ₂ p:=by
  have:NeZero (q₁*q₂):=⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  dsimp only [estChi3]
  rw [Xy]
  by_cases h1:p∣q₁
  · have ct:χ₁ p=0:=χ₁.map_nonunit (by
      rw [ZMod.isUnit_iff_coprime]
      intro a1
      have:=Xg (dvd_refl p) h1
      rw [a1] at this
      exact hp.not_dvd_one this)
    have va:DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁ p=0 :=
      (DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁).map_nonunit (by
        rw [ZMod.isUnit_iff_coprime]
        intro a1
        have:=Xg (dvd_refl p) (Qq h1 q₂)
        rw [a1] at this
        exact hp.not_dvd_one this)
    rw [ct,va,zero_mul,zero_mul]
  · by_cases h2:p∣q₂
    · have cs:χ₂ p=0:=χ₂.map_nonunit (by
        rw [ZMod.isUnit_iff_coprime]
        intro a1
        have:=Xg (dvd_refl p) h2
        rw [a1] at this
        exact hp.not_dvd_one this)
      have va:DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂ p=0 :=
        (DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂).map_nonunit (by
          rw [ZMod.isUnit_iff_coprime]
          intro a1
          have:=Xg (dvd_refl p) (Qj h2 q₁)
          rw [a1] at this
          exact hp.not_dvd_one this)
      rw [cs,va,mul_zero,mul_zero]
    · have a1:Nat.Coprime p (q₁*q₂) :=
        (hp.coprime_iff_not_dvd.mpr h1).mul_right (hp.coprime_iff_not_dvd.mpr h2)
      have hu:IsUnit ((p:ℕ):ZMod (q₁*q₂)):=(ZMod.isUnit_iff_coprime p (q₁*q₂)).mpr a1
      have sh:((p:ℕ):ZMod (q₁*q₂))=(hu.unit:ZMod (q₁*q₂)):=hu.unit_spec.symm
      rw [sh,DirichletCharacter.changeLevel_eq_cast_of_dvd χ₁ (dvd_mul_right q₁ q₂) hu.unit,
        DirichletCharacter.changeLevel_eq_cast_of_dvd χ₂ (dvd_mul_left q₂ q₁) hu.unit,
        ← sh,ZMod.cast_natCast (dvd_mul_right q₁ q₂) p,ZMod.cast_natCast (dvd_mul_left q₂ q₁) p]
private lemma estConv_isMultiplicative {q₁ q₂:ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁:DirichletCharacter ℂ q₁) (χ₂:DirichletCharacter ℂ q₂) :
    (estConv χ₁ χ₂).IsMultiplicative:=by
  have hz:((ArithmeticFunction.zeta:ArithmeticFunction ℂ)).IsMultiplicative:=by
    refine ⟨by simp [ArithmeticFunction.zeta_apply],λ {m n} _ ↦ ?_⟩
    by_cases hm:m=0
    · subst hm; simp [ArithmeticFunction.zeta_apply]
    · by_cases hn:n=0
      · subst hn; simp [ArithmeticFunction.zeta_apply]
      · simp [ArithmeticFunction.zeta_apply,hm,hn,mul_ne_zero]
  exact ((hz.mul (charToAF_isMultiplicative χ₁)).mul
    (charToAF_isMultiplicative χ₂)).mul (charToAF_isMultiplicative (estChi3 χ₁ χ₂))
private lemma estConv_prime_pow_nonneg {q₁ q₂:ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁:DirichletCharacter ℂ q₁) (χ₂:DirichletCharacter ℂ q₂)
    (f3:χ₁^2=1) (f7:χ₂^2=1) {p:ℕ} (hp:p.Prime) (k:ℕ) :
    0 ≤ estConv χ₁ χ₂ (p^k):=by
  let χ₃:=estChi3 χ₁ χ₂
  have h1:∀ (f g:ArithmeticFunction ℂ) (m:ℕ),
      (f*g) (p^m) = ∑ i∈Finset.range (m+1),f (p^i)*g (p^(m-i)):=by
    intro f g m
    rw [ArithmeticFunction.mul_apply]
    symm
    refine Zc (λ i _ ↦ (p^i,p^(m-i))) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Nat.mem_divisorsAntidiagonal]
      exact ⟨by rw [← pow_add,show i+(m-i)=m by omega],Qu m hp.ne_zero⟩
    · intro i₁ _ i₂ _ a0
      have a87:p^i₁=p^i₂:=congrArg Prod.fst a0
      exact Zb hp.two_le a87
    · intro x hx
      rw [Nat.mem_divisorsAntidiagonal] at hx
      obtain ⟨i,pb,an⟩:=(Nat.dvd_prime_pow hp).mp ⟨x.2,hx.1.symm⟩
      have ds:x.2=p^(m-i):=by
        apply mul_left_cancel₀ (Qu i hp.ne_zero)
        rw [← an,hx.1,an,← pow_add,show i+(m-i)=m by omega]
      exact ⟨i,Qs.mpr (by omega),Prod.ext an.symm ds.symm⟩
    · intro _ _; rfl
  have i3:∀ {N:ℕ} (χ:DirichletCharacter ℂ N) (m:ℕ),
      charToAF χ (p^m)=(χ p)^m:=fun {N} χ m => by
    simp [charToAF,hp.ne_zero,map_pow]
  have av:∀     m:ℕ,((ArithmeticFunction.zeta:ArithmeticFunction ℂ)*charToAF χ₁) (p^m) =
      ∑ i∈Finset.range (m+1),(χ₁ p)^i:=fun m => by
    rw [h1]
    have mi:∑ i∈Finset.range (m+1),(ArithmeticFunction.zeta:ArithmeticFunction ℂ) (p^i) *
        charToAF χ₁ (p^(m-i)) = ∑ i∈Finset.range (m+1),(χ₁ p)^(m-i):=by
      refine Qb rfl λ i _ ↦ ?_
      rw [i3]; simp [ArithmeticFunction.zeta_apply,hp.ne_zero]
    rw [mi]; exact Zx (λ i ↦ (χ₁ p)^i) (m+1)
  have ro     : ∀ m:ℕ,(((ArithmeticFunction.zeta:ArithmeticFunction ℂ)*charToAF χ₁) *
      charToAF χ₂) (p^m) =
      ∑ i∈Finset.range (m+1),∑ j∈Finset.range (m+1-i),(χ₁ p)^i*(χ₂ p)^j:=fun m => by
    rw [h1]
    have mi   : ∑ j∈Finset.range (m+1),
        ((ArithmeticFunction.zeta:ArithmeticFunction ℂ)*charToAF χ₁) (p^j) *
          charToAF χ₂ (p^(m-j)) =
        ∑ j∈Finset.range (m+1),∑ i∈Finset.range (m-j+1),(χ₁ p)^i*(χ₂ p)^j:=by
      have hr:=Zx (λ j ↦
        ((ArithmeticFunction.zeta:ArithmeticFunction ℂ)*charToAF χ₁) (p^(m-j)) *
          charToAF χ₂ (p^j)) (m+1)
      calc ∑ j ∈ Finset.range (m+1),
            ((ArithmeticFunction.zeta:ArithmeticFunction ℂ)*charToAF χ₁) (p^j) *
              charToAF χ₂ (p^(m-j))
          = ∑ j ∈ Finset.range (m+1),
              ((ArithmeticFunction.zeta:ArithmeticFunction ℂ)*charToAF χ₁) (p^(m-(m+1-1-j))) *
                charToAF χ₂ (p^(m+1-1-j)):=by
              refine Qb rfl λ j hj ↦ ?_
              rw [Finset.mem_range] at hj
              rw [show m+1-1-j=m-j by omega,show m-(m-j)=j by omega]
        _ = ∑ j ∈ Finset.range (m+1),
              ((ArithmeticFunction.zeta:ArithmeticFunction ℂ)*charToAF χ₁) (p^(m-j)) *
                charToAF χ₂ (p^j):=hr
        _ = ∑ j∈Finset.range (m+1),∑ i∈Finset.range (m-j+1),(χ₁ p)^i*(χ₂ p)^j :=
              Qb rfl λ j _ ↦ by rw [av,i3,QT]
    rw [mi,Finset.sum_sigma',Finset.sum_sigma']
    refine Zc (λ q _ ↦ ⟨q.2,q.1⟩) ?_ ?_ ?_ ?_
    · intro q hq; simp only [Finset.mem_sigma,Finset.mem_range] at hq ⊢; omega
    · intro q₁ _ q₂ _ a0; rcases q₁ with ⟨a₁,b₁⟩; rcases q₂ with ⟨a₂,b₂⟩
      simp only [X3,WC] at a0; obtain ⟨rfl,rfl⟩:=a0; rfl
    · intro q hq; simp only [Finset.mem_sigma,Finset.mem_range] at hq
      exact ⟨⟨q.2,q.1⟩,by simp only [Finset.mem_sigma,Finset.mem_range]; omega,rfl⟩
    · intro _ _; rfl
  have kd        : estConv χ₁ χ₂ (p^k) =
      ∑ i ∈ Finset.range (k+1),∑ j∈Finset.range (k+1-i),
        ∑ l∈Finset.range (k+1-i-j),(χ₁ p)^i*(χ₂ p)^j*(χ₃ p)^l:=by
    dsimp only [estConv]; rw [h1]
    have h3 : ∑ l ∈ Finset.range (k+1),
        (((ArithmeticFunction.zeta:ArithmeticFunction ℂ)*charToAF χ₁) *
          charToAF χ₂) (p^l)*charToAF χ₃ (p^(k-l)) =
        ∑ l ∈ Finset.range (k+1),∑ i∈Finset.range (k-l+1),
          ∑ j∈Finset.range (k-l+1-i),(χ₁ p)^i*(χ₂ p)^j*(χ₃ p)^l:=by
      have hr:=Zx (λ l ↦
        (((ArithmeticFunction.zeta:ArithmeticFunction ℂ)*charToAF χ₁) *
          charToAF χ₂) (p^(k-l))*charToAF χ₃ (p^l)) (k+1)
      calc ∑ l ∈ Finset.range (k+1),
            (((ArithmeticFunction.zeta:ArithmeticFunction ℂ)*charToAF χ₁) *
              charToAF χ₂) (p^l)*charToAF χ₃ (p^(k-l))
          = ∑ l ∈ Finset.range (k+1),
              (((ArithmeticFunction.zeta:ArithmeticFunction ℂ)*charToAF χ₁) *
                charToAF χ₂) (p^(k-(k+1-1-l)))*charToAF χ₃ (p^(k+1-1-l)):=by
              refine Qb rfl λ l hl ↦ ?_
              rw [Finset.mem_range] at hl
              rw [show k+1-1-l=k-l by omega,show k-(k-l)=l by omega]
        _ = ∑ l ∈ Finset.range (k+1),
              (((ArithmeticFunction.zeta:ArithmeticFunction ℂ)*charToAF χ₁) *
                charToAF χ₂) (p^(k-l))*charToAF χ₃ (p^l):=hr
        _ = ∑ l ∈ Finset.range (k+1),∑ i∈Finset.range (k-l+1),
              ∑ j∈Finset.range (k-l+1-i),(χ₁ p)^i*(χ₂ p)^j*(χ₃ p)^l :=
              Qb               rfl λ   l _ ↦  by
                rw [ro,i3,QT]
                exact Qb rfl λ i _ ↦ QT _ _ _
    rw [h3]
    have s4:∀    f:ℕ → ℕ → ℕ → ℂ,
        (∑ x∈Finset.range (k+1),∑ y∈Finset.range (k+1-x),
          ∑ z∈Finset.range (k+1-x-y),f x y z) =
        ∑ q ∈ ((Finset.range (k+1) ×ˢ Finset.range (k+1)) ×ˢ Finset.range (k+1)).filter
          (λ q ↦ q.1.1+q.1.2+q.2 ≤ k),f q.1.1 q.1.2 q.2:=by
      intro f
      rw [WA,Finset.sum_product,Finset.sum_product]
      refine Qb rfl λ x hx ↦ ?_
      rw [Finset.mem_range] at hx
      rw [← ZM (show Finset.range (k+1-x) ⊆ Finset.range (k+1) by
        intro y hy; rw [Finset.mem_range] at hy ⊢; omega)]
      · refine Qb rfl λ y hy ↦ ?_
        rw [Finset.mem_range] at hy
        rw [← ZM (show Finset.range (k+1-x-y) ⊆ Finset.range (k+1) by
          intro z hz; rw [Finset.mem_range] at hz ⊢; omega)]
        · refine Qb rfl λ z hz ↦ by rw [Finset.mem_range] at hz; dsimp only; rw [if_pos (by omega)]
        · intro z hz or; rw [Finset.mem_range] at hz or; dsimp only; rw [if_neg (by omega)]
      · intro y hy os; rw [Finset.mem_range] at hy os
        exact QA λ z _ ↦ by dsimp only; rw [if_neg (by omega)]
    have ql:(∑      l∈Finset.range (k+1),∑ i∈Finset.range (k-l+1),
        ∑ j∈Finset.range (k-l+1-i),(χ₁ p)^i*(χ₂ p)^j*(χ₃ p)^l) =
        ∑ l ∈ Finset.range (k+1),∑ i∈Finset.range (k+1-l),
          ∑ j∈Finset.range (k+1-l-i),(χ₁ p)^i*(χ₂ p)^j*(χ₃ p)^l:=by
      refine Qb rfl λ l hl ↦ ?_
      rw [Finset.mem_range] at hl
      rw [show k-l+1=k+1-l by omega]
    rw [ql,s4,s4]
    refine Zc (λ q _ ↦ ((q.1.2,q.2),q.1.1)) ?_ ?_ ?_ ?_
    · intro q hq; simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hq ⊢; omega
    · intro q₁ _ q₂ _ a0; rcases q₁ with ⟨⟨l₁,i₁⟩,j₁⟩; rcases q₂ with ⟨⟨l₂,i₂⟩,j₂⟩
      simp only [Prod.mk.injEq] at a0; obtain ⟨⟨rfl,rfl⟩,rfl⟩:=a0; rfl
    · intro q hq; simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hq
      exact ⟨((q.2,q.1.1),q.1.2),by simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range]; omega,rfl⟩
    · intro _ _; rfl
  rw [kd,estChi3_prime χ₁ χ₂ hp]
  obtain ⟨jj,oj⟩:=real_char_im_eq_zero f3 p
  obtain ⟨ji,v3⟩:=real_char_im_eq_zero f7 p
  have ct:χ₁ p=((χ₁ p).re:ℂ):=Complex.ext rfl (by simpa using jj)
  have cs:χ₂ p=((χ₂ p).re:ℂ):=Complex.ext rfl (by simpa using ji)
  rw [ct,cs]
  have a6:(∑    i∈Finset.range (k+1),∑ j∈Finset.range (k+1-i),
      ∑ l ∈ Finset.range (k+1-i-j),
        (((χ₁ p).re:ℂ)^i*((χ₂ p).re:ℂ)^j*(((χ₁ p).re:ℂ)*((χ₂ p).re:ℂ))^l)) =
      (((∑ i∈Finset.range (k+1),∑ j∈Finset.range (k+1-i),
        ∑ l ∈ Finset.range (k+1-i-j),
          ((χ₁ p).re)^i*((χ₂ p).re)^j*(((χ₁ p).re)*((χ₂ p).re))^l:ℝ)):ℂ):=by
    push_cast; rfl
  rw [a6,Complex.zero_le_real]
  exact conv4_prime_pow_nonneg _ _ oj v3 k
private lemma estermann_conv_props {q₁ q₂:ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁:DirichletCharacter ℂ q₁) (χ₂:DirichletCharacter ℂ q₂)
    (f3:χ₁^2=1) (f7:χ₂^2=1) :
    estConv χ₁ χ₂ 1=1∧(∀ n:ℕ,0 ≤ estConv χ₁ χ₂ n) ∧
      (∀ z : ℂ,1 < z.re →
        LSeries (estConv χ₁ χ₂ ·) z=riemannZeta z*DirichletCharacter.LFunction χ₁ z *
          DirichletCharacter.LFunction χ₂ z*DirichletCharacter.LFunction (estChi3 χ₁ χ₂) z) ∧
      LSeries.abscissaOfAbsConv (estConv χ₁ χ₂ ·) ≤ 1:=by
  have:NeZero (q₁*q₂):=⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  let χ₃:=estChi3 χ₁ χ₂
  let a:=estConv χ₁ χ₂
  have eo:a.IsMultiplicative:=estConv_isMultiplicative χ₁ χ₂
  have t1:a 1=1:=eo.1
  have n2:∀        n:ℕ,0 ≤ a n:=by
    intro n
    rcases eq_or_ne n 0 with rfl | t0
    · simp [a]
    · rw [eo.multiplicative_factorization a t0]
      exact Finset.prod_nonneg λ p hp ↦
        estConv_prime_pow_nonneg χ₁ χ₂ f3 f7
          (Nat.prime_of_mem_primeFactors (by simpa using hp)) (n.factorization p)
  have x5:∀     z:ℂ,1 < z.re →
      LSeries (a ·) z=riemannZeta z*DirichletCharacter.LFunction χ₁ z *
        DirichletCharacter.LFunction χ₂ z*DirichletCharacter.LFunction χ₃ z:=by
    intro z hz
    have zv:=zetaAF_LSeriesSummable hz
    have iw:=charToAF_LSeriesSummable χ₁ hz
    have v1:=charToAF_LSeriesSummable χ₂ hz
    have zw:=charToAF_LSeriesSummable χ₃ hz
    have ox:=ArithmeticFunction.LSeriesSummable_mul zv iw
    have fz:=ArithmeticFunction.LSeriesSummable_mul ox v1
    have h1:LSeries (a ·) z =
        LSeries (λ n ↦ (ArithmeticFunction.zeta:ArithmeticFunction ℂ) n) z *
        LSeries (λ n ↦ charToAF χ₁ n) z *
        LSeries (λ n ↦ charToAF χ₂ n) z *
        LSeries (λ n ↦ charToAF χ₃ n) z:=by
      dsimp only [a,estConv]
      rw [ArithmeticFunction.LSeries_mul' fz zw,ArithmeticFunction.LSeries_mul' ox v1,
        ArithmeticFunction.LSeries_mul' zv iw]
    rw [h1,zetaAF_LSeries_eq hz,charToAF_LSeries_eq,charToAF_LSeries_eq,charToAF_LSeries_eq,
      DirichletCharacter.LFunction_eq_LSeries χ₁ hz,DirichletCharacter.LFunction_eq_LSeries χ₂ hz,
      DirichletCharacter.LFunction_eq_LSeries χ₃ hz]
  have z6:LSeries.abscissaOfAbsConv      (a ·) ≤ 1:=by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable λ x hx ↦ ?_
    have hz:1 < (x:ℂ).re:=by simpa using hx
    exact ArithmeticFunction.LSeriesSummable_mul
      (ArithmeticFunction.LSeriesSummable_mul
        (ArithmeticFunction.LSeriesSummable_mul (zetaAF_LSeriesSummable hz) (charToAF_LSeriesSummable χ₁ hz))
        (charToAF_LSeriesSummable χ₂ hz))
      (charToAF_LSeriesSummable χ₃ hz)
  exact ⟨t1,n2,x5,z6⟩
set_option maxHeartbeats 600000 in
theorem estermann_ineq :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧
      ∀ {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
        (χ₁:DirichletCharacter ℂ q₁) (χ₂:DirichletCharacter ℂ q₂)
        (p2:χ₁ ≠ 1) (p6:χ₂ ≠ 1) (f3:χ₁^2=1) (f7:χ₂^2=1),
        letI:NeZero (q₁*q₂):=⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
        let χ₃:DirichletCharacter ℂ (q₁*q₂) :=
          DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁ *
          DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂
        χ₃ ≠ 1 →
        ∀ β : ℝ,(7/8:ℝ) ≤ β → β < 1 →
          let lam:ℝ:=(DirichletCharacter.LFunction χ₁ 1 *
            DirichletCharacter.LFunction χ₂ 1*DirichletCharacter.LFunction χ₃ 1).re
          let Fβ:ℝ:=(riemannZeta (β:ℂ)*DirichletCharacter.LFunction χ₁ (β:ℂ) *
            DirichletCharacter.LFunction χ₂ (β:ℂ)*DirichletCharacter.LFunction χ₃ (β:ℂ)).re
          ∀ M : ℕ,1 ≤ M →
            1 - lam*((2-β)^M)/(1-β) -
              4*C₁*((q₁*q₂:ℝ)^2)*((3/4:ℝ)^M) ≤ Fβ:=by
  obtain ⟨C₀,c84,hC₀⟩:=exists_zeta_sphere_bound
  refine ⟨1331*C₀+54,by linarith,?_⟩
  intro q₁ q₂ _ _ χ₁ χ₂ p2 p6 f3 f7 χ₃ p5 β rc ik lam Fβ M hM1
  have:NeZero (q₁*q₂):=⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  have ez:χ₃^2=1:=by
    dsimp only [χ₃]
    rw [mul_pow,← map_pow,← map_pow,f3,f7,map_one,map_one,one_mul]
  let a:ArithmeticFunction ℂ:=estConv χ₁ χ₂
  obtain ⟨t1,n2,x5,z6⟩:=estermann_conv_props χ₁ χ₂ f3 f7
  let H:ℂ → ℂ:=fun z => zetaTimesSubOne z*DirichletCharacter.LFunction χ₁ z *
    DirichletCharacter.LFunction χ₂ z*DirichletCharacter.LFunction χ₃ z
  have vx:Differentiable ℂ H :=
    ((differentiable_zetaTimesSubOne.mul (DirichletCharacter.differentiable_LFunction p2)).mul
      (DirichletCharacter.differentiable_LFunction p6)).mul
      (DirichletCharacter.differentiable_LFunction p5)
  let lamC:ℂ:=DirichletCharacter.LFunction χ₁ 1 *
    DirichletCharacter.LFunction χ₂ 1*DirichletCharacter.LFunction χ₃ 1
  have hH1:H 1=lamC:=by simp [H,lamC,zetaTimesSubOne_one]
  let G:ℂ → ℂ:=dslope H 1
  have kn:Differentiable ℂ G:=by
    have hOn:=(Complex.differentiableOn_dslope (c:=(1:ℂ)) (s:=Set.univ) Filter.univ_mem).mpr
      vx.differentiableOn
    exact differentiableOn_univ.mp hOn
  have ic:∀    z:ℂ,z ≠ 1 →
      G z = riemannZeta z*DirichletCharacter.LFunction χ₁ z *
        DirichletCharacter.LFunction χ₂ z*DirichletCharacter.LFunction χ₃ z-lamC/(z-1):=by
    intro z hz
    dsimp only [G]
    rw [dslope_of_ne _ hz,slope_def_field,hH1]
    dsimp only [H]
    rw [zetaTimesSubOne_ne_one hz]
    have b3:z-1 ≠ 0:=Wh.mpr hz
    field_simp
  have qn:lamC.im=0:=by
    have h1:=LFunction_im_eq_zero_of_real p2 f3 one_pos
    have h2:=LFunction_im_eq_zero_of_real p6 f7 one_pos
    have h3:=LFunction_im_eq_zero_of_real p5 ez one_pos
    simp only [lamC,ofReal_one] at h1 h2 h3 ⊢
    simp [Complex.mul_im,h1,h2,h3]
  have eg:lamC=(lam:ℂ):=Complex.ext rfl (by simpa using qn)
  have ko:∀        z∈Metric.sphere (2:ℂ) (3/2:ℝ),
      ‖G z‖ ≤ (1331*C₀+54)*((q₁*q₂:ℝ)^2):=by
    intro z hz
    have w4:‖z-2‖ = 3/2:=by simpa [Metric.mem_sphere,dist_eq_norm] using hz
    have x8:(1/2:ℝ) ≤ z.re:=by
      have:|z.re-2| ≤ 3/2:=by
        have:=Zk (z-2)
        simpa [w4] using this
      linarith [(Zh.mp this).1]
    have b36:‖z‖ ≤ 7/2:=by
      calc ‖z‖ = ‖(z-2)+2‖:=by ring_nf
        _ ≤ ‖z-2‖ + ‖(2:ℂ)‖:=Wj _ _
        _ = 3/2+2:=by rw [w4]; norm_num
        _ = 7/2:=by norm_num
    have dq:(1/2:ℝ) ≤ ‖z-1‖:=by
      have a40:‖z-2‖ ≤ ‖z-1‖ + ‖(-1:ℂ)‖:=by
        have:z-2=(z-1)+(-1):=by ring
        rw [this]; exact Wj _ _
      rw [w4,norm_neg,norm_one] at a40
      linarith
    have u7:z ≠ 1:=by
      intro h; rw [h,sub_self,norm_zero] at dq; linarith
    rw [ic z u7]
    have hbζ:‖riemannZeta z‖ ≤ C₀:=hC₀ z hz
    have r1:‖DirichletCharacter.LFunction χ₁ z‖ ≤ 11*(q₁:ℝ) :=
      (norm_LFunction_le_of_re_ge_half χ₁ p2 x8).trans (by nlinarith [show (0:ℝ) ≤ q₁ by positivity])
    have cw:‖DirichletCharacter.LFunction χ₂ z‖ ≤ 11*(q₂:ℝ) :=
      (norm_LFunction_le_of_re_ge_half χ₂ p6 x8).trans (by nlinarith [show (0:ℝ) ≤ q₂ by positivity])
    have hb3:‖DirichletCharacter.LFunction χ₃ z‖ ≤ 11*((q₁*q₂:ℕ):ℝ) :=
      (norm_LFunction_le_of_re_ge_half χ₃ p5 x8).trans (by nlinarith [show (0:ℝ) ≤ (q₁*q₂:ℕ) by positivity])
    have a98:‖DirichletCharacter.LFunction χ₁ 1‖ ≤ 3*(q₁:ℝ):=by
      simpa using norm_LFunction_le_of_re_ge_half χ₁ p2 (s:=1) (by norm_num)
    have a97:‖DirichletCharacter.LFunction χ₂ 1‖ ≤ 3*(q₂:ℝ):=by
      simpa using norm_LFunction_le_of_re_ge_half χ₂ p6 (s:=1) (by norm_num)
    have vf:‖DirichletCharacter.LFunction χ₃ 1‖ ≤ 3*((q₁*q₂:ℕ):ℝ):=by
      simpa using norm_LFunction_le_of_re_ge_half χ₃ p5 (s:=1) (by norm_num)
    have hF:‖riemannZeta z*DirichletCharacter.LFunction χ₁ z *
        DirichletCharacter.LFunction χ₂ z*DirichletCharacter.LFunction χ₃ z‖ ≤
        1331*C₀*((q₁*q₂:ℝ)^2):=by
      rw [norm_mul,norm_mul,norm_mul]
      push_cast at hb3
      have r8:‖riemannZeta z‖ * ‖DirichletCharacter.LFunction χ₁ z‖ ≤ C₀*(11*q₁) :=
        mul_le_mul hbζ r1 (norm_nonneg _) (by positivity)
      have wm:‖riemannZeta z‖ * ‖DirichletCharacter.LFunction χ₁ z‖ *
          ‖DirichletCharacter.LFunction χ₂ z‖ ≤ C₀*(11*q₁)*(11*q₂) :=
        mul_le_mul r8 cw (norm_nonneg _) (by positivity)
      have c87:‖riemannZeta z‖ * ‖DirichletCharacter.LFunction χ₁ z‖ *
          ‖DirichletCharacter.LFunction χ₂ z‖ * ‖DirichletCharacter.LFunction χ₃ z‖ ≤
          C₀*(11*q₁)*(11*q₂)*(11*(q₁*q₂)) :=
        mul_le_mul wm hb3 (norm_nonneg _) (by positivity)
      linarith
    have hL:‖lamC/(z-1)‖ ≤ 54*((q₁*q₂:ℝ)^2):=by
      rw [norm_div]
      have tw:‖lamC‖ ≤ 27*((q₁*q₂:ℝ)^2):=by
        dsimp only [lamC]; rw [norm_mul,norm_mul]; push_cast at vf
        have r8:=mul_le_mul a98 a97 (norm_nonneg _) (by positivity)
        have wm:=mul_le_mul r8 vf (norm_nonneg _) (by positivity)
        linarith
      calc ‖lamC‖ / ‖z-1‖ ≤ (27*((q₁*q₂:ℝ)^2))/(1/2) :=
            div_le_div₀ (by positivity) tw (by norm_num) dq
        _ = 54*((q₁*q₂:ℝ)^2):=by ring
    exact (Wi _ _).trans (by linarith)
  have qw:=Complex.hasSum_taylorSeries_of_entire kn 2 (β:ℂ)
  have vz:Set.EqOn G (λ z ↦ LSeries (a ·) z-lamC*(z-1)⁻¹) {z:ℂ | 1 < z.re}:=by
    intro z hz
    have u7:z ≠ 1:=by intro h; rw [h] at hz; simp at hz
    rw [ic z u7]
    exact congrArg (· - lamC*(z-1)⁻¹) (x5 z hz).symm |>.trans (by ring) |> λ h ↦ by
      rw [Zp]; exact h
  have de:IsOpen {z:ℂ | 1 < z.re}:=isOpen_lt Zt Qw
  have qe:(2:ℂ) ∈ {z:ℂ | 1 < z.re}:=by simp
  have gg:∀         m:ℕ,iteratedDeriv m (λ z:ℂ ↦ lamC*(z-1)⁻¹) (2:ℂ) =
      lamC*((-1:ℂ)^m*(m.factorial:ℂ)):=by
    have a83:∀  m:ℕ,∀ z:ℂ,z ≠ 1 →
        iteratedDeriv m (λ w:ℂ ↦ lamC*(w-1)⁻¹) z =
          lamC*((-1:ℂ)^m*(m.factorial:ℂ)*(z-1)^(-(m+1:ℤ))):=by
      intro m
      induction m with
      | zero => intro z _; simp
      | succ m ih =>
        intro z hz
        rw [iteratedDeriv_succ]
        have b9:iteratedDeriv m (λ w:ℂ ↦ lamC*(w-1)⁻¹) =ᶠ[𝓝 z]
            λ w ↦ lamC*((-1:ℂ)^m*(m.factorial:ℂ)*(w-1)^(-(m+1:ℤ))):=by
          filter_upwards [isOpen_ne.mem_nhds hz] with w hw
          exact ih w hw
        rw [b9.deriv_eq]
        have hd:HasDerivAt (λ w:ℂ ↦ lamC*((-1:ℂ)^m*(m.factorial:ℂ)*(w-1)^(-(m+1:ℤ))))
            (lamC*((-1:ℂ)^m*(m.factorial:ℂ)*(((-(m+1:ℤ):ℤ):ℂ)*(z-1)^(-(m+1:ℤ)-1)))) z:=by
          refine Wt _ (Wt _ ?_)
          have b3:HasDerivAt (λ w:ℂ ↦ w-1) 1 z :=
            (hasDerivAt_id z).sub_const 1
          have wn:=hasDerivAt_zpow (-(m+1:ℤ)) (z-1) (Or.inl (Wh.mpr hz))
          have n1:=wn.comp z b3
          simpa only [Function.comp_def,mul_one] using n1
        rw [hd.deriv]
        have t8:(-(m+1:ℤ)-1:ℤ) = -((m+1:ℕ)+1:ℤ):=by omega
        rw [t8,Nat.factorial_succ]
        push_cast
        ring
    intro m
    have h:=a83 m 2 (by norm_num)
    rw [show (2:ℂ)-1=1 by norm_num,one_zpow,mul_one] at h
    exact h
  have qq      : ∀ m:ℕ,
      iteratedDeriv m G 2 =
        iteratedDeriv m (LSeries (a ·)) 2-lamC*((-1:ℂ)^m*(m.factorial:ℂ)):=by
    intro m
    rw [vz.iteratedDeriv_of_isOpen de m qe]
    have nv:AnalyticAt   ℂ (LSeries (a ·)) 2:=by
      have i6:DifferentiableOn    ℂ (LSeries (a ·)) {z:ℂ | 1 < z.re}:=by
        have vy:Set.EqOn     (LSeries (a ·))
            (λ   z ↦  riemannZeta z*DirichletCharacter.LFunction χ₁ z *
              DirichletCharacter.LFunction χ₂ z*DirichletCharacter.LFunction χ₃ z)
            {z:ℂ | 1 < z.re}:=fun z hz => x5 z hz
        refine DifferentiableOn.congr ?_ vy
        intro z hz
        have u7:z ≠ 1:=by intro h; rw [h] at hz; simp at hz
        exact ((((differentiableAt_riemannZeta u7).mul
          (DirichletCharacter.differentiable_LFunction p2 z)).mul
          (DirichletCharacter.differentiable_LFunction p6 z)).mul
          (DirichletCharacter.differentiable_LFunction p5 z)).differentiableWithinAt
      exact i6.analyticAt (de.mem_nhds qe)
    have ue:AnalyticAt ℂ (λ z:ℂ ↦ (z-1)⁻¹) 2 :=
      (analyticAt_id.sub analyticAt_const).inv (by norm_num)
    have nu:AnalyticAt ℂ (λ z:ℂ ↦ lamC*(z-1)⁻¹) 2 :=
      analyticAt_const.mul ue
    change iteratedDeriv m ((LSeries (a ·))-(λ z ↦ lamC*(z-1)⁻¹)) 2 = _
    rw [iteratedDeriv_sub (nv.contDiffAt.of_le le_top) (nu.contDiffAt.of_le le_top),
      gg m]
  let c:ℕ → ℂ:=fun m => (m.factorial:ℂ)⁻¹ * ((β:ℂ)-2)^m*iteratedDeriv m G 2
  have u4:HasSum c (G (β:ℂ)) :=
    qw.congr_fun λ m ↦ by simp [c,smul_eq_mul,mul_assoc]
  have c4:G (β:ℂ)=(∑ m∈Finset.range M,c m) + ∑' m:ℕ,c (m+M) :=
    u4.tsum_eq.symm.trans (u4.summable.sum_add_tsum_nat_add M).symm
  have ni:∀       m:ℕ,(c m).re =
      (((m.factorial:ℝ)⁻¹ * ((-1:ℂ)^m*iteratedDeriv m (LSeries (a ·)) 2).re)-lam) *
        (2-β)^m:=by
    intro m
    dsimp only [c]
    rw [qq m]
    have k8:((β:ℂ)-2)^m=(-1:ℂ)^m*((2-β:ℝ):ℂ)^m:=by
      rw [← mul_pow]; congr 1; push_cast; ring
    have a88:(m.factorial:ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have i4:(m.factorial:ℂ)⁻¹   * ((β:ℂ)-2)^m *
        (iteratedDeriv m (LSeries (a ·)) 2-lamC*((-1:ℂ)^m*(m.factorial:ℂ))) =
        ((m.factorial:ℂ)⁻¹ * ((-1:ℂ)^m*iteratedDeriv m (LSeries (a ·)) 2)-lamC) *
          ((2-β:ℝ):ℂ)^m:=by
      rw [k8]
      have hsq:(-1:ℂ)^m*(-1:ℂ)^m=1:=by rw [← mul_pow]; norm_num
      field_simp
      linear_combination -lamC*(m.factorial:ℂ)*((2-β:ℝ):ℂ)^m*hsq
    rw [i4,← ofReal_pow,mul_re,ofReal_im,mul_zero,sub_zero,sub_re,← ofReal_natCast,
      ← ofReal_inv,mul_re,ofReal_im,zero_mul,sub_zero,eg,ofReal_re,ofReal_re,ofReal_re]
  have kh:∀ m:ℕ,0 ≤ ((-1:ℂ)^m*iteratedDeriv m (LSeries (a ·)) 2).re:=by
    intro m
    have a73:(1:EReal) < ((2:ℝ):EReal):=by
      change ((1:ℝ):EReal) < ((2:ℝ):EReal)
      exact EReal.coe_lt_coe_iff.mpr (by norm_num)
    have h:=LSeries.iteratedDeriv_alternating n2 (x:=(2:ℝ))
      (lt_of_le_of_lt z6 a73) m
    have h2c:((2:ℝ):ℂ)=2:=by norm_num
    rw [h2c] at h
    exact (Complex.le_def.mp h).1
  have zf:1         ≤ (LSeries (a ·) 2).re:=by
    have d1:Summable   (LSeries.term (a ·) 2):=by
      have z7:1 < (2:ℂ).re:=by norm_num
      exact ArithmeticFunction.LSeriesSummable_mul
        (ArithmeticFunction.LSeriesSummable_mul
          (ArithmeticFunction.LSeriesSummable_mul (zetaAF_LSeriesSummable z7) (charToAF_LSeriesSummable χ₁ z7))
          (charToAF_LSeriesSummable χ₂ z7))
        (charToAF_LSeriesSummable χ₃ z7)
    have y1:Summable (λ n:ℕ ↦ (LSeries.term (a ·) 2 n).re) :=
      Complex.reCLM.summable d1
    rw [LSeries,Complex.re_tsum d1]
    have h1:(LSeries.term (a ·) 2 1).re=1:=by
      rw [Qx one_ne_zero,t1]; simp
    have ea:∀ n:ℕ,0 ≤ (LSeries.term (a ·) 2 n).re:=fun n =>
      (Complex.le_def.mp (LSeries.term_nonneg (n2 n) 2)).1
    have:=y1.le_tsum 1 (λ n _ ↦ ea n)
    linarith
  have a81:1-lam*((2-β)^M-1)/(1-β)      ≤ (∑ m∈Finset.range M,c m).re:=by
    rw [Complex.re_sum]
    simp_rw [ni]
    have fn:∑         m∈Finset.range M,
        ((m.factorial:ℝ)⁻¹ * ((-1:ℂ)^m*iteratedDeriv m (LSeries (a ·)) 2).re-lam) *
          (2-β)^m =
        (∑ m∈Finset.range M,(m.factorial:ℝ)⁻¹ *
          ((-1:ℂ)^m*iteratedDeriv m (LSeries (a ·)) 2).re*(2-β)^m) -
        lam*(∑ m∈Finset.range M,(2-β)^m):=by
      rw [Zs,← XX]
      refine Qb rfl λ m _ ↦ by ring
    rw [fn]
    have yg:∑ m∈Finset.range M,(2-β)^m=((2-β)^M-1)/(1-β):=by
      have a4:(2-β:ℝ) ≠ 1:=by linarith
      rw [geom_sum_eq a4]
      congr 1; ring
    rw [yg]
    have jn:(if        M=0 then 0 else 1) ≤ ∑ m∈Finset.range M,(m.factorial:ℝ)⁻¹ *
        ((-1:ℂ)^m*iteratedDeriv m (LSeries (a ·)) 2).re*(2-β)^m:=by
      cases M with
      | zero => simp
      | succ M =>
        simp only [WF,↓reduceIte]
        rw [XY]
        have ah:0 ≤ ∑ k∈Finset.range M,((k+1).factorial:ℝ)⁻¹ *
            ((-1:ℂ)^(k+1)*iteratedDeriv (k+1) (LSeries (a ·)) 2).re*(2-β)^(k+1) :=
          Qz                λ   k _ ↦  Qr         (Qr         (by positivity) (kh _))
            (pow_nonneg (by linarith) _)
        simp only [Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,one_mul,mul_one,
          iteratedDeriv_zero]
        linarith
    cases M with
    | zero => omega
    | succ M =>
      simp only [WF,↓reduceIte] at jn
      rw [← mul_div_assoc]; linarith
  have mb:‖∑'       m:ℕ,c (m+M)‖ ≤ 4*(1331*C₀+54)*((q₁*q₂:ℝ)^2)*((3/4:ℝ)^M):=by
    have ux:∀     m:ℕ,‖c m‖ ≤ (1331*C₀+54)*((q₁*q₂:ℝ)^2)*((3/4:ℝ)^m):=by
      intro m
      dsimp only [c]
      rw [norm_mul,norm_mul,norm_inv,Complex.norm_natCast,norm_pow]
      have qr:=Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m
        (by norm_num:(0:ℝ) < 3/2) kn.diffContOnCl ko
      have hβ2:‖(β:ℂ)-2‖ ≤ 9/8:=by
        rw [show (β:ℂ)-2=((β-2:ℝ):ℂ) by push_cast; rfl,Complex.norm_real,
          Real.norm_eq_abs,abs_of_neg (by linarith)]
        linarith
      have nk:(0:ℝ) < (m.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos m
      calc (m.factorial:ℝ)⁻¹ * ‖(β:ℂ)-2‖^m * ‖iteratedDeriv m G 2‖
          ≤ (m.factorial:ℝ)⁻¹ * (9/8:ℝ)^m *
            ((m.factorial:ℝ)*((1331*C₀+54)*((q₁*q₂:ℝ)^2))/(3/2:ℝ)^m):=by
              refine mul_le_mul (Qd (pow_le_pow_left₀ (norm_nonneg _) hβ2 m) (by positivity))
                qr (norm_nonneg _) (by positivity)
        _ = (1331*C₀+54)*((q₁*q₂:ℝ)^2)*((3/4:ℝ)^m):=by
              have a3:(9/8:ℝ)^m/(3/2:ℝ)^m=(3/4:ℝ)^m:=by
                rw [← div_pow]; norm_num
              have a4:(m.factorial:ℝ) ≠ 0:=nk.ne'
              calc (m.factorial:ℝ)⁻¹ * (9/8:ℝ)^m *
                    ((m.factorial:ℝ)*((1331*C₀+54)*((q₁*q₂:ℝ)^2))/(3/2:ℝ)^m)
                  = ((m.factorial:ℝ)⁻¹ * (m.factorial:ℝ)) *
                    ((1331*C₀+54)*((q₁*q₂:ℝ)^2)) *
                    ((9/8:ℝ)^m/(3/2:ℝ)^m):=by ring
                _ = (1331*C₀+54)*((q₁*q₂:ℝ)^2)*((3/4:ℝ)^m):=by
                    rw [inv_mul_cancel₀ a4,one_mul,a3]
    have k5:Summable (λ m:ℕ ↦ c (m+M)):=(Zo M).mpr u4.summable
    have jk:Summable (λ m:ℕ ↦ (1331*C₀+54)*((q₁*q₂:ℝ)^2)*((3/4:ℝ)^(m+M))):=by
      have h1:Summable (λ m:ℕ ↦ (3/4:ℝ)^m):=summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have h2:=(Zo M).mpr h1
      exact h2.mul_left _
    calc ‖∑' m:ℕ,c (m+M)‖
        ≤ ∑' m:ℕ,‖c (m+M)‖:=Z4 k5.norm
      _ ≤ ∑' m:ℕ,(1331*C₀+54)*((q₁*q₂:ℝ)^2)*((3/4:ℝ)^(m+M)) :=
          k5.norm.tsum_le_tsum (λ m ↦ ux (m+M)) jk
      _ = (1331*C₀+54)*((q₁*q₂:ℝ)^2)*((3/4:ℝ)^M * ∑' m:ℕ,(3/4:ℝ)^m):=by
          simp_rw [pow_add,mul_comm ((3/4:ℝ)^_:ℝ) ((3/4:ℝ)^M),← mul_assoc,tsum_mul_left]
      _ = 4*(1331*C₀+54)*((q₁*q₂:ℝ)^2)*((3/4:ℝ)^M):=by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  have c41:(G (β:ℂ)).re=Fβ+lam/(1-β):=by
    have a31:(β:ℂ) ≠ 1:=by exact_mod_cast ik.ne
    rw [ic (β:ℂ) a31,sub_re,eg]
    have a3:((lam:ℂ)/((β:ℂ)-1)).re = -(lam/(1-β)):=by
      rw [show (β:ℂ)-1=((β-1:ℝ):ℂ) by push_cast; rfl,← ofReal_div,ofReal_re]
      have:β-1 = -(1-β):=by ring
      rw [this,div_neg]
    dsimp only [Fβ]; linarith
  have zz:(G (β:ℂ)).re=(∑ m∈Finset.range M,c m).re+(∑' m:ℕ,c (m+M)).re:=by
    rw [c4,add_re]
  have a41:-(4*(1331*C₀+54)*((q₁*q₂:ℝ)^2)*((3/4:ℝ)^M)) ≤
      (∑' m:ℕ,c (m+M)).re:=by
    have:=(Zh.mp ((Zk _).trans mb)).1
    linarith
  have i5:lam*((2-β)^M-1)/(1-β)+lam/(1-β)=lam*(2-β)^M/(1-β):=by
    have h1β:(1-β:ℝ) ≠ 0:=by linarith
    field_simp; ring
  linarith
lemma exists_legendreSym_eq_neg_one (p:ℕ) [Fact p.Prime] (a7:p ≠ 2) :
    ∃ r:ℕ,legendreSym p (r:ℤ) = -1∧Nat.Coprime r p:=by
  have hp:p.Prime:=Fact.out
  obtain ⟨u,hu⟩:=FiniteField.exists_nonsquare (F:=ZMod p) (by
    rw [ZMod.ringChar_zmod_n]; exact a7)
  have ir:u ≠ 0:=by
    intro h; subst h; exact hu ⟨0,by simp⟩
  have g4:legendreSym p (u.val:ℤ) = -1:=by
    have h1:(legendreSym p (u.val:ℤ)) = -1:=by
      rw [legendreSym.eq_neg_one_iff]
      simpa [ZMod.natCast_zmod_val] using hu
    exact h1
  have a1:Nat.Coprime u.val p:=by
    rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
    exact isUnit_iff_ne_zero.mpr ir
  exact ⟨u.val,g4,a1⟩
def jacobiChar (d:ℕ) (hd:1 < d):DirichletCharacter ℂ d where
  toFun x:=(jacobiSym (x.val:ℤ) d:ℂ)
  map_one':=by
    have:Fact (1 < d):=⟨hd⟩
    simp [ZMod.val_one,QS]
  map_mul' x y:=by
    have:NeZero d:=⟨by omega⟩
    have b4:(((x*y).val:ℤ)) % (d:ℤ)=((x.val:ℤ)*(y.val:ℤ)) % (d:ℤ):=by
      rw [ZMod.val_mul]
      push_cast
      rw [Int.emod_emod]
    rw [Q3 b4,jacobiSym.mul_left]
    push_cast; rfl
  map_nonunit' x hx:=by
    have:NeZero d:=⟨by omega⟩
    have ec:Nat.gcd x.val d ≠ 1:=by
      intro h; exact hx ((ZMod.isUnit_iff_coprime x.val d).mpr h |> λ h' ↦ by simpa [ZMod.natCast_zmod_val] using h')
    have a85:((x.val:ℤ)).gcd d ≠ 1:=by
      rwa [Int.gcd_natCast_natCast]
    have h0:jacobiSym (x.val:ℤ) d=0:=Z3.mpr a85
    rw [h0,Int.cast_zero]
lemma jacobiChar_apply_nat (d:ℕ) (hd:1 < d) (n:ℕ) :
    jacobiChar d hd (n:ZMod d)=(jacobiSym (n:ℤ) d:ℂ):=by
  have:NeZero d:=⟨by omega⟩
  change (jacobiSym ((n:ZMod d).val:ℤ) d:ℂ) = _
  have b4:((n % d:ℕ):ℤ)=(n:ℤ) % (d:ℤ):=by omega
  rw [ZMod.val_natCast,b4,← jacobiSym.mod_left]
lemma jacobiChar_sq_eq_one (d:ℕ) (hd:1 < d):jacobiChar d hd^2=1:=by
  have:NeZero d:=⟨by omega⟩
  ext x
  rw [Xu _ (by norm_num:(2:ℕ) ≠ 0),ZL x.isUnit]
  have a1:Nat.Coprime (x:ZMod d).val d:=by
    rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]; exact x.isUnit
  have hsq:jacobiSym ((x:ZMod d).val:ℤ) d^2=1 :=
    X2 (by rw [Int.gcd_natCast_natCast]; exact a1)
  change ((jacobiSym ((x:ZMod d).val:ℤ) d:ℂ)^2)=1
  exact_mod_cast hsq
lemma jacobiChar_prod_ne_one {q₁ d₂:ℕ} [NeZero q₁] (ju:Squarefree d₂)
    (qo:Odd d₂) (c00:q₁ < d₂) (χ₁:DirichletCharacter ℂ q₁) :
    let g6:1 < d₂:=by have:=NeZero.pos q₁; omega
    DirichletCharacter.changeLevel (dvd_mul_right q₁ d₂) χ₁ *
      DirichletCharacter.changeLevel (dvd_mul_left d₂ q₁) (jacobiChar d₂ g6) ≠ 1:=by
  intro g6 hEq
  have rz:0 < q₁:=NeZero.pos q₁
  have b99:0 < d₂:=by omega
  have v7:¬ d₂∣q₁:=fun h => by have:=QQ rz h; omega
  have yn:∃ p:ℕ,p.Prime∧p∣d₂ ∧ ¬ p∣q₁:=by
    by_contra u3
    push Not at u3
    have fs:d₂ = ∏ p∈d₂.primeFactors,p:=(Nat.prod_primeFactors_of_squarefree ju).symm
    have a8:d₂∣q₁:=by
      rw [fs]
      refine Finset.prod_primes_dvd q₁ (λ p hp ↦ Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hp)) ?_
      intro p hp
      exact u3 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    exact v7 a8
  obtain ⟨p,hp,si,xo⟩:=yn
  have:Fact p.Prime:=⟨hp⟩
  have a7:p ≠ 2:=by
    intro h; subst h; obtain ⟨k,hk⟩:=si; obtain ⟨m,hm⟩:=qo; omega
  obtain ⟨d',g8⟩:=si
  have xp:¬ p∣d':=by
    intro h
    have hsq:p*p∣d₂:=by rw [g8]; exact mul_dvd_mul_left p h
    exact hp.not_isUnit (ju p hsq)
  have kb:Nat.Coprime p (q₁*d') :=
    (hp.coprime_iff_not_dvd.mpr xo).mul_right (hp.coprime_iff_not_dvd.mpr xp)
  obtain ⟨r,g4,xa⟩:=exists_legendreSym_eq_neg_one p a7
  let crt:=Nat.chineseRemainder kb r 1
  set m:ℕ:=crt.1
  have tl:m ≡ r [MOD p]:=crt.2.1
  have y7:m ≡ 1 [MOD q₁*d']:=crt.2.2
  have xz:m ≡ 1 [MOD q₁]:=y7.of_dvd (dvd_mul_right q₁ d')
  have ya:m ≡ 1 [MOD d']:=y7.of_dvd (dvd_mul_left d' q₁)
  have ng:Nat.Coprime m p:=by
    rw [Nat.Coprime,WH tl]; exact xa
  have dn:Nat.Coprime m (q₁*d'):=by
    rw [Nat.Coprime,WH y7]; simp
  have gc:Nat.Coprime m (q₁*d₂):=by
    rw [g8,show q₁*(p*d')=p*(q₁*d') by ring]
    exact ng.mul_right dn
  have o2:IsUnit ((m:ℕ):ZMod (q₁*d₂)) :=
    (ZMod.isUnit_iff_coprime m (q₁*d₂)).mpr gc
  have s3:=congrFun (congrArg DFunLike.coe hEq) ((m:ℕ):ZMod (q₁*d₂))
  have tj:((m:ℕ):ZMod (q₁*d₂))=(o2.unit:ZMod (q₁*d₂)):=o2.unit_spec.symm
  rw [Xy,ZL o2,tj,
    DirichletCharacter.changeLevel_eq_cast_of_dvd χ₁ (dvd_mul_right q₁ d₂) o2.unit,
    DirichletCharacter.changeLevel_eq_cast_of_dvd (jacobiChar d₂ g6) (dvd_mul_left d₂ q₁) o2.unit,
    ← tj] at s3
  have cq:(ZMod.cast (m:ZMod (q₁*d₂)):ZMod q₁)=(1:ZMod q₁):=by
    rw [ZMod.cast_natCast (dvd_mul_right q₁ d₂),← Nat.cast_one,ZMod.natCast_eq_natCast_iff]
    exact xz
  have uy:(ZMod.cast (m:ZMod (q₁*d₂)):ZMod d₂)=(m:ZMod d₂) :=
    ZMod.cast_natCast (dvd_mul_left d₂ q₁) m
  rw [cq,uy,map_one,one_mul,jacobiChar_apply_nat] at s3
  have a79:jacobiSym  (m:ℤ) d₂ = -1:=by
    have:NeZero p:=⟨hp.ne_zero⟩
    have yt:d' ≠ 0:=by intro h; rw [h,mul_zero] at g8; omega
    have:NeZero d':=⟨yt⟩
    rw [g8,jacobiSym.mul_right]
    have hjp:jacobiSym (m:ℤ) p = -1:=by
      rw [← jacobiSym.legendreSym.to_jacobiSym]
      have b4:((m:ℤ) % (p:ℤ))=((r:ℤ) % (p:ℤ)):=by
        exact_mod_cast tl
      rw [legendreSym.mod,b4,← legendreSym.mod,g4]
    have a78:jacobiSym (m:ℤ) d'=1:=by
      have b4:((m:ℤ) % (d':ℤ))=((1:ℤ) % (d':ℤ)):=by
        exact_mod_cast ya
      rw [Q3 b4,QS]
    rw [hjp,a78]; ring
  rw [a79] at s3
  norm_num at s3
lemma jacobiChar_ne_one {d:ℕ} (b1:Squarefree d) (cl:Odd d) (f2:1 < d) :
    jacobiChar d f2 ≠ 1:=by
  have h:=jacobiChar_prod_ne_one (q₁:=1) b1 cl f2 (1:DirichletCharacter ℂ 1)
  intro a0
  apply h
  simp [a0]
theorem tendsto_conv_one_char {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    (hχ:χ ≠ 1) (i7:χ^2=1) :
    Tendsto (λ X:ℕ ↦ (∑ n∈Finset.Icc 1 X,∑ k∈n.divisors,(χ k).re)/(X:ℝ))
      atTop (𝓝 (DirichletCharacter.LFunction χ 1).re):=by
  have ja:Tendsto        (λ N:ℕ ↦ ∑ k∈Finset.Icc 1 N,(χ k).re/(k:ℝ))
      atTop (𝓝 (DirichletCharacter.LFunction χ 1).re):=by
    have hL1:=LFunction_eq_abel_tsum χ hχ (s:=1) (by simp)
    have d1:Summable   (λ n:ℕ ↦ (∑ k∈Finset.Icc 1 (n+1),χ k) *
        (((n+1:ℕ):ℂ)^(-(1:ℂ))-((n+2:ℕ):ℂ)^(-(1:ℂ)))):=by
      have oe:HasSum (λ n:ℕ ↦ ((n+1:ℝ)⁻¹ - (n+2:ℝ)⁻¹)) 1:=by
        simpa using hasSum_inv_sub_inv_shift 0
      refine Q8 (oe.summable.mul_left (q:ℝ)) λ n ↦ ?_
      rw [norm_mul]
      have h1:=norm_char_partialSum_le χ hχ (n+1)
      have h2:‖((n+1:ℕ):ℂ)^(-(1:ℂ))-((n+2:ℕ):ℂ)^(-(1:ℂ))‖ =
          ((n+1:ℝ)⁻¹)-((n+2:ℝ)⁻¹):=by
        rw [cpow_neg_one,cpow_neg_one,← ofReal_natCast,← ofReal_natCast,← ofReal_inv,
          ← ofReal_inv,← ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
          QD (XE.mpr (inv_anti₀ (by positivity) (by push_cast; linarith)))]
        push_cast; rfl
      rw [h2]
      exact Qa h1 (XE.mpr (inv_anti₀ (by positivity) (by linarith)))
    have je:Tendsto (λ N:ℕ ↦ ∑ n∈Finset.range N,(∑ k∈Finset.Icc 1 (n+1),χ k) *
        (((n+1:ℕ):ℂ)^(-(1:ℂ))-((n+2:ℕ):ℂ)^(-(1:ℂ))))
        atTop (𝓝 (DirichletCharacter.LFunction χ 1)):=by
      rw [hL1]; exact d1.hasSum.tendsto_sum_nat
    have mj:Tendsto   (λ N:ℕ ↦ (∑ k∈Finset.Icc 1 N,χ k)*(((N+1:ℕ):ℂ)^(-(1:ℂ))))
        atTop (𝓝 0):=by
      rw [Zy]
      refine XP (g:=fun N:ℕ => (q:ℝ)*(((N+1:ℕ):ℝ)⁻¹))
        (λ _ ↦ norm_nonneg _) (λ N ↦ ?_) ?_
      · rw [norm_mul,cpow_neg_one,norm_inv,Complex.norm_natCast]
        exact Qa (norm_char_partialSum_le χ hχ N) (by positivity)
      · have bv:Tendsto (λ N:ℕ ↦ ((N+1:ℕ):ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1))
        simpa using bv.const_mul (q:ℝ)
    have yd:Tendsto (λ N:ℕ ↦ ∑ k∈Finset.Icc 1 N,χ k*((k:ℂ)^(-(1:ℂ))))
        atTop (𝓝 (DirichletCharacter.LFunction χ 1)):=by
      have vg:=je.add mj
      rw [add_zero] at vg
      refine vg.congr λ N ↦ ?_
      rw [abel_partial_sum χ 1 N]; ring
    have yc:=(Qw.tendsto _).comp yd
    refine yc.congr λ N ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Complex.re_sum]
    refine Qb rfl λ k _ ↦ ?_
    rw [cpow_neg_one,← ofReal_natCast,← ofReal_inv,mul_re,ofReal_re,ofReal_im,mul_zero,
      sub_zero,Zp]
  have it:Tendsto (λ X:ℕ ↦ ∑ k∈Finset.Icc 1 (Nat.sqrt X),(χ k).re/(k:ℝ))
      atTop (𝓝 (DirichletCharacter.LFunction χ 1).re):=by
    refine ja.comp ?_
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b*b,λ n hn ↦ ?_⟩
    exact Nat.le_sqrt.mpr hn
  suffices i6:Tendsto (λ X:ℕ ↦
      (∑ n∈Finset.Icc 1 X,∑ k∈n.divisors,(χ k).re)/(X:ℝ) -
      ∑ k∈Finset.Icc 1 (Nat.sqrt X),(χ k).re/(k:ℝ)) atTop (𝓝 0) by
    have:=it.add i6
    rw [add_zero] at this
    exact this.congr λ X ↦ by ring
  rw [Zy]
  refine squeeze_zero' (g:=fun X:ℕ => ((2*(q:ℝ)+1)*(Nat.sqrt X:ℝ))/(X:ℝ))
    (Zf λ _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with X hX1
    set D:=Nat.sqrt X
    have hDX:D ≤ X:=Nat.sqrt_le_self X
    have fi:(∑    n∈Finset.Icc 1 X,∑ k∈n.divisors,(χ k).re) =
        ∑ k∈Finset.Icc 1 X,((X/k:ℕ):ℝ)*(χ k).re:=by
      have h1:(∑ n∈Finset.Icc 1 X,∑ k∈n.divisors,(χ k).re) =
          ∑ p∈(Finset.Icc 1 X).sigma (λ n ↦ n.divisors),(χ p.2).re :=
        Finset.sum_sigma' (Finset.Icc 1 X) (λ n ↦ n.divisors) (λ _ k ↦ (χ k).re)
      have h2:(∑ k∈Finset.Icc 1 X,((X/k:ℕ):ℝ)*(χ k).re) =
          ∑ q∈(Finset.Icc 1 X).sigma (λ k ↦ Finset.Icc 1 (X/k)),(χ q.1).re:=by
        rw [← Finset.sum_sigma' (Finset.Icc 1 X) (λ k ↦ Finset.Icc 1 (X/k)) (λ k _ ↦ (χ k).re)]
        refine Qb rfl λ k _ ↦ ?_
        rw [Finset.sum_const,Nat.card_Icc,nsmul_eq_mul,W4]
      rw [h1,h2]
      refine Zc (λ p _ ↦ ⟨p.2,p.1/p.2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma,Finset.mem_Icc,Nat.mem_divisors] at hp ⊢
        obtain ⟨⟨ow,ou⟩,⟨a8,t0⟩⟩:=hp
        have r9:0 < p.2:=Qt a8 (by omega)
        have ty:p.2 ≤ p.1:=QQ (by omega) a8
        exact ⟨⟨r9,le_trans ty ou⟩,
          ⟨X7 ty r9,Nat.div_le_div_right ou⟩⟩
      · intro p₁ f0 p₂ e9 a0
        simp only [Finset.mem_sigma,Finset.mem_Icc,Nat.mem_divisors] at f0 e9
        rcases p₁ with ⟨n₁,k₁⟩; rcases p₂ with ⟨n₂,k₂⟩
        dsimp only at f0 e9
        simp only [X3,WC] at a0
        obtain ⟨rfl,a3⟩:=a0
        have yo:n₁=n₂:=by
          rw [← Zv f0.2.1,← Zv e9.2.1,a3]
        subst yo; rfl
      · intro p hp
        simp only [Finset.mem_sigma,Finset.mem_Icc] at hp
        obtain ⟨⟨p4,ua⟩,⟨v8,hmX⟩⟩:=hp
        have qk:p.1*p.2 ≤ X:=by
          calc p.1*p.2 ≤ p.1*(X/p.1):=Q4 p.1 hmX
            _ ≤ X:=XG X p.1
        refine ⟨⟨p.1*p.2,p.1⟩,?_,?_⟩
        · simp only [Finset.mem_sigma,Finset.mem_Icc,Nat.mem_divisors]
          exact ⟨⟨by nlinarith,qk⟩,dvd_mul_right _ _,by nlinarith⟩
        · have a3:p.1*p.2/p.1=p.2:=QB p.2 p4
          rcases p with ⟨a,b⟩; dsimp only at a3 ⊢; rw [a3]
      · intro _ _; rfl
    have mf:Finset.Icc 1 X=Finset.Icc 1 D ∪ Finset.Ioc D X:=by
      ext k; simp only [Finset.mem_Icc,Finset.mem_Ioc,ZD]; omega
    have gq:Disjoint (Finset.Icc 1 D) (Finset.Ioc D X):=by
      rw [Xi]; intro k h1 h2
      rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
    rw [fi,mf,ZS gq]
    have sk:|∑     k∈Finset.Icc 1 D,(((X/k:ℕ):ℝ)-(X:ℝ)/(k:ℝ))*(χ k).re| ≤ (D:ℝ):=by
      calc |∑ k ∈ Finset.Icc 1 D,(((X/k:ℕ):ℝ)-(X:ℝ)/(k:ℝ))*(χ k).re|
          ≤ ∑ k∈Finset.Icc 1 D,|(((X/k:ℕ):ℝ)-(X:ℝ)/(k:ℝ))*(χ k).re| :=
            XK _ _
        _ ≤ ∑ _k∈Finset.Icc 1 D,(1:ℝ):=by
            refine Qy λ k hk ↦ ?_
            rw [Finset.mem_Icc] at hk
            rw [XR]
            have ii:|(χ k).re| ≤ 1:=(Zk _).trans (χ.norm_le_one _)
            have yl:|((X/k:ℕ):ℝ)-(X:ℝ)/(k:ℝ)| ≤ 1:=by
              have d0:((X/k:ℕ):ℝ)*(k:ℝ) ≤ (X:ℝ):=by
                exact_mod_cast Wy X k
              have b7:(X:ℝ) < (((X/k:ℕ):ℝ)+1)*(k:ℝ):=by
                have:=Nat.lt_mul_div_succ X (by omega:0 < k)
                have:X < (X/k+1)*k:=by linarith [mul_comm k (X/k+1)]
                exact_mod_cast this
              have r9:(0:ℝ) < (k:ℝ):=by exact_mod_cast (by omega:0 < k)
              have b27:((X/k:ℕ):ℝ) ≤ (X:ℝ)/(k:ℝ):=(le_div_iff₀ r9).mpr d0
              have b26:(X:ℝ)/(k:ℝ) < ((X/k:ℕ):ℝ)+1:=(div_lt_iff₀ r9).mpr b7
              rw [Zh]
              constructor <;> linarith
            exact mul_le_one₀ yl (Z9 _) ii
        _ = (D:ℝ):=by simp [Nat.card_Icc]
    have sj:|∑     k∈Finset.Ioc D X,((X/k:ℕ):ℝ)*(χ k).re| ≤ 2*(q:ℝ)*(D:ℝ):=by
      have rn:(∑     k∈Finset.Ioc D X,((X/k:ℕ):ℝ)*(χ k).re) =
          ∑ m∈Finset.Icc 1 D,∑ k∈Finset.Ioc D (X/m),(χ k).re:=by
        have hl:(∑ k∈Finset.Ioc D X,((X/k:ℕ):ℝ)*(χ k).re) =
            ∑ p∈(Finset.Ioc D X).sigma (λ k ↦ Finset.Icc 1 (X/k)),(χ p.1).re:=by
          rw [← Finset.sum_sigma' (Finset.Ioc D X) (λ k ↦ Finset.Icc 1 (X/k)) (λ k _ ↦ (χ k).re)]
          refine Qb rfl λ k _ ↦ ?_
          rw [Finset.sum_const,Nat.card_Icc,nsmul_eq_mul,W4]
        have hr:(∑ m∈Finset.Icc 1 D,∑ k∈Finset.Ioc D (X/m),(χ k).re) =
            ∑ p∈(Finset.Icc 1 D).sigma (λ m ↦ Finset.Ioc D (X/m)),(χ p.2).re :=
          Finset.sum_sigma' (Finset.Icc 1 D) (λ m ↦ Finset.Ioc D (X/m)) (λ _ k ↦ (χ k).re)
        rw [hl,hr]
        refine Zc (λ p _ ↦ ⟨p.2,p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma,Finset.mem_Ioc,Finset.mem_Icc] at hp ⊢
          obtain ⟨⟨uc,ua⟩,⟨v8,hmX⟩⟩:=hp
          have tx:p.1*p.2 ≤ X:=(Q4 p.1 hmX).trans (XG X p.1)
          have d13:X < (D+1)*(D+1):=Nat.lt_succ_sqrt X
          have hmD:p.2 ≤ D:=by nlinarith
          have nh:p.1 ≤ X/p.2:=(Xa (by omega)).mpr tx
          exact ⟨⟨v8,hmD⟩,⟨uc,nh⟩⟩
        · intro p₁ _ p₂ _ a0
          rcases p₁ with ⟨k₁,m₁⟩; rcases p₂ with ⟨k₂,m₂⟩
          simp only [X3,WC] at a0
          obtain ⟨rfl,rfl⟩:=a0; rfl
        · intro p hp
          simp only [Finset.mem_sigma,Finset.mem_Ioc,Finset.mem_Icc] at hp
          obtain ⟨⟨v8,hmD⟩,⟨uc,nh⟩⟩:=hp
          have i1:p.2*p.1 ≤ X:=(Xf p.1 nh).trans (Wy X p.1)
          have ua:p.2 ≤ X:=by nlinarith
          have a69:p.1 ≤ X/p.2:=(Xa (by omega)).mpr (by linarith)
          exact ⟨⟨p.2,p.1⟩,by simp only [Finset.mem_sigma,Finset.mem_Ioc,Finset.mem_Icc]; exact ⟨⟨uc,ua⟩,⟨v8,a69⟩⟩,rfl⟩
        · intro _ _; rfl
      rw [rn]
      calc |∑ m ∈ Finset.Icc 1 D,∑ k∈Finset.Ioc D (X/m),(χ k).re|
          ≤ ∑ m∈Finset.Icc 1 D,|∑ k∈Finset.Ioc D (X/m),(χ k).re| :=
            XK _ _
        _ ≤ ∑ _m∈Finset.Icc 1 D,(2*(q:ℝ)):=by
            refine Qy λ m _ ↦ ?_
            by_cases d0:D ≤ X/m
            · have ka:∑        k∈Finset.Ioc D (X/m),(χ k).re =
                  (∑ k∈Finset.Icc 1 (X/m),χ k - ∑ k∈Finset.Icc 1 D,χ k).re:=by
                rw [sub_re,Complex.re_sum,Complex.re_sum]
                have hun:Finset.Icc 1 (X/m)=Finset.Icc 1 D ∪ Finset.Ioc D (X/m):=by
                  ext k; simp only [Finset.mem_Icc,Finset.mem_Ioc,ZD]; omega
                have hdj:Disjoint (Finset.Icc 1 D) (Finset.Ioc D (X/m)):=by
                  rw [Xi]; intro k h1 h2
                  rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
                rw [hun,ZS hdj]; ring
              rw [ka]
              calc |(∑ k∈Finset.Icc 1 (X/m),χ k - ∑ k∈Finset.Icc 1 D,χ k).re|
                  ≤ ‖∑ k∈Finset.Icc 1 (X/m),χ k - ∑ k∈Finset.Icc 1 D,χ k‖ :=
                    Zk _
                _ ≤ ‖∑ k∈Finset.Icc 1 (X/m),χ k‖ + ‖∑ k∈Finset.Icc 1 D,χ k‖ :=
                    Wi _ _
                _ ≤ (q:ℝ)+(q:ℝ):=add_le_add (norm_char_partialSum_le χ hχ _) (norm_char_partialSum_le χ hχ _)
                _ = 2*(q:ℝ):=by ring
            · have nl:Finset.Ioc D (X/m) = ∅:=by
                ext k; simp only [Finset.mem_Ioc,Finset.notMem_empty,iff_false]; omega
              rw [nl,Finset.sum_empty,abs_zero]; positivity
        _ = 2*(q:ℝ)*(D:ℝ):=by rw [Finset.sum_const,Nat.card_Icc,nsmul_eq_mul]; push_cast; ring
    have c6:(0:ℝ) < (X:ℝ):=by exact_mod_cast hX1
    have i4:((∑   k∈Finset.Icc 1 D,((X/k:ℕ):ℝ)*(χ k).re) +
        ∑ k∈Finset.Ioc D X,((X/k:ℕ):ℝ)*(χ k).re)/(X:ℝ) -
        ∑ k∈Finset.Icc 1 D,(χ k).re/(k:ℝ) =
        ((∑ k∈Finset.Icc 1 D,(((X/k:ℕ):ℝ)-(X:ℝ)/(k:ℝ))*(χ k).re) +
          ∑ k∈Finset.Ioc D X,((X/k:ℕ):ℝ)*(χ k).re)/(X:ℝ):=by
      have xu:(X:ℝ) * ∑ k∈Finset.Icc 1 D,(χ k).re/(k:ℝ) =
          ∑ k∈Finset.Icc 1 D,((X:ℝ)/(k:ℝ))*(χ k).re:=by
        rw [Zs]
        refine Qb rfl λ k _ ↦ by ring
      have b3:∑ k∈Finset.Icc 1 D,(((X/k:ℕ):ℝ)-(X:ℝ)/(k:ℝ))*(χ k).re =
          (∑ k∈Finset.Icc 1 D,((X/k:ℕ):ℝ)*(χ k).re) -
          ∑ k∈Finset.Icc 1 D,((X:ℝ)/(k:ℝ))*(χ k).re:=by
        rw [← XX]
        refine Qb rfl λ k _ ↦ by ring
      rw [b3,← xu]
      field_simp [c6.ne']; ring
    rw [Real.norm_eq_abs,i4,abs_div,Xq c6]
    refine XF ?_ c6.le
    calc |(∑ k∈Finset.Icc 1 D,(((X/k:ℕ):ℝ)-(X:ℝ)/(k:ℝ))*(χ k).re) +
          ∑ k∈Finset.Ioc D X,((X/k:ℕ):ℝ)*(χ k).re|
        ≤ |∑ k∈Finset.Icc 1 D,(((X/k:ℕ):ℝ)-(X:ℝ)/(k:ℝ))*(χ k).re| +
          |∑ k∈Finset.Ioc D X,((X/k:ℕ):ℝ)*(χ k).re|:=abs_add_le _ _
      _ ≤ (D:ℝ)+2*(q:ℝ)*(D:ℝ):=add_le_add sk sj
      _ = (2*(q:ℝ)+1)*(D:ℝ):=by ring
  · have h0:Tendsto (λ X:ℕ ↦ (2*(q:ℝ)+1)*(Real.sqrt (X:ℝ))⁻¹) atTop (𝓝 0):=by
      have hsq:Tendsto (λ X:ℕ ↦ Real.sqrt (X:ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa using (tendsto_inv_atTop_zero.comp hsq).const_mul (2*(q:ℝ)+1)
    refine XP (λ X ↦ by positivity) (λ X ↦ ?_) h0
    by_cases hX:X=0
    · subst hX; simp
    · have c6:(0:ℝ) < (X:ℝ):=by exact_mod_cast Qe hX
      have d0:(Nat.sqrt X:ℝ) ≤ Real.sqrt (X:ℝ):=by
        rw [Real.le_sqrt (by positivity) c6.le,sq]
        exact_mod_cast Nat.sqrt_le X
      have rp:Real.sqrt (X:ℝ)/(X:ℝ)=(Real.sqrt (X:ℝ))⁻¹:=by
        have p8:0 < Real.sqrt (X:ℝ):=Qp.mpr c6
        rw [div_eq_iff c6.ne',inv_mul_eq_div,eq_div_iff p8.ne',Qo c6.le]
      calc ((2*(q:ℝ)+1)*(Nat.sqrt X:ℝ))/(X:ℝ)
          ≤ ((2*(q:ℝ)+1)*Real.sqrt (X:ℝ))/(X:ℝ):=by gcongr
        _ = (2*(q:ℝ)+1)*(Real.sqrt (X:ℝ)/(X:ℝ)):=by ring
        _ = (2*(q:ℝ)+1)*(Real.sqrt (X:ℝ))⁻¹:=by rw [rp]
end E940.Siegel
end ModSiegel
section ModUniform
open Complex Real Filter Topology Finset BigOperators
open scoped ComplexOrder
namespace E940.Siegel
set_option maxHeartbeats 1000000 in
theorem uniform_siegel (ε:ℝ) (hε:0 < ε) :
    ∃ (q₁ : ℕ) (_:NeZero q₁) (χ₁:DirichletCharacter ℂ q₁) (C:ℝ),0 < C ∧
      ∀ (d₂:ℕ) [NeZero d₂] (χ₂:DirichletCharacter ℂ d₂),χ₂ ≠ 1 → χ₂^2=1 →
        DirichletCharacter.changeLevel (dvd_mul_right q₁ d₂) χ₁ *
          DirichletCharacter.changeLevel (dvd_mul_left d₂ q₁) χ₂ ≠ 1 →
        C*(d₂:ℝ)^(-ε) ≤ (DirichletCharacter.LFunction χ₂ 1).re:=by
  obtain ⟨C₁,c83,b12⟩:=estermann_ineq
  set η:ℝ:=min (1/8) (ε/16)
  have c66:0 < η:=lt_min (by norm_num) (by positivity)
  have c67:η ≤ 1/8:=min_le_left _ _
  have b31:η ≤ ε/16:=min_le_right _ _
  have qx:∃      (q₁:ℕ) (_:NeZero q₁) (χ₁:DirichletCharacter ℂ q₁) (β:ℝ),
      χ₁ ≠ 1∧χ₁^2=1∧1-η ≤ β∧β < 1 ∧
      ∀ (d₂:ℕ) [NeZero d₂] (χ₂:DirichletCharacter ℂ d₂),χ₂ ≠ 1 → χ₂^2=1 →
        DirichletCharacter.changeLevel (dvd_mul_right q₁ d₂) χ₁ *
          DirichletCharacter.changeLevel (dvd_mul_left d₂ q₁) χ₂ ≠ 1 →
        letI:NeZero (q₁*d₂):=⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne d₂)⟩
        let χ₃:DirichletCharacter ℂ (q₁*d₂) :=
          DirichletCharacter.changeLevel (dvd_mul_right q₁ d₂) χ₁ *
          DirichletCharacter.changeLevel (dvd_mul_left d₂ q₁) χ₂
        (riemannZeta (β:ℂ)*DirichletCharacter.LFunction χ₁ (β:ℂ) *
          DirichletCharacter.LFunction χ₂ (β:ℂ) *
          DirichletCharacter.LFunction χ₃ (β:ℂ)).re ≤ 0:=by
    by_cases v9:∃ (q₁:ℕ) (_:NeZero q₁) (χ₁:DirichletCharacter ℂ q₁) (β:ℝ),
        χ₁ ≠ 1∧χ₁^2=1∧1-η ≤ β∧β < 1 ∧
        DirichletCharacter.LFunction χ₁ (β:ℂ)=0
    · obtain ⟨q₁,or,χ₁,β,p2,f3,rc,ik,c8⟩:=v9
      refine ⟨q₁,or,χ₁,β,p2,f3,rc,ik,λ d₂ _ χ₂ _ _ _ ↦ ?_⟩
      simp [c8]
    · push Not at v9
      set t₀:ℝ:=1-η
      have u2:∀       {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q),
          χ ≠ 1 → χ^2=1 → 0 < (DirichletCharacter.LFunction χ (t₀:ℂ)).re:=by
        intro q _ χ hχ i7
        have oo:0 < (DirichletCharacter.LFunction χ ((1:ℝ):ℂ)).re :=
          LFunction_re_pos_of_one_le hχ i7 le_rfl
        have a4:∀ t∈Set.Icc t₀ 1,(DirichletCharacter.LFunction χ (t:ℂ)).re ≠ 0:=by
          intro t ht c8
          have pb:(DirichletCharacter.LFunction χ (t:ℂ)).im=0 :=
            LFunction_im_eq_zero_of_real hχ i7 (by dsimp only [t₀] at ht; linarith [ht.1])
          have h0:DirichletCharacter.LFunction χ (t:ℂ)=0:=Complex.ext c8 pb
          rcases lt_or_eq_of_le ht.2 with b7 | rfl
          · exact v9 q inferInstance χ t hχ i7 ht.1 b7 h0
          · exact absurd c8 oo.ne'
        by_contra d0
        push Not at d0
        have b7:(DirichletCharacter.LFunction χ (t₀:ℂ)).re < 0 :=
          lt_of_le_of_ne d0 (a4 t₀ ⟨le_rfl,by dsimp only [t₀]; linarith⟩)
        let g:ℝ → ℝ:=fun t => (DirichletCharacter.LFunction χ (t:ℂ)).re
        have n0:Continuous g :=
          Qw.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal)
        obtain ⟨t,ht,m3⟩:=intermediate_value_Icc (by dsimp only [t₀]; linarith:t₀ ≤ 1)
          n0.continuousOn ⟨b7.le,oo.le⟩
        exact a4 t ht m3
      have b20:Squarefree 3:=(Nat.prime_iff.mp (by decide:Nat.Prime 3)).squarefree
      have zq:Odd 3:=⟨1,rfl⟩
      have m7:1 < 3:=by omega
      have ii:jacobiChar 3 m7 ≠ 1:=jacobiChar_ne_one b20 zq m7
      have fa:jacobiChar 3 m7^2=1:=jacobiChar_sq_eq_one 3 m7
      refine ⟨3,inferInstance,jacobiChar 3 m7,t₀,ii,fa,le_rfl,by dsimp only [t₀]; linarith,?_⟩
      intro d₂ _ χ₂ i7 ks zt
      have g6:=NeZero.pos d₂
      have:NeZero (3*d₂):=⟨by omega⟩
      dsimp only
      let χ₃:DirichletCharacter ℂ (3*d₂) :=
        DirichletCharacter.changeLevel (dvd_mul_right 3 d₂) (jacobiChar 3 m7) *
        DirichletCharacter.changeLevel (dvd_mul_left d₂ 3) χ₂
      have qy:χ₃^2=1:=by
        dsimp only [χ₃]
        rw [mul_pow,← map_pow,← map_pow,fa,ks,map_one,map_one,one_mul]
      have ⟨ku,x8⟩:=riemannZeta_neg_of_Ioo (x:=t₀) (by dsimp only [t₀]; linarith) (by dsimp only [t₀]; linarith)
      have jj:=LFunction_im_eq_zero_of_real ii fa (x:=t₀) (by dsimp only [t₀]; linarith)
      have ji:=LFunction_im_eq_zero_of_real i7 ks (x:=t₀) (by dsimp only [t₀]; linarith)
      have ug:=LFunction_im_eq_zero_of_real zt qy (x:=t₀) (by dsimp only [t₀]; linarith)
      have oj:=u2 (jacobiChar 3 m7) ii fa
      have v3:=u2 χ₂ i7 ks
      have hr3:=u2 χ₃ zt qy
      have mm:(riemannZeta (t₀:ℂ) *
          DirichletCharacter.LFunction (jacobiChar 3 m7) (t₀:ℂ) *
          DirichletCharacter.LFunction χ₂ (t₀:ℂ) *
          DirichletCharacter.LFunction χ₃ (t₀:ℂ)).re =
          (riemannZeta (t₀:ℂ)).re *
          (DirichletCharacter.LFunction (jacobiChar 3 m7) (t₀:ℂ)).re *
          (DirichletCharacter.LFunction χ₂ (t₀:ℂ)).re *
          (DirichletCharacter.LFunction χ₃ (t₀:ℂ)).re:=by
        simp [Complex.mul_re,Complex.mul_im,ku,jj,ji,ug]
      change (riemannZeta (t₀:ℂ)*DirichletCharacter.LFunction (jacobiChar 3 m7) (t₀:ℂ) *
        DirichletCharacter.LFunction χ₂ (t₀:ℂ) *
        DirichletCharacter.LFunction χ₃ (t₀:ℂ)).re ≤ 0
      rw [mm]
      have b25:0 < (DirichletCharacter.LFunction (jacobiChar 3 m7) (t₀:ℂ)).re *
          (DirichletCharacter.LFunction χ₂ (t₀:ℂ)).re *
          (DirichletCharacter.LFunction χ₃ (t₀:ℂ)).re:=by positivity
      nlinarith
  obtain ⟨q₁,c93,χ₁,β,p2,f3,rc,ik,zm⟩:=qx
  have vv:0 < (DirichletCharacter.LFunction χ₁ 1).re:=by
    simpa using LFunction_re_pos_of_one_le p2 f3 (x:=1) le_rfl
  let K_exp:ℝ:=Real.exp (2*η)*(8*C₁)^(4*η)*(3+2/ε)*(q₁:ℝ)^ε *
    (DirichletCharacter.LFunction χ₁ 1).re
  have c80:0 < K_exp:=by
    have b75:(0:ℝ) < (q₁:ℝ):=Nat.cast_pos.mpr (NeZero.pos q₁)
    positivity
  let c_big:ℝ:=(1-β)/(2*K_exp)
  have ke:0 < c_big:=div_pos (by linarith) (by positivity)
  refine ⟨q₁,inferInstance,χ₁,c_big,ke,?_⟩
  intro d₂ _ χ₂ p6 f7 p5
  have g6:=NeZero.pos d₂
  have:NeZero (q₁*d₂):=⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne d₂)⟩
  let χ₃:DirichletCharacter ℂ (q₁*d₂) :=
    DirichletCharacter.changeLevel (dvd_mul_right q₁ d₂) χ₁ *
    DirichletCharacter.changeLevel (dvd_mul_left d₂ q₁) χ₂
  have ez:χ₃^2=1:=by
    dsimp only [χ₃]
    rw [mul_pow,← map_pow,← map_pow,f3,f7,map_one,map_one,one_mul]
  set Q:ℝ:=(q₁*d₂:ℝ)
  have qb:1 ≤ Q:=by
    have h1:(1:ℝ) ≤ (q₁:ℝ):=by exact_mod_cast NeZero.pos q₁
    have h2:(1:ℝ) ≤ (d₂:ℝ):=by exact_mod_cast (by omega:1 ≤ d₂)
    dsimp only [Q]; nlinarith
  have qc:(1:ℝ) ≤ 8*C₁*Q^2:=by nlinarith
  have b88:(1/4:ℝ) ≤ Real.log (4/3:ℝ):=by
    have:=X5 (by norm_num:(0:ℝ) < 4/3)
    linarith
  have j8:0 < Real.log (4/3:ℝ):=by linarith
  set R:ℝ:=Real.log (8*C₁*Q^2)/Real.log (4/3:ℝ)
  have b07:0 ≤ R:=div_nonneg (Real.log_nonneg qc) j8.le
  set M:ℕ:=Nat.ceil R+1
  have hM1:1 ≤ M:=by omega
  have b11:R ≤ (M:ℝ):=by
    have:=Nat.le_ceil R
    dsimp only [M]; push_cast; linarith
  have d12:(M:ℝ) ≤ R+2:=by
    have b7:(Nat.ceil R:ℝ) < R+1:=Nat.ceil_lt_add_one b07
    dsimp only [M]; push_cast; linarith
  have fh:4*C₁*Q^2*((3/4:ℝ)^M)    ≤ 1/2:=by
    have d4:(8*C₁*Q^2) ≤ (4/3:ℝ)^M:=by
      rw [← Real.rpow_natCast (4/3:ℝ) M]
      have h1:Real.log (8*C₁*Q^2) ≤ (M:ℝ)*Real.log (4/3:ℝ):=by
        have:=Qa b11 j8.le
        rwa [div_mul_cancel₀ _ j8.ne'] at this
      have h2:Real.exp (Real.log (8*C₁*Q^2)) ≤ Real.exp ((M:ℝ)*Real.log (4/3:ℝ)) :=
        Real.exp_le_exp.mpr h1
      rw [Real.exp_log (by linarith)] at h2
      rw [Xe (by norm_num:(0:ℝ) < 4/3)]
      simpa [mul_comm] using h2
    have bv:(3/4:ℝ)^M=((4/3:ℝ)^M)⁻¹:=by
      rw [← inv_pow]; norm_num
    rw [bv,mul_inv_le_iff₀ (by positivity)]
    linarith
  have c81:=b12 χ₁ χ₂ p2 p6 f3 f7 p5 β (by linarith) ik M hM1
  have hF0:=zm d₂ χ₂ p6 f7 p5
  have pc:(1/2:ℝ)    ≤
      (DirichletCharacter.LFunction χ₁ 1*DirichletCharacter.LFunction χ₂ 1 *
        DirichletCharacter.LFunction χ₃ 1).re*((2-β)^M)/(1-β):=by
    dsimp only [Q] at fh
    linarith
  have jj:(DirichletCharacter.LFunction χ₁ 1).im=0:=by
    simpa using LFunction_im_eq_zero_of_real p2 f3 one_pos
  have ji:(DirichletCharacter.LFunction χ₂ 1).im=0:=by
    simpa using LFunction_im_eq_zero_of_real p6 f7 one_pos
  have ug:(DirichletCharacter.LFunction χ₃ 1).im=0:=by
    simpa using LFunction_im_eq_zero_of_real p5 ez one_pos
  have qm:(DirichletCharacter.LFunction χ₁ 1*DirichletCharacter.LFunction χ₂ 1 *
      DirichletCharacter.LFunction χ₃ 1).re =
      (DirichletCharacter.LFunction χ₁ 1).re*(DirichletCharacter.LFunction χ₂ 1).re *
      (DirichletCharacter.LFunction χ₃ 1).re:=by
    simp [Complex.mul_re,Complex.mul_im,jj,ji,ug]
  rw [qm] at pc
  have zk:(DirichletCharacter.LFunction χ₃ 1).re ≤ (3+2/ε)*Q^(ε/2):=by
    have h1:(DirichletCharacter.LFunction χ₃ 1).re ≤ 3+Real.log Q:=by
      have o7:=norm_LFunction_one_le χ₃ p5
      push_cast at o7
      exact (Complex.re_le_norm _).trans o7
    have c74:Real.log Q ≤ (2/ε)*Q^(ε/2):=by
      have qa:0 < Q:=by linarith
      have f8:=Real.log_le_sub_one_of_pos (Wo qa (ε/2))
      rw [Real.log_rpow qa] at f8
      have h2:(ε/2)*Real.log Q ≤ Q^(ε/2):=by linarith
      have h3:=Qd h2 (by positivity:(0:ℝ) ≤ 2/ε)
      have i5:(2/ε)*((ε/2)*Real.log Q)=Real.log Q:=by field_simp
      linarith
    have a21:1 ≤ Q^(ε/2):=Real.one_le_rpow qb (by positivity)
    nlinarith
  have xf:(2-β)^M    ≤ Real.exp (2*η)*(8*C₁)^(4*η)*Q^(ε/2):=by
    have h2β:2-β ≤ Real.exp η:=by
      have:=Real.add_one_le_exp η
      linarith
    have h1:(2-β)^M ≤ Real.exp (η*(M:ℝ)):=by
      calc (2-β)^M ≤ (Real.exp η)^M:=pow_le_pow_left₀ (by linarith) h2β M
        _ = Real.exp ((M:ℝ)*η):=(Real.exp_nat_mul η M).symm
        _ = Real.exp (η*(M:ℝ)):=by ring_nf
    have h2:η*(M:ℝ) ≤ 2*η+4*η*Real.log (8*C₁*Q^2):=by
      have vn:R ≤ 4*Real.log (8*C₁*Q^2):=by
        dsimp only [R]
        rw [div_le_iff₀ j8]
        have hln:0 ≤ Real.log (8*C₁*Q^2):=Real.log_nonneg qc
        nlinarith
      nlinarith
    have h3:Real.exp (η*(M:ℝ)) ≤ Real.exp (2*η)*(8*C₁*Q^2)^(4*η):=by
      calc Real.exp (η*(M:ℝ))
          ≤ Real.exp (2*η+4*η*Real.log (8*C₁*Q^2)):=Real.exp_le_exp.mpr h2
        _ = Real.exp (2*η)*Real.exp (Real.log (8*C₁*Q^2)*(4*η)):=by
            rw [Real.exp_add]; ring_nf
        _ = Real.exp (2*η)*(8*C₁*Q^2)^(4*η):=by
            rw [Xe (by linarith)]
    have h4:(8*C₁*Q^2)^(4*η) ≤ (8*C₁)^(4*η)*Q^(ε/2):=by
      rw [Xm (by positivity) (by positivity)]
      refine Qd ?_ (by positivity)
      rw [show Q^2=Q^(2:ℝ) by norm_cast,← Real.rpow_mul (by linarith)]
      exact QE qb (by linarith)
    calc (2 - β)^M ≤ Real.exp (η*(M:ℝ)):=h1
      _ ≤ Real.exp (2*η)*(8*C₁*Q^2)^(4*η):=h3
      _ ≤ Real.exp (2*η)*((8*C₁)^(4*η)*Q^(ε/2)) :=
          Qd h4 (by positivity)
      _ = Real.exp (2*η)*(8*C₁)^(4*η)*Q^(ε/2):=by ring
  have vu:0 < (DirichletCharacter.LFunction χ₂ 1).re:=by
    simpa using LFunction_re_pos_of_one_le p6 f7 (x:=1) le_rfl
  have c34:0 < (DirichletCharacter.LFunction χ₃ 1).re:=by
    simpa using LFunction_re_pos_of_one_le p5 ez (x:=1) le_rfl
  have zh:Q^(ε/2)*Q^(ε/2)=(q₁:ℝ)^ε*(d₂:ℝ)^ε:=by
    rw [← ZO (by linarith),show ε/2+ε/2=ε by ring]
    dsimp only [Q]
    exact Xm (by positivity) (by positivity)
  have mr:(DirichletCharacter.LFunction       χ₁ 1).re*(DirichletCharacter.LFunction χ₂ 1).re *
      (DirichletCharacter.LFunction χ₃ 1).re*(2-β)^M ≤
      (DirichletCharacter.LFunction χ₂ 1).re*K_exp*(d₂:ℝ)^ε:=by
    have b2:=mul_le_mul zk xf (pow_nonneg (by linarith) M) (by positivity)
    have fz:=Qd b2 (mul_pos vv vu).le
    calc (DirichletCharacter.LFunction χ₁ 1).re*(DirichletCharacter.LFunction χ₂ 1).re *
          (DirichletCharacter.LFunction χ₃ 1).re*(2-β)^M
        = ((DirichletCharacter.LFunction χ₁ 1).re*(DirichletCharacter.LFunction χ₂ 1).re) *
          ((DirichletCharacter.LFunction χ₃ 1).re*(2-β)^M):=by ring
      _ ≤ ((DirichletCharacter.LFunction χ₁ 1).re*(DirichletCharacter.LFunction χ₂ 1).re) *
          (((3+2/ε)*Q^(ε/2))*(Real.exp (2*η)*(8*C₁)^(4*η)*Q^(ε/2))):=fz
      _ = (DirichletCharacter.LFunction χ₂ 1).re *
          (Real.exp (2*η)*(8*C₁)^(4*η)*(3+2/ε) *
            (DirichletCharacter.LFunction χ₁ 1).re)*(Q^(ε/2)*Q^(ε/2)):=by ring
      _ = (DirichletCharacter.LFunction χ₂ 1).re*K_exp*(d₂:ℝ)^ε:=by
          rw [zh]; dsimp only [K_exp]; ring
  have h1β:0 < 1-β:=by linarith
  have b95:(1-β)/2    ≤ (DirichletCharacter.LFunction χ₂ 1).re*K_exp*(d₂:ℝ)^ε:=by
    have f8:(1-β)/2 ≤ (DirichletCharacter.LFunction χ₁ 1).re*(DirichletCharacter.LFunction χ₂ 1).re *
        (DirichletCharacter.LFunction χ₃ 1).re*(2-β)^M:=by
      rw [le_div_iff₀ h1β] at pc; linarith
    exact f8.trans mr
  rw [Xl (by positivity)]
  have uv:0 < (d₂:ℝ)^ε:=by positivity
  dsimp only [c_big]
  rw [mul_inv_le_iff₀ uv,div_le_iff₀ (by positivity:(0:ℝ) < 2*K_exp)]
  linarith
end E940.Siegel
end ModUniform
namespace E940.Siegel
noncomputable def chiFour:DirichletCharacter ℂ 4 where
  toFun x:=(ZMod.χ₄ x:ℂ)
  map_one':=by simp
  map_mul' x y:=by rw [map_mul,Int.cast_mul]
  map_nonunit' x hx:=by simp [Zw ZMod.χ₄ hx]
noncomputable def twist (d:ℕ) (hd:1 < d):DirichletCharacter ℂ (4*d) :=
  DirichletCharacter.changeLevel (dvd_mul_right 4 d) chiFour *
    DirichletCharacter.changeLevel (dvd_mul_left d 4) (jacobiChar d hd)
def twistVal (d n:ℕ):ℤ:=ZMod.χ₄ (n:ZMod 4)*jacobiSym (n:ℤ) d
lemma twist_apply_nat (d:ℕ) (hd:1 < d) (n:ℕ) :
    twist d hd (n:ZMod (4*d))=(twistVal d n:ℂ):=by
  have:NeZero d:=⟨by omega⟩
  have:NeZero (4*d):=⟨by omega⟩
  have a0:(twistVal d n:ℂ)=chiFour (n:ZMod 4)*jacobiChar d hd (n:ZMod d):=by
    rw [twistVal,Int.cast_mul,jacobiChar_apply_nat]
    rfl
  rw [a0]
  by_cases hu:IsUnit (n:ZMod (4*d))
  · unfold twist
    have z8:(n:ZMod (4*d))=(hu.unit:ZMod (4*d)):=hu.unit_spec.symm
    rw [Xy,z8,
        DirichletCharacter.changeLevel_eq_cast_of_dvd chiFour (dvd_mul_right 4 d) hu.unit,
        DirichletCharacter.changeLevel_eq_cast_of_dvd (jacobiChar d hd) (dvd_mul_left d 4) hu.unit,
        ← z8,ZMod.cast_natCast (dvd_mul_right 4 d),ZMod.cast_natCast (dvd_mul_left d 4)]
  · rw [Zw                  _ hu]
    by_cases h4:IsUnit (n:ZMod 4)
    · have ut:¬ IsUnit (n:ZMod d):=by
        intro ut
        exact hu ((ZMod.isUnit_iff_coprime _ _).mpr
          (((ZMod.isUnit_iff_coprime _ _).mp h4).mul_right ((ZMod.isUnit_iff_coprime _ _).mp ut)))
      rw [Zw _ ut,mul_zero]
    · rw [Zw _ h4,zero_mul]
lemma twistVal_one (d:ℕ):twistVal d 1=1:=by
  simp [twistVal,QS]
lemma twistVal_mul (d a b:ℕ):twistVal d (a*b)=twistVal d a*twistVal d b:=by
  simp only [twistVal,Nat.cast_mul,map_mul,jacobiSym.mul_left]
  ring
lemma twistVal_two (d:ℕ):twistVal d 2=0:=by
  rw [twistVal,ZMod.χ₄_nat_eq_if_mod_four]
  norm_num
lemma twistVal_prime {d:ℕ} (hm:d%4=1) (p:ℕ) (hp:p.Prime) (a7:p ≠ 2) :
    twistVal d p=jacobiSym (-(d:ℤ)) p:=by
  have ho:Odd p:=hp.odd_of_ne_two a7
  rw [twistVal,show -(d:ℤ)=(-1:ℤ)*d by ring,jacobiSym.mul_left,
      Ql ho,Qf hm ho]
lemma chiFour_sq_eq_one:chiFour^2=1:=by
  ext u
  rw [Xu _ Zn,ZL u.isUnit]
  change ((ZMod.χ₄ (u:ZMod 4):ℂ)^2)=1
  have h:∀ v:(ZMod 4)ˣ,ZMod.χ₄ (v:ZMod 4)^2=1:=by decide
  exact_mod_cast h u
lemma twist_sq_eq_one (d:ℕ) (hd:1 < d):twist d hd^2=1:=by
  rw [twist,mul_pow,← map_pow,← map_pow,chiFour_sq_eq_one,
      jacobiChar_sq_eq_one,map_one,map_one,one_mul]
lemma twist_ne_one {d:ℕ} (d7:Squarefree d) (hm:d%4=1) (hd:1 < d) :
    twist d hd ≠ 1 :=
  jacobiChar_prod_ne_one (q₁:=4) d7 (Qm.mpr (by omega)) (by omega) chiFour
lemma twist_prod_ne_one {q d:ℕ} [NeZero q] (d7:Squarefree d) (ho:Odd d)
    (ws:q*4 < d) (χ:DirichletCharacter ℂ q) (hd:1 < d) :
    DirichletCharacter.changeLevel (dvd_mul_right q (4*d)) χ *
      DirichletCharacter.changeLevel (dvd_mul_left (4*d) q) (twist d hd) ≠ 1:=by
  let ψ:=DirichletCharacter.changeLevel (dvd_mul_right q 4) χ *
    DirichletCharacter.changeLevel (dvd_mul_left 4 q) chiFour
  have hn:=jacobiChar_prod_ne_one d7 ho ws ψ
  have aux:∀ (N:ℕ) (hN:q*4*d=N) (ha:q*4∣N) (hb:d∣N),
      DirichletCharacter.changeLevel ha ψ *
        DirichletCharacter.changeLevel hb (jacobiChar d hd) ≠ 1:=by
    rintro N rfl ha hb
    exact hn
  have hx:=aux (q*(4*d)) (mul_assoc q 4 d) (by rw [← mul_assoc]; exact dvd_mul_right _ _)
    (dvd_trans (dvd_mul_left _ _) (dvd_mul_left (4*d) q))
  dsimp only [ψ] at hx
  rw [map_mul,← DirichletCharacter.changeLevel_trans,← DirichletCharacter.changeLevel_trans] at hx
  rw [twist,map_mul,← mul_assoc (DirichletCharacter.changeLevel (dvd_mul_right q (4*d)) χ),← DirichletCharacter.changeLevel_trans,
    ← DirichletCharacter.changeLevel_trans]
  exact hx
end E940.Siegel
section ModClassNumber
open Finset BigOperators Filter Topology Matrix
namespace E940.ClassNumber
structure BQF (d:ℕ) where
  a:ℤ
  b:ℤ
  c:ℤ
  ha:0 < a
  hc:0 < c
  hdisc:4*a*c-b^2=(d:ℤ)
namespace BQF
lemma ext {d:ℕ} {f g:BQF d} (ha:f.a=g.a) (hb:f.b=g.b) (hc:f.c=g.c):f=g:=by
  cases f; cases g; dsimp at ha hb hc; subst ha hb hc; rfl
instance (d:ℕ):DecidableEq (BQF d):=fun f g =>
  if h:f.a=g.a∧f.b=g.b∧f.c=g.c then
    isTrue (BQF.ext h.1 h.2.1 h.2.2)
  else
    isFalse λ a0 ↦ h ⟨congrArg BQF.a a0,congrArg BQF.b a0,congrArg BQF.c a0⟩
def eval {d:ℕ} (f:BQF d) (x y:ℤ):ℤ :=
  f.a*x^2+f.b*x*y+f.c*y^2
def conj {d:ℕ} (f:BQF d):BQF d :=
  ⟨f.a,-f.b,f.c,f.ha,f.hc,by linear_combination f.hdisc⟩
lemma eval_pos {d:ℕ} (hd:0 < d) (f:BQF d) {x y:ℤ} (hxy:x ≠ 0∨y ≠ 0) :
    0 < f.eval x y:=by
  have h4:4*f.a*f.eval x y=(2*f.a*x+f.b*y)^2+(d:ℤ)*y^2:=by
    dsimp only [eval]; linear_combination y^2*f.hdisc
  have hdZ:(0:ℤ) < (d:ℤ):=by exact_mod_cast hd
  by_cases hy:y=0
  · subst hy
    have hx:x ≠ 0:=hxy.resolve_right (not_not.mpr rfl)
    have ds:0 < x^2:=by rcases lt_or_gt_of_ne hx with h | h <;> nlinarith
    have pu:0 < (2*f.a*x)^2:=by
      have:2*f.a*x ≠ 0:=mul_ne_zero (mul_ne_zero (by decide) f.ha.ne') hx
      rcases lt_or_gt_of_ne this with h | h <;> nlinarith
    nlinarith [f.ha]
  · have dr:0 < y^2:=by rcases lt_or_gt_of_ne hy with h | h <;> nlinarith
    nlinarith [f.ha,Qg (2*f.a*x+f.b*y)]
def isReduced {d:ℕ} (f:BQF d):Prop :=
  |f.b| ≤ f.a∧f.a ≤ f.c
def shift {d:ℕ} (f:BQF d) (k:ℤ) (hd:0 < d):BQF d :=
  ⟨f.a,f.b+2*k*f.a,f.a*k^2+f.b*k+f.c,f.ha,
    by have:=eval_pos hd f (x:=k) (y:=1) (Or.inr one_ne_zero); dsimp only [eval] at this; linarith,
    by linear_combination f.hdisc⟩
def swap {d:ℕ} (f:BQF d):BQF d :=
  ⟨f.c,-f.b,f.a,f.hc,f.ha,by linear_combination f.hdisc⟩
def SL2Equiv {d:ℕ} (f g:BQF d):Prop :=
  ∃ M:Matrix (Fin 2) (Fin 2) ℤ,M.det=1 ∧
    ∀ x y:ℤ,f.eval (M 0 0*x+M 0 1*y) (M 1 0*x+M 1 1*y)=g.eval x y
def GL2Equiv {d:ℕ} (f g:BQF d):Prop :=
  ∃ M:Matrix (Fin 2) (Fin 2) ℤ,(M.det=1∨M.det = -1) ∧
    ∀ x y:ℤ,f.eval (M 0 0*x+M 0 1*y) (M 1 0*x+M 1 1*y)=g.eval x y
lemma SL2Equiv.refl {d:ℕ} (f:BQF d):SL2Equiv f f :=
  ⟨1,Matrix.det_one,λ x y ↦ by simp⟩
lemma SL2Equiv.trans {d:ℕ} {f g h:BQF d} (h1:SL2Equiv f g) (h2:SL2Equiv g h) :
    SL2Equiv f h:=by
  obtain ⟨M₁,q8,uo⟩:=h1
  obtain ⟨M₂,g6,un⟩:=h2
  refine ⟨M₁*M₂,by rw [XH,q8,g6,mul_one],λ x y ↦ ?_⟩
  have bs:f.eval   ((M₁*M₂) 0 0*x+(M₁*M₂) 0 1*y) ((M₁*M₂) 1 0*x+(M₁*M₂) 1 1*y) =
      f.eval (M₁ 0 0*(M₂ 0 0*x+M₂ 0 1*y)+M₁ 0 1*(M₂ 1 0*x+M₂ 1 1*y))
        (M₁ 1 0*(M₂ 0 0*x+M₂ 0 1*y)+M₁ 1 1*(M₂ 1 0*x+M₂ 1 1*y)):=by
    simp only [Matrix.mul_apply,Fin.sum_univ_two]; congr 1 <;> ring
  rw [bs,uo,un]
lemma GL2Equiv.trans {d:ℕ} {f g h:BQF d} (h1:GL2Equiv f g) (h2:GL2Equiv g h) :
    GL2Equiv f h:=by
  obtain ⟨M₁,q8,uo⟩:=h1
  obtain ⟨M₂,g6,un⟩:=h2
  refine ⟨M₁*M₂,?_,λ x y ↦ ?_⟩
  · rw [XH]; rcases q8 with h1 | h1 <;> rcases g6 with h2 | h2 <;> simp [h1,h2]
  · have bs:f.eval   ((M₁*M₂) 0 0*x+(M₁*M₂) 0 1*y) ((M₁*M₂) 1 0*x+(M₁*M₂) 1 1*y) =
        f.eval (M₁ 0 0*(M₂ 0 0*x+M₂ 0 1*y)+M₁ 0 1*(M₂ 1 0*x+M₂ 1 1*y))
          (M₁ 1 0*(M₂ 0 0*x+M₂ 0 1*y)+M₁ 1 1*(M₂ 1 0*x+M₂ 1 1*y)):=by
      simp only [Matrix.mul_apply,Fin.sum_univ_two]; congr 1 <;> ring
    rw [bs,uo,un]
lemma GL2Equiv.symm {d:ℕ} {f g:BQF d} (h:GL2Equiv f g):GL2Equiv g f:=by
  obtain ⟨M,d8,he⟩:=h
  let N:Matrix (Fin 2) (Fin 2) ℤ:=M.det • !![M 1 1,-M 0 1; -M 1 0,M 0 0]
  have us:M.det^2=1:=by rcases d8 with h1 | h1 <;> simp [h1]
  have km:M*N=1:=by
    ext i j
    have aj:M 0 0*M 1 1-M 0 1*M 1 0=M.det:=(Zi M).symm
    fin_cases i <;> fin_cases j <;> simp [N,Matrix.mul_apply,Fin.sum_univ_two]
    · linear_combination M.det*aj+us
    · ring
    · ring
    · linear_combination M.det*aj+us
  refine ⟨N,?_,λ x y ↦ ?_⟩
  · have h1:M.det*N.det=1:=by rw [← XH,km,Matrix.det_one]
    rcases d8 with g7 | g7 <;> rw [g7] at h1
    · left; linarith
    · right; linarith
  · have hx:M 0 0*(N 0 0*x+N 0 1*y)+M 0 1*(N 1 0*x+N 1 1*y)=x:=by
      have h00:=congrFun (congrFun km 0) 0
      have h01:=congrFun (congrFun km 0) 1
      simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply_eq,Wz (by decide:(0:Fin 2) ≠ 1)] at h00 h01
      linear_combination x*h00+y*h01
    have hy:M 1 0*(N 0 0*x+N 0 1*y)+M 1 1*(N 1 0*x+N 1 1*y)=y:=by
      have kq:=congrFun (congrFun km 1) 0
      have kp:=congrFun (congrFun km 1) 1
      simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply_eq,Wz (by decide:(1:Fin 2) ≠ 0)] at kq kp
      linear_combination x*kq+y*kp
    have h:=he (N 0 0*x+N 0 1*y) (N 1 0*x+N 1 1*y)
    rw [hx,hy] at h
    exact h.symm
lemma sl2Equiv_shift {d:ℕ} (f:BQF d) (k:ℤ) (hd:0 < d) :
    SL2Equiv f (f.shift k hd):=by
  refine ⟨!![1,k; 0,1],by simp [Zi],λ x y ↦ ?_⟩
  simp [eval,shift]; ring
lemma sl2Equiv_swap {d:ℕ} (f:BQF d):SL2Equiv f f.swap:=by
  refine ⟨!![0,-1; 1,0],by simp [Zi],λ x y ↦ ?_⟩
  simp [eval,swap]; ring
inductive StepEquiv {d:ℕ} (hd:0 < d):BQF d → BQF d → Prop
  | refl (f:BQF d):StepEquiv hd f f
  | shift (f g:BQF d) (k:ℤ):StepEquiv hd (f.shift k hd) g → StepEquiv hd f g
  | swap (f g:BQF d):StepEquiv hd f.swap g → StepEquiv hd f g
lemma StepEquiv.toSL2 {d:ℕ} {hd:0 < d} {f g:BQF d} (h:StepEquiv hd f g) :
    SL2Equiv f g:=by
  induction h with
  | refl f => exact SL2Equiv.refl f
  | shift f g k _ ih => exact (sl2Equiv_shift f k hd).trans ih
  | swap f g _ ih => exact (sl2Equiv_swap f).trans ih
theorem exists_reduced_stepEquiv {d:ℕ} (hd:0 < d) (f:BQF d) :
    ∃ g:BQF d,g.isReduced∧StepEquiv hd f g:=by
  suffices h:∀ n:ℕ,∀ f:BQF d,f.a.toNat ≤ n → ∃ g:BQF d,g.isReduced∧StepEquiv hd f g from
    h f.a.toNat f le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hfn
    set m:=f.a
    have hm:0 < m:=f.ha
    set k:=(-(f.b)+m)/(2*m)
    have a3:(2*m)*k+(-(f.b)+m) % (2*m) = -(f.b)+m :=
      We (-(f.b)+m) (2*m)
    have b23:0 ≤ (-(f.b)+m) % (2*m):=XB _ (by omega)
    have b24:(-(f.b)+m) % (2*m) < 2*m:=Xv _ (by omega)
    set f₁:=f.shift k hd
    have r1:|f₁.b| ≤ f₁.a:=by
      dsimp only [f₁,shift]
      rw [Zh]
      constructor <;> nlinarith
    by_cases j3:f₁.a ≤ f₁.c
    · exact ⟨f₁,⟨r1,j3⟩,StepEquiv.shift f f₁ k (StepEquiv.refl f₁)⟩
    · have b7:f₁.swap.a.toNat < n:=by
        dsimp only [swap,f₁,shift] at j3 ⊢
        omega
      obtain ⟨g,uh,f8⟩:=ih f₁.swap.a.toNat b7 f₁.swap le_rfl
      exact ⟨g,uh,StepEquiv.shift f g k (StepEquiv.swap f₁ g f8)⟩
noncomputable def reducedForms (d:ℕ):Finset (BQF d) :=
  let boxA:=Finset.Icc (1:ℤ) (d:ℤ)
  let boxB:=Finset.Icc (-(d:ℤ)) (d:ℤ)
  let boxC:=Finset.Icc (1:ℤ) (d:ℤ)
  let S:Finset (ℤ × ℤ × ℤ):=(boxA ×ˢ (boxB ×ˢ boxC)).filter λ t ↦
    4*t.1*t.2.2-t.2.1^2=(d:ℤ) ∧ |t.2.1| ≤ t.1∧t.1 ≤ t.2.2
  S.attach.image λ (t:{p // p∈S}) ↦
    let h1:=(Zm.mp (Qc.mp t.2).1)
    let h2:=(Zm.mp h1.2)
    let ha:0 < t.1.1:=by have:=(Finset.mem_Icc.mp h1.1).1; omega
    let hc:0 < t.1.2.2:=by have:=(Finset.mem_Icc.mp h2.2).1; omega
    ⟨t.1.1,t.1.2.1,t.1.2.2,ha,hc,(Qc.mp t.2).2.1⟩
lemma mem_reducedForms_iff {d:ℕ} (hd:0 < d) (f:BQF d) :
    f∈reducedForms d↔f.isReduced:=by
  constructor
  · intro hf
    simp only [reducedForms,Finset.mem_image,Finset.mem_attach,true_and,Subtype.exists] at hf
    obtain ⟨t,ht,a0⟩:=hf
    have s2:=(Qc.mp ht).2
    have ha:=congrArg BQF.a a0
    have hb:=congrArg BQF.b a0
    have hc:=congrArg BQF.c a0
    dsimp only at ha hb hc
    dsimp only [isReduced]
    rw [← ha,← hb,← hc]; exact ⟨s2.2.1,s2.2.2⟩
  · intro ⟨en,j3⟩
    have zg:f.a ≤ (d:ℤ):=by
      have cw:f.b^2 ≤ f.a^2:=by nlinarith [(Zh.mp en).1,(Zh.mp en).2]
      have d15:3*f.a^2 ≤ (d:ℤ):=by nlinarith [f.hdisc,f.ha]
      nlinarith [f.ha]
    have zc:-(d:ℤ) ≤ f.b∧f.b ≤ (d:ℤ):=by
      have:=Zh.mp en; constructor <;> linarith
    have za:f.c ≤ (d:ℤ):=by
      have cw:f.b^2 ≤ f.a*f.c:=by nlinarith [(Zh.mp en).1,(Zh.mp en).2,f.ha]
      have h3c:3*f.a*f.c ≤ (d:ℤ):=by linarith [f.hdisc]
      nlinarith [f.ha,f.hc]
    simp only [reducedForms,Finset.mem_image,Finset.mem_attach,true_and,Subtype.exists]
    refine ⟨(f.a,(f.b,f.c)),?_,BQF.ext rfl rfl rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Zm.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith [f.ha],zg⟩,
      Zm.mpr ⟨Finset.mem_Icc.mpr zc,Finset.mem_Icc.mpr ⟨by linarith [f.hc],za⟩⟩⟩,
      f.hdisc,en,j3⟩
noncomputable def repForm {d:ℕ} (f:BQF d) (n:ℕ):Finset (ℤ × ℤ) :=
  let B:ℤ:=2*(n:ℤ)+1
  (Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).filter λ p ↦ f.eval p.1 p.2=(n:ℤ)
lemma mem_repForm_iff {d:ℕ} (hd:0 < d) {f:BQF d} (hf:f.isReduced) (n:ℕ) (p:ℤ × ℤ) :
    p∈repForm f n↔f.eval p.1 p.2=(n:ℤ):=by
  simp only [repForm,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,Wb]
  intro h
  have h4:4*f.a*(n:ℤ)=(2*f.a*p.1+f.b*p.2)^2+(d:ℤ)*p.2^2:=by
    rw [← h]; dsimp only [eval]; linear_combination p.2^2*f.hdisc
  have c69:p.2^2 ≤ 4*f.a*(n:ℤ):=by
    have g7:(1:ℤ) ≤ (d:ℤ):=by exact_mod_cast hd
    nlinarith [Qg (2*f.a*p.1+f.b*p.2),Qg p.2]
  have b40:3*p.2^2 ≤ 4*(n:ℤ):=by
    have cw:f.b^2 ≤ f.a^2:=by nlinarith [(Zh.mp hf.1).1,(Zh.mp hf.1).2]
    have h3:3*f.a^2 ≤ (d:ℤ):=by nlinarith [f.hdisc,hf.2,f.ha]
    have h3a:3*f.a*p.2^2 ≤ (d:ℤ)*p.2^2:=by
      have:3*f.a ≤ (d:ℤ):=by nlinarith [f.ha]
      exact Qa this (Qg p.2)
    have c86:3*f.a^2*p.2^2 ≤ 4*f.a*(n:ℤ):=by
      nlinarith [Qg (2*f.a*p.1+f.b*p.2),Qg p.2]
    nlinarith [f.ha,Qg p.2]
  have nz:|p.2| ≤ 2*(n:ℤ)+1:=by
    have h1:p.2^2 ≤ (2*(n:ℤ)+1)^2:=by nlinarith [Qg p.2]
    rw [Zh]
    exact ⟨by nlinarith,by nlinarith⟩
  have wo:|p.1|    ≤ 2*(n:ℤ)+1:=by
    have d16:(2*f.a*p.1+f.b*p.2)^2 ≤ 4*f.a*(n:ℤ):=by
      have pn:(0:ℤ) ≤ (d:ℤ):=QW d
      nlinarith [Qg p.2]
    have b21:|2*f.a*p.1+f.b*p.2| ≤ 2*f.a*(n:ℤ)+2*f.a:=by
      have:(2*f.a*p.1+f.b*p.2)^2 ≤ (2*f.a*(n:ℤ)+2*f.a)^2:=by
        nlinarith [f.ha,Qg (n:ℤ)]
      rw [Zh]; exact ⟨by nlinarith [f.ha],by nlinarith [f.ha]⟩
    have b28:|f.b*p.2| ≤ f.a*(2*(n:ℤ)+1):=by
      rw [XR]; exact mul_le_mul hf.1 nz (Z9 p.2) f.ha.le
    have c62:|2*f.a*p.1| ≤ |2*f.a*p.1+f.b*p.2| + |f.b*p.2|:=by
      have:=abs_sub (2*f.a*p.1+f.b*p.2) (f.b*p.2)
      simpa using this
    have a27:2*f.a * |p.1| ≤ 2*f.a*(2*(n:ℤ)+1)+f.a:=by
      have a0:|2*f.a*p.1| = 2*f.a * |p.1|:=by
        rw [XR,Xq (by linarith [f.ha])]
      rw [← a0]; linarith
    have zs:2*f.a * |p.1| < 2*f.a*(2*(n:ℤ)+2):=by linarith [f.ha]
    have b80:|p.1| < 2*(n:ℤ)+2:=by nlinarith [f.ha]
    omega
  exact ⟨Zh.mp wo,Zh.mp nz⟩
def rootCount (d n:ℕ):ℕ :=
  ((Finset.range (2*n)).filter λ b ↦ 4*n∣b^2+d).card
lemma rootCount_one (d:ℕ) (hd:d % 4=3):rootCount d 1=1:=by
  have h:(Finset.range 2).filter (λ b ↦ 4∣b^2+d) = {1}:=by
    ext b
    simp only [Finset.mem_filter,Finset.mem_range,Wv]
    constructor
    · intro ⟨hb,a8⟩
      have b00:b=0∨b=1:=by omega
      rcases b00 with rfl | rfl
      · exfalso; obtain ⟨k,hk⟩:=a8; omega
      · rfl
    · rintro rfl; exact ⟨by omega,⟨(d+1)/4,by omega⟩⟩
  simpa [rootCount] using congrArg Finset.card h
lemma rootCount_even_eq_zero (d n:ℕ) (hd:d % 8=3) (hn:2∣n) (t0:0 < n) :
    rootCount d n=0:=by
  rw [rootCount,Finset.card_eq_zero,QU]
  intro b _ n9
  have h8:8∣b^2+d:=dvd_trans (by obtain ⟨k,rfl⟩:=hn; exact ⟨k,by ring⟩) n9
  obtain ⟨k,hk⟩:=h8
  have hbm:b % 8=0∨b % 8=1∨b % 8=2∨b % 8=3∨b % 8=4∨b % 8=5∨b % 8=6∨b % 8=7:=by omega
  have hsq:(b^2) % 8=((b % 8)^2) % 8:=by rw [Nat.pow_mod]
  rcases hbm with h | h | h | h | h | h | h | h <;> rw [h] at hsq <;> omega
lemma rootCount_odd_eq (d n:ℕ) [NeZero n] (hd:d % 4=3) (hn:Odd n) :
    rootCount d n=(Finset.univ.filter λ r:ZMod n ↦ r^2+(d:ZMod n)=0).card:=by
  have t0:0 < n:=NeZero.pos n
  rw [rootCount]
  refine ZA (λ b _ ↦ (b:ZMod n)) ?_ ?_ ?_
  · intro b hb
    obtain ⟨_,n9⟩:=Qc.mp hb
    have bk:n∣b^2+d:=dvd_trans ⟨4,by ring⟩ n9
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _,?_⟩
    have h0:((b^2+d:ℕ):ZMod n)=0:=(ZMod.natCast_eq_zero_iff _ n).mpr bk
    push_cast at h0; exact h0
  · intro b₁ el b₂ ek a0
    obtain ⟨a96,b19⟩:=Qc.mp el
    obtain ⟨a95,b18⟩:=Qc.mp ek
    rw [Finset.mem_range] at a96 a95
    have h41:4∣b₁^2+d:=dvd_trans ⟨n,by ring⟩ b19
    have h42:4∣b₂^2+d:=dvd_trans ⟨n,by ring⟩ b18
    have c11:b₁ % 2=1:=by
      rcases Qv b₁ with ⟨k,rfl⟩ | ⟨k,rfl⟩
      · obtain ⟨t,ht⟩:=h41
        have:(k+k)^2=4*k^2:=by ring
        omega
      · omega
    have c10:b₂ % 2=1:=by
      rcases Qv b₂ with ⟨k,rfl⟩ | ⟨k,rfl⟩
      · obtain ⟨t,ht⟩:=h42
        have:(k+k)^2=4*k^2:=by ring
        omega
      · omega
    have c71:b₁ % n=b₂ % n:=(ZMod.natCast_eq_natCast_iff' b₁ b₂ n).mp a0
    have qt:b₁=b₁ % n∨b₁=b₁ % n+n:=by
      have hdm:=Q5 b₁ n
      have a3:b₁/n < 2:=Wq (by omega)
      interval_cases h:b₁/n <;> [left; right] <;> omega
    have qs:b₂=b₂ % n∨b₂=b₂ % n+n:=by
      have hdm:=Q5 b₂ n
      have a3:b₂/n < 2:=Wq (by omega)
      interval_cases h:b₂/n <;> [left; right] <;> omega
    obtain ⟨m,rfl⟩:=hn
    rcases qt with h1 | h1 <;> rcases qs with h2 | h2 <;> omega
  · intro r hr
    have q2:r^2+(d:ZMod n)=0:=(Qc.mp hr).2
    let b:ℕ:=if r.val % 2=1 then r.val else r.val+n
    have ak:b % 2=1:=by
      dsimp only [b]; obtain ⟨m,hm⟩:=hn; split_ifs <;> omega
    have qu:b < 2*n:=by
      have:=r.val_lt; dsimp only [b]; split_ifs <;> omega
    have ps:(b:ZMod n)=r:=by
      dsimp only [b]; split_ifs
      · exact ZMod.natCast_zmod_val r
      · push_cast; rw [ZMod.natCast_zmod_val,ZMod.natCast_self,add_zero]
    have v7:n∣b^2+d:=by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [ps]; exact q2
    have zp:4∣b^2+d:=by
      obtain ⟨k,hk⟩:∃ k,b=2*k+1:=⟨b/2,by omega⟩
      have:b^2=4*(k^2+k)+1:=by rw [hk]; ring
      exact ⟨k^2+k+(d+1)/4,by omega⟩
    have a1:Nat.Coprime 4 n:=by
      have h2:Nat.Coprime 2 n:=(Qh Qn).mpr (by obtain ⟨m,rfl⟩:=hn; omega)
      simpa using h2.pow_left 2
    exact ⟨b,Qc.mpr ⟨Qs.mpr qu,a1.mul_dvd_of_dvd_of_dvd zp v7⟩,ps⟩
lemma rootCount_mul (d m n:ℕ) (hd:d % 8=3) (a1:Nat.Coprime m n) (hm:0 < m) (hn:0 < n) :
    rootCount d (m*n)=rootCount d m*rootCount d n:=by
  by_cases c7:2∣m
  · rw [rootCount_even_eq_zero d m hd c7 hm,rootCount_even_eq_zero d (m*n) hd (Qq c7 n) (ZI hm hn),zero_mul]
  · by_cases hn2:2∣n
    · rw [rootCount_even_eq_zero d n hd hn2 hn,rootCount_even_eq_zero d (m*n) hd (Qj hn2 m) (ZI hm hn),mul_zero]
    · have j7:Odd m:=Qm.mpr (by omega)
      have ot:Odd n:=Qm.mpr (by omega)
      have te:Odd (m*n):=j7.mul ot
      have:NeZero m:=⟨hm.ne'⟩
      have:NeZero n:=⟨hn.ne'⟩
      have:NeZero (m*n):=⟨(ZI hm hn).ne'⟩
      rw [rootCount_odd_eq d (m*n) (by omega) te,
        rootCount_odd_eq d m (by omega) j7,
        rootCount_odd_eq d n (by omega) ot,← W1]
      let e:=ZMod.chineseRemainder a1
      refine ZA (λ r _ ↦ e r) ?_ ?_ ?_
      · intro r hr
        have q2:r^2+(d:ZMod (m*n))=0:=(Qc.mp hr).2
        have he:=congrArg e q2
        rw [map_add,map_pow,map_natCast,map_zero] at he
        rw [Finset.mem_product,Finset.mem_filter,Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _,by simpa using congrArg Prod.fst he⟩,
          ⟨Finset.mem_univ _,by simpa using congrArg Prod.snd he⟩⟩
      · intro r₁ _ r₂ _ a0; exact e.injective a0
      · intro p hp
        rw [Finset.mem_product,Finset.mem_filter,Finset.mem_filter] at hp
        refine ⟨e.symm p,Qc.mpr ⟨Finset.mem_univ _,?_⟩,e.apply_symm_apply p⟩
        apply e.injective
        rw [map_add,map_pow,map_natCast,map_zero,e.apply_symm_apply]
        exact Prod.ext (by simpa using hp.1.2) (by simpa using hp.2.2)
lemma rootCount_four_eq (d n:ℕ) [NeZero n] :
    rootCount (4*d) n=(Finset.univ.filter λ r:ZMod n ↦ r^2+(d:ZMod n)=0).card:=by
  have d6 (b:ℕ) (hb:4*n∣b^2+4*d):b=2*(b/2):=by
    have hh:4∣b^2+4*d:=dvd_trans (dvd_mul_right 4 n) hb
    rcases Qv b with ⟨k,rfl⟩ | ⟨k,rfl⟩
    · omega
    · rw [show (2*k+1)^2=4*(k^2+k)+1 by ring] at hh
      omega
  rw [rootCount]
  refine ZA (λ b _ ↦ (↑(b/2):ZMod n)) ?_ ?_ ?_
  · intro b hb
    obtain ⟨_,n9⟩:=Qc.mp hb
    have hd:n∣(b/2)^2+d:=by
      apply (Nat.dvd_of_mul_dvd_mul_left (by decide:0 < 4))
      rw [show 4*((b/2)^2+d)=(2*(b/2))^2+4*d by ring,← d6 b n9]
      exact n9
    refine Qc.mpr ⟨Finset.mem_univ _,?_⟩
    have h0:=(ZMod.natCast_eq_zero_iff _ n).mpr hd
    push_cast at h0
    exact h0
  · intro b hb b' f6 a0
    obtain ⟨h,hd⟩:=Qc.mp hb
    obtain ⟨h',g8⟩:=Qc.mp f6
    rw [Finset.mem_range] at h h'
    have hm:=(ZMod.natCast_eq_natCast_iff' _ _ n).mp a0
    rw [QC (by omega:b/2 < n),QC (by omega:b'/2 < n)] at hm
    have:=d6 b hd
    have:=d6 b' g8
    omega
  · intro r hr
    have q2:r^2+(d:ZMod n)=0:=(Qc.mp hr).2
    have v7:n∣r.val^2+d:=by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rwa [ZMod.natCast_zmod_val]
    refine ⟨2*r.val,Qc.mpr ⟨Qs.mpr (by have:=r.val_lt; omega),?_⟩,?_⟩
    · rw [show (2*r.val)^2+4*d=4*(r.val^2+d) by ring]
      exact Nat.mul_dvd_mul_left 4 v7
    · rw [show 2*r.val/2=r.val by omega,ZMod.natCast_zmod_val]
lemma rootCount_four_one (d:ℕ):rootCount (4*d) 1=1:=by
  rw [rootCount_four_eq]
  simp [Subsingleton.elim (_:ZMod 1) (0:ZMod 1)]
lemma rootCount_four_mul (d m n:ℕ) (a1:Nat.Coprime m n) (hm:0 < m) (hn:0 < n) :
    rootCount (4*d) (m*n)=rootCount (4*d) m*rootCount (4*d) n:=by
  have:NeZero m:=⟨hm.ne'⟩
  have:NeZero n:=⟨hn.ne'⟩
  have:NeZero (m*n):=⟨(ZI hm hn).ne'⟩
  rw [rootCount_four_eq d (m*n),rootCount_four_eq d m,rootCount_four_eq d n,← W1]
  let e:=ZMod.chineseRemainder a1
  refine ZA (λ r _ ↦ e r) ?_ ?_ ?_
  · intro r hr
    have q2:r^2+(d:ZMod (m*n))=0:=(Qc.mp hr).2
    have he:=congrArg e q2
    rw [map_add,map_pow,map_natCast,map_zero] at he
    rw [Finset.mem_product,Finset.mem_filter,Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _,by simpa using congrArg Prod.fst he⟩,
      ⟨Finset.mem_univ _,by simpa using congrArg Prod.snd he⟩⟩
  · intro r₁ _ r₂ _ a0; exact e.injective a0
  · intro p hp
    rw [Finset.mem_product,Finset.mem_filter,Finset.mem_filter] at hp
    refine ⟨e.symm p,Qc.mpr ⟨Finset.mem_univ _,?_⟩,e.apply_symm_apply p⟩
    apply e.injective
    rw [map_add,map_pow,map_natCast,map_zero,e.apply_symm_apply]
    exact Prod.ext (by simpa using hp.1.2) (by simpa using hp.2.2)
lemma rootCount_four_prime_pow_not_dvd {d p:ℕ} (hp:p.Prime) (a7:p ≠ 2)
    (bi:¬ p∣d) (k:ℕ) (hk:1 ≤ k) :
    rootCount (4*d) (p^k)=if jacobiSym (-(d:ℤ)) p=1 then 2 else 0:=by
  have:Fact p.Prime:=⟨hp⟩
  have q9     : ∀ m:ℕ,1 ≤ m →
      have:NeZero (p^m):=⟨Qu m hp.ne_zero⟩
      (Finset.univ.filter λ r:ZMod (p^m) ↦ r^2+(d:ZMod (p^m))=0).card =
        if legendreSym p (-(d:ℤ))=1 then 2 else 0:=by
    intro m hm
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le' hm
    induction j with
    | zero =>
      dsimp only
      have i4:∀ (q:ℕ) [NeZero q],q=p →
          (Finset.univ.filter λ r:ZMod q ↦ r^2+(d:ZMod q)=0).card =
          (Finset.univ.filter λ r:ZMod p ↦ r^2+(d:ZMod p)=0).card:=by
        rintro q _ rfl; rfl
      have:NeZero (p^(0+1)):=⟨Qu _ hp.ne_zero⟩
      rw [i4 (p^(0+1)) (by simp)]
      have nm:((-(d:ℤ):ℤ):ZMod p) ≠ 0:=by
        intro h; apply bi
        push_cast at h
        have h0:((d:ℕ):ZMod p)=0:=by linear_combination -h
        exact (ZMod.natCast_eq_zero_iff d p).mp h0
      by_cases g4:legendreSym p (-(d:ℤ))=1
      · rw [Zz g4]
        have hsq:IsSquare ((-(d:ℤ):ℤ):ZMod p):=(Zg p nm).mp g4
        obtain ⟨u,hu⟩:=hsq
        have a36:u ≠ 0:=by intro h; subst h; rw [mul_zero] at hu; exact nm hu
        have ky:u ≠ -u:=by
          intro h
          have h2u:(2:ZMod p)*u=0:=by linear_combination h
          have nx:(2:ZMod p) ≠ 0:=by
            intro h2; exact a7 ((Qk hp Qn).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h2))
          exact a36 ((mul_eq_zero.mp h2u).resolve_left nx)
        have o3:(Finset.univ.filter λ r:ZMod p ↦ r^2+(d:ZMod p)=0) = {u,-u}:=by
          ext r
          simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Wv]
          have ar:u^2 = -(d:ZMod p):=by
            push_cast at hu; linear_combination -hu
          constructor
          · intro hr
            have rr:r^2=u^2:=by linear_combination hr-ar
            exact QV.mp rr
          · rintro (rfl | rfl) <;> linear_combination ar
        rw [o3,Finset.card_pair ky]
      · rw [QM g4,Finset.card_eq_zero,QU]
        intro r _ hr
        apply g4
        rw [Zg p nm]
        refine ⟨r,?_⟩
        push_cast; linear_combination -hr
    | succ j ih =>
      have:NeZero (p^(j+1)):=⟨Qu _ hp.ne_zero⟩
      have:NeZero (p^(j+2)):=⟨Qu _ hp.ne_zero⟩
      rw [← ih (by omega)]
      let proj:ZMod (p^(j+2)) →+* ZMod (p^(j+1)) :=
        ZMod.castHom (pow_dvd_pow p (by omega)) (ZMod (p^(j+1)))
      have h2p:Nat.Coprime (2:ℕ) p:=(Qh Qn).mpr (by
        intro h; exact a7 ((Qk Qn hp).mp h).symm)
      refine ZA (λ r _ ↦ proj r) ?_ ?_ ?_
      · intro r hr
        have q2:r^2+(d:ZMod (p^(j+2)))=0:=(Qc.mp hr).2
        have jb:=congrArg proj q2
        rw [map_add,map_pow,map_natCast,map_zero] at jb
        exact Qc.mpr ⟨Finset.mem_univ _,jb⟩
      · intro r₁ zy r₂ zx xd
        have h1:r₁^2+(d:ZMod (p^(j+2)))=0:=(Qc.mp zy).2
        have h2:r₂^2+(d:ZMod (p^(j+2)))=0:=(Qc.mp zx).2
        have jw:(p^(j+1):ℤ)∣(r₁.val:ℤ)-(r₂.val:ℤ):=by
          rw [← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          have h1':(r₁.val:ZMod (p^(j+1)))=proj r₁:=by
            rw [← map_natCast proj,ZMod.natCast_zmod_val]
          have r6:(r₂.val:ZMod (p^(j+1)))=proj r₂:=by
            rw [← map_natCast proj,ZMod.natCast_zmod_val]
          rw [h1',r6,xd,sub_self]
        obtain ⟨t,ht⟩:=jw
        have cj:(p^(j+2):ℤ)∣(r₁.val:ℤ)^2-(r₂.val:ℤ)^2:=by
          rw [← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
          linear_combination h1-h2
        have cb:(r₁.val:ℤ)^2-(r₂.val:ℤ)^2 =
            (p^(j+1):ℤ)*t*((r₁.val:ℤ)+(r₂.val:ℤ)):=by
          linear_combination ((r₁.val:ℤ)+(r₂.val:ℤ))*ht
        rw [cb,pow_succ] at cj
        have dm:(p:ℤ)∣t*((r₁.val:ℤ)+(r₂.val:ℤ)):=by
          obtain ⟨w,hw⟩:=cj
          have bb:((p:ℤ)^(j+1)) ≠ 0:=Qu _ (by exact_mod_cast hp.ne_zero)
          refine ⟨w,mul_left_cancel₀ bb ?_⟩
          linear_combination hw
        have qj:¬      (p:ℤ)∣(r₁.val:ℤ)+(r₂.val:ℤ):=by
          intro d1
          have xj:(p:ℤ)∣2*(r₂.val:ℤ):=by
            have j2:(p:ℤ)∣(r₁.val:ℤ)-(r₂.val:ℤ) :=
              dvd_trans (QY (p:ℤ) (by omega)) ⟨t,ht⟩
            have:2*(r₂.val:ℤ)=((r₁.val:ℤ)+(r₂.val:ℤ))-((r₁.val:ℤ)-(r₂.val:ℤ)):=by ring
            rw [this]; exact dvd_sub d1 j2
          have so:Prime (p:ℤ):=QK.mp hp
          have sm:(p:ℤ)∣(r₂.val:ℤ):=by
            rcases so.dvd_mul.mp xj with h2 | v3
            · exfalso; exact a7 ((Qk hp Qn).mp (by exact_mod_cast h2))
            · exact v3
          have mu:(p:ℤ)∣(r₂.val:ℤ)^2+(d:ℤ):=by
            have r6:(p^(j+2):ℤ)∣(r₂.val:ℤ)^2+(d:ℤ):=by
              rw [← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val]; exact h2
            exact dvd_trans (QY (p:ℤ) (by omega)) r6
          have c3:(p:ℤ)∣(d:ℤ):=by
            have:=dvd_sub mu (XD sm Zn)
            simpa using this
          exact bi (Int.natCast_dvd_natCast.mp c3)
        have hpt:(p:ℤ)∣t :=
          ((QK.mp hp).dvd_mul.mp dm).resolve_right qj
        have jv:((p^(j+2):ℕ):ℤ)∣(r₁.val:ℤ)-(r₂.val:ℤ):=by
          obtain ⟨t',rfl⟩:=hpt
          exact ⟨t',by push_cast; rw [ht,pow_succ]; ring⟩
        have h0:(((r₁.val:ℤ)-(r₂.val:ℤ):ℤ):ZMod (p^(j+2)))=0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr jv
        push_cast at h0; rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at h0
        exact X6.mp h0
      · intro s hs
        have ru:s^2+(d:ZMod (p^(j+1)))=0:=(Qc.mp hs).2
        have ur:(p^(j+1):ℤ)∣(s.val:ℤ)^2+(d:ℤ):=by
          rw [← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val]; exact ru
        obtain ⟨q,hq⟩:=ur
        have wt:(2*(s.val:ZMod p)) ≠ 0:=by
          intro h0
          have nx:(2:ZMod p) ≠ 0:=by
            intro h2; exact a7 ((Qk hp Qn).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h2))
          have a46:(s.val:ZMod p)=0:=(mul_eq_zero.mp h0).resolve_left nx
          have a60:(p:ℤ)∣(s.val:ℤ):=(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by simpa using a46)
          have xi:(p:ℤ)∣(s.val:ℤ)^2+(d:ℤ) :=
            dvd_trans (QY (p:ℤ) (by omega)) ⟨q,hq⟩
          have mu:(p:ℤ)∣(d:ℤ):=by
            have:=dvd_sub xi (XD a60 Zn); simpa using this
          exact bi (Int.natCast_dvd_natCast.mp mu)
        let tZ:ZMod p:=-((q:ZMod p))*(2*(s.val:ZMod p))⁻¹
        let rInt:ℤ:=(s.val:ℤ)+(tZ.val:ℤ)*(p^(j+1):ℤ)
        refine ⟨(rInt:ZMod (p^(j+2))),Qc.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
        · have xb:((p^(j+2):ℕ):ℤ)∣rInt^2+(d:ℤ):=by
            have bs:(p:ℤ)∣q+2*(s.val:ℤ)*(tZ.val:ℤ):=by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              push_cast; rw [ZMod.natCast_zmod_val]
              dsimp only [tZ]
              have:2*(s.val:ZMod p)*(-(q:ZMod p)*(2*(s.val:ZMod p))⁻¹) = -(q:ZMod p):=by
                rw [mul_comm (-(q:ZMod p)),← mul_assoc,mul_inv_cancel₀ wt,one_mul]
              linear_combination this
            obtain ⟨u,hu⟩:=bs
            refine ⟨u+(tZ.val:ℤ)^2*(p^j:ℤ),?_⟩
            dsimp only [rInt]
            have xk:(p^(j+2):ℤ)=(p^(j+1):ℤ)*(p:ℤ):=by rw [pow_succ]
            have sv:(p^(j+1):ℤ)^2=(p^(j+2):ℤ)*(p^j:ℤ):=by
              rw [← pow_mul,← pow_add]; congr 1; omega
            push_cast
            linear_combination hq+(p^(j+1):ℤ)*hu+(tZ.val:ℤ)^2*sv-u*xk
          have h0:((rInt^2+(d:ℤ):ℤ):ZMod (p^(j+2)))=0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr xb
          push_cast at h0; exact h0
        · rw [map_intCast]
          dsimp only [rInt]
          push_cast
          rw [ZMod.natCast_zmod_val,← Nat.cast_pow,ZMod.natCast_self,mul_zero,add_zero]
  have:NeZero (p^k):=⟨Qu k hp.ne_zero⟩
  rw [rootCount_four_eq,q9 k hk,jacobiSym.legendreSym.to_jacobiSym]
lemma rootCount_four_prime_pow_dvd {d p:ℕ} (hd:d % 4=1) (b1:Squarefree d)
    (hp:p.Prime) (c3:p∣4*d) (k:ℕ) (hk:1 ≤ k) :
    rootCount (4*d) (p^k)=if k=1 then 1 else 0:=by
  by_cases a7:p=2
  · subst p
    have:NeZero (2^k):=⟨Qu _ (by decide)⟩
    by_cases p4:k=1
    · rw [p4,pow_one,Zz rfl,rootCount_four_eq]
      have g8:(d:ZMod 2)=1:=by
        rw [← Nat.cast_one (R:=ZMod 2),ZMod.natCast_eq_natCast_iff']
        omega
      rw [g8]
      decide
    · rw [rootCount_four_eq,QM p4,Finset.card_eq_zero,QU]
      intro r _ hr
      have q5:2^k∣r.val^2+d:=by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        rw [ZMod.natCast_zmod_val]
        exact hr
      have h4:4∣r.val^2+d:=dvd_trans (pow_dvd_pow 2 (show 2 ≤ k by omega)) q5
      have hsq:r.val^2 % 4=(r.val % 4)^2 % 4:=Nat.pow_mod _ _ _
      have hm:r.val % 4=0∨r.val % 4=1∨r.val % 4=2∨r.val % 4=3:=by omega
      rcases hm with he | he | he | he <;> rw [he] at hsq <;> norm_num at hsq <;> omega
  have fu:p∣d:=by
    refine (hp.dvd_mul.mp c3).resolve_left (λ s8 ↦ a7 ?_)
    exact (Qk hp Qn).mp
      (hp.dvd_of_dvd_pow (show p∣2^2 from s8))
  by_cases p4:k=1
  · subst p4
    have:NeZero p:=⟨hp.ne_zero⟩
    rw [pow_one,rootCount_four_eq]
    simp only [↓reduceIte]
    have:Fact p.Prime:=⟨hp⟩
    have o3:(Finset.univ.filter λ r:ZMod p ↦ r^2+(d:ZMod p)=0) = {0}:=by
      ext r
      have pn:(d:ZMod p)=0:=(ZMod.natCast_eq_zero_iff d p).mpr fu
      simp [pn]
    rw [o3,Wg]
  · have:NeZero (p^k):=⟨Qu k hp.ne_zero⟩
    rw [rootCount_four_eq]
    rw [QM p4,Finset.card_eq_zero,QU]
    intro r _ hr
    have q5:p^k∣r.val^2+d:=by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [ZMod.natCast_zmod_val]; exact hr
    have n6:p^2∣r.val^2+d:=dvd_trans (pow_dvd_pow p (by omega)) q5
    have be:p∣r.val^2:=by
      have h1:p∣r.val^2+d:=dvd_trans (QY p Zn) n6
      have h2:=ZJ h1 fu
      simpa using h2
    have se:p∣r.val:=hp.dvd_of_dvd_pow be
    have bh:p^2∣r.val^2:=Q2 se 2
    have fx:p^2∣d:=by
      have h2:=ZJ n6 bh
      simpa using h2
    exact hp.not_isUnit (b1 p (by simpa [sq] using fx))
lemma rootCount_prime_pow_not_dvd {d p:ℕ} (hd:d % 8=3) (hp:p.Prime) (a7:p ≠ 2)
    (bi:¬ p∣d) (k:ℕ) (hk:1 ≤ k) :
    rootCount d (p^k)=if jacobiSym (p:ℤ) d=1 then 2 else 0:=by
  have:Fact p.Prime:=⟨hp⟩
  have n7:Odd p:=hp.odd_of_ne_two a7
  have sw:Odd d:=⟨d/2,by omega⟩
  have a51:legendreSym  p (-(d:ℤ))=jacobiSym (p:ℤ) d:=by
    rw [jacobiSym.legendreSym.to_jacobiSym,show -(d:ℤ)=(-1:ℤ)*(d:ℤ) by ring,
      jacobiSym.mul_left,Ql n7]
    have i8:p % 4=1∨p % 4=3:=by obtain ⟨m,rfl⟩:=n7; omega
    rcases i8 with hp1 | hp3
    · have h1:ZMod.χ₄ (p:ZMod 4)=1:=by
        rw [ZMod.χ₄_nat_eq_if_mod_four]; simp [show p % 2=1 by omega,hp1]
      rw [h1,one_mul,Qf hp1 sw]
    · have h1:ZMod.χ₄ (p:ZMod 4) = -1:=by
        rw [ZMod.χ₄_nat_eq_if_mod_four]; simp [show p % 2=1 by omega,hp3]
      rw [h1,jacobiSym.quadratic_reciprocity_three_mod_four (show d % 4=3 by omega) hp3]
      ring
  have:NeZero (p^k):=⟨Qu k hp.ne_zero⟩
  rw [rootCount_odd_eq d (p^k) (by omega) (Odd.pow n7),
      ← rootCount_four_eq,rootCount_four_prime_pow_not_dvd hp a7 bi k hk,
      ← jacobiSym.legendreSym.to_jacobiSym,a51]
lemma rootCount_prime_pow_dvd {d p:ℕ} (hd:d % 8=3) (b1:Squarefree d)
    (hp:p.Prime) (c3:p∣d) (k:ℕ) (hk:1 ≤ k) :
    rootCount d (p^k)=if k=1 then 1 else 0:=by
  have a7:p ≠ 2:=by intro h; subst h; obtain ⟨m,hm⟩:=c3; omega
  have n7:Odd p:=hp.odd_of_ne_two a7
  by_cases p4:k=1
  · subst p4
    have:NeZero p:=⟨hp.ne_zero⟩
    rw [pow_one,rootCount_odd_eq d p (by omega) n7]
    simp only [↓reduceIte]
    haveI:Fact p.Prime:=⟨hp⟩
    have o3:(Finset.univ.filter λ r:ZMod p ↦ r^2+(d:ZMod p)=0) = {0}:=by
      ext r
      have pn:(d:ZMod p)=0:=(ZMod.natCast_eq_zero_iff d p).mpr c3
      simp [pn]
    rw [o3,Wg]
  · have:NeZero (p^k):=⟨Qu k hp.ne_zero⟩
    rw [rootCount_odd_eq d (p^k) (by omega) (Odd.pow n7)]
    rw [QM p4,Finset.card_eq_zero,QU]
    intro r _ hr
    have q5:p^k∣r.val^2+d:=by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [ZMod.natCast_zmod_val]; exact hr
    have n6:p^2∣r.val^2+d:=dvd_trans (pow_dvd_pow p (by omega)) q5
    have be:p∣r.val^2:=by
      have h1:p∣r.val^2+d:=dvd_trans (QY p Zn) n6
      have h2:=ZJ h1 c3
      simpa using h2
    have se:p∣r.val:=hp.dvd_of_dvd_pow be
    have bh:p^2∣r.val^2:=Q2 se 2
    have fx:p^2∣d:=by
      have h2:=ZJ n6 bh
      simpa using h2
    exact hp.not_isUnit (b1 p (by simpa [sq] using fx))
lemma conv_eq_sum_sq_div_rootCount {d:ℕ} (b1:Squarefree d) (hd:d % 8=3)
    (n:ℕ) (hn:1 ≤ n) :
    (∑ k∈n.divisors,(jacobiSym (k:ℤ) d:ℝ)) =
      ∑ m∈n.divisors.filter (λ m ↦ m^2∣n),(rootCount d (n/m^2):ℝ):=by
  let f:ArithmeticFunction ℝ:=⟨λ k ↦ if k=0 then 0 else
    ∑ j∈k.divisors,(jacobiSym (j:ℤ) d:ℝ),by simp⟩
  let g:ArithmeticFunction ℝ:=⟨λ k ↦ if k=0 then 0 else
    ∑ m∈k.divisors.filter (λ m ↦ m^2∣k),(rootCount d (k/m^2):ℝ),by simp⟩
  have h1:f n = ∑ k∈n.divisors,(jacobiSym (k:ℤ) d:ℝ):=by simp [f,show n ≠ 0 by omega]
  have h2:g n = ∑ m∈n.divisors.filter (λ m ↦ m^2∣n),(rootCount d (n/m^2):ℝ):=by
    simp [g,show n ≠ 0 by omega]
  rw [← h1,← h2]
  have z1:f.IsMultiplicative:=by
    refine ⟨by simp [f,QS],λ {a b} a1 ↦ ?_⟩
    by_cases ha:a=0
    · subst ha; simp [f]
    · by_cases hb:b=0
      · subst hb; simp [f]
      · simp only [f,ArithmeticFunction.coe_mk,mul_ne_zero ha hb,ha,hb,↓reduceIte]
        have z2:(a*b).divisors=(a.divisors ×ˢ b.divisors).image λ p ↦ p.1*p.2:=by
          ext m
          simp only [Nat.mem_divisors,Finset.mem_image,Finset.mem_product,Prod.exists]
          constructor
          · intro ⟨hm,_⟩
            refine ⟨Nat.gcd m a,Nat.gcd m b,⟨⟨Q1 m a,ha⟩,⟨Q1 m b,hb⟩⟩,?_⟩
            have b2:Nat.gcd m a*Nat.gcd m b=Nat.gcd m (a*b):=(a1.gcd_mul m).symm
            rw [b2,ZY hm]
          · rintro ⟨m₁,m₂,⟨⟨h1,_⟩,⟨h2,_⟩⟩,rfl⟩
            exact ⟨mul_dvd_mul h1 h2,mul_ne_zero ha hb⟩
        have p0:Set.InjOn (λ p:ℕ × ℕ ↦ p.1*p.2)
            ((a.divisors ×ˢ b.divisors:Finset (ℕ × ℕ)):Set (ℕ × ℕ)):=by
          intro p₁ f0 p₂ e9 a0
          rw [Zd,Finset.mem_product] at f0 e9
          have r7:=(Qi.mp f0.1).1
          have dl:=(Qi.mp f0.2).1
          have dk:=(Qi.mp e9.1).1
          have r5:=(Qi.mp e9.2).1
          have g7:p₁.1∣p₂.1:=((a1.coprime_dvd_left r7).coprime_dvd_right r5).dvd_of_dvd_mul_right ⟨p₁.2,a0.symm⟩
          have j2:p₂.1∣p₁.1:=((a1.coprime_dvd_left dk).coprime_dvd_right dl).dvd_of_dvd_mul_right ⟨p₂.2,a0⟩
          have m5:p₁.1=p₂.1:=ZR g7 j2
          have k7:0 < p₁.1:=Qt r7 (Qe ha)
          have t9:p₁.2=p₂.2:=mul_left_cancel₀ k7.ne' (by dsimp only at a0; rw [← m5] at a0; exact a0)
          exact Prod.ext m5 t9
        rw [z2,QR p0,Finset.sum_product]
        have : ∑ x∈a.divisors,∑ y∈b.divisors,(jacobiSym ((x*y:ℕ):ℤ) d:ℝ) =
            ∑ x∈a.divisors,(jacobiSym (x:ℤ) d:ℝ) * ∑ y∈b.divisors,(jacobiSym (y:ℤ) d:ℝ):=by
          refine Qb rfl λ x _ ↦ ?_
          rw [Zs]
          refine Qb rfl λ y _ ↦ by rw [Nat.cast_mul,jacobiSym.mul_left]; push_cast; rfl
        rw [this,← QT]
  have y9:g.IsMultiplicative:=by
    refine ⟨?_,λ {a b} a1 ↦ ?_⟩
    · simp only [g,ArithmeticFunction.coe_mk,one_ne_zero,↓reduceIte,WG]
      rw [show (({1}:Finset ℕ).filter λ m ↦ m^2∣1) = {1} by decide,
        Finset.sum_singleton,one_pow,Nat.div_one,rootCount_one d (by omega),Nat.cast_one]
    by_cases ha:a=0
    · subst ha; simp [g]
    · by_cases hb:b=0
      · subst hb; simp [g]
      · simp only [g,ArithmeticFunction.coe_mk,mul_ne_zero ha hb,ha,hb,↓reduceIte]
        have cv:((a*b).divisors.filter   λ m ↦ m^2∣a*b) =
            ((a.divisors.filter λ m₁ ↦ m₁^2∣a) ×ˢ (b.divisors.filter λ m₂ ↦ m₂^2∣b)).image
              λ p ↦ p.1*p.2:=by
          ext m
          simp only [Finset.mem_filter,Nat.mem_divisors,Finset.mem_image,Finset.mem_product,Prod.exists]
          constructor
          · intro ⟨⟨ed,_⟩,c7⟩
            set m₁:=Nat.gcd m a
            set m₂:=Nat.gcd m b
            have bp:m₁*m₂=m:=by rw [← a1.gcd_mul m,ZY ed]
            have o9:m₁∣a:=Q1 m a
            have o8:m₂∣b:=Q1 m b
            rw [← bp] at c7
            have t6:m₁^2∣a:=(a1.coprime_dvd_left o9 |>.pow_left 2).dvd_of_dvd_mul_right
              (dvd_trans ⟨m₂^2,by ring⟩ c7)
            have t5:m₂^2∣b:=(a1.symm.coprime_dvd_left o8 |>.pow_left 2).dvd_of_dvd_mul_left
              (dvd_trans ⟨m₁^2,by ring⟩ c7)
            exact ⟨m₁,m₂,⟨⟨⟨o9,ha⟩,t6⟩,⟨⟨o8,hb⟩,t5⟩⟩,bp⟩
          · rintro ⟨m₁,m₂,⟨⟨⟨o9,_⟩,t6⟩,⟨⟨o8,_⟩,t5⟩⟩,rfl⟩
            exact ⟨⟨mul_dvd_mul o9 o8,mul_ne_zero ha hb⟩,
              by rw [mul_pow]; exact mul_dvd_mul t6 t5⟩
        have p0:Set.InjOn (λ p:ℕ × ℕ ↦ p.1*p.2)
            (((a.divisors.filter λ m₁ ↦ m₁^2∣a) ×ˢ (b.divisors.filter λ m₂ ↦ m₂^2∣b):Finset (ℕ × ℕ)):Set (ℕ × ℕ)):=by
          intro p₁ f0 p₂ e9 a0
          rw [Zd,Finset.mem_product,Finset.mem_filter,Finset.mem_filter] at f0 e9
          have r7:=(Qi.mp f0.1.1).1
          have dl:=(Qi.mp f0.2.1).1
          have dk:=(Qi.mp e9.1.1).1
          have r5:=(Qi.mp e9.2.1).1
          have cp:Nat.Coprime p₁.1 p₂.2:=(a1.coprime_dvd_left r7).coprime_dvd_right r5
          have co:Nat.Coprime p₂.1 p₁.2:=(a1.coprime_dvd_left dk).coprime_dvd_right dl
          have g7:p₁.1∣p₂.1:=cp.dvd_of_dvd_mul_right ⟨p₁.2,a0.symm⟩
          have j2:p₂.1∣p₁.1:=co.dvd_of_dvd_mul_right ⟨p₂.2,a0⟩
          have m5:p₁.1=p₂.1:=ZR g7 j2
          have k7:0 < p₁.1:=Qt r7 (Qe ha)
          have t9:p₁.2=p₂.2:=mul_left_cancel₀ k7.ne' (by dsimp only at a0; rw [← m5] at a0; exact a0)
          exact Prod.ext m5 t9
        rw [cv,QR p0,Finset.sum_product]
        have u8:∀    m₁∈a.divisors.filter (λ m ↦ m^2∣a),
            ∀ m₂ ∈ b.divisors.filter (λ m ↦ m^2∣b),
              (rootCount d (a*b/(m₁*m₂)^2):ℝ) =
                (rootCount d (a/m₁^2):ℝ)*(rootCount d (b/m₂^2):ℝ):=by
          intro m₁ i9 m₂ bl
          obtain ⟨wl,r8⟩:=Qc.mp i9
          obtain ⟨dj,x7⟩:=Qc.mp bl
          obtain ⟨a',g9⟩:=r8
          obtain ⟨b',f6⟩:=x7
          have j1:0 < m₁^2:=pow_pos (Qt (Qi.mp wl).1 (Qe ha)) 2
          have n8:0 < m₂^2:=pow_pos (Qt (Qi.mp dj).1 (Qe hb)) 2
          have cz:0 < a':=Qe λ h ↦ by rw [h,mul_zero] at g9; exact ha g9
          have cx:0 < b':=Qe λ h ↦ by rw [h,mul_zero] at f6; exact hb f6
          have gp:a/m₁^2=a':=by rw [g9,QB _ j1]
          have gn:b/m₂^2=b':=by rw [f6,QB _ n8]
          have ch:a*b/(m₁*m₂)^2=a'*b':=by
            rw [g9,f6,mul_pow,show m₁^2*a'*(m₂^2*b')=(m₁^2*m₂^2)*(a'*b') by ring,
              QB _ (ZI j1 n8)]
          have gv:Nat.Coprime a' b' :=
            (a1.coprime_dvd_left ⟨m₁^2,by rw [g9,mul_comm]⟩).coprime_dvd_right ⟨m₂^2,by rw [f6,mul_comm]⟩
          rw [gp,gn,ch,rootCount_mul d a' b' hd gv cz cx,Nat.cast_mul]
        rw [Qb rfl λ m₁ i9 ↦ Qb rfl λ m₂ bl ↦ u8 m₁ i9 m₂ bl]
        simp_rw [← Zs,← QT]
  have b6:∀  p k:ℕ,p.Prime → f (p^k)=g (p^k):=by
    intro p k hp
    have y4:p^k ≠ 0:=Qu k hp.ne_zero
    simp only [f,g,ArithmeticFunction.coe_mk,y4,↓reduceIte]
    have f4:(p^k).divisors=(Finset.range (k+1)).image (p^·):=by
      rw [XV hp,W0]; rfl
    have s1:∑ j∈(p^k).divisors,(jacobiSym (j:ℤ) d:ℝ) =
        ∑ i∈Finset.range (k+1),(jacobiSym (p:ℤ) d:ℝ)^i:=by
      rw [f4,QR (λ a _ b _ h ↦ Zb hp.two_le h)]
      refine Qb rfl λ i _ ↦ by rw [Nat.cast_pow,jacobiSym.pow_left]; push_cast; rfl
    have s0:∑    m∈(p^k).divisors.filter (λ m ↦ m^2∣p^k),(rootCount d (p^k/m^2):ℝ) =
        ∑ j∈Finset.range (k/2+1),(rootCount d (p^(k-2*j)):ℝ):=by
      have s2:(p^k).divisors.filter (λ m ↦ m^2∣p^k) =
          (Finset.range (k/2+1)).image (p^·):=by
        ext m
        simp only [Finset.mem_filter,f4,Finset.mem_image,Finset.mem_range]
        constructor
        · rintro ⟨⟨j,hj,rfl⟩,h2⟩
          rw [← pow_mul,XA hp.one_lt] at h2
          exact ⟨j,by omega,rfl⟩
        · rintro ⟨j,hj,rfl⟩
          exact ⟨⟨j,by omega,rfl⟩,by rw [← pow_mul]; exact pow_dvd_pow p (by omega)⟩
      rw [s2,QR (λ a _ b _ h ↦ Zb hp.two_le h)]
      refine Qb rfl λ j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [← pow_mul,Nat.pow_div (by omega) hp.pos,mul_comm j 2]
    rw [s1,s0]
    by_cases a7:p=2
    · subst a7
      have hj2:jacobiSym (2:ℤ) d = -1:=by
        rw [QH (Qm.mpr (by omega)),ZMod.χ₈_nat_eq_if_mod_eight]
        simp [show d % 2=1 by omega,hd]
      simp only [Nat.cast_ofNat,hj2]
      have m2:∑       i∈Finset.range (k+1),((-1:ℤ):ℝ)^i=if Even k then 1 else 0:=by
        clear f4 s1 s0 y4
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ,ih]
          rcases Qv k with ⟨r,rfl⟩ | ⟨r,rfl⟩
          · have b9:Even (r+r):=⟨r,rfl⟩
            have c1:¬ Even (r+r+1):=by intro ⟨t,ht⟩; omega
            have d4:(-1:ℝ)^(r+r+1) = -1:=by rw [pow_succ,show r+r=2*r by omega,pow_mul]; norm_num
            simp [b9,c1,d4]
          · have c1:¬ Even (2*r+1):=by intro ⟨t,ht⟩; omega
            have b9:Even (2*r+1+1):=⟨r+1,by omega⟩
            have d4:(-1:ℝ)^(2*r+1+1)=1:=by rw [show 2*r+1+1=2*(r+1) by omega,pow_mul]; norm_num
            simp [b9,c1,d4]
      rw [m2]
      rcases Qv k with ⟨r,rfl⟩ | ⟨r,rfl⟩
      · have b9:Even (r+r):=⟨r,rfl⟩
        rw [Zz b9,show (r+r)/2=r by omega,Q0 r]
        · rw [show r+r-2*r=0 by omega,pow_zero,rootCount_one d (by omega)]; simp
        · intro j hj a4
          rw [Finset.mem_range] at hj
          have b8:0 < r+r-2*j:=by omega
          have p1:2∣2^(r+r-2*j):=QY 2 (by omega)
          rw [rootCount_even_eq_zero d _ hd p1 (pow_pos (by omega) _)]; simp
        · intro h; exfalso; exact h (Qs.mpr (by omega))
      · have c1:¬ Even (2*r+1):=by intro ⟨t,ht⟩; omega
        rw [QM c1]
        refine (QA λ j hj ↦ ?_).symm
        rw [Finset.mem_range] at hj
        have b8:0 < 2*r+1-2*j:=by omega
        have p1:2∣2^(2*r+1-2*j):=QY 2 (by omega)
        rw [rootCount_even_eq_zero d _ hd p1 (pow_pos (by omega) _)]; simp
    · by_cases c3:p∣d
      · have ud:jacobiSym  (p:ℤ) d=0:=by
          have:NeZero d:=⟨by omega⟩
          rw [Z3,Int.gcd_natCast_natCast]
          intro a1
          have:=Xg (dvd_refl p) c3
          rw [a1] at this; exact hp.not_dvd_one this
        rw [ud,Int.cast_zero]
        have gf:∑ i∈Finset.range (k+1),(0:ℝ)^i=1:=by
          rw [Q0 0] <;> simp (config:={ contextual:=true }) [zero_pow]
        rw [gf]
        rw [Q0 (k/2)]
        · rcases Qv k with ⟨r,rfl⟩ | ⟨r,rfl⟩
          · rw [show (r+r)/2=r by omega,show r+r-2*r=0 by omega,pow_zero,
              rootCount_one d (by omega)]; simp
          · rw [show (2*r+1)/2=r by omega,show 2*r+1-2*r=1 by omega,
              rootCount_prime_pow_dvd hd b1 hp c3 1 le_rfl]; simp
        · intro j hj a4
          rw [Finset.mem_range] at hj
          have a84:2 ≤ k-2*j:=by omega
          rw [rootCount_prime_pow_dvd hd b1 hp c3 _ (by omega),QM (by omega)]; simp
        · intro h; exfalso; exact h (Qs.mpr (by omega))
      · have nb:jacobiSym   (p:ℤ) d ≠ 0:=by
          apply W6
          rw [Int.gcd_natCast_natCast]; exact hp.coprime_iff_not_dvd.mpr c3
        rcases jacobiSym.trichotomy (p:ℤ) d with h0 | h1 | v8
        · exact absurd h0 nb
        · rw [h1, Int.cast_one]
          simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
          rcases Qv k with ⟨r,rfl⟩ | ⟨r,rfl⟩
          · rw [show (r+r)/2=r by omega,Finset.sum_range_succ,show r+r-2*r=0 by omega,
              pow_zero,rootCount_one d (by omega)]
            have ah:∑ j∈Finset.range r,(rootCount d (p^(r+r-2*j)):ℝ)=2*(r:ℝ):=by
              have:∀ j∈Finset.range r,(rootCount d (p^(r+r-2*j)):ℝ)=2:=by
                intro j hj; rw [Finset.mem_range] at hj
                rw [rootCount_prime_pow_not_dvd hd hp a7 c3 _ (by omega),Zz h1]; simp
              rw [Qb rfl this,Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
            rw [ah]; push_cast; ring
          · rw [show (2*r+1)/2=r by omega]
            have u3:∀ j∈Finset.range (r+1),(rootCount d (p^(2*r+1-2*j)):ℝ)=2:=by
              intro j hj; rw [Finset.mem_range] at hj
              rw [rootCount_prime_pow_not_dvd hd hp a7 c3 _ (by omega),Zz h1]; simp
            rw [Qb rfl u3,Finset.sum_const,Finset.card_range,nsmul_eq_mul]; push_cast; ring
        · rw [v8]
          have m2:∑       i∈Finset.range (k+1),((-1:ℤ):ℝ)^i=if Even k then 1 else 0:=by
            clear f4 s1 s0 y4
            induction k with
            | zero => simp
            | succ k ih =>
              rw [Finset.sum_range_succ,ih]
              rcases Qv k with ⟨r,rfl⟩ | ⟨r,rfl⟩
              · have b9:Even (r+r):=⟨r,rfl⟩
                have c1:¬ Even (r+r+1):=by intro ⟨t,ht⟩; omega
                have d4:(-1:ℝ)^(r+r+1) = -1:=by rw [pow_succ,show r+r=2*r by omega,pow_mul]; norm_num
                simp [b9,c1,d4]
              · have c1:¬ Even (2*r+1):=by intro ⟨t,ht⟩; omega
                have b9:Even (2*r+1+1):=⟨r+1,by omega⟩
                have d4:(-1:ℝ)^(2*r+1+1)=1:=by rw [show 2*r+1+1=2*(r+1) by omega,pow_mul]; norm_num
                simp [b9,c1,d4]
          rw [m2]
          rcases Qv k with ⟨r,rfl⟩ | ⟨r,rfl⟩
          · have b9:Even (r+r):=⟨r,rfl⟩
            rw [Zz b9,show (r+r)/2=r by omega,Q0 r]
            · rw [show r+r-2*r=0 by omega,pow_zero,rootCount_one d (by omega)]; simp
            · intro j hj a4
              rw [Finset.mem_range] at hj
              rw [rootCount_prime_pow_not_dvd hd hp a7 c3 _ (by omega),QM (by omega)]; simp
            · intro h; exfalso; exact h (Qs.mpr (by omega))
          · have c1:¬ Even (2*r+1):=by intro ⟨t,ht⟩; omega
            rw [QM c1]
            refine (QA λ j hj ↦ ?_).symm
            rw [Finset.mem_range] at hj
            rw [rootCount_prime_pow_not_dvd hd hp a7 c3 _ (by omega),QM (by omega)]; simp
  rw [z1.multiplicative_factorization f (by omega),y9.multiplicative_factorization g (by omega)]
  exact Xz rfl λ p hp ↦ b6 p (n.factorization p) (Nat.prime_of_mem_primeFactors (by simpa using hp))
lemma sum_sq_div_rootCount_le_repForm {d:ℕ} (hd:0 < d) (n:ℕ) (hn:1 ≤ n) :
    (∑ m∈n.divisors.filter (λ m ↦ m^2∣n),rootCount d (n/m^2)) ≤
      ∑ g∈reducedForms d,(repForm g n).card:=by
  classical
  have xe    : ∀ n':ℕ,1 ≤ n' →
      rootCount d n' ≤ ∑ g∈reducedForms d,
        ((repForm g n').filter λ p ↦ Int.gcd p.1 p.2=1).card:=by
    intro n' q6
    let roots:=(Finset.range (2*n')).filter λ b ↦ 4*n'∣b^2+d
    have a50  : ∀ b (hb:b∈roots),∃ (g:BQF d) (M:Matrix (Fin 2) (Fin 2) ℤ),
        g∈reducedForms d∧M.det=1 ∧
        ∀ x y : ℤ,(⟨(n':ℤ),(b:ℤ),(((b^2+d)/(4*n'):ℕ):ℤ),
          by exact_mod_cast q6,
          by
            have n9:=(Qc.mp hb).2
            have b8:0 < (b^2+d)/(4*n'):=X7 (QQ (by omega) n9) (by omega)
            exact_mod_cast b8,
          by
            have n9:=(Qc.mp hb).2
            have b2:4*n'*((b^2+d)/(4*n'))=b^2+d:=Zv n9
            have hZ:(4*(n':ℤ))*(((b^2+d)/(4*n'):ℕ):ℤ)=(b:ℤ)^2+(d:ℤ):=by
              exact_mod_cast b2
            linarith⟩:BQF d).eval (M 0 0*x+M 0 1*y) (M 1 0*x+M 1 1*y)=g.eval x y:=by
      intro b hb
      have n9:=(Qc.mp hb).2
      let fb : BQF d:=⟨(n':ℤ),(b:ℤ),(((b^2+d)/(4*n'):ℕ):ℤ),
        by exact_mod_cast q6,
        by
          have b8:0 < (b^2+d)/(4*n'):=X7 (QQ (by omega) n9) (by omega)
          exact_mod_cast b8,
        by
          have b2:4*n'*((b^2+d)/(4*n'))=b^2+d:=Zv n9
          have hZ:(4*(n':ℤ))*(((b^2+d)/(4*n'):ℕ):ℤ)=(b:ℤ)^2+(d:ℤ):=by
            exact_mod_cast b2
          linarith⟩
      obtain ⟨g,uh,f8⟩:=exists_reduced_stepEquiv hd fb
      obtain ⟨M,zi,hMe⟩:=f8.toSL2
      exact ⟨g,M,(mem_reducedForms_iff hd g).mpr uh,zi,hMe⟩
    choose g_b M_b jl x4 ib using a50
    let Φ:(b:{x // x∈roots}) → (g:BQF d) × (ℤ × ℤ):=fun b =>
      ⟨g_b b.1 b.2,(M_b b.1 b.2 1 1,-(M_b b.1 b.2 1 0))⟩
    let Target:=(reducedForms d).sigma λ g ↦ (repForm g n').filter λ p ↦ Int.gcd p.1 p.2=1
    have dc:Target.card = ∑ g∈reducedForms d,((repForm g n').filter λ p ↦ Int.gcd p.1 p.2=1).card :=
      WB _ _
    rw [← dc,rootCount]
    calc roots.card=roots.attach.card:=(Finset.card_attach).symm
      _ ≤ Target.card:=by
        refine Finset.card_le_card_of_injOn Φ ?_ ?_
        · intro b _
          rw [Zd,Finset.mem_sigma,Finset.mem_filter]
          refine ⟨jl b.1 b.2,?_,?_⟩
          · rw [mem_repForm_iff hd ((mem_reducedForms_iff hd _).mp (jl b.1 b.2))]
            have h1:=ib b.1 b.2 (M_b b.1 b.2 1 1) (-(M_b b.1 b.2 1 0))
            have d8:=x4 b.1 b.2
            rw [Zi] at d8
            have hx:M_b b.1 b.2 0 0*M_b b.1 b.2 1 1+M_b b.1 b.2 0 1 * -(M_b b.1 b.2 1 0)=1:=by linarith
            have hy:M_b b.1 b.2 1 0*M_b b.1 b.2 1 1+M_b b.1 b.2 1 1 * -(M_b b.1 b.2 1 0)=0:=by ring
            rw [hx,hy] at h1
            simp only [eval,mul_one,mul_zero,add_zero,one_pow,zero_pow Zn] at h1
            exact h1.symm
          · have d8:=x4 b.1 b.2
            rw [Zi] at d8
            have a1:IsCoprime (M_b b.1 b.2 1 1) (-(M_b b.1 b.2 1 0)) :=
              ⟨M_b b.1 b.2 0 0,M_b b.1 b.2 0 1,by linarith⟩
            exact Int.isCoprime_iff_gcd_eq_one.mp a1
        · intro b₁ _ b₂ _ a0
          dsimp only [Φ] at a0
          have yj:g_b b₁.1 b₁.2=g_b b₂.1 b₂.2:=congrArg Sigma.fst a0
          have oq:(M_b b₁.1 b₁.2 1 1,-(M_b b₁.1 b₁.2 1 0))=(M_b b₂.1 b₂.2 1 1,-(M_b b₂.1 b₂.2 1 0)) :=
            congrArg Sigma.snd a0
          have kp:M_b b₁.1 b₁.2 1 1=M_b b₂.1 b₂.2 1 1:=congrArg Prod.fst oq
          have kq:M_b b₁.1 b₁.2 1 0=M_b b₂.1 b₂.2 1 0:=by
            have:=congrArg Prod.snd oq; dsimp only at this; omega
          set M₁:=M_b b₁.1 b₁.2
          set M₂:=M_b b₂.1 b₂.2
          have q8:=x4 b₁.1 b₁.2
          have g6:=x4 b₂.1 b₂.2
          rw [Zi] at q8 g6
          set k:ℤ:=-(M₁ 0 0*M₂ 0 1)+M₁ 0 1*M₂ 0 0
          have jo:∀ u v:ℤ,
              ((n':ℤ)*(u+k*v)^2+(b₁.1:ℤ)*(u+k*v)*v+(((b₁.1^2+d)/(4*n'):ℕ):ℤ)*v^2) =
              ((n':ℤ)*u^2+(b₂.1:ℤ)*u*v+(((b₂.1^2+d)/(4*n'):ℕ):ℤ)*v^2):=by
            intro u v
            set x:ℤ:=M₂ 1 1*u-M₂ 0 1*v
            set y:ℤ:=-(M₂ 1 0)*u+M₂ 0 0*v
            have h1:=ib b₁.1 b₁.2 x y
            have h2:=ib b₂.1 b₂.2 x y
            rw [yj] at h1
            have r8:_ = _:=h1.trans h2.symm
            have ds:M₂ 0 0*x+M₂ 0 1*y=u:=by dsimp only [x,y]; linear_combination u*g6
            have dr:M₂ 1 0*x+M₂ 1 1*y=v:=by dsimp only [x,y]; linear_combination v*g6
            have an:M₁ 0 0*x+M₁ 0 1*y=u+k*v:=by
              dsimp only [x,y,k]; rw [← kp,← kq]; linear_combination u*q8
            have hy1:M₁ 1 0*x+M₁ 1 1*y=v:=by
              dsimp only [x,y]; rw [kq,kp]; linear_combination v*g6
            dsimp only [eval] at r8
            rw [an,hy1,ds,dr] at r8
            exact r8
          have d17:=jo 1 1
          have c73:=jo (-1) 1
          have qv:(b₂.1:ℤ)=(b₁.1:ℤ)+2*(n':ℤ)*k:=by linarith
          have zy:=Qs.mp (Qc.mp b₁.2).1
          have zx:=Qs.mp (Qc.mp b₂.2).1
          have af:k=0:=by nlinarith
          have zd:b₁.1=b₂.1:=by
            rw [af] at qv; omega
          exact Subtype.ext zd
  have jy:∀        g∈reducedForms d,
      ∑ m ∈ n.divisors.filter (λ m ↦ m^2∣n),
        ((repForm g (n/m^2)).filter λ p ↦ Int.gcd p.1 p.2=1).card ≤ (repForm g n).card:=by
    intro g hg
    let Dom:=(n.divisors.filter λ m ↦ m^2∣n).sigma λ m ↦
      (repForm g (n/m^2)).filter λ p ↦ Int.gcd p.1 p.2=1
    rw [← WB]
    refine Finset.card_le_card_of_injOn (λ t ↦ ((t.1:ℤ)*t.2.1,(t.1:ℤ)*t.2.2)) ?_ ?_
    · intro t ht
      rw [Zd,Finset.mem_sigma,Finset.mem_filter,Finset.mem_filter] at ht
      obtain ⟨⟨ed,c7⟩,n4,_⟩:=ht
      rw [Zd,mem_repForm_iff hd ((mem_reducedForms_iff hd g).mp hg)]
      have b9:=(mem_repForm_iff hd ((mem_reducedForms_iff hd g).mp hg) _ _).mp n4
      have b2:(t.1:ℤ)^2*((n/t.1^2:ℕ):ℤ)=(n:ℤ):=by
        exact_mod_cast Zv c7
      dsimp only [eval] at b9 ⊢
      linear_combination (t.1:ℤ)^2*b9+b2
    · intro t₁ oc t₂ ob a0
      rw [Zd,Finset.mem_sigma,Finset.mem_filter,Finset.mem_filter] at oc ob
      have j1:0 < t₁.1:=Qt (Qi.mp oc.1.1).1 (by omega)
      have n8:0 < t₂.1:=Qt (Qi.mp ob.1.1).1 (by omega)
      have hx:(t₁.1:ℤ)*t₁.2.1=(t₂.1:ℤ)*t₂.2.1:=congrArg Prod.fst a0
      have hy:(t₁.1:ℤ)*t₁.2.2=(t₂.1:ℤ)*t₂.2.2:=congrArg Prod.snd a0
      have yi:Int.gcd ((t₁.1:ℤ)*t₁.2.1) ((t₁.1:ℤ)*t₁.2.2)=t₁.1:=by
        rw [WI,oc.2.2,mul_one]; exact Int.natAbs_natCast t₁.1
      have yh:Int.gcd ((t₂.1:ℤ)*t₂.2.1) ((t₂.1:ℤ)*t₂.2.2)=t₂.1:=by
        rw [WI,ob.2.2,mul_one]; exact Int.natAbs_natCast t₂.1
      have oy:t₁.1=t₂.1:=by rw [← yi,hx,hy,yh]
      rcases t₁ with ⟨m₁,x₁,y₁⟩; rcases t₂ with ⟨m₂,x₂,y₂⟩
      dsimp only at oy hx hy j1; subst oy
      have tf:(m₁:ℤ) ≠ 0:=by exact_mod_cast j1.ne'
      have ip:x₁=x₂:=mul_left_cancel₀ tf hx
      have rh:y₁=y₂:=mul_left_cancel₀ tf hy
      subst ip rh; rfl
  calc ∑ m ∈ n.divisors.filter (λ m ↦ m^2∣n),rootCount d (n/m^2)
      ≤ ∑ m ∈ n.divisors.filter (λ m ↦ m^2∣n),
          ∑ g∈reducedForms d,((repForm g (n/m^2)).filter λ p ↦ Int.gcd p.1 p.2=1).card:=by
        refine Qy λ m hm ↦ xe (n/m^2) ?_
        have ⟨ed,c7⟩:=Qc.mp hm
        have m8:0 < m^2:=pow_pos (Qt (Qi.mp ed).1 (by omega)) 2
        exact X7 (QQ (by omega) c7) m8
    _ = ∑ g ∈ reducedForms d,∑ m∈n.divisors.filter (λ m ↦ m^2∣n),
          ((repForm g (n/m^2)).filter λ p ↦ Int.gcd p.1 p.2=1).card:=XC
    _ ≤ ∑ g∈reducedForms d,(repForm g n).card:=Qy jy
lemma sum_repForm_le_ellipse {d:ℕ} (hd:0 < d) {f:BQF d} (hf:f.isReduced) (X:ℕ) (hX:1 ≤ X) :
    (∑ n∈Finset.Icc 1 X,((repForm f n).card:ℝ)) ≤
      (8/Real.sqrt (d:ℝ))*(X:ℝ) +
      (2*Real.sqrt (4*(f.a:ℝ)/(d:ℝ))+2/Real.sqrt (f.a:ℝ))*Real.sqrt (X:ℝ)+1:=by
  have z0:(0:ℝ) < (f.a:ℝ):=by exact_mod_cast f.ha
  have d9:(0:ℝ) < (d:ℝ):=by exact_mod_cast hd
  have da:(0:ℝ) < (X:ℝ):=by exact_mod_cast hX
  set Y:ℕ:=Nat.floor (Real.sqrt (4*(f.a:ℝ)*(X:ℝ)/(d:ℝ)))
  set S_y:Finset ℤ:=Finset.Icc (-(Y:ℤ)) (Y:ℤ)
  let xLo (y:ℤ):ℤ:=Int.ceil ((-(f.b:ℝ)*(y:ℝ)-Real.sqrt (4*(f.a:ℝ)*(X:ℝ)))/(2*(f.a:ℝ)))
  let xHi (y:ℤ):ℤ:=Int.floor ((-(f.b:ℝ)*(y:ℝ)+Real.sqrt (4*(f.a:ℝ)*(X:ℝ)))/(2*(f.a:ℝ)))
  let Box:Finset (ℤ × ℤ):=S_y.biUnion λ y ↦ (Finset.Icc (xLo y) (xHi y)).image λ x ↦ (x,y)
  have nq:(∑       n∈Finset.Icc 1 X,(repForm f n).card) ≤ Box.card:=by
    let All:=(Finset.Icc 1 X).biUnion λ n ↦ repForm f n
    have gq:Set.PairwiseDisjoint (Finset.Icc 1 X:Set ℕ) (λ n ↦ repForm f n):=by
      intro n₁ _ n₂ _ a4
      change Disjoint (repForm f n₁) (repForm f n₂)
      rw [Xi]
      intro p f0 e9
      have h1:=(mem_repForm_iff hd hf n₁ p).mp f0
      have h2:=(mem_repForm_iff hd hf n₂ p).mp e9
      exact a4 (by exact_mod_cast h1.symm.trans h2)
    rw [← Finset.card_biUnion gq]
    refine X8 λ p hp ↦ ?_
    rw [Finset.mem_biUnion] at hp
    obtain ⟨n,hn,sl⟩:=hp
    have ou:n ≤ X:=(Finset.mem_Icc.mp hn).2
    have b9:f.eval p.1 p.2=(n:ℤ):=(mem_repForm_iff hd hf n p).mp sl
    have h4R:(2*(f.a:ℝ)*(p.1:ℝ)+(f.b:ℝ)*(p.2:ℝ))^2+(d:ℝ)*(p.2:ℝ)^2 ≤
        4*(f.a:ℝ)*(X:ℝ):=by
      have h4Z:(2*f.a*p.1+f.b*p.2)^2+(d:ℤ)*p.2^2=4*f.a*(n:ℤ):=by
        rw [← b9]; dsimp only [eval]; linear_combination -(p.2^2*f.hdisc)
      have d14:(2*(f.a:ℝ)*(p.1:ℝ)+(f.b:ℝ)*(p.2:ℝ))^2+(d:ℝ)*(p.2:ℝ)^2 =
          4*(f.a:ℝ)*(n:ℝ):=by exact_mod_cast h4Z
      have c95:(n:ℝ) ≤ (X:ℝ):=by exact_mod_cast ou
      nlinarith
    have rg:p.2∈S_y:=by
      have a33:(p.2:ℝ)^2 ≤ 4*(f.a:ℝ)*(X:ℝ)/(d:ℝ):=by
        rw [le_div_iff₀ d9]; nlinarith [Qg (2*(f.a:ℝ)*(p.1:ℝ)+(f.b:ℝ)*(p.2:ℝ))]
      have c68:|(p.2:ℝ)| ≤ Real.sqrt (4*(f.a:ℝ)*(X:ℝ)/(d:ℝ)):=by
        rw [← Wx]; exact ZF a33
      have c70:p.2.natAbs ≤ Y:=by
        refine Nat.le_floor ?_
        have:(p.2.natAbs:ℝ) = |(p.2:ℝ)|:=by rw [← Int.cast_abs,Int.abs_eq_natAbs]; rfl
        rwa [this]
      rw [Finset.mem_Icc]; omega
    have ri:p.1∈Finset.Icc (xLo p.2) (xHi p.2):=by
      have hsq:(2*(f.a:ℝ)*(p.1:ℝ)+(f.b:ℝ)*(p.2:ℝ))^2 ≤ 4*(f.a:ℝ)*(X:ℝ):=by
        nlinarith [Qg (p.2:ℝ)]
      have b02:|2*(f.a:ℝ)*(p.1:ℝ)+(f.b:ℝ)*(p.2:ℝ)| ≤ Real.sqrt (4*(f.a:ℝ)*(X:ℝ)):=by
        rw [← Wx]; exact ZF hsq
      have ⟨hl,hu⟩:=Zh.mp b02
      rw [Finset.mem_Icc]
      refine ⟨Int.ceil_le.mpr ?_,Int.le_floor.mpr ?_⟩
      · rw [div_le_iff₀ (by positivity)]; linarith
      · rw [le_div_iff₀ (by positivity)]; linarith
    rw [Finset.mem_biUnion]
    exact ⟨p.2,rg,WL.mpr ⟨p.1,ri,by cases p; rfl⟩⟩
  have a26:(Box.card:ℝ)       ≤
      (2*Real.sqrt (4*(f.a:ℝ)*(X:ℝ)/(d:ℝ))+1) *
      (2*Real.sqrt ((X:ℝ)/(f.a:ℝ))+1):=by
    have av:Box.card     ≤ ∑ y∈S_y,(Finset.Icc (xLo y) (xHi y)).card:=by
      calc Box.card ≤ ∑ y∈S_y,((Finset.Icc (xLo y) (xHi y)).image λ x ↦ (x,y)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ y∈S_y,(Finset.Icc (xLo y) (xHi y)).card:=Qy λ _ _ ↦ Xj
    have a47:∀  y:ℤ,((Finset.Icc (xLo y) (xHi y)).card:ℝ) ≤ 2*Real.sqrt ((X:ℝ)/(f.a:ℝ))+1:=by
      intro y
      by_cases d0:xLo y ≤ xHi y
      · have gw:((Finset.Icc    (xLo y) (xHi y)).card:ℝ)=(xHi y:ℝ)-(xLo y:ℝ)+1:=by
          rw [Int.card_Icc]; have:0 ≤ xHi y+1-xLo y:=by omega
          have h1:((xHi y+1-xLo y).toNat:ℤ)=xHi y+1-xLo y:=Int.toNat_of_nonneg this
          have h2:(((xHi y+1-xLo y).toNat:ℕ):ℝ)=(xHi y:ℝ)+1-(xLo y:ℝ):=by
            exact_mod_cast h1
          linarith
        rw [gw]
        have hlo:(-(f.b:ℝ)*(y:ℝ)-Real.sqrt (4*(f.a:ℝ)*(X:ℝ)))/(2*(f.a:ℝ)) ≤ (xLo y:ℝ) :=
          Int.le_ceil _
        have hhi:(xHi y:ℝ) ≤ (-(f.b:ℝ)*(y:ℝ)+Real.sqrt (4*(f.a:ℝ)*(X:ℝ)))/(2*(f.a:ℝ)) :=
          Int.floor_le _
        have i6:(xHi    y:ℝ)-(xLo y:ℝ) ≤ Real.sqrt (4*(f.a:ℝ)*(X:ℝ))/(f.a:ℝ):=by
          have : (-(f.b:ℝ)*(y:ℝ)+Real.sqrt (4*(f.a:ℝ)*(X:ℝ)))/(2*(f.a:ℝ)) -
              (-(f.b:ℝ)*(y:ℝ)-Real.sqrt (4*(f.a:ℝ)*(X:ℝ)))/(2*(f.a:ℝ)) =
              Real.sqrt (4*(f.a:ℝ)*(X:ℝ))/(f.a:ℝ):=by field_simp; ring
          linarith
        have hsq:Real.sqrt (4*(f.a:ℝ)*(X:ℝ))/(f.a:ℝ)=2*Real.sqrt ((X:ℝ)/(f.a:ℝ)):=by
          have h1:Real.sqrt (4*(f.a:ℝ)*(X:ℝ))=2*Real.sqrt (f.a:ℝ)*Real.sqrt (X:ℝ):=by
            rw [QP (by positivity),QP (by norm_num),show Real.sqrt 4=2 by norm_num]
          rw [h1,XM da.le]
          have rq:Real.sqrt (f.a:ℝ)*Real.sqrt (f.a:ℝ)=(f.a:ℝ):=Qo z0.le
          have b22:0 < Real.sqrt (f.a:ℝ):=Qp.mpr z0
          rw [← rq]; field_simp; rw [ZC (Qg _)]
        linarith
      · have nl:Finset.Icc (xLo y) (xHi y) = ∅:=by
          ext x; simp only [Finset.mem_Icc,Finset.notMem_empty,iff_false]; omega
        rw [nl,Finset.card_empty,Xn]; positivity
    have ns:(S_y.card:ℝ) ≤ 2*Real.sqrt (4*(f.a:ℝ)*(X:ℝ)/(d:ℝ))+1:=by
      have hc:S_y.card=2*Y+1:=by
        dsimp only [S_y]; rw [Int.card_Icc]; omega
      rw [hc]; push_cast
      have d09:(Y:ℝ) ≤ Real.sqrt (4*(f.a:ℝ)*(X:ℝ)/(d:ℝ)):=Nat.floor_le (by positivity)
      linarith
    calc (Box.card:ℝ) ≤ ∑ y∈S_y,((Finset.Icc (xLo y) (xHi y)).card:ℝ):=by exact_mod_cast av
      _ ≤ ∑ _y∈S_y,(2*Real.sqrt ((X:ℝ)/(f.a:ℝ))+1):=Qy λ y _ ↦ a47 y
      _ = (S_y.card:ℝ)*(2*Real.sqrt ((X:ℝ)/(f.a:ℝ))+1):=by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (2*Real.sqrt (4*(f.a:ℝ)*(X:ℝ)/(d:ℝ))+1)*(2*Real.sqrt ((X:ℝ)/(f.a:ℝ))+1) :=
          Qa ns (by positivity)
  have a55:(2*Real.sqrt      (4*(f.a:ℝ)*(X:ℝ)/(d:ℝ))+1) *
      (2*Real.sqrt ((X:ℝ)/(f.a:ℝ))+1) =
      (8/Real.sqrt (d:ℝ))*(X:ℝ) +
      (2*Real.sqrt (4*(f.a:ℝ)/(d:ℝ))+2/Real.sqrt (f.a:ℝ))*Real.sqrt (X:ℝ)+1:=by
    have h1:Real.sqrt (4*(f.a:ℝ)*(X:ℝ)/(d:ℝ)) =
        Real.sqrt (4*(f.a:ℝ)/(d:ℝ))*Real.sqrt (X:ℝ):=by
      rw [show 4*(f.a:ℝ)*(X:ℝ)/(d:ℝ)=(4*(f.a:ℝ)/(d:ℝ))*(X:ℝ) by ring,
        QP (by positivity)]
    have h2:Real.sqrt ((X:ℝ)/(f.a:ℝ))=Real.sqrt (X:ℝ)/Real.sqrt (f.a:ℝ) :=
      XM da.le _
    have h3:Real.sqrt (4*(f.a:ℝ)/(d:ℝ))/Real.sqrt (f.a:ℝ)=2/Real.sqrt (d:ℝ):=by
      rw [XM (by positivity),QP (by norm_num),show Real.sqrt 4=2 by norm_num]
      have rq:Real.sqrt (f.a:ℝ) ≠ 0:=(Qp.mpr z0).ne'
      field_simp
    have h4:Real.sqrt (X:ℝ)*Real.sqrt (X:ℝ)=(X:ℝ):=Qo da.le
    rw [h1,h2]
    have c08:2*(Real.sqrt (4*(f.a:ℝ)/(d:ℝ))*Real.sqrt (X:ℝ)) *
        (2*(Real.sqrt (X:ℝ)/Real.sqrt (f.a:ℝ)))=(8/Real.sqrt (d:ℝ))*(X:ℝ):=by
      calc _ = 4*(Real.sqrt (4*(f.a:ℝ)/(d:ℝ))/Real.sqrt (f.a:ℝ))*(Real.sqrt (X:ℝ)*Real.sqrt (X:ℝ)):=by ring
        _ = 4*(2/Real.sqrt (d:ℝ))*(X:ℝ):=by rw [h3,h4]
        _ = (8/Real.sqrt (d:ℝ))*(X:ℝ):=by ring
    linarith [show (2*(Real.sqrt (4*(f.a:ℝ)/(d:ℝ))*Real.sqrt (X:ℝ))+1) *
        (2*(Real.sqrt (X:ℝ)/Real.sqrt (f.a:ℝ))+1) =
        2*(Real.sqrt (4*(f.a:ℝ)/(d:ℝ))*Real.sqrt (X:ℝ))*(2*(Real.sqrt (X:ℝ)/Real.sqrt (f.a:ℝ))) +
        (2*Real.sqrt (4*(f.a:ℝ)/(d:ℝ))+2/Real.sqrt (f.a:ℝ))*Real.sqrt (X:ℝ)+1 by ring]
  have a6:(∑ n∈Finset.Icc 1 X,((repForm f n).card:ℝ)) ≤ (Box.card:ℝ):=by
    exact_mod_cast nq
  linarith
theorem class_number_lower_bound {d:ℕ} [NeZero d] (f2:1 < d)
    (b1:Squarefree d) (e5:d % 8=3) :
    (Real.sqrt (d:ℝ)/8)*(DirichletCharacter.LFunction (E940.Siegel.jacobiChar d f2) 1).re ≤
      ((reducedForms d).card:ℝ):=by
  have d9:0 < d:=by omega
  have cl:Odd d:=⟨d/2,by omega⟩
  let χ:=E940.Siegel.jacobiChar d f2
  have kr:χ ≠ 1:=E940.Siegel.jacobiChar_ne_one b1 cl f2
  have i7:χ^2=1:=E940.Siegel.jacobiChar_sq_eq_one d f2
  have bt:=E940.Siegel.tendsto_conv_one_char χ kr i7
  let C_err:ℝ:=∑ f∈reducedForms d,(2*Real.sqrt (4*(f.a:ℝ)/(d:ℝ))+2/Real.sqrt (f.a:ℝ))
  let R:ℝ:=((reducedForms d).card:ℝ)
  have ap:∀     X:ℕ,1 ≤ X →
      (∑ n∈Finset.Icc 1 X,∑ k∈n.divisors,(χ k).re)/(X:ℝ) ≤
        (8/Real.sqrt (d:ℝ))*R+C_err/Real.sqrt (X:ℝ)+R/(X:ℝ):=by
    intro X hX
    have c6:(0:ℝ) < (X:ℝ):=by exact_mod_cast hX
    have mw:(∑   n∈Finset.Icc 1 X,∑ k∈n.divisors,(χ k).re) ≤
        (8/Real.sqrt (d:ℝ))*R*(X:ℝ)+C_err*Real.sqrt (X:ℝ)+R:=by
      have h1:(∑ n∈Finset.Icc 1 X,∑ k∈n.divisors,(χ k).re) =
          ∑ n∈Finset.Icc 1 X,∑ m∈n.divisors.filter (λ m ↦ m^2∣n),(rootCount d (n/m^2):ℝ):=by
        refine Qb rfl λ n hn ↦ ?_
        have ow:1 ≤ n:=(Finset.mem_Icc.mp hn).1
        rw [← conv_eq_sum_sq_div_rootCount b1 e5 n ow]
        refine Qb rfl λ k _ ↦ ?_
        simp [χ,E940.Siegel.jacobiChar_apply_nat]
      have h2:(∑ n∈Finset.Icc 1 X,∑ m∈n.divisors.filter (λ m ↦ m^2∣n),(rootCount d (n/m^2):ℝ)) ≤
          ∑ f∈reducedForms d,∑ n∈Finset.Icc 1 X,((repForm f n).card:ℝ):=by
        rw [XC]
        refine Qy λ n hn ↦ ?_
        exact_mod_cast sum_sq_div_rootCount_le_repForm d9 n (Finset.mem_Icc.mp hn).1
      have h3:(∑ f∈reducedForms d,∑ n∈Finset.Icc 1 X,((repForm f n).card:ℝ)) ≤
          ∑ f ∈ reducedForms d,((8/Real.sqrt (d:ℝ))*(X:ℝ) +
            (2*Real.sqrt (4*(f.a:ℝ)/(d:ℝ))+2/Real.sqrt (f.a:ℝ))*Real.sqrt (X:ℝ)+1) :=
        Qy λ f hf ↦ sum_repForm_le_ellipse d9 ((mem_reducedForms_iff d9 f).mp hf) X hX
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
        Finset.sum_const,nsmul_eq_mul,mul_one,← QT] at h3
      dsimp only [R,C_err]
      linarith
    have y6:C_err/Real.sqrt (X:ℝ)*(X:ℝ)=C_err*Real.sqrt (X:ℝ):=by
      have p8:0 < Real.sqrt (X:ℝ):=Qp.mpr c6
      rw [Z0,div_eq_iff p8.ne',mul_assoc,Qo c6.le]
    rw [div_le_iff₀ c6]
    calc _ ≤ (8/Real.sqrt (d:ℝ))*R*(X:ℝ)+C_err*Real.sqrt (X:ℝ)+R:=mw
      _ = ((8/Real.sqrt (d:ℝ))*R+C_err/Real.sqrt (X:ℝ)+R/(X:ℝ))*(X:ℝ):=by
        rw [add_mul,add_mul,div_mul_cancel₀ _ c6.ne',y6]
  have m1:Tendsto (λ X:ℕ ↦ (8/Real.sqrt (d:ℝ))*R+C_err/Real.sqrt (X:ℝ)+R/(X:ℝ))
      atTop (𝓝 ((8/Real.sqrt (d:ℝ))*R+0+0)):=by
    refine (Xp.add ?_).add ?_
    · simpa [Zp] using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul C_err
    · simpa [Zp] using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul R
  rw [add_zero,add_zero] at m1
  have d0:(DirichletCharacter.LFunction χ 1).re ≤ (8/Real.sqrt (d:ℝ))*R :=
    XL bt m1 (by filter_upwards [Filter.eventually_ge_atTop 1] with X hX; exact ap X hX)
  have mc:0 < Real.sqrt (d:ℝ):=Qp.mpr (by exact_mod_cast d9)
  rw [Z0,div_le_iff₀ (by norm_num:(0:ℝ) < 8)]
  have h1:=Qd d0 mc.le
  have i5:Real.sqrt (d:ℝ)*(8/Real.sqrt (d:ℝ)*R)=8*R:=by field_simp
  linarith
lemma conv_eq_sum_sq_div_rootCount4 {d:ℕ} (b1:Squarefree d) (hd:d % 4=1)
    (f:ℕ → ℤ) (um:f 1=1) (b2:∀ a b,f (a*b)=f a*f b)
    (jq:f 2=0)
    (ol:∀ (p:ℕ),p.Prime → p ≠ 2 → f p=jacobiSym (-(d:ℤ)) p)
    (n:ℕ) (hn:1 ≤ n) :
    (∑ k∈n.divisors,(f k:ℝ)) =
      ∑ m∈n.divisors.filter (λ m ↦ m^2∣n),(rootCount (4*d) (n/m^2):ℝ):=by
  have d4:∀ a i:ℕ,f (a^i)=f a^i:=by
    intro a i
    induction i with
    | zero => simp [um]
    | succ i ih => rw [pow_succ,b2,ih,pow_succ]
  let F:ArithmeticFunction ℝ:=⟨λ k ↦ if k=0 then 0 else
    ∑ j∈k.divisors,(f j:ℝ),by simp⟩
  let g:ArithmeticFunction ℝ:=⟨λ k ↦ if k=0 then 0 else
    ∑ m∈k.divisors.filter (λ m ↦ m^2∣k),(rootCount (4*d) (k/m^2):ℝ),by simp⟩
  have h1:F n = ∑ k∈n.divisors,(f k:ℝ):=by simp [F,show n ≠ 0 by omega]
  have h2:g n = ∑ m∈n.divisors.filter (λ m ↦ m^2∣n),(rootCount (4*d) (n/m^2):ℝ):=by
    simp [g,show n ≠ 0 by omega]
  rw [← h1,← h2]
  have z1:F.IsMultiplicative:=by
    refine ⟨by simp [F,um],λ {a b} a1 ↦ ?_⟩
    by_cases ha:a=0
    · subst ha; simp [F]
    · by_cases hb:b=0
      · subst hb; simp [F]
      · simp only [F,ArithmeticFunction.coe_mk,mul_ne_zero ha hb,ha,hb,↓reduceIte]
        have z2:(a*b).divisors=(a.divisors ×ˢ b.divisors).image λ p ↦ p.1*p.2:=by
          ext m
          simp only [Nat.mem_divisors,Finset.mem_image,Finset.mem_product,Prod.exists]
          constructor
          · intro ⟨hm,_⟩
            refine ⟨Nat.gcd m a,Nat.gcd m b,⟨⟨Q1 m a,ha⟩,⟨Q1 m b,hb⟩⟩,?_⟩
            have b2:Nat.gcd m a*Nat.gcd m b=Nat.gcd m (a*b):=(a1.gcd_mul m).symm
            rw [b2,ZY hm]
          · rintro ⟨m₁,m₂,⟨⟨h1,_⟩,⟨h2,_⟩⟩,rfl⟩
            exact ⟨mul_dvd_mul h1 h2,mul_ne_zero ha hb⟩
        have p0:Set.InjOn (λ p:ℕ × ℕ ↦ p.1*p.2)
            ((a.divisors ×ˢ b.divisors:Finset (ℕ × ℕ)):Set (ℕ × ℕ)):=by
          intro p₁ f0 p₂ e9 a0
          rw [Zd,Finset.mem_product] at f0 e9
          have r7:=(Qi.mp f0.1).1
          have dl:=(Qi.mp f0.2).1
          have dk:=(Qi.mp e9.1).1
          have r5:=(Qi.mp e9.2).1
          have g7:p₁.1∣p₂.1:=((a1.coprime_dvd_left r7).coprime_dvd_right r5).dvd_of_dvd_mul_right ⟨p₁.2,a0.symm⟩
          have j2:p₂.1∣p₁.1:=((a1.coprime_dvd_left dk).coprime_dvd_right dl).dvd_of_dvd_mul_right ⟨p₂.2,a0⟩
          have m5:p₁.1=p₂.1:=ZR g7 j2
          have k7:0 < p₁.1:=Qt r7 (Qe ha)
          have t9:p₁.2=p₂.2:=mul_left_cancel₀ k7.ne' (by dsimp only at a0; rw [← m5] at a0; exact a0)
          exact Prod.ext m5 t9
        rw [z2,QR p0,Finset.sum_product]
        have : ∑ x∈a.divisors,∑ y∈b.divisors,(f (x*y):ℝ) =
            ∑ x∈a.divisors,(f x:ℝ) * ∑ y∈b.divisors,(f y:ℝ):=by
          refine Qb rfl λ x _ ↦ ?_
          rw [Zs]
          refine Qb rfl λ y _ ↦ by rw [b2,Int.cast_mul]
        rw [this,← QT]
  have y9:g.IsMultiplicative:=by
    refine ⟨?_,λ {a b} a1 ↦ ?_⟩
    · simp only [g,ArithmeticFunction.coe_mk,one_ne_zero,↓reduceIte,WG]
      rw [show (({1}:Finset ℕ).filter λ m ↦ m^2∣1) = {1} by decide,
        Finset.sum_singleton,one_pow,Nat.div_one,rootCount_four_one d,Nat.cast_one]
    by_cases ha:a=0
    · subst ha; simp [g]
    · by_cases hb:b=0
      · subst hb; simp [g]
      · simp only [g,ArithmeticFunction.coe_mk,mul_ne_zero ha hb,ha,hb,↓reduceIte]
        have cv:((a*b).divisors.filter   λ m ↦ m^2∣a*b) =
            ((a.divisors.filter λ m₁ ↦ m₁^2∣a) ×ˢ (b.divisors.filter λ m₂ ↦ m₂^2∣b)).image
              λ p ↦ p.1*p.2:=by
          ext m
          simp only [Finset.mem_filter,Nat.mem_divisors,Finset.mem_image,Finset.mem_product,Prod.exists]
          constructor
          · intro ⟨⟨ed,_⟩,c7⟩
            set m₁:=Nat.gcd m a
            set m₂:=Nat.gcd m b
            have bp:m₁*m₂=m:=by rw [← a1.gcd_mul m,ZY ed]
            have o9:m₁∣a:=Q1 m a
            have o8:m₂∣b:=Q1 m b
            rw [← bp] at c7
            have t6:m₁^2∣a:=(a1.coprime_dvd_left o9 |>.pow_left 2).dvd_of_dvd_mul_right
              (dvd_trans ⟨m₂^2,by ring⟩ c7)
            have t5:m₂^2∣b:=(a1.symm.coprime_dvd_left o8 |>.pow_left 2).dvd_of_dvd_mul_left
              (dvd_trans ⟨m₁^2,by ring⟩ c7)
            exact ⟨m₁,m₂,⟨⟨⟨o9,ha⟩,t6⟩,⟨⟨o8,hb⟩,t5⟩⟩,bp⟩
          · rintro ⟨m₁,m₂,⟨⟨⟨o9,_⟩,t6⟩,⟨⟨o8,_⟩,t5⟩⟩,rfl⟩
            exact ⟨⟨mul_dvd_mul o9 o8,mul_ne_zero ha hb⟩,
              by rw [mul_pow]; exact mul_dvd_mul t6 t5⟩
        have p0:Set.InjOn (λ p:ℕ × ℕ ↦ p.1*p.2)
            (((a.divisors.filter λ m₁ ↦ m₁^2∣a) ×ˢ (b.divisors.filter λ m₂ ↦ m₂^2∣b):Finset (ℕ × ℕ)):Set (ℕ × ℕ)):=by
          intro p₁ f0 p₂ e9 a0
          rw [Zd,Finset.mem_product,Finset.mem_filter,Finset.mem_filter] at f0 e9
          have r7:=(Qi.mp f0.1.1).1
          have dl:=(Qi.mp f0.2.1).1
          have dk:=(Qi.mp e9.1.1).1
          have r5:=(Qi.mp e9.2.1).1
          have cp:Nat.Coprime p₁.1 p₂.2:=(a1.coprime_dvd_left r7).coprime_dvd_right r5
          have co:Nat.Coprime p₂.1 p₁.2:=(a1.coprime_dvd_left dk).coprime_dvd_right dl
          have g7:p₁.1∣p₂.1:=cp.dvd_of_dvd_mul_right ⟨p₁.2,a0.symm⟩
          have j2:p₂.1∣p₁.1:=co.dvd_of_dvd_mul_right ⟨p₂.2,a0⟩
          have m5:p₁.1=p₂.1:=ZR g7 j2
          have k7:0 < p₁.1:=Qt r7 (Qe ha)
          have t9:p₁.2=p₂.2:=mul_left_cancel₀ k7.ne' (by dsimp only at a0; rw [← m5] at a0; exact a0)
          exact Prod.ext m5 t9
        rw [cv,QR p0,Finset.sum_product]
        have u8:∀    m₁∈a.divisors.filter (λ m ↦ m^2∣a),
            ∀ m₂ ∈ b.divisors.filter (λ m ↦ m^2∣b),
              (rootCount (4*d) (a*b/(m₁*m₂)^2):ℝ) =
                (rootCount (4*d) (a/m₁^2):ℝ)*(rootCount (4*d) (b/m₂^2):ℝ):=by
          intro m₁ i9 m₂ bl
          obtain ⟨wl,r8⟩:=Qc.mp i9
          obtain ⟨dj,x7⟩:=Qc.mp bl
          obtain ⟨a',g9⟩:=r8
          obtain ⟨b',f6⟩:=x7
          have j1:0 < m₁^2:=pow_pos (Qt (Qi.mp wl).1 (Qe ha)) 2
          have n8:0 < m₂^2:=pow_pos (Qt (Qi.mp dj).1 (Qe hb)) 2
          have cz:0 < a':=Qe λ h ↦ by rw [h,mul_zero] at g9; exact ha g9
          have cx:0 < b':=Qe λ h ↦ by rw [h,mul_zero] at f6; exact hb f6
          have gp:a/m₁^2=a':=by rw [g9,QB _ j1]
          have gn:b/m₂^2=b':=by rw [f6,QB _ n8]
          have ch:a*b/(m₁*m₂)^2=a'*b':=by
            rw [g9,f6,mul_pow,show m₁^2*a'*(m₂^2*b')=(m₁^2*m₂^2)*(a'*b') by ring,
              QB _ (ZI j1 n8)]
          have gv:Nat.Coprime a' b' :=
            (a1.coprime_dvd_left ⟨m₁^2,by rw [g9,mul_comm]⟩).coprime_dvd_right ⟨m₂^2,by rw [f6,mul_comm]⟩
          rw [gp,gn,ch,rootCount_four_mul d a' b' gv cz cx,Nat.cast_mul]
        rw [Qb rfl λ m₁ i9 ↦ Qb rfl λ m₂ bl ↦ u8 m₁ i9 m₂ bl]
        simp_rw [← Zs,← QT]
  have b6:∀  p k:ℕ,p.Prime → F (p^k)=g (p^k):=by
    intro p k hp
    have y4:p^k ≠ 0:=Qu k hp.ne_zero
    simp only [F,g,ArithmeticFunction.coe_mk,y4,↓reduceIte]
    have f4:(p^k).divisors=(Finset.range (k+1)).image (p^·):=by
      rw [XV hp,W0]; rfl
    have s1:∑ j∈(p^k).divisors,(f j:ℝ) =
        ∑ i∈Finset.range (k+1),(f p:ℝ)^i:=by
      rw [f4,QR (λ a _ b _ h ↦ Zb hp.two_le h)]
      refine Qb rfl λ i _ ↦ by rw [d4,Int.cast_pow]
    have s0:∑    m∈(p^k).divisors.filter (λ m ↦ m^2∣p^k),(rootCount (4*d) (p^k/m^2):ℝ) =
        ∑ j∈Finset.range (k/2+1),(rootCount (4*d) (p^(k-2*j)):ℝ):=by
      have s2:(p^k).divisors.filter (λ m ↦ m^2∣p^k) =
          (Finset.range (k/2+1)).image (p^·):=by
        ext m
        simp only [Finset.mem_filter,f4,Finset.mem_image,Finset.mem_range]
        constructor
        · rintro ⟨⟨j,hj,rfl⟩,h2⟩
          rw [← pow_mul,XA hp.one_lt] at h2
          exact ⟨j,by omega,rfl⟩
        · rintro ⟨j,hj,rfl⟩
          exact ⟨⟨j,by omega,rfl⟩,by rw [← pow_mul]; exact pow_dvd_pow p (by omega)⟩
      rw [s2,QR (λ a _ b _ h ↦ Zb hp.two_le h)]
      refine Qb rfl λ j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [← pow_mul,Nat.pow_div (by omega) hp.pos,mul_comm j 2]
    rw [s1,s0]
    by_cases c3:p∣4*d
    · have ud:f  p=0:=by
        by_cases a7:p=2
        · rwa [a7]
        have fu:p∣d:=(hp.dvd_mul.mp c3).resolve_left (by
          intro h
          have ft:p∣2:=hp.dvd_of_dvd_pow (n:=2) h
          exact a7 ((Qk hp Qn).mp ft))
        have:NeZero p:=⟨hp.ne_zero⟩
        rw [ol p hp a7,Z3]
        change (-(d:ℤ)).natAbs.gcd p ≠ 1
        rw [Int.natAbs_neg,Int.natAbs_natCast,Nat.gcd_eq_right fu]
        exact hp.ne_one
      rw [ud,Int.cast_zero]
      have gf:∑ i∈Finset.range (k+1),(0:ℝ)^i=1:=by
        rw [Q0 0] <;> simp (config:={ contextual:=true }) [zero_pow]
      rw [gf]
      rw [Q0 (k/2)]
      · rcases Qv k with ⟨r,rfl⟩ | ⟨r,rfl⟩
        · rw [show (r+r)/2=r by omega,show r+r-2*r=0 by omega,pow_zero,
            rootCount_four_one d]; simp
        · rw [show (2*r+1)/2=r by omega,show 2*r+1-2*r=1 by omega,
            rootCount_four_prime_pow_dvd hd b1 hp c3 1 le_rfl]; simp
      · intro j hj a4
        rw [Finset.mem_range] at hj
        have a84:2 ≤ k-2*j:=by omega
        rw [rootCount_four_prime_pow_dvd hd b1 hp c3 _ (by omega),QM (by omega)]; simp
      · intro h; exfalso; exact h (Qs.mpr (by omega))
    · have a7  : p ≠ 2:=by rintro rfl; exact c3  (Qq (by decide) d)
      have bk:¬ p∣d:=fun h => c3 (Qj h 4)
      have nb:jacobiSym (-(d:ℤ)) p ≠ 0:=by
        apply W6
        change (-(d:ℤ)).natAbs.gcd p=1
        rw [Int.natAbs_neg,Int.natAbs_natCast]
        exact (hp.coprime_iff_not_dvd.mpr bk).symm
      rw [ol p hp a7]
      rcases jacobiSym.trichotomy (-(d:ℤ)) p with h0 | h1 | v8
      · exact absurd h0 nb
      · rw [h1, Int.cast_one]
        simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
        rcases Qv k with ⟨r,rfl⟩ | ⟨r,rfl⟩
        · rw [show (r+r)/2=r by omega,Finset.sum_range_succ,show r+r-2*r=0 by omega,
            pow_zero,rootCount_four_one d]
          have ah:∑ j∈Finset.range r,(rootCount (4*d) (p^(r+r-2*j)):ℝ)=2*(r:ℝ):=by
            have:∀ j∈Finset.range r,(rootCount (4*d) (p^(r+r-2*j)):ℝ)=2:=by
              intro j hj; rw [Finset.mem_range] at hj
              rw [rootCount_four_prime_pow_not_dvd hp a7 bk _ (by omega),Zz h1]; simp
            rw [Qb rfl this,Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
          rw [ah]; push_cast; ring
        · rw [show (2*r+1)/2=r by omega]
          have u3:∀ j∈Finset.range (r+1),(rootCount (4*d) (p^(2*r+1-2*j)):ℝ)=2:=by
            intro j hj; rw [Finset.mem_range] at hj
            rw [rootCount_four_prime_pow_not_dvd hp a7 bk _ (by omega),Zz h1]; simp
          rw [Qb rfl u3,Finset.sum_const,Finset.card_range,nsmul_eq_mul]; push_cast; ring
      · rw [v8]
        have m2:∑       i∈Finset.range (k+1),((-1:ℤ):ℝ)^i=if Even k then 1 else 0:=by
          clear f4 s1 s0 y4
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ,ih]
            rcases Qv k with ⟨r,rfl⟩ | ⟨r,rfl⟩
            · have b9:Even (r+r):=⟨r,rfl⟩
              have c1:¬ Even (r+r+1):=by intro ⟨t,ht⟩; omega
              have d4:(-1:ℝ)^(r+r+1) = -1:=by rw [pow_succ,show r+r=2*r by omega,pow_mul]; norm_num
              simp [b9,c1,d4]
            · have c1:¬ Even (2*r+1):=by intro ⟨t,ht⟩; omega
              have b9:Even (2*r+1+1):=⟨r+1,by omega⟩
              have d4:(-1:ℝ)^(2*r+1+1)=1:=by rw [show 2*r+1+1=2*(r+1) by omega,pow_mul]; norm_num
              simp [b9,c1,d4]
        rw [m2]
        rcases Qv k with ⟨r,rfl⟩ | ⟨r,rfl⟩
        · have b9:Even (r+r):=⟨r,rfl⟩
          rw [Zz b9,show (r+r)/2=r by omega,Q0 r]
          · rw [show r+r-2*r=0 by omega,pow_zero,rootCount_four_one d]; simp
          · intro j hj a4
            rw [Finset.mem_range] at hj
            rw [rootCount_four_prime_pow_not_dvd hp a7 bk _ (by omega),QM (by omega)]; simp
          · intro h; exfalso; exact h (Qs.mpr (by omega))
        · have c1:¬ Even (2*r+1):=by intro ⟨t,ht⟩; omega
          rw [QM c1]
          refine (QA λ j hj ↦ ?_).symm
          rw [Finset.mem_range] at hj
          rw [rootCount_four_prime_pow_not_dvd hp a7 bk _ (by omega),QM (by omega)]; simp
  rw [z1.multiplicative_factorization F (by omega),y9.multiplicative_factorization g (by omega)]
  exact Xz rfl λ p hp ↦ b6 p (n.factorization p) (Nat.prime_of_mem_primeFactors (by simpa using hp))
theorem class_number_lower_bound4 {d:ℕ} [NeZero d] (f2:1 < d)
    (b1:Squarefree d) (e5:d % 4=1) :
    (Real.sqrt ((4*d:ℕ):ℝ)/8)*(DirichletCharacter.LFunction (E940.Siegel.twist d f2) 1).re ≤
      ((reducedForms (4*d)).card:ℝ):=by
  have d9:0 < 4*d:=by omega
  let χ:=E940.Siegel.twist d f2
  have kr:χ ≠ 1:=E940.Siegel.twist_ne_one b1 e5 f2
  have i7:χ^2=1:=E940.Siegel.twist_sq_eq_one d f2
  have bt:=E940.Siegel.tendsto_conv_one_char χ kr i7
  let C_err:ℝ:=∑ f∈reducedForms (4*d),(2*Real.sqrt (4*(f.a:ℝ)/((4*d:ℕ):ℝ))+2/Real.sqrt (f.a:ℝ))
  let R:ℝ:=((reducedForms (4*d)).card:ℝ)
  have ap:∀     X:ℕ,1 ≤ X →
      (∑ n∈Finset.Icc 1 X,∑ k∈n.divisors,(χ k).re)/(X:ℝ) ≤
        (8/Real.sqrt ((4*d:ℕ):ℝ))*R+C_err/Real.sqrt (X:ℝ)+R/(X:ℝ):=by
    intro X hX
    have c6:(0:ℝ) < (X:ℝ):=by exact_mod_cast hX
    have mw:(∑   n∈Finset.Icc 1 X,∑ k∈n.divisors,(χ k).re) ≤
        (8/Real.sqrt ((4*d:ℕ):ℝ))*R*(X:ℝ)+C_err*Real.sqrt (X:ℝ)+R:=by
      have h1:(∑ n∈Finset.Icc 1 X,∑ k∈n.divisors,(χ k).re) =
          ∑ n∈Finset.Icc 1 X,∑ m∈n.divisors.filter (λ m ↦ m^2∣n),(rootCount (4*d) (n/m^2):ℝ):=by
        refine Qb rfl λ n hn ↦ ?_
        have ow:1 ≤ n:=(Finset.mem_Icc.mp hn).1
        rw [← conv_eq_sum_sq_div_rootCount4 b1 e5 (E940.Siegel.twistVal d)
          (E940.Siegel.twistVal_one d) (E940.Siegel.twistVal_mul d)
          (E940.Siegel.twistVal_two d) (E940.Siegel.twistVal_prime e5) n ow]
        refine Qb rfl λ k _ ↦ ?_
        simp [χ,E940.Siegel.twist_apply_nat]
      have h2:(∑ n∈Finset.Icc 1 X,∑ m∈n.divisors.filter (λ m ↦ m^2∣n),(rootCount (4*d) (n/m^2):ℝ)) ≤
          ∑ f∈reducedForms (4*d),∑ n∈Finset.Icc 1 X,((repForm f n).card:ℝ):=by
        rw [XC]
        refine Qy λ n hn ↦ ?_
        exact_mod_cast sum_sq_div_rootCount_le_repForm d9 n (Finset.mem_Icc.mp hn).1
      have h3:(∑ f∈reducedForms (4*d),∑ n∈Finset.Icc 1 X,((repForm f n).card:ℝ)) ≤
          ∑ f ∈ reducedForms (4*d),((8/Real.sqrt ((4*d:ℕ):ℝ))*(X:ℝ) +
            (2*Real.sqrt (4*(f.a:ℝ)/((4*d:ℕ):ℝ))+2/Real.sqrt (f.a:ℝ))*Real.sqrt (X:ℝ)+1) :=
        Qy λ f hf ↦ sum_repForm_le_ellipse d9 ((mem_reducedForms_iff d9 f).mp hf) X hX
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
        Finset.sum_const,nsmul_eq_mul,mul_one,← QT] at h3
      dsimp only [R,C_err]
      linarith
    have y6:C_err/Real.sqrt (X:ℝ)*(X:ℝ)=C_err*Real.sqrt (X:ℝ):=by
      have p8:0 < Real.sqrt (X:ℝ):=Qp.mpr c6
      rw [Z0,div_eq_iff p8.ne',mul_assoc,Qo c6.le]
    rw [div_le_iff₀ c6]
    calc _ ≤ (8/Real.sqrt ((4*d:ℕ):ℝ))*R*(X:ℝ)+C_err*Real.sqrt (X:ℝ)+R:=mw
      _ = ((8/Real.sqrt ((4*d:ℕ):ℝ))*R+C_err/Real.sqrt (X:ℝ)+R/(X:ℝ))*(X:ℝ):=by
        rw [add_mul,add_mul,div_mul_cancel₀ _ c6.ne',y6]
  have m1:Tendsto (λ X:ℕ ↦ (8/Real.sqrt ((4*d:ℕ):ℝ))*R+C_err/Real.sqrt (X:ℝ)+R/(X:ℝ))
      atTop (𝓝 ((8/Real.sqrt ((4*d:ℕ):ℝ))*R+0+0)):=by
    refine (Xp.add ?_).add ?_
    · simpa [Zp] using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul C_err
    · simpa [Zp] using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul R
  rw [add_zero,add_zero] at m1
  have d0:(DirichletCharacter.LFunction χ 1).re ≤ (8/Real.sqrt ((4*d:ℕ):ℝ))*R :=
    XL bt m1 (by filter_upwards [Filter.eventually_ge_atTop 1] with X hX; exact ap X hX)
  have mc:0 < Real.sqrt ((4*d:ℕ):ℝ):=Qp.mpr (by exact_mod_cast d9)
  rw [Z0,div_le_iff₀ (by norm_num:(0:ℝ) < 8)]
  have h1:=Qd d0 mc.le
  have i5:Real.sqrt ((4*d:ℕ):ℝ)*(8/Real.sqrt ((4*d:ℕ):ℝ)*R)=8*R:=by field_simp
  linarith
end BQF
end E940.ClassNumber
end ModClassNumber
namespace E940.Hurwitz
open E940.QuaternionLift E940.QuaternionLift.HQ E940.ClassNumber
open Finset
private lemma ofInt_add (m n:ℤ):ofInt (m+n)=ofInt m+ofInt n:=by
  apply HQ.ext <;> simp [mul_add]
private lemma ofInt_sub (m n:ℤ):ofInt (m-n)=ofInt m-ofInt n:=by
  apply HQ.ext <;> simp [mul_sub]
private lemma ofInt_ne {m:ℤ} (h:0 < m):ofInt m ≠ 0:=by
  intro he
  have:=congrArg HQ.a he
  simp at this
  omega
private lemma mod_four (a:ℤ):a^2 % 4=a % 2:=by
  have hh:a=a % 2+2*(a/2):=(Wf _ _).symm
  have h:a^2=(a%2)^2+4*((a%2)*(a/2)+(a/2)^2):=by
    conv => lhs; rw [hh]
    ring
  rw [h,Int.add_mul_emod_self_left]
  rcases (show a%2=0∨a%2=1 by omega) with he|he <;> rw [he] <;> decide
private structure Model (D:ℕ) (s q:HQ):Prop where
  pos:0 < D
  disc:q.a^2+(D:ℤ)=4*(norm q:ℤ)
  scale:∃ t n:ℤ,ofInt t*q=ofInt n+s
  center:∀ {w:HQ},w*s=s*w → ∃ a b:ℤ,w=ofInt a+ofInt b*q
private lemma norm_combo {s q:HQ} {D:ℕ} (m:Model D s q) (a b:ℤ) :
    4*(norm (ofInt a+ofInt b*q):ℤ)=(2*a+q.a*b)^2+D*b^2:=by
  have hd:=m.disc
  rw [four_mul_norm] at hd
  rw [four_mul_norm]
  simp only [add_a,add_b,add_c,add_d,ofInt_a,ofInt_b,ofInt_c,ofInt_d,ofInt_mul]
  linear_combination -b^2*hd
private lemma centralizer {d:ℕ} (b1:Squarefree d)
    {x y z:ℤ} (hs:x^2+y^2+z^2=(d:ℤ))
    {w:HQ} (hw:w*ofVec x y z=ofVec x y z*w) :
    ∃ b:ℤ,w.b=b*x∧w.c=b*y∧w.d=b*z∧w.a^2+(d:ℤ)*b^2=4*(norm w:ℤ):=by
  have kf:w.b*y=w.c*x:=by
    have h:=two_mul_d w (ofVec x y z)
    rw [hw,two_mul_d] at h
    simp only [ofVec] at h
    linarith
  have vc:w.b*z=w.d*x:=by
    have h:=two_mul_c w (ofVec x y z)
    rw [hw,two_mul_c] at h
    simp only [ofVec] at h
    linarith
  have uw:w.c*z=w.d*y:=by
    have h:=two_mul_b w (ofVec x y z)
    rw [hw,two_mul_b] at h
    simp only [ofVec] at h
    linarith
  let u:=w.b*x+w.c*y+w.d*z
  have hu:u^2=(d:ℤ)*(w.b^2+w.c^2+w.d^2):=by
    dsimp only [u]
    rw [← hs]
    linear_combination -(w.b*y-w.c*x)*kf-(w.b*z-w.d*x)*vc-(w.c*z-w.d*y)*uw
  have a8:(d:ℤ)∣u:=by
    have hi:(d:ℤ)∣u^2:=⟨_,hu⟩
    have sz:=Int.natAbs_dvd_natAbs.mpr hi
    rw [Int.natAbs_natCast,Int.natAbs_pow] at sz
    have:=(b1.dvd_pow_iff_dvd (by decide:(2:ℕ) ≠ 0)).mp sz
    exact Int.natAbs_dvd_natAbs.mp (by simpa using this)
  obtain ⟨b,hb⟩:=a8
  have hd:(d:ℤ) ≠ 0:=by exact_mod_cast b1.ne_zero
  have dv:w.b=b*x:=by
    apply mul_left_cancel₀ hd
    dsimp only [u] at hb
    linear_combination -w.b*hs+x*hb+y*kf+z*vc
  have du:w.c=b*y:=by
    apply mul_left_cancel₀ hd
    dsimp only [u] at hb
    linear_combination -w.c*hs+y*hb-x*kf+z*uw
  have dt:w.d=b*z:=by
    apply mul_left_cancel₀ hd
    dsimp only [u] at hb
    linear_combination -w.d*hs+z*hb-x*vc-y*uw
  refine ⟨b,dv,du,dt,?_⟩
  rw [four_mul_norm,dv,du,dt,← hs]
  ring
private lemma first_model {d:ℕ} (b1:Squarefree d) (e5:d%4=1)
    {x y z:ℤ} (hs:x^2+y^2+z^2=(d:ℤ)) :
    Model (4*d) (ofVec x y z) (ofVec x y z):=by
  refine ⟨by omega,?_,⟨1,0,by rw [ofInt_one,one_mul,show ofInt 0=0 by rfl,zero_add]⟩,?_⟩
  · rw [norm_ofVec,hs]
    simp [ofVec]
  intro w hw
  obtain ⟨b,dv,du,dt,hn⟩:=centralizer b1 hs hw
  have b4:=congrArg (λ r:ℤ ↦ r % 4) hn
  change (w.a^2+(d:ℤ)*b^2) % 4=(4*(norm w:ℤ))%4 at b4
  rw [ZW,mod_four,Int.mul_emod,mod_four,show (d:ℤ)%4=1 by omega,
    one_mul,W5] at b4
  have ha:w.a=2*(w.a/2):=by omega
  have f6:b=2*(b/2):=by omega
  refine ⟨w.a/2,b/2,?_⟩
  apply HQ.ext <;> simp only [add_a,add_b,add_c,add_d,ofInt_a,ofInt_b,
    ofInt_c,ofInt_d,ofInt_mul,ofVec]
  · linarith
  · rw [dv]; linear_combination x*f6
  · rw [du]; linear_combination y*f6
  · rw [dt]; linear_combination z*f6
private lemma second_model {d:ℕ} (b1:Squarefree d) (e5:d%8=3)
    {x y z:ℤ} (hs:x^2+y^2+z^2=(d:ℤ)) :
    ∃ q:HQ,Model d (ofVec x y z) q:=by
  have h4:=congrArg (λ r:ℤ ↦ r % 4) hs
  change (x^2+y^2+z^2)%4=(d:ℤ)%4 at h4
  rw [ZW,ZW (x^2),mod_four,mod_four,mod_four] at h4
  let q:HQ:=⟨1,x,y,z,by omega⟩
  refine ⟨q,by omega,?_,⟨2,1,?_⟩,?_⟩
  · rw [four_mul_norm,←hs]
    dsimp only [q]
    ring
  · apply HQ.ext <;> simp [q,ofInt_mul,ofVec]
  intro w hw
  obtain ⟨b,dv,du,dt,hn⟩:=centralizer b1 hs hw
  have b4:=congrArg (λ r:ℤ ↦ r % 4) hn
  change (w.a^2+(d:ℤ)*b^2) % 4=(4*(norm w:ℤ))%4 at b4
  rw [ZW,mod_four,Int.mul_emod,mod_four,show (d:ℤ)%4=3 by omega,
    W5] at b4
  have ha:w.a=2*((w.a-b)/2)+b:=by omega
  refine ⟨(w.a-b)/2,b,?_⟩
  apply HQ.ext <;> simp [ofInt_mul,q,dv,du,dt]
  exact ha
private lemma combo_inj {s q:HQ} {D:ℕ} (m:Model D s q) {a b c e:ℤ}
    (h:ofInt a+ofInt b*q=ofInt c+ofInt e*q):b=e:=by
  have h0:ofInt (a-c)+ofInt (b-e)*q=0:=by
    rw [ofInt_sub,ofInt_sub,sub_mul,show ofInt a=ofInt c+ofInt e*q-ofInt b*q
      by exact eq_sub_of_add_eq h]
    abel
  have hu:=norm_combo m (a-c) (b-e)
  rw [h0,(norm_eq_zero_iff 0).mpr rfl,Xn] at hu
  by_contra hb
  have hD:0 < (D:ℤ):=by exact_mod_cast m.pos
  have hn:=mul_pos hD (QX (Wh.mpr hb))
  linarith [Qg (2*(a-c)+q.a*(b-e))]
private lemma scalar_dvd {s q:HQ} {D:ℕ} (m:Model D s q)
    {l n:ℤ} {g:HQ} (hz:leftDvd g (ofInt l+q))
    (hn:leftDvd g (ofInt n)):(norm g:ℤ)∣n:=by
  obtain ⟨v,hv⟩:=hz
  obtain ⟨k,hk⟩:=hn
  have b8:0   < (norm g:ℤ):=by
    have a4:g ≠ 0:=by
      intro he
      rw [he,zero_mul] at hv
      have z5:ofInt l+ofInt 1*q=ofInt 0+ofInt 0*q:=by
        rw [ofInt_one,one_mul,show ofInt 0=0 by rfl,zero_mul,zero_add,hv]
      exact one_ne_zero (combo_inj m z5)
    exact_mod_cast Qe (mt (norm_eq_zero_iff g).mp a4)
  have he:ofInt (norm g:ℤ)*(conj k*v) =
      ofInt n*(ofInt l+q):=by
    have hnk:=congrArg HQ.conj hk
    rw [conj_ofInt,conj_mul] at hnk
    rw [hv,hnk,mul_assoc,← mul_assoc (conj g),conj_mul_self,
      ← mul_assoc (conj k),mul_ofInt,mul_assoc]
  have yw:(conj k*v)*q=q*(conj k*v):=by
    apply HQ.mul_left_cancel_of_ne_zero (ofInt_ne b8)
    rw [← mul_assoc,he,← mul_assoc,← mul_ofInt q,mul_assoc q,he,
      ← mul_assoc q,mul_ofInt q,mul_assoc,mul_assoc,
      add_mul,mul_add q,mul_ofInt q]
  have hc:(conj k*v)*s=s*(conj k*v):=by
    obtain ⟨t,c,iu⟩:=m.scale
    rw [show s=ofInt t*q-ofInt c from eq_sub_of_add_eq' iu.symm]
    rw [mul_sub,sub_mul,←mul_assoc,mul_ofInt,mul_ofInt (conj k*v),mul_assoc,yw,mul_assoc]
  obtain ⟨a,b,a5⟩:=m.center hc
  rw [a5,mul_add,← mul_assoc,ofInt_mul_ofInt,ofInt_mul_ofInt,mul_add,ofInt_mul_ofInt] at he
  exact ⟨b,(combo_inj m he).symm⟩
private lemma norm_sum (q r:HQ) :
    (norm (q+r):ℤ)=(norm q:ℤ)+(norm r:ℤ)+(q*conj r).a:=by
  have h:=four_mul_norm (q+r)
  have h':=two_mul_a q (conj r)
  simp only [add_a,add_b,add_c,add_d] at h
  simp only [conj_a,conj_b,conj_c,conj_d] at h'
  linarith [four_mul_norm q,four_mul_norm r]
private lemma exists_factor {s Q:HQ} {D:ℕ} (m:Model D s Q)
    {l a c:ℤ} (ha:0<a) (hc:(norm (ofInt l+Q):ℤ)=a*c) :
    ∃ g v:HQ,(norm g:ℤ)=a∧ofInt l+Q=g*v:=by
  let q:=ofInt l+Q
  have hq:(norm q:ℤ)=a*c:=hc
  obtain ⟨g,u,v,he,hu,hv⟩:=right_ideal_gcd (ofInt a) q (Or.inl (ofInt_ne ha))
  have uj:(norm g:ℤ)∣a:=scalar_dvd m hv hu
  have jm:a∣(norm g:ℤ):=by
    have g9:(norm (ofInt a):ℤ)=a^2:=by
      have hh:=four_mul_norm (ofInt a)
      simp only [ofInt_a,ofInt_b,ofInt_c,ofInt_d] at hh
      linarith
    rw [he,norm_sum,norm_mul,norm_mul,Nat.cast_mul,Nat.cast_mul,g9,hq,
      mul_assoc (ofInt a),ofInt_mul]
    exact ⟨a*(norm u:ℤ)+c*(norm v:ℤ)+(u*conj (q*v)).a,by dsimp; ring⟩
  have a0:(norm  g:ℤ)=a :=
    le_antisymm (Int.le_of_dvd ha uj) (Int.le_of_dvd (by
      have uk:(norm g:ℤ) ≠ 0:=fun h => (by
        rw [h,zero_dvd_iff] at uj
        exact ha.ne' uj)
      omega) jm)
  obtain ⟨w,hw⟩:=hv
  exact ⟨g,w,a0,hw⟩
private def mid {D:ℕ} (q:HQ) (f:BQF D):=(f.b-q.a)/2
private lemma middle {s q:HQ} {D:ℕ} (m:Model D s q) (f:BQF D) :
    f.b=2*mid q f+q.a∧(norm (ofInt (mid q f)+q):ℤ)=f.a*f.c:=by
  have h4:4∣f.b^2-q.a^2:=⟨f.a*f.c-norm q,by linarith [f.hdisc,m.disc]⟩
  have hm:=QL.mpr (Z2 h4)
  rw [mod_four,mod_four] at hm
  have hb:f.b=2*mid q f+q.a:=by unfold mid; omega
  have hn:=norm_combo m (mid q f) 1
  rw [ofInt_one,one_mul,mul_one,one_pow,mul_one,←hb] at hn
  exact ⟨hb,by linarith [f.hdisc]⟩
private def Rel {D:ℕ} (s q:HQ) (f:BQF D) (t:HQ) (g:HQ):Prop :=
  (norm g:ℤ)=f.a∧leftDvd g (ofInt (mid q f)+q)∧s*g=g*t
private lemma associate_form {d D:ℕ} {x y z:ℤ} {q:HQ}
    (m:Model D (ofVec x y z) q) (hs:x^2+y^2+z^2=(d:ℤ)) (f:BQF D) :
    ∃ (g:HQ) (p:ℤ × ℤ × ℤ),p∈rep3Z d ∧
      Rel (ofVec x y z) q f (ofVec p.1 p.2.1 p.2.2) g:=by
  obtain ⟨g,w,hg,hw⟩:=exists_factor m f.ha (middle m f).2
  obtain ⟨r,n,hr⟩:=m.scale
  let v:=ofInt r*w
  let u:=r*mid q f+n
  have hv:ofInt u+ofVec x y z=g*v:=by
    dsimp only [u,v]
    rw [←mul_assoc,mul_ofInt,mul_assoc,←hw,mul_add,hr,ofInt_mul_ofInt,ofInt_add,add_assoc]
  let t:=v*g-ofInt u
  have he:ofVec x y z*g=g*t:=by
    dsimp only [t]
    rw [mul_sub,←mul_assoc,←hv,add_mul,mul_ofInt]
    abel
  have ht:t.a=0:=by
    have h1:=two_mul_a v g
    have h2:=two_mul_a g v
    rw [←hv] at h2
    dsimp only [t]
    simp only [sub_a,add_a,ofInt_a,ofVec] at h2 ⊢
    linarith
  have o7:(norm t:ℤ)=d:=by
    have h:=congrArg (λ q ↦ (norm q:ℤ)) he
    rw [norm_mul,norm_mul,Nat.cast_mul,Nat.cast_mul,hg,norm_ofVec,hs,mul_comm (d:ℤ)] at h
    exact (mul_left_cancel₀ f.ha.ne' h).symm
  let p:=(t.b/2,t.c/2,t.d/2)
  have hp:t=ofVec p.1 p.2.1 p.2.2:=by
    have y5:=t.par
    apply HQ.ext <;> dsimp only [p,ofVec] <;> omega
  refine ⟨g,p,?_,hg,⟨w,hw⟩,?_⟩
  · rw [hp,norm_ofVec] at o7
    exact (mem_rep3Z_iff d p).mpr o7
  · rwa [←hp]
private lemma cross_commutes {x y z x' y' z':ℤ} {g h:HQ}
    (hg:ofVec x y z*g=g*ofVec x' y' z')
    (hh:ofVec x y z*h=h*ofVec x' y' z') :
    g*conj h*ofVec x y z=ofVec x y z*(g*conj h):=by
  have pr (u v w:ℤ):conj (ofVec u v w) = -ofVec u v w:=by
    apply HQ.ext <;> simp [ofVec]
  have he:=congrArg HQ.conj hh
  rw [conj_mul,conj_mul,pr,pr,mul_neg,neg_mul,neg_inj] at he
  rw [mul_assoc,he,←mul_assoc,←hg,mul_assoc]
private lemma length_bound {d:ℕ} {f:BQF d} (hf:f.isReduced)
    {t b u:ℤ} (hu:0 < u) (he:u=f.a*t^2+f.b*t*b+f.c*b^2) :
    f.a ≤ u∧(b ≠ 0 → f.c ≤ u):=by
  obtain ⟨hb,j3⟩:=hf
  have ha:=f.ha
  by_cases i2:b=0
  · rw [i2] at he
    have ht:t ≠ 0:=by intro ht; rw [ht] at he; simp at he; omega
    have zu:1 ≤ t^2:=by rcases lt_or_gt_of_ne ht with h|h <;> nlinarith
    exact ⟨by nlinarith,λ h ↦ (h i2).elim⟩
  have r1:1 ≤ b^2:=by rcases lt_or_gt_of_ne i2 with h|h <;> nlinarith
  have hc:f.c ≤ u:=by
    have hm:0 ≤ (f.c-f.a)*(b^2-1):=Qr (by omega) (by omega)
    rcases le_total 0 (t*b) with h|h
    · have h1:1 ≤ t^2-t*b+b^2:=by
        have h0:0 < t^2-t*b+b^2:=by nlinarith [Qg (t-b)]
        omega
      have h2:=Qa (Zh.mp hb).1 h
      have h3:=Qd h1 ha.le
      linarith
    · have h1:1 ≤ t^2+t*b+b^2:=by
        have h0:0 < t^2+t*b+b^2:=by nlinarith [Qg (t+b)]
        omega
      have h2:=mul_le_mul_of_nonpos_right (Zh.mp hb).2 h
      have h3:=Qd h1 ha.le
      linarith
  exact ⟨j3.trans hc,λ _ ↦ hc⟩
private lemma compare_norm {D:ℕ} {s q t g h:HQ} (m:Model D s q)
    {f f':BQF D} (hf:f.isReduced)
    (hg:Rel s q f t g) (hh:Rel s q f' t h)
    {a b:ℤ} (he:g*conj h=ofInt a+ofInt b*q) :
    f.a ≤ f'.a∧(b ≠ 0 → f.c ≤ f'.a):=by
  have hm:(norm g:ℤ)∣a-b*(mid q f):=by
    obtain ⟨v,hv⟩:=hg.2.1
    apply scalar_dvd m hg.2.1
    refine ⟨conj h-v*ofInt b,?_⟩
    rw [mul_sub,←mul_assoc,←hv,he,mul_ofInt (ofInt (mid q f) + _),mul_add,
      ofInt_mul_ofInt,ofInt_sub]
    abel
  rw [hg.1] at hm
  obtain ⟨k,hk⟩:=hm
  have hn:=norm_combo m a b
  rw [←he,norm_mul,norm_conj,Nat.cast_mul,hg.1,hh.1] at hn
  apply length_bound (t:=k) hf f'.ha
  apply mul_left_cancel₀ f.ha.ne'
  have ga:2*a+q.a*b=2*f.a*k+f.b*b:=by
    linear_combination 2*hk-b*(middle m f).1
  rw [ga] at hn
  apply mul_left_cancel₀ (by decide:(4:ℤ) ≠ 0)
  linear_combination hn-b^2*f.hdisc
private lemma agree_divisor {g h:HQ} {a:ℤ} (he:g*conj h=ofInt a)
    (b8:0 < (norm h:ℤ)) (hn:(norm g:ℤ)=(norm h:ℤ)) :
    g=h∨g = -h:=by
  have ha:a^2=(norm h:ℤ)^2:=by
    have hm:=four_mul_norm (ofInt a)
    simp only [ofInt_a,ofInt_b,ofInt_c,ofInt_d] at hm
    rw [←he,norm_mul,norm_conj,Nat.cast_mul,hn] at hm
    linarith
  have h1:g*ofInt (norm h:ℤ)=ofInt a*h:=by
    rw [←he,mul_assoc,conj_mul_self]
  rcases QV.mp ha with h2|h2
  · left
    apply HQ.mul_right_cancel_of_ne_zero (ofInt_ne b8)
    rw [h1,h2,mul_ofInt h]
  · right
    apply HQ.mul_right_cancel_of_ne_zero (ofInt_ne b8)
    have k8 (n:ℤ):ofInt (-n) = -ofInt n:=by apply HQ.ext <;> simp
    rw [h1,h2,k8,neg_mul,neg_mul,mul_ofInt h]
private lemma equal_forms {D:ℕ} {x y z:ℤ} {q:HQ}
    (m:Model D (ofVec x y z) q) {t:ℤ × ℤ × ℤ} {g h:HQ}
    {f f':BQF D} (hf:f.isReduced) (jr:f'.isReduced)
    (hg:Rel (ofVec x y z) q f (ofVec t.1 t.2.1 t.2.2) g)
    (hh:Rel (ofVec x y z) q f' (ofVec t.1 t.2.1 t.2.2) h)
    (c88:f.b < 0↔f'.b < 0):f=f':=by
  obtain ⟨a,b,he⟩:=m.center (cross_commutes hg.2.2 hh.2.2)
  have jt:h*conj g=ofInt (a+b*q.a)+ofInt (-b)*q:=by
    have hec:=congrArg HQ.conj he
    rw [conj_mul,conj_conj,conj_add,conj_ofInt,conj_mul,conj_ofInt,mul_ofInt] at hec
    rw [hec]
    apply HQ.ext <;> simp [ofInt_mul]
    ring
  have h1:=compare_norm m hf hg hh he
  have h2:=compare_norm m jr hh hg jt
  have ha:=le_antisymm h1.1 h2.1
  have hb:f.b=f'.b:=by
    by_cases hz:b=0
    · rw [hz,show ofInt 0=0 by rfl,zero_mul,add_zero] at he
      have a90:=agree_divisor he (by rw [hh.1]; exact f'.ha) (by rw [hg.1,hh.1,ha])
      have a3:f.a∣mid q f-mid q f':=by
        obtain ⟨v,hv⟩:=hg.2.1
        obtain ⟨w,hw⟩:=hh.2.1
        rw [←hg.1]
        apply scalar_dvd m hg.2.1
        have a56:ofInt (mid q f-mid q f')=g*v-h*w:=by
          rw [←hv,←hw,ofInt_sub]
          abel
        rw [a56]
        rcases a90 with ui | ui
        · exact ⟨v-w,by rw [ui,mul_sub]⟩
        · exact ⟨v+w,by rw [ui,mul_add,neg_mul,neg_mul]; abel⟩
      have hm:=(middle m f).1
      have br:=(middle m f').1
      have um:=Zh.mp hf.1
      have jq:=Zh.mp jr.1
      have op:=f.ha
      have b7:(mid q f-mid q f').natAbs < f.a.natAbs:=by omega
      have c8:=Int.eq_zero_of_dvd_of_natAbs_lt_natAbs a3 b7
      omega
    · have cb:f.a=f.c:=le_antisymm hf.2 ((h1.2 hz).trans ha.ge)
      have ym:f'.a=f'.c:=le_antisymm jr.2 ((h2.2 (neg_ne_zero.mpr hz)).trans ha.le)
      have qg:f.b^2=f'.b^2:=by
        have hd:=f.hdisc
        have g8:=f'.hdisc
        rw [←cb,ha] at hd
        rw [←ym] at g8
        linarith
      rcases QV.mp qg with h|h <;> omega
  have hc:f.c=f'.c:=by
    apply mul_left_cancel₀ f'.ha.ne'
    have h:=f.hdisc
    rw [ha,hb] at h
    linarith [f'.hdisc]
  exact BQF.ext ha hb hc
private lemma r3_from_forms {d D:ℕ} {x y z:ℤ} {q:HQ}
    (m:Model D (ofVec x y z) q) (hs:x^2+y^2+z^2=(d:ℤ)) :
    (BQF.reducedForms D).card ≤ 2*(rep3Z d).card:=by
  classical
  choose g p hp hgp using associate_form m hs
  let code:=fun f:BQF D => (decide (f.b<0),p f)
  have b8:0 < D:=m.pos
  have d0:(BQF.reducedForms D).card ≤
      ((Finset.univ:Finset Bool) ×ˢ rep3Z d).card:=by
    apply Finset.card_le_card_of_injOn code
    · intro f _
      exact Zm.mpr ⟨Finset.mem_univ _,hp f⟩
    · intro f hf f' jr he
      have hm:=(BQF.mem_reducedForms_iff b8 f).mp hf
      have br:=(BQF.mem_reducedForms_iff b8 f').mp jr
      have aw:=congrArg Prod.fst he
      have hp':p f=p f':=congrArg Prod.snd he
      have hh:=hgp f
      rw [hp'] at hh
      exact equal_forms m hm br hh (hgp f') (by simpa [code] using aw)
  simpa using d0
theorem r3_ge_class_number {d:ℕ} (b1:Squarefree d) (e5:d%4=1)
    (n4:∃ x y z:ℤ,x^2+y^2+z^2=(d:ℤ)) :
    (BQF.reducedForms (4*d)).card ≤ 2*(rep3Z d).card:=by
  obtain ⟨x,y,z,hs⟩:=n4
  exact r3_from_forms (first_model b1 e5 hs) hs
theorem r3_ge_class_number3 {d:ℕ} (b1:Squarefree d) (e5:d%8=3)
    (n4:∃ x y z:ℤ,x^2+y^2+z^2=(d:ℤ)) :
    (BQF.reducedForms d).card ≤ 2*(rep3Z d).card:=by
  obtain ⟨x,y,z,hs⟩:=n4
  obtain ⟨q,m⟩:=second_model b1 e5 hs
  exact r3_from_forms m hs
end E940.Hurwitz
section SquarefreeLower
open E940.Siegel E940.ClassNumber.BQF
open E940.QuaternionLift.HQ (rep3Z mem_rep3Z_iff)
namespace E940.Main
private lemma admit_three {d:ℕ} (c2:Odd d) (h7:d % 8 ≠ 7) :
    ∃ x y z:ℤ,x^2+y^2+z^2=(d:ℤ):=by
  obtain ⟨x,y,z,he⟩:=FiveAdicLegendre.natural940 d (by
    intro a b ha
    cases a with
    | zero => simp only [pow_zero,one_mul] at ha; omega
    | succ k =>
      rw [pow_succ,mul_comm (4^k),mul_assoc] at ha
      obtain ⟨r,hr⟩:=c2
      omega)
  exact ⟨x,y,z,by exact_mod_cast he.symm⟩
private lemma compare_sizes {D d:ℕ} (hd:1 ≤ d) (d0:d ≤ D) (hhi:D ≤ 4*d)
    {C ε L N:ℝ} (hC:0 < C) (hε:0 < ε)
    (hL:C*(D:ℝ)^(-ε) ≤ L)
    (hN:Real.sqrt (D:ℝ)/8*L ≤ 2*N) :
    C*(4:ℝ)^(-ε)/16*(d:ℝ)^((1:ℝ)/2-ε) ≤ N:=by
  have gl:(0:ℝ) < d:=by exact_mod_cast hd
  have ie:(0:ℝ) < D:=by exact_mod_cast (show 0 < D by omega)
  have h₁:Real.sqrt d ≤ Real.sqrt D:=ZF (by exact_mod_cast d0)
  have h₂:(4*(d:ℝ))^(-ε) ≤ (D:ℝ)^(-ε) :=
    QN ie (by exact_mod_cast hhi) (by linarith)
  have h₃:Real.sqrt d*(C*((4*(d:ℝ))^(-ε))) ≤ Real.sqrt D*L :=
    mul_le_mul h₁ ((Qd h₂ hC.le).trans hL) (by positivity) (by positivity)
  rw [Xm (by norm_num) gl.le] at h₃
  rw [ZE,ZO gl,← ZG]
  linarith
set_option maxHeartbeats 600000 in
theorem squarefree_lower :
    ∀ ε:ℝ,0 < ε → ∃ C:ℝ,0 < C ∧ ∀ d:ℕ,Squarefree d → Odd d → d % 8 ≠ 7 →
      C*(d:ℝ)^((1:ℝ)/2-ε) ≤ ((rep3Z d).card:ℝ):=by
  intro ε hε
  obtain ⟨q,hq,χ,C,hC,f1⟩:=uniform_siegel ε hε
  let c:=C*(4:ℝ)^(-ε)/16
  have hc:0 < c:=by unfold c; positivity
  have v5:=NeZero.pos q
  refine ⟨min c (1/(q*4:ℝ)),lt_min hc (by positivity),?_⟩
  intro d d7 ho h7
  have hd:1 ≤ d:=Qe d7.ne_zero
  have gl:0 < (d:ℝ):=by exact_mod_cast hd
  have hr:=admit_three ho h7
  by_cases q0:d ≤ q*4
  · obtain ⟨x,y,z,c0⟩:=hr
    have gw:1 ≤ (rep3Z d).card :=
      Finset.card_pos.mpr ⟨(x,y,z),(mem_rep3Z_iff _ _).mpr c0⟩
    have jx:(d:ℝ) ≤ q*4:=by exact_mod_cast q0
    calc
      _ ≤ 1/(q*4:ℝ)*(d:ℝ)^((1:ℝ)/2-ε) :=
        Qa (min_le_right _ _) (by positivity)
      _ ≤ 1/(q*4:ℝ)*d:=by
        apply Qd _ (by positivity)
        simpa using QE (show (1:ℝ) ≤ d by exact_mod_cast hd)
          (show (1:ℝ)/2-ε ≤ 1 by linarith)
      _ ≤ 1:=by rw [Z0,div_le_iff₀ (by positivity)]; simpa using jx
      _ ≤ _:=by exact_mod_cast gw
  have m3:1 < d:=by omega
  have:NeZero d:=⟨by omega⟩
  apply (Qa (min_le_left _ _) (by positivity)).trans
  by_cases hm:d % 8=3
  · have hc₃:=class_number_lower_bound m3 d7 hm
    have q9:((reducedForms d).card:ℝ) ≤ 2*((rep3Z d).card:ℝ):=by
      exact_mod_cast E940.Hurwitz.r3_ge_class_number3 d7 hm hr
    exact compare_sizes hd (le_refl d) (by omega) hC hε
      (f1     d (jacobiChar d m3)  (jacobiChar_ne_one d7  ho m3)
        (jacobiChar_sq_eq_one _ _) (jacobiChar_prod_ne_one d7 ho (by omega) χ))
      (hc₃.trans q9)
  · have j0:d % 4=1:=by have:=Qm.mp ho; omega
    have hc₄:=class_number_lower_bound4 m3 d7 j0
    have q9:((reducedForms (4*d)).card:ℝ) ≤ 2*((rep3Z d).card:ℝ):=by
      exact_mod_cast E940.Hurwitz.r3_ge_class_number d7 j0 hr
    exact compare_sizes hd (by omega:d ≤ 4*d) (le_refl _) hC hε
      (f1     (4*d) (twist d m3)  (twist_ne_one d7  j0  m3)
        (twist_sq_eq_one _ _) (twist_prod_ne_one d7 ho (by omega) χ m3))
      (hc₄.trans q9)
lemma card_signed_triples (n:ℕ) :
    Nat.card {v:ℤ × ℤ × ℤ // v.1^2+v.2.1^2+v.2.2^2=(n:ℤ)} =
      (rep3Z n).card:=by
  have h:=Equiv.subtypeEquivRight (λ v ↦ (mem_rep3Z_iff n v).symm)
  rw [Nat.card_congr h,Nat.card_eq_fintype_card,Fintype.card_coe]
end E940.Main
end SquarefreeLower
end LowerBlock
namespace SphereWalk
abbrev V (R:Type):=Fin 3 → R
section Algebra
variable {R:Type} [CommRing R]
def dot (x y:V R):R:=x 0*y 0+x 1*y 1+x 2*y 2
def N (x:V R):R:=dot x x
def cr (x y:V R):V R :=
  ![x 1*y 2-x 2*y 1,x 2*y 0-x 0*y 2,x 0*y 1-x 1*y 0]
theorem dot_cr_left (x y:V R):dot x (cr x y)=0:=by simp [dot,cr]; ring
theorem dot_cr_right (x y:V R):dot y (cr x y)=0:=by simp [dot,cr]; ring
theorem lagrange (x y:V R):N (cr x y)=N x*N y-dot x y^2:=by
  simp [N,dot,cr]; ring
theorem dot_symm (x y:V R):dot x y=dot y x:=by unfold dot; ring
theorem dot_smul (x y:V R) (c:R):dot x (c • y)=c*dot x y:=by
  simp [dot]; ring
theorem dot_smul_left (x y:V R) (c:R):dot (c • x) y=c*dot x y:=by
  simp [dot]; ring
theorem N_smul (x:V R) (c:R):N (c • x)=c^2*N x:=by
  simp [N,dot]; ring
theorem cr_smul (x y:V R) (c:R):cr x (c • y)=c • cr x y:=by
  funext i; fin_cases i <;> simp [cr] <;> ring
theorem cr_smul₂ (x y:V R) (c:R):cr (c • x) (c • y)=c^2 • cr x y:=by
  funext i; fin_cases i <;> simp [cr] <;> ring
theorem cr_cr (x y z:V R) :
    cr x (cr y z)=dot x z • y-dot x y • z:=by
  funext i; fin_cases i <;> simp [cr,dot] <;> ring
end Algebra
abbrev L:=Fin 6
def A {R:Type} [CommRing R] (i:L) (x:V R):V R :=
  match i.val with
  | 0 => ![5*x 0,3*x 1+4*x 2,4*x 1-3*x 2]
  | 1 => ![5*x 0,3*x 1-4*x 2,-4*x 1-3*x 2]
  | 2 => ![4*x 2-3*x 0,5*x 1,3*x 2+4*x 0]
  | 3 => ![-4*x 2-3*x 0,5*x 1,3*x 2-4*x 0]
  | 4 => ![3*x 0+4*x 1,4*x 0-3*x 1,5*x 2]
  | _ => ![3*x 0-4*x 1,-4*x 0-3*x 1,5*x 2]
section Action
variable {R:Type} [CommRing R]
theorem Asmul (i:L) (c:R) (x:V R):A i (c • x)=c • A i x:=by
  funext j; fin_cases i <;> fin_cases j <;> simp [A] <;> ring
theorem AA (i:L) (x:V R):A i (A i x)=(25:R) • x:=by
  funext j; fin_cases i <;> fin_cases j <;> simp [A] <;> ring
theorem NA (i:L) (x:V R):N (A i x)=25*N x:=by
  fin_cases i <;> simp [A,N,dot] <;> ring
theorem crA (i:L) (x y:V R) :
    cr (A i x) (A i y)=(-5:R) • A i (cr x y):=by
  funext j; fin_cases i <;> fin_cases j <;> simp [A,cr] <;> ring
end Action
abbrev F:=ZMod 5
set_option maxHeartbeats 0 in
theorem f_two (x:V F) (h:N x=1∨N x=4) :
    ∃ i j:L,i ≠ j ∧ ∀ k:L,A k x=0↔k=i∨k=j:=by
  have t : ∀ a b c:F,let x:V F:=![a,b,c];
      N x = 1∨N x=4 →
        ∃ i j:L,i ≠ j ∧ ∀ k:L,A k x=0↔k=i∨k=j:=by decide +kernel
  have he:![x 0,x 1,x 2]=x:=by funext i; fin_cases i <;> rfl
  have tt:=t (x 0) (x 1) (x 2)
  simp only [he] at tt
  exact tt h
set_option maxHeartbeats 0 in
theorem f_zero (x z:V F) (h:N x=1∨N x=4) (i j:L)
    (hi:A i x=0) (hj:A j x=0) (a4:i ≠ j)
    (rf:A i z=0) (rd:A j z=0) (hxz:dot x z=0):z=0:=by
  have t : ∀ a b c:F,let x:V F:=![a,b,c];
      N x = 1 ∨ N x=4 →
        ∀ i : L,A i x=0 → ∀ j:L,A j x=0 → i ≠ j →
          ∀ r s t:F,let z:V F:=![r,s,t];
            dot x z=0 → A i z=0 → A j z=0 → z=0:=by decide +kernel
  have he (v:V F):![v 0,v 1,v 2]=v:=by funext k; fin_cases k <;> rfl
  have tt:=t (x 0) (x 1) (x 2)
  simp only [he] at tt
  have ts:=tt h i hi j hj a4 (z 0) (z 1) (z 2)
  simp only [he] at ts
  exact ts hxz rf rd
def red (d:ℕ) (x:V ℤ):V (ZMod d):=fun i => x i
theorem red_dot (d:ℕ) (x y:V ℤ) :
    dot (red d x) (red d y)=(dot x y:ℤ):=by simp [dot,red]
theorem red_N (d:ℕ) (x:V ℤ):N (red d x)=(N x:ℤ):=red_dot d x x
theorem red_A (d:ℕ) (i:L) (x:V ℤ) :
    A i (red d x)=red d (A i x):=by
  funext j; fin_cases i <;> fin_cases j <;> simp [red,A]
theorem red_smul (d:ℕ) (a:ℤ) (x:V ℤ) :
    red d (a • x)=(a:ZMod d) • red d x:=by
  funext j; simp [red]
theorem red_zero (d:ℕ) (x:V ℤ) :
    red d x=0 ↔ ∃ y:V ℤ,x=(d:ℤ) • y:=by
  constructor
  · intro h
    have hx:∀ i,(d:ℤ)∣x i:=fun i =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp (congrFun h i)
    choose y hy using hx
    exact ⟨y,funext hy⟩
  · rintro ⟨y,rfl⟩
    rw [red_smul]; simp
def Move (i:L) (x y:V ℤ):Prop:=A i x=(5:ℤ) • y
theorem Move.symm {i:L} {x y:V ℤ} (h:Move i x y):Move i y x:=by
  unfold Move at *
  have he:=AA i x
  rw [h,Asmul] at he
  funext j
  have hj:=congrFun he j
  simp at hj ⊢
  omega
theorem Move.norm {i:L} {x y:V ℤ} (h:Move i x y):N y=N x:=by
  have he:=NA i x
  rw [show A i x=(5:ℤ) • y from h,N_smul] at he
  norm_num at he
  omega
theorem Move.red5 {i:L} {x y:V ℤ} (h:Move i x y):A i (red 5 x)=0:=by
  rw [red_A,red_zero]
  exact ⟨y,h⟩
theorem edge_cr {x x' y y':V ℤ} {i:L} (hx:Move i x x') (hy:Move i y y') :
    A i (cr x y)=(-5:ℤ) • cr x' y':=by
  have e:=crA i x y
  unfold Move at hx hy
  rw [hx,hy,cr_smul₂] at e
  funext j
  have hj:=congrFun e j
  simp only [Pi.smul_apply,smul_eq_mul] at hj ⊢
  linarith
theorem edge_lower {x x' y y' z z':V ℤ} {i:L} (hx:Move i x x') (hy:Move i y y')
    {k:ℕ} (hz:cr x y=((5:ℤ)^k) • z) (p7:cr x' y'=((5:ℤ)^k) • z') :
    A i (red 5 z)=0:=by
  have e:=edge_cr hx hy
  rw [hz,p7,Asmul] at e
  rw [red_A,red_zero]
  refine ⟨-z',?_⟩
  funext j
  apply mul_left_cancel₀ (by positivity:(5:ℤ)^k ≠ 0)
  have hj:=congrFun e j
  simp only [Pi.smul_apply,Pi.neg_apply,smul_eq_mul] at hj ⊢
  rw [hj]; ring
def Split (M:ℕ):Prop:=M % 5=1∨M % 5=4
theorem split_N {M:ℕ} (h:Split M) {x:V ℤ} (hx:N x=(M:ℤ)) :
    N (red 5 x)=1∨N (red 5 x)=4:=by
  rw [red_N,hx,Int.cast_natCast]
  have he:((M % 5:ℕ):F)=(M:F):=ZMod.natCast_mod M 5
  rw [← he]
  rcases h with h | h <;> rw [h] <;> decide
theorem shadow {M s:ℕ} (hs:Split M) (x y:ℕ → V ℤ) (i:ℕ → L)
    (hn:∀ n,N (x n)=(M:ℤ))
    (a4:∀ n,i n ≠ i (n+1))
    (hx:∀ n < 2*s,Move (i n) (x n) (x (n+1)))
    (hy:∀ n < 2*s,Move (i n) (y n) (y (n+1))) :
    ∃ z:V ℤ,cr (x s) (y s)=((5:ℤ)^s) • z:=by
  suffices h:∀ k n:ℕ,k ≤ n → n+k ≤ 2*s →
      ∃ z:V ℤ,cr (x n) (y n)=((5:ℤ)^k) • z from h s s le_rfl (by omega)
  intro k
  induction k with
  | zero => intro n _ _; exact ⟨cr (x n) (y n),by simp⟩
  | succ k ih =>
    rintro (_ | n) hl hr
    · omega
    obtain ⟨u,hu⟩:=ih n (by omega) (by omega)
    obtain ⟨z,hz⟩:=ih (n+1) (by omega) (by omega)
    obtain ⟨v,hv⟩:=ih (n+2) (by omega) (by omega)
    have xh:dot (red 5 (x (n+1))) (red 5 z)=0:=by
      have he:=dot_cr_left (x (n+1)) (y (n+1))
      rw [hz,dot_smul] at he
      rw [red_dot,(mul_eq_zero.mp he).resolve_left (by positivity),Int.cast_zero]
    have h₁:=(hx n (by omega)).symm
    have h₂:=hx (n+1) (by omega)
    have c8:=f_zero _ _ (split_N hs (hn (n+1))) _ _ h₁.red5 h₂.red5 (a4 n)
      (edge_lower h₁ (hy n (by omega)).symm hz hu)
      (edge_lower h₂ (hy (n+1) (by omega)) hz hv) xh
    obtain ⟨z',p7⟩:=(red_zero 5 z).mp c8
    exact ⟨z',by rw [hz,p7,pow_succ,mul_smul]; rfl⟩
theorem other {M:ℕ} (hs:Split M) {x:V ℤ} (hx:N x=(M:ℤ))
    {i:L} (hi:A i (red 5 x)=0) :
    ∃ j:L,j ≠ i∧A j (red 5 x)=0 ∧ ∀ k:L,k ≠ i → A k (red 5 x)=0 → k=j:=by
  obtain ⟨a,b,a5,h⟩:=f_two _ (split_N hs hx)
  rcases (h i).mp hi with rfl | rfl
  · exact ⟨b,Ne.symm a5,(h b).mpr (Or.inr rfl),λ k tz hk ↦ ((h k).mp hk).resolve_left tz⟩
  · exact ⟨a,a5,(h a).mpr (Or.inl rfl),λ k tz hk ↦ ((h k).mp hk).resolve_right tz⟩
theorem exists_move {x:V ℤ} {i:L} (hi:A i (red 5 x)=0) :
    ∃ y,Move i x y:=by
  rw [red_A,red_zero] at hi
  exact hi
structure Walk (M:ℕ) where
  X:ℕ → V ℤ
  letter:ℕ → L
  hm:∀ n,N (X n)=(M:ℤ)
  step:∀ n,Move (letter n) (X n) (X (n+1))
  reduced:∀ n,letter n ≠ letter (n+1)
theorem forward {M:ℕ} (hs:Split M) {x:V ℤ} (hx:N x=(M:ℤ)) :
    ∃ w:Walk M,w.X 0=x:=by
  let T:={ p:V ℤ × L // N p.1=(M:ℤ)∧A p.2 (red 5 p.1)=0 }
  obtain ⟨a,b,_,a5⟩:=f_two _ (split_N hs hx)
  let t:T:=⟨(x,a),hx,(a5 a).mpr (Or.inl rfl)⟩
  have next (u:T):∃ v:T,Move u.val.2 u.val.1 v.val.1∧u.val.2 ≠ v.val.2:=by
    obtain ⟨y,hy⟩:=exists_move u.property.2
    have os:=hy.norm.trans u.property.1
    obtain ⟨j,hj,he,_⟩:=other hs os hy.symm.red5
    exact ⟨⟨(y,j),os,he⟩,hy,Ne.symm hj⟩
  choose f hf using next
  let run (i:ℕ):=f^[i] t
  have e (i:ℕ):run (i+1)=f (run i):=Function.iterate_succ_apply' f i t
  refine ⟨⟨λ i ↦ (run i).val.1,λ i ↦ (run i).val.2,
    λ i ↦ (run i).property.1,?_,?_⟩,rfl⟩
  · intro i; rw [e]; exact (hf _).1
  · intro i; rw [e]; exact (hf _).2
theorem centered {M:ℕ} (hs:Split M) {x:V ℤ} (hx:N x=(M:ℤ)) (s:ℕ) :
    ∃ w:Walk M,w.X s=x:=by
  induction s with
  | zero => exact forward hs hx
  | succ s ih =>
    obtain ⟨w,hw⟩:=ih
    obtain ⟨j,hj,he,_⟩:=other hs (w.hm 0) (w.step 0).red5
    obtain ⟨y,hy⟩:=exists_move he
    let X:ℕ → V ℤ:=fun n => Nat.casesOn n y w.X
    let i:ℕ → L:=fun n => Nat.casesOn n j w.letter
    refine ⟨⟨X,i,?_,?_,?_⟩,hw⟩
    · rintro (_ | n)
      · exact hy.norm.trans (w.hm 0)
      · exact w.hm n
    · rintro (_ | n)
      · exact hy.symm
      · exact w.step n
    · rintro (_ | n)
      · exact hj
      · exact w.reduced n
theorem collide {M s:ℕ} (hs:Split M) (u v:Walk M)
    (h:∀ n < 2*s,u.letter n=v.letter n) :
    (5:ℤ)^(2*s)∣(M:ℤ)^2-dot (u.X s) (v.X s)^2:=by
  obtain ⟨z,hz⟩:=shadow (s:=s) hs u.X v.X u.letter u.hm u.reduced
    (λ n _ ↦ u.step n) (λ n hn ↦ by rw [h n hn]; exact v.step n)
  have he:=lagrange (u.X s) (v.X s)
  rw [u.hm,v.hm,← sq,hz,N_smul] at he
  exact ⟨N z,by rw [← he,mul_comm 2 s,pow_mul]⟩
abbrev D:=Fin 5
abbrev R (d:ℕ):=ZMod (d^2)
def Allowed (d:ℕ):=d=13∨d=17∨d=29
theorem inv5 (d:ℕ) (hd:Allowed d):(5:R d)⁻¹ * 5=1:=by
  rcases hd with rfl | rfl | rfl <;> decide +kernel
def B {d:ℕ} (i:L) (x:V (R d)):V (R d):=(5:R d)⁻¹ • A i x
theorem BB {d:ℕ} (hd:Allowed d) (i:L) (x:V (R d)) :
    B i (B i x)=x:=by
  rw [B,B,Asmul,AA,smul_smul,smul_smul]
  have e:(5:R d)⁻¹ * (5:R d)⁻¹ * 25=1:=by
    calc
      _ = ((5:R d)⁻¹ * 5)^2:=by ring
      _ = _:=by rw [inv5 d hd]; simp
  rw [e,one_smul]
theorem Move.reduce {d:ℕ} (hd:Allowed d) {x y:V ℤ} {i:L} (h:Move i x y) :
    red (d^2) y=B i (red (d^2) x):=by
  unfold Move at h
  rw [B,red_A,h,red_smul,smul_smul]
  push_cast
  rw [inv5 d hd,one_smul]
theorem turn {i j:L} (h:i ≠ j):∃ k:D,i.succAbove k=j :=
  Fin.exists_succAbove_eq (Ne.symm h)
noncomputable def digit {M:ℕ} (w:Walk M) (n:ℕ):D:=(turn (w.reduced n)).choose
theorem digit_spec {M:ℕ} (w:Walk M) (n:ℕ) :
    (w.letter n).succAbove (digit w n)=w.letter (n+1) :=
  (turn (w.reduced n)).choose_spec
def occurrence {M:ℕ} (w:Walk M) (n:ℕ) (l:List D):Prop :=
  ∀ i:Fin l.length,digit w (n+i.val)=l.get i
theorem occ_cons {M:ℕ} {w:Walk M} {n:ℕ} {a:D} {l:List D} :
    occurrence w n (a :: l)↔digit w n=a∧occurrence w (n+1) l:=by
  constructor
  · intro h
    refine ⟨h 0,λ i ↦ ?_⟩
    simpa [Xo,Xx 1] using h i.succ
  · rintro ⟨ha,h⟩ i
    refine Fin.cases ?_ (λ j ↦ ?_) i
    · exact ha
    · simpa [Xo,Xx 1] using h j
theorem occ_append {M:ℕ} {w:Walk M} (n:ℕ) (l r:List D)
    (h:occurrence w n (l ++ r)):occurrence w n l∧occurrence w (n+l.length) r:=by
  induction l generalizing n with
  | nil => exact ⟨λ i ↦ Fin.elim0 i,h⟩
  | cons a l ih =>
    obtain ⟨ha,h'⟩:=occ_cons.mp h
    obtain ⟨hl,hr⟩:=ih (n+1) h'
    exact ⟨occ_cons.mpr ⟨ha,hl⟩,by simpa [Xo,Xx 1] using hr⟩
abbrev State (d:ℕ):=L × V (R d)
def update {d:ℕ} (s:State d) (a:D):State d :=
  (s.1.succAbove a,B (s.1.succAbove a) s.2)
def state (d:ℕ) {M:ℕ} (w:Walk M) (n:ℕ):State d :=
  (w.letter n,red (d^2) (w.X (n+1)))
theorem update_digit {d:ℕ} (hd:Allowed d) {M:ℕ} (w:Walk M) (n:ℕ) :
    update (state d w n) (digit w n)=state d w (n+1):=by
  simp only [update,state,digit_spec,(w.step (n+1)).reduce hd]
theorem state_fold {d:ℕ} (hd:Allowed d) {M:ℕ} (w:Walk M) (n:ℕ)
    (l:List D) (h:occurrence w n l) :
    state d w (n+l.length)=l.foldl update (state d w n):=by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha,h'⟩:=occ_cons.mp h
    rw [List.foldl_cons,← ha,update_digit hd,← ih (n+1) h']
    congr 1; simp [Xo,Xx 1]
def Hit (M d:ℕ):Prop :=
  ∃ x y z:ℤ,x^2+y^2+z^2=(M:ℤ)∧5*(d:ℤ)^2∣z
def Safe {d:ℕ} (s:State d):Prop :=
  ∀ l:List D,∃ (M:ℕ) (w:Walk M) (n:ℕ),
    ¬ Hit M d∧state d w n=s∧occurrence w n l
theorem safe_step {d:ℕ} (hd:Allowed d) {i j:L} (a4:i ≠ j) {x:V (R d)}
    (h:Safe (d:=d) (i,x)):Safe (d:=d) (j,B j x):=by
  obtain ⟨a,ha⟩:=turn a4
  intro l
  obtain ⟨M,w,n,hM,hs,ho⟩:=h (a :: l)
  obtain ⟨hn,hl⟩:=occ_cons.mp ho
  refine ⟨M,w,n+1,hM,?_,hl⟩
  rw [← update_digit hd,hs,hn]
  simp [update,ha]
theorem Binj {d:ℕ} (hd:Allowed d) (i:L):Function.Injective (B (d:=d) i) :=
  Function.LeftInverse.injective (BB hd i)
theorem safe_turn {d:ℕ} (hd:Allowed d) {i:L} (k:L) {x:V (R d)}
    (h:Safe (d:=d) (i,x)):Safe (d:=d) (k,x):=by
  have a4:∃ j:L,i ≠ j∧k ≠ j:=by
    exact (by decide:∀ a b:L,∃ c:L,a ≠ c∧b ≠ c) i k
  obtain ⟨j,ij,kj⟩:=a4
  have:NeZero (d^2):=by rcases hd with rfl | rfl | rfl <;> exact ⟨by decide⟩
  let T (a:L):={z:V (R d) // Safe (d:=d) (a,z)}
  let f:T k → T j:=fun z => ⟨B j z.val,safe_step hd kj z.property⟩
  let g:T j → T k:=fun z => ⟨B k z.val,safe_step hd (Ne.symm kj) z.property⟩
  have p0:Function.Injective (f ∘ g):=by
    intro u v h
    exact Subtype.ext (Binj hd k (Binj hd j (congrArg Subtype.val h)))
  obtain ⟨z,hz⟩:=Finite.surjective_of_injective p0 ⟨B j x,safe_step hd ij h⟩
  have e:(g z).val=x:=Binj hd j (congrArg Subtype.val hz)
  rw [← e]
  exact (g z).property
def Free {d:ℕ} (x:V (R d)):Prop:=∀ i:L,Safe (d:=d) (i,x)
theorem Free.step {d:ℕ} (hd:Allowed d) {x:V (R d)}
    (h:Free (d:=d) x) (i:L):Free (d:=d) (B i x):=by
  obtain ⟨j,hj⟩:=(by decide:∀ i:L,∃ j:L,j ≠ i) i
  exact λ k ↦ safe_turn hd k (safe_step hd hj (h j))
theorem hits_of_coordinate {d M:ℕ} (hd:Allowed d) (x:V ℤ) (hx:N x=(M:ℤ))
    (j:Fin 3) (h5:red 5 x j=0) (hz:red (d^2) x j=0):Hit M d:=by
  have hg:Nat.Coprime 5 (d^2):=by rcases hd with rfl | rfl | rfl <;> decide
  have qd:(5:ℤ)∣x j:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h5
  have p7:((d^2:ℕ):ℤ)∣x j:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have a3:5*(d:ℤ)^2∣x j:=by
    have h:IsCoprime (5:ℤ) ((d^2:ℕ):ℤ):=by
      rw [Int.isCoprime_iff_gcd_eq_one]
      exact hg.gcd_eq_one
    simpa using h.mul_dvd qd p7
  have ex:x 0^2+x 1^2+x 2^2=(M:ℤ):=by simpa [N,dot,sq] using hx
  fin_cases j
  · exact ⟨x 1,x 2,x 0,by rw [← ex]; ring,a3⟩
  · exact ⟨x 0,x 2,x 1,by rw [← ex]; ring,a3⟩
  · exact ⟨x 0,x 1,x 2,ex,a3⟩
theorem vanish_test (k:Fin 3) :
    ∃ i j:L,i ≠ j ∧ ∀ z:V F,A i z=0 → A j z=0 → z k=0:=by
  have h:∀ k:Fin 3,∃ i j:L,i ≠ j ∧ ∀ a b c:F,
      let z:V F:=![a,b,c]; A i z=0 → A j z=0 → z k=0:=by decide +kernel
  obtain ⟨i,j,bz,e⟩:=h k
  refine ⟨i,j,bz,λ z ↦ ?_⟩
  have he:![z 0,z 1,z 2]=z:=by funext p; fin_cases p <;> rfl
  simpa only [he] using e (z 0) (z 1) (z 2)
theorem Free.ne_zero {d:ℕ} (hd:Allowed d) {x:V (R d)}
    (h:Free (d:=d) x) (k:Fin 3):x k ≠ 0:=by
  intro hz
  obtain ⟨i,j,bz,h5⟩:=vanish_test k
  obtain ⟨a,ha⟩:=turn bz
  obtain ⟨M,w,n,hM,hs,ho⟩:=h i [a]
  have hi:w.letter n=i:=congrArg Prod.fst hs
  have hj:w.letter (n+1)=j:=by rw [← digit_spec,(occ_cons.mp ho).1,hi,ha]
  have rf:A i (red 5 (w.X (n+1)))=0:=by rw [← hi]; exact (w.step n).symm.red5
  have rd:A j (red 5 (w.X (n+1)))=0:=by rw [← hj]; exact (w.step (n+1)).red5
  have e:red (d^2) (w.X (n+1))=x:=congrArg Prod.snd hs
  exact hM (hits_of_coordinate hd _ (w.hm _) k (h5 _ rf rd) (by rw [e,hz]))
theorem dprime {d:ℕ} (hd:Allowed d):d.Prime:=by
  rcases hd with rfl | rfl | rfl <;> decide
theorem d2zero (d:ℕ):(d:R d)^2=0:=by
  rw [← Nat.cast_pow]
  exact ZMod.natCast_self _
theorem d_ne {d:ℕ} (hd:Allowed d):(d:R d) ≠ 0:=by
  rcases hd with rfl | rfl | rfl <;> decide
theorem d_multiple {d:ℕ} (hd:Allowed d) {a:R d} (ha:¬ IsUnit a) :
    ∃ u:R d,a=(d:R d)*u:=by
  have:NeZero (d^2):=⟨Qu _ (dprime hd).ne_zero⟩
  have hb:d∣a.val:=by
    by_contra h
    exact ha (by simpa only [ZMod.natCast_zmod_val] using
      (ZMod.isUnit_natCast_iff_not_dvd_pow (dprime hd) (by decide:0 < 2)).mpr h)
  obtain ⟨n,hn⟩:=hb
  exact ⟨n,by rw [← Nat.cast_mul,← hn,ZMod.natCast_zmod_val]⟩
theorem d_res {d:ℕ} (hd:Allowed d) (a:R d) :
    ∃ u:Fin d,(d:R d)*a=(d:R d)*u.val:=by
  have:NeZero (d^2):=⟨Qu _ (dprime hd).ne_zero⟩
  refine ⟨⟨a.val % d,Xs _ (dprime hd).pos⟩,?_⟩
  have e:((a.val % d:ℕ):R d)+d*((a.val/d:ℕ):R d)=a:=by
    rw [← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]
  change (d:R d)*a=(d:R d)*((a.val % d:ℕ):R d)
  linear_combination -(d:R d)*e+((a.val/d:ℕ):R d)*(d2zero d)
def cyc {α:Type} (x:V α):V α:=![x 1,x 2,x 0]
def project {d:ℕ} (x:V (R d)) (l:List L):V (R d) :=
  l.foldl (λ z i ↦ B i z) x
theorem pcons {d:ℕ} (x:V (R d)) (i:L) (l:List L) :
    project x (i :: l)=project (B i x) l:=rfl
theorem psmul {d:ℕ} (x:V (R d)) (a:R d) (l:List L) :
    project (a • x) l=a • project x l:=by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [pcons,pcons,← ih]
    congr 1
    rw [B,B,Asmul,smul_comm]
theorem prot {d:ℕ} (x:V (R d)) (l:List L) :
    project (cyc x) l=cyc (project x (l.map (· + 2))):=by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    have e:B i (cyc x)=cyc (B (i+2) x):=by
      funext j; fin_cases i <;> fin_cases j <;> rfl
    rw [pcons,e,ih,List.map_cons,pcons]
def Unhit {d:ℕ} (x:V (R d)):=∀ l:List L,∀ k:Fin 3,project x l k ≠ 0
theorem Unhit.zero {d:ℕ} {x:V (R d)} (h:Unhit x) (k:Fin 3):x k ≠ 0 :=
  h [] k
theorem Unhit.step {d:ℕ} {x:V (R d)} (h:Unhit x) (i:L) :
    Unhit (B i x):=fun l => h (i :: l)
theorem Unhit.word {d:ℕ} {x:V (R d)} (h:Unhit x) (l:List L) :
    Unhit (project x l):=by
  induction l generalizing x with
  | nil => exact h
  | cons i l ih => exact ih (h.step i)
theorem Unhit.rotate {d:ℕ} {x:V (R d)} (h:Unhit x):Unhit (cyc x):=by
  intro l k
  rw [prot]
  fin_cases k
  · exact h _ 1
  · exact h _ 2
  · exact h _ 0
theorem Unhit.scale {d:ℕ} {x:V (R d)} (h:Unhit x) (a:R d) (ha:IsUnit a) :
    Unhit (a • x):=by
  intro l k
  rw [psmul,Pi.smul_apply,smul_eq_mul]
  intro e
  apply h l k
  calc
    _ = (1:R d)*project x l k:=by rw [one_mul]
    _ = a⁻¹ * (a*project x l k):=by rw [← mul_assoc,QZ _ ha]
    _ = 0:=by rw [e,mul_zero]
theorem Free.unhit {d:ℕ} (hd:Allowed d) {x:V (R d)} (h:Free x):Unhit x:=by
  intro l
  induction l generalizing x with
  | nil => exact h.ne_zero hd
  | cons i l ih => exact ih (h.step hd i)
def three (t:ℕ):List L :=
  [⟨t % 8 % 6,by omega⟩,⟨(t >>> 3) % 8 % 6,by omega⟩,⟨(t >>> 6) % 8 % 6,by omega⟩]
def covers (d table:ℕ):Prop :=
  ∀ a b:Fin d,
    ∃ k:Fin 3,project ((d:R d) • ![1,(a.val:R d),(b.val:R d)])
      (three (table >>> (9*(a.val*d+b.val)))) k=0
set_option maxHeartbeats 0 in
theorem cover {d:ℕ} (hd:Allowed d):∃ t:ℕ,covers d t:=by
  rcases hd with rfl | rfl | rfl
  · refine ⟨0x148881008108a838290000022191006422180c00010000404020291108000200c000402010080101010020400010020302010080401000080102008820301801000100c080400011100a800180c02032210004020081508044080c0600029088202010000284019000603014040004410080203220040a00018140a05028080205000100205018040a050281400020280008014210c06010000400020100c84440110c8000021020885208040084220080402010080402010080402010000,?_⟩
    unfold covers
    decide +kernel
  · refine ⟨0x880c3202040a8001114820340011884082110028220816060320011008101108088002101880320008800301108008141814840102104084402a0102022180404052110c00020210006816200008040200c0802008000604010100804008100b03211000602210000203021080205219050801008140a03028080a050181404050280000040110102842000404022210c00010190602852201088828110400020210886010001482c0619100000020100604010100803020080804008040801611108203021080200018088400019088b04008140a050181404000080c0a02028140a000200506800210c0002019108601010088200602100a410210406042100586830190800022000888004210000830190400c46000884058080886840210e0a444000d0204219000281003088082220080402010080402010080402010080402010000,?_⟩
    unfold covers
    decide +kernel
  · refine ⟨0x11004204a3082c22081088c002210804105101820520200060b4202d0645213100441a110086832080c028261001000522824070301a2c840002205020a0420088052203180000010e0602811080ad02230c884329808854202904120100b108a0c00a0412006110888430190684004232400044290c044205006040b20b0000434600c11410190a28820580d004100110144306105800420208044465d54800441110030040830170c22300044001000864062b0812c30081482014110a08402190288050400880842020c86056080800c040104128221800088201911080a223040a440001008040200408030201004040201008040200c0804010100004020100801020068a4461025844141811a042000110200023240600a18480a8421a0c8680611100442a611086410000c02c4690108b0841116008302260840100000808521d018801028140a00028140605028080a05028140a05018140a0202814020502814000401a1508d22040188430080104046081018400220c044001011004020c102283420108203203088808a1805168200008868a62904060044308008421021104001110020a069000a0a8082c00042100c87016020a140b00a04040021a1482026190088002110d020421300860100b08060ba420505422181080020082e88080210c120c0190000406503480c30020d14010210d04cb2000c0281650020a0a2020882042200982c568d008040418000642023000a45048150600608080a404050c84134131000040201002040200c08040101008040201008030201004040200008040200408004141080c020004060022b4800c081101830d2181532820000404452210e16440110108822131088c30234204010222002046000c0044090058641418350841820040a05028140005018140a02028140a05028140605028080a01028140a0500010084102a08880d6110c08c00100c82c10410500830081104022031080c3200101800811008843a1905820420808028306201044021800044002214854c048218b0401911800422c55144302a148001421081644041040042610081ac389104010206001104000a088409a180c164202111800102221860181108084221901020105a10080c20a0402010610c070221011aa4222a008613019160402a01000004420308800203081209623000602213280b010203080006180d02c20080884c021106064401a1084404282104080031082004110410452230008842080c828521a2c1045620080402010080402010080402010080402010080402010080402010080402010000,?_⟩
    unfold covers
    decide +kernel
theorem no_scaled_head {d:ℕ} (hd:Allowed d) (x:V (R d)) (hx:IsUnit (x 0))
    (h:Unhit ((d:R d) • x)):False:=by
  have hs:=h.scale (x 0)⁻¹ (isUnit_iff_exists_inv.mpr ⟨x 0,QZ _ hx⟩)
  obtain ⟨a,ha⟩:=d_res hd ((x 0)⁻¹ * x 1)
  obtain ⟨b,hb⟩:=d_res hd ((x 0)⁻¹ * x 2)
  have e:(x 0)⁻¹ • ((d:R d) • x)=(d:R d) • ![1,(a.val:R d),(b.val:R d)]:=by
    rw [smul_comm]
    funext j
    fin_cases j
    · simp [QZ _ hx]
    · exact ha
    · exact hb
  rw [e] at hs
  obtain ⟨t,ht⟩:=cover hd
  obtain ⟨k,hk⟩:=ht a b
  exact hs _ k hk
theorem no_scaled {d:ℕ} (hd:Allowed d) (x:V (R d)):¬ Unhit ((d:R d) • x):=by
  intro h
  have hu:IsUnit (x 0):=by
    by_contra ne
    obtain ⟨a,ha⟩:=d_multiple hd ne
    apply h.zero 0
    rw [Pi.smul_apply,smul_eq_mul,ha,← mul_assoc,← sq,d2zero,zero_mul]
  exact no_scaled_head hd x hu h
theorem padd {d:ℕ} (x y:V (R d)) (l:List L) :
    project (x+y) l=project x l+project y l:=by
  induction l generalizing x y with
  | nil => rfl
  | cons i l ih =>
    rw [pcons,pcons,pcons,← ih]
    congr 1
    have e:A i (x+y)=A i x+A i y:=by
      funext j; fin_cases i <;> fin_cases j <;> simp [A] <;> ring
    rw [B,B,B,e,smul_add]
def shear {d:ℕ} (a:R d) (x:V (R d)):V (R d) :=
  ![x 0+a*x 1,x 1-a*x 0,x 2]
def plane (n:ℕ):List L:=(List.replicate n [4,5]).flatten
set_option maxHeartbeats 0 in
theorem columns {d:ℕ} (hd:Allowed d) :
    ∃ (b n:ℕ),b.Coprime (d^2) ∧
      project ![(1:R d),0,0] (plane n) = ![1,-((d:R d)*b),0] ∧
      project ![(0:R d),1,0] (plane n) = ![(d:R d)*b,1,0] ∧
      project ![(0:R d),0,1] (plane n) = ![0,0,1]:=by
  rcases hd with rfl | rfl | rfl
  · exact ⟨2,6,by decide +kernel⟩
  · exact ⟨14,8,by decide +kernel⟩
  · exact ⟨19,7,by decide +kernel⟩
theorem small_rotation {d:ℕ} (hd:Allowed d) :
    ∃ b:R d,IsUnit b ∧ ∀ x:V (R d),Unhit x → Unhit (shear ((d:R d)*b) x):=by
  obtain ⟨b,n,hb,h₀,h₁,h₂⟩:=columns hd
  refine ⟨b,(ZMod.isUnit_iff_coprime b (d^2)).mpr hb,λ x hx ↦ ?_⟩
  have e:project x (plane n)=shear ((d:R d)*(b:R d)) x:=by
    have ex:x=x 0 • ![(1:R d),0,0]+x 1 • ![(0:R d),1,0]+x 2 • ![(0:R d),0,1]:=by
      funext j; fin_cases j <;> simp
    calc
      _ = project (x 0 • ![(1:R d),0,0]+x 1 • ![(0:R d),1,0]+x 2 • ![(0:R d),0,1])
          (plane n):=congrArg (λ z ↦ project z (plane n)) ex
      _ = _:=by
        rw [padd,padd,psmul,psmul,psmul,h₀,h₁,h₂]
        funext j; fin_cases j <;> simp [shear] <;> ring
  rw [← e]
  exact hx.word _
theorem shear_add {d:ℕ} (a b:R d) (x:V (R d)) :
    shear ((d:R d)*a) (shear ((d:R d)*b) x)=shear ((d:R d)*(a+b)) x:=by
  funext j
  fin_cases j
  · simp [shear]; linear_combination -(a*b*x 0)*(d2zero d)
  · simp [shear]; linear_combination -(a*b*x 1)*(d2zero d)
  · rfl
theorem Unhit.shear_mul {d:ℕ} (hd:Allowed d) {x:V (R d)} (hx:Unhit x)
    (c:R d):Unhit (shear ((d:R d)*c) x):=by
  have:NeZero (d^2):=⟨Qu _ (dprime hd).ne_zero⟩
  obtain ⟨b,hb,h⟩:=small_rotation hd
  have iter (n:ℕ):Unhit (shear ((d:R d)*((n:R d)*b)) x):=by
    induction n with
    | zero =>
      have e:shear ((d:R d)*(((0:ℕ):R d)*b)) x=x:=by
        funext j; fin_cases j <;> simp [shear]
      rwa [e]
    | succ n ih =>
      have e:=h _ ih
      rw [shear_add] at e
      rw [Nat.cast_succ,add_mul,one_mul,add_comm _ b]
      exact e
  have e:=iter (c*b⁻¹).val
  rw [ZMod.natCast_zmod_val,mul_assoc c,QZ _ hb,mul_one] at e
  exact e
theorem Unhit.no_first {d:ℕ} (hd:Allowed d) {x:V (R d)} (hx:Unhit x) :
    (d:R d)*x 0 ≠ 0:=by
  intro h
  have n:¬ IsUnit (x 0):=by
    intro hu
    apply d_ne hd
    calc
      _ = (d:R d)*(x 0*(x 0)⁻¹):=by rw [Zq _ hu,mul_one]
      _ = 0:=by rw [← mul_assoc,h,zero_mul]
  obtain ⟨a,ha⟩:=d_multiple hd n
  by_cases h1:IsUnit (x 1)
  · apply (hx.shear_mul hd (-a*(x 1)⁻¹)).zero 0
    change x 0+d*(-a*(x 1)⁻¹)*x 1=0
    rw [ha,mul_assoc (d:R d) _ (x 1),mul_assoc (-a),QZ _ h1]
    ring
  by_cases h2:IsUnit (x 2)
  · apply (hx.rotate.rotate.shear_mul hd (a*(x 2)⁻¹)).zero 1
    change x 0-d*(a*(x 2)⁻¹)*x 2=0
    rw [ha,mul_assoc (d:R d) _ (x 2),mul_assoc a,QZ _ h2]
    ring
  obtain ⟨b,hb⟩:=d_multiple hd h1
  obtain ⟨c,hc⟩:=d_multiple hd h2
  apply no_scaled hd ![a,b,c]
  have e:(d:R d) • ![a,b,c]=x:=by
    funext j; fin_cases j
    · exact ha.symm
    · exact hb.symm
    · exact hc.symm
  rwa [e]
theorem no_unhit {d:ℕ} (hd:Allowed d) (x:V (R d)):¬ Unhit x:=by
  intro hx
  apply no_scaled hd x
  intro l k
  rw [psmul,Pi.smul_apply,smul_eq_mul]
  have hy:=hx.word l
  fin_cases k
  · exact hy.no_first hd
  · exact hy.rotate.no_first hd
  · exact hy.rotate.rotate.no_first hd
theorem no_safe {d:ℕ} (hd:Allowed d) (s:State d):¬ Safe s:=by
  rcases s with ⟨i,x⟩
  intro h
  have hf:Free x:=fun k => safe_turn hd k h
  exact no_unhit hd _ (hf.unhit hd)
theorem forbidden {d:ℕ} (hd:Allowed d) :
    ∃ l:List D,0 < l.length ∧ ∀ (M:ℕ) (w:Walk M),¬ Hit M d →
      ∀ n:ℕ,¬ occurrence w n l:=by
  classical
  have:NeZero (d^2):=⟨Qu _ (dprime hd).ne_zero⟩
  have go (S:Finset (State d)):∃ l:List D,0 < l.length ∧
      ∀ (M:ℕ) (w:Walk M) (n:ℕ),¬ Hit M d → state d w n∈S → ¬ occurrence w n l:=by
    induction S using Finset.induction_on with
    | empty => exact ⟨[0],by decide,by simp⟩
    | @insert s S _ ih =>
      obtain ⟨l,hl,ih⟩:=ih
      obtain ⟨r,hr⟩:=not_forall.mp (no_safe hd (l.foldl update s))
      refine ⟨l ++ r,by simp; omega,?_⟩
      intro M w n hM hs h
      obtain ⟨h₁,h₂⟩:=occ_append n l r h
      rcases Finset.mem_insert.mp hs with he | hs
      · exact hr ⟨M,w,n+l.length,hM,by rw [state_fold hd _ _ _ h₁,he],h₂⟩
      · exact ih M w n hM hs h₁
  obtain ⟨l,hl,h⟩:=go Finset.univ
  exact ⟨l,hl,λ M w hM n ↦ h M w n hM (Finset.mem_univ _)⟩
abbrev Code (l:List D) (r:ℕ) :=
  L × (Fin (2*r) → {f:Fin l.length → D // f ≠ l.get})
theorem code_card (l:List D) (r:ℕ) :
    Fintype.card (Code l r)=6*(5^l.length-1)^(2*r):=by
  classical
  have e:Fintype.card {f:Fin l.length → D // f ≠ l.get}=5^l.length-1:=by
    rw [Fintype.card_subtype_compl (λ f ↦ f=l.get),Fintype.card_subtype_eq]
    simp [D]
  rw [Fintype.card_prod,Fintype.card_fun,e]
  simp [L]
noncomputable def code {l:List D} (r:ℕ) {M:ℕ} (w:Walk M)
    (h:∀ n:ℕ,¬ occurrence w n l):Code l r :=
  (w.letter 0,λ j ↦ ⟨λ i ↦ digit w (j.val*l.length+i.val),by
    intro e
    exact h (j.val*l.length) λ i ↦ congrFun e i⟩)
theorem same_letter {l:List D} (hl:0 < l.length) {r M:ℕ} {u v:Walk M}
    {hu:∀ n,¬ occurrence u n l} {hv:∀ n,¬ occurrence v n l}
    (e:code r u hu=code r v hv) (n:ℕ) (hn:n ≤ 2*(r*l.length)) :
    u.letter n=v.letter n:=by
  induction n with
  | zero => exact congrArg Prod.fst e
  | succ n ih =>
    have q6:n < 2*r*l.length:=by rw [mul_assoc]; omega
    let j:Fin (2*r):=⟨n/l.length,(Nat.div_lt_iff_lt_mul hl).mpr q6⟩
    let i:Fin l.length:=⟨n%l.length,Xs _ hl⟩
    have he:digit u (j.val*l.length+i.val)=digit v (j.val*l.length+i.val) :=
      congrArg (λ c:Code l r ↦ (c.2 j).val i) e
    have jt:j.val*l.length+i.val=n:=by
      dsimp [i,j]
      rw [Nat.mul_comm,Q5]
    rw [jt] at he
    rw [←digit_spec u n,←digit_spec v n,he,ih (by omega)]
theorem encoding {d:ℕ} (hd:Allowed d) :
    ∃ l : List D,0 < l.length ∧ ∀ (M:ℕ),Split M → ¬ Hit M d → ∀ r:ℕ,
      ∃ f:{x:V ℤ // N x=(M:ℤ)} → Code l r,∀ x y,f x=f y →
        (5:ℤ)^(2*(r*l.length))∣(M:ℤ)^2-dot x.val y.val^2:=by
  obtain ⟨l,hl,h⟩:=forbidden hd
  refine ⟨l,hl,?_⟩
  intro M hs hm r
  choose w hw using λ x:{x:V ℤ // N x=(M:ℤ)} ↦
    centered hs x.property (r*l.length)
  refine ⟨λ x ↦ code r (w x) (h M (w x) hm),?_⟩
  intro x y he
  have a3:=collide (s:=r*l.length) hs (w x) (w y) λ n hn ↦
    same_letter hl he n hn.le
  rwa [hw x,hw y] at a3
theorem gcd_mul {n a b:ℤ} (h:n∣a*b):n∣(Int.gcd n a:ℤ)*b:=by
  rw [Z5]
  have e:(n*Int.gcdA n a+a*Int.gcdB n a)*b =
      n*(Int.gcdA n a*b)+(a*b)*Int.gcdB n a:=by ring
  rw [e]
  exact dvd_add (dvd_mul_right ..) (Qq h _)
theorem sqfree_cancel {n M r z:ℤ} (hn:n ≠ 0) (hm:Squarefree M)
    (hr:n∣r^2+M) (h₁:n∣z*r) (h₂:n∣z*z):n∣z:=by
  let g:=Int.gcd n z
  have hg:(g:ℤ)∣n:=QI ..
  obtain ⟨u,hu⟩:=hg
  have rem' (b:ℤ) (h:n∣z*b):u∣b:=by
    have he:(g:ℤ) ≠ 0:=Xk (hu ▸ hn)
    have hh:n∣(g:ℤ)*b:=gcd_mul h
    rw [hu] at hh
    exact (mul_dvd_mul_iff_left he).mp hh
  have iq:=rem' _ h₁
  have huz:=rem' _ h₂
  have hug:u∣(g:ℤ):=by
    dsimp [g]
    rw [Z5]
    have hd:u∣n:=⟨g,by rw [hu,mul_comm]⟩
    exact dvd_add (Qq hd _) (Qq huz _)
  have ar:u*u∣n:=by rw [hu]; exact mul_dvd_mul hug (dvd_refl _)
  have hum:u*u∣M:=by
    have hh:=dvd_sub (dvd_trans ar hr) (mul_dvd_mul iq iq)
    simpa [sq] using hh
  have e:=hm u hum
  have hz:(g:ℤ)∣z:=Za ..
  rw [hu]
  exact dvd_trans (show (g:ℤ)*u∣(g:ℤ) by simpa using mul_dvd_mul (dvd_refl (g:ℤ)) (e.dvd:u∣(1:ℤ))) hz
theorem root_gcd {n M r s b:ℤ} (hn:n ≠ 0) (hm:Squarefree M)
    (hr:n∣r^2+M) (hs:n∣s^2+M) (hb:n∣b^2+M)
    (he:Int.gcd n (r-b)=Int.gcd n (s-b)):n∣2*(r-s):=by
  let g:=Int.gcd n (r-b)
  have gr:n∣(g:ℤ)*(r+b):=by
    apply gcd_mul
    rw [show (r-b)*(r+b)=(r^2+M)-(b^2+M) by ring]
    exact dvd_sub hr hb
  have gs:n∣(g:ℤ)*(s+b):=by
    unfold g
    rw [he]
    apply gcd_mul
    rw [show (s-b)*(s+b)=(s^2+M)-(b^2+M) by ring]
    exact dvd_sub hs hb
  have gd:(g:ℤ)∣r-s:=by
    have h:(g:ℤ)∣s-b:=by unfold g; rw [he]; exact Za ..
    simpa using dvd_sub (show (g:ℤ)∣r-b from Za ..) h
  have hsq:n∣(r-s)^2:=by
    have h:n∣(g:ℤ)*(r-s):=by rw [mul_sub]; simpa [mul_add] using dvd_sub gr gs
    apply dvd_trans h
    exact by rw [sq]; exact mul_dvd_mul gd (dvd_refl _)
  apply sqfree_cancel hn hm hr
  · rw [show 2*(r-s)*r=((r^2+M)-(s^2+M))+(r-s)^2 by ring]
    exact dvd_add (dvd_sub hr hs) hsq
  · rw [show 2*(r-s)*(2*(r-s))=4*(r-s)^2 by ring]
    exact Qj hsq _
open scoped Classical in
noncomputable def rootRef (M n:ℕ):ℤ :=
  if h:∃ r:ℤ,(n:ℤ)∣r^2+(M:ℤ) then h.choose else 0
def half (n:ℕ) (r:ℤ):Bool:=decide (2*r < (n:ℤ))
noncomputable def rtag (M n:ℕ) (r:ℤ):ℕ × Bool :=
  (Int.gcd n (r-rootRef M n),half n r)
theorem rtag_dvd (M n:ℕ) (r:ℤ):(rtag M n r).1∣n :=
  Int.natCast_dvd_natCast.mp (QI ..)
theorem rtag_inj {M n:ℕ} {r s:ℤ} (hm:Squarefree M) (hn:0 < n)
    (hr:(n:ℤ)∣r^2+(M:ℤ)) (hs:(n:ℤ)∣s^2+(M:ℤ))
    (q2:0 ≤ r) (hrn:r < (n:ℤ)) (ru:0 ≤ s) (hsn:s < (n:ℤ))
    (he:rtag M n r=rtag M n s):r=s:=by
  have wu:(n:ℤ)∣rootRef M n^2+(M:ℤ):=by
    have h:∃ u:ℤ,(n:ℤ)∣u^2+(M:ℤ):=⟨r,hr⟩
    rw [rootRef,Xw h]
    exact h.choose_spec
  have hd:=root_gcd (by positivity:(n:ℤ) ≠ 0) (Int.squarefree_natCast.mpr hm)
    hr hs wu (congrArg Prod.fst he)
  have ht:half n r=half n s:=congrArg Prod.snd he
  simp only [half,WD] at ht
  have ha:|2*(r-s)| < |(n:ℤ)|:=by rw [QD (Int.natCast_nonneg n),abs_lt]; omega
  have e:=Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega
abbrev Z:=V ℤ
theorem content (z:Z):∃ (h:ℕ) (l:Z),dot l z=(h:ℤ) ∧ ∀ i,(h:ℤ)∣z i:=by
  let a:=Int.gcd (z 0) (z 1)
  let h:=Int.gcd (a:ℤ) (z 2)
  let b:=Int.gcdA (a:ℤ) (z 2)
  refine ⟨h,![b*Int.gcdA (z 0) (z 1),b*Int.gcdB (z 0) (z 1),
    Int.gcdB (a:ℤ) (z 2)],?_,?_⟩
  · have e:(a:ℤ)=z 0*Int.gcdA (z 0) (z 1)+z 1*Int.gcdB (z 0) (z 1) :=
      Z5 _ _
    simp [dot,h,b]
    rw [Z5 (a:ℤ) (z 2)]
    linear_combination -(Int.gcdA (a:ℤ) (z 2))*e
  · have ha:(h:ℤ)∣(a:ℤ):=QI ..
    intro i
    fin_cases i
    · exact dvd_trans ha (QI ..)
    · exact dvd_trans ha (Za ..)
    · exact Za ..
theorem primitive {D:ℕ} (hD:0 < D) {z:Z} (hz:N z=(D:ℤ)) :
    ∃ (h n:ℕ) (w l:Z),0 < h∧0 < n∧D=h^2*n ∧
      z=(h:ℤ) • w∧N w=(n:ℤ)∧dot l w=1:=by
  obtain ⟨h,l,hl,hd⟩:=content z
  choose w hw using hd
  have he:z=(h:ℤ) • w:=funext hw
  rw [he,N_smul] at hz
  have hh:h ≠ 0:=by rintro rfl; norm_num at hz; omega
  have a8:h^2∣D:=by
    have e:(h:ℤ)^2∣(D:ℤ):=⟨N w,hz.symm⟩
    exact_mod_cast e
  obtain ⟨n,hn⟩:=a8
  have t0:n ≠ 0:=by rintro rfl; simp at hn; omega
  refine ⟨h,n,w,l,Qe hh,Qe t0,hn,he,?_,?_⟩
  · rw [hn,Nat.cast_mul,Nat.cast_pow] at hz
    exact mul_left_cancel₀ (by positivity) hz
  · rw [he,dot_smul] at hl
    exact mul_left_cancel₀ (by positivity:(h:ℤ) ≠ 0) (by simpa using hl :
      (h:ℤ)*dot l w=(h:ℤ)*1)
theorem scalar_witness {x w l:Z} {M n:ℕ} (hx:N x=(M:ℤ)) (hw:N w=(n:ℤ))
    (ho:dot x w=0) (hl:dot l w=1) (hn:0 < n) :
    ∃ (r:ℤ) (v:Z),0 ≤ r∧r < (n:ℤ)∧(n:ℤ)∣r^2+(M:ℤ) ∧
      -(cr x w)=r • w+(n:ℤ) • v:=by
  let c:=dot l (-(cr x w))
  have e:-(cr x w)=c • w+(n:ℤ) • cr l x:=by
    have h:cr w (-(cr x w)) = -(n:ℤ) • x:=by
      have h':=cr_cr w x w
      rw [dot_symm w x,ho,zero_smul,sub_zero,show dot w w=(n:ℤ) from hw] at h'
      rw [← neg_one_smul ℤ (cr x w),cr_smul,h',smul_smul,neg_one_mul]
    have h':=cr_cr l w (-(cr x w))
    rw [h,cr_smul,hl,one_smul] at h'
    unfold c
    rw [neg_smul] at h'
    exact (eq_add_of_sub_eq' (show -(cr x w)-dot l (-(cr x w)) • w =
      (n:ℤ) • cr l x by linear_combination h'))
  let r:=c % (n:ℤ)
  let v:=cr l x+(c/(n:ℤ)) • w
  have ev:-(cr x w)=r • w+(n:ℤ) • v:=by
    rw [e]
    unfold v r
    rw [smul_add,smul_smul,add_left_comm _ ((n:ℤ) • cr l x),← add_smul,Wf]
    exact add_comm _ _
  have q6:(0:ℤ) < n:=by exact_mod_cast hn
  refine ⟨r,v,XB _ q6.ne',Xv _ q6,?_,ev⟩
  have e2:cr x (-(cr x w))=(M:ℤ) • w:=by
    rw [← neg_one_smul ℤ (cr x w),cr_smul,cr_cr,ho,zero_smul,
      show dot x x=(M:ℤ) from hx,zero_sub,neg_one_smul,neg_neg]
  have e3:cr x (r • w+(n:ℤ) • v)=r • cr x w+(n:ℤ) • cr x v:=by
    funext i; fin_cases i <;> simp [cr] <;> ring
  rw [ev,e3,show cr x w = -(r • w+(n:ℤ) • v) from neg_eq_iff_eq_neg.mp ev] at e2
  have a91 (u v:Z):dot l (u+v)=dot l u+dot l v:=by
    simp [dot]; ring
  have k8 (u:Z):dot l (-u) = -dot l u:=by simp [dot]; ring
  have e4:=congrArg (dot l) e2
  simp only [a91,k8,dot_smul,hl,mul_one] at e4
  exact ⟨dot l (cr x v)-r*dot l v,by linear_combination -e4⟩
structure Frame (M:ℕ) (t:ℤ) where
  x:Z
  y:Z
  hx:N x=(M:ℤ)
  hy:N y=(M:ℤ)
  hxy:dot x y=t
namespace Frame
variable {M D:ℕ} {t:ℤ}
def z (p:Frame M t):Z:=cr p.x p.y
def u (p:Frame M t):Z:=(M:ℤ) • p.y-t • p.x
def a (p:Frame M t):Z:=(M:ℤ) • p.x-t • p.y
theorem norm_z (p:Frame M t) (e:(M:ℤ)^2-t^2=(D:ℤ)):N p.z=(D:ℤ):=by
  rw [z,lagrange,p.hx,p.hy,p.hxy,← sq,e]
theorem formula (p:Frame M t):-(cr p.x p.z)=p.u:=by
  rw [z,cr_cr,show dot p.x p.x=(M:ℤ) from p.hx,p.hxy,neg_sub,u]
structure Data (p:Frame M t) (D:ℕ) where
  h:ℕ
  n:ℕ
  w:Z
  v:Z
  r:ℤ
  hh:0 < h
  hn:0 < n
  hD:D=h^2*n
  hz:p.z=(h:ℤ) • w
  hu:p.u=(h:ℤ) • (r • w+(n:ℤ) • v)
  h0:0 ≤ r
  hr:r < (n:ℤ)
  hsq:(n:ℤ)∣r^2+(M:ℤ)
theorem data (p:Frame M t) (hd:0 < D) (e:(M:ℤ)^2-t^2=(D:ℤ)) :
    Nonempty (Data p D):=by
  obtain ⟨h,n,w,l,hh,hn,hD,hz,hw,hl⟩:=primitive hd (p.norm_z e)
  have ho:dot p.x w=0:=by
    have he:dot p.x p.z=0:=dot_cr_left ..
    rw [hz,dot_smul] at he
    exact (mul_eq_zero.mp he).resolve_left (by positivity)
  obtain ⟨r,v,h0,hr,hsq,hu⟩:=scalar_witness p.hx hw ho hl hn
  refine ⟨⟨h,n,w,v,r,hh,hn,hD,hz,?_,h0,hr,hsq⟩⟩
  rw [← p.formula,hz,cr_smul,← smul_neg,hu]
abbrev Tag (D:ℕ):=D.divisors × D.divisors × Bool
theorem tag_card (D:ℕ):Fintype.card (Tag D)=2*D.divisors.card^2:=by
  simp [Tag]; ring
noncomputable def Data.mark {p:Frame M t} (s:Data p D):Tag D :=
  (⟨s.h,Qi.mpr ⟨dvd_trans (Qq (QY s.h (by decide:2 ≠ 0)) _) (dvd_of_eq s.hD.symm),
    by rw [s.hD]; exact mul_ne_zero (Qu _ s.hh.ne') s.hn.ne'⟩⟩,
   ⟨(rtag M s.n s.r).1,Qi.mpr
    ⟨dvd_trans (rtag_dvd ..) (dvd_trans (dvd_mul_left ..) (dvd_of_eq s.hD.symm)),
      by rw [s.hD]; exact mul_ne_zero (Qu _ s.hh.ne') s.hn.ne'⟩⟩,
   (rtag M s.n s.r).2)
theorem mark_eq (hm:Squarefree M) {p q:Frame M t} {s:Data p D} {s':Data q D}
    (he:s.mark=s'.mark):s.h=s'.h∧s.n=s'.n∧s.r=s'.r:=by
  have hh:s.h=s'.h:=congrArg (λ c:Tag D ↦ c.1.val) he
  have hn:s.n=s'.n:=by
    have e:=s.hD.symm.trans s'.hD
    rw [← hh] at e
    exact mul_left_cancel₀ (Qu _ s.hh.ne') e
  have hg:rtag M s.n s.r=rtag M s'.n s'.r:=congrArg
    (λ c:Tag D ↦ (c.2.1.val,c.2.2)) he
  rw [← hn] at hg
  exact ⟨hh,hn,rtag_inj hm s.hn s.hsq (by rw [hn]; exact s'.hsq)
    s.h0 s.hr s'.h0 (by rw [hn];exact s'.hr) hg⟩
theorem matching (hm:Squarefree M) {p q:Frame M t} {s:Data p D} {s':Data q D}
    (he:s.mark=s'.mark) (i j:Fin 3) :
    (D:ℤ)∣(M:ℤ)*q.z i*p.z j+q.u i*p.u j:=by
  obtain ⟨hh,hn,hr⟩:=mark_eq hm he
  obtain ⟨k,hk⟩:=s.hsq
  rw [s.hD,s.hz,s'.hz,s.hu,s'.hu,←hh,←hn,←hr]
  push_cast
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  refine ⟨k*s'.w i*s.w j+s.r*(s'.w i*s.v j+s'.v i*s.w j) +
    (s.n:ℤ)*s'.v i*s.v j,?_⟩
  linear_combination (s.h:ℤ)^2*s'.w i*s.w j*hk
end Frame
theorem dot_add (x y z:Z):dot x (y+z)=dot x y+dot x z:=by simp [dot]; ring
theorem dot_add_left (x y z:Z):dot (x+y) z=dot x z+dot y z:=by simp [dot]; ring
theorem frame_identity {K:Type} [CommRing K] (x y:V K) (i j:Fin 3) :
    (N y*x i-dot x y*y i)*x j+(N x*y i-dot x y*x i)*y j +
      cr x y i*cr x y j=if i=j then N x*N y-dot x y^2 else 0:=by
  fin_cases i <;> fin_cases j <;> norm_num [N,dot,cr] <;> ring!
structure Orth (g:ℕ) where
  row:Fin 3 → Z
  ortho:∀ i j:Fin 3,dot (row i) (row j)=if i=j then (g:ℤ)^2 else 0
namespace Frame
variable {M D:ℕ} {t:ℤ}
def E (p q:Frame M t) (i:Fin 3):Z :=
  q.a i • p.x+q.u i • p.y+q.z i • p.z
theorem multX (p q:Frame M t) (i:Fin 3) (e:(M:ℤ)^2-t^2=(D:ℤ)) :
    dot (E p q i) p.x=(D:ℤ)*q.x i:=by
  rw [E,dot_add_left,dot_add_left,dot_smul_left,dot_smul_left,dot_smul_left,
    show dot p.x p.x=(M:ℤ) from p.hx,dot_symm p.y p.x,p.hxy,
    dot_symm p.z p.x,show dot p.x p.z=0 from dot_cr_left ..,←e]
  simp only [a,u,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring
theorem multY (p q:Frame M t) (i:Fin 3) (e:(M:ℤ)^2-t^2=(D:ℤ)) :
    dot (E p q i) p.y=(D:ℤ)*q.y i:=by
  rw [E,dot_add_left,dot_add_left,dot_smul_left,dot_smul_left,dot_smul_left,
    show dot p.y p.y=(M:ℤ) from p.hy,p.hxy,dot_symm p.z p.y,
    show dot p.y p.z=0 from dot_cr_right ..,←e]
  simp only [a,u,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring
theorem multZ (p q:Frame M t) (i:Fin 3) (e:(M:ℤ)^2-t^2=(D:ℤ)) :
    dot (E p q i) p.z=(D:ℤ)*q.z i:=by
  rw [E,dot_add_left,dot_add_left,dot_smul_left,dot_smul_left,dot_smul_left,
    show dot p.x p.z=0 from dot_cr_left ..,show dot p.y p.z=0 from dot_cr_right ..,
    show dot p.z p.z=(D:ℤ) from p.norm_z e]
  ring
theorem gram_E (p q:Frame M t) (i j:Fin 3) (e:(M:ℤ)^2-t^2=(D:ℤ)) :
    dot (E p q i) (E p q j)=if i=j then (D:ℤ)^2 else 0:=by
  have hf:=frame_identity q.x q.y j i
  rw [q.hx,q.hy,q.hxy,← sq,e] at hf
  rw [show E p q j=q.a j • p.x+q.u j • p.y+q.z j • p.z from rfl,
    dot_add,dot_add,dot_smul,dot_smul,dot_smul,multX p q i e,multY p q i e,multZ p q i e]
  simp only [a,u,z,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  by_cases h:i=j
  · rw [Zz h.symm] at hf
    rw [Zz h]
    linear_combination (D:ℤ)*hf
  · rw [QM (Ne.symm h)] at hf
    rw [QM h]
    linear_combination (D:ℤ)*hf
theorem dvd_E (hm:Squarefree M) (e:(M:ℤ)^2-t^2=(D:ℤ))
    {p q:Frame M t} {s:Data p D} {s':Data q D}
    (he:s.mark=s'.mark) (i j:Fin 3) :
    (D:ℤ)∣(Int.gcd (M:ℤ) t:ℤ)*E p q i j:=by
  have h:(D:ℤ)∣(M:ℤ)*E p q i j:=by
    have k:(M:ℤ)*E p q i j=(D:ℤ)*(q.x i*p.x j) +
        ((M:ℤ)*q.z i*p.z j+q.u i*p.u j):=by
      rw [←e]
      simp only [E,a,u,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [k]
    exact dvd_add (dvd_mul_right ..) (matching hm he i j)
  let a:=(Int.gcd D M:ℤ)
  have ha:a∣(D:ℤ):=QI ..
  have hb:a∣(M:ℤ):=Za ..
  have hc:a∣t:=by
    apply ((Int.squarefree_natCast.mpr hm).squarefree_of_dvd hb).isRadical 2
    rw [show t^2=(M:ℤ)^2-D by linarith]
    exact dvd_sub (XD hb (by decide)) ha
  have hg:a∣(Int.gcd (M:ℤ) t:ℤ):=by
    rw [Z5]
    exact dvd_add (Qq hb _) (Qq hc _)
  exact dvd_trans (gcd_mul h) (mul_dvd_mul hg (dvd_refl _))
theorem transport (hm:Squarefree M) (hD:0 < D) (e:(M:ℤ)^2-t^2=(D:ℤ))
    {p q:Frame M t} {s:Data p D} {s':Data q D}
    (he:s.mark=s'.mark) :
    let g:=Int.gcd (M:ℤ) t
    ∃ R:Orth g,∀ i,dot (R.row i) p.x=(g:ℤ)*q.x i∧dot (R.row i) p.y=(g:ℤ)*q.y i:=by
  intro g
  choose r hr using dvd_E hm e he
  have a0 (i:Fin 3):(D:ℤ) • r i=(g:ℤ) • E p q i:=funext λ j ↦ (hr i j).symm
  have h0:(D:ℤ) ≠ 0:=by positivity
  have gram (i j:Fin 3):dot (r i) (r j)=if i=j then (g:ℤ)^2 else 0:=by
    have hh:=congrArg₂ dot (a0 i) (a0 j)
    simp only [dot_smul_left,dot_smul,gram_E p q i j e] at hh
    apply mul_left_cancel₀ (Qu 2 h0)
    by_cases bz:i=j <;> simp only [bz,if_true,if_false] at hh ⊢ <;> linear_combination hh
  refine ⟨⟨r,gram⟩,λ i ↦ ?_⟩
  have hx:=congrArg (λ z ↦ dot z p.x) (a0 i)
  have hy:=congrArg (λ z ↦ dot z p.y) (a0 i)
  simp only [dot_smul_left,multX p q i e,multY p q i e] at hx hy
  exact ⟨mul_left_cancel₀ h0 (by change (D:ℤ)*dot (r i) p.x = _;linear_combination hx),
    mul_left_cancel₀ h0 (by change (D:ℤ)*dot (r i) p.y = _;linear_combination hy)⟩
end Frame
section Field
variable {K:Type} [Field K]
theorem isotropic_line {x y:V K} (hx:N x=0) (hy:N y=0) (hxy:dot x y=0)
    (j:Fin 3) (hj:x j=1):∃ a:K,y=a • x:=by
  have e:cr x y=0:=by
    funext i
    have h:=frame_identity x y i i
    simp only [hx,hy,hxy,zero_mul,sub_zero,zero_add,if_true,zero_pow (by decide:2 ≠ 0)] at h
    exact (mul_eq_zero.mp h).elim id id
  let b:V K:=fun i => if i=j then 1 else 0
  have hb:dot b x=1:=by
    unfold b; fin_cases j <;> simp [dot] <;> exact hj
  have h:=cr_cr b x y
  rw [e,hb,one_smul,show cr b 0=0 by funext i;fin_cases i <;> simp [cr]] at h
  exact ⟨dot b y,(X6.mp h.symm).symm⟩
theorem Ncyc (x:V K) (j:Fin 3) :
    N x=x j^2+x (j+1)^2+x (j+2)^2:=by
  fin_cases j <;> norm_num [N,dot] <;> ring!
end Field
abbrev Chart (p:ℕ):={u:Fin 3 × V (ZMod p) // u.2 u.1=1∧N u.2=0}
abbrev Label (p:ℕ):=Option (Fin 3 × Fin p × Bool)
def flag {p:ℕ} (r:ZMod p):Bool:=decide (r.val ≤ (-r).val)
def chartKey {p:ℕ} [NeZero p] (c:Chart p):Fin 3 × Fin p × Bool :=
  let j:=c.val.1
  let x:=c.val.2
  (j,⟨(x (j+1)).val,(x (j+1)).val_lt⟩,flag (x (j+2)))
theorem chartKey_inj {p:ℕ} [Fact p.Prime]:Function.Injective (chartKey (p:=p)):=by
  rintro ⟨⟨j,x⟩,hx,p3⟩ ⟨⟨k,y⟩,hy,il⟩ h
  have ej:j=k:=congrArg Prod.fst h
  subst k
  change x j=1 at hx
  change y j=1 at hy
  change N x=0 at p3
  change N y=0 at il
  have e₁:x (j+1)=y (j+1):=W2 p
    (congrArg (λ c:Fin 3 × Fin p × Bool ↦ c.2.1.val) h)
  have ef:flag (x (j+2))=flag (y (j+2)):=congrArg (λ c ↦ c.2.2) h
  have he:x (j+2)^2=y (j+2)^2:=by
    rw [Ncyc x j,hx,e₁] at p3
    rw [Ncyc y j,hy] at il
    exact add_left_cancel (p3.trans il.symm)
  have e₂:x (j+2)=y (j+2):=by
    rcases QV.mp he with e | e
    · exact e
    rw [e] at ef ⊢
    simp only [flag,neg_neg,WD] at ef
    apply W2 p
    omega
  apply Subtype.ext
  refine Prod.ext (by rfl) ?_
  change x=y
  funext i
  rcases (by decide:∀ i j:Fin 3,i=j∨i=j+1∨i=j+2) i j with rfl | rfl | rfl
  · exact hx.trans hy.symm
  · exact e₁
  · exact e₂
def chartVec {p:ℕ} (o:Option (Chart p)):V (ZMod p) :=
  match o with
  | none => 0
  | some c => c.val.2
def label {p:ℕ} [NeZero p] (o:Option (Chart p)):Label p :=
  o.map chartKey
theorem label_inj {p:ℕ} [Fact p.Prime]:Function.Injective (label (p:=p)):=by
  intro u v h
  cases u <;> cases v <;> simp [label] at h ⊢
  exact chartKey_inj h
namespace Orth
variable {g p:ℕ} [Fact p.Prime]
def Fits (r:Orth g) (u:V (ZMod p)):Prop :=
  ∃ A:Z,red p A=u∧(p:ℤ)^2∣N A ∧
    (∀ i,(p:ℤ)^2∣dot A (r.row i)) ∧
    ∀ i,∃ c:ℤ,red p (r.row i)=(c:ZMod p) • u
omit [Fact p.Prime] in
theorem row_dvd (r:Orth g) (hp:p∣g) (i j:Fin 3) :
    (p:ℤ)^2∣dot (r.row i) (r.row j):=by
  rw [r.ortho]
  split
  · exact Q2 (Int.natCast_dvd_natCast.mpr hp) 2
  · exact dvd_zero _
theorem exists_chart (r:Orth g) (hp:p∣g) :
    ∃ o:Option (Chart p),r.Fits (chartVec o):=by
  have e (i j:Fin 3):dot (red p (r.row i)) (red p (r.row j))=0:=by
    rw [red_dot,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact dvd_trans (QY _ (by decide:2 ≠ 0)) (r.row_dvd hp i j)
  by_cases hz:∀ i,red p (r.row i)=0
  · exact ⟨none,0,by funext i;simp [red,chartVec],by simp [N,dot],
      λ i ↦ by simp [dot],λ i ↦ ⟨0,by simp [hz i]⟩⟩
  push Not at hz
  obtain ⟨i,hi⟩:=hz
  obtain ⟨j,hj⟩:=Function.ne_iff.mp hi
  change red p (r.row i) j ≠ 0 at hj
  let a:=(red p (r.row i) j)⁻¹
  let u:=a • red p (r.row i)
  have hu:u j=1:=inv_mul_cancel₀ hj
  have hn:N u=0:=by unfold u; rw [N_smul,show N (red p (r.row i))=0 from e i i,mul_zero]
  refine ⟨some ⟨(j,u),hu,hn⟩,(a.val:ℤ) • r.row i,?_,?_,?_,?_⟩
  · rw [red_smul,Int.cast_natCast,ZMod.natCast_zmod_val]
    rfl
  · rw [N_smul]
    exact Qj (r.row_dvd hp i i) _
  · intro k
    rw [dot_smul_left]
    exact Qj (r.row_dvd hp i k) _
  · intro k
    have hk:N (red p (r.row k))=0:=e k k
    have he:dot u (red p (r.row k))=0:=by unfold u;rw [dot_smul_left,e,mul_zero]
    obtain ⟨c,hc⟩:=isotropic_line hn hk he j hu
    exact ⟨c.val,by rw [Int.cast_natCast,ZMod.natCast_zmod_val]; exact hc⟩
end Orth
theorem dot_dvd {p:ℕ} {x y:Z} (hx:red p x=0) (hy:red p y=0) :
    (p:ℤ)^2∣dot x y:=by
  obtain ⟨a,rfl⟩:=(red_zero _ _).mp hx
  obtain ⟨b,rfl⟩:=(red_zero _ _).mp hy
  rw [dot_smul_left,dot_smul,← mul_assoc,← sq]
  exact dvd_mul_right ..
theorem red_sub (p:ℕ) (x y:Z):red p (x-y)=red p x-red p y:=by
  funext i; simp [red]
theorem pair_base {p:ℕ} (x y a:Z) {c d:ℤ}
    (hx:red p x=(c:ZMod p) • red p a) (hy:red p y=(d:ZMod p) • red p a)
    (pv:(p:ℤ)^2∣N a) (pu:(p:ℤ)^2∣dot a x) :
    (p:ℤ)^2∣dot x y-c*dot a y:=by
  have he:red p (x-c • a)=0:=by rw [red_sub,red_smul,hx,sub_self]
  have hf:red p (y-d • a)=0:=by rw [red_sub,red_smul,hy,sub_self]
  have h:dot x y-c*dot a y=dot (x-c • a) (y-d • a) +
      d*(dot a x-c*N a):=by
    simp [dot,N]; ring
  rw [h]
  exact dvd_add (dot_dvd he hf)
    (Qj (dvd_sub pu (Qj pv _)) _)
namespace Orth
theorem fits_pair {g p:ℕ} [Fact p.Prime] {r s:Orth g} {u:V (ZMod p)}
    (hr:r.Fits u) (hs:s.Fits u) (i j:Fin 3) :
    (p:ℤ)^2∣2*dot (r.row i) (s.row j):=by
  obtain ⟨a,ha,pv,pu,h₁⟩:=hr
  obtain ⟨b,hb,hbb,kf,h₂⟩:=hs
  obtain ⟨c,hc⟩:=h₁ i
  obtain ⟨d,hd⟩:=h₂ j
  have he:red p (a-b)=0:=by rw [red_sub,ha,hb,sub_self]
  have a5:(p:ℤ)^2∣2*dot a b:=by
    rw [show 2*dot a b=(N a+N b)-dot (a-b) (a-b) by simp [dot,N];ring]
    exact dvd_sub (dvd_add pv hbb) (dot_dvd he he)
  have h₃:=pair_base (p:=p) (c:=c) (d:=d) (r.row i) (s.row j) a
    (by rw [ha,hc]) (by rw [ha,hd]) pv (pu i)
  have h₄:=pair_base (p:=p) (c:=d) (d:=1) (s.row j) a b
    (by rw [hb,hd]) (by rw [ha,hb,Int.cast_one,one_smul]) hbb (kf j)
  rw [dot_symm (s.row j) a,dot_symm b a] at h₄
  rw [show 2*dot (r.row i) (s.row j) =
    2*(dot (r.row i) (s.row j)-c*dot a (s.row j)) +
    2*c*(dot a (s.row j)-d*dot a b)+c*d*(2*dot a b) by ring]
  exact dvd_add (dvd_add (Qj h₃ _) (Qj h₄ _))
    (Qj a5 _)
abbrev Mark (g:ℕ):=(p:g.primeFactors) → Label p.val
noncomputable def chart {g:ℕ} (r:Orth g) (p:g.primeFactors):Option (Chart p.val) :=
  have:Fact p.val.Prime:=⟨Nat.prime_of_mem_primeFactors p.property⟩
  (r.exists_chart (Nat.dvd_of_mem_primeFactors p.property)).choose
noncomputable def mark {g:ℕ} (r:Orth g):Mark g:=fun p =>
  have:NeZero p.val:=⟨(Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  label (r.chart p)
theorem mark_equal {g:ℕ} (hg:Squarefree g) {r s:Orth g}
    (e:r.mark=s.mark) (i j:Fin 3):(g:ℤ)^2∣2*dot (r.row i) (s.row j):=by
  have h (p:ℕ) (hp:p∈g.primeFactors):(p:ℤ)^2∣2*dot (r.row i) (s.row j):=by
    have:Fact p.Prime:=⟨Nat.prime_of_mem_primeFactors hp⟩
    let k:g.primeFactors:=⟨p,hp⟩
    have he:r.chart k=s.chart k:=label_inj (congrFun e k)
    have hr:r.Fits (chartVec (r.chart k)) :=
      (r.exists_chart (Nat.dvd_of_mem_primeFactors hp)).choose_spec
    have hs:s.Fits (chartVec (s.chart k)) :=
      (s.exists_chart (Nat.dvd_of_mem_primeFactors hp)).choose_spec
    rw [he] at hr
    exact fits_pair hr hs i j
  have he:g = ∏ p∈g.primeFactors,p:=(Nat.prod_primeFactors_of_squarefree hg).symm
  conv_lhs => rw [he,Nat.cast_prod,← Finset.prod_pow]
  apply Finset.prod_dvd_of_coprime
  · intro a ha b hb a5
    have hc:=(Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
      (Nat.prime_of_mem_primeFactors hb)).mpr a5
    have a1:IsCoprime (a:ℤ) (b:ℤ):=by rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_natCast_natCast];exact hc.gcd_eq_one
    exact a1.pow
  · exact h
theorem mark_card {g:ℕ} (hg:Squarefree g) :
    Fintype.card (Mark g) ≤ 7^g.primeFactors.card*g:=by
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ p:g.primeFactors,7*p.val:=by
      apply Finset.prod_le_prod'
      intro p _
      simp [Label]
      have hp:=(Nat.prime_of_mem_primeFactors p.property).pos
      omega
    _ = _:=by
      rw [WK,Finset.prod_const,Finset.card_univ,Fintype.card_coe,
        Finset.prod_coe_sort g.primeFactors (λ x:ℕ ↦ x),Nat.prod_primeFactors_of_squarefree hg]
end Orth
theorem norm_nonneg (x:Z):0 ≤ N x:=by
  unfold N dot
  exact add_nonneg (add_nonneg (X9 _) (X9 _)) (X9 _)
namespace Orth
variable {g:ℕ}
theorem normrow (s:Orth g) (i:Fin 3):N (s.row i)=(g:ℤ)^2:=by
  rw [N,s.ortho,Zz rfl]
theorem separates (hg:0 < g) (s:Orth g) {u:Z}
    (hu:∀ j,dot u (s.row j)=0):u=0:=by
  let z:=cr (s.row 0) (s.row 1)
  have hz:N z=(g:ℤ)^4:=by
    unfold z
    rw [lagrange,normrow,normrow,s.ortho,QM (by decide:(0:Fin 3) ≠ 1)]
    ring
  have e₁:cr (s.row 2) z=0:=by
    unfold z
    rw [cr_cr,s.ortho,s.ortho,QM (by decide:(2:Fin 3) ≠ 1),
      QM (by decide:(2:Fin 3) ≠ 0),zero_smul,zero_smul,sub_zero]
  have a4:dot (s.row 2) z ≠ 0:=by
    have e:=lagrange (s.row 2) z
    intro hc
    rw [e₁,hc,hz,normrow,show N (0:Z)=0 by simp [N,dot],zero_pow (by decide:2 ≠ 0),
      sub_zero] at e
    exact (by positivity:(g:ℤ)^2*g^4 ≠ 0) e.symm
  have e₂:cr u z=0:=by
    unfold z
    rw [cr_cr,hu,hu,zero_smul,zero_smul,sub_zero]
  have e:=cr_cr (s.row 2) u z
  rw [e₂,dot_symm _ u,hu,zero_smul,sub_zero,
    show cr (s.row 2) 0=0 by funext j;fin_cases j <;> simp [cr]] at e
  funext i
  have h:=congrFun e.symm i
  exact (mul_eq_zero.mp (show dot (s.row 2) z*u i=0 from h)).resolve_left a4
theorem by_dots (hg:0 < g) (s:Orth g) {u v:Z}
    (he:∀ j,dot u (s.row j)=dot v (s.row j)):u=v:=by
  apply X6.mp
  apply separates hg s
  intro j
  rw [show dot (u-v) (s.row j)=dot u (s.row j)-dot v (s.row j) by simp [dot];ring,he,sub_self]
abbrev Small:=Fin 3 → Fin 3 → Fin 5
theorem small_card:Fintype.card Small=5^9:=by simp [Small]
theorem small_code (hg:Squarefree g) {r s:Orth g} (hm:r.mark=s.mark) :
    ∃ f:Small,∀ i j,2*dot (r.row i) (s.row j)=(g:ℤ)^2*(((f i j).val:ℤ)-2):=by
  have hp:0 < (g:ℤ)^2:=by have:=hg.ne_zero; positivity
  have h (i j:Fin 3):∃ c:Fin 5,
      2*dot (r.row i) (s.row j)=(g:ℤ)^2*((c.val:ℤ)-2):=by
    obtain ⟨a,ha⟩:=mark_equal hg hm i j
    have h₁:-2 ≤ a:=by
      apply le_of_mul_le_mul_left _ hp
      rw [← ha]
      let x:=r.row i
      let y:=s.row j
      have e:N (x+y)=N x+N y+2*dot x y:=by simp [N,dot];ring
      have h:=norm_nonneg (x+y)
      rw [e,show N x = _ from normrow r i,show N y = _ from normrow s j] at h
      unfold x y at h
      linarith
    have h₂:a ≤ 2:=by
      apply le_of_mul_le_mul_left _ hp
      rw [← ha]
      let x:=r.row i
      let y:=s.row j
      have e:N (x-y)=N x+N y-2*dot x y:=by simp [N,dot];ring
      have h:=norm_nonneg (x-y)
      rw [e,show N x = _ from normrow r i,show N y = _ from normrow s j] at h
      unfold x y at h
      linarith
    exact ⟨⟨(a+2).toNat,by omega⟩,by simp only;rw [ha,show ((a+2).toNat:ℤ)-2=a by omega]⟩
  choose f hf using h
  exact ⟨f,hf⟩
noncomputable def reference (g:ℕ) (m:Mark g) (r:Orth g):Orth g:=by
  classical
  exact if h:∃ s:Orth g,s.mark=m then h.choose else r
theorem encodable (hg:Squarefree g) :
    ∃ f:Orth g → Mark g × Small,Function.Injective f:=by
  classical
  have h (r:Orth g):r.mark=(reference g r.mark r).mark:=by
    have v9:∃ s:Orth g,s.mark=r.mark:=⟨r,rfl⟩
    rw [reference,Xw v9]
    exact v9.choose_spec.symm
  choose c hc using λ r ↦ small_code hg (h r)
  refine ⟨λ r ↦ (r.mark,c r),?_⟩
  intro r s he
  have hm:r.mark=s.mark:=congrArg Prod.fst he
  have hf:c r=c s:=congrArg Prod.snd he
  have hq:reference g r.mark r=reference g s.mark s:=by
    have v9:∃ u:Orth g,u.mark=s.mark:=⟨s,rfl⟩
    rw [hm,reference,reference,Xw v9,Xw v9]
  have hr:r.row=s.row:=by
    funext i
    apply by_dots (Qe hg.ne_zero) (reference g s.mark s)
    intro j
    have h₁:=hc r i j
    rw [hf,hq] at h₁
    exact mul_left_cancel₀ (by decide:(2:ℤ) ≠ 0) (h₁.trans (hc s i j).symm)
  cases r;cases s;congr
end Orth
namespace Frame
variable {M D:ℕ} {t:ℤ}
noncomputable def pick {α β:Type} (f:α → β) (b:β) (x:α):α:=by
  classical
  exact if h:∃ y,f y=b then h.choose else x
theorem pick_spec {α β:Type} (f:α → β) (x:α):f (pick f (f x) x)=f x:=by
  classical
  have h:∃ y,f y=f x:=⟨x,rfl⟩
  rw [pick,Xw h]
  exact h.choose_spec
theorem pick_eq {α β:Type} (f:α → β) (x y:α) (he:f x=f y) :
    pick f (f x) x=pick f (f y) y:=by
  classical
  have h:∃ z,f z=f y:=⟨y,rfl⟩
  rw [he,pick,pick,Xw h,Xw h]
theorem gcd_sqfree (hm:Squarefree M) (t:ℤ):Squarefree (Int.gcd M t) :=
  hm.squarefree_of_dvd (Int.natCast_dvd_natCast.mp (QI ..))
theorem frame_encodable (hm:Squarefree M) (hD:0 < D) (e:(M:ℤ)^2-t^2=(D:ℤ)) :
    let g:=Int.gcd M t
    ∃ f:Frame M t → Tag D × Orth.Mark g × Orth.Small,Function.Injective f:=by
  classical
  intro g
  let d:∀ p:Frame M t,Data p D:=fun p => Classical.choice (p.data hD e)
  let f:Frame M t → Tag D:=fun p => (d p).mark
  let b (p:Frame M t):=pick f (f p) p
  have h (p:Frame M t):(d (b p)).mark=(d p).mark:=pick_spec f p
  choose r hr using λ p ↦ transport hm hD e (h p)
  have hg:Squarefree g:=gcd_sqfree hm t
  obtain ⟨k,hk⟩:=Orth.encodable hg
  refine ⟨λ p ↦ (f p,k (r p)),?_⟩
  intro p q he
  have hf:f p=f q:=congrArg Prod.fst he
  have er:r p=r q:=hk (congrArg Prod.snd he)
  have eb:b p=b q:=pick_eq f p q hf
  have h0:(g:ℤ) ≠ 0:=Int.natCast_ne_zero.mpr hg.ne_zero
  have ex:p.x=q.x:=by
    funext i
    have v:=(hr p i).1
    rw [er,eb] at v
    exact mul_left_cancel₀ h0 (v.symm.trans (hr q i).1)
  have ey:p.y=q.y:=by
    funext i
    have v:=(hr p i).2
    rw [er,eb] at v
    exact mul_left_cancel₀ h0 (v.symm.trans (hr q i).2)
  cases p;cases q;congr
end Frame
abbrev Sphere (M:ℕ):={x:Z // N x=(M:ℤ)}
theorem sq_coord (x:Z) (i:Fin 3):x i^2 ≤ N x:=by
  fin_cases i <;> simp [N,dot] <;>
    nlinarith! [Qg (x 0),Qg (x 1),Qg (x 2)]
instance sphere_finite (M:ℕ):Finite (Sphere M):=by
  have e (x:Sphere M) (i:Fin 3):0 ≤ x.val i+M∧x.val i+M ≤ 2*(M:ℤ):=by
    have h:=sq_coord x.val i
    rw [x.property] at h
    have lo:(0:ℤ) ≤ x.val i*(x.val i+1):=by
      rcases le_or_gt 0 (x.val i) with hl | hl
      · exact Qr hl (by omega)
      · exact QG (by omega) (by omega)
    have hi:(0:ℤ) ≤ x.val i*(x.val i-1):=by
      rcases le_or_gt (x.val i) 0 with hl | hl
      · exact QG hl (by omega)
      · exact Qr (by omega) (by omega)
    constructor <;> nlinarith
  let f:Sphere M → Fin 3 → Fin (2*M+1):=fun x i =>
    ⟨(x.val i+M).toNat,by have:=e x i;omega⟩
  apply Finite.of_injective f
  intro x y he
  apply Subtype.ext
  funext i
  have h:(x.val i+M).toNat=(y.val i+M).toNat:=congrArg Fin.val (congrFun he i)
  have:=(e x i).1
  have:=(e y i).1
  omega
theorem r_count (M:ℕ):Nat.card (Sphere M) =
    Nat.card {v:ℤ × ℤ × ℤ // v.1^2+v.2.1^2+v.2.2^2=(M:ℤ)}:=by
  apply Nat.card_congr
  refine ⟨λ x ↦ ⟨(x.val 0,x.val 1,x.val 2),by simpa [sq,N,dot] using x.property⟩,
    λ v ↦ ⟨![v.val.1,v.val.2.1,v.val.2.2],by simpa [sq,N,dot] using v.property⟩,?_,?_⟩
  · intro x
    apply Subtype.ext; funext i; fin_cases i <;> rfl
  · intro v; rfl
theorem basic {M D:ℕ} {t:ℤ} (hm:Squarefree M) (hD:0 < D)
    (e:(M:ℤ)^2-t^2=(D:ℤ)) (s:Finset (Sphere M × Sphere M))
    (hs:∀ p∈s,dot p.1.val p.2.val=t) :
    s.card ≤ (2*D.divisors.card^2) *
      (7^(Int.gcd M t).primeFactors.card*Int.gcd M t*5^9):=by
  let g:=Int.gcd M t
  have hg:Squarefree g:=Frame.gcd_sqfree hm t
  obtain ⟨f,hf⟩:=Frame.frame_encodable hm hD e
  let k:s → Frame M t:=fun p =>
    ⟨p.val.1.val,p.val.2.val,p.val.1.property,p.val.2.property,hs _ p.property⟩
  have hk:Function.Injective k:=by
    intro p q h
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Frame.x h)) (Subtype.ext (congrArg Frame.y h)))
  have h:=Fintype.card_le_of_injective (f ∘ k) (hf.comp hk)
  rw [Fintype.card_coe,Fintype.card_prod,Frame.tag_card,Fintype.card_prod,Orth.small_card] at h
  exact h.trans (Q4 _ (Xf _ (Orth.mark_card hg)))
open Finset
abbrev Pair (M:ℕ):=Sphere M × Sphere M
def angle {M:ℕ} (p:Pair M):=dot p.1.val p.2.val
def Interior (M:ℕ) (t:ℤ):=-(M:ℤ) < t∧t < (M:ℤ)
def SizeBound (M K:ℕ):=∀ D:ℕ,D ≤ M^2 → D.divisors.card ≤ K
theorem seven_bound {g K:ℕ} (hg:Squarefree g) (hk:g.divisors.card ≤ K) :
    7^g.primeFactors.card ≤ K^3:=by
  have e:g.divisors.card=2^g.primeFactors.card:=by
    rw [W8 hg.ne_zero,← Finset.prod_const (s:=g.primeFactors)]
    refine Xz rfl λ p hp ↦ ?_
    rw [Nat.factorization_eq_one_of_squarefree hg (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)]
  rw [e] at hk
  apply le_trans _ (ZB hk 3)
  rw [←pow_mul,mul_comm,pow_mul]
  exact ZB (by decide) _
theorem interior_bound {M K g:ℕ} {t:ℤ} (hm:Squarefree M) (hk:SizeBound M K)
    (ht:Interior M t) (hg:Int.gcd M t=g)
    (s:Finset (Pair M)) (hs:∀ p∈s,angle p=t) :
    s.card ≤ 2*5^9*K^5*g:=by
  obtain ⟨oc,ob⟩:=ht
  have h:0 < (M:ℤ)^2-t^2:=by nlinarith
  let D:=((M:ℤ)^2-t^2).toNat
  have he:(M:ℤ)^2-t^2=(D:ℤ):=(Int.toNat_of_nonneg h.le).symm
  have hD:0 < D:=by omega
  have wb:D ≤ M^2:=by
    have e:(D:ℤ) ≤ (M:ℤ)^2:=by rw [←he]; exact sub_le_self _ (Qg _)
    exact_mod_cast e
  have hgb:Int.gcd M t ≤ M^2:=by
    have h₁:Int.gcd M t ≤ M:=QQ (Qe hm.ne_zero)
      (Int.natCast_dvd_natCast.mp (QI ..))
    exact h₁.trans (Nat.le_self_pow (by decide) _)
  have hh:=basic hm hD he s hs
  have hb:=seven_bound (Frame.gcd_sqfree hm t) (hk _ hgb)
  rw [hg] at hh hb
  calc
    _ ≤ _:=hh
    _ ≤ (2*K^2)*(K^3*g*5^9):=by
      gcongr
      exact hk _ wb
    _ = _:=by ring
theorem split_power {M:ℕ} (h:Split M) {t:ℤ} {k:ℕ}
    (he:(5:ℤ)^k∣(M:ℤ)^2-t^2) :
    (5:ℤ)^k∣(M:ℤ)-t∨(5:ℤ)^k∣(M:ℤ)+t:=by
  rw [sq_sub_sq,mul_comm] at he
  have hp:Prime (5:ℤ):=by decide
  by_cases ht:(5:ℤ)∣(M:ℤ)-t
  · left
    apply hp.pow_dvd_of_dvd_mul_right k _ he
    intro h'
    have hd:(5:ℤ)∣2*(M:ℤ):=by rw [show 2*(M:ℤ)=((M:ℤ)-t)+((M:ℤ)+t) by ring]; exact dvd_add ht h'
    have hn:5∣M:=by exact_mod_cast (hp.dvd_or_dvd hd).resolve_left (by decide)
    unfold Split at h
    omega
  · exact Or.inr (hp.pow_dvd_of_dvd_mul_left k ht he)
def tList (M g q:ℕ):Finset ℤ :=
  let t:=(Icc 1 (2*M/(g*q))).image (λ a ↦ (M:ℤ)-((g*q*a:ℕ):ℤ))
  t ∪ t.image (λ a ↦ -a)
theorem tList_card (M g q:ℕ):(tList M g q).card ≤ 2*(2*M/(g*q)):=by
  let s:=Icc 1 (2*M/(g*q))
  let t:=s.image (λ a ↦ (M:ℤ)-((g*q*a:ℕ):ℤ))
  have h:t.card ≤ s.card:=Xj
  have h':s.card=2*M/(g*q):=by simp [s,Nat.card_Icc]
  unfold tList
  apply le_trans (XN _ _)
  have e:=Xj (s:=t) (f:=fun a => -a)
  change t.card+(t.image (λ a ↦ -a)).card ≤ _
  omega
theorem tList_mem {M g k:ℕ} (h:Split M) {t:ℤ} (ht:Interior M t)
    (hg:Int.gcd M t=g) (he:(5:ℤ)^k∣(M:ℤ)^2-t^2) :
    t∈tList M g (5^k):=by
  have hm:g∣M:=Int.natCast_dvd_natCast.mp (by rw [←hg];exact QI ..)
  have hd:(g:ℤ)∣t:=by rw [←hg]; exact Za ..
  have hc:Nat.Coprime g (5^k):=by
    have hf:¬ 5∣g:=by intro h';have:=dvd_trans h' hm;unfold Split at h;omega
    exact ((Qh (by decide:Nat.Prime 5)).mpr hf).symm.pow_right _
  have key (u:ℤ) (hu:Interior M u) (ul:(g:ℤ)∣u) (hq:(5:ℤ)^k∣(M:ℤ)-u) :
      u∈(Icc 1 (2*M/(g*5^k))).image (λ a ↦ (M:ℤ)-((g*5^k*a:ℕ):ℤ)):=by
    obtain ⟨hl,hr⟩:=hu
    let v:=((M:ℤ)-u).toNat
    have ev:(v:ℤ)=(M:ℤ)-u:=Int.toNat_of_nonneg (by omega)
    have hvg:g∣v:=Int.natCast_dvd_natCast.mp (by rw [ev];exact dvd_sub (Int.natCast_dvd_natCast.mpr hm) ul)
    have hvq:5^k∣v:=Int.natCast_dvd_natCast.mp (by rw [ev];push_cast;exact hq)
    obtain ⟨a,ha⟩:=hc.mul_dvd_of_dvd_of_dvd hvg hvq
    have b8:0 < g*5^k:=Qe (by intro e;rw [e,zero_mul] at ha;omega)
    refine WL.mpr ⟨a,mem_Icc.mpr ⟨?_,?_⟩,?_⟩
    · by_contra! hh
      rw [show a=0 by omega,mul_zero] at ha
      omega
    · rw [Xa b8,mul_comm,←ha]
      omega
    · rw [←ha,ev];ring
  apply ZD.mpr
  rcases split_power h he with e | e
  · exact Or.inl (key t ht hd e)
  · exact Or.inr (WL.mpr ⟨-t,key (-t) (by unfold Interior at *;omega)
      (dvd_neg.mpr hd) (by simpa using e),neg_neg t⟩)
open Finset
theorem fixed_g_bound {M K k g:ℕ} (hm:Squarefree M) (hk:SizeBound M K) (h:Split M)
    (s:Finset (Pair M))
    (hs:∀ p∈s,Interior M (angle p)∧Int.gcd M (angle p)=g ∧
      (5:ℤ)^k∣(M:ℤ)^2-angle p^2) :
    5^k*s.card ≤ 8*5^9*K^5*M:=by
  have nf:∀ p∈s,angle p∈tList M g (5^k):=by
    intro p hp
    obtain ⟨ht,hg,he⟩:=hs p hp
    exact tList_mem h ht hg he
  have a92  (t:ℤ) (_:t∈tList M g (5^k)) :
      (s.filter λ p ↦ angle p=t).card ≤ 2*5^9*K^5*g:=by
    by_cases hp:(s.filter λ p ↦ angle p=t).Nonempty
    · obtain ⟨p,hp⟩:=hp
      obtain ⟨hps,rfl⟩:=Qc.mp hp
      exact interior_bound hm hk (hs p hps).1 (hs p hps).2.1 _
        λ q hq ↦ (Qc.mp hq).2
    · rw [not_nonempty_iff_eq_empty.mp hp,card_empty]
      exact Wp _
  have ht:=card_le_mul_card_image_of_maps_to nf _ a92
  calc
    _ ≤ 5^k*((2*5^9*K^5*g)*(2*(2*M/(g*5^k)))):=by
      exact Q4 _ (ht.trans (Q4 _ (tList_card ..)))
    _ = 4*5^9*K^5*(g*5^k*(2*M/(g*5^k))):=by ring
    _ ≤ 4*5^9*K^5*(2*M):=Q4 _ (XG _ _)
    _ = _:=by ring
theorem off_bound {M K k:ℕ} (hm:Squarefree M) (hk:SizeBound M K) (h:Split M)
    (s:Finset (Pair M))
    (hs:∀ p∈s,Interior M (angle p)∧(5:ℤ)^k∣(M:ℤ)^2-angle p^2) :
    5^k*s.card ≤ 8*5^9*K^6*M:=by
  let f (p:Pair M):=Int.gcd M (angle p)
  have nf:∀ p∈s,f p∈M.divisors:=fun p _ =>
    Qi.mpr ⟨Int.natCast_dvd_natCast.mp (QI ..),hm.ne_zero⟩
  rw [ZT nf,mul_sum]
  calc
    _ ≤ ∑ _ ∈ M.divisors,8*5^9*K^5*M:=by
      apply Qy
      intro g _
      apply fixed_g_bound (g:=g) hm hk h
      intro p hp
      obtain ⟨aw,hg⟩:=Qc.mp hp
      exact ⟨(hs p aw).1,hg,(hs p aw).2⟩
    _ = M.divisors.card*(8*5^9*K^5*M):=by simp
    _ ≤ K*(8*5^9*K^5*M) :=
      Xf _ (hk M (Nat.le_self_pow (by decide) _))
    _ = _:=by ring
theorem zero_norm {x:Z} (h:N x=0):x=0:=by
  funext i
  have hs:=sq_coord x i
  rw [h] at hs
  exact sq_eq_zero_iff.mp (le_antisymm hs (Qg _))
theorem classify {M:ℕ} (p:Pair M) :
    p.2.val=p.1.val∨p.2.val = -p.1.val∨Interior M (angle p):=by
  let x:=p.1.val
  let y:=p.2.val
  have e₁:N (y-x)=2*((M:ℤ)-angle p):=by
    have hx:N x=(M:ℤ):=p.1.property
    have hy:N y=(M:ℤ):=p.2.property
    change N (y-x)=2*((M:ℤ)-dot x y)
    simp only [N,dot,Pi.sub_apply] at *
    linear_combination hx+hy
  have e₂:N (y+x)=2*((M:ℤ)+angle p):=by
    have hx:N x=(M:ℤ):=p.1.property
    have hy:N y=(M:ℤ):=p.2.property
    change N (y+x)=2*((M:ℤ)+dot x y)
    simp only [N,dot,Pi.add_apply] at hx hy ⊢
    linear_combination hx+hy
  by_cases h₁:angle p < M
  · by_cases h₂:-(M:ℤ) < angle p
    · exact Or.inr (Or.inr ⟨h₂,h₁⟩)
    · have:=norm_nonneg (y+x)
      exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left (zero_norm (x:=y+x) (by omega))))
  · have:=norm_nonneg (y-x)
    exact Or.inl (X6.mp (zero_norm (x:=y-x) (by omega)))
theorem graph_bound {M:ℕ} (s:Finset (Pair M)) (f:Z → Z)
    (hf:∀ p∈s,p.2.val=f p.1.val):s.card ≤ Nat.card (Sphere M):=by
  let _:=Fintype.ofFinite (Sphere M)
  rw [Nat.card_eq_fintype_card,←card_univ]
  apply card_le_card_of_injOn Prod.fst (λ _ _ ↦ mem_univ _)
  intro p hp q hq h
  change p.1=q.1 at h
  exact Prod.ext h (Subtype.ext (by rw [hf p hp,hf q hq,h]))
theorem collision_bound {M K k:ℕ} (hm:Squarefree M) (hk:SizeBound M K) (h:Split M)
    (s:Finset (Pair M)) (hs:∀ p∈s,(5:ℤ)^k∣(M:ℤ)^2-angle p^2) :
    5^k*s.card ≤ 2*5^k*Nat.card (Sphere M)+8*5^9*K^6*M:=by
  classical
  let a:=s.filter λ p ↦ p.2.val=p.1.val
  let b:=s.filter λ p ↦ p.2.val = -p.1.val
  let c:=s.filter λ p ↦ Interior M (angle p)
  have b3:s ⊆ a ∪ b ∪ c:=by
    intro p hp
    simp only [a,b,c,mem_union,mem_filter,hp,true_and,or_assoc]
    exact classify p
  have ht:=(X8 b3).trans ((XN _ _).trans
    (Nat.add_le_add_right (XN a b) c.card))
  have ha:a.card ≤ Nat.card (Sphere M):=graph_bound a id (λ _ e ↦ (Qc.mp e).2)
  have hb:b.card ≤ Nat.card (Sphere M):=graph_bound b (λ x ↦ -x) (λ _ e ↦ (Qc.mp e).2)
  have hc:=off_bound (k:=k) hm hk h c λ p e ↦
    ⟨(Qc.mp e).2,hs p (Qc.mp e).1⟩
  calc
    _ ≤ 5^k*(Nat.card (Sphere M)+Nat.card (Sphere M)+c.card) :=
      Q4 _ (ht.trans (by omega))
    _ = 2*5^k*Nat.card (Sphere M)+5^k*c.card:=by ring
    _ ≤ _:=Nat.add_le_add_left hc _
open Finset
theorem collision_lower {α β:Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f:α → β) :
    Fintype.card α^2 ≤ Fintype.card β *
      (univ.filter (λ p:α × α ↦ f p.1=f p.2)).card:=by
  classical
  let s:=univ.filter (λ p:α × α ↦ f p.1=f p.2)
  let fiber (b:β):=univ.filter (λ x:α ↦ f x=b)
  have h₁:Fintype.card α = ∑ b,(fiber b).card :=
    ZT (s:=univ) (t:=univ) (f:=f) (λ _ _ ↦ mem_univ _)
  have h₂:s.card = ∑ b,(fiber b).card^2:=by
    rw [ZT (s:=s) (t:=univ) (f:=fun p => f p.1)
      (λ _ _ ↦ mem_univ _)]
    refine Qb rfl λ b _ ↦ ?_
    have he:s.filter (λ p ↦ f p.1=b)=(fiber b) ×ˢ (fiber b):=by
      ext p
      simp only [s,fiber,mem_filter,mem_univ,true_and,Zm]
      exact ⟨λ ⟨h,h'⟩ ↦ ⟨h',h.symm.trans h'⟩,λ ⟨h,h'⟩ ↦ ⟨h.trans h'.symm,h⟩⟩
    rw [he,card_product,sq]
  change Fintype.card α^2 ≤ Fintype.card β*s.card
  rw [h₁,h₂,←card_univ (α:=β)]
  exact sq_sum_le_card_mul_sum_sq
theorem quadratic {d:ℕ} (hd:Allowed d) :
    ∃ L : ℕ,0 < L ∧ ∀ M K:ℕ,Squarefree M → Split M → ¬ Hit M d → SizeBound M K →
      ∀ r:ℕ,
      (5^L)^(2*r)*Nat.card (Sphere M)^2 ≤
        6*(5^L-1)^(2*r)*(2*(5^L)^(2*r)*Nat.card (Sphere M)+8*5^9*K^6*M):=by
  classical
  obtain ⟨l,hl,h⟩:=encoding hd
  refine ⟨l.length,hl,?_⟩
  intro M K hm hs hM hk r
  let _:=Fintype.ofFinite (Sphere M)
  obtain ⟨f,hf⟩:=h M hs hM r
  let S:=univ.filter (λ p:Pair M ↦ f p.1=f p.2)
  have hu:=collision_bound (k:=2*(r*l.length)) hm hk hs S
    (λ p hp ↦ hf _ _ (Qc.mp hp).2)
  have hc:Nat.card (Sphere M)^2 ≤ 6*(5^l.length-1)^(2*r)*S.card:=by
    rw [Nat.card_eq_fintype_card,←code_card]
    exact collision_lower f
  have e:5^(2*(r*l.length))=(5^l.length:ℕ)^(2*r):=by
    rw [←pow_mul];congr 1;ring
  rw [e] at hu
  exact (Q4 ((5^l.length)^(2*r)) hc).trans
    (by rw [mul_left_comm]; exact Q4 _ hu)
open Finset
theorem divisor_bound (ε:ℝ) (hε:0 < ε) :
    ∃ C:ℝ,0 < C ∧ ∀ n:ℕ,(n.divisors.card:ℝ) ≤ C*(n:ℝ)^ε:=by
  let a:ℝ:=(2:ℝ)^ε-1
  have ha:0 < a:=sub_pos.mpr (WE (by norm_num) hε)
  let B:=1+a⁻¹
  have hB:1 ≤ B:=by unfold B; exact le_add_of_nonneg_right (by positivity)
  have hB':0 < B:=lt_of_lt_of_le zero_lt_one hB
  obtain ⟨T,hT⟩:=exists_nat_gt ((2:ℝ)^ε⁻¹)
  refine ⟨B^T,by positivity,?_⟩
  intro n
  by_cases h0:n=0
  · subst n; simp; positivity
  have q0:(∏ p∈n.primeFactors,if p < T then B else 1) ≤ B^T:=by
    rw [← Finset.prod_filter,Finset.prod_const]
    apply pow_le_pow_right₀ hB
    have b3:n.primeFactors.filter (· < T) ⊆ Finset.range T :=
      λ p hp ↦ Qs.mpr (Qc.mp hp).2
    exact (X8 b3).trans (by rw [Finset.card_range])
  have he (p:ℕ) (hp:p∈n.primeFactors) (k:ℕ) :
      ((k+1:ℕ):ℝ) ≤ (if p < T then B else 1)*((p:ℝ)^k)^ε:=by
    have a7:(2:ℝ) ≤ p:=by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    rw [Nat.cast_add,Nat.cast_one,← Real.rpow_natCast_mul (by positivity),
      mul_comm (k:ℝ) ε,Real.rpow_mul_natCast (by positivity)]
    split_ifs with ht
    · have h₁:1+k*a ≤ ((p:ℝ)^ε)^k:=by
        apply le_trans (XQ (by linarith [show 0 < (2:ℝ)^ε by positivity]:-(1:ℝ) ≤ (2:ℝ)^ε) k)
        exact pow_le_pow_left₀ (by positivity) (ZH (by norm_num) a7 hε.le) _
      apply le_trans _ (Qd h₁ hB'.le)
      unfold B
      have he:a⁻¹ * ((k:ℝ)*a)=k:=by field_simp
      nlinarith [Qr (QW (α:=ℝ) k) ha.le,W7.mpr ha]
    · rw [one_mul]
      have hge:(2:ℝ)^ε⁻¹ ≤ p:=hT.le.trans (Nat.cast_le.mpr (le_of_not_gt ht))
      have d0:=ZH (by positivity) hge hε.le
      rw [Real.rpow_inv_rpow (by norm_num) hε.ne'] at d0
      apply le_trans _ (pow_le_pow_left₀ (by norm_num) d0 k)
      have h:=XQ (by norm_num:-(1:ℝ) ≤ 2) k
      linarith
  rw [W8 h0,Nat.cast_prod]
  calc
    _ ≤ ∏ p∈n.primeFactors,(if p < T then B else 1)*((p:ℝ)^n.factorization p)^ε :=
      prod_le_prod (λ p _ ↦ by positivity) λ p hp ↦ he p hp _
    _ = (∏ p∈n.primeFactors,if p < T then B else 1)*(n:ℝ)^ε:=by
      rw [WK,Real.finsetProd_rpow _ _ (λ p _ ↦ by positivity)]
      simp_rw [← Nat.cast_pow,← Nat.cast_prod,← Nat.prod_primeFactors_pow_factorization h0]
    _ ≤ _:=Qa q0 (by positivity)
theorem uniform_bound (ε:ℝ) (hε:0 < ε) :
    ∃ C:ℝ,0 < C ∧ ∀ M:ℕ,∃ K:ℕ,SizeBound M K∧(K:ℝ) ≤ C*(M:ℝ)^ε:=by
  obtain ⟨C,hC,h⟩:=divisor_bound (ε/2) (by positivity)
  refine ⟨C,hC,λ M ↦ ⟨⌊C*(M:ℝ)^ε⌋₊,?_,Nat.floor_le (by positivity)⟩⟩
  intro n hn
  apply Nat.le_floor
  apply le_trans (h n)
  apply Qd _ hC.le
  have he:=ZH (by positivity:0 ≤ (n:ℝ))
    (show (n:ℝ) ≤ (M:ℝ)^2 by exact_mod_cast hn) (by positivity:0 ≤ ε/2)
  rw [← Real.rpow_natCast_mul (by positivity)] at he
  norm_num at he
  rw [show (2:ℝ)*(ε/2)=ε by ring] at he
  exact he
theorem geometric_gap (B:ℝ) (hB:1 < B):∃ η:ℝ,0 < η∧(B-1)*(B^2)^η=B:=by
  have h₁:0 < B-1:=by linarith
  have h₂:1 < B/(B-1):=by rw [lt_div_iff₀ h₁];linarith
  have h₃:1 < B^2:=by nlinarith
  refine ⟨Real.log (B/(B-1))/Real.log (B^2),
    div_pos (XS h₂) (XS h₃),?_⟩
  rw [Xe (by linarith:0 < B^2),
    mul_div_cancel₀ _ (XS h₃).ne',Real.exp_log (by linarith:0 < B/(B-1))]
  field_simp
theorem near_power (B M:ℕ) (hB:1 < B) (hM:0 < M) :
    ∃ r:ℕ,(B^(2*r))^2 ≤ M∧M ≤ B^4*(B^(2*r))^2:=by
  have hb:1 < B^4:=one_lt_pow₀ hB (by decide)
  let r:=Nat.log (B^4) M
  have h₁:(B^4)^r ≤ M:=Nat.pow_log_le_self _ hM.ne'
  have h₂:M ≤ (B^4)^(r+1):=(Nat.lt_pow_succ_log_self hb M).le
  have he:(B^(2*r))^2=(B^4)^r:=by rw [←pow_mul,←pow_mul];congr 1;ring
  exact ⟨r,by rwa [he],by rwa [he,← pow_succ']⟩
theorem compress (B:ℕ) (hB:1 < B) :
    ∃ η C:ℝ,0 < η∧0 < C ∧ ∀ M:ℕ,0 < M →
      ∃ r:ℕ,(B^(2*r))^2 ≤ M ∧
        ((6*(B-1)^(2*r):ℕ):ℝ)*(M:ℝ)^η ≤ C*((B^(2*r):ℕ):ℝ):=by
  have hb:(1:ℝ) < B:=by exact_mod_cast hB
  have f6:(0:ℝ) < B:=by linarith
  obtain ⟨η,hη,e⟩:=geometric_gap B hb
  refine ⟨η,6*((B:ℝ)^4)^η,hη,by positivity,?_⟩
  intro M hM
  obtain ⟨r,h₁,h₂⟩:=near_power B M hB hM
  refine ⟨r,h₁,?_⟩
  have he:(M:ℝ) ≤ (B:ℝ)^4*((B:ℝ)^2)^(2*r):=by
    rw [←pow_mul,mul_comm 2 (2*r),pow_mul]
    exact_mod_cast h₂
  rw [Nat.cast_mul,Nat.cast_pow,XW hB.le,Nat.cast_one,Nat.cast_pow]
  push_cast
  calc
    _ ≤ 6*((B:ℝ)-1)^(2*r)*((B:ℝ)^4*((B:ℝ)^2)^(2*r))^η:=by
      apply Qd (ZH (by positivity) he hη.le)
      have:(0:ℝ) ≤ B-1:=by linarith
      positivity
    _ = _:=by
      have jt:(((B:ℝ)^2)^(2*r))^η=(((B:ℝ)^2)^η)^(2*r):=by
        rw [← Real.rpow_natCast_mul (by positivity),mul_comm _ η,Real.rpow_mul_natCast (by positivity)]
      rw [Xm (by positivity) (by positivity),jt]
      have d4:=congrArg (λ z:ℝ ↦ z^(2*r)) e
      simp only [mul_pow] at d4
      linear_combination 6*((B:ℝ)^4)^η*d4
theorem absorb {m q a k c s η:ℝ} (hm:0 < m) (hq:0 < q)
    (hc:0 < c) (hk:1 ≤ k) (hs:0 ≤ s)
    (ok:q^2 ≤ m) (a86:a*m^η ≤ c*q) (z4:2*c ≤ m^η)
    (h:q*s^2 ≤ a*(2*q*s+8*5^9*k^6*m)) :
    s^2*m^η ≤ 2*c*(1+8*5^9)*k^6*m:=by
  have af:0 < k:=by linarith
  have h₁:s^2*m^η ≤ c*(2*q*s+8*5^9*k^6*m):=by
    apply le_of_mul_le_mul_left _ hq
    calc
      _ = (q*s^2)*m^η:=by ring
      _ ≤ a*(2*q*s+8*5^9*k^6*m)*m^η :=
        Qa h (by positivity)
      _ = (a*m^η)*(2*q*s+8*5^9*k^6*m):=by ring
      _ ≤ c*q*(2*q*s+8*5^9*k^6*m) :=
        Qa a86 (by positivity)
      _ = _:=by ring
  have h₂:2*q*s ≤ s^2+m:=by nlinarith [Qg (q-s)]
  have pa:1 ≤ k^6:=one_le_pow₀ hk
  have h₃:=Qd h₂ hc.le
  have h₄:=Qa z4 (Qg s)
  have h₅:=Qd pa (show 0 ≤ c*m by positivity)
  linarith
theorem final_bound {m k c b s η:ℝ} (hm:0 < m) (hc:0 < c) (_hb:0 < b)
    (hk:0 ≤ k) (pa:k ≤ b*m^(η/24))
    (z4:2*c*(1+8*5^9)*b^6 ≤ m^(η/4))
    (h:s^2*m^η ≤ 2*c*(1+8*5^9)*k^6*m):s ≤ m^(1/2-η/4):=by
  have he:(m^(η/24))^6=m^(η/4):=by
    rw [← Real.rpow_mul_natCast hm.le]
    congr 1
    push_cast
    ring
  have h₁:s^2*m^η ≤ (m^(1/2-η/4))^2*m^η:=by
    calc
      _ ≤ 2*c*(1+8*5^9)*k^6*m:=h
      _ ≤ 2*c*(1+8*5^9)*(b*m^(η/24))^6*m:=by gcongr
      _ = 2*c*(1+8*5^9)*b^6*m^(η/4)*m:=by rw [mul_pow,he];ring
      _ ≤ m^(η/4)*m^(η/4)*m:=by gcongr
      _ = _:=by
        rw [← Real.rpow_mul_natCast hm.le,← ZO hm,← ZO hm,
          ← Real.rpow_add_one hm.ne']
        congr 1
        push_cast
        ring
  have h₂:s^2 ≤ (m^(1/2-η/4))^2:=le_of_mul_le_mul_right h₁ (by positivity)
  exact le_of_sq_le_sq h₂ (by positivity)
open Filter
theorem grows {α:ℝ} (h:0 < α) (c:ℝ):∀ᶠ M:ℕ in atTop,c ≤ (M:ℝ)^α:=by
  have ht:Tendsto (λ M:ℕ ↦ (M:ℝ)^α) atTop atTop :=
    (tendsto_rpow_atTop h).comp tendsto_natCast_atTop_atTop
  exact ht.eventually_ge_atTop c
theorem from_nat {M Q A K S:ℕ} {η C b:ℝ} (hM:0 < M) (hQ:0 < Q)
    (hK:1 ≤ K) (hc:0 < C) (hb:0 < b)
    (pa:(K:ℝ) ≤ b*(M:ℝ)^(η/24)) (hQ':Q^2 ≤ M)
    (hg:(A:ℝ)*(M:ℝ)^η ≤ C*(Q:ℝ))
    (z4:2*C ≤ (M:ℝ)^η)
    (gx:2*C*(1+8*5^9)*b^6 ≤ (M:ℝ)^(η/4))
    (h:Q*S^2 ≤ A*(2*Q*S+8*5^9*K^6*M)) :
    (S:ℝ) ≤ (M:ℝ)^(1/2-η/4):=by
  have h0:(0:ℝ) < M:=by exact_mod_cast hM
  apply final_bound h0 hc hb (QW _) pa gx
  exact absorb h0 (by exact_mod_cast hQ) hc (by exact_mod_cast hK)
    (QW _) (by exact_mod_cast hQ') hg z4 (by exact_mod_cast h)
theorem saving (d:ℕ) (hd:Allowed d) :
    ∃ δ:ℝ,0 < δ ∧ ∀ᶠ M:ℕ in atTop,Squarefree M → Split M → ¬ Hit M d →
      (Nat.card (Sphere M):ℝ) ≤ (M:ℝ)^(1/2-δ):=by
  obtain ⟨L,hL,xc⟩:=quadratic hd
  obtain ⟨η,C,hη,hC,n1⟩:=compress (5^L) (one_lt_pow₀ (by decide) hL.ne')
  obtain ⟨b,hb,f1⟩:=uniform_bound (η/24) (by positivity)
  refine ⟨η/4,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),grows hη (2*C),
    grows (by positivity:0 < η/4) (2*C*(1+8*5^9)*b^6)] with M hM z4 gx
  intro hm hs hh
  obtain ⟨K,hK,hK'⟩:=f1 M
  obtain ⟨r,hr,hg⟩:=n1 M hM
  have h1:1 ≤ K:=by
    simpa using hK 1 (one_le_pow₀ hM)
  exact from_nat hM (by positivity) h1 hC hb hK' hr hg z4 gx (xc M K hm hs hh hK r)
end SphereWalk
namespace Powerful940
open Filter FiveAdicLegendre
private lemma eventually_domination
    {a b c C:ℝ} (a5:b < a) (hc:0 < c) :
    ∀ᶠ n:ℕ in atTop,C*(n:ℝ)^b < c*(n:ℝ)^a:=by
  have ht:Tendsto (λ n:ℕ ↦ (n:ℝ)^(a-b)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr a5)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ),ht.eventually_gt_atTop (C/c)] with n hn ht
  have ov:0 < (n:ℝ):=by exact_mod_cast (show 0 < n by omega)
  have ze:0 < (n:ℝ)^b:=Wo ov b
  rw [Real.rpow_sub ov a b] at ht
  have vq:=(lt_div_iff₀ ze).mp ht
  calc
    C*(n:ℝ)^b=c*(C/c*(n:ℝ)^b):=by field_simp
    _ < c*(n:ℝ)^a:=mul_lt_mul_of_pos_left vq hc
private def Good (n:ℕ):Prop :=
  ∃ S:Multiset ℕ,S.card ≤ 3∧(∀ t∈S,Nat.Full 2 t)∧n=S.sum
private lemma full_sq (u:ℕ):Nat.Full 2 (u^2):=by
  intro p hp
  obtain ⟨pp,hd,_⟩:=Nat.mem_primeFactors.mp hp
  exact Q2 (pp.dvd_of_dvd_pow hd) 2
private lemma pack {n u v z:ℕ} (he:n=u^2+v^2+z) (hz:Nat.Full 2 z) :
    Good n:=by
  refine ⟨{u^2,v^2,z},by simp,?_,by simp [he,add_assoc]⟩
  intro t ht
  simp only [Multiset.insert_eq_cons,Multiset.mem_cons,ZV] at ht
  rcases ht with rfl | rfl | rfl
  · exact full_sq _
  · exact full_sq _
  · exact hz
private lemma ordinary {n:ℕ} (hn:Squarefree n) (h8:n % 8 ≠ 7):Good n:=by
  have g5:∀ a b:ℕ,n ≠ 4^a*(8*b+7):=by
    rintro (_ | a) b he
    · simp only [pow_zero,one_mul] at he
      omega
    · apply Q9.mp hn 2 (by decide)
      exact ⟨4^a*(8*b+7),by rw [he,pow_succ]; ring⟩
  obtain ⟨u,v,w,he⟩:=natural940 n g5
  exact pack he (full_sq w)
private lemma divide_pair {a b B k:ℕ}
    (hB:B=1∨B.Prime∧B % 4=1) (he:B*k=a^2+b^2) :
    ∃ u v:ℕ,k=u^2+v^2:=by
  rcases hB with rfl | ⟨hb,h4⟩
  · exact ⟨a,b,by simpa using he⟩
  apply Zr.mpr
  intro p hp s8
  obtain ⟨pp,pd,k0⟩:=Nat.mem_primeFactors.mp hp
  let:Fact p.Prime:=⟨pp⟩
  have hbp:¬ p∣B:=by
    intro h
    have eq:=(Qk pp hb).mp h
    omega
  have pm:p∈(B*k).primeFactors:=Nat.mem_primeFactors.mpr
    ⟨pp,Qj pd _,mul_ne_zero hb.ne_zero k0⟩
  have ev:=Zr.mp ⟨a,b,he⟩ p pm s8
  simpa [padicValNat.mul hb.ne_zero k0,Q6 hbp] using ev
private lemma descend {m A B:ℕ} (hA:∃ x y:ℕ,A=x^2+y^2)
    (hB:B=1∨B.Prime∧B % 4=1) {x y z:ℤ}
    (he:x^2+y^2+z^2=((B*m:ℕ):ℤ))
    (hz:(A:ℤ)*(B:ℤ)^2∣z):Good (A*m):=by
  obtain ⟨w,rfl⟩:=hz
  have hb:0 < B:=hB.elim (by rintro rfl; decide) λ h ↦ h.1.pos
  let t:=A^2*B^3*w.natAbs^2
  have h:B*m=x.natAbs^2+y.natAbs^2+B*t:=by
    dsimp [t]
    zify [Int.natCast_natAbs,sq_abs]
    push_cast at he
    rw [← he]
    ring
  have d0:t ≤ m:=le_of_mul_le_mul_left (by omega:B*t ≤ B*m) hb
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le d0
  have fw:B*k=x.natAbs^2+y.natAbs^2:=by
    rw [hk,mul_add] at h
    omega
  obtain ⟨u,v,oa⟩:=divide_pair hB fw
  obtain ⟨r,s,hrs⟩:=hA
  obtain ⟨i,j,bz⟩:=Nat.sq_add_sq_mul hrs oa
  have d1:A*m=i^2+j^2+(A*B)^3*w.natAbs^2:=by
    rw [← bz,hk]
    dsimp [t]
    ring
  apply pack d1
  apply OMA.R_Erdos940_erdos_940_variants_three_powerful_R2.full_mul_square
  intro p hp
  obtain ⟨pp,hd,_⟩:=Nat.mem_primeFactors.mp hp
  exact dvd_trans (Q2 (pp.dvd_of_dvd_pow hd) 2)
    (pow_dvd_pow (A*B) (by decide:2 ≤ 3))
private lemma extend_sf {d m:ℕ} (hp:d.Prime) (hs:Squarefree m)
    (hn:¬ d∣m):Squarefree (d*m) :=
  QO.mpr ⟨hp.coprime_iff_not_dvd.mpr hn,hp.prime.squarefree,hs⟩
private lemma split_mul {d n:ℕ} (hd:d=13∨d=17)
    (h5:¬ 5∣n) (hr:¬ (n % 5=1∨n % 5=4)) :
    (d*n) % 5=1∨(d*n) % 5=4:=by
  have h:n % 5=2∨n % 5=3:=by omega
  rw [Z1 d n 5]
  rcases hd with rfl | rfl <;> rcases h with h | h <;> rw [h] <;> decide
private lemma split_div {d m:ℕ} (hd:d=13∨d=17)
    (h5:¬ 5∣d*m) (hr:¬ ((d*m) % 5=1∨(d*m) % 5=4)) :
    (1*m) % 5=1∨(1*m) % 5=4:=by
  rw [one_mul]
  by_contra h
  exact hr (split_mul hd (λ hdv ↦ h5 (Qj hdv _)) h)
private lemma switch {n:ℕ} (hn:Squarefree n) (h8:n % 8=7) :
    ∃ A B m d:ℕ,n=A*m∧n ≤ 85*(B*m) ∧
      (∃ x y:ℕ,A=x^2+y^2)∧(B=1∨B.Prime∧B % 4=1) ∧
      (d=13∨d=17∨d=29)∧A*B^2∣5*d^2 ∧
      Squarefree (B*m)∧(B*m) % 8=3 ∧
      ((B*m) % 5=1∨(B*m) % 5=4):=by
  by_cases h5:5∣n
  · obtain ⟨h,rfl⟩:=h5
    have hs:=(QO.mp hn).2.2
    have qd:=(Qh (by decide:Nat.Prime 5)).mp
      (QO.mp hn).1
    by_cases c5:h % 5=1∨h % 5=4
    · exact ⟨5,1,h,17,rfl,by omega,⟨1,2,rfl⟩,by decide,by decide,by decide,
        by simpa using hs,by omega,by omega⟩
    by_cases hd:17∣h
    · obtain ⟨m,rfl⟩:=hd
      exact ⟨85,1,m,17,by omega,by omega,⟨2,9,rfl⟩,by decide,by decide,by decide,
        by simpa using (QO.mp hs).2.2,by omega,split_div (by decide) qd c5⟩
    · exact ⟨5,17,h,17,rfl,by omega,⟨1,2,rfl⟩,by decide,by decide,by decide,
        extend_sf (by decide) hs hd,by omega,split_mul (d:=17) (by decide) qd c5⟩
  by_cases c5:n % 5=1∨n % 5=4
  · by_cases hd:29∣n
    · obtain ⟨m,rfl⟩:=hd
      exact ⟨29,1,m,29,rfl,by omega,⟨2,5,rfl⟩,by decide,by decide,by decide,
        by simpa using (QO.mp hn).2.2,by omega,by omega⟩
    · exact ⟨1,29,n,29,by simp,by omega,⟨1,0,rfl⟩,by decide,by decide,by decide,
        extend_sf (by decide) hn hd,by omega,by omega⟩
  · by_cases hd:13∣n
    · obtain ⟨m,rfl⟩:=hd
      exact ⟨13,1,m,13,rfl,by omega,⟨2,3,rfl⟩,by decide,by decide,by decide,
        by simpa using (QO.mp hn).2.2,by omega,split_div (by decide) h5 c5⟩
    · exact ⟨1,13,n,13,by simp,by omega,⟨1,0,rfl⟩,by decide,by decide,by decide,
        extend_sf (by decide) hn hd,by omega,split_mul (d:=13) (by decide) h5 c5⟩
private lemma point (d:ℕ) (hd:SphereWalk.Allowed d) :
    ∀ᶠ M:ℕ in atTop,Squarefree M → M % 8=3 → SphereWalk.Split M →
      SphereWalk.Hit M d:=by
  obtain ⟨δ,hδ,hU⟩:=SphereWalk.saving d hd
  obtain ⟨c,hc,hL⟩:=E940.Main.squarefree_lower (δ/2) (by positivity)
  have b7:(1:ℝ)/2-δ < 1/2-δ/2:=by linarith
  filter_upwards [hU,eventually_domination (C:=1) b7 hc] with M hup n1
  intro hs h8 h5
  have ho:Odd M:=⟨M/2,by omega⟩
  by_contra hn
  rw [one_mul] at n1
  have tu:=hL M hs ho (by omega)
  rw [← E940.Main.card_signed_triples M,← SphereWalk.r_count M] at tu
  exact n1.not_ge (tu.trans (hup hs h5 hn))
theorem close:OMA.R_Erdos940_erdos_940_variants_three_powerful_R2.H1:=by
  have hp:∀ᶠ M:ℕ in atTop,Squarefree M → M % 8=3 → SphereWalk.Split M →
      ∀ d:ℕ,(d=13∨d=17∨d=29) → SphereWalk.Hit M d:=by
    filter_upwards [point 13 (Or.inl rfl),point 17 (Or.inr (Or.inl rfl)),
      point 29 (Or.inr (Or.inr rfl))] with M a b c
    intro hs h8 h5 d hd
    rcases hd with rfl | rfl | rfl
    · exact a hs h8 h5
    · exact b hs h8 h5
    · exact c hs h8 h5
  obtain ⟨N,hN⟩:=eventually_atTop.mp hp
  filter_upwards [eventually_ge_atTop (85*N)] with n hn
  intro hs
  by_cases h8:n % 8=7
  · obtain ⟨A,B,m,d,he,f1,hA,hB,hd,a3,hM,hM8,hM5⟩:=switch hs h8
    obtain ⟨x,y,z,c0,hz⟩:=hN (B*m) (by omega) hM hM8 hM5 d hd
    rw [he]
    exact descend hA hB c0 (dvd_trans (by exact_mod_cast a3) hz)
  · exact ordinary hs h8
end Powerful940
theorem E940asm.h1:OMA.R_Erdos940_erdos_940_variants_three_powerful_R2.H1 :=
  Powerful940.close

end
theorem E940asm.h3:OMA.R_Erdos940_erdos_940_variants_three_powerful_R2.H3 :=
  OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1.main E940asm.h31 (OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1_H2_R1.main E940asm.h3121 E940asm.h3122)
theorem OMA.solution:type_of% @Erdos1107.erdos_1107.variants.two:=by
  filter_upwards [OMA.R_Erdos940_erdos_940_variants_three_powerful_R2.main E940asm.h1 E940asm.h2 E940asm.h3] with n ⟨S,h3,hf,he⟩
  exact ⟨S.toList,by simpa using h3,λ x hx↦ hf x (Multiset.mem_toList.mp hx),by simp [he]⟩
