import OMAStatements.S_oeis_a244266
import Mathlib
alias Qa:=Finset.mem_filter
alias Qb:=Real.rpow_le_rpow_of_exponent_le
alias Qc:=Finset.sum_le_sum_of_subset_of_nonneg
alias Qd:=Nat.cast_nonneg
alias Qe:=mul_nonneg
alias Qf:=Finset.sum_le_sum
alias Qg:=abs_nonneg
alias Qh:=abs_of_nonneg
alias Qi:=sq_nonneg
alias Qj:=mul_le_mul_of_nonneg_right
alias Qk:=if_neg
alias Ql:=zero_le_one
alias Qm:=Fin.sum_univ_eq_sum_range
alias Qn:=Real.rpow_nonneg
alias Qo:=norm_add_le
alias Qp:=Real.rpow_add
alias Qq:=abs_of_pos
alias Qr:=Real.rpow_pos_of_pos
alias Qs:=Finset.mem_image
alias Qt:=one_le_mul_of_one_le_of_one_le
alias Qu:=if_pos
alias Qv:=Real.sqrt_nonneg
alias Qw:=Real.log_le_log
alias Qx:=Complex.continuous_re
alias Qy:=div_nonneg
alias Qz:=Complex.norm_cpow_eq_rpow_re_of_pos
alias Q0:=mul_le_of_le_one_right
alias Q1:=mul_le_mul_of_nonneg_left
alias Q2:=le_rfl
alias Q3:=Nat.mem_divisors
alias Q4:=Nat.lt_floor_add_one
alias Q5:=Nat.floor_le
alias Q6:=Nat.totient_pos
alias Q7:=pow_nonneg
alias Q8:=Real.rpow_neg
alias Q9:=norm_sum_le
alias QA:=Real.sq_sqrt
alias QB:=sub_nonneg
alias QC:=Real.one_le_rpow
alias QD:=Function.update_of_ne
alias QE:=norm_sub_le
alias QF:=Complex.re_le_norm
alias QG:=Real.rpow_le_rpow
alias QH:=Nat.cast_le
alias QI:=Nat.ModEq.add_right_cancel'
alias QJ:=Finset.prod_nonneg
alias QK:=Finset.filter_subset
alias QL:=Convex.norm_image_sub_le_of_norm_deriv_le
alias QM:=Nat.floor_mono
alias QN:=Complex.abs_im_le_norm
alias QO:=Real.rpow_le_rpow_of_nonpos
alias QP:=NNReal.coe_le_coe
alias QQ:=one_div_pos
alias QR:=inv_nonneg
alias QS:=abs_le
alias QT:=ArithmeticFunction.abs_moebius_le_one
alias QU:=Nat.eq_of_mul_eq_mul_left
alias QV:=Real.mul_rpow
alias QW:=Finset.sum_comm
alias QX:=Finset.prod_filter
alias QY:=tendsto_const_nhds
alias QZ:=div_le_one
alias Za:=norm_pos_iff
alias Zb:=Nat.Coprime.prod_right
alias Zc:=Finset.abs_sum_le_sum_abs
alias Zd:=Nat.mod_eq_of_lt
alias Ze:=Finset.mem_sigma
alias Zf:=Finset.eq_of_subset_of_card_le
alias Zg:=Finset.card_filter_le
alias Zh:=Finset.prod_eq_zero
alias Zi:=Finset.nonempty_iff_ne_empty
alias Zj:=Nat.mul_div_cancel'
alias Zk:=Finset.sum_image
alias Zl:=add_nonneg
alias Zm:=Nat.sub_add_cancel
alias Zn:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
alias Zo:=Real.rpow_def_of_pos
alias Zp:=Nat.cast_ne_zero
alias Zq:=lt_mem_nhds
alias Zr:=ArithmeticFunction.pmul_apply
alias Zs:=one_div_le_one_div_of_le
alias Zt:=Nat.card_eq_fintype_card
alias Zu:=harmonic_le_one_add_log
alias Zv:=Nat.nth_mem_of_infinite
alias Zw:=Finset.mem_of_mem_erase
alias Zx:=Finset.image_subset_iff
alias Zy:=Finset.sum_range_succ
alias Zz:=Finset.mul_prod_erase
alias Z0:=DirichletCharacter.sum_char_inv_mul_char_eq
alias Z1:=norm_sub_rev
alias Z2:=harmonic_pos
alias Z3:=dvd_pow_self
alias Z4:=Nat.ModEq.add_left_cancel'
alias Z5:=Finset.mem_union_right
alias Z6:=Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
alias Z7:=mul_le_of_le_one_left
alias Z8:=Finset.mem_union_left
alias Z9:=Finset.mem_of_mem_filter
alias ZA:=Classical.choose_spec
alias ZB:=Nat.pow_le_pow_right
alias ZC:=Function.update_self
alias ZD:=Finset.sum_erase_add
alias ZE:=Finset.disjoint_left
alias ZF:=Finset.prod_pos
alias ZG:=dvd_mul_of_dvd_left
alias ZH:=Units.val_injective
alias ZI:=Nat.mul_le_mul_left
alias ZJ:=Nat.ceil_lt_add_one
alias ZK:=Real.sqrt_mul
alias ZL:=Finset.le_sup
alias ZM:=abs_sub_le
alias ZN:=Nat.coprime_primes
alias ZO:=Complex.norm_le_abs_re_add_abs_im
alias ZP:=inv_pos
alias ZQ:=closure_ball
alias ZR:=abs_zero
alias ZS:=Real.sqrt_le_left
alias ZT:=Nat.zero_lt_of_lt
alias ZU:=Nat.le_floor
alias ZV:=Nat.floor_eq_zero
alias ZW:=Nat.factorial_pos
alias ZX:=Nat.cast_pow
alias ZY:=Nat.add_sub_of_le
alias ZZ:=DirichletCharacter.conductor_one
alias Xa:=Classical.not_forall
alias Xb:=ArithmeticFunction.zeta_apply_ne
alias Xc:=Finset.single_le_sum
alias Xd:=PiLp.inner_apply
alias Xe:=Finset.sum_sigma
alias Xf:=Complex.cpow_one
alias Xg:=Complex.cpow_add
alias Xh:=sub_ne_zero
alias Xi:=Nat.Prime.not_coprime_iff_dvd
alias Xj:=Finset.card_union_of_disjoint
alias Xk:=summable_geometric_of_lt_one
alias Xl:=Nat.pos_of_dvd_of_pos
alias Xm:=Nat.le_floor_iff
alias Xn:=Finset.card_pos
alias Xo:=Finset.sum_insert
alias Xq:=summable_of_ne_finset_zero
alias Xr:=div_le_div_of_nonneg_right
alias Xs:=Real.log_le_sub_one_of_pos
alias Xt:=Finset.prod_one_add
alias Xu:=Finset.prod_map
alias Xv:=Finset.inter_subset_right
alias Xw:=tsum_mul_left
alias Xx:=Nat.prime_two
alias Xy:=Nat.coprime_mul_iff_left
alias Xz:=Finset.inter_subset_left
alias X0:=decide_eq_false_iff_not
alias X1:=Nat.le_ceil
alias X2:=Nat.count_le_iff_le_nth
alias X3:=LSeries.term_of_ne_zero
alias X4:=norm_tsum_le_tsum_norm
alias X5:=le_mul_of_one_le_right
alias X6:=Real.summable_nat_rpow
alias X7:=Nat.mul_comm
alias X8:=Nat.floor_lt
alias X9:=Nat.cast_pos
alias XA:=Fintype.sum_prod_type'
alias XB:=Finset.card_le_one
alias XC:=le_add_of_nonneg_left
alias XD:=Real.rpow_mul
alias XE:=Real.exp_le_exp
alias XF:=tsum_eq_sum
alias XG:=pow_ne_zero
alias XH:=pow_le_pow_of_le_one
alias XI:=le_abs_self
alias XJ:=Nat.pow_lt_pow_right
alias XK:=Nat.mul_le_mul_right
alias XL:=Fintype.card_pos_iff
alias XM:=Finset.sum_singleton
alias XN:=Finset.powerset_univ
alias XO:=Finset.map_injective
alias XP:=Filter.Eventually.of_forall
alias XQ:=Complex.cpow_neg_one
alias XR:=Real.norm_of_nonneg
alias XS:=Real.add_one_le_exp
alias XT:=Nat.pow_le_pow_left
alias XU:=Nat.div_le_div_left
alias XV:=MulChar.star_apply'
alias XW:=MulChar.map_nonunit
alias XX:=Finset.subset_empty
alias XY:=Finset.prod_subtype
alias XZ:=Finset.erase_insert
alias Wa:=Finset.card_le_card
alias Wb:=Finset.card_eq_zero
alias Wc:=pow_dvd_pow_of_dvd
alias Wd:=one_le_two
alias We:=one_div_mul_eq_div
alias Wf:=div_lt_one
alias Wg:=abs_of_neg
alias Wh:=Real.rpow_zero
alias Wi:=Nat.sub_le
alias Wj:=Nat.log_mono_right
alias Wk:=Finset.sum_subtype
alias Wl:=Finset.prod_eq_one
alias Wm:=Finset.one_le_prod
alias Wn:=ZMod.inv_coe_unit
alias Wo:=Real.rpow_neg_one
alias Wp:=Real.pi_pos
alias Wq:=Nat.succ_le_of_lt
alias Wr:=Nat.le_of_lt_succ
alias Ws:=Nat.dvd_prime_pow
alias Wt:=NNReal.coe_nonneg
alias Wu:=Function.comp_def
alias Wv:=Fintype.sum_sigma
alias Ww:=Finset.sum_sigma'
alias Wx:=Finset.card_range
alias Wy:=continuous_const
alias Wz:=Nat.dvd_add_left
alias W0:=Finset.sum_union
alias W1:=Finset.sum_nbij'
alias W2:=Finset.prod_comm
alias W3:=Complex.mul_conj
section
namespace OMA.R_oeis_a244266_R1
open Finset
def H1 : Prop :=
  ∀ t : ℕ, 1 < t → ∃ k : ℕ, 0 < k ∧ ∀ H T : Finset ℕ, k ≤ H.card →
    Disjoint H T → ∀ v : ℕ → ℕ,
    (∀ p : ℕ, p.Prime → (∀ h ∈ H, ¬p ∣ v p+h) ∧ (∀ z ∈ T, ¬p^2 ∣ v p+z)) →
    ∀ F X : ℕ, ∃ n : ℕ, X < n ∧ (∀ p : ℕ, p.Prime → p ≤ F → n ≡ v p [MOD p^2]) ∧
      t ≤ (H.filter (λ h ↦ (n+h).Prime)).card ∧ ∀ z ∈ T, Squarefree (n+z)
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ (H T : Finset ℕ) (D F : ℕ) (v : ℕ → ℕ),
    k ≤ H.card ∧ Disjoint H T ∧
    (∀ p : ℕ, p.Prime → (∀ h ∈ H, ¬p ∣ v p+h) ∧ (∀ z ∈ T, ¬p^2 ∣ v p+z)) ∧
    (∀ h ∈ H, h ≤ D ∧ 4 ∣ h) ∧
    (∀ u ≤ D, u ∉ H → ∃ q : ℕ, q.Prime ∧ q ≤ F ∧ q ∣ v q+u) ∧
    (∀ a ∈ H, ∀ b ∈ H, a ≠ b → ∃ z ∈ T, a+b=2*z ∧ 2 ∣ z)
private theorem count_window {a b : ℕ} (b0 : a ≤ b) :
    Nat.count Nat.Prime (b+1) =
      Nat.count Nat.Prime a + ((Finset.Icc a b).filter Nat.Prime).card := by
  let L := (Finset.range a).filter Nat.Prime
  let R := (Finset.Icc a b).filter Nat.Prime
  have split : (Finset.range (b+1)).filter Nat.Prime = L ∪ R := by
    ext x
    simp only [L,R,Finset.mem_filter,Finset.mem_union,Finset.mem_range,Finset.mem_Icc]
    constructor
    · rintro ⟨hx,hp⟩
      rcases lt_or_ge x a with h|h
      · exact Or.inl ⟨h,hp⟩
      · exact Or.inr ⟨⟨h,by omega⟩,hp⟩
    · rintro (⟨hx,hp⟩|⟨⟨_,hx⟩,hp⟩) <;> exact ⟨by omega,hp⟩
  have disjoint : Disjoint L R := by
    apply ZE.mpr
    intro x hL hR
    simp only [L,R,Finset.mem_filter,Finset.mem_range,Finset.mem_Icc] at hL hR
    omega
  rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range,split,
    Xj disjoint]
theorem consecutive_primes_of_card {a b m : ℕ}
    (h : m+1 ≤ ((Finset.Icc a b).filter Nat.Prime).card) :
    ∃ n : ℕ, 0 < n ∧ (∀ i ≤ m, a ≤ Nat.nth Nat.Prime (n+i-1) ∧ Nat.nth Nat.Prime (n+i-1) ≤ b) ∧
      ∀ L, Nat.nth Nat.Prime L < a → L < n := by
  have b0 : a ≤ b := by
    by_contra! q3
    have empty : Finset.Icc a b = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have := Finset.mem_Icc.mp hx
      omega
    simp [empty] at h
  have counted := count_window b0
  refine ⟨Nat.count Nat.Prime a+1,by omega,?_,?_⟩
  · intro i hi
    have leIndex : Nat.count Nat.Prime a ≤ (Nat.count Nat.Prime a+1)+i-1 := by omega
    have ltIndex : (Nat.count Nat.Prime a+1)+i-1 < Nat.count Nat.Prime (b+1) := by omega
    exact ⟨(X2 Nat.infinite_setOfPred_prime).mp leIndex,
      Wr (Nat.nth_lt_of_lt_count ltIndex)⟩
  · intro L hL
    have : L < Nat.count Nat.Prime a := by
      by_contra! an
      exact (not_le_of_gt hL) ((X2 Nat.infinite_setOfPred_prime).mp an)
    omega
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a244266.main := by
  intro sieve shape m hm
  obtain ⟨k,hk,dk⟩ := sieve (m+1) (by omega)
  obtain ⟨H,T,D,F,v,pd,y5,hv,hH,fw,cz⟩ := shape k hk
  apply Set.infinite_of_forall_exists_gt
  intro L
  obtain ⟨n,hn,hr,c6,hs⟩ := dk H T pd y5 v hv F (Nat.nth Nat.Prime L+F+3)
  let Q := H.filter (λ h ↦ (n+h).Prime)
  have a8 : Q.image (λ h ↦ n+h) ⊆ (Icc n (n+D)).filter Nat.Prime := by
    intro x hx
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hx
    exact Qa.mpr ⟨mem_Icc.mpr ⟨by omega,Nat.add_le_add_left (hH h (Qa.mp hh).1).1 n⟩,(Qa.mp hh).2⟩
  have hc := card_le_card a8
  rw [card_image_of_injective _ (λ {_ _} hh ↦ Nat.add_left_cancel hh)] at hc
  obtain ⟨l,hl,fp,hL⟩ := consecutive_primes_of_card (c6.trans hc)
  have locate (i : ℕ) (hi : i ≤ m) : ∃ h ∈ H, OMA.S_oeis_a244266.prime (l+i)=n+h := by
    let x := Nat.nth Nat.Prime (l+i-1)
    have hx : x.Prime := Zv Nat.infinite_setOfPred_prime _
    have hb : n ≤ x ∧ x ≤ n+D := fp i hi
    let u := x-n
    have hu : n+u=x := by dsimp [u]; omega
    refine ⟨u,?_,hu.symm⟩
    by_contra os
    obtain ⟨q,hq,ny,hd⟩ := fw u (by dsimp [u]; omega) os
    have congr := ((hr q hq ny).of_dvd (Z3 q (by decide : 2≠0))).add_right u
    have hh : q ∣ x := by rwa [← hu,Nat.ModEq.dvd_iff congr (dvd_refl q)]
    rcases (Nat.dvd_prime hx).mp hh with hh|hh
    · exact hq.ne_one hh
    · omega
  refine ⟨l,⟨hl,?_⟩,hL L (by omega)⟩
  intro i hi j hj
  obtain ⟨a,ha,e₁⟩ := locate i hi
  obtain ⟨b,hb,e₂⟩ := locate j hj
  have hp : (n+a).Prime := e₁ ▸ Zv Nat.infinite_setOfPred_prime _
  have ft : ¬2 ∣ n+a := λ hd ↦ (by omega : n+a≠2) ((Nat.prime_dvd_prime_iff_eq Xx hp).mp hd).symm
  rw [e₁,e₂]
  by_cases he : a=b
  · subst b
    rw [← two_mul,squarefree_mul_iff]
    exact ⟨Xx.prime.irreducible.isRelPrime_iff_not_dvd.mpr ft,Nat.prime_two.squarefree,hp.squarefree⟩
  · obtain ⟨z,hz,sw,tz⟩ := cz a ha b hb he
    have ai := (hH a ha).2
    have ff : ¬2 ∣ n+z := by omega
    rw [show (n+a)+(n+b)=2*(n+z) by omega,squarefree_mul_iff]
    exact ⟨Xx.prime.irreducible.isRelPrime_iff_not_dvd.mpr ff,Nat.prime_two.squarefree,hs z hz⟩
end OMA.R_oeis_a244266_R1
end
section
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
variable {ι : Type*}
variable {E : Type*}
variable {β : Type*}
variable {α : Type*}
variable {Q X q n N L k r p W d ν : ℕ}
variable {x M A a b m z t P c R D ε B K σ y h C l : ℝ}
variable {T : Finset ℕ}
variable {s : ℂ}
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
   divMult (k+1) n = ∑ d ∈ n.divisors, divMult k d:= by
 simp only [divMult, pow_succ, ArithmeticFunction.mul_zeta_apply]
lemma divisorPair_embedding (Q : ℕ) :
    let s := (IccF 1 Q).sigma λ q ↦ q.divisors
    let e := λ x : (a : ℕ) × ℕ ↦ (x.2, x.1/x.2)
    (∀ x ∈ s, e x ∈ (IccF 1 Q) ×ˢ (IccF 1 Q)) ∧ Set.InjOn e s := by
 classical
 let s:= (IccF 1 Q).sigma λ q ↦ q.divisors
 let t:= (IccF 1 Q) ×ˢ (IccF 1 Q)
 let e:(a:ℕ) × ℕ → ℕ × ℕ:= λ x ↦ (x.2, x.1/x.2)
 constructor
 ·
    rintro ⟨q,d⟩ hx
    obtain ⟨hq, hd⟩:= Ze.mp hx
    obtain ⟨j4,j3⟩:= memIccF.mp hq
    obtain ⟨g7,p3⟩:= Q3.mp hd
    have r6:0 < d:= Xl g7 j4
    have y4:d ≤ q:= le_of_dvdN j4 g7
    have bj:0 < q/d:= Nat.div_pos y4 r6
    exact mem_productF.mpr ⟨memIccF.mpr ⟨r6, y4.trans j3⟩,
      memIccF.mpr ⟨bj, (div_le_selfN q d).trans j3⟩⟩
 ·
    rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
    obtain ⟨hq,hd⟩:= Ze.mp hx
    obtain ⟨z9,r7⟩:= Ze.mp hy
    have pw:d = d':= congrArg Prod.fst he
    have d1:q/d = q'/d':= congrArg Prod.snd he
    have g7:d ∣ q:= (Q3.mp hd).1
    have kn:d' ∣ q':= (Q3.mp r7).1
    have ug:q = q':= by rw [← div_mul_cancelN g7, ← div_mul_cancelN kn, d1, pw]
    subst d'
    subst q'
    rfl
lemma recip_div_sum_le (f:ℕ → ℝ) (hf:∀ n, 0 ≤ f n) (Q:ℕ) :
   (∑ q ∈ IccF 1 Q, (∑ d ∈ q.divisors, f d)/(q:ℝ)) ≤
     (∑ d ∈ IccF 1 Q, f d/(d:ℝ))*(harmonic Q:ℝ):= by
 classical
 let s:= (IccF 1 Q).sigma λ q ↦ q.divisors
 let t:= (IccF 1 Q) ×ˢ (IccF 1 Q)
 let e:(a:ℕ) × ℕ → ℕ × ℕ:= λ x ↦ (x.2, x.1/x.2)
 obtain ⟨p8, p9⟩ := divisorPair_embedding Q
 have b3:(∑ q ∈ IccF 1 Q, (∑ d ∈ q.divisors, f d)/(q:ℝ)) =
     ∑ x ∈ s, f (e x).1/(e x).1/(e x).2:= by
   dsimp only [s]
   rw [Xe]
   apply sum_congr rfl
   intro q hq
   rw [sum_div]
   apply sum_congr rfl
   intro d hd
   have g7:= (Q3.mp hd).1
   dsimp only [e]
   rw [div_div, ← cast_mul, Zj g7]
 rw [b3]
 calc
   _ = ∑ x ∈ s.image e, f x.1/(x.1:ℝ)/(x.2:ℝ):= by rw [Zk p9]
   _ ≤ ∑ x ∈ t, f x.1/(x.1:ℝ)/(x.2:ℝ) :=
     Qc                             (Zx.mpr                      p8)
       (λ x _ _ ↦ Qy (Qy (hf _) (Qd _)) (Qd _))
   _ = _:= by
     simp only [t, Finset.sum_product, div_eq_mul_inv, sum_mul, mul_sum,
       harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
     rw [QW]
lemma sum_divMult_recip_le (k Q:ℕ) :
   (∑ q ∈ IccF 1 Q, (divMult k q:ℝ)/(q:ℝ)) ≤
     (harmonic Q:ℝ)^k:= by
 induction k with
 | zero =>
   by_cases hQ:Q = 0
   · subst Q; simp
   · have el := one_le_iff_ne_zeroN.mpr hQ
     simp [divMult, ArithmeticFunction.one_apply, ite_div, el]
 | succ k ih =>
   have h:= recip_div_sum_le (λ n ↦ (divMult k n:ℝ))
     (λ n ↦ Qd _) Q
   simp [divMult_succ] at ⊢
   apply h.trans
   rw [pow_succ]
   exact mulRight_le ih (by
     simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
     exact sum_nonneg λ _ _ ↦ QR.mpr (Qd _))
def residueSlice (f:ℕ → ℝ) (L U q c:ℕ):ℝ :=
 ∑ n ∈ (IocF L U).filter (λ n ↦ n % q = c), f n
def residuePrefix (f:ℕ → ℝ) (Y q c:ℕ):ℝ :=
 residueSlice f 0 Y q c
def endptError (x:ℝ) (q:ℕ):NNReal :=
 (rangeF q).sup λ c ↦ if Nat.Coprime c q then
   NNReal.mk (|residuePrefix mangoldt ⌊x⌋₊ q c-x/q.totient|)
     (Qg _) else 0
lemma endptClassError_le (X:ℕ) {q c:ℕ} (hc:c < q) (a2:Nat.Coprime c q) :
   |residuePrefix mangoldt X q c-(X:ℝ)/q.totient| ≤
     (endptError X q:ℝ):= by
 have h:= ZL (f:= λ c ↦ if Nat.Coprime c q then
   NNReal.mk (|residuePrefix mangoldt ⌊(X:ℝ)⌋₊ q c -
     (X:ℝ)/q.totient|) (Qg _) else 0) (mem_rangeF.mpr hc)
 have hr:= QP.mpr h
 simpa only [Qu a2, NNReal.coe_mk, floor_natCast, endptError] using hr
def BombieriVinogradov:Prop :=
 ∀ A:ℝ, 0 < A → ∃ b:ℝ, 0 < b ∧ ∃ M:ℝ, 0 < M ∧ ∃ x₀:ℝ, 1 < x₀ ∧
   ∀ x:ℝ, x₀ ≤ x →
     (∑ q ∈ IccF 1 ⌊x^(1/2:ℝ)*(realLog x)^(-b)⌋₊,
       (endptError x q:ℝ)) ≤ M*x*(realLog x)^(-A)
lemma harm_le_twice_log (m4:Q ≤ X) (hL:1 ≤ realLog (X:ℝ)) :
   (harmonic Q:ℝ) ≤ 2*realLog (X:ℝ):= by
 have n7:(harmonic Q:ℝ) ≤ (harmonic X:ℝ):= by
   simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
   exact Qc (Finset.range_mono m4) (by intros; positivity)
 have hh:= Zu X
 linarith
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
 have hu := (ZMod.isUnit_iff_coprime c q).mpr a2
 have he (n:ℕ):(c:ZMod q)=(n:ZMod q) ↔ n%q=c:= by
   rw [ZMod.natCast_eq_natCast_iff',Zd hc]
   exact eq_comm
 unfold primeCharPrefix
 simp_rw [mul_sum,←mul_assoc]
 rw [QW]
 simp_rw [←sum_mul,Z0 ℂ hu,he]
 simp [residuePrefix, residueSlice, sum_filter, mul_sum]
 apply sum_congr rfl
 intro n _
 split_ifs <;> simp
lemma char_error_orthogonality (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (a2:Nat.Coprime c q) :
   ∑ χ:DirChar q, χ (c:ZMod q)⁻¹*primeCharError x χ=
     (q.totient:ℂ)*((residuePrefix mangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ):= by
 classical
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hu := (ZMod.isUnit_iff_coprime c q).mpr a2
 have fh:IsUnit (c:ZMod q)⁻¹:= by
   obtain ⟨u,hu⟩:= hu
   rw [←hu,Wn]
   exact (u⁻¹).isUnit
 have ht:(q.totient:ℂ)≠0:= by exact_mod_cast ne_of_gt (Q6.mpr hq)
 simp only [primeCharError,mul_sub,sum_sub_distrib]
 rw [char_prefix_orthogonality x hq hc a2]
 simp [Finset.sum_ite_eq', MulChar.one_apply fh]
 push_cast
 field_simp
lemma endptClassError_le_char_sum (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (a2:Nat.Coprime c q) :
   |residuePrefix mangoldt ⌊x⌋₊ q c-x/q.totient|≤
     (∑ χ:DirChar q, ‖primeCharError x χ‖)/(q.totient:ℝ):= by
 have m7:(0:ℝ)<q.totient:= by exact_mod_cast Q6.mpr hq
 apply (le_div_iff₀ m7).mpr
 have hh:= char_error_orthogonality x hq hc a2
 calc
   _ = ‖(q.totient:ℂ)*((residuePrefix mangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ)‖:= by
     rw [norm_mul,Complex.norm_natCast,norm_real,norm_eq_absR,mul_comm]
   _ = ‖∑ χ:DirChar q, χ (c:ZMod q)⁻¹*primeCharError x χ‖:= congrArg norm hh.symm
   _ ≤ ∑ χ:DirChar q, ‖χ (c:ZMod q)⁻¹*primeCharError x χ‖:= Q9 _ _
   _ ≤ _:= by
     apply Qf
     intro χ _
     rw [norm_mul]
     exact Z7 (norm_nonneg _) (χ.norm_le_one _)
def charMeanError (x:ℝ) (q:ℕ):ℝ :=
 (∑ χ:DirChar q, ‖primeCharError x χ‖)/(q.totient:ℝ)
lemma charMeanError_nonneg (x:ℝ) (q:ℕ):0≤charMeanError x q:= by
 unfold charMeanError
 positivity
lemma endptError_le_charMeanError (x:ℝ) {q:ℕ} (hq:0<q) :
   (endptError x q:ℝ)≤charMeanError x q:= by
 change (endptError x q:ℝ)≤(⟨charMeanError x q,charMeanError_nonneg x q⟩:NNReal)
 apply QP.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with a2
 · exact QP.mp (endptClassError_le_char_sum x hq (mem_rangeF.mp hc) a2)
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
   obtain ⟨ct,ol,oj⟩:= Qa.mp hn
   obtain ⟨p,k,hp,_hk,x9⟩:= ArithmeticFunction.vonMangoldt_ne_zero_iff.mp oj
   have a3 := Nat.prime_iff.mpr hp
   have qa:p∣q:= by
     by_contra hd
     have hc:= (a3.coprime_iff_not_dvd).mpr hd
     exact ol (x9 ▸ hc.pow_left k)
   have pb:k≤Nat.log 2 X:= by
     apply Nat.le_log_of_pow_le (by norm_num:1<2)
     calc
       2^k≤p^k:= XT a3.two_le k
       _ = n:= x9
       _ ≤ X:= (memIocF.mp ct).2
   apply Q3.mpr
   refine ⟨?_,XG _ (ne_of_gt hq)⟩
   rw [←x9]
   exact (Wc qa k).trans (pow_dvd_pow q pb)
 calc
   _ ≤ ∑ n∈(q^(Nat.log 2 X)).divisors,mangoldt n :=
     Qc a8 (λ _ _ _ ↦ vonMangoldt_nonneg)
   _ = realLog ((q^(Nat.log 2 X):ℕ):ℝ):= ArithmeticFunction.vonMangoldt_sum
   _ = _:= by rw [ZX,log_powR]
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
 have fn (n:ℕ) (hn:Nat.Coprime n q) :
     χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q):= by
   simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
 have a7 (n:ℕ) (hn:¬Nat.Coprime n q):χ (n:ZMod q)=0 :=
   χ.map_nonunit (λ h ↦ hn ((ZMod.isUnit_iff_coprime n q).mp h))
 calc
   _ = ‖∑ n∈IocF 0 ⌊x⌋₊,(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
       (mangoldt n:ℂ)‖:= by
     congr 1
     simp only [primeCharPrefix,sub_mul,sum_sub_distrib]
   _ ≤ ∑ n∈IocF 0 ⌊x⌋₊,‖(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
       (mangoldt n:ℂ)‖:= Q9 _ _
   _ ≤ ∑ n∈(IocF 0 ⌊x⌋₊).filter (λ n ↦ ¬Nat.Coprime n q),mangoldt n:= by
     rw [sum_filter]
     apply Qf
     intro n _
     by_cases hn:Nat.Coprime n q
     · simp [hn,fn n hn]
     · simp [Qu hn, a7 n hn, norm_mul, norm_neg, norm_real, norm_eq_absR, Qh vonMangoldt_nonneg]
       exact Z7 vonMangoldt_nonneg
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
 have hn:= Qo (primeCharError x χ.primitiveCharacter)
   (primeCharError x χ-primeCharError x χ.primitiveCharacter)
 rw [add_sub_cancel] at hn
 exact hn.trans (add_le_add_right (primeCharError_prim_difference x hq χ) _)
lemma charMeanError_le_prim_average (x:ℝ) {q:ℕ} (hq:0<q) :
   charMeanError x q≤
     (∑ χ:DirChar q,‖primeCharError x χ.primitiveCharacter‖)/(q.totient:ℝ)+
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have m7:(0:ℝ)<q.totient:= by exact_mod_cast Q6.mpr hq
 have c6:Fintype.card (DirChar q)=q.totient:= by
   simpa only [Zt] using
     DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
 unfold charMeanError
 calc
   _ ≤ (∑ χ:DirChar q,(‖primeCharError x χ.primitiveCharacter‖+
       (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q))/(q.totient:ℝ) :=
     divRight_le (Qf (λ χ _ ↦ primeCharError_le_prim x hq χ)) m7.le
   _ = _:= by
     rw [sum_add_distrib,sum_const,card_univ,c6,nsmul_eq_mul,add_div]
     congr 1
     exact mul_div_cancel_left₀ _ m7.ne'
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
 have m0 (χ:DirChar q):lift (i χ)=χ:= by
   dsimp [lift,i]
   rw [dif_pos χ.conductor_dvd_level,DirichletCharacter.changeLevel_primitiveCharacter]
 have hi:Injective i:= by
   intro χ ψ h
   simpa only [m0] using congrArg lift h
 let S:= q.divisors.sigma (λ d ↦
   (univF:Finset (DirChar d)).filter DirichletCharacter.IsPrimitive)
 have a8:univF.image i⊆S:= by
   intro p hp
   obtain ⟨χ,_,rfl⟩:= mem_imageF.mp hp
   exact Ze.mpr ⟨Q3.mpr ⟨χ.conductor_dvd_level,ne_of_gt hq⟩,
     Qa.mpr ⟨mem_univF _,χ.primitiveCharacter_isPrimitive⟩⟩
 calc
   _ = ∑ p∈univF.image i,‖primeCharError x p.2‖:= by rw [Zk (λ _ _ _ _ h ↦ hi h)]
   _ ≤ ∑ p∈S,‖primeCharError x p.2‖ :=
     Qc a8 (λ _ _ _ ↦ norm_nonneg _)
   _ = _:= by rw [Xe]; rfl
lemma endptError_le_prim_conds (x:ℝ) {q:ℕ} (hq:0<q) :
   (endptError x q:ℝ)≤(∑ d∈q.divisors,primErrorMass x d)/(q.totient:ℝ)+
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 apply (endptError_le_charMeanError x hq).trans
 apply (charMeanError_le_prim_average x hq).trans
 exact add_le_add_left (divRight_le (induced_prim_sum_le x hq) (Qd _)) _
lemma nat_le_card_divs_mul_phi (q:ℕ):q≤q.divisors.card*q.totient:= by
 calc
   q = ∑ d∈q.divisors,d.totient:= (Nat.sum_totient q).symm
   _ ≤ ∑ _d∈q.divisors,q.totient:= by
     apply Qf
     intro d hd
     exact le_of_dvdN (Q6.mpr (pos_of_ne_zeroN (Q3.mp hd).2))
       (Nat.totient_dvd_of_dvd (Q3.mp hd).1)
   _ = _:= by simp
lemma divMult_two (q:ℕ):divMult 2 q=q.divisors.card:= by
 rw [show 2=1+1 from rfl,divMult_succ]
 calc
   _ = ∑ _d∈q.divisors,1:= by
     apply sum_congr rfl
     intro d hd
     simp [divMult,Xb
       (Xl (Q3.mp hd).1 (pos_of_ne_zeroN (Q3.mp hd).2)).ne']
   _ = _:= by simp
lemma sum_phi_recip_le (Q:ℕ) :
   (∑ q∈IccF 1 Q,(1:ℝ)/(q.totient:ℝ))≤(harmonic Q:ℝ)^2:= by
 apply le_trans (Qf (g:=fun q => (divMult 2 q:ℝ)/(q:ℝ)) ?_)
   (sum_divMult_recip_le 2 Q)
 intro q hq
 have p3:(0:ℝ)<q:= by exact_mod_cast (memIccF.mp hq).1
 have hp:(0:ℝ)<q.totient:= by exact_mod_cast Q6.mpr (memIccF.mp hq).1
 rw [divMult_two,div_le_div_iff₀ hp p3,one_mul]
 exact_mod_cast nat_le_card_divs_mul_phi q
lemma recip_phi_div_sum_le (f:ℕ → ℝ) (hf:∀ n, 0 ≤ f n) (Q:ℕ) :
   (∑ q ∈ IccF 1 Q, (∑ d ∈ q.divisors, f d)/(q.totient:ℝ)) ≤
     (∑ d ∈ IccF 1 Q, f d/(d.totient:ℝ))*(harmonic Q:ℝ)^2:= by
 classical
 let s:= (IccF 1 Q).sigma λ q ↦ q.divisors
 let t:= (IccF 1 Q) ×ˢ (IccF 1 Q)
 let e:(a:ℕ) × ℕ → ℕ × ℕ:= λ x ↦ (x.2, x.1/x.2)
 obtain ⟨p8, p9⟩ := divisorPair_embedding Q
 have b3:(∑ q ∈ IccF 1 Q, (∑ d ∈ q.divisors, f d)/(q.totient:ℝ)) ≤
     ∑ x ∈ s, f (e x).1/(e x).1.totient/(e x).2.totient:= by
   dsimp only [s]
   rw [Xe]
   apply Qf
   intro q hq
   rw [sum_div]
   apply Qf
   intro d hd
   have g7:= (Q3.mp hd).1
   have p3:0<q:= (memIccF.mp hq).1
   have r6:0<d:= Xl g7 p3
   have pf := Nat.div_pos (le_of_dvdN p3 g7) r6
   have ht:(d.totient:ℝ)*(q/d).totient≤q.totient:= by
     have hh:= Nat.totient_super_multiplicative d (q/d)
     rw [Zj g7] at hh
     exact_mod_cast hh
   dsimp only [e]
   rw [div_div]
   exact divLeft_le (hf d) (mul_pos
     (by exact_mod_cast Q6.mpr r6) (by exact_mod_cast Q6.mpr pf)) ht
 apply b3.trans
 calc
   _ = ∑ x ∈ s.image e, f x.1/(x.1.totient:ℝ)/(x.2.totient:ℝ):= by rw [Zk p9]
   _ ≤ ∑ x ∈ t, f x.1/(x.1.totient:ℝ)/(x.2.totient:ℝ) :=
     Qc                             (Zx.mpr                      p8)
       (λ x _ _ ↦ Qy (Qy (hf _) (Qd _)) (Qd _))
   _ = (∑ d∈IccF 1 Q,f d/(d.totient:ℝ))*(∑ k∈IccF 1 Q,(1:ℝ)/k.totient):= by
     simp [t, Finset.sum_product, div_eq_mul_inv, sum_mul, mul_sum]
     rw [QW]
   _ ≤ _:= mulLeft_le (sum_phi_recip_le Q)
     (sum_nonneg (λ _ _ ↦ Qy (hf _) (Qd _)))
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
           (Qd _)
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
 have ov:(moebius:ArithmeticFunction ℝ)*arithZeta=1 :=
   ArithmeticFunction.coe_moebius_mul_coe_zeta
 linear_combination
   (arithCutoff U mangoldt-mangoldt)*ov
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
 have y4:= le_of_dvdN (pos_of_ne_zeroN (Q3.mp hd).2)
   (Q3.mp hd).1
 exact Qk (by omega)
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
   have h:= Qe (Qi (a i-a j)) (hw i hi j hj)
   nlinarith
 have fi:(∑ i∈s,∑ j∈s,a j^2*w i j)=(∑ i∈s,∑ j∈s,a i^2*w i j):= by
   rw [QW]
   apply sum_congr rfl
   intro i hi
   apply sum_congr rfl
   intro j hj
   rw [hs j hj i hi]
 calc
   _ ≤ _:= hh
   _ = _:= by
     simp_rw [←sum_div,sum_add_distrib]
     rw [fi]
     simp only [mul_sum]
     ring
lemma norm_sum_smul_sq_le_gram {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   (s:Finset ι) (v:ι→E) (c:ι→ℂ) :
   ‖∑ i∈s,c i • v i‖^2≤∑ i∈s,‖c i‖^2*(∑ j∈s,‖inner ℂ (v i) (v j)‖):= by
 calc
   _ = ∑ i∈s,∑ j∈s,(conj (c i)*(c j*inner ℂ (v i) (v j))).re:= by
     rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
     simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,mul_sum,map_sum]
     rw [QW]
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
       QF (conj (c i)*(c j*inner ℂ (v i) (v j)))
   _ ≤ _:= symmetric_kernel_quad_le s (λ i ↦ ‖c i‖)
     (λ i j ↦ ‖inner ℂ (v i) (v j)‖) (λ _ _ _ _ ↦ norm_nonneg _)
     (λ i _ j _ ↦ by rw [←inner_conj_symm,Complex.norm_conj])
lemma gram_large_sieve {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   (s:Finset ι) (v:ι→E) {B:ℝ} (hB:0≤B)
   (fo:∀ i∈s,(∑ j∈s,‖inner ℂ (v i) (v j)‖)≤B) (x:E) :
   (∑ i∈s,‖inner ℂ (v i) x‖^2)≤B*‖x‖^2:= by
 let c:ι→ℂ:= λ i ↦ inner ℂ (v i) x
 let y:E:= ∑ i∈s,c i • v i
 let A:ℝ:= ∑ i∈s,‖c i‖^2
 have hA:0≤A:= sum_nonneg (λ _ _ ↦ Qi _)
 have hy:‖y‖^2≤B*A:= by
   apply (norm_sum_smul_sq_le_gram s v c).trans
   calc
     _ ≤ ∑ i∈s,‖c i‖^2*B:= Qf
       (λ i hi ↦ mulLeft_le (fo i hi) (Qi _))
     _ = B*A:= by rw [←sum_mul,mul_comm]
 have e6:inner ℂ x y=(A:ℂ):= by
   simp only [y,inner_sum,inner_smul_right,A,Complex.ofReal_sum]
   apply sum_congr rfl
   intro i _
   rw [←inner_conj_symm x (v i)]
   simpa only [Complex.normSq_eq_norm_sq,c] using W3 (inner ℂ (v i) x)
 have hn:= norm_inner_le_norm (𝕜:=ℂ) x y
 rw [e6,norm_real,norm_eq_absR,Qh hA] at hn
 have ou:A^2≤‖x‖^2*‖y‖^2:= by nlinarith [norm_nonneg x,norm_nonneg y]
 have b2:= mulLeft_le hy (Qi ‖x‖)
 change A≤B*‖x‖^2
 by_cases ji:A=0
 · rw [ji]
   exact Qe hB (Qi _)
 · apply le_of_mul_le_mul_right (a:= A) ?_ (lt_of_le_of_ne hA (Ne.symm ji))
   calc
     A*A = A^2:= by ring
     _ ≤ _:= ou.trans b2
     _ = _:= by ring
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
lemma bvExp_sub_one_lower (hx:|x|≤1/2) :
   4*|x|≤‖bvExp x-1‖:= by
 rw [bvExp,Complex.norm_exp_I_mul_ofReal_sub_one]
 have hs:|Real.pi*x|≤Real.pi/2:= by
   rw [abs_mul,Qq Wp]
   nlinarith [Wp]
 have h:= Real.mul_abs_le_abs_sin hs
 rw [abs_mul,Qq Wp] at h
 have he:2/Real.pi*(Real.pi*|x|)=2*|x|:= by field_simp
 rw [he] at h
 have v9:2*Real.pi*x/2=Real.pi*x:= by ring
 rw [v9,norm_eq_absR,abs_mul,Qq (by norm_num:(0:ℝ)<2)]
 linarith
lemma exponential_sum_bound (N:ℕ) {x:ℝ} (hx:|x|≤1/2) (c1:x≠0) :
   ‖∑ n∈rangeF N,bvExp ((n:ℝ)*x)‖≤1/(2*|x|):= by
 have ha := abs_pos.mpr c1
 have c2:= bvExp_sub_one_lower hx
 have hn := lt_of_lt_of_le (by positivity:0<4*|x|) c2
 have he:= geom_sum_mul (bvExp x) N
 have a4:= congrArg norm he
 rw [norm_mul] at a4
 have hu:‖bvExp x^N-1‖≤2:= by
   calc
     _ ≤ ‖bvExp x^N‖+‖(1:ℂ)‖:= QE _ _
     _ = 2:= by simp [norm_pow]; norm_num
 have nj:‖∑ n∈rangeF N,bvExp x^n‖*(4*|x|)≤2:= by exact (mulLeft_le c2 (norm_nonneg _)).trans (a4.trans_le hu)
 simp_rw [bvExp_nat_mul]
 apply (le_div_iff₀ (by positivity:(0:ℝ)<2*|x|)).mpr
 nlinarith
lemma recip_sum_le_harm {ι:Type*} (s:Finset ι) (t:ι→ℝ) (D:ℕ)
   (ht:∀ i∈s,1≤t i ∧ t i≤D)
   (b1:∀ i∈s,∀ j∈s,i≠j→1≤|t i-t j|) :
   (∑ i∈s,1/t i)≤(harmonic D:ℝ):= by
 classical
 let r:ι→ℕ:= λ i ↦ ⌊t i⌋₊
 have hr:∀ i∈s,r i∈IccF 1 D:= by
   intro i hi
   exact memIccF.mpr ⟨ZU (by simpa using (ht i hi).1),
     Nat.floor_le_of_le (ht i hi).2⟩
 have f1:Set.InjOn r s:= by
   intro i hi j hj he
   by_contra d9
   have h:= b1 i hi j hj d9
   have po:= Q5 (le_trans (by norm_num:(0:ℝ)≤1) (ht i hi).1)
   have ur:= Q5 (le_trans (by norm_num:(0:ℝ)≤1) (ht j hj).1)
   have pm:= Q4 (t i)
   have uo:= Q4 (t j)
   change ⌊t i⌋₊=⌊t j⌋₊ at he
   rw [he] at po pm
   rcases le_abs.mp h with h|h <;> linarith
 calc
   _ ≤ ∑ i∈s,1/(r i:ℝ):= by
     apply Qf
     intro i hi
     apply Zs
     · exact_mod_cast (memIccF.mp (hr i hi)).1
     · exact Q5 (le_trans (by norm_num:(0:ℝ)≤1) (ht i hi).1)
   _ = ∑ k∈s.image r,1/(k:ℝ):= (Zk (f:= λ k:ℕ ↦ (1:ℝ)/k) f1).symm
   _ ≤ ∑ k∈IccF 1 D,1/(k:ℝ) :=
     Qc                             (Zx.mpr                      hr)
       (λ _ _ _ ↦ by positivity)
   _ = _:= by simp [harmonic_eq_sum_Icc]
lemma recip_sum_le_scaled_harm {ι:Type*} (s:Finset ι) (t:ι→ℝ)
   {D:ℕ} (hD:0<D) (ht:∀ i∈s,1/(D:ℝ)≤t i ∧ t i≤1)
   (b1:∀ i∈s,∀ j∈s,i≠j→1/(D:ℝ)≤|t i-t j|) :
   (∑ i∈s,1/t i)≤(D:ℝ)*(harmonic D:ℝ):= by
 have m5:0<(D:ℝ):= by exact_mod_cast hD
 have hh:= recip_sum_le_harm s (λ i ↦ (D:ℝ)*t i) D
   (λ   i hi ↦  ⟨by have h:= mulLeft_le (ht i hi).1 m5.le
                    field_simp at h
                    nlinarith,
     by nlinarith [(ht i hi).2]⟩)
   (λ   i hi j hj d9 ↦  by
     rw [←mul_sub,abs_mul,Qq m5]
     have h:= (div_le_iff₀ m5).mp (b1 i hi j hj d9)
     nlinarith)
 have hm:= mulLeft_le hh m5.le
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
 exact QS.mpr ⟨by linarith,by linarith⟩
lemma bvExp_centered (x:ℝ):bvExp (bvCentered x)=bvExp x:= bvExp_sub_int _ _
lemma exponential_sum_centered (N:ℕ) (x:ℝ) :
   (∑ n∈rangeF N,bvExp ((n:ℝ)*bvCentered x))=
     ∑ n∈rangeF N,bvExp ((n:ℝ)*x):= by
 simp_rw [bvExp_nat_mul,bvExp_centered]
lemma centered_difference_separated {ι:Type*} (s:Finset ι) (θ:ι→ℝ) {D:ℕ}
   (b1:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (a:ℝ) {i j:ι} (hi:i∈s) (hj:j∈s) (d9:i≠j) :
   1/(D:ℝ)≤|bvCentered (θ i-a)-bvCentered (θ j-a)|:= by
 have h:= b1 i hi j hj d9 (⌊θ i-a+1/2⌋-⌊θ j-a+1/2⌋)
 dsimp [bvCentered]
 convert h using 2
 push_cast
 ring
lemma exponential_kernel_row_bound {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (b1:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈s) :
   (∑ j∈s,‖∑ n∈rangeF N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
     (N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by
 classical
 let t:= s.erase i
 let r:= λ j ↦ bvCentered (θ j-θ i)
 have m5:0<(D:ℝ):= by exact_mod_cast hD
 have hr:∀ j∈t,1/(D:ℝ)≤|r j|:= by
   intro j hj
   rcases mem_eraseF.mp hj with ⟨ph,pg⟩
   exact b1 j pg i hi ph ⌊θ j-θ i+1/2⌋
 have hn:∀ j∈t,r j≠0:= by
   intro j hj pj
   have h:= hr j hj
   rw [pj,ZR] at h
   exact (not_le_of_gt (QQ.mpr m5)) h
 have t0:∀ j∈t,∀ k∈t,j≠k→1/(D:ℝ)≤|r j-r k|:= by
   intro j hj k hk v8
   exact centered_difference_separated s θ b1 (θ i)
     (Zw hj) (Zw hk) v8
 have f4:∀ b:Bool,
     (∑ j∈t.filter (λ j ↦ decide (0≤r j)=b),1/|r j|)≤(D:ℝ)*(harmonic D:ℝ):= by
   intro b
   apply recip_sum_le_scaled_harm _ _ hD
   · intro j hj
     exact ⟨hr j ((Qa.mp hj).1),(abs_bvCentered_le _).trans (by norm_num)⟩
   · intro j hj k hk v8
     have h:= t0 j ((Qa.mp hj).1) k ((Qa.mp hk).1) v8
     have di:= (Qa.mp hj).2
     have dh:= (Qa.mp hk).2
     cases b <;> simp only [X0,decide_eq_true_eq,not_le] at di dh
     · simpa only [Wg di,Wg dh,neg_sub_neg,abs_sub_comm] using h
     · simpa only [Qh di,Qh dh] using h
 have tj:(∑ j∈t,1/|r j|)≤2*(D:ℝ)*(harmonic D:ℝ):= by
   have hp:= f4 true
   have hm:= f4 false
   simp only [decide_eq_true_eq,X0] at hp hm
   have he:= Finset.sum_filter_add_sum_filter_not t (λ j ↦ 0≤r j) (λ j ↦ 1/|r j|)
   linarith
 have tk:(∑   j∈t,‖∑ n∈rangeF N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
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
 rw [←ZD _ _ hi]
 have hd:‖∑ n∈rangeF N,bvExp ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):= by simp
 rw [hd]
 linarith
def bvExponentialVector (N:ℕ) (θ:ℝ):EuclideanSpace ℂ (Fin N) :=
 WithLp.toLp 2 (λ n ↦ bvExp (-((n:ℕ):ℝ)*θ))
lemma inner_bvExponentialVector (N:ℕ) (θ η:ℝ) :
   inner ℂ (bvExponentialVector N θ) (bvExponentialVector N η)=
     ∑ n∈rangeF N,bvExp ((n:ℝ)*(θ-η)):= by
 simp only [Xd,RCLike.inner_apply,bvExponentialVector]
 simp_rw [mul_comm (bvExp _)]
 simp_rw [conj_bvExp,←bvExp_add]
 have he:∀ n:Fin N,-(-((n:ℕ):ℝ)*θ)+(-((n:ℕ):ℝ)*η)=((n:ℕ):ℝ)*(θ-η):= by
   intro n
   ring
 simp_rw [he]
 exact Qm (λ n:ℕ ↦ bvExp ((n:ℝ)*(θ-η))) N
lemma inner_bvExponentialVector_coeffs (N:ℕ) (θ:ℝ) (a:Fin N→ℂ) :
   inner ℂ (bvExponentialVector N θ) (WithLp.toLp 2 a)=
     ∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*θ):= by
 simp only [Xd,RCLike.inner_apply,bvExponentialVector]
 apply sum_congr rfl
 intro n _
 rw [conj_bvExp]
 congr 2
 ring
lemma additive_large_sieve {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (b1:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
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
     (λ   j hj k hk v8 m ↦  by
       have h:= b1 j hj k hk v8 (-m)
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
 rw [Rat.cast_def,abs_div,Qq (by exact_mod_cast r.den_pos:(0:ℝ)<r.den)]
 exact divRight_le ha (Qd _)
lemma rational_frequency_separation {r t:ℚ} {Q:ℕ} (hr:0≤r ∧ r<1) (ht:0≤t ∧ t<1) (cf:r≠t)
   (nv:r.den≤Q) (nk:t.den≤Q) (m:ℤ) :
   1/((Q^2:ℕ):ℝ)≤|(r:ℝ)-(t:ℝ)-m|:= by
 have ni:r-t-(m:ℚ)≠0:= by
   intro he
   have db:m=0:= by
     have d8:(-1:ℚ)<(m:ℚ):= by linarith [hr.1,ht.2]
     have n1:(m:ℚ)<1:= by linarith [ht.1,hr.2]
     have h1:(-1:ℤ) < m:= by exact_mod_cast d8
     have h2:m<1:= by exact_mod_cast n1
     omega
   simp only [db,Int.cast_zero,sub_zero,sub_eq_zero] at he
   exact cf he
 have hd:(r-t-(m:ℚ)).den≤Q^2:= by
   rw [Rat.sub_intCast_den]
   calc
     _ ≤ r.den*t.den:= le_of_dvdN (mul_posN r.den_pos t.den_pos) (Rat.sub_den_dvd _ _)
     _ ≤ Q*Q:= Nat.mul_le_mul nv nk
     _ = _:= by ring
 have hl:= rat_abs_lower (r-t-(m:ℚ)) ni
 push_cast at hl
 exact (Zs
   (by exact_mod_cast (r-t-(m:ℚ)).den_pos:(0:ℝ)<(r-t-(m:ℚ)).den)
   (by exact_mod_cast hd)).trans hl
lemma rational_additive_large_sieve (s:Finset ℚ) {Q:ℕ} (hQ:0<Q)
   (hs:∀ r∈s,0≤r ∧ r<1 ∧ r.den≤Q) (N:ℕ) (a:Fin N→ℂ) :
   (∑ r∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(r:ℝ))‖^2)≤
     ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):= by
 have h:= additive_large_sieve s (λ r ↦ (r:ℝ)) (pow_pos hQ 2)
   (λ   r hr t ht cf m ↦  rational_frequency_separation
     ⟨(hs r hr).1,(hs r hr).2.1⟩ ⟨(hs t ht).1,(hs t ht).2.1⟩ cf
     (hs r hr).2.2 (hs t ht).2.2 m) N a
 simpa only [ZX] using h
lemma conj_stdAddChar (a:ZMod q) :
   conj (ZMod.stdAddChar a)=ZMod.stdAddChar (-a):= by
 rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
 exact Circle.coe_inv_eq_conj (ZMod.toCircle a) |>.symm
lemma conj_gaussSum_eq_dft_inverse (χ:DirChar q) :
   conj (gaussSum χ ZMod.stdAddChar)=ZMod.dft (χ⁻¹:DirChar q) 1:= by
 simp [gaussSum, map_sum, map_mul, ZMod.dft_apply, smul_eq_mul]
 apply sum_congr rfl
 intro a _
 rw [conj_stdAddChar]
 have h:conj (χ a)=(χ⁻¹) a:= XV χ a
 rw [h,mul_comm]
lemma prim_gauss_mul_conjugate {χ:DirChar q} (hχ:χ.IsPrimitive) :
   gaussSum χ ZMod.stdAddChar*conj (gaussSum χ ZMod.stdAddChar)=(q:ℂ):= by
 have hf:ZMod.dft χ=(λ k ↦ χ⁻¹ (-k)*gaussSum χ ZMod.stdAddChar):= by
   funext k
   exact hχ.fourierTransform_eq_inv_mul_gaussSum k
 have hh:= congrFun (ZMod.dft_dft χ) (-1)
 rw [hf,ZMod.dft_mul_const,ZMod.dft_comp_neg] at hh
 simp [smul_eq_mul] at hh
 rw [conj_gaussSum_eq_dft_inverse,mul_comm]
 exact hh
lemma prim_gauss_norm_sq {χ:DirChar q} (hχ:χ.IsPrimitive):‖gaussSum χ ZMod.stdAddChar‖^2=(q:ℝ):= by
 have h:= prim_gauss_mul_conjugate hχ
 rw [W3,Complex.normSq_eq_norm_sq] at h
 exact_mod_cast h
def charUnitVector {q:ℕ} [NeZero q] (u:(ZMod q)ˣ) :
   EuclideanSpace ℂ (DirChar q):= WithLp.toLp 2 (λ χ ↦ χ u)
lemma conj_char_unit (χ:DirChar q) (u:(ZMod q)ˣ) :
   conj (χ u)=χ (u.val⁻¹):= by
 change star (χ (u:ZMod q))=_
 rw [XV,MulChar.inv_apply,Ring.inverse_unit,Wn]
lemma inner_charUnitVector (u v:(ZMod q)ˣ) :
   inner ℂ (charUnitVector u) (charUnitVector v)=if u=v then (q.totient:ℂ) else 0:= by
 classical
 simp only [Xd,RCLike.inner_apply,charUnitVector]
 simp_rw [conj_char_unit]
 have he:(∑ χ:DirChar q,χ v*χ (u.val⁻¹))=
     ∑ χ:DirChar q,χ (u.val⁻¹)*χ v:= by
   apply sum_congr rfl
   intro χ _
   rw [mul_comm]
 rw [he,Z0 ℂ u.isUnit]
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
def modularFourierSum (a:Fin N→ℂ) (u:ZMod q):ℂ :=
 ∑ n:Fin N,a n*ZMod.stdAddChar (((n:ℕ):ZMod q)*u)
lemma prim_inverse {q:ℕ} {χ:DirChar q} (hχ:χ.IsPrimitive) :
   (χ⁻¹).IsPrimitive:= by
 change (χ⁻¹).conductor=q
 rw [DirichletCharacter.conductor_inv]
 exact hχ
lemma multiply_sum_units (χ:DirChar q) (f:ZMod q→ℂ) :
   (∑ x:ZMod q,χ x*f x)=∑ u:(ZMod q)ˣ,χ u*f u:= by
 symm
 apply Fintype.sum_of_injective Units.val ZH
 · intro x hx
   have hu:¬IsUnit x:= by
     rintro ⟨u,rfl⟩
     exact hx ⟨u,rfl⟩
   rw [XW _ hu,zero_mul]
 · intro u
   rfl
lemma prim_char_gauss_expansion (a:Fin N→ℂ) {χ:DirChar q} (hχ:χ.IsPrimitive) :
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
     rw [QW]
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
lemma prim_char_energy_le (a:Fin N→ℂ) :
   (q:ℝ)/(q.totient:ℝ)*
       (∑ χ∈(univF:Finset (DirChar q)).filter (λ χ ↦ χ.IsPrimitive),
         ‖seqCharSum a χ‖^2)≤
     ∑ u:(ZMod q)ˣ,‖modularFourierSum (q:=q) a (u:ZMod q)‖^2:= by
 classical
 have hφ:(0:ℝ)<q.totient:= by exact_mod_cast Q6.mpr (NeZero.pos q)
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
       have hp:= (Qa.mp hχ).2
       have h:= congrArg (λ z:ℂ ↦ ‖z‖^2) (prim_char_gauss_expansion a hp)
       rwa [norm_mul,mul_pow,prim_gauss_norm_sq (prim_inverse hp)] at h
     _ ≤ ∑ χ:DirChar q,‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2 :=
       Qc (QK _ _) (λ _ _ _ ↦ Qi _)
     _ = ∑ χ:DirChar q,‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*χ u‖^2:= by
       exact Fintype.sum_bijective (λ χ:DirChar q ↦ χ⁻¹)
         inv_involutive.bijective _ _ (λ _ ↦ rfl)
     _ ≤ _:= char_transf_bound _
 rw [div_mul_eq_mul_div]
 exact (div_le_iff₀ hφ).mpr (by simpa only [mul_comm] using hs)
def unitFrequency (u:(ZMod q)ˣ):ℚ:= (u.val.val:ℚ)/q
lemma unitFrequency_den (u:(ZMod q)ˣ):(unitFrequency u).den=q:= by
 have hc:Nat.Coprime u.val.val q:= (ZMod.isUnit_iff_coprime _ _).mp
   (by simpa only [ZMod.natCast_zmod_val] using u.isUnit)
 have he:unitFrequency u=Rat.divInt (u.val.val:ℤ) (q:ℤ):= by
   rw [Rat.divInt_eq_div]
   simp only [unitFrequency,Int.cast_natCast]
 rw [he,Rat.den_divInt]
 simp only [Qk (Int.natCast_ne_zero.mpr (NeZero.ne q)), Int.natAbs_natCast,
   Int.gcd_natCast_natCast,hc.symm.gcd_eq_one,Nat.div_one]
lemma unitFrequency_bounds (u:(ZMod q)ˣ) :
   0≤unitFrequency u ∧ unitFrequency u<1:= by
 have hq:(0:ℚ)<q:= by exact_mod_cast NeZero.pos q
 exact ⟨Qy (Qd _) hq.le,(Wf hq).mpr (by exact_mod_cast ZMod.val_lt u.val)⟩
def fareyFrequency (x:Σ q:Fin Q,(ZMod (q.val+1))ˣ):ℚ:= unitFrequency x.2
lemma fareyFrequency_injective (Q:ℕ) :
   Injective (fareyFrequency (Q:=Q)):= by
 rintro ⟨q,u⟩ ⟨r,v⟩ he
 have hd:= congrArg Rat.den he
 simp only [fareyFrequency,unitFrequency_den] at hd
 have z8:q=r:= Fin.ext (by omega)
 subst r
 have hv:u=v:= by
   apply ZH
   apply ZMod.val_injective
   have hq:((q.val+1:ℕ):ℚ)≠0:= by positivity
   have g6:= (div_left_inj' hq).mp he
   exact_mod_cast g6
 subst v
 rfl
lemma modularFourierSum_eq_bvExp (a:Fin N→ℂ) (u:(ZMod q)ˣ) :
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
   simp [zero_pow (by decide:2≠0)]
   positivity
 have o3:0<Q:= pos_of_ne_zeroN hQ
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
     rw [Zk (fareyFrequency_injective Q).injOn,Wv]
     apply sum_congr rfl
     intro q _
     apply sum_congr rfl
     intro u _
     rw [modularFourierSum_eq_bvExp]
     rfl
   _ ≤ _:= rational_additive_large_sieve s o3 hs N a
lemma wted_sum_mul_sq_le {ι:Type*} (s:Finset ι) (w f g:ι→ℝ)
   (hw:∀ i∈s,0≤w i) :
   (∑ i∈s,w i*(f i*g i))^2≤(∑ i∈s,w i*f i^2)*(∑ i∈s,w i*g i^2):= by
 apply Z6
 · intro i hi
   exact Qe (hw i hi) (Qi _)
 · intro i hi
   exact Qe (hw i hi) (Qi _)
 · intro i _
   exact le_of_eq (by ring)
def primCharMean (Q:ℕ)
   (f:(q:Fin Q)→DirChar (q.val+1)→ℝ):ℝ :=
 ∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
   ∑ χ∈(univF:Finset (DirChar (q.val+1))).filter (λ χ↦ χ.IsPrimitive),f q χ
lemma primCharMean_nonneg (f:(q:Fin Q)→DirChar (q.val+1)→ℝ)
   (hf:∀ q χ,0≤f q χ):0≤primCharMean Q f:= by
 apply sum_nonneg
 intro q _
 exact Qe (by positivity) (sum_nonneg (λ χ _ ↦ hf q χ))
lemma primCharMean_cauchy (f g:(q:Fin Q)→DirChar (q.val+1)→ℝ) :
   (primCharMean Q (λ q χ↦ f q χ*g q χ))^2≤
     primCharMean Q (λ q χ↦ f q χ^2)*
     primCharMean Q (λ q χ↦ g q χ^2):= by
 classical
 let w:(Σ q:Fin Q,DirChar (q.val+1))→ℝ:= λ x ↦
   if x.2.IsPrimitive then ((x.1.val+1:ℕ):ℝ)/((x.1.val+1).totient:ℝ) else 0
 have hw (x:Σ q:Fin Q,DirChar (q.val+1)):0≤w x:= by
   dsimp [w]
   split <;> positivity
 have b3   (a:(q:Fin Q)→DirChar (q.val+1)→ℝ) :
     (∑ x:Σ q:Fin Q,DirChar (q.val+1),w x*a x.1 x.2)=
       primCharMean Q a:= by
   rw [Wv]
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
 rw [←b3 (λ q χ↦ f q χ*g q χ),←b3 (λ q χ↦ f q χ^2),
   ←b3 (λ q χ↦ g q χ^2)]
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
   (b1:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈s) :
   (∑ j∈s.erase i,‖∑ n∈rangeF N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
     (D:ℝ)*(harmonic D:ℝ):= by
 have h:=exponential_kernel_row_bound s θ hD b1 N hi
 rw [←ZD _ _ hi] at h
 have hd:‖∑ n∈rangeF N,bvExp ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):= by simp
 rw [hd] at h
 linarith
lemma residue_frequency_separation {a b:ZMod q} (b0:a≠b) (m:ℤ) :
   1/(q:ℝ)≤|(a.val:ℝ)/q-(b.val:ℝ)/q-m|:= by
 have hz:(a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)≠0:= by
   intro he
   have h:=congrArg (λ t:ℤ ↦ (t:ZMod q)) he
   simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul,ZMod.natCast_self,mul_zero,
     sub_zero,Int.cast_zero,ZMod.natCast_zmod_val] at h
   exact b0 (sub_eq_zero.mp h)
 have y1:(1:ℝ)≤|(((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℝ)|:= by exact_mod_cast Int.one_le_abs hz
 have hq:(0:ℝ)<q:= by exact_mod_cast NeZero.pos q
 have he:(a.val:ℝ)/q-(b.val:ℝ)/q-m=
     ((((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℤ):ℝ)/(q:ℝ):= by
   push_cast
   field_simp
 rw [he,abs_div,Qq hq]
 simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using
   divRight_le y1 hq.le
lemma modularFourierSum_one (u:ZMod q) :
   modularFourierSum (q:=q) (λ _:Fin N↦ 1) u=
     ∑ n∈rangeF N,bvExp ((n:ℝ)*((u.val:ℝ)/q)):= by
 unfold modularFourierSum
 rw [←Qm]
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
     (λ _ _ _ _ b4 m ↦ residue_frequency_separation b4 m) N (mem_univF (0:ZMod q))
   simpa only [θ,ZMod.val_zero,cast_zero,zero_div,sub_zero,f] using h
 have hu:univF.image (λ u:(ZMod q)ˣ↦ (u:ZMod q))⊆(univF:Finset (ZMod q)).erase 0:= by
   intro x hx
   obtain ⟨u,_,rfl⟩:=mem_imageF.mp hx
   exact mem_eraseF.mpr ⟨Units.ne_zero u,mem_univF _⟩
 have hg:=prim_char_gauss_expansion (λ _:Fin N↦ 1) hχ
 have a4:‖gaussSum    (χ⁻¹) ZMod.stdAddChar‖*
     ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤(q:ℝ)*(harmonic q:ℝ):= by
   calc
     _ = ‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) (λ _:Fin N↦ 1) (u:ZMod q)*(χ⁻¹) u‖:= by
       simpa only [norm_mul,seqCharSum,one_mul] using congrArg norm hg
     _ ≤ ∑ u:(ZMod q)ˣ,‖modularFourierSum (q:=q) (λ _:Fin N↦ 1) (u:ZMod q)*(χ⁻¹) u‖:= Q9 _ _
     _ ≤ ∑ u:(ZMod q)ˣ,f (u:ZMod q):= by
       apply Qf
       intro u _
       rw [norm_mul,modularFourierSum_one]
       exact Q0 (norm_nonneg _) ((χ⁻¹).norm_le_one _)
     _ = ∑ x∈univF.image (λ u:(ZMod q)ˣ↦ (u:ZMod q)),f x:= by rw [Zk ZH.injOn]
     _ ≤ ∑ x∈(univF:Finset (ZMod q)).erase 0,f x :=
       Qc hu (λ _ _ _ ↦ norm_nonneg _)
     _ ≤ _:= hr
 have pt:‖gaussSum (χ⁻¹) ZMod.stdAddChar‖=sqrtR q:= by
   have hs:=prim_gauss_norm_sq (prim_inverse hχ)
   rw [←hs,Real.sqrt_sq (norm_nonneg _)]
 rw [pt] at a4
 have u5:(sqrtR (q:ℝ))^2=(q:ℝ):= QA (Qd _)
 have e9:0<sqrtR (q:ℝ):= Real.sqrt_pos.mpr (by exact_mod_cast (show 0<q by omega))
 have he:(q:ℝ)*(harmonic q:ℝ)=sqrtR q*(sqrtR q*(harmonic q:ℝ)):= by
   calc
     _ = (sqrtR (q:ℝ))^2*(harmonic q:ℝ):= by rw [u5]
     _ = _:= by ring
 rw [he] at a4
 exact (mul_le_mul_iff_right₀ e9).mp a4
lemma monotone_wted_prefix_bound (g:ℕ→ℂ) (w:ℕ→ℝ) (hw:Monotone w)
   (o7:0≤w 0) {B:ℝ} (hB:0≤B) (N:ℕ)
   (hg:∀ n≤N,‖∑ i∈rangeF n,g i‖≤B) :
   ‖∑ i∈rangeF N,(w i:ℂ)*g i‖≤2*w (N-1)*B:= by
 have z2 (n:ℕ):0≤w n:= o7.trans (hw (zero_leN n))
 have hd (n:ℕ):0≤w (n+1)-w n:= QB.mpr (hw (by omega))
 have he:=Finset.sum_range_by_parts w g N
 simp only [real_smul] at he
 rw [he]
 calc
   _ ≤ ‖(w (N-1):ℂ)*(∑ i∈rangeF N,g i)‖+
       ‖∑ i∈rangeF (N-1),((w (i+1)-w i:ℝ):ℂ)*(∑ j∈rangeF (i+1),g j)‖:= QE _ _
   _ ≤ w (N-1)*B+(∑ i∈rangeF (N-1),(w (i+1)-w i)*B):= by
     apply add_le_add
     · rw [norm_mul,norm_real,norm_eq_absR,Qh (z2 _)]
       exact mulLeft_le (hg N Q2) (z2 _)
     · refine (Q9 _ _).trans (Qf ?_)
       intro i hi
       rw [norm_mul,norm_real,norm_eq_absR,Qh (hd _)]
       exact mulLeft_le (hg (i+1) (by have h:=mem_rangeF.mp hi; omega)) (hd _)
   _ = w (N-1)*B+(w (N-1)-w 0)*B:= by rw [←sum_mul,Finset.sum_range_sub]
   _ ≤ _:= by nlinarith
lemma log_nat_monotone:Monotone (λ n:ℕ↦ realLog n):= by
 intro n m om
 by_cases hn:n=0
 · subst n
   simp
   by_cases hm:m=0
   · simp [hm]
   · exact log_nonnegR (by exact_mod_cast one_le_iff_ne_zeroN.mpr hm)
 · exact Qw (by exact_mod_cast pos_of_ne_zeroN hn) (by exact_mod_cast om)
lemma prim_log_char_bound {q:ℕ} (hq:1<q) {χ:DirChar q}
   (hχ:χ.IsPrimitive) (N:ℕ) :
   ‖∑ n∈rangeF N,(realLog n:ℂ)*χ (n:ZMod q)‖≤
     2*realLog N*(sqrtR q*(harmonic q:ℝ)):= by
 have hH:0≤(harmonic q:ℝ):= by exact_mod_cast (Z2 (by omega:q≠0)).le
 have hB:0≤ sqrtR q*(harmonic q:ℝ):= Qe (Qv _) hH
 have h:=monotone_wted_prefix_bound (λ n↦ χ (n:ZMod q)) (λ n:ℕ↦ realLog n)
   log_nat_monotone (by simp) hB N (λ n _ ↦ by
     rw [←Qm (λ i:ℕ↦ χ (i:ZMod q)) n]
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
     (∑ n∈rangeF (X/d+1),(realLog n:ℂ)*χ (n:ZMod q))‖:= Q9 _ _
   _ ≤ ∑ d∈IccF 1 D,‖a d‖*(2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):= by
     apply Qf
     intro d _
     rw [norm_mul,norm_mul]
     apply mul_le_mul
     · exact Q0 (norm_nonneg _) (χ.norm_le_one _)
     · exact (prim_log_char_bound hq hχ _).trans
         (mulRight_le
           (mulLeft_le (log_nat_monotone (add_le_add_rightN (div_le_selfN X d) 1)) (by norm_num))
           (Qe (Qv _) (by exact_mod_cast (Z2 (by omega:q≠0)).le)))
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
     (∑ n∈rangeF (X/d+1),χ (n:ZMod q))‖:= Q9 _ _
   _ ≤ ∑ d∈IccF 1 D,‖a d‖*(sqrtR q*(harmonic q:ℝ)):= by
     apply Qf
     intro d _
     rw [norm_mul,norm_mul]
     apply mul_le_mul
     · exact Q0 (norm_nonneg _) (χ.norm_le_one _)
     · rw [←Qm (λ i:ℕ↦ χ (i:ZMod q)) (X/d+1)]
       exact prim_polya_vinogradov hq hχ (X/d+1)
     · exact norm_nonneg _
     · exact norm_nonneg _
   _ = _:= by rw [sum_mul]
def seqSize (a:Fin N→ℂ):ℝ :=
 sqrtR (∑ n:Fin N,‖a n‖^2)
lemma seqSize_nonneg (a:Fin N→ℂ):0 ≤ seqSize a:= Qv _
lemma seqSize_sq (a:Fin N→ℂ) :
   seqSize a^2=∑ n:Fin N,‖a n‖^2:= QA (sum_nonneg (λ _ _↦ Qi _))
def seqMask (p:Fin N→Prop) (a:Fin N→ℂ):Fin N→ℂ :=
 λ n↦ if p n then a n else 0
lemma seqMask_size_le (p:Fin N→Prop) (a:Fin N→ℂ) :
   seqSize (seqMask p a) ≤ seqSize a:= by
 apply sqrt_le_sqrt
 apply Qf
 intro n _
 dsimp [seqMask]
 split <;> simp
lemma seqMask_size_partition (p:Fin N→Prop) (a:Fin N→ℂ) :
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
 exact (sq_le_sq₀ (Zl (Qe (seqSize_nonneg _) (seqSize_nonneg _))
   (Qe (seqSize_nonneg _) (seqSize_nonneg _))) (Qe (seqSize_nonneg a) (seqSize_nonneg b))).mp h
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
   · exact_mod_cast (Z2 (XG 2 hh)).le
 have hM:0 ≤ (M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):= by positivity
 have hN:0 ≤ (N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):= by positivity
 have he:(sieveBilinearConst Q M N*seqSize a*seqSize b)^2=
     (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
     (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):= by
   rw [mul_pow,mul_pow,seqSize_sq,seqSize_sq]
   unfold sieveBilinearConst
   rw [mul_pow,QA hM,QA hN]
   ring
 rw [←he] at h
 exact (sq_le_sq₀ (primCharMean_nonneg _ (λ _ _↦ norm_nonneg _))
   (Qe         (Qe         (sieveBilinearConst_nonneg _ _ _) (seqSize_nonneg _))
     (seqSize_nonneg _))).mp h
lemma primCharMean_mono {f g:(q:Fin Q)→DirChar (q.val+1)→ℝ} (h:∀ q χ,f q χ ≤ g q χ):primCharMean Q f ≤ primCharMean Q g:= by
 apply Qf
 intro q _
 exact mulLeft_le (Qf (λ χ _↦ h q χ)) (by positivity)
lemma primCharMean_add (f g:(q:Fin Q)→DirChar (q.val+1)→ℝ) :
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
   have m2:∀ n,b₀ n≠0→L ≤ n.val ∧ n.val<L+2^k:= by
     intro n hn
     have d0:b n≠0 ∧ n.val<H:= by
       dsimp [b₀,seqMask,r] at hn
       split at hn <;> simp_all
     exact ⟨(hb n d0.1).1,d0.2⟩
   have g1:∀ n,b₁ n≠0→H ≤ n.val ∧ n.val<H+2^k:= by
     intro n hn
     have d0:b n≠0 ∧ ¬n.val<H:= by
       dsimp [b₁,seqMask,r] at hn
       split at hn <;> simp_all
     have h:=hb n d0.1
     simp only [pow_succ] at h
     dsimp [H]
     omega
   have e0:=     primCharMean_mono (Q:=Q)
     (f:=fun _ χ=>‖triCharSum a b t χ‖)
     (g:=fun _ χ=>‖triCharSum a₀ b₀ t χ‖+
       ‖seqCharSum a₁ χ*seqCharSum b₀ χ‖+
       ‖triCharSum a₁ b₁ t χ‖) (λ _ χ↦ by
         rw [triCharSum_split a b t χ H]
         exact (Qo _ _).trans (add_le_add_left (Qo _ _) _))
   rw [primCharMean_add,primCharMean_add] at e0
   have h0:=ih L a₀ b₀ m2
   have h1:=ih H a₁ b₁ g1
   have hR:=bilinear_prim_mean_le Q M N a₁ b₀
   have t0:=seqMask_cauchy p r a b
   have q2:seqSize a₁*seqSize b₀ ≤ seqSize a*seqSize b :=
     mul_le_mul (seqMask_size_le _ _) (seqMask_size_le _ _)
       (seqSize_nonneg _) (seqSize_nonneg _)
   have hC:=sieveBilinearConst_nonneg Q M N
   have hk:0 ≤ (k:ℝ)+1:= by positivity
   have hp:=mulLeft_le t0 (Qe hk hC)
   have hc:=mulLeft_le q2 hC
   push_cast
   nlinarith only [e0,h0,h1,hR,hp,hc]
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
 rw [Ww,Ww]
 apply Finset.sum_bij (λ x _ ↦ (⟨x.2.1,x.2.2⟩:(d:ℕ)×ℕ))
 · rintro ⟨n,d,m⟩ hx
   obtain ⟨hn,w4⟩:=Ze.mp hx
   obtain ⟨n4,oo⟩:=memIccF.mp hn
   obtain ⟨w4,c7⟩:=mem_divisorsAntidiagonal.mp w4
   dsimp only at n4 oo w4 c7
   have hd:0 < d:= by
     by_contra hh
     have he:d=0:= by omega
     simp [he] at w4
     omega
   have hm:0 < m:= by
     by_contra hh
     have he:m=0:= by omega
     simp [he] at w4
     omega
   exact Ze.mpr ⟨memIccF.mpr ⟨hd,by nlinarith⟩,
     memIccF.mpr ⟨hm,(le_div_iff_mul_leN hd).mpr (by nlinarith)⟩⟩
 · rintro ⟨n,d,m⟩ hx ⟨n',d',m'⟩ hy he
   have hv:(d,m)=(d',m'):=by simpa using congrArg (λ x:(d:ℕ)×ℕ↦ (x.1,x.2)) he
   have hd:d=d':=congrArg Prod.fst hv
   have hm:m=m':=congrArg Prod.snd hv
   have hn: d*m = n:= (mem_divisorsAntidiagonal.mp (Ze.mp hx).2).1
   have d0: d'*m' = n':= (mem_divisorsAntidiagonal.mp (Ze.mp hy).2).1
   subst d'; subst m'
   have k9:n=n':=hn.symm.trans d0
   cases k9; rfl
 · rintro ⟨d,m⟩ hy
   obtain ⟨hd,hm⟩:=Ze.mp hy
   obtain ⟨j6,va⟩:=memIccF.mp hd
   obtain ⟨al,da⟩:=memIccF.mp hm
   refine ⟨⟨d*m,(d,m)⟩,?_,rfl⟩
   exact Ze.mpr ⟨memIccF.mpr ⟨by nlinarith,
     by have h: m*d ≤ X:=(le_div_iff_mul_leN j6).mp da; nlinarith⟩,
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
     have he := (mem_divisorsAntidiagonal.mp hp).1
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
lemma seqSize_le_of_norm_le (a:Fin N→ℂ) {A:ℝ}
   (hA:0 ≤ A) (ha:∀ n,‖a n‖ ≤ A):seqSize a ≤ sqrtR N*A:= by
 have hh:seqSize a^2 ≤ (N:ℝ)*A^2:= by
   rw [seqSize_sq]
   calc
     _ ≤ ∑ _n:Fin N,A^2:= Qf (λ n _↦ pow_le_pow_left₀ (norm_nonneg _) (ha n) 2)
     _ = _:= by simp
 have hs:(sqrtR (N:ℝ))^2=(N:ℝ):= QA (Qd _)
 apply (sq_le_sq₀ (seqSize_nonneg _) (Qe (Qv _) hA)).mp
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
   exact_mod_cast (QT (n:=m.val))
 · simp
lemma vaughanFirstSeq_size_le (V M:ℕ) :
   seqSize (vaughanFirstSeq V M) ≤ sqrtR M:= by
 simpa only [mul_one] using seqSize_le_of_norm_le (vaughanFirstSeq V M)
   Ql (vaughanFirstSeq_norm_le V M)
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
   Qe (by positivity) (sieveBilinearConst_nonneg _ _ _)
 apply mul_le_mul
 · exact mulLeft_le
     ((seqMask_size_le _ _).trans (vaughanFirstSeq_size_le _ _)) hC
 · exact (seqMask_size_le _ _).trans (vaughanSecondSeq_size_le _ _)
 · exact seqSize_nonneg _
 · exact Qe hC (Qv _)
lemma sum_Icc_one_eq_range_of_zero {E:Type*} [AddCommMonoid E]
   (F:ℕ→E) (hF:F 0=0) (N:ℕ) :
   (∑ n∈IccF 1 N,F n)=∑ n∈rangeF (N+1),F n:= by
 apply sum_subset
 · intro n hn
   have h:=memIccF.mp hn
   exact mem_rangeF.mpr (by omega)
 · intro n hn d0
   have h:=mem_rangeF.mp hn
   have hh:¬(1 ≤ n ∧ n ≤ N):=by simpa using d0
   have he:n=0:=by omega
   simpa [he] using hF
lemma sum_range_filter_prefix {E:Type*} [AddCommMonoid E]
   (F:ℕ→E) {N K:ℕ} (hK:K ≤ N) :
   (∑ n∈rangeF (N+1),if n<K+1 then F n else 0)=
     ∑ n∈rangeF (K+1),F n:= by
 rw [←sum_filter]
 congr 1
 ext n
 simp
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
     exact Qm (λ n:ℕ↦
       if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) _
   · exact Qm (λ m:ℕ↦ ∑ n∈rangeF (X+1),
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
 apply (Q9 _ _).trans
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
   obtain ⟨hn,ot⟩:=Qa.mp hn
   exact memIccF.mpr ⟨(memIccF.mp hn).1,ot⟩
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
     have c7:n≠0:=by have h:=(memIccF.mp hn).1; omega
     simp [ArithmeticFunction.natCoe_apply,Xb c7]
   · exact sum_Icc_one_eq_range_of_zero _ (by simpa using χ.map_zero' (by omega)) _
 simp only [he]
 have h:=prim_typeI_bound hq hχ X X (λ d↦ (f d:ℂ))
 simpa only [arithL1,norm_real,norm_eq_absR] using h
lemma arithCutoff_mul_support (U V n:ℕ) (f g:ArithmeticFunction ℝ)
   (hn:U*V < n):(arithCutoff U f*arithCutoff V g) n=0:= by
 rw [mul_apply]
 apply sum_eq_zero
 intro p hp
 have he :=(mem_divisorsAntidiagonal.mp hp).1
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
         arithCutoff U mangoldt p.2|:= Zc _ _
   _ ≤ ∑ p∈n.divisorsAntidiagonal,mangoldt p.2:= by
     apply Qf
     intro p _
     rw [abs_mul]
     have hm: |arithCutoff V (moebius:ArithmeticFunction ℝ) p.1| ≤ 1:= by
       rw [arithCutoff_apply]
       split_ifs
       · rw [ArithmeticFunction.intCoe_apply]
         exact_mod_cast (QT (n:=p.1))
       · simp
     have hl: |arithCutoff U mangoldt p.2| ≤
         mangoldt p.2:= by
       rw [arithCutoff_apply]
       split_ifs
       · exact (Qh vonMangoldt_nonneg).le
       · simp
     exact (mul_le_mul hm hl (Qg _) Ql).trans_eq (one_mul _)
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
   Ql          (λ   n _↦ by
     rw [ArithmeticFunction.intCoe_apply]
     exact_mod_cast (QT (n:=n)))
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
 have hH:0 ≤ (harmonic q:ℝ):= by exact_mod_cast (Z2 (by omega:q≠0)).le
 have hK:0 ≤ sqrtR q*(harmonic q:ℝ):= Qe (Qv _) hH
 have hL:0 ≤ (2:ℝ)*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ)) :=
   Qe (Qe (by norm_num) (log_nonnegR (by exact_mod_cast (show 1 ≤ X+1 by omega)))) hK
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
 apply le_trans (Qo _ _)
 apply add_le_add _ Q2
 apply le_trans (QE _ _)
 apply add_le_add _ h2
 exact (Qo _ _).trans (add_le_add h0 h1)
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
         (Qm                        (λ   n:ℕ↦
           if n < X/m.val+1 then (if D ≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) (X/D+1))
   · exact Qm (λ m:ℕ↦ ∑ n∈rangeF (X/D+1),
       if n < X/m+1 then (if D ≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
 rw [he]
 unfold hyperbolaBlock
 rw [←hf,sum_filter]
 apply sum_congr rfl
 intro m _
 by_cases hm:D ≤ m
 · simp only [hm,ite_true]
   rw [←sum_range_filter_prefix (λ n↦ b n*χ (n:ZMod q)) (XU hm hD)]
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
   rw [Zy,←ih,Finset.sum_Ico_consecutive]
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
 · intro m hm dc
   have hx:X < m:= by
     have h:=mem_IcoF.mp hm
     have hh:¬(1 ≤ m ∧ m < X+1):= by simpa only [mem_IcoF] using dc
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
 have ox :=(mem_IcoF.mp hm).1
 have um :=(XU ox hD).trans hU
 have hz:(∑ n∈rangeF (X/m+1),(vaughanSecondCoeff U n:ℂ)*χ (n:ZMod q))=0:= by
   apply sum_eq_zero
   intro n hn
   have jv:n ≤ U:=by have h:=mem_rangeF.mp hn; omega
   simp [vaughanSecondCoeff_zero_of_le jv]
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
 apply sum_subset (QK _ _)
 intro j hj dj
 have j8:¬(V+1 < 2^(j+1) ∧ U < X/2^j):= by simpa only [mem_filter,hj,true_and] using dj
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
         exact Q9 _ _)
 rw [primCharMean_sum] at h
 apply h.trans
 apply Qf
 intro j _
 exact vaughan_hyperbolaBlock_mean Q X U V (2^j) (2^(j+1)) k
   (pow_pos (by omega) _) ((add_le_add_rightN (div_le_selfN _ _) 1).trans hk)
lemma sqrt_add_le_sqrt_add_sqrt (ha:0 ≤ a) (hb:0 ≤ b) :
   sqrtR (a+b) ≤ sqrtR a+sqrtR b:= by
 apply (sq_le_sq₀ (Qv _) (Zl (Qv _) (Qv _))).mp
 rw [QA (Zl ha hb)]
 nlinarith [QA ha,QA hb,Qv a,Qv b]
lemma sqrt_bilinear_expansion {m n z:ℝ} (hm:0 ≤ m) (hn:0 ≤ n) (hz:0 ≤ z) :
   (sqrtR (m+z)*sqrtR (n+z))*sqrtR m*sqrtR n ≤
     m*n+sqrtR z*(m*sqrtR n+n*sqrtR m)+z*sqrtR m*sqrtR n:= by
 have h:=mul_le_mul (sqrt_add_le_sqrt_add_sqrt hm hz) (sqrt_add_le_sqrt_add_sqrt hn hz)
   (Qv _) (by positivity:0 ≤ sqrtR m+sqrtR z)
 calc
   _ ≤ ((sqrtR m+sqrtR z)*(sqrtR n+sqrtR z))*sqrtR m*sqrtR n :=
     mulRight_le (mulRight_le h (Qv _)) (Qv _)
   _ = (sqrtR m)^2*(sqrtR n)^2+
       sqrtR z*((sqrtR m)^2*sqrtR n+(sqrtR n)^2*sqrtR m)+
       (sqrtR z)^2*sqrtR m*sqrtR n:= by ring
   _ = _:= by rw [QA hm,QA hn,QA hz]
lemma sqrt_product_le_twice (ha:0 ≤ a) (hb:0 ≤ b)
   (hx:0 ≤ x) (b0:a*b ≤ 4*x) :
   sqrtR a*sqrtR b ≤ 2*sqrtR x:= by
 apply (sq_le_sq₀ (by positivity) (by positivity)).mp
 rw [mul_pow,mul_pow,QA ha,QA hb,QA hx]
 norm_num
 exact b0
lemma sqrt_bilinear_hyperbolic_bound {m n x t z:ℝ} (hm:0 ≤ m) (hn:0 ≤ n) (hx:0 ≤ x) (ht:0 < t) (hz:0 ≤ z)
   (aj:m*n ≤ 4*x) (cu:m*t ≤ 4*x) (cr:n*t ≤ 4*x) :
   (sqrtR (m+z)*sqrtR (n+z))*sqrtR m*sqrtR n ≤
     4*x+sqrtR z*(8*x/sqrtR t)+z*(2*sqrtR x):= by
 have cy:= sqrt_product_le_twice hm hn hx aj
 have tm:= sqrt_product_le_twice hm ht.le hx cu
 have tl:= sqrt_product_le_twice hn ht.le hx cr
 have q2:(m*sqrtR     n+n*sqrtR m)*sqrtR t ≤ 8*x:= by
   calc
     _ = (sqrtR m*sqrtR n)*
         (sqrtR m*sqrtR t+sqrtR n*sqrtR t):= by
       calc
         _ = ((sqrtR m)^2*sqrtR n+(sqrtR n)^2*sqrtR m)*sqrtR t:= by rw [QA hm,QA hn]
         _ = _:= by ring
     _ ≤ (2*sqrtR x)*(4*sqrtR x) :=
       mul_le_mul cy (by linarith) (by positivity) (by positivity)
     _ = _:= by nlinarith [QA hx]
 have hc :=
   (le_div_iff₀ (Real.sqrt_pos.mpr ht)).mpr q2
 apply (sqrt_bilinear_expansion hm hn hz).trans
 simpa only [mul_assoc] using
   (add_le_add (add_le_add aj (mulLeft_le hc (Qv _)))
     (mulLeft_le cy hz))
lemma vaughan_active_dimensions (X T j:ℕ)
   (m0:T+1 < 2^(j+1)) (k6:T < X/2^j) :
   (2^(j+1))*(X/2^j+1) ≤ 4*X ∧
   (2^(j+1))*(T+1) ≤ 4*X ∧ (X/2^j+1)*(T+1) ≤ 4*X:= by
 have hD:0 < 2^j:= pow_pos (by omega) _
 have c8:= Nat.div_mul_le_self X (2^j)
 have a5:2^(j+1)=2*2^j:= by rw [pow_succ]; omega
 have ap:(2^(j+1))*(X/2^j+1) ≤ 4*X:= by rw [a5]; nlinarith
 refine ⟨ap,?_,?_⟩
 · rw [a5]
   nlinarith
 · exact (ZI (X/2^j+1) m0.le).trans (by simpa only [X7] using ap)
def vaughanBilinearBound (Q X T:ℕ):ℝ :=
 let z:ℝ:=(Q:ℝ)^2*(harmonic (Q^2):ℝ)
 4*(X:ℝ)+sqrtR z*(8*(X:ℝ)/sqrtR (T+1:ℕ))+z*(2*sqrtR X)
lemma harm_real_nonneg (n:ℕ):0 ≤ (harmonic n:ℝ):= by
 by_cases hn:n=0
 · simp [hn]
 · exact_mod_cast (Z2 hn).le
lemma vaughanBilinearBound_nonneg (Q X T:ℕ):0 ≤ vaughanBilinearBound Q X T:= by
 have hh:=harm_real_nonneg (Q^2)
 unfold vaughanBilinearBound
 positivity
lemma vaughan_active_bilinear_bound (Q X T j:ℕ)
   (m0:T+1 < 2^(j+1)) (k6:T < X/2^j) :
   sieveBilinearConst Q (2^(j+1)) (X/2^j+1)*
     sqrtR ((2^(j+1):ℕ):ℝ)*sqrtR ((X/2^j+1:ℕ):ℝ) ≤
       vaughanBilinearBound Q X T:= by
 obtain ⟨aj,cu,cr⟩:=vaughan_active_dimensions X T j m0 k6
 apply sqrt_bilinear_hyperbolic_bound (Qd _) (Qd _)
   (Qd _) (by positivity) (Qe (Qi _) (harm_real_nonneg _))
 · exact_mod_cast aj
 · exact_mod_cast cu
 · exact_mod_cast cr
lemma vaughan_typeII_equal_cutoff_mean (Q X T k:ℕ) (hk:X+1 ≤ 2^k) :
   primCharMean Q (λ _ χ↦ ‖arithCharSum X
     ((moebius-arithCutoff T moebius)*
       vaughanSecondCoeff T) χ‖) ≤
     (k:ℝ)*((k:ℝ)+1)*vaughanBilinearBound Q X T*realLog (X+1:ℕ):= by
 apply (vaughan_typeII_active_mean Q X T T k hk).trans
 let K:=((k:ℝ)+1)*vaughanBilinearBound Q X T*realLog (X+1:ℕ)
 have hK:0 ≤ K:= Qe
   (Qe         (by positivity) (vaughanBilinearBound_nonneg _ _ _))
     (log_nonnegR (by exact_mod_cast (show 1 ≤ X+1 by omega)))
 apply le_trans (b:=∑ _j∈(rangeF k).filter (λ j↦ T+1 < 2^(j+1) ∧ T < X/2^j),K)
 · apply Qf
   intro j hj
   obtain ⟨hl,hr⟩:= (Qa.mp hj).2
   have hb:=vaughan_active_bilinear_bound Q X T j hl hr
   have a9:realLog ((X/2^j+1:ℕ):ℝ) ≤ realLog (X+1:ℕ) :=
     log_nat_monotone (add_le_add_rightN (div_le_selfN _ _) 1)
   have ga:0 ≤ realLog ((X/2^j+1:ℕ):ℝ) :=
     log_nonnegR (by exact_mod_cast (show 1 ≤ X/2^j+1 by omega))
   calc
     _ = ((k:ℝ)+1)*(sieveBilinearConst Q (2^(j+1)) (X/2^j+1)*
         sqrtR ((2^(j+1):ℕ):ℝ)*sqrtR ((X/2^j+1:ℕ):ℝ))*
           realLog ((X/2^j+1:ℕ):ℝ):= by ring
     _ ≤ K:= mul_le_mul (mulLeft_le hb (by positivity)) a9 ga
       (Qe (by positivity) (vaughanBilinearBound_nonneg _ _ _))
 · rw [sum_const,nsmul_eq_mul]
   have hc:(((rangeF k).filter (λ j↦ T+1 < 2^(j+1) ∧ T < X/2^j)).card:ℝ) ≤ k:= by
     exact_mod_cast (Zg (rangeF k) _).trans_eq (card_range k)
   exact (mulRight_le hc hK).trans_eq (by dsimp [K]; ring)
lemma primCharMean_mono_prim {f g:(q:Fin Q)→DirChar (q.val+1)→ℝ} (h:∀ q χ,χ.IsPrimitive→f q χ ≤ g q χ) :
   primCharMean Q f ≤ primCharMean Q g:= by
 apply Qf
 intro q _
 apply mulLeft_le _ (by positivity)
 apply Qf
 intro χ hχ
 exact h q χ (Qa.mp hχ).2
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
     have c6:Fintype.card (DirChar d)=d.totient:= by
       simpa only [Zt] using
         DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
     have y1:(((univF:Finset (DirChar d)).filter
         DirichletCharacter.IsPrimitive).card:ℝ) ≤ d.totient:= by
       exact_mod_cast (Zg (univF:Finset (DirChar d)) _).trans_eq
         (by rw [card_univ,c6])
     rw [sum_const,nsmul_eq_mul]
     calc
       _ ≤ (d:ℝ)/d.totient*((d.totient:ℝ)*A) :=
         mulLeft_le (mulRight_le y1 hA) (by positivity)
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
 have vc:=log_nat_nonneg (T*T)
 unfold vaughanShortBound
 positivity
lemma polya_const_le {q Q:ℕ} (j3:q ≤ Q) :
   sqrtR q*(harmonic q:ℝ) ≤ sqrtR Q*(1+realLog Q):= by
 apply mul_le_mul (sqrt_le_sqrt (by exact_mod_cast j3))
   ((Zu q).trans (add_le_add Q2 (log_nat_monotone j3)))
   (harm_real_nonneg _) (Qv _)
lemma prim_vaughan_bound_uniform {q Q:ℕ} (hq:1 < q) (j3:q ≤ Q)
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
   exact mulLeft_le (mulLeft_le (polya_const_le j3)
     (Qe (by norm_num) (log_nat_nonneg _))) (Qd _)
 · exact mulLeft_le (polya_const_le j3)
     (Qe (Qd _) (log_nat_nonneg _))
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
       exact Zl (vaughanShortBound_nonneg _ _ _) (norm_nonneg _))
 rw [primCharMean_add] at h
 exact h.trans (add_le_add (primCharMean_const_le _ (vaughanShortBound_nonneg _ _ _))
   (vaughan_typeII_equal_cutoff_mean Q X T k hk))
lemma prim_ne_one {q:ℕ} (hq:1 < q) {χ:DirChar q}
   (hχ:χ.IsPrimitive):χ ≠ 1:= by
 let:NeZero q:=⟨by omega⟩
 intro he
 have hc:=hχ
 rw [DirichletCharacter.isPrimitive_def,he,ZZ] at hc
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
 rw [primeCharError,Qk (prim_ne_one hq (Qa.mp hχ).2),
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
   · have j4:1  < q.val+1:=by omega
     simp only [Qu hq,Qu j4]
     rw [←primErrorMass_eq_mangoldt_sum X j4]
     calc
       _ ≤ ((q.val+1:ℕ):ℝ)*(primErrorMass (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ)) :=
         mulRight_le (by exact_mod_cast hq.le)
           (Qy (primErrorMass_nonneg _ _) (Qd _))
       _ = _:= by ring
   · simp only [Qk hq,mul_zero]
     apply Qe (by positivity)
     apply sum_nonneg
     intro χ _
     split_ifs <;> positivity
 · exact finite_vaughan_prim_mean Q X T k hk
lemma vaughanShortBound_mono {Q P:ℕ} (aq:Q ≤ P) (X T:ℕ) :
   vaughanShortBound Q X T ≤ vaughanShortBound P X T:= by
 have hK:sqrtR Q*(1+realLog Q) ≤ sqrtR P*(1+realLog P) :=
   mul_le_mul (sqrt_le_sqrt (by exact_mod_cast aq))
     (add_le_add Q2 (log_nat_monotone aq))
     (by have h:=log_nat_nonneg Q; positivity) (Qv _)
 unfold vaughanShortBound
 exact add_le_add (add_le_add Q2
   (mulLeft_le (mulLeft_le hK
     (Qe (by norm_num) (log_nat_nonneg _))) (Qd _)))
   (mulLeft_le hK (Qe (Qd _) (log_nat_nonneg _)))
def condHarmBound (Q:ℕ):ℝ:= 1+realLog (Q^2:ℕ)
lemma condHarmBound_pos (Q:ℕ):0 < condHarmBound Q:= by
 unfold condHarmBound
 have h:=log_nat_nonneg (Q^2)
 linarith
lemma cond_harm_le {q Q:ℕ} (j3:q ≤ Q) :
   (harmonic (q^2):ℝ) ≤ condHarmBound Q:= by
 exact (Zu _).trans
   (add_le_add Q2 (log_nat_monotone (XT j3 2)))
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
 have m5:0 < (D:ℝ):= by exact_mod_cast (show 0 < D by omega)
 have rs:2*(D:ℝ) ≤ Q:= by exact_mod_cast hQ
 have hz:((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ) ≤ ((2*D:ℕ):ℝ)^2*H :=
   mulLeft_le (cond_harm_le hQ) (Qi _)
 have hs:sqrtR (((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ)) ≤
     ((2*D:ℕ):ℝ)*sqrtR H:= by
   apply (sqrt_le_sqrt hz).trans_eq
   rw [ZK (Qi _),Real.sqrt_sq (Qd _)]
 have d3:(((2*D:ℕ):ℝ)^2*H)*(2*sqrtR    X) ≤
     (D:ℝ)*(4*(Q:ℝ)*H*sqrtR X):= by
   calc
     _ = (2*(D:ℝ))*(4*(D:ℝ)*H*sqrtR X):= by push_cast; ring
     _ ≤ (Q:ℝ)*(4*(D:ℝ)*H*sqrtR X) :=
       mulRight_le rs (by positivity)
     _ = _:= by ring
 unfold vaughanBilinearBound
 calc
   _ ≤ 4*(X:ℝ)+(((2*D:ℕ):ℝ)*sqrtR H)*(8*(X:ℝ)/sqrtR (T+1:ℕ))+
       ((((2*D:ℕ):ℝ)^2*H)*(2*sqrtR X)) :=
     add_le_add (add_le_add Q2 (mulRight_le hs (by positivity)))
       (mulRight_le hz (by positivity))
   _ ≤ 4*(X:ℝ)+(((2*D:ℕ):ℝ)*sqrtR H)*(8*(X:ℝ)/sqrtR (T+1:ℕ))+
       (D:ℝ)*(4*(Q:ℝ)*H*sqrtR X):= add_le_add Q2 d3
   _ = _:= by
     push_cast
     field_simp
     ring
lemma cond_doubling_error_le (Q X T k D:ℕ) (hD:1 ≤ D)
   (hQ:2*D ≤ Q) (hk:X+1 ≤ 2^k) :
   (∑ d∈IocF D (2*D),primErrorMass (X:ℝ) d/(d.totient:ℝ)) ≤
     highCondBlockBound Q X T D k:= by
 have m5:0 < (D:ℝ):= by exact_mod_cast (show 0 < D by omega)
 have g7:((2*D:ℕ):ℝ) ≤ Q:= by exact_mod_cast hQ
 have u5:(((2*D:ℕ):ℝ)^2) ≤ ((2*D:ℕ):ℝ)*(Q:ℝ):= by nlinarith [show (0:ℝ) ≤ ((2*D:ℕ):ℝ) from Qd _]
 have u7:(((2*D:ℕ):ℝ)^2)*vaughanShortBound     (2*D) X T ≤
     (D:ℝ)*(2*(Q:ℝ)*vaughanShortBound Q X T):= by
   calc
     _ ≤ (((2*D:ℕ):ℝ)^2)*vaughanShortBound Q X T :=
       mulLeft_le (vaughanShortBound_mono hQ X T) (Qi _)
     _ ≤ (((2*D:ℕ):ℝ)*(Q:ℝ))*vaughanShortBound Q X T :=
       mulRight_le u5 (vaughanShortBound_nonneg _ _ _)
     _ = _:= by push_cast; ring
 have ed:=vaughanBilinearBound_doubling Q X T D hD hQ
 have hC:0 ≤ (k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ):= by
   have h:=log_nat_nonneg (X+1)
   positivity
 have h:=(cond_interval_error_le_vaughan (2*D) X T k D hD hk).trans
   (add_le_add u7 (by
     convert mulLeft_le ed hC using 1
     ring))
 apply (mul_le_mul_iff_right₀ m5).mp
 convert h using 1
 unfold highCondBlockBound
 ring
lemma highCondBlockBound_antitone_radius (Q X T k:ℕ) {R D:ℕ}
   (hR:1 ≤ R) (ro:R ≤ D) :
   highCondBlockBound Q X T D k ≤ highCondBlockBound Q X T R k:= by
 have c8:4*(X:ℝ)/(D:ℝ) ≤ 4*(X:ℝ)/(R:ℝ) :=
   divLeft_le (by positivity) (by exact_mod_cast (show 0 < R by omega))
     (by exact_mod_cast ro)
 have hC:0 ≤ (k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ):= by
   have h:=log_nat_nonneg (X+1)
   positivity
 unfold highCondBlockBound
 exact add_le_add Q2 (mulLeft_le
   (add_le_add (add_le_add c8 Q2) Q2) hC)
lemma sum_Ioc_dyadic {A:Type*} [AddCommMonoid A] (F:ℕ→A) (r n:ℕ) :
   (∑ d∈IocF (2^r) (2^(r+n)),F d)=
     ∑ j∈rangeF n,∑ d∈IocF (2^(r+j)) (2^(r+j+1)),F d:= by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [Zy,←ih]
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
     have uq:=mem_rangeF.mp hj
     have hD:1 ≤ 2^(r+j):= one_le_pow₀ (by omega)
     have a5:2^(r+j+1)=2*2^(r+j):= by rw [pow_succ]; omega
     rw [a5]
     apply (cond_doubling_error_le (2^(r+n)) X T k (2^(r+j)) hD ?_ hk).trans
     · exact highCondBlockBound_antitone_radius _ _ _ _ (one_le_pow₀ (by omega))
         (pow_le_pow_right₀ (by omega) (by omega))
     · rw [←a5]
       exact pow_le_pow_right₀ (by omega) (by omega)
   _ = _:= by simp
lemma endpt_errors_finite_vaughan_reduction (X T k r n:ℕ) (hk:X+1 ≤ 2^k) :
   (∑ q∈IccF 1 (2^(r+n)),(endptError (X:ℝ) q:ℝ)) ≤
     ((∑ d∈IccF 1 (2^r),primErrorMass (X:ℝ) d/(d.totient:ℝ))+
       (n:ℝ)*highCondBlockBound (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
     ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*realLog (2^(r+n):ℕ):= by
 have hR:2^r ≤ 2^(r+n):= pow_le_pow_right₀ (by omega) (by omega)
 have go:1 ≤ 2^r:= one_le_pow₀ (by omega)
 have he:IccF 1 (2^(r+n))=IccF 1 (2^r)∪IocF (2^r) (2^(r+n)):= by
   ext d
   simp only [memIccF,mem_unionF,memIocF]
   omega
 have hd:Disjoint (IccF 1 (2^r)) (IocF (2^r) (2^(r+n))):= by
   apply disjoint_leftF.mpr
   intro d h1 h2
   have vp:=memIccF.mp h1
   have vo:=memIocF.mp h2
   omega
 have h:=endptErrors_le_prim_wted_sum (X:ℝ) (2^(r+n))
 simp only [floor_natCast] at h
 apply h.trans
 rw [he,W0 hd]
 exact add_le_add (mulRight_le
   (add_le_add Q2 (high_cond_error_le X T k r n hk)) (Qi _)) Q2
lemma endpt_errors_finite_vaughan_reduction_of_le (X T k r n Q:ℕ)
   (hk:X+1 ≤ 2^k) (hQ:Q ≤ 2^(r+n)) :
   (∑ q∈IccF 1 Q,(endptError (X:ℝ) q:ℝ)) ≤
     ((∑ d∈IccF 1 (2^r),primErrorMass (X:ℝ) d/(d.totient:ℝ))+
       (n:ℝ)*highCondBlockBound (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
     ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*realLog (2^(r+n):ℕ):= by
 apply le_trans ?_ (endpt_errors_finite_vaughan_reduction X T k r n hk)
 apply Qc
 · intro q hq
   have h:=memIccF.mp hq
   exact memIccF.mpr ⟨h.1,h.2.trans hQ⟩
 · intro q _ _
   exact Wt _
lemma endptError_le_floor (x:ℝ) (q:ℕ) :
   (endptError x q:ℝ) ≤ (endptError (⌊x⌋₊:ℝ) q:ℝ)+
     |x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):= by
 have hb:0 ≤ (endptError (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):= by positivity
 change (endptError x q:ℝ) ≤
   ((⟨(endptError (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ),hb⟩:NNReal):ℝ)
 apply QP.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with a2
 · apply QP.mp
   calc
     _ ≤ |residuePrefix mangoldt ⌊x⌋₊ q c-(⌊x⌋₊:ℝ)/q.totient|+
         |(⌊x⌋₊:ℝ)/q.totient-x/q.totient|:= ZM _ _ _
     _ ≤ _:= by
       apply add_le_add (endptClassError_le ⌊x⌋₊ (mem_rangeF.mp hc) a2)
       rw [←sub_div,abs_div,Qh (show (0:ℝ) ≤ q.totient from Qd _),abs_sub_comm]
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
lemma sum_endptError_le_floor_add_harm (hx:0 ≤ x) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(endptError x q:ℝ)) ≤
     (∑ q∈IccF 1 Q,(endptError (⌊x⌋₊:ℝ) q:ℝ))+(harmonic Q:ℝ)^2:= by
 apply (sum_endptError_le_floor x Q).trans
 apply add_le_add Q2
 have h1 := QB.mpr (Q5 hx)
 have h2:|x-(⌊x⌋₊:ℝ)| ≤ 1:= by
   rw [Qh h1]
   have h:=Q4 x
   linarith
 simpa only [one_mul] using mulRight_le h2 (Qi (harmonic Q:ℝ))
open Filter Topology
def SiegelWalfisz:Prop :=
 ∀ A B:ℝ, 0 < A → 0 < B → ∃ M:ℝ, 0 < M ∧ ∃ x₀:ℝ, 1 < x₀ ∧
   ∀ x:ℝ, x₀ ≤ x → ∀ d:ℕ, 0 < d → (d:ℝ) ≤ (realLog x)^B →
     ∀ χ:DirChar d, χ.IsPrimitive →
       ‖primeCharError x χ‖ ≤ M*x*(realLog x)^(-A)
lemma primErrorMass_div_le (hM:0 ≤ M) {d:ℕ} (hd:0 < d)
   (h:∀ χ:DirChar d, χ.IsPrimitive → ‖primeCharError x χ‖ ≤ M) :
   primErrorMass x d/(d.totient:ℝ) ≤ M:= by
 classical
 let:NeZero d:= ⟨by omega⟩
 have m7:0 < (d.totient:ℝ):= by exact_mod_cast Q6.mpr hd
 have c6:Fintype.card (DirChar d) = d.totient:= by
   simpa only [Zt] using
     DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
 apply (div_le_iff₀ m7).mpr
 calc
   _ ≤ ∑ _χ ∈ (univF:Finset (DirChar d)).filter
       DirichletCharacter.IsPrimitive, M:= by
     exact Qf (λ χ hχ ↦ h χ (Qa.mp hχ).2)
   _ ≤ ∑ _χ:DirChar d, M :=
     Qc (QK _ _) (λ _ _ _ ↦ hM)
   _ = _:= by simp [c6, mul_comm]
lemma small_cond_mass_le (hM:0 ≤ M) (R:ℕ)
   (h:∀ d:ℕ, 0 < d → d ≤ R → ∀ χ:DirChar d,
     χ.IsPrimitive → ‖primeCharError x χ‖ ≤ M) :
   (∑ d ∈ IccF 1 R, primErrorMass x d/(d.totient:ℝ)) ≤ (R:ℝ)*M:= by
 calc
   _ ≤ ∑ _d ∈ IccF 1 R, M:= by
     apply Qf
     intro d hd
     obtain ⟨r6, dz⟩:= memIccF.mp hd
     exact primErrorMass_div_le hM (by omega) (h d (by omega) dz)
   _ = _:= by simp
def dyadicExponent (x:ℝ):ℕ:= Nat.log 2 ⌊x⌋₊+1
lemma dyadicExponent_mono:Monotone dyadicExponent:= by
 intro x y e6
 exact add_le_add_rightN (Wj (QM e6)) 1
lemma dyadicUpper_bounds (hx:1 ≤ x) :
   x < ((2^(dyadicExponent x):ℕ):ℝ) ∧ ((2^(dyadicExponent x):ℕ):ℝ) ≤ 2*x:= by
 have hf := Nat.floor_pos.mpr hx
 have d8:= Nat.lt_pow_succ_log_self (by norm_num:1 < 2) ⌊x⌋₊
 have n1:= Nat.pow_log_le_self 2 (by omega:⌊x⌋₊ ≠ 0)
 constructor
 · apply (Q4 x).trans_le
   exact_mod_cast d8
 · unfold dyadicExponent
   rw [pow_succ]
   push_cast
   have hh :=
     (by exact_mod_cast n1:((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ) ≤ ⌊x⌋₊).trans
       (Q5 (by linarith))
   push_cast at hh
   nlinarith
lemma log_add_one_le_twice (hX:2 ≤ X) :
   realLog (X+1:ℕ) ≤ 2*realLog (X:ℝ):= by
 have hx:(2:ℝ) ≤ X:= by exact_mod_cast hX
 calc
   _ ≤ realLog ((X:ℝ)^2):= Qw (by positivity) (by push_cast; nlinarith)
   _ = _:= by rw [log_powR]; ring
lemma vaughanBinaryExponent_bounds (hX:2 ≤ X) (hL:1 ≤ realLog (X:ℝ)) :
   X+1 ≤ 2^(dyadicExponent (X+1:ℕ)) ∧
     (dyadicExponent (X+1:ℕ):ℝ) ≤ 6*realLog (X:ℝ):= by
 constructor
 · exact_mod_cast (dyadicUpper_bounds (show (1:ℝ) ≤ (X+1:ℕ) by exact_mod_cast (by omega:1 ≤ X+1))).1.le
 · rw [dyadicExponent, floor_natCast]
   push_cast
   have hn:= Real.natLog_le_logb (X+1) 2
   have un:(1:ℝ)/2 ≤ realLog 2:= by linarith [Real.log_two_gt_d9]
   have hd:realLog (X+1:ℕ)/realLog 2 ≤ 4*realLog (X:ℝ):= by
     apply (div_le_iff₀ (log_posR (by norm_num:(1:ℝ)<2))).mpr
     have h:= log_add_one_le_twice hX
     nlinarith
   norm_num only [Real.logb, Nat.cast_ofNat] at hn
   linarith
lemma vaughanShortBound_power_le {Q X T:ℕ} (hX:2 ≤ X)
   (hL:1 ≤ realLog (X:ℝ)) (m4:Q ≤ X)
   (hQ:(Q:ℝ) ≤ 4*(X:ℝ)^(1/2:ℝ))
   (hT:(T:ℝ) ≤ (X:ℝ)^(1/16:ℝ)) :
   vaughanShortBound Q X T ≤ 32*(X:ℝ)^(3/8:ℝ)*(realLog (X:ℝ))^2:= by
 let x:ℝ:= X
 let L:ℝ:= realLog x
 have e2:1 ≤ x:= by dsimp [x]; exact_mod_cast (by omega:1 ≤ X)
 have hx:0 < x:= lt_of_lt_of_le zero_lt_one e2
 have b9:0 ≤ L:= by dsimp [L,x]; linarith
 have r2:(T:ℝ) ≤ x:= hT.trans (by
   simpa only [rpow_one] using Qb e2
     (by norm_num:(1/16:ℝ) ≤ 1))
 have nl:realLog (T:ℝ) ≤ L:= log_nat_monotone (by change (T:ℝ) ≤ (X:ℝ) at r2; exact_mod_cast r2)
 have uh:realLog (Q:ℝ) ≤ L:= log_nat_monotone m4
 have tf:realLog (X+1:ℕ) ≤ 2*L:= log_add_one_le_twice hX
 have ci:sqrtR Q ≤ 2*x^(1/4:ℝ):= by
   apply (sqrt_le_sqrt hQ).trans_eq
   rw [ZK (by norm_num:(0:ℝ) ≤ 4), sqrt_eq_rpow,
     sqrt_eq_rpow, ←XD hx.le]
   norm_num
 have hK:sqrtR Q*(1+realLog Q) ≤ 4*x^(1/4:ℝ)*L:= by
   calc
     _ ≤ (2*x^(1/4:ℝ))*(2*L):= mul_le_mul ci (by dsimp [L,x] at *; linarith)
       (by have hh:=log_nat_nonneg Q; linarith) (by positivity)
     _ = _:= by ring
 have uc:((T*T:ℕ):ℝ) ≤ x^(1/8:ℝ):= by
   calc
     _ = (T:ℝ)^2:= by push_cast; ring
     _ ≤ (x^(1/16:ℝ))^2:= pow_le_pow_left₀ (Qd T) hT 2
     _ = _:= by rw [←rpow_natCast,←XD hx.le]; norm_num
 have th:realLog (T*T:ℕ) ≤ 2*L:= by
   calc
     _ = 2*realLog (T:ℝ):= by rw [cast_mul, ←pow_two,log_powR]; norm_num
     _ ≤ _:= by linarith
 have pz:x^(1/16:ℝ) ≤ x^(3/8:ℝ) :=
   Qb e2 (by norm_num)
 have uy:x^(5/16:ℝ) ≤ x^(3/8:ℝ) :=
   Qb e2 (by norm_num)
 have h1:(T:ℝ)*realLog T ≤ x^(3/8:ℝ)*L^2:= by
   calc
     _ ≤ x^(3/8:ℝ)*L:= mul_le_mul (hT.trans pz) nl (log_nat_nonneg _) (by positivity)
     _ ≤ _:= mulLeft_le (by dsimp [L,x] at *; nlinarith) (by positivity)
 have h2:(T:ℝ)*(2*realLog (X+1:ℕ)*(sqrtR Q*(1+realLog Q))) ≤
     16*x^(3/8:ℝ)*L^2:= by
   calc
     _ ≤ x^(1/16:ℝ)*(2*(2*L)*(4*x^(1/4:ℝ)*L)):= by gcongr
     _ = 16*x^(5/16:ℝ)*L^2:= by rw [show (5/16:ℝ)=1/16+1/4 by norm_num,Qp hx]; ring
     _ ≤ _:= by gcongr
 have h3:(((T*T:ℕ):ℝ)*realLog (T*T:ℕ))*(sqrtR Q*(1+realLog Q)) ≤
     8*x^(3/8:ℝ)*L^2:= by
   calc
     _ ≤ (x^(1/8:ℝ)*(2*L))*(4*x^(1/4:ℝ)*L):= by gcongr
     _ = _:= by rw [show (3/8:ℝ)=1/8+1/4 by norm_num,Qp hx]; ring
 unfold vaughanShortBound
 dsimp only
 change _ ≤ 32*x^(3/8:ℝ)*L^2
 nlinarith [Qe (Qn hx.le (3/8:ℝ)) (Qi L)]
lemma condHarmBound_le (hQ:Q ≤ X)
   (hL:1 ≤ realLog (X:ℝ)) :
   condHarmBound Q ≤ 3*realLog (X:ℝ):= by
 unfold condHarmBound
 rw [ZX,log_powR]
 have h:= log_nat_monotone hQ
 norm_num only [Nat.cast_ofNat]
 linarith
lemma sqrt_condHarmBound_le (hQ:Q ≤ X)
   (hL:1 ≤ realLog (X:ℝ)) :
   sqrtR (condHarmBound Q) ≤ 2*realLog (X:ℝ):= by
 apply (sqrt_le_sqrt (condHarmBound_le hQ hL)).trans
 apply (ZS (by linarith)).mpr
 nlinarith
lemma rpow_absorption {x L a b c:ℝ} (hx:0 < x) (hL:0 < L)
   (h:L^a ≤ x^b):x^(1-b)*L^c ≤ x*L^(c-a):= by
 calc
   _ = (x^(1-b)*L^(c-a))*L^a:= by rw [mul_assoc,←Qp hL,sub_add_cancel]
   _ ≤ (x^(1-b)*L^(c-a))*x^b :=
     mulLeft_le h (by positivity)
   _ = _:= by rw [mul_right_comm,←Qp hx,sub_add_cancel,rpow_one]
lemma rpow_absorption_of_exponents {x L a b a' b' c:ℝ} (hx:1 ≤ x) (hL:1 ≤ L) (h:L^a ≤ x^b) (ha:a' ≤ a) (hb:b ≤ b') :
   x^(1-b')*L^c ≤ x*L^(c-a') :=
 rpow_absorption (lt_of_lt_of_le zero_lt_one hx) (lt_of_lt_of_le zero_lt_one hL)
   ((Qb hL ha).trans
     (h.trans (Qb hx hb)))
lemma eventually_log_rpow_le_rpow (a:ℝ) {s:ℝ} (hs:0 < s) :
   ∀ᶠ x:ℝ in atTop, (realLog x)^a ≤ x^s:= by
 filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num:(0:ℝ)<1),
   eventually_ge_atTop (1:ℝ)] with x h hx
 simpa only [norm_eq_absR, Qh (Qn (log_nonnegR hx) _),
   Qh (Qn (by linarith:0≤x) _),one_mul] using h
lemma highCondBlockBound_log_le {Q X T R k:ℕ} {A:ℝ} (hA:0 < A) (hX:2 ≤ X) (hL:1 ≤ realLog (X:ℝ)) (m4:Q ≤ X)
   (hQ:(Q:ℝ) ≤ 4*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10))
   (hR:(realLog (X:ℝ))^(A+10) ≤ (R:ℝ))
   (hk:(k:ℝ) ≤ 6*realLog (X:ℝ))
   (hT:(T:ℝ) ≤ (X:ℝ)^(1/16:ℝ))
   (q5:(X:ℝ)^(1/32:ℝ) ≤ sqrtR (T+1:ℕ))
   (b7:(realLog (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ)) :
   highCondBlockBound Q X T R k ≤
     8000*(X:ℝ)*(realLog (X:ℝ))^(-A-3):= by
 let x:ℝ:= X
 let L:ℝ:= realLog x
 have e2:1 ≤ x:= by dsimp [x]; exact_mod_cast (by omega:1 ≤ X)
 have hx:0 < x:= lt_of_lt_of_le zero_lt_one e2
 have b5:1 ≤ L:= hL
 have b9:0 < L:= lt_of_lt_of_le zero_lt_one b5
 have j8:L^(-A-10) ≤ 1:= by
   simpa only [Wh] using Qb b5
     (show -A-10 ≤ 0 by linarith)
 have ek:(Q:ℝ) ≤ 4*x^(1/2:ℝ):= by
   apply hQ.trans
   exact (mulLeft_le j8 (by positivity)).trans_eq (mul_one _)
 have jp:= vaughanShortBound_nonneg Q X T
 have mc:= (condHarmBound_pos Q).le
 have u7:= vaughanShortBound_power_le hX hL m4 ek hT
 have u6:x^(7/8:ℝ)*L^2 ≤ x*L^(-A-3):= by
   convert rpow_absorption_of_exponents (c:=2) e2 b5 b7
     (show A+5 ≤ A+10 by linarith) (show (1/32:ℝ) ≤ 1/8 by norm_num) using 1 <;> norm_num
   all_goals ring_nf
   all_goals simp
 have fd:2*(Q:ℝ)*vaughanShortBound Q X T ≤ 256*x*L^(-A-3):= by
   calc
     _ ≤ 2*(4*x^(1/2:ℝ))*(32*x^(3/8:ℝ)*L^2):= by gcongr
     _ = 256*(x^(7/8:ℝ)*L^2):= by rw [show (7/8:ℝ)=1/2+3/8 by norm_num, Qp hx]; ring
     _ ≤ _:= by nlinarith [u6]
 have e7:(k:ℝ)*((k:ℝ)+1)*realLog    (X+1:ℕ) ≤ 84*L^3:= by
   calc
     _ ≤ (6*L)*(7*L)*(2*L):= by
       gcongr
       · dsimp [L,x] at *; linarith
       · exact log_add_one_le_twice hX
     _ = _:= by ring
 have go:0 < (R:ℝ):= (Qr b9 _).trans_le hR
 have qr:4*x/(R:ℝ)  ≤ 4*x*L^(-A-6):= by
   calc
     _ ≤ 4*x/L^(A+10):= divLeft_le (by positivity)
       (Qr b9 _) hR
     _ = 4*x*L^(-A-10):= by rw [show -A-10=-(A+10) by ring,Q8 b9.le,div_eq_mul_inv]
     _ ≤ _:= mulLeft_le
       (Qb b5 (by linarith)) (by positivity)
 have gm:x^(31/32:ℝ)*L ≤ x*L^(-A-6):= by
   convert rpow_absorption_of_exponents (c:=1) e2 b5 b7
     (show A+7 ≤ A+10 by linarith) (le_refl (1/32:ℝ)) using 1 <;> norm_num
   all_goals ring_nf
   all_goals simp
 have qq:16*sqrtR  (condHarmBound Q)*x/sqrtR (T+1:ℕ) ≤
     32*x*L^(-A-6):= by
   calc
     _ ≤ 16*(2*L)*x/x^(1/32:ℝ):= by
       apply div_le_div₀ (by positivity) ?_ (Qr hx _) q5
       gcongr
       exact sqrt_condHarmBound_le m4 hL
     _ = 32*(x^(31/32:ℝ)*L):= by
       rw [show (31/32:ℝ)=1-1/32 by norm_num,Real.rpow_sub hx,rpow_one]
       ring
     _ ≤ _:= by nlinarith [gm]
 have qp:4*(Q:ℝ)*condHarmBound  Q*sqrtR X ≤ 48*x*L^(-A-6):= by
   calc
     _ ≤ 4*(4*x^(1/2:ℝ)*L^(-A-10))*(3*L)*x^(1/2:ℝ):= by
       rw [sqrt_eq_rpow]
       gcongr
       exact condHarmBound_le m4 hL
     _ = 48*x*L^(-A-9):= by
       rw [show -A-9=(-A-10)+1 by ring,Qp b9,rpow_one]
       have hh:x^(1/2:ℝ)*x^(1/2:ℝ)=x:= by rw [←Qp hx]; norm_num
       calc
         _ = 48*(x^(1/2:ℝ)*x^(1/2:ℝ))*(L^(-A-10)*L):= by ring
         _ = _:= by rw [hh]
     _ ≤ _:= mulLeft_le
       (Qb b5 (by linarith)) (by positivity)
 have y6:= add_le_add (add_le_add qr qq) qp
 have m1:((k:ℝ)*((k:ℝ)+1)*realLog     (X+1:ℕ))*
     (4*x/(R:ℝ)+16*sqrtR (condHarmBound Q)*x/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*condHarmBound Q*sqrtR X) ≤ 7056*x*L^(-A-3):= by
   calc
     _ ≤ (84*L^3)*(84*x*L^(-A-6)):= by
       apply mul_le_mul e7 (by linarith [y6]) (by positivity) (by positivity)
     _ = _:= by
       rw [show -A-3=(-A-6)+3 by ring,Qp b9]
       norm_num
       ring
 unfold highCondBlockBound
 change _ ≤ 8000*x*L^(-A-3)
 nlinarith [mul_pos hx (Qr b9 (-A-3))]
open Filter Topology
lemma exists_vaughan_log_parameters (hA:0 < A) {X:ℕ}
   (hX:16 ≤ X) (hL:2 ≤ realLog (X:ℝ))
   (b7:(realLog (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ)) :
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
 have tg:(16:ℝ) ≤ x:= by dsimp [x]; exact_mod_cast hX
 have e2:1 ≤ x:= by linarith
 have hx:0 < x:= by linarith
 have b5:1 ≤ L:= by dsimp [L,x]; linarith
 have b9:0 < L:= by linarith
 have hB:0 < B:= by dsimp [B]; linarith
 have es:1 ≤ L^B:= QC b5 hB.le
 have j8:L^(-B) ≤ 1:= by simpa only [Wh] using Qb b5 (neg_nonpos.mpr hB.le)
 have sg:L^B*L^B ≤ x^(1/2:ℝ):= by
   calc
     _ ≤ x^(1/32:ℝ)*x^(1/32:ℝ):= mul_le_mul b7 b7 (by positivity) (by positivity)
     _ = x^(1/16:ℝ):= by rw [←Qp hx]; norm_num
     _ ≤ _:= Qb e2 (by norm_num)
 have py:-B = -A-10:= by dsimp [B]; ring
 have bt:y = 2*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10):= by simp only [y,py,L,x]
 have x0:L^B ≤ y:= by
   have he:L^B*L^(-B)=1:= by rw [←Qp b9]; simp
   calc
     _ = (L^B*L^B)*L^(-B):= by rw [mul_assoc,he,mul_one]
     _ ≤ x^(1/2:ℝ)*L^(-B):= mulRight_le sg (by positivity)
     _ ≤ y:= by dsimp [y]; nlinarith [Qe (Qn hx.le (1/2:ℝ)) (Qn b9.le (-B))]
 have ia:1 ≤ y:= es.trans x0
 have nu:r ≤ m:= dyadicExponent_mono x0
 have p2:= dyadicUpper_bounds es
 have j9:= dyadicUpper_bounds ia
 have fk:4*x^(1/2:ℝ) ≤ x:= by
   rw [←sqrt_eq_rpow]
   have hs:sqrtR x ≤ x/4:= by
     apply (ZS (by positivity)).mpr
     nlinarith
   linarith
 have jl:2*y ≤ x:= by
   calc
     _ = 4*x^(1/2:ℝ)*L^(-B):= by dsimp [y]; ring
     _ ≤ 4*x^(1/2:ℝ):= (mulLeft_le j8 (by positivity)).trans_eq (mul_one _)
     _ ≤ _:= fk
 have da:2^m ≤ X:= by
   have hh:((2^m:ℕ):ℝ) ≤ (X:ℝ):= j9.2.trans jl
   exact_mod_cast hh
 have jk:y ≤ (X+1:ℕ):= by
   push_cast
   linarith
 have ow:m ≤ k:= dyadicExponent_mono jk
 have k0:= vaughanBinaryExponent_bounds (show 2 ≤ X by omega) (show 1 ≤ realLog (X:ℝ) by linarith)
 have x7:r+(m-r)=m:= ZY nu
 refine ⟨T,k,r,m-r,k0.1,?_,?_,?_,?_,?_,?_,k0.2,?_,?_⟩
 · rw [x7,←bt]
   exact j9.1.le
 · simpa only [x7] using da
 · rw [x7]
   calc
     _ ≤ 2*y:= j9.2
     _ = _:= by rw [bt]; ring
 · exact p2.1.le
 · exact p2.2
 · exact (by exact_mod_cast (sub_leN m r).trans ow:((m-r:ℕ):ℝ) ≤ k).trans k0.2
 · exact Q5 (Qn hx.le _)
 · have ht:= (Q4 (x^(1/16:ℝ))).le
   have hh:= sqrt_le_sqrt ht
   rw [sqrt_eq_rpow,←XD hx.le] at hh
   norm_num at hh
   simpa only [Nat.cast_add,cast_one] using hh
lemma endpt_errors_nat_log_bound (hA:0 < A) (hM:0 ≤ M)
   {X Q:ℕ} (hX:16 ≤ X) (hL:2 ≤ realLog (X:ℝ))
   (b7:(realLog (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ))
   (hQ:(Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10))
   (b6:∀     d:ℕ, 0 < d → (d:ℝ) ≤ (realLog (X:ℝ))^(A+11) →
     ∀ χ:DirChar d, χ.IsPrimitive →
       ‖primeCharError (X:ℝ) χ‖ ≤ M*(X:ℝ)*(realLog (X:ℝ))^(-2*A-14)) :
   (∑ q∈IccF 1 Q,(endptError (X:ℝ) q:ℝ)) ≤
     (8*M+192024)*(X:ℝ)*(realLog (X:ℝ))^(-A):= by
 obtain ⟨T,k,r,n,hk,eb,en,hP,ku,ej,hn,pc,hT,q5⟩ :=
   exists_vaughan_log_parameters hA hX hL b7
 let P:ℕ:= 2^(r+n)
 let R:ℕ:= 2^r
 let x:ℝ:= X
 let L:ℝ:= realLog x
 have e2:1 ≤ x:= by dsimp [x]; exact_mod_cast (by omega:1 ≤ X)
 have hx := lt_of_lt_of_le zero_lt_one e2
 have b5:1 ≤ L:= by dsimp [L,x]; linarith
 have b9 := lt_of_lt_of_le zero_lt_one b5
 have aq:Q ≤ P:= by
   exact_mod_cast hQ.trans eb
 have hH := harm_le_twice_log en b5
 have aw:(harmonic P:ℝ)^2 ≤ 4*L^2:= by nlinarith [harm_real_nonneg P]
 have bb:(∑ d∈IccF 1 R,primErrorMass x d/(d.totient:ℝ)) ≤
     (R:ℝ)*(M*x*L^(-2*A-14)):= by
   apply small_cond_mass_le (by positivity)
   intro d hd dz χ hχ
   apply b6 d hd ?_ χ hχ
   calc
     (d:ℝ) ≤ R:= by exact_mod_cast dz
     _ ≤ 2*L^(A+10):= ej
     _ ≤ L*L^(A+10):= mulRight_le hL (by positivity)
     _ = _:= by rw [show A+11=1+(A+10) by ring,Qp b9 1 (A+10),rpow_one]
 have q7:(∑          d∈IccF 1 R,primErrorMass x d/(d.totient:ℝ)) *
     (harmonic P:ℝ)^2 ≤ 8*M*x*L^(-A):= by
   calc
     _ ≤ (2*L^(A+10)*(M*x*L^(-2*A-14)))*(4*L^2):= by
       apply mul_le_mul (bb.trans (mulRight_le ej (by positivity))) aw
         (Qi _) (by positivity)
     _ = 8*M*x*L^(-A-2):= by
       conv_rhs => rw [show -A-2=(A+10)+(-2*A-14)+2 by ring,
         Qp b9,Qp b9,Real.rpow_two]
       ring
     _ ≤ _:= mulLeft_le
       (Qb b5 (by linarith)) (by positivity)
 have g5:= highCondBlockBound_log_le hA (show 2 ≤ X by omega) b5 en
   hP ku pc hT q5 b7
 have t3:((n:ℝ)*highCondBlockBound         P X T R k)*(harmonic P:ℝ)^2 ≤
     192000*x*L^(-A):= by
   calc
     _ ≤ ((6*L)*(8000*x*L^(-A-3)))*(4*L^2):= by
       apply mul_le_mul (mul_le_mul hn g5 (highCondBlockBound_nonneg _ _ _ _ _) (by positivity))
         aw (Qi _) (by positivity)
     _ = _:= by
       conv_rhs => rw [show -A=(-A-3)+1+2 by ring,Qp b9,Qp b9,
         rpow_one,Real.rpow_two]
       ring
 have tb:(Nat.log 2 X:ℝ) ≤ 6*L:= by
   have n7:Nat.log 2 X ≤ dyadicExponent (X+1:ℕ):= by
     unfold dyadicExponent
     rw [floor_natCast]
     exact (Wj (le_succN X)).trans (le_succN _)
   exact (by exact_mod_cast n7:(Nat.log 2 X:ℝ) ≤ (dyadicExponent (X+1:ℕ):ℝ)).trans
     (vaughanBinaryExponent_bounds (show 2 ≤ X by omega) b5).2
 have ta := log_nat_monotone en
 have gg:(P:ℝ)*(Nat.log    2 X:ℝ)*realLog P ≤ 24*x*L^(-A):= by
   calc
     _ ≤ (4*x^(1/2:ℝ)*L^(-A-10))*(6*L)*L:= by gcongr
     _ = 24*x^(1/2:ℝ)*L^(-A-8):= by
       rw [show -A-8=(-A-10)+1+1 by ring,Qp b9,Qp b9,rpow_one]
       ring
     _ ≤ _:= by
       have np:x^(1/2:ℝ) ≤ x:= by
         simpa only [rpow_one] using (Qb e2
           (by norm_num:(1/2:ℝ) ≤ 1))
       apply mul_le_mul (mulLeft_le np (by norm_num:(0:ℝ) ≤ 24))
         (Qb b5 (by linarith)) (by positivity) (by positivity)
 have bh:= endpt_errors_finite_vaughan_reduction_of_le X T k r n Q hk aq
 apply bh.trans
 rw [add_mul]
 nlinarith [q7,t3,gg]
lemma endpt_errors_real_log_bound (hA:0 < A) (hM:0 ≤ M)
   (hx:0 ≤ x) (hX:16 ≤ ⌊x⌋₊) (hL:2 ≤ realLog (⌊x⌋₊:ℝ))
   (b7:(realLog (⌊x⌋₊:ℝ))^(A+10) ≤ (⌊x⌋₊:ℝ)^(1/32:ℝ))
   (b6:∀     d:ℕ, 0 < d → (d:ℝ) ≤ (realLog (⌊x⌋₊:ℝ))^(A+11) →
     ∀ χ:DirChar d, χ.IsPrimitive →
       ‖primeCharError (⌊x⌋₊:ℝ) χ‖ ≤ M*(⌊x⌋₊:ℝ)*(realLog (⌊x⌋₊:ℝ))^(-2*A-14)) :
   (∑ q∈IccF 1 ⌊x^(1/2:ℝ)*(realLog x)^(-(A+10))⌋₊,(endptError x q:ℝ)) ≤
     ((8*M+192028)*(2:ℝ)^A)*x*(realLog x)^(-A):= by
 let X:ℕ:= ⌊x⌋₊
 let Q:ℕ:= ⌊x^(1/2:ℝ)*(realLog x)^(-(A+10))⌋₊
 let L:ℝ:= realLog (X:ℝ)
 have tr:(16:ℝ) ≤ X:= by
   exact_mod_cast hX
 have rd:(1:ℝ) ≤ X:= by linarith
 have d6:(0:ℝ) < X:= by linarith
 have e1 := Q5 hx
 have gj := Q4 x
 have b5:1 ≤ L:= by dsimp [L,X]; linarith
 have b9:0 < L:= by linarith
 have v6 := Qw d6 e1
 have oz := b9.trans_le v6
 have pa:realLog x ≤ 2*L :=
   calc
     _ ≤ realLog (X+1:ℕ):= Qw (d6.trans_le e1) (by push_cast; linarith)
     _ ≤ _:= log_add_one_le_twice (by omega)
 have i6:x^(1/2:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ):= by
   rw [←sqrt_eq_rpow,←sqrt_eq_rpow]
   calc
     _ ≤ sqrtR (4*(X:ℝ)):= sqrt_le_sqrt (by linarith)
     _ = _:= by rw [ZK (by norm_num:(0:ℝ) ≤ 4)]; norm_num
 have hQ:(Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)*L^(-A-10):= by
   calc
     _ ≤ x^(1/2:ℝ)*(realLog x)^(-(A+10)):= Q5 (by positivity)
     _ ≤ (2*(X:ℝ)^(1/2:ℝ))*L^(-(A+10)):= mul_le_mul i6
       (QO b9 v6 (by linarith)) (by positivity) (by positivity)
     _ = _:= by congr 1; congr 1; ring
 have j8:L^(-A-10) ≤ 1:= by
   simpa only [Wh] using Qb b5
     (show -A-10 ≤ 0 by linarith)
 have m4:Q  ≤ X:= by
   have s7:2*(X:ℝ)^(1/2:ℝ) ≤ X:= by
     rw [←sqrt_eq_rpow]
     have hs:sqrtR (X:ℝ) ≤ (X:ℝ)/2:= by
       apply (ZS (by positivity)).mpr
       nlinarith
     linarith
   have pr:2*(X:ℝ)^(1/2:ℝ)*L^(-A-10) ≤ 2*(X:ℝ)^(1/2:ℝ):= by
     simpa only [mul_one] using mulLeft_le j8
       (by positivity:0 ≤ 2*(X:ℝ)^(1/2:ℝ))
   have hh := hQ.trans (pr.trans s7)
   exact_mod_cast hh
 have jx:= endpt_errors_nat_log_bound hA hM hX hL b7 hQ b6
 have hH := harm_le_twice_log m4 b5
 have t6:L^2 ≤ (X:ℝ)*L^(-A):= by
   convert rpow_absorption_of_exponents (c:=2) rd b5 b7
     (show A+2 ≤ A+10 by linarith) (show (1/32:ℝ) ≤ 1 by norm_num) using 1 <;> norm_num
 have o8:(∑ q∈IccF 1 Q,(endptError x q:ℝ)) ≤
     (8*M+192028)*(X:ℝ)*L^(-A):= by
   have hh:= sum_endptError_le_floor_add_harm hx Q
   have aw:(harmonic Q:ℝ)^2 ≤ 4*L^2:= by nlinarith [harm_real_nonneg Q]
   nlinarith [jx,hh,t6,aw]
 have ip:L^(-A)        ≤ (2:ℝ)^A*(realLog x)^(-A):= by
   calc
     _ ≤ (realLog x/2)^(-A):= QO (by linarith)
       (by linarith) (by linarith)
     _ = _:= by
       rw [Real.div_rpow (by linarith:0 ≤ realLog x) (by norm_num:(0:ℝ) ≤ 2),
         Q8 (by norm_num:(0:ℝ) ≤ 2),div_inv_eq_mul]
       ring
 apply o8.trans
 calc
   _ ≤ (8*M+192028)*x*((2:ℝ)^A*(realLog x)^(-A)):= by gcongr
   _ = _:= by ring
lemma bombieriVinogradov_of_siegelWalfisz (hs:SiegelWalfisz):BombieriVinogradov:= by
 intro A hA
 obtain ⟨M,hM,x₀,ib,rj⟩:= hs (2*A+14) (A+11) (by linarith) (by linarith)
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
     with x hx hX hL jm hp
   apply endpt_errors_real_log_bound hA hM.le hx hX hL hp
   intro d hd qe χ hχ
   convert rj (⌊x⌋₊:ℝ) jm d hd qe χ hχ using 1
   congr 1
   congr 1
   ring
 obtain ⟨z,hz⟩:= eventually_atTop.mp he
 refine ⟨max z 2,by linarith [le_max_right z (2:ℝ)],?_⟩
 intro x hx
 exact hz x ((le_max_left z (2:ℝ)).trans hx)
open Complex Filter Topology
def poleRemovedL (χ:DirChar q):ℂ → ℂ :=
 if χ = 1 then LFunctionTrivChar₁ q else χ.LFunction
def primeLogDerivativeRegular (χ:DirChar q) (s:ℂ):ℂ :=
 -deriv (poleRemovedL χ) s/poleRemovedL χ s
lemma poleRemovedL_diff (χ:DirChar q):Differentiable ℂ (poleRemovedL χ):= by
 unfold poleRemovedL
 split_ifs with hχ
 · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
 · exact differentiable_LFunction hχ
lemma poleRemovedL_ne_zero (χ:DirChar q) {s:ℂ} (hs:1 ≤ s.re) :
   poleRemovedL χ s ≠ 0:= by
 unfold poleRemovedL
 split_ifs with hχ
 · rcases eq_or_ne s 1 with rfl | c4
   · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
   · rw [LFunctionTrivChar₁, QD c4]
     refine mul_ne_zero (Xh.mpr c4) ?_
     exact DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr c4) hs
 · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs
lemma primeLogDerivativeRegular_analytAt (χ:DirChar q) {s:ℂ} (hs:poleRemovedL χ s ≠ 0) :
   AnalyticAt ℂ (primeLogDerivativeRegular χ) s:= by
 have h:= (poleRemovedL_diff χ).analyticAt s
 exact h.deriv.neg.div h hs
lemma primeLogDerivativeRegular_eq (χ:DirChar q) {s:ℂ} (hs:1 < s.re) :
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
   simp [primeLogDerivativeRegular, poleRemovedL]
   rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q c4,
     LFunctionTrivChar₁, QD c4]
   field_simp
   ring
 · simp [primeLogDerivativeRegular, poleRemovedL, hχ]
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
def discrTail (A:ℝ → ℂ) (u:ℝ) (s:ℂ):ℂ :=
 ∫ t in Ioi u, A t*(t:ℂ)^(-(s+1))
lemma discrTail_integrable {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0 ≤ D)
   (hA:Measurable A) (a6:∀ t, u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   IntegrableOn (λ t ↦ A t*(t:ℂ)^(-(s+1))) (Ioi u):= by
 have hp:(-(s+1)).re < -1:= by simp [neg_re, add_re]; linarith
 have hi:= (integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
 have hm:= (integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
 refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
 rw [norm_mul, norm_eq_absR, Qh (Qe hD (norm_nonneg _))]
 exact mulRight_le (a6 t ht) (norm_nonneg _)
lemma discrTail_norm_le {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (_hD:0 ≤ D)
   (_hA:Measurable A) (a6:∀ t, u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   ‖discrTail A u s‖ ≤ D*u^(-s.re)/s.re:= by
 have hi:= (integrableOn_Ioi_rpow_of_lt (by linarith:-s.re-1 < -1) hu).const_mul D
 calc
   _ ≤ ∫ t in Ioi u, D*t^(-s.re-1):= by
     apply norm_integral_le_of_norm_le hi
     filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
     rw [norm_mul, Qz (hu.trans ht)]
     simp [neg_re, add_re, neg_add_rev]
     have he:-1+-s.re = -s.re-1:= by ring
     rw [he]
     exact mulRight_le (a6 t ht) (Qn (hu.trans ht).le _)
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
   (hA:Measurable A) (a6:∀ t, u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   DifferentiableAt ℂ (discrTail A u) s:= by
 let B:= (Ioi u).indicator A
 have hm:Measurable B:= hA.indicator measurableSet_Ioi
 have hb:∀ t, ‖B t‖ ≤ D:= by
   intro t
   by_cases ht:u < t
   · simpa [B,ht] using a6 t ht
   · simpa [B,ht] using hD
 have kc:LocallyIntegrableOn B (Ioi 0) :=
   ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
     (.of_forall (λ t ↦ (hb t).trans (XI D)))).locallyIntegrableOn _
 have jo:B =O[atTop] (λ t:ℝ ↦ t^(-(0:ℝ))):= by
   refine isBigO_iff.mpr ⟨D,XP ?_⟩
   intro t
   simpa using hb t
 have kp:B =O[𝓝[>] 0] (λ t:ℝ ↦ t^(-(-s.re-1))):= by
   refine isBigO_iff.mpr ⟨0,?_⟩
   filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
   simp [B,not_lt.mpr ht.le]
 have hd:= mellin_differentiableAt_of_isBigO_rpow kc jo
   (by simpa using hs:(-s).re < 0) kp (by simp:-s.re-1 < (-s).re)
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
       _ ≤ ∑ n ∈ range N, ‖f n‖:= Q9 _ _
       _ ≤ ∑ _n ∈ range N, (1:ℝ):= Qf (λ n _ ↦ hb n)
       _ = N:= by simp
       _ ≤ q:= by exact_mod_cast hN.le
   · have he := ZY (not_lt.mp hN)
     rw [←he, sum_range_add, hz, zero_add]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
lemma char_sum_range_zero {χ:DirChar q} (hχ:χ ≠ 1):∑ n ∈ range q, χ (n:ZMod q) = 0:= by
 rw [←Qm]
 have he:= (ZMod.finEquiv q).toEquiv.sum_comp χ
 cases q with
 | zero => exact (NeZero.ne 0 rfl).elim
 | succ q =>
   have hz:= he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
   calc
     _ = ∑ i:Fin (q+1), χ (i:Fin (q+1)):= by
       apply sum_congr rfl
       intro i hi
       congr 1
       exact Fin.cast_val_eq_self i
     _ = 0:= hz
lemma char_sum_Icc_norm_le {χ:DirChar q} (hχ:χ ≠ 1) (N:ℕ):‖∑ n ∈ Icc 1 N, χ (n:ZMod q)‖ ≤ q+1:= by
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
   _ ≤ ‖χ (0:ZMod q)+∑ n ∈ Icc 1 N, χ (n:ZMod q)‖+‖χ 0‖:= QE _ _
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
lemma regularSeries_eq_LSeries_sub {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hf:∀ n, ‖f n‖ ≤ 1) (hD:0 ≤ D)
   (hb:∀ t, 1 < t → ‖seriesDiscr f c t‖ ≤ D) {s:ℂ} (hs:1 < s.re) :
   regularSeries f c s = LSeries f s-c/(s-1):= by
 have hO:(λ n ↦ ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] (λ n ↦ (n:ℝ)^(1:ℝ)):= by
   refine isBigO_iff.mpr ⟨1, .of_forall (λ n ↦ ?_)⟩
   simp only [rpow_one, one_mul, norm_eq_absR]
   rw [Qh (sum_nonneg (λ _ _ ↦ norm_nonneg _))]
   calc
     _ ≤ ∑ _k ∈ Icc 1 n, (1:ℝ):= Qf (λ n _ ↦ hf n)
     _ ≤ |(n:ℝ)|:= by simp
 rw [LSeries_eq_mul_integral' f Ql hs hO]
 have dn:= discrTail_integrable zero_lt_one hD (measurable_seriesDiscr f c) hb
   (zero_lt_one.trans hs)
 have hi:= integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one
 have he (t:ℝ) (ht:1 < t) :
     (∑ k ∈ Icc 1 ⌊t⌋₊, f k)*(t:ℂ)^(-(s+1)) =
     seriesDiscr f c t*(t:ℂ)^(-(s+1))+c*(t:ℂ)^(-s):= by
   have k5:(t:ℂ) ≠ 0:= by exact_mod_cast (zero_lt_one.trans ht).ne'
   have z5:(t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s):= by
     nth_rw 1 [←Xf (t:ℂ)]
     rw [←Xg _ _ k5]
     congr 1
     ring
   dsimp [seriesDiscr]
   rw [sub_mul, mul_assoc c, z5]
   ring
 have h4:s-1 ≠ 0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 have hv:∫ t in Ioi (1:ℝ), (t:ℂ)^(-s) = 1/(s-1):= by
   rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one]
   simp only [ofReal_one, one_cpow]
   have he:-s+1 = -(s-1):= by ring
   rw [he, neg_div_neg_eq]
 rw [setIntegral_congr_fun measurableSet_Ioi he,
   integral_add dn (hi.const_mul c), integral_const_mul, hv]
 dsimp [regularSeries,discrTail]
 field_simp [h4]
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
 have f7:(1:ℝ) ≤ N:= by exact_mod_cast hN
 have h4:s ≠ 0:= Complex.ne_zero_of_re_pos hs
 have hd (t:ℝ) (ht:t ∈ Set.Icc 1 (N:ℝ)) :
     HasDerivAt (λ t:ℝ ↦ (t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-(s+1))) t:= by
   rw [show -(s+1) = -s-1 by ring]
   exact hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le ht.1).ne') (neg_ne_zero.mpr h4)
 have gi:ContinuousOn (λ t:ℝ ↦ (-s)*(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)):= by
   intro t ht
   exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
     (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt
 have hi:IntegrableOn (deriv (λ t:ℝ ↦ (t:ℂ)^(-s))) (Set.Icc 1 (N:ℝ)) :=
   gi.integrableOn_Icc.congr_fun (λ t ht ↦ (hd t ht).deriv.symm) measurableSet_Icc
 have ha:= sum_mul_eq_sub_sub_integral_mul' f hN (λ t ht ↦ (hd t (by simpa using ht)).differentiableAt) (by simpa using hi)
 have he:(insert 1 (IocF 1 N):Finset ℕ) = IccF 1 N:= by
   ext k
   simp only [mem_insertF,memIocF,memIccF]
   omega
 have hint:(∫ t in Set.Ioc (1:ℝ) (N:ℝ),
     deriv (λ t:ℝ ↦ (t:ℂ)^(-s)) t*∑ k ∈ Icc 0 ⌊t⌋₊, f k) =
     (-s)*∫ t in (1:ℝ)..N, (∑ k ∈ Icc 1 ⌊t⌋₊, f k)*(t:ℂ)^(-(s+1)):= by
   rw [intervalIntegral.integral_of_le f7, ←integral_const_mul]
   apply setIntegral_congr_fun measurableSet_Ioc
   intro t ht
   dsimp only
   rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,sum_Icc_zero_eq hf]
   ring
 simp at ha
 rw [hint] at ha
 simp [sum_Icc_zero_eq hf] at ha
 conv_lhs => rw [←he,Xo (by simp)]
 simp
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
   simp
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
 have f7:(1:ℝ) ≤ N:= by exact_mod_cast hN
 have c7:(N:ℂ) ≠ 0:= by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
 have hi:= discrTail_integrable zero_lt_one hD (measurable_seriesDiscr f c) hb hs
 have d3:= intervalIntegral.integral_Ioi_sub_Ioi hi f7
 have hp:∀ t ∈ Set.Icc (1:ℝ) (N:ℝ),
     (t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s):= by
   intro t ht
   have k5:(t:ℂ) ≠ 0:= by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
   nth_rw 1 [←Xf (t:ℂ)]
   rw [←Xg _ _ k5]
   congr 1
   ring
 have p6:IntervalIntegrable (λ t:ℝ ↦ (t:ℂ)^(-s)) volume 1 N :=
   intervalIntegral.intervalIntegrable_cpow (.inr (by rw [Set.uIcc_of_le f7]; simp))
 have dn:IntervalIntegrable (λ t:ℝ ↦ seriesDiscr f c t*(t:ℂ)^(-(s+1))) volume 1 N :=
   (intervalIntegrable_iff_integrableOn_Ioc_of_le f7).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
 have hint:(∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1))) =
     (∫ t in (1:ℝ)..N, seriesDiscr f c t*(t:ℂ)^(-(s+1))) +
       c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s):= by
   rw [←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_add dn (p6.const_mul c)]
   apply intervalIntegral.integral_congr
   intro t ht
   rw [Set.uIcc_of_le f7] at ht
   dsimp [seriesDiscr]
   rw [sub_mul,mul_assoc c,hp t ht]
   ring
 have b0:= wted_sum_abel hf hN hs
 rw [hint, ←d3] at b0
 have a5:(N:ℂ)*(N:ℂ)^(-s) = (N:ℂ)^(1-s):= by
   nth_rw 1 [←Xf (N:ℂ)]
   rw [←Xg _ _ c7]
   congr 1
 have hc:= cpow_sub_eq_mul_intervalInt f7 s
 simp at hc
 dsimp [regularSeries,discrTail]
 rw [b0]
 simp [seriesDiscr, floor_natCast]
 rw [sub_mul,mul_assoc c,a5,sub_eq_iff_eq_add.mp hc]
 ring
lemma sum_cpow_norm_le {f:ℕ → ℂ} (hf:∀ n, ‖f n‖ ≤ 1) {ε:ℝ} (hε:0 < ε)
   {s:ℂ} (hs:1-ε ≤ s.re) {N:ℕ} (_hN:1 ≤ N) :
   ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ ≤
     (∑' n:ℕ, (n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):= by
 have fj:Summable (λ n:ℕ ↦ (n:ℝ)^(-1-ε)) :=
   X6.mpr (by linarith)
 calc
   _ ≤ ∑ n ∈ Icc 1 N, ‖f n*(n:ℂ)^(-s)‖:= Q9 _ _
   _ ≤ ∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε)*(N:ℝ)^(2*ε):= by
     apply Qf
     intro n hn
     have n4:(1:ℝ) ≤ n:= by exact_mod_cast (mem_Icc.mp hn).1
     have or:(n:ℝ) ≤ N:= by exact_mod_cast (mem_Icc.mp hn).2
     have c7:= zero_lt_one.trans_le n4
     rw [norm_mul]
     have jy:(n:ℂ) = ((n:ℝ):ℂ):= by simp
     rw [jy,Qz c7,neg_re]
     calc
       _ ≤ (n:ℝ)^(-s.re):= by simpa using mulRight_le (hf n) (Qn c7.le (-s.re))
       _ ≤ (n:ℝ)^(-1+ε):= Qb n4 (by linarith)
       _ = (n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε):= by rw [←Qp c7]; congr 1; ring
       _ ≤ _:= mulLeft_le (QG c7.le or (by positivity))
         (Qn c7.le _)
   _ = (∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):= by rw [sum_mul]
   _ ≤ _:= mulRight_le (fj.sum_le_tsum _ (λ n _ ↦ Qn n.cast_nonneg _))
     (Qn N.cast_nonneg _)
lemma norm_intervalInt_cpow_le {ε N:ℝ} (hε:0 < ε) (hN:1 ≤ N)
   {s:ℂ} (hs:1-ε ≤ s.re) :
   ‖∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ N^ε/ε:= by
 have hn:(0:ℝ) ∉ Set.uIcc 1 N:= by rw [Set.uIcc_of_le hN]; simp
 calc
   _ ≤ ∫ t in (1:ℝ)..N, t^(-1+ε):= by
     apply intervalIntegral.norm_integral_le_of_norm_le hN
       (.of_forall (λ t ht ↦ ?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
     rw [Qz (zero_lt_one.trans ht.1),neg_re]
     exact Qb ht.1.le (by linarith)
   _ = (N^ε-1)/ε:= by
     rw [integral_rpow (.inl (by linarith:-1 < -1+ε))]
     have he:-1+ε+1 = ε:= by ring
     simp [he]
   _ ≤ _:= divRight_le (by linarith) hε.le
lemma regularSeries_norm_cutoff {f:ℕ → ℂ} {c:ℂ} {D ε:ℝ} (w2:f 0 = 0) (hf:∀ n, ‖f n‖ ≤ 1) (hc:‖c‖ ≤ 1) (hD:0 ≤ D)
   (hb:∀ t, 1 ≤ t → ‖seriesDiscr f c t‖ ≤ D)
   (hε:0 < ε) (b8:ε ≤ 1/2) {N:ℕ} (hN:1 ≤ N) {s:ℂ}
   (hs:1-ε ≤ s.re) (vd:D*(1+‖s‖) ≤ N) :
   ‖regularSeries f c s‖ ≤ ((∑' n:ℕ, (n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε):= by
 have f7:(1:ℝ) ≤ N:= by exact_mod_cast hN
 have s1:= zero_lt_one.trans_le f7
 have h4:0 < s.re:= by linarith
 have f4:1/2 ≤ s.re:= by linarith
 have d3:= discrTail_norm_le s1 hD (measurable_seriesDiscr f c)
   (λ t ht ↦ hb t (f7.trans ht.le)) h4
 have w7:‖seriesDiscr f c N*(N:ℂ)^(-s)‖ ≤ D*(N:ℝ)^(-s.re):= by
   rw [norm_mul, ←ofReal_natCast N, Qz s1,neg_re]
   exact mulRight_le (hb _ f7) (Qn s1.le _)
 have b6:‖seriesDiscr     f c N*(N:ℂ)^(-s)‖ +
     ‖s*discrTail (seriesDiscr f c) N s‖ ≤ 2*(N:ℝ)^ε:= by
   have ht:D*(N:ℝ)^(-s.re)/s.re ≤ 2*D*(N:ℝ)^(-s.re):= by
     apply (div_le_iff₀ h4).mpr
     have hn:= Qn s1.le (-s.re)
     nlinarith [Qe hD hn,Qe (Qe hD hn) (QB.mpr f4)]
   have he:(N:ℝ)*(N:ℝ)^(-s.re) ≤ (N:ℝ)^ε:= by
     nth_rw 1 [←rpow_one (N:ℝ)]
     rw [←Qp s1]
     apply Qb f7
     linarith
   calc
     _ ≤ D*(N:ℝ)^(-s.re)+‖s‖*(2*D*(N:ℝ)^(-s.re)):= by
       nth_rw 2 [norm_mul]
       exact add_le_add w7 (mulLeft_le (d3.trans ht) (norm_nonneg s))
     _ ≤ 2*(N:ℝ)*(N:ℝ)^(-s.re):= by
       have i1:D+2*‖s‖*D ≤ 2*(N:ℝ):= by nlinarith
       nlinarith [Qe (QB.mpr i1) (Qn s1.le (-s.re))]
     _ ≤ _:= by nlinarith [he]
 have hi:‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ (N:ℝ)^ε/ε:= by
   rw [norm_mul]
   exact (mulRight_le hc (norm_nonneg _)).trans (by simpa using norm_intervalInt_cpow_le hε f7 hs)
 have hp:(N:ℝ)^ε ≤ (N:ℝ)^(2*ε):= Qb f7 (by linarith)
 rw [regularSeries_cutoff w2 hD (λ t ht ↦ hb t ht.le) hN h4]
 calc
   _ ≤ ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ +
       (‖seriesDiscr f c N*(N:ℂ)^(-s)‖ +
       ‖s*discrTail (seriesDiscr f c) N s‖) +
       ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖:= by
     calc
       _ ≤ ‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s))-seriesDiscr f c N*(N:ℂ)^(-s) +
            s*discrTail (seriesDiscr f c) N s‖ +
            ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖:= QE _ _
       _ ≤ (‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s))-seriesDiscr f c N*(N:ℂ)^(-s)‖ +
            ‖s*discrTail (seriesDiscr f c) N s‖) +
            ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖:= add_le_add (Qo _ _) Q2
       _ ≤ _:= by
         have d2:= QE (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) (seriesDiscr f c N*(N:ℂ)^(-s))
         linarith
   _ ≤ ((∑' n:ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
     2*(N:ℝ)^ε+(N:ℝ)^ε/ε:= add_le_add (add_le_add (sum_cpow_norm_le hf hε hs hN) b6) hi
   _ ≤ ((∑' n:ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
     2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε:= by linarith [divRight_le hp hε.le]
   _ = _:= by ring
lemma regularSeries_norm_small_power (hε:0 < ε) (b8:ε ≤ 1/2) :
   ∃ K:ℝ, 0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
     f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
     (∀ t, 1 ≤ t → ‖seriesDiscr f c t‖ ≤ D) →
     ∀ s:ℂ, 1-ε ≤ s.re →
     ‖regularSeries f c s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε):= by
 let K₀:= (∑' n:ℕ, (n:ℝ)^(-1-ε))+2+1/ε
 have n6:0 < K₀:= by
   positivity
 refine ⟨K₀*2^(2*ε), by positivity, ?_⟩
 intro f c D w2 hf hc hD hb s hs
 let B:= (D+1)*(‖s‖+2)
 have hB:1 ≤ B:= by dsimp [B]; nlinarith [norm_nonneg s]
 let N:= ⌈B⌉₊
 have jg := X1 B
 have hN:1 ≤ N:= by exact_mod_cast (hB.trans jg)
 have sa:(N:ℝ) ≤ 2*B:= by
   have:= ZJ (zero_lt_one.trans_le hB).le
   linarith
 have t5:= regularSeries_norm_cutoff w2 hf hc hD hb hε b8 hN hs
   (show D*(1+‖s‖) ≤ (N:ℝ) from (by dsimp [B] at jg; nlinarith [norm_nonneg s]))
 calc
   _ ≤ K₀*(N:ℝ)^(2*ε):= t5
   _ ≤ K₀*(2*B)^(2*ε):= mulLeft_le
     (QG N.cast_nonneg sa (by positivity)) n6.le
   _ = _:= by rw [QV (by norm_num) (by linarith:0 ≤ B)]; ring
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
lemma discr_char_bound {χ:DirChar q} (hχ:χ ≠ 1) (t:ℝ) :
   ‖seriesDiscr (positiveCoeffs (λ n ↦ χ (n:ZMod q))) 0 t‖ ≤ q+1:= by
 simpa [seriesDiscr,sum_positiveCoeffs] using char_sum_Icc_norm_le hχ ⌊t⌋₊
lemma discr_const_bound (ht:1 ≤ t) :
   ‖seriesDiscr (positiveCoeffs (λ _ ↦ 1)) 1 t‖ ≤ 1:= by
 simp [seriesDiscr, sum_positiveCoeffs, sum_const, nsmul_eq_mul, Nat.card_Icc, add_sub_cancelN]
 rw [←ofReal_natCast,←ofReal_sub,norm_real,norm_eq_absR]
 have k5:= (show (0:ℝ) ≤ t by linarith)
 rw [abs_of_nonpos (sub_nonpos.mpr (Q5 k5))]
 have:= Q4 t
 linarith
lemma regularSeries_char_eq {χ:DirChar q} (hχ:χ ≠ 1) {s:ℂ} (hs:0 < s.re) :
   regularSeries (positiveCoeffs (λ n ↦ χ (n:ZMod q))) 0 s = χ.LFunction s:= by
 let f:= positiveCoeffs (λ n ↦ χ (n:ZMod q))
 have f5:AnalyticOnNhd ℂ (regularSeries f 0) {s:ℂ | 0 < s.re}:= by
   apply DifferentiableOn.analyticOnNhd ?_ (Qx.isOpen_preimage _ isOpen_Ioi)
   intro s hs
   exact (regularSeries_diffAt (by positivity:(0:ℝ) ≤ q+1)
     (λ t _ ↦ discr_char_bound hχ t) hs).differentiableWithinAt
 have hL:AnalyticOnNhd ℂ χ.LFunction {s:ℂ | 0 < s.re} :=
   λ s _ ↦ (differentiable_LFunction hχ).analyticAt s
 have he:regularSeries f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction:= by
   filter_upwards [(Qx.tendsto (2:ℂ)).eventually (Zq (by norm_num:(1:ℝ) < (2:ℂ).re))] with z hz
   rw [regularSeries_eq_LSeries_sub (positiveCoeffs_norm_le (λ n ↦ χ.norm_le_one _))
     (by positivity:(0:ℝ) ≤ q+1) (λ t _ ↦ discr_char_bound hχ t) hz]
   simp
   rw [LSeries_positiveCoeffs,DirichletCharacter.LFunction_eq_LSeries χ hz]
 exact f5.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ) ∈ {s:ℂ | 0<s.re} by norm_num) he hs
lemma LFunction_norm_small_power (hε:0 < ε) (b8:ε ≤ 1/2) :
   ∃ K:ℝ, 0 < K ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q), χ ≠ 1 →
     ∀ s:ℂ, 1-ε ≤ s.re →
     ‖χ.LFunction s‖ ≤ K*((q+2)*(‖s‖+2))^(2*ε):= by
 obtain ⟨K,hK,h⟩:= regularSeries_norm_small_power hε b8
 refine ⟨K,hK,λ q _ χ hχ s hs ↦ ?_⟩
 have he:= h _ 0 (q+1) (positiveCoeffs_zero _) (positiveCoeffs_norm_le (λ n ↦ χ.norm_le_one _))
   (by simp) (by positivity) (λ t _ ↦ discr_char_bound hχ t) s hs
 rw [regularSeries_char_eq hχ (by linarith)] at he
 convert he using 1
 congr 3
 ring
lemma regularSeries_deriv_norm_small_power (hε:0 < ε) (b8:ε ≤ 1/2) :
   ∃ K:ℝ, 0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
     f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
     (∀ t, 1 ≤ t → ‖seriesDiscr f c t‖ ≤ D) →
     ∀ s:ℂ, 1-ε/2 ≤ s.re →
     ‖deriv (regularSeries f c) s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε):= by
 obtain ⟨K,hK,h⟩:= regularSeries_norm_small_power hε b8
 refine ⟨K*2^(2*ε)/(ε/2),by positivity,?_⟩
 intro f c D w2 hf hc hD hb s hs
 have gy:0 < ε/2:= by positivity
 have h5 (z:ℂ) (hz:dist z s ≤ ε/2):1-ε ≤ z.re:= by
   have hd:= QF (s-z)
   rw [sub_re,←dist_eq_norm,dist_comm] at hd
   linarith
 have hd:DiffContOnCl ℂ (regularSeries f c) (ball s (ε/2)):= by
   apply DifferentiableOn.diffContOnCl
   rw [ZQ _ gy.ne']
   intro z hz
   exact (regularSeries_diffAt hD (λ t ht ↦ hb t ht.le) (by
     have:= h5 z (mem_closedBall.mp hz)
     linarith)).differentiableWithinAt
 have kq   (z:ℂ) (hz:z ∈ Metric.sphere s (ε/2)) :
     ‖regularSeries f c z‖ ≤ K*2^(2*ε)*((D+1)*(‖s‖+2))^(2*ε):= by
   have i9:= Metric.mem_sphere.mp hz
   have mv:= h5 z i9.le
   have a4:‖z‖+2 ≤ 2*(‖s‖+2):= by
     have:‖z‖ ≤ dist z s+‖s‖:= by simpa [dist_eq_norm] using Qo (z-s) s
     rw [i9] at this
     nlinarith [norm_nonneg s]
   calc
     _ ≤ K*((D+1)*(‖z‖+2))^(2*ε):= h f c D w2 hf hc hD hb z mv
     _ ≤ K*(2*((D+1)*(‖s‖+2)))^(2*ε):= mulLeft_le
       (QG (by positivity) (by nlinarith) (by positivity)) hK.le
     _ = _:= by rw [QV (by positivity) (by positivity)]; ring
 have q1:= Zn gy hd kq
 convert q1 using 1
 ring
open Finset
open Complex Filter Topology Finset
lemma power_series_tail_bound {a:ℕ → ℝ} {M r z:ℝ} (_hM:0 ≤ M)
   (hr:0 < r) (hz:0 ≤ z) (t8:z < r)
   (hb:∀ n, |a n| ≤ M/r^n) (N:ℕ) :
   |∑' n:ℕ, a (n+N)*z^(n+N)| ≤ M*(z/r)^N/(1-z/r):= by
 have hρ := Qy hz hr.le
 have q8 := (Wf hr).mpr t8
 have hg:= (Xk hρ q8).mul_left (M*(z/r)^N)
 have a6 (n:ℕ):‖a (n+N)*z^(n+N)‖ ≤ (M*(z/r)^N)*(z/r)^n:= by
   rw [norm_eq_absR,abs_mul,Qh (Q7 hz _)]
   calc
     _ ≤ (M/r^(n+N))*z^(n+N):= mulRight_le (hb _) (Q7 hz _)
     _ = M*(z/r)^(n+N):= by rw [div_pow]; ring
     _ = _:= by rw [pow_add]; ring
 have hn:= hg.of_nonneg_of_le (λ n ↦ norm_nonneg _) a6
 calc
   _ = ‖∑' n:ℕ, a (n+N)*z^(n+N)‖:= (norm_eq_absR _).symm
   _ ≤ ∑' n:ℕ, ‖a (n+N)*z^(n+N)‖:= X4 hn
   _ ≤ ∑' n:ℕ, (M*(z/r)^N)*(z/r)^n:= hn.tsum_le_tsum a6 hg
   _ = _:= by rw [Xw,tsum_geometric_of_lt_one hρ q8]; rfl
lemma residue_lower_bound_of_taylor {a:ℕ → ℝ} {R M r z:ℝ} {N:ℕ} (hM:0 ≤ M) (hr:0 < r) (hz:1 < z) (t8:z < r)
   (hb:∀ n, |a n| ≤ M/r^n) (q4:1-R ≤ a 0)
   (ha:∀ n, -R ≤ a n) (hN:1 ≤ N)
   (u1:(∑' n:ℕ, a n*z^n) ≤ R/(z-1))
   (d3:M*(z/r)^N/(1-z/r) ≤ 1/2) :
   (z-1)/2 ≤ R*z^N:= by
 have ge:∀ n, (if n=0 then 1 else (0:ℝ))-R*z^n ≤ a n*z^n:= by
   intro n
   by_cases hn:n=0
   · simpa [hn] using q4
   · simp [hn]
     nlinarith [mulRight_le (ha n) (Q7 (zero_lt_one.trans hz).le n)]
 have b3:= Qf (s:= range N) (λ n _ ↦ ge n)
 have a7:(∑ n ∈ range N, if n=0 then 1 else (0:ℝ)) = 1:= by simp [show 0 < N by omega]
 rw [sum_sub_distrib,a7,←mul_sum] at b3
 have o9:= power_series_tail_bound hM hr (zero_lt_one.trans hz).le t8 hb N
 have ht:-(1/2:ℝ) ≤ ∑' n:ℕ, a (n+N)*z^(n+N):= by
   have:= (QS.mp (o9.trans d3)).1
   linarith
 have hs:Summable (λ n:ℕ ↦ a n*z^n):= by
   have hρ:0 ≤ z/r:= by positivity
   have q8 := (Wf hr).mpr t8
   apply ((Xk hρ q8).mul_left M).of_norm_bounded
   intro n
   rw [norm_eq_absR,abs_mul,Qh (Q7 (zero_lt_one.trans hz).le _)]
   calc
     _ ≤ (M/r^n)*z^n:= mulRight_le (hb _) (Q7 (zero_lt_one.trans hz).le _)
     _ = _:= by rw [div_mul_eq_mul_div,div_pow]; ring
 have r5:= hs.sum_add_tsum_nat_add N
 have hm:1/2 ≤ R/(z-1)+R*(∑ n ∈ range N, z^n):= by linarith
 have c5:= geom_sum_mul z N
 have hv:= (le_div_iff₀ (sub_pos.mpr hz)).mp
   (show (1/2:ℝ) ≤ (R+R*(∑ n ∈ range N, z^n)*(z-1))/(z-1) from by
     rw [add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hz).ne']
     exact hm)
 have v9:R+R*(∑ n ∈ range N, z^n)*(z-1) = R*z^N:= by
   rw [mul_assoc R, c5]
   ring
 rw [v9] at hv
 linarith
def signedTaylorCoeff (H:ℂ → ℂ) (n:ℕ):ℝ :=
 (((-1:ℂ)^n)*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re
lemma signedTaylorCoeff_hasSum {H:ℂ → ℂ} {r z:ℝ} (hf:DifferentiableOn ℂ H (ball 2 r)) (hz:|z| < r) :
   HasSum (λ n ↦ signedTaylorCoeff H n*z^n) (H ((2-z:ℝ):ℂ)).re:= by
 have g3:((2-z:ℝ):ℂ) ∈ ball (2:ℂ) r:= by
   rw [Metric.mem_ball,dist_eq_norm]
   have he:((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ):= by push_cast; ring
   simpa [he,norm_real,norm_eq_absR] using hz
 have hs:= (Complex.hasSum_taylorSeries_on_ball hf g3).map Complex.reCLM Qx
 change HasSum (λ n ↦ ((n.factorial:ℂ)⁻¹ *
   ((((2-z:ℝ):ℂ)-2)^n*iteratedDeriv n H 2)).re) (H ((2-z:ℝ):ℂ)).re at hs
 convert hs using 1
 funext n
 dsimp [signedTaylorCoeff]
 have he:((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ):= by push_cast; ring
 rw [he, show (-(z:ℂ))^n = (-1:ℂ)^n*(z:ℂ)^n by rw [←mul_pow]; congr 1; ring]
 have f0:(n.factorial:ℂ)⁻¹*((-1:ℂ)^n*(z:ℂ)^n*iteratedDeriv n H 2) =
     ((-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2)*(z:ℂ)^n:= by ring
 rw [f0]
 simp [←Complex.ofReal_pow, mul_re]
lemma signedTaylorCoeff_norm_bound {H:ℂ → ℂ} {r M:ℝ} (hr:0 < r)
   (hf:DiffContOnCl ℂ H (ball 2 r))
   (hb:∀ s ∈ Metric.sphere 2 r, ‖H s‖ ≤ M) (n:ℕ) :
   |signedTaylorCoeff H n| ≤ M/r^n:= by
 have q1:= Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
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
 simpa using Qe hf hr
open scoped ComplexOrder in
lemma LSeries_two_re_ge_one {a:ℕ → ℂ} (ha:∀ n, 0 ≤ a n)
   (w8:1 ≤ a 1) (hc:LSeries.abscissaOfAbsConv a < (2:ℝ)) :
   1 ≤ (LSeries a 2).re:= by
 have hs:LSeriesSummable a 2:= LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
 have hl:= hs.le_tsum 1 (λ n _ ↦ LSeries.term_nonneg (ha n) 2)
 have k4:LSeries.term a 2 1 = a 1:= by simp
 rw [k4] at hl
 exact (Complex.le_def.mp (w8.trans hl)).1
open scoped ComplexOrder in
lemma signedTaylorCoeff_regular_nonneg {H:ℂ → ℂ} {a:ℕ → ℂ} {R:ℝ} (ha:∀ n, 0 ≤ a n) (w8:1 ≤ a 1)
   (hc:LSeries.abscissaOfAbsConv a < (2:ℝ))
   (he:H =ᶠ[𝓝 (2:ℂ)] λ s ↦ LSeries a s-(R:ℂ)/(s-1)) :
   1-R ≤ (H 2).re ∧ ∀ n, -R ≤ signedTaylorCoeff H n:= by
 have hL:AnalyticAt ℂ (LSeries a) 2:= LSeries_analyticOnNhd a 2 (by simpa using hc)
 have hP:AnalyticAt ℂ (λ s:ℂ ↦ (R:ℂ)/(s-1)) 2 :=
   analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
 constructor
 · rw [he.self_of_nhds]
   have h:= LSeries_two_re_ge_one ha w8 hc
   simp [show (2:ℂ)-1=1 by norm_num, sub_re]
   linarith
 · intro n
   unfold signedTaylorCoeff
   rw [he.iteratedDeriv_eq]
   change -R ≤ signedTaylorCoeff (λ s ↦ LSeries a s-(R:ℂ)/(s-1)) n
   rw [signedTaylorCoeff_sub hL hP,signedTaylorCoeff_pole]
   linarith [signedTaylorCoeff_LSeries_nonneg ha hc n]
lemma residue_poly_lower {a:ℕ → ℝ} {R A Q z ε:ℝ} (hA:0 ≤ A) (hQ:2 ≤ Q) (iz:12*A ≤ Q)
   (hz:1 < z) (n0:z ≤ 5/4) (ty:60*(z-1) ≤ ε)
   (hb:∀ n, |a n| ≤ (A*Q^4)/(3/2)^n)
   (q4:1-R ≤ a 0) (ha:∀ n, -R ≤ a n)
   (hv:(∑' n:ℕ, a n*z^n) ≤ R/(z-1)) :
   ((z-1)/(2*z))*Q^(-ε) ≤ R:= by
 have i5:0 < Q:= by linarith
 have el:1 ≤ Q:= by linarith
 have fz:0 < realLog Q:= log_posR (by linarith)
 have r0:0 < z:= by linarith
 have fy:0 < realLog z:= log_posR hz
 let N:ℕ:= ⌈60*realLog Q⌉₊
 have kv:60*realLog Q ≤ (N:ℝ):= X1 _
 have kw:(N:ℝ) < 60*realLog Q+1:= ZJ (by positivity)
 have hN:1 ≤ N:= by
   have:0 < (N:ℝ):= lt_of_lt_of_le (by positivity) kv
   exact_mod_cast (show 1 ≤ N from one_le_iff_ne_zeroN.mpr (by exact_mod_cast this.ne'))
 have hρ:0 ≤ z/(3/2):= by positivity
 have q8:z/(3/2) ≤ 5/6:= by linarith
 have fx:realLog (5/6:ℝ) ≤ -(1/6:ℝ):= by
   have:= Xs (by norm_num:(0:ℝ) < 5/6)
   linarith
 have dx:(z/(3/2))^N     ≤ Q^(-10:ℝ):= by
   calc
     _ ≤ (5/6:ℝ)^N:= pow_le_pow_left₀ hρ q8 N
     _ = Real.exp (realLog (5/6:ℝ)*(N:ℝ)):= by rw [←rpow_natCast,Zo (by norm_num:(0:ℝ) < 5/6)]
     _ ≤ Real.exp (realLog Q*(-10)):= by
       apply XE.mpr
       have sb:(0:ℝ) ≤ N:= Qd N
       nlinarith [mulRight_le fx sb]
     _ = _:= (Zo i5 _).symm
 have d3:(A*Q^4)*(z/(3/2))^N/(1-z/(3/2))    ≤ 1/2:= by
   have c2:0 < 1-z/(3/2):= by linarith
   have a5:Q^4*Q^(-10:ℝ)   ≤ Q⁻¹:= by
     calc
       _ = Q^(-6:ℝ):= by
         rw [←rpow_natCast,←Qp i5]
         norm_num
       _ ≤ Q^(-1:ℝ):= Qb el (by norm_num)
       _ = Q⁻¹:= Wo Q
   have hp:(A*Q^4)*(z/(3/2))^N ≤ A/Q:= by
     calc
       _ ≤ (A*Q^4)*Q^(-10:ℝ):= mulLeft_le dx (by positivity)
       _ ≤ A*Q⁻¹:= by rw [mul_assoc]; exact mulLeft_le a5 hA
       _ = _:= by rw [div_eq_mul_inv]
   have vm:A/Q ≤ 1/12:= (div_le_iff₀ i5).mpr (by linarith)
   apply (div_le_iff₀ c2).mpr
   nlinarith
 have ti:= residue_lower_bound_of_taylor (by positivity:(0:ℝ) ≤ A*Q^4)
   (by norm_num:(0:ℝ) < 3/2) hz (by linarith:z < 3/2) hb q4 ha hN hv d3
 have sx:z^N    ≤ z*Q^ε:= by
   have df:60*realLog z ≤ ε:= by
     have:= Xs r0
     linarith
   calc
     _ = Real.exp (realLog z*(N:ℝ)):= by rw [←rpow_natCast,Zo r0]
     _ ≤ Real.exp (realLog z+(realLog Q)*ε):= by
       apply XE.mpr
       have h1:= mulLeft_le kw.le fy.le
       have h2:= mulLeft_le df fz.le
       nlinarith
     _ = _:= by rw [Real.exp_add,Real.exp_log r0,Zo i5]
 have hR:0 ≤ R:= by
   by_contra! h
   have:= mul_neg_of_neg_of_pos h (pow_pos r0 N)
   linarith
 rw [Q8 i5.le,←div_eq_mul_inv]
 apply (div_le_iff₀ (Qr i5 ε)).mpr
 apply (div_le_iff₀ (by positivity:(0:ℝ) < 2*z)).mpr
 nlinarith
open Complex Filter Topology Finset Set MeasureTheory
def zetaRegular:ℂ → ℂ :=
 regularSeries (positiveCoeffs (λ _ ↦ 1)) 1
lemma zetaRegular_diffAt (hs:0 < s.re) :
   DifferentiableAt ℂ zetaRegular s :=
 regularSeries_diffAt Ql (λ _ ht ↦ discr_const_bound ht.le) hs
lemma zetaRegular_eq_of_one_lt_re (hs:1 < s.re) :
   zetaRegular s = riemannZeta s-1/(s-1):= by
 rw [zetaRegular,regularSeries_eq_LSeries_sub (positiveCoeffs_norm_le (by simp))
   Ql (λ _ ht ↦ discr_const_bound ht.le) hs,LSeries_positiveCoeffs]
 rw [show (λ _:ℕ ↦ (1:ℂ)) = 1 from rfl,LSeries_one_eq_riemannZeta hs]
lemma poleRemovedZeta_eq (hs:0 < s.re) :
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
     (Zq (by norm_num:(1:ℝ) < (2:ℂ).re))] with z hz
   have n0:z ≠ 1:= by intro h; simp [h] at hz
   rw [LFunctionTrivChar₁,QD n0,
     LFunctionTrivChar,LFunction_modOne_eq,
     zetaRegular_eq_of_one_lt_re hz]
   field_simp
   ring
 exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ) ∈ {s:ℂ | 0 < s.re} by norm_num) he hs
lemma zetaRegular_eq (hs:0 < s.re) (c4:s ≠ 1) :
   zetaRegular s = riemannZeta s-1/(s-1):= by
 have h:= poleRemovedZeta_eq hs
 rw [LFunctionTrivChar₁,QD c4,
   LFunctionTrivChar,LFunction_modOne_eq] at h
 have hn := Xh.mpr c4
 apply (mul_left_cancel₀ hn)
 rw [mul_sub,mul_div_cancel₀ _ hn]
 linear_combination -h
lemma regularSeries_norm_simple {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0 ≤ D)
   (hb:∀ t, 1 < t → ‖seriesDiscr f c t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   ‖regularSeries f c s‖ ≤ ‖c‖+‖s‖*D/s.re:= by
 have h:= discrTail_norm_le zero_lt_one hD (measurable_seriesDiscr f c) hb hs
 simp at h
 calc
   _ ≤ ‖c‖+‖s*discrTail (seriesDiscr f c) 1 s‖:= Qo _ _
   _ ≤ ‖c‖+‖s‖*(D/s.re):= by rw [norm_mul]; gcongr
   _ = _:= by ring
lemma closedBall_two_re_norm (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   (1/4:ℝ) ≤ s.re ∧ ‖s‖ ≤ 4:= by
 have hd:= mem_closedBall.mp hs
 have hr:= QF ((2:ℂ)-s)
 rw [sub_re,←dist_eq_norm,dist_comm] at hr
 have hn:‖s‖ ≤ dist s 2+‖(2:ℂ)‖:= by simpa [dist_eq_norm] using Qo (s-2) (2:ℂ)
 norm_num at hr hn
 constructor <;> linarith
lemma zetaRegular_norm_le_seventeen (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   ‖zetaRegular s‖ ≤ 17:= by
 obtain ⟨h5,a4⟩:= closedBall_two_re_norm hs
 have hp:0 < s.re:= by linarith
 have h:= regularSeries_norm_simple Ql (λ _ ht ↦ discr_const_bound ht.le) hp
 change ‖zetaRegular s‖ ≤ _ at h
 norm_num at h
 have hq:‖s‖/s.re ≤ 16:= (div_le_iff₀ hp).mpr (by linarith)
 linarith
lemma LFunction_norm_poly {χ:DirChar q} (hχ:χ ≠ 1) {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   ‖χ.LFunction s‖ ≤ 16*((q:ℝ)+1):= by
 obtain ⟨h5,a4⟩:= closedBall_two_re_norm hs
 have hp:0 < s.re:= by linarith
 have hb:= regularSeries_norm_simple (by positivity:(0:ℝ) ≤ q+1)
   (λ t _ ↦ discr_char_bound hχ t) hp
 rw [regularSeries_char_eq hχ hp] at hb
 simp at hb
 apply hb.trans
 apply (div_le_iff₀ hp).mpr
 nlinarith [Qd (α:=ℝ) q]
def regularizedZetaProduct (P:ℂ → ℂ) (s:ℂ):ℂ :=
 zetaRegular s*P s+dslope P 1 s
lemma regularizedZetaProduct_diffOn {P:ℂ → ℂ} (hP:DifferentiableOn ℂ P {s:ℂ | 0 < s.re}) :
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
lemma regularizedZetaProduct_bound {P:ℂ → ℂ} {B:ℝ} (hP:DifferentiableOn ℂ P {s:ℂ | 0 < s.re}) (_hB:0 ≤ B)
   (hb:∀ s ∈ closedBall (2:ℂ) (7/4:ℝ), ‖P s‖ ≤ B) :
   DiffContOnCl ℂ (regularizedZetaProduct P) (ball 2 (3/2:ℝ)) ∧
     ∀ s ∈ closedBall (2:ℂ) (3/2:ℝ), ‖regularizedZetaProduct P s‖ ≤ 21*B:= by
 have s5 (s:ℂ) (hs:s ∈ closedBall 2 (7/4:ℝ)):0 < s.re:= by
   have:= (closedBall_two_re_norm hs).1
   linarith
 have q1 (s:ℂ) (hs:s ∈ closedBall 2 (3/2:ℝ)):‖deriv P s‖ ≤ 4*B:= by
   have a8:closedBall s (1/4:ℝ) ⊆ closedBall (2:ℂ) (7/4:ℝ):= by
     intro z hz
     have i9:= dist_triangle z s (2:ℂ)
     have o6:= mem_closedBall.mp hz
     have u8:= mem_closedBall.mp hs
     apply mem_closedBall.mpr
     linarith
   have e5:DiffContOnCl ℂ P (ball s (1/4:ℝ)):= by
     apply DifferentiableOn.diffContOnCl
     rw [ZQ _ (by norm_num:(1/4:ℝ) ≠ 0)]
     exact hP.mono (λ z hz ↦ s5 z (a8 hz))
   have h:= Zn (by norm_num:(0:ℝ) < 1/4)
     e5 (λ z hz ↦ hb z (a8 (Metric.sphere_subset_closedBall hz)))
   convert h using 1; ring
 have j7:(1:ℂ) ∈ closedBall (2:ℂ) (3/2:ℝ):= by norm_num [mem_closedBall,dist_eq_norm]
 have bi      (s:ℂ) (hs:s ∈ closedBall 2 (3/2:ℝ)):‖dslope P 1 s‖ ≤ 4*B:= by
   by_cases c4:s = 1
   · subst s
     simpa only [dslope_same] using q1 1 j7
   · rw [dslope_of_ne P c4,slope_def_field,norm_div]
     have hd:= (convex_closedBall (2:ℂ) (3/2:ℝ)).norm_image_sub_le_of_norm_deriv_le
       (λ   z hz ↦  (hP z (s5 z (closedBall_subset_closedBall (by norm_num) hz))).differentiableAt
         ((Qx.isOpen_preimage _ isOpen_Ioi).mem_nhds
           (s5 z (closedBall_subset_closedBall (by norm_num) hz)))) q1 j7 hs
     exact (div_le_iff₀ (Za.mpr (Xh.mpr c4))).mpr hd
 constructor
 · apply DifferentiableOn.diffContOnCl
   rw [ZQ _ (by norm_num:(3/2:ℝ) ≠ 0)]
   exact (regularizedZetaProduct_diffOn hP).mono
     (λ z hz ↦ s5 z (closedBall_subset_closedBall (by norm_num) hz))
 · intro s hs
   have u8:= closedBall_subset_closedBall (by norm_num:(3/2:ℝ) ≤ 7/4) hs
   calc
     _ ≤ ‖zetaRegular s*P s‖+‖dslope P 1 s‖:= Qo _ _
     _ ≤ 17*B+4*B:= by rw [norm_mul]; gcongr; exact zetaRegular_norm_le_seventeen u8; exact hb s u8; exact bi s hs
     _ = _:= by ring
open Complex Finset ArithmeticFunction
open scoped ComplexOrder
def PrimePowerEq (p:ℕ) (f g:ArithmeticFunction ℂ):Prop :=
 ∀ k:ℕ, f (p^k) = g (p^k)
lemma PrimePowerEq.refl (p:ℕ) (f:ArithmeticFunction ℂ):PrimePowerEq p f f:= λ _ ↦ rfl
lemma PrimePowerEq.mul (hp:p.Prime) {f f' g g':ArithmeticFunction ℂ}
   (hf:PrimePowerEq p f f') (hg:PrimePowerEq p g g'):PrimePowerEq p (f*g) (f'*g'):= by
 intro k
 simp only [mul_apply]
 apply sum_congr rfl
 intro x hx
 obtain ⟨i,hi,mz⟩:= (Ws hp).mp (Q3.mp
   (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
 obtain ⟨j,hj,my⟩:= (Ws hp).mp (Q3.mp
   (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
 rw [mz,my,hf,hg]
lemma primePower_zeta (hp:p.Prime) (k:ℕ) :
   (arithZeta:ArithmeticFunction ℂ) (p^k) = 1:= by
 simp [hp.ne_zero]
lemma primePower_one (hp:p.Prime) (k:ℕ) :
   (1:ArithmeticFunction ℂ) (p^k) = (0:ℂ)^k:= by
 cases k with
 | zero => simp
 | succ k =>
   simp [hp.ne_one]
lemma primePower_char {q p:ℕ} (χ:DirChar q) (hp:p.Prime) (k:ℕ) :
   toArithmeticFunction (χ ·) (p^k) = χ (p:ZMod q)^k:= by
 simp [toArithmeticFunction,hp.ne_zero]
lemma arith_convolution_nonneg {f g:ArithmeticFunction ℂ} (hf:∀ n, 0 ≤ f n) (hg:∀ n, 0 ≤ g n) (n:ℕ):0 ≤ (f*g) n:= by
 rw [mul_apply]
 exact sum_nonneg (λ x _ ↦ Qe (hf x.1) (hg x.2))
def biquadCoeffs {q r:ℕ} (χ:DirChar q) (ψ:DirChar r):ArithmeticFunction ℂ :=
 arithZeta*toArithmeticFunction (χ ·)*toArithmeticFunction (ψ ·) *
   (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))
lemma biquadCoeffs_multiplicative {q r:ℕ} (χ:DirChar q) (ψ:DirChar r) :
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
   rw [Zr,primePower_char χ hp,primePower_char ψ hp,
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
   rw [Zr,primePower_char χ hp,hχ,one_pow,one_mul]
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
   rw [Zr,primePower_char χ hp,primePower_char ψ hp,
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
   · rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ (p:ZMod r) with h0|h1|dc
     · rw [biquadCoeffs_comm χ ψ,biquad_prime_zero ψ χ hp h0 k]
       exact zetaMul_nonneg hχ _
     · rw [biquadCoeffs_comm χ ψ,biquad_prime_one ψ χ hp h1 k]
       exact arith_convolution_nonneg (zetaMul_nonneg hχ)
         (zetaMul_nonneg hχ) _
     · rw [biquad_prime_neg_one χ ψ hp hm dc k]
       exact arith_convolution_nonneg (zetaMul_nonneg hχ)
         (zetaMul_nonneg hχ) _
 rcases eq_or_ne n 0 with rfl|hn
 · simp
 · simpa only [(biquadCoeffs_multiplicative χ ψ).multiplicative_factorization _ hn,
     Finsupp.prod, Nat.support_factorization] using
     QJ (λ p a3 ↦ hp p (prime_of_mem_primeFactors a3) _)
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma quad_char_im {q:ℕ} {χ:DirChar q} (hχ:χ^2=1)
   (a:ZMod q):(χ a).im = 0:= by
 rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h|h|h <;> simp [h]
lemma regularSeries_im_zero {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hf:∀ n, (f n).im=0) (hc:c.im=0) (hD:0 ≤ D)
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
lemma quad_LFunction_im {χ:DirChar q} (hχ:χ≠1) (c0:χ^2=1) {x:ℝ} (hx:0<x):(χ.LFunction x).im=0:= by
 rw [←regularSeries_char_eq hχ hx]
 apply regularSeries_im_zero _ (by simp) (by positivity:(0:ℝ)≤q+1)
   (λ t _ ↦ discr_char_bound hχ t) hx
 intro n
 simp only [positiveCoeffs]
 split_ifs <;> simp [quad_char_im c0]
lemma LSeries_char_summ (χ:DirChar q)
   {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (toArithmeticFunction (λ n:ℕ ↦ χ (n:ZMod q))) s:= by
 apply (LSeriesSummable_congr _ (λ h ↦ (χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
 exact ZMod.LSeriesSummable_of_one_lt_re χ hs
lemma LSeries_char_eq (χ:DirChar q)
   {s:ℂ} (hs:1<s.re) :
   LSeries (toArithmeticFunction (λ n:ℕ ↦ χ (n:ZMod q))) s = χ.LFunction s:= by
 rw [χ.LFunction_eq_LSeries hs]
 exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm
lemma LSeries_zeta_complex_eq (hs:1<s.re) :
   LSeries (arithZeta:ArithmeticFunction ℂ) s=riemannZeta s:= by
 rw [←LSeries_one_eq_riemannZeta hs]
 apply LSeries_congr
 intro n hn
 simp [hn]
lemma LSeries_zetaMul_eq (χ:DirChar q)
   {s:ℂ} (hs:1<s.re):LSeries χ.zetaMul s=riemannZeta s*χ.LFunction s:= by
 have hz:LSeriesSummable (arithZeta:ArithmeticFunction ℂ) s:= by
   apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
   intro n hn
   simp [hn]
 rw [zetaMul,LSeries_mul' hz
   (LSeries_char_summ χ hs),LSeries_char_eq χ hs,LSeries_zeta_complex_eq hs]
open scoped ComplexOrder in
lemma quad_LFunction_re_pos_of_one_lt {χ:DirChar q} (c0:χ^2=1) {x:ℝ} (hx:1<x) :
   0<(χ.LFunction x).re:= by
 have hp:= LSeries.positive (zetaMul_nonneg c0)
   (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one)
   (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
     (λ s hs ↦ χ.LSeriesSummable_zetaMul hs)) (show (1:EReal)<x by exact_mod_cast hx))
 rw [LSeries_zetaMul_eq χ hx] at hp
 have hr:= (Complex.pos_iff.mp hp).1
 rw [mul_re,riemannZeta_im_eq_zero_of_one_lt hx,zero_mul,sub_zero] at hr
 exact (mul_pos_iff.mp hr).resolve_right (λ h ↦ (riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2
lemma quad_LFunction_re_pos_one {χ:DirChar q} (hχ:χ≠1) (c0:χ^2=1):0<(χ.LFunction 1).re:= by
 have hc :=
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
lemma quad_LFunction_re_pos_of_no_root {χ:DirChar q} (hχ:χ≠1) (c0:χ^2=1)
   {β:ℝ} (hβ:0<β) (g9:β≤1)
   (hz:∀ x ∈ Set.Icc β 1, χ.LFunction x≠0):0<(χ.LFunction β).re:= by
 by_contra! hn
 have hc :=
   Qx.comp                    ((differentiable_LFunction hχ).continuous.comp
     continuous_ofReal)
 obtain ⟨x,hx,na⟩:= intermediate_value_Icc g9 hc.continuousOn
   (show (0:ℝ) ∈ Set.Icc ((χ.LFunction β).re) ((χ.LFunction 1).re) from
     ⟨hn,(quad_LFunction_re_pos_one hχ c0).le⟩)
 apply hz x hx
 apply Complex.ext
 · simpa using na
 · simpa using quad_LFunction_im hχ c0 (hβ.trans_le hx.1)
end
section
open Complex Finset ArithmeticFunction
def productChar {q r:ℕ} (χ:DirChar q)
   (ψ:DirChar r):DirChar (q*r) :=
 χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)
lemma changeLevel_natCast {q m:ℕ} (χ:DirChar q) (cj:q∣m)
   {n:ℕ} (hn:n.Coprime m) :
   χ.changeLevel cj (n:ZMod m)=χ (n:ZMod q):= by
 have h:= χ.changeLevel_eq_cast_of_dvd cj (ZMod.unitOfCoprime n hn)
 simp only [ZMod.coe_unitOfCoprime] at h
 rw [ZMod.cast_natCast cj] at h
 exact h
lemma productChar_apply {q r n:ℕ} (χ:DirChar q)
   (ψ:DirChar r):productChar χ ψ (n:ZMod (q*r))=
     χ (n:ZMod q)*ψ (n:ZMod r):= by
 by_cases hn:n.Coprime (q*r)
 · simp only [productChar,MulChar.mul_apply,changeLevel_natCast _ _ hn]
 · rw [XW _ (by rwa [ZMod.isUnit_iff_coprime])]
   by_cases hq:n.Coprime q
   · have hr:¬n.Coprime r:= λ hr ↦ hn (hq.mul_right hr)
     rw [ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),mul_zero]
   · rw [χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),zero_mul]
lemma productChar_quad {q r:ℕ} {χ:DirChar q} {ψ:DirChar r} (hχ:χ^2=1) (hψ:ψ^2=1) :
   (productChar χ ψ)^2=1:= by
 simp [productChar,mul_pow,←map_pow,hχ,hψ]
lemma productChar_ne_one_of_levels_ne [NeZero r] {χ:DirChar q} {ψ:DirChar r} (hχ:χ.IsPrimitive) (hψ:ψ.IsPrimitive) (o4:ψ^2=1) (z8:q≠r) :
   productChar χ ψ≠1:= by
 intro h
 have h2:(ψ.changeLevel (dvd_mul_left r q))^2=1:= by rw [←map_pow,o4,map_one]
 have he:χ.changeLevel (dvd_mul_right q r) = ψ.changeLevel (dvd_mul_left r q):= by
   calc
     _ = (χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q))*
         ψ.changeLevel (dvd_mul_left r q):= by rw [mul_assoc,←pow_two,h2,mul_one]
     _ = _:= by rw [show χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)=1 from h,one_mul]
 have hc:= congrArg DirichletCharacter.conductor he
 rw [DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_changeLevel,
   hχ,hψ] at hc
 exact z8 hc
lemma productChar_toArithFunction {q r:ℕ} (χ:DirChar q)
   (ψ:DirChar r) :
   toArithmeticFunction (productChar χ ψ ·)=
     (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)):= by
 ext n
 by_cases hn:n=0
 · simp [hn]
 · rw [Zr]
   simp [toArithmeticFunction,hn,productChar_apply]
end
section
open Complex Filter Topology Set MeasureTheory Finset
open scoped ComplexOrder in
lemma zeta_product_residue_lower {P:ℂ → ℂ} {a:ℕ → ℂ} {A B Q β ε:ℝ} (hP:DifferentiableOn ℂ P {s:ℂ | 0<s.re})
   (hB:0≤B) (hb:∀ s ∈ closedBall (2:ℂ) (7/4:ℝ), ‖P s‖≤B)
   (hA:0≤A) (hQ:2≤Q) (iz:12*A≤Q) (sp:21*B≤A*Q^4)
   (hβ:3/4≤β) (g9:β<1) (q9:60*(1-β)≤ε)
   (ha:∀ n, 0≤a n) (w8:1≤a 1) (qz:LSeries.abscissaOfAbsConv a≤1)
   (qy:∀ s:ℂ, 1<s.re → LSeries a s=riemannZeta s*P s)
   (u1:(riemannZeta β*P β).re≤0) (s8:(P 1).im=0) :
   ((1-β)/(2*(2-β)))*Q^(-ε)≤(P 1).re:= by
 let H:= regularizedZetaProduct P
 have hR:P 1=((P 1).re:ℂ):= by apply Complex.ext <;> simp [s8]
 obtain ⟨hf,a6⟩:= regularizedZetaProduct_bound hP hB hb
 have he:H =ᶠ[𝓝 (2:ℂ)] λ s ↦ LSeries a s-((P 1).re:ℂ)/(s-1):= by
   filter_upwards [(Qx.tendsto (2:ℂ)).eventually
     (Zq (by norm_num:(1:ℝ)<(2:ℂ).re))] with s hs
   have c4:s≠1:= by intro h; simp [h] at hs
   rw [show H s=regularizedZetaProduct P s from rfl,regularizedZetaProduct_eq (by linarith) c4,
     ←qy s hs,hR]
   simp only [ofReal_re]
 have qx:LSeries.abscissaOfAbsConv a<(2:ℝ):= qz.trans_lt (by exact_mod_cast (show (1:ℝ)<2 by norm_num))
 obtain ⟨q4,iw⟩:= signedTaylorCoeff_regular_nonneg ha w8 qx he
 have hz:1<2-β:= by linarith
 have r0:0<2-β:= by linarith
 have t8:2-β<(3/2:ℝ):= by linarith
 have hv:(∑' n:ℕ, signedTaylorCoeff H n*(2-β)^n)≤(P 1).re/((2-β)-1):= by
   rw [(signedTaylorCoeff_hasSum hf.differentiableOn (by rwa [Qq r0])).tsum_eq]
   have bs:0<β:= by linarith
   have x3:(β:ℂ)≠1:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
   rw [show (2-(2-β):ℝ)=β by ring]
   rw [regularizedZetaProduct_eq bs x3,sub_re,hR,
     ←ofReal_one,←ofReal_sub,←Complex.ofReal_div,ofReal_re]
   have v9:(P 1).re/(β-1) = -(P 1).re/((2-β)-1):= by rw [show β-1 = -((2-β)-1) by ring,div_neg,neg_div]
   simp only [ofReal_one,ofReal_re]
   rw [v9,neg_div,sub_neg_eq_add]
   exact add_le_of_nonpos_left u1
 have hn (n:ℕ):|signedTaylorCoeff H n|≤(A*Q^4)/(3/2)^n:= by
   apply (signedTaylorCoeff_norm_bound (by norm_num:(0:ℝ)<3/2) hf
     (λ s hs ↦ (a6 s (Metric.sphere_subset_closedBall hs)).trans sp) n)
 have hr:= residue_poly_lower (ε:=ε) hA hQ iz hz (by linarith) (by linarith) hn
   (by simpa [signedTaylorCoeff] using q4) iw hv
 convert hr using 1
 congr 2
 ring
lemma zeta_re_neg_near_one {β:ℝ} (hβ:99/100≤β) (g9:β<1) :
   (riemannZeta β).re<0:= by
 have bs:0<β:= by linarith
 have x3:(β:ℂ)≠1:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 have g3:(β:ℂ) ∈ closedBall 2 (7/4:ℝ):= by
   rw [mem_closedBall,dist_eq_norm,←Complex.ofReal_ofNat,←ofReal_sub,
     norm_real,norm_eq_absR,Wg (by linarith:β-2<0)]
   linarith
 have hb:= (QF (zetaRegular β)).trans (zetaRegular_norm_le_seventeen g3)
 rw [zetaRegular_eq bs x3,sub_re,←ofReal_one,
   ←ofReal_sub,←Complex.ofReal_div,ofReal_re] at hb
 have hd:1/(β-1)≤-100:= (div_le_iff_of_neg (by linarith:β-1<0)).mpr (by linarith)
 linarith
end
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma LSeries_zeta_complex_summ (hs:1<s.re) :
   LSeriesSummable (arithZeta:ArithmeticFunction ℂ) s:= by
 apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
 intro n hn
 simp [hn]
lemma biquadCoeffs_summ [NeZero r] (χ:DirChar q) (ψ:DirChar r) {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (biquadCoeffs χ ψ) s:= by
 rw [biquadCoeffs,←productChar_toArithFunction]
 exact LSeriesSummable_mul
   (LSeriesSummable_mul
     (LSeriesSummable_mul (LSeries_zeta_complex_summ hs) (LSeries_char_summ χ hs))
     (LSeries_char_summ ψ hs)) (LSeries_char_summ (productChar χ ψ) hs)
lemma LSeries_biquad_eq [NeZero r] (χ:DirChar q) (ψ:DirChar r) {s:ℂ} (hs:1<s.re) :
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
lemma quad_residue_lower_of_no_root {χ:DirChar q} (hχ:χ≠1) (c0:χ^2=1)
   {β ε:ℝ} (hβ:99/100≤β) (g9:β<1) (q9:60*(1-β)≤ε)
   (hq:(4032:ℝ)≤q+1) (hz:∀ x ∈ Set.Icc β 1, χ.LFunction x≠0) :
   ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:= by
 have hQ:(2:ℝ)≤q+1:= by linarith
 have a5:(q:ℝ)+1≤((q:ℝ)+1)^4:= le_self_pow₀ (by linarith) (by norm_num)
 have hv:(riemannZeta β*χ.LFunction β).re≤0:= by
   rw [mul_re,quad_LFunction_im hχ c0 (by linarith),mul_zero,sub_zero]
   exact mul_nonpos_of_nonpos_of_nonneg (zeta_re_neg_near_one hβ g9).le
     (quad_LFunction_re_pos_of_no_root hχ c0 (by linarith) g9.le hz).le
 apply le_trans _ (QF _)
 apply zeta_product_residue_lower (a:=χ.zetaMul) (A:=336) (B:=16*((q:ℝ)+1))
   (differentiable_LFunction hχ).differentiableOn (by positivity)
   (λ s hs ↦ LFunction_norm_poly hχ hs) (by norm_num) hQ
   (by norm_num; exact hq) (by nlinarith) (by linarith) g9 q9
   (zetaMul_nonneg c0)
   (by simp [χ.isMultiplicative_zetaMul.map_one])
   (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (λ s hs ↦ χ.LSeriesSummable_zetaMul hs))
   (λ s hs ↦ LSeries_zetaMul_eq χ hs) hv
   (by simpa using quad_LFunction_im hχ c0 (x:=1) zero_lt_one)
lemma biquad_norm_bound [NeZero r] {χ:DirChar q} {ψ:DirChar r} (hχ:χ≠1) (hψ:ψ≠1) (hp:productChar χ ψ≠1)
   {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   ‖χ.LFunction s*ψ.LFunction s*(productChar χ ψ).LFunction s‖≤
     16^3*((q:ℝ)+1)^2*((r:ℝ)+1)^2:= by
 have p3:(0:ℝ)≤q:= Qd q
 have nw:(0:ℝ)≤r:= Qd r
 have a3:= LFunction_norm_poly hp hs
 simp at a3
 calc
   _ ≤ (16*((q:ℝ)+1))*(16*((r:ℝ)+1))*(16*((q:ℝ)*r+1)):= by
     simp only [norm_mul]
     gcongr
     · exact LFunction_norm_poly hχ hs
     · exact LFunction_norm_poly hψ hs
   _ ≤ _:= by nlinarith [Qe p3 nw]
lemma biquad_residue_lower_of_root [NeZero r] {χ:DirChar q} {ψ:DirChar r} (hχ:χ≠1) (c0:χ^2=1) (hψ:ψ≠1) (o4:ψ^2=1)
   (hp:productChar ψ χ≠1) {β ε:ℝ}
   (hβ:3/4≤β) (g9:β<1) (q9:60*(1-β)≤ε)
   (hq:(12*(21*16^3*((r:ℝ)+1)^2))≤q+1) (j4:(2:ℝ)≤q+1)
   (hz:ψ.LFunction β=0) :
   ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤
     ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productChar ψ χ).LFunction 1‖:= by
 let P:= λ s ↦ ψ.LFunction s*χ.LFunction s*(productChar ψ χ).LFunction s
 have hd:Differentiable ℂ P :=
   ((differentiable_LFunction hψ).mul
     (differentiable_LFunction hχ)).mul
     (differentiable_LFunction hp)
 have a5:((q:ℝ)+1)^2≤((q:ℝ)+1)^4 :=
   pow_le_pow_right₀ (by linarith) (by norm_num)
 have hb:∀ s ∈ closedBall (2:ℂ) (7/4:ℝ),
     ‖P s‖≤16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2:= λ s hs ↦ biquad_norm_bound hψ hχ hp hs
 have pk:(ψ.LFunction 1).im=0:= by simpa using quad_LFunction_im hψ o4 (x:=1) zero_lt_one
 have pl:(χ.LFunction 1).im=0:= by simpa using quad_LFunction_im hχ c0 (x:=1) zero_lt_one
 have p6:((productChar ψ χ).LFunction 1).im=0:= by
   simpa using quad_LFunction_im hp (productChar_quad o4 c0) (x:=1) zero_lt_one
 have s8:(P 1).im=0:= by simp [P,mul_im,pk,pl,p6]
 have hR:= zeta_product_residue_lower (P:=P) (a:=biquadCoeffs ψ χ)
   (A:=21*16^3*((r:ℝ)+1)^2) (B:=16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2)
   hd.differentiableOn (by positivity) hb (by positivity) j4 hq
   (by nlinarith [mulLeft_le a5 (by positivity:(0:ℝ)≤21*16^3*((r:ℝ)+1)^2)])
   hβ g9 q9 (biquadCoeffs_nonneg o4 c0)
   (by simp [(biquadCoeffs_multiplicative ψ χ).map_one])
   (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
     (λ s hs ↦ biquadCoeffs_summ ψ χ hs))
   (λ s hs ↦ LSeries_biquad_eq ψ χ hs) (by simp [P,hz]) s8
 have:= hR.trans (QF (P 1))
 simpa only [P,norm_mul] using this
lemma quad_siegel_eventual (hε:0<ε) (b8:ε≤1) :
   ∃ c Q₀:ℝ, 0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     χ.IsPrimitive → χ≠1 → χ^2=1 → Q₀≤(q:ℝ)+1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:= by
 classical
 let β₀:ℝ:= 1-ε/240
 have gz:99/100≤β₀:= by dsimp [β₀]; linarith
 have jj:β₀<1:= by dsimp [β₀]; linarith
 by_cases ao:∃ r:ℕ, ∃ ψ:DirChar (r+1),
     ψ.IsPrimitive ∧ ψ≠1 ∧ ψ^2=1 ∧ ∃ β ∈ Set.Icc β₀ 1, ψ.LFunction β=0
 · obtain ⟨r,ψ,bq,hψ,o4,β,z0,a7⟩:= ao
   have g9:β<1:= lt_of_le_of_ne z0.2 (by
     intro he
     apply LFunction_apply_one_ne_zero hψ
     simpa [he] using a7)
   have hβ:99/100≤β:= gz.trans z0.1
   have q9:60*(1-β)≤ε/2:= by dsimp [β₀] at z0; linarith [z0.1]
   obtain ⟨K,hK,i8⟩:= LFunction_norm_small_power (by linarith:0<ε/4)
     (by linarith:ε/4≤1/2)
   let D:ℝ:= 3*((r:ℝ)+3)
   let U:ℝ:= ‖ψ.LFunction 1‖*K*D^(ε/2)
   have hD:0<D:= by dsimp [D]; positivity
   have hU:0<U:= by
     exact mul_pos (mul_pos (Za.mpr (LFunction_apply_one_ne_zero hψ)) hK)
       (Qr hD _)
   let c:ℝ:= (1-β)/(2*(2-β))/U
   have hc:0<c:= div_pos (div_pos (by linarith) (by linarith)) hU
   refine ⟨c,max (12*(21*16^3*(((r+1:ℕ):ℝ)+1)^2)) ((r:ℝ)+3),hc,?_⟩
   intro q _ χ o5 hχ c0 hq
   have j4:(2:ℝ)≤q+1:= by have:= (le_max_right _ _).trans hq; have:(0:ℝ)≤r:= Qd r; linarith
   have z8:r+1≠q:= by
     have hr:= (le_max_right _ _).trans hq
     intro he
     rw [←he] at hr
     push_cast at hr
     linarith
   have hp:productChar ψ χ≠1 :=
     productChar_ne_one_of_levels_ne bq o5 c0 z8
   have hl:= biquad_residue_lower_of_root hχ c0 hψ o4 hp
     (by linarith) g9 q9 ((le_max_left _ _).trans hq) j4 a7
   have hb:= i8 ((r+1)*q) (productChar ψ χ) hp 1 (by simp; linarith)
   have i5:0<(q:ℝ)+1:= by positivity
   have he:2*(ε/4)=ε/2:= by ring
   rw [he] at hb
   have td:(((r+1)*q:ℕ):ℝ)+2≤((r:ℝ)+3)*((q:ℝ)+1):= by push_cast; nlinarith [Qd (α:=ℝ) q,Qd (α:=ℝ) r]
   have f6:‖(productChar  ψ χ).LFunction 1‖≤K*D^(ε/2)*((q:ℝ)+1)^(ε/2):= by
     apply hb.trans
     simp only [norm_one]
     calc
       K*(((((r+1)*q:ℕ):ℝ)+2)*(1+2))^(ε/2) ≤ K*(D*((q:ℝ)+1))^(ε/2):= by
         apply mulLeft_le _ hK.le
         apply QG (by positivity) _ (by linarith)
         dsimp [D]
         nlinarith
       _ = _:= by rw [QV hD.le i5.le]; ring
   have bw:‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productChar ψ χ).LFunction 1‖≤
       U*((q:ℝ)+1)^(ε/2)*‖χ.LFunction 1‖:= by
     calc
       _ ≤ ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*(K*D^(ε/2)*((q:ℝ)+1)^(ε/2)):= by gcongr
       _ = _:= by dsimp [U]; ring
   have f9:= hl.trans bw
   have rt:0<((q:ℝ)+1)^(ε/2):= Qr i5 _
   have k1:((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)=((q:ℝ)+1)^(-(ε/2)):= by rw [←Qp i5]; congr 1; ring
   have ds:U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2))     ≤
       U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):= by
     calc
       U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) =
           ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-(ε/2)):= by
         rw [mul_assoc c,k1]
         dsimp [c]
         field_simp
       _ ≤ U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):= by simpa only [mul_assoc,mul_left_comm,mul_comm] using f9
   exact (mul_le_mul_iff_left₀ rt).mp ((mul_le_mul_iff_right₀ hU).mp ds)
 · refine ⟨(1-β₀)/(2*(2-β₀)),4032,div_pos (by linarith) (by linarith),?_⟩
   intro q hq χ o5 hχ c0 fq
   apply quad_residue_lower_of_no_root hχ c0 gz jj
     (by dsimp [β₀]; linarith) fq
   intro x hx hz
   apply ao
   cases q with
   | zero => exact (NeZero.ne 0 rfl).elim
   | succ q => exact ⟨q,χ,o5,hχ,c0,x,hx,hz⟩
lemma finite_positive_lower {ι:Type*} (S:Finset ι) (f:ι → ℝ)
   (hf:∀ i∈S,0<f i):∃ c:ℝ, 0<c ∧ ∀ i∈S,c≤f i:= by
 classical
 induction S using Finset.induction_on with
 | empty => exact ⟨1,zero_lt_one,by simp⟩
 | @insert a S ha ih =>
   obtain ⟨c,hc,w6⟩:= ih (λ i hi ↦ hf i (mem_insert_of_memF hi))
   refine ⟨min c (f a),lt_min hc (hf a (mem_insert_selfF _ _)),?_⟩
   intro i hi
   rcases mem_insertF.mp hi with rfl|hi
   · exact min_le_right _ _
   · exact (min_le_left _ _).trans (w6 i hi)
lemma LFunction_one_finite_lower (N:ℕ) :
   ∃ c:ℝ, 0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     q≤N → χ≠1 → c≤‖χ.LFunction 1‖:= by
 classical
 induction N with
 | zero => exact ⟨1,zero_lt_one,λ q _ χ hq _ ↦ (NeZero.ne q (Nat.eq_zero_of_le_zero hq)).elim⟩
 | succ N ih =>
   obtain ⟨c,hc,w6⟩:= ih
   obtain ⟨d,hd,w5⟩:= finite_positive_lower
     ((univF:Finset (DirChar (N+1))).filter (·≠1))
     (λ   χ ↦  ‖χ.LFunction 1‖) (λ   χ hχ ↦
       Za.mpr (LFunction_apply_one_ne_zero (Qa.mp hχ).2))
   refine ⟨min c d,lt_min hc hd,?_⟩
   intro q _ χ hq hχ
   rcases Nat.le_succ_iff_eq_or_le.mp hq with rfl|hq
   · exact (min_le_right _ _).trans (w5 χ (by simp [hχ]))
   · exact (min_le_left _ _).trans (w6 q χ hq hχ)
lemma quad_siegel (hε:0<ε) (b8:ε≤1) :
   ∃ c:ℝ, 0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     χ.IsPrimitive → χ≠1 → χ^2=1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:= by
 obtain ⟨c,Q₀,hc,w6⟩:= quad_siegel_eventual hε b8
 obtain ⟨d,hd,w5⟩:= LFunction_one_finite_lower ⌈Q₀⌉₊
 refine ⟨min c d,lt_min hc hd,?_⟩
 intro q _ χ j2 hχ c0
 by_cases hq:Q₀≤(q:ℝ)+1
 · exact (mulRight_le (min_le_left _ _) (Qn (by positivity) _)).trans
     (w6 q χ j2 hχ c0 hq)
 · have nx:q≤⌈Q₀⌉₊:= by
     have:= X1 Q₀
     have:(q:ℝ)≤(⌈Q₀⌉₊:ℝ):= by linarith
     exact_mod_cast this
   have hp:((q:ℝ)+1)^(-ε)≤1:= Real.rpow_le_one_of_one_le_of_nonpos (by have:= Qd (α:=ℝ) q; linarith) (by linarith)
   exact (Q0 (le_of_lt (lt_min hc hd)) hp).trans
     ((min_le_right _ _).trans (w5 q χ nx hχ))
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
       _ ≤ ∑ n∈range N,‖f n‖:= Q9 _ _
       _ ≤ ∑ _n∈range N,D:= Qf (λ n _ ↦ hb n)
       _ = N*D:= by simp
       _ ≤ q*D:= mulRight_le (by exact_mod_cast hN.le) hD
   · have he := ZY (not_lt.mp hN)
     rw [←he,sum_range_add,hz,zero_add]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
def charMean {q:ℕ} (χ:DirChar q):ℂ :=
 (∑ n∈range q,χ (n:ZMod q))/(q:ℂ)
lemma charMean_norm_le (χ:DirChar q) :
   ‖charMean χ‖≤1:= by
 rw [charMean,norm_div,Complex.norm_natCast]
 apply (QZ (by exact_mod_cast NeZero.pos q:(0:ℝ)<q)).mpr
 calc
   _ ≤ ∑ n∈range q,‖χ (n:ZMod q)‖:= Q9 _ _
   _ ≤ ∑ _n∈range q,(1:ℝ):= Qf (λ n _ ↦ χ.norm_le_one _)
   _ = q:= by simp
lemma charMean_eq_zero {χ:DirChar q} (hχ:χ≠1) :
   charMean χ=0:= by simp [charMean,char_sum_range_zero hχ]
lemma discr_charMean_bound (χ:DirChar q)
   {t:ℝ} (ht:1≤t) :
   ‖seriesDiscr (positiveCoeffs (λ n ↦ χ (n:ZMod q))) (charMean χ) t‖≤2*q+3:= by
 let c:= charMean χ
 have hc := charMean_norm_le χ
 have hb (n:ℕ):‖χ (n:ZMod q)-c‖≤2:= (QE _ _).trans (by linarith [χ.norm_le_one (n:ZMod q)])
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
     abs_of_nonpos (sub_nonpos.mpr (Q5 k5))]
   have:= Q4 t
   linarith
 have d1:seriesDiscr (positiveCoeffs (λ n ↦ χ (n:ZMod q))) c t =
     (∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c))-(χ 0-c)+c*((⌊t⌋₊:ℂ)-(t:ℂ)):= by
   rw [he]
   simp only [seriesDiscr,sum_positiveCoeffs,sum_sub_distrib,sum_const,Nat.card_Icc,
     add_sub_cancelN,nsmul_eq_mul]
   ring
 rw [d1]
 calc
   _ ≤ ‖∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c)‖+‖χ 0-c‖+‖c*((⌊t⌋₊:ℂ)-(t:ℂ))‖ :=
     (Qo _ _).trans (add_le_add (QE _ _) Q2)
   _ ≤ (q:ℝ)*2+2+1:= by
     gcongr
     · simpa using hb 0
     · rw [norm_mul]; exact (mul_le_mul hc e1 (norm_nonneg _) Ql).trans_eq (by ring)
   _ = _:= by ring
lemma LFunction_regularSeries_charMean (χ:DirChar q)
   {s:ℂ} (hs:1<s.re) :
   χ.LFunction s = regularSeries (positiveCoeffs (λ n ↦ χ (n:ZMod q))) (charMean χ) s+
     charMean χ/(s-1):= by
 rw [regularSeries_eq_LSeries_sub (positiveCoeffs_norm_le (λ n ↦ χ.norm_le_one _))
   (by positivity:(0:ℝ)≤2*q+3) (λ t ht ↦ discr_charMean_bound χ ht.le) hs,
   sub_add_cancel,LSeries_positiveCoeffs,←χ.LFunction_eq_LSeries hs]
lemma LFunction_deriv_norm_small_power (hε:0<ε) (b8:ε≤1/2) :
   ∃ K:ℝ,0<K ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),χ≠1 →
     ∀ s:ℂ,1-ε/2 ≤ s.re → ‖deriv χ.LFunction s‖≤K*((q+2)*(‖s‖+2))^(2*ε):= by
 obtain ⟨K,hK,h⟩:= regularSeries_deriv_norm_small_power hε b8
 refine ⟨K,hK,?_⟩
 intro q _ χ hχ s hs
 have he:regularSeries (positiveCoeffs (λ n ↦ χ (n:ZMod q))) 0 =ᶠ[𝓝 s] χ.LFunction:= by
   filter_upwards [(Qx.tendsto s).eventually (Zq (by linarith:0<s.re))] with z hz
   exact regularSeries_char_eq hχ hz
 rw [←he.deriv_eq]
 have hb:= h _ 0 (q+1) (positiveCoeffs_zero _) (positiveCoeffs_norm_le (λ n ↦ χ.norm_le_one _))
   (by simp) (by positivity) (λ t _ ↦ discr_char_bound hχ t) s hs
 convert hb using 1
 congr 3
 ring
def charRegular {q:ℕ} (χ:DirChar q):ℂ → ℂ :=
 regularSeries (positiveCoeffs (λ n ↦ χ (n:ZMod q))) (charMean χ)
lemma char_line_bounds (hε:0<ε) (b8:ε≤1/2) :
   ∃ K:ℝ,1≤K ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q) (t:ℝ),
     (∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖charRegular χ s‖≤K*((q+2)*(|t|+2))^(2*ε)) ∧
     (χ≠1 → ∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖deriv χ.LFunction s‖≤K*((q+2)*(|t|+2))^(2*ε)):= by
 obtain ⟨K₀,n6,h₀⟩:= regularSeries_norm_small_power hε b8
 obtain ⟨K₁,et,h₁⟩:= LFunction_deriv_norm_small_power hε b8
 let K:= 1+K₀*8^(2*ε)+K₁*4^(2*ε)
 have j5:0≤K₀*8^(2*ε):= by positivity
 have ui:0≤K₁*4^(2*ε):= by positivity
 have hK:1≤K:= by dsimp [K]; linarith
 refine ⟨K,hK,?_⟩
 intro q _ χ t
 have hq:(0:ℝ)≤q:= Qd q
 have ht:0≤|t|:= Qg t
 have hp:0≤((q:ℝ)+2)*(|t|+2):= by positivity
 have he:0≤2*ε:= by positivity
 constructor
 · intro s hs hn
   have hb:= h₀ _ (charMean χ) (2*q+3) (positiveCoeffs_zero _)
     (positiveCoeffs_norm_le (λ n ↦ χ.norm_le_one _)) (charMean_norm_le χ)
     (by positivity) (λ t ht ↦ discr_charMean_bound χ ht) s (by linarith)
   change ‖charRegular χ s‖≤_ at hb
   have f6:(2*q+3+1)*(‖s‖+2)≤8*(((q:ℝ)+2)*(|t|+2)):= by
     nlinarith [Qe (show (0:ℝ)≤2*q+4 by positivity) (QB.mpr hn)]
   calc
     _ ≤ K₀*((2*q+3+1)*(‖s‖+2))^(2*ε):= hb
     _ ≤ K₀*(8*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
       mulLeft_le (QG (by positivity) f6 he) n6.le
     _ = (K₀*8^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):= by rw [QV (by norm_num) hp]; ring
     _ ≤ _:= by gcongr; dsimp [K]; linarith
 · intro hχ s hs hn
   have hb:= h₁ q χ hχ s (by linarith)
   have f6:(q+2)*(‖s‖+2)≤4*(((q:ℝ)+2)*(|t|+2)):= by
     nlinarith [Qe (show (0:ℝ)≤q+2 by positivity) (QB.mpr hn)]
   calc
     _ ≤ K₁*((q+2)*(‖s‖+2))^(2*ε):= hb
     _ ≤ K₁*(4*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
       mulLeft_le (QG (by positivity) f6 he) et.le
     _ = (K₁*4^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):= by rw [QV (by norm_num) hp]; ring
     _ ≤ _:= by gcongr; dsimp [K]; linarith
lemma line_growth_lipschitz {f:ℂ → ℂ} {t D:ℝ} (hf:Differentiable ℂ f)
   (hb:∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv f s‖≤D)
   {z w:ℂ} (hz:1 ≤ z.re) (hw:1 ≤ w.re)
   (mo:‖z‖+2≤4*(|t|+2)) (nf:‖w‖+2≤4*(|t|+2)) :
   ‖f z-f w‖≤D*‖z-w‖:= by
 let S:= {s:ℂ | 1 ≤ s.re} ∩ closedBall 0 (4*(|t|+2)-2)
 have hS:Convex ℝ S:= (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
 apply QL (s:=S) (λ z _ ↦ hf z) ?_ hS
     ⟨hw,by simp [mem_closedBall,dist_zero_right]; linarith⟩
     ⟨hz,by simp [mem_closedBall,dist_zero_right]; linarith⟩
 intro s hs
 exact hb s hs.1 (by have:= hs.2; simp only [mem_closedBall,dist_zero_right] at this; linarith)
end
lemma three_four_one_lower {a D E:ℝ} (ha:0≤a) (hD:1≤D) (hE:1≤E)
   (h:∀ δ:ℝ,0<δ → δ≤1 → 1≤(2*D/δ)^3*(a+D*δ)^4*E) :
   1/(256*D^6*E)≤a:= by
 have jf:0<D:= by linarith
 have vi:0<E:= by linarith
 let δ:= 1/(256*D^7*E)
 have hδ:0<δ:= by dsimp [δ]; positivity
 have d7:δ≤1:= by
   have hp:(1:ℝ)≤D^7:= one_le_pow₀ hD
   have a3:(1:ℝ)≤D^7*E:= Qt hp hE
   dsimp [δ]
   apply (QZ (by positivity)).mpr
   linarith
 have he:1/(256*D^6*E)=D*δ:= by dsimp [δ]; field_simp
 rw [he]
 by_contra! iw
 have hb:a+D*δ≤2*D*δ:= by linarith
 have hh:= h δ hδ d7
 have hu:(2*D/δ)^3*(a+D*δ)^4*E≤(2*D/δ)^3*(2*D*δ)^4*E:= by gcongr
 have hv:(2*D/δ)^3*(2*D*δ)^4*E=1/2:= by dsimp [δ]; field_simp; norm_num
 rw [hv] at hu
 linarith
open Complex Filter Topology Finset
lemma line_sample_norm {δ t u:ℝ} (hδ:0≤δ) (d7:δ≤1) (hu:|u|≤2*|t|) :
   ‖(1:ℂ)+δ+I*u‖+2≤4*(|t|+2):= by
 have h:= ZO ((1:ℂ)+δ+I*u)
 simp [add_re, mul_re, I_re, I_im, add_im, mul_im]
 at h
 rw [Qh (by linarith:(0:ℝ)≤1+δ)] at h
 linarith [Qg t]
lemma LFunction_norm_le_regular_add_pole (χ:DirChar q)
   {s:ℂ} (hs:1<s.re) :
   ‖χ.LFunction s‖≤‖charRegular χ s‖+1/‖s-1‖:= by
 rw [LFunction_regularSeries_charMean χ hs]
 apply (Qo _ _).trans
 dsimp [charRegular]
 apply add_le_add Q2
 rw [norm_div]
 exact divRight_le (charMean_norm_le χ) (norm_nonneg _)
lemma charRegular_eq_nonprincipal {χ:DirChar q} (hχ:χ≠1) {s:ℂ} (hs:0<s.re):charRegular χ s=χ.LFunction s:= by
 rw [charRegular,charMean_eq_zero hχ,regularSeries_char_eq hχ hs]
lemma nonprincipal_line_lower_aux {χ:DirChar q} (hχ:χ≠1) {t c K P:ℝ} (hc:0<c) (_hc1:c≤1) (hK:1≤K) (hP:1≤P)
   (hr:∀ ψ:DirChar q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖charRegular ψ s‖≤K*P)
   (hd:∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
   (cb:χ^2=1 → c/P≤‖χ.LFunction 1‖) :
   min (c/2) (1/(256*K^6*(K+K/c)))/P^8≤‖χ.LFunction (1+I*t)‖:= by
 have g8:0<K:= by linarith
 have s0:0<P:= by linarith
 have uv:0<K+K/c:= by positivity
 have av := Qt hK hP
 have c7:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):= by
   simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) Q2 Ql (by linarith [Qg t])
 have n4:‖(1:ℂ)‖+2≤4*(|t|+2):= by norm_num; linarith [Qg t]
 by_cases b6:χ^2=1 ∧ |t|≤c/(2*K*P^2)
 · have e5:= line_growth_lipschitz (differentiable_LFunction hχ) hd
     (z:=1) (w:=1+I*t) (by simp) (by simp) n4 c7
   have a4:‖(1:ℂ)-(1+I*t)‖=|t|:= by
     simp
   rw [a4] at e5
   have qb:‖χ.LFunction 1-χ.LFunction (1+I*t)‖≤c/(2*P):= by
     calc
       _ ≤ K*P*|t|:= e5
       _ ≤ K*P*(c/(2*K*P^2)):= mulLeft_le b6.2 (by positivity)
       _ = _:= by field_simp
   have m6:c/(2*P)≤‖χ.LFunction (1+I*t)‖:= by
     have d2:= Qo (χ.LFunction 1-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
     rw [sub_add_cancel] at d2
     have he:c/P=2*(c/(2*P)):= by ring
     have jq:= cb b6.1
     rw [he] at jq
     linarith
   have eo:P≤P^8:= by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤8 by norm_num)
   calc
     _ ≤ (c/2)/P^8:= divRight_le (min_le_left _ _) (by positivity)
     _ ≤ (c/2)/P:= divLeft_le (by positivity) s0 eo
     _ = c/(2*P):= by ring
     _ ≤ _:= m6
 · have sd:1/(256*(K*P)^6*((K+K/c)*P^2))≤‖χ.LFunction  (1+I*t)‖:= by
     apply three_four_one_lower (norm_nonneg _) av
       (Qt (by linarith [div_pos g8 hc]) (one_le_pow₀ hP))
     intro δ hδ d7
     have ud:((1:ℂ)+δ+I*t).re=1+δ:= by simp
     have s6:((1:ℂ)+δ+2*I*t).re=1+δ:= by simp
     have p4:= line_sample_norm hδ.le d7 (t:=t) (u:=t) (by linarith [Qg t])
     have cq:‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2):= by
       simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
         line_sample_norm hδ.le d7 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
     have b9:‖LFunctionTrivChar q (1+δ)‖≤2*(K*P)/δ:= by
       have hn:‖(1:ℂ)+δ‖+2≤4*(|t|+2):= by simpa using line_sample_norm hδ.le d7 (t:=t) (u:=0) (by simp)
       have e8:= hr (1:DirChar q) (1+δ) (by simp; linarith) hn
       have hp:= LFunction_norm_le_regular_add_pole (1:DirChar q)
         (s:=1+δ) (by simp; linarith)
       have c2:‖(1:ℂ)+δ-1‖=δ:= by simp [norm_real,norm_eq_absR,Qq hδ]
       rw [c2] at hp
       apply (hp.trans (add_le_add e8 Q2)).trans
       apply (le_div_iff₀ hδ).mpr
       have hd := Q0 (by positivity) d7
       field_simp
       nlinarith
     have vf:‖χ.LFunction (1+δ+I*t)‖≤‖χ.LFunction (1+I*t)‖+(K*P)*δ:= by
       have hl:= line_growth_lipschitz (differentiable_LFunction hχ) hd
         (z:=1+δ+I*t) (w:=1+I*t) (by simp; linarith) (by simp) p4 c7
       have c2:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:= by
         rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,norm_real,norm_eq_absR,Qq hδ]
       rw [c2] at hl
       have ht:= Qo (χ.LFunction (1+δ+I*t)-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
       rw [sub_add_cancel] at ht
       linarith
     have sh:‖(χ^2).LFunction  (1+δ+2*I*t)‖≤(K+K/c)*P^2:= by
       by_cases c0:χ^2=1
       · have ht := lt_of_not_ge (λ ht ↦ b6 ⟨c0,ht⟩)
         have k5 := (by positivity:0<c/(2*K*P^2)).trans ht
         have hp:= LFunction_norm_le_regular_add_pole (χ^2) (s:=1+δ+2*I*t) (by rw [s6]; linarith)
         have hn:2*|t|≤‖(1:ℂ)+δ+2*I*t-1‖:= by
           have h:= QN ((1:ℂ)+δ+2*I*t-1)
           simpa [abs_mul] using h
         have f5:1/‖(1:ℂ)+δ+2*I*t-1‖≤K*P^2/c:= by
           apply (divLeft_le Ql (by positivity:0<2*|t|) hn).trans
           apply (div_le_iff₀ (by positivity:0<2*|t|)).mpr
           have p0:= (div_lt_iff₀ (by positivity:0<2*K*P^2)).mp ht
           rw [div_mul_eq_mul_div]
           apply (le_div_iff₀ hc).mpr
           nlinarith
         have e8:= hr (χ^2) (1+δ+2*I*t) (by rw [s6]; linarith) cq
         have ep:P≤P^2:= by nlinarith
         have h:= hp.trans (add_le_add e8 f5)
         apply h.trans
         calc
           K*P+K*P^2/c ≤ K*P^2+K*P^2/c:= add_le_add (mulLeft_le ep g8.le) Q2
           _ = _:= by ring
       · have e8:= hr (χ^2) (1+δ+2*I*t) (by rw [s6]; linarith) cq
         rw [charRegular_eq_nonprincipal c0 (by rw [s6]; linarith)] at e8
         have ep:P≤P^2:= by nlinarith
         exact e8.trans (by nlinarith [mulLeft_le ep g8.le,div_pos g8 hc])
     have b2:= χ.norm_LFunction_product_ge_one hδ t
     simp only [norm_mul,norm_pow] at b2
     exact b2.trans (by gcongr)
   calc
     _ ≤ (1/(256*K^6*(K+K/c)))/P^8:= divRight_le (min_le_right _ _) (by positivity)
     _ = 1/(256*(K*P)^6*((K+K/c)*P^2)):= by field_simp
     _ ≤ _:= sd
lemma nonprincipal_line_lower (hε:0<ε) (b8:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     χ.IsPrimitive → χ≠1 → ∀ t:ℝ,
       c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (1+I*t)‖:= by
 obtain ⟨K,hK,i8⟩:= char_line_bounds (by linarith:0<ε/16) (by linarith:ε/16≤1/2)
 obtain ⟨c₀,ea,bc⟩:= quad_siegel (by linarith:0<ε/8) (by linarith:ε/8≤1)
 let c:= min c₀ 1
 have hc:0<c:= lt_min ea zero_lt_one
 have ec:c≤1:= min_le_right _ _
 let d:= min (c/2) (1/(256*K^6*(K+K/c)))
 have g8:0<K:= by linarith
 have hd:0<d:= by dsimp [d]; positivity
 refine ⟨d,hd,?_⟩
 intro q _ χ j2 hχ t
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:= X^(ε/8)
 have hX:1≤X:= by dsimp [X]; nlinarith [Qd (α:=ℝ) q,Qg t]
 have d6:0<X:= by linarith
 have hP:1≤P:= QC hX (by positivity)
 have he:2*(ε/16)=ε/8:= by ring
 have cb:χ^2=1  → c/P≤‖χ.LFunction 1‖:= by
   intro c0
   have hq:(q:ℝ)+1≤X:= by dsimp [X]; nlinarith [Qd (α:=ℝ) q,Qg t]
   calc
     c/P = c*X^(-(ε/8)):= by rw [Q8 d6.le]; rfl
     _ ≤ c₀*((q:ℝ)+1)^(-(ε/8)):= by
       apply mul_le_mul (min_le_left _ _) (QO (by positivity) hq (by linarith))
         (Qn d6.le _) ea.le
     _ ≤ _:= bc q χ j2 hχ c0
 have hh:= nonprincipal_line_lower_aux hχ hc ec hK hP
   (λ ψ s hs hn ↦ by simpa only [he] using (i8 q ψ t).1 s hs hn)
   (λ s hs hn ↦ by simpa only [he] using (i8 q χ t).2 hχ s hs hn) cb
 have eo:P^8=X^ε:= by
   dsimp [P]
   rw [←rpow_mul_natCast d6.le]
   congr 1
   norm_num
 change d/P^8≤_ at hh
 rw [eo] at hh
 change d*X^(-ε)≤_
 simpa only [Q8 d6.le,div_eq_mul_inv] using hh
lemma char_interior_lower (χ:DirChar q)
   {t K P δ:ℝ} (hK:1≤K) (hP:1≤P) (hδ:0<δ) (d7:δ≤1)
   (hr:∀ ψ:DirChar q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖charRegular ψ s‖≤K*P) :
   δ/(2*K*P)≤‖χ.LFunction (1+δ+I*t)‖:= by
 have av:1≤K*P:= Qt hK hP
 have kz:0<K*P:= by linarith
 have hb (ψ:DirChar q) (u:ℝ) (hu:|u|≤2*|t|) :
     ‖ψ.LFunction (1+δ+I*u)‖≤2*K*P/δ:= by
   have hp:= LFunction_norm_le_regular_add_pole ψ (s:=1+δ+I*u) (by simp; linarith)
   have hn:δ≤‖(1:ℂ)+δ+I*u-1‖:= by simpa using QF ((1:ℂ)+δ+I*u-1)
   have e8:= hr ψ (1+δ+I*u) (by simp; linarith) (line_sample_norm hδ.le d7 hu)
   have f5:= divLeft_le Ql hδ hn
   apply (hp.trans (add_le_add e8 f5)).trans
   apply (le_div_iff₀ hδ).mpr
   have hd:= Q0 kz.le d7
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
lemma nonprincipal_strip_lower_aux {χ:DirChar q} (hχ:χ≠1) {t c K P δ:ℝ} (hc:0<c) (hK:1≤K) (hP:1≤P)
   (hδ:0≤δ) (d7:δ≤1)
   (hr:∀ ψ:DirChar q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖charRegular ψ s‖≤K*P)
   (hd:∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
   (hl:c/P≤‖χ.LFunction (1+I*t)‖) :
   (c/(4*K^2))/P^3≤‖χ.LFunction (1+δ+I*t)‖:= by
 have g8:0<K:= by linarith
 have s0:0<P:= by linarith
 by_cases g2:δ≤c/(2*K*P^2)
 · have c7:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):= by
     simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) Q2 Ql (by linarith [Qg t])
   have p4:= line_sample_norm hδ d7 (t:=t) (u:=t) (by linarith [Qg t])
   have q0:= line_growth_lipschitz (differentiable_LFunction hχ) hd
     (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) c7 p4
   have a4:‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:= by
     rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,norm_real,norm_eq_absR,Qh hδ]
   rw [a4] at q0
   have w5:‖χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)‖≤c/(2*P):= by
     apply q0.trans
     calc
       K*P*δ ≤ K*P*(c/(2*K*P^2)):= mulLeft_le g2 (by positivity)
       _ = _:= by field_simp
   have d2:= Qo (χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)) (χ.LFunction (1+δ+I*t))
   rw [sub_add_cancel] at d2
   have bv:c/(2*P)≤‖χ.LFunction (1+δ+I*t)‖:= by
     have he:c/P=2*(c/(2*P)):= by ring
     rw [he] at hl
     linarith
   apply le_trans ?_ bv
   rw [div_div]
   apply divLeft_le hc.le (by positivity)
   have q6:P≤P^3:= by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
   have sk:1≤K^2:= one_le_pow₀ hK
   nlinarith [mulLeft_le q6 (show (0:ℝ)≤4*K^2 by positivity)]
 · have br:0<δ:= (by positivity:0<c/(2*K*P^2)).trans (lt_of_not_ge g2)
   apply le_trans ?_ (char_interior_lower χ hK hP br d7 hr)
   calc
     (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P):= by field_simp; norm_num
     _ ≤ δ/(2*K*P):= divRight_le (le_of_not_ge g2) (by positivity)
lemma nonprincipal_strip_lower (hε:0<ε) (b8:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     χ.IsPrimitive → χ≠1 → ∀ σ t:ℝ, 1≤σ → σ≤2 →
       c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (σ+I*t)‖:= by
 obtain ⟨K,hK,hg⟩:= char_line_bounds (by linarith:0<ε/6) (by linarith:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:= nonprincipal_line_lower (by linarith:0<ε/3) (by linarith:ε/3≤1)
 have g8:0<K:= by linarith
 refine ⟨c/(4*K^2),by positivity,?_⟩
 intro q _ χ j2 hχ σ t hσ c3
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:= X^(ε/3)
 have hX:1≤X:= by dsimp [X]; nlinarith [Qd (α:=ℝ) q,Qg t]
 have d6:0<X:= by linarith
 have hP:1≤P:= QC hX (by positivity)
 have he:2*(ε/6)=ε/3:= by ring
 have v7:c/P≤‖χ.LFunction (1+I*t)‖:= by
   have hh:= hl q χ j2 hχ t
   change c*X^(-(ε/3))≤_ at hh
   change c/X^(ε/3)≤_
   simpa only [Q8 d6.le,div_eq_mul_inv] using hh
 have hb:= nonprincipal_strip_lower_aux hχ hc hK hP (δ:=σ-1) (by linarith) (by linarith)
   (λ ψ s hs hn ↦ by simpa only [he] using (hg q ψ t).1 s hs hn)
   (λ s hs hn ↦ by simpa only [he] using (hg q χ t).2 hχ s hs hn) v7
 have q6:P^3=X^ε:= by dsimp [P]; rw [←rpow_mul_natCast d6.le]; congr 1; norm_num
 rw [q6] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:= by push_cast; ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [Q8 d6.le,div_eq_mul_inv] using hb
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
lemma zetaRegular_bounds (hε:0 < ε) (b8:ε ≤ 1/2) :
   ∃ K:ℝ, 1 ≤ K ∧ ∀ s:ℂ, 1-ε/2 ≤ s.re →
     ‖zetaRegular s‖ ≤ K*(‖s‖+2)^(2*ε) ∧
     ‖deriv zetaRegular s‖ ≤ K*(‖s‖+2)^(2*ε):= by
 obtain ⟨K₀,n6,h₀⟩:= regularSeries_norm_small_power hε b8
 obtain ⟨K₁,et,h₁⟩:= regularSeries_deriv_norm_small_power hε b8
 let K:= 1+(K₀+K₁)*2^(2*ε)
 have hK:1 ≤ K:= by dsimp [K]; linarith [show 0 < (K₀+K₁)*2^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro s hs
 have m2:= h₀ _ 1 1 (positiveCoeffs_zero _) (positiveCoeffs_norm_le (by simp))
   (by simp) Ql (λ t ht ↦ discr_const_bound ht) s (by linarith)
 have g1:= h₁ _ 1 1 (positiveCoeffs_zero _) (positiveCoeffs_norm_le (by simp))
   (by simp) Ql (λ t ht ↦ discr_const_bound ht) s hs
 norm_num only [one_add_one_eq_two] at m2 g1
 rw [QV (by norm_num) (by positivity)] at m2 g1
 constructor
 · apply m2.trans
   have hc:K₀*2^(2*ε) ≤ K:= by dsimp [K]; nlinarith [Qr (by norm_num:(0:ℝ)<2) (2*ε)]
   calc
     _ = (K₀*2^(2*ε))*(‖s‖+2)^(2*ε):= by ring
     _ ≤ _:= mulRight_le hc (by positivity)
 · apply g1.trans
   have hc:K₁*2^(2*ε) ≤ K:= by dsimp [K]; nlinarith [Qr (by norm_num:(0:ℝ)<2) (2*ε)]
   calc
     _ = (K₁*2^(2*ε))*(‖s‖+2)^(2*ε):= by ring
     _ ≤ _:= mulRight_le hc (by positivity)
lemma zeta_deriv_eq_regular (hs:0 < s.re) (c4:s≠1) :
   deriv riemannZeta s = deriv zetaRegular s-1/(s-1)^2:= by
 have he:riemannZeta =ᶠ[𝓝 s] λ z ↦ zetaRegular z+1/(z-1):= by
   filter_upwards [(Qx.tendsto s).eventually (Zq hs),
     eventually_ne_nhds c4] with z hz n0
   rw [zetaRegular_eq hz n0,sub_add_cancel]
 rw [he.deriv_eq]
 have hd:= (hasDerivAt_const s (1:ℂ)).div ((hasDerivAt_id s).sub_const 1) (Xh.mpr c4)
 have hh:= (zetaRegular_diffAt hs).hasDerivAt.add hd
 simpa only [Pi.add_def, Pi.div_def, id_eq, zero_mul, one_mul, zero_sub, neg_div, sub_eq_add_neg, zero_add] using hh.deriv
lemma horizontal_growth_lipschitz {f:ℂ → ℂ} {t D:ℝ} (hf:∀ s:ℂ, 1 ≤ s.re → s.im=t → DifferentiableAt ℂ f s)
   (hb:∀ s:ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv f s‖ ≤ D)
   {z w:ℂ} (hz:1 ≤ z.re) (hw:1 ≤ w.re) (mm:z.im=t) (nd:w.im=t)
   (mo:‖z‖+2 ≤ 4*(|t|+2)) (nf:‖w‖+2 ≤ 4*(|t|+2)) :
   ‖f z-f w‖ ≤ D*‖z-w‖:= by
 let S:= ({s:ℂ | 1 ≤ s.re} ∩ {s:ℂ | s.im=t}) ∩ closedBall 0 (4*(|t|+2)-2)
 have hi:Convex ℝ {s:ℂ | s.im=t}:= convex_hyperplane (.mk add_im Complex.smul_im) t
 have hS:Convex ℝ S:= ((convex_halfSpace_re_ge 1).inter hi).inter (convex_closedBall 0 _)
 apply QL (s:=S) (λ z hz ↦ hf z hz.1.1 hz.1.2) ?_ hS
   ⟨⟨hw,nd⟩,by simp [mem_closedBall,dist_zero_right]; linarith⟩
   ⟨⟨hz,mm⟩,by simp [mem_closedBall,dist_zero_right]; linarith⟩
 intro s hs
 exact hb s hs.1.1 hs.1.2 (by have:= hs.2; simp only [mem_closedBall,dist_zero_right] at this; linarith)
lemma zeta_high_line_bounds (hε:0 < ε) (b8:ε ≤ 1/2) :
   ∃ K:ℝ, 1 ≤ K ∧ ∀ t:ℝ, 1 ≤ |t| →
     (∀ ψ:DirChar 1, ∀ s:ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
       ‖charRegular ψ s‖ ≤ K*(|t|+2)^(2*ε)) ∧
     (∀ s:ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) →
       ‖deriv riemannZeta s‖ ≤ K*(|t|+2)^(2*ε)):= by
 obtain ⟨K₀,n6,h₀⟩:= char_line_bounds hε b8
 obtain ⟨K₁,et,h₁⟩:= zetaRegular_bounds hε b8
 let K:= K₀*3^(2*ε)+K₁*4^(2*ε)+1
 have tw:0 < K₀:= by linarith
 have tv:0 < K₁:= by linarith
 have hK:1 ≤ K:= by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity, show 0 < K₁*4^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro t ht
 have hP:1 ≤ (|t|+2)^(2*ε):= QC (by linarith [Qg t]) (by positivity)
 constructor
 · intro ψ s hs hn
   have hb:= (h₀ 1 ψ t).1 s hs hn
   norm_num only [cast_one,show (1:ℝ)+2=3 by norm_num] at hb
   rw [QV (by norm_num) (by positivity)] at hb
   apply hb.trans
   have hc:K₀*3^(2*ε) ≤ K:= by dsimp [K]; linarith [show 0 < K₁*4^(2*ε) by positivity]
   convert mulRight_le hc (by positivity:0 ≤ (|t|+2)^(2*ε)) using 1
   ring
 · intro s hs f2 hn
   have c4:s≠1:= by intro h; simp [h] at f2; rw [←f2] at ht; norm_num at ht
   have hd:= (h₁ s (by linarith)).2
   have c2:1 ≤ ‖s-1‖:= by
     have h:= QN (s-1)
     simp only [Complex.sub_im,Complex.one_im,sub_zero,f2] at h
     exact ht.trans h
   have f5:‖(1:ℂ)/(s-1)^2‖ ≤ 1:= by
     simp only [norm_div,norm_one,norm_pow]
     exact div_le_one_of_le₀ (one_le_pow₀ c2) (by positivity)
   rw [zeta_deriv_eq_regular (by linarith) c4]
   apply (QE _ _).trans
   have a4:= QG (by positivity:0 ≤ ‖s‖+2) hn (by positivity:0 ≤ 2*ε)
   rw [QV (by norm_num) (by positivity)] at a4
   have hc:K₁*4^(2*ε)+1 ≤ K:= by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity]
   calc
     _ ≤ K₁*(‖s‖+2)^(2*ε)+1:= add_le_add hd f5
     _ ≤ (K₁*4^(2*ε))*(|t|+2)^(2*ε)+(|t|+2)^(2*ε):= by nlinarith
     _ = (K₁*4^(2*ε)+1)*(|t|+2)^(2*ε):= by ring
     _ ≤ _:= mulRight_le hc (by positivity)
lemma zeta_high_line_lower_aux (ht:1 ≤ |t|) (hK:1 ≤ K) (hP:1 ≤ P)
   (hr:∀ ψ:DirChar 1, ∀ s:ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
     ‖charRegular ψ s‖ ≤ K*P)
   (hd:∀ s:ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv riemannZeta s‖ ≤ K*P) :
   (1/(512*K^7))/P^7 ≤ ‖riemannZeta (1+I*t)‖:= by
 have g8:0 < K:= by linarith
 have s0:0 < P:= by linarith
 have av := Qt hK hP
 have hh:1/(256*(K*P)^6*(2*K*P)) ≤ ‖riemannZeta (1+I*t)‖:= by
   apply three_four_one_lower (norm_nonneg _) av (by linarith)
   intro δ hδ d7
   have c7:‖(1:ℂ)+I*t‖+2 ≤ 4*(|t|+2):= by
     simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) Q2 Ql (by linarith [Qg t])
   have p4:= line_sample_norm hδ.le d7 (t:=t) (u:=t) (by linarith [Qg t])
   have b9:‖LFunctionTrivChar 1 (1+δ)‖ ≤ 2*(K*P)/δ:= by
     have hn:‖(1:ℂ)+δ‖+2 ≤ 4*(|t|+2):= by simpa using line_sample_norm hδ.le d7 (t:=t) (u:=0) (by simp)
     have e8:= hr 1 (1+δ) (by simp; linarith) hn
     have hp:= LFunction_norm_le_regular_add_pole (1:DirChar 1)
       (s:=1+δ) (by simp; linarith)
     have c2:‖(1:ℂ)+δ-1‖=δ:= by simp [norm_real,norm_eq_absR,Qq hδ]
     rw [c2] at hp
     apply (hp.trans (add_le_add e8 Q2)).trans
     apply (le_div_iff₀ hδ).mpr
     have hd:= Q0 (by positivity:0 ≤ K*P) d7
     field_simp
     nlinarith
   have b5:‖riemannZeta (1+δ+I*t)‖ ≤ ‖riemannZeta (1+I*t)‖+(K*P)*δ:= by
     have hf (s:ℂ) (_hs:1 ≤ s.re) (f2:s.im=t):DifferentiableAt ℂ riemannZeta s:= by
       apply differentiableAt_riemannZeta
       intro hs
       simp [hs] at f2
       rw [←f2] at ht
       norm_num at ht
     have hl:= horizontal_growth_lipschitz hf hd (z:=1+δ+I*t) (w:=1+I*t)
       (by simp; linarith) (by simp) (by simp) (by simp) p4 c7
     have c2:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:= by rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,norm_real,norm_eq_absR,Qq hδ]
     rw [c2] at hl
     have hh:= Qo (riemannZeta (1+δ+I*t)-riemannZeta (1+I*t)) (riemannZeta (1+I*t))
     rw [sub_add_cancel] at hh
     linarith
   have sh:‖riemannZeta  (1+δ+2*I*t)‖ ≤ 2*K*P:= by
     have hn:‖(1:ℂ)+δ+2*I*t‖+2 ≤ 4*(|t|+2):= by
       simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
         line_sample_norm hδ.le d7 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
     have hp:= LFunction_norm_le_regular_add_pole (1:DirChar 1)
       (s:=1+δ+2*I*t) (by simp; linarith)
     rw [LFunction_modOne_eq] at hp
     have e8:= hr 1 (1+δ+2*I*t) (by simp; linarith) hn
     have c2:1 ≤ ‖(1:ℂ)+δ+2*I*t-1‖:= by
       have hb:= QN ((1:ℂ)+δ+2*I*t-1)
       simp [abs_mul] at hb
       linarith
     have f5 := div_le_one_of_le₀ c2 (norm_nonneg _)
     linarith
   have b2:= (1:DirChar 1).norm_LFunction_product_ge_one hδ t
   simp [LFunction_modOne_eq, norm_mul, norm_pow] at b2
   have tu:‖riemannZeta (1+δ)‖ ≤ 2*(K*P)/δ:= by simpa only [LFunctionTrivChar,LFunction_modOne_eq] using b9
   exact b2.trans (by gcongr)
 convert hh using 1
 field_simp
 ring
lemma zeta_high_line_lower (hε:0 < ε) (b8:ε ≤ 1) :
   ∃ c:ℝ, 0 < c ∧ ∀ t:ℝ, 1 ≤ |t| →
     c*(|t|+2)^(-ε) ≤ ‖riemannZeta (1+I*t)‖:= by
 obtain ⟨K,hK,hg⟩:= zeta_high_line_bounds (by linarith:0 < ε/14) (by linarith:ε/14 ≤ 1/2)
 refine ⟨1/(512*K^7),by positivity,?_⟩
 intro t ht
 let P:ℝ:= (|t|+2)^(ε/7)
 have hP:1 ≤ P:= QC (by linarith [Qg t]) (by positivity)
 have he:2*(ε/14)=ε/7:= by ring
 have hh:= zeta_high_line_lower_aux ht hK hP
   (λ ψ s hs hn ↦ by simpa only [he] using (hg t ht).1 ψ s hs hn)
   (λ s hs f2 hn ↦ by simpa only [he] using (hg t ht).2 s hs f2 hn)
 have ry:P^7=(|t|+2)^ε:= by
   dsimp [P]
   rw [←rpow_mul_natCast (by positivity:0 ≤ |t|+2)]
   congr 1
   norm_num
 rw [ry] at hh
 simpa only [Q8 (by positivity:0 ≤ |t|+2),div_eq_mul_inv] using hh
lemma zeta_high_strip_lower_aux {t c K P δ:ℝ} (ht:1 ≤ |t|) (hc:0<c) (hK:1≤K) (hP:1≤P)
   (hδ:0≤δ) (d7:δ≤1)
   (hr:∀ ψ:DirChar 1,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖charRegular ψ s‖≤K*P)
   (hd:∀ s:ℂ,1 ≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv riemannZeta s‖≤K*P)
   (hl:c/P≤‖riemannZeta (1+I*t)‖) :
   (c/(4*K^2))/P^3≤‖riemannZeta (1+δ+I*t)‖:= by
 have g8:0<K:= by linarith
 have s0:0<P:= by linarith
 by_cases g2:δ≤c/(2*K*P^2)
 · have c7:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):= by
     simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) Q2 Ql (by linarith [Qg t])
   have p4:= line_sample_norm hδ d7 (t:=t) (u:=t) (by linarith [Qg t])
   have hf (s:ℂ) (_hs:1 ≤ s.re) (f2:s.im=t):DifferentiableAt ℂ riemannZeta s:= by
     apply differentiableAt_riemannZeta
     intro hs
     simp [hs] at f2
     rw [←f2] at ht
     norm_num at ht
   have q0:= horizontal_growth_lipschitz hf hd
     (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) (by simp) (by simp) c7 p4
   have a4:‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:= by
     rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,norm_real,norm_eq_absR,Qh hδ]
   rw [a4] at q0
   have w5:‖riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)‖≤c/(2*P):= by
     apply q0.trans
     calc
       K*P*δ ≤ K*P*(c/(2*K*P^2)):= mulLeft_le g2 (by positivity)
       _ = _:= by field_simp
   have d2:= Qo (riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)) (riemannZeta (1+δ+I*t))
   rw [sub_add_cancel] at d2
   have bv:c/(2*P)≤‖riemannZeta (1+δ+I*t)‖:= by
     have he:c/P=2*(c/(2*P)):= by ring
     rw [he] at hl
     linarith
   apply le_trans ?_ bv
   rw [div_div]
   apply divLeft_le hc.le (by positivity)
   have q6:P≤P^3:= by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
   have sk:1≤K^2:= one_le_pow₀ hK
   nlinarith [mulLeft_le q6 (show (0:ℝ)≤4*K^2 by positivity)]
 · have br:0<δ:= (by positivity:0<c/(2*K*P^2)).trans (lt_of_not_ge g2)
   have ev:= char_interior_lower (1:DirChar 1) hK hP br d7 hr
   rw [LFunction_modOne_eq] at ev
   apply le_trans ?_ ev
   calc
     (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P):= by field_simp; norm_num
     _ ≤ δ/(2*K*P):= divRight_le (le_of_not_ge g2) (by positivity)
lemma zeta_high_strip_lower (hε:0<ε) (b8:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ σ t:ℝ, 1≤σ → σ≤2 → 1 ≤ |t| →
       c*(|t|+2)^(-ε)≤‖riemannZeta (σ+I*t)‖:= by
 obtain ⟨K,hK,hg⟩:= zeta_high_line_bounds (by linarith:0<ε/6) (by linarith:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:= zeta_high_line_lower (by linarith:0<ε/3) (by linarith:ε/3≤1)
 have g8:0<K:= by linarith
 refine ⟨c/(4*K^2),by positivity,?_⟩
 intro σ t hσ c3 ht
 let X:ℝ:= (|t|+2)
 let P:ℝ:= X^(ε/3)
 have hX:1≤X:= by dsimp [X]; linarith [Qg t]
 have d6:0<X:= by linarith
 have hP:1≤P:= QC hX (by positivity)
 have he:2*(ε/6)=ε/3:= by ring
 have v7:c/P≤‖riemannZeta (1+I*t)‖:= by
   have hh:= hl t ht
   change c*X^(-(ε/3))≤_ at hh
   change c/X^(ε/3)≤_
   simpa only [Q8 d6.le,div_eq_mul_inv] using hh
 have hb:= zeta_high_strip_lower_aux ht hc hK hP (δ:=σ-1) (by linarith) (by linarith)
   (λ ψ s hs hn ↦ by simpa only [he] using (hg t ht).1 ψ s hs hn)
   (λ s hs f2 hn ↦ by simpa only [he] using (hg t ht).2 s hs f2 hn) v7
 have q6:P^3=X^ε:= by dsimp [P]; rw [←rpow_mul_natCast d6.le]; congr 1; norm_num
 rw [q6] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:= by push_cast; ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [Q8 d6.le,div_eq_mul_inv] using hb
lemma principal_deriv_eq_regular (hs:0 < s.re) :
   deriv (poleRemovedL (1:DirChar 1)) s = zetaRegular s+(s-1)*deriv zetaRegular s:= by
 have he:poleRemovedL (1:DirChar 1) =ᶠ[𝓝 s] (λ z ↦ (z-1)*zetaRegular z+1):= by
   filter_upwards [(Qx.tendsto s).eventually (Zq hs)] with z hz
   simpa only [poleRemovedL,ite_true] using poleRemovedZeta_eq hz
 have hh:= (((hasDerivAt_id s).sub_const 1).mul (zetaRegular_diffAt hs).hasDerivAt).add_const 1
 rw [he.deriv_eq]
 simpa only [id_eq,one_mul,Pi.mul_apply] using hh.deriv
lemma principal_deriv_growth (hε:0 < ε) (b8:ε ≤ 1) :
   ∃ K:ℝ, 0 < K ∧ ∀ s:ℂ, 1-ε/4 ≤ s.re →
     ‖deriv (poleRemovedL (1:DirChar 1)) s‖ ≤ K*(‖s‖+2)*(‖s‖+2)^ε:= by
 obtain ⟨K,hK,hb⟩:= zetaRegular_bounds (by linarith:0 < ε/2) (by linarith:ε/2 ≤ 1/2)
 have g8:0 < K:= by linarith
 refine ⟨K,g8,?_⟩
 intro s hs
 obtain ⟨hl,hd⟩:= hb s (by linarith)
 rw [show 2*(ε/2)=ε by ring] at hl hd
 rw [principal_deriv_eq_regular (by linarith)]
 have hn:‖s-1‖ ≤ ‖s‖+1:= by simpa using QE s 1
 calc
   _ ≤ ‖zetaRegular s‖+‖s-1‖*‖deriv zetaRegular s‖:= by
     apply (Qo _ _).trans_eq
     rw [norm_mul]
   _ ≤ K*(‖s‖+2)^ε+(‖s‖+1)*(K*(‖s‖+2)^ε):= by gcongr
   _ = _:= by ring
lemma principal_strip_lower (hε:0 < ε) (b8:ε ≤ 1) :
   ∃ c:ℝ, 0 < c ∧ ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
     c*(|t|+2)/((|t|+2)^ε) ≤ ‖poleRemovedL (1:DirChar 1) (σ+I*t)‖:= by
 obtain ⟨c₀,ea,hl⟩:= zeta_high_strip_lower hε b8
 let F:= poleRemovedL (1:DirChar 1)
 let S:Set ℂ:= (λ p:ℝ×ℝ ↦ (p.1:ℂ)+I*p.2) '' (Set.Icc 1 2 ×ˢ Set.Icc (-1) 1)
 have hS:IsCompact S:= (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
 have g3 (z:ℂ):z∈S ↔ 1 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1:= by
   constructor
   · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
     simpa [QS,and_assoc] using And.intro hu hv
   · rintro ⟨h₁,h₂,h₃⟩
     refine ⟨(z.re,z.im),⟨⟨h₁,h₂⟩,QS.mp h₃⟩,?_⟩
     simpa only [mul_comm] using Complex.re_add_im z
 have hc:ContinuousOn (λ z ↦ (F z)⁻¹) S:= by
   intro z hz
   exact (((poleRemovedL_diff 1).continuous.continuousAt).inv₀
     (poleRemovedL_ne_zero 1 ((g3 z).mp hz).1)).continuousWithinAt
 obtain ⟨M,hM⟩:= hS.exists_bound_of_continuousOn hc
 let D:= max M 1
 have hD:0 < D:= lt_of_lt_of_le zero_lt_one (le_max_right _ _)
 let c:= min (c₀/3) (1/(3*D))
 have hc:0 < c:= by dsimp [c]; positivity
 refine ⟨c,hc,?_⟩
 intro σ t hσ c3
 let z:ℂ:= (σ:ℂ)+I*t
 have hz:1 ≤ z.re:= by simpa [z] using hσ
 have hT:1 ≤ |t|+2:= by linarith [Qg t]
 have hP:1 ≤ (|t|+2)^ε:= QC hT hε.le
 by_cases ht:1 ≤ |t|
 · have n0:z≠1:= by intro hh; have hi:= congrArg Complex.im hh; simp [z] at hi; simp [hi] at ht; norm_num at ht
   have he:F z=(z-1)*riemannZeta z:= by
     simp [F, poleRemovedL, LFunctionTrivChar₁, QD n0, LFunctionTrivChar, LFunction_modOne_eq]
   have a4:(|t|+2)/3 ≤ ‖z-1‖:= by
     have hi:= QN (z-1)
     simp [z] at hi
     linarith
   have f9:= hl σ t hσ c3 ht
   rw [Q8 (by positivity:0 ≤ |t|+2),←div_eq_mul_inv] at f9
   change c*(|t|+2)/( |t|+2)^ε ≤ ‖F z‖
   rw [he,norm_mul]
   calc
     _ ≤ (c₀/3)*(|t|+2)/(|t|+2)^ε:= divRight_le
       (mulRight_le (min_le_left _ _) (by positivity)) (by positivity)
     _ = ((|t|+2)/3)*(c₀/(|t|+2)^ε):= by ring
     _ ≤ _:= mul_le_mul a4 f9 (by positivity) (norm_nonneg _)
 · have z5:|t| ≤ 1:= le_of_not_ge ht
   have ms:z∈S:= (g3 z).mpr ⟨hz,by simpa [z] using c3,by simpa [z] using z5⟩
   have hb:= (hM z ms).trans (le_max_left M 1)
   have hn:0 < ‖F z‖:= Za.mpr (poleRemovedL_ne_zero 1 hz)
   rw [norm_inv,inv_eq_one_div] at hb
   have f9:1/D ≤ ‖F z‖:= by
     apply (div_le_iff₀ hD).mpr
     have hh:= (div_le_iff₀ hn).mp hb
     nlinarith
   apply le_trans ?_ f9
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
 have h5:= QF (z-w)
 rw [sub_re,Z1] at h5
 have x4:3/4 ≤ w.re:= by linarith
 have o7:w≠0:= by intro h; simp [h] at x4; norm_num at x4
 have u0:w+1≠0:= by
   intro h
   have:= congrArg Complex.re h
   simp at this
   linarith
 have ai := x4.trans (QF w)
 have ul:3/4 ≤ ‖w+1‖:= by
   have h:= QF (w+1)
   simp [add_re] at h
   linarith
 have ha:|z.im| ≤ ‖w‖+r:= by
   have ht:= Qo (z-w) w
   rw [sub_add_cancel,Z1] at ht
   linarith [QN z]
 have hb:|z.im| ≤ ‖w+1‖+r:= by
   have ht:= Qo (z-w) (w+1)
   rw [show z-w+(w+1)=z+1 by ring,Z1] at ht
   have hi:= QN (z+1)
   simp [add_im] at hi
   linarith
 have i2:|z.im|+2 ≤ 4*‖w‖:= by linarith
 have f6:|z.im|+2 ≤ 4*‖w+1‖:= by linarith
 refine ⟨o7,u0,?_⟩
 have hp:= mul_le_mul i2 f6 (by positivity:0 ≤ |z.im|+2) (by positivity:0 ≤ 4*‖w‖)
 nlinarith
lemma logRiesz_local {f:ℂ → ℂ} {z:ℂ} {r m M:ℝ} (hr:0 < r) (r3:r ≤ 1/4) (hm:0 < m) (hM:0 ≤ M) (hz:1 ≤  z.re)
   (hf:∀ w∈closedBall z r,AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z r,‖deriv f w‖ ≤ M)
   (hl:m ≤ ‖f z‖) (ar:M*r ≤ m/2) :
   (∀ w∈closedBall z r,f w≠0) ∧
     DiffContOnCl ℂ (logRiesz f) (ball z r) ∧
     ∀ w∈closedBall z r,‖logRiesz f w‖ ≤ (32*M/m)/(|z.im|+2)^2:= by
 have g3:z∈closedBall z r:= Metric.mem_closedBall_self hr.le
 have d8 (w:ℂ) (hw:w∈closedBall z r):m/2 ≤ ‖f w‖:= by
   have hd:= QL
     (λ w hw ↦ (hf w hw).differentiableAt) hb (convex_closedBall z r) hw g3
   have i9:‖z-w‖ ≤ r:= by simpa only [mem_closedBall,dist_eq_norm,Z1] using hw
   have r7:= hd.trans (mulLeft_le i9 hM)
   have ht:= Qo (f z-f w) (f w)
   rw [sub_add_cancel] at ht
   linarith
 have b4 (w:ℂ) (hw:w∈closedBall z r):f w≠0:= by exact Za.mp ((by positivity:0 < m/2).trans_le (d8 w hw))
 refine ⟨b4,?_,?_⟩
 · apply DifferentiableOn.diffContOnCl
   rw [ZQ _ hr.ne']
   intro w hw
   obtain ⟨o7,u0,_⟩:= near_line_denominator hz r3 hw
   exact (((hf w hw).deriv.neg.div (hf w hw) (b4 w hw)).div
     (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero o7 u0)).differentiableWithinAt
 · intro w hw
   obtain ⟨o7,u0,c2⟩:= near_line_denominator hz r3 hw
   have a4:0 < ‖w‖*‖w+1‖:= mul_pos (Za.mpr o7) (Za.mpr u0)
   have m2:‖deriv f w‖/‖f w‖ ≤ 2*M/m:= by
     apply (div_le_div₀ hM (hb w hw) (by positivity:0 < m/2) (d8 w hw)).trans_eq
     ring
   have g1:1/(‖w‖*‖w+1‖) ≤ 16/(|z.im|+2)^2:= by
     apply (div_le_div_iff₀ a4 (by positivity)).mpr
     nlinarith
   simp only [logRiesz,norm_div,norm_neg,norm_mul]
   calc
     _ = (‖deriv f w‖/‖f w‖)*(1/(‖w‖*‖w+1‖)):= by ring
     _  ≤  (2*M/m)*(16/(|z.im|+2)^2):= mul_le_mul m2 g1 (by positivity) (by positivity)
     _ = _:= by ring
lemma logRiesz_iteratedDeriv_bound {f:ℂ → ℂ} {z:ℂ} {r m M:ℝ} (n:ℕ) (hr:0 < r) (r3:r ≤ 1/4) (hm:0 < m) (hM:0 ≤ M) (hz:1 ≤  z.re)
   (hf:∀ w∈closedBall z r,AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z r,‖deriv f w‖ ≤ M)
   (hl:m ≤ ‖f z‖) (ar:M*r ≤ m/2) :
   ‖iteratedDeriv n (logRiesz f) z‖ ≤ (n.factorial:ℝ)*((32*M/m)/(|z.im|+2)^2)/r^n:= by
 have hh:= logRiesz_local hr r3 hm hM hz hf hb hl ar
 exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hh.2.1
   (λ w hw ↦ hh.2.2 w (Metric.sphere_subset_closedBall hw))
lemma logRiesz_power_bound {f:ℂ → ℂ} {z:ℂ} {P W c K d:ℝ} (n:ℕ)
   (hP:1 ≤ P) (hW:0 < W) (hc:0 < c) (hK:0 < K) (hd:0 < d)
   (j6:d ≤ 1/4) (x1:K*d ≤ c/2) (hz:1 ≤ z.re)
   (hf:∀ w∈closedBall z (d/P^2), AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z (d/P^2), ‖deriv f w‖ ≤ K*W*P)
   (hl:c*W/P ≤ ‖f z‖) :
   ‖iteratedDeriv n (logRiesz f) z‖ ≤
     ((n.factorial:ℝ)*(32*K/c)/d^n)*P^(2*n+2)/(|z.im|+2)^2:= by
 have s0:0 < P:= by linarith
 have r3:d/P^2 ≤ 1/4:= by
   apply (div_le_self hd.le (one_le_pow₀ hP)).trans j6
 have ar:(K*W*P)*(d/P^2) ≤ (c*W/P)/2:= by
   calc
     _ = (K*d)*W/P:= by field_simp
     _ ≤ (c/2)*W/P:= divRight_le (mulRight_le x1 hW.le) s0.le
     _ = _:= by ring
 have hh:= logRiesz_iteratedDeriv_bound n (by positivity:0 < d/P^2) r3
   (by positivity:0 < c*W/P) (by positivity:0 ≤ K*W*P) hz hf hb hl ar
 apply hh.trans_eq
 rw [div_pow,pow_add,pow_mul]
 field_simp
lemma near_strip_geometry {σ t d P η:ℝ} (hσ:1 ≤ σ) (c3:σ ≤ 2)
   (hP:1 ≤ P) (hd:0 ≤ d) (j6:d ≤ 1/4) (uz:d ≤ η/4)
   {w:ℂ} (hw:w∈closedBall ((σ:ℂ)+I*t) (d/P^2)) :
   1-η/4 ≤ w.re ∧ ‖w‖+2 ≤ 3*(|t|+2):= by
 have hr:d/P^2 ≤ d:= div_le_self hd (one_le_pow₀ hP)
 have i9:‖w-((σ:ℂ)+I*t)‖ ≤ d/P^2:= by simpa only [mem_closedBall,dist_eq_norm] using hw
 have h5:= QF (((σ:ℂ)+I*t)-w)
 simp [sub_re, add_re, mul_re, I_re, I_im, Z1]
 at h5
 have a4:= Qo (w-((σ:ℂ)+I*t)) ((σ:ℂ)+I*t)
 rw [sub_add_cancel] at a4
 have oi:= ZO ((σ:ℂ)+I*t)
 simp [add_re, add_im, mul_re, mul_im, I_re, I_im, Qh (by linarith:0 ≤ σ)]
 at oi
 constructor <;> linarith [Qg t]
lemma nonprincipal_logRiesz_bound (n:ℕ) :
   ∃ D:ℝ, 0 < D ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     χ.IsPrimitive → χ≠1 → ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
       ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):= by
 let ε:ℝ:= 1/(4*(n+1:ℕ))
 have hε:0 < ε:= by dsimp [ε]; positivity
 have b8:ε ≤ 1:= by
   dsimp [ε]
   apply (QZ (by positivity:0 < 4*((n+1:ℕ):ℝ))).mpr
   have hn:(1:ℝ) ≤ (n+1:ℕ):= by exact_mod_cast (Nat.succ_pos n)
   linarith
 obtain ⟨c,hc,hl⟩:= nonprincipal_strip_lower hε b8
 obtain ⟨K₀,n6,hb⟩:= LFunction_deriv_norm_small_power (by linarith:0 < ε/2) (by linarith:ε/2 ≤ 1/2)
 let K:= K₀*3^ε
 have hK:0 < K:= by dsimp [K]; positivity
 let d:= min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0 < d:= by dsimp [d]; positivity
 have j6:d ≤ 1/4:= (min_le_left _ _).trans (min_le_left _ _)
 have dw:d ≤ ε/4:= (min_le_left _ _).trans (min_le_right _ _)
 have x1:K*d ≤ c/2:= by
   have h:= min_le_right (min (1/4) (ε/4)) (c/(2*K))
   change d ≤ c/(2*K) at h
   have hh:= mulLeft_le h hK.le
   have he:K*(c/(2*K))=c/2:= by field_simp
   rwa [he] at hh
 let D:= (n.factorial:ℝ)*(32*K/c)/d^n
 have hD:0 < D:= by dsimp [D]; positivity
 refine ⟨D,hD,?_⟩
 intro q _ χ j2 hχ σ t hσ c3
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:= X^ε
 have hX:1 ≤ X:= by dsimp [X]; nlinarith [Qd (α:=ℝ) q,Qg t]
 have d6:0 < X:= by linarith
 have hP:1 ≤ P:= QC hX hε.le
 have f9:c*1/P ≤ ‖χ.LFunction (σ+I*t)‖:= by
   have h:= hl q χ j2 hχ σ t hσ c3
   change c*X^(-ε) ≤ _ at h
   simpa only [mul_one,Q8 d6.le,div_eq_mul_inv] using h
 have a6:∀ w∈closedBall ((σ:ℂ)+I*t) (d/P^2), ‖deriv χ.LFunction w‖ ≤ K*1*P:= by
   intro w hw
   obtain ⟨h5,a4⟩:= near_strip_geometry hσ c3 hP hd.le j6 dw hw
   have h:= hb q χ hχ w (by linarith)
   rw [show 2*(ε/2)=ε by ring] at h
   have hn:((q:ℝ)+2)*(‖w‖+2) ≤ 3*X:= by
     dsimp [X]
     nlinarith [Qe (show (0:ℝ) ≤ q+2 by positivity) (QB.mpr a4)]
   calc
     _ ≤ K₀*((q+2)*(‖w‖+2))^ε:= h
     _ ≤ K₀*(3*X)^ε:= mulLeft_le (QG (by positivity) hn hε.le) n6.le
     _ = K*1*P:= by rw [QV (by norm_num) d6.le]; dsimp [K,P]; ring
 have hh:= logRiesz_power_bound n hP zero_lt_one hc hK hd j6 x1 (by simpa using hσ)
   (λ w _ ↦ (differentiable_LFunction hχ).analyticAt w) a6 f9
 have he:ε*(2*n+2:ℕ)=1/2:= by
   dsimp [ε]
   push_cast
   field_simp
   ring
 have a5:P^(2*n+2)=X^(1/2:ℝ):= by
   dsimp [P]
   rw [←rpow_mul_natCast d6.le,he]
 simp [add_im, mul_im, I_re, I_im]
 at hh
 change ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [a5] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [QV (by positivity) (by positivity),Q8 (by positivity:0 ≤ |t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:= by
   rw [←Qp (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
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
 have h4:s≠0:= by intro h; simp [h] at hs
 have c4:s+1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 have gd:1/s-1/(s+1)=1/(s*(s+1)):= by field_simp; ring
 rwa [gd] at hh
lemma rieszKernel_eq_max (hx:0<x):rieszKernel x=(max (1-x) 0:ℝ):= by
 by_cases e2:x≤1
 · simp [rieszKernel,Set.mem_Ioc,hx,e2]
 · simp [rieszKernel,Set.mem_Ioc,hx,e2,max_eq_right (by linarith:1-x≤(0:ℝ))]
lemma rieszKernel_continuousAt (hx:0<x):ContinuousAt rieszKernel x:= by
 have he:rieszKernel =ᶠ[𝓝 x] (λ x:ℝ ↦ ((max (1-x) 0:ℝ):ℂ)):= by
   filter_upwards [Ioi_mem_nhds hx] with y hy
   exact rieszKernel_eq_max hy
 exact (show ContinuousAt (λ x:ℝ ↦ ((max (1-x) 0:ℝ):ℂ)) x by fun_prop).congr he.symm
lemma rieszDenominator_bound (hs:1≤ s.re) :
   ‖1/(s*(s+1))‖≤2/(1+s.im^2):= by
 have ha := hs.trans (QF s)
 have hb:1≤‖s+1‖:= by have h:= QF (s+1); simp at h; linarith
 have qw := QN s
 have qm:|s.im|≤‖s+1‖:= by simpa using QN (s+1)
 have hp := Qt ha hb
 have uk:s.im^2≤‖s‖*‖s+1‖:= by simpa only [←sq, sq_abs] using mul_le_mul qw qm (Qg _) (norm_nonneg _)
 rw [norm_div,norm_one,norm_mul]
 apply (div_le_div_iff₀ (by positivity:0<‖s‖*‖s+1‖) (by positivity:0<1+s.im^2)).mpr
 nlinarith
lemma rieszDenominator_verticalIntegrable (hσ:1≤σ) :
   VerticalIntegrable (λ s:ℂ ↦ 1/(s*(s+1))) σ:= by
 have b4 (t:ℝ):(σ:ℂ)+(t:ℂ)*I≠0:= by
   intro h
   have:= congrArg Complex.re h
   simp at this
   linarith
 have jw (t:ℝ):(σ:ℂ)+(t:ℂ)*I+1≠0:= by
   intro h
   have:= congrArg Complex.re h
   simp at this
   linarith
 have hm:Continuous (λ t:ℝ ↦ 1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))):= by
   apply Continuous.div continuous_const (by fun_prop)
   intro t
   exact mul_ne_zero (b4 t) (jw t)
 apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
 filter_upwards [] with t
 have hb:= rieszDenominator_bound (s:=(σ:ℂ)+t*I) (by simpa using hσ)
 simpa only [add_im,ofReal_im,mul_im,I_re,mul_zero,
   ofReal_re,I_im,mul_one,add_zero,zero_add,div_eq_mul_inv] using hb
lemma rieszKernel_mellinInv (hσ:1≤σ) (hx:0<x) :
   mellinInv σ (λ s:ℂ ↦ 1/(s*(s+1))) x=rieszKernel x:= by
 have gv:(0:ℝ)<σ:= by linarith
 have hm (t:ℝ):mellin rieszKernel (σ+t*I)=1/((σ+t*I)*(σ+t*I+1)) :=
   (hasMellin_rieszKernel (by simpa using gv)).2
 have hF:VerticalIntegrable (mellin rieszKernel) σ:= by
   unfold VerticalIntegrable
   simp_rw [hm]
   exact rieszDenominator_verticalIntegrable hσ
 rw [←mellinInv_mellin_eq σ rieszKernel hx (hasMellin_rieszKernel (by simpa using gv)).1 hF
   (rieszKernel_continuousAt hx)]
 simp only [mellinInv,hm]
open Complex Filter Topology
lemma principal_logRiesz_bound (n:ℕ) :
   ∃ D:ℝ, 0 < D ∧ ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
       ‖iteratedDeriv n (logRiesz (poleRemovedL (1:DirChar 1))) (σ+I*t)‖ ≤
         D*(|t|+2)^(-(3/2:ℝ)):= by
 let ε:ℝ:= 1/(4*(n+1:ℕ))
 have hε:0 < ε:= by dsimp [ε]; positivity
 have b8:ε ≤ 1:= by
   dsimp [ε]
   apply (QZ (by positivity:0 < 4*((n+1:ℕ):ℝ))).mpr
   have hn:(1:ℝ) ≤ (n+1:ℕ):= by exact_mod_cast (Nat.succ_pos n)
   linarith
 obtain ⟨c,hc,hl⟩:= principal_strip_lower hε b8
 obtain ⟨K₀,n6,hb⟩:= principal_deriv_growth hε b8
 let K:= 3*K₀*3^ε
 have hK:0 < K:= by dsimp [K]; positivity
 let d:= min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0 < d:= by dsimp [d]; positivity
 have j6:d ≤ 1/4:= (min_le_left _ _).trans (min_le_left _ _)
 have dw:d ≤ ε/4:= (min_le_left _ _).trans (min_le_right _ _)
 have x1:K*d ≤ c/2:= by
   have h:= min_le_right (min (1/4) (ε/4)) (c/(2*K))
   change d ≤ c/(2*K) at h
   have hh:= mulLeft_le h hK.le
   have he:K*(c/(2*K))=c/2:= by field_simp
   rwa [he] at hh
 let D:= (n.factorial:ℝ)*(32*K/c)/d^n
 have hD:0 < D:= by dsimp [D]; positivity
 refine ⟨D,hD,?_⟩
 intro σ t hσ c3
 let X:ℝ:= (|t|+2)
 let P:ℝ:= X^ε
 have hX:1 ≤ X:= by dsimp [X]; linarith [Qg t]
 have d6:0 < X:= by linarith
 have hP:1 ≤ P:= QC hX hε.le
 have f9:c*(|t|+2)/P ≤ ‖poleRemovedL (1:DirChar 1) (σ+I*t)‖:= hl σ t hσ c3
 have a6:∀ w∈closedBall ((σ:ℂ)+I*t) (d/P^2),
     ‖deriv (poleRemovedL (1:DirChar 1)) w‖ ≤ K*(|t|+2)*P:= by
   intro w hw
   obtain ⟨h5,a4⟩:= near_strip_geometry hσ c3 hP hd.le j6 dw hw
   have h:= hb w h5
   calc
     _ ≤ K₀*(‖w‖+2)*(‖w‖+2)^ε:= h
     _ ≤ K₀*(3*X)*(3*X)^ε:= by gcongr
     _ = K*(|t|+2)*P:= by rw [QV (by norm_num) d6.le]; dsimp [K,P,X]; ring
 have hh:= logRiesz_power_bound n hP (by positivity:0 < |t|+2) hc hK hd j6 x1 (by simpa using hσ)
   (λ w _ ↦ (poleRemovedL_diff (1:DirChar 1)).analyticAt w) a6 f9
 have he:ε*(2*n+2:ℕ)=1/2:= by
   dsimp [ε]
   push_cast
   field_simp
   ring
 have a5:P^(2*n+2)=X^(1/2:ℝ):= by
   dsimp [P]
   rw [←rpow_mul_natCast d6.le,he]
 simp [add_im, mul_im, I_re, I_im]
 at hh
 change ‖iteratedDeriv n (logRiesz (poleRemovedL (1:DirChar 1))) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [a5] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [Q8 (by positivity:0 ≤ |t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:= by
   rw [←Qp (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
   norm_num
 field_simp
 rw [←ht]
lemma prim_logRiesz_bound (n:ℕ) :
   ∃ D:ℝ, 0 < D ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     χ.IsPrimitive → ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
       ‖iteratedDeriv n (logRiesz (poleRemovedL χ)) (σ+I*t)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):= by
 obtain ⟨D₀,jd,h₀⟩:= nonprincipal_logRiesz_bound n
 obtain ⟨D₁,vj,h₁⟩:= principal_logRiesz_bound n
 refine ⟨max D₀ D₁,lt_of_lt_of_le jd (le_max_left _ _),?_⟩
 intro q _ χ j2 σ t hσ c3
 have hq:1 ≤ ((q:ℝ)+2)^(1/2:ℝ):= QC (by linarith [Qd (α:=ℝ) q]) (by norm_num)
 by_cases hχ:χ=1
 · subst χ
   have j4:q=1:= by simpa [DirichletCharacter.IsPrimitive,ZZ] using j2.symm
   subst q
   have z9:1 ≤ ((1:ℝ)+2)^(1/2:ℝ):= by simpa only [cast_one] using hq
   have hb:= h₁ σ t hσ c3
   apply hb.trans
   have hc:D₁ ≤ max D₀ D₁*((1:ℝ)+2)^(1/2:ℝ):= by
     calc
       D₁ ≤ max D₀ D₁:= le_max_right _ _
       _ ≤ _:= X5 (le_trans jd.le (le_max_left _ _)) z9
   simpa only [cast_one] using mulRight_le hc (by positivity:0 ≤ (|t|+2)^(-(3/2:ℝ)))
 · have hb:= h₀ q χ j2 hχ σ t hσ c3
   simp only [poleRemovedL,hχ,ite_false]
   apply hb.trans
   exact mulRight_le (mulRight_le (le_max_left _ _) (by positivity)) (by positivity)
lemma logRiesz_poleRemoved_analytAt (χ:DirChar q)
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
lemma vertical_contDiff {f:ℂ → ℂ} {z a:ℂ} (hf:∀ t:ℝ, AnalyticAt ℂ f (z+a*t)) :
   ContDiff ℝ ⊤ (λ t:ℝ ↦ f (z+a*t)):= by
 rw [contDiff_iff_contDiffAt]
 intro t
 have hr:ContDiffAt ℝ ⊤ (λ t:ℝ ↦ (t:ℂ)) t:= Complex.ofRealCLM.contDiff.contDiffAt
 exact ((hf t).contDiffAt.restrict_scalars ℝ).comp t
   (contDiffAt_const.add (contDiffAt_const.mul hr))
lemma vertical_iteratedDeriv {f:ℂ → ℂ} {z a:ℂ} (hf:∀ t:ℝ, AnalyticAt ℂ f (z+a*t)) (n:ℕ) :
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
   simpa only [Wu,pow_succ,mul_assoc,mul_comm,mul_left_comm] using hd.deriv
def decayMajorant (t:ℝ):ℝ:= (1+|t|)^(-(3/2:ℝ))
lemma decayMajorant_integrable:Integrable decayMajorant:= by
 change Integrable (λ t:ℝ ↦ (1+|t|)^(-(3/2:ℝ)))
 simpa only [norm_eq_absR] using
   (integrable_one_add_norm (E:=ℝ) (by norm_num:(Module.finrank ℝ ℝ:ℝ) < 3/2))
lemma integrable_of_decay_bound {g:ℝ → ℂ} {M:ℝ} (hg:Continuous g)
   (hb:∀ t, ‖g t‖ ≤ M*decayMajorant t):Integrable g:= by
 exact (decayMajorant_integrable.const_mul M).mono' hg.aestronglyMeasurable (XP hb)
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
 have d0:= hn.trans hb
 rw [he,norm_smul,norm_pow] at d0
 have hc:‖(2:ℂ)*Real.pi*I*(-u)‖=2*Real.pi*|u|:= by simp [norm_real,norm_eq_absR,Qq Wp]
 simp only [Complex.ofReal_neg] at d0
 rw [hc] at d0
 rw [Real.fourierInv_eq_fourier_neg]
 apply (le_div_iff₀ (pow_pos hu n)).mpr
 have hπ:(1:ℝ) ≤ 2*Real.pi:= by linarith [Real.pi_gt_three]
 have a5:|u|^n ≤ (2*Real.pi*|u|)^n:= by
   gcongr
   exact le_mul_of_one_le_left hu.le hπ
 nlinarith [mulRight_le a5 (norm_nonneg (𝓕 g (-u)))]
open Complex Real Set MeasureTheory Filter Topology
lemma mellinInv_const_mul (σ:ℝ) (f:ℂ → ℂ) (a:ℂ) (x:ℝ) :
   mellinInv σ (λ s ↦ a*f s) x=a*mellinInv σ f x:= by
 simp [mellinInv,smul_eq_mul,real_smul,mul_left_comm,integral_const_mul,mul_assoc]
lemma mellinInv_term_riesz (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (n:ℕ) :
   mellinInv σ (λ s ↦ LSeries.term a s n/(s*(s+1))) y=
     if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y):= by
 by_cases hn:n=0
 · simp [hn,mellinInv]
 rw [Qk hn]
 have hi:= rieszKernel_mellinInv hσ (mul_pos (cast_posN.mpr (pos_of_ne_zeroN hn)) hy)
 rw [←hi]
 simp only [mellinInv,X3 hn,smul_eq_mul,real_smul]
 rw [mul_left_comm (a n) ((1/(2*π):ℝ):ℂ)]
 congr 1
 rw [←integral_const_mul]
 apply integral_congr_ae
 filter_upwards [] with t
 rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (Qd n) hy.le]
 simp only [ofReal_natCast,Complex.cpow_neg]
 ring
lemma riesz_inverse_integrand_norm (hy:0<y) (a:ℕ → ℂ) (n:ℕ) (t:ℝ) :
   ‖(y:ℂ)^(-((σ:ℂ)+t*I))*(LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖=
     (y^(-σ)*‖LSeries.term a (σ:ℂ) n‖)*‖1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))‖:= by
 simp only [norm_mul,norm_div,norm_one,Qz hy,
   neg_re,add_re,ofReal_re,mul_re,ofReal_im,
   I_re,I_im,mul_zero,zero_mul,sub_self,add_zero,LSeries.norm_term_eq]
 ring
lemma riesz_inverse_integrand_summ (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   (∀ n:ℕ, Integrable (λ t:ℝ ↦ (y:ℂ)^(-((σ:ℂ)+t*I))*
       (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))) ∧
   Summable (λ n:ℕ ↦ ∫ t:ℝ, ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
       (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):= by
 have hc (n:ℕ):Continuous (λ t:ℝ ↦ (y:ℂ)^(-((σ:ℂ)+t*I))*
     (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))):= by
   have hz (t:ℝ):(σ:ℂ)+t*I≠0:= by
     intro hh; have:= congrArg Complex.re hh; simp at this; linarith
   have n0 (t:ℝ):(σ:ℂ)+t*I+1≠0:= by
     intro hh; have:= congrArg Complex.re hh; simp at this; linarith
   have hd:Continuous (λ t:ℝ ↦ ((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)):= by fun_prop
   have he:Continuous (λ t:ℝ ↦ -((σ:ℂ)+t*I)):= by fun_prop
   apply (he.const_cpow (.inl (ofReal_ne_zero.mpr hy.ne'))).mul
   apply Continuous.div _ hd (λ t ↦ mul_ne_zero (hz t) (n0 t))
   by_cases hn:n=0
   · simpa [hn] using (continuous_const:Continuous (λ _t:ℝ ↦ (0:ℂ)))
   · simp only [X3 hn]
     apply Wy.div
     · exact (show Continuous (λ t:ℝ ↦ (σ:ℂ)+t*I) by fun_prop).const_cpow
         (.inl (Zp.mpr hn))
     · intro t; exact Complex.cpow_ne_zero_iff.mpr (.inl (Zp.mpr hn))
 have a4 (n:ℕ):Integrable (λ t:ℝ ↦ ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
     (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):= by
   simp_rw [riesz_inverse_integrand_norm hy]
   exact (rieszDenominator_verticalIntegrable hσ).norm.const_mul _
 refine ⟨λ n ↦ (integrable_norm_iff (hc n).aestronglyMeasurable).mp (a4 n), ?_⟩
 simp_rw [riesz_inverse_integrand_norm hy,integral_const_mul]
 exact (ha.norm.mul_left (y^(-σ))).mul_right _
lemma mellinInv_LSeries_riesz (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   mellinInv σ (λ s ↦ LSeries a s/(s*(s+1))) y=
     ∑' n:ℕ, if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y):= by
 obtain ⟨hi,hs⟩:= riesz_inverse_integrand_summ hσ hy a ha
 have he:= integral_tsum_of_summable_integral_norm hi hs
 simp only [mellinInv,smul_eq_mul,real_smul]
 simp only [LSeries,←tsum_div_const,←Xw]
 rw [←he,←Xw]
 apply tsum_congr
 intro n
 exact mellinInv_term_riesz hσ hy a n
def rieszSum (a:ℕ → ℂ) (x:ℝ):ℂ :=
 ∑ n∈IocF 0 ⌊x⌋₊, a n*(1-(n:ℂ)/(x:ℂ))
lemma rieszKernel_tsum_eq (hx:0<x) (a:ℕ → ℂ) :
   (∑' n:ℕ, if n=0 then 0 else a n*rieszKernel ((n:ℝ)*(1/x)))=rieszSum a x:= by
 classical
 rw [XF (s:=IocF 0 ⌊x⌋₊)]
 · apply sum_congr rfl
   intro n hn
   obtain ⟨c7,v4⟩:= memIocF.mp hn
   have jz:(0:ℝ)<n:= by exact_mod_cast c7
   have ju := (Xm hx.le).mp v4
   have db := mul_pos jz (QQ.mpr hx)
   have al:(n:ℝ)*(1/x)≤1:= by rw [mul_one_div]; exact (QZ hx).mpr ju
   rw [Qk (by omega:n≠0),rieszKernel,
     Set.indicator_of_mem (show (n:ℝ)*(1/x)∈Ioc (0:ℝ) 1 from ⟨db,al⟩)]
   push_cast
   ring
 · intro n hn
   by_cases c7:n=0
   · simp [c7]
   have v4:x<(n:ℝ):= by
     have y2:¬n≤⌊x⌋₊:= by intro h; exact hn (memIocF.mpr ⟨pos_of_ne_zeroN c7,h⟩)
     exact lt_of_not_ge (λ h ↦ y2 ((Xm hx.le).mpr h))
   have al:¬(n:ℝ)*(1/x)≤1:= by rw [mul_one_div]; exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using v4))
   rw [Qk c7,rieszKernel,
     Set.indicator_of_notMem (show (n:ℝ)*(1/x)∉Ioc (0:ℝ) 1 from λ h ↦ al h.2),mul_zero]
lemma rieszSum_mellinInv (hσ:1≤σ) (hx:0<x)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   mellinInv σ (λ s ↦ LSeries a s/(s*(s+1))) (1/x)=rieszSum a x:= by
 rw [mellinInv_LSeries_riesz hσ (QQ.mpr hx) a ha,rieszKernel_tsum_eq hx]
open Complex Real Set MeasureTheory Filter Topology
def poleRieszKernel (y:ℝ):ℂ :=
 (1/2:ℂ)*((y:ℂ)^(-1:ℂ)*rieszKernel y-rieszKernel y)
lemma hasMellin_poleRieszKernel (hs:1<s.re) :
   HasMellin poleRieszKernel s (1/((s-1)*s*(s+1))):= by
 have h₀:= hasMellin_rieszKernel (s:=s) (by linarith)
 have h₁:= hasMellin_rieszKernel (s:=s+(-1)) (by simp; linarith)
 have cc :=
   MellinConvergent.cpow_smul.mpr h₁.1
 have hm:= mellin_cpow_smul rieszKernel s (-1)
 have hh:= hasMellin_sub cc h₀.1
 rw [hm,h₁.2,h₀.2] at hh
 have f4:= hasMellin_const_smul hh.1 (1/2:ℂ)
 rw [hh.2] at f4
 have he:(1/2:ℂ) • (1/((s+-1)*(s+-1+1))-1/(s*(s+1)))=
     1/((s-1)*s*(s+1)):= by
   have h4:s≠0:= by intro h; simp [h] at hs; norm_num at hs
   have c4:s-1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
   have z7:s+1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
   rw [show s+-1+1=s by ring,←sub_eq_add_neg]
   simp only [smul_eq_mul]
   field_simp [h4,c4,z7]
   ring
 rw [he] at f4
 change HasMellin (λ t:ℝ ↦ (1/2:ℂ)*((t:ℂ)^(-1:ℂ)*rieszKernel t-rieszKernel t)) s _
 simpa only [smul_eq_mul] using f4
lemma poleRieszKernel_continuousAt (hy:0<y) :
   ContinuousAt poleRieszKernel y:= by
 apply continuousAt_const.mul
 apply ContinuousAt.sub _ (rieszKernel_continuousAt hy)
 apply ContinuousAt.mul _ (rieszKernel_continuousAt hy)
 simp only [XQ]
 have hr:ContinuousAt (λ t:ℝ ↦ (t:ℂ)) y:= continuous_ofReal.continuousAt
 exact hr.inv₀ (ofReal_ne_zero.mpr hy.ne')
lemma poleRiesz_verticalIntegrable (hσ:1<σ) :
   VerticalIntegrable (λ s:ℂ ↦ 1/((s-1)*s*(s+1))) σ:= by
 have hn (t:ℝ):((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)≠0:= by
   apply mul_ne_zero
   · apply mul_ne_zero
     · intro h; have:= congrArg Complex.re h; simp at this; linarith
     · intro h; have:= congrArg Complex.re h; simp at this; linarith
   · intro h; have:= congrArg Complex.re h; simp at this; linarith
 have hc:Continuous (λ t:ℝ ↦ 1/(((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) :=
   Wy.div (by fun_prop) hn
 apply ((rieszDenominator_verticalIntegrable hσ.le).norm.const_mul (1/(σ-1))).mono'
   hc.aestronglyMeasurable
 filter_upwards [] with t
 rw [norm_div,norm_one,norm_mul,norm_mul]
 have hl:σ-1 ≤ ‖(σ:ℂ)+t*I-1‖:= by simpa using QF ((σ:ℂ)+t*I-1)
 have hh:1/‖(σ:ℂ)+t*I-1‖ ≤ 1/(σ-1):= Zs (by linarith) hl
 simpa only [norm_div,norm_one,norm_mul,div_eq_mul_inv,mul_inv_rev,norm_inv,mul_assoc,mul_comm,mul_left_comm,one_mul,mul_one]
   using mulRight_le hh (norm_nonneg (1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))
lemma poleRiesz_mellinInv (hσ:1<σ) (hy:0<y) :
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
lemma poleRieszKernel_inv (hx:1≤x) :
   poleRieszKernel (1/x)=((x/2-1+1/(2*x):ℝ):ℂ):= by
 have c1:0<x:= by linarith
 have hy := QQ.mpr c1
 have ia := (QZ c1).mpr hx
 rw [poleRieszKernel,rieszKernel_eq_max hy,max_eq_left (by linarith:0≤1-1/x)]
 simp only [XQ,Complex.ofReal_div,ofReal_one,inv_div,div_one,
   ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
 have hn := ofReal_ne_zero.mpr c1.ne'
 field_simp
 ring
lemma mellinInv_integrable (hy:0<y) {f:ℂ → ℂ}
   (hf:VerticalIntegrable f σ) :
   Integrable (λ t:ℝ ↦ (y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)):= by
 have he:Continuous (λ t:ℝ ↦ -((σ:ℂ)+t*I)):= by fun_prop
 have hc:= he.const_cpow (.inl (ofReal_ne_zero.mpr hy.ne'))
 apply (hf.norm.const_mul (y^(-σ))).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
 filter_upwards [] with t
 change ‖(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)‖ ≤ y^(-σ)*‖f ((σ:ℂ)+t*I)‖
 simp [norm_mul, Qz hy, neg_re, add_re, mul_re, I_re, I_im]
lemma mellinInv_add_of_verticalIntegrable (hy:0<y) {f g:ℂ → ℂ}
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
def logRieszVertical (χ:DirChar q)
   (σ t:ℝ):ℂ:= logRiesz (poleRemovedL χ) (σ+2*π*t*I)
lemma logRieszVertical_contDiff (χ:DirChar q)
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
lemma logRieszVertical_iteratedDeriv (χ:DirChar q)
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
 intro q _ χ hp σ t hσ c3
 have he:(σ:ℂ)+2*π*t*I=(σ:ℂ)+I*((2*π*t:ℝ):ℂ):= by push_cast; ring
 rw [logRieszVertical_iteratedDeriv χ hσ,norm_mul,norm_pow,he]
 have hc:‖(2:ℂ)*π*I‖=2*π:= by simp [Qq Wp]
 rw [hc]
 have ht:(|2*π*t|+2)^(-(3/2:ℝ)) ≤ decayMajorant t:= by
   dsimp [decayMajorant]
   apply QO (by positivity)
   · rw [abs_mul,abs_mul,Qq Wp]
     norm_num
     nlinarith [Qg t,pi_gt_three]
   · norm_num
 calc
   _ ≤ (2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*(|2*π*t|+2)^(-(3/2:ℝ))) :=
     mulLeft_le (hb q χ hp σ (2*π*t) hσ c3) (by positivity)
   _ ≤ (2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*decayMajorant t):= by gcongr
   _ = _:= by ring
lemma logRieszVertical_integrable (χ:DirChar q)
   (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1≤σ) (c3:σ≤2) (n:ℕ) :
   Integrable (iteratedDeriv n (logRieszVertical χ σ)):= by
 obtain ⟨D,hD,hb⟩:= logRieszVertical_bound n
 exact integrable_of_decay_bound
   ((logRieszVertical_contDiff χ hσ).continuous_iteratedDeriv n (by simp))
   (hb q χ hp σ · hσ c3)
lemma logRiesz_mellinInv_bound (n:ℕ) :
   ∃ D:ℝ, 0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q), χ.IsPrimitive →
     ∀ σ x:ℝ, 1≤σ → σ≤2 → 1<x →
       ‖mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(realLog x)^n:= by
 obtain ⟨D,hD,hb⟩:= logRieszVertical_bound n
 let J:ℝ:= ∫ t, decayMajorant t
 refine ⟨D*(|J|+1),by dsimp [J]; positivity,?_⟩
 intro q _ χ hp σ x hσ c3 hx
 have c1:0<x:= by linarith
 have a9 := log_posR hx
 have hi:= logRieszVertical_integrable χ hp hσ c3
 have hg:= logRieszVertical_contDiff χ hσ
 have f6 :=
   int_norm_le_of_decay_bound (hg.continuous_iteratedDeriv n (by simp)) (hb q χ hp σ · hσ c3)
 have hf:= fourierInv_decay hg hi n f6 (u:=realLog x) (by rwa [Qq a9])
 rw [mellinInv_eq_fourierInv σ _ (QQ.mpr c1),norm_smul,
   Qz (QQ.mpr c1)]
 have he:-(realLog (1/x))=realLog x:= by simp
 rw [he]
 change (1/x)^(-σ)*‖𝓕⁻ (logRieszVertical χ σ) (realLog x)‖ ≤ _
 rw [one_div,Real.inv_rpow c1.le,←Q8 c1.le,neg_neg]
 have hJ:J ≤ |J|+1:= by linarith [XI J]
 have m8:0≤ D*((q:ℝ)+2)^(1/2:ℝ):= by positivity
 calc
   _ ≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*J/|realLog x|^n):= mulLeft_le hf (by positivity)
   _ ≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*(|J|+1)/(realLog x)^n):= by
     rw [Qq a9]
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
lemma primeCoeffs_norm_le (χ:DirChar q) (n:ℕ) :
   ‖primeCoeffs χ n‖≤realLog n:= by
 rw [primeCoeffs,norm_mul,norm_real,norm_eq_absR,
   Qh vonMangoldt_nonneg]
 exact (Z7 vonMangoldt_nonneg (χ.norm_le_one _)).trans
   ArithmeticFunction.vonMangoldt_le_log
lemma primeRiesz_identity (χ:DirChar q) {s:ℂ} (hs:1<s.re) :
   LSeries (primeCoeffs χ) s/(s*(s+1))=
     logRiesz (poleRemovedL χ) s+charMain χ*(1/((s-1)*s*(s+1))):= by
 have he:= primeLogDerivativeRegular_eq χ hs
 change primeLogDerivativeRegular χ s=LSeries (primeCoeffs χ) s-_ at he
 have a9:logRiesz (poleRemovedL χ) s=primeLogDerivativeRegular χ s/(s*(s+1)):= rfl
 have h4:s≠0:= by intro h; simp [h] at hs; norm_num at hs
 have c4:s-1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 have z7:s+1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 rw [a9,he,charMain]
 split_ifs <;> field_simp <;> ring
lemma logRiesz_verticalIntegrable (χ:DirChar q)
   (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1≤σ) (c3:σ≤2) :
   VerticalIntegrable (logRiesz (poleRemovedL χ)) σ:= by
 have hπ:(2*π:ℝ)≠0:= by positivity
 have hi:= (logRieszVertical_integrable χ hp hσ c3 0).comp_mul_left' (inv_ne_zero hπ)
 simp only [iteratedDeriv_zero] at hi
 have he:(λ t:ℝ ↦ logRieszVertical χ σ ((2*π)⁻¹*t))=
     (λ t:ℝ ↦ logRiesz (poleRemovedL χ) (σ+t*I)):= by
   ext t
   dsimp [logRieszVertical]
   congr 1
   push_cast
   field_simp
 rwa [he] at hi
lemma primeRiesz_mellinInv (χ:DirChar q)
   (hp:χ.IsPrimitive) {σ x:ℝ} (hσ:1<σ) (c3:σ≤2) (hx:0<x) :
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
       mellinInv_add_of_verticalIntegrable (QQ.mpr hx)
         (logRiesz_verticalIntegrable χ hp hσ.le c3) ((poleRiesz_verticalIntegrable hσ).const_mul _)
     _ = _:= by rw [mellinInv_const_mul,poleRiesz_mellinInv hσ (QQ.mpr hx)]
 linear_combination -he
lemma primeRiesz_error_bound (n:ℕ) :
   ∃ D:ℝ, 0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q), χ.IsPrimitive →
     ∀ σ x:ℝ, 1<σ → σ≤2 → 1<x →
       ‖rieszSum (primeCoeffs χ) x-charMain χ*(x:ℂ)/2‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(realLog x)^n+1:= by
 obtain ⟨D,hD,hb⟩:= logRiesz_mellinInv_bound n
 refine ⟨D,hD,?_⟩
 intro q _ χ hp σ x hσ c3 hx
 have he:= primeRiesz_mellinInv χ hp hσ c3 (by linarith:0<x)
 rw [poleRieszKernel_inv hx.le] at he
 have g6:rieszSum (primeCoeffs χ) x-charMain χ*(x:ℂ)/2=
     mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+charMain χ*((-1+1/(2*x):ℝ):ℂ):= by
   push_cast at he ⊢
   linear_combination -he
 rw [g6]
 apply (Qo _ _).trans
 apply add_le_add (hb q χ hp σ x hσ.le c3 hx)
 rw [norm_mul,norm_real,norm_eq_absR]
 have ht:|-1+1/(2*x)|≤1:= by
   rw [QS]
   have c1:0<x:= by linarith
   have k5:0≤1/(2*x):= by positivity
   have z5:1/(2*x)≤1:= (QZ (by positivity)).mpr (by linarith)
   constructor <;> linarith
 exact (mul_le_mul (charMain_norm_le χ) ht (Qg _) (by norm_num)).trans_eq (one_mul _)
open Complex Real Set MeasureTheory Filter Topology
def wtedPrefix (a:ℕ → ℂ) (x:ℝ):ℂ :=
 ∑ n∈IocF 0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ)*a n
lemma wtedPrefix_difference (hh:0≤h) (a:ℕ → ℂ) :
   wtedPrefix a (x+h)-wtedPrefix a x=
     (h:ℂ)*(∑ n∈IocF 0 ⌊x⌋₊, a n)+
     ∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n:= by
 classical
 have e1:⌊x⌋₊≤⌊x+h⌋₊:= QM (by linarith)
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
 rw [he,W0 hd]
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
 have e1:⌊x⌋₊≤⌊x+h⌋₊:= QM (by linarith)
 have hn (n:ℕ) (hn:n∈IocF ⌊x⌋₊ ⌊x+h⌋₊) :
     0≤x+h-(n:ℝ) ∧ x+h-(n:ℝ)≤h:= by
   obtain ⟨h₁,h₂⟩:= memIocF.mp hn
   have d8:x<(n:ℝ):= by
     have d0:(⌊x⌋₊:ℝ)+1≤n:= by exact_mod_cast h₁
     linarith [Q4 x]
   have n1:(n:ℝ)≤x+h:= (Xm (by linarith)).mp h₂
   constructor <;> linarith
 have hc:((IocF ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ) ≤ h+1:= by
   rw [Nat.card_Ioc,cast_subN e1]
   have d8:= Q4 x
   have n1:= Q5 (by linarith:0≤x+h)
   linarith
 calc
   _ ≤ ∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, ‖((x+h-(n:ℝ):ℝ):ℂ)*a n‖:= Q9 _ _
   _ ≤ ∑ _n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, h*L:= by
     apply Qf
     intro n d0
     rw [norm_mul,norm_real,norm_eq_absR,Qh (hn n d0).1]
     exact mul_le_mul (hn n d0).2 (ha n d0) (norm_nonneg _) hh
   _ = ((IocF ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)*(h*L):= by simp
   _ ≤ _:= mulRight_le hc (Qe hh hL)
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
   dsimp [E]
   push_cast
   linear_combination -hd
 have hn:h*‖(∑ n∈IocF 0 ⌊x⌋₊, a n)-δ*(x:ℂ)‖ ≤
     (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:= by
   calc
     _ = ‖(h:ℂ)*((∑ n∈IocF 0 ⌊x⌋₊, a n)-δ*(x:ℂ))‖:= by rw [norm_mul,norm_real,norm_eq_absR,Qq hh]
     _ = ‖(E (x+h)-E x)-T+δ*(h:ℂ)^2/2‖:= congrArg norm he
     _ ≤ ‖E (x+h)-E x‖+‖T‖+‖δ*(h:ℂ)^2/2‖ :=
       (Qo _ _).trans (add_le_add (QE _ _) Q2)
     _ ≤ _:= by
       have hT := wtedPrefix_tail_bound hx hh.le hL a ha
       have hδ:‖δ*(h:ℂ)^2/2‖=‖δ‖*h^2/2:= by simp [norm_pow,norm_real,norm_eq_absR,Qq hh]
       rw [hδ]
       exact add_le_add (add_le_add (QE _ _) hT) Q2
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
 have c1:(x:ℂ)≠0:= by exact_mod_cast hx.ne'
 push_cast
 field_simp
lemma rpow_one_add_inv_log (hx:1<x) :
   x^(1+1/realLog x)=Real.exp 1*x:= by
 have c1:0<x:= by linarith
 have a9 := (log_posR hx).ne'
 rw [Qp c1,rpow_one,Zo c1]
 rw [mul_one_div_cancel a9]
 ring
lemma primeWted_error_bound (a:ℝ) :
   ∃ D:ℝ, 0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q), χ.IsPrimitive →
     ∀ x:ℝ, 1<x → 1≤realLog x →
       ‖wtedPrefix (primeCoeffs χ) x-charMain χ*(x:ℂ)^2/2‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^2*(realLog x)^(-a)+x:= by
 obtain ⟨D,hD,hb⟩:= primeRiesz_error_bound ⌈a⌉₊
 refine ⟨D*Real.exp 1,by positivity,?_⟩
 intro q _ χ hp x hx hL
 have c1:0<x:= by linarith
 have a9 := log_posR hx
 have hσ:1<1+1/realLog x:= by linarith [QQ.mpr a9]
 have c3:1+1/realLog x≤2:= by
   have:1/realLog x≤1:= (QZ a9).mpr hL
   linarith
 have he:wtedPrefix (primeCoeffs χ) x-charMain χ*(x:ℂ)^2/2=
     (x:ℂ)*(rieszSum (primeCoeffs χ) x-charMain χ*(x:ℂ)/2):= by
   rw [wtedPrefix_eq_mul_rieszSum _ c1]
   ring
 rw [he,norm_mul,norm_real,norm_eq_absR,Qq c1]
 calc
   _ ≤ x*(D*((q:ℝ)+2)^(1/2:ℝ)*x^(1+1/realLog x)/(realLog x)^⌈a⌉₊+1) :=
     mulLeft_le (hb q χ hp _ x hσ c3 hx) c1.le
   _ = D*Real.exp 1*((q:ℝ)+2)^(1/2:ℝ)*x^2*(realLog x)^(-(⌈a⌉₊:ℝ))+x:= by
     rw [rpow_one_add_inv_log hx,Q8 a9.le,rpow_natCast]
     ring
   _ ≤ _:= by
     have hn := X1 a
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
 intro q _ χ hp x hx hL b7 hq
 let L:= realLog x
 let K:= A+2
 let a:= B+2*A+2
 let Q:= ((q:ℝ)+2)^(1/2:ℝ)
 let h:= x/L^K
 have c1:0<x:= by linarith
 have e2:1<x:= by linarith
 have b9:0<L:= lt_of_lt_of_le zero_lt_one hL
 have hK:0<K:= by dsimp [K]; linarith
 have ha:0<a:= by dsimp [a]; linarith
 have il:0<L^K:= Qr b9 _
 have dq:0<h:= div_pos c1 il
 have sn:1≤L^K:= QC hL hK.le
 have uu:h≤x:= (div_le_self c1.le sn)
 have sj:L^K≤x:= by
   apply (Qb hL (show K≤2*A+2 by dsimp [K]; linarith)).trans
   exact b7
 have uw:1≤h:= (le_div_iff₀ il).mpr (by simpa using sj)
 have mw:x≤x+h:= by linarith
 have hy:1<x+h:= by linarith
 have mx:x+h≤2*x:= by linarith
 have x0:L≤realLog (x+h):= Qw c1 mw
 have ky:1≤realLog (x+h):= hL.trans x0
 have kx:realLog (x+h)≤2*L:= by
   calc
     _ ≤ realLog (x^2):= Qw (by linarith) (by nlinarith)
     _ = _:= by rw [log_powR]; rfl
 have i5:0≤Q:= by dsimp [Q]; positivity
 have hQ:Q≤3*L^B:= by
   have nz:1≤(q:ℝ)+2:= by have:= Qd (α:=ℝ) q; linarith
   have sz:Q≤(q:ℝ)+2:= by
     simpa only [rpow_one] using
       Qb nz (show (1/2:ℝ)≤1 by norm_num)
   have es:1≤L^B:= QC hL hB.le
   linarith
 let E (y:ℝ):= ‖wtedPrefix (primeCoeffs χ) y-charMain χ*(y:ℂ)^2/2‖
 have vh:E x≤D*Q*x^2*L^(-a)+x:= hb q χ hp x e2 hL
 have vg:E  (x+h)≤4*D*Q*x^2*L^(-a)+2*x:= by
   calc
     _ ≤ D*Q*(x+h)^2*(realLog (x+h))^(-a)+(x+h):= hb q χ hp (x+h) hy ky
     _ ≤ D*Q*(2*x)^2*L^(-a)+2*x:= by
       apply add_le_add _ mx
       apply mul_le_mul _ (QO b9 x0 (neg_nonpos.mpr ha.le)) (by positivity) (by positivity)
       gcongr
     _ = _:= by ring
 have i1 (n:ℕ) (hn:n∈IocF ⌊x⌋₊ ⌊x+h⌋₊) :
     ‖primeCoeffs χ n‖≤2*L:= by
   have c7:0<(n:ℝ):= by exact_mod_cast (show 0<n by have:= (memIocF.mp hn).1; omega)
   have v4:(n:ℝ)≤x+h:= (Xm (by linarith:0≤x+h)).mp (memIocF.mp hn).2
   exact (primeCoeffs_norm_le χ n).trans ((Qw c7 v4).trans kx)
 have d1:primeCharError x χ=
     (∑ n∈IocF 0 ⌊x⌋₊, primeCoeffs χ n)-charMain χ*(x:ℂ):= by
   classical
   simp only [primeCharError,primeCharPrefix,primeCoeffs,charMain]
   split_ifs <;> simp
 rw [d1]
 have hu:= prefix_unsmoothing c1.le dq (show 0≤2*L by positivity)
   (primeCoeffs χ) (charMain χ) i1
 change _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖charMain χ‖*h/2 at hu
 have hδ:‖charMain χ‖*h/2≤h:= by
   have:= mulRight_le (charMain_norm_le χ) dq.le
   linarith
 have d3:(h+1)*(2*L)≤4*h*L:= by nlinarith
 have m9:(E   (x+h)+E x)/h ≤ 15*D*x*L^(-A)+3*x*L^(-A):= by
   calc
     _ ≤ (5*D*Q*x^2*L^(-a)+3*x)/h:= by
       apply divRight_le _ dq.le
       linarith
     _ ≤ (5*D*(3*L^B)*x^2*L^(-a)+3*x)/h:= by gcongr
     _ = (15*D*L^B*x^2*L^(-a)+3*x)/h:= by ring
     _ = 15*D*x*L^(-A)+3*L^K:= by
       dsimp [h]
       rw [div_eq_mul_inv,inv_div]
       have hr:L^B*L^(-a)*L^K=L^(-A):= by
         rw [←Qp b9,←Qp b9]
         congr 1
         dsimp [a,K]
         ring
       field_simp
       linear_combination 15*D*x*hr
     _ ≤ _:= by
       have ht:L^K≤x*L^(-A):= by
         calc
           _ = L^(2*A+2)*L^(-A):= by rw [←Qp b9]; congr 1; dsimp [K]; ring
           _ ≤ _:= mulRight_le b7 (by positivity)
       nlinarith [ht]
 have b6:h≤x*L^(-A):= by
   dsimp [h]
   rw [div_eq_mul_inv,←Q8 b9.le]
   exact mulLeft_le
     (Qb hL (show -K≤-A by dsimp [K]; linarith)) c1.le
 have o9:4*h*L≤4*x*L^(-A):=     by
   calc
     _ = 4*x*L^(1-K):= by
       dsimp [h]
       rw [div_eq_mul_inv,Real.rpow_sub b9,rpow_one]
       ring
     _ ≤ _:= mulLeft_le
       (Qb hL (show 1-K≤-A by dsimp [K]; linarith)) (by positivity)
 calc
   _ ≤ (E (x+h)+E x)/h+(h+1)*(2*L)+‖charMain χ‖*h/2:= hu
   _ ≤ (15*D*x*L^(-A)+3*x*L^(-A))+4*x*L^(-A)+x*L^(-A) :=
     add_le_add (add_le_add m9 (d3.trans o9)) (hδ.trans b6)
   _ = _:= by ring
lemma siegelWalfisz:SiegelWalfisz:= by
 intro A B hA hB
 obtain ⟨M,hM,hb⟩:= primeCharError_log_bound A B hA hB
 have dt:∀ᶠ x:ℝ in atTop, 2≤x ∧ 1≤realLog x ∧ (realLog x)^(2*A+2)≤x:= by
   filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (Real.exp 1),
     eventually_log_rpow_le_rpow (2*A+2) (by norm_num:(0:ℝ)<1)] with x hx ao hp
   refine ⟨hx,?_,by simpa only [rpow_one] using hp⟩
   rw [←Real.log_exp (1:ℝ)]
   exact Qw (Real.exp_pos _) ao
 obtain ⟨x₀,ib⟩:= eventually_atTop.mp dt
 refine ⟨M,hM,max x₀ 2,by have:= le_max_right x₀ (2:ℝ); linarith,?_⟩
 intro x hx d hd gf χ hχ
 let:NeZero d:= ⟨ne_of_gt hd⟩
 obtain ⟨nc,a9,b7⟩:= ib x ((le_max_left _ _).trans hx)
 exact hb d χ hχ x nc a9 b7 gf
lemma bombieriVinogradov:BombieriVinogradov :=
 bombieriVinogradov_of_siegelWalfisz siegelWalfisz
end LargePrimeGaps
end OAI
open Finset Real Filter
open OAI.LargePrimeGaps
open scoped ArithmeticFunction
namespace PrimeCluster
lemma classError (hx:2 ≤ x) {q c:ℕ} (hc:c < q)
   (a2:c.Coprime q) :
   |(∑ p ∈ (range (⌊x⌋₊+1)).filter (λ p ↦ p.Prime ∧ p % q = c), realLog p) -
       x/q.totient| ≤ (endptError x q:ℝ)+2*√x*realLog x:= by
 classical
 let s:= (Ioc 0 ⌊x⌋₊).filter (λ n ↦ n % q = c)
 let P:= (range (⌊x⌋₊+1)).filter (λ p ↦ p.Prime ∧ p % q = c)
 have hP:s.filter Nat.Prime = P:= by
   ext n
   simp [s, P]
   constructor
   · rintro ⟨⟨⟨_, hb⟩, hm⟩, hp⟩
     exact ⟨by omega, hp, hm⟩
   · rintro ⟨hb, hp, hm⟩
     exact ⟨⟨⟨hp.pos, by omega⟩, hm⟩, hp⟩
 have b3:∑ n ∈ s.filter Nat.Prime, mangoldt n =
     ∑ p ∈ P, realLog p:= by
   apply sum_congr hP
   intro p hp
   exact ArithmeticFunction.vonMangoldt_apply_prime (Qa.mp hp).2.1
 let D:= ∑ n ∈ s.filter (λ n ↦ ¬ n.Prime), mangoldt n
 have hD:D ≤ 2*√x*realLog x:= by
   refine le_trans ?_ (Chebyshev.psi_sub_theta_le (x:= x) (by linarith))
   rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
   exact Qc
     (λ n hn ↦ Qa.mpr ⟨(Qa.mp (Qa.mp hn).1).1, (Qa.mp hn).2⟩)
     (λ n _ _ ↦ vonMangoldt_nonneg)
 have jf:0 ≤ D:= sum_nonneg λ n _ ↦ vonMangoldt_nonneg
 have e0:(∑ p ∈ P, realLog p)+D =
     residuePrefix mangoldt ⌊x⌋₊ q c:= by
   rw [← b3]
   exact sum_filter_add_sum_filter_not s Nat.Prime _
 have x6:|residuePrefix   mangoldt ⌊x⌋₊ q c-x/q.totient| ≤
     (endptError x q:ℝ):= by
   have h:= ZL (f:= λ r ↦ if Nat.Coprime r q then
     NNReal.mk |residuePrefix mangoldt ⌊x⌋₊ q r-x/q.totient|
       (Qg _) else 0) (mem_range.mpr hc)
   simpa only [Qu a2, NNReal.coe_mk, endptError] using QP.mpr h
 rw [QS] at x6 ⊢
 constructor <;> linarith only [x6.1, x6.2, e0, hD, jf]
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
 intro x hx z1 a
 have xp:0<x:= by linarith
 have lx:0<log x:= log_pos (by linarith)
 have lp:= Qr lx A
 let Q:= ⌊sqrt x/(log x)^B⌋₊
 have qK:Q≤K:= QM (div_le_div₀ (Qv _)
   (sqrt_le_sqrt z1) (Qr l2 B)
   (QG l2.le (Qw (by norm_num) hx) hB))
 have count (q:ℕ):((range (⌊x⌋₊+1)).filter (λ p ↦ p.Prime ∧ p%q=a q%q)).card ≤ ⌊X⌋₊+1 :=
   (Zg _ _).trans (by simpa using add_le_add_rightN (QM z1) 1)
 have each (q:ℕ) (hq:q∈Icc 1 Q) :
     |∑ p ∈ (range (⌊x⌋₊+1)).filter (λ p ↦ p.Prime ∧ p%q=a q%q),
       log p-x/(totient q:ℝ)| ≤ T:= by
   let S:= (range (⌊x⌋₊+1)).filter (λ p ↦ p.Prime ∧ p%q=a q%q)
   have su:(∑ p ∈ S, log p) ≤ ((⌊X⌋₊:ℝ)+1)*X:= by
     calc _ ≤ ∑ p ∈ S, X:= by
            apply Qf; intro p hp
            have pp:= (Qa.mp hp).2.1
            have pn:= mem_range.mp (Qa.mp hp).1
            have le:(p:ℝ)≤x:= (show (p:ℝ)≤⌊x⌋₊ by exact_mod_cast (show p≤⌊x⌋₊ by omega)).trans (Q5 xp.le)
            exact (log_le_self (by exact_mod_cast pp.pos.le)).trans (le.trans z1)
          _ ≤ _:= by
            rw [sum_const,nsmul_eq_mul]
            exact mulRight_le (by exact_mod_cast count q) Xp.le
   have sl:0≤∑ p ∈ S, log p:= sum_nonneg (λ p hp ↦
     log_nonneg (by exact_mod_cast (Qa.mp hp).2.1.one_le))
   have tq:1≤(totient q:ℝ):= by exact_mod_cast Q6.mpr (mem_Icc.mp hq).1
   have dv:= div_le_self xp.le tq
   change |(∑ p ∈ S, log p)-x/(totient q:ℝ)|≤T
   dsimp only [T]
   rw [QS]
   constructor <;> nlinarith [Qy xp.le (by positivity:(0:ℝ)≤totient q),
     Qe (by positivity:0≤(⌊X⌋₊:ℝ)+1) Xp.le]
 have est:(∑ q ∈ Icc 1 Q, |∑ p ∈ (range (⌊x⌋₊+1)).filter
     (λ p ↦ p.Prime ∧ p%q=a q%q), log p-x/(totient q:ℝ)|) ≤ K*T:= by
   calc _ ≤ ∑ _q ∈ Icc 1 Q, T:= Qf each
        _ ≤ _:= by simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,add_sub_cancelN]; gcongr
 apply (le_div_iff₀ lp).mpr
 calc _ ≤ K*T*(log X)^A:= mul_le_mul est (QG lx.le (Qw xp z1) hA.le) lp.le (by positivity)
      _ ≤ _:= X5 (by positivity) (by linarith)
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
 have c1:0 < x:= by linarith
 have hl:0 < log x:= log_pos (by linarith)
 by_cases t9:x ≤ T
 · exact (small x hx t9 a).trans (by gcongr; exact le_max_left _ _)
 have rc:X ≤ T:= (le_max_left _ _).trans (le_max_left _ _)
 have px:exp 1 ≤ T:= (le_max_right _ _).trans (le_max_left _ _)
 have iq:1 ≤ log x:= (le_log_iff_exp_le c1).mpr (px.trans (le_of_not_ge t9))
 let Q:= ⌊√x/log x^B⌋₊
 have ru:(Q:ℝ) ≤ √x/log x^B:= Q5 (by positivity)
 have hB:log x^b ≤ log x^B:= Qb iq (le_max_left _ _)
 have jh:log x^(A+1) ≤ log x^B:= Qb iq (le_max_right _ _)
 have hQ:Q ≤ ⌊x^(1/2:ℝ)*log x^(-b)⌋₊:= by
   rw [← sqrt_eq_rpow, Q8 hl.le, ← div_eq_mul_inv]
   exact QM (divLeft_le (Qv _) (Qr hl _) hB)
 have m9:= h x (rc.trans (le_of_not_ge t9))
 conv_rhs at m9 => rw [Q8 hl.le, ← div_eq_mul_inv]
 have i7:(∑ q ∈ Icc 1 Q, (endptError x q:ℝ)) ≤ M*x/log x^A:= by
   refine le_trans ?_ m9
   exact Qc (Icc_subset_Icc_right hQ) (λ _ _ _ ↦ Wt _)
 have rv:(Q:ℝ)*(log x^A*log x) ≤ √x:= by
   have hq:= (le_div_iff₀ (Qr hl B)).mp ru
   rw [Qp hl, rpow_one] at jh
   exact (mulLeft_le jh (Qd _)).trans hq
 have v0:(Q:ℝ)*(2*√x*log x) ≤ 2*x/log x^A:= by
   apply (le_div_iff₀ (Qr hl A)).mpr
   nlinarith only [mulRight_le rv (Qv x), QA c1.le]
 calc
   _ ≤ ∑ q ∈ Icc 1 Q, ((endptError x q:ℝ)+2*√x*log x):= by
     apply Qf
     intro q hq
     exact classError hx (mod_ltN _ (mem_Icc.mp hq).1) (by simpa using ha q)
   _ = (∑ q ∈ Icc 1 Q, (endptError x q:ℝ))+Q*(2*√x*log x):= by simp [sum_add_distrib]
   _ ≤ M*x/log x^A+2*x/log x^A:= add_le_add i7 v0
   _ ≤ _:= by rw [← add_div, ← add_mul]; gcongr; exact le_max_right _ _
end PrimeCluster
namespace MaynardH2
open scoped BigOperators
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
     obtain ⟨d8, g5⟩:= ih hm
     rw [Zy]
     constructor
     · have k9:(0:ℝ) ≤ (1:ℝ)/((m+1+1:ℕ):ℝ)^2:= by positivity
       linarith
     · have s4:(1:ℝ)/((m+1+1:ℕ):ℝ)^2    ≤
           1/((m+1:ℕ):ℝ)-1/((m+1+1:ℕ):ℝ):= by
         have h1:(0:ℝ) < ((m+1:ℕ):ℝ):= by positivity
         have h2:(0:ℝ) < ((m+1+1:ℕ):ℝ):= by positivity
         have e5:1/((m+1:ℕ):ℝ)-1/((m+1+1:ℕ):ℝ) =
             1/(((m+1:ℕ):ℝ)*((m+1+1:ℕ):ℝ)):= by
           field_simp
           push_cast
           ring
         rw [e5, one_div_le_one_div (by positivity) (by positivity)]
         have d5:((m+1:ℕ):ℝ) ≤ ((m+1+1:ℕ):ℝ):= by exact_mod_cast le_succN (m+1)
         nlinarith
       linarith
lemma pi_sum_wt_factor (hL:1 ≤ L) (m:Fin k)
   (w:Fin k → Fin L → ℝ) :
   ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (λ a ↦ a m = ⟨0, hL⟩),
     ∏ i ∈ univF.erase m, w i (a i) =
   ∏ i ∈ univF.erase m, ∑ b:Fin L, w i b:= by
 let S:Finset (Fin k):= univF.erase m
 have b2:∏    i ∈ S, ∑ b:Fin L, w i b =
     ∑ f ∈ (univF:Finset (Fin k → Fin L)).filter (λ f ↦ f m = ⟨0, hL⟩),
       ∏ i ∈ S, w i (f i):= by
   rw [Finset.prod_sum]
   symm
   refine W1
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
     · have f2:i = m:= by
         by_contra b4
         exact hi (mem_eraseF.mpr ⟨b4, mem_univF i⟩)
       subst f2
       simp [hi, hf.2]
   · intro g _
     funext i hi
     simp [hi]
   · intro f _
     exact (Finset.prod_attach S (λ i ↦ w i (f i))).symm
 exact b2.symm
lemma maynard_wts_from_params (M_target:ℝ) (B k L:ℕ)
   (fa:4 ≤ B) (pe:k = 4*B)
   (w9:8*max M_target 0+16 < ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ))
   (er:L     = ceil (2*(k:ℝ) *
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
 have sr:1 ≤ B:= by omega
 set S0:ℝ:= ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)^2 with bp
 set S1:ℝ:= ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ) with bn
 have m3:= sum_inv_sq_bounds B sr
 have rl:1 ≤ S0:= m3.1
 have rk:S0 < 2:= by
   have e9:(0:ℝ) < 1/(B:ℝ):= by positivity
   linarith [m3.2]
 have kt:16 < S1:= by
   have:0 ≤ max M_target 0:= le_max_right _ _
   linarith
 set mu:ℝ:= S1/S0 with r4
 have me:8 < mu:= by
   rw [r4, lt_div_iff₀ (by linarith)]
   linarith
 have mf:1 ≤ mu:= by linarith
 have am:1 ≤ k:= by omega
 have gr:L = ceil (2*(k:ℝ)*mu)+B:= er
 have t7:2*(k:ℝ)*mu ≤ ((L-B:ℕ):ℝ):= by
   have a8:L-B = ceil (2*(k:ℝ)*mu):= by omega
   rw [a8]
   exact X1 _
 have mh:k      < L:= by
   have h1:(k:ℝ) < 2*(k:ℝ)*mu:= by
     have n9:(0:ℝ) < (k:ℝ):= by positivity
     nlinarith
   have h2:2*(k:ℝ)*mu ≤ (L:ℝ):= by
     calc 2*(k:ℝ)*mu ≤ (ceil (2*(k:ℝ)*mu):ℝ):= X1 _
       _ ≤ (L:ℝ):= by
         have d5:ceil (2*(k:ℝ)*mu) ≤ L:= by omega
         exact_mod_cast d5
   exact_mod_cast lt_of_lt_of_le h1 h2
 have b5:1 ≤ L:= by omega
 have vl:B ≤ L:= by omega
 have gq:(L:ℝ) ≤ 4*(k:ℝ)*mu:= by
   have gj:(ceil (2*(k:ℝ)*mu):ℝ) < 2*(k:ℝ)*mu+1 :=
     ZJ (by positivity)
   have se:(L:ℝ) = (ceil (2*(k:ℝ)*mu):ℝ)+(B:ℝ):= by rw [gr]; push_cast; ring
   have tc:(k:ℝ) = 4*(B:ℝ):= by rw [pe]; push_cast; ring
   have te:(4:ℝ) ≤ (B:ℝ):= by exact_mod_cast fa
   nlinarith
 let g:Fin L → ℝ:= λ a ↦ if a.val < B then (1:ℝ)/((a.val+1:ℕ):ℝ) else 0
 have w1:∀ a, 0 ≤ g a:= by
   intro a; dsimp [g]; split_ifs <;> positivity
 have h8:∑        b:Fin L, (g b)^2 = S0:= by
   calc ∑ b:Fin L, (g b)^2
       = ∑ j ∈ rangeF L, if j < B then (1:ℝ)/((j+1:ℕ):ℝ)^2 else 0:= by
           rw [Qm (λ j ↦ (if j < B then (1:ℝ)/((j+1:ℕ):ℝ) else 0)^2) L]
           refine sum_congr rfl (λ j _ ↦ ?_)
           split_ifs <;> ring
     _ = ∑ j ∈ (rangeF L).filter (· < B), (1:ℝ)/((j+1:ℕ):ℝ)^2:= by rw [sum_filter]
     _ = S0:= by rw [bp]; congr 1; ext j; simp only [mem_filter, mem_rangeF]; omega
 have w0:∑     b:Fin L, g b = S1:= by
   calc ∑ b:Fin L, g b
       = ∑ j ∈ rangeF L, if j < B then (1:ℝ)/((j+1:ℕ):ℝ) else 0 :=
           Qm (λ j ↦ if j < B then (1:ℝ)/((j+1:ℕ):ℝ) else 0) L
     _ = ∑ j ∈ (rangeF L).filter (· < B), (1:ℝ)/((j+1:ℕ):ℝ):= by rw [sum_filter]
     _ = S1:= by rw [bn]; congr 1; ext j; simp only [mem_filter, mem_rangeF]; omega
 have bg:∑      b:Fin L, ((b.val+1:ℕ):ℝ)*(g b)^2 = S1:= by
   have h1:∀ b:Fin L, ((b.val+1:ℕ):ℝ)*(g b)^2 = g b:= by
     intro b; dsimp [g]; split_ifs
     · have b4:((b.val+1:ℕ):ℝ) ≠ 0:= by positivity
       field_simp
     · ring
   simp_rw [h1]
   exact w0
 have eh:S0 ≠ 0:= by linarith
 have i4:S1 = mu*S0:= by rw [r4, div_mul_cancel₀ _ eh]
 let c:(Fin k → Fin L) → ℝ:= λ a ↦
   if ∑ i:Fin k, ((a i).val+1) ≤ L then ∏ i:Fin k, g (a i) else 0
 refine ⟨am, b5, c, ?_, ?_, ?_, ?_⟩
 · intro a; dsimp [c]; split_ifs
   · exact QJ (λ i _ ↦ w1 (a i))
   · linarith
 · intro a h7
   dsimp [c]
   rw [Qk (not_le.mpr h7)]
 · let a0:Fin k → Fin L:= λ _ ↦ ⟨0, b5⟩
   have q4:c a0 = 1:= by
     dsimp [c, a0]
     have b3:∑ _i:Fin k, (0+1) = k:= by simp
     rw [b3, Qu (by omega)]
     refine Wl (λ i _ ↦ ?_)
     dsimp [g]; rw [Qu (by omega)]; norm_num
   have an:(c a0)^2 ≤ ∑ a:Fin k → Fin L, (c a)^2 :=
     Xc (f:= λ a ↦ (c a)^2) (λ a _ ↦ Qi _) (mem_univF a0)
   rw [q4] at an
   linarith
 · have gs:∑    a:Fin k → Fin L, (c a)^2 ≤ S0^k:= by
     calc ∑ a:Fin k → Fin L, (c a)^2
         ≤ ∑ a:Fin k → Fin L, ∏ i:Fin k, (g (a i))^2:= by
             refine Qf (λ a _ ↦ ?_)
             dsimp [c]; split_ifs
             · rw [prod_pow]
             · rw [zero_pow (by norm_num:2 ≠ 0)]
               exact QJ (λ i _ ↦ Qi _)
       _ = ∏ _i:Fin k, ∑ b:Fin L, (g b)^2:= by rw [prod_sumT]
       _ = S0^k:= by simp [h8]
   have eu:∀     m:Fin k,
       (1/2:ℝ)*S1^2*S0^(k-1) ≤
       ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (λ a ↦ a m = ⟨0, b5⟩),
         (∑ b:Fin L, c (update a m b))^2:= by
     intro m
     let Um:Finset (Fin k → Fin L) :=
       (univF:Finset (Fin k → Fin L)).filter (λ a ↦ a m = ⟨0, b5⟩)
     let Sm:Finset (Fin k):= univF.erase m
     have k2:Sm.card = k-1:= by simp [Sm]
     let W:(Fin k → Fin L) → ℝ:= λ a ↦ ∏ i ∈ Sm, (g (a i))^2
     have n5:∀ a, 0 ≤ W a:= λ a ↦ QJ (λ i _ ↦ Qi _)
     have ef:∑     a ∈ Um, W a = S0^(k-1):= by
       calc ∑ a ∈ Um, W a
           = ∏ _i ∈ Sm, ∑ b:Fin L, (g b)^2:= pi_sum_wt_factor b5 m (λ _ b ↦ (g b)^2)
         _ = S0^(k-1):= by simp [h8, k2]
     let Y:(Fin k → Fin L) → ℕ:= λ a ↦ ∑ i ∈ Sm, ((a i).val+1)
     have o0:∀    a ∈ Um, Y a ≤ L-B →
         (∑ b:Fin L, c (update a m b))^2 = S1^2*W a:= by
       intro a _ vb
       have k4:∀    b:Fin L, c (update a m b) =
           g b*∏ i ∈ Sm, g (a i):= by
         intro b
         by_cases hb:b.val < B
         · have ay:∑ i:Fin k, ((update a m b i).val+1) ≤ L:= by
             rw [← Finset.add_sum_erase _ _ (mem_univF m)]
             have d1:∑ i ∈ Sm, ((update a m b i).val+1) = Y a:= by
               refine sum_congr rfl (λ i hi ↦ ?_)
               have b4:i ≠ m:= (mem_eraseF.mp hi).1
               simp [QD b4]
             simp only [ZC]
             rw [d1]
             omega
           dsimp [c]
           rw [Qu ay, ← Zz _ _ (mem_univF m)]
           simp only [ZC]
           congr 1
           refine prod_congr rfl (λ i hi ↦ ?_)
           have b4:i ≠ m:= (mem_eraseF.mp hi).1
           simp [QD b4]
         · have ir:g b = 0:= by dsimp [g]; rw [Qk hb]
           rw [ir, zero_mul]
           dsimp [c]
           split_ifs with d5
           · rw [← Zz _ _ (mem_univF m)]
             simp [ZC, ir]
           · rfl
       simp_rw [k4]
       rw [← sum_mul, w0, mul_pow, ← prod_pow]
     have y8:S1^2*∑       a ∈ Um.filter (λ a ↦ Y a ≤ L-B), W a ≤
         ∑ a ∈ Um, (∑ b:Fin L, c (update a m b))^2:= by
       rw [mul_sum]
       calc ∑ a ∈ Um.filter (λ a ↦ Y a ≤ L-B), S1^2*W a
           = ∑ a ∈ Um.filter (λ a ↦ Y a ≤ L-B),
               (∑ b:Fin L, c (update a m b))^2:= by
             refine sum_congr rfl (λ a ha ↦ ?_)
             rw [mem_filter] at ha
             exact (o0 a ha.1 ha.2).symm
         _ ≤ ∑ a ∈ Um, (∑ b:Fin L, c (update a m b))^2 :=
             Qc                             (QK            _ _)
               (λ _ _ _ ↦ Qi _)
     have bf      (i : Fin k) (hi : i ∈ Sm) :
         ∑ a ∈ Um, (((a i).val+1:ℕ):ℝ)*W a = mu*S0^(k-1) := by
       let w (r : Fin k) (b : Fin L) := if r = i then ((b.val+1:ℕ):ℝ)*(g b)^2 else (g b)^2
       have split (a : Fin k → Fin L) : (((a i).val+1:ℕ):ℝ)*W a = ∏ r ∈ Sm, w r (a r) := by
         unfold W
         rw [← Zz Sm _ hi, ← Zz Sm (λ r ↦ w r (a r)) hi]
         have rest := prod_congr (s₁ := Sm.erase i) (s₂ := Sm.erase i) rfl
           (f := λ r ↦ w r (a r)) (g := λ r ↦ (g (a r))^2)
           (λ r hr ↦ by simp [w, (mem_eraseF.mp hr).1])
         rw [rest]; simp [w, mul_assoc]
       simp_rw [split]
       rw [pi_sum_wt_factor b5 m w, ← Zz Sm _ hi]
       have rest : (∏ r ∈ Sm.erase i, ∑ b, w r b) = S0^((Sm.erase i).card) := by
         rw [← prod_const]
         exact prod_congr rfl (λ r hr ↦ by simp [w, (mem_eraseF.mp hr).1, h8])
       rw [rest, Finset.card_erase_of_mem hi, k2]
       simp only [w, ↓reduceIte, bg, i4]
       rw [mul_assoc, ← pow_succ']
       congr 2
       omega
     have q3:∑   a ∈ Um.filter (λ a ↦ ¬ Y a ≤ L-B), W a ≤ (1/2:ℝ)*S0^(k-1):= by
       let bad := Um.filter (λ a ↦ ¬ Y a ≤ L-B)
       have n9 : 0 < (k:ℝ)*mu := mul_pos (by positivity) (by linarith)
       have bound : (2*(k:ℝ)*mu)*(∑ a ∈ bad, W a) ≤ (k:ℝ)*(mu*S0^(k-1)) := by
         rw [mul_sum]
         calc
           _ ≤ ∑ a ∈ bad, (Y a:ℝ)*W a := by
             apply Qf
             intro a ha
             have g4 : L-B < Y a := lt_of_not_ge (Qa.mp ha).2
             exact mulRight_le (t7.trans (by exact_mod_cast g4.le)) (n5 a)
           _ ≤ ∑ a ∈ Um, (Y a:ℝ)*W a := Qc
             (QK _ _) (λ a _ _ ↦ Qe (Qd _) (n5 a))
           _ = ∑ i ∈ Sm, ∑ a ∈ Um, (((a i).val+1:ℕ):ℝ)*W a := by simp only [Y, Nat.cast_sum, sum_mul]; rw [QW]
           _ = ((k-1:ℕ):ℝ)*(mu*S0^(k-1)) := by rw [sum_congr rfl bf, sum_const, k2, nsmul_eq_mul]
           _ ≤ _ := mulRight_le (by exact_mod_cast Wi k 1) (Qe (by linarith : 0 ≤ mu) (Q7 (by linarith : 0 ≤ S0) _))
       change (∑ a ∈ bad, W a) ≤ _
       apply le_of_mul_le_mul_left (a := 2*(k:ℝ)*mu) _ (by linarith only [n9])
       linarith only [bound]
     have e0:∑ a ∈ Um.filter (λ a ↦ Y a ≤ L-B), W a +
         ∑ a ∈ Um.filter (λ a ↦ ¬ Y a ≤ L-B), W a = S0^(k-1):= by
       rw [Finset.sum_filter_add_sum_filter_not, ef]
     have y3:(1/2:ℝ)*S0^(k-1) ≤
         ∑ a ∈ Um.filter (λ a ↦ Y a ≤ L-B), W a:= by linarith
     calc (1/2:ℝ)*S1^2*S0^(k-1)
         = S1^2*((1/2:ℝ)*S0^(k-1)):= by ring
       _ ≤ S1^2*∑ a ∈ Um.filter (λ a ↦ Y a ≤ L-B), W a :=
           mulLeft_le y3 (Qi S1)
       _ ≤ ∑ a ∈ Um, (∑ b:Fin L, c (update a m b))^2:= y8
   have az:(k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))      ≤
       ∑ m:Fin k,
         ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (λ a ↦ a m = ⟨0, b5⟩),
           (∑ b:Fin L, c (update a m b))^2:= by
     calc (k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))
         = ∑ _m:Fin k, ((1/2:ℝ)*S1^2*S0^(k-1)):= by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
       _ ≤ _:= Qf (λ m _ ↦ eu m)
   have bo:S0^k = S0*S0^(k-1):= by
     conv_lhs => rw [show k = (k-1)+1 by omega, pow_succ, mul_comm]
   have tt:M_target*(∑   a:Fin k → Fin L, (c a)^2) ≤ (max M_target 0)*S0^k:= by
     have ma:0 ≤ ∑ a:Fin k → Fin L, (c a)^2 :=
       sum_nonneg (λ a _ ↦ Qi _)
     calc M_target*(∑ a:Fin k → Fin L, (c a)^2)
         ≤ (max M_target 0)*(∑ a:Fin k → Fin L, (c a)^2) :=
           mulRight_le (le_max_left _ _) ma
       _ ≤ (max M_target 0)*S0^k :=
           mulLeft_le gs (le_max_right _ _)
   have cz:(max   M_target 0)*S0^k <
       (1/(L:ℝ))*((k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))):= by
     have gp:(0:ℝ) < (L:ℝ):= cast_posN.mpr b5
     rw [We, lt_div_iff₀' gp]
     have eg:0 < S0^(k-1):= pow_pos (by linarith) (k-1)
     have n9:(0:ℝ) < (k:ℝ):= cast_posN.mpr am
     have m8:0 < (k:ℝ)*mu*S0*S0^(k-1) :=
       mul_pos (mul_pos (mul_pos n9 (by linarith)) (by linarith)) eg
     have kh:(L:ℝ)*((max   M_target 0)*S0^k) <
         (k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)):= by
       calc (L:ℝ)*((max M_target 0)*S0^k)
           ≤ (4*(k:ℝ)*mu)*((max M_target 0)*S0^k) :=
             mulRight_le gq
               (Qe (le_max_right _ _) (Q7 (by linarith) k))
         _ = ((k:ℝ)*mu*S0*S0^(k-1))*(4*max M_target 0):= by rw [bo]; ring
         _ < ((k:ℝ)*mu*S0*S0^(k-1))*((1/2:ℝ)*S1) :=
             mul_lt_mul_of_pos_left (by linarith) m8
         _ = (k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)):= by rw [i4]; ring
     exact kh
   have ts:(1/(L:ℝ))*((k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)))   ≤
       (1/(L:ℝ))*∑ m:Fin k,
         ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (λ a ↦ a m = ⟨0, b5⟩),
           (∑ b:Fin L, c (update a m b))^2 :=
     mulLeft_le az (one_div_nonneg.mpr (Qd L))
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
 have large := Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop (8*max M_target 0+16)
 obtain ⟨B, fa, m1⟩ := ((Filter.eventually_ge_atTop (4:ℕ)).and large).exists
 have w9 : 8*max M_target 0+16 < ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ) := by
   simpa only [Nat.cast_add, Nat.cast_one] using m1
 let k:ℕ:= 4*B
 let L:ℕ:= ceil (2*(k:ℝ) *
   ((∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)) /
    (∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)^2)))+B
 obtain ⟨am, b5, c, hc⟩:= maynard_wts_from_params M_target B k L fa rfl w9 rfl
 exact ⟨k, L, am, b5, c, hc⟩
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
 simp only [Zr, mul_apply, sum_mul]
 refine sum_congr rfl (λ x hx ↦ ?_)
 rw [← (mem_divisorsAntidiagonal.mp hx).1, recip_mul]
 ring
def sqfreePhi (W:ℕ):ArithmeticFunction ℝ:= by
 classical
 exact ⟨λ n ↦ if Squarefree n ∧ n.Coprime W then ((n.totient:ℝ))⁻¹ else 0, by simp⟩
lemma sqfreePhi_mult (W:ℕ):(sqfreePhi W).IsMultiplicative:= by
 classical
 refine ⟨by simp [sqfreePhi], ?_⟩
 intro a b b0
 change (if Squarefree (a*b) ∧ (a*b).Coprime W
     then (↑(a*b).totient:ℝ)⁻¹ else 0) =
   (if Squarefree a ∧ a.Coprime W then (↑a.totient:ℝ)⁻¹ else 0) *
   (if Squarefree b ∧ b.Coprime W then (↑b.totient:ℝ)⁻¹ else 0)
 have hc:(Squarefree (a*b) ∧ (a*b).Coprime W) ↔
     (Squarefree a ∧ a.Coprime W) ∧ (Squarefree b ∧ b.Coprime W):= by
   rw [Nat.squarefree_mul b0, Xy]
   tauto
 rw [Nat.totient_mul b0, cast_mul, mul_inv]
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
 have fg:(ζ:ArithmeticFunction ℝ).pmul recip = recip:= zeta_pmul _
 have j7:(1:ArithmeticFunction ℝ).pmul recip = 1:= by
   ext n
   rw [Zr]
   by_cases hn:n = 1 <;> simp [hn, one_apply, recip]
 have ki:(μ:ArithmeticFunction ℝ).pmul recip*recip = 1:= by
   calc
     _ = (μ:ArithmeticFunction ℝ).pmul recip*(ζ:ArithmeticFunction ℝ).pmul recip:= by rw [fg]
     _ = 1:= by rw [← recip_pmul_convolution, coe_moebius_mul_coe_zeta, j7]
 rw [phiCorr, mul_right_comm, ki, one_mul]
lemma convolution_prime_pow_succ (f g:ArithmeticFunction ℝ) {p:ℕ}
   (hp:p.Prime) (k:ℕ)
   (dr:f 1 = 1) (hf:∀ j:ℕ, 2 ≤ j → f (p^j) = 0) :
   (f*g) (p^(k+1)) = g (p^(k+1))+f p*g (p^k):= by
 rw [mul_apply, Nat.sum_divisorsAntidiagonal (λ a b ↦ f a*g b), Nat.sum_divisors_prime_pow hp,
   Finset.sum_range_succ', Finset.sum_range_succ']
 simp only [pow_zero, dr, one_mul, Nat.div_one, zero_add]
 have a7:∑ j ∈ rangeF k, f (p^(j+1+1))*g (p^(k+1)/p^(j+1+1)) = 0:= by
   exact sum_eq_zero (λ j _ ↦ by rw [hf _ (by omega), zero_mul])
 rw [a7, zero_add, pow_one, pow_succ, Nat.mul_div_cancel _ hp.pos]
 ac_rfl
lemma phiCorr_prime_pow_succ (W:ℕ) {p:ℕ} (hp:p.Prime) (k:ℕ) :
   phiCorr W (p^(k+1)) =
     sqfreePhi W (p^(k+1))-recip p*sqfreePhi W (p^k):= by
 unfold phiCorr
 rw [convolution_prime_pow_succ _ _ hp k]
 · rw [Zr, intCoe_apply, moebius_apply_prime hp, Int.cast_neg, Int.cast_one]
   ring
 · rw [Zr]
   simp [recip]
 · intro j hj
   rw [Zr, intCoe_apply, moebius_apply_prime_pow hp (by omega), Qk (by omega),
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
 have ns:¬ Squarefree (p^k):= by
   rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
   exact λ h ↦ by omega
 simp [sqfreePhi, ns]
lemma phiCorr_prime (W:ℕ) {p:ℕ} (hp:p.Prime) :
   phiCorr W p =
     if p ∣ W then-(p:ℝ)⁻¹ else ((p:ℝ)*((p:ℝ)-1))⁻¹:= by
 have h:= phiCorr_prime_pow_succ W hp 0
 simp at h
 rw [h, sqfreePhi_one, mul_one, sqfreePhi_prime W hp]
 change (if p ∣ W then 0 else ((p:ℝ)-1)⁻¹)-(p:ℝ)⁻¹ = _
 by_cases hd:p ∣ W
 · simp [hd]
 · rw [Qk hd, Qk hd]
   have a3:(2:ℝ) ≤ p:= by exact_mod_cast hp.two_le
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
lemma tsum_prime_pow_of_vanish {f:ℕ → ℝ} {p:ℕ} (hf:∀ k, 3 ≤ k → f (p^k) = 0) :
   Summable (λ k:ℕ ↦ f (p^k)) ∧
   (∑' k:ℕ, f (p^k)) = f 1+f p+f (p^2):= by
 have a7:∀ k ∉ rangeF 3, f (p^k) = 0 :=
   λ k hk ↦ hf k (by simpa using hk)
 refine ⟨Xq a7, ?_⟩
 rw [XF a7]
 simp [Zy]
lemma phiCorr_local_mass (W:ℕ) {p:ℕ} (hp:p.Prime) :
   (∑' k:ℕ, phiCorr W (p^k)) =
     if p ∣ W then 1-(p:ℝ)⁻¹ else 1:= by
 rw [(tsum_prime_pow_of_vanish (λ _ hk ↦ phiCorr_prime_pow_ge_three W hp hk)).2,
   (phiCorr_mult W).1, phiCorr_prime W hp, phiCorr_prime_sq W hp]
 by_cases hd:p ∣ W <;> simp [hd, sub_eq_add_neg]
lemma summ_of_local_mass_bound {f:ℕ → ℝ} (pu:f 0 = 0) (dr:f 1 = 1)
   (hf:∀ n, 0 ≤ f n) (f0:∀ {m n}, m.Coprime n → f (m*n) = f m*f n)
   {b:ℕ → ℝ} (hb:∀ n, 0 ≤ b n) (qj:Summable b)
   (hs:∀ p:ℕ, p.Prime → Summable (λ k:ℕ ↦ f (p^k)))
   (d5:∀ p:ℕ, p.Prime → (∑' k:ℕ, f (p^k)) ≤ 1+b p) :
   Summable f:= by
 classical
 refine summable_of_sum_range_le hf (c:= Real.exp (∑' p, b p)) λ N ↦ ?_
 obtain ⟨nq, b3⟩:= EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
   dr (λ {m n} h ↦ f0 h) (λ {p} hp ↦ by simpa only [norm_eq_absR, Qh (hf _)] using hs p hp) N
 have a8 := nq.of_norm
 let S:= (rangeF N).erase 0
 let e:{n // n ∈ S} ↪ N.smoothNumbers :=
   ⟨λ   n ↦  ⟨n, Nat.mem_smoothNumbers_of_lt
     (pos_of_ne_zeroN (mem_eraseF.mp n.2).1)
     (mem_rangeF.mp (Zw n.2))⟩,
     λ _ _ h ↦ Subtype.ext (congrArg (λ z:N.smoothNumbers ↦ (z:ℕ)) h)⟩
 have hS:∑ n ∈ S, f n = ∑ n ∈ S.attach.map e, f n:= by
   rw [Finset.sum_map]
   exact (Finset.sum_attach S f).symm
 have he:∑ n ∈ rangeF N, f n = ∑ n ∈ S, f n:= by
   change _ = ∑ n ∈ (rangeF N).erase 0, f n
   by_cases hN:0 ∈ rangeF N
   · rw [← ZD _ f hN, pu, add_zero]
   · rw [erase_eq_of_notMem hN]
 rw [he, hS]
 calc
   ∑ n ∈ S.attach.map e, f n ≤ ∑' n:N.smoothNumbers, f n :=
     a8.sum_le_tsum _ (λ n _ ↦ hf n)
   _ = ∏ p ∈ N.primesBelow, ∑' k:ℕ, f (p^k):= b3.tsum_eq
   _ ≤ ∏ p ∈ N.primesBelow, Real.exp (b p):= by
     refine prod_le_prod (λ p _ ↦ tsum_nonneg (λ _ ↦ hf _)) (λ p hp ↦ ?_)
     exact (d5 p (Nat.prime_of_mem_primesBelow hp)).trans (by simpa [add_comm] using XS (b p))
   _ = Real.exp (∑ p ∈ N.primesBelow, b p):= by rw [Real.exp_sum]
   _ ≤ _:= XE.mpr (qj.sum_le_tsum _ λ p _ ↦ hb p)
def wtedCorr (W n:ℕ):ℝ :=
 |phiCorr W n| *(n:ℝ)^(1/4:ℝ)
lemma wtedCorr_nonneg (W n:ℕ):0 ≤ wtedCorr W n :=
 Qe (Qg _) (Qn (Qd n) _)
lemma wtedCorr_one (W:ℕ):wtedCorr W 1 = 1:= by simp [wtedCorr, (phiCorr_mult W).1]
lemma wtedCorr_mul (W:ℕ) {a b:ℕ} (h:a.Coprime b) :
   wtedCorr W (a*b) = wtedCorr W a*wtedCorr W b:= by
 rw [wtedCorr, wtedCorr, wtedCorr,
   (phiCorr_mult W).2 h, abs_mul, cast_mul,
   QV (Qd a) (Qd b)]
 ring
lemma wtedCorr_pow_ge_three (W:ℕ) {p k:ℕ} (hp:p.Prime) (hk:3 ≤ k) :
   wtedCorr W (p^k) = 0:= by
 simp [wtedCorr, phiCorr_prime_pow_ge_three W hp hk]
lemma wtedCorr_local_mass_le (hW:0 < W) {p:ℕ} (hp:p.Prime) :
   (∑' k:ℕ, wtedCorr W (p^k)) ≤
     1+max 4 (W:ℝ)*(p:ℝ)^(-3/2:ℝ):= by
 rw [(tsum_prime_pow_of_vanish (λ _ hk ↦ wtedCorr_pow_ge_three W hp hk)).2,
   wtedCorr_one]
 have ag:(2:ℝ) ≤ p:= by exact_mod_cast hp.two_le
 have e3:(0:ℝ) < p:= by linarith
 have v2:(1:ℝ) ≤ p:= by linarith
 have ha:(0:ℝ) < p-1:= by linarith
 have a5:(p:ℝ)^(1/4:ℝ) ≤ (p:ℝ)^(1/2:ℝ) :=
   Qb v2 (by norm_num)
 have u5:(((p^2:ℕ):ℝ))^(1/4:ℝ) = (p:ℝ)^(1/2:ℝ):= by
   rw [ZX, ← rpow_natCast, ← XD e3.le]
   norm_num
 have k9:0 ≤ (p:ℝ)^(-3/2:ℝ):= Qn e3.le _
 by_cases hd:p ∣ W
 · simp [wtedCorr, phiCorr_prime W hp, phiCorr_prime_sq W hp, Qu hd, abs_neg, Qq (ZP.mpr e3)]
   have cm:(p:ℝ) ≤ W:= by exact_mod_cast le_of_dvdN hW hd
   have he:(p:ℝ)⁻¹*(p:ℝ)^(1/2:ℝ) = (p:ℝ)*(p:ℝ)^(-3/2:ℝ):= by
     conv_lhs => rw [← Wo, ← Qp e3]
     rw [show (-1:ℝ)+1/2 = 1+-3/2 by norm_num, Qp e3, rpow_one]
   have h:= (mulLeft_le a5 (QR.mpr e3.le)).trans
     (he.trans_le (mulRight_le (cm.trans (le_max_right (4:ℝ) _)) k9))
   linarith
 · rw [show wtedCorr W p =
       ((p:ℝ)*((p:ℝ)-1))⁻¹*(p:ℝ)^(1/4:ℝ) by
     rw [wtedCorr, phiCorr_prime W hp, Qk hd,
       Qq (ZP.mpr (mul_pos e3 ha))]]
   rw [show wtedCorr W (p^2) =
       ((p:ℝ)*((p:ℝ)-1))⁻¹*(p:ℝ)^(1/2:ℝ) by
     rw [wtedCorr, phiCorr_prime_sq W hp, Qk hd, abs_neg,
       Qq (ZP.mpr (mul_pos e3 ha)), u5]]
   have c2:((p:ℝ)*((p:ℝ)-1))⁻¹ ≤ 2*((p:ℝ)^2)⁻¹:= by
     rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (mul_pos e3 ha) (sq_pos_of_pos e3)]
     nlinarith [Qe e3.le (show 0 ≤ (p:ℝ)-2 by linarith)]
   have he:((p:ℝ)^2)⁻¹*(p:ℝ)^(1/2:ℝ) = (p:ℝ)^(-3/2:ℝ):= by
     rw [← rpow_natCast, ← Q8 e3.le, ← Qp e3]
     norm_num
   have key:= mulRight_le c2 (Qn e3.le (1/2:ℝ))
   rw [mul_assoc, he] at key
   have b6:= mulLeft_le a5 (QR.mpr (Qe e3.le ha.le))
   have tn:= mulRight_le (le_max_left (4:ℝ) (W:ℝ)) k9
   linarith
lemma wtedCorr_summ (hW:0 < W) :
   Summable (wtedCorr W):= by
 apply summ_of_local_mass_bound (by simp [wtedCorr]) (wtedCorr_one W)
   (wtedCorr_nonneg W) (λ h ↦ wtedCorr_mul W h)
   (b:= λ p:ℕ ↦ max 4 (W:ℝ)*(p:ℝ)^(-3/2:ℝ))
 · exact λ n ↦ Qe (le_trans (by norm_num) (le_max_left _ _))
     (Qn (Qd n) _)
 · exact (X6.mpr (by norm_num)).mul_left _
 · exact λ _ hp ↦ (tsum_prime_pow_of_vanish
     (λ _ hk ↦ wtedCorr_pow_ge_three W hp hk)).1
 · exact λ _ hp ↦ wtedCorr_local_mass_le hW hp
lemma phiCorr_norm_moment (hW:0 < W) :
   Summable (λ n:ℕ ↦ |phiCorr W n| *(1+realLog n)):= by
 refine ((wtedCorr_summ hW).mul_left 5).of_nonneg_of_le
   (λ n ↦ Qe (Qg _) (by linarith [log_natCast_nonneg n])) ?_
 intro n
 by_cases hn:n = 0
 · subst n
   simp [wtedCorr]
 have n4:(1:ℝ) ≤ n:= by exact_mod_cast one_le_iff_ne_zeroN.mpr hn
 have hr:= Qb n4 (show (0:ℝ) ≤ 1/4 by norm_num)
 rw [Wh] at hr
 have hl:= Real.log_natCast_le_rpow_div n (show (0:ℝ) < 1/4 by norm_num)
 unfold wtedCorr
 rw [mul_left_comm]
 exact mulLeft_le (by linarith) (Qg _)
lemma phiCorr_norm_summ (hW:0 < W) :
   Summable (λ n:ℕ ↦ ‖phiCorr W n‖):= by
 refine (phiCorr_norm_moment hW).of_nonneg_of_le (λ n ↦ norm_nonneg _) (λ n ↦ ?_)
 rw [norm_eq_absR]
 conv_lhs => rw [← mul_one |phiCorr W n|]
 exact mulLeft_le (by linarith [log_natCast_nonneg n]) (Qg _)
lemma phi_prime_factor_product (hW:0 < W) :
   ∏ p ∈ W.primeFactors, (1-(p:ℝ)⁻¹) = (W.totient:ℝ)/W:= by
 have b2:(0:ℝ) < ∏ p ∈ W.primeFactors, (p:ℝ) :=
   ZF (λ p hp ↦ cast_posN.mpr (Nat.pos_of_mem_primeFactors hp))
 have o1:(W.totient:ℝ)*(∏ p ∈ W.primeFactors, (p:ℝ)) =
     W*∏ p ∈ W.primeFactors, ((p-1:ℕ):ℝ):= by
   rw [← cast_prod, ← cast_prod, ← cast_mul, ← cast_mul,
     Nat.totient_mul_prod_primeFactors]
 calc
   ∏ p ∈ W.primeFactors, (1-(p:ℝ)⁻¹) =
       ∏ p ∈ W.primeFactors, ((p-1:ℕ):ℝ)/(p:ℝ):= by
     refine prod_congr rfl (λ p hp ↦ ?_)
     rw [cast_subN (prime_of_mem_primeFactors hp).one_le, cast_one]
     have e3:(p:ℝ) ≠ 0:= Zp.mpr (prime_of_mem_primeFactors hp).ne_zero
     field_simp
   _ = (W.totient:ℝ)/W:= by
     rw [Finset.prod_div_distrib]
     exact (div_eq_div_iff b2.ne' (Zp.mpr hW.ne')).mpr (by linarith only [o1])
open Filter
open scoped Topology
lemma phiCorr_mass (hW:0 < W) :
   (∑' n:ℕ, phiCorr W n) = (W.totient:ℝ)/W:= by
 have ht:= (phiCorr_mult W).eulerProduct (phiCorr_norm_summ hW)
 have he:(λ N:ℕ ↦ ∏ p ∈ N.primesBelow, ∑' k:ℕ, phiCorr W (p^k))
     =ᶠ[atTop] (λ _ ↦ (W.totient:ℝ)/W):= by
   filter_upwards [eventually_gt_atTop W] with N hN
   rw [← phi_prime_factor_product hW]
   have a8:W.primeFactors ⊆ N.primesBelow:= by
     intro p hp
     obtain ⟨n3, hd, _⟩:= mem_primeFactors.mp hp
     exact Nat.mem_primesBelow.mpr ⟨(le_of_dvdN hW hd).trans_lt hN, n3⟩
   calc
     ∏ p ∈ N.primesBelow, ∑' k:ℕ, phiCorr W (p^k) =
         ∏ p ∈ W.primeFactors, ∑' k:ℕ, phiCorr W (p^k):= by
       symm
       refine Finset.prod_subset a8 (λ p hp cm ↦ ?_)
       have n3:= Nat.prime_of_mem_primesBelow hp
       rw [phiCorr_local_mass W n3,
         Qk (λ hd ↦ cm (mem_primeFactors.mpr ⟨n3, hd, hW.ne'⟩))]
     _ = _:= prod_congr rfl (λ p hp ↦ by
       obtain ⟨n3, hd, _⟩:= mem_primeFactors.mp hp
       rw [phiCorr_local_mass W n3, Qu hd])
 exact tendsto_nhds_unique ht (QY.congr' he.symm)
lemma harm_recip (N:ℕ) :
   ∑ n ∈ IocF 0 N, recip n = (harmonic N:ℝ):= by
 rw [harmonic_eq_sum_Icc]
 simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
 rfl
lemma harm_div_log_error (hx:1 ≤ x) {n:ℕ} (hn:0 < n) :
   |(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)-realLog x| ≤ 1+realLog n:= by
 have d0:(0:ℝ) < n:= cast_posN.mpr hn
 by_cases h:1 ≤ x/(n:ℝ)
 · have d8:= log_le_harmonic_floor (x/(n:ℝ)) (by positivity)
   have g5:= harmonic_floor_le_one_add_log (x/(n:ℝ)) h
   rw [Real.log_div (show x ≠ 0 by positivity) d0.ne'] at d8 g5
   rw [QS]
   constructor <;> linarith [log_natCast_nonneg n]
 · have c8:x/(n:ℝ) < 1:= lt_of_not_ge h
   have e1:⌊x/(n:ℝ)⌋₊ = 0:= ZV.mpr c8
   have d5:x ≤ (n:ℝ):= by
     have:= (div_lt_iff₀ d0).mp c8
     linarith
   simp [e1, Rat.cast_zero, abs_neg]
   rw [Qh (log_nonnegR hx)]
   linarith [Qw (by positivity:0 < x) d5]
lemma sum_inv_phi_asymp (hW:0 < W) :
   ∃ C:ℝ, ∀ x:ℝ, 1 ≤ x →
     |(∑ d ∈ IocF 0 ⌊x⌋₊, sqfreePhi W d) -
       (W.totient:ℝ)/W*realLog x| ≤ C:= by
 let g:= phiCorr W
 have hg:= phiCorr_norm_moment hW
 refine ⟨∑' n:ℕ, |g n| *(1+realLog n), λ x hx ↦ ?_⟩
 let F:ℕ → ℝ:= λ n ↦ g n*(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)
 have hz:∀ n ∉ IocF 0 ⌊x⌋₊, F n = 0:= by
   intro n hn
   by_cases v3:n = 0
   · simp [F, g, v3]
   · have h7:⌊x⌋₊ < n:= by
       have:= pos_of_ne_zeroN v3
       simp only [memIocF] at hn
       omega
     have g4:= (X8 (by positivity:0 ≤ x)).mp h7
     have c8:x/(n:ℝ) < 1:= by
       rw [div_lt_iff₀ (cast_posN.mpr (pos_of_ne_zeroN v3)), one_mul]
       exact g4
     simp [F, ZV.mpr c8]
 have he:(∑ d ∈ IocF 0 ⌊x⌋₊, sqfreePhi W d) = ∑' n, F n:= by
   rw [XF hz, ← phiCorr_convolution W, sum_Ioc_mul_eq_sum_sum]
   refine sum_congr rfl (λ n _ ↦ ?_)
   change _ = g n*(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)
   rw [harm_recip, Nat.floor_div_natCast]
 have b3:= (phiCorr_norm_summ hW).of_norm.mul_right (realLog x)
 rw [he, ← phiCorr_mass hW, ← tsum_mul_right]
 rw [← (Xq hz).tsum_sub b3]
 have c9:∀ n:ℕ,
     ‖F n-g n*realLog x‖ ≤ |g n| *(1+realLog n):= by
   intro n
   rw [norm_eq_absR]
   rw [← mul_sub, abs_mul]
   by_cases hn:n = 0
   · simp [g, hn]
   exact mulLeft_le (harm_div_log_error hx (pos_of_ne_zeroN hn)) (Qg _)
 have hn:= hg.of_nonneg_of_le (λ n ↦ norm_nonneg _) c9
 rw [← norm_eq_absR]
 exact (X4 hn).trans (hn.tsum_le_tsum c9 hg)
lemma cast_div_lower_bound (hd:0 < d) (qd:d ≤ N) :
   (N:ℝ)/(d:ℝ) ≤ 2*((N/d:ℕ):ℝ):= by
 have r7:(0:ℝ) < d:= cast_posN.mpr hd
 rw [div_le_iff₀ r7]
 have hq:1 ≤ N/d:= (le_div_iff_mul_leN hd).mpr (by simpa using qd)
 have g7:d ≤ N/d*d:= by simpa using XK d hq
 have h6:= mod_ltN N hd
 have r5:= div_add_modN N d
 have d5:N ≤ 2*(N/d*d):= by
   rw [mul_comm d (N/d)] at r5
   omega
 exact_mod_cast (show N ≤ 2*(N/d)*d by rwa [mul_assoc])
lemma sum_prime_log_over_prime_le (N:ℕ) (hN:0 < N) :
   ∑ p ∈ (IocF 0 N).filter Nat.Prime, realLog p/(p:ℝ) ≤ 2*realLog N:= by
 classical
 have he:∑ d ∈ IocF 0 N, vonMangoldt d*((N/d:ℕ):ℝ) =
     ∑ n ∈ IocF 0 N, realLog n:= by
   rw [← sum_Ioc_mul_zeta_eq_sum, vonMangoldt_mul_zeta]
   rfl
 have sc:(0:ℝ) < N:= cast_posN.mpr hN
 apply le_of_mul_le_mul_left (a:= (N:ℝ)) _ sc
 rw [mul_sum]
 calc
   ∑ p ∈ (IocF 0 N).filter Nat.Prime, (N:ℝ)*(realLog p/(p:ℝ)) ≤
       ∑ d ∈ IocF 0 N, 2*(vonMangoldt d*((N/d:ℕ):ℝ)):= by
     refine (Qf (λ p hp ↦ ?_)).trans
       (Qc                             (QK            _ _) (λ   d _ _ ↦
         Qe (by norm_num) (Qe vonMangoldt_nonneg (Qd _))))
     obtain ⟨aa, a1⟩:= Qa.mp hp
     rw [← mul_div_assoc, mul_comm (N:ℝ), mul_div_assoc, ← vonMangoldt_apply_prime a1]
     have h:= mulLeft_le
       (cast_div_lower_bound a1.pos (memIocF.mp aa).2) (vonMangoldt_nonneg (n:= p))
     simpa only [mul_left_comm (vonMangoldt p) 2] using h
   _ = 2*∑ n ∈ IocF 0 N, realLog n:= by rw [← mul_sum, he]
   _ ≤ (N:ℝ)*(2*realLog N):= by
     have h:= Qf (s:= IocF 0 N) (g:= λ _ ↦ realLog N)
       (λ   n hn ↦  Qw         (cast_posN.mpr (memIocF.mp hn).1)
         (QH.mpr (memIocF.mp hn).2))
     simp [sum_const, Nat.card_Ioc, nsmul_eq_mul] at h
     linarith
lemma powerset_wted_sum {ι:Type*} [DecidableEq ι] (S:Finset ι)
   (w L:ι → ℝ) (hw:∀ i ∈ S, 0 ≤ w i) :
   ∑ t ∈ S.powerset, (∏ i ∈ t, w i)*(∑ i ∈ t, L i) =
     (∏ i ∈ S, (1+w i))*∑ i ∈ S, w i*L i/(1+w i):= by
 induction S using Finset.induction_on with
 | empty => simp
 | insert a S ha ih =>
   rw [Finset.sum_powerset_insert ha, prod_insert ha, Xo ha]
   have kj:∀   t ∈ S.powerset,
       (∏ i ∈ insert a t, w i)*(∑ i ∈ insert a t, L i) =
         w a*((∏ i ∈ t, w i)*(∑ i ∈ t, L i))+w a*L a*(∏ i ∈ t, w i):= by
     intro t ht
     have hat:a ∉ t:= λ h ↦ ha (mem_powerset.mp ht h)
     rw [prod_insert hat, Xo hat]
     ring
   rw [sum_congr rfl kj, sum_add_distrib, ← mul_sum, ← mul_sum,
     ih (λ i hi ↦ hw i (mem_insert_of_memF hi)), ← Xt]
   have hn:1+w a ≠ 0:= by linarith [hw a (mem_insert_selfF a S)]
   have j0:(1+w a)*(w a*L a/(1+w a)) = w a*L a:= by field_simp
   conv_rhs =>
     rw [mul_comm (1+w a) (∏ i ∈ S, (1+w i)), mul_assoc, mul_add, j0]
   ring
lemma sqfreePhi_prod_primes {s:Finset ℕ} (a1:∀ p ∈ s, p.Prime) (hW:∀ p ∈ s, ¬ p ∣ W) :
   sqfreePhi W (∏ p ∈ s, p) = ∏ p ∈ s, ((p:ℝ)-1)⁻¹:= by
 rw [(sqfreePhi_mult W).map_prod_of_prime s a1]
 exact prod_congr rfl (λ p hp ↦ by rw [sqfreePhi_prime W (a1 p hp), Qk (hW p hp)])
lemma sum_small_products_le (hp:∀ p ∈ T, p.Prime) (hc:∀ p ∈ T, ¬ p ∣ W) {x:ℝ} :
   ∑ s ∈ T.powerset.filter (λ s:Finset ℕ ↦ (∏ p ∈ s, (p:ℝ)) ≤ x),
       ∏ p ∈ s, ((p:ℝ)-1)⁻¹ ≤
     ∑ d ∈ IocF 0 ⌊x⌋₊, sqfreePhi W d:= by
 classical
 let S:= T.powerset.filter (λ s:Finset ℕ ↦ (∏ p ∈ s, (p:ℝ)) ≤ x)
 let g:Finset ℕ → ℕ:= λ s ↦ ∏ p ∈ s, p
 have a1:∀ s ∈ S, ∀ p ∈ s, p.Prime :=
   λ s hs p k8 ↦ hp p (mem_powerset.mp (Qa.mp hs).1 k8)
 have hg:Set.InjOn g S:= by
   intro s hs t ht he
   simpa only [g, primeFactors_prod (a1 s hs), primeFactors_prod (a1 t ht)]
     using congrArg Nat.primeFactors he
 have a8:S.image g ⊆ IocF 0 ⌊x⌋₊:= by
   intro a ha
   rcases mem_imageF.mp ha with ⟨s, hs, rfl⟩
   refine memIocF.mpr ⟨ZF (λ p hp ↦ (a1 s hs p hp).pos), ZU ?_⟩
   rw [show g s = ∏ p ∈ s, p from rfl, cast_prod]
   exact (Qa.mp hs).2
 calc
   _ = ∑ s ∈ S, sqfreePhi W (g s):= by
     refine sum_congr rfl (λ s hs ↦ ?_)
     exact (sqfreePhi_prod_primes (a1 s hs) (λ p hp ↦
       hc p (mem_powerset.mp (Qa.mp hs).1 hp))).symm
   _ = ∑ a ∈ S.image g, sqfreePhi W a:= (Zk hg).symm
   _ ≤ _:= Qc a8 (λ n _ _ ↦ by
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
 have hp:∀ p ∈ T, p.Prime:= λ p hp ↦ (Qa.mp hp).2.1
 have hc:∀ p ∈ T, ¬ p ∣ W:= λ p hp ↦ (Qa.mp hp).2.2
 have hw:∀ p ∈ T, 0 ≤ w p:= by
   intro p h
   have h':(2:ℝ) ≤ p:= by exact_mod_cast (hp p h).two_le
   exact QR.mpr (by linarith)
 have hA:0 ≤ A:= QJ (λ p h ↦ by linarith [hw p h])
 have md:∑ s ∈ T.powerset, weight s = A:= (Xt T).symm
 have hm:∑ s ∈ T.powerset, weight s*realLog (value s) =
     A*∑ p ∈ T, realLog p/(p:ℝ):= by
   calc
     _ = ∑ s ∈ T.powerset, weight s*(∑ p ∈ s, realLog p):= by
       refine sum_congr rfl (λ s hs ↦ ?_)
       rw [Real.log_prod (λ p h ↦ Zp.mpr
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
 have a9:0 < realLog R:= log_posR (by linarith)
 have v1:∑        p ∈ T, realLog p/(p:ℝ) ≤ 2*realLog R:= by
   have ja:1 ≤ ⌊R⌋₊:= ZU (by norm_num; linarith)
   have hs:T ⊆ (IocF 0 ⌊R⌋₊).filter Nat.Prime :=
     λ p h ↦ Qa.mpr ⟨Z9 p h, hp p h⟩
   exact (Qc hs (λ p _ _ ↦
     Qy (log_natCast_nonneg p) (Qd _))).trans
     ((sum_prime_log_over_prime_le ⌊R⌋₊ ja).trans (mulLeft_le
       (Qw (cast_posN.mpr ja) (Q5 (by linarith))) (by norm_num)))
 let bad:= T.powerset.filter (λ s ↦ ¬ value s ≤ R^4)
 have q3:∑   s ∈ bad, weight s ≤ A/2:= by
   have hh:(4*realLog R)*∑ s ∈ bad, weight s ≤ A*(2*realLog R):= by
     rw [mul_sum]
     calc
       _ ≤ ∑ s ∈ bad, weight s*realLog (value s):= by
         refine Qf (λ s hs ↦ ?_)
         obtain ⟨hS, g4⟩:= Qa.mp hs
         have kb:= lt_of_not_ge g4
         have a5:0 < R^(4:ℕ):= by positivity
         have d5:= Qw a5 kb.le
         rw [log_powR] at d5
         rw [mul_comm (4*realLog R)]
         exact mulLeft_le d5
           (QJ (λ p hp ↦ hw p (mem_powerset.mp hS hp)))
       _ ≤ ∑ s ∈ T.powerset, weight s*realLog (value s):= by
         refine Qc (QK _ _) (λ s hs _ ↦ ?_)
         have ig:= mem_powerset.mp hs
         refine Qe (QJ (λ p hp ↦ hw p (ig hp))) (log_nonnegR ?_)
         exact Wm (λ p h ↦ by exact_mod_cast (hp p (ig h)).one_le)
       _ ≤ _:= hm.trans_le (mulLeft_le v1 hA)
   apply le_of_mul_le_mul_left (a:= 4*realLog R) _ (by positivity)
   calc _ ≤ _:= hh
        _ = _:= by ring
 have e0:(∑ s ∈ T.powerset.filter (λ s ↦ value s ≤ R^4), weight s) +
     (∑ s ∈ bad, weight s) = A:= by
   rw [show bad = T.powerset.filter (λ s ↦ ¬ value s ≤ R^4) from rfl,
     Finset.sum_filter_add_sum_filter_not, md]
 have a5:(1:ℝ) ≤ R^(4:ℕ):= one_le_pow₀ (by linarith)
 have b6:= sum_small_products_le (W:= W) (x:= R^4) hp hc
 have i7:= (QS.mp (hC (R^(4:ℕ)) a5)).2
 rw [log_powR] at i7
 linarith only [q3, e0, b6, i7]
lemma abs_prod_sub_prod_le {ι:Type*} (s:Finset ι) (f g:ι → ℝ) :
   |(∏ i ∈ s, f i)-∏ i ∈ s, g i| ≤
     (∏ i ∈ s, (|g i|+|f i-g i|))-∏ i ∈ s, |g i|:= by
 classical
 induction s using Finset.induction with
 | empty => simp
 | insert a s ha ih =>
   rw [prod_insert ha, prod_insert ha, prod_insert ha, prod_insert ha]
   let D:= (∏ i ∈ s, (|g i|+|f i-g i|))-∏ i ∈ s, |g i|
   have i2:|f a| ≤ |g a|+|f a-g a|:= by
     have h:= abs_add_le (g a) (f a-g a)
     rwa [show g a+(f a-g a) = f a by ring] at h
   have gk:f a*(∏ i ∈ s, f i)-g a*(∏ i ∈ s, g i) =
       f a*((∏ i ∈ s, f i)-∏ i ∈ s, g i)+(f a-g a)*(∏ i ∈ s, g i):= by ring
   rw [gk]
   calc
     _ ≤ |f a*((∏ i ∈ s, f i)-∏ i ∈ s, g i)| +
         |(f a-g a)*(∏ i ∈ s, g i)|:= abs_add_le _ _
     _ ≤ (|g a|+|f a-g a|)*D+|f a-g a| *(∏ i ∈ s, |g i|):= by
       rw [abs_mul, abs_mul, Finset.abs_prod]
       exact add_le_add (mul_le_mul i2 ih (Qg _) (Zl (Qg _) (Qg _))) Q2
     _ = _:= by unfold D; ring
lemma prod_add_sub_prod_le {ι:Type*} (s:Finset ι) (b δ:ι → ℝ)
   (hb:∀ i ∈ s, 1 ≤ b i) (hδ:∀ i ∈ s, 0 ≤ δ i) :
   (∏ i ∈ s, (b i+δ i))-∏ i ∈ s, b i ≤
     (∏ i ∈ s, b i)*(Real.exp (∑ i ∈ s, δ i)-1):= by
 apply sub_le_iff_le_add.mpr
 rw [mul_sub, mul_one, sub_add_cancel, Real.exp_sum, ← prod_mul_distrib]
 refine prod_le_prod (λ i hi ↦ by linarith [hb i hi, hδ i hi]) (λ i hi ↦ ?_)
 calc
   b i+δ i ≤ b i*(1+δ i):= by nlinarith [Qe (QB.mpr (hb i hi)) (hδ i hi)]
   _ ≤ _:= mulLeft_le
     (by simpa [add_comm] using XS (δ i)) (by linarith [hb i hi])
lemma abs_sum_kernel_difference_le {α:ι → Type*} [∀ i, Fintype (α i)] (f g:∀ i, α i → ℝ)
   (w:(∀ i, α i) → ℝ) (C:ℝ) (ez:0 ≤ C) (hC:∀ a, |w a| ≤ C)
   (b δ:ι → ℝ) (hb:∀ i, b i = ∑ a:α i, |g i a|)
   (hδ:∀ i, δ i = ∑ a:α i, |f i a-g i a|) (g1:∀ i, 1 ≤ b i) :
   |(∑ a:∀ i, α i, w a*∏ i, f i (a i)) -
     ∑ a:∀ i, α i, w a*∏ i, g i (a i)| ≤
     C*(∏ i, b i)*(Real.exp (∑ i, δ i)-1):= by
 classical
 let u:(∀ i, α i) → ℝ:= λ a ↦
   (∏ i, (|g i (a i)|+|f i (a i)-g i (a i)|))-∏ i, |g i (a i)|
 have hu:∀ a, |(∏ i, f i (a i))-∏ i, g i (a i)| ≤ u a :=
   λ a ↦ abs_prod_sub_prod_le univF (λ i ↦ f i (a i)) (λ i ↦ g i (a i))
 have d3:∑ a:∀ i, α i, u a ≤ (∏ i, b i)*(Real.exp (∑ i, δ i)-1):= by
   simp only [u, sum_sub_distrib]
   rw [← prod_sumT (λ i (a:α i) ↦ |g i a|+|f i a-g i a|),
     ← prod_sumT (λ i (a:α i) ↦ |g i a|)]
   simp only [sum_add_distrib, ← hb, ← hδ]
   exact prod_add_sub_prod_le _ _ _ (λ i _ ↦ g1 i)
     (λ i _ ↦ hδ i ▸ sum_nonneg (λ _ _ ↦ Qg _))
 rw [← sum_sub_distrib]
 calc
   _ ≤ ∑ a:∀ i, α i, |w a*(∏ i, f i (a i))-w a*(∏ i, g i (a i))| :=
     Zc _ _
   _ ≤ ∑ a:∀ i, α i, C*u a:= by
     refine Qf (λ a _ ↦ ?_)
     rw [← mul_sub, abs_mul]
     exact mul_le_mul (hC a) (hu a) (Qg _) ez
   _ ≤ _:= by rw [← mul_sum, mul_assoc]; exact mulLeft_le d3 ez
lemma inv_square_tail_le (D n:ℕ) (hD:0 < D) :
   ∑ j ∈ rangeF n, ((D+j+1:ℕ):ℝ)⁻¹^2 ≤ (D:ℝ)⁻¹:= by
 have ba:∑      j ∈ rangeF n, ((D+j+1:ℕ):ℝ)⁻¹^2 ≤
     (D:ℝ)⁻¹-((D+n:ℕ):ℝ)⁻¹:= by
   induction n with
   | zero => simp
   | succ n ih =>
     rw [Zy]
     have ha:(0:ℝ) < ((D+n:ℕ):ℝ):= by positivity
     have hb:(0:ℝ) < ((D+n+1:ℕ):ℝ):= by positivity
     have he:((D+n:ℕ):ℝ)⁻¹-((D+n+1:ℕ):ℝ)⁻¹ =
         ((D+n:ℕ):ℝ)⁻¹*((D+n+1:ℕ):ℝ)⁻¹:= by
       field_simp
       push_cast
       ring
     have n7 :=
       inv_anti₀ ha (QH.mpr (le_succN _))
     have s4:= mulRight_le n7 (QR.mpr hb.le)
     rw [← he, ← sq] at s4
     rw [show D+(n+1) = D+n+1 by omega]
     exact (add_le_add ih s4).trans_eq (by ring)
 exact ba.trans (sub_le_self _ (QR.mpr (Qd _)))
def sieveMask {ι:Type*} [DecidableEq ι] (m:Option ι) (a:Finset ι):Finset ι :=
 m.elim a (λ i ↦ a.erase i)
lemma sieveMask_subset {ι:Type*} [DecidableEq ι] (m:Option ι) (a:Finset ι) :
   sieveMask m a ⊆ a:= by
 cases m with
 | none => exact Finset.Subset.rfl
 | some i => exact Finset.erase_subset _ _
def sieveKernel {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι) (ab:Finset ι × Finset ι):ℝ :=
 if ab.1.card ≤ 1 ∧ ab.2.card ≤ 1 then
   let a:= sieveMask m ab.1
   let b:= sieveMask m ab.2
   let q:= m.elim p (λ _ ↦ p-1)
   ((p-1)⁻¹)^(ab.1.card+ab.2.card) *
     (1+(p^2*(a ∩ b).card-p*(a.card+b.card:ℕ))/q)
 else 0
def sieveDiagonal {ι:Type*} [DecidableEq ι] (w:ℝ) (m:Option ι) (ab:Finset ι × Finset ι):ℝ :=
 if sieveMask m ab.1 = sieveMask m ab.2 then
   w^(ab.1.card+ab.2.card-(sieveMask m ab.1).card)
 else 0
lemma sieveKernel_sub_diagonal_le {ι:Type*} [DecidableEq ι] {p:ℝ} (hp:3 ≤ p) (m:Option ι) (ab:Finset ι × Finset ι) :
   |sieveKernel p m ab-sieveDiagonal ((p-1)⁻¹) m ab| ≤
     2*(((p-1)⁻¹)^(2:ℕ)):= by
 obtain ⟨a, b⟩:= ab
 let w:= (p-1)⁻¹
 let a':= sieveMask m a
 let b':= sieveMask m b
 let q:= m.elim p (λ _ ↦ p-1)
 have hq:0 < q:= by cases m <;> dsimp [q] <;> linarith
 have r1:0 < w:= ZP.mpr (by linarith)
 have ic:w ≤ 1:= inv_le_one_of_one_le₀ (by linarith)
 have ha:a'.card ≤ a.card:= card_le_cardF (sieveMask_subset _ _)
 have hb:b'.card ≤ b.card:= card_le_cardF (sieveMask_subset _ _)
 have ut:(a' ∩ b').card ≤ a'.card:= card_le_cardF Xz
 have us:(a' ∩ b').card ≤ b'.card:= card_le_cardF Xv
 have g0:0 ≤ w^2:= Qi w
 change |(if a.card ≤ 1 ∧ b.card ≤ 1 then
     w^(a.card+b.card) *
       (1+(p^2*(a' ∩ b').card-p*(a'.card+b'.card:ℕ))/q)
     else 0) -
   (if a' = b' then w^(a.card+b.card-a'.card) else 0)| ≤ 2*w^2
 by_cases k3:a.card ≤ 1 ∧ b.card ≤ 1
 · rw [Qu     k3]
   obtain a7 | j7 | x5:a'.card+b'.card = 0 ∨ a'.card+b'.card = 1 ∨
       a'.card+b'.card = 2:= by omega
   · have iv:a'.card = 0:= by omega
     have m2:b'.card = 0:= by omega
     have he:a' = b':= (Wb.mp iv).trans (Wb.mp m2).symm
     have hi:(a' ∩ b').card = 0:= by omega
     rw [a7, hi, Qu he, iv]
     simp
     linarith only [g0]
   · have hi:(a' ∩ b').card = 0:= by omega
     have he:a' ≠ b':= by intro he; rw [he] at j7; omega
     simp [j7, hi, Qk he, abs_mul, Qq (pow_pos r1 _)]
     have e7:|1+-p/q|    ≤ w:= by
       cases m with
       | none => dsimp [q]; rw [neg_div, div_self (by linarith), add_neg_cancel, ZR]; exact r1.le
       | some i =>
         change |1+-p/(p-1)| ≤ (p-1)⁻¹
         have d1:1+-p/(p-1) =-(p-1)⁻¹:= by
           field_simp [show p-1 ≠ 0 by linarith]
           ring
         rw [d1, abs_neg, Qq r1]
     have k1:2 ≤ a.card+b.card+1:= by omega
     calc
       _ ≤ w^(a.card+b.card)*w:= mulLeft_le e7 (by positivity)
       _ = w^(a.card+b.card+1):= (pow_succ _ _).symm
       _ ≤ w^2:= XH r1.le ic k1
       _ ≤ _:= by linarith
   · have qs:a'.card  = 1:= by omega
     have g1:b'.card = 1:= by omega
     have b0:a.card+b.card = 2:= by omega
     rw [x5, b0, qs]
     norm_num only [Nat.reduceSubDiff, pow_one, Nat.cast_ofNat]
     by_cases he:a' = b'
     · have hi:(a' ∩ b').card = 1:= by rw [he, Finset.inter_self, g1]
       rw [Qu he, hi, cast_one, mul_one]
       have ng:w^2*(p-1) = w:= by
         unfold w
         field_simp [show p-1 ≠ 0 by linarith]
       have d1:w^2*(1+(p^2-p*2)/q)-w =
           w^2*(1+(p^2-p*2)/q-(p-1)):= by
         rw [mul_sub, ng]
       rw [d1, abs_mul, Qh g0]
       have e7 : |1+(p^2-p*2)/q-(p-1)| ≤ 1 := by
         have a3 : 0 < p-1 := by linarith
         cases m <;> dsimp [q] <;> rw [QS] <;> constructor <;>
           field_simp [show 0 < p by linarith, a3] <;> nlinarith
       exact (mulLeft_le e7 g0).trans (by linarith)
     · have hi:(a' ∩ b').card = 0:= by
         by_contra h
         exact he ((Zf Xz (by omega :
           a'.card ≤ (a' ∩ b').card)).symm.trans
           (Zf                             Xv                        (by omega :
             b'.card ≤ (a' ∩ b').card)))
       rw [Qk he, hi, cast_zero, mul_zero, zero_sub, sub_zero, abs_mul, Qh g0]
       have u9:1 ≤ p/q ∧ p/q ≤ 3/2:= by
         have d8:q ≤ p:= by cases m <;> dsimp [q] <;> linarith
         have g5:p ≤ 3/2*q:= by cases m <;> dsimp [q] <;> linarith
         exact ⟨(le_div_iff₀ hq).mpr (by simpa using d8), (div_le_iff₀ hq).mpr g5⟩
       have e7:|1+-(p*2)/q| ≤ 2:= by
         rw [neg_div, mul_comm p (2:ℝ), mul_div_assoc, QS]
         constructor <;> linarith [u9.1, u9.2]
       simpa only [mul_comm (w^2)] using mulLeft_le e7 g0
 · rw [Qk k3]
   by_cases he:a' = b'
   · have k1:2 ≤ a.card+b.card-a'.card:= by
       rw [← he] at hb
       omega
     rw [Qu he, zero_sub, abs_neg, Qq (pow_pos r1 _)]
     exact (XH r1.le ic k1).trans (by linarith)
   · rw [Qk he, sub_zero, ZR]
     positivity
lemma sieveDiagonal_nonneg {ι:Type*} [DecidableEq ι] {w:ℝ} (hw:0 ≤ w)
   (m:Option ι) (ab:Finset ι × Finset ι):0 ≤ sieveDiagonal w m ab:= by
 unfold sieveDiagonal
 split
 · exact Q7 hw _
 · exact Q2
lemma sum_pow_card_finset (w:ℝ) :
   (∑ a:Finset ι, w^a.card) = (1+w)^Fintype.card ι:= by
 calc
   _ = ∑ a ∈ (univF:Finset ι).powerset, ∏ _i ∈ a, w:= by simp only [XN, prod_const]
   _ = ∏ _i:ι, (1+w):= (Xt _).symm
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
   · rw [h, XZ (Finset.notMem_erase _ _)]
lemma sieveDiagonal_inner (w:ℝ) (m:Option ι) (a:Finset ι) :
   (∑ b:Finset ι, sieveDiagonal w m (a, b)) =
     w^a.card*m.elim 1 (λ _ ↦ 1+w):= by
 classical
 cases m with
 | none =>
   simp [Option.elim_none]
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
   have b4:a₀ ≠ a₁:= λ he ↦ h₀ (he.symm ▸ h₁)
   have pv:a₀.erase i = a₀:= erase_eq_of_notMem h₀
   have p7:a₁.erase i = a₀:= XZ h₀
   have c6:a₁.card = a₀.card+1:= Finset.card_insert_of_notMem h₀
   rw [← sum_subset (s₁:= {a₀, a₁}) (s₂:= univF) (subset_univ _)]
   · rw [Xo (by simpa using b4), XM]
     change (if a₀ = a₀.erase i then w^(a.card+a₀.card-a₀.card) else 0) +
       (if a₀ = a₁.erase i then w^(a.card+a₁.card-a₀.card) else 0) =
       w^a.card*(1+w)
     rw [Qu pv.symm, Qu p7.symm, c6,
       show a.card+(a₀.card+1)-a₀.card = a.card+1 by omega,
       add_sub_cancelN, pow_succ, mul_add, mul_one]
   · intro b _ hb
     apply Qk
     intro h
     have he:b.erase i = a.erase i:= h.symm
     exact hb (by simpa [a₀, a₁] using (erased_eq_iff i a b).mp he)
lemma sieveDiagonal_mass {w:ℝ} (hw:0 ≤ w)
   (m:Option ι) :
   (∑ ab:Finset ι × Finset ι, |sieveDiagonal w m ab|) =
     (1+w)^(Fintype.card ι+m.elim 0 (λ _ ↦ 1)):= by
 simp only [Qh (sieveDiagonal_nonneg hw _ _), sum_prod_type,
   sieveDiagonal_inner, ← sum_mul, sum_pow_card_finset]
 cases m <;> simp [pow_succ]
lemma sieveKernel_local_mass_bound {p:ℝ} (hp:3 ≤ p)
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
   refine W1 (λ j ↦ D+j+1) (λ j ↦ j-(D+1)) ?_ ?_ ?_ ?_ ?_
   · intro j hj
     have dj:= mem_rangeF.mp hj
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
lemma sifted_prime (hp:p ∈ sifted W R) :
   p.Prime:= (Qa.mp hp).2.1
lemma sifted_not_dvd (hp:p ∈ sifted W R) :
   ¬ p ∣ W:= (Qa.mp hp).2.2
def localWt (p:ℕ):ℝ:= ((p:ℝ)-1)⁻¹
lemma localWt_nonneg (hp:p.Prime):0 ≤ localWt p:= by
 have oa:(2:ℝ) ≤ p:= by exact_mod_cast hp.two_le
 exact QR.mpr (by linarith)
lemma siftedPrime_square_tail {D W:ℕ} (hD:0 < D)
   (hW:∀ p ≤ D, p.Prime → p ∣ W) (R:ℝ) :
   ∑ p ∈ sifted W R, (localWt p)^2 ≤ 4/(D:ℝ):= by
 have a8:sifted W R ⊆ IocF D ⌊R⌋₊:= by
   intro p hp
   have a6 := lt_of_not_ge (λ h ↦ sifted_not_dvd hp (hW p h (sifted_prime hp)))
   exact memIocF.mpr ⟨a6, (memIocF.mp (Z9 p hp)).2⟩
 have c9:∀ p ∈ sifted W R, (localWt p)^2 ≤ 4*((p:ℝ)⁻¹)^2:= by
   intro p hp
   have oa:(2:ℝ) ≤ p:= by exact_mod_cast (sifted_prime hp).two_le
   have j5:(0:ℝ) < p:= by linarith
   have d5:localWt p ≤ 2*(p:ℝ)⁻¹:= by
     unfold localWt
     rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by linarith) j5, one_mul]
     linarith
   have hs:= pow_le_pow_left₀ (localWt_nonneg (sifted_prime hp)) d5 2
   exact hs.trans_eq (by ring)
 calc
   _ ≤ ∑ p ∈ sifted W R, 4*((p:ℝ)⁻¹)^2:= Qf c9
   _ ≤ ∑ p ∈ IocF D ⌊R⌋₊, 4*((p:ℝ)⁻¹)^2 :=
     Qc a8 (λ _ _ _ ↦ by positivity)
   _ ≤ _:= by
     rw [← mul_sum, div_eq_mul_inv]
     exact mulLeft_le (sum_inv_square_Ioc_le D ⌊R⌋₊ hD) (by norm_num)
lemma global_sieve_kernel_difference {D W:ℕ} (hD:2 ≤ D) (hW:∀ p ≤ D, p.Prime → p ∣ W) (R:ℝ) (m:Option ι)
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
       have e4:= sifted_not_dvd p.2
       have h7 := lt_of_not_ge (λ he ↦ e4 (hW p he a1))
       have oh:3 ≤ (p:ℕ):= by omega
       exact sieveKernel_local_mass_bound (by exact_mod_cast oh) m
     _ = 2*K*∑ p ∈ T, (localWt p)^2:= by
       rw [← mul_sum]
       exact congrArg (λ x:ℝ ↦ 2*K*x)
         (Wk T (λ _ ↦ Iff.rfl) (λ p ↦ (localWt p)^2)).symm
     _ ≤ 2*K*(4/(D:ℝ)):= mulLeft_le
       (siftedPrime_square_tail (by omega) hW R) (Qe (by norm_num) (Qd _))
     _ = _:= by ring
 have he:(∏ p:T, b p) = (∏ p ∈ T, (1+localWt p))^n:= by
   rw [← prod_pow]
   exact (XY T (λ _ ↦ Iff.rfl) (λ p ↦ (1+localWt p)^n)).symm
 rw [he] at h
 exact h.trans (mulLeft_le
   (sub_le_sub_right (XE.mpr hδ) 1)
   (Qe         hC (Q7         (QJ          (λ   p hp ↦
     by linarith [localWt_nonneg (sifted_prime hp)])) _)))
def primeLog (n:ℕ):ℝ:= if n.Prime then realLog n else 0
lemma primeLog_sum_le_card {ι:Type*} [Fintype ι] (n:ι → ℕ) {L:ℝ}
   (hL:∀ i, (n i).Prime → realLog (n i) ≤ L) :
   ∑ i:ι, primeLog (n i) ≤
     (((univF:Finset ι).filter λ i ↦ (n i).Prime).card:ℝ)*L:= by
 unfold primeLog
 rw [← sum_filter]
 calc
   _ ≤ ∑ _i ∈ (univF:Finset ι).filter (λ i ↦ (n i).Prime), L :=
     Qf (λ i hi ↦ hL i (Qa.mp hi).2)
   _ = _:= by rw [sum_const, nsmul_eq_mul]
def boxUpper (R:ℝ) (j:Fin L):ℝ :=
 R^(((j.val+1:ℕ):ℝ)/L)
def boxLower (R:ℝ) (j:Fin L):ℝ :=
 R^((j.val:ℝ)/L)
def logBox (R:ℝ) (j:Fin L):Finset ℕ :=
 IocF (if j.val = 0 then 0 else ⌊boxLower R j⌋₊) ⌊boxUpper R j⌋₊
lemma boxLower_le_upper (hR:1 ≤ R) (j:Fin L) :
   boxLower R j ≤ boxUpper R j:= by
 unfold boxLower boxUpper
 exact Qb hR (divRight_le
   (by exact_mod_cast le_succN j.val) (Qd L))
lemma boxUpper_le_R (hR:1 ≤ R) (j:Fin L) :
   boxUpper R j ≤ R:= by
 unfold boxUpper
 conv_rhs => rw [← rpow_one R]
 exact Qb hR ((div_le_one₀ (cast_posN.mpr
   (ZT j.isLt))).mpr (by exact_mod_cast Wq j.isLt))
lemma logBox_subset (hR:1 ≤ R) (j:Fin L) :
   logBox R j ⊆ IocF 0 ⌊R⌋₊:= by
 intro n hn
 obtain ⟨d8, g5⟩:= memIocF.mp hn
 exact memIocF.mpr ⟨(zero_leN _).trans_lt d8,
   g5.trans (QM (boxUpper_le_R hR j))⟩
lemma logBox_disj (hR:1 ≤ R) {i j:Fin L} (d9:i ≠ j) :
   Disjoint (logBox R i) (logBox R j):= by
 suffices H:∀ a b:Fin L, a < b → Disjoint (logBox R a) (logBox R b) by
   obtain h | h:= lt_or_gt_of_ne d9
   · exact H _ _ h
   · exact (H _ _ h).symm
 intro a b h
 have b0 := h
 have hb:b.val ≠ 0:= by omega
 unfold logBox
 rw [Qk hb]
 apply Finset.Ioc_disjoint_Ioc_of_le
 apply QM
 exact Qb hR (divRight_le
   (by exact_mod_cast Wq b0) (Qd L))
lemma logBox_product_le {ι:Type*} [Fintype ι] {L:ℕ} (hL:0 < L)
   {R:ℝ} (hR:1 ≤ R) {a:ι → Fin L} {n:ι → ℕ}
   (ha:∑ i, ((a i).val+1) ≤ L) (hn:∀ i, n i ∈ logBox R (a i)) :
   (∏ i, (n i:ℝ)) ≤ R:= by
 have r8:0 < R:= by linarith
 have k1:(∑ i, (((a i).val+1:ℕ):ℝ)/(L:ℝ)) ≤ 1:= by
   rw [← sum_div, div_le_one₀ (cast_posN.mpr hL), ← Nat.cast_sum]
   exact_mod_cast ha
 calc
   _ ≤ ∏ i, boxUpper R (a i):= by
     refine prod_le_prod (λ i _ ↦ Qd _) (λ i _ ↦ ?_)
     exact (QH.mpr (memIocF.mp (hn i)).2).trans
       (Q5 (Qn r8.le _))
   _ = R^(∑ i, (((a i).val+1:ℕ):ℝ)/(L:ℝ)):= (Real.rpow_sum_of_pos r8 _ _).symm
   _ ≤ R:= (Qb hR k1).trans_eq (rpow_one _)
lemma logBox_mass_asymp (hW:0 < W) :
   ∃ C:ℝ, 0 ≤ C ∧ ∀ {L:ℕ} (R:ℝ), 1 ≤ R → ∀ j:Fin L,
     |(∑ d ∈ logBox R j, sqfreePhi W d) -
       (W.totient:ℝ)/(W:ℝ)*realLog R/(L:ℝ)| ≤ C:= by
 obtain ⟨C, hC⟩:= sum_inv_phi_asymp hW
 have ez:0 ≤ C:= (Qg _).trans (hC 1 Q2)
 refine ⟨2*C, by linarith, λ {L} R hR j ↦ ?_⟩
 have r8:0 < R:= by linarith
 have hL:(0:ℝ) < L:= cast_posN.mpr (ZT j.isLt)
 have d8:1 ≤ boxLower R j :=
   QC hR (Qy (Qd _) hL.le)
 have g5:1 ≤ boxUpper R j:= d8.trans (boxLower_le_upper hR j)
 let f:ℝ → ℝ:= λ x ↦ ∑ d ∈ IocF 0 ⌊x⌋₊, sqfreePhi W d
 let ρ:ℝ:= (W.totient:ℝ)/W
 have hh:|f (boxUpper R j)-ρ*realLog (boxUpper R j)| ≤ C:= hC _ g5
 have hl:|f (boxLower R j)-ρ*realLog (boxLower R j)| ≤ C:= hC _ d8
 have a9:realLog (boxUpper R j)-realLog (boxLower R j) = realLog R/(L:ℝ):= by
   unfold boxUpper boxLower
   rw [log_rpow r8, log_rpow r8, Nat.cast_add, cast_one]
   field_simp
   ring
 by_cases hj:j.val = 0
 · have he:realLog (boxUpper R j) = realLog R/(L:ℝ):= by
     unfold boxUpper
     rw [log_rpow r8, hj]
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
       (QM         (boxLower_le_upper hR j)), W0
         (Finset.Ioc_disjoint_Ioc_of_le Q2), add_sub_cancel_left]
   rw [he]
   rw [mul_div_assoc, ← a9, mul_sub]
   have g6:f (boxUpper R j)-f (boxLower R j) -
       (ρ*realLog (boxUpper R j)-ρ*realLog (boxLower R j)) =
       (f (boxUpper R j)-ρ*realLog (boxUpper R j)) -
       (f (boxLower R j)-ρ*realLog (boxLower R j)):= by ring
   rw [g6]
   have d2:= ZM (f (boxUpper R j)-ρ*realLog (boxUpper R j)) 0
     (f (boxLower R j)-ρ*realLog (boxLower R j))
   simp only [sub_zero, zero_sub, abs_neg] at d2
   exact d2.trans (by linarith only [hh, hl])
def subsetProd (s:Finset T):ℕ :=
 ∏ p ∈ s, (p:ℕ)
def subsetWt (s:Finset T):ℝ :=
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
 have f3:∀ s:Finset T, ∀ p ∈ s.map e, ¬ p ∣ W:= by
   intro s p hp
   obtain ⟨p, _, rfl⟩:= mem_map.mp hp
   exact sifted_not_dvd p.2
 have m6 (s:Finset T):(∏ p ∈ s.map e, p) = subsetProd s:= by rw [Xu]; rfl
 have f1:Injective (subsetProd (T:= T)):= by
   intro s t ca
   apply XO e
   rw [← primeFactors_prod (a1 s), ← primeFactors_prod (a1 t), m6, m6, ca]
 have ax (s:Finset T):sqfreePhi W (subsetProd s) = subsetWt s:= by
   rw [← m6 s, sqfreePhi_prod_primes (a1 s) (f3 s), Xu]
   rfl
 calc
   _ = ∑ s ∈ S, sqfreePhi W (subsetProd s) :=
     sum_congr rfl (λ s _ ↦ (ax s).symm)
   _ = ∑ n ∈ S.image subsetProd, sqfreePhi W n:= (Zk f1.injOn).symm
   _ = _:= by
     refine sum_subset (λ n hn ↦ ?_) (λ n hn oq ↦ ?_)
     · obtain ⟨s, hs, rfl⟩:= mem_imageF.mp hn
       exact (Qa.mp hs).2
     · by_contra b4
       have o0:Squarefree n ∧ n.Coprime W:= by
         by_contra h
         exact b4 (by simp [sqfreePhi, h])
       have a8:n.primeFactors ⊆ T:= by
         intro p hp
         obtain ⟨a3, aa, v3⟩:= mem_primeFactors.mp hp
         exact Qa.mpr ⟨memIocF.mpr ⟨a3.pos,
           (le_of_dvdN (pos_of_ne_zeroN v3) aa).trans (memIocF.mp (hA hn)).2⟩,
           a3, a3.coprime_iff_not_dvd.mp (o0.2.coprime_dvd_left aa)⟩
       let s:Finset T:= T.attach.filter (λ p ↦ (p:ℕ) ∈ n.primeFactors)
       have hs:s.map e = n.primeFactors:= by
         ext p
         constructor
         · intro hx
           obtain ⟨p, hp, rfl⟩:= mem_map.mp hx
           exact (Qa.mp hp).2
         · intro hp
           exact mem_map.mpr ⟨⟨p, a8 hp⟩, Qa.mpr
             ⟨Finset.mem_attach _ _, hp⟩, rfl⟩
       have ie:subsetProd s = n:= by rw [← m6 s, hs, Nat.prod_primeFactors_of_squarefree o0.1]
       exact oq (mem_imageF.mpr ⟨s, Qa.mpr
         ⟨mem_univF _, ie.symm ▸ hn⟩, ie⟩)
def transposeSievePair :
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
def sieveDiagonalCell {ι:Type*} [DecidableEq ι] (w:ℝ) (m:Option ι) (i:ι) (a b:Finset ι):ℝ :=
 if some i = m then
   (if i ∈ a then w else 1)*(if i ∈ b then w else 1)
 else if (i ∈ a ↔ i ∈ b) then (if i ∈ a then w else 1) else 0
lemma sieveMask_mem {ι:Type*} [DecidableEq ι] (m:Option ι) (a:Finset ι) (i:ι) :
   i ∈ sieveMask m a ↔ some i ≠ m ∧ i ∈ a:= by
 cases m <;> simp [sieveMask]
lemma sieveDiagonal_eq_cells (w:ℝ) (m:Option ι) (a b:Finset ι) :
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
   rw [← QX, ← QX]
   simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, prod_const]
   have c6:(univF.filter    (λ i:ι ↦ some i = m ∧ i ∈ b)).card =
       b.card-(sieveMask m b).card:= by
     have d1:univF.filter (λ i:ι ↦ some i = m ∧ i ∈ b) =
         b.filter (λ i ↦ some i = m):= by ext i; simp [and_comm]
     rw [d1]
     have du:b.filter (λ i ↦ some i ≠ m) = sieveMask m b:= by
       ext i
       simp [sieveMask_mem, and_comm]
     have e0:= Finset.card_filter_add_card_filter_not
       (s:= b) (p:= λ i ↦ some i = m)
     rw [du] at e0
     omega
   rw [c6, ← pow_add, ← h]
   have d5 := h ▸ card_le_cardF (sieveMask_subset m b)
   congr 1
   omega
 · unfold sieveDiagonal
   rw [Qk h]
   obtain ⟨i, hn⟩:= Xa.mp (he.not.mp h)
   have hi:some i ≠ m:= λ hi ↦ hn (λ hh ↦ (hh hi).elim)
   have b0:¬ (i ∈ a ↔ i ∈ b):= λ hh ↦ hn (λ _ ↦ hh)
   symm
   exact Zh (mem_univF i) (by simp [sieveDiagonalCell, hi, b0])
def coordinateDiagonal {β ι:Type*} [DecidableEq β] [DecidableEq ι] (w:β → ℝ) (m:Option ι) (i:ι) (st:Finset β × Finset β):ℝ :=
 if some i = m then (∏ p ∈ st.1, w p)*(∏ p ∈ st.2, w p)
 else if st.1 = st.2 then ∏ p ∈ st.1, w p else 0
lemma prod_sieveDiagonal_transpose (w:β → ℝ) (m:Option ι)
   (a:β → Finset ι × Finset ι) :
   (∏ p:β, sieveDiagonal (w p) m (a p)) =
     ∏ i:ι, coordinateDiagonal w m i (transposeSievePair a i):= by
 classical
 have hc:(∏ p:β, sieveDiagonal (w p) m (a p)) =
     ∏ p:β, ∏ i:ι, sieveDiagonalCell (w p) m i (a p).1 (a p).2:= by
   exact prod_congr rfl (λ p _ ↦ sieveDiagonal_eq_cells _ _ _ _)
 rw [hc, W2]
 refine prod_congr rfl (λ i _ ↦ ?_)
 let s:Finset β:= univF.filter (λ p ↦ i ∈ (a p).1)
 let t:Finset β:= univF.filter (λ p ↦ i ∈ (a p).2)
 change (∏ p:β, sieveDiagonalCell (w p) m i (a p).1 (a p).2) =
   coordinateDiagonal w m i (s, t)
 by_cases hi:some i = m
 · simp only [sieveDiagonalCell, coordinateDiagonal, Qu hi, prod_mul_distrib]
   rw [← QX, ← QX]
 · simp only [sieveDiagonalCell, coordinateDiagonal, Qk hi]
   have he:s = t ↔ ∀ p:β, i ∈ (a p).1 ↔ i ∈ (a p).2:= by
     rw [Finset.ext_iff]
     simp [s, t]
   by_cases h:s = t
   · rw [Qu h]
     simp only [Qu (he.mp h _)]
     rw [← QX]
   · rw [Qk h]
     obtain ⟨p, hp⟩:= Xa.mp (he.not.mp h)
     exact Zh (mem_univF p) (Qk hp)
lemma sum_sieveDiagonal_transpose (w:β → ℝ) (m:Option ι)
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
     have dj:= mem_rangeF.mp hj
     have hm:= mod_ltN a hq
     have f0:q*(j+1) ≤ q*(N/q):= ZI q (by omega)
     have d5:= div_add_modN N q
     refine Qa.mpr ⟨mem_rangeF.mpr ?_, ?_⟩
     · rw [Nat.mul_succ] at f0
       omega
     · exact (Nat.modEq_modulus_mul_add_iff.mpr (Nat.mod_modEq _ _).symm).symm
   · intro i _ j _ h
     change q*i+a % q = q*j+a % q at h
     have f0:q*i = q*j:= by omega
     exact QU hq f0
 · rw [← card_range (N/q+1)]
   refine Finset.card_le_card_of_injOn (λ n ↦ n/q) (λ n hn ↦ ?_) ?_
   · have d0:= mem_rangeF.mp (Qa.mp hn).1
     exact mem_rangeF.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
   · intro m hm n hn h
     change m/q = n/q at h
     have he:m % q = n % q :=
       (Qa.mp hm).2.trans (Qa.mp hn).2.symm
     rw [← div_add_modN m q, ← div_add_modN n q, h, he]
lemma residueRange_error (hx:0 ≤ x) {q a:ℕ} (hq:0 < q) :
   |((residueRange ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ)| ≤ 1:= by
 obtain ⟨hl, hu⟩:= residueRange_card_bounds (N:= ⌊x⌋₊) (a:= a) hq
 have k9:0 ≤ x/(q:ℝ):= Qy hx (Qd q)
 have hf:(⌊x⌋₊/q:ℕ) = ⌊x/(q:ℝ)⌋₊:= (Nat.floor_div_natCast _ _).symm
 rw [hf] at hl hu
 have uf:(↑⌊x/(q:ℝ)⌋₊:ℝ) ≤ (residueRange ⌊x⌋₊ q a).card:= by exact_mod_cast hl
 have ue:((residueRange ⌊x⌋₊ q a).card:ℝ) ≤ ↑⌊x/(q:ℝ)⌋₊+1:= by exact_mod_cast hu
 rw [QS]
 constructor
 · linarith [Q4 (x/(q:ℝ))]
 · linarith [Q5 k9]
lemma residueInterval_error (hx:0 ≤ x) (e6:x ≤ y) {q a:ℕ} (hq:0 < q) :
   |(((IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ a [MOD q])).card:ℝ) -
     (y-x)/(q:ℝ)| ≤ 2:= by
 have he:residueRange ⌊x⌋₊ q a ∪
     ((IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ a [MOD q])) = residueRange ⌊y⌋₊ q a:= by
   ext n
   simp only [residueRange, mem_unionF, mem_filter, mem_rangeF, memIocF]
   have hh:= QM e6
   constructor
   · rintro (⟨h, hr⟩ | ⟨⟨_, h⟩, hr⟩)
     · exact ⟨by omega, hr⟩
     · exact ⟨by omega, hr⟩
   · rintro ⟨hn, hr⟩
     by_cases d0:n ≤ ⌊x⌋₊
     · exact Or.inl ⟨by omega, hr⟩
     · exact Or.inr ⟨⟨by omega, by omega⟩, hr⟩
 have y5:Disjoint (residueRange ⌊x⌋₊ q a)
     ((IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ a [MOD q])):= by
   refine disjoint_leftF.mpr (λ n hn d0 ↦ ?_)
   have hl:= mem_rangeF.mp (Qa.mp hn).1
   have hh:= (memIocF.mp (Qa.mp d0).1).1
   omega
 have d1:= Xj y5
 rw [he] at d1
 have o1:= congrArg (λ n:ℕ ↦ (n:ℝ)) d1
 push_cast at o1
 have e5:(((IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ a [MOD q])).card:ℝ) -
     (y-x)/(q:ℝ) =
   (((residueRange ⌊y⌋₊ q a).card:ℝ)-y/(q:ℝ)) -
     (((residueRange ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ)):= by
   rw [sub_div]
   linarith only [o1]
 rw [e5]
 have d2:= ZM (((residueRange ⌊y⌋₊ q a).card:ℝ)-y/(q:ℝ)) 0
   (((residueRange ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ))
 simp only [sub_zero, zero_sub, abs_neg] at d2
 exact d2.trans (by
   have h:= add_le_add (residueRange_error (hx.trans e6) (a:= a) hq)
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
 ⟨1, Qa.mpr ⟨mem_rangeF.mpr (by omega), Nat.coprime_one_left _⟩⟩
def worstAPError (x:ℝ) (q:ℕ):ℝ :=
 ((coprimeResidues q).image (apError x q)).max'
   ((coprimeResidues_nonempty q).image _)
lemma exists_worst_ap_residue (x:ℝ) (q:ℕ) :
   ∃ a:ℕ, a.Coprime q ∧ worstAPError x q = apError x q a:= by
 have h:= Finset.max'_mem ((coprimeResidues q).image (apError x q))
   ((coprimeResidues_nonempty q).image _)
 obtain ⟨a, ha, he⟩:= mem_imageF.mp h
 exact ⟨a, (Qa.mp ha).2, he.symm⟩
lemma worstAPError_nonneg (x:ℝ) (q:ℕ):0 ≤ worstAPError x q:= by
 obtain ⟨a, -, ha⟩:= exists_worst_ap_residue x q
 exact ha ▸ Qg _
lemma apError_le_worst {q a:ℕ} (hq:0 < q) (ha:a.Coprime q) :
   apError x q a ≤ worstAPError x q:= by
 have a2:(a % q).Coprime q:= by
   change Nat.gcd (a % q) q = 1
   rw [← Nat.gcd_rec, Nat.gcd_comm]
   exact ha
 have gl:a % q ∈ coprimeResidues q :=
   Qa.mpr ⟨mem_rangeF.mpr ((mod_ltN _ hq).trans (by omega)), a2⟩
 have he:apError x q (a % q) = apError x q a:= by
   unfold apError thetaAP
   have fm:((rangeF (⌊x⌋₊+1)).filter (λ p ↦ p.Prime ∧ p ≡ a % q [MOD q])) =
       (rangeF (⌊x⌋₊+1)).filter (λ p ↦ p.Prime ∧ p ≡ a [MOD q]):= by
     ext p
     simp only [mem_filter]
     change (_ ∧ _ ∧ p % q = (a % q) % q) ↔ (_ ∧ _ ∧ p % q = a % q)
     rw [Nat.mod_mod]
   rw [fm]
 rw [← he]
 exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ gl)
lemma apError_crude (hx:2 ≤ x) {q a:ℕ} (hq:0 < q)
   (ch:(q:ℝ) ≤ x) :
   apError x q a ≤ (2*realLog x+1)*(x/(q.totient:ℝ)):= by
 have z9:(0:ℝ) < q:= cast_posN.mpr hq
 have hφ:(0:ℝ) < q.totient:= cast_posN.mpr (Q6.mpr hq)
 have a9:0 ≤ realLog x:= log_nonnegR (by linarith)
 have e9:0 ≤ thetaAP x q a:= sum_nonneg (λ p _ ↦ log_natCast_nonneg p)
 have sy:= (QS.mp (residueRange_error (by linarith:0 ≤ x) (a:= a) hq)).2
 have no:((residueRange ⌊x⌋₊ q a).card:ℝ) ≤ 2*(x/(q.totient:ℝ)):= by
   have h₁:1 ≤ x/(q:ℝ):= (le_div_iff₀ z9).mpr (by simpa using ch)
   have h₂:x/(q:ℝ) ≤ x/(q.totient:ℝ) :=
     divLeft_le (by linarith) hφ (QH.mpr (Nat.totient_le q))
   linarith
 have ht:thetaAP x q a ≤ (2*(x/(q.totient:ℝ)))*realLog x:= by
   have a8:(rangeF (⌊x⌋₊+1)).filter (λ p ↦ p.Prime ∧ p ≡ a [MOD q]) ⊆
       residueRange ⌊x⌋₊ q a:= λ p hp ↦
     Qa.mpr ⟨(Qa.mp hp).1, (Qa.mp hp).2.2⟩
   apply (Qc a8 (λ p _ _ ↦ log_natCast_nonneg p)).trans
   have k4:∀    p ∈ residueRange ⌊x⌋₊ q a, realLog p ≤ realLog x:= by
     intro p hp
     by_cases j5:p = 0
     · simpa [j5] using a9
     · have a3:= mem_rangeF.mp (Qa.mp hp).1
       exact Qw (cast_posN.mpr (pos_of_ne_zeroN j5))
         ((QH.mpr (Wr a3)).trans (Q5 (by linarith)))
   calc
     _ ≤ ∑ _p ∈ residueRange ⌊x⌋₊ q a, realLog x:= Qf k4
     _ = ((residueRange ⌊x⌋₊ q a).card:ℝ)*realLog x:= by simp [nsmul_eq_mul]
     _ ≤ _:= mulRight_le no a9
 unfold apError
 rw [QS]
 constructor <;> nlinarith only [e9, ht, Qy (show 0 ≤ x by linarith) hφ.le,
   Qe (Qy (show 0 ≤ x by linarith) hφ.le) a9]
lemma worstAPError_crude (hx:2 ≤ x) {q:ℕ} (hq:0 < q)
   (ch:(q:ℝ) ≤ x) :
   worstAPError x q ≤ (2*realLog x+1)*(x/(q.totient:ℝ)):= by
 obtain ⟨a, -, ha⟩:= exists_worst_ap_residue x q
 rw [ha]
 exact apError_crude hx hq ch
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
 have b3:= h x hx a ha
 calc
   _ ≤ ∑ q ∈ IccF 1 ⌊sqrtR x/realLog x^B⌋₊, worstAPError x q :=
     Qc
       (λ q hq ↦ memIccF.mpr ⟨(memIccF.mp hq).1, (memIccF.mp hq).2.trans hQ⟩)
       (λ q _ _ ↦ worstAPError_nonneg x q)
   _ ≤ _:= by simp_rw [he]; exact b3
def tupleBoxWt (R:ℝ) (c:(ι → Fin L) → ℝ) (n:ι → ℕ):ℝ :=
 ∑ a:ι → Fin L, c a*∏ i:ι, (if n i ∈ logBox R (a i) then 1 else 0)
lemma tupleBoxWt_eq_sum_filter (R:ℝ) (c:(ι → Fin L) → ℝ) (n:ι → ℕ) :
   tupleBoxWt R c n = ∑ a ∈ univF.filter (λ a ↦ ∀ i, n i ∈ logBox R (a i)), c a:= by
 classical
 unfold tupleBoxWt
 rw [sum_filter]
 refine sum_congr rfl (λ a _ ↦ ?_)
 by_cases ha:∀ i, n i ∈ logBox R (a i)
 · simp [ha]
 · obtain ⟨i, hi⟩:= Xa.mp ha
   have he:(∏ j:ι, (if n j ∈ logBox R (a j) then (1:ℝ) else 0)) = 0 :=
     Zh (mem_univF i) (Qk hi)
   rw [he, mul_zero]
   exact (Qk ha).symm
lemma abs_tupleBoxWt_le (hR:1 ≤ R) (c:(ι → Fin L) → ℝ) {C:ℝ} (hC:0 ≤ C)
   (hc:∀ a, |c a| ≤ C) (n:ι → ℕ) :
   |tupleBoxWt R c n| ≤ C:= by
 classical
 rw [tupleBoxWt_eq_sum_filter]
 let S:Finset (ι → Fin L):= univF.filter (λ a ↦ ∀ i, n i ∈ logBox R (a i))
 have a8:S.card ≤ 1:= by
   apply XB.mpr
   intro a ha b hb
   funext i
   by_contra hn
   exact disjoint_leftF.mp (logBox_disj hR hn) ((Qa.mp ha).2 i)
     ((Qa.mp hb).2 i)
 calc
   _ ≤ ∑ a ∈ S, |c a|:= Zc _ _
   _ ≤ ∑ _a ∈ S, C:= Qf (λ a _ ↦ hc a)
   _ ≤ C:= by
     rw [sum_const, nsmul_eq_mul]
     exact (mulRight_le (by exact_mod_cast a8) hC).trans_eq (one_mul _)
lemma tupleBoxWt_support (hL:0 < L) {R:ℝ} (hR:1 ≤ R) (c:(ι → Fin L) → ℝ)
   (hc:∀ a, L < ∑ i, ((a i).val+1) → c a = 0) (n:ι → ℕ)
   (hn:R < ∏ i, (n i:ℝ)):tupleBoxWt R c n = 0:= by
 classical
 rw [tupleBoxWt_eq_sum_filter]
 refine sum_eq_zero (λ a ha ↦ ?_)
 apply hc
 by_contra! h
 exact (not_le_of_gt hn) (logBox_product_le hL hR h (Qa.mp ha).2)
lemma integrate_two_product_wts {σ δ:Type*} [Fintype σ] [Fintype δ] (a b:(ι → σ) → ℝ) (f g:ι → σ → δ → ℝ) (K:ι → δ → ℝ) :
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
     rw [QW]
     refine sum_congr rfl (λ x _ ↦ ?_)
     rw [QW]
     refine sum_congr rfl (λ y _ ↦ ?_)
     rw [← mul_sum, ← prod_sumT (λ i t ↦ f i (x i) t*g i (y i) t*K i t)]
def boxMass (W:ℕ) (R:ℝ) (j:Fin L):ℝ :=
 ∑ n ∈ logBox R j, sqfreePhi W n
lemma sifted_box_mass (hR:1 ≤ R) (j:Fin L) :
   (∑ s:Finset (sifted W R),
     (if subsetProd s ∈ logBox R j then 1 else 0)*subsetWt s) =
     boxMass W R j:= by
 simp
 rw [← sum_filter]
 exact sum_sifted_subsets_eq W R (logBox R j) (logBox_subset hR j)
lemma coordinateDiagonal_box_int {ι:Type*} [DecidableEq ι] {W L:ℕ} {R:ℝ} (hR:1 ≤ R) (m:Option ι) (i:ι) (a b:Fin L) :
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
   change (∑ s:Finset T, ∑ t:Finset T,
     f s*g t*(if s = t then subsetWt s else 0)) = _
   simp [Finset.sum_ite_eq, if_true]
   by_cases b0:a = b
   · subst b
     rw [Qu rfl, ← sifted_box_mass hR a]
     refine sum_congr rfl (λ s _ ↦ ?_)
     dsimp only [f,g]
     split <;> simp
   · rw [Qk b0]
     refine sum_eq_zero (λ s _ ↦ ?_)
     by_cases ha:subsetProd s ∈ logBox R a
     · have hb:subsetProd s ∉ logBox R b:= λ hb ↦
         disjoint_leftF.mp (logBox_disj hR b0) ha hb
       simp [f, g, ha, hb]
     · simp [f, g, ha]
def boxMomentPoly (c:(ι → Fin L) → ℝ) (m:Option ι) (x:Fin L → ℝ):ℝ :=
 ∑ a:ι → Fin L, ∑ b:ι → Fin L, c a*c b *
   ∏ i:ι, (if some i = m then x (a i)*x (b i) else if a i = b i then x (a i) else 0)
lemma diagonal_eq_boxMomentPoly (hR:1 ≤ R) (c:(ι → Fin L) → ℝ) (m:Option ι) :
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
   have a8 :=
     a2.mono (Finset.coe_subset.mpr (Finset.subset_insert i S))
   have gh    :=
     Zb                     (λ   j hj ↦  a2 (mem_insert_selfF i S)
       (mem_insert_of_memF hj) (by
         intro h
         exact hi (h ▸ hj)))
   rw [prod_insert hi, ← Nat.modEq_and_modEq_iff_modEq_mul gh, ih a8]
   simp
lemma exists_sieve_residue {W ν:ℕ} (hW:0 < W) (S:Finset ℕ)
   (hp:∀ p ∈ S, p.Prime) (f3:∀ p ∈ S, ¬ p ∣ W) (a:ℕ → ℕ) :
   ∃ z:ℕ, (∀ n, n ≡ z [MOD W*(∏ p ∈ S, p)] ↔
     n ≡ ν [MOD W] ∧ ∀ p ∈ S, p ∣ n+a p):= by
 classical
 let L:= insert 0 S
 let q:ℕ → ℕ:= λ p ↦ if p = 0 then W else p
 let r:ℕ → ℕ:= λ p ↦ if p = 0 then ν else p*(a p+1)-a p
 have a7:0 ∉ S:= λ h ↦ (hp 0 h).ne_zero rfl
 have hq:∀ p ∈ L, q p ≠ 0:= by
   intro p h
   rcases mem_insertF.mp h with (rfl | h)
   · simpa [q] using hW.ne'
   · have j5:= (hp p h).ne_zero
     simpa [q, j5] using j5
 have a2:Set.Pairwise   (L:Set ℕ) (λ p s ↦ (q p).Coprime (q s)):= by
   intro p oc s nr b4
   rcases mem_insertF.mp oc with (rfl | k8) <;>
     rcases mem_insertF.mp nr with (rfl | u4)
   · exact (b4 rfl).elim
   · simpa [q, (hp s u4).ne_zero] using ((hp s u4).coprime_iff_not_dvd.mpr (f3 s u4)).symm
   · simpa [q, (hp p k8).ne_zero] using (hp p k8).coprime_iff_not_dvd.mpr (f3 p k8)
   · simpa [q, (hp p k8).ne_zero, (hp s u4).ne_zero] using
       (ZN (hp p k8) (hp s u4)).mpr b4
 let z:= Nat.chineseRemainderOfFinset r q L hq a2
 refine ⟨z, λ n ↦ ?_⟩
 have b2:∏ p ∈ L, q p = W*(∏ p ∈ S, p):= by
   rw [show L = insert 0 S from rfl, prod_insert a7]
   simp only [q, Qu rfl]
   congr 1
   exact prod_congr rfl (λ p h ↦ Qk (hp p h).ne_zero)
 rw [← b2, modEq_prod_iff L q a2]
 have c9:(∀ p ∈ L, n ≡ (z:ℕ) [MOD q p]) ↔ ∀ p ∈ L, n ≡ r p [MOD q p] :=
   ⟨λ h p hp ↦ (h p hp).trans (z.2 p hp), λ h p hp ↦ (h p hp).trans (z.2 p hp).symm⟩
 rw [c9]
 have i6:∀ p ∈ S, (n ≡ r p [MOD q p]) ↔ p ∣ n+a p:= by
   intro p k8
   have pp:= hp p k8
   have d5:a p ≤ p*(a p+1):= by
     have:= XK (a p+1) pp.one_le
     omega
   have c8:p ∣ r p+a p:= by
     rw [show r p = p*(a p+1)-a p from Qk pp.ne_zero, Zm d5]
     exact dvd_mul_right _ _
   have hz:= modEq_zero_iff_dvd.mpr c8
   change (n ≡ r p [MOD if p = 0 then W else p]) ↔ _
   rw [Qk pp.ne_zero, ← modEq_zero_iff_dvd]
   exact ⟨λ h ↦ (h.add_right _).trans hz,
     λ h ↦ QI _ (h.trans hz.symm)⟩
 constructor
 · intro h
   refine ⟨?_, λ p hp ↦ (i6 p hp).mp (h p (mem_insert_of_memF hp))⟩
   simpa [q, r] using h 0 (mem_insert_selfF _ _)
 · rintro ⟨hn, hs⟩ p hp
   rcases mem_insertF.mp hp with (rfl | hp)
   · simpa [q, r] using hn
   · exact (i6 p hp).mpr (hs p hp)
lemma sieve_residue_shift_coprime (S:Finset ℕ)
   (hp:∀ p ∈ S, p.Prime) (hn:∀ p ∈ S, ¬ p ∣ W) (a:ℕ → ℕ)
   {z c:ℕ} (hz:z ≡ ν [MOD W] ∧ ∀ p ∈ S, p ∣ z+a p)
   (hc:(ν+c).Coprime W)
   (b1:∀ p ∈ S, a p % p ≠ c % p) :
   (z+c).Coprime (W*∏ p ∈ S, p):= by
 apply (Nat.coprime_mul_iff_right).mpr
 constructor
 · by_contra h
   obtain ⟨p, n3, dy, it⟩:= Xi.mp h
   have h6:= ((hz.1.of_dvd it).add_right c).symm.trans (modEq_zero_iff_dvd.mpr dy)
   exact n3.not_dvd_one (Nat.dvd_gcd (modEq_zero_iff_dvd.mp h6) it |>.trans (by rw [hc.gcd_eq_one]))
 · apply Zb
   intro p cn
   rw [Nat.coprime_comm, (hp p cn).coprime_iff_not_dvd]
   intro dy
   have h₁:= modEq_zero_iff_dvd.mpr (hz.2 p cn)
   have h₂:= modEq_zero_iff_dvd.mpr dy
   exact b1 p cn (Z4 z (h₁.trans h₂.symm))
lemma thetaAP_interval (hx:0 ≤ x) (e6:x ≤ y)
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
 have kr:(∑   n ∈ S, realLog ((n+c:ℕ):ℝ)) = ∑ p ∈ I, realLog p:= by
   refine W1 (λ n ↦ n+c) (λ p ↦ p-c) ?_ ?_ ?_ ?_ ?_
   · intro n hn
     rcases Qa.mp hn with ⟨hn, a1⟩
     rcases Qa.mp hn with ⟨hn, ha⟩
     rcases memIocF.mp hn with ⟨hl, hu⟩
     exact Qa.mpr ⟨memIocF.mpr ⟨by omega, by omega⟩,
       a1, ha.add_right c⟩
   · intro p hp
     obtain ⟨hi, a1, ha⟩:= Qa.mp hp
     obtain ⟨hl, hu⟩:= memIocF.mp hi
     have ik:p-c+c = p:= by omega
     have h6 := QI c (ik.symm ▸ ha)
     exact Qa.mpr ⟨Qa.mpr
       ⟨memIocF.mpr ⟨by omega, by omega⟩, h6⟩, ik.symm ▸ a1⟩
   · intro n _
     omega
   · intro p hp
     have hl:= (memIocF.mp (Qa.mp hp).1).1
     omega
   · intro _ _
     rfl
 rw [kr, thetaAP, thetaAP, Nat.floor_add_natCast hx,
   Nat.floor_add_natCast (hx.trans e6)]
 let B:= (rangeF (⌊x⌋₊+c+1)).filter P
 let A:= (rangeF (⌊y⌋₊+c+1)).filter P
 change _ = (∑ p ∈ A, realLog p)-∑ p ∈ B, realLog p
 have ub:= QM e6
 have hu:B ∪ I = A:= by
   ext n
   simp [B, I, A, mem_unionF, memIocF]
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
   intro p hp a3
   have hl:= mem_rangeF.mp (Qa.mp hp).1
   have hr:= (memIocF.mp (Qa.mp a3).1).1
   omega
 rw [← hu, W0 hd, add_sub_cancel_left]
lemma primeResidueInterval_error (hx:0 ≤ x) (e6:x ≤ y)
   {q a c:ℕ} (hq:0 < q) (ha:(a+c).Coprime q) :
   |(∑ n ∈ (IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ a [MOD q]), primeLog (n+c)) -
     (y-x)/(q.totient:ℝ)| ≤
     worstAPError (y+c) q+worstAPError (x+c) q:= by
 rw [thetaAP_interval hx e6]
 have he:thetaAP (y+c) q (a+c)-thetaAP (x+c) q (a+c) -
     (y-x)/(q.totient:ℝ) =
   (thetaAP (y+c) q (a+c)-(y+c)/(q.totient:ℝ)) -
   (thetaAP (x+c) q (a+c)-(x+c)/(q.totient:ℝ)):= by
   rw [sub_div, add_div, add_div]
   ring
 rw [he]
 have d2:= ZM
   (thetaAP (y+c) q (a+c)-(y+c)/(q.totient:ℝ)) 0
   (thetaAP (x+c) q (a+c)-(x+c)/(q.totient:ℝ))
 simp only [sub_zero, zero_sub, abs_neg] at d2
 exact d2.trans (add_le_add (apError_le_worst hq ha) (apError_le_worst hq ha))
lemma card_le_one_cases {ι:Type*} [DecidableEq ι] {s:Finset ι} (h:s.card ≤ 1) :
   s = ∅ ∨ ∃ i, s = {i}:= by
 rcases s.eq_empty_or_nonempty with he | ⟨i, hi⟩
 · exact Or.inl he
 · exact Or.inr ⟨i, Finset.Subset.antisymm (λ j hj ↦ mem_singletonF.mpr
     (XB.mp h j hj i hi)) (Finset.singleton_subset_iff.mpr hi)⟩
def localSieveCoeff {ι:Type*} [DecidableEq ι] (p:ℝ) (r d:Finset ι):ℝ :=
 if r.card ≤ 1 ∧ d ⊆ r then ((p-1)⁻¹)^r.card*(-p)^d.card else 0
def pairMean {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι) (d e:Finset ι):ℝ :=
 if d ∪ e = ∅ then 1
 else if (d ∪ e).card = 1 ∧ sieveMask m (d ∪ e) = d ∪ e
   then (m.elim p (λ _ ↦ p-1))⁻¹ else 0
lemma localSieveCoeff_empty (p:ℝ) (f:Finset ι → ℝ) :
   (∑ d:Finset ι, localSieveCoeff p ∅ d*f d) = f ∅:= by
 rw [sum_eq_single ∅]
 · simp [localSieveCoeff]
 · intro d _ hd
   have hn:¬d ⊆ ∅:= λ h ↦ hd (XX.mp h)
   simp [localSieveCoeff, hn]
 · simp
lemma localSieveCoeff_singleton (p:ℝ) (i:ι) (f:Finset ι → ℝ) :
   (∑ d:Finset ι, localSieveCoeff p {i} d*f d) = (p-1)⁻¹*(f ∅-p*f {i}):= by
 classical
 rw [← sum_subset (s₁:= (univF.filter (λ d:Finset ι ↦ d ⊆ {i})))
   (QK _ _)]
 · have he:(univF.filter (λ d:Finset ι ↦ d ⊆ {i})) = {∅, {i}}:= by
     ext d
     simp [Finset.subset_singleton_iff]
   rw [he, Xo (by simp), XM]
   simp [localSieveCoeff]
   ring
 · intro d _ hd
   have hn:¬ d ⊆ {i}:= λ h ↦ hd (Qa.mpr ⟨mem_univF _, h⟩)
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
     have d9:i ≠ j:= λ he ↦ h (congrArg some he)
     simp [sieveMask, mem_eraseF, mem_singletonF, and_iff_right_of_imp
       (λ ha:a = i ↦ ha ▸ d9)]
lemma pairMean_empty {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι) :
   pairMean p m (∅:Finset ι) ∅ = 1:= by simp [pairMean]
lemma pairMean_union_singleton {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι)
   {d e:Finset ι} {i:ι} (h:d ∪ e = {i}) :
   pairMean p m d e = if some i = m then 0 else (m.elim p (λ _ ↦ p-1))⁻¹:= by
 unfold pairMean
 rw [h, sieveMask_singleton]
 by_cases hi:some i = m <;> simp [hi]
lemma pairMean_two {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι)
   {i j:ι} (d9:i ≠ j) :
   pairMean p m {i} {j} = 0:= by
 have x5:({i} ∪ {j}:Finset ι).card = 2:= by
   rw [Finset.singleton_union, Finset.card_insert_of_notMem (by simpa using d9)]
   simp
 have he:({i} ∪ {j}:Finset ι) ≠ ∅:= λ h ↦ by simp [h] at x5
 unfold pairMean
 rw [Qk he, Qk (λ h ↦ by have:= h.1; omega)]
lemma local_kernel_as_coeff_sum (p:ℝ) (m:Option ι) (a b:Finset ι) :
   (∑ d:Finset ι, ∑ e:Finset ι, localSieveCoeff p a d*localSieveCoeff p b e *
     pairMean p m d e) = sieveKernel p m (a, b):= by
 classical
 by_cases ha:a.card ≤ 1
 · by_cases hb:b.card ≤ 1
   · let q:= m.elim p (λ _ ↦ p-1)
     let M:= pairMean p m
     let C:= localSieveCoeff (ι:= ι) p
     have b3:(∑ d:Finset ι, ∑ e:Finset ι, C a d*C b e*M d e) =
         ∑ d:Finset ι, C a d*(∑ e:Finset ι, C b e*M d e):= by
       refine sum_congr rfl (λ d _ ↦ ?_)
       simp only [mul_sum, mul_assoc]
     rw [b3]
     rcases card_le_one_cases ha with (rfl | ⟨i, rfl⟩) <;>
       rcases card_le_one_cases hb with (rfl | ⟨j, rfl⟩)
     · cases m <;> simp [C, M, localSieveCoeff_empty, pairMean_empty, sieveKernel, sieveMask]
     · dsimp only [C, M]
       rw [localSieveCoeff_empty, localSieveCoeff_singleton, pairMean_empty,
         pairMean_union_singleton p m (by simp:(∅:Finset ι) ∪ {j} = {j})]
       by_cases h:some j = m <;>
         simp [sieveKernel, sieveMask_singleton, h, show sieveMask m (∅:Finset ι) = ∅ by cases m <;> simp [sieveMask],
           div_eq_mul_inv] <;> ring_nf <;> simp
     · dsimp only [C, M]
       rw [localSieveCoeff_singleton]
       simp_rw [localSieveCoeff_empty]
       rw [pairMean_empty, pairMean_union_singleton p m (by simp:({i}:Finset ι) ∪ ∅ = {i})]
       by_cases h:some i = m <;>
         simp [sieveKernel, sieveMask_singleton, h, show sieveMask m (∅:Finset ι) = ∅ by cases m <;> simp [sieveMask],
           div_eq_mul_inv] <;> ring_nf <;> simp
     · dsimp only [C, M]
       rw [localSieveCoeff_singleton]
       simp_rw [localSieveCoeff_singleton]
       rw [pairMean_empty,
         pairMean_union_singleton p m (by simp:(∅:Finset ι) ∪ {j} = {j}),
         pairMean_union_singleton p m (by simp:({i}:Finset ι) ∪ ∅ = {i})]
       by_cases d9:i = j
       · subst j
         rw [pairMean_union_singleton p m (by simp:({i}:Finset ι) ∪ {i} = {i})]
         by_cases hi:some i = m <;>
           simp [sieveKernel, sieveMask_singleton, hi, div_eq_mul_inv, pow_succ] <;> ring
       · rw [pairMean_two p m d9]
         by_cases hi:some i = m <;> by_cases hj:some j = m
         · exact (d9 (Option.some.inj (hi.trans hj.symm))).elim
         all_goals simp [sieveKernel, sieveMask_singleton, hi, hj, Ne.symm d9, Finset.inter_singleton,
           div_eq_mul_inv, pow_succ] <;> ring
   · simp [localSieveCoeff, sieveKernel, hb]
 · simp [localSieveCoeff, sieveKernel, ha]
def expandedSieveWt (p:β → ℝ) (y:(β → Finset ι) → ℝ)
   (d:β → Finset ι):ℝ :=
 ∑ r:β → Finset ι, y r*∏ j:β, localSieveCoeff (p j) (r j) (d j)
lemma sum_pair_configurations {β α : Type*} [Fintype β] [DecidableEq β] [Fintype α] (F : (β → α) → (β → α) → ℝ) :
    (∑ z : β → α × α, F (λ j ↦ (z j).1) (λ j ↦ (z j).2)) =
      ∑ x, ∑ y, F x y := by
  rw [← XA F]
  exact sum_equivT (Equiv.arrowProdEquivProdArrow β (λ _ ↦ α) (λ _ ↦ α)) _ _ (λ _ ↦ rfl)
lemma expanded_modelMoment_eq_kernel (p:β → ℝ) (y:(β → Finset ι) → ℝ) (m:Option ι) :
   (∑ d:β → Finset ι, ∑ e:β → Finset ι,
     expandedSieveWt p y d*expandedSieveWt p y e *
       ∏ j:β, pairMean (p j) m (d j) (e j)) =
     ∑ a:β → Finset ι × Finset ι, y (λ j ↦ (a j).1)*y (λ j ↦ (a j).2) *
       ∏ j:β, sieveKernel (p j) m (a j):= by
 classical
 rw [← sum_pair_configurations (λ d e ↦ expandedSieveWt p y d*expandedSieveWt p y e *
       ∏ j, pairMean (p j) m (d j) (e j))]
 unfold expandedSieveWt
 rw [integrate_two_product_wts y y
       (λ j r (z:Finset ι × Finset ι) ↦ localSieveCoeff (p j) r z.1)
       (λ j s (z:Finset ι × Finset ι) ↦ localSieveCoeff (p j) s z.2)
       (λ j z ↦ pairMean (p j) m z.1 z.2)]
 simp_rw [sum_prod_type, local_kernel_as_coeff_sum]
 exact (sum_pair_configurations (λ r s ↦ y r*y s*∏ j, sieveKernel (p j) m (r j,s j))).symm
def transposeSieveSets {β ι:Type*} [Fintype β] [DecidableEq ι] (a:β → Finset ι) (i:ι):Finset β :=
 univF.filter (λ p ↦ i ∈ a p)
def selPrimes {ι:Type*} [DecidableEq ι] (a:T → Finset ι):Finset T :=
 univF.filter (λ p ↦ a p ≠ ∅)
lemma subsetProd_mono (hT:∀ p ∈ T, 0 < p) {s t:Finset T} (ca:s ⊆ t) :
   subsetProd s ≤ subsetProd t :=
 Finset.prod_le_prod_of_subset_of_one_le' ca (λ p _ _ ↦ hT p p.2)
lemma selPrimes_le_product (hT:∀ p ∈ T, 0 < p) (a:T → Finset ι) :
   subsetProd (selPrimes a) ≤
     ∏ i:ι, subsetProd (transposeSieveSets a i):= by
 classical
 unfold subsetProd selPrimes transposeSieveSets
 simp only [QX]
 rw [W2]
 refine Finset.prod_le_prod' (λ p _ ↦ ?_)
 rw [← QX, Finset.filter_mem_eq_inter, Finset.univ_inter, prod_const]
 by_cases h:a p = ∅
 · simp [h]
 · rw [Qu h]
   have hc := Xn.mpr (nonempty_iff_ne_emptyF.mpr h)
   exact (pow_one (p:ℕ)).symm.trans_le
     (ZB (hT p p.2) hc)
def boxArrayWt (R:ℝ) (c:(ι → Fin L) → ℝ) (a:T → Finset ι):ℝ :=
 tupleBoxWt R c (λ i ↦ subsetProd (transposeSieveSets a i))
lemma boxArrayWt_support (hT:∀ p ∈ T, 0 < p) {L:ℕ} (hL:0 < L) {R:ℝ} (hR:1 ≤ R)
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
lemma expandedSieveWt_support (hT:∀ p ∈ T, 0 < p) (y:(T → Finset ι) → ℝ) (R:ℝ)
   (hy:∀ r, y r ≠ 0 → (subsetProd (selPrimes r):ℝ) ≤ R)
   {d:T → Finset ι} (hd:expandedSieveWt (λ p:T ↦ (p:ℕ)) y d ≠ 0) :
   (∀ p, (d p).card ≤ 1) ∧ (subsetProd (selPrimes d):ℝ) ≤ R:= by
 classical
 obtain ⟨r, hr⟩:∃ r:T → Finset ι, y r*∏ p:T,
     localSieveCoeff (p:ℕ) (r p) (d p) ≠ 0:= by
   by_contra! hh
   exact hd (sum_eq_zero (λ r _ ↦ hh r))
 have cd:∀ p:T, (r p).card ≤ 1 ∧ d p ⊆ r p:= by
   intro p
   by_contra h
   have a7:localSieveCoeff (p:ℕ) (r p) (d p) = 0:= Qk h
   exact hr (by rw [Zh (mem_univF p) a7, mul_zero])
 have nt:y r ≠ 0:= λ h ↦ hr (by rw [h, zero_mul])
 have a8:selPrimes d ⊆ selPrimes r:= by
   intro p hp
   have r7:= (Qa.mp hp).2
   apply Qa.mpr
   refine ⟨mem_univF _, λ he ↦ ?_⟩
   exact r7 (XX.mp (he ▸ (cd p).2))
 exact ⟨λ p ↦ (card_le_cardF (cd p).2).trans (cd p).1,
   (QH.mpr (subsetProd_mono hT a8)).trans (hy r nt)⟩
def boxScale (W L:ℕ) (R:ℝ):ℝ :=
 ((W.totient:ℝ)/(W:ℝ))*realLog R/(L:ℝ)
lemma boxScale_pos (hW:0 < W) (hL:0 < L) {R:ℝ} (hR:1 < R) :
   0 < boxScale W L R :=
 div_pos (mul_pos (div_pos (cast_posN.mpr (Q6.mpr hW)) (cast_posN.mpr hW))
   (log_posR hR)) (cast_posN.mpr hL)
lemma tendsto_boxScale_atTop (hW:0 < W) (hL:0 < L) :
   Tendsto (boxScale W L) atTop atTop:= by
 have hρ:(0:ℝ) < W.totient/(W:ℝ) :=
   div_pos (cast_posN.mpr (Q6.mpr hW)) (cast_posN.mpr hW)
 have ht:= tendsto_log_atTop.const_mul_atTop hρ
 exact ht.atTop_div_const (cast_posN.mpr hL)
lemma tendsto_boxMass_div_scale (hW:0 < W) (j:Fin L) :
   Tendsto (λ R:ℝ ↦ boxMass W R j/boxScale W L R) atTop (𝓝 1):= by
 obtain ⟨C, _, hC⟩:= logBox_mass_asymp hW
 have hL := ZT j.isLt
 have t6:∀ᶠ R:ℝ in atTop, |boxMass W R j-boxScale W L R| ≤ C:= by
   filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
   exact hC R hR j
 have ht :=
   tendsto_bdd_div_atTop_nhds_zero
     (t6.mono (λ t h ↦ (QS.mp h).1))
     (t6.mono (λ t h ↦ (QS.mp h).2))
     (tendsto_boxScale_atTop hW hL)
 have p0:= ht.add (QY (x:= (1:ℝ)) (f:= (atTop:Filter ℝ)))
 have he:(λ R:ℝ ↦ (boxMass W R j-boxScale W L R)/boxScale W L R+1)
     =ᶠ[atTop] (λ R:ℝ ↦ boxMass W R j/boxScale W L R):= by
   filter_upwards [eventually_gt_atTop (1:ℝ)] with R hR
   rw [sub_div, div_self (boxScale_pos hW hL hR).ne', sub_add_cancel]
 simpa only [zero_add] using p0.congr' he
def sieveDegree {ι:Type*} [Fintype ι] (m:Option ι):ℕ :=
 Fintype.card ι+m.elim 0 (λ _ ↦ 1)
lemma boxMomentPoly_scale (c:(ι → Fin L) → ℝ) (m:Option ι) (u:ℝ) (x:Fin L → ℝ) :
   boxMomentPoly c m (λ j ↦ u*x j) =
     u^sieveDegree m*boxMomentPoly c m x:= by
 classical
 have b2:(∏    i:ι, u*(if some i = m then u else 1)) = u^sieveDegree m:= by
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
   · by_cases b0:a i = b i <;> simp [hi, b0]
 simp only [c9, prod_mul_distrib, b2]
 ring
lemma tendsto_normalized_boxMoment (hW:0 < W) (c:(ι → Fin L) → ℝ) (m:Option ι) :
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
 · by_cases b0:a i = b i
   · simpa only [hi, if_false, b0, if_true] using h₁
   · simpa only [hi, if_false, b0] using
       (QY (x:= (0:ℝ)) (f:= (atTop:Filter ℝ)))
lemma boxMomentPoly_one_none (c:(ι → Fin L) → ℝ) :
   boxMomentPoly c (none:Option ι) (λ _ ↦ 1) = ∑ a:ι → Fin L, (c a)^2:= by
 classical
 unfold boxMomentPoly
 simp only [Option.some_ne_none, if_false]
 refine sum_congr rfl (λ a _ ↦ ?_)
 rw [sum_eq_single a]
 · simp [pow_two]
 · intro b _ hb
   have b4:¬ ∀ i, a i = b i:= λ h ↦ hb (funext h).symm
   obtain ⟨i, hi⟩:= Xa.mp b4
   rw [Zh (mem_univF i) (Qk hi), mul_zero]
 · simp
lemma sum_agree_off_coordinate {ι σ:Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] (a:ι → σ) (m:ι) (c:(ι → σ) → ℝ) :
   (∑ b ∈ (univF:Finset (ι → σ)).filter (λ b ↦ ∀ i, i ≠ m → a i = b i), c b) =
     ∑ j:σ, c (update a m j):= by
 classical
 refine W1 (λ b:ι → σ ↦ b m) (update a m) ?_ ?_ ?_ ?_ ?_
 · simp
 · intro j _
   exact Qa.mpr ⟨mem_univF _, λ i hi ↦ (QD hi j a).symm⟩
 · intro b hb
   funext i
   by_cases hi:i = m
   · subst i
     simp
   · rw [QD hi]
     exact (Qa.mp hb).2 i hi
 · simp
 · intro b hb
   congr
   funext i
   by_cases hi:i = m
   · subst i
     simp
   · rw [QD hi]
     exact ((Qa.mp hb).2 i hi).symm
lemma boxMomentPoly_one_some (c:(ι → Fin L) → ℝ) (m:ι) (j₀:Fin L) :
   boxMomentPoly c (some m) (λ _ ↦ 1) =
     ∑ a ∈ (univF:Finset (ι → Fin L)).filter (λ a ↦ a m = j₀),
       (∑ j:Fin L, c (update a m j))^2:= by
 classical
 unfold boxMomentPoly
 have b2    (a b:ι → Fin L) :
     (∏ i:ι, (if some i = some m then (1:ℝ)*1 else if a i = b i then 1 else 0)) =
       if ∀ i, i ≠ m → a i = b i then 1 else 0:= by
   by_cases h:∀ i, i ≠ m → a i = b i
   · rw [Qu h]
     apply Wl
     intro i _
     by_cases hi:i = m
     · simp [hi]
     · simp [hi, h i hi]
   · rw [Qk h]
     obtain ⟨i, hh⟩:= Xa.mp h
     have hi:i ≠ m:= λ he ↦ hh (λ hn ↦ (hn he).elim)
     have b0:a i ≠ b i:= λ he ↦ hh (λ _ ↦ he)
     exact Zh (mem_univF i) (by simp [hi, b0])
 change (∑ a:ι → Fin L, ∑ b:ι → Fin L, c a*c b *
   ∏ i:ι, (if some i = some m then (1:ℝ)*1 else if a i = b i then 1 else 0)) = _
 simp_rw [b2, mul_assoc, ← mul_sum]
 have dl     (a:ι → Fin L) :
     (∑ b:ι → Fin L, c b*(if ∀ i, i ≠ m → a i = b i then 1 else 0)) =
       ∑ j:Fin L, c (update a m j):= by
   simp
   rw [← sum_filter]
   exact sum_agree_off_coordinate a m c
 simp_rw [dl]
 let U:= (univF:Finset (ι → Fin L)).filter (λ a ↦ a m = j₀)
 let e:(ι → Fin L) ≃ U × Fin L :=
   { toFun:= λ a ↦ (⟨update a m j₀, by simp [U]⟩, a m)
     invFun:= λ af ↦ update af.1 m af.2
     left_inv:= λ a ↦ by
       funext i
       by_cases hi:i = m <;> simp [hi, QD]
     right_inv:= λ af ↦ by
       apply Prod.ext
       · apply Subtype.ext
         funext i
         have ha := (Qa.mp af.1.2).2
         by_cases hi:i = m <;> simp [hi, ha, QD]
       · simp }
 have d1:(∑  a:ι → Fin L, c a*∑ j:Fin L, c (update a m j)) =
     ∑ af:U × Fin L, c (update af.1 m af.2) *
       ∑ j:Fin L, c (update af.1 m j):= by
   apply sum_equivT e
   intro a
   change c a*(∑ j:Fin L, c (update a m j)) =
     c (update (update a m j₀) m (a m)) *
       ∑ j:Fin L, c (update (update a m j₀) m j)
   simp [Function.update_idem]
 rw [d1, sum_prod_type]
 change _ = ∑ a ∈ U, _
 rw [Wk U (λ _ ↦ Iff.rfl)]
 refine sum_congr rfl (λ a _ ↦ ?_)
 change (∑ y:Fin L, c (update (a:ι → Fin L) m y) *
   ∑ j:Fin L, c (update (a:ι → Fin L) m j)) = _
 rw [← sum_mul, pow_two]
lemma localSieveCoeff_sum_abs_le {p:ℝ} (hp:2 ≤ p) (d:Finset ι) :
   (∑ r:Finset ι, |localSieveCoeff p r d|) ≤ (1+(p-1)⁻¹)^Fintype.card ι:= by
 classical
 let w:= (p-1)⁻¹
 have hw:0 ≤ w:= QR.mpr (by linarith)
 by_cases hd:d.card ≤ 1
 · rcases card_le_one_cases hd with (rfl | ⟨i, rfl⟩)
   · rw [← sum_pow_card_finset w]
     refine Qf (λ r _ ↦ ?_)
     unfold localSieveCoeff
     split
     · rw [Finset.card_empty, pow_zero, mul_one, Qh (Q7 hw _)]
     · rw [ZR]
       exact Q7 hw _
   · rw [sum_eq_single ({i}:Finset ι)]
     · have he:w*p = 1+w:= by
         unfold w
         field_simp [show p-1 ≠ 0 by linarith]
         ring
       simp [localSieveCoeff, Finset.Subset.rfl, if_true, abs_mul, abs_neg, Qh (show 0 ≤ (p-1)⁻¹ from hw), Qh (show 0 ≤ p by linarith)]
       rw [he]
       apply le_self_pow₀ (by linarith)
       exact Nat.ne_of_gt (XL.mpr ⟨i⟩)
     · intro r _ hr
       have h:¬ (r.card ≤ 1 ∧ ({i}:Finset ι) ⊆ r):= by
         rintro ⟨hc, a8⟩
         exact hr (Zf a8 (by simpa using hc)).symm
       rw [localSieveCoeff, Qk h, ZR]
     · simp
 · have hz:∀ r:Finset ι, localSieveCoeff p r d = 0:= by
     intro r
     unfold localSieveCoeff
     rw [Qk (λ h ↦ hd ((card_le_cardF h.2).trans h.1))]
   simp [hz]
   exact Q7 (by linarith) _
lemma expandedSieveWt_abs_le (hT:∀ p ∈ T, 2 ≤ p) (y:(T → Finset ι) → ℝ) {C:ℝ} (hC:0 ≤ C)
   (hy:∀ r, |y r| ≤ C) (d:T → Finset ι) :
   |expandedSieveWt (λ p:T ↦ (p:ℕ)) y d| ≤
     C*(∏ p:T, (1+localWt p))^Fintype.card ι:= by
 classical
 unfold expandedSieveWt
 calc
     _ ≤ ∑ r:T → Finset ι, |y r*∏ p:T, localSieveCoeff (p:ℕ) (r p) (d p)| :=
       Zc _ _
     _ ≤ ∑ r:T → Finset ι, C*∏ p:T, |localSieveCoeff (p:ℕ) (r p) (d p)|:= by
       refine Qf (λ r _ ↦ ?_)
       rw [abs_mul, Finset.abs_prod]
       exact mulRight_le (hy r) (QJ (λ _ _ ↦ Qg _))
     _ = C*∏ p:T, (∑ a:Finset ι, |localSieveCoeff (p:ℕ) a (d p)|):= by
       rw [← mul_sum, ← prod_sumT (λ (p:T) (r:Finset ι) ↦
         |localSieveCoeff (p:ℕ) r (d p)|)]
     _ ≤ _:= by
       rw [← prod_pow]
       apply mulLeft_le _ hC
       refine prod_le_prod (λ p _ ↦ sum_nonneg (λ _ _ ↦ Qg _)) (λ p _ ↦ ?_)
       exact localSieveCoeff_sum_abs_le (by exact_mod_cast hT p p.2) (d p)
lemma selPrimes_union_value_le (hT:∀ p ∈ T, 0 < p)
   (s t:Finset T) :
   subsetProd (s ∪ t) ≤ subsetProd s*subsetProd t:= by
 classical
 have he:= Finset.prod_union_inter (s₁:= s) (s₂:= t) (f:= λ p:T ↦ (p:ℕ))
 change subsetProd (s ∪ t)*subsetProd (s ∩ t) =
   subsetProd s*subsetProd t at he
 rw [← he]
 exact Nat.le_mul_of_pos_right _ (ZF (λ p _ ↦ hT p p.2))
lemma count_supported_sels (hT:∀ p ∈ T, 2 ≤ p) {R:ℝ} (hR:0 ≤ R) (S:Finset (T → Finset ι))
   (hS:∀ d ∈ S, (∀ p, (d p).card ≤ 1) ∧ (subsetProd (selPrimes d):ℝ) ≤ R) :
   (S.card:ℝ) ≤ R*(∏ p:T, (1+localWt p))^Fintype.card ι:= by
 classical
 let g:T → Finset ι → ℝ:= λ p d ↦ (localWt p)^d.card
 have dg:∀ p:T, 0 ≤ localWt p:= by
   intro p
   have h:(2:ℝ) ≤ (p:ℕ):= by exact_mod_cast hT p p.2
   exact QR.mpr (by linarith)
 calc
   _ = ∑ _d ∈ S, (1:ℝ):= by simp
   _ ≤ ∑ d ∈ S, R*∏ p:T, g p (d p):= by
     refine Qf (λ d hd ↦ ?_)
     obtain ⟨k3, rq⟩:= hS d hd
     have e9:(0:ℝ) < subsetProd (selPrimes d):= by exact cast_posN.mpr (ZF (λ p _ ↦ by have:= hT p p.2; omega))
     have b2:((subsetProd    (selPrimes d):ℕ):ℝ)⁻¹ ≤ ∏ p:T, g p (d p):= by
       rw [subsetProd, cast_prod, ← prod_inv_distrib, selPrimes, QX]
       refine prod_le_prod (λ p _ ↦ by split <;> positivity) (λ p _ ↦ ?_)
       by_cases hp:d p = ∅
       · simp [hp, g]
       · have hc := le_antisymm (k3 p)
           (Xn.mpr (nonempty_iff_ne_emptyF.mpr hp))
         simp [Qu hp, g, hc]
         have h:(2:ℝ) ≤ (p:ℕ):= by exact_mod_cast hT p p.2
         exact inv_anti₀ (by linarith) (by linarith)
     calc
       1 = (subsetProd (selPrimes d):ℝ) *
           (subsetProd (selPrimes d):ℝ)⁻¹:= (mul_inv_cancel₀ e9.ne').symm
       _ ≤ R*(∏ p:T, g p (d p)):= mul_le_mul rq b2 (QR.mpr e9.le) hR
   _ ≤ ∑ d:T → Finset ι, R*∏ p:T, g p (d p) :=
     Qc                             (subset_univ _) (λ   d _ _ ↦
       Qe hR (QJ (λ p _ ↦ Q7 (dg p) _)))
   _ = _:= by
     rw [← mul_sum, ← prod_sumT g, ← prod_pow]
     simp only [g, sum_pow_card_finset]
def selRootWt {ι:Type*} {T:Finset ℕ} (h:ι → ℕ) (n:ℕ) (d:T → Finset ι):ℝ:= by
 classical
 exact if ∀ p:T, ∀ i ∈ d p, (p:ℕ) ∣ n+h i then 1 else 0
lemma selRootWt_mul {ι:Type*} [DecidableEq ι] {T:Finset ℕ} (h:ι → ℕ) (n:ℕ) (d e:T → Finset ι) :
   selRootWt h n d*selRootWt h n e =
     selRootWt h n (λ p ↦ d p ∪ e p):= by
 classical
 have he:(∀ p:T, ∀ i ∈ d p ∪ e p, (p:ℕ) ∣ n+h i) ↔
     (∀ p:T, ∀ i ∈ d p, (p:ℕ) ∣ n+h i) ∧ (∀ p:T, ∀ i ∈ e p, (p:ℕ) ∣ n+h i):= by
   constructor
   · exact λ hh ↦ ⟨λ p i hi ↦ hh p i (Z8 _ hi),
       λ p i hi ↦ hh p i (Z5 _ hi)⟩
   · rintro ⟨hd, he⟩ p i hi
     exact (mem_unionF.mp hi).elim (hd p i) (he p i)
 unfold selRootWt
 by_cases hd:∀ p:T, ∀ i ∈ d p, (p:ℕ) ∣ n+h i
 · by_cases g6:∀ p:T, ∀ i ∈ e p, (p:ℕ) ∣ n+h i
   · rw [Qu hd, Qu g6, Qu (he.mpr ⟨hd, g6⟩), one_mul]
   · rw [Qu hd, Qk g6, Qk (λ h ↦ g6 (he.mp h).2), mul_zero]
 · rw [Qk hd, Qk (λ h ↦ hd (he.mp h).1), zero_mul]
def sieveObservable {ι:Type*} (h:ι → ℕ) (m:Option ι) (n:ℕ):ℝ :=
 m.elim 1 (λ i ↦ primeLog (n+h i))
def sieveObservedWt (h:ι → ℕ) (coeff:(T → Finset ι) → ℝ) (n:ℕ):ℝ :=
 ∑ d:T → Finset ι, coeff d*selRootWt h n d
lemma sum_observedMoment_expanded (h:ι → ℕ) (coeff:(T → Finset ι) → ℝ) (S:Finset ℕ) (m:Option ι) :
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
     rw [QW]
     refine sum_congr rfl (λ d _ ↦ ?_)
     rw [QW]
     refine sum_congr rfl (λ e _ ↦ ?_)
     rw [mul_sum]
def selMod {ι:Type*} [DecidableEq ι] {T:Finset ℕ} (W:ℕ) (d:T → Finset ι):ℕ :=
 W*subsetProd (selPrimes d)
lemma phi_selMod (hp:∀ p ∈ T, p.Prime) (f3:∀ p ∈ T, ¬ p ∣ W) (s:Finset T) :
   (W*subsetProd s).totient = W.totient*∏ p ∈ s, ((p:ℕ)-1):= by
 let e:T ↪ ℕ:= ⟨Subtype.val, Subtype.val_injective⟩
 have f8:subsetProd s = ∏ p ∈ s.map e, p:= by rw [Xu]; rfl
 have a1:∀ p ∈ s.map e, p.Prime:= by
   intro p pp
   obtain ⟨p, _, rfl⟩:= mem_map.mp pp
   exact hp p p.2
 have a2:W.Coprime (subsetProd s) :=
   Zb (λ p _ ↦ ((hp p p.2).coprime_iff_not_dvd.mpr (f3 p p.2)).symm)
 rw [Nat.totient_mul a2, f8, Nat.totient_eq_div_primeFactors_mul (∏ p ∈ s.map e, p),
   primeFactors_prod a1, Nat.div_self (ZF (λ p hp ↦ (a1 p hp).pos)),
   one_mul, Xu]
 rfl
lemma selMod_pos {ι:Type*} [DecidableEq ι] {W:ℕ} {T:Finset ℕ} (hW:0 < W) (hp:∀ p ∈ T, p.Prime) (d:T → Finset ι) :
   0 < selMod W d :=
 mul_posN hW (ZF (λ p _ ↦ (hp p p.2).pos))
def sieveTermError {ι:Type*} (h:ι → ℕ) (m:Option ι)
   (x y:ℝ) (q:ℕ):ℝ :=
 m.elim 2 (λ i ↦ worstAPError (y+h i) q+worstAPError (x+h i) q)
lemma sieveTermError_nonneg {ι:Type*} (h:ι → ℕ) (m:Option ι)
   (x y:ℝ) (q:ℕ):0 ≤ sieveTermError h m x y q:= by
 cases m with
 | none => norm_num [sieveTermError]
 | some i => exact Zl (worstAPError_nonneg _ _) (worstAPError_nonneg _ _)
lemma sieve_single_term_est {ι:Type*} [DecidableEq ι] {W ν:ℕ} (hW:0 < W) (h:ι → ℕ) (a2:∀ i, (ν+h i).Coprime W)
   {R x y:ℝ} (hx:0 ≤ x) (e6:x ≤ y) (ei:R ≤ x)
   (b1:∀ p ∈ sifted W R, Injective (λ i ↦ h i % p))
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
     (nonempty_iff_ne_emptyF.mpr (Qa.mp hp).2).choose
   have p6 (p:T) (hp:p ∈ P):iₚ p hp ∈ d p :=
     (nonempty_iff_ne_emptyF.mpr (Qa.mp hp).2).choose_spec
   let a:ℕ → ℕ:= λ p ↦
     if hp:p ∈ T then if hs:(⟨p, hp⟩:T) ∈ P then h (iₚ _ hs) else 0 else 0
   have ha (p:T) (hs:p ∈ P):a p = h (iₚ p hs):= by
     unfold a
     rw [dif_pos p.2, dif_pos hs]
   have hQ:Q = W*∏ p ∈ P.map e, p:= by
     rw [Xu]
     rfl
   obtain ⟨z, hz⟩:= exists_sieve_residue (ν:= ν) hW (P.map e)
     (λ p a3 ↦ by obtain ⟨p, _, rfl⟩:= mem_map.mp a3; exact hp p p.2)
     (λ p a3 ↦ by obtain ⟨p, _, rfl⟩:= mem_map.mp a3; exact hn p p.2) a
   rw [← hQ] at hz
   have i6:∀    n:ℕ,
       (∀ p:T, ∀ j ∈ d p, (p:ℕ) ∣ n+h j) ↔
         ∀ p ∈ P.map e, p ∣ n+a p:= by
     intro n
     constructor
     · intro hh p a3
       obtain ⟨p, hs, rfl⟩:= mem_map.mp a3
       change (p:ℕ) ∣ n+a p
       rw [ha p hs]
       exact hh p _ (p6 p hs)
     · intro hh p j hj
       have hs:p ∈ P:= Qa.mpr ⟨mem_univF _,
         λ h ↦ by simpa [h] using hj⟩
       have c8:= hh p (Finset.mem_map_of_mem _ hs)
       rw [ha p hs] at c8
       rwa [XB.mp (hg p).1 _ (p6 p hs) _ hj] at c8
   have b3:(∑   n ∈ I, selRootWt h n d*sieveObservable h m n) =
       ∑ n ∈ (IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ z [MOD Q]), sieveObservable h m n:= by
     have d1:I.filter (λ n ↦ ∀ p:T, ∀ j ∈ d p, (p:ℕ) ∣ n+h j) =
         (IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ z [MOD Q]):= by
       ext n
       simp only [I, mem_filter, i6, hz, and_assoc]
     simp only [selRootWt, ite_mul, one_mul, zero_mul]
     rw [← sum_filter, d1]
   have fv:(∏    p:T, pairMean (p:ℕ) m (d p) ∅) =
       ∏ p ∈ P, (m.elim (p:ℝ) (λ _ ↦ (p:ℝ)-1))⁻¹:= by
     rw [show P = univF.filter (λ p ↦ d p ≠ ∅) from rfl, QX]
     refine prod_congr rfl (λ p _ ↦ ?_)
     by_cases hu:d p = ∅
     · simp [hu, pairMean_empty]
     · have hc:(d p).card = 1:= le_antisymm (hg p).1
         (Xn.mpr (nonempty_iff_ne_emptyF.mpr hu))
       simp [pairMean, hu, hc, (hg p).2]
   rw [b3, fv]
   have o3:= selMod_pos hW hp d
   cases m with
   | none =>
     simp only [sieveObservable, sieveTermError, Option.elim_none, sum_const, nsmul_eq_mul, mul_one]
     have p1:(y-x)/(W:ℝ)*∏ p ∈ P, (↑(p:ℕ):ℝ)⁻¹ = (y-x)/(Q:ℝ):= by
       rw [prod_inv_distrib, div_eq_mul_inv, mul_assoc, ← mul_inv]
       congr 1
       simp only [Q, selMod, subsetProd, P, cast_mul, cast_prod]
     rw [p1]
     exact residueInterval_error hx e6 o3
   | some j =>
     simp only [sieveObservable, sieveTermError, Option.elim_some]
     have p1:(y-x)/(W.totient:ℝ)*∏ p ∈ P, ((↑(p:ℕ):ℝ)-1)⁻¹ =
         (y-x)/(Q.totient:ℝ):= by
       rw [prod_inv_distrib, div_eq_mul_inv, mul_assoc, ← mul_inv]
       congr 1
       rw [show Q = W*subsetProd P from rfl, phi_selMod hp hn,
         cast_mul, cast_prod]
       congr 1
       apply congrArg (λ x:ℝ ↦ (W.totient:ℝ)*x)
       exact prod_congr rfl (λ p _ ↦ by rw [cast_subN (hp p p.2).one_le, cast_one])
     rw [p1]
     apply primeResidueInterval_error hx e6 o3
     change (z+h j).Coprime Q
     rw [hQ]
     have mq:= (hz z).mp (ModEq.refl _)
     apply sieve_residue_shift_coprime _ (λ p a3 ↦ by
       obtain ⟨p, _, rfl⟩:= mem_map.mp a3
       exact hp p p.2) (λ p a3 ↦ by
       obtain ⟨p, _, rfl⟩:= mem_map.mp a3
       exact hn p p.2) a mq (a2 j)
     intro p hs
     obtain ⟨p, a3, rfl⟩:= mem_map.mp hs
     change a p % (p:ℕ) ≠ h j % (p:ℕ)
     rw [ha p a3]
     intro he
     have hj:iₚ p a3 = j:= b1 p p.2 he
     have hi:= p6 p a3
     rw [hj, ← (hg p).2, sieveMask_mem] at hi
     exact hi.1 rfl
 · obtain ⟨p, s9⟩:=    Xa.mp hg
   have b4:d p ≠ ∅:= by
     intro h
     apply s9
     rw [h]
     cases m <;> simp [sieveMask]
   have ck:pairMean (p:ℕ) m (d p) ∅ = 0:= by
     simp only [pairMean, Finset.union_empty, Qk b4]
     rw [Qk (λ hh ↦ s9 ⟨hh.1.le, hh.2⟩)]
   have a7:∑    n ∈ I, selRootWt h n d*sieveObservable h m n = 0:= by
     refine sum_eq_zero (λ n ct ↦ ?_)
     by_cases hs:∀ q:T, ∀ i ∈ d q, (q:ℕ) ∣ n+h i
     · rw [selRootWt, Qu hs, one_mul]
       have hc:(d p).card ≤ 1:= XB.mpr (λ i hi j hj ↦ by
         apply b1 p p.2
         exact Z4 n ((modEq_zero_iff_dvd.mpr (hs p i hi)).trans
           (modEq_zero_iff_dvd.mpr (hs p j hj)).symm))
       have ak:sieveMask m (d p) ≠ d p:= λ he ↦ s9 ⟨hc, he⟩
       cases m with
       | none => exact (ak rfl).elim
       | some j =>
         have hj:j ∈ d p:= by
           by_contra h
           exact ak (erase_eq_of_notMem h)
         have e4:= hs p j hj
         have be:x < (n:ℝ) :=
           (X8 hx).mp (memIocF.mp (Qa.mp ct).1).1
         have og:((p:ℕ):ℝ)  ≤ R :=
           (QH.mpr      (memIocF.mp (Z9                _ p.2)).2).trans
             (Q5       (by
               by_contra! j8
               have h0:= ZV.mpr (show R < 1 by linarith)
               have g3:= (memIocF.mp (Z9 _ p.2)).2
               have e9:= (hp p p.2).pos
               omega))
         have g4:(p:ℕ) < n+h j:= by
           have uj:(p:ℕ) < n:= by exact_mod_cast og.trans_lt (ei.trans_lt be)
           omega
         have bd:¬ (n+h j).Prime:= by
           intro a1
           rcases (Nat.dvd_prime a1).mp e4 with h1 | he
           · exact (hp p p.2).ne_one h1
           · omega
         exact Qk bd
     · rw [selRootWt, Qk hs, zero_mul]
   rw [a7, Zh (mem_univF p) ck, mul_zero, sub_zero, ZR]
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
 have e5:(∑ d:α × α, coeff d.1*coeff d.2*obs d) -
     (∑ d:α × α, coeff d.1*coeff d.2*pred d) = ∑ d:α × α, f d:= by
   rw [← sum_sub_distrib]
   exact sum_congr rfl (λ _ _ ↦ (mul_sub ..).symm)
 rw [e5, ← sum_subset (s₁:= S ×ˢ S) (s₂:= univF) (subset_univ _)]
 · calc
     _ ≤ ∑ d ∈ S ×ˢ S, |f d|:= Zc _ _
     _ ≤ ∑ d ∈ S ×ˢ S, B^2*err d:= by
       refine Qf (λ d _ ↦ ?_)
       simp only [f, abs_mul, pow_two]
       exact mul_le_mul (mul_le_mul (hc _) (hc _) (Qg _) hB) (he d) (Qg _)
         (Qe hB hB)
     _ = _:= (mul_sum ..).symm
 · intro d _ hd
   have a7:coeff d.1 = 0 ∨ coeff d.2 = 0:= by
     by_contra! hn
     exact hd (mem_productF.mpr ⟨Qa.mpr ⟨mem_univF _, hn.1⟩,
       Qa.mpr ⟨mem_univF _, hn.2⟩⟩)
   rcases a7 with h | h <;> simp [f, h]
lemma pairMean_union {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι) (d e:Finset ι) :
   pairMean p m d e = pairMean p m (d ∪ e) ∅:= by
 simp [pairMean]
def sieveModelMoment (W:ℕ) (R:ℝ) (y:(sifted W R → Finset ι) → ℝ) (m:Option ι):ℝ :=
 ∑ a:sifted W R → Finset ι × Finset ι, y (λ p ↦ (a p).1)*y (λ p ↦ (a p).2) *
   ∏ p:sifted W R, sieveKernel (p:ℕ) m (a p)
set_option maxHeartbeats 1500000 in
lemma sieve_observed_difference_le (hW:0 < W) (h:ι → ℕ) (a2:∀ i, (ν+h i).Coprime W)
   {R x y:ℝ} (hx:0 ≤ x) (e6:x ≤ y) (ei:R ≤ x)
   (b1:∀ p ∈ sifted W R, Injective (λ i ↦ h i % p))
   (a:(sifted W R → Finset ι) → ℝ)
   (m:Option ι) {B:ℝ} (hB:0 ≤ B)
   (i1:∀ d, |expandedSieveWt (λ p:sifted W R ↦ (p:ℕ)) a d| ≤ B) :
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
   have g6:(∏ p:T, pairMean (p:ℕ) m (de.1 p) (de.2 p)) =
       ∏ p:T, pairMean (p:ℕ) m (de.1 p ∪ de.2 p) ∅ :=
     prod_congr rfl (λ p _ ↦ pairMean_union _ _ _ _)
   rw [g6]
   exact sieve_single_term_est hW h a2 hx e6 ei b1 m _
 rw [sum_observedMoment_expanded, sieveModelMoment, ← expanded_modelMoment_eq_kernel]
 have y0:(∑ d:T → Finset ι, ∑ e:T → Finset ι, coeff d*coeff e*obs (d, e)) =
     ∑ de:(T → Finset ι) × (T → Finset ι), coeff de.1*coeff de.2*obs de :=
   (XA (λ (d e:T → Finset ι) ↦ coeff d*coeff e*obs (d, e))).symm
 have fr:F*(∑ d:T → Finset ι, ∑ e:T → Finset ι, coeff d*coeff e *
     ∏ p:T, pairMean (p:ℕ) m (d p) (e p)) =
     ∑ de:(T → Finset ι) × (T → Finset ι), coeff de.1*coeff de.2*pred de:= by
   rw [sum_prod_type]
   simp only [mul_sum]
   exact sum_congr rfl (λ d _ ↦ sum_congr rfl (λ e _ ↦ by unfold pred; ring))
 rw [y0, fr]
 exact wted_pair_discr coeff obs pred err hB i1 he
lemma selPrimes_of_union {ι:Type*} [DecidableEq ι] {T:Finset ℕ} (d e:T → Finset ι) :
   selPrimes (λ p ↦ d p ∪ e p) = selPrimes d ∪ selPrimes e:= by
 classical
 ext p
 simp [selPrimes, Finset.union_eq_empty]
 tauto
lemma sel_pair_sum_by_mod (hT:∀ p ∈ T, 0 < p) (S:Finset (T → Finset ι)) (W:ℕ) {R:ℝ}
   (hS:∀ d ∈ S, (subsetProd (selPrimes d):ℝ) ≤ R)
   (E:ℕ → ℝ) (hE:∀ q, 0 ≤ E q) :
   (∑ de ∈ S ×ˢ S, E (selMod W (λ p ↦ de.1 p ∪ de.2 p))) ≤
     ∑ s ∈ (univF:Finset (Finset T)).filter (λ s ↦ (subsetProd s:ℝ) ≤ R^2),
       ((Fintype.card (Finset ι × Finset ι):ℝ)^s.card)*E (W*subsetProd s):= by
 classical
 let P:((T → Finset ι) × (T → Finset ι)) → Finset T :=
   λ de ↦ selPrimes de.1 ∪ selPrimes de.2
 let Z:= (univF:Finset (Finset T)).filter (λ s ↦ (subsetProd s:ℝ) ≤ R^2)
 have f8:∀   de ∈ S ×ˢ S, P de ∈ Z:= by
   intro de qc
   obtain ⟨hd, he⟩:= mem_productF.mp qc
   have ai:= Qd (α:= ℝ) (subsetProd (selPrimes de.2))
   have hR := ai.trans (hS _ he)
   refine Qa.mpr ⟨mem_univF _, ?_⟩
   have hu:= (QH.mpr (selPrimes_union_value_le hT _ _) :
     ((subsetProd (P de):ℕ):ℝ) ≤
       ↑(subsetProd (selPrimes de.1)*subsetProd (selPrimes de.2)))
   rw [cast_mul] at hu
   exact hu.trans ((mul_le_mul (hS _ hd) (hS _ he) ai hR).trans_eq ((pow_two R).symm))
 simp only [selMod, selPrimes_of_union]
 rw [← Finset.sum_fiberwise_of_maps_to' f8 (λ s ↦ E (W*subsetProd s))]
 refine Qf (λ s _ ↦ ?_)
 let F:= (S ×ˢ S).filter (λ de ↦ P de = s)
 rw [sum_const, nsmul_eq_mul]
 apply mulRight_le _ (hE _)
 have f1:Injective   (λ de:F ↦
     λ p:s ↦ ((de.val.1 p, de.val.2 p):Finset ι × Finset ι)):= by
   intro de de' h
   apply Subtype.ext
   have hs := (Qa.mp de.2).2
   have u8 := (Qa.mp de'.2).2
   have a7 (de:(T → Finset ι) × (T → Finset ι)) (he:P de = s) {p:T}
       (hp:p ∉ s):de.1 p = ∅ ∧ de.2 p = ∅:= by
     have hh := he.symm ▸ hp
     constructor
     · by_contra hd
       exact hh (Z8 _ (Qa.mpr ⟨mem_univF _, hd⟩))
     · by_contra hd
       exact hh (Z5 _ (Qa.mpr ⟨mem_univF _, hd⟩))
   have ii (p:T):(de.val.1 p, de.val.2 p) = (de'.val.1 p, de'.val.2 p):= by
     by_cases hp:p ∈ s
     · exact congrFun h ⟨p, hp⟩
     · obtain ⟨h₁, h₂⟩:= a7 _ hs hp
       obtain ⟨h₃, h₄⟩:= a7 _ u8 hp
       rw [h₁, h₂, h₃, h₄]
   exact Prod.ext (funext (λ p ↦ congrArg Prod.fst (ii p)))
     (funext (λ p ↦ congrArg Prod.snd (ii p)))
 have c6:= Fintype.card_le_of_injective _ f1
 rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe] at c6
 exact_mod_cast c6
lemma subsetProd_injective (hp:∀ p ∈ T, p.Prime) :
   Injective (subsetProd (T:= T)):= by
 let e:T ↪ ℕ:= ⟨Subtype.val, Subtype.val_injective⟩
 have a1 (s:Finset T):∀ p ∈ s.map e, p.Prime:= by
   intro p pp
   obtain ⟨p, _, rfl⟩:= mem_map.mp pp
   exact hp p p.2
 have he (s:Finset T):(subsetProd s).primeFactors = s.map e:= by
   rw [show subsetProd s = ∏ p ∈ s.map e, p by rw [Xu]; rfl,
     primeFactors_prod (a1 s)]
 intro s t h
 apply XO e
 rw [← he, ← he, h]
lemma phi_moment_subsets_le (hW:0 < W) (hp:∀ p ∈ T, p.Prime) (f3:∀ p ∈ T, ¬ p ∣ W)
   (K:ℕ) (Z:Finset (Finset T)) :
   (∑ s ∈ Z, ((K:ℝ)^s.card)^2/((W*subsetProd s).totient:ℝ)) ≤
     (1/(W.totient:ℝ))*(∏ p:T, (1+localWt p))^(K^2):= by
 let w:T → ℝ:= λ p ↦ localWt p
 let z:T → ℝ:= λ p ↦ (K:ℝ)^2*w p
 have hφ:(0:ℝ) < W.totient:= cast_posN.mpr (Q6.mpr hW)
 have hw:∀ p:T, 0 ≤ w p:= λ p ↦ localWt_nonneg (hp p p.2)
 have he (s:Finset T):((K:ℝ)^s.card)^2/((W*subsetProd s).totient:ℝ) =
     (1/(W.totient:ℝ))*∏ p ∈ s, z p:= by
   rw [phi_selMod hp f3, cast_mul, cast_prod]
   have b2:(∏ p ∈ s, (((p:ℕ)-1:ℕ):ℝ)) = (∏ p ∈ s, (((p:ℕ):ℝ)-1)):= by
     refine prod_congr (rfl:s = s) (λ (p:T) _ ↦ ?_)
     rw [cast_subN (hp p p.2).one_le, cast_one]
   rw [b2]
   unfold z w localWt
   rw [prod_mul_distrib, prod_const, prod_inv_distrib,
     ← pow_mul, mul_comm s.card 2, pow_mul, div_eq_mul_inv, mul_inv, one_div]
   ring
 simp_rw [he, ← mul_sum]
 apply mulLeft_le _ (one_div_nonneg.mpr hφ.le)
 calc
   _ ≤ ∑ s:Finset T, ∏ p ∈ s, z p :=
     Qc                             (subset_univ _)
       (λ s _ _ ↦ QJ (λ p _ ↦ Qe (Qi _) (hw p)))
   _ = ∏ p:T, (1+z p):= by simpa only [XN] using (Xt (f:= z) univF).symm
   _ ≤ _:= by
     rw [← prod_pow]
     refine prod_le_prod (λ p _ ↦ Zl Ql (Qe (Qi _) (hw p))) (λ p _ ↦ ?_)
     have h:= one_add_mul_le_pow (a:= w p) (show -2 ≤ w p by linarith [hw p]) (K^2)
     simpa [z, ZX] using h
lemma wted_ap_sq_of_injection {α:Type*} (S:Finset α)
   (q:α → ℕ) (hq:Set.InjOn q S) (w:α → ℝ) {x:ℝ} (hx:2 ≤ x) {Q:ℕ}
   (hQ:(Q:ℝ) ≤ x) (f8:∀ s ∈ S, q s ∈ IccF 1 Q) :
   (∑ s ∈ S, w s*worstAPError x (q s))^2 ≤
     (∑ q ∈ IccF 1 Q, worstAPError x q)*((2*realLog x+1)*x) *
     ∑ s ∈ S, (w s)^2/((q s).totient:ℝ):= by
 classical
 let E:= worstAPError x
 have hE:∀ j, 0 ≤ E j:= worstAPError_nonneg x
 have hs:∑ s ∈ S, E (q s) ≤ ∑ j ∈ IccF 1 Q, E j:= by
   rw [← Zk hq]
   exact Qc
     (λ j hj ↦ by obtain ⟨s, hs, rfl⟩:= mem_imageF.mp hj; exact f8 s hs)
     (λ j _ _ ↦ hE j)
 have hg:∑ s ∈ S, (w s)^2*E (q s) ≤
     ((2*realLog x+1)*x)*∑ s ∈ S, (w s)^2/((q s).totient:ℝ):= by
   rw [mul_sum]
   refine Qf (λ s hs ↦ ?_)
   obtain ⟨hl, hu⟩:= memIccF.mp (f8 s hs)
   have h:= worstAPError_crude hx hl ((QH.mpr hu).trans hQ)
   exact (mulLeft_le h (Qi _)).trans_eq (by ring)
 calc
   _ ≤ (∑ s ∈ S, E (q s))*∑ s ∈ S, (w s)^2*E (q s):= by
     exact Z6 S (λ s _ ↦ hE (q s))
       (λ s _ ↦ Qe (Qi _) (hE (q s))) (λ s _ ↦ by ring_nf; exact Q2)
   _ ≤ _:= by
     rw [mul_assoc]
     exact mul_le_mul hs hg (sum_nonneg (λ s _ ↦ Qe (Qi _) (hE (q s))))
       (sum_nonneg (λ j _ ↦ hE j))
lemma wted_bv_algebra {d j:ℕ} (hx:0 ≤ x) (hl:1 ≤ l) (hC:0 ≤ C) (hD:0 ≤ D)
   (hA:0 ≤ A) (hB:0 ≤ B)
   (ha:A ≤ C*x/l^(d+2*j+1)) (hb:B ≤ D*l^d)
   (hz:z^2 ≤ A*((2*l+1)*x)*B) :
   z ≤ sqrtR (3*C*D)*(x/l^j):= by
 have dd:0 < l:= by linarith
 have iu:0 ≤ C*x/l^(d+2*j+1):= Qy (Qe hC hx) (by positivity)
 have hm:(2*l+1)*x ≤ 3*l*x:= mulRight_le (by linarith) hx
 have a6:z^2 ≤ (C*x/l^(d+2*j+1))*(3*l*x)*(D*l^d):= by
   apply hz.trans
   exact mul_le_mul (mul_le_mul ha hm (by positivity) iu) hb hB
     (Qe iu (by positivity))
 have he:(C*x/l^(d+2*j+1))*(3*l*x)*(D*l^d) =
     (3*C*D)*(x/l^j)^2:= by
   have oy:l^(2*j) = (l^j)^2:= by rw [← pow_mul, X7]
   rw [pow_add, pow_add, oy, pow_one, div_pow]
   field_simp
 rw [he] at a6
 have k9:0 ≤ 3*C*D:= by positivity
 have k6:0 ≤ sqrtR (3*C*D)*(x/l^j):= by positivity
 apply le_of_abs_le
 rw [← Qh k6, ← sq_le_sq]
 rw [mul_pow, QA k9]
 exact a6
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
 intro α S q w t D Q ht a9 rr hQ f1 f8 hD s3
 have ha:= h t ht Q hQ
 rw [rpow_natCast] at ha
 have qu:∑ q ∈ IccF 1 Q, worstAPError _ q ≤
     max C 0*t/(realLog t)^(d+2*j+1):= ha.trans
   (divRight_le (mulRight_le (le_max_left _ _) (by linarith)) (by positivity))
 exact wted_bv_algebra (show 0 ≤ t by linarith) a9 (le_max_right _ _) hD
   (sum_nonneg (λ _ _ ↦ worstAPError_nonneg _ _))
   (sum_nonneg (λ s _ ↦ Qy (Qi _) (Qd _)))
   qu s3 (wted_ap_sq_of_injection S q f1 w ht rr f8)
def coeffBound {α:Type*} [Fintype α] (c:α → ℝ):ℝ :=
 1+∑ a:α, |c a|
lemma coeffBound_pos {α:Type*} [Fintype α] (c:α → ℝ) :
   0 < coeffBound c:= by
 unfold coeffBound
 linarith [sum_nonneg (s:= (univF:Finset α)) (λ a _ ↦ Qg (c a))]
lemma abs_coeff_le_bound {α:Type*} [Fintype α] (c:α → ℝ) (a:α) :
   |c a| ≤ coeffBound c :=
 (Xc                   (λ   a _ ↦  Qg         (c a)) (mem_univF a)).trans
   (by unfold coeffBound; linarith)
def sieveEulerProduct (W:ℕ) (R:ℝ):ℝ :=
 ∏ p ∈ sifted W R, (1+localWt p)
lemma sieveEulerProduct_ge_one (W:ℕ) (R:ℝ):1 ≤ sieveEulerProduct W R :=
 Wm (λ p hp ↦ by linarith [localWt_nonneg (sifted_prime hp)])
lemma sieveEulerProduct_subtype (W:ℕ) (R:ℝ) :
   (∏ p:sifted W R, (1+localWt p)) = sieveEulerProduct W R :=
 (XY (sifted W R) (λ _ ↦ Iff.rfl) (λ p ↦ 1+localWt p)).symm
lemma exists_sieveEulerProduct_log_bound (hW:0 < W) :
   ∃ A:ℝ, 0 < A ∧ ∀ R:ℝ, 2 ≤ R → sieveEulerProduct W R ≤ A*realLog R:= by
 obtain ⟨C, hC⟩:= sifted_euler_product_le hW
 let ρ:= (W.totient:ℝ)/W
 have hρ:0 ≤ ρ:= by positivity
 let A:= 8*ρ+max C 0/realLog 2+1
 have io:0 < realLog 2:= log_posR (by norm_num)
 refine ⟨A, by dsimp [A]; positivity, λ R hR ↦ ?_⟩
 have hl:0 ≤ realLog R:= log_nonnegR (by linarith)
 have hc:max C 0 ≤ max C 0/realLog 2*realLog R:= by
   calc
     _ = max C 0/realLog 2*realLog 2:= (div_mul_cancel₀ _ io.ne').symm
     _ ≤ _:= mulLeft_le (Qw (by norm_num) hR)
       (Qy (le_max_right _ _) io.le)
 have hh:sieveEulerProduct W R ≤ 8*ρ*realLog R+C:= hC R hR
 dsimp [A]
 linarith [le_max_left C 0]
lemma eventual_sieveEulerProduct_le_scale (hW:0 < W) (hL:0 < L) :
   ∀ᶠ R:ℝ in atTop, sieveEulerProduct W R ≤ (9*(L:ℝ))*boxScale W L R:= by
 obtain ⟨C, hC⟩:= sifted_euler_product_le hW
 have hg:= (tendsto_boxScale_atTop (L:= 1) hW Nat.one_pos).eventually_ge_atTop C
 filter_upwards [eventually_ge_atTop (2:ℝ), hg] with R hR hc
 have i7:sieveEulerProduct W R ≤ 8*((W.totient:ℝ)/W)*realLog R+C:= hC R hR
 simp [boxScale] at hc
 have hl:(L:ℝ) ≠ 0:= Zp.mpr hL.ne'
 have he:9*(L:ℝ)*boxScale W L R = 9*((W.totient:ℝ)/W)*realLog R:= by
   unfold boxScale
   calc
     _ = 9*((((W.totient:ℝ)/W)*realLog R/L)*L):= by ring
     _ = _:= by rw [div_mul_cancel₀ _ hl]; ring
 rw [he]
 linarith only [hc, i7]
lemma normalized_error_bound {a b A U K C ε:ℝ} {n:ℕ} (hU:0 < U) (hA:0 ≤ A) (hK:0 ≤ K) (hC:0 ≤ C) (hε:0 ≤ ε)
   (h:|a-b| ≤ C*A^n*ε) (ss:A ≤ K*U) :
   |a/U^n-b/U^n| ≤ C*K^n*ε:= by
 rw [← sub_div, abs_div, Qq (pow_pos hU _), div_le_iff₀ (pow_pos hU _)]
 calc
   _ ≤ C*A^n*ε:= h
   _ ≤ C*(K*U)^n*ε :=
     mulRight_le (mulLeft_le (pow_le_pow_left₀ hA ss _) hC) hε
   _ = _:= by rw [mul_pow]; ring
lemma exists_sieve_model_approximation (hL:0 < L) (c:(ι → Fin L) → ℝ) {ε:ℝ} (hε:0 < ε) :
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
 have p0:Tendsto (λ D:ℕ ↦ B*(Real.exp (K/(D:ℝ))-1)) atTop (𝓝 0):= by
   have he:= Real.tendsto_exp_nhds_zero_nhds_one.comp ht
   simpa only [Wu, sub_self, mul_zero] using (he.sub (QY (x:= (1:ℝ)))).const_mul B
 obtain ⟨D, hD, b6⟩:= ((eventually_ge_atTop (2:ℕ)).and
   (p0.eventually (eventually_lt_nhds (show (0:ℝ) < ε/2 by linarith)))).exists
 refine ⟨D, hD, λ W hW rf ↦ ?_⟩
 apply eventually_all.mpr
 intro m
 let n:= sieveDegree m
 let U:= boxScale W L
 let Tail:= Real.exp (K/(D:ℝ))-1
 have o2:0 ≤ Tail:= QB.mpr (Real.one_le_exp_iff.mpr (by dsimp [K]; positivity))
 have hK:(1:ℝ) ≤ 9*(L:ℝ):= by
   have hh:(1:ℝ) ≤ L:= by exact_mod_cast hL
   linarith
 have hn:n ≤ Fintype.card ι+1:= by cases m <;> simp [n, sieveDegree]
 have ke:= tendsto_normalized_boxMoment hW c m
 have m9:∀ᶠ   R:ℝ in atTop,
     |boxMomentPoly c m (λ j ↦ boxMass W R j/U R) -
       boxMomentPoly c m (λ _ ↦ 1)| < ε/2:= by
   simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp ke _ (show (0:ℝ) < ε/2 by linarith)
 filter_upwards [eventually_gt_atTop (1:ℝ), eventual_sieveEulerProduct_le_scale hW hL, m9]
   with R hR hA gb
 have hU:0 < U R:= boxScale_pos hW hL hR
 have ri:0 < U R^n:= pow_pos hU _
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
 have h:= global_sieve_kernel_difference hD rf R m v (Qi C) hv
 have hd:(∑ z:T → Finset ι × Finset ι, v z *
     ∏ p:T, sieveDiagonal (localWt p) m (z p)) = boxMomentPoly c m (boxMass W R) :=
   diagonal_eq_boxMomentPoly hR.le c m
 rw [hd] at h
 have kf:|sieveModelMoment W R (boxArrayWt R c) m -
     boxMomentPoly c m (boxMass W R)| ≤ C^2*sieveEulerProduct W R^n*Tail:= h
 have fs:boxMomentPoly c m (λ j ↦ boxMass W R j/U R) =
     boxMomentPoly c m (boxMass W R)/U R^n:= by
   have he:boxMass W R = λ j:Fin L ↦ U R*(boxMass W R j/U R):= by
     funext j
     rw [mul_div_left_comm, div_self hU.ne', mul_one]
   have hm:= boxMomentPoly_scale c m (U R) (λ j ↦ boxMass W R j/U R)
   rw [← he] at hm
   exact (eq_div_iff ri.ne').mpr (by rw [mul_comm]; exact hm.symm)
 have a4:= normalized_error_bound hU (le_trans Ql (sieveEulerProduct_ge_one W R))
   (Ql.trans hK) (Qi C) o2 kf hA
 rw [← fs] at a4
 have cs:_ ≤ B*Tail:= a4.trans
   (mulRight_le (mulLeft_le (pow_le_pow_right₀ hK hn) (Qi C)) o2)
 have d2:= ZM
   (sieveModelMoment W R (boxArrayWt R c) m/U R^n)
   (boxMomentPoly c m (λ j ↦ boxMass W R j/U R))
   (boxMomentPoly c m (λ _ ↦ 1))
 exact d2.trans (by linarith only [cs, gb, b6])
def sieveRadius (X:ℝ):ℝ:= X^(1/8:ℝ)
lemma tendsto_sieveRadius:Tendsto sieveRadius atTop atTop :=
 tendsto_rpow_atTop (by norm_num)
lemma sieveRadius_sq {X:ℝ} (hX:0 ≤ X) :
   sieveRadius X^(2:ℕ) = X^(1/4:ℝ):= by
 unfold sieveRadius
 rw [← rpow_natCast, ← XD hX]
 norm_num
lemma eventually_sieveRadius_geometry :
   ∀ᶠ X:ℝ in atTop, 2 ≤ sieveRadius X ∧ sieveRadius X ≤ X/2:= by
 have m1:= (tendsto_rpow_atTop (y:= 7/8) (by norm_num)).eventually_ge_atTop 2
 filter_upwards [tendsto_sieveRadius.eventually_ge_atTop 2, m1, eventually_ge_atTop (0:ℝ)]
   with X hX a5 i3
 refine ⟨hX, (le_div_iff₀ (by norm_num:(0:ℝ) < 2)).mpr ?_⟩
 calc
   sieveRadius X*2 ≤ X^(1/8:ℝ)*X^(7/8:ℝ) :=
     mulLeft_le a5 (by exact zero_le_two.trans hX)
   _ = X:= by rw [← Real.rpow_add_of_nonneg i3 (by norm_num) (by norm_num)]; norm_num
lemma eventually_log_power_le_rpow (a:ℝ) {b c:ℝ} (hb:0 < b) (hc:0 < c) :
   ∀ᶠ t:ℝ in atTop, realLog t^a ≤ c*t^b:= by
 have ht:= (isLittleO_log_rpow_rpow_atTop a hb).bound hc
 filter_upwards [ht, eventually_ge_atTop (1:ℝ)] with t h z4
 have hn := log_nonnegR z4
 simpa only [XR (Qn hn _),
   XR (Qn (Ql.trans z4) _)] using h
lemma eventually_rpow_quarter_bv_range (hA:0 < A) :
   ∀ᶠ t:ℝ in atTop,
     A*t^(1/4:ℝ) ≤ t ∧ A*t^(1/4:ℝ) ≤ sqrtR t/realLog t^B:= by
 have h₁:= (tendsto_rpow_atTop (y:= 3/4) (by norm_num)).eventually_ge_atTop A
 have h₂:= eventually_log_power_le_rpow B (b:= 1/4) (by norm_num) (ZP.mpr hA)
 filter_upwards [h₁, h₂, eventually_gt_atTop (1:ℝ)] with t z4 u2 ht
 have u3:0 < t:= by linarith
 have a5:0 ≤ t^(1/4:ℝ):= Qn u3.le _
 constructor
 · calc
     A*t^(1/4:ℝ) ≤ t^(3/4:ℝ)*t^(1/4:ℝ) :=
       mulRight_le z4 a5
     _ = t:= by rw [← Qp u3]; norm_num
 · rw [le_div_iff₀ (Qr (log_posR ht) _), sqrt_eq_rpow]
   calc
     A*t^(1/4:ℝ)*realLog t^B ≤
         A*t^(1/4:ℝ)*(A⁻¹*t^(1/4:ℝ)) :=
       mulLeft_le u2 (Qe hA.le a5)
     _ = t^(1/4:ℝ)*t^(1/4:ℝ):= by rw [mul_mul_mul_comm, mul_inv_cancel₀ hA.ne', one_mul]
     _ = t^(1/2:ℝ):= by rw [← Qp u3]; norm_num
lemma quarter_growth_of_endpt {X t:ℝ} (hX:0 ≤ X) (ht:X/2 ≤ t) :
   sieveRadius X^(2:ℕ) ≤ 2*t^(1/4:ℝ):= by
 have p0:0 ≤ t:= by linarith
 rw [sieveRadius_sq hX]
 calc
   X^(1/4:ℝ) ≤ (2*t)^(1/4:ℝ) :=
     QG hX (by linarith) (by norm_num)
   _ = (2:ℝ)^(1/4:ℝ)*t^(1/4:ℝ):= QV (by norm_num) p0
   _ ≤ _:= by
     refine mulRight_le ?_ (Qn p0 _)
     conv_rhs => rw [← rpow_one (2:ℝ)]
     exact Qb (by norm_num) (by norm_num)
lemma tendsto_endpt {η:ℝ} (hη:0 < η) (c:ℕ) :
   Tendsto (λ X:ℝ ↦ η*X+(c:ℝ)) atTop atTop :=
 (tendsto_id.const_mul_atTop hη).atTop_add QY
lemma eventual_bv_sieve_cutoff (hW:0 < W) (B:ℝ) {η:ℝ}
   (hη:(1/2:ℝ) ≤ η) (c:ℕ) :
   ∀ᶠ X:ℝ in atTop,
     let t:= η*X+(c:ℝ)
     (⌊(W:ℝ)*sieveRadius X^(2:ℕ)⌋₊:ℝ) ≤ t ∧
     ⌊(W:ℝ)*sieveRadius X^(2:ℕ)⌋₊ ≤ ⌊sqrtR t/realLog t^B⌋₊:= by
 have mj:0 < η:= by linarith
 have rg:(0:ℝ) < W:= cast_posN.mpr hW
 have h:= (tendsto_endpt mj c).eventually
   (eventually_rpow_quarter_bv_range (B:= B) (show 0 < 2*(W:ℝ) by positivity))
 filter_upwards [h, eventually_ge_atTop (0:ℝ)] with X hQ hX
 let t:= η*X+(c:ℝ)
 have ht:X/2 ≤ t:= by
   dsimp [t]
   nlinarith [Qe (QB.mpr hη) hX, Qd (α:= ℝ) c]
 have a6:(W:ℝ)*sieveRadius X^(2:ℕ) ≤ (2*(W:ℝ))*t^(1/4:ℝ):= by
   have f0:= mulLeft_le (quarter_growth_of_endpt hX ht) rg.le
   simpa only [← mul_assoc, mul_comm (W:ℝ) 2] using f0
 have hf:(⌊(W:ℝ)*sieveRadius X^(2:ℕ)⌋₊:ℝ) ≤ (W:ℝ)*sieveRadius X^(2:ℕ) :=
   Q5 (by positivity)
 exact ⟨hf.trans (a6.trans hQ.1), ZU (hf.trans (a6.trans hQ.2))⟩
def sieveWtAt (W:ℕ) (R:ℝ) (c:(ι → Fin L) → ℝ) (h:ι → ℕ):ℕ → ℝ :=
 sieveObservedWt h (expandedSieveWt (λ p:sifted W R ↦ (p:ℕ)) (boxArrayWt R c))
def sieveInterval (W ν:ℕ) (X:ℝ):Finset ℕ :=
 (IocF ⌊X/2⌋₊ ⌊X⌋₊).filter (λ n ↦ n ≡ ν [MOD W])
def observedMomentAt (W ν:ℕ) (X:ℝ) (c:(ι → Fin L) → ℝ) (h:ι → ℕ) (m:Option ι):ℝ :=
 ∑ n ∈ sieveInterval W ν X, sieveWtAt W (sieveRadius X) c h n^2*sieveObservable h m n
lemma apply_observed_error (hW:0 < W) (h:ι → ℕ) (a2:∀ i, (ν+h i).Coprime W) {X:ℝ}
   (hX:0 ≤ X) (hR:1 ≤ sieveRadius X) (rn:sieveRadius X ≤ X/2)
   (b1:∀ p, p.Prime → ¬ p ∣ W → Injective (λ i ↦ h i % p))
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
 have hA:= (sieveEulerProduct_ge_one W R).trans' Ql
 have ha:∀ d, |expandedSieveWt (λ p:T ↦ (p:ℕ)) (boxArrayWt R c) d| ≤ C*A^Fintype.card ι:= by
   intro d
   change _ ≤ C*sieveEulerProduct W R^Fintype.card ι
   rw [← sieveEulerProduct_subtype W R]
   exact expandedSieveWt_abs_le (λ p hp ↦ (sifted_prime hp).two_le)
     (boxArrayWt R c) hC (λ a ↦ abs_tupleBoxWt_le hR c hC (abs_coeff_le_bound c) _) d
 have he:= sieve_observed_difference_le hW h a2 (show 0 ≤ X/2 by linarith)
   (show X/2 ≤ X by linarith) rn
   (λ p hp ↦ b1 p (sifted_prime hp) (sifted_not_dvd hp))
   (boxArrayWt R c) m (Qe hC (Q7 hA _)) ha
 dsimp only at he
 rw [show X-X/2 = X/2 by ring] at he
 exact he
lemma eventually_observed_none_error (hW:0 < W) (hL:0 < L) (h:ι → ℕ) (a2:∀ i, (ν+h i).Coprime W)
   (b1:∀ p, p.Prime → ¬ p ∣ W → Injective (λ i ↦ h i % p))
   (c:(ι → Fin L) → ℝ) (hc:∀ a, L < ∑ i, ((a i).val+1) → c a = 0) :
   ∀ᶠ X:ℝ in atTop,
     |observedMomentAt W ν X c h none -
       (X/2/(W:ℝ)) *
       sieveModelMoment W (sieveRadius X) (boxArrayWt (sieveRadius X) c) none| ≤ X:= by
 classical
 obtain ⟨A₀, x2, hA⟩:= exists_sieveEulerProduct_log_bound hW
 let k:= Fintype.card ι
 let C:= coeffBound c
 let K:= 2*C^2*A₀^(4*k)
 have hK:0 < K:= by
   have hC:0 < C:= coeffBound_pos c
   dsimp [K]
   positivity
 have a9:= eventually_log_power_le_rpow (↑(4*k:ℕ)) (b:= 1/2) (by norm_num) (ZP.mpr hK)
 filter_upwards [eventually_sieveRadius_geometry, eventually_ge_atTop (1:ℝ), a9] with X c5 hX n8
 let R:= sieveRadius X
 let A:= sieveEulerProduct W R
 let T:= sifted W R
 let coeff:= expandedSieveWt (λ p:T ↦ (p:ℕ)) (boxArrayWt R c)
 let S:Finset (T → Finset ι):= univF.filter (λ d ↦ coeff d ≠ 0)
 have r9:1 ≤ R:= Wd.trans c5.1
 have rp:0 ≤ R:= Ql.trans r9
 have fc:0 ≤ A:= Ql.trans (sieveEulerProduct_ge_one W R)
 have hp:∀ p ∈ T, Nat.Prime p:= λ p hp ↦ sifted_prime hp
 have i0:=     count_supported_sels (T:= T) (λ p a3  ↦ (hp p a3).two_le)  rp  S
   (λ   d hd ↦  expandedSieveWt_support (λ   p a3 ↦  (hp p a3).pos)
     (boxArrayWt R c) R (λ _ hr ↦ boxArrayWt_support (λ p a3 ↦ (hp p a3).pos)
       hL r9 c hc hr) (Qa.mp hd).2)
 rw [sieveEulerProduct_subtype] at i0
 have h9:= apply_observed_error hW h a2 (Ql.trans hX) r9 c5.2 b1 c none
 dsimp only at h9
 have b3:(∑ de ∈ S ×ˢ S, sieveTermError h none (X/2) X
     (selMod W (λ p ↦ de.1 p ∪ de.2 p))) = 2*(S.card:ℝ)^2:= by
   simp [sieveTermError, Option.elim_none, sum_const, nsmul_eq_mul, Finset.card_product]
   ring
 have h₁:= h9.trans (show (C*A^k)^2 *
     (∑ de ∈ S ×ˢ S, sieveTermError h none (X/2) X
       (selMod W (λ p ↦ de.1 p ∪ de.2 p))) ≤
     2*C^2*R^2*A^(4*k) by
     rw [b3]
     calc
       _ ≤ (C*A^k)^2*(2*(R*A^k)^2) :=
         mulLeft_le (mulLeft_le
           (pow_le_pow_left₀ (Qd _) i0 2) (by norm_num)) (Qi _)
       _ = _:= by rw [pow_mul]; ring)
 have t2:realLog R ≤ realLog X:= Qw (by linarith) (by linarith only [c5.2, hX])
 have fb:A ≤ A₀*realLog X:= (hA R c5.1).trans (mulLeft_le t2 x2.le)
 rw [rpow_natCast] at n8
 apply h₁.trans
 calc
   _ ≤ 2*C^2*R^2*(A₀*realLog X)^(4*k) :=
     mulLeft_le (pow_le_pow_left₀ fc fb _) (by positivity)
   _ = K*(R^2*realLog X^(4*k)):= by unfold K; rw [mul_pow]; ring
   _ ≤ K*(R^2*(K⁻¹*X^(1/2:ℝ))):= by exact mulLeft_le (mulLeft_le n8 (Qi _)) hK.le
   _ = X^(3/4:ℝ):= by
     rw [show R^2 = X^(1/4:ℝ) from sieveRadius_sq (by linarith)]
     calc
       _ = (K*K⁻¹)*(X^(1/4:ℝ)*X^(1/2:ℝ)):= by ring
       _ = _:= by rw [mul_inv_cancel₀ hK.ne', one_mul, ← Qp (by linarith)]; norm_num
   _ ≤ X:= (Qb hX (by norm_num:(3/4:ℝ) ≤ 1)).trans_eq (rpow_one _)
lemma bv_coeff_cancellation (hl:0 < l) (k:ℕ) :
   (C*(A*l)^k)^2*(D*(t/l^(2*k+2))) =
     ((C*A^k)^2*D)*(t/l^2):= by
 have he:l^(2*k) = (l^k)^2:= by rw [← pow_mul, X7]
 rw [mul_pow, pow_add, he]
 field_simp
 ring
lemma endpt_error_arith {X t l K:ℝ} (hX:0 ≤ X) (ht:0 ≤ t) (r2:t ≤ 2*X)
   (hl:1 ≤ l) (hK:0 ≤ K) (si:4*K ≤ l):K*(t/l^2) ≤ X/2:= by
 have dd:0 < l:= by linarith
 have v7:l ≤ l^2:= by nlinarith [Qe dd.le (QB.mpr hl)]
 rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos dd)]
 have h₁:= mulLeft_le r2 hK
 have h₂:= mulRight_le (si.trans v7) (show 0 ≤ X/2 by linarith)
 nlinarith only [h₁, h₂]
lemma eventually_endpt_wted_error (hW:0 < W) (hbv:HasBombieriVinogradov) (c:(ι → Fin L) → ℝ)
   {η:ℝ} (gw:(1/2:ℝ) ≤ η) (mi:η ≤ 1) (v:ℕ) :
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
 obtain ⟨A₀, x2, ey⟩:= exists_sieveEulerProduct_log_bound hW
 obtain ⟨B, Cbv, tx, a6⟩:= wted_ap_from_bv hbv d j
 let D:= (1/(W.totient:ℝ))*A₀^d
 have hD:0 ≤ D:= by dsimp [D]; positivity
 let N:= sqrtR (3*Cbv*D)
 let Tail:= (C*A₀^k)^2*N
 have o2:0 ≤ Tail:= by dsimp [Tail, N]; positivity
 have hη:0 < η:= by linarith
 have ht:= tendsto_endpt hη v
 have a9:= tendsto_log_atTop.comp ht
 filter_upwards [eventually_sieveRadius_geometry, eventually_ge_atTop ((v:ℝ)+1),
   eventual_bv_sieve_cutoff hW B gw v, ht.eventually_ge_atTop 2,
   a9.eventually_ge_atTop 1, a9.eventually_ge_atTop (4*Tail)] with X c5 hX t5 u2 t1 p5
 dsimp only [Function.comp_apply] at u2 t1 p5
 dsimp only
 let R:= sieveRadius X
 let T:= sifted W R
 let A:= sieveEulerProduct W R
 let t:ℝ:= η*X+v
 let Z:= (univF:Finset (Finset T)).filter (λ s ↦ (subsetProd s:ℝ) ≤ R^2)
 let Q:= ⌊(W:ℝ)*R^(2:ℕ)⌋₊
 let q:Finset T → ℕ:= λ s ↦ W*subsetProd s
 let w:Finset T → ℝ:= λ s ↦ (K:ℝ)^s.card
 have i3:0 ≤ X:= by linarith [Qd (α:= ℝ) v]
 have u3:0 ≤ t:= by linarith only [u2]
 have r2:t ≤ 2*X:= by
   dsimp only [t]
   have f0:= mulRight_le mi i3
   linarith only [f0, hX]
 have rm:R ≤ t:= c5.2.trans (by
   dsimp [t]
   nlinarith [Qe (QB.mpr gw) i3, Qd (α:= ℝ) v])
 have hA:0 ≤ A:= Ql.trans (sieveEulerProduct_ge_one W R)
 have s2:A ≤ A₀*realLog t:= (ey R c5.1).trans
   (mulLeft_le (Qw (by linarith only [c5.1]) rm) x2.le)
 have hp:∀ p ∈ T, p.Prime:= λ p hp ↦ sifted_prime hp
 have y2:∀ p ∈ T, ¬ p ∣ W:= λ p hp ↦ sifted_not_dvd hp
 have f1:Injective q:= λ s t he ↦
   subsetProd_injective hp (QU hW he)
 have f8:∀ s ∈ Z, q s ∈ IccF 1 Q:= by
   intro s hs
   have j5:0 < subsetProd s:= ZF (λ p _ ↦ (hp p p.2).pos)
   refine memIccF.mpr ⟨mul_posN hW j5, ZU ?_⟩
   rw [cast_mul]
   exact mulLeft_le (Qa.mp hs).2 (Qd W)
 have s3:= phi_moment_subsets_le hW hp y2 K Z
 rw [sieveEulerProduct_subtype] at s3
 have o8:∑     s ∈ Z, (w s)^2/((q s).totient:ℝ) ≤ D*realLog t^d :=
   s3.trans   (by
     calc
       _ ≤ (1/(W.totient:ℝ))*(A₀*realLog t)^d :=
         mulLeft_le (pow_le_pow_left₀ hA s2 _) (by positivity)
       _ = _:= by dsimp [D]; rw [mul_pow]; ring)
 have so:∑ s ∈ Z, w s*worstAPError t (q s) ≤ N*(t/(realLog t)^j) :=
   a6 Z q w u2 t1 t5.1 t5.2 f1.injOn f8 hD o8
 have hE:0 ≤ ∑ s ∈ Z, w s*worstAPError t (q s) :=
   sum_nonneg (λ s _ ↦ Qe (Q7 (Qd K) _) (worstAPError_nonneg _ _))
 have e7:(C*A^k)^2 ≤ (C*(A₀*realLog t)^k)^2 :=
   pow_le_pow_left₀ (Qe hC (Q7 hA _))
     (mulLeft_le (pow_le_pow_left₀ hA s2 _) hC) 2
 calc
   _ ≤ (C*(A₀*realLog t)^k)^2*(N*(t/(realLog t)^j)) :=
     mul_le_mul e7 so hE (Qi _)
   _ = Tail*(t/realLog t^2):= bv_coeff_cancellation (by linarith) k
   _ ≤ _:= endpt_error_arith i3 u3 r2 t1 o2 p5
lemma eventually_observed_some_error (hW:0 < W) (hL:0 < L) (hbv:HasBombieriVinogradov)
   (h:ι → ℕ) (a2:∀ i, (ν+h i).Coprime W)
   (b1:∀ p, p.Prime → ¬ p ∣ W → Injective (λ i ↦ h i % p))
   (c:(ι → Fin L) → ℝ) (hc:∀ a, L < ∑ i, ((a i).val+1) → c a = 0) (m:ι) :
   ∀ᶠ X:ℝ in atTop,
     |observedMomentAt W ν X c h (some m) -
       (X/2/(W.totient:ℝ)) *
       sieveModelMoment W (sieveRadius X) (boxArrayWt (sieveRadius X) c) (some m)| ≤ X:= by
 classical
 have p7:= eventually_endpt_wted_error hW hbv c (η:= 1) (by norm_num) Q2 (h m)
 have w3:= eventually_endpt_wted_error hW hbv c (η:= 1/2) Q2 (by norm_num) (h m)
 filter_upwards [eventually_sieveRadius_geometry, eventually_ge_atTop (0:ℝ), p7, w3]
   with X c5 hX p7 w3
 dsimp only at p7 w3
 let R:= sieveRadius X
 let T:= sifted W R
 let coeff:= expandedSieveWt (λ p:T ↦ (p:ℕ)) (boxArrayWt R c)
 let S:Finset (T → Finset ι):= univF.filter (λ d ↦ coeff d ≠ 0)
 let F:= (coeffBound c*sieveEulerProduct W R^Fintype.card ι)^2
 have r9:1 ≤ R:= Wd.trans c5.1
 have hp:∀ p ∈ T, Nat.Prime p:= λ p hp ↦ sifted_prime hp
 have hs:∀ d ∈ S, (subsetProd (selPrimes d):ℝ) ≤ R:= λ d hd ↦
   (expandedSieveWt_support (λ p a3 ↦ (hp p a3).pos)
     (boxArrayWt R c) R (λ _ hr ↦ boxArrayWt_support (λ p a3 ↦ (hp p a3).pos)
       hL r9 c hc hr) (Qa.mp hd).2).2
 have nn:= sel_pair_sum_by_mod (λ p a3 ↦ (hp p a3).pos) S W hs
   (worstAPError (X+h m)) (worstAPError_nonneg _)
 have nm:= sel_pair_sum_by_mod (λ p a3 ↦ (hp p a3).pos) S W hs
   (worstAPError (X/2+h m)) (worstAPError_nonneg _)
 have h9:= apply_observed_error hW h a2 hX r9 c5.2 b1 c (some m)
 dsimp only at h9
 refine h9.trans ?_
 change F*(∑ de ∈ S ×ˢ S,
   (worstAPError (X+h m) (selMod W (λ p ↦ de.1 p ∪ de.2 p)) +
   worstAPError (X/2+h m) (selMod W (λ p ↦ de.1 p ∪ de.2 p)))) ≤ X
 rw [sum_add_distrib, mul_add]
 rw [one_mul] at p7
 rw [show (1/2:ℝ)*X = X/2 by ring] at w3
 have hF:0 ≤ F:= Qi _
 have g1:= (mulLeft_le nn hF).trans p7
 have qi:= (mulLeft_le nm hF).trans w3
 linarith only [g1, qi]
def sieveMomentScale {ι:Type*} [Fintype ι] (W L:ℕ) (X:ℝ)
   (m:Option ι):ℝ :=
 (X/2/m.elim (W:ℝ) (λ _ ↦ (W.totient:ℝ))) *
   boxScale W L (sieveRadius X)^sieveDegree m
lemma sieveMomentScale_ratio {ι:Type*} [Fintype ι] {W L:ℕ} (hW:0 < W) (hL:0 < L) {X:ℝ} (hX:0 < X) (m:ι) :
   sieveMomentScale W L X (some m) =
   sieveMomentScale W L X (none:Option ι)*(realLog X/(8*(L:ℝ))):= by
 simp [sieveMomentScale, sieveDegree, Option.elim_some, Option.elim_none, pow_succ]
 have he:boxScale W L (sieveRadius X) =
     ((W.totient:ℝ)/W)*(realLog X/(8*(L:ℝ))):= by
   unfold boxScale sieveRadius
   rw [log_rpow hX]
   field_simp
 rw [he]
 field_simp
lemma combine_model_and_observed {e X α U a b c:ℝ} {d:ℕ} (hα:0 ≤ α) (hU:0 < U) (hX:X ≤ e*(α*U^d))
   (b0:|a-α*b| ≤ X) (qn:|b/U^d-c| ≤ e) :
   (c-2*e)*(α*U^d) ≤ a ∧ a ≤ (c+2*e)*(α*U^d):= by
 have iy:0 < U^d:= pow_pos hU _
 obtain ⟨hl, hu⟩:= QS.mp qn
 have d8:(c-e)*U^d ≤ b:= (le_div_iff₀ iy).mp (by linarith)
 have g5:b ≤ (c+e)*U^d:= (div_le_iff₀ iy).mp (by linarith)
 have kd:= mulLeft_le d8 hα
 have kk:= mulLeft_le g5 hα
 obtain ⟨qv, qt⟩:= QS.mp b0
 constructor <;> nlinarith only [kd, kk, qv, qt, hX]
lemma eventually_sieve_moment_between [Nonempty ι] {W ν L:ℕ} (hW:0 < W) (hL:0 < L) (hbv:HasBombieriVinogradov)
   (h:ι → ℕ) (a2:∀ i, (ν+h i).Coprime W)
   (b1:∀ p, p.Prime → ¬ p ∣ W → Injective (λ i ↦ h i % p))
   (c:(ι → Fin L) → ℝ) (hc:∀ a, L < ∑ i, ((a i).val+1) → c a = 0) {ε:ℝ} (hε:0 < ε)
   (cx:∀ᶠ     R:ℝ in atTop, ∀ m:Option ι,
     |sieveModelMoment W R (boxArrayWt R c) m/boxScale W L R^sieveDegree m -
       boxMomentPoly c m (λ _ ↦ 1)| ≤ ε) :
   ∀ᶠ X:ℝ in atTop, ∀ m:Option ι,
     (boxMomentPoly c m (λ _ ↦ 1)-2*ε)*sieveMomentScale W L X m
       ≤ observedMomentAt W ν X c h m ∧
     observedMomentAt W ν X c h m
       ≤ (boxMomentPoly c m (λ _ ↦ 1)+2*ε)*sieveMomentScale W L X m:= by
 let U:ℝ → ℝ:= λ X ↦ boxScale W L (sieveRadius X)
 have hU:= (tendsto_boxScale_atTop hW hL).comp tendsto_sieveRadius
 have y0:∀ᶠ   X:ℝ in atTop, ∀ m:Option ι,
     |observedMomentAt W ν X c h m -
       (X/2/m.elim (W:ℝ) (λ _ ↦ (W.totient:ℝ))) *
         sieveModelMoment W (sieveRadius X) (boxArrayWt (sieveRadius X) c) m| ≤ X:= by
   apply eventually_all.mpr
   intro m
   cases m with
   | none => exact eventually_observed_none_error hW hL h a2 b1 c hc
   | some m => exact eventually_observed_some_error hW hL hbv h a2 b1 c hc m
 filter_upwards [eventually_gt_atTop (0:ℝ), tendsto_sieveRadius.eventually cx,
   hU.eventually_ge_atTop (1:ℝ), hU.eventually_ge_atTop (2*(W:ℝ)/ε), y0]
   with X hX hb ix rh ha
 intro m
 let P:= m.elim (W:ℝ) (λ _ ↦ (W.totient:ℝ))
 have hP:0 < P:= by
   cases m
   · exact cast_posN.mpr hW
   · exact cast_posN.mpr (Q6.mpr hW)
 have rx:P ≤ (W:ℝ):= by
   cases m
   · exact Q2
   · exact QH.mpr (Nat.totient_le W)
 have ko:1 ≤ sieveDegree m:= by
   have hk:= XL.mpr (inferInstance:Nonempty ι)
   unfold sieveDegree
   omega
 have gn:0 < U X:= lt_of_lt_of_le zero_lt_one ix
 have a5:U X ≤ U X^sieveDegree m :=
   (pow_one (U X)).symm.trans_le (pow_le_pow_right₀ ix ko)
 have fe:2*P ≤ ε*U X^sieveDegree m:= by
   have h₁:2*(W:ℝ) ≤ U X*ε:= (div_le_iff₀ hε).mp rh
   have h₂:= mulRight_le a5 hε.le
   have h₃:= mulLeft_le rx (by norm_num:(0:ℝ) ≤ 2)
   linarith only [h₁, h₂, h₃]
 have hα:0 ≤ X/2/P:= Qy
   (Qy hX.le (show (0:ℝ) ≤ 2 by norm_num)) hP.le
 have rb:X  ≤ ε*(X/2/P*U X^sieveDegree m):= by
   have hh:= mulLeft_le fe hα
   have he:X/2/P*(2*P) = X:= by
     calc
       _ = (X/2*2/P)*P:= by ring
       _ = X/2*2:= div_mul_cancel₀ _ hP.ne'
       _ = X:= by ring
   rw [he] at hh
   exact hh.trans_eq (by ring)
 exact combine_model_and_observed hα gn rb (ha m) (hb m)
lemma maynard_moment_gap_algebra {r I J L s ℓ b c:ℝ} (hr:0 ≤ r) (hI:0 < I) (hL:0 < L) (hs:0 < s) (hℓ:0 < ℓ)
   (hJ:128*(r+1)*I < J/L) (hb:b ≤ 2*I*s)
   (hc:(J/2)*(s*(ℓ/(8*L))) ≤ c) :
   r*(2*ℓ)*b < c:= by
 have m8 := mul_pos hs hℓ
 have hj:4*r*I < (J/L)/16:= by nlinarith only [hJ, hI, Qe hr hI.le]
 have hh:= mul_lt_mul_of_pos_right hj m8
 have he:(J/L)/16*(s*ℓ) = (J/2)*(s*(ℓ/(8*L))):= by ring
 calc
   _ ≤ (r*(2*ℓ))*(2*I*s) :=
     mulLeft_le hb (Qe hr (by positivity))
   _ = (4*r*I)*(s*ℓ):= by ring
   _ < (J/2)*(s*(ℓ/(8*L))):= hh.trans_eq he
   _ ≤ _:= hc
lemma small_error_budget {I:ℝ} (hI:0 < I) :
   ∃ ε:ℝ, 0 < ε ∧ 2*ε ≤ I ∧ (k:ℝ)*(2*ε) ≤ I/2:= by
 have hk:(0:ℝ) ≤ k:= Qd k
 let ε:= I/(4*((k:ℝ)+1))
 have c2:(0:ℝ) < 4*((k:ℝ)+1):= by linarith
 refine ⟨ε, div_pos hI c2, ?_, ?_⟩
 · change 2*(I/(4*((k:ℝ)+1))) ≤ I
   rw [← mul_div_assoc, div_le_iff₀ c2]
   nlinarith [Qe hk hI.le]
 · change (k:ℝ)*(2*(I/(4*((k:ℝ)+1)))) ≤ I/2
   rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ c2]
   ring_nf
   linarith
end MaynardH2
end
namespace MaynardH2
open Finset
variable {k W ν p : ℕ} {X R : ℝ}
lemma crt_count (hX : 0 ≤ X) {Q m : ℕ} (hQ : 0 < Q) (hm : 0 < m)
    (hc : Q.Coprime m) (y a : ℕ) :
    |((((Ioc ⌊X/2⌋₊ ⌊X⌋₊).filter (λ n ↦ n ≡ y [MOD Q] ∧ n ≡ a [MOD m])).card : ℝ)
      - (X-X/2)/(Q*m : ℝ))| ≤ 2 := by
  obtain ⟨b,hb,ha⟩ := Nat.chineseRemainder hc y a
  have equiv (n : ℕ) : (n ≡ y [MOD Q] ∧ n ≡ a [MOD m]) ↔ n ≡ b [MOD Q*m] := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
    exact ⟨λ h ↦ ⟨h.1.trans hb.symm,h.2.trans ha.symm⟩,
      λ h ↦ ⟨h.1.trans hb,h.2.trans ha⟩⟩
  simp_rw [equiv]
  rw [← Nat.cast_mul]
  exact residueInterval_error (by positivity) (by linarith) (Nat.mul_pos hQ hm)
set_option maxHeartbeats 650000 in
lemma term_compare (hW : 0 < W) (hX : 0 ≤ X) (hp : p.Prime) (v5 : ¬p ∣ W)
    (h : Fin k → ℕ) (d : sifted W R → Finset (Fin k)) (a b : ℕ)
    (ha : ∀ i, ¬ p ∣ a + h i) (hb : ∀ i, ¬ p ∣ b + h i) :
    |(∑ n ∈ (sieveInterval W ν X).filter (λ n ↦ n ≡ a [MOD p^2]), selRootWt h n d) -
      (∑ n ∈ (sieveInterval W ν X).filter (λ n ↦ n ≡ b [MOD p]), selRootWt h n d)/(p:ℝ)| ≤ 4 := by
  classical
  let T := sifted W R
  let ok (n : ℕ) := ∀ q : T, ∀ i ∈ d q, (q:ℕ) ∣ n+h i
  by_cases hy : ∃ y : ℕ, y ≡ ν [MOD W] ∧ ok y ∧ ∀ i, ¬p ∣ y+h i
  · obtain ⟨y,hy,ho,gc⟩ := hy
    let P := selPrimes d
    let Q := W * ∏ q ∈ P, (q:ℕ)
    have prime (q : T) : Nat.Prime q.val := sifted_prime q.2
    have hQ : 0 < Q := Nat.mul_pos hW (ZF (λ q _ ↦ (prime q).pos))
    have hw : W.Coprime (∏ q ∈ P, (q:ℕ)) :=
      Zb λ q _ ↦ ((prime q).coprime_iff_not_dvd.mpr (sifted_not_dvd q.2)).symm
    have hc : Q.Coprime p := by
      apply Xy.mpr
      refine ⟨(hp.coprime_iff_not_dvd.mpr v5).symm,Nat.Coprime.prod_left ?_⟩
      intro q hq
      apply (ZN (prime q) hp).mpr
      obtain ⟨i,hi⟩ := Zi.mpr (Qa.mp hq).2
      intro he
      exact gc i (he ▸ ho q i hi)
    have same (n : ℕ) : n ≡ y [MOD Q] ↔ n ≡ ν [MOD W] ∧ ok n := by
      unfold Q
      rw [← Nat.modEq_and_modEq_iff_modEq_mul hw, modEq_prod_iff P Subtype.val
        (λ   i _ j _ d9 ↦  (ZN                 (prime i) (prime j)).mpr
          (λ e ↦ d9 (Subtype.ext e)))]
      constructor
      · rintro ⟨bu,he⟩
        refine ⟨bu.trans hy,?_⟩
        intro q i hi
        have hq : q ∈ P := Qa.mpr ⟨mem_univ _,(nonempty_iff_ne_empty.mp ⟨i,hi⟩)⟩
        exact (((he q hq).add_right (h i)).dvd_iff (dvd_refl _)).mpr (ho q i hi)
      · rintro ⟨bu,hn⟩
        refine ⟨bu.trans hy.symm,?_⟩
        intro q hq
        obtain ⟨i,hi⟩ := Zi.mpr (Qa.mp hq).2
        exact QI (h i) ((Nat.modEq_zero_iff_dvd.mpr (hn q i hi)).trans
          (Nat.modEq_zero_iff_dvd.mpr (ho q i hi)).symm)
    have count (m c : ℕ) (hm : 0 < m) (qh : Q.Coprime m) :
        |(∑ n ∈ (sieveInterval W ν X).filter (λ n ↦ n ≡ c [MOD m]), selRootWt h n d) -
          (X-X/2)/(Q*m : ℝ)| ≤ 2 := by
      let U := (sieveInterval W ν X).filter (λ n ↦ n ≡ c [MOD m])
      have eq : U.filter ok =
          (Ioc ⌊X/2⌋₊ ⌊X⌋₊).filter (λ n ↦ n ≡ y [MOD Q] ∧ n ≡ c [MOD m]) := by
        ext n
        simp only [U,sieveInterval,mem_filter,same]
        exact ⟨λ e ↦ ⟨e.1.1.1,⟨e.1.1.2,e.2⟩,e.1.2⟩,
          λ e ↦ ⟨⟨⟨e.1,e.2.1.1⟩,e.2.2⟩,e.2.1.2⟩⟩
      have total : (∑ n ∈ U, selRootWt h n d) = ((U.filter ok).card : ℝ) := by
        rw [← Finset.sum_boole ok U]
        refine sum_congr rfl (λ n _ ↦ ?_)
        by_cases hn : ok n
        · exact (Qu hn : selRootWt h n d = 1).trans (Qu hn).symm
        · exact (Qk hn : selRootWt h n d = 0).trans (Qk hn).symm
      change |(∑ n ∈ U, selRootWt h n d) - _| ≤ _
      rw [total, eq]
      exact crt_count hX hQ hm qh y c
    have h₁ := count (p^2) a (pow_pos hp.pos _) (hc.pow_right 2)
    have h₂ := count p b hp.pos hc
    have ob : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
    have divabs (x : ℝ) : |x| / (p:ℝ) = |x/p| := by
      rw [abs_div, Qh (Qd (α:=ℝ) p)]
    have c8 := (Xr h₂ (Qd (α:=ℝ) p)).trans
      (div_le_self (by norm_num : (0:ℝ) ≤ 2) ob)
    rw [divabs, sub_div, div_div, mul_assoc (Q:ℝ), ← pow_two] at c8
    rw [ZX] at h₁
    rw [QS] at h₁ c8 ⊢
    constructor <;> linarith only [h₁.1,h₁.2,c8.1,c8.2]
  · have zero (m c : ℕ) (hd : p ∣ m) (hf : ∀ i, ¬p ∣ c+h i) :
        (∑ n ∈ (sieveInterval W ν X).filter (λ n ↦ n ≡ c [MOD m]), selRootWt h n d) = 0 := by
      refine sum_eq_zero (λ n hn ↦ ?_)
      obtain ⟨hi,h6⟩ := Qa.mp hn
      refine Qk (λ ho ↦ hy ⟨n,(Qa.mp hi).2,ho,?_⟩)
      intro i dp
      exact hf i ((((h6.of_dvd hd).add_right (h i)).dvd_iff (dvd_refl _)).mp dp)
    rw [zero _ _ (Z3 p (by decide : 2 ≠ 0)) ha, zero _ _ (dvd_refl p) hb]
    norm_num
end MaynardH2
namespace MaynardH2
open Finset
noncomputable section
variable {k p W ν : ℕ} {X R : ℝ}
def mass (I : Finset ℕ) (u : ℕ → ℝ) (m a : ℕ) : ℝ :=
  ∑ n ∈ I.filter (λ n ↦ n ≡ a [MOD m]), u n ^ 2
def pairCost {α : Type} [Fintype α] (f : α → ℝ) (B : ℝ) : ℝ := by
  classical
  exact 4 * B^2 * ((univ.filter λ d ↦ f d ≠ 0).card : ℝ)^2
lemma pair_compare (hW : 0 < W) (hX : 0 ≤ X) (hp : p.Prime) (v5 : ¬p ∣ W)
    (h : Fin k → ℕ) (f : (sifted W R → Finset (Fin k)) → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hc : ∀ d, |f d| ≤ B) (a b : ℕ)
    (ha : ∀ i, ¬ p ∣ a + h i) (hb : ∀ i, ¬ p ∣ b + h i) :
    mass (sieveInterval W ν X) (sieveObservedWt h f) (p^2) a ≤
      mass (sieveInterval W ν X) (sieveObservedWt h f) p b / p + pairCost f B := by
  classical
  let A := sifted W R → Finset (Fin k)
  let I := sieveInterval W ν X
  let C (m r : ℕ) (e : A × A) := ∑ n ∈ I.filter (λ n ↦ n ≡ r [MOD m]),
    selRootWt h n (λ q ↦ e.1 q ∪ e.2 q)
  have expand (m r : ℕ) : mass I (sieveObservedWt h f) m r =
      ∑ e : A × A, f e.1 * f e.2 * C m r e := by
    have e := sum_observedMoment_expanded h f (I.filter (λ n ↦ n ≡ r [MOD m])) none
    simp only [sieveObservable,Option.elim_none,mul_one] at e
    rw [Fintype.sum_prod_type]
    exact e
  have aux := wted_pair_discr f (C (p^2) a) (λ e ↦ C p b e / p) (λ _ ↦ 4) hB hc
    (λ e ↦ term_compare (ν := ν) hW hX hp v5 h (λ q ↦ e.1 q ∪ e.2 q) a b ha hb)
  simp only [← mul_div_assoc, ← Finset.sum_div, sum_const, nsmul_eq_mul,
    card_product, Nat.cast_mul] at aux
  apply sub_le_iff_le_add'.mp
  rw [expand,expand]
  exact (XI _).trans (aux.trans_eq (by unfold pairCost; ring))
private lemma avg {m c e u p : ℝ} (hp : 0 < p) (hc : p ≤ 2*c) (hu : 0 ≤ u)
    (h : c*m ≤ u/p + c*e) : m ≤ 2*(p⁻¹)^2*u + e := by
  by_cases he : m ≤ e
  · exact he.trans (XC (by positivity))
  have ht := Qj hc (QB.mpr (le_of_not_ge he))
  have hs : p*(m-e) ≤ 2*u/p := by rw [mul_div_assoc]; linarith only [ht,h]
  have hh := (le_div_iff₀ hp).mp hs
  rw [← sub_le_iff_le_add, show 2*(p⁻¹)^2*u = 2*u/p^2 by ring, le_div_iff₀ (by positivity)]
  linarith only [hh]
lemma mass_square (I : Finset ℕ) (u : ℕ → ℝ) (h : Fin k → ℕ) (hp : p.Prime)
    (ee : 2*k ≤ p) (a : ℕ) (E : ℝ)
    (comp : ∀ b : ℕ, (∀ i, ¬p ∣ b+h i) → mass I u (p^2) a ≤ mass I u p b / p + E) :
    mass I u (p^2) a ≤ 2*((p:ℝ)⁻¹)^2*(∑ n ∈ I, u n^2) + E := by
  let bad := univ.image λ i ↦ ((p-1)*h i)%p
  let G := range p \ bad
  have cg : p ≤ 2*G.card := by
    have hj := card_sdiff_add_card_inter (range p) bad
    have hk : bad.card ≤ k := card_image_le.trans (by simp)
    have hu := (card_le_card (inter_subset_right (s₁ := range p) (s₂ := bad))).trans hk
    rw [card_range] at hj
    unfold G
    omega
  have good (b : ℕ) (hb : b ∈ G) (i : Fin k) : ¬p ∣ b+h i := by
    obtain ⟨qk,ql⟩ := mem_sdiff.mp hb
    have hd : p ∣ (p-1)*h i+h i := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Zm hp.one_le]
      exact dvd_mul_right _ _
    intro he
    have h6 := QI (h i)
      ((Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr he).symm)
    exact ql (mem_image.mpr ⟨i,mem_univ _, Eq.trans h6 (Zd (mem_range.mp qk))⟩)
  have total : ∑ b ∈ G, mass I u p b ≤ ∑ n ∈ I, u n ^ 2 := by
    have sub : G ⊆ range p := sdiff_subset
    refine (Qc (f := mass I u p) sub
      (λ b _ _ ↦ sum_nonneg λ _ _ ↦ Qi _)).trans_eq ?_
    rw [← sum_fiberwise_of_maps_to (g := λ n ↦ n%p)
      (λ n (_ : n ∈ I) ↦ mem_range.mpr (Nat.mod_lt n hp.pos)) (λ n ↦ u n^2)]
    exact sum_congr rfl λ b hb ↦ by simp only [mass,Nat.ModEq,Zd (mem_range.mp hb)]
  have hc := Qf (s := G) λ b hb ↦ comp b (good b hb)
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← sum_div, sum_const, nsmul_eq_mul] at hc
  exact avg (by exact_mod_cast hp.pos) (by exact_mod_cast cg) (sum_nonneg λ _ _ ↦ Qi _)
    (hc.trans (add_le_add_left (Xr total (by positivity)) _))
end
end MaynardH2
namespace MaynardH2
open Finset
open scoped Classical
lemma union_mass {α : Type} (A : Finset α) (I : Finset ℕ) (u : ℕ → ℝ)
    (P : ℕ → Prop) (Q : α → ℕ → Prop) [DecidablePred P] [∀ a, DecidablePred (Q a)]
    (cov : ∀ n ∈ I, P n → ∃ a ∈ A, Q a n) :
    ∑ n ∈ I.filter P, u n^2 ≤ ∑ a ∈ A, ∑ n ∈ I.filter (Q a), u n^2 := by
  simp only [sum_filter]
  rw [QW]
  apply Qf
  intro n hn
  have pos (a : α) (_ : a ∈ A) : 0 ≤ if Q a n then u n^2 else 0 := by split <;> positivity
  split
  · rename_i h
    obtain ⟨a,ha,hq⟩ := cov n hn h
    simpa only [Qu hq] using Xc pos ha
  · exact sum_nonneg pos
variable {X : ℝ} {k D : ℕ}
lemma one_shift (I : Finset ℕ) (u : ℕ → ℝ) (h : Fin k → ℕ)
    (z : ℕ) (hX : 0 ≤ X) (hi : ∀ n ∈ I, 0 < n ∧ (n:ℝ) ≤ X) (hz : (z:ℝ) ≤ X)
    (hD : 0 < D) (ee : 2*k ≤ D)
    (sep : ∀ i, h i ≤ D ∧ z ≤ D ∧ h i ≠ z)
    (pres : ∀ n ∈ I, ∀ p ≤ D, Nat.Prime p → ¬p^2 ∣ n+z)
    (comp : ∀ p : ℕ, p.Prime → D < p → ∀ a b : ℕ,
      (∀ i, ¬p ∣ a+h i) → (∀ i, ¬p ∣ b+h i) →
      mass I u (p^2) a ≤ mass I u p b / p + 4 * Real.sqrt X) :
    (∑ n ∈ I.filter (λ n ↦ ¬Squarefree (n+z)), u n^2) ≤
      2*(D:ℝ)⁻¹*(∑ n ∈ I, u n^2) + 8*X := by
  let L := ⌊Real.sqrt (2*X)⌋₊
  let P := (Ioc D L).filter Nat.Prime
  have cov (n : ℕ) (hn : n ∈ I) (hs : ¬Squarefree (n+z)) : ∃ p ∈ P, p^2 ∣ n+z := by
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p,hp,hd⟩ := hs
    rw [← pow_two] at hd
    have hu : (p:ℝ)^2 ≤ (n:ℝ)+z := by
      exact_mod_cast Nat.le_of_dvd (Nat.add_pos_left (hi n hn).1 z) hd
    exact ⟨p,Qa.mpr ⟨mem_Ioc.mpr
      ⟨lt_of_not_ge λ he ↦ pres n hn p he hp hd,
        ZU (Real.le_sqrt_of_sq_le (by linarith only [hu,hz,(hi n hn).2]))⟩,hp⟩,hd⟩
  let U := ∑ n ∈ I, u n^2
  have hu : 0 ≤ U := sum_nonneg λ _ _ ↦ Qi _
  have bound (p : ℕ) (hp : p ∈ P) :
      (∑ n ∈ I.filter (λ n ↦ p^2 ∣ n+z), u n^2) ≤ 2*((p:ℝ)⁻¹)^2*U + 4*Real.sqrt X := by
    obtain ⟨hm,hp⟩ := Qa.mp hp
    have lt := (mem_Ioc.mp hm).1
    let a := (p^2-1)*z
    have ha : p^2 ∣ a+z := by
      unfold a
      rw [← Nat.succ_mul,Nat.succ_eq_add_one,Zm (show 1 ≤ p^2 by
        exact Nat.one_le_pow _ _ hp.pos)]
      exact dvd_mul_right _ _
    have ok (i : Fin k) (hd : p ∣ a+h i) : False := by
      have i2 := (Z3 p (by decide : 2 ≠ 0)).trans ha
      have hg := Z4 a
        ((Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr i2).symm)
      obtain ⟨dp,o6,b4⟩ := sep i
      exact b4 (hg.eq_of_lt_of_lt (dp.trans_lt lt) (o6.trans_lt lt))
    have sub : I.filter (λ n ↦ p^2 ∣ n+z) ⊆ I.filter (λ n ↦ n ≡ a [MOD p^2]) := by
      intro n hn
      obtain ⟨hn,hz⟩ := Qa.mp hn
      exact Qa.mpr ⟨hn, QI z
        ((Nat.modEq_zero_iff_dvd.mpr hz).trans (Nat.modEq_zero_iff_dvd.mpr ha).symm)⟩
    refine (Qc sub (λ _ _ _ ↦ Qi _)).trans ?_
    exact mass_square I u h hp (ee.trans lt.le) a _
      (λ b ↦ comp p hp lt a b ok)
  have tail : ∑ p ∈ P, ((p:ℝ)⁻¹)^2 ≤ (D:ℝ)⁻¹ :=
    (Qc                             (QK            _ _) (λ   _ _ _ ↦  Qi        _)).trans
      (sum_inv_square_Ioc_le D L hD)
  have kg : (P.card:ℝ) ≤ 2*Real.sqrt X := by
    have hl : P.card ≤ L := (Zg _ _).trans (by rw [Nat.card_Ioc]; omega)
    refine (QH.mpr hl).trans ((Q5 (by positivity : (0:ℝ) ≤ Real.sqrt (2*X))).trans ?_)
    rw [ZK (by norm_num : (0:ℝ) ≤ 2)]
    gcongr
    nlinarith [QA (by norm_num : (0:ℝ) ≤ 2)]
  refine (union_mass P I u _ (λ p n ↦ p^2 ∣ n+z) cov).trans ((Qf bound).trans ?_)
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul]
  refine add_le_add (Qj (Q1 tail (by norm_num)) hu) ?_
  exact (Qj kg (by positivity : 0 ≤ 4*Real.sqrt X)).trans_eq
    (by nlinarith only [QA hX])
lemma square_loss (I : Finset ℕ) (u : ℕ → ℝ) (h : Fin k → ℕ) (Z : Finset ℕ)
    (hX : 0 ≤ X) (hi : ∀ n ∈ I, 0 < n ∧ (n:ℝ) ≤ X) (hz : ∀ z ∈ Z, (z:ℝ) ≤ X)
    (hD : 0 < D) (hb : 2*k ≤ D) (ht : 4*k*Z.card ≤ D)
    (sep : ∀ z ∈ Z, ∀ i, h i ≤ D ∧ z ≤ D ∧ h i ≠ z)
    (pres : ∀ z ∈ Z, ∀ n ∈ I, ∀ p ≤ D, Nat.Prime p → ¬p^2 ∣ n+z)
    (comp : ∀ p : ℕ, p.Prime → D < p → ∀ a b : ℕ,
      (∀ i, ¬p ∣ a+h i) → (∀ i, ¬p ∣ b+h i) →
      mass I u (p^2) a ≤ mass I u p b / p + 4*Real.sqrt X)
    (hu : 16*(k:ℝ)*Z.card*X ≤ ∑ n ∈ I, u n^2) :
    (k:ℝ)*(∑ n ∈ I.filter (λ n ↦ ¬∀ z ∈ Z, Squarefree (n+z)), u n^2) ≤
      ∑ n ∈ I, u n^2 := by
  let U := ∑ n ∈ I, u n^2
  have cv (n : ℕ) (_ : n ∈ I) (hn : ¬∀ z ∈ Z, Squarefree (n+z)) :
      ∃ z ∈ Z, ¬Squarefree (n+z) := by push Not at hn; exact hn
  have hs := (union_mass Z I u _ _ cv).trans (Qf (s := Z) λ z he ↦
    one_shift I u h z hX hi (hz z he) hD hb (sep z he) (pres z he) comp)
  rw [sum_const,nsmul_eq_mul] at hs
  have bound : 4*(k:ℝ)*Z.card*(D:ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, QZ (by positivity)]
    exact_mod_cast ht
  have hn : 0 ≤ U := sum_nonneg λ _ _ ↦ Qi _
  apply (Q1 hs (Qd k)).trans
  change 16*(k:ℝ)*Z.card*X ≤ U at hu
  linarith only [hu,Qj bound hn]
end MaynardH2
namespace MaynardH2
open Finset Filter
open scoped Classical
variable {k W L ν : ℕ}
lemma eventually_compare (hW : 0 < W) (hL : 0 < L)
    (h : Fin k → ℕ) (c : (Fin k → Fin L) → ℝ)
    (hc : ∀ a, L < ∑ i, ((a i).val+1) → c a = 0) :
    ∀ᶠ X : ℝ in atTop,
      let u := sieveWtAt W (sieveRadius X) c h
      let I := sieveInterval W ν X
      ∀ p : ℕ, p.Prime → ¬p ∣ W → ∀ a b : ℕ,
        (∀ i, ¬p ∣ a+h i) → (∀ i, ¬p ∣ b+h i) →
        mass I u (p^2) a ≤ mass I u p b / p + 4*Real.sqrt X := by
  obtain ⟨A₀, x2, hA⟩ := exists_sieveEulerProduct_log_bound hW
  let C := coeffBound c
  let K := C^2*A₀^(4*k)
  have hC : 0 < C := coeffBound_pos c
  have hK : 0 < K := by dsimp only [K]; positivity
  have a9 := eventually_log_power_le_rpow (↑(4*k:ℕ)) (b := 1/4) (by norm_num) (ZP.mpr hK)
  filter_upwards [eventually_sieveRadius_geometry, eventually_ge_atTop (1:ℝ), a9]
    with X c5 hX n8
  let R := sieveRadius X
  let A := sieveEulerProduct W R
  let T := sifted W R
  let f := expandedSieveWt (λ p:T ↦ (p:ℕ)) (boxArrayWt R c)
  let S := univ.filter (λ d ↦ f d ≠ 0)
  have hR : 1 ≤ R := Wd.trans c5.1
  have fc : 0 ≤ A := Ql.trans (sieveEulerProduct_ge_one W R)
  have hp (p : ℕ) (hp : p ∈ T) := sifted_prime hp
  have i0     := count_supported_sels (T := T) (λ p a3  ↦ (hp p a3).two_le)
    (Ql.trans hR) S
    (λ   d hd ↦  expandedSieveWt_support (λ   p a3 ↦  (hp p a3).pos)
      (boxArrayWt R c) R (λ _ hr ↦ boxArrayWt_support (λ p a3 ↦ (hp p a3).pos)
        hL hR c hc hr) (Qa.mp hd).2)
  rw [sieveEulerProduct_subtype,Fintype.card_fin] at i0
  have hf (d) : |f d| ≤ C*A^k := by
    change _ ≤ C*sieveEulerProduct W R^k
    rw [← sieveEulerProduct_subtype W R, ← Fintype.card_fin k]
    exact expandedSieveWt_abs_le (λ p a3 ↦ (hp p a3).two_le)
      (boxArrayWt R c) hC.le (λ _ ↦ abs_tupleBoxWt_le hR c hC.le (abs_coeff_le_bound c) _) d
  have t2 : Real.log R ≤ Real.log X :=
    Qw (by linarith only [hR]) (by linarith only [c5.2,hX])
  have fb : A ≤ A₀*Real.log X := (hA R c5.1).trans (Q1 t2 x2.le)
  rw [Real.rpow_natCast] at n8
  have cost : pairCost f (C*A^k) ≤ 4*Real.sqrt X := by
    change 4*(C*A^k)^2*(S.card:ℝ)^2 ≤ _
    calc
      _ ≤ 4*(C*A^k)^2*(R*A^k)^2 :=
        Q1 (pow_le_pow_left₀ (Qd _) i0 _) (by positivity)
      _ = 4*C^2*R^2*A^(4*k) := by rw [pow_mul]; ring
      _ ≤ 4*C^2*R^2*(A₀*Real.log X)^(4*k) :=
        Q1 (pow_le_pow_left₀ fc fb _) (by positivity)
      _ = 4*K*(R^2*Real.log X^(4*k)) := by dsimp only [K]; rw [mul_pow]; ring
      _ ≤ 4*K*(R^2*(K⁻¹*X^(1/4:ℝ))) := by gcongr
      _ = _ := by
        rw [show R^2 = X^(1/4:ℝ) from sieveRadius_sq (by linarith)]
        calc
          _ = 4*(K*K⁻¹)*(X^(1/4:ℝ)*X^(1/4:ℝ)) := by ring
          _ = _ := by
            rw [mul_inv_cancel₀ hK.ne',mul_one,← Qp (by linarith),Real.sqrt_eq_rpow]
            norm_num
  dsimp only
  intro p a1 v5 a b ha hb
  exact (pair_compare (ν := ν) hW (Ql.trans hX) a1 v5 h f
    (by positivity) hf a b ha hb).trans (add_le_add_right cost _)
lemma total_growth (hk : 0 < k) (hW : 0 < W) (hL : 0 < L) {I : ℝ} (hI : 0 < I)
    (C : ℝ) : ∀ᶠ X : ℝ in atTop,
      C*X ≤ I*sieveMomentScale W L X (none : Option (Fin k)) := by
  let U := λ X ↦ boxScale W L (sieveRadius X)
  have hu := (tendsto_boxScale_atTop hW hL).comp tendsto_sieveRadius
  filter_upwards [hu.eventually_ge_atTop 1,hu.eventually_ge_atTop (C*(2*W)/I),
    eventually_gt_atTop (0:ℝ)] with X h1 h2 hx
  have nh : 1 ≤ U X := h1
  have hd : 1 ≤ sieveDegree (none : Option (Fin k)) := by simpa [sieveDegree] using (show 1 ≤ k from hk)
  have hp := (pow_one (U X)).symm.trans_le (pow_le_pow_right₀ nh hd)
  have he := (div_le_iff₀ hI).mp ((show C*(2*W)/I ≤ U X from h2).trans hp)
  change C*X ≤ I*(X/2/(W:ℝ)*U X ^ sieveDegree (none : Option (Fin k)))
  rw [div_div,div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [Qj he hx.le]
end MaynardH2
namespace MaynardH2
open Finset
open scoped Classical
lemma marked_hit {k t : ℕ} (I Z : Finset ℕ) (h : Fin k → ℕ) (u : ℕ → ℝ)
    {L : ℝ} (hL : 0 ≤ L)
    (a9 : ∀ n ∈ I, ∀ i, (n+h i).Prime → Real.log ((n+h i:ℕ):ℝ) ≤ L)
    (loss : (k:ℝ)*(∑ n ∈ I.filter (λ n ↦ ¬∀ z ∈ Z, Squarefree (n+z)), u n^2) ≤
      ∑ n ∈ I, u n^2)
    (gap : ((t+1:ℕ):ℝ)*L*(∑ n ∈ I, u n^2) <
      ∑ n ∈ I, u n^2*∑ i, primeLog (n+h i)) :
    ∃ n ∈ I, t ≤ (univ.filter λ i ↦ (n+h i).Prime).card ∧
      ∀ z ∈ Z, Squarefree (n+z) := by
  let G (n : ℕ) := ∀ z ∈ Z, Squarefree (n+z)
  by_contra hn
  have point (n : ℕ) (hi : n ∈ I) :
      u n^2*∑ i, primeLog (n+h i) ≤
      (t:ℝ)*L*u n^2 + (if ¬G n then (k:ℝ)*L*u n^2 else 0) := by
    have hb := primeLog_sum_le_card (λ i ↦ n+h i) (a9 n hi)
    by_cases good : G n
    · have ht : (univ.filter λ i ↦ (n+h i).Prime).card ≤ t :=
        (lt_of_not_ge λ he ↦ hn ⟨n,hi,he,good⟩).le
      rw [Qk (not_not.mpr good),add_zero,mul_comm (u n ^ 2)]
      exact Qj
        (hb.trans (Qj (QH.mpr ht) hL)) (Qi _)
    · have hk : (univ.filter λ i ↦ (n+h i).Prime).card ≤ k :=
        (Zg _ _).trans (by simp)
      rw [Qu good,mul_comm (u n ^ 2)]
      exact (Qj
        (hb.trans (Qj (QH.mpr hk) hL))
        (Qi _)).trans (XC (by positivity))
  apply gap.not_ge
  apply (Qf point).trans
  rw [sum_add_distrib,← mul_sum, ← sum_filter (λ n ↦ ¬G n) (λ n ↦ (k:ℝ)*L*u n^2),
    ← mul_sum,Nat.cast_add,Nat.cast_one]
  unfold G
  linarith only [Q1 loss hL]
end MaynardH2
namespace MaynardH2
open Finset
variable {k : ℕ}
structure LocalData (h : Fin k → ℕ) (Z : Finset ℕ) (v : ℕ → ℕ) (D W ν : ℕ) : Prop where
  pos : 0 < W
  small : ∀ p ≤ D, Nat.Prime p → p ∣ W
  large : ∀ p, Nat.Prime p → D < p → ¬p ∣ W
  cop : ∀ i, (ν+h i).Coprime W
  sep : ∀ p, Nat.Prime p → ¬p ∣ W → Function.Injective (λ i ↦ h i % p)
  fixed : ∀ n, n ≡ ν [MOD W] → ∀ p, Nat.Prime p → p ≤ D → n ≡ v p [MOD p^2]
  avoid : ∀ z ∈ Z, ∀ n, n ≡ ν [MOD W] → ∀ p ≤ D, Nat.Prime p → ¬p^2 ∣ n+z
lemma prepare_local (h : Fin k → ℕ) (hi : Function.Injective h)
    (Z : Finset ℕ) (v : ℕ → ℕ)
    (hv : ∀ p : ℕ, p.Prime → (∀ i, ¬p ∣ v p+h i) ∧ (∀ z ∈ Z, ¬p^2 ∣ v p+z))
    (D : ℕ) (hs : ∀ i, h i ≤ D) :
    ∃ W ν, LocalData h Z v D W ν := by
  let W := D.factorial^2
  have fact := ZW D
  have hW : 0 < W := pow_pos fact _
  have small (p : ℕ) (hp : p.Prime) (le : p ≤ D) : p^2 ∣ W :=
    Wc (hp.dvd_factorial.mpr le) 2
  have large (p : ℕ) (hp : p.Prime) (hd : p ∣ W) : p ≤ D :=
    hp.dvd_factorial.mp (hp.dvd_of_dvd_pow hd)
  let P := D.factorial.primeFactors
  obtain ⟨ν,hν⟩ := Nat.chineseRemainderOfFinset v (λ p ↦ p^2) P
    (λ p hp ↦ XG _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (λ   p hp q hq b4 ↦  Nat.coprime_pow_primes 2 2 (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq) b4)
  have lift (n : ℕ) (hn : n ≡ ν [MOD W]) (p : ℕ) (hp : p.Prime) (d5 : p ≤ D) :
      n ≡ v p [MOD p^2] :=
    (hn.of_dvd (small p hp d5)).trans
      (hν p (Nat.mem_primeFactors.mpr ⟨hp,hp.dvd_factorial.mpr d5,fact.ne'⟩))
  have sm (p : ℕ) (hl : p ≤ D) (hp : p.Prime) : p ∣ W :=
    (Z3 _ (by decide : 2 ≠ 0)).trans (small p hp hl)
  refine ⟨W,ν,hW,sm,λ p hp lt hd ↦ lt.not_ge (large p hp hd),?_,?_,lift,?_⟩
  · intro i
    by_contra q3
    obtain ⟨p,hp,c8,hd⟩ := Xi.mp q3
    have hm := (lift ν (Nat.ModEq.refl _) p hp (large p hp hd)).add_right (h i)
    exact (hv p hp).1 i ((hm.dvd_iff (Z3 _ (by decide : 2 ≠ 0))).mp c8)
  · intro p hp hn i j he
    have gt : D < p := lt_of_not_ge λ le ↦ hn (sm p le hp)
    exact hi (Nat.ModEq.eq_of_lt_of_lt he ((hs i).trans_lt gt) ((hs j).trans_lt gt))
  · intro z hz n hn p le hp hd
    exact (hv p hp).2 z hz (((lift n hn p hp le).add_right z).dvd_iff (dvd_refl _)|>.mp hd)
end MaynardH2
namespace MaynardH2
open Finset Real Filter Function
open scoped Classical
set_option maxHeartbeats 1300000 in
theorem safe_clusters (t : ℕ) :
    ∃ k : ℕ, 0 < k ∧ ∀ (h : Fin k → ℕ), Injective h → ∀ Z : Finset ℕ,
      (∀ z ∈ Z, ∀ i, h i ≠ z) → ∀ v : ℕ → ℕ,
      (∀ p : ℕ, p.Prime → (∀ i, ¬p ∣ v p+h i) ∧ (∀ z ∈ Z, ¬p^2 ∣ v p+z)) →
      ∀ F N : ℕ, ∃ n > N, (∀ p : ℕ, p.Prime → p ≤ F → n ≡ v p [MOD p^2]) ∧
        t ≤ (univ.filter λ i ↦ (n+h i).Prime).card ∧ ∀ z ∈ Z, Squarefree (n+z) := by
  let r := t+1
  obtain ⟨k,L,hk,hL,c,_,hc,hI,jn⟩ := exists_maynard_wts (128*((r:ℝ)+1))
  refine ⟨k,hk,?_⟩
  intro h f1 Z hd v hv F N
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let I := ∑ a : Fin k → Fin L, (c a)^2
  let Jm := λ m : Fin k ↦ ∑ a ∈
    (univ : Finset (Fin k → Fin L)).filter (λ a ↦ a m = ⟨0,hL⟩),
      (∑ j : Fin L, c (update a m j))^2
  let J := ∑ m : Fin k, Jm m
  have jc : 128*((r:ℝ)+1)*I < J/(L:ℝ) := by rwa [We] at jn
  have jb : (0:ℝ) < L := X9.mpr hL
  have ew : 0 < I := hI
  have hr : (0:ℝ) ≤ r := Qd _
  have mb : I ≤ J := by
    have h₁ := (lt_div_iff₀ jb).mp jc
    have b5 : (1:ℝ) ≤ L := by exact_mod_cast hL
    have h₂ := Qt
      (show (1:ℝ) ≤ 128*((r:ℝ)+1) by linarith) b5
    nlinarith only [h₁,Qj h₂ ew.le]
  obtain ⟨δ,hδ,qg,qf⟩ := small_error_budget (k := k) ew
  let ε := δ/2
  have hε : 0 < ε := half_pos hδ
  have gx : 2*ε < I := by unfold ε; linarith only [hδ,qg]
  have ml : (k:ℝ)*(2*ε) ≤ I/2 :=
    (Q1 (by unfold ε; linarith : 2*ε ≤ 2*δ) (Qd k)).trans qf
  obtain ⟨D₀,_,model⟩ := exists_sieve_model_approximation hL c hε
  let D := D₀ + F + univ.sup h + Z.sup id + 2*k + 4*k*Z.card + 1
  have hh (i) : h i ≤ D := (ZL (f := h) (mem_univ i)).trans (by unfold D; omega)
  have hz (z) (he : z ∈ Z) : z ≤ D :=
    (ZL (f := id) he).trans (by unfold D; omega)
  obtain ⟨W,ν,A⟩ := prepare_local h f1 Z v hv D hh
  have hW := A.pos
  have hbv : HasBombieriVinogradov := PrimeCluster.primeBV OAI.LargePrimeGaps.bombieriVinogradov
  have hm := eventually_sieve_moment_between hW hL hbv h A.cop A.sep c hc hε
    (model W hW (λ p hp ↦ A.small p (by unfold D; omega)))
  have hg := total_growth hk hW hL (sub_pos.mpr gx) (16*(k:ℝ)*Z.card)
  have he := eventually_compare (ν := ν) hW hL h c hc
  obtain ⟨X,cw,grow,compare,hR,hX,je,rz⟩ :=
    (hm.and (hg.and (he.and (eventually_sieveRadius_geometry.and
      ((eventually_ge_atTop (2:ℝ)).and ((eventually_ge_atTop (D:ℝ)).and
        (eventually_ge_atTop (2*(N:ℝ))))))))).exists
  have i3 : 0 < X := by linarith
  have hℓ : 0 < log X := log_pos (by linarith)
  let s := sieveMomentScale W L X (none : Option (Fin k))
  have hs : 0 < s := by
    unfold s sieveMomentScale
    simp only [Option.elim_none]
    exact mul_pos (div_pos (div_pos i3 (by norm_num)) (X9.mpr hW))
      (pow_pos (boxScale_pos hW hL (by linarith only [hR.1])) _)
  let y := s*(log X/(8*(L:ℝ)))
  have hy : 0 ≤ y := by unfold y; positivity
  have a7 := cw (none : Option (Fin k))
  rw [boxMomentPoly_one_none] at a7
  have c4 : observedMomentAt W ν X c h none ≤ 2*I*s :=
    a7.2.trans (Qj (by linarith only [gx]) hs.le)
  have c9 (m : Fin k) : (Jm m-2*ε)*y ≤ observedMomentAt W ν X c h (some m) := by
    have hx := (cw (some m)).1
    rw [boxMomentPoly_one_some c m ⟨0,hL⟩,sieveMomentScale_ratio hW hL i3] at hx
    exact hx
  have z7 : (J/2)*y ≤ ∑ m : Fin k, observedMomentAt W ν X c h (some m) := by
    have a := Qf λ m (_ : m ∈ (univ : Finset (Fin k))) ↦ c9 m
    rw [← sum_mul,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at a
    exact (Qj
      (show J/2 ≤ J-(k:ℝ)*(2*ε) by linarith only [mb,ml]) hy).trans a
  have gap := maynard_moment_gap_algebra hr ew jb hs hℓ jc c4 z7
  let S := sieveInterval W ν X
  let u := sieveWtAt W (sieveRadius X) c h
  have ah : observedMomentAt W ν X c h none = ∑ n ∈ S, u n^2 := by
    simp [observedMomentAt,sieveObservable,S,u]
  have fl : (∑ m : Fin k, observedMomentAt W ν X c h (some m)) =
      ∑ n ∈ S, u n^2*∑ i, primeLog (n+h i) := by
    simp only [observedMomentAt,sieveObservable,Option.elim_some,S,u]
    rw [QW]
    exact sum_congr rfl λ n _ ↦ (mul_sum ..).symm
  rw [ah,fl] at gap
  have bounds (n : ℕ) (hn : n ∈ S) : N < n ∧ (n:ℝ) ≤ X := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (Qa.mp hn).1
    have low := (X8 (show 0 ≤ X/2 by positivity)).mp hl
    exact ⟨by exact_mod_cast (show (N:ℝ) < n by linarith only [low,rz]),
      (QH.mpr hu).trans (Q5 i3.le)⟩
  have a9 (n : ℕ) (hn : n ∈ S) (i : Fin k) (hp : (n+h i).Prime) :
      log ((n+h i:ℕ):ℝ) ≤ 2*log X := by
    have hi : (h i:ℝ) ≤ X := (QH.mpr (hh i)).trans je
    have hu : ((n+h i:ℕ):ℝ) ≤ X^2 := by
      rw [Nat.cast_add]
      nlinarith only [hi,(bounds n hn).2,Qe i3.le (QB.mpr hX)]
    simpa only [Real.log_pow,Nat.cast_ofNat] using Qw (X9.mpr hp.pos) hu
  have loss := square_loss S u h Z i3.le
    (λ n hn ↦ ⟨(Nat.zero_le _).trans_lt (bounds n hn).1,(bounds n hn).2⟩)
    (λ z he ↦ (QH.mpr (hz z he)).trans je)
    (show 0 < D by unfold D; omega) (by unfold D; omega) (by unfold D; omega)
    (λ z o6 i ↦ ⟨hh i,hz z o6,hd z o6 i⟩)
    (λ z o6 n hn ↦ A.avoid z o6 n (Qa.mp hn).2)
    (λ p hp h7 ↦ compare p hp (A.large p hp h7))
    (grow.trans (a7.1.trans_eq ah))
  obtain ⟨n,hn,dk,sq⟩ := marked_hit (t := t) S Z h u (by positivity) a9 loss gap
  exact ⟨n,(bounds n hn).1,
    λ p hp le ↦ A.fixed n (Qa.mp hn).2 p hp (by unfold D; omega),dk,sq⟩
end MaynardH2
theorem sub_H1 : OMA.R_oeis_a244266_R1.H1 := by
  classical
  intro t _
  obtain ⟨k,hk,cluster⟩ := MaynardH2.safe_clusters t
  refine ⟨k,hk,?_⟩
  intro H Z c6 dis v hv F X
  obtain ⟨H',sub,card⟩ := Finset.exists_subset_card_eq c6
  let e : Fin k ≃ H' := (H'.equivFinOfCardEq card).symm
  let f : Fin k ↪ ℕ := ⟨λ i ↦ (e i:ℕ),Subtype.val_injective.comp e.injective⟩
  have hf (i) : f i ∈ H := sub (e i).2
  obtain ⟨n,hn,kl,hc,hs⟩ := cluster f f.injective Z
    (λ z hz i h ↦ ZE.mp dis (hf i) (h.symm ▸ hz))
    v (λ p hp ↦ ⟨λ i ↦ (hv p hp).1 _ (hf i),(hv p hp).2⟩) F X
  refine ⟨n,hn,kl,hc.trans ?_,hs⟩
  rw [← Finset.card_map (f := f)]
  refine Wa (λ a ha ↦ ?_)
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
  exact Qa.mpr ⟨hf i,(Qa.mp hi).2⟩
end
section
open Finset
namespace OMA.Proof_oeis_a244266_R1_H2
private lemma two_pow_ne_add_two_pow {r i j : ℕ} (d9 : i < j) :
    2 ^ (r + 1) ≠ 2 ^ i + 2 ^ j := by
  intro d1
  set d := j - i - 1
  have hd : j = i + (d + 1) := by omega
  have m8 : 2 ^ i + 2 ^ j = 2 ^ i * (1 + 2 ^ (d + 1)) := by
    rw [hd, pow_add]
    ring
  rw [m8] at d1
  have e4 : 1 + 2 ^ (d + 1) ∣ 2 ^ (r + 1) := ⟨2 ^ i, by linarith⟩
  have jt : Nat.Coprime 2 (1 + 2 ^ (d + 1)) := by
    rw [Nat.coprime_two_left, Nat.odd_iff, pow_succ]
    omega
  have a2 : Nat.Coprime (2 ^ (r + 1)) (1 + 2 ^ (d + 1)) := jt.pow_left (r + 1)
  have h1 : 1 + 2 ^ (d + 1) = 1 :=
    Nat.dvd_one.mp (a2.symm.dvd_of_dvd_mul_left (show 1 + 2 ^ (d + 1) ∣ 2 ^ (r + 1) * 1 by simpa using e4))
  have an : 2 ≤ 2 ^ (d + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (d + 1) := ZB (by norm_num) (by omega)
  omega
private lemma exists_good_residue (S : Finset ℕ) (p : ℕ) (hp : S.card < p) :
    ∃ r < p, ∀ x ∈ S, ¬ p ∣ r + x := by
  classical
  let bad := S.image (λ x ↦ (p - x % p) % p)
  have c6 : bad.card < (Finset.range p).card := by
    rw [Wx]
    exact (Finset.card_image_le).trans_lt hp
  have b4 : (Finset.range p \ bad).Nonempty := by
    rw [Zi]
    intro km
    have a8 : Finset.range p ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp km
    have d5 := Wa a8
    omega
  obtain ⟨r, hr⟩ := b4
  rw [Finset.mem_sdiff, Finset.mem_range] at hr
  refine ⟨r, hr.1, ?_⟩
  intro x hx e4
  apply hr.2
  rw [Qs]
  refine ⟨x, hx, ?_⟩
  have e3 : 0 < p := by omega
  have ua : x % p < p := Nat.mod_lt x e3
  have fu : (r + x) % p = 0 := Nat.mod_eq_zero_of_dvd e4
  have ce : (r + x % p) % p = 0 := by
    rw [Nat.add_mod_mod, fu]
  by_cases c1 : x % p = 0
  · rw [c1, Nat.add_zero, Zd hr.1] at ce
    rw [c1, Nat.sub_zero, Nat.mod_self, ce]
  · have b3 : r + x % p = p := by
      have e9 : 0 < r + x % p := by omega
      have ka : r + x % p < 2 * p := by omega
      obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero ce
      have ec : c = 1 := by nlinarith
      subst ec
      omega
    have a8 : p - x % p = r := by omega
    rw [a8, Zd hr.1]
private lemma not_dvd_sub_add {p u x : ℕ} (hu : u < p) (hx : x < p) (b4 : x ≠ u) :
    ¬ p ∣ (p - u) + x := by
  rintro ⟨c, hc⟩
  by_cases g4 : x < u
  · have e9 : 0 < (p - u) + x := by omega
    have tp : (p - u) + x < p := by omega
    rcases c with _ | _ <;> nlinarith
  · have h7 : p < (p - u) + x := by omega
    have ka : (p - u) + x < 2 * p := by omega
    rcases c with _ | _ | _ <;> nlinarith
private lemma not_sq_dvd_sub_add {p u z : ℕ} (hp : 2 < p) (hu : u < p) (hz : z < p) :
    ¬ p ^ 2 ∣ (p - u) + z := by
  rintro ⟨c, hc⟩
  have e9 : 0 < (p - u) + z := by omega
  have h1 : p - u ≤ p := Wi p u
  have g4 : (p - u) + z < p ^ 2 := by nlinarith
  rcases c with _ | _ <;> nlinarith
theorem h2_proof : OMA.R_oeis_a244266_R1.H2 := by
  classical
  intro k hk
  let B : ℕ := k + k * k + 2
  let M : ℕ := 4 * B.factorial
  have au : 0 < M := by
    have hf : 0 < B.factorial := ZW B
    dsimp [M]
    omega
  let H : Finset ℕ := (Finset.range k).image (λ i ↦ M * 2 ^ i)
  let T : Finset ℕ := H.offDiag.image (λ ab ↦ (ab.1 + ab.2) / 2)
  let D : ℕ := M * 2 ^ k
  let q : ℕ → ℕ := λ u ↦ Nat.nth Nat.Prime (D + 1 + u)
  let F : ℕ := q D
  have x8 : ∀ u, (q u).Prime := λ u ↦
    Zv Nat.infinite_setOfPred_prime (D + 1 + u)
  have n2 : StrictMono q :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).comp (λ _ _ h ↦ by omega)
  have k7 : ∀ u, D < q u := by
    intro u
    have d5 : D + 1 + u ≤ q u := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le (D + 1 + u)
    omega
  have ex : H.card = k := by
    rw [Finset.card_image_of_injective]
    · exact Wx k
    · intro i j d9
      have a5 : 2 ^ i = 2 ^ j := QU au d9
      by_contra b4
      rcases lt_or_gt_of_ne b4 with g4 | h7
      · exact ne_of_lt (XJ (by norm_num : 1 < 2) g4) a5
      · exact ne_of_lt (XJ (by norm_num : 1 < 2) h7) a5.symm
  have j1 : ∀ h ∈ H, h ≤ D := by
    intro h hh
    rcases Qs.mp hh with ⟨i, hi, rfl⟩
    have pq : i ≤ k := Nat.le_of_lt (Finset.mem_range.mp hi)
    exact ZI M (ZB (by norm_num) pq)
  have d4 : ∀ h ∈ H, 4 ∣ h := by
    intro h hh
    rcases Qs.mp hh with ⟨i, _, rfl⟩
    exact ⟨B.factorial * 2 ^ i, by dsimp [M]; ring⟩
  have bl : ∀ z ∈ T, z ≤ D := by
    intro z hz
    rcases Qs.mp hz with ⟨⟨a, b⟩, b0, rfl⟩
    have ha := j1 a (Finset.mem_offDiag.mp b0).1
    have hb := j1 b (Finset.mem_offDiag.mp b0).2.1
    omega
  have bm : ∀ z ∈ T, 2 ∣ z := by
    intro z hz
    rcases Qs.mp hz with ⟨⟨a, b⟩, b0, rfl⟩
    obtain ⟨a', i2⟩ := d4 a (Finset.mem_offDiag.mp b0).1
    obtain ⟨b', f6⟩ := d4 b (Finset.mem_offDiag.mp b0).2.1
    refine ⟨a' + b', ?_⟩
    omega
  have mg : T.card ≤ k * k := by
    calc T.card ≤ H.offDiag.card := Finset.card_image_le
    _ = H.card * H.card - H.card := Finset.offDiag_card H
    _ ≤ k * k := by rw [ex]; exact Wi _ _
  have ks : (H ∪ T).card ≤ k + k * k := by
    calc (H ∪ T).card ≤ H.card + T.card := Finset.card_union_le H T
    _ ≤ k + k * k := by omega
  have gu : Disjoint H T := by
    rw [ZE]
    intro x nb t9
    rcases Qs.mp nb with ⟨r, _, rfl⟩
    rcases Qs.mp t9 with ⟨⟨a, b⟩, b0, hxeq⟩
    have y7 := Finset.mem_offDiag.mp b0
    rcases Qs.mp y7.1 with ⟨i, _, rfl⟩
    rcases Qs.mp y7.2.1 with ⟨j, _, rfl⟩
    have dm : i ≠ j := λ h ↦ y7.2.2 (by rw [h])
    have t4 : 2 ∣ M * 2 ^ i + M * 2 ^ j := by
      have ra : 4 ∣ M * 2 ^ i := ⟨B.factorial * 2 ^ i, by dsimp [M]; ring⟩
      have qo : 4 ∣ M * 2 ^ j := ⟨B.factorial * 2 ^ j, by dsimp [M]; ring⟩
      omega
    have h2 : 2 * (M * 2 ^ r) = M * 2 ^ i + M * 2 ^ j := by
      dsimp only at hxeq
      rw [← hxeq, Zj t4]
    have a5 : M * 2 ^ (r + 1) = M * (2 ^ i + 2 ^ j) := by
      rw [pow_succ]; linarith
    have j0 : 2 ^ (r + 1) = 2 ^ i + 2 ^ j := QU au a5
    rcases lt_or_gt_of_ne dm with g4 | h7
    · exact two_pow_ne_add_two_pow g4 j0
    · exact two_pow_ne_add_two_pow h7 (j0.trans (add_comm _ _))
  have y9 : ∀ p : ℕ, p.Prime → p ≤ B → p ∣ M := by
    intro p hp cp
    exact dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos cp) 4
  let v : ℕ → ℕ := λ p ↦
    if h1 : ∃ u ≤ D, u ∉ H ∧ p = q u then
      p - Classical.choose h1
    else if h2 : B < p then
      Classical.choose (exists_good_residue (H ∪ T) p (by omega))
    else
      1
  refine ⟨H, T, D, F, v, by omega, gu, ?_, λ h hh ↦ ⟨j1 h hh, d4 h hh⟩, ?_, ?_⟩
  · intro p hp
    by_cases h1 : ∃ u ≤ D, u ∉ H ∧ p = q u
    · have hv : v p = p - Classical.choose h1 := by simp [v, h1]
      obtain ⟨z3, bz, ij⟩ := ZA h1
      have n1 : Classical.choose h1 < p := by
        have := k7 (Classical.choose h1)
        omega
      have ag : 2 < p := by
        have vk : 4 ≤ D := by
          have ux : 1 ≤ B.factorial := ZW B
          have vn : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
          have ve : 4 ≤ M := by dsimp [M]; nlinarith
          dsimp [D]; nlinarith
        have := k7 (Classical.choose h1)
        omega
      rw [hv]
      constructor
      · intro h hh
        have ps : h < p := lt_of_le_of_lt (j1 h hh) (by rw [ij]; exact k7 _)
        have b4 : h ≠ Classical.choose h1 := λ d1 ↦ bz (d1 ▸ hh)
        exact not_dvd_sub_add n1 ps b4
      · intro z hz
        have mn : z < p := lt_of_le_of_lt (bl z hz) (by rw [ij]; exact k7 _)
        exact not_sq_dvd_sub_add ag n1 mn
    · by_cases h2 : B < p
      · have hv : v p = Classical.choose (exists_good_residue (H ∪ T) p (by omega)) := by
          simp [v, h1, h2]
        have z6 := ZA (exists_good_residue (H ∪ T) p (by omega))
        rw [hv]
        constructor
        · intro h hh
          exact z6.2 h (Z8 T hh)
        · intro z hz e4
          have cl : p ∣ Classical.choose (exists_good_residue (H ∪ T) p (by omega)) + z :=
            dvd_trans ⟨p, sq p⟩ e4
          exact z6.2 z (Z5 H hz) cl
      · have hv : v p = 1 := by simp [v, h1, h2]
        have cp : p ≤ B := by omega
        have co : p ∣ M := y9 p hp cp
        rw [hv]
        constructor
        · intro h hh e4
          rcases Qs.mp hh with ⟨i, _, rfl⟩
          have od : p ∣ M * 2 ^ i := ZG co _
          have v2 : p ∣ 1 := (Wz od).mp e4
          exact hp.not_dvd_one v2
        · intro z hz e4
          have jr : p ∣ 1 + z := dvd_trans ⟨p, sq p⟩ e4
          have cl  : p ∣ z := by
            by_cases ag : p = 2
            · subst ag; exact bm z hz
            · rcases Qs.mp hz with ⟨⟨a, b⟩, b0, rfl⟩
              have i2 := (Finset.mem_offDiag.mp b0).1
              have f6 := (Finset.mem_offDiag.mp b0).2.1
              have of : p ∣ a := by
                rcases Qs.mp i2 with ⟨i, _, rfl⟩
                exact ZG co _
              have oe : p ∣ b := by
                rcases Qs.mp f6 with ⟨j, _, rfl⟩
                exact ZG co _
              have t4 : 2 ∣ a + b := by
                obtain ⟨a', ra⟩ := d4 a i2
                obtain ⟨b', qo⟩ := d4 b f6
                omega
              have js : p ∣ 2 * ((a + b) / 2) := by
                rw [Zj t4]
                exact dvd_add of oe
              rcases hp.dvd_mul.mp js with sv | mr
              · exfalso
                have := Nat.le_of_dvd (by norm_num) sv
                have := hp.two_le
                omega
              · exact mr
          have v2 : p ∣ 1 := (Wz cl).mp jr
          exact hp.not_dvd_one v2
  · intro u z3 bz
    refine ⟨q u, x8 u, n2.monotone z3, ?_⟩
    have h1 : ∃ u' ≤ D, u' ∉ H ∧ q u = q u' := ⟨u, z3, bz, rfl⟩
    have bk : Classical.choose h1 = u :=
      n2.injective (ZA h1).2.2.symm
    have hv : v (q u) = q u - u := by
      simp [v, h1, bk]
    rw [hv, Zm (le_of_lt (lt_of_le_of_lt z3 (k7 u)))]
  · intro a ha b hb b0
    refine ⟨(a + b) / 2, Qs.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, b0⟩, rfl⟩, ?_, ?_⟩
    · obtain ⟨a', i2⟩ := d4 a ha
      obtain ⟨b', f6⟩ := d4 b hb
      omega
    · obtain ⟨a', i2⟩ := d4 a ha
      obtain ⟨b', f6⟩ := d4 b hb
      refine ⟨a' + b', ?_⟩
      omega
end OMA.Proof_oeis_a244266_R1_H2
theorem sub_H2 : OMA.R_oeis_a244266_R1.H2 :=
  OMA.Proof_oeis_a244266_R1_H2.h2_proof
end
theorem OMA.solution : type_of% @OMA.S_oeis_a244266.main :=
  OMA.R_oeis_a244266_R1.main sub_H1 sub_H2
