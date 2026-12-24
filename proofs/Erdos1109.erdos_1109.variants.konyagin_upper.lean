import FormalConjectures.ErdosProblems.«1109»
import Mathlib
/-!
Konyagin's upper bound for squarefree sumsets. Adapted from open-math-agents,
main at 2e79c4719b, under Apache-2.0:
  reductions/Erdos1109.erdos_1109.variants.konyagin_upper.R2.lean
  proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R2.H1.lean
  proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R2.H2.lean
The spacing argument is due to Konyagin, formalized by @yuka30240, with
the prime-counting estimate adapted from OrangeHeadz. The prime quadruple bound
follows Bombieri–Zannier, Petsche and Naccarato on curves with full rational
2-torsion. The analytic input is the large sieve for separated frequencies.
Retargeted to the problem's own id from the merged assembly
  proofs/Erdos1109.erdos_1109.R3.H1.lean (whose H1 is this statement by Iff.rfl).
-/


alias Qa:=if_neg
alias Qb:=abs_of_nonneg
alias Qc:=Finset.sum_congr
alias Qd:=Finset.mem_filter
alias Qe:=if_pos
alias Qf:=Int.gcd_dvd_right
alias Qg:=abs_nonneg
alias Qh:=two_ne_zero
alias Qi:=lt_of_lt_of_le
alias Qj:=Nat.cast_nonneg
alias Qk:=Nat.pos_of_ne_zero
alias Ql:=neg_ne_zero
alias Qm:=Rat.num_div_den
alias Qn:=Int.gcd_dvd_left
alias Qo:=Int.cast_injective
alias Qp:=Int.mul_ediv_cancel'
alias Qq:=sub_eq_zero
alias Qr:=Real.log_nonneg
alias Qs:=Finset.sum_le_sum
alias Qt:=mul_le_mul
alias Qu:=add_le_add
alias Qv:=Real.log_le_log
alias Qw:=le_trans
alias Qx:=Nat.pow_le_pow_left
alias Qy:=abs_add_le
alias Qz:=continuous_const
alias Q0:=pow_pos
alias Q3:=div_ne_zero
alias Q4:=sq_nonneg
alias Q5:=padicValInt.eq_zero_of_not_dvd
alias Q6:=mul_nonneg
alias Q7:=le_antisymm
alias Q8:=Pi.single_eq_of_ne
alias Q9:=lt_or_gt_of_ne
alias QA:=pow_nonneg
alias QB:=min_eq_right
alias QC:=Finset.mem_image
alias QD:=sq_eq_zero_iff
alias QE:=pow_dvd_pow
alias QF:=WeierstrassCurve.Affine.Point.add_some
alias QG:=Nat.mul_le_mul
alias QH:=dvd_add
alias QI:=intervalIntegral.integral_add_adjacent_intervals
alias QJ:=dvd_trans
alias QK:=Filter.Eventually.of_forall
alias QL:=lt_of_le_of_ne
alias QM:=dvd_zero
alias QN:=abs_pos
alias QO:=Nat.prod_factorization_pow_eq_self
alias QP:=mul_ne_zero
alias QQ:=Nat.prime_dvd_prime_iff_eq
alias QR:=abs_sub
alias QT:=tendsto_const_nhds
alias QU:=sq_pos_of_pos
alias QV:=dvd_sub
alias QW:=right_ne_zero_of_mul
alias QX:=mul_comm
alias QY:=Real.log_mul
alias QZ:=Finset.sum_le_sum_of_subset_of_nonneg
alias Za:=Finset.sum_fiberwise_of_maps_to
alias Zb:=zero_pow
alias Zc:=tendsto_nhds_unique
alias Zd:=Nat.prime_iff_prime_int
alias Ze:=Nat.cast_ne_zero
alias Zf:=dif_pos
alias Zg:=Int.gcd_pos_iff
alias Zh:=sq_eq_sq_iff_eq_or_eq_neg
alias Zi:=pow_ne_zero
alias Zj:=intervalIntegral.integral_nonneg
alias Zl:=Nat.dvd_gcd
alias Zm:=Nat.cast_pos
alias Zn:=Nat.cast_sub
alias Zo:=Int.cast_ne_zero
alias Zp:=zero_lt_one
alias Zq:=max_eq_right
alias Zr:=Finset.mem_image_of_mem
alias Zs:=one_mul
alias Zt:=min_eq_left
alias Zu:=max_eq_left
alias Zv:=le_total
alias Zw:=Nat.lt_floor_add_one
alias Zx:=Nat.eq_of_mul_eq_mul_left
alias Zy:=pow_succ
alias Zz:=QuotientGroup.eq_one_iff
alias Z3:=div_nonneg
alias Z4:=Rat.cast_injective
alias Z5:=mul_eq_zero
alias Z6:=Int.mul_ediv_mul_of_pos
alias Z7:=Int.dvd_of_emod_eq_zero
alias Z8:=neg_add
alias Z9:=mul_pos
alias ZA:=mul_max_of_nonneg
alias ZB:=le_of_mul_le_mul_right
alias ZC:=Nat.one_le_iff_ne_zero
alias ZD:=Finset.card_le_card
alias ZE:=Nat.factorization_mul
alias ZF:=Nat.factorization_def
alias ZG:=dvd_mul_right
alias ZH:=dif_neg
alias ZI:=Real.sqrt_le_sqrt
alias ZJ:=intervalIntegral.integral_add
alias ZK:=ZMod.val_lt
alias ZL:=Nat.mul_le_mul_right
alias ZM:=Real.sqrt_nonneg
alias ZN:=Finset.mem_range
alias ZO:=zero_div
alias ZP:=lt_min
alias ZQ:=eq_neg_of_add_eq_zero_left
alias ZR:=abs_le
alias ZS:=Nat.coprime_primes
alias ZT:=sub_ne_zero
alias ZU:=abs_ne_zero
alias ZV:=one_div_le_one_div_of_le
alias ZW:=pow_succ'
alias ZX:=mul_right_cancel
alias ZY:=Nat.dvd_antisymm
alias ZZ:=sub_left_inj
alias Xa:=le_max_right
alias Xb:=inv_pow
alias Xc:=div_eq_iff
alias Xd:=Real.log_lt_iff_lt_exp
alias Xe:=Nat.pow_left_injective
alias Xf:=padicValNat.prime_pow
alias Xg:=Finset.filter_subset
alias Xh:=Finset.card_product
alias Xi:=zpow_nonneg
alias Xj:=sub_sub_cancel
alias Xl:=le_max_left
alias Xm:=le_abs_self
alias Xn:=inv_ne_zero
alias Xo:=Real.rpow_pos_of_pos
alias Xp:=Nat.zero_le
alias Xq:=Nat.floor_le
alias Xr:=Int.dvd_gcd
alias Xs:=Finset.sum_comm
alias Xt:=Finset.mem_erase
alias Xu:=Real.norm_of_nonneg
alias Xv:=Real.continuous_cos
alias Xw:=le_of_tendsto
alias Xx:=Finset.sum_nonneg
alias Xy:=Real.exp_one_gt_d9
alias Xz:=Rat.num_ne_zero
alias X3:=Real.sqrt_pos
alias X4:=Finset.card_eq_sum_card_fiberwise
alias X5:=dvd_neg
alias X6:=abs_sub_comm
alias X7:=Real.sq_sqrt
alias X8:=Real.rpow_le_rpow_of_exponent_le
alias X9:=Real.log_pos
alias XA:=intervalIntegral.integral_of_le
alias XB:=intervalIntegral.integral_const
alias XC:=Real.rpow_nonneg
alias XD:=Real.norm_eq_abs
alias XE:=Metric.mem_ball
alias XF:=Finset.sum_eq_single
alias XG:=Real.rpow_add
alias XH:=Real.dist_eq
alias XI:=Finset.sum_insert
alias XJ:=Finset.prod_congr
alias XK:=sub_neg_eq_add
alias XL:=abs_of_pos
alias XM:=abs_lt
alias XN:=Nat.lt_one_iff
alias XO:=Nat.le_of_mul_le_mul_right
alias XP:=mul_le_mul_of_nonneg_left
alias XQ:=Nat.support_factorization
alias XR:=Finset.card_erase_of_mem
alias XS:=continuous_id
alias XT:=ZMod.neg_eq_self_mod_two
alias XU:=Finset.card_image_le
alias XV:=Finset.card_image_of_injective
alias XW:=mul_pow
alias XX:=Real.log_le_iff_le_exp
alias XY:=Real.le_log_iff_exp_le
alias XZ:=Finset.mem_insert_self
alias Wa:=mul_pos_of_neg_of_neg
alias Wb:=norm_nonneg
alias Wc:=QuotientGroup.mk_mul
alias Wd:=Nat.le_ceil
alias We:=Int.not_odd_iff_even
alias Wf:=Finset.sum_eq_zero
alias Wg:=Finset.add_sum_erase
alias Wh:=left_ne_zero_of_mul
alias Wi:=Nat.mul_left_cancel
alias Wj:=Nat.mul_le_mul_left
alias Wk:=Finset.sum_subset
alias Wl:=Finset.mem_insert
alias Wm:=succ_nsmul
alias Wn:=not_lt
alias Wo:=div_div_eq_mul_div
alias Wp:=ZMod.val_injective
alias Wq:=Real.log_two_gt_d9
alias Wr:=Real.exp_one_lt_d9
alias Ws:=Nat.sub_add_cancel
alias Wt:=squeeze_zero_norm
alias Wu:=div_pos
alias Wv:=WeierstrassCurve.Affine.nonsingular_add
alias Ww:=Set.disjoint_left
alias Wx:=Real.rpow_le_rpow
alias Wy:=Finset.single_le_sum
alias Wz:=mul_div_mul_left
alias W3:=ZMod.val_eq_zero
alias W4:=Real.one_le_rpow
alias W5:=Nat.gcd_mul_left
alias W6:=Finset.sum_empty
alias W7:=Complex.continuous_re
alias W8:=Complex.continuous_im
private theorem maxLeft {α : Type*} [LinearOrder α] {a b : α} : a ≤ max a b := Xl a b
private theorem maxRight {α : Type*} [LinearOrder α] {a b : α} : b ≤ max a b := Xa a b
private theorem minLeft {α : Type*} [LinearOrder α] {a b : α} : min a b ≤ a := min_le_left a b
private theorem minRight {α : Type*} [LinearOrder α] {a b : α} : min a b ≤ b := min_le_right a b

section
open _root_ renaming mul_le_mul_of_nonneg_right → mul_le_r, mul_le_mul_of_nonneg_left → mul_le_l
open Real (log log_pos rpow_add rpow_le_rpow rpow_nonneg)
open Nat (floor_le le_floor primeCounting)
open Complex (exp)
open Function (Injective)
namespace OMA.R_Erdos1109_erdos_1109_variants_konyagin_upper_R2

open Filter Finset
open scoped Pointwise

def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ X : ℕ in atTop, ∀ D : Fin 4 → Fin 4 → ℤ,
    (∀ i j, D i j = -D j i ∧ (D i j).natAbs ≤ X^4) →
    (∀ i j, i ≠ j → D i j ≠ 0) → ∀ U : Finset (Fin 4 → ℕ),
    (∀ p ∈ U, Injective p ∧ (∀ i, (p i).Prime ∧ p i ≤ X) ∧
      ∀ i j k, (p i : ℤ)^2 * D j k - (p j : ℤ)^2 * D i k + (p k : ℤ)^2 * D i j = 0) →
    (U.card : ℝ) ≤ (X : ℝ)^η

def H2 : Prop :=
  ∀ (J : Finset (ℕ × ℕ)) (M : ℕ), 0 < M → ∀ A ⊆ Icc 1 M, ∀ α : ℕ × ℕ → ℝ,
    (∀ x ∈ J, 0 < α x ∧ α x < 1) →
    (∀ x ∈ J, ∀ y ∈ J, x ≠ y →
      1 / (M : ℝ) ≤ |α x - α y| ∧ 1 / (M : ℝ) ≤ 1 - |α x - α y|) →
    ∑ x ∈ J, ‖∑ a ∈ A, exp (2 * Real.pi * Complex.I * ↑(α x * a))‖ ^ 2 ≤
      8 * (M : ℝ) * A.card

lemma pack_bins {ι : Type*} [DecidableEq ι] (J : Finset ι) (bin : ι → ℕ) :
    ∃ (B : Finset ι) (color : ι → ℕ) (T : Finset (Fin 4 → ι)),
      B ⊆ J ∧ B.card ≤ T.card ∧
      (∀ t ∈ T, Injective t ∧ ∀ i, t i ∈ J ∧ bin (t i) = bin (t 0)) ∧
      (∀ u ∈ J \ B, color u < 3) ∧
      ∀ u ∈ J \ B, ∀ v ∈ J \ B, bin u = bin v → color u = color v → u = v := by
  classical
  let fiber (k : ℕ) := J.filter (λ u ↦ bin u = k)
  let rank (k : ℕ) := Fintype.equivFin ↥(fiber k)
  let number (k : ℕ) (u : ι) := if h : u ∈ fiber k then (rank k ⟨u,h⟩).val else 0
  let color (u : ι) := number (bin u) u
  have own {u : ι} (hu : u ∈ J) : u ∈ fiber (bin u) := Qd.mpr ⟨hu,rfl⟩
  let B := J.filter (λ u ↦ 3 ≤ color u)
  have witness (u : ι) (hu : u ∈ B) :
      ∃ t : Fin 4 → ι, t 3 = u ∧ Injective t ∧
        ∀ i, t i ∈ J ∧ bin (t i) = bin (t 0) := by
    obtain ⟨huJ, u0⟩ := Qd.mp hu
    let k := bin u
    let r := rank k ⟨u,own huJ⟩
    have hr : 3 ≤ r.val := by simpa [color,number,own huJ,r,k] using u0
    let ix (i : Fin 4) : Fin (Fintype.card ↥(fiber k)) :=
      if i.val < 3 then ⟨i.val, by omega⟩ else r
    have hix : Injective ix := by
      intro i j af
      have he := congrArg Fin.val af
      dsimp [ix] at he
      split_ifs at he <;> apply Fin.ext <;> simp_all <;> omega
    let t (i : Fin 4) : ι := ((rank k).symm (ix i)).val
    have ht (i : Fin 4) := Qd.mp ((rank k).symm (ix i)).property
    refine ⟨t, ?_, ?_, λ i ↦ ⟨(ht i).1, (ht i).2.trans (ht 0).2.symm⟩⟩
    · simp [t,ix,r]
    · intro i j he
      exact hix ((rank k).symm.injective (Subtype.ext he))
  choose w hw using witness
  let T := B.attach.image (λ u ↦ w u.val u.property)
  refine ⟨B,color,T, Xg _ _, ?_, ?_, ?_, ?_⟩
  · have hi : Injective (λ u : ↥B ↦ w u.val u.property) := by
      intro u v he
      apply Subtype.ext
      exact (hw u.val u.property).1.symm.trans
        ((congrFun he 3).trans (hw v.val v.property).1)
    simp [T,XV _ hi]
  · intro t ht
    obtain ⟨u,_,rfl⟩ := QC.mp ht
    exact (hw u.val u.property).2
  · intro u hu
    obtain ⟨hin,g28⟩ := mem_sdiff.mp hu
    exact lt_of_not_ge (λ h ↦ g28 (Qd.mpr ⟨hin,h⟩))
  · intro u hu v hv hb hc
    have hu' := own (mem_sdiff.mp hu).1
    have hv' : v ∈ fiber (bin u) := Qd.mpr ⟨(mem_sdiff.mp hv).1,hb.symm⟩
    change number (bin u) u = number (bin v) v at hc
    rw [← hb] at hc
    simp only [number,Zf hu',Zf hv'] at hc
    exact congrArg Subtype.val ((rank _).injective (Fin.ext hc))

private theorem succ_le_geometric (r : ℝ) (hr : 1 < r) (a : ℕ) :
    (a : ℝ) + 1 ≤ (1 + (r - 1)⁻¹) * r ^ a := by
  have h₁ := a.cast_le_pow_div_sub hr
  have h₂ : (1 : ℝ) ≤ r ^ a := one_le_pow₀ hr.le
  calc
    (a : ℝ) + 1 ≤ r ^ a / (r - 1) + r ^ a := Qu h₁ h₂
    _ = (1 + (r - 1)⁻¹) * r ^ a := by ring

private theorem divisors_card_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let r : ℝ := (2 : ℝ) ^ ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  let c : ℝ := 1 + (r - 1)⁻¹
  have hc : 1 ≤ c := by
    have hh : 0 ≤ (r - 1)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hr.le)
    dsimp [c]
    linarith
  have ei : 0 < c := Qi Zp hc
  have ht : Tendsto (λ p : ℕ ↦ (p : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (2 : ℝ)))
  refine ⟨c ^ N, Q0 ei _, ?_⟩
  intro n
  by_cases hn : n = 0
  · simp [hn, Real.zero_rpow hε.ne']
  have c36     (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p : ℝ) + 1 ≤
        (if p < N then c else 1) * ((p : ℝ) ^ ε) ^ n.factorization p := by
    have n8 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases qh : p < N
    · rw [Qe qh]
      exact (succ_le_geometric r hr _).trans (mul_le_l
        (pow_le_pow_left₀ (by positivity) (Wx (by norm_num) n8 hε.le) _)
        ei.le)
    · rw [Qa qh, Zs]
      have hh : (n.factorization p : ℝ) + 1 ≤ (2 : ℝ) ^ n.factorization p := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n.factorization p))
      exact hh.trans (pow_le_pow_left₀ (by norm_num) (hN p (Nat.le_of_not_gt qh)) _)
  have a01       : (∏ p ∈ n.primeFactors, if p < N then c else 1) ≤ c ^ N := by
    rw [Finset.prod_ite]
    simp only [Finset.prod_const_one, mul_one, Finset.prod_const]
    apply pow_le_pow_right₀ hc
    exact (ZD (show n.primeFactors.filter (λ p ↦ p < N) ⊆
      Finset.range N from λ p hp ↦ ZN.mpr (Qd.mp hp).2)).trans
        (by rw [Finset.card_range])
  have c19 : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p) =
      (n : ℝ) ^ ε := by
    simp_rw [← Real.rpow_mul_natCast (Qj _) ε,
      QX ε, Real.rpow_natCast_mul (Qj _) _ ε]
    rw [Real.finsetProd_rpow _ _ (λ _ _ ↦ by positivity)]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      rw [Nat.card_divisors hn]
      push_cast
      rfl
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < N then c else 1) * ((p : ℝ) ^ ε) ^ n.factorization p :=
      Finset.prod_le_prod (λ p _ ↦ by positivity) c36
    _ = (∏ p ∈ n.primeFactors, if p < N then c else 1) * (n : ℝ) ^ ε := by
      rw [Finset.prod_mul_distrib, c19]
    _ ≤ c ^ N * (n : ℝ) ^ ε := mul_le_r a01 (by positivity)

lemma count_fibers {ι κ : Type*} [DecidableEq κ] (S : Finset ι) (f : ι → κ) (B : ℝ)
    (h : ∀ k ∈ S.image f, ((S.filter (λ u ↦ f u = k)).card : ℝ) ≤ B) :
    (S.card : ℝ) ≤ ((S.image f).card : ℝ) * B := by
  have eq := Za (s := S) (t := S.image f) (g := f)
    (λ i hi ↦ Zr _ hi) (λ _ ↦ (1 : ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at eq
  rw [← eq]
  simpa using Qs h

lemma count_patterns (η : ℝ) (hη : 0 < η) : ∀ᶠ X : ℕ in atTop,
    ∀ L : ℕ, 0 < L → L ≤ X^4 → ∀ S : Finset (Fin 4 → Fin 4 → ℤ),
    (∀ d ∈ S, (∀ i j, d i j = -d j i ∧ (d i j).natAbs ≤ L) ∧
      (∀ i j, i ≠ j → d i j ≠ 0) ∧
      d 0 1 * d 2 3 - d 0 2 * d 1 3 + d 0 3 * d 1 2 = 0) →
    (S.card : ℝ) ≤ (X : ℝ)^η * L^4 := by
  classical
  let δ := η / 48
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C,hC,τ⟩ := divisors_card_le_rpow δ hδ
  have grow := ((tendsto_rpow_atTop (half_pos hη)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (72*C^3)
  filter_upwards [grow,eventually_ge_atTop (1 : ℕ)] with X d30 hX
  intro L hL hLX S spec
  let factors (n : ℤ) := n.natAbs.divisors.image (λ d : ℕ ↦ (d : ℤ)) ∪
    n.natAbs.divisors.image (λ d : ℕ ↦ -(d : ℤ))
  have mem_factors {a b n : ℤ} (hn : n ≠ 0) (he : a*b = n) : a ∈ factors n := by
    have ha : a.natAbs ∈ n.natAbs.divisors := Nat.mem_divisors.mpr
      ⟨⟨b.natAbs,by rw [← he, Int.natAbs_mul]⟩, Int.natAbs_ne_zero.mpr hn⟩
    by_cases h : 0 ≤ a
    · exact mem_union_left _ (QC.mpr ⟨_,ha,Int.natAbs_of_nonneg h⟩)
    · exact mem_union_right _ (QC.mpr ⟨_,ha,by rw [Int.ofNat_natAbs_of_nonpos (by omega : a ≤ 0)]; simp⟩)
  let B := 2 * C * ((X : ℝ)^8)^δ
  have factor_bound (n : ℤ) (hn : n.natAbs ≤ L^2) : ((factors n).card : ℝ) ≤ B := by
    have hc : (factors n).card ≤ 2 * n.natAbs.divisors.card :=
      (card_union_le _ _).trans (by have h1 := XU (f := λ d : ℕ ↦ (d : ℤ)) (s := n.natAbs.divisors)
                                    have h2 := XU (f := λ d : ℕ ↦ -(d : ℤ)) (s := n.natAbs.divisors)
                                    omega)
    have hnX : n.natAbs ≤ X^8 := hn.trans (by calc
      L^2 ≤ (X^4)^2 := Qx hLX 2
      _ = _ := by ring)
    have hr := Wx (Qj n.natAbs) (by exact_mod_cast hnX : (n.natAbs : ℝ) ≤ (X : ℝ)^8) hδ.le
    calc
      _ ≤ 2*(n.natAbs.divisors.card : ℝ) := by exact_mod_cast hc
      _ ≤ _ := by dsimp [B]; nlinarith only [τ n.natAbs,mul_le_l hr hC.le]
  let key (d : Fin 4 → Fin 4 → ℤ) := (d 0 1*d 2 3, d 0 2*d 1 3)
  let small := Icc (-(L^2 : ℕ) : ℤ) ((L^2 : ℕ) : ℤ)
  have prod_size {d} (hd : d ∈ S) (i j k l : Fin 4) :
      (d i j * d k l).natAbs ≤ L^2 := by
    rw [Int.natAbs_mul,pow_two]
    exact QG ((spec d hd).1 i j).2 ((spec d hd).1 k l).2
  have in_small {z : ℤ} (hz : z.natAbs ≤ L^2) : z ∈ small := by
    apply mem_Icc.mpr
    omega
  have g54 : (S.image key).card ≤ (2*L^2+1)^2 := by
    have sub : S.image key ⊆ small ×ˢ small := by
      intro k hk
      obtain ⟨d,hd,rfl⟩ := QC.mp hk
      exact mem_product.mpr ⟨in_small (prod_size hd 0 1 2 3),in_small (prod_size hd 0 2 1 3)⟩
    apply (ZD sub).trans_eq
    have size : small.card = 2*L^2+1 := by
      rw [show small = Icc (-(L^2 : ℕ) : ℤ) ((L^2 : ℕ) : ℤ) by rfl, Int.card_Icc]
      omega
    rw [Xh,size]; ring
  have each (k : ℤ × ℤ) (hk : k ∈ S.image key) :
      ((S.filter (λ d ↦ key d = k)).card : ℝ) ≤ B^3 := by
    obtain ⟨base,m6,rfl⟩ := QC.mp hk
    let a := (key base).1
    let b := (key base).2
    let c := b-a
    have basec : base 0 3 * base 1 2 = c := by
      dsimp [c,b,a,key]
      linarith [(spec base m6).2.2]
    let encode (d : Fin 4 → Fin 4 → ℤ) := (d 0 1,d 0 2,d 0 3)
    let V := S.filter (λ d ↦ key d = key base)
    have prods {d} (hd : d ∈ V) : d 0 1*d 2 3 = a ∧ d 0 2*d 1 3 = b ∧ d 0 3*d 1 2 = c := by
      obtain ⟨hs,he⟩ := Qd.mp hd
      have ha := congrArg Prod.fst he
      have hb := congrArg Prod.snd he
      change d 0 1*d 2 3 = a at ha
      change d 0 2*d 1 3 = b at hb
      exact ⟨ha,hb,by dsimp [c]; linarith [(spec d hs).2.2]⟩
    have nz := (spec base m6).2.1
    have hzA : a ≠ 0 := QP (nz 0 1 (by decide)) (nz 2 3 (by decide))
    have hzB : b ≠ 0 := QP (nz 0 2 (by decide)) (nz 1 3 (by decide))
    have hzC : c ≠ 0 := basec ▸ QP (nz 0 3 (by decide)) (nz 1 2 (by decide))
    have maps : Set.MapsTo encode V (↑(factors a ×ˢ (factors b ×ˢ factors c)) : Set (ℤ × ℤ × ℤ)) := by
      intro d hd
      obtain ⟨ha,hb,hc⟩ := prods hd
      change (d 0 1,d 0 2,d 0 3) ∈ factors a ×ˢ (factors b ×ˢ factors c)
      exact mem_product.mpr ⟨mem_factors hzA ha,mem_product.mpr ⟨mem_factors hzB hb,mem_factors hzC hc⟩⟩
    have inj : Set.InjOn encode V := by
      intro d hd e he hh
      obtain ⟨ha,hb,hc⟩ := prods hd
      obtain ⟨ca,fx,hc'⟩ := prods he
      obtain ⟨oo,h02,h03⟩ : d 0 1 = e 0 1 ∧ d 0 2 = e 0 2 ∧ d 0 3 = e 0 3 := by
        simpa [encode] using hh
      have nd := (spec e (Qd.mp he).1).2.1
      rw [oo] at ha
      rw [h02] at hb
      rw [h03] at hc
      have ag := mul_left_cancel₀ (nd 0 1 (by decide)) (ha.trans ca.symm)
      have om := mul_left_cancel₀ (nd 0 2 (by decide)) (hb.trans fx.symm)
      have a3 := mul_left_cancel₀ (nd 0 3 (by decide)) (hc.trans hc'.symm)
      have skew (i j) := ((spec d (Qd.mp hd).1).1 i j).1
      have skew' (i j) := ((spec e (Qd.mp he).1).1 i j).1
      have upper (i j : Fin 4) (h : i < j) : d i j = e i j := by
        fin_cases i <;> fin_cases j <;> first | assumption | exfalso; revert h; decide
      funext i j
      rcases lt_trichotomy i j with h | rfl | h
      · exact upper i j h
      · linarith only [skew i i,skew' i i]
      · rw [skew i j,skew' i j,upper j i h]
    have bound := card_le_card_of_injOn encode maps inj
    simp only [Xh] at bound
    have b0 : 0 ≤ B := by dsimp [B]; positivity
    have ab := factor_bound a (prod_size m6 0 1 2 3)
    have bb := factor_bound b (prod_size m6 0 2 1 3)
    have cb := factor_bound c (basec ▸ prod_size m6 0 3 1 2)
    calc
      _ ≤ ((factors a).card : ℝ) * ((factors b).card * ((factors c).card : ℝ)) := by exact_mod_cast bound
      _ ≤ B*(B*B) := Qt ab (Qt bb cb (Qj _) b0)
        (Q6 (Qj _) (Qj _)) b0
      _ = _ := by ring
  have hh := count_fibers S key (B^3) each
  have hI : ((S.image key).card : ℝ) ≤ 9*(L : ℝ)^4 := by
    have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(L : ℝ)^2+1)
      (by nlinarith [one_le_pow₀ hl (n := 2)] : 2*(L : ℝ)^2+1 ≤ 3*(L : ℝ)^2) 2
    exact (by exact_mod_cast g54 : ((S.image key).card : ℝ) ≤ (2*(L : ℝ)^2+1)^2).trans (by nlinarith only [h])
  have c5 : 0 < (X : ℝ) := by exact_mod_cast hX
  have eqp : (((X : ℝ)^8)^δ)^3 = (X : ℝ)^(η/2) := by
    rw [← Real.rpow_natCast_mul c5.le,← Real.rpow_mul_natCast c5.le]
    congr 1
    dsimp [δ]
    ring
  calc
    _ ≤ 9*(L : ℝ)^4 * B^3 := hh.trans (mul_le_r hI (by dsimp [B]; positivity))
    _ = (72*C^3) * (X : ℝ)^(η/2) * L^4 := by
      dsimp [B]
      rw [XW,eqp]; ring
    _ ≤ (X : ℝ)^(η/2) * (X : ℝ)^(η/2) * L^4 := by gcongr; exact d30
    _ = _ := by rw [← XG c5]; congr 2; ring

lemma recover_numerator {p q r s b c : ℕ} (cop : p.Coprime q) (hr : r < p^2) (hs : s < p^2)
    (he : (r : ℤ)*q^2 - (b : ℤ)*p^2 = (s : ℤ)*q^2 - (c : ℤ)*p^2) : r = s := by
  have cp : IsCoprime ((p : ℤ)^2) ((q : ℤ)^2) := cop.isCoprime.pow
  have dvd : (p : ℤ)^2 ∣ (r : ℤ)-s := cp.dvd_of_dvd_mul_right
    ⟨(b : ℤ)-c,by linarith only [he]⟩
  have small : ((r : ℤ)-s).natAbs < ((p : ℤ)^2).natAbs := by
    simp only [Int.natAbs_pow,Int.natAbs_natCast]
    omega
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd small
  omega

lemma count_quadruples (points : H1) :
    ∀ η : ℝ, 0 < η → ∀ᶠ X : ℕ in atTop, ∀ Y : ℝ, 1 ≤ Y →
    ∀ T : Finset (Fin 4 → ℕ × ℕ),
      (∀ t ∈ T, Injective (λ i ↦ (t i).1) ∧
        (∀ i, (t i).1.Prime ∧ (t i).1 ≤ X ∧ 0 < (t i).2 ∧ (t i).2 < (t i).1^2) ∧
        ∀ i j, |((t i).2 : ℝ) * (t j).1^2 - (t j).2 * ((t i).1 : ℝ)^2| ≤ Y) →
      (T.card : ℝ) ≤ (X : ℝ)^η * Y^4 := by
  classical
  intro η hη
  filter_upwards [points (η/2) (half_pos hη), count_patterns (η/2) (half_pos hη),
    eventually_ge_atTop (1 : ℕ)] with X fixed patterns hX
  intro Y hY T spec
  let L := min ⌊Y⌋₊ (X^4)
  have hL : 0 < L := ZP (le_floor (by simpa using hY)) (Q0 (by omega) _)
  let minors (t : Fin 4 → ℕ × ℕ) (i j : Fin 4) :=
    ((t i).2 : ℤ) * (t j).1^2 - (t j).2 * ((t i).1 : ℤ)^2
  let den (t : Fin 4 → ℕ × ℕ) (i : Fin 4) := (t i).1
  have bounds (t) (ht : t ∈ T) (i j) : (minors t i j).natAbs ≤ L := by
    obtain ⟨_,v,sm⟩ := spec t ht
    have real_abs : ((minors t i j).natAbs : ℝ) =
        |((t i).2 : ℝ) * (t j).1^2 - (t j).2 * ((t i).1 : ℝ)^2| := by
      dsimp [minors]
      rw [← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,Int.cast_abs]
      push_cast
      rfl
    have prod_le (i j) : (t i).2 * (t j).1^2 ≤ X^4 := by
      have hi := (v i).2.2.2.le.trans (Qx (v i).2.1 2)
      exact (QG hi (Qx (v j).2.1 2)).trans_eq (by ring)
    have a : ((t i).2 : ℤ) * (t j).1^2 ≤ (X^4 : ℕ) := by exact_mod_cast prod_le i j
    have b : ((t j).2 : ℤ) * (t i).1^2 ≤ (X^4 : ℕ) := by exact_mod_cast prod_le j i
    have a0 : (0 : ℤ) ≤ (t i).2 * ((t j).1 : ℤ)^2 := by positivity
    have b0 : (0 : ℤ) ≤ (t j).2 * ((t i).1 : ℤ)^2 := by positivity
    apply le_min (le_floor (real_abs.le.trans (sm i j)))
    dsimp [minors]
    omega
  have skew (t) (i j) : minors t i j = -minors t j i := by dsimp [minors]; ring
  have nz (t) (ht : t ∈ T) (i j) (af : i ≠ j) : minors t i j ≠ 0 := by
    intro he
    obtain ⟨inj,v,_⟩ := spec t ht
    have cp := (ZS (v i).1 (v j).1).mpr (λ e ↦ af (inj e))
    have h := recover_numerator (s := 0) (c := 0) cp (v i).2.2.2
      (Q0 (v i).1.pos 2) (by simpa [minors] using he)
    exact (Nat.ne_of_gt (v i).2.2.1) h
  let S := T.image minors
  have nmat := patterns L hL minRight S (by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := QC.mp hd
    exact ⟨λ i j ↦ ⟨skew _ _ _,bounds t ht i j⟩,nz t ht,by dsimp [minors]; ring⟩)
  have fiber (d) (hd : d ∈ S) :
      ((T.filter (λ t ↦ minors t = d)).card : ℝ) ≤ (X : ℝ)^(η/2) := by
    obtain ⟨t₀,ht₀,rfl⟩ := QC.mp hd
    let V := T.filter (λ t ↦ minors t = minors t₀)
    have ns := fixed (minors t₀)
      (λ i j ↦ ⟨skew _ _ _,(bounds t₀ ht₀ i j).trans minRight⟩)
      (nz t₀ ht₀) (V.image den) (by
        intro p hp
        obtain ⟨t,ht,rfl⟩ := QC.mp hp
        obtain ⟨ht,he⟩ := Qd.mp ht
        obtain ⟨inj,v,_⟩ := spec t ht
        refine ⟨inj,λ i ↦ ⟨(v i).1,(v i).2.1⟩,?_⟩
        intro i j k
        rw [← he]
        dsimp [den,minors]
        ring)
    have inj : Set.InjOn den V := by
      intro t ht u hu he
      obtain ⟨ht,htd⟩ := Qd.mp ht
      obtain ⟨hu,hud⟩ := Qd.mp hu
      obtain ⟨it,vt,_⟩ := spec t ht
      obtain ⟨_,vu,_⟩ := spec u hu
      have pd (i) : (t i).1 = (u i).1 := congrFun he i
      have md := htd.trans hud.symm
      funext i
      obtain ⟨j,hj⟩ := exists_ne i
      have hh := congrFun (congrFun md i) j
      dsimp [minors] at hh
      rw [← pd i,← pd j] at hh
      apply Prod.ext (pd i)
      exact recover_numerator ((ZS (vt i).1 (vt j).1).mpr (λ e ↦ hj (it e).symm))
        (vt i).2.2.2 (by rw [pd]; exact (vu i).2.2.2) hh
    simpa only [Finset.card_image_iff.mpr inj] using ns
  have total := count_fibers T minors _ fiber
  have xl : 0 < (X : ℝ) := by exact_mod_cast hX
  have ly : (L : ℝ) ≤ Y := (by exact_mod_cast (min_le_left ⌊Y⌋₊ (X^4)) : (L : ℝ) ≤ ⌊Y⌋₊).trans
    (Xq (by linarith))
  calc
    _ ≤ ((X : ℝ)^(η/2) * L^4) * (X : ℝ)^(η/2) :=
      total.trans (mul_le_r nmat (by positivity))
    _ = (X : ℝ)^η * L^4 := by
      rw [mul_right_comm,← XG xl]; congr 2; ring
    _ ≤ _ := mul_le_l (pow_le_pow_left₀ (by positivity) ly 4) (by positivity)

lemma energy_at_prime (A : Finset ℕ) (hs : ∀ n ∈ A + A, Squarefree n)
    (p : ℕ) (hp : p.Prime) :
    (A.card : ℝ)^2 ≤ ∑ r ∈ (range (p^2)).erase 0,
      ‖∑ a ∈ A, exp (2 * Real.pi * Complex.I * ↑(((r : ℝ) / (p : ℝ)^2) * a))‖^2 := by
  classical
  let q := p^2
  have hq : 0 < q := Q0 hp.pos _
  let z := exp (2 * Real.pi * Complex.I / q)
  have hz := Complex.isPrimitiveRoot_exp q hq.ne'
  let S (r : ℕ) := ∑ a ∈ A, z^(a*r)
  have vanish (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) :
      ∑ r ∈ range q, (z^(a+b))^r = 0 := by
    have co := Nat.squarefree_iff_prime_squarefree.mp (hs _ (add_mem_add ha hb)) p hp
    have a8 : z ^ (a+b) ≠ 1 := by
      intro he
      exact co (by simpa [q,pow_two] using (hz.pow_eq_one_iff_dvd _).mp he)
    have aw : (z^(a+b))^q = 1 := by
      rw [← pow_mul,Nat.mul_comm,pow_mul,show z^q = 1 from hz.pow_eq_one,one_pow]
    have h := geom_sum_mul (z^(a+b)) q
    rw [aw,sub_self,Z5] at h
    exact h.resolve_right (ZT.mpr a8)
  have zero : ∑ r ∈ range q, (S r)^2 = 0 := by
    have term (r : ℕ) : (S r)^2 = ∑ a ∈ A, ∑ b ∈ A, (z^(a+b))^r := by
      simp only [S,pow_two,Finset.sum_mul_sum,← pow_add,← pow_mul,Nat.add_mul]
    simp_rw [term]
    rw [Xs]
    apply Wf
    intro a ha
    rw [Xs]
    exact Wf (λ b hb ↦ vanish _ ha _ hb)
  have erased := sum_erase_add (range q) (λ r ↦ (S r)^2) (ZN.mpr hq)
  have e0 : S 0 = (A.card : ℂ) := by simp [S]
  rw [zero,e0] at erased
  have d6 : ∑ r ∈ (range q).erase 0, (S r)^2 = -(A.card : ℂ)^2 := by
    linear_combination erased
  have bound := norm_sum_le ((range q).erase 0) (λ r ↦ (S r)^2)
  rw [d6,norm_neg,norm_pow] at bound
  simp only [Complex.norm_natCast,norm_pow] at bound
  convert bound using 2 with r
  congr 2
  apply Qc rfl
  intro a _
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  dsimp [q]
  push_cast
  ring

lemma bin_geometry {M X : ℕ} {Y : ℝ} (hm : 0 < M) (hXM : X^2 ≤ M)
    (hXY : (X : ℝ)^4 ≤ M * Y) :
    let α (u : ℕ × ℕ) := (u.2 : ℝ) / (u.1 : ℝ)^2
    let bin (u : ℕ × ℕ) := ⌊(M : ℝ) * α u⌋₊
    let valid (u : ℕ × ℕ) := u.1.Prime ∧ u.1 ≤ X ∧ 0 < u.2 ∧ u.2 < u.1^2
    (∀ u, valid u → 1 / (M : ℝ) ≤ α u ∧ α u ≤ 1 - 1 / M) ∧
    (∀ u v, valid u → valid v → bin u = bin v → u.1 = v.1 → u = v) ∧
    ∀ u v, valid u → valid v → bin u = bin v →
      |(u.2 : ℝ) * (v.1 : ℝ)^2 - v.2 * (u.1 : ℝ)^2| ≤ Y := by
  dsimp only
  have uh : (0 : ℝ) < M := by exact_mod_cast hm
  have denom {p : ℕ} (hp : p ≤ X) : (p : ℝ)^2 ≤ M := by
    exact_mod_cast (pow_le_pow_left' hp 2).trans hXM
  have near (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
      (hb : ⌊(M : ℝ)*x⌋₊ = ⌊(M : ℝ)*y⌋₊) : |x-y| < 1 / (M : ℝ) := by
    have h1 := Xq (Q6 uh.le hx)
    have h2 := Xq (Q6 uh.le hy)
    have h3 := Zw ((M : ℝ)*x)
    have h4 := Zw ((M : ℝ)*y)
    rw [hb] at h1 h3
    rw [XM]
    constructor
    · rw [neg_lt,neg_sub,lt_div_iff₀ uh]
      linarith
    · apply (lt_div_iff₀ uh).mpr
      linarith
  constructor
  · rintro ⟨p,r⟩ ⟨hp,hX,hr,hrp⟩
    change 1 / (M : ℝ) ≤ (r : ℝ) / (p : ℝ)^2 ∧ _ / _ ≤ _
    have hq : 0 < (p : ℝ)^2 := by exact_mod_cast Q0 hp.pos 2
    have dlo : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have dhi : (r : ℝ) + 1 ≤ (p : ℝ)^2 := by exact_mod_cast hrp
    have dq := denom hX
    constructor
    · exact (ZV hq dq).trans (div_le_div_of_nonneg_right dlo hq.le)
    · have hi : (r : ℝ) / (p : ℝ)^2 + 1 / (p : ℝ)^2 ≤ 1 := by
        rw [← add_div,div_le_one hq]
        exact dhi
      linarith [ZV hq dq]
  constructor
  · rintro ⟨p,r⟩ ⟨s,t⟩ ⟨hp,qt,hr,hrp⟩ ⟨hs,hsX,ht,hts⟩ hb he
    change p = s at he
    subst s
    congr 1
    have hq : 0 < (p : ℝ)^2 := by exact_mod_cast Q0 hp.pos 2
    have h := near ((r : ℝ)/p^2) ((t : ℝ)/p^2) (by positivity) (by positivity) hb
    rw [← sub_div,abs_div,XL hq] at h
    have h' := h.trans_le (ZV hq (denom qt))
    rw [div_lt_div_iff_of_pos_right hq, XM] at h'
    have hl : (r : ℝ) < t+1 := by linarith [h'.2]
    have hu : (t : ℝ) < r+1 := by linarith [h'.1]
    have hl' : r < t+1 := by exact_mod_cast hl
    have hu' : t < r+1 := by exact_mod_cast hu
    change r = t
    omega
  · rintro ⟨p,r⟩ ⟨s,t⟩ ⟨hp,qt,hr,hrp⟩ ⟨hs,hsX,ht,hts⟩ hb
    have kf : 0 < (p : ℝ)^2 := by exact_mod_cast Q0 hp.pos 2
    have cl : 0 < (s : ℝ)^2 := by exact_mod_cast Q0 hs.pos 2
    have h := near ((r : ℝ)/p^2) ((t : ℝ)/s^2) (by positivity) (by positivity) hb
    rw [div_sub_div _ _ kf.ne' cl.ne',abs_div,XL (Z9 kf cl)] at h
    have hX : (p : ℝ)^2 * (s : ℝ)^2 ≤ (X : ℝ)^4 := by
      rw [show (X : ℝ)^4 = (X : ℝ)^2 * (X : ℝ)^2 by ring]
      exact_mod_cast QG (Qx qt 2) (Qx hsX 2)
    change |(r : ℝ)* (s : ℝ)^2 - (t : ℝ)*(p : ℝ)^2| ≤ Y
    apply (ZB (a := (M : ℝ)) ?_ uh)
    have hh := (div_lt_div_iff₀ (Z9 kf cl) uh).mp h
    rw [QX ((p : ℝ)^2) (t : ℝ)] at hh
    linarith

lemma sample_colors (sieve : H2) (M : ℕ) (hM : 0 < M) (A : Finset ℕ) (hA : A ⊆ Icc 1 M)
    (G : Finset (ℕ × ℕ)) (α : ℕ × ℕ → ℝ) (c : ℕ × ℕ → ℕ)
    (edge : ∀ u ∈ G, 1 / (M : ℝ) ≤ α u ∧ α u ≤ 1 - 1 / M)
    (hc : ∀ u ∈ G, c u < 3)
    (inj : ∀ u ∈ G, ∀ v ∈ G, ⌊(M : ℝ) * α u⌋₊ = ⌊(M : ℝ) * α v⌋₊ → c u = c v → u = v) :
    ∑ u ∈ G, ‖∑ a ∈ A, exp (2 * Real.pi * Complex.I * ↑(α u * a))‖^2 ≤
      48 * (M : ℝ) * A.card := by
  classical
  let bin (u : ℕ × ℕ) := ⌊(M : ℝ) * α u⌋₊
  let key (u : ℕ × ℕ) := 2 * c u + bin u % 2
  let F (u : ℕ × ℕ) := ‖∑ a ∈ A, exp (2 * Real.pi * Complex.I * ↑(α u * a))‖^2
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hd : 0 < 1 / (M : ℝ) := by positivity
  have gap {u v : ℕ × ℕ} (hu : u ∈ G) (hv : v ∈ G) (hb : bin u + 2 ≤ bin v) :
      1 / (M : ℝ) ≤ α v - α u := by
    have h1 : (M : ℝ) * α u < (bin u : ℝ) + 1 := Zw _
    have h2 : (bin v : ℝ) ≤ M * α v := Xq (Q6 hm.le (hd.le.trans (edge v hv).1))
    have h3 : (bin u : ℝ) + 2 ≤ bin v := by exact_mod_cast hb
    apply (div_le_iff₀ hm).mpr
    linarith
  have per (k : ℕ) : ∑ u ∈ G.filter (λ u ↦ key u = k), F u ≤ 8 * (M : ℝ) * A.card := by
    apply sieve _ M hM A hA α
    · intro u hu
      obtain ⟨lo,hi⟩ := edge u (Qd.mp hu).1
      constructor <;> linarith
    · intro u hu v hv a8
      obtain ⟨hu,hu'⟩ := Qd.mp hu
      obtain ⟨hv,hv'⟩ := Qd.mp hv
      have hk : 2*c u + bin u%2 = 2*c v + bin v%2 := hu'.trans hv'.symm
      have g78 : bin u ≠ bin v := λ hb ↦ a8 (inj _ hu _ hv hb (by omega))
      obtain ⟨ul,ur⟩ := edge u hu
      obtain ⟨vl,vr⟩ := edge v hv
      constructor
      · rcases Q9 g78 with h | h
        · exact (gap hu hv (by omega)).trans (by rw [X6]; exact Xm _)
        · exact (gap hv hu (by omega)).trans (Xm _)
      · rw [le_sub_comm]
        apply ZR.mpr
        constructor <;> linarith
  have maps (u) (hu : u ∈ G) : key u ∈ range 6 := by
    have := hc u hu
    apply ZN.mpr
    dsimp [key]
    omega
  calc
    _ = ∑ k ∈ range 6, ∑ u ∈ G.filter (λ u ↦ key u = k), F u :=
      (Za maps F).symm
    _ ≤ ∑ _k ∈ range 6, 8 * (M : ℝ) * A.card := Qs λ k _ ↦ per k
    _ = _ := by simp; ring

lemma finite_bound (sieve : H2) (X M : ℕ) (Y K : ℝ) (hm : 0 < M) (hXM : X^2 ≤ M)
    (hXY : (X : ℝ)^4 ≤ M * Y)
    (count : ∀ T : Finset (Fin 4 → ℕ × ℕ),
      (∀ t ∈ T, Injective (λ i ↦ (t i).1) ∧
        (∀ i, (t i).1.Prime ∧ (t i).1 ≤ X ∧ 0 < (t i).2 ∧ (t i).2 < (t i).1^2) ∧
        ∀ i j, |((t i).2 : ℝ) * (t j).1^2 - (t j).2 * ((t i).1 : ℝ)^2| ≤ Y) →
      (T.card : ℝ) ≤ K)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 M) (hs : ∀ n ∈ A+A, Squarefree n) :
    (((range (X+1)).filter Nat.Prime).card : ℝ) * (A.card : ℝ)^2 ≤
      48 * (M : ℝ) * A.card + K * (A.card : ℝ)^2 := by
  classical
  let P := (range (X+1)).filter Nat.Prime
  let J := (P ×ˢ range (X^2)).filter (λ u ↦ 0 < u.2 ∧ u.2 < u.1^2)
  let α (u : ℕ × ℕ) := (u.2 : ℝ) / (u.1 : ℝ)^2
  let bin (u : ℕ × ℕ) := ⌊(M : ℝ) * α u⌋₊
  let F (u : ℕ × ℕ) := ‖∑ a ∈ A, exp (2 * Real.pi * Complex.I * ↑(α u * a))‖^2
  have valid {u : ℕ × ℕ} :
      u ∈ J ↔ u.1.Prime ∧ u.1 ≤ X ∧ 0 < u.2 ∧ u.2 < u.1^2 := by
    simp only [J,P,mem_filter,mem_product,mem_range,Nat.lt_succ_iff]
    constructor
    · tauto
    · rintro ⟨hp,hx,hr,hq⟩
      exact ⟨⟨⟨hx,hp⟩, hq.trans_le (Qx hx 2)⟩,hr,hq⟩
  obtain ⟨edge, same, minor⟩ := bin_geometry hm hXM hXY
  obtain ⟨B,c,T,hBJ,hBT,quad,hc,hi⟩ := pack_bins J bin
  have hTK : (T.card : ℝ) ≤ K := by
    apply count T
    intro t ht
    obtain ⟨ti,tm⟩ := quad t ht
    have tv (i) := valid.mp (tm i).1
    have beq (i j) := (tm i).2.trans (tm j).2.symm
    exact ⟨λ i j he ↦ ti (same _ _ (tv i) (tv j) (beq i j) he),tv,
      λ i j ↦ minor _ _ (tv i) (tv j) (beq i j)⟩
  have good : ∑ u ∈ J \ B, F u ≤ 48 * (M : ℝ) * A.card :=
    sample_colors sieve M hm A hA _ α c (λ u hu ↦ edge _ (valid.mp (mem_sdiff.mp hu).1)) hc hi
  have bad : ∑ u ∈ B, F u ≤ K * (A.card : ℝ)^2 := by
    have point (u : ℕ × ℕ) : F u ≤ (A.card : ℝ)^2 := by
      apply pow_le_pow_left₀ (Wb _) _ 2
      calc
        _ ≤ _ := norm_sum_le _ _
        _ = (A.card : ℝ) := by
          simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
    calc
      _ ≤ ∑ _u ∈ B, (A.card : ℝ)^2 := Qs λ u _ ↦ point u
      _ = (B.card : ℝ) * (A.card : ℝ)^2 := by simp
      _ ≤ _ := mul_le_r ((by exact_mod_cast hBT : (B.card : ℝ) ≤ T.card).trans hTK)
        (Q4 _)
  have spec (u : ℕ × ℕ) : u ∈ J ↔ u.1 ∈ P ∧ u.2 ∈ (range (u.1^2)).erase 0 := by
    rw [valid]
    simp only [P,mem_filter,mem_range,Nat.lt_succ_iff,Xt]
    simp only [ne_eq, Nat.pos_iff_ne_zero]
    tauto
  calc
    _ = ∑ _p ∈ P, (A.card : ℝ)^2 := by simp [P]
    _ ≤ ∑ p ∈ P, ∑ r ∈ (range (p^2)).erase 0, F (p,r) :=
      Qs λ p hp ↦ energy_at_prime A hs p (Qd.mp hp).2
    _ = ∑ u ∈ J, F u := (sum_finset_product J P _ spec).symm
    _ = (∑ u ∈ J \ B, F u) + ∑ u ∈ B, F u := (sum_sdiff hBJ).symm
    _ ≤ _ := Qu good bad

theorem pi_lower :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) / 2 / log (n : ℝ) ≤ (primeCounting n : ℝ) := by
  have h0 : ∀ᶠ x : ℝ in atTop, ‖log x‖ ≤ (9 / 100 : ℝ) * ‖x‖ :=
    Real.isLittleO_log_id_atTop.bound (by norm_num)
  have h1 : ∀ᶠ n : ℕ in atTop,
      ‖log ((n : ℝ) + 1)‖ ≤ (9 / 100 : ℝ) * ‖(n : ℝ) + 1‖ :=
    (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ))).eventually h0
  filter_upwards [h1, eventually_ge_atTop 2] with n hn hn2
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have nf : 0 < log (n : ℝ) := X9 (by linarith)
  have hl : log ((n : ℝ) + 1) ≤ 9 / 100 * ((n : ℝ) + 1) := by
    have h := (Real.le_norm_self _).trans hn
    rwa [Xu (by linarith)] at h
  have h2 := Chebyshev.pi_ge n
  have kh : (0.6931471803 : ℝ) < log 2 := Wq
  have h3 : (n : ℝ) * 0.6931471803 ≤ (n : ℝ) * log 2 :=
    mul_le_l kh.le (by linarith)
  refine Qw ?_ h2
  rw [div_le_div_iff₀ nf nf]
  apply mul_le_r _ nf.le
  linarith

lemma primes_at_cutoff :
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
      (N : ℝ)^(4/15-η) ≤ (((range (⌊(N : ℝ)^(4/15 : ℝ)⌋₊+1)).filter Nat.Prime).card : ℝ) := by
  intro η hη
  have hX : Tendsto (λ N : ℕ ↦ ⌊(N : ℝ) ^ ((4 : ℝ) / 15)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_rpow_atTop (by norm_num)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hA : ∀ᶠ N : ℕ in atTop,
      ((⌊(N : ℝ) ^ ((4 : ℝ) / 15)⌋₊ : ℕ) : ℝ) / 2 /
          log ((⌊(N : ℝ) ^ ((4 : ℝ) / 15)⌋₊ : ℕ) : ℝ) ≤
        (primeCounting ⌊(N : ℝ) ^ ((4 : ℝ) / 15)⌋₊ : ℝ) ∧
      2 ≤ ⌊(N : ℝ) ^ ((4 : ℝ) / 15)⌋₊ :=
    hX.eventually (pi_lower.and (eventually_ge_atTop 2))
  have hB : ∀ᶠ N : ℕ in atTop, ‖log (N : ℝ)‖ ≤ (1 / 4 : ℝ) * ‖(N : ℝ) ^ η‖ :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      ((isLittleO_log_rpow_atTop hη).bound (by norm_num))
  filter_upwards [hA, hB, eventually_ge_atTop 2] with N hA hB hN2
  obtain ⟨hpi, hX2⟩ := hA
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have oz : (0 : ℝ) < N := by linarith
  have hP : (0 : ℝ) ≤ (N : ℝ) ^ ((4 : ℝ) / 15) := XC oz.le _
  have js : ((⌊(N : ℝ) ^ ((4 : ℝ) / 15)⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) ^ ((4 : ℝ) / 15) :=
    Xq hP
  have g82 : (N : ℝ) ^ ((4 : ℝ) / 15) < ((⌊(N : ℝ) ^ ((4 : ℝ) / 15)⌋₊ : ℕ) : ℝ) + 1 :=
    Zw _
  have hXr : (2 : ℝ) ≤ ((⌊(N : ℝ) ^ ((4 : ℝ) / 15)⌋₊ : ℕ) : ℝ) := by exact_mod_cast hX2
  have v7 : ((Finset.range (⌊(N : ℝ) ^ ((4 : ℝ) / 15)⌋₊ + 1)).filter Nat.Prime).card =
      primeCounting ⌊(N : ℝ) ^ ((4 : ℝ) / 15)⌋₊ := by
    rw [primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rw [v7]
  generalize ⌊(N : ℝ) ^ ((4 : ℝ) / 15)⌋₊ = X at hpi hX2 js g82 hXr ⊢
  have hPN : (N : ℝ) ^ ((4 : ℝ) / 15) ≤ N := by
    calc (N : ℝ) ^ ((4 : ℝ) / 15) ≤ (N : ℝ) ^ (1 : ℝ) :=
          X8 (by linarith) (by norm_num)
      _ = N := Real.rpow_one _
  have b42 : 0 < log (X : ℝ) := X9 (by linarith)
  have e83 : 0 < log (N : ℝ) := X9 (by linarith)
  have i14 : log (X : ℝ) ≤ log (N : ℝ) :=
    Qv (by linarith) (by linarith)
  have hNη : 0 < (N : ℝ) ^ η := Xo oz _
  have h4 : 4 * log (N : ℝ) ≤ (N : ℝ) ^ η := by
    rw [Xu e83.le, Xu hNη.le] at hB
    linarith
  refine Qw ?_ hpi
  rw [Real.rpow_sub oz, div_le_div_iff₀ hNη b42]
  have h5 : (N : ℝ) ^ ((4 : ℝ) / 15) ≤ 2 * (X : ℝ) := by linarith
  have h6 : log (X : ℝ) ≤ (N : ℝ) ^ η / 4 := by linarith
  calc (N : ℝ) ^ ((4 : ℝ) / 15) * log (X : ℝ)
      ≤ (2 * (X : ℝ)) * ((N : ℝ) ^ η / 4) := Qt h5 h6 b42.le (by linarith)
    _ = (X : ℝ) / 2 * (N : ℝ) ^ η := by ring

theorem main : H1 → H2 → type_of% @Erdos1109.erdos_1109.variants.konyagin_upper := by
  classical
  intro points sieve ε hε
  have quadruples := count_quadruples points
  let η := min (1/30 : ℝ) (ε/4)
  have hη : 0 < η := ZP (by norm_num) (by positivity)
  have hη₁ : η ≤ 1/30 := minLeft
  have hη₂ : η ≤ ε/4 := minRight
  have g74 : Tendsto (λ N : ℕ ↦ ⌊(N : ℝ)^(4/15 : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
  have grow := ((tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  apply Asymptotics.IsBigO.of_bound 192
  filter_upwards [g74.eventually (quadruples η hη), primes_at_cutoff η hη, grow,
    eventually_ge_atTop (1 : ℕ)] with N vw hpr d7 hN
  let X := ⌊(N : ℝ)^(4/15 : ℝ)⌋₊
  let M := ⌈(N : ℝ)^(1+η)⌉₊
  let Y := (N : ℝ)^(1/15-η)
  let K := (X : ℝ)^η * Y^4
  let P := ((range (X+1)).filter Nat.Prime).card
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ug : (0 : ℝ) < N := by linarith
  have hr (a b : ℝ) (h : a ≤ b) := X8 hn h
  have power (a : ℝ) (k : ℕ) : ((N : ℝ)^a)^k = (N : ℝ)^(a*k) := by
    rw [Real.rpow_mul ug.le,Real.rpow_natCast]
  have hx : (X : ℝ) ≤ (N : ℝ)^(4/15 : ℝ) := Xq (by positivity)
  have hxN : (X : ℝ) ≤ N := hx.trans (by simpa using hr _ 1 (by norm_num : (4/15 : ℝ) ≤ 1))
  have d26 : (N : ℝ)^(1+η) ≤ M := Wd _
  have hnM : N ≤ M := by
    exact_mod_cast (show (N : ℝ) ≤ M from (by simpa using hr 1 (1+η) (by linarith) :
      (N : ℝ) ≤ (N : ℝ)^(1+η)).trans d26)
  have j28 : (M : ℝ) ≤ 2 * (N : ℝ)^(1+η) := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ (N : ℝ)^(1+η))
    change (⌈(N : ℝ)^(1+η)⌉₊ : ℝ) ≤ _
    linarith [W4 hn (by linarith : 0 ≤ 1+η)]
  have hxM : X^2 ≤ M := by
    have hh := pow_le_pow_left₀ (Qj (α := ℝ) X) hx 2
    rw [power] at hh
    exact_mod_cast hh.trans ((hr _ _ (by norm_num : (4/15 : ℝ)*2 ≤ 1)).trans
      ((Real.rpow_one _).le.trans (by exact_mod_cast hnM : (N : ℝ) ≤ M)))
  have hY : 1 ≤ Y := W4 hn (by linarith)
  have hXY : (X : ℝ)^4 ≤ M * Y := by
    calc
      _ ≤ ((N : ℝ)^(4/15 : ℝ))^4 := pow_le_pow_left₀ (by positivity) hx 4
      _ = (N : ℝ)^(1+η) * Y := by
        rw [power, ← XG ug]; congr 1; ring
      _ ≤ _ := mul_le_r d26 (by linarith)
  have hK : 2 * K ≤ (N : ℝ)^(4/15-η) := by
    have loss : K ≤ (N : ℝ)^(4/15-3*η) := by
      calc
        _ ≤ (N : ℝ)^η * Y^4 := mul_le_r (Wx (by positivity) hxN hη.le) (by positivity)
        _ = _ := by
          dsimp [Y]
          rw [power,← XG ug]; congr 1; ring
    calc
      _ ≤ (N : ℝ)^η * (N : ℝ)^(4/15-3*η) :=
        Qt d7 loss (by dsimp [K,Y]; positivity) (by positivity)
      _ = (N : ℝ)^(4/15-2*η) := by rw [← XG ug]; congr 1; ring
      _ ≤ _ := hr _ _ (by linarith)
  change (N : ℝ)^(4/15-η) ≤ P at hpr
  simp only [XD,Nat.abs_cast,Qb (XC (Qj _) _)]
  apply (Nat.le_floor_iff (by positivity)).mp
  unfold Erdos1109.f
  apply csSup_le
  · exact ⟨0,∅,by simp,by simp,rfl⟩
  rintro _ ⟨A,hA,hs,rfl⟩
  apply le_floor
  by_cases hz : A.card = 0
  · simp [hz,XC]
  have hzR : (0 : ℝ) < A.card := by exact_mod_cast Qk hz
  have bound := finite_bound sieve X M Y K (by omega) hxM hXY (vw Y hY) A
    (hA.trans (Icc_subset_Icc_right hnM)) hs
  change (P : ℝ) * (A.card : ℝ)^2 ≤ _ at bound
  have sub : (N : ℝ)^(4/15-η) * A.card ≤ 96 * M := by
    apply ZB (a := (A.card : ℝ)) _ hzR
    nlinarith only [bound,mul_le_r hpr (Q4 (A.card : ℝ)),
      mul_le_r hK (Q4 (A.card : ℝ))]
  have ht : (A.card : ℝ) ≤ 192 * (N : ℝ)^(11/15+2*η) := by
    apply le_of_mul_le_mul_left (a := (N : ℝ)^(4/15-η)) _ (Xo ug _)
    calc
      _ ≤ 192 * (N : ℝ)^(1+η) := by linarith
      _ = _ := by
        rw [mul_left_comm,← XG ug]
        congr 2; ring
  exact ht.trans (mul_le_l (hr _ _ (by linarith)) (by norm_num))

end OMA.R_Erdos1109_erdos_1109_variants_konyagin_upper_R2

end

section
open _root_ renaming Real → R, Rat → Q, Int → Z
open padicValNat renaming mul → vN_mul, eq_zero_of_not_dvd → vN_zero
open padicValRat renaming mul → vQ_mul, of_int → vQ_int, neg → vQ_neg, div → vQ_div, add_eq_min → vQ_add_min
open _root_ renaming padicValNat → vN, padicValRat → vQ, padicValInt → vZ, padicValNat_dvd_iff_le → dvd_iff_ord, one_le_padicValNat_of_dvd → ord_pos_of_dvd, dvd_mul_of_dvd_right → dvd_mul_r, dvd_mul_of_dvd_left → dvd_mul_l
open Real (dist_eq exp exp_nat_mul exp_pos log log_exp log_le_log log_mul log_nonneg log_one log_pos log_pow log_prod norm_eq_abs sq_sqrt sqrt_le_sqrt sqrt_nonneg sqrt_pos sqrt_sq)
open Finset (Icc card_biUnion_le card_erase_of_mem card_image_of_injOn card_le_card card_pos card_range card_univ filter_subset mem_Icc mem_biUnion mem_coe mem_erase mem_filter mem_image mem_image_of_mem mem_insert mem_range mem_union mem_univ mul_sum prod_congr prod_pow single_le_sum subset_univ sum_add_distrib sum_bij sum_comm sum_congr sum_const sum_eq_single sum_fiberwise_of_maps_to sum_insert sum_le_sum sum_le_sum_of_subset_of_nonneg sum_mul sum_nonneg sum_range_succ sum_sub_distrib sum_subset univ)
open Int (castRingHom cast_injective cast_natCast coe_castRingHom gcd_pos_iff isCoprime_iff_gcd_eq_one mul_ediv_cancel' natAbs natAbs_mul natAbs_natCast natAbs_ne_zero natAbs_neg natAbs_pos natAbs_pow natCast_dvd natCast_dvd_natCast natCast_ne_zero toNat_eq_zero)
open Nat (cast_mul cast_ofNat cast_one cast_pos cast_pow cast_sub factorization_def le_of_dvd mem_primeFactors prime_iff_prime_int prime_of_mem_primeFactors prime_two)
open Rat (num_div_den num_ne_zero)
open Function (Injective injective_id onFun)
open Fintype (card_bool card_coe card_fun sum_equiv)
namespace Erdos1109R2H1
open WeierstrassCurve.Affine
private lemma inaz {a:Z} (h:a≠0):a.natAbs≠0:=natAbs_ne_zero.mpr h
private lemma icnz {R:Type*} [AddGroupWithOne R] [CharZero R] {a:Z} (h:a≠0):(a:R)≠0:=Zo.mpr h
private lemma ncnz {R:Type*} [Semiring R] [CharZero R] {a:ℕ} (h:a≠0):(a:R)≠0:=Ze.mpr h
private lemma snz {α:Type*} [AddGroup α] {a b:α} (h:a≠b):a-b≠0:=ZT.mpr h
private lemma pmn {p n:ℕ} (hp:p∈n.primeFactors):p.Prime:=prime_of_mem_primeFactors hp
private lemma mnz {M:Type*} [MulZeroClass M] [NoZeroDivisors M] {a b:M} (ha:a≠0) (hb:b≠0):a*b≠0:=QP ha hb
private lemma pnz {M:Type*} [MonoidWithZero M] [NoZeroDivisors M] {a:M} (n:ℕ) (ha:a≠0):a^n≠0:=Zi n ha
private lemma indm {a:ℕ} {b:Z} (h:a∣b.natAbs):(a:Z)∣b:=natCast_dvd.mpr h
private lemma indp {a:ℕ} {b:Z} (h:(a:Z)∣b):a∣b.natAbs:=natCast_dvd.mp h
private lemma mlr {a b c:R} (h:a≤b) (hc:0≤c):a*c≤b*c:=mul_le_mul_of_nonneg_right h hc
private lemma mll {a b c:R} (h:a≤b) (hc:0≤c):c*a≤c*b:=XP h hc
open Filter Finset WeierstrassCurve
def L179 {F:Type*} [CommRing F] (e1 e2:F):WeierstrassCurve.Affine F where
 a₁:=0
 a₂:=-(e1+e2)
 a₃:=0
 a₄:=e1*e2
 a₆:=0
private abbrev ratCurve (a b : ℤ) := L179 (a : ℚ) (b : ℚ)
private abbrev RatPoint (a b : ℤ) := (ratCurve a b).Point
lemma L67 {F:Type*} [CommRing F] (e1 e2 x y:F) :
  (L179 e1 e2).Equation x y↔y^2=x*(x-e1)*(x-e2):=by
 rw [equation_iff]
 simp only [L179,zero_mul,add_zero]
 constructor <;> intro h <;> linear_combination h
lemma L39 {F:Type*} [Field F] [NeZero (2:F)]
  {e1 e2:F} (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2) (x y:F) :
  (L179 e1 e2).Nonsingular x y↔y^2=x*(x-e1)*(x-e2):=by
 rw [nonsingular_iff,L67]
 simp only [L179,zero_mul,sub_zero]
 constructor
 · exact λ h↦ h.1
 intro b3
 refine ⟨b3,?_⟩
 by_cases hy:y=0
 ·
  left
  rw [hy,Zb Qh] at b3
  have vs:x=0∨x=e1∨x=e2:=by
   have h0:=eq_zero_or_eq_zero_of_mul_eq_zero b3.symm
   rcases h0 with h0 | h0
   ·
    rcases eq_zero_or_eq_zero_of_mul_eq_zero h0 with rfl | h0
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Qq.mp h0))
   · exact Or.inr (Or.inr (Qq.mp h0))
  have rs:-(3*x^2+2*-(e1+e2)*x+e1*e2) =
    -((x-e1)*(x-e2)+x*(x-e2)+x*(x-e1)):=by ring
  have az:(x-e1)*(x-e2)+x*(x-e2)+x*(x-e1)≠0:=by
   rcases vs with rfl | rfl | rfl
   · simp [h1,h2]
   · simp [h1,snz a3]
   · simp [h2,snz a3.symm]
  intro h0
  apply az
  linear_combination -h0-rs
 ·
  right
  intro h0
  have ta:(2:F)*y=0:=by linear_combination h0
  exact mnz (NeZero.ne 2) hy ta
lemma L152 {F:Type*} [CommRing F] (e1 e2 x y:F) :
  (L179 e1 e2).negY x y=-y:=by
 simp [negY,L179]
def L151 {F:Type*} [Field F] [DecidableEq F] [NeZero (2:F)]
  {e1 e2 u:F} (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2) (hu:u≠0) :
  (L179 e1 e2).Point →+ (L179 (u^2*e1) (u^2*e2)).Point where
 toFun
  | 0=>0
  | .some x y h=>.some (u^2*x) (u^3*y) <| by
    have g2:u^2*e1≠0:=mnz (pnz 2 hu) h1
    have e7:u^2*e2≠0:=mnz (pnz 2 hu) h2
    have w5:u^2*e1≠u^2*e2:=fun b3=>a3 (mul_left_cancel₀ (pnz 2 hu) b3)
    rw [L39 g2 e7 w5]
    have b3:=(L39 h1 h2 a3 x y).mp h
    calc
     (u^3*y)^2=u^6*y^2:=by ring
     _ = u^6*(x*(x-e1)*(x-e2)):=by rw [b3]
     _ = (u^2*x)*(u^2*x-u^2*e1)*(u^2*x-u^2*e2):=by ring
 map_zero':=rfl
 map_add':=by
  have g2:u^2*e1≠0:=mnz (pnz 2 hu) h1
  have e7:u^2*e2≠0:=mnz (pnz 2 hu) h2
  have w5:u^2*e1≠u^2*e2:=fun b3=>a3 (mul_left_cancel₀ (pnz 2 hu) b3)
  rintro (_ | ⟨x1,y1,hP⟩) (_ | ⟨x2,y2,hQ⟩)
  · rfl
  ·
   have hL:(0:(L179 e1 e2).Point)+.some x2 y2 hQ=.some x2 y2 hQ:=zero_add _
   change (match (0:(L179 e1 e2).Point)+.some x2 y2 hQ with | _=>_) =
    (0:(L179 (u^2*e1) (u^2*e2)).Point)+_
   rw [hL];exact (zero_add _).symm
  ·
   have hL:.some x1 y1 hP+(0:(L179 e1 e2).Point)=.some x1 y1 hP:=add_zero _
   change (match .some x1 y1 hP+(0:(L179 e1 e2).Point) with | _=>_) =
    _+(0:(L179 (u^2*e1) (u^2*e2)).Point)
   rw [hL];exact (add_zero _).symm
  by_cases f1:x1=x2∧y1=(L179 e1 e2).negY x2 y2
  ·
   have q3:u^2*x1=u^2*x2 ∧
     u^3*y1=(L179 (u^2*e1) (u^2*e2)).negY (u^2*x2) (u^3*y2):=by
    rw [L152] at f1 ⊢
    exact ⟨congrArg (u^2*·) f1.1,by rw [f1.2];ring⟩
   rw [Point.add_of_Y_eq f1.1 f1.2,
     Point.add_of_Y_eq q3.1 q3.2]
  have q3:¬ (u^2*x1=u^2*x2 ∧
    u^3*y1=(L179 (u^2*e1) (u^2*e2)).negY (u^2*x2) (u^3*y2)):=by
   rintro ⟨hx,hy⟩
   rw [L152] at hy
   apply f1
   refine ⟨mul_left_cancel₀ (pnz 2 hu) hx,?_⟩
   rw [L152]
   exact mul_left_cancel₀ (pnz 3 hu) (by simpa [mul_neg] using hy)
  rw [QF f1,
    QF q3]
  have eh:(L179 (u^2*e1) (u^2*e2)).slope
    (u^2*x1) (u^2*x2) (u^3*y1) (u^3*y2) =
    u*(L179 e1 e2).slope x1 x2 y1 y2:=by
   by_cases hx:x1=x2
   ·
    have hy:y1≠(L179 e1 e2).negY x2 y2:=fun hy=>f1 ⟨hx,hy⟩
    have ef:u^3*y1≠(L179 (u^2*e1) (u^2*e2)).negY (u^2*x2) (u^3*y2) :=
     λ ef↦ q3 ⟨congrArg (u^2*·) hx,ef⟩
    have f98:=Y_eq_of_Y_ne hP.1 hQ.1 hx hy
    rw [slope_of_Y_ne hx hy,
      slope_of_Y_ne (congrArg (u^2*·) hx) ef,
      L152,L152]
    simp only [L179,zero_mul,sub_zero]
    have n1:y1 - -y1≠0:=by
     rw [L152,← f98] at hy
     intro h0;exact hy (by linear_combination h0)
    have u0:u^3≠0:=pnz 3 hu
    field_simp [n1,hu,u0]
   have jz:u^2*x1≠u^2*x2:=fun h=>hx (mul_left_cancel₀ (pnz 2 hu) h)
   rw [slope_of_X_ne hx,
     slope_of_X_ne jz]
   have i8:x1-x2≠0:=snz hx
   have g3:u^2≠0:=pnz 2 hu
   field_simp [i8,hu,g3]
  simp only [Point.some.injEq]
  refine ⟨?_,?_⟩
  ·
   rw [eh]
   simp only [addX,L179,zero_mul,add_zero]
   ring
  rw [eh,addY,addY,
    L152,L152]
  simp only [negAddY,addX,
    L179,zero_mul,add_zero]
  ring
lemma L50 {F:Type*} [Field F] [DecidableEq F] [NeZero (2:F)]
  {e1 e2 u:F} (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2) (hu:u≠0) :
  Injective (L151 h1 h2 a3 hu):=by
 rintro (_ | ⟨x1,y1,_⟩) (_ | ⟨x2,y2,_⟩) h
 · rfl
 · simp [L151] at h
 · simp [L151] at h
 ·
  simp only [L151,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
   Point.some.injEq] at h
  exact (Point.some.injEq ..).mpr
   ⟨mul_left_cancel₀ (pnz 2 hu) h.1,mul_left_cancel₀ (pnz 3 hu) h.2⟩
def L148 {F:Type*} [Field F] [DecidableEq F] [NeZero (2:F)]
  {e1 e2:F} (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2) :
  (L179 e1 e2).Point →+ (L179 (-e1) (e2-e1)).Point where
 toFun
  | 0=>0
  | .some x y h=>.some (x-e1) y <| by
    have g2:-e1≠0:=Ql.mpr h1
    have e7:e2-e1≠0:=snz a3.symm
    have w5:-e1≠e2-e1:=fun b3=>h2 (by linear_combination -b3)
    rw [L39 g2 e7 w5]
    have b3:=(L39 h1 h2 a3 x y).mp h
    calc
     y^2=x*(x-e1)*(x-e2):=b3
     _ = (x-e1)*((x-e1) - -e1)*((x-e1)-(e2-e1)):=by ring
 map_zero':=rfl
 map_add':=by
  rintro (_ | ⟨x1,y1,hP⟩) (_ | ⟨x2,y2,hQ⟩)
  · rfl
  ·
   have hL:(0:(L179 e1 e2).Point)+.some x2 y2 hQ=.some x2 y2 hQ:=zero_add _
   change (match (0:(L179 e1 e2).Point)+.some x2 y2 hQ with | _=>_) =
    (0:(L179 (-e1) (e2-e1)).Point)+_
   rw [hL];exact (zero_add _).symm
  ·
   have hL:.some x1 y1 hP+(0:(L179 e1 e2).Point)=.some x1 y1 hP:=add_zero _
   change (match .some x1 y1 hP+(0:(L179 e1 e2).Point) with | _=>_) =
    _+(0:(L179 (-e1) (e2-e1)).Point)
   rw [hL];exact (add_zero _).symm
  by_cases f1:x1=x2∧y1=(L179 e1 e2).negY x2 y2
  ·
   have q3:x1-e1=x2-e1 ∧
     y1=(L179 (-e1) (e2-e1)).negY (x2-e1) y2:=by
    rw [L152] at f1 ⊢
    exact ⟨congrArg (· - e1) f1.1,f1.2⟩
   rw [Point.add_of_Y_eq f1.1 f1.2,
     Point.add_of_Y_eq q3.1 q3.2]
  have q3:¬ (x1-e1=x2-e1 ∧
    y1=(L179 (-e1) (e2-e1)).negY (x2-e1) y2):=by
   rintro ⟨hx,hy⟩
   rw [L152] at hy
   exact f1 ⟨ZZ.mp hx,by rw [L152];exact hy⟩
  rw [QF f1,
    QF q3]
  have eh:(L179 (-e1) (e2-e1)).slope (x1-e1) (x2-e1) y1 y2 =
    (L179 e1 e2).slope x1 x2 y1 y2:=by
   by_cases hx:x1=x2
   ·
    have hy:y1≠(L179 e1 e2).negY x2 y2:=fun hy=>f1 ⟨hx,hy⟩
    have ef:y1≠(L179 (-e1) (e2-e1)).negY (x2-e1) y2 :=
     λ ef↦ q3 ⟨congrArg (· - e1) hx,ef⟩
    rw [slope_of_Y_ne hx hy,
      slope_of_Y_ne (congrArg (· - e1) hx) ef,
      L152,L152]
    simp only [L179,zero_mul,sub_zero]
    congr 1;ring
   ·
    have jz:x1-e1≠x2-e1:=fun h=>hx (ZZ.mp h)
    rw [slope_of_X_ne hx,
      slope_of_X_ne jz]
    congr 1;ring
  simp only [Point.some.injEq]
  refine ⟨?_,?_⟩
  ·
   rw [eh]
   simp only [addX,L179,zero_mul,add_zero]
   ring
  rw [eh,addY,addY,
    L152,L152]
  simp only [negAddY,addX,
    L179,zero_mul,add_zero]
  ring
lemma L11 (e1 e2:Z) (h1:e1≠0) (h2:e2≠0) :
  ∃ (d:ℕ) (e₁' e₂':Z),0 < d ∧
   e1=(d:Z)^2*e₁'∧e2=(d:Z)^2*e₂' ∧
   ∀ p:ℕ,p.Prime→¬ ((p:Z)^2∣e₁'∧(p:Z)^2∣e₂'):=by
 suffices ∀ n:ℕ,∀ a b:Z,a≠0→b≠0→Int.gcd a b ≤ n →
   ∃ (d:ℕ) (a' b':Z),0 < d∧a=(d:Z)^2*a'∧b=(d:Z)^2*b' ∧
    ∀ p:ℕ,p.Prime→¬ ((p:Z)^2∣a'∧(p:Z)^2∣b') by
  exact this (Int.gcd e1 e2) e1 e2 h1 h2 le_rfl
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
  intro a b ha hb e6
  by_cases kt:∃ p:ℕ,p.Prime∧(p:Z)^2∣a∧(p:Z)^2∣b
  ·
   obtain ⟨p,hp,⟨a₁,ha₁⟩,⟨b1,hb₁⟩⟩:=kt
   have d68:a₁≠0:=fun h=>ha (by rw [ha₁,h,mul_zero])
   have g77:b1≠0:=fun h=>hb (by rw [hb₁,h,mul_zero])
   have c34:Int.gcd a b=p^2*Int.gcd a₁ b1:=by
    rw [ha₁,hb₁]
    have:Int.gcd ((p:Z)^2*a₁) ((p:Z)^2*b1) =
      ((p:Z)^2).natAbs*Int.gcd a₁ b1:=Int.gcd_mul_left _ _ _
    simpa [natAbs_pow] using this
   have d4:Int.gcd a₁ b1 < n:=by
    have b6:0 < Int.gcd a₁ b1:=Zg.mpr (Or.inl d68)
    have n8:4 ≤ p^2:=by nlinarith [hp.two_le]
    nlinarith [c34,e6]
   obtain ⟨d,a',b',hd,ca,fx,hsf⟩:=ih (Int.gcd a₁ b1) d4 a₁ b1 d68 g77 le_rfl
   refine ⟨p*d,a',b',Nat.mul_pos hp.pos hd,?_,?_,hsf⟩
   · rw [ha₁,ca];push_cast;ring
   · rw [hb₁,fx];push_cast;ring
  ·
   push Not at kt
   exact ⟨1,a,b,Nat.one_pos,by simp,by simp,λ p hp h↦ kt p hp h.1 h.2⟩
lemma L43 (D:Fin 4→Fin 4→Z)
  (p:Fin 4→ℕ) (kf:p 0≠0)
  (b3:∀ i j k,(p i:Z)^2*D j k-(p j:Z)^2*D i k+(p k:Z)^2*D i j=0) :
  D 0 1*D 2 3-D 0 2*D 1 3+D 0 3*D 1 2=0:=by
 have b15:=b3 0 1 2
 have b14:=b3 0 1 3
 have h30:=b3 0 2 3
 have e68:((p 0:Z)^2)≠0:=pnz 2 (ncnz kf)
 have g9:(p 0:Z)^2*(D 0 1*D 2 3-D 0 2*D 1 3+D 0 3*D 1 2)=0:=by
  linear_combination D 0 1*h30-D 0 2*b14+D 0 3*b15
 exact (Z5.mp g9).resolve_left e68
lemma L65 (D:Fin 4→Fin 4→Z)
  (p7:∀ i j,i≠j→D i j≠0)
  (hpl:D 0 1*D 2 3-D 0 2*D 1 3+D 0 3*D 1 2=0)
  (p:Fin 4→ℕ) (c23:∀ i,(p i).Prime)
  (b3:∀ i j k,(p i:Z)^2*D j k-(p j:Z)^2*D i k+(p k:Z)^2*D i j=0) :
  let e1:Q:=(D 0 3*D 1 2:Z)
  let e2:Q:=(D 0 2*D 1 3:Z)
  let x:Q:=(D 0 2*D 0 3:Z)*(p 1:Q)^2/(p 0:Q)^2
  let y:Q:=(D 0 1*D 0 2*D 0 3:Z)*((p 1:Q)*(p 2:Q)*(p 3:Q))/(p 0:Q)^3
  (L179 e1 e2).Nonsingular x y:=by
 intro e1 e2 x y
 have h1:e1≠0 :=
  icnz (mnz (p7 0 3 (by decide)) (p7 1 2 (by decide)))
 have h2:e2≠0 :=
  icnz (mnz (p7 0 2 (by decide)) (p7 1 3 (by decide)))
 have a3:e1≠e2:=by
  intro he
  have hZ:D 0 3*D 1 2=D 0 2*D 1 3:=Qo he
  exact mnz (p7 0 1 (by decide)) (p7 2 3 (by decide)) (by linarith)
 rw [L39 h1 h2 a3]
 have kf:(p 0:Q)≠0:=ncnz (c23 0).ne_zero
 have b15:((p 0:Q)^2*(D 1 2:Q)-(p 1:Q)^2*(D 0 2:Q) +
   (p 2:Q)^2*(D 0 1:Q))=0:=by exact_mod_cast b3 0 1 2
 have b14:((p 0:Q)^2*(D 1 3:Q)-(p 1:Q)^2*(D 0 3:Q) +
   (p 3:Q)^2*(D 0 1:Q))=0:=by exact_mod_cast b3 0 1 3
 have c4:x-e1=(D 0 3:Q)*(D 0 1:Q)*(p 2:Q)^2/(p 0:Q)^2:=by
  dsimp [x,e1];push_cast;field_simp [kf];linear_combination -(D 0 3:Q)*b15
 have f7:x-e2=(D 0 2:Q)*(D 0 1:Q)*(p 3:Q)^2/(p 0:Q)^2:=by
  dsimp [x,e2];push_cast;field_simp [kf];linear_combination -(D 0 2:Q)*b14
 rw [c4,f7]
 dsimp [x,y]
 push_cast
 field_simp [kf]
def L154:Subgroup Qˣ where
 carrier:={ u | ∃ v:Qˣ,v^2=u }
 mul_mem':=by rintro _ _ ⟨v1,rfl⟩ ⟨v2,rfl⟩;exact ⟨v1*v2,XW _ _ 2⟩
 one_mem':=⟨1,one_pow 2⟩
 inv_mem':=by rintro _ ⟨v,rfl⟩;exact ⟨v⁻¹,Xb _ 2⟩
noncomputable def L172 (q:Q):Qˣ⧸L154 :=
 if h:q=0 then 1 else QuotientGroup.mk (Units.mk0 q h)
lemma L87 (a:Qˣ⧸L154):a*a=1:=by
 obtain ⟨u,rfl⟩:=QuotientGroup.mk_surjective a
 rw [← Wc,Zz]
 exact ⟨u,pow_two u⟩
lemma L137:L172 1=1:=by
 simp only [L172,one_ne_zero,dite_false]
 rw [Zz]
 exact ⟨1,by ext;simp⟩
lemma L143 {a b:Q} (ha:a≠0) (hb:b≠0) :
  L172 (a*b)=L172 a*L172 b:=by
 simp only [L172,ZH (mnz ha hb),ZH ha,ZH hb,← Wc]
 congr 1;ext;rfl
lemma L158 {a:Q} (ha:a≠0):L172 (a^2)=1:=by
 simp only [L172,ZH (pnz 2 ha)]
 rw [Zz]
 exact ⟨Units.mk0 a ha,by ext;simp [pow_two]⟩
lemma L68 {a:Q} (ha:a≠0) :
  L172 a=1↔∃ v:Q,v^2=a:=by
 simp only [L172,ZH ha]
 rw [Zz]
 change (∃ v:Qˣ,v^2=Units.mk0 a ha)↔∃ v:Q,v^2=a
 constructor
 ·
  rintro ⟨v,hv⟩
  exact ⟨v,by simpa using congrArg Units.val hv⟩
 ·
  rintro ⟨v,hv⟩
  have ci:v≠0:=fun h=>ha (by rw [← hv,h,Zb Qh])
  exact ⟨Units.mk0 v ci,by ext;simpa using hv⟩
lemma L145 {a:Q} (ha:a≠0):L172 a⁻¹=L172 a:=by
 have h1:L172 a*L172 a=1:=L87 _
 have h2:L172 a⁻¹*L172 a=1:=by
  rw [← L143 (Xn ha) ha,inv_mul_cancel₀ ha,L137]
 exact ZX (h2.trans h1.symm)
lemma L141 {a b:Q} (ha:a≠0) (hb:b≠0) :
  L172 (a/b)=L172 a*L172 b:=by
 rw [div_eq_mul_inv,L143 ha (Xn hb),L145 hb]
noncomputable def L156 (e1 e2:Q) :
  (L179 e1 e2).Point→(Qˣ⧸L154) × (Qˣ⧸L154)
 | 0=>(1,1)
 | .some x _ _ =>
   if x=0 then (L172 (e1*e2),L172 (-e1))
   else if x=e1 then (L172 e1,L172 (e1*(e1-e2)))
   else (L172 x,L172 (x-e1))
lemma L24 {e1 e2 x y:Q} (hP:(L179 e1 e2).Nonsingular x y)
  (hx:x≠0):(L156 e1 e2 (.some x y hP)).1=L172 x:=by
 simp only [L156,Qa hx]
 split_ifs with h
 · rw [h]
 · rfl
lemma L103 {e1 e2:Q} (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  {x y:Q} (hP:(L179 e1 e2).Nonsingular x y) (f7:x≠e2) :
  (L156 e1 e2 (.some x y hP)).1*(L156 e1 e2 (.some x y hP)).2 =
   L172 (x-e2):=by
 have b3:=(L39 h1 h2 a3 x y).mp hP
 by_cases c5:x=0
 ·
  simp only [L156,Qe c5]
  rw [c5,zero_sub,← L143 (mnz h1 h2) (Ql.mpr h1),
   show e1*e2*-e1=e1^2*(-e2) by ring,
   L143 (pnz 2 h1) (Ql.mpr h2),L158 h1,Zs]
 by_cases c4:x=e1
 ·
  simp only [L156,Qa c5,Qe c4]
  rw [c4,← L143 h1 (mnz h1 (snz a3)),
   show e1*(e1*(e1-e2))=e1^2*(e1-e2) by ring,
   L143 (pnz 2 h1) (snz a3),L158 h1,Zs]
 simp only [L156,Qa c5,Qa c4]
 have n1:y≠0:=by
  intro hy;rw [hy,Zb Qh] at b3
  exact mnz (mnz c5 (snz c4)) (snz f7) b3.symm
 rw [← L143 c5 (snz c4)]
 have f5:L172 (x*(x-e1)*(x-e2))=1:=by
  rw [← b3];exact L158 n1
 rw [L143 (mnz c5 (snz c4)) (snz f7)] at f5
 exact ZX (f5.trans (L87 _).symm)
lemma L113 {e1 e2:Q} (P:(L179 e1 e2).Point) :
  L156 e1 e2 (-P)=L156 e1 e2 P:=by
 cases P with
 | zero=>rfl
 | some x y h =>
  change L156 e1 e2 (.some x ((L179 e1 e2).negY x y) _)=_
  simp [L156]
lemma L74 {e1 e2:ℚ} (a4:e1≠0) (a5:e2≠0) (f0:e1≠e2)
  (P Q:(L179 e1 e2).Point) :
  (L156 e1 e2 (P+Q)).1=(L156 e1 e2 P).1*(L156 e1 e2 Q).1:=by
 have xe:∀ {x1 y1 x2 y2 x3 y3 ℓ:ℚ}
   (hP:(L179 e1 e2).Nonsingular x1 y1) (hQ:(L179 e1 e2).Nonsingular x2 y2)
   (hR:(L179 e1 e2).Nonsingular x3 y3),
   x3=(L179 e1 e2).addX x1 x2 ℓ →
   ℓ=(L179 e1 e2).slope x1 x2 y1 y2 →
   ¬ (x1=x2∧y1=(L179 e1 e2).negY x2 y2) →
   (L156 e1 e2 (.some x3 y3 hR)).1 =
    (L156 e1 e2 (.some x1 y1 hP)).1*(L156 e1 e2 (.some x2 y2 hQ)).1:=by
  intro x1 y1 x2 y2 x3 y3 ℓ hP hQ hR hx₃ hℓ a8
  have gd:=(L39 a4 a5 f0 x1 y1).mp hP
  have gc:=(L39 a4 a5 f0 x2 y2).mp hQ
  have b33:=addPolynomial_slope hP.1 hQ.1 a8
  rw [← hℓ,← hx₃] at b33
  have op:=congrArg (λ f↦ f.eval 0) b33
  simp only [addPolynomial_eq,Polynomial.eval_neg,
   Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
   Cubic.toPoly,Polynomial.eval_add,Polynomial.eval_pow,zero_sub,
   mul_zero,zero_mul,add_zero,L179] at op
  have yh:x1*x2*x3=(y1 - ℓ*x1)^2:=by
   have:-(-(x1^2*ℓ^2)+2*x1*y1*ℓ - y1^2)=-(-x1*-x2*-x3):=by
    simpa [sub_eq_add_neg] using op
   linear_combination -this
  by_cases h1:x1=0
  ·
   subst h1
   have f4:y1=0:=by nlinarith [gd]
   subst f4
   by_cases h2:x2=0
   ·
    subst h2
    have f2:y2=0:=by nlinarith [gc]
    subst f2
    exact (a8 ⟨rfl,by rw [L152,neg_zero]⟩).elim
   have hℓ':ℓ=y2/x2:=by
    rw [hℓ,slope_of_X_ne (Ne.symm h2)];field_simp [h2];ring
   have pp:x3=e1*e2/x2:=by
    rw [hx₃,addX,L179,hℓ']
    field_simp [h2];linear_combination gc
   have a31:x3≠0:=by rw [pp];exact Q3 (mnz a4 a5) h2
   rw [L24 hR a31,L24 hQ h2]
   simp only [L156,ite_true]
   rw [pp,L141 (mnz a4 a5) h2]
  by_cases h2:x2=0
  ·
   subst h2
   have f2:y2=0:=by nlinarith [gc]
   subst f2
   have hℓ':ℓ=y1/x1:=by
    rw [hℓ,slope_of_X_ne h1];field_simp [h1];ring
   have pp:x3=e1*e2/x1:=by
    rw [hx₃,addX,L179,hℓ']
    field_simp [h1];linear_combination gd
   have a31:x3≠0:=by rw [pp];exact Q3 (mnz a4 a5) h1
   rw [L24 hR a31,L24 hP h1]
   simp only [L156,ite_true]
   rw [pp,L141 (mnz a4 a5) h1,QX]
  by_cases h3:x3=0
  ·
   have a69:y1=ℓ*x1:=by
    have h0:(y1 - ℓ*x1)^2=0:=by rw [← yh,h3,mul_zero]
    exact Qq.mp (QD.mp h0)
   have d25:x1*x2=e1*e2:=by
    have e38:ℓ^2+(e1+e2)-x1-x2=0:=by
     rw [← h3,hx₃,addX,L179];ring
    have f91:ℓ^2*x1^2=x1*(x1-e1)*(x1-e2):=by
     rw [← XW,← a69];exact gd
    have a3:x1^2≠0:=pnz 2 h1
    have wh:x1*(x1*x2-e1*e2)=0:=by
     linear_combination f91-x1^2*e38
    exact Qq.mp ((Z5.mp wh).resolve_left h1)
   rw [L24 hP h1,L24 hQ h2]
   simp only [L156,h3,ite_true]
   rw [← L143 h1 h2,d25]
  have e32:x1*x2*x3≠0:=mnz (mnz h1 h2) h3
  have f5:L172 (x1*x2*x3)=1 :=
   (L68 e32).mpr ⟨y1 - ℓ*x1,yh.symm⟩
  rw [L143 (mnz h1 h2) h3,L143 h1 h2] at f5
  rw [L24 hP h1,L24 hQ h2,
    L24 hR h3]
  calc
   L172 x3=(L172 x1*L172 x2*L172 x3)*L172 x3:=by
    rw [f5,Zs]
   _ = L172 x1*L172 x2:=by rw [mul_assoc,L87,mul_one]
 cases P with
 | zero =>
  change (L156 e1 e2 ((0:(L179 e1 e2).Point)+Q)).1 =
   (L156 e1 e2 0).1*(L156 e1 e2 Q).1
  rw [zero_add];simp [L156]
 | some x1 y1 hP =>
  cases Q with
  | zero =>
   change (L156 e1 e2 (.some x1 y1 hP+(0:(L179 e1 e2).Point))).1 =
    (L156 e1 e2 (.some x1 y1 hP)).1*(L156 e1 e2 0).1
   rw [add_zero];simp [L156]
  | some x2 y2 hQ =>
   by_cases f1:x1=x2∧y1=(L179 e1 e2).negY x2 y2
   ·
    rw [Point.add_of_Y_eq f1.1 f1.2]
    have xi:(Point.some x2 y2 hQ) =
      -(Point.some x1 y1 hP):=by
     rw [Point.neg_some]
     simp only [Point.some.injEq,L152]
     rw [L152] at f1
     exact ⟨f1.1.symm,by linear_combination f1.2⟩
    rw [xi,L113,L87];rfl
   ·
    rw [QF f1]
    exact xe hP hQ _ rfl rfl f1
lemma L107 {e1 e2:ℚ} (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  (P Q:(L179 e1 e2).Point) :
  L156 e1 e2 (P+Q)=L156 e1 e2 P*L156 e1 e2 Q:=by
 have g62:=L74 h1 h2 a3 P Q
 have g2:-e1≠0:=Ql.mpr h1
 have e7:e2-e1≠0:=snz a3.symm
 have w5:-e1≠e2-e1:=fun b3=>h2 (by linear_combination -b3)
 have mv:∀ R:(L179 e1 e2).Point,
   (L156 e1 e2 R).2 =
    (L156 (-e1) (e2-e1) (L148 h1 h2 a3 R)).1:=by
  intro R
  cases R with
  | zero=>rfl
  | some x y hR =>
   simp only [L148,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
   by_cases c5:x=0
   ·
    simp only [L156,Qe c5]
    rw [c5,zero_sub,Qa g2,Qe rfl]
   by_cases c4:x=e1
   ·
    simp only [L156,Qa c5,Qe c4]
    rw [c4,sub_self,Qe rfl]
    congr 1;ring
   ·
    have az:x-e1≠0:=snz c4
    rw [L24 _ az]
    simp only [L156,Qa c5,Qa c4]
 have g17:(L156 e1 e2 (P+Q)).2 =
   (L156 e1 e2 P).2*(L156 e1 e2 Q).2:=by
  rw [mv,map_add,L74 g2 e7 w5,← mv,← mv]
 exact Prod.ext g62 g17
lemma L114 {e1 e2 xQ yQ x y:ℚ}
  (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  (hQ:(L179 e1 e2).Nonsingular xQ yQ) (hP:(L179 e1 e2).Nonsingular x y)
  (hyQ:yQ≠0)
  (hx:(xQ^2-e1*e2)^2=4*yQ^2*x) :
  let Q:(L179 e1 e2).Point:=.some xQ yQ hQ
  let P:(L179 e1 e2).Point:=.some x y hP
  Q+Q=P∨(-Q)+(-Q)=P:=by
 intro Q P
 have gc:=(L39 h1 h2 a3 xQ yQ).mp hQ
 have gd:=(L39 h1 h2 a3 x y).mp hP
 have a8:¬ (xQ=xQ∧yQ=(L179 e1 e2).negY xQ yQ):=by
  rintro ⟨_,h⟩;rw [L152] at h;exact hyQ (by linear_combination h/2)
 have ta:2*yQ≠0:=mnz Qh hyQ
 have eh:(L179 e1 e2).slope xQ xQ yQ yQ =
   (3*xQ^2-2*(e1+e2)*xQ+e1*e2)/(2*yQ):=by
  rw [slope_of_Y_ne rfl (λ h↦ a8 ⟨rfl,h⟩),L152]
  simp only [L179,zero_mul,sub_zero];congr 1 <;> ring
 have pm:(L179 e1 e2).addX xQ xQ ((L179 e1 e2).slope xQ xQ yQ yQ)=x:=by
  rw [eh,addX,L179]
  field_simp [ta]
  have h4:2^2*yQ^2*x=(xQ^2-e1*e2)^2:=by linear_combination -hx
  rw [h4,gc];ring
 have hQQ:Q+Q=.some _ _ (Wv hQ hQ a8) :=
  QF a8
 have e37:((L179 e1 e2).addY xQ xQ yQ ((L179 e1 e2).slope xQ xQ yQ yQ))^2=y^2:=by
  have kg:=(L39 h1 h2 a3 _ _).mp
   (Wv hQ hQ a8)
  rw [pm,← gd] at kg
  exact kg
 rcases Zh.mp e37 with c73 | c74
 ·
  left
  rw [hQQ]
  exact (Point.some.injEq ..).mpr ⟨pm,c73⟩
 right
 rw [← Z8,hQQ,Point.neg_some]
 dsimp only [P]
 simp only [Point.some.injEq,L152]
 exact ⟨pm,by rw [c74,neg_neg]⟩
lemma L0 {e1 e2:ℚ}
  (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  {P:(L179 e1 e2).Point} (rk:L156 e1 e2 P=(1,1)) :
  ∃ Q:(L179 e1 e2).Point,Q+Q=P:=by
 cases P with
 | zero=>exact ⟨0,add_zero 0⟩
 | some x y hP =>
  have b3:=(L39 h1 h2 a3 x y).mp hP
  by_cases c5:x=0
  ·
   have n1:y=0:=by rw [c5] at b3;nlinarith [b3]
   have u9:L172 (e1*e2)=1∧L172 (-e1)=1:=by
    simpa [L156,c5] using rk
   obtain ⟨v,hv⟩:=(L68 (Ql.mpr h1)).mp u9.2
   obtain ⟨u,hu⟩:=(L68 (mnz h1 h2)).mp u9.1
   have ci:v≠0:=fun h=>h1 (by rw [h] at hv;linarith)
   have j5:u≠0:=fun h=>mnz h1 h2 (by rw [← hu,h,Zb Qh])
   let w:=u/v
   have g13:u=v*w:=by dsimp [w];field_simp [ci]
   have hw:w^2=-e2:=by dsimp [w];rw [div_pow,hu,hv];field_simp [ci]
   have hvw:v+w≠0:=by
    intro h
    have k8:v^2=w^2:=by linear_combination (v-w)*h
    exact a3 (by linarith)
   have jw:(L179 e1 e2).Nonsingular u (u*(v+w)):=by
    rw [L39 h1 h2 a3]
    have a4:e1=-v^2:=by linarith
    have a5:e2=-w^2:=by linarith
    rw [a4,a5,g13];ring
   rcases L114 h1 h2 a3 jw hP (mnz j5 hvw)
     (by rw [c5,hu];ring) with h | h
   · exact ⟨_,h⟩
   · exact ⟨_,h⟩
  by_cases c4:x=e1
  ·
   have u9:L172 e1=1∧L172 (e1*(e1-e2))=1:=by
    simpa [L156,c5,c4,h1] using rk
   obtain ⟨u,hu⟩:=(L68 h1).mp u9.1
   obtain ⟨t,ht⟩:=(L68 (mnz h1 (snz a3))).mp u9.2
   have j5:u≠0:=fun h=>h1 (by rw [← hu,h,Zb Qh])
   let w:=t/u
   have hw:w^2=e1-e2:=by dsimp [w];rw [div_pow,ht,hu];field_simp [j5]
   have a5:e2=u^2-w^2:=by linarith
   have hw0:w≠0:=fun h=>a3 (by rw [h] at hw;linarith)
   have huw:u+w≠0:=fun h=>h2 (by rw [a5];linear_combination (u-w)*h)
   have jw:(L179 e1 e2).Nonsingular (u*(u+w)) (u*w*(u+w)):=by
    rw [L39 h1 h2 a3,← hu,a5];ring
   rcases L114 h1 h2 a3 jw hP (mnz (mnz j5 hw0) huw)
     (by rw [c4,← hu,a5];ring) with h | h
   · exact ⟨_,h⟩
   · exact ⟨_,h⟩
  by_cases f7:x=e2
  ·
   have u9:L172 e2=1∧L172 (e2-e1)=1:=by
    simpa [L156,c5,c4,f7,h2,a3.symm] using rk
   obtain ⟨u,hu⟩:=(L68 h2).mp u9.1
   obtain ⟨v,hv⟩:=(L68 (snz a3.symm)).mp u9.2
   have j5:u≠0:=fun h=>h2 (by rw [← hu,h,Zb Qh])
   have ci:v≠0:=fun h=>a3 (by rw [h] at hv;linarith)
   have a4:e1=u^2-v^2:=by linarith
   have huv:u+v≠0:=fun h=>h1 (by rw [a4];linear_combination (u-v)*h)
   have jw:(L179 e1 e2).Nonsingular (u*(u+v)) (u*v*(u+v)):=by
    rw [L39 h1 h2 a3,← hu,a4];ring
   rcases L114 h1 h2 a3 jw hP (mnz (mnz j5 ci) huv)
     (by rw [f7,← hu,a4];ring) with h | h
   · exact ⟨_,h⟩
   · exact ⟨_,h⟩
  have p8:=L103 h1 h2 a3 hP f7
  rw [rk,Zs] at p8
  have u9:L172 x=1∧L172 (x-e1)=1:=by
   simpa [L156,c5,c4] using rk
  obtain ⟨u,hu⟩:=(L68 c5).mp u9.1
  obtain ⟨v,hv⟩:=(L68 (snz c4)).mp u9.2
  obtain ⟨w,hw⟩:=(L68 (snz f7)).mp p8.symm
  have a4:e1=u^2-v^2:=by linarith
  have a5:e2=u^2-w^2:=by linarith
  have huv:u+v≠0:=fun h=>h1 (by rw [a4];linear_combination (u-v)*h)
  have huw:u+w≠0:=fun h=>h2 (by rw [a5];linear_combination (u-w)*h)
  have hvw:v+w≠0:=fun h=>a3 (by rw [a4,a5];linear_combination -(v-w)*h)
  have jw:(L179 e1 e2).Nonsingular ((u+v)*(u+w)) ((u+v)*(u+w)*(v+w)):=by
   rw [L39 h1 h2 a3,a4,a5];ring
  rcases L114 h1 h2 a3 jw hP (mnz (mnz huv huw) hvw)
    (by rw [← hu,a4,a5];ring) with h | h
  · exact ⟨_,h⟩
  · exact ⟨_,h⟩
lemma L15 {e1 e2:Z}
  (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  {x y:Q} (b3:y^2=x*(x-e1)*(x-e2))
  {p:ℕ} [Fact p.Prime] (hp:¬ ((p:Z)∣e1*e2*(e1-e2))) :
  (x≠0→Even (vQ p x))∧(x-e1≠0→Even (vQ p (x-e1))):=by
 have e66:¬ ((p:Z)∣e1):=fun h=>hp (dvd_mul_l (dvd_mul_l h _) _)
 have e65:¬ ((p:Z)∣e2):=fun h=>hp (dvd_mul_l (dvd_mul_r h _) _)
 have e67:¬ ((p:Z)∣e1-e2):=fun h=>hp (dvd_mul_r h _)
 have r8:vQ p (e1:Q)=0:=by
  rw [vQ_int];exact_mod_cast Q5 e66
 have pq:vQ p (e2:Q)=0:=by
  rw [vQ_int];exact_mod_cast Q5 e65
 have ew:vQ p ((e1-e2:Z):Q)=0:=by
  rw [vQ_int];exact_mod_cast Q5 e67
 constructor
 ·
  intro c5
  by_cases c4:x-e1=0
  · rw [Qq.mp c4,r8];exact Even.zero
  by_cases f7:x-e2=0
  · rw [Qq.mp f7,pq];exact Even.zero
  have n1:y≠0:=by
   intro hy;rw [hy,Zb Qh] at b3
   exact mnz (mnz c5 c4) f7 b3.symm
  have d3:=congrArg (vQ p) b3
  rw [pow_two,vQ_mul n1 n1,vQ_mul (mnz c5 c4) f7,
    vQ_mul c5 c4] at d3
  by_cases w9:vQ p x < 0
  ·
   have ml:vQ p (x-e1)=vQ p x:=by
    have:=vQ_add_min (p:=p) (q:=x) (r:=-(e1:Q))
     (by simpa [sub_eq_add_neg] using c4) c5 (Ql.mpr (icnz h1))
     (by rw [vQ_neg,r8];exact w9.ne)
    simpa [sub_eq_add_neg,vQ_neg,r8,Zt w9.le] using this
   have er:vQ p (x-e2)=vQ p x:=by
    have:=vQ_add_min (p:=p) (q:=x) (r:=-(e2:Q))
     (by simpa [sub_eq_add_neg] using f7) c5 (Ql.mpr (icnz h2))
     (by rw [vQ_neg,pq];exact w9.ne)
    simpa [sub_eq_add_neg,vQ_neg,pq,Zt w9.le] using this
   rw [ml,er] at d3
   exact ⟨vQ p y-vQ p x,by linarith⟩
  push Not at w9
  by_cases b6:0 < vQ p x
  ·
   have ml:vQ p (x-e1)=0:=by
    have:=vQ_add_min (p:=p) (q:=x) (r:=-(e1:Q))
     (by simpa [sub_eq_add_neg] using c4) c5 (Ql.mpr (icnz h1))
     (by rw [vQ_neg,r8];exact b6.ne')
    simpa [sub_eq_add_neg,vQ_neg,r8,QB b6.le] using this
   have er:vQ p (x-e2)=0:=by
    have:=vQ_add_min (p:=p) (q:=x) (r:=-(e2:Q))
     (by simpa [sub_eq_add_neg] using f7) c5 (Ql.mpr (icnz h2))
     (by rw [vQ_neg,pq];exact b6.ne')
    simpa [sub_eq_add_neg,vQ_neg,pq,QB b6.le] using this
   rw [ml,er] at d3
   exact ⟨vQ p y,by linarith⟩
  ·
   have:vQ p x=0:=by omega
   rw [this];exact Even.zero
 intro c4
 by_cases c5:x=0
 · rw [c5,zero_sub,vQ_neg,r8];exact Even.zero
 by_cases f7:x-e2=0
 ·
  have hxe:x-e1=-((e1-e2:Z):Q):=by
   have:x=e2:=Qq.mp f7;push_cast;linarith
  rw [hxe,vQ_neg,ew];exact Even.zero
 have n1:y≠0:=by
  intro hy;rw [hy,Zb Qh] at b3
  exact mnz (mnz c5 c4) f7 b3.symm
 have d3:=congrArg (vQ p) b3
 rw [pow_two,vQ_mul n1 n1,vQ_mul (mnz c5 c4) f7,
   vQ_mul c5 c4] at d3
 by_cases w9:vQ p (x-e1) < 0
 ·
  have a37:vQ p x=vQ p (x-e1):=by
   have:=vQ_add_min (p:=p) (q:=x-e1) (r:=(e1:Q))
    (by simpa using c5) c4 (icnz h1) (by rw [r8];exact w9.ne)
   simpa [r8,Zt w9.le] using this
  have er:vQ p (x-e2)=vQ p (x-e1):=by
   have d6:(x-e1)+((e1-e2:Z):Q)=x-e2:=by push_cast;ring
   have:=vQ_add_min (p:=p) (q:=x-e1) (r:=((e1-e2:Z):Q))
    (by rwa [d6]) c4 (icnz (snz a3)) (by rw [ew];exact w9.ne)
   rw [d6,ew,Zt w9.le] at this
   exact this
  rw [a37,er] at d3
  exact ⟨vQ p y-vQ p (x-e1),by linarith⟩
 push Not at w9
 by_cases b6:0 < vQ p (x-e1)
 ·
  have a37:vQ p x=0:=by
   have:=vQ_add_min (p:=p) (q:=x-e1) (r:=(e1:Q))
    (by simpa using c5) c4 (icnz h1) (by rw [r8];exact b6.ne')
   simpa [r8,QB b6.le] using this
  have er:vQ p (x-e2)=0:=by
   have d6:(x-e1)+((e1-e2:Z):Q)=x-e2:=by push_cast;ring
   have:=vQ_add_min (p:=p) (q:=x-e1) (r:=((e1-e2:Z):Q))
    (by rwa [d6]) c4 (icnz (snz a3)) (by rw [ew];exact b6.ne')
   rw [d6,ew,QB b6.le] at this
   exact this
  rw [a37,er] at d3
  exact ⟨vQ p y,by linarith⟩
 ·
  have:vQ p (x-e1)=0:=by omega
  rw [this];exact Even.zero
lemma L26 {e1 e2:Z}
  (a4:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  (S:Finset (RatPoint e1 e2)) :
  letI:=Classical.decEq ((ℚˣ⧸L154) × (ℚˣ⧸L154))
  (S.image (L156 (e1:ℚ) (e2:ℚ))).card ≤
   2^(2*((e1*e2*(e1-e2)).natAbs.primeFactors.card+1)):=by
 classical
 have b4:(e1:ℚ)≠0:=icnz a4
 have c8:(e2:ℚ)≠0:=icnz h2
 have b7:(e1:ℚ)≠(e2:ℚ):=fun h=>a3 (Qo h)
 set M:ℕ:=(e1*e2*(e1-e2)).natAbs with j13
 have il:M≠0:=inaz
  (mnz (mnz a4 h2) (snz a3))
 let Pset:=M.primeFactors
 let sig (q:ℚ):Bool × (Pset→Bool) :=
  (decide (q < 0),λ p↦ decide (Odd (vQ p.1 q)))
 have ty:∀ {a b:ℚ} (ha:a≠0) (hb:b≠0),
   (∀ p:ℕ,p.Prime→p∉Pset→Even (vQ p a)∧Even (vQ p b)) →
   sig a=sig b→L172 a=L172 b:=by
  intro a b ha hb bw d03
  have b25:(a < 0)↔(b < 0):=by
   have:=congrArg Prod.fst d03;simpa [sig] using this
  have c45:0 < a*b:=by
   rcases Q9 ha with ca | ca
   · exact Wa ca (b25.mp ca)
   ·
    have fx:0 < b:=QL (Wn.mp (λ h↦ Wn.mpr ca.le (b25.mpr h))) hb.symm
    exact Z9 ca fx
  suffices kt:∃ v:ℚ,v^2=a*b by
   have h1:=(L68 (mnz ha hb)).mpr kt
   rw [L143 ha hb] at h1
   exact ZX (h1.trans (L87 _).symm)
  have ny:∀ p:ℕ,p.Prime→Even (vQ p (a*b)):=by
   intro p hp
   have:Fact p.Prime:=⟨hp⟩
   rw [vQ_mul ha hb]
   by_cases y9:p∈Pset
   ·
    have fi:Odd (vQ p a)↔Odd (vQ p b):=by
     have:=congrFun (congrArg Prod.snd d03) ⟨p,y9⟩
     simpa [sig] using this
    rcases Int.even_or_odd (vQ p a) with hae | hao
    · exact hae.add (We.mp (λ hbo↦ (We.mpr hae) (fi.mpr hbo)))
    · exact hao.add_odd (fi.mp hao)
   · exact (bw p hp y9).1.add (bw p hp y9).2
  set q:=a*b
  have d07:0 < q:=c45
  have qw:0 < q.num:=Rat.num_pos.mpr d07
  have a86:0 < q.den:=q.den_pos
  have c25:∃ n:ℕ,q.num.natAbs=n^2:=by
   have az:q.num.natAbs≠0:=inaz qw.ne'
   refine ⟨∏ p∈q.num.natAbs.factorization.support,p^(q.num.natAbs.factorization p/2),?_⟩
   conv_lhs=>rw [← QO az]
   rw [Finsupp.prod,← prod_pow]
   apply XJ rfl
   intro p hp
   have fg:p.Prime:=pmn hp
   have:Fact p.Prime:=⟨fg⟩
   have j3:¬ p∣q.den:=by
    intro hd
    have hg:=Zl (Nat.dvd_of_mem_primeFactors hp) hd
    rw [q.reduced] at hg;exact fg.not_dvd_one hg
   have cf:vQ p q=(q.num.natAbs.factorization p:Z):=by
    rw [ZF _ fg]
    simp only [vQ,vN_zero j3,vZ]
    simp
   have zu:=ny p fg
   rw [cf] at zu
   obtain ⟨k,hk⟩:=zu
   have fl:q.num.natAbs.factorization p=2*k.toNat:=by omega
   rw [fl,← pow_mul];congr 1;omega
  have c40:∃ d:ℕ,q.den=d^2:=by
   have az:q.den≠0:=a86.ne'
   refine ⟨∏ p∈q.den.factorization.support,p^(q.den.factorization p/2),?_⟩
   conv_lhs=>rw [← QO az]
   rw [Finsupp.prod,← prod_pow]
   apply XJ rfl
   intro p hp
   have fg:p.Prime:=pmn hp
   have:Fact p.Prime:=⟨fg⟩
   have j3:¬ p∣q.num.natAbs:=by
    intro hd
    have hg:=Zl hd (Nat.dvd_of_mem_primeFactors hp)
    rw [q.reduced] at hg;exact fg.not_dvd_one hg
   have cf:vQ p q=-(q.den.factorization p:Z):=by
    rw [ZF _ fg]
    simp only [vQ,vZ,vN_zero j3]
    simp
   have zu:=ny p fg
   rw [cf,even_neg] at zu
   obtain ⟨k,hk⟩:=zu
   have fl:q.den.factorization p=2*k.toNat:=by omega
   rw [fl,← pow_mul];congr 1;omega
  obtain ⟨n,hn⟩:=c25
  obtain ⟨d,hd⟩:=c40
  refine ⟨(n:ℚ)/(d:ℚ),?_⟩
  rw [div_pow,← Qm q]
  have mz:(q.num:ℚ)=(n:ℚ)^2:=by
   have:q.num=(q.num.natAbs:Z):=(Int.natAbs_of_nonneg qw.le).symm
   rw [this,hn];push_cast;ring
  have gw:(q.den:ℚ)=(d:ℚ)^2:=by rw [hd];push_cast;ring
  rw [mz,gw]
 let pointSig:(RatPoint e1 e2) →
   (Bool × (Pset→Bool)) × (Bool × (Pset→Bool))
  | 0=>(sig 1,sig 1)
  | .some x _ _ =>
    if x=0 then (sig ((e1*e2:Z):ℚ),sig ((-e1:Z):ℚ))
    else if x=e1 then (sig (e1:ℚ),sig ((e1*(e1-e2):Z):ℚ))
    else (sig x,sig (x-e1))
 have a00:∀ P:(RatPoint e1 e2),
   ∃ a b:ℚ,a≠0∧b≠0 ∧
    L156 (e1:ℚ) (e2:ℚ) P=(L172 a,L172 b) ∧
    pointSig P=(sig a,sig b) ∧
    ∀ p:ℕ,p.Prime→p∉Pset→Even (vQ p a)∧Even (vQ p b):=by
  intro P
  cases P with
  | zero =>
   refine ⟨1,1,one_ne_zero,one_ne_zero,by simp [L156,L137],rfl,
    λ p hp _↦ by have:Fact p.Prime:=⟨hp⟩;simp [padicValRat.one]⟩
  | some x y hP =>
   have b3:=(L39 b4 c8 b7 x y).mp hP
   have we:∀ p:ℕ,p.Prime→p∉Pset→¬ ((p:Z)∣e1*e2*(e1-e2)):=by
    intro p hp y9 hd
    exact y9 (mem_primeFactors.mpr ⟨hp,indp hd,il⟩)
   by_cases c5:x=0
   ·
    refine ⟨(e1*e2:Z),(-e1:Z),
     by push_cast;exact mnz b4 c8,
     by push_cast;exact Ql.mpr b4,
     by simp [L156,c5],by simp [pointSig,c5],λ p hp y9↦ ?_⟩
    have:Fact p.Prime:=⟨hp⟩
    have co:=we p hp y9
    have g2:¬ ((p:Z)∣e1*e2):=fun h=>co (dvd_mul_l h _)
    have e7:¬ ((p:Z)∣-e1):=fun h =>
     co (dvd_mul_l (dvd_mul_l (X5.mp h) _) _)
    rw [vQ_int,vQ_int,
      Q5 g2,Q5 e7]
    exact ⟨by simp,by simp⟩
   by_cases c4:x=e1
   ·
    refine ⟨(e1:ℚ),(e1*(e1-e2):Z),b4,
     by push_cast;exact mnz b4 (snz b7),
     by simp [L156,c4,b4],by simp [pointSig,c4,b4],λ p hp y9↦ ?_⟩
    have:Fact p.Prime:=⟨hp⟩
    have co:=we p hp y9
    have g2:¬ ((p:Z)∣e1):=fun h=>co (dvd_mul_l (dvd_mul_l h _) _)
    have e7:¬ ((p:Z)∣e1*(e1-e2)):=fun h=>co (by
     have:e1*e2*(e1-e2)=e1*(e1-e2)*e2:=by ring
     rw [this];exact dvd_mul_l h _)
    rw [vQ_int,vQ_int,
      Q5 g2,Q5 e7]
    exact ⟨by simp,by simp⟩
   refine ⟨x,x-e1,c5,snz c4,
    by simp [L156,c5,c4],by simp [pointSig,c5,c4],λ p hp y9↦ ?_⟩
   have:Fact p.Prime:=⟨hp⟩
   have ov:=L15 a4 h2 a3 b3 (we p hp y9)
   exact ⟨ov.1 c5,ov.2 (snz c4)⟩
 let f:(Bool × (Pset→Bool)) × (Bool × (Pset→Bool)) →
   (ℚˣ⧸L154) × (ℚˣ⧸L154):=fun s =>
  if hs:∃ P∈S,pointSig P=s then L156 (e1:ℚ) (e2:ℚ) hs.choose else (1,1)
 have a72:(S.image (L156 (e1:ℚ) (e2:ℚ))).card ≤ (S.image pointSig).card:=by
  apply Finset.card_le_card_of_surjOn f
  intro d hd
  obtain ⟨P,hPS,rfl⟩:=QC.mp hd
  refine ⟨pointSig P,Zr pointSig hPS,?_⟩
  have kt:∃ Q∈S,pointSig Q=pointSig P:=⟨P,hPS,rfl⟩
  simp only [f,Zf kt]
  obtain ⟨_,qi⟩:=kt.choose_spec
  obtain ⟨a₁,b1,ha₁,hb₁,hd₁,hs₁,he₁⟩:=a00 kt.choose
  obtain ⟨a₂,b2,ha₂,hb₂,hd₂,hs₂,he₂⟩:=a00 P
  rw [hd₁,hd₂]
  rw [hs₁,hs₂,Prod.mk.injEq] at qi
  exact Prod.ext
   (ty ha₁ ha₂ (λ p hp y9↦ ⟨(he₁ p hp y9).1,(he₂ p hp y9).1⟩) qi.1)
   (ty hb₁ hb₂ (λ p hp y9↦ ⟨(he₁ p hp y9).2,(he₂ p hp y9).2⟩) qi.2)
 have a71:(S.image pointSig).card ≤
   Fintype.card ((Bool × (Pset→Bool)) × (Bool × (Pset→Bool))) :=
  Finset.card_le_univ _
 have v7:Fintype.card ((Bool × (Pset→Bool)) × (Bool × (Pset→Bool))) =
   2^(2*(Pset.card+1)):=by
  simp only [Fintype.card_prod,card_fun,card_bool,card_coe]
  rw [← ZW,← pow_add,two_mul]
 have a74:@Finset.image _ _ (Classical.decEq _) (L156 (e1:ℚ) (e2:ℚ)) S =
   S.image (L156 (e1:ℚ) (e2:ℚ)):=by
  congr 1;exact Subsingleton.elim _ _
 rw [a74]
 exact a72.trans (a71.trans v7.le)
def dupF {R:Type*} [CommRing R] (e1 e2 X Z:R):R :=
 (X^2-e1*e2*Z^2)^2
def dupG {R:Type*} [CommRing R] (e1 e2 X Z:R):R :=
 4*X*Z*(X-e1*Z)*(X-e2*Z)
lemma L146 {R:Type*} [CommRing R] (e1 e2 X Z:R) :
  let a:=e1+e2
  let b:=e1*e2
  (-12*b^2*Z^2*X+8*a*b*Z*X^2+4*(a^2-4*b)*X^3) *
   dupF e1 e2 X Z +
  (3*b^3*Z^3+a*b^2*Z^2*X-5*b^2*Z*X^2-2*a*b*X^3) *
   dupG e1 e2 X Z=4*(e1-e2)^2*X^7:=by
 dsimp only [dupF,dupG];ring
lemma L139 {R:Type*} [CommRing R] (e1 e2 X Z:R) :
  let a:=e1+e2
  let b:=e1*e2
  (-12*X^2*Z+8*a*X*Z^2+4*(a^2-4*b)*Z^3) *
   dupF e1 e2 X Z +
  (3*X^3+a*X^2*Z-5*b*X*Z^2-2*a*b*Z^3) *
   dupG e1 e2 X Z=4*e1^2*e2^2*(e1-e2)^2*Z^7:=by
 dsimp only [dupF,dupG];ring
noncomputable def L175 (x:Q):R :=
 log (max (x.num.natAbs:R) (x.den:R))
lemma L122 (x:Q):0 ≤ L175 x:=by
 apply Qr
 have h1:(1:R) ≤ (x.den:R):=by exact_mod_cast x.den_pos
 exact h1.trans maxRight
lemma L86 {X Z:ℤ} (hZ:Z≠0) :
  L175 ((X:Q)/(Z:Q)) =
   log (max (X.natAbs:R) (Z.natAbs:R))-log (Int.gcd X Z:R):=by
 set q:Q:=(X:Q)/(Z:Q)
 set g:ℕ:=Int.gcd X Z
 have rp:0 < g:=Zg.mpr (Or.inr hZ)
 have uq:(0:R) < (g:R):=by exact_mod_cast rp
 have hXg:(g:ℤ)∣X:=Qn X Z
 have hZg:(g:ℤ)∣Z:=Qf X Z
 obtain ⟨X',sc⟩:=hXg
 obtain ⟨Z',ol⟩:=hZg
 have d73:Z'≠0:=fun h=>hZ (by rw [ol,h,mul_zero])
 have j3:Nat.Coprime X'.natAbs Z'.natAbs:=by
  have h1:Int.gcd X Z=g*Int.gcd X' Z':=by
   rw [sc,ol,Int.gcd_mul_left];simp
  have h2:Int.gcd X' Z'=1:=by
   have:g*1=g*Int.gcd X' Z':=by simpa [g] using h1
   exact (Wi rp this).symm
  exact h2
 have vx:q=(X':Q)/(Z':Q):=by
  dsimp [q];rw [sc,ol];push_cast
  have g8:(g:Q)≠0:=ncnz rp.ne'
  field_simp [g8]
 have b27:q.num.natAbs=X'.natAbs∧q.den=Z'.natAbs:=by
  have g9:q.num*Z'=X'*q.den:=by
   have h1:(q.num:Q)/(q.den:Q)=(X':Q)/(Z':Q):=by
    rw [Qm,vx]
   have r1:(q.den:Q)≠0:=ncnz q.den_pos.ne'
   have g81:(Z':Q)≠0:=icnz d73
   have h2:(q.num:Q)*(Z':Q)=(X':Q)*(q.den:Q):=by
    field_simp [r1,g81] at h1;linarith
   exact_mod_cast h2
  have z8:q.num.natAbs*Z'.natAbs=X'.natAbs*q.den:=by
   have:=congrArg natAbs g9
   simpa [natAbs_mul] using this
  have n9:q.den∣Z'.natAbs:=by
   have h1:q.den∣q.num.natAbs*Z'.natAbs:=⟨X'.natAbs,by linarith⟩
   exact (q.reduced.symm).dvd_of_dvd_mul_left h1
  have s2:Z'.natAbs∣q.den:=by
   have h1:Z'.natAbs∣X'.natAbs*q.den:=⟨q.num.natAbs,by linarith⟩
   exact (j3.symm).dvd_of_dvd_mul_left h1
  have gw:q.den=Z'.natAbs:=ZY n9 s2
  have d72:0 < Z'.natAbs:=natAbs_pos.mpr d73
  have mz:q.num.natAbs=X'.natAbs:=by
   rw [gw] at z8
   exact Nat.mul_right_cancel d72 z8
  exact ⟨mz,gw⟩
 have dx:max (X.natAbs:R) (Z.natAbs:R) =
   (g:R)*max (q.num.natAbs:R) (q.den:R):=by
  rw [sc,ol,natAbs_mul,natAbs_mul,b27.1,b27.2]
  push_cast
  rw [natAbs_natCast,ZA _ _ uq.le]
 have x0:(0:R) < max (q.num.natAbs:R) (q.den:R):=by
  have:(0:R) < (q.den:R):=by exact_mod_cast q.den_pos
  exact Qi this maxRight
 rw [L175,dx,QY uq.ne' x0.ne']
 ring
noncomputable def L173 {e1 e2:Q}:(L179 e1 e2).Point→R
 | 0=>0
 | .some x _ _=>L175 x
lemma L125 {e1 e2:Q} (P:(L179 e1 e2).Point):0 ≤ L173 P:=by
 cases P with
 | zero=>exact le_rfl
 | some x _ _=>exact L122 x
lemma L161 {e1 e2:Q} (P:(L179 e1 e2).Point):L173 (-P)=L173 P:=by
 cases P with
 | zero=>rfl
 | some x y h =>
  change L173 (.some x ((L179 e1 e2).negY x y) _)=_
  rfl
lemma L41 (z:Z):|(z:R)| = (z.natAbs:R):=by
 rw [← Int.cast_abs,Int.abs_eq_natAbs,cast_natCast]
lemma L136 {e1 e2 x y:Q}
  (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  (hP:(L179 e1 e2).Nonsingular x y) (hy:y≠0) :
  (L179 e1 e2).addX x x ((L179 e1 e2).slope x x y y) =
   dupF e1 e2 x 1/dupG e1 e2 x 1:=by
 have a8:¬ (x=x∧y=(L179 e1 e2).negY x y):=by
  rintro ⟨_,h⟩;rw [L152] at h;exact hy (by linear_combination h/2)
 have b3:=(L39 h1 h2 a3 x y).mp hP
 have ta:2*y≠0:=mnz Qh hy
 have eh:(L179 e1 e2).slope x x y y =
   (3*x^2-2*(e1+e2)*x+e1*e2)/(2*y):=by
  rw [slope_of_Y_ne rfl (λ h↦ a8 ⟨rfl,h⟩),L152]
  simp only [L179,zero_mul,sub_zero];congr 1 <;> ring
 have hG:dupG e1 e2 x 1=4*y^2:=by
  dsimp [dupG];rw [b3];ring
 rw [eh,addX,L179,hG]
 dsimp [dupF]
 field_simp [ta,hy]
 rw [b3];ring
lemma L72 {e1 e2:ℤ} (a3:e1≠e2) (X Z:ℤ)
  (mb:(Z.natAbs:R) ≤ (X.natAbs:R)) :
  let M:R:=max 2 (max (e1.natAbs:R) (e2.natAbs:R))
  let H:R:=max (X.natAbs:R) (Z.natAbs:R)
  let FGmax:R:=max ((dupF e1 e2 X Z).natAbs:R) ((dupG e1 e2 X Z).natAbs:R)
  H^7 ≤ 100*M^6*H^3*FGmax:=by
 intro M H FGmax
 have ik:(2:R) ≤ M:=maxLeft
 have i0:(0:R) < M:=by linarith
 have v5:|(e1:R)| ≤ M:=by rw [L41];exact maxLeft.trans maxRight
 have v4:|(e2:R)| ≤ M:=by rw [L41];exact maxRight.trans maxRight
 have x9:0 ≤ H:=Qw (Qj _) maxLeft
 have js:|(X:R)| ≤ H:=by rw [L41];exact maxLeft
 have rz:|(Z:R)| ≤ H:=by rw [L41];exact maxRight
 have sp:dupF (e1:R) (e2:R) (X:R) (Z:R)=((dupF e1 e2 X Z:ℤ):R):=by dsimp [dupF];push_cast;rfl
 have so:dupG (e1:R) (e2:R) (X:R) (Z:R)=((dupG e1 e2 X Z:ℤ):R):=by dsimp [dupG];push_cast;rfl
 have xq:|((dupF e1 e2 X Z:ℤ):R)| ≤ FGmax:=by rw [L41];exact maxLeft
 have xo:|((dupG e1 e2 X Z:ℤ):R)| ≤ FGmax:=by rw [L41];exact maxRight
 have haM:|(e1:R)+(e2:R)| ≤ 2*M:=(Qy _ _).trans (by linarith)
 have hbM:|(e1:R)*(e2:R)| ≤ M^2:=by
  rw [abs_mul];exact Qt v5 v4 (Qg _) i0.le |> Qw <| by rw [sq]
 have xg:|((e1:R)+(e2:R))^2-4*((e1:R)*(e2:R))| ≤ 8*M^2:=by
  calc
   _ ≤ |((e1:R)+(e2:R))^2|+|4*((e1:R)*(e2:R))|:=QR _ _
   _ = |(e1:R)+(e2:R)|^2+4 * |(e1:R)*(e2:R)|:=by
     rw [abs_pow,abs_mul,Qb (by norm_num:(0:R) ≤ 4)]
   _ ≤ (2*M)^2+4*M^2:=by gcongr
   _ = 8*M^2:=by ring
 have td:(1:R) ≤ |(e1:R)-(e2:R)|:=by
  have h1:(1:ℕ) ≤ (e1-e2).natAbs:=ZC.mpr (inaz (snz a3))
  have h2:|(e1:R)-(e2:R)| = ((e1-e2).natAbs:R):=by
   have:=L41 (e1-e2);push_cast at this;exact this
  rw [h2];exact_mod_cast h1
 have w0:(1:R) ≤ M:=by linarith
 have b02:M^2 ≤ M^6:=pow_le_pow_right₀ w0 (by decide:2 ≤ 6)
 have b01:M^3 ≤ M^6:=pow_le_pow_right₀ w0 (by decide:3 ≤ 6)
 have g99:M^4 ≤ M^6:=pow_le_pow_right₀ w0 (by decide:4 ≤ 6)
 have g98:M^5 ≤ M^6:=pow_le_pow_right₀ w0 (by decide:5 ≤ 6)
 have hHX:H = |(X:R)|:=by rw [L41];exact Zu mb
 have pc:=L146 (e1:R) (e2:R) (X:R) (Z:R)
 rw [sp,so] at pc
 have be:4 * |(X:R)|^7 ≤ |4*((e1:R)-(e2:R))^2*(X:R)^7|:=by
  simp only [abs_mul,abs_pow,Qb (by norm_num:(0:R) ≤ 4)]
  have j44:(1:R) ≤ |(e1:R)-(e2:R)|^2:=one_le_pow₀ td
  calc
   4 * |(X:R)|^7=4*1 * |(X:R)|^7:=by ring
   _ ≤ 4 * |(e1:R)-(e2:R)|^2 * |(X:R)|^7:=by gcongr
 rw [← pc] at be
 set a:=(e1:R)+(e2:R);set b:=(e1:R)*(e2:R)
 have sz:|-12*b^2*(Z:R)^2*(X:R)+8*a*b*(Z:R)*(X:R)^2 +
   4*(a^2-4*b)*(X:R)^3| ≤ 60*M^6*H^3:=by
  have k5:12*M^4+16*M^3+32*M^2 ≤ 60*M^6:=by linarith
  calc
   _ ≤ |-12*b^2*(Z:R)^2*(X:R)+8*a*b*(Z:R)*(X:R)^2| +
     |4*(a^2-4*b)*(X:R)^3|:=Qy _ _
   _ ≤ |-12*b^2*(Z:R)^2*(X:R)|+|8*a*b*(Z:R)*(X:R)^2| +
     |4*(a^2-4*b)*(X:R)^3|:=Qu (Qy _ _) le_rfl
   _ = 12 * |b|^2 * |(Z:R)|^2 * |(X:R)|+8 * |a| * |b| * |(Z:R)| * |(X:R)|^2 +
     4 * |a^2-4*b| * |(X:R)|^3:=by
     simp only [abs_mul,abs_pow,abs_neg,Qb (by norm_num:(0:R) ≤ 12),
      Qb (by norm_num:(0:R) ≤ 8),Qb (by norm_num:(0:R) ≤ 4)]
   _ ≤ 12*(M^2)^2*H^2*H+8*(2*M)*M^2*H*H^2 +
     4*(8*M^2)*H^3:=by gcongr
   _ = (12*M^4+16*M^3+32*M^2)*H^3:=by ring
   _ ≤ (60*M^6)*H^3:=mlr k5 (QA x9 3)
 have sw:|3*b^3*(Z:R)^3+a*b^2*(Z:R)^2*(X:R) -
   5*b^2*(Z:R)*(X:R)^2-2*a*b*(X:R)^3| ≤ 14*M^6*H^3:=by
  have k5:3*M^6+2*M^5+5*M^4+4*M^3 ≤ 14*M^6:=by linarith
  calc
   _ ≤ |3*b^3*(Z:R)^3+a*b^2*(Z:R)^2*(X:R) -
     5*b^2*(Z:R)*(X:R)^2|+|2*a*b*(X:R)^3|:=QR _ _
   _ ≤ |3*b^3*(Z:R)^3+a*b^2*(Z:R)^2*(X:R)| +
     |5*b^2*(Z:R)*(X:R)^2|+|2*a*b*(X:R)^3|:=Qu (QR _ _) le_rfl
   _ ≤ |3*b^3*(Z:R)^3|+|a*b^2*(Z:R)^2*(X:R)| +
     |5*b^2*(Z:R)*(X:R)^2|+|2*a*b*(X:R)^3| :=
     Qu (Qu (Qy _ _) le_rfl) le_rfl
   _ = 3 * |b|^3 * |(Z:R)|^3+|a| * |b|^2 * |(Z:R)|^2 * |(X:R)| +
     5 * |b|^2 * |(Z:R)| * |(X:R)|^2+2 * |a| * |b| * |(X:R)|^3:=by
     simp only [abs_mul,abs_pow,Qb (by norm_num:(0:R) ≤ 3),
      Qb (by norm_num:(0:R) ≤ 5),Qb (by norm_num:(0:R) ≤ 2)]
   _ ≤ 3*(M^2)^3*H^3+(2*M)*(M^2)^2*H^2*H +
     5*(M^2)^2*H*H^2+2*(2*M)*M^2*H^3:=by gcongr
   _ = (3*M^6+2*M^5+5*M^4+4*M^3)*H^3:=by ring
   _ ≤ (14*M^6)*H^3:=mlr k5 (QA x9 3)
 have ms:|(-12*b^2*(Z:R)^2*(X:R)+8*a*b*(Z:R)*(X:R)^2 +
    4*(a^2-4*b)*(X:R)^3)*((dupF e1 e2 X Z:ℤ):R) +
   (3*b^3*(Z:R)^3+a*b^2*(Z:R)^2*(X:R) -
    5*b^2*(Z:R)*(X:R)^2-2*a*b*(X:R)^3)*((dupG e1 e2 X Z:ℤ):R)| ≤
   (60*M^6*H^3)*FGmax+(14*M^6*H^3)*FGmax:=by
  refine (Qy _ _).trans (Qu ?_ ?_)
  · rw [abs_mul];exact Qt sz xq (Qg _) (by positivity)
  · rw [abs_mul];exact Qt sw xo (Qg _) (by positivity)
 rw [← hHX] at be
 have xr:0 ≤ FGmax:=Qw (Qj _) maxLeft
 have g97:0 ≤ M^6*H^3*FGmax:=by positivity
 have f19:0 ≤ H^7:=QA x9 7
 linarith
lemma L70 {e1 e2:ℤ} (a4:e1≠0) (a5:e2≠0) (f0:e1≠e2) (X Z:ℤ)
  (t6:(X.natAbs:R) ≤ (Z.natAbs:R)) :
  let M:R:=max 2 (max (e1.natAbs:R) (e2.natAbs:R))
  let H:R:=max (X.natAbs:R) (Z.natAbs:R)
  let FGmax:R:=max ((dupF e1 e2 X Z).natAbs:R) ((dupG e1 e2 X Z).natAbs:R)
  H^7 ≤ 100*M^6*H^3*FGmax:=by
 intro M H FGmax
 have ik:(2:R) ≤ M:=maxLeft
 have i0:(0:R) < M:=by linarith
 have v5:|(e1:R)| ≤ M:=by rw [L41];exact maxLeft.trans maxRight
 have v4:|(e2:R)| ≤ M:=by rw [L41];exact maxRight.trans maxRight
 have x9:0 ≤ H:=Qw (Qj _) maxLeft
 have js:|(X:R)| ≤ H:=by rw [L41];exact maxLeft
 have rz:|(Z:R)| ≤ H:=by rw [L41];exact maxRight
 have sp:dupF (e1:R) (e2:R) (X:R) (Z:R)=((dupF e1 e2 X Z:ℤ):R):=by dsimp [dupF];push_cast;rfl
 have so:dupG (e1:R) (e2:R) (X:R) (Z:R)=((dupG e1 e2 X Z:ℤ):R):=by dsimp [dupG];push_cast;rfl
 have xq:|((dupF e1 e2 X Z:ℤ):R)| ≤ FGmax:=by rw [L41];exact maxLeft
 have xo:|((dupG e1 e2 X Z:ℤ):R)| ≤ FGmax:=by rw [L41];exact maxRight
 have haM:|(e1:R)+(e2:R)| ≤ 2*M:=(Qy _ _).trans (by linarith)
 have hbM:|(e1:R)*(e2:R)| ≤ M^2:=by
  rw [abs_mul];exact Qt v5 v4 (Qg _) i0.le |> Qw <| by rw [sq]
 have xg:|((e1:R)+(e2:R))^2-4*((e1:R)*(e2:R))| ≤ 8*M^2:=by
  calc
   _ ≤ |((e1:R)+(e2:R))^2|+|4*((e1:R)*(e2:R))|:=QR _ _
   _ = |(e1:R)+(e2:R)|^2+4 * |(e1:R)*(e2:R)|:=by
     rw [abs_pow,abs_mul,Qb (by norm_num:(0:R) ≤ 4)]
   _ ≤ (2*M)^2+4*M^2:=by gcongr
   _ = 8*M^2:=by ring
 have td:(1:R) ≤ |(e1:R)-(e2:R)|:=by
  have h1:(1:ℕ) ≤ (e1-e2).natAbs:=ZC.mpr (inaz (snz f0))
  have h2:|(e1:R)-(e2:R)| = ((e1-e2).natAbs:R):=by
   have:=L41 (e1-e2);push_cast at this;exact this
  rw [h2];exact_mod_cast h1
 have d56:(1:R) ≤ |(e1:R)|:=by
  rw [L41];exact_mod_cast ZC.mpr (inaz a4)
 have d55:(1:R) ≤ |(e2:R)|:=by
  rw [L41];exact_mod_cast ZC.mpr (inaz a5)
 have w0:(1:R) ≤ M:=by linarith
 have h04:(1:R) ≤ M^6:=one_le_pow₀ w0
 have d96:M ≤ M^6:=by simpa using pow_le_pow_right₀ w0 (by decide:1 ≤ 6)
 have b02:M^2 ≤ M^6:=pow_le_pow_right₀ w0 (by decide:2 ≤ 6)
 have b01:M^3 ≤ M^6:=pow_le_pow_right₀ w0 (by decide:3 ≤ 6)
 have hHZ:H = |(Z:R)|:=by rw [L41];exact Zq t6
 have pb:=L139 (e1:R) (e2:R) (X:R) (Z:R)
 rw [sp,so] at pb
 have be:4 * |(Z:R)|^7 ≤
   |4*(e1:R)^2*(e2:R)^2*((e1:R)-(e2:R))^2*(Z:R)^7|:=by
  simp only [abs_mul,abs_pow,Qb (by norm_num:(0:R) ≤ 4)]
  have h1:(1:R) ≤ |(e1:R)|^2:=one_le_pow₀ d56
  have h2:(1:R) ≤ |(e2:R)|^2:=one_le_pow₀ d55
  have h3:(1:R) ≤ |(e1:R)-(e2:R)|^2:=one_le_pow₀ td
  have a3:(1:R) ≤ |(e1:R)|^2 * |(e2:R)|^2:=by
   simpa using Qt h1 h2 zero_le_one (by positivity)
  have e32:(1:R) ≤ |(e1:R)|^2 * |(e2:R)|^2 * |(e1:R)-(e2:R)|^2:=by
   simpa using Qt a3 h3 zero_le_one (by positivity)
  calc
   4 * |(Z:R)|^7=4*1 * |(Z:R)|^7:=by ring
   _ ≤ 4*(|(e1:R)|^2 * |(e2:R)|^2 * |(e1:R)-(e2:R)|^2) * |(Z:R)|^7:=by gcongr
   _ = 4 * |(e1:R)|^2 * |(e2:R)|^2 * |(e1:R)-(e2:R)|^2 * |(Z:R)|^7:=by ring
 rw [← pb] at be
 set a:=(e1:R)+(e2:R);set b:=(e1:R)*(e2:R)
 have sy:|-12*(X:R)^2*(Z:R)+8*a*(X:R)*(Z:R)^2 +
   4*(a^2-4*b)*(Z:R)^3| ≤ 60*M^6*H^3:=by
  have k5:12+16*M+32*M^2 ≤ 60*M^6:=by linarith
  calc
   _ ≤ |-12*(X:R)^2*(Z:R)+8*a*(X:R)*(Z:R)^2| +
     |4*(a^2-4*b)*(Z:R)^3|:=Qy _ _
   _ ≤ |-12*(X:R)^2*(Z:R)|+|8*a*(X:R)*(Z:R)^2| +
     |4*(a^2-4*b)*(Z:R)^3|:=Qu (Qy _ _) le_rfl
   _ = 12 * |(X:R)|^2 * |(Z:R)|+8 * |a| * |(X:R)| * |(Z:R)|^2 +
     4 * |a^2-4*b| * |(Z:R)|^3:=by
     simp only [abs_mul,abs_pow,abs_neg,Qb (by norm_num:(0:R) ≤ 12),
      Qb (by norm_num:(0:R) ≤ 8),Qb (by norm_num:(0:R) ≤ 4)]
   _ ≤ 12*H^2*H+8*(2*M)*H*H^2+4*(8*M^2)*H^3:=by gcongr
   _ = (12+16*M+32*M^2)*H^3:=by ring
   _ ≤ (60*M^6)*H^3:=mlr k5 (QA x9 3)
 have mf:|3*(X:R)^3+a*(X:R)^2*(Z:R) -
   5*b*(X:R)*(Z:R)^2-2*a*b*(Z:R)^3| ≤ 14*M^6*H^3:=by
  have k5:3+2*M+5*M^2+4*M^3 ≤ 14*M^6:=by linarith
  calc
   _ ≤ |3*(X:R)^3+a*(X:R)^2*(Z:R)-5*b*(X:R)*(Z:R)^2| +
     |2*a*b*(Z:R)^3|:=QR _ _
   _ ≤ |3*(X:R)^3+a*(X:R)^2*(Z:R)|+|5*b*(X:R)*(Z:R)^2| +
     |2*a*b*(Z:R)^3|:=Qu (QR _ _) le_rfl
   _ ≤ |3*(X:R)^3|+|a*(X:R)^2*(Z:R)|+|5*b*(X:R)*(Z:R)^2| +
     |2*a*b*(Z:R)^3|:=Qu (Qu (Qy _ _) le_rfl) le_rfl
   _ = 3 * |(X:R)|^3+|a| * |(X:R)|^2 * |(Z:R)| +
     5 * |b| * |(X:R)| * |(Z:R)|^2+2 * |a| * |b| * |(Z:R)|^3:=by
     simp only [abs_mul,abs_pow,Qb (by norm_num:(0:R) ≤ 3),
      Qb (by norm_num:(0:R) ≤ 5),Qb (by norm_num:(0:R) ≤ 2)]
   _ ≤ 3*H^3+(2*M)*H^2*H+5*M^2*H*H^2+2*(2*M)*M^2*H^3:=by gcongr
   _ = (3+2*M+5*M^2+4*M^3)*H^3:=by ring
   _ ≤ (14*M^6)*H^3:=mlr k5 (QA x9 3)
 have ms:|(-12*(X:R)^2*(Z:R)+8*a*(X:R)*(Z:R)^2 +
    4*(a^2-4*b)*(Z:R)^3)*((dupF e1 e2 X Z:ℤ):R) +
   (3*(X:R)^3+a*(X:R)^2*(Z:R) -
    5*b*(X:R)*(Z:R)^2-2*a*b*(Z:R)^3)*((dupG e1 e2 X Z:ℤ):R)| ≤
   (60*M^6*H^3)*FGmax+(14*M^6*H^3)*FGmax:=by
  refine (Qy _ _).trans (Qu ?_ ?_)
  · rw [abs_mul];exact Qt sy xq (Qg _) (by positivity)
  · rw [abs_mul];exact Qt mf xo (Qg _) (by positivity)
 rw [← hHZ] at be
 have xr:0 ≤ FGmax:=Qw (Qj _) maxLeft
 have g97:0 ≤ M^6*H^3*FGmax:=by positivity
 have f19:0 ≤ H^7:=QA x9 7
 linarith
lemma L33 {e1 e2:ℤ} (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  (X Z:ℤ) :
  let M:R:=max 2 (max (e1.natAbs:R) (e2.natAbs:R))
  let H:R:=max (X.natAbs:R) (Z.natAbs:R)
  let FGmax:R:=max ((dupF e1 e2 X Z).natAbs:R) ((dupG e1 e2 X Z).natAbs:R)
  H^7 ≤ 100*M^6*H^3*FGmax:=by
 rcases Zv (Z.natAbs:R) (X.natAbs:R) with mb | t6
 · exact L72 a3 X Z mb
 · exact L70 h1 h2 a3 X Z t6
lemma L160 {e1 e2:ℤ} (a4:e1≠0) (a5:e2≠0) (a3:e1≠e2)
  {X Z:ℤ} (j3:Nat.Coprime X.natAbs Z.natAbs) :
  let M:R:=max 2 (max (e1.natAbs:R) (e2.natAbs:R))
  (Int.gcd (dupF e1 e2 X Z) (dupG e1 e2 X Z):R) ≤ 16*M^6:=by
 intro M
 set F:=dupF e1 e2 X Z
 set G:=dupG e1 e2 X Z
 have v5:|(e1:R)| ≤ M:=by
  rw [L41];exact maxLeft.trans maxRight
 have v4:|(e2:R)| ≤ M:=by
  rw [L41];exact maxRight.trans maxRight
 have jq:(Int.gcd F G:ℤ)∣4*e1^2*e2^2*(e1-e2)^2:=by
  have h1:=L146 e1 e2 X Z
  have h2:=L139 e1 e2 X Z
  have zq:(Int.gcd F G:ℤ)∣F:=Qn F G
  have zp:(Int.gcd F G:ℤ)∣G:=Qf F G
  have hX7:(Int.gcd F G:ℤ)∣4*e1^2*e2^2*(e1-e2)^2*X^7:=by
   have n9:(Int.gcd F G:ℤ)∣4*(e1-e2)^2*X^7:=by
    rw [← h1];exact QH (dvd_mul_r zq _) (dvd_mul_r zp _)
   have:4*e1^2*e2^2*(e1-e2)^2*X^7 =
     e1^2*e2^2*(4*(e1-e2)^2*X^7):=by ring
   rw [this];exact dvd_mul_r n9 _
  have hZ7:(Int.gcd F G:ℤ)∣4*e1^2*e2^2*(e1-e2)^2*Z^7:=by
   rw [← h2];exact QH (dvd_mul_r zq _) (dvd_mul_r zp _)
  have xb:Nat.Coprime (X.natAbs^7) (Z.natAbs^7):=j3.pow 7 7
  have a89:Int.gcd F G∣(4*e1^2*e2^2*(e1-e2)^2).natAbs*X.natAbs^7:=by
   simpa [natAbs_mul,natAbs_pow] using indp hX7
  have a88:Int.gcd F G∣(4*e1^2*e2^2*(e1-e2)^2).natAbs*Z.natAbs^7:=by
   simpa [natAbs_mul,natAbs_pow] using indp hZ7
  have zn:=Zl a89 a88
  rw [W5,xb.gcd_eq_one,mul_one] at zn
  exact indm zn
 have b6:(4*e1^2*e2^2*(e1-e2)^2).natAbs≠0 :=
  inaz (mnz (mnz (mnz (by norm_num)
   (pnz 2 a4)) (pnz 2 a5)) (pnz 2 (snz a3)))
 have fl:Int.gcd F G ≤ (4*e1^2*e2^2*(e1-e2)^2).natAbs :=
  le_of_dvd (Qk b6) (indp jq)
 have g50:(Int.gcd F G:R) ≤ |4*(e1:R)^2*(e2:R)^2*((e1:R)-(e2:R))^2|:=by
  have d2:=L41 (4*e1^2*e2^2*(e1-e2)^2)
  push_cast at d2
  rw [d2];exact_mod_cast fl
 calc
  (Int.gcd F G:R) ≤ 4 * |(e1:R)|^2 * |(e2:R)|^2 * |(e1:R)-(e2:R)|^2:=by
   simpa only [abs_mul,abs_pow,Qb (by norm_num:(0:R) ≤ 4)] using g50
  _ ≤ 4*M^2*M^2*(2*M)^2:=by
   have i91:|(e1:R)-(e2:R)| ≤ 2*M:=(QR _ _).trans (by linarith [v5,v4])
   gcongr
  _ = 16*M^6:=by ring
lemma L4 {e1 e2:ℤ}
  (a4:e1≠0) (a5:e2≠0) (a3:e1≠e2)
  (P:(RatPoint e1 e2)) :
  let M:R:=max 2 (max (e1.natAbs:R) (e2.natAbs:R))
  |L173 (P+P)-4*L173 P| ≤ 12*log M+14:=by
 intro M
 have ik:(2:R) ≤ M:=maxLeft
 have i0:(0:R) < M:=by linarith
 have b73:(0:R) ≤ log M:=Qr (by linarith)
 have v5:|(e1:R)| ≤ M:=by
  rw [L41];exact maxLeft.trans maxRight
 have v4:|(e2:R)| ≤ M:=by
  rw [L41];exact maxRight.trans maxRight
 have b4:(e1:Q)≠0:=icnz a4
 have c8:(e2:Q)≠0:=icnz a5
 have b7:(e1:Q)≠(e2:Q):=fun h=>a3 (Qo h)
 cases P with
 | zero =>
  change |L173 ((0:(RatPoint e1 e2))+0)-4*L173 (0:(RatPoint e1 e2))| ≤ _
  rw [add_zero]
  simp only [L173,mul_zero,sub_self,abs_zero]
  linarith
 | some x y hP =>
  have b3:=(L39 b4 c8 b7 x y).mp hP
  by_cases hy:y=0
  ·
   have a8:x=x∧y=(ratCurve e1 e2).negY x y:=by
    rw [L152,hy,neg_zero];exact ⟨rfl,rfl⟩
   rw [Point.add_of_Y_eq a8.1 a8.2]
   simp only [L173,zero_sub,abs_neg,
    Qb (Q6 (by norm_num:(0:R) ≤ 4) (L122 x))]
   rw [hy,Zb Qh] at b3
   have vs:x=0∨x=e1∨x=e2:=by
    rcases eq_zero_or_eq_zero_of_mul_eq_zero b3.symm with h0 | h0
    ·
     rcases eq_zero_or_eq_zero_of_mul_eq_zero h0 with rfl | h0
     · exact Or.inl rfl
     · exact Or.inr (Or.inl (Qq.mp h0))
    · exact Or.inr (Or.inr (Qq.mp h0))
   have j16:L175 x ≤ log M:=by
    rcases vs with rfl | rfl | rfl
    ·
     rw [L175];simp only [Rat.num_zero,Int.natAbs_zero,Nat.cast_zero,Rat.den_zero,
      cast_one,Zq zero_le_one,log_one];exact b73
    ·
     rw [L175];simp only [Rat.num_intCast,Rat.den_intCast,cast_one]
     apply Qv (Qi Zp maxRight)
     exact max_le (maxLeft.trans maxRight) (by linarith)
    ·
     rw [L175];simp only [Rat.num_intCast,Rat.den_intCast,cast_one]
     apply Qv (Qi Zp maxRight)
     exact max_le (maxRight.trans maxRight) (by linarith)
   linarith
  have a8:¬ (x=x∧y=(ratCurve e1 e2).negY x y):=by
   rintro ⟨_,h⟩;rw [L152] at h;exact hy (by linear_combination h/2)
  rw [QF a8]
  simp only [L173]
  rw [L136 b4 c8 b7 hP hy]
  set X:ℤ:=x.num
  set Z:ℤ:=(x.den:ℤ)
  have f6:Z≠0:=natCast_ne_zero.mpr x.den_pos.ne'
  have hZq:(Z:Q)≠0:=icnz f6
  have po:x=(X:Q)/(Z:Q):=(Qm x).symm
  set F:ℤ:=dupF e1 e2 X Z
  set G:ℤ:=dupG e1 e2 X Z
  have hFG:dupF (e1:Q) (e2:Q) x 1/dupG (e1:Q) (e2:Q) x 1=(F:Q)/(G:Q):=by
   have hF':(F:Q)=(Z:Q)^4*dupF (e1:Q) (e2:Q) x 1:=by
    dsimp [F,dupF];rw [po];push_cast;field_simp [hZq]
   have hG':(G:Q)=(Z:Q)^4*dupG (e1:Q) (e2:Q) x 1:=by
    dsimp [G,dupG];rw [po];push_cast;field_simp [hZq]
   rw [hF',hG',Wz _ _ (pnz 4 hZq)]
  have ej:G≠0:=by
   intro ej
   have hG':(G:Q)=(Z:Q)^4*(4*y^2):=by
    dsimp [G,dupG];rw [b3,po];push_cast;field_simp [hZq]
   have:(Z:Q)^4*(4*y^2)=0:=by rw [← hG',ej,Int.cast_zero]
   exact mnz (pnz 4 hZq) (mnz (by norm_num) (pnz 2 hy)) this
  rw [hFG,L86 ej]
  set H:R:=max (X.natAbs:R) (Z.natAbs:R)
  have hH1:(1:R) ≤ H:=by
   have:(1:R) ≤ (Z.natAbs:R):=by
    simp only [Z,natAbs_natCast];exact_mod_cast x.den_pos
   exact this.trans maxRight
  have w1:0 < H:=by linarith
  have a65:L175 x=log H:=by simp [L175,H,X,Z]
  rw [a65]
  have js:|(X:R)| ≤ H:=by rw [L41];exact maxLeft
  have rz:|(Z:R)| ≤ H:=by rw [L41];exact maxRight
  have xj:(1:R) ≤ M^2:=by nlinarith
  have xp:(F.natAbs:R) ≤ 4*M^4*H^4:=by
   rw [← L41]
   have f21:(F:R)=((X:R)^2-(e1:R)*(e2:R)*(Z:R)^2)^2:=by
    dsimp [F,dupF];push_cast;rfl
   rw [f21,abs_pow]
   have h1:|(X:R)^2-(e1:R)*(e2:R)*(Z:R)^2| ≤ 2*M^2*H^2:=by
    calc
     _ ≤ |(X:R)^2|+|(e1:R)*(e2:R)*(Z:R)^2|:=QR _ _
     _ = |(X:R)|^2+|(e1:R)| * |(e2:R)| * |(Z:R)|^2:=by simp only [abs_pow,abs_mul]
     _ ≤ H^2+M*M*H^2:=by gcongr
     _ ≤ 2*M^2*H^2:=by nlinarith [Q4 H,xj]
   calc
    _ ≤ (2*M^2*H^2)^2:=pow_le_pow_left₀ (Qg _) h1 2
    _ = 4*M^4*H^4:=by ring
  have xm:(G.natAbs:R) ≤ 16*M^2*H^4:=by
   rw [← L41]
   have f20:(G:R)=4*(X:R)*(Z:R)*((X:R)-(e1:R)*(Z:R)) *
     ((X:R)-(e2:R)*(Z:R)):=by dsimp [G,dupG];push_cast;rfl
   rw [f20]
   have h1:|(X:R)-(e1:R)*(Z:R)| ≤ 2*M*H:=by
    calc
     _ ≤ |(X:R)|+|(e1:R)| * |(Z:R)|:=by
       simpa [abs_mul] using QR (X:R) ((e1:R)*(Z:R))
     _ ≤ H+M*H:=by gcongr
     _ ≤ 2*M*H:=by nlinarith [hH1,ik]
   have h2:|(X:R)-(e2:R)*(Z:R)| ≤ 2*M*H:=by
    calc
     _ ≤ |(X:R)|+|(e2:R)| * |(Z:R)|:=by
       simpa [abs_mul] using QR (X:R) ((e2:R)*(Z:R))
     _ ≤ H+M*H:=by gcongr
     _ ≤ 2*M*H:=by nlinarith [hH1,ik]
   simp only [abs_mul,Qb (by norm_num:(0:R) ≤ 4)]
   calc
    _ ≤ 4*H*H*(2*M*H)*(2*M*H):=by gcongr
    _ = 16*M^2*H^4:=by ring
  set FGmax:R:=max (F.natAbs:R) (G.natAbs:R)
  have vd:0 < FGmax :=
   Qi (by exact_mod_cast natAbs_pos.mpr ej) maxRight
  have sr:FGmax ≤ 16*M^4*H^4:=by
   apply max_le
   · exact xp.trans (by nlinarith [Q0 i0 4,Q0 w1 4])
   ·
    have d95:M^2 ≤ M^4:=by nlinarith [Q4 M,xj]
    exact xm.trans (by nlinarith [Q0 w1 4])
  have i62:H^7 ≤ 100*M^6*H^3*FGmax :=
   L33 a4 a5 a3 X Z
  have c33:(Int.gcd F G:R) ≤ 16*M^6 :=
   L160 a4 a5 a3 (by simpa [X,Z] using x.reduced)
  have a76:(1:R) ≤ (Int.gcd F G:R):=by
   exact_mod_cast Zg.mpr (Or.inr ej)
  have b41:0 ≤ log (Int.gcd F G:R):=Qr a76
  have e34:log (Int.gcd F G:R) ≤ log 16+6*log M:=by
   calc
    log (Int.gcd F G:R) ≤ log (16*M^6):=Qv (by linarith) c33
    _ = log 16+6*log M:=by
     rw [QY (by norm_num) (pnz 6 i0.ne'),log_pow];ring
  have e82:log FGmax ≤ log 16+4*log M+4*log H:=by
   calc
    log FGmax ≤ log (16*M^4*H^4):=Qv vd sr
    _ = log 16+4*log M+4*log H:=by
     rw [QY (mnz (by norm_num) (pnz 4 i0.ne')) (pnz 4 w1.ne'),
       QY (by norm_num) (pnz 4 i0.ne'),log_pow,log_pow];ring
  have e35:4*log H-(log 100+6*log M) ≤ log FGmax:=by
   have r9:H^4 ≤ 100*M^6*FGmax:=by
    have hH3:0 < H^3:=Q0 w1 3
    nlinarith [show H^7=H^3*H^4 by ring]
   have fo:=Qv (Q0 w1 4) r9
   rw [log_pow,QY (mnz (by norm_num) (pnz 6 i0.ne')) vd.ne',
     QY (by norm_num) (pnz 6 i0.ne'),log_pow] at fo
   push_cast at fo
   linarith
  have i16:log 16 < 3:=by
   have:(16:R) < exp 3:=by
    have he:(2.718281828:R) < exp 1:=by have:=Xy;linarith
    have h3:(2.718281828:R)^3 < exp 3:=by
     rw [show (3:R)=((3:ℕ):R)*1 by norm_num,exp_nat_mul]
     exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    norm_num at h3;linarith
   exact (Xd (by norm_num)).mpr this
  have h46:log 100 < 5:=by
   have:(100:R) < exp 5:=by
    have he:(2.718281828:R) < exp 1:=by have:=Xy;linarith
    have h5:(2.718281828:R)^5 < exp 5:=by
     rw [show (5:R)=((5:ℕ):R)*1 by norm_num,exp_nat_mul]
     exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    norm_num at h5;linarith
   exact (Xd (by norm_num)).mpr this
  rw [ZR]
  constructor <;> linarith
noncomputable def canH {e1 e2:Z} (P:(RatPoint e1 e2)):R :=
 limUnder atTop (λ n:ℕ↦ (1/2:R)*(4:R)^(-(n:Z))*L173 ((2^n)•P))
lemma L134 {e1 e2:Z} (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  (P:(RatPoint e1 e2)) :
  Tendsto (λ n:ℕ↦ (1/2:R)*(4:R)^(-(n:Z))*L173 ((2^n)•P))
   atTop (nhds (canH P)):=by
 set M:R:=max 2 (max (e1.natAbs:R) (e2.natAbs:R))
 set C:R:=12*log M+14
 have hC:0 ≤ C:=by
  have:0 ≤ log M:=Qr (by linarith [Xl (2:R) (max (e1.natAbs:R) (e2.natAbs:R))])
  linarith
 let f:ℕ→R:=fun n=>(1/2:R)*(4:R)^(-(n:Z))*L173 ((2^n)•P)
 have i5:∀ n:ℕ,|f (n+1)-f n| ≤ (C/8)*(1/4:R)^n:=by
  intro n
  have aw:(2^(n+1))•P=(2^n)•P+(2^n)•P:=by
   rw [ZW,two_mul,add_nsmul]
  have d9:f (n+1)-f n =
    (1/8:R)*(1/4:R)^n*(L173 ((2^n)•P+(2^n)•P)-4*L173 ((2^n)•P)):=by
   dsimp [f]
   rw [aw,zpow_neg,zpow_neg,zpow_add₀ (by norm_num:(4:R)≠0),
     zpow_natCast,zpow_one,show (1/4:R)^n=((4:R)^n)⁻¹ by rw [one_div,Xb]]
   ring
  rw [d9,abs_mul,Qb (by positivity)]
  have hb:=L4 h1 h2 a3 ((2^n)•P)
  calc
   (1/8:R)*(1/4:R)^n * |L173 ((2^n)•P+(2^n)•P)-4*L173 ((2^n)•P)|
     ≤ (1/8:R)*(1/4:R)^n*C :=
    mll hb (by positivity)
   _ = (C/8)*(1/4:R)^n:=by ring
 have da:CauchySeq f:=cauchySeq_of_le_geometric (1/4) (C/8) (by norm_num) (λ n↦ by
  rw [XH,X6];exact i5 n)
 obtain ⟨L,hL⟩:=cauchySeq_tendsto_of_complete da
 have p6:canH P=L:=hL.limUnder_eq
 rw [p6];exact hL
lemma L138 {e1 e2:Z} (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  (P:(RatPoint e1 e2)):0 ≤ canH P :=
 ge_of_tendsto (L134 h1 h2 a3 P) (QK λ n↦ by
  exact Q6 (Q6 (by norm_num) (Xi (by norm_num) _)) (L125 _))
lemma L162 {e1 e2:Z} (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2) :
  canH (0:(RatPoint e1 e2))=0:=by
 have h:=L134 h1 h2 a3 (0:(RatPoint e1 e2))
 have h0:(λ n:ℕ↦ (1/2:R)*(4:R)^(-(n:Z)) *
   L173 ((2^n)•(0:(RatPoint e1 e2))))=fun _=>0:=by
  ext n;simp [L173]
 rw [h0] at h
 exact Zc h QT
lemma L167 {e1 e2:Z} (a4:e1≠0) (a5:e2≠0) (a3:e1≠e2)
  (P:(RatPoint e1 e2)):canH (-P)=canH P:=by
 have h1:=L134 a4 a5 a3 (-P)
 have h2:=L134 a4 a5 a3 P
 have b3:(λ n:ℕ↦ (1/2:R)*(4:R)^(-(n:Z))*L173 ((2^n)•(-P))) =
   (λ n:ℕ↦ (1/2:R)*(4:R)^(-(n:Z))*L173 ((2^n)•P)):=by
  ext n
  have w9:∀ m:ℕ,m•(-P)=-(m•P):=by
   intro m;induction m with
   | zero=>rw [zero_nsmul,zero_nsmul,neg_zero]
   | succ k ih=>rw [add_nsmul,one_nsmul,add_nsmul,one_nsmul,ih,Z8]
  rw [w9 (2^n),L161]
 rw [b3] at h1
 exact Zc h1 h2
lemma L147 {e1 e2:Z} (a4:e1≠0) (a5:e2≠0) (a3:e1≠e2)
  (P:(RatPoint e1 e2)):canH (P+P)=4*canH P:=by
 have h1:=L134 a4 a5 a3 (P+P)
 have h2:=((L134 a4 a5 a3 P).comp (tendsto_add_atTop_nat 1)).const_mul 4
 change Tendsto (λ n:ℕ↦ 4*((1/2:R)*(4:R)^(-((n+1:ℕ):Z)) *
   L173 ((2^(n+1))•P))) atTop (nhds (4*canH P)) at h2
 have b3:(λ n:ℕ↦ 4*((1/2:R)*(4:R)^(-((n+1:ℕ):Z)) *
   L173 ((2^(n+1))•P))) =
   (λ n:ℕ↦ (1/2:R)*(4:R)^(-(n:Z))*L173 ((2^n)•(P+P))):=by
  ext n
  have kg:(2^(n+1))•P=(2^n)•(P+P):=by
   rw [ZW,mul_nsmul,two_nsmul,nsmul_add]
  rw [kg,zpow_neg,zpow_neg,Nat.cast_add,cast_one,
    zpow_add₀ (by norm_num:(4:R)≠0),zpow_natCast,zpow_one]
  ring
 rw [b3] at h2
 exact Zc h1 h2
lemma L13 {e1 e2:Z} (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  (P:(RatPoint e1 e2)) :
  let M:R:=max 2 (max (e1.natAbs:R) (e2.natAbs:R))
  |canH P-(1/2:R)*L173 P| ≤ 2*log M+3:=by
 intro M
 set C:R:=12*log M+14
 let f:ℕ→R:=fun n=>(1/2:R)*(4:R)^(-(n:Z))*L173 ((2^n)•P)
 have i5:∀ n:ℕ,|f (n+1)-f n| ≤ (C/8)*(1/4:R)^n:=by
  intro n
  have aw:(2^(n+1))•P=(2^n)•P+(2^n)•P:=by
   rw [ZW,two_mul,add_nsmul]
  have d9:f (n+1)-f n =
    (1/8:R)*(1/4:R)^n*(L173 ((2^n)•P+(2^n)•P)-4*L173 ((2^n)•P)):=by
   dsimp [f]
   rw [aw,zpow_neg,zpow_neg,zpow_add₀ (by norm_num:(4:R)≠0),
     zpow_natCast,zpow_one,show (1/4:R)^n=((4:R)^n)⁻¹ by rw [one_div,Xb]]
   ring
  rw [d9,abs_mul,Qb (by positivity)]
  have hb:=L4 h1 h2 a3 ((2^n)•P)
  calc
   _ ≤ (1/8:R)*(1/4:R)^n*C:=mll hb (by positivity)
   _ = (C/8)*(1/4:R)^n:=by ring
 have v8:∀ n:ℕ,|f n-f 0| ≤ C/6:=by
  intro n
  have d6:f n-f 0=∑ k∈Finset.range n,(f (k+1)-f k):=by
   induction n with
   | zero=>simp
   | succ k ih=>rw [sum_range_succ,← ih];ring
  rw [d6]
  calc
   |∑ k∈Finset.range n,(f (k+1)-f k)|
     ≤ ∑ k∈Finset.range n,|f (k+1)-f k|:=Finset.abs_sum_le_sum_abs _ _
   _ ≤ ∑ k∈Finset.range n,(C/8)*(1/4:R)^k:=Qs λ k _↦ i5 k
   _ = (C/8)*∑ k∈Finset.range n,(1/4:R)^k:=(mul_sum ..).symm
   _ ≤ (C/8)*(4/3):=by
    have hC:0 ≤ C:=by
     have:0 ≤ log M:=Qr (by linarith [Xl (2:R) (max (e1.natAbs:R) (e2.natAbs:R))])
     linarith
    apply mll _ (by positivity)
    rw [geom_sum_eq (by norm_num:(1/4:R)≠1)]
    have fk:(0:R) ≤ (1/4:R)^n:=by positivity
    have b3:((1/4:R)^n-1)/(1/4-1)=4/3-4/3*(1/4:R)^n:=by ring
    linarith
   _ = C/6:=by ring
 have hf0:f 0=(1/2:R)*L173 P:=by simp [f]
 have p6:Tendsto (λ n↦ |f n-f 0|) atTop (nhds |canH P-f 0|) :=
  ((L134 h1 h2 a3 P).sub QT).abs
 have e6:|canH P-f 0| ≤ C/6:=Xw p6 (QK v8)
 rw [hf0] at e6
 linarith
lemma L23 (a b c d:R) :
  (1/2:R)*max |a| |b| * max |c| |d| ≤ max (max |a*c| |b*d|) |a*d+b*c|:=by
 have y4:∀ x y u v:R,|y| ≤ |x|→|v| ≤ |u| →
   (1/2:R) * |x| * |u| ≤ max (max |x*u| |y*v|) |x*v+y*u|:=by
  intro x y u v _ _
  have e6:(1/2:R) * |x| * |u| ≤ |x*u|:=by
   rw [abs_mul];nlinarith [Qg x,Qg u]
  exact e6.trans (maxLeft.trans maxLeft)
 have a05:∀ x y u v:R,|y| ≤ |x|→|u| ≤ |v| →
   (1/2:R) * |x| * |v| ≤ max (max |x*u| |y*v|) |x*v+y*u|:=by
  intro x y u v _ _
  by_cases h:|y*u| ≤ (1/2:R) * |x*v|
  ·
   have h1:(1/2:R) * |x*v| ≤ |x*v+y*u|:=by
    have:=abs_sub_abs_le_abs_sub (x*v) (-(y*u))
    simp only [XK,abs_neg] at this
    linarith
   rw [abs_mul,← mul_assoc] at h1
   exact h1.trans maxRight
  push Not at h
  have p8:|x*u| * |y*v| = |x*v| * |y*u|:=by
   simp only [abs_mul];ring
  have f5:((1/2:R) * |x*v|)^2 ≤ max |x*u| |y*v|^2:=by
   have m3:|x*u| ≤ max |x*u| |y*v|:=maxLeft
   have oe:|y*v| ≤ max |x*u| |y*v|:=maxRight
   have g9:|x*u| * |y*v| ≤ max |x*u| |y*v|^2:=by
    rw [sq];exact Qt m3 oe (Qg _) (Qw (Qg _) m3)
   nlinarith [Qg (x*v)]
  have e6:(1/2:R) * |x*v| ≤ max |x*u| |y*v|:=by
   nlinarith [Qg (x*v),Xl |x*u| |y*v|,Qg (x*u)]
  rw [abs_mul,← mul_assoc] at e6
  exact e6.trans maxLeft
 rcases Zv |b| |a| with e5 | ma <;> rcases Zv |d| |c| with hcd | hdc
 · rw [Zu e5,Zu hcd];exact y4 a b c d e5 hcd
 · rw [Zu e5,Zq hdc];exact a05 a b c d e5 hdc
 ·
  rw [Zq ma,Zu hcd]
  have:=a05 b a d c ma hcd
  simpa [QX,add_comm,max_comm] using this
 ·
  rw [Zq ma,Zq hdc]
  have:=y4 b a d c ma hdc
  simpa [QX,add_comm,max_comm] using this
lemma L104 {e1 e2 X1 Z1 X2 Z2:Z} :
  let M:R:=max 2 (max (e1.natAbs:R) (e2.natAbs:R))
  let H1:R:=max (X1.natAbs:R) (Z1.natAbs:R)
  let H2:R:=max (X2.natAbs:R) (Z2.natAbs:R)
  let W0:Z:=(X1*Z2-X2*Z1)^2
  let W1:Z:=2*((X1*Z2+X2*Z1)*(X1*X2+e1*e2*Z1*Z2) -
    2*(e1+e2)*X1*X2*Z1*Z2)
  let W2:Z:=(X1*X2-e1*e2*Z1*Z2)^2
  |(W0:R)| ≤ 4*H1^2*H2^2 ∧
  |(W1:R)| ≤ 16*M^2*H1^2*H2^2 ∧
  |(W2:R)| ≤ 4*M^4*H1^2*H2^2:=by
 intro M H1 H2 W0 W1 W2
 have ik:(2:R) ≤ M:=maxLeft
 have xj:(1:R) ≤ M^2:=by nlinarith
 have v5:|(e1:R)| ≤ M:=by rw [L41];exact maxLeft.trans maxRight
 have v4:|(e2:R)| ≤ M:=by rw [L41];exact maxRight.trans maxRight
 have hX₁:|(X1:R)| ≤ H1:=by rw [L41];exact maxLeft
 have hZ₁:|(Z1:R)| ≤ H1:=by rw [L41];exact maxRight
 have hX₂:|(X2:R)| ≤ H2:=by rw [L41];exact maxLeft
 have hZ₂:|(Z2:R)| ≤ H2:=by rw [L41];exact maxRight
 have f18:0 ≤ H1:=Qw (Qj _) maxLeft
 have f17:0 ≤ H2:=Qw (Qj _) maxLeft
 have a16:0 ≤ H1*H2:=Q6 f18 f17
 have sn:0 ≤ H1^2*H2^2:=by positivity
 refine ⟨?_,?_,?_⟩
 ·
  have h1:|(X1:R)*(Z2:R)-(X2:R)*(Z1:R)| ≤ 2*H1*H2:=by
   calc
    _ ≤ |(X1:R)| * |(Z2:R)|+|(X2:R)| * |(Z1:R)|:=by
      simpa [abs_mul] using QR ((X1:R)*(Z2:R)) ((X2:R)*(Z1:R))
    _ ≤ H1*H2+H2*H1:=by gcongr
    _ = 2*H1*H2:=by ring
  have g89:(W0:R)=((X1:R)*(Z2:R)-(X2:R)*(Z1:R))^2:=by dsimp [W0];push_cast;rfl
  rw [g89,abs_pow]
  calc
   _ ≤ (2*H1*H2)^2:=pow_le_pow_left₀ (Qg _) h1 2
   _ = 4*H1^2*H2^2:=by ring
 have g88:(W1:R)=2*(((X1:R)*(Z2:R)+(X2:R)*(Z1:R)) *
   ((X1:R)*(X2:R)+(e1:R)*(e2:R)*(Z1:R)*(Z2:R)) -
   2*((e1:R)+(e2:R))*(X1:R)*(X2:R)*(Z1:R)*(Z2:R)):=by
  dsimp [W1];push_cast;rfl
 rw [g88,abs_mul,Qb (by norm_num:(0:R) ≤ 2)]
 have ht1:|(X1:R)*(Z2:R)+(X2:R)*(Z1:R)| ≤ 2*H1*H2:=by
  calc
   _ ≤ |(X1:R)| * |(Z2:R)|+|(X2:R)| * |(Z1:R)|:=by
     simpa [abs_mul] using Qy ((X1:R)*(Z2:R)) ((X2:R)*(Z1:R))
   _ ≤ H1*H2+H2*H1:=by gcongr
   _ = 2*H1*H2:=by ring
 have ht2:|(X1:R)*(X2:R)+(e1:R)*(e2:R)*(Z1:R)*(Z2:R)| ≤ 2*M^2*H1*H2:=by
  calc
   _ ≤ |(X1:R)| * |(X2:R)|+|(e1:R)| * |(e2:R)| * |(Z1:R)| * |(Z2:R)|:=by
     simpa [abs_mul] using Qy ((X1:R)*(X2:R)) ((e1:R)*(e2:R)*(Z1:R)*(Z2:R))
   _ ≤ H1*H2+M*M*H1*H2:=by gcongr
   _ = (1+M^2)*(H1*H2):=by ring
   _ ≤ (2*M^2)*(H1*H2):=mlr (by linarith) a16
   _ = 2*M^2*H1*H2:=by ring
 have ht3:|2*((e1:R)+(e2:R))*(X1:R)*(X2:R)*(Z1:R)*(Z2:R)| ≤ 4*M*H1^2*H2^2:=by
  have ha:|(e1:R)+(e2:R)| ≤ 2*M:=(Qy _ _).trans (by linarith [v5,v4])
  simp only [abs_mul,Qb (by norm_num:(0:R) ≤ 2)]
  calc
   _ ≤ 2*(2*M)*H1*H2*H1*H2:=by gcongr
   _ = 4*M*H1^2*H2^2:=by ring
 have or:|((X1:R)*(Z2:R)+(X2:R)*(Z1:R)) *
    ((X1:R)*(X2:R)+(e1:R)*(e2:R)*(Z1:R)*(Z2:R)) -
    2*((e1:R)+(e2:R))*(X1:R)*(X2:R)*(Z1:R)*(Z2:R)| ≤
   (2*H1*H2)*(2*M^2*H1*H2)+4*M*H1^2*H2^2:=by
  refine (QR _ _).trans (Qu ?_ ht3)
  rw [abs_mul];exact Qt ht1 ht2 (Qg _) (by positivity)
 have i58:M ≤ M^2:=by nlinarith [ik]
 calc
  _ ≤ 2*((2*H1*H2)*(2*M^2*H1*H2)+4*M*H1^2*H2^2) :=
    mll or (by norm_num)
  _ = (8*M^2+8*M)*(H1^2*H2^2):=by ring
  _ ≤ (16*M^2)*(H1^2*H2^2):=mlr (by linarith) sn
  _ = 16*M^2*H1^2*H2^2:=by ring
 have h1:|(X1:R)*(X2:R)-(e1:R)*(e2:R)*(Z1:R)*(Z2:R)| ≤ 2*M^2*H1*H2:=by
  calc
   _ ≤ |(X1:R)| * |(X2:R)|+|(e1:R)| * |(e2:R)| * |(Z1:R)| * |(Z2:R)|:=by
     simpa [abs_mul] using QR ((X1:R)*(X2:R)) ((e1:R)*(e2:R)*(Z1:R)*(Z2:R))
   _ ≤ H1*H2+M*M*H1*H2:=by gcongr
   _ = (1+M^2)*(H1*H2):=by ring
   _ ≤ (2*M^2)*(H1*H2):=mlr (by linarith) a16
   _ = 2*M^2*H1*H2:=by ring
 have g87:(W2:R)=((X1:R)*(X2:R)-(e1:R)*(e2:R)*(Z1:R)*(Z2:R))^2:=by
  dsimp [W2];push_cast;rfl
 rw [g87,abs_pow]
 calc
  _ ≤ (2*M^2*H1*H2)^2:=pow_le_pow_left₀ (Qg _) h1 2
  _ = 4*M^4*H1^2*H2^2:=by ring
lemma L10 {e1 e2:Z}
  (a4:e1≠0) (a5:e2≠0) (a3:e1≠e2)
  (P Q:(RatPoint e1 e2)) :
  let M:R:=max 2 (max (e1.natAbs:R) (e2.natAbs:R))
  L173 (P+Q)+L173 (P-Q) ≤ 2*L173 P+2*L173 Q+16*log M+20:=by
 intro M
 have ik:(2:R) ≤ M:=maxLeft
 have i0:(0:R) < M:=by linarith
 have b73:(0:R) ≤ log M:=Qr (by linarith)
 have v5:|(e1:R)| ≤ M:=by
  rw [L41];exact maxLeft.trans maxRight
 have v4:|(e2:R)| ≤ M:=by
  rw [L41];exact maxRight.trans maxRight
 have b4:(e1:ℚ)≠0:=icnz a4
 have c8:(e2:ℚ)≠0:=icnz a5
 have b7:(e1:ℚ)≠(e2:ℚ):=fun h=>a3 (Qo h)
 cases P with
 | zero =>
  change L173 ((0:(RatPoint e1 e2))+Q) +
    L173 ((0:(RatPoint e1 e2))-Q) ≤
   2*L173 (0:(RatPoint e1 e2))+2*L173 Q+16*log M+20
  rw [zero_add,zero_sub,L161,show L173 (0:(RatPoint e1 e2))=0 from rfl]
  linarith [L125 Q]
 | some x1 y1 hP =>
  cases Q with
  | zero =>
   change L173 (.some x1 y1 hP+(0:(RatPoint e1 e2))) +
     L173 (.some x1 y1 hP-(0:(RatPoint e1 e2))) ≤
    2*L173 (.some x1 y1 hP)+2*L173 (0:(RatPoint e1 e2))+16*log M+20
   rw [add_zero,sub_zero,show L173 (0:(RatPoint e1 e2))=0 from rfl]
   linarith [L125 (.some x1 y1 hP)]
  | some x2 y2 hQ =>
   by_cases hx:x1=x2
   ·
    have hy:=Y_eq_of_X_eq hP.1 hQ.1 hx
    have hPQ:Point.some x1 y1 hP=.some x2 y2 hQ ∨
      Point.some x1 y1 hP=-(.some x2 y2 hQ):=by
     rcases hy with hy | hy
     · left;exact (Point.some.injEq ..).mpr ⟨hx,hy⟩
     ·
      right;rw [Point.neg_some]
      exact (Point.some.injEq ..).mpr ⟨hx,hy⟩
    rcases hPQ with b3 | b3
    ·
     rw [← b3,sub_self,show L173 (0:(RatPoint e1 e2))=0 from rfl,add_zero]
     have hd:=(ZR.mp (L4 a4 a5 a3 (.some x1 y1 hP))).2
     linarith
    ·
     rw [b3,neg_add_cancel,sub_eq_add_neg,← Z8,L161,
       show L173 (0:(RatPoint e1 e2))=0 from rfl,zero_add,L161]
     have hd:=(ZR.mp (L4 a4 a5 a3 (.some x2 y2 hQ))).2
     linarith
   have ra:¬ (x1=x2∧y1=(ratCurve e1 e2).negY x2 y2):=fun h=>hx h.1
   have g31:¬ (x1=x2∧y1=(ratCurve e1 e2).negY x2 ((ratCurve e1 e2).negY x2 y2)) :=
    λ h↦ hx h.1
   rw [sub_eq_add_neg,Point.neg_some,
     QF ra,
     QF g31]
   simp only [L173]
   set x_p:=(ratCurve e1 e2).addX x1 x2 ((ratCurve e1 e2).slope x1 x2 y1 y2)
   set x_m:=(ratCurve e1 e2).addX x1 x2
    ((ratCurve e1 e2).slope x1 x2 y1 ((ratCurve e1 e2).negY x2 y2))
   have gd:=(L39 b4 c8 b7 x1 y1).mp hP
   have gc:=(L39 b4 c8 b7 x2 y2).mp hQ
   have i8:x1-x2≠0:=snz hx
   have ao:x_p+x_m =
     (2*((x1+x2)*(x1*x2+(e1:ℚ)*(e2:ℚ)) -
      2*((e1:ℚ)+(e2:ℚ))*x1*x2))/(x1-x2)^2:=by
    dsimp [x_p,x_m]
    rw [slope_of_X_ne hx,slope_of_X_ne hx]
    simp only [L179,zero_mul,add_zero,sub_zero]
    field_simp [i8]
    linear_combination 2*gd+2*gc
   have a54:x_p*x_m =
     (x1*x2-(e1:ℚ)*(e2:ℚ))^2/(x1-x2)^2:=by
    dsimp [x_p,x_m]
    rw [slope_of_X_ne hx,slope_of_X_ne hx]
    simp only [L179,zero_mul,add_zero,sub_zero]
    field_simp [i8]
    have h1:((y1-y2)^2+(x1-x2)^2*((e1:ℚ)+(e2:ℚ)-x1-x2)) *
      ((y1+y2)^2+(x1-x2)^2*((e1:ℚ)+(e2:ℚ)-x1-x2)) =
      ((y1^2+y2^2)+(x1-x2)^2*((e1:ℚ)+(e2:ℚ)-x1-x2))^2 -
      4*y1^2*y2^2:=by ring
    have b47:((y1-y2)^2+(x1-x2)^2*((e1:ℚ)+(e2:ℚ)-x1-x2)) *
      ((y1+y2)^2+(x1-x2)^2*((e1:ℚ)+(e2:ℚ)-x1-x2)) =
      (x1*x2-(e1:ℚ)*(e2:ℚ))^2*(x1-x2)^2:=by
     rw [h1,gd,gc];ring
    linear_combination b47
   set X1:Z:=x1.num;set Z1:Z:=(x1.den:Z)
   set X2:Z:=x2.num;set Z2:Z:=(x2.den:Z)
   set A:Z:=x_p.num;set B:Z:=(x_p.den:Z)
   set C:Z:=x_m.num;set D:Z:=(x_m.den:Z)
   have j37:(Z1:ℚ)≠0:=by dsimp [Z1];push_cast;exact ncnz x1.den_pos.ne'
   have j36:(Z2:ℚ)≠0:=by dsimp [Z2];push_cast;exact ncnz x2.den_pos.ne'
   have j7:(B:ℚ)≠0:=by dsimp [B];push_cast;exact ncnz x_p.den_pos.ne'
   have hD0:(D:ℚ)≠0:=by dsimp [D];push_cast;exact ncnz x_m.den_pos.ne'
   let W0:Z:=(X1*Z2-X2*Z1)^2
   let W1:Z:=2*((X1*Z2+X2*Z1)*(X1*X2+e1*e2*Z1*Z2) -
     2*(e1+e2)*X1*X2*Z1*Z2)
   let W2:Z:=(X1*X2-e1*e2*Z1*Z2)^2
   have nr:W0≠0:=by
    intro h
    have h0:X1*Z2-X2*Z1=0:=QD.mp h
    apply hx
    rw [← Qm x1,← Qm x2]
    have h0q:(x1.num:ℚ)*(x2.den:ℚ)-(x2.num:ℚ)*(x1.den:ℚ)=0:=by
     dsimp [X1,Z1,X2,Z2] at h0;exact_mod_cast h0
    have n9:(x1.den:ℚ)≠0:=ncnz x1.den_pos.ne'
    have s2:(x2.den:ℚ)≠0:=ncnz x2.den_pos.ne'
    field_simp [n9,s2]
    linarith
   have sd:((x1.num:ℚ)*(x2.den:ℚ)-(x2.num:ℚ)*(x1.den:ℚ))≠0:=by
    intro h
    have hz:X1*Z2-X2*Z1=0:=by dsimp [X1,Z1,X2,Z2];exact_mod_cast h
    exact nr (by dsimp [W0];rw [hz];ring)
   have ub:(A*D+B*C:Z)*W0=(B*D:Z)*W1:=by
    have hq:((A:ℚ)/B+(C:ℚ)/D)=(W1:ℚ)/(W0:ℚ):=by
     have hAB:(A:ℚ)/B=x_p:=by dsimp [A,B];push_cast;exact Qm x_p
     have hCD:(C:ℚ)/D=x_m:=by dsimp [C,D];push_cast;exact Qm x_m
     rw [hAB,hCD,ao,← Qm x1,← Qm x2]
     dsimp [W0,W1,X1,Z1,X2,Z2]
     have n9:(x1.den:ℚ)≠0:=ncnz x1.den_pos.ne'
     have s2:(x2.den:ℚ)≠0:=ncnz x2.den_pos.ne'
     push_cast;field_simp [n9,s2,sd]
    have a99:(W0:ℚ)≠0:=icnz nr
    have yx:((A:ℚ)*D+B*C)*W0=B*D*W1:=by
     field_simp [j7,hD0,a99] at hq;linarith
    exact_mod_cast yx
   have ua:(A*C:Z)*W0=(B*D:Z)*W2:=by
    have hq:((A:ℚ)/B*((C:ℚ)/D))=(W2:ℚ)/(W0:ℚ):=by
     have hAB:(A:ℚ)/B=x_p:=by dsimp [A,B];push_cast;exact Qm x_p
     have hCD:(C:ℚ)/D=x_m:=by dsimp [C,D];push_cast;exact Qm x_m
     rw [hAB,hCD,a54,← Qm x1,← Qm x2]
     dsimp [W0,W2,X1,Z1,X2,Z2]
     have n9:(x1.den:ℚ)≠0:=ncnz x1.den_pos.ne'
     have s2:(x2.den:ℚ)≠0:=ncnz x2.den_pos.ne'
     push_cast;field_simp [n9,s2,sd]
    have a99:(W0:ℚ)≠0:=icnz nr
    have yx:(A:ℚ)*C*W0=B*D*W2:=by
     field_simp [j7,hD0,a99] at hq;linarith
    exact_mod_cast yx
   have xa:∀ p:ℕ,p.Prime →
     ¬ (p∣(A*C).natAbs∧p∣(A*D+B*C).natAbs∧p∣(B*D).natAbs):=by
    intro p hp ⟨hAC,b81,hBD⟩
    have c56:p∣B.natAbs∨p∣D.natAbs:=hp.dvd_mul.mp (by simpa [natAbs_mul] using hBD)
    rcases c56 with hB | hD
    ·
     have hAn:¬ p∣A.natAbs:=fun hA=>by
      have:=Zl hA hB
      have dt:Nat.gcd A.natAbs B.natAbs=1:=by simpa [A,B] using x_p.reduced
      rw [dt] at this;exact hp.not_dvd_one this
     have hC:p∣C.natAbs:=(hp.dvd_mul.mp (by simpa [natAbs_mul] using hAC)).resolve_left hAn
     have hAD:(p:Z)∣A*D:=by
      have h1:(p:Z)∣A*D+B*C:=indm b81
      have h2:(p:Z)∣B*C:=dvd_mul_l (indm hB) _
      exact (dvd_add_left h2).mp h1
     have sv:p∣D.natAbs:=(hp.dvd_mul.mp (by simpa [natAbs_mul] using indp hAD)).resolve_left hAn
     have:=Zl hC sv
     have dt:Nat.gcd C.natAbs D.natAbs=1:=by simpa [C,D] using x_m.reduced
     rw [dt] at this;exact hp.not_dvd_one this
    have hCn:¬ p∣C.natAbs:=fun hC=>by
     have:=Zl hC hD
     have dt:Nat.gcd C.natAbs D.natAbs=1:=by simpa [C,D] using x_m.reduced
     rw [dt] at this;exact hp.not_dvd_one this
    have hA:p∣A.natAbs:=(hp.dvd_mul.mp (by simpa [natAbs_mul] using hAC)).resolve_right hCn
    have hBC:(p:Z)∣B*C:=by
     have h1:(p:Z)∣A*D+B*C:=indm b81
     have h2:(p:Z)∣A*D:=dvd_mul_r (indm hD) _
     exact (dvd_add_right h2).mp h1
    have hB':p∣B.natAbs:=(hp.dvd_mul.mp (by simpa [natAbs_mul] using indp hBC)).resolve_right hCn
    have:=Zl hA hB'
    have dt:Nat.gcd A.natAbs B.natAbs=1:=by simpa [A,B] using x_p.reduced
    rw [dt] at this;exact hp.not_dvd_one this
   have xs:(B*D).natAbs∣W0.natAbs:=by
    have xt:(B*D).natAbs≠0 :=
     inaz (mnz (natCast_ne_zero.mpr x_p.den_pos.ne')
      (natCast_ne_zero.mpr x_m.den_pos.ne'))
    have se:W0.natAbs≠0:=inaz nr
    rw [← Nat.factorization_le_iff_dvd xt se]
    intro p
    by_cases hp:p.Prime
    ·
     have:Fact p.Prime:=⟨hp⟩
     by_contra d4
     push Not at d4
     have f26:p∣(B*D).natAbs:=by
      have:0 < (B*D).natAbs.factorization p:=by omega
      exact hp.dvd_iff_one_le_factorization xt |>.mpr this
     have f27:p∣(A*C).natAbs:=by
      have h1:(A*C).natAbs*W0.natAbs=(B*D).natAbs*W2.natAbs:=by
       simpa [natAbs_mul] using congrArg natAbs ua
      by_cases hW2:W2.natAbs=0
      ·
       rw [hW2,mul_zero] at h1
       have:(A*C).natAbs=0:=(Z5.mp h1).resolve_right se
       rw [this];exact QM p
      by_cases b07:(A*C).natAbs=0
      · rw [b07];exact QM p
      have hf:=congrArg (λ n↦ n.factorization p) h1
      rw [ZE b07 se,ZE xt hW2,
        Finsupp.add_apply,Finsupp.add_apply] at hf
      have:0 < (A*C).natAbs.factorization p:=by omega
      exact (hp.dvd_iff_one_le_factorization b07).mpr this
     have c58:p∣(A*D+B*C).natAbs:=by
      have h1:(A*D+B*C).natAbs*W0.natAbs=(B*D).natAbs*W1.natAbs:=by
       simpa [natAbs_mul] using congrArg natAbs ub
      by_cases hW1:W1.natAbs=0
      ·
       rw [hW1,mul_zero] at h1
       have:(A*D+B*C).natAbs=0:=(Z5.mp h1).resolve_right se
       rw [this];exact QM p
      by_cases h0:(A*D+B*C).natAbs=0
      · rw [h0];exact QM p
      have hf:=congrArg (λ n↦ n.factorization p) h1
      rw [ZE h0 se,ZE xt hW1,
        Finsupp.add_apply,Finsupp.add_apply] at hf
      have:0 < (A*D+B*C).natAbs.factorization p:=by omega
      exact (hp.dvd_iff_one_le_factorization h0).mpr this
     exact xa p hp ⟨f27,c58,f26⟩
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
   have a23:|(B:R)*(D:R)| ≤ |(W0:R)|:=by
    have h1:((B*D).natAbs:R) ≤ (W0.natAbs:R) :=
     Nat.cast_le.mpr (le_of_dvd (natAbs_pos.mpr nr) xs)
    rw [← Int.cast_mul,L41,L41];exact h1
   have h54:0 < |(B:R)*(D:R)|:=by
    rw [abs_mul]
    have hBp:0 < |(B:R)|:=QN.mpr (by dsimp [B];push_cast;exact ncnz x_p.den_pos.ne')
    have hDp:0 < |(D:R)|:=QN.mpr (by dsimp [D];push_cast;exact ncnz x_m.den_pos.ne')
    exact Z9 hBp hDp
   have h52:0 < |(W0:R)|:=QN.mpr (icnz nr)
   have e19:|(A:R)*(C:R)| ≤ |(W2:R)|:=by
    have he:|(A:R)*(C:R)| * |(W0:R)| = |(B:R)*(D:R)| * |(W2:R)|:=by
     have:=congrArg (λ z:Z↦ |(z:R)|) ua
     simpa [abs_mul] using this
    nlinarith [Qg (W2:R)]
   have b06:|(A:R)*(D:R)+(B:R)*(C:R)| ≤ |(W1:R)|:=by
    have he:|(A:R)*(D:R)+(B:R)*(C:R)| * |(W0:R)| =
      |(B:R)*(D:R)| * |(W1:R)|:=by
     have:=congrArg (λ z:Z↦ |(z:R)|) ub
     simpa [abs_mul] using this
    nlinarith [Qg (W1:R)]
   set H1:R:=max (X1.natAbs:R) (Z1.natAbs:R)
   set H2:R:=max (X2.natAbs:R) (Z2.natAbs:R)
   have j40:1 ≤ H1:=Qw (by dsimp [Z1];exact_mod_cast x1.den_pos) maxRight
   have j39:1 ≤ H2:=Qw (by dsimp [Z2];exact_mod_cast x2.den_pos) maxRight
   obtain ⟨d80,d79,d78⟩:=L104 (e1:=e1) (e2:=e2) (X1:=X1) (Z1:=Z1) (X2:=X2) (Z2:=Z2)
   have g18:=L23 (A:R) B C D
   have j09:max (max |(A:R)*C| |(B:R)*D|) |(A:R)*D+B*C| ≤
     16*M^4*H1^2*H2^2:=by
    have d95:M^2 ≤ M^4:=pow_le_pow_right₀ (by linarith) (by decide:2 ≤ 4)
    have j38:(1:R) ≤ M^4:=one_le_pow₀ (by linarith)
    have sn:0 ≤ H1^2*H2^2:=by positivity
    have f10:0 ≤ M^4:=by positivity
    apply max_le
    ·
     apply max_le
     · exact e19.trans (d78.trans (by nlinarith [Q6 f10 sn]))
     exact a23.trans (d80.trans (by
      calc
       4*H1^2*H2^2=4*(H1^2*H2^2):=by ring
       _ ≤ (16*M^4)*(H1^2*H2^2):=mlr (by linarith) sn
       _ = 16*M^4*H1^2*H2^2:=by ring))
    exact b06.trans (d79.trans (by
     calc
      16*M^2*H1^2*H2^2=(16*M^2)*(H1^2*H2^2):=by ring
      _ ≤ (16*M^4)*(H1^2*H2^2):=mlr (by linarith) sn
      _ = 16*M^4*H1^2*H2^2:=by ring))
   have c18:max (A.natAbs:R) (B.natAbs:R)*max (C.natAbs:R) (D.natAbs:R) ≤
     32*M^4*H1^2*H2^2:=by
    have hAB:max |(A:R)| |(B:R)| = max (A.natAbs:R) (B.natAbs:R):=by
     simp only [L41]
    have hCD:max |(C:R)| |(D:R)| = max (C.natAbs:R) (D.natAbs:R):=by
     simp only [L41]
    rw [hAB,hCD] at g18
    linarith
   have vb:0 < max (A.natAbs:R) (B.natAbs:R) :=
    Qi (by dsimp [B];exact_mod_cast x_p.den_pos) maxRight
   have vc:0 < max (C.natAbs:R) (D.natAbs:R) :=
    lt_of_lt_of_le (by dsimp [D];exact_mod_cast x_m.den_pos) maxRight
   have fo:=Qv (Z9 vb vc) c18
   rw [QY vb.ne' vc.ne',
     QY (mnz (mnz (by norm_num) (pnz 4 i0.ne')) (pnz 2 (by linarith))) (pnz 2 (by linarith)),
     QY (mnz (by norm_num) (pnz 4 i0.ne')) (pnz 2 (by linarith)),
     QY (by norm_num) (pnz 4 i0.ne'),
     log_pow,log_pow,log_pow] at fo
   push_cast at fo
   have i15:log 32 < 4:=by
    have:(32:R) < exp 4:=by
     have he:(2.718281828:R) < exp 1:=by have:=Xy;linarith
     have h4:(2.718281828:R)^4 < exp 4:=by
      rw [show (4:R)=((4:ℕ):R)*1 by norm_num,exp_nat_mul]
      exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
     norm_num at h4;linarith
    exact (Xd (by norm_num)).mpr this
   have hnp:L175 x_p=log (max (A.natAbs:R) (B.natAbs:R)):=by simp [L175,A,B]
   have hnm:L175 x_m=log (max (C.natAbs:R) (D.natAbs:R)):=by simp [L175,C,D]
   have hn1:L175 x1=log H1:=by simp [L175,H1,X1,Z1]
   have hn2:L175 x2=log H2:=by simp [L175,H2,X2,Z2]
   rw [hnp,hnm,hn1,hn2]
   linarith
lemma L73 {e1 e2:Z} (a4:e1≠0) (a5:e2≠0) (a3:e1≠e2)
  (P Q:(RatPoint e1 e2)) :
  canH (P+Q)+canH (P-Q)=2*canH P+2*canH Q:=by
 have e6:∀ U V:(RatPoint e1 e2),
   canH (U+V)+canH (U-V) ≤ 2*canH U+2*canH V:=by
  intro U V
  set M:R:=max 2 (max (e1.natAbs:R) (e2.natAbs:R))
  set C:R:=16*log M+20
  have hL:=(L134 a4 a5 a3 (U+V)).add (L134 a4 a5 a3 (U-V))
  have hR:=((L134 a4 a5 a3 U).const_mul 2).add
   (((L134 a4 a5 a3 V).const_mul 2).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:(0:R) ≤ 1/4) (by norm_num)).const_mul (C/2)))
  have f06:2*canH U+(2*canH V+C/2*0)=2*canH U+2*canH V:=by ring
  rw [f06] at hR
  refine le_of_tendsto_of_tendsto hL hR (QK λ n↦ ?_)
  have hb:=L10 a4 a5 a3 ((2^n)•U) ((2^n)•V)
  rw [← nsmul_add,← nsmul_sub] at hb
  have h4:(4:R)^(-(n:Z))=(1/4:R)^n:=by
   rw [zpow_neg,zpow_natCast,one_div,Xb]
  dsimp only
  rw [h4]
  have b6:(0:R) ≤ (1/2:R)*(1/4:R)^n:=by positivity
  nlinarith [mll hb b6]
 have h1:=e6 P Q
 have h2:=e6 (P+Q) (P-Q)
 have d6:(P+Q)+(P-Q)=P+P:=by abel
 have d9:(P+Q)-(P-Q)=Q+Q:=by abel
 rw [d6,d9,L147 a4 a5 a3 P,L147 a4 a5 a3 Q] at h2
 linarith
def L171 {R:Type*} [CommRing R] (e1 e2:R) (p:R × R):R × R :=
 (dupF e1 e2 p.1 p.2,dupG e1 e2 p.1 p.2)
def L168 {R:Type*} [CommRing R] (e1 e2:R) (n:ℕ) (p:R × R):R × R :=
 (L171 e1 e2)^[n] p
def L163 {R:Type*} [CommRing R] (e1 e2:R):R :=
 16*e1^2*e2^2*(e1-e2)^2
lemma L130 {R:Type*} [CommRing R] (e1 e2:R) (p:R × R) :
  L168 e1 e2 0 p=p:=rfl
lemma L129 {R:Type*} [CommRing R] (e1 e2:R) (n:ℕ) (p:R × R) :
  L168 e1 e2 (n+1) p=L171 e1 e2 (L168 e1 e2 n p) :=
 Function.iterate_succ_apply' (L171 e1 e2) n p
lemma L59 {R:Type*} [CommRing R] (e1 e2 c X Z:R) (n:ℕ) :
  L168 e1 e2 n (c*X,c*Z) =
   (c^(4^n)*(L168 e1 e2 n (X,Z)).1,c^(4^n)*(L168 e1 e2 n (X,Z)).2):=by
 induction n with
 | zero=>simp [L168]
 | succ k ih =>
  rw [L129,L129,ih]
  dsimp only [L171,dupF,dupG]
  rw [show c^(4^(k+1))=(c^(4^k))^4 by rw [Zy,pow_mul]]
  exact Prod.ext (by ring) (by ring)
lemma L132 {R:Type*} [CommRing R] (e1 e2:R) (p:R × R) (n:ℕ) :
  L168 e2 e1 n p=L168 e1 e2 n p:=by
 induction n with
 | zero=>rfl
 | succ k ih =>
  rw [L129,L129,ih]
  dsimp only [L171,dupF,dupG]
  exact Prod.ext (by ring) (by ring)
lemma L124 {R:Type*} [CommRing R] (e1 e2 X Z:R) (n:ℕ) :
  L168 (-e1) (e2-e1) n (X-e1*Z,Z) =
   ((L168 e1 e2 n (X,Z)).1-e1*(L168 e1 e2 n (X,Z)).2,
    (L168 e1 e2 n (X,Z)).2):=by
 induction n with
 | zero=>rfl
 | succ k ih =>
  rw [L129,L129,ih]
  dsimp only [L171,dupF,dupG]
  exact Prod.ext (by ring) (by ring)
lemma L51 {R:Type*} [CommRing R] (e1 e2 u X Z:R) (n:ℕ) :
  L168 (u^2*e1) (u^2*e2) n (u^2*X,Z) =
   (u^(2*4^n)*(L168 e1 e2 n (X,Z)).1,
    u^(2*(4^n-1))*(L168 e1 e2 n (X,Z)).2):=by
 induction n with
 | zero=>simp [L168]
 | succ k ih =>
  rw [L129,L129,ih]
  dsimp only [L171,dupF,dupG]
  have h4:1 ≤ 4^k:=Nat.one_le_pow k 4 (by decide)
  have b30:4^(k+1)=4*4^k:=by rw [Zy];ring
  have h7:u^(2*4^k)=u^(2*(4^k-1))*u^2:=by
   rw [← pow_add];congr 1;omega
  have h5:u^(2*4^(k+1))=(u^(2*(4^k-1)))^4*u^8:=by
   rw [← pow_mul,← pow_add];congr 1;omega
  have h6:u^(2*(4^(k+1)-1))=(u^(2*(4^k-1)))^4*u^6:=by
   rw [← pow_mul,← pow_add];congr 1;omega
  rw [h5,h6,h7]
  exact Prod.ext (by ring) (by ring)
lemma L115 {R:Type*} [CommRing R] (e1 e2 X:R) (n:ℕ) :
  L168 e1 e2 n (X,0)=(X^(4^n),0):=by
 induction n with
 | zero=>simp [L168]
 | succ k ih =>
  rw [L129,ih]
  dsimp only [L171,dupF,dupG]
  rw [show X^(4^(k+1))=(X^(4^k))^4 by rw [Zy,pow_mul]]
  exact Prod.ext (by ring) (by ring)
lemma L142 {R S:Type*} [CommRing R] [CommRing S] (f:R →+* S) (e1 e2 X Z:R) (n:ℕ) :
  L168 (f e1) (f e2) n (f X,f Z)=(f (L168 e1 e2 n (X,Z)).1,f (L168 e1 e2 n (X,Z)).2):=by
 induction n with
 | zero=>rfl
 | succ k ih =>
  rw [L129,L129,ih]
  dsimp only [L171,dupF,dupG]
  exact Prod.ext (by simp only [map_pow,map_sub,map_mul])
   (by simp only [map_mul,map_sub,map_ofNat])
lemma L99 {F:Type*} [Field F] [NeZero (2:F)]
  {e1 e2:F} (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  {X Z:F} (t6:X≠0∨Z≠0) :
  (L171 e1 e2 (X,Z)).1≠0∨(L171 e1 e2 (X,Z)).2≠0:=by
 by_contra h
 push Not at h
 rcases h with ⟨hF,hG⟩
 dsimp only [L171] at hF hG
 have h4:(4:F)≠0:=by
  have:(4:F)=2*2:=by norm_num
  rw [this];exact mnz (NeZero.ne 2) (NeZero.ne 2)
 rcases t6 with hX | hZ
 ·
  have hb:=L146 e1 e2 X Z
  dsimp only at hb
  rw [hF,hG,mul_zero,mul_zero,add_zero] at hb
  exact mnz (mnz h4 (pnz 2 (snz a3))) (pnz 7 hX) hb.symm
 have hb:=L139 e1 e2 X Z
 dsimp only at hb
 rw [hF,hG,mul_zero,mul_zero,add_zero] at hb
 exact mnz (mnz (mnz (mnz h4 (pnz 2 h1))
  (pnz 2 h2)) (pnz 2 (snz a3))) (pnz 7 hZ) hb.symm
lemma L106 {F:Type*} [Field F] [NeZero (2:F)]
  {e1 e2:F} (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  {X Z:F} (t6:X≠0∨Z≠0) (n:ℕ) :
  (L168 e1 e2 n (X,Z)).1≠0∨(L168 e1 e2 n (X,Z)).2≠0:=by
 induction n with
 | zero=>exact t6
 | succ k ih=>rw [L129];exact L99 h1 h2 a3 ih
lemma L37 {e1 e2:ℤ} (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  {x y:Q} (hP:(ratCurve e1 e2).Nonsingular x y) (n:ℕ) :
  let P:(RatPoint e1 e2):=.some x y hP
  let X0:ℤ:=x.num
  let Z0:ℤ:=(x.den:ℤ)
  let p:=L168 e1 e2 n (X0,Z0)
  match (2^n)•P with
  | 0=>p.1≠0∧p.2=0
  | .some xn _ _=>p.2≠0∧xn=(p.1:Q)/(p.2:Q):=by
 intro P X0 Z0
 have b4:(e1:Q)≠0:=icnz h1
 have c8:(e2:Q)≠0:=icnz h2
 have b7:(e1:Q)≠(e2:Q):=fun h=>a3 (Qo h)
 have hZ₀:Z0≠0:=natCast_ne_zero.mpr x.den_pos.ne'
 induction n with
 | zero =>
  simp only [pow_zero,one_nsmul,L130]
  refine ⟨hZ₀,?_⟩
  dsimp [X0,Z0];push_cast;exact (Qm x).symm
 | succ k ih =>
  have aw:(2^(k+1))•P=(2^k)•P+(2^k)•P:=by
   rw [ZW,two_mul,add_nsmul]
  rw [aw,L129]
  set pk:=L168 e1 e2 k (X0,Z0)
  cases hQ:(2^k)•P with
  | zero =>
   rw [hQ] at ih
   rcases ih with ⟨mc,f6⟩
   change (match (0:(RatPoint e1 e2))+0 with | _=>_)
   rw [add_zero]
   dsimp only [L171,dupF,dupG]
   rw [f6]
   refine ⟨?_,by ring⟩
   have:(pk.1^2-e1*e2*0^2)^2=pk.1^4:=by ring
   rw [this];exact pnz 4 mc
  | some xk yk hQk =>
   rw [hQ] at ih
   rcases ih with ⟨hZk,hxk⟩
   have nq:(pk.2:Q)≠0:=icnz hZk
   have g63:=(L39 b4 c8 b7 xk yk).mp hQk
   have hGq:((dupG e1 e2 pk.1 pk.2:ℤ):Q)=(pk.2:Q)^4*(4*yk^2):=by
    dsimp [dupG];push_cast;rw [g63,hxk];field_simp [nq]
   by_cases yb:yk=0
   ·
    have a8:xk=xk∧yk=(ratCurve e1 e2).negY xk yk:=by
     rw [L152,yb,neg_zero];exact ⟨rfl,rfl⟩
    rw [Point.add_of_Y_eq a8.1 a8.2]
    have ej:dupG e1 e2 pk.1 pk.2=0:=by
     apply Qo (α:=Q)
     rw [hGq,yb];ring
    have hF0:dupF e1 e2 pk.1 pk.2≠0:=by
     have a63:=L99 b4 c8 b7 (X:=(pk.1:Q)) (Z:=(pk.2:Q)) (Or.inr nq)
     have i5:=L142 (castRingHom Q) e1 e2 pk.1 pk.2 1
     simp only [L129,L130,L171,coe_castRingHom] at i5
     have h07:dupG (e1:Q) (e2:Q) (pk.1:Q) (pk.2:Q)=0:=by
      have:=congrArg Prod.snd i5
      simpa [ej] using this
     have h08:dupF (e1:Q) (e2:Q) (pk.1:Q) (pk.2:Q)≠0 :=
      a63.resolve_right (by simpa [L171] using h07)
     intro hF
     apply h08
     have:=congrArg Prod.fst i5
     simpa [hF] using this
    exact ⟨hF0,ej⟩
   have a8:¬ (xk=xk∧yk=(ratCurve e1 e2).negY xk yk):=by
    rintro ⟨_,h⟩;rw [L152] at h;exact yb (by linear_combination h/2)
   rw [QF a8]
   have ej:dupG e1 e2 pk.1 pk.2≠0:=by
    intro h0
    have:(pk.2:Q)^4*(4*yk^2)=0:=by rw [← hGq,h0,Int.cast_zero]
    exact mnz (pnz 4 nq) (mnz (by norm_num) (pnz 2 yb)) this
   refine ⟨ej,?_⟩
   rw [L136 b4 c8 b7 hQk yb]
   have hFq:((dupF e1 e2 pk.1 pk.2:ℤ):Q)=(pk.2:Q)^4*dupF (e1:Q) (e2:Q) xk 1:=by
    dsimp [dupF];push_cast;rw [hxk];field_simp [nq]
   have h06:((dupG e1 e2 pk.1 pk.2:ℤ):Q)=(pk.2:Q)^4*dupG (e1:Q) (e2:Q) xk 1:=by
    dsimp [dupG];push_cast;rw [hxk];field_simp [nq]
   dsimp only [L171]
   rw [hFq,h06,Wz _ _ (pnz 4 nq)]
lemma L93 {e1 e2 X Z:ℤ} :
  Int.gcd X Z^4∣Int.gcd (dupF e1 e2 X Z) (dupG e1 e2 X Z) ∧
  (Int.gcd (dupF e1 e2 X Z) (dupG e1 e2 X Z):ℤ) ∣
   4*e1^2*e2^2*(e1-e2)^2*(Int.gcd X Z:ℤ)^4:=by
 set g:ℕ:=Int.gcd X Z
 obtain ⟨X',sc⟩:=show (g:ℤ)∣X from Qn X Z
 obtain ⟨Z',ol⟩:=show (g:ℤ)∣Z from Qf X Z
 have hF:dupF e1 e2 X Z=(g:ℤ)^4*dupF e1 e2 X' Z':=by
  rw [sc,ol];dsimp [dupF];ring
 have hG:dupG e1 e2 X Z=(g:ℤ)^4*dupG e1 e2 X' Z':=by
  rw [sc,ol];dsimp [dupG];ring
 have nl:Int.gcd (dupF e1 e2 X Z) (dupG e1 e2 X Z) =
   g^4*Int.gcd (dupF e1 e2 X' Z') (dupG e1 e2 X' Z'):=by
  rw [hF,hG,Int.gcd_mul_left]
  simp [natAbs_pow]
 refine ⟨⟨_,nl⟩,?_⟩
 by_cases hg:g=0
 · rw [hg] at nl;simp [nl,hg]
 have e86:0 < g:=Qk hg
 have j3:Nat.Coprime X'.natAbs Z'.natAbs:=by
  have h1:g=g*Int.gcd X' Z':=by
   have:=Int.gcd_mul_left (g:ℤ) X' Z'
   rw [← sc,← ol] at this
   simpa [g] using this
  exact (Wi e86 (by linarith:g*1=g*Int.gcd X' Z')).symm
 have e92:(Int.gcd (dupF e1 e2 X' Z') (dupG e1 e2 X' Z'):ℤ) ∣
   4*e1^2*e2^2*(e1-e2)^2:=by
  set F':=dupF e1 e2 X' Z'
  set G':=dupG e1 e2 X' Z'
  have h1:=L146 e1 e2 X' Z'
  have h2:=L139 e1 e2 X' Z'
  have zq:(Int.gcd F' G':ℤ)∣F':=Qn F' G'
  have zp:(Int.gcd F' G':ℤ)∣G':=Qf F' G'
  have hX7:(Int.gcd F' G':ℤ)∣4*e1^2*e2^2*(e1-e2)^2*X'^7:=by
   have n9:(Int.gcd F' G':ℤ)∣4*(e1-e2)^2*X'^7:=by
    rw [← h1];exact QH (dvd_mul_r zq _) (dvd_mul_r zp _)
   have:4*e1^2*e2^2*(e1-e2)^2*X'^7 =
     e1^2*e2^2*(4*(e1-e2)^2*X'^7):=by ring
   rw [this];exact dvd_mul_r n9 _
  have hZ7:(Int.gcd F' G':ℤ)∣4*e1^2*e2^2*(e1-e2)^2*Z'^7:=by
   rw [← h2];exact QH (dvd_mul_r zq _) (dvd_mul_r zp _)
  have xb:Nat.Coprime (X'.natAbs^7) (Z'.natAbs^7):=j3.pow 7 7
  have a89:Int.gcd F' G'∣(4*e1^2*e2^2*(e1-e2)^2).natAbs*X'.natAbs^7:=by
   simpa [natAbs_mul,natAbs_pow] using indp hX7
  have a88:Int.gcd F' G'∣(4*e1^2*e2^2*(e1-e2)^2).natAbs*Z'.natAbs^7:=by
   simpa [natAbs_mul,natAbs_pow] using indp hZ7
  have zn:=Zl a89 a88
  rw [W5,xb.gcd_eq_one,mul_one] at zn
  exact indm zn
 rw [nl];push_cast
 rw [QX ((g:ℤ)^4)]
 exact mul_dvd_mul_right e92 _
noncomputable def wInf (p:R × R):R :=
 log (max |p.1| |p.2|)
noncomputable def L170 (e1 e2 X Z:R):R :=
 (1/2:R)*limUnder atTop (λ n:ℕ↦ (4:R)^(-(n:ℤ))*wInf (L168 e1 e2 n (X,Z))) -
  (1/2:R)*log |Z| - (1/12:R)*log |L163 e1 e2|
noncomputable def L174 {e1 e2:Z}:(RatPoint e1 e2)→R
 | 0=>0
 | .some x _ _=>L170 (e1:R) (e2:R) (x:R) 1
lemma lamInf_neg {e1 e2:Z} (P:(RatPoint e1 e2)) :
  L174 (-P)=L174 P:=by
 cases P with
 | zero=>rfl
 | some x y h =>
  change L174 (.some x ((ratCurve e1 e2).negY x y) _)=_
  rfl
lemma L44 {e1 e2 X Z:R} (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  (mb:|Z| ≤ |X|) :
  let M:R:=max 2 (max |e1| |e2|)
  let m:R:=min 1 (min |e1| (min |e2| |e1-e2|))
  let H:R:=max |X| |Z|
  let FG:R:=max |dupF e1 e2 X Z| |dupG e1 e2 X Z|
  m^6*H^7 ≤ 100*M^6*H^3*FG:=by
 intro M m H FG
 have ik:2 ≤ M:=maxLeft
 have i0:0 < M:=by linarith
 have fm:0 < m:=ZP Zp (ZP (QN.mpr h1) (ZP (QN.mpr h2) (QN.mpr (snz a3))))
 have m3:m ≤ 1:=minLeft
 have e30:m ≤ |e1-e2|:=minRight.trans (minRight.trans minRight)
 have v5:|e1| ≤ M:=maxLeft.trans maxRight
 have v4:|e2| ≤ M:=maxRight.trans maxRight
 have x9:0 ≤ H:=Qw (Qg _) maxLeft
 have js:|X| ≤ H:=maxLeft
 have rz:|Z| ≤ H:=maxRight
 set a:=e1+e2;set b:=e1*e2
 have haM:|a| ≤ 2*M:=(Qy _ _).trans (by linarith)
 have hbM:|b| ≤ M^2:=by rw [abs_mul];exact (Qt v5 v4 (Qg _) i0.le).trans (by rw [sq])
 have xg:|a^2-4*b| ≤ 8*M^2:=by
  calc
   _ ≤ |a^2|+|4*b|:=QR _ _
   _ = |a|^2+4 * |b|:=by rw [abs_pow,abs_mul,Qb (by norm_num:(0:R) ≤ 4)]
   _ ≤ (2*M)^2+4*M^2:=by gcongr
   _ = 8*M^2:=by ring
 have w0:(1:R) ≤ M:=by linarith
 have b02:M^2 ≤ M^6:=pow_le_pow_right₀ w0 (by decide:2 ≤ 6)
 have b01:M^3 ≤ M^6:=pow_le_pow_right₀ w0 (by decide:3 ≤ 6)
 have g99:M^4 ≤ M^6:=pow_le_pow_right₀ w0 (by decide:4 ≤ 6)
 have g98:M^5 ≤ M^6:=pow_le_pow_right₀ w0 (by decide:5 ≤ 6)
 have hHX:H = |X|:=Zu mb
 have pc:=L146 e1 e2 X Z
 have j29:m^6 ≤ |e1-e2|^2 :=
  (pow_le_pow_of_le_one fm.le m3 (by decide:2 ≤ 6)).trans (pow_le_pow_left₀ fm.le e30 2)
 have be:4*m^6 * |X|^7 ≤ |4*(e1-e2)^2*X^7|:=by
  simp only [abs_mul,abs_pow,Qb (by norm_num:(0:R) ≤ 4)];gcongr
 rw [← pc] at be
 have sz:|-12*b^2*Z^2*X+8*a*b*Z*X^2+4*(a^2-4*b)*X^3| ≤ 60*M^6*H^3:=by
  have k5:12*M^4+16*M^3+32*M^2 ≤ 60*M^6:=by linarith
  calc
   _ ≤ |-12*b^2*Z^2*X+8*a*b*Z*X^2|+|4*(a^2-4*b)*X^3|:=Qy _ _
   _ ≤ |-12*b^2*Z^2*X|+|8*a*b*Z*X^2|+|4*(a^2-4*b)*X^3|:=Qu (Qy _ _) le_rfl
   _ = 12 * |b|^2 * |Z|^2 * |X|+8 * |a| * |b| * |Z| * |X|^2+4 * |a^2-4*b| * |X|^3:=by
     simp only [abs_mul,abs_pow,abs_neg,Qb (by norm_num:(0:R) ≤ 12),
      Qb (by norm_num:(0:R) ≤ 8),Qb (by norm_num:(0:R) ≤ 4)]
   _ ≤ 12*(M^2)^2*H^2*H+8*(2*M)*M^2*H*H^2+4*(8*M^2)*H^3:=by gcongr
   _ = (12*M^4+16*M^3+32*M^2)*H^3:=by ring
   _ ≤ (60*M^6)*H^3:=mlr k5 (QA x9 3)
 have sw:|3*b^3*Z^3+a*b^2*Z^2*X-5*b^2*Z*X^2-2*a*b*X^3| ≤ 14*M^6*H^3:=by
  have k5:3*M^6+2*M^5+5*M^4+4*M^3 ≤ 14*M^6:=by linarith
  calc
   _ ≤ |3*b^3*Z^3+a*b^2*Z^2*X-5*b^2*Z*X^2|+|2*a*b*X^3|:=QR _ _
   _ ≤ |3*b^3*Z^3+a*b^2*Z^2*X|+|5*b^2*Z*X^2|+|2*a*b*X^3|:=Qu (QR _ _) le_rfl
   _ ≤ |3*b^3*Z^3|+|a*b^2*Z^2*X|+|5*b^2*Z*X^2|+|2*a*b*X^3| :=
     Qu (Qu (Qy _ _) le_rfl) le_rfl
   _ = 3 * |b|^3 * |Z|^3+|a| * |b|^2 * |Z|^2 * |X|+5 * |b|^2 * |Z| * |X|^2+2 * |a| * |b| * |X|^3:=by
     simp only [abs_mul,abs_pow,Qb (by norm_num:(0:R) ≤ 3),
      Qb (by norm_num:(0:R) ≤ 5),Qb (by norm_num:(0:R) ≤ 2)]
   _ ≤ 3*(M^2)^3*H^3+(2*M)*(M^2)^2*H^2*H+5*(M^2)^2*H*H^2+2*(2*M)*M^2*H^3:=by gcongr
   _ = (3*M^6+2*M^5+5*M^4+4*M^3)*H^3:=by ring
   _ ≤ (14*M^6)*H^3:=mlr k5 (QA x9 3)
 have ms:|(-12*b^2*Z^2*X+8*a*b*Z*X^2+4*(a^2-4*b)*X^3)*dupF e1 e2 X Z +
   (3*b^3*Z^3+a*b^2*Z^2*X-5*b^2*Z*X^2-2*a*b*X^3)*dupG e1 e2 X Z| ≤
   (60*M^6*H^3)*FG+(14*M^6*H^3)*FG:=by
  refine (Qy _ _).trans (Qu ?_ ?_)
  · rw [abs_mul];exact Qt sz maxLeft (Qg _) (by positivity)
  · rw [abs_mul];exact Qt sw maxRight (Qg _) (by positivity)
 rw [← hHX] at be
 have xr:0 ≤ FG:=Qw (Qg _) maxLeft
 have b32:0 ≤ m^6*H^7:=by positivity
 have b31:0 ≤ M^6*H^3*FG:=by positivity
 linarith
lemma L45 {e1 e2 X Z:R} (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  (t6:|X| ≤ |Z|) :
  let M:R:=max 2 (max |e1| |e2|)
  let m:R:=min 1 (min |e1| (min |e2| |e1-e2|))
  let H:R:=max |X| |Z|
  let FG:R:=max |dupF e1 e2 X Z| |dupG e1 e2 X Z|
  m^6*H^7 ≤ 100*M^6*H^3*FG:=by
 intro M m H FG
 have ik:2 ≤ M:=maxLeft
 have i0:0 < M:=by linarith
 have fm:0 < m:=ZP Zp (ZP (QN.mpr h1) (ZP (QN.mpr h2) (QN.mpr (snz a3))))
 have j33:m ≤ |e1|:=minRight.trans minLeft
 have j32:m ≤ |e2|:=minRight.trans (minRight.trans minLeft)
 have e30:m ≤ |e1-e2|:=minRight.trans (minRight.trans minRight)
 have v5:|e1| ≤ M:=maxLeft.trans maxRight
 have v4:|e2| ≤ M:=maxRight.trans maxRight
 have x9:0 ≤ H:=Qw (Qg _) maxLeft
 have js:|X| ≤ H:=maxLeft
 have rz:|Z| ≤ H:=maxRight
 set a:=e1+e2;set b:=e1*e2
 have haM:|a| ≤ 2*M:=(Qy _ _).trans (by linarith)
 have hbM:|b| ≤ M^2:=by rw [abs_mul];exact (Qt v5 v4 (Qg _) i0.le).trans (by rw [sq])
 have xg:|a^2-4*b| ≤ 8*M^2:=by
  calc
   _ ≤ |a^2|+|4*b|:=QR _ _
   _ = |a|^2+4 * |b|:=by rw [abs_pow,abs_mul,Qb (by norm_num:(0:R) ≤ 4)]
   _ ≤ (2*M)^2+4*M^2:=by gcongr
   _ = 8*M^2:=by ring
 have w0:(1:R) ≤ M:=by linarith
 have h04:(1:R) ≤ M^6:=one_le_pow₀ w0
 have d96:M ≤ M^6:=by simpa using pow_le_pow_right₀ w0 (by decide:1 ≤ 6)
 have b02:M^2 ≤ M^6:=pow_le_pow_right₀ w0 (by decide:2 ≤ 6)
 have b01:M^3 ≤ M^6:=pow_le_pow_right₀ w0 (by decide:3 ≤ 6)
 have hHZ:H = |Z|:=Zq t6
 have pb:=L139 e1 e2 X Z
 have be:4*m^6 * |Z|^7 ≤ |4*e1^2*e2^2*(e1-e2)^2*Z^7|:=by
  simp only [abs_mul,abs_pow,Qb (by norm_num:(0:R) ≤ 4)]
  have p8:m^6 ≤ |e1|^2 * |e2|^2 * |e1-e2|^2:=by
   have:m^6=m^2*m^2*m^2:=by ring
   rw [this];gcongr
  calc
   4*m^6 * |Z|^7 ≤ 4*(|e1|^2 * |e2|^2 * |e1-e2|^2) * |Z|^7:=by gcongr
   _ = 4 * |e1|^2 * |e2|^2 * |e1-e2|^2 * |Z|^7:=by ring
 rw [← pb] at be
 have sy:|-12*X^2*Z+8*a*X*Z^2+4*(a^2-4*b)*Z^3| ≤ 60*M^6*H^3:=by
  have k5:12+16*M+32*M^2 ≤ 60*M^6:=by linarith
  calc
   _ ≤ |-12*X^2*Z+8*a*X*Z^2|+|4*(a^2-4*b)*Z^3|:=Qy _ _
   _ ≤ |-12*X^2*Z|+|8*a*X*Z^2|+|4*(a^2-4*b)*Z^3|:=Qu (Qy _ _) le_rfl
   _ = 12 * |X|^2 * |Z|+8 * |a| * |X| * |Z|^2+4 * |a^2-4*b| * |Z|^3:=by
     simp only [abs_mul,abs_pow,abs_neg,Qb (by norm_num:(0:R) ≤ 12),
      Qb (by norm_num:(0:R) ≤ 8),Qb (by norm_num:(0:R) ≤ 4)]
   _ ≤ 12*H^2*H+8*(2*M)*H*H^2+4*(8*M^2)*H^3:=by gcongr
   _ = (12+16*M+32*M^2)*H^3:=by ring
   _ ≤ (60*M^6)*H^3:=mlr k5 (QA x9 3)
 have mf:|3*X^3+a*X^2*Z-5*b*X*Z^2-2*a*b*Z^3| ≤ 14*M^6*H^3:=by
  have k5:3+2*M+5*M^2+4*M^3 ≤ 14*M^6:=by linarith
  calc
   _ ≤ |3*X^3+a*X^2*Z-5*b*X*Z^2|+|2*a*b*Z^3|:=QR _ _
   _ ≤ |3*X^3+a*X^2*Z|+|5*b*X*Z^2|+|2*a*b*Z^3|:=Qu (QR _ _) le_rfl
   _ ≤ |3*X^3|+|a*X^2*Z|+|5*b*X*Z^2|+|2*a*b*Z^3| :=
     Qu (Qu (Qy _ _) le_rfl) le_rfl
   _ = 3 * |X|^3+|a| * |X|^2 * |Z|+5 * |b| * |X| * |Z|^2+2 * |a| * |b| * |Z|^3:=by
     simp only [abs_mul,abs_pow,Qb (by norm_num:(0:R) ≤ 3),
      Qb (by norm_num:(0:R) ≤ 5),Qb (by norm_num:(0:R) ≤ 2)]
   _ ≤ 3*H^3+(2*M)*H^2*H+5*M^2*H*H^2+2*(2*M)*M^2*H^3:=by gcongr
   _ = (3+2*M+5*M^2+4*M^3)*H^3:=by ring
   _ ≤ (14*M^6)*H^3:=mlr k5 (QA x9 3)
 have ms:|(-12*X^2*Z+8*a*X*Z^2+4*(a^2-4*b)*Z^3)*dupF e1 e2 X Z +
   (3*X^3+a*X^2*Z-5*b*X*Z^2-2*a*b*Z^3)*dupG e1 e2 X Z| ≤
   (60*M^6*H^3)*FG+(14*M^6*H^3)*FG:=by
  refine (Qy _ _).trans (Qu ?_ ?_)
  · rw [abs_mul];exact Qt sy maxLeft (Qg _) (by positivity)
  · rw [abs_mul];exact Qt mf maxRight (Qg _) (by positivity)
 rw [← hHZ] at be
 have xr:0 ≤ FG:=Qw (Qg _) maxLeft
 have b32:0 ≤ m^6*H^7:=by positivity
 have b31:0 ≤ M^6*H^3*FG:=by positivity
 linarith
lemma L1 {e1 e2:R}
  (a4:e1≠0) (a5:e2≠0) (a3:e1≠e2) :
  ∃ C:R,0 ≤ C∧∀ X Z:R,X≠0∨Z≠0 →
   |wInf (L171 e1 e2 (X,Z))-4*wInf (X,Z)| ≤ C:=by
 set M:R:=max 2 (max |e1| |e2|)
 set m:R:=min 1 (min |e1| (min |e2| |e1-e2|))
 have ik:2 ≤ M:=maxLeft
 have i0:0 < M:=by linarith
 have fm:0 < m:=ZP Zp (ZP (QN.mpr a4) (ZP (QN.mpr a5) (QN.mpr (snz a3))))
 have v5:|e1| ≤ M:=maxLeft.trans maxRight
 have v4:|e2| ≤ M:=maxRight.trans maxRight
 refine ⟨max (log (16*M^4)) (log (100*M^6/m^6)),?_,λ X Z t6↦ ?_⟩
 ·
  have hM4:(1:R) ≤ M^4:=one_le_pow₀ (by linarith)
  exact Qw (Qr (by linarith)) maxLeft
 set H:R:=max |X| |Z|
 have w1:0 < H:=by
  rcases t6 with hX | hZ
  · exact Qi (QN.mpr hX) maxLeft
  · exact Qi (QN.mpr hZ) maxRight
 set F:R:=dupF e1 e2 X Z
 set G:R:=dupG e1 e2 X Z
 set FG:R:=max |F| |G|
 have a18:0 < FG:=by
  rcases L99 a4 a5 a3 t6 with hF | hG
  · exact Qi (QN.mpr hF) maxLeft
  · exact Qi (QN.mpr hG) maxRight
 have js:|X| ≤ H:=maxLeft
 have rz:|Z| ≤ H:=maxRight
 have xj:(1:R) ≤ M^2:=by nlinarith
 have d95:M^2 ≤ M^4:=pow_le_pow_right₀ (by linarith) (by decide:2 ≤ 4)
 have xp:|F| ≤ 4*M^4*H^4:=by
  dsimp [F,dupF];rw [abs_pow]
  have h1:|X^2-e1*e2*Z^2| ≤ 2*M^2*H^2:=by
   calc
    _ ≤ |X^2|+|e1*e2*Z^2|:=QR _ _
    _ = |X|^2+|e1| * |e2| * |Z|^2:=by simp only [abs_pow,abs_mul]
    _ ≤ H^2+M*M*H^2:=by gcongr
    _ = (1+M^2)*H^2:=by ring
    _ ≤ (2*M^2)*H^2:=mlr (by linarith) (Q4 H)
    _ = 2*M^2*H^2:=by ring
  calc
   _ ≤ (2*M^2*H^2)^2:=pow_le_pow_left₀ (Qg _) h1 2
   _ = 4*M^4*H^4:=by ring
 have xm:|G| ≤ 16*M^2*H^4:=by
  dsimp [G,dupG]
  have h1:|X-e1*Z| ≤ 2*M*H:=by
   calc
    _ ≤ |X|+|e1| * |Z|:=by simpa [abs_mul] using QR X (e1*Z)
    _ ≤ H+M*H:=by gcongr
    _ ≤ 2*M*H:=by nlinarith
  have h2:|X-e2*Z| ≤ 2*M*H:=by
   calc
    _ ≤ |X|+|e2| * |Z|:=by simpa [abs_mul] using QR X (e2*Z)
    _ ≤ H+M*H:=by gcongr
    _ ≤ 2*M*H:=by nlinarith
  simp only [abs_mul,Qb (by norm_num:(0:R) ≤ 4)]
  calc
   _ ≤ 4*H*H*(2*M*H)*(2*M*H):=by gcongr
   _ = 16*M^2*H^4:=by ring
 have sr:FG ≤ 16*M^4*H^4:=by
  apply max_le
  · exact xp.trans (by nlinarith [Q0 i0 4,Q0 w1 4])
  · exact xm.trans (by nlinarith [Q0 w1 4])
 have h7:m^6*H^7 ≤ 100*M^6*H^3*FG:=by
  rcases Zv |Z| |X| with mb | g85
  · exact L44 a4 a5 a3 mb
  · exact L45 a4 a5 a3 g85
 have h53:m^6*H^4 ≤ 100*M^6*FG:=by
  have hH3:0 < H^3:=Q0 w1 3
  nlinarith [show m^6*H^7=H^3*(m^6*H^4) by ring]
 have h45:log FG-4*log H ≤ log (16*M^4):=by
  have h1:=Qv a18 sr
  rw [QY (by positivity) (pnz 4 w1.ne'),log_pow] at h1
  push_cast at h1;linarith
 have g44:-(log (100*M^6/m^6)) ≤ log FG-4*log H:=by
  have r9:H^4 ≤ (100*M^6/m^6)*FG:=by
   rw [div_mul_eq_mul_div,le_div_iff₀ (Q0 fm 6)]
   linarith
  have h1:=Qv (Q0 w1 4) r9
  rw [log_pow,QY (by positivity) a18.ne'] at h1
  push_cast at h1;linarith
 dsimp [wInf,L171]
 rw [ZR]
 exact ⟨by linarith [Xa (log (16*M^4)) (log (100*M^6/m^6))],
  by linarith [Xl (log (16*M^4)) (log (100*M^6/m^6))]⟩
lemma L77 {e1 e2 X Z:R}
  (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2) (t6:X≠0∨Z≠0) :
  Tendsto (λ n:ℕ↦ (4:R)^(-(n:ℤ))*wInf (L168 e1 e2 n (X,Z)))
   atTop (nhds (limUnder atTop (λ n:ℕ↦ (4:R)^(-(n:ℤ))*wInf (L168 e1 e2 n (X,Z))))):=by
 obtain ⟨C,hC,i5⟩:=L1 h1 h2 a3
 let f:ℕ→R:=fun n=>(4:R)^(-(n:ℤ))*wInf (L168 e1 e2 n (X,Z))
 have da:CauchySeq f:=cauchySeq_of_le_geometric (1/4) (C/4) (by norm_num) (λ n↦ by
  rw [XH,X6]
  have d9:f (n+1)-f n =
    (1/4:R)*(1/4:R)^n *
     (wInf (L171 e1 e2 (L168 e1 e2 n (X,Z)))-4*wInf (L168 e1 e2 n (X,Z))):=by
   dsimp [f]
   rw [L129,zpow_neg,zpow_neg,zpow_add₀ (by norm_num:(4:R)≠0),
     zpow_natCast,zpow_one,show (1/4:R)^n=((4:R)^n)⁻¹ by rw [one_div,Xb]]
   ring
  rw [d9,abs_mul,Qb (by positivity)]
  have hb:=i5 _ _ (L106 h1 h2 a3 t6 n)
  calc
   _ ≤ (1/4:R)*(1/4:R)^n*C:=mll hb (by positivity)
   _ = (C/4)*(1/4:R)^n:=by ring)
 obtain ⟨L,hL⟩:=cauchySeq_tendsto_of_complete da
 rw [hL.limUnder_eq];exact hL
lemma L96 {e1 e2 X Z:R}
  (a4:e1≠0) (h2:e2≠0) (a3:e1≠e2) (t6:X≠0∨Z≠0) :
  Tendsto (λ n:ℕ↦ (1/2:R)*(4:R)^(-(n:ℤ))*wInf (L168 e1 e2 n (X,Z)) -
   (1/2:R)*log |Z| - (1/12:R)*log |L163 e1 e2|)
   atTop (nhds (L170 e1 e2 X Z)):=by
 have h1:=(((L77 a4 h2 a3 t6).const_mul (1/2:R)).sub
  (QT (x:=(1/2:R)*log |Z|))).sub
  (QT (x:=(1/12:R)*log |L163 e1 e2|))
 simpa only [mul_assoc,L170] using h1
lemma L54 {e1 e2 c X Z:R}
  (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2) (hc:c≠0) (hZ:Z≠0) :
  L170 e1 e2 (c*X) (c*Z)=L170 e1 e2 X Z:=by
 have hL:=L96 h1 h2 a3 (Or.inr (mnz hc hZ)) (X:=c*X) (Z:=c*Z)
 have hR:=L96 h1 h2 a3 (Or.inr hZ) (X:=X) (Z:=Z)
 have b3:(λ n:ℕ↦ (1/2:R)*(4:R)^(-(n:ℤ))*wInf (L168 e1 e2 n (c*X,c*Z)) -
   (1/2:R)*log |c*Z| - (1/12:R)*log |L163 e1 e2|) =
   (λ n:ℕ↦ (1/2:R)*(4:R)^(-(n:ℤ))*wInf (L168 e1 e2 n (X,Z)) -
   (1/2:R)*log |Z| - (1/12:R)*log |L163 e1 e2|):=by
  ext n
  rw [L59]
  have dx:max |c^(4^n)*(L168 e1 e2 n (X,Z)).1| |c^(4^n)*(L168 e1 e2 n (X,Z)).2| =
    |c|^(4^n)*max |(L168 e1 e2 n (X,Z)).1| |(L168 e1 e2 n (X,Z)).2|:=by
   simp only [abs_mul,abs_pow]
   rw [ZA _ _ (QA (Qg c) _)]
  have b6:0 < max |(L168 e1 e2 n (X,Z)).1| |(L168 e1 e2 n (X,Z)).2|:=by
   rcases L106 h1 h2 a3 (Or.inr hZ) n with hA | hB
   · exact Qi (QN.mpr hA) maxLeft
   · exact Qi (QN.mpr hB) maxRight
  dsimp only [wInf]
  rw [dx,QY (pnz _ (ZU.mpr hc)) b6.ne',log_pow,
    abs_mul,QY (ZU.mpr hc) (ZU.mpr hZ)]
  have h4:(4:R)^(-(n:ℤ))*((4^n:ℕ):R)=1:=by
   rw [zpow_neg,zpow_natCast,cast_pow,cast_ofNat]
   exact inv_mul_cancel₀ (pnz n (by norm_num))
  calc
   _ = (1/2:R)*((4:R)^(-(n:ℤ))*((4^n:ℕ):R))*log |c| +
     (1/2:R)*(4:R)^(-(n:ℤ))*log (max |(L168 e1 e2 n (X,Z)).1| |(L168 e1 e2 n (X,Z)).2|) -
     (1/2:R)*(log |c|+log |Z|)-(1/12:R)*log |L163 e1 e2|:=by ring
   _ = _:=by rw [h4];ring
 rw [b3] at hL
 exact Zc hL hR
lemma L131 (e1 e2 X Z:R):L170 e2 e1 X Z=L170 e1 e2 X Z:=by
 simp only [L170,L132,L163]
 have:16*e2^2*e1^2*(e2-e1)^2=16*e1^2*e2^2*(e1-e2)^2:=by ring
 rw [this]
lemma L119 {e1 e2 X Z:R}
  (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2) (hZ:Z≠0) :
  L170 (-e1) (e2-e1) (X-e1*Z) Z=L170 e1 e2 X Z:=by
 have g2:-e1≠0:=Ql.mpr h1
 have e7:e2-e1≠0:=snz a3.symm
 have w5:-e1≠e2-e1:=fun h=>h2 (by linarith)
 have wx:L163 (-e1) (e2-e1)=L163 e1 e2:=by dsimp [L163];ring
 have hL:=L96 g2 e7 w5 (Or.inr hZ) (X:=X-e1*Z) (Z:=Z)
 have hR:=L96 h1 h2 a3 (Or.inr hZ) (X:=X) (Z:=Z)
 have eb:Tendsto         (λ n:ℕ ↦
   ((1/2:R)*(4:R)^(-(n:ℤ))*wInf (L168 (-e1) (e2-e1) n (X-e1*Z,Z)) -
    (1/2:R)*log |Z| - (1/12:R)*log |L163 (-e1) (e2-e1)|) -
   ((1/2:R)*(4:R)^(-(n:ℤ))*wInf (L168 e1 e2 n (X,Z)) -
    (1/2:R)*log |Z| - (1/12:R)*log |L163 e1 e2|))
   atTop (nhds 0):=by
  have v8:∀     n:ℕ,|wInf (L168 (-e1) (e2-e1) n (X-e1*Z,Z)) -
    wInf (L168 e1 e2 n (X,Z))| ≤ log (1+|e1|):=by
   intro n
   rw [L124]
   set A:=(L168 e1 e2 n (X,Z)).1
   set B:=(L168 e1 e2 n (X,Z)).2
   have z5:0 < max |A| |B|:=by
    rcases L106 h1 h2 a3 (Or.inr hZ) n with hA | hB
    · exact Qi (QN.mpr hA) maxLeft
    · exact Qi (QN.mpr hB) maxRight
   have nu:0 < max |A-e1*B| |B|:=by
    by_cases hB:B=0
    · rw [hB,mul_zero,sub_zero];simpa [hB] using z5
    · exact Qi (QN.mpr hB) maxRight
   have hup:max |A-e1*B| |B| ≤ (1+|e1|)*max |A| |B|:=by
    apply max_le
    ·
     calc |A-e1*B| ≤ |A|+|e1| * |B|:=by simpa [abs_mul] using QR A (e1*B)
      _ ≤ max |A| |B|+|e1| * max |A| |B|:=Qu maxLeft (mll maxRight (Qg _))
      _ = (1+|e1|)*max |A| |B|:=by ring
    ·
     calc |B| ≤ 1*max |A| |B|:=by rw [Zs];exact Xa |A| |B|
      _ ≤ (1+|e1|)*max |A| |B|:=mlr (by linarith [Qg e1]) z5.le
   have g40:max |A| |B| ≤ (1+|e1|)*max |A-e1*B| |B|:=by
    apply max_le
    ·
     have h14:A=(A-e1*B)+e1*B:=by ring
     calc
      |A| = |(A-e1*B)+e1*B|:=by rw [← h14]
      _ ≤ |A-e1*B|+|e1| * |B|:=by simpa [abs_mul] using Qy (A-e1*B) (e1*B)
      _ ≤ max |A-e1*B| |B|+|e1| * max |A-e1*B| |B| :=
        Qu maxLeft (mll maxRight (Qg _))
      _ = (1+|e1|)*max |A-e1*B| |B|:=by ring
    ·
     calc |B| ≤ 1*max |A-e1*B| |B|:=by rw [Zs];exact Xa |A-e1*B| |B|
      _ ≤ (1+|e1|)*max |A-e1*B| |B|:=mlr (by linarith [Qg e1]) nu.le
   have h1e:0 < 1+|e1|:=by linarith [Qg e1]
   dsimp only [wInf]
   rw [ZR]
   constructor
   ·
    have:=Qv z5 g40
    rw [QY h1e.ne' nu.ne'] at this;linarith
   ·
    have:=Qv nu hup
    rw [QY h1e.ne' z5.ne'] at this;linarith
  have de:Tendsto (λ n:ℕ↦ (1/2:R)*log (1+|e1|)*(1/4:R)^n) atTop (nhds 0):=by
   have h:=(tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:(0:R) ≤ 1/4) (by norm_num)).const_mul
    ((1/2:R)*log (1+|e1|))
   rwa [mul_zero] at h
  refine Wt (λ n↦ ?_) de
  rw [XD,wx]
  have h4:(4:R)^(-(n:ℤ))=(1/4:R)^n:=by rw [zpow_neg,zpow_natCast,one_div,Xb]
  have os:((1/2:R)*(4:R)^(-(n:ℤ))*wInf (L168 (-e1) (e2-e1) n (X-e1*Z,Z)) -
     (1/2:R)*log |Z| - (1/12:R)*log |L163 e1 e2|) -
    ((1/2:R)*(4:R)^(-(n:ℤ))*wInf (L168 e1 e2 n (X,Z)) -
     (1/2:R)*log |Z| - (1/12:R)*log |L163 e1 e2|) =
    (1/2:R)*(1/4:R)^n*(wInf (L168 (-e1) (e2-e1) n (X-e1*Z,Z)) -
     wInf (L168 e1 e2 n (X,Z))):=by rw [h4];ring
  rw [os,abs_mul,Qb (by positivity)]
  calc
   _ ≤ (1/2:R)*(1/4:R)^n*log (1+|e1|) :=
     mll (v8 n) (by positivity)
   _ = (1/2:R)*log (1+|e1|)*(1/4:R)^n:=by ring
 have i8:=hL.sub hR
 exact Qq.mp (Zc i8 eb)
lemma L63 {e1 e2 u X Z:R}
  (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2) (hu:u≠0) (hZ:Z≠0) :
  L170 (u^2*e1) (u^2*e2) (u^2*X) Z=L170 e1 e2 X Z:=by
 have g2:u^2*e1≠0:=mnz (pnz 2 hu) h1
 have e7:u^2*e2≠0:=mnz (pnz 2 hu) h2
 have w5:u^2*e1≠u^2*e2:=fun h=>a3 (mul_left_cancel₀ (pnz 2 hu) h)
 have wx:L163 (u^2*e1) (u^2*e2)=u^12*L163 e1 e2:=by
  dsimp [L163];ring
 have fs:L163 e1 e2≠0:=by
  dsimp [L163]
  exact mnz (mnz (mnz (by norm_num) (pnz 2 h1)) (pnz 2 h2))
   (pnz 2 (snz a3))
 have hL:=L96 g2 e7 w5 (Or.inr hZ) (X:=u^2*X) (Z:=Z)
 have hR:=L96 h1 h2 a3 (Or.inr hZ) (X:=X) (Z:=Z)
 have eb:Tendsto         (λ n:ℕ ↦
   ((1/2:R)*(4:R)^(-(n:ℤ))*wInf (L168 (u^2*e1) (u^2*e2) n (u^2*X,Z)) -
    (1/2:R)*log |Z| - (1/12:R)*log |L163 (u^2*e1) (u^2*e2)|) -
   ((1/2:R)*(4:R)^(-(n:ℤ))*wInf (L168 e1 e2 n (X,Z)) -
    (1/2:R)*log |Z| - (1/12:R)*log |L163 e1 e2|))
   atTop (nhds 0):=by
  set C:R:=2 * |log (|u|)|
  have j41:0 ≤ C:=by positivity
  have de:Tendsto (λ n:ℕ↦ (C+|log (|u|)|)*(1/4:R)^n) atTop (nhds 0):=by
   have h:=(tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:(0:R) ≤ 1/4) (by norm_num)).const_mul
    (C+|log (|u|)|)
   rwa [mul_zero] at h
  refine Wt (λ n↦ ?_) de
  rw [XD,L51,wx,abs_mul,abs_pow,
    QY (pnz 12 (ZU.mpr hu)) (ZU.mpr fs),log_pow]
  set A:=(L168 e1 e2 n (X,Z)).1
  set B:=(L168 e1 e2 n (X,Z)).2
  have z5:0 < max |A| |B|:=by
   rcases L106 h1 h2 a3 (Or.inr hZ) n with hA | hB
   · exact Qi (QN.mpr hA) maxLeft
   · exact Qi (QN.mpr hB) maxRight
  have f28:1 ≤ 4^n:=Nat.one_le_pow n 4 (by decide)
  have c21:2*4^n=2*(4^n-1)+2:=by omega
  have tj:max |u^(2*4^n)*A| |u^(2*(4^n-1))*B| =
    |u|^(2*(4^n-1))*max (|u|^2 * |A|) |B|:=by
   simp only [abs_mul,abs_pow,c21,pow_add]
   rw [mul_assoc,ZA _ _ (QA (Qg u) _)]
  have x0:0 < max (|u|^2 * |A|) |B|:=by
   rcases L106 h1 h2 a3 (Or.inr hZ) n with hA | hB
   · exact Qi (Z9 (Q0 (QN.mpr hu) 2) (QN.mpr hA)) maxLeft
   · exact Qi (QN.mpr hB) maxRight
  have j34:|log (max (|u|^2 * |A|) |B|)-log (max |A| |B|)| ≤ 2 * |log (|u|)|:=by
   have jh:min (|u|^2) 1*max |A| |B| ≤ max (|u|^2 * |A|) |B|:=by
    rw [ZA _ _ (le_min (Q4 _) zero_le_one)]
    exact max_le_max (mlr minLeft (Qg _))
     (by simpa only [Zs] using mlr (min_le_right (|u|^2) 1) (Qg B))
   have wi:max (|u|^2 * |A|) |B| ≤ max (|u|^2) 1*max |A| |B|:=by
    rw [ZA _ _ (Qw zero_le_one maxRight)]
    exact max_le_max (mlr maxLeft (Qg _))
     (by simpa only [Zs] using mlr (Xa (|u|^2) 1) (Qg B))
   have rd:0 < min (|u|^2) 1:=ZP (Q0 (QN.mpr hu) 2) Zp
   have zf:0 < max (|u|^2) 1:=Qi Zp maxRight
   have g43:log (max (|u|^2) 1) ≤ 2 * |log (|u|)|:=by
    rcases Zv (|u|^2) 1 with h | h
    · rw [Zq h,log_one];positivity
    · rw [Zu h,log_pow];push_cast;linarith [Xm (log (|u|))]
   have g42:-(2 * |log (|u|)|) ≤ log (min (|u|^2) 1):=by
    rcases Zv (|u|^2) 1 with h | h
    · rw [Zt h,log_pow];push_cast;linarith [neg_abs_le (log (|u|))]
    · rw [QB h,log_one];linarith [Qg (log (|u|))]
   rw [ZR]
   constructor
   ·
    have:=Qv (Z9 rd z5) jh
    rw [QY rd.ne' z5.ne'] at this;linarith
   ·
    have:=Qv x0 wi
    rw [QY zf.ne' z5.ne'] at this;linarith
  dsimp only [wInf]
  rw [tj,QY (pnz _ (ZU.mpr hu)) x0.ne',log_pow]
  have h4:(4:R)^(-(n:ℤ))=(1/4:R)^n:=by rw [zpow_neg,zpow_natCast,one_div,Xb]
  have d2:((2*(4^n-1):ℕ):R)=2*((4:R)^n-1):=by
   rw [cast_mul,Zn f28];push_cast;ring
  have b09:(1/4:R)^n*(4:R)^n=1:=by
   rw [← XW];norm_num
  rw [h4,d2]
  push_cast
  have os:((1/2:R)*(1/4:R)^n*(2*((4:R)^n-1)*log |u| +
     log (max (|u|^2 * |A|) |B|))-(1/2:R)*log |Z| -
     (1/12:R)*(12*log |u|+log |L163 e1 e2|)) -
    ((1/2:R)*(1/4:R)^n*log (max |A| |B|)-(1/2:R)*log |Z| -
     (1/12:R)*log |L163 e1 e2|) =
    (1/2:R)*(1/4:R)^n*(log (max (|u|^2 * |A|) |B|)-log (max |A| |B|)) -
     (1/4:R)^n*log |u|:=by
   calc
    _ = ((1/4:R)^n*(4:R)^n-1)*log |u| +
      (1/2:R)*(1/4:R)^n*(log (max (|u|^2 * |A|) |B|)-log (max |A| |B|)) -
      (1/4:R)^n*log |u|:=by ring
    _ = _:=by rw [b09];ring
  rw [os]
  calc
   _ ≤ |(1/2:R)*(1/4:R)^n*(log (max (|u|^2 * |A|) |B|)-log (max |A| |B|))| +
     |(1/4:R)^n*log (|u|)|:=QR _ _
   _ = (1/2:R)*(1/4:R)^n * |log (max (|u|^2 * |A|) |B|)-log (max |A| |B|)| +
     (1/4:R)^n * |log (|u|)|:=by
     rw [abs_mul,abs_mul,abs_mul,Qb (by positivity:(0:R) ≤ 1/2),
       Qb (by positivity:(0:R) ≤ (1/4:R)^n)]
   _ ≤ (1/2:R)*(1/4:R)^n*C+(1/4:R)^n * |log (|u|)|:=by gcongr
   _ ≤ (C+|log (|u|)|)*(1/4:R)^n:=by nlinarith [QA (by norm_num:(0:R) ≤ 1/4) n]
 exact Qq.mp (Zc (hL.sub hR) eb)
noncomputable def L169 (e1 e2:ℤ) (p:ℕ) (X Z:ℤ):R :=
 -(1/2:R)*limUnder atTop (λ n:ℕ ↦
   (4:R)^(-(n:ℤ))*(vN p (Int.gcd (L168 e1 e2 n (X,Z)).1 (L168 e1 e2 n (X,Z)).2):R)) *
   log (p:R) +
  (1/2:R)*(vN p Z.natAbs:R)*log (p:R) +
  (1/12:R)*(vN p (L163 e1 e2).natAbs:R)*log (p:R)
noncomputable def lamP (e1 e2:Z) (p:ℕ):(RatPoint e1 e2)→R
 | 0=>0
 | .some x _ _=>L169 e1 e2 p x.num (x.den:Z)
lemma lamP_neg (e1 e2:Z) (p:ℕ) (P:(RatPoint e1 e2)) :
  lamP e1 e2 p (-P)=lamP e1 e2 p P:=by
 cases P with
 | zero=>rfl
 | some x y h =>
  change lamP e1 e2 p (.some x ((ratCurve e1 e2).negY x y) _)=_
  rfl
lemma L14 {e1 e2 X Z:ℤ} {p:ℕ} [Fact p.Prime]
  (a4:e1≠0) (a5:e2≠0) (a3:e1≠e2) (t6:X≠0∨Z≠0) :
  let g:ℕ→ℕ:=fun n=>Int.gcd (L168 e1 e2 n (X,Z)).1 (L168 e1 e2 n (X,Z)).2
  Tendsto (λ n:ℕ↦ (4:R)^(-(n:ℤ))*(vN p (g n):R))
   atTop (nhds (limUnder atTop (λ n:ℕ↦ (4:R)^(-(n:ℤ))*(vN p (g n):R)))):=by
 intro g
 have b4:(e1:Q)≠0:=icnz a4
 have c8:(e2:Q)≠0:=icnz a5
 have b7:(e1:Q)≠(e2:Q):=fun h=>a3 (Qo h)
 have g84:(X:Q)≠0∨(Z:Q)≠0:=by
  rcases t6 with h | h <;> [left;right] <;> exact icnz h
 have zo:∀ n:ℕ,g n≠0:=by
  intro n
  have a8:=L106 b4 c8 b7 g84 n
  have hm:=L142 (castRingHom Q) e1 e2 X Z n
  simp only [coe_castRingHom] at hm
  rw [hm] at a8
  have qz:(L168 e1 e2 n (X,Z)).1≠0∨(L168 e1 e2 n (X,Z)).2≠0:=by
   rcases a8 with h | h <;> [left;right] <;> exact λ h0↦ h (by simp [h0])
  exact (Zg.mpr qz).ne'
 set D:ℕ:=(4*e1^2*e2^2*(e1-e2)^2).natAbs
 have hD0:D≠0:=inaz (mnz (mnz (mnz (by norm_num)
  (pnz 2 a4)) (pnz 2 a5)) (pnz 2 (snz a3)))
 set C:R:=(vN p D:R)
 have i5:∀ n:ℕ,4*vN p (g n) ≤ vN p (g (n+1)) ∧
   vN p (g (n+1)) ≤ 4*vN p (g n)+vN p D:=by
  intro n
  have ⟨n9,s2⟩:=L93 (e1:=e1) (e2:=e2)
   (X:=(L168 e1 e2 n (X,Z)).1) (Z:=(L168 e1 e2 n (X,Z)).2)
  have ko:g n≠0:=zo n
  have d47:g (n+1)≠0:=zo (n+1)
  have g73:g n^4∣g (n+1):=by
   simpa [g,L129,L171] using n9
  have ru:g (n+1)∣D*g n^4:=by
   simpa [D,g,L129,L171,natAbs_mul,natAbs_pow] using indp s2
  have aw:vN p (g n^4)=4*vN p (g n):=by
   have h2:g n^2≠0:=pnz 2 ko
   have h3:g n^3≠0:=pnz 3 ko
   rw [show g n^4=g n*g n^3 by ring,vN_mul ko h3,
     show g n^3=g n*g n^2 by ring,vN_mul ko h2,
     show g n^2=g n*g n by ring,vN_mul ko ko]
   omega
  constructor
  ·
   obtain ⟨k,hk⟩:=g73
   have ae:k≠0:=QW (hk ▸ d47)
   rw [hk,vN_mul (pnz 4 ko) ae,aw];omega
  obtain ⟨k,hk⟩:=ru
  have wh:D*g n^4≠0:=mnz hD0 (pnz 4 ko)
  have ae:k≠0:=QW (hk ▸ wh)
  have hv:=congrArg (vN p) hk
  rw [vN_mul hD0 (pnz 4 ko),aw,vN_mul d47 ae] at hv
  omega
 let f:ℕ→R:=fun n=>(4:R)^(-(n:ℤ))*(vN p (g n):R)
 have da:CauchySeq f:=cauchySeq_of_le_geometric (1/4) (C/4) (by norm_num) (λ n↦ by
  rw [XH,X6]
  have d9:f (n+1)-f n =
    (1/4:R)*(1/4:R)^n*((vN p (g (n+1)):R)-4*(vN p (g n):R)):=by
   dsimp [f]
   rw [zpow_neg,zpow_neg,zpow_add₀ (by norm_num:(4:R)≠0),
     zpow_natCast,zpow_one,show (1/4:R)^n=((4:R)^n)⁻¹ by rw [one_div,Xb]]
   ring
  rw [d9,abs_mul,Qb (by positivity)]
  have ⟨hlo,hhi⟩:=i5 n
  have z8:|(vN p (g (n+1)):R)-4*(vN p (g n):R)| ≤ C:=by
   have h1:(4*vN p (g n):R) ≤ (vN p (g (n+1)):R):=by exact_mod_cast hlo
   have h2:(vN p (g (n+1)):R) ≤ 4*(vN p (g n):R)+C:=by
    dsimp [C];exact_mod_cast hhi
   rw [ZR];constructor <;> linarith [Qj (α:=R) (vN p D)]
  calc
   _ ≤ (1/4:R)*(1/4:R)^n*C:=mll z8 (by positivity)
   _ = (C/4)*(1/4:R)^n:=by ring)
 obtain ⟨L,hL⟩:=cauchySeq_tendsto_of_complete da
 rw [hL.limUnder_eq];exact hL
lemma L102 {e1 e2 X Z:ℤ} {p:ℕ} [Fact p.Prime]
  (a4:e1≠0) (h2:e2≠0) (a3:e1≠e2) (t6:X≠0∨Z≠0) :
  Tendsto (λ n:ℕ ↦
   -(1/2:R)*((4:R)^(-(n:ℤ)) *
    (vN p (Int.gcd (L168 e1 e2 n (X,Z)).1 (L168 e1 e2 n (X,Z)).2):R))*log (p:R) +
   (1/2:R)*(vN p Z.natAbs:R)*log (p:R) +
   (1/12:R)*(vN p (L163 e1 e2).natAbs:R)*log (p:R))
   atTop (nhds (L169 e1 e2 p X Z)):=by
 have h1:=(((L14 (p:=p) a4 h2 a3 t6).const_mul (-(1/2:R))).mul_const (log (p:R))).add
  (QT (x:=(1/2:R)*(vN p Z.natAbs:R)*log (p:R))) |>.add
  (QT (x:=(1/12:R)*(vN p (L163 e1 e2).natAbs:R)*log (p:R)))
 simpa only [L169] using h1
lemma L18 {e1 e2:ℤ} {p:ℕ} [Fact p.Prime]
  (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  (hp:¬ p∣(L163 e1 e2).natAbs) (P:(RatPoint e1 e2)) :
  0 ≤ lamP e1 e2 p P:=by
 cases P with
 | zero=>exact le_rfl
 | some x y hP =>
  have ax:p.Prime:=Fact.out
  have gq:0 ≤ log (p:R):=Qr (by exact_mod_cast ax.one_lt.le)
  have st:¬ p∣(4*e1^2*e2^2*(e1-e2)^2).natAbs:=by
   intro hd
   apply hp
   have h4:L163 e1 e2=4*(4*e1^2*e2^2*(e1-e2)^2):=by dsimp [L163];ring
   rw [h4,natAbs_mul];exact dvd_mul_r hd _
  have op:∀ n:ℕ,vN p (Int.gcd (L168 e1 e2 n (x.num,(x.den:ℤ))).1
    (L168 e1 e2 n (x.num,(x.den:ℤ))).2)=0:=by
   intro n
   induction n with
   | zero =>
    simp only [L130]
    have hg:Int.gcd x.num (x.den:ℤ)=1:=by
     simpa [Int.gcd] using x.reduced
    simp [hg]
   | succ k ih =>
    have ⟨_,s2⟩:=L93 (e1:=e1) (e2:=e2)
     (X:=(L168 e1 e2 k (x.num,(x.den:ℤ))).1) (Z:=(L168 e1 e2 k (x.num,(x.den:ℤ))).2)
    have ru:Int.gcd (L168 e1 e2 (k+1) (x.num,(x.den:ℤ))).1
      (L168 e1 e2 (k+1) (x.num,(x.den:ℤ))).2 ∣
      (4*e1^2*e2^2*(e1-e2)^2).natAbs *
      Int.gcd (L168 e1 e2 k (x.num,(x.den:ℤ))).1 (L168 e1 e2 k (x.num,(x.den:ℤ))).2^4:=by
     simpa [L129,L171,natAbs_mul,natAbs_pow] using indp s2
    have d19:¬ p∣Int.gcd (L168 e1 e2 k (x.num,(x.den:ℤ))).1
      (L168 e1 e2 k (x.num,(x.den:ℤ))).2:=by
     intro hdk
     have g59:Int.gcd (L168 e1 e2 k (x.num,(x.den:ℤ))).1
       (L168 e1 e2 k (x.num,(x.den:ℤ))).2≠0:=by
      have b4:(e1:Q)≠0:=icnz h1
      have c8:(e2:Q)≠0:=icnz h2
      have b7:(e1:Q)≠(e2:Q):=fun h=>a3 (Qo h)
      have a8:=L106 (X:=(x.num:Q)) (Z:=((x.den:ℤ):Q))
       b4 c8 b7 (Or.inr (by push_cast;exact ncnz x.den_pos.ne')) k
      have hm:=L142 (castRingHom Q) e1 e2 x.num (x.den:ℤ) k
      simp only [coe_castRingHom] at hm;rw [hm] at a8
      have qz:(L168 e1 e2 k (x.num,(x.den:ℤ))).1≠0∨(L168 e1 e2 k (x.num,(x.den:ℤ))).2≠0:=by
       rcases a8 with h | h <;> [left;right] <;> exact λ h0↦ h (by simp [h0])
      exact (Zg.mpr qz).ne'
     have b6:=ord_pos_of_dvd g59 hdk
     omega
    have c26:¬ p∣Int.gcd (L168 e1 e2 (k+1) (x.num,(x.den:ℤ))).1
      (L168 e1 e2 (k+1) (x.num,(x.den:ℤ))).2:=fun hd =>
     (ax.dvd_mul.mp (hd.trans ru)).elim st (λ h↦ d19 (ax.dvd_of_dvd_pow h))
    exact vN_zero c26
  have wj:limUnder atTop (λ n:ℕ↦ (4:R)^(-(n:ℤ)) *
    (vN p (Int.gcd (L168 e1 e2 n (x.num,(x.den:ℤ))).1
     (L168 e1 e2 n (x.num,(x.den:ℤ))).2):R))=0:=by
   have:(λ n:ℕ↦ (4:R)^(-(n:ℤ)) *
     (vN p (Int.gcd (L168 e1 e2 n (x.num,(x.den:ℤ))).1
      (L168 e1 e2 n (x.num,(x.den:ℤ))).2):R))=fun _=>0:=by
    ext n;simp [op n]
   rw [this];exact QT.limUnder_eq
  simp only [lamP,L169,wj,mul_zero,zero_mul,zero_add]
  positivity
lemma L19 {n:ℕ} (hn:n≠0) {S:Finset ℕ}
  (hS:n.primeFactors⊆S) (sg:∀ p∈S,p.Prime) :
  log (n:R)=∑ p∈S,(vN p n:R)*log (p:R):=by
 have p8:(n:R)=∏ p∈n.primeFactors,(p:R)^(vN p n):=by
  have h1:=QO hn
  rw [Finsupp.prod] at h1
  have h2:((∏ p∈n.factorization.support,p^n.factorization p:ℕ):R)=(n:R):=by
   exact_mod_cast h1
  rw [← h2,Nat.cast_prod]
  apply XJ rfl
  intro p hp
  rw [cast_pow,ZF _ (pmn hp)]
 rw [p8,log_prod (λ p hp↦ pnz _ (ncnz (pmn hp).ne_zero))]
 have d6:∑ p∈n.primeFactors,log ((p:R)^vN p n) =
   ∑ p∈n.primeFactors,(vN p n:R)*log (p:R):=by
  apply Qc rfl;intro p _;rw [log_pow]
 rw [d6]
 apply Wk hS
 intro p fe vz
 have hpr:p.Prime:=sg p fe
 have co:¬ p∣n:=fun hd=>vz (mem_primeFactors.mpr ⟨hpr,hd,hn⟩)
 rw [vN_zero co];simp
lemma L12 {e1 e2:ℤ}
  (a4:e1≠0) (a5:e2≠0) (a3:e1≠e2)
  (P:(RatPoint e1 e2)) :
  L174 P+∑ p∈(L163 e1 e2).natAbs.primeFactors,lamP e1 e2 p P ≤ canH P:=by
 cases P with
 | zero =>
  simp only [L174,lamP,Finset.sum_const_zero,add_zero]
  exact L138 a4 a5 a3 0
 | some x y hP =>
  set X0:ℤ:=x.num
  set Z0:ℤ:=(x.den:ℤ)
  have xh:Z0≠0:=natCast_ne_zero.mpr x.den_pos.ne'
  have fs:(L163 e1 e2).natAbs≠0:=by
   dsimp [L163]
   exact inaz (mnz (mnz (mnz (by norm_num)
    (pnz 2 a4)) (pnz 2 a5)) (pnz 2 (snz a3)))
  set S_bad:Finset ℕ:=(L163 e1 e2).natAbs.primeFactors
  set S:Finset ℕ:=S_bad ∪ x.den.primeFactors
  have si:S_bad⊆S:=Finset.subset_union_left
  have ao:canH      (Point.some x y hP) =
    L174 (.some x y hP)+∑ p∈S,lamP e1 e2 p (.some x y hP):=by
   have wk:L174 (.some x y hP)=L170 (e1:R) (e2:R) (X0:R) (Z0:R):=by
    dsimp [L174]
    have h1:=L54 (e1:=(e1:R)) (e2:=(e2:R)) (c:=(Z0:R))
     (X:=(x:R)) (Z:=1) (icnz a4) (icnz a5)
     (λ h↦ a3 (Qo h)) (icnz xh) one_ne_zero
    have po:(Z0:R)*(x:R)=(X0:R):=by
     dsimp [X0,Z0]
     have hq:(x.den:Q)*x=(x.num:Q):=by
      have hx:=Qm x
      calc
       (x.den:Q)*x=(x.den:Q)*((x.num:Q)/(x.den:Q)):=by rw [hx]
       _ = (x.num:Q):=mul_div_cancel₀ _ (ncnz x.den_pos.ne')
     have hr:=congrArg (Rat.cast (K:=R)) hq
     rw [cast_natCast]
     simpa only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast] using hr
    rw [po,mul_one] at h1
    exact h1.symm
   rw [wk]
   have hL:=L134 a4 a5 a3 (.some x y hP)
   have d86:=L96 (icnz a4) (icnz a5)
    (λ h↦ a3 (Qo h)) (Or.inr (icnz xh)) (X:=(X0:R)) (Z:=(Z0:R))
   have d87:Tendsto (λ n:ℕ↦ ∑ p∈S,
     (-(1/2:R)*((4:R)^(-(n:ℤ)) *
      (vN p (Int.gcd (L168 e1 e2 n (X0,Z0)).1 (L168 e1 e2 n (X0,Z0)).2):R))*log (p:R) +
     (1/2:R)*(vN p Z0.natAbs:R)*log (p:R) +
     (1/12:R)*(vN p (L163 e1 e2).natAbs:R)*log (p:R)))
     atTop (nhds (∑ p∈S,lamP e1 e2 p (.some x y hP))):=by
    apply tendsto_finsetSum
    intro p fe
    have ax:p.Prime:=by
     rcases mem_union.mp fe with h | h <;> exact pmn h
    have:Fact p.Prime:=⟨ax⟩
    exact L102 (p:=p) a4 a5 a3 (Or.inr xh)
   have hR:=d86.add d87
   have c14:∀     n:ℕ,
     (1/2:R)*(4:R)^(-(n:ℤ))*L173 ((2^n)•Point.some x y hP) =
     ((1/2:R)*(4:R)^(-(n:ℤ))*wInf (L168 (e1:R) (e2:R) n ((X0:R),(Z0:R))) -
      (1/2:R)*log |(Z0:R)| - (1/12:R)*log |L163 (e1:R) (e2:R)|) +
     ∑ p∈S,
      (-(1/2:R)*((4:R)^(-(n:ℤ)) *
       (vN p (Int.gcd (L168 e1 e2 n (X0,Z0)).1 (L168 e1 e2 n (X0,Z0)).2):R))*log (p:R) +
      (1/2:R)*(vN p Z0.natAbs:R)*log (p:R) +
      (1/12:R)*(vN p (L163 e1 e2).natAbs:R)*log (p:R)):=by
    intro n
    set pn:=L168 e1 e2 n (X0,Z0)
    set gn:ℕ:=Int.gcd pn.1 pn.2
    have b39:=L142 (castRingHom R) e1 e2 X0 Z0 n
    simp only [coe_castRingHom] at b39
    have c32:gn.primeFactors⊆S:=by
     intro p hp
     have dv:p.Prime:=pmn hp
     have e64:p∣gn:=Nat.dvd_of_mem_primeFactors hp
     apply si
     by_contra p5
     have co:¬ p∣(L163 e1 e2).natAbs:=fun hd=>p5 (mem_primeFactors.mpr ⟨dv,hd,fs⟩)
     have st:¬ p∣(4*e1^2*e2^2*(e1-e2)^2).natAbs:=by
      intro hd;apply co
      have h4:L163 e1 e2=4*(4*e1^2*e2^2*(e1-e2)^2):=by dsimp [L163];ring
      rw [h4,natAbs_mul];exact dvd_mul_r hd _
     have hno:∀ k:ℕ,¬ p∣Int.gcd (L168 e1 e2 k (X0,Z0)).1 (L168 e1 e2 k (X0,Z0)).2:=by
      intro k;induction k with
      | zero =>
       simp only [L130]
       have hg:Int.gcd X0 Z0=1:=by simpa [X0,Z0,Int.gcd] using x.reduced
       rw [hg];exact dv.not_dvd_one
      | succ m ihm =>
       have ⟨_,s2⟩:=L93 (e1:=e1) (e2:=e2)
        (X:=(L168 e1 e2 m (X0,Z0)).1) (Z:=(L168 e1 e2 m (X0,Z0)).2)
       have ru:Int.gcd (L168 e1 e2 (m+1) (X0,Z0)).1 (L168 e1 e2 (m+1) (X0,Z0)).2 ∣
         (4*e1^2*e2^2*(e1-e2)^2).natAbs *
         Int.gcd (L168 e1 e2 m (X0,Z0)).1 (L168 e1 e2 m (X0,Z0)).2^4:=by
        simpa [L129,L171,natAbs_mul,natAbs_pow] using indp s2
       intro hd
       exact (dv.dvd_mul.mp (hd.trans ru)).elim st (λ h↦ ihm (dv.dvd_of_dvd_pow h))
     exact hno n e64
    have sg:∀ p∈S,p.Prime:=fun p fe=>by
     rcases mem_union.mp fe with h | h <;> exact pmn h
    have c97:∑ p∈S,(vN p Z0.natAbs:R)*log (p:R)=log |(Z0:R)|:=by
     rw [L41]
     have e49:Z0.natAbs.primeFactors⊆S:=by
      simp only [Z0,natAbs_natCast];exact Finset.subset_union_right
     exact (L19 (inaz xh) e49 sg).symm
    have c98:∑ p∈S,(vN p (L163 e1 e2).natAbs:R)*log (p:R) =
      log |L163 (e1:R) (e2:R)|:=by
     have d2:|L163 (e1:R) (e2:R)| = ((L163 e1 e2).natAbs:R):=by
      have:=L41 (L163 e1 e2)
      dsimp [L163] at this ⊢;push_cast at this;exact this
     rw [d2]
     exact (L19 fs si sg).symm
    have k4:=L37 a4 a5 a3 hP n
    dsimp only at k4
    have g58:gn≠0:=by
     cases hQ:(2^n)•Point.some x y hP with
     | zero=>rw [hQ] at k4;exact (Zg.mpr (Or.inl k4.1)).ne'
     | some _ _ _=>rw [hQ] at k4;exact (Zg.mpr (Or.inr k4.1)).ne'
    have c95:∑ p∈S,(vN p gn:R)*log (p:R)=log (gn:R) :=
     (L19 g58 c32 sg).symm
    have q8:∑ p∈S,
      (-(1/2:R)*((4:R)^(-(n:ℤ))*(vN p gn:R))*log (p:R) +
      (1/2:R)*(vN p Z0.natAbs:R)*log (p:R) +
      (1/12:R)*(vN p (L163 e1 e2).natAbs:R)*log (p:R)) =
      -(1/2:R)*(4:R)^(-(n:ℤ))*log (gn:R) +
      (1/2:R)*log |(Z0:R)|+(1/12:R)*log |L163 (e1:R) (e2:R)|:=by
     simp only [sum_add_distrib]
     have h1:∑ p∈S,-(1/2:R)*((4:R)^(-(n:ℤ))*(vN p gn:R))*log (p:R) =
       -(1/2:R)*(4:R)^(-(n:ℤ))*∑ p∈S,(vN p gn:R)*log (p:R):=by
      rw [mul_sum];apply Qc rfl;intro p _;ring
     have h2:∑ p∈S,(1/2:R)*(vN p Z0.natAbs:R)*log (p:R) =
       (1/2:R)*∑ p∈S,(vN p Z0.natAbs:R)*log (p:R):=by
      rw [mul_sum];apply Qc rfl;intro p _;ring
     have h3:∑ p∈S,(1/12:R)*(vN p (L163 e1 e2).natAbs:R)*log (p:R) =
       (1/12:R)*∑ p∈S,(vN p (L163 e1 e2).natAbs:R)*log (p:R):=by
      rw [mul_sum];apply Qc rfl;intro p _;ring
     rw [h1,h2,h3,c95,c97,c98]
    rw [q8,b39]
    have yy:L173 ((2^n)•Point.some x y hP) =
      wInf ((pn.1:R),(pn.2:R))-log (gn:R):=by
     cases hQ:(2^n)•Point.some x y hP with
     | zero =>
      rw [hQ] at k4
      rcases k4 with ⟨_,e7⟩
      dsimp only [L173,wInf,gn]
      rw [e7,Int.cast_zero,abs_zero,Zu (Qg _),L41,
        Int.gcd_zero_right,sub_self]
     | some xn yn hQn =>
      rw [hQ] at k4
      rcases k4 with ⟨e7,hxn⟩
      dsimp only [L173,wInf,gn]
      rw [hxn,L86 e7,L41,L41]
    rw [yy];ring
   have d54:(λ n:ℕ↦ (1/2:R)*(4:R)^(-(n:ℤ)) *
     L173 ((2^n)•Point.some x y hP)) =
     (λ n:ℕ↦ ((1/2:R)*(4:R)^(-(n:ℤ))*wInf (L168 (e1:R) (e2:R) n ((X0:R),(Z0:R))) -
      (1/2:R)*log |(Z0:R)| - (1/12:R)*log |L163 (e1:R) (e2:R)|) +
     ∑ p∈S,
      (-(1/2:R)*((4:R)^(-(n:ℤ)) *
       (vN p (Int.gcd (L168 e1 e2 n (X0,Z0)).1 (L168 e1 e2 n (X0,Z0)).2):R))*log (p:R) +
      (1/2:R)*(vN p Z0.natAbs:R)*log (p:R) +
      (1/12:R)*(vN p (L163 e1 e2).natAbs:R)*log (p:R))):=funext c14
   rw [d54] at hL
   exact Zc hL hR
  rw [ao]
  have h47:∑ p∈S_bad,lamP e1 e2 p (.some x y hP) ≤ ∑ p∈S,lamP e1 e2 p (.some x y hP):=by
   apply QZ si
   intro p fe vz
   have dv:p.Prime:=by
    rcases mem_union.mp fe with h | h <;> exact pmn h
   have:Fact p.Prime:=⟨dv⟩
   have co:¬ p∣(L163 e1 e2).natAbs:=fun hd=>vz (mem_primeFactors.mpr ⟨dv,hd,fs⟩)
   exact L18 a4 a5 a3 co _
  linarith
lemma L52 {lam u:R} (e4:0 < lam) (d1:lam < 1) (hu:0 ≤ u) :
  let t:=1-lam
  (1/2:R)*log (u+Real.sqrt t)-(1/12:R)*log (16*lam^2*t^2) ≤
   L170 lam 1 (1+u) 1:=by
 intro t
 have aa:0 < t:=by linarith
 have ht1:t < 1:=by linarith
 have j24:0 < Real.sqrt t:=X3.mpr aa
 have j23:Real.sqrt t ≤ 1:=by
  rw [← Real.sqrt_one];exact ZI ht1.le
 have ys:Real.sqrt t^2=t:=X7 aa.le
 have jm:∀ n:ℕ,
   let p:=L168 lam 1 n (1+u,1)
   0 ≤ p.2∧p.2 ≤ p.1∧(u+Real.sqrt t)^(4^n) ≤ (p.1-p.2)+Real.sqrt t*p.2:=by
  intro n
  induction n with
  | zero =>
   simp only [L130,pow_zero,pow_one]
   exact ⟨zero_le_one,by linarith,by linarith⟩
  | succ k ih =>
   rw [L129]
   set X:=(L168 lam 1 k (1+u,1)).1
   set Z:=(L168 lam 1 k (1+u,1)).2
   rcases ih with ⟨f6,mb,hS⟩
   set U:=X-Z
   have e3:0 ≤ U:=by linarith
   have d74:X=U+Z:=by ring
   have d8:dupF lam 1 X Z-dupG lam 1 X Z=(U^2-t*Z^2)^2:=by
    dsimp [dupF,dupG,t];rw [d74];ring
   have e02:dupG lam 1 X Z=4*U*Z*(U+Z)*(U+t*Z):=by
    dsimp [dupG,t];rw [d74];ring
   have ej:0 ≤ dupG lam 1 X Z:=by
    rw [e02]
    have:0 ≤ U+Z:=by linarith
    have:0 ≤ U+t*Z:=by nlinarith
    positivity
   have hFG:dupG lam 1 X Z ≤ dupF lam 1 X Z:=by
    have:0 ≤ (U^2-t*Z^2)^2:=Q4 _
    linarith
   refine ⟨ej,hFG,?_⟩
   set a:=U
   set b:=Real.sqrt t*Z
   have uz:0 ≤ a:=e3
   have uy:0 ≤ b:=by positivity
   have bc:(a+b)^2 ≤ (U+Z)*(U+t*Z):=by
    have d9:(U+Z)*(U+t*Z)-(a+b)^2=(Z*(1-Real.sqrt t)^2)*U:=by
     dsimp [a,b];linear_combination -(U*Z+Z^2)*ys
    have:0 ≤ (Z*(1-Real.sqrt t)^2)*U:=by positivity
    linarith
   have c10:(a+b)^4 ≤ (dupF lam 1 X Z-dupG lam 1 X Z)+Real.sqrt t*dupG lam 1 X Z:=by
    rw [d8,e02]
    have h1:(U^2-t*Z^2)^2=(a^2-b^2)^2:=by
     dsimp [a,b];congr 1;nlinarith [ys]
    have h2:Real.sqrt t*(4*U*Z*(U+Z)*(U+t*Z)) =
      4*a*b*((U+Z)*(U+t*Z)):=by dsimp [a,b];ring
    rw [h1,h2]
    have h3:4*a*b*(a+b)^2 ≤ 4*a*b*((U+Z)*(U+t*Z)) :=
     mll bc (by positivity)
    have h4:(a^2-b^2)^2+4*a*b*(a+b)^2=(a+b)^4:=by ring
    linarith
   rw [Zy,pow_mul]
   exact (pow_le_pow_left₀ (by positivity) hS 4).trans c10
 have p6:=L96 e4.ne' one_ne_zero d1.ne (Or.inr one_ne_zero) (X:=1+u) (Z:=1)
 have a84:|L163 lam 1| = 16*lam^2*t^2:=by
  have h1:L163 lam 1=16*lam^2*t^2:=by dsimp [L163,t];ring
  rw [h1,Qb (by positivity)]
 refine ge_of_tendsto p6 (QK λ n↦ ?_)
 have ⟨f6,mb,hS⟩:=jm n
 set pn:=L168 lam 1 n (1+u,1)
 have f03:0 < pn.1:=by
  have h1:0 < (u+Real.sqrt t)^(4^n):=Q0 (by linarith) _
  have h2:(pn.1-pn.2)+Real.sqrt t*pn.2 ≤ pn.1:=by nlinarith
  linarith
 have g83:(u+Real.sqrt t)^(4^n) ≤ max |pn.1| |pn.2|:=by
  have h1:(pn.1-pn.2)+Real.sqrt t*pn.2 ≤ pn.1:=by nlinarith
  have h2:pn.1 ≤ max |pn.1| |pn.2|:=by
   rw [XL f03];exact maxLeft
  exact hS.trans (h1.trans h2)
 have fo:=Qv (Q0 (by linarith) _) g83
 rw [log_pow] at fo
 have h4:(4:R)^(-(n:ℤ))*((4^n:ℕ):R)=1:=by
  rw [zpow_neg,zpow_natCast,cast_pow,cast_ofNat]
  exact inv_mul_cancel₀ (pnz n (by norm_num))
 have xu:(0:R) ≤ (4:R)^(-(n:ℤ)):=Xi (by norm_num) _
 have g9:=mll fo xu
 rw [← mul_assoc,h4,Zs] at g9
 dsimp only [wInf]
 rw [abs_one,log_one,mul_zero,sub_zero,a84]
 linarith
lemma L6 {lam u:R}
  (e4:0 < lam) (d1:lam < 1) (hu:1 ≤ u) :
  0 ≤ L170 lam 1 (1+u) 1:=by
 have aa:0 < 1-lam:=by linarith
 have m6:=L52 e4 d1 (by linarith)
 have h1:0 ≤ log (u+Real.sqrt (1-lam)) :=
  Qr (by linarith [ZM (1-lam)])
 have h2:16*lam^2*(1-lam)^2 ≤ 1:=by
  have d4:lam*(1-lam) ≤ 1/4:=by nlinarith [Q4 (lam-1/2)]
  have fk:0 ≤ lam*(1-lam):=by positivity
  nlinarith [show 16*lam^2*(1-lam)^2=16*(lam*(1-lam))^2 by ring]
 have kh:log (16*lam^2*(1-lam)^2) ≤ 0 :=
  Real.log_nonpos (by positivity) h2
 linarith
lemma L2 {lam u s:R}
  (e4:0 < lam) (d1:lam < 1) (cl:0 < s) (qm:s^6=1-lam)
  (hu:2*s^2 ≤ u) :
  0 ≤ L170 lam 1 (1+u) 1:=by
 have aa:0 < 1-lam:=by linarith
 have m6:=L52 (u:=u) e4 d1 (by nlinarith [Q4 s])
 have h1:log (2*s^2) ≤ log (u+Real.sqrt (1-lam)) :=
  Qv (by positivity) (by linarith [ZM (1-lam)])
 have h2:16*lam^2*(1-lam)^2 ≤ 16*(s^6)^2:=by
  rw [qm]
  have:lam^2 ≤ 1:=by nlinarith
  nlinarith [Q4 (1-lam)]
 have kh:log (16*lam^2*(1-lam)^2) ≤ log (16*s^12):=by
  have:=Qv (by positivity) h2
  simpa [show 16*(s^6)^2=16*s^12 by ring] using this
 have g45:log (2*s^2)=log 2+2*log s:=by
  rw [QY (by norm_num) (pnz 2 cl.ne'),log_pow];push_cast;ring
 have g41:log (16*s^12)=4*log 2+12*log s:=by
  rw [QY (by norm_num) (pnz 12 cl.ne'),log_pow,
    show (16:R)=2^4 by norm_num,log_pow]
  push_cast;ring
 have f52:0 ≤ log 2:=Qr (by norm_num)
 linarith
lemma L69 {lam u1 u2 y1 y2:R}
  (e4:0 < lam) (d1:lam < 1)
  (n2:0 ≤ u1) (d4:u1 < u2) (f4:0 ≤ y1) (f2:0 ≤ y2)
  (t0:y1^2=(1+u1)*(u1+(1-lam))*u1)
  (z7:y2^2=(1+u2)*(u2+(1-lam))*u2) :
  let t:=1-lam
  let x_diff:=((y1+y2)/(u2-u1))^2+(1+lam)-(1+u1)-(1+u2)
  x_diff-1=((y1+y2)/(u2-u1))^2-1-t-u1-u2 ∧
  (0 < u2→t/u2-u1 ≤ x_diff-1) ∧
  (0 < u1→4*u1/u2-u1-t ≤ x_diff-1) ∧
  (1 ≤ u1→1 ≤ x_diff-1) ∧
  (u2 ≤ 2*u1→u2 ≤ 1→1 ≤ x_diff-1):=by
 intro t x_diff
 have aa:0 < t:=by linarith
 have ht1:t < 1:=by linarith
 have zx:0 < u2-u1:=by linarith
 have a83:0 < (u2-u1)^2:=QU zx
 have j21:0 ≤ u2:=by linarith
 have h69:u1 ≤ y1:=by nlinarith [Q4 u1,Q4 y1]
 have h68:u2 ≤ y2:=by nlinarith [Q4 u2,Q4 y2]
 have kq:x_diff-1=((y1+y2)/(u2-u1))^2-1-t-u1-u2:=by
  dsimp [x_diff,t];ring
 refine ⟨kq,?_,?_,?_,?_⟩
 ·
  intro g3
  rw [kq]
  have h1:(y2/u2)^2 ≤ ((y1+y2)/(u2-u1))^2:=by
   apply pow_le_pow_left₀ (by positivity)
   rw [div_le_div_iff₀ g3 zx]
   nlinarith
  have h2:(y2/u2)^2=1+u2+t+t/u2:=by
   rw [div_pow,z7];field_simp [g3.ne'];dsimp [t];ring
  linarith
 intro c04
 rw [kq]
 have na:(u2-u1)^2+u2^3+4*u1*u2 ≤ (y1+y2)^2:=by
  have h1:y1^2 ≥ u1^2:=by nlinarith
  have h2:y2^2 ≥ (1+u2)*u2^2:=by nlinarith
  have h3:y1*y2 ≥ u1*u2:=by nlinarith
  nlinarith
 have r9:1+u2+4*u1/u2 ≤ ((y1+y2)/(u2-u1))^2:=by
  rw [div_pow,le_div_iff₀ a83]
  have e6:(u2-u1)^2 ≤ u2^2:=by nlinarith
  have h4:(u2+4*u1/u2)*(u2-u1)^2 ≤ (u2+4*u1/u2)*u2^2 :=
   mll e6 (by positivity)
  have h5:(u2+4*u1/u2)*u2^2=u2^3+4*u1*u2:=by
   field_simp [(lt_trans c04 d4).ne']
  nlinarith
 linarith
 intro h39
 rw [kq]
 have b47:(u2-u1)^2*(u1+u2+2+t) ≤ (y1+y2)^2:=by
  have d9:(y1+y2)^2-(u2-u1)^2*(u1+u2+2+t) =
    2*y1*y2+(u1^2*u2-u1^2)+(u1*u2^2-u2^2) +
     (4+2*t)*u1*u2+t*(u1+u2):=by
   have h1:y1^2=u1^3+(1+t)*u1^2+t*u1:=by dsimp [t];linarith
   have h2:y2^2=u2^3+(1+t)*u2^2+t*u2:=by dsimp [t];linarith
   linear_combination h1+h2
  have b32:0 ≤ u1^2*u2-u1^2:=by nlinarith
  have b31:0 ≤ u1*u2^2-u2^2:=by nlinarith
  have i94:0 ≤ 2*y1*y2:=by positivity
  have i93:0 ≤ (4+2*t)*u1*u2:=by positivity
  have i92:0 ≤ t*(u1+u2):=by positivity
  linarith
 have r9:u1+u2+2+t ≤ ((y1+y2)/(u2-u1))^2:=by
  rw [div_pow,le_div_iff₀ a83];linarith
 linarith
 intro h2u h38
 rw [kq]
 have h3:3*(u2-u1) ≤ y1+y2:=by linarith
 have h9:9 ≤ ((y1+y2)/(u2-u1))^2:=by
  rw [div_pow,le_div_iff₀ a83];nlinarith
 linarith
noncomputable def L155:List R→R→ℕ
 | [],_=>0
 | c :: cs,u=>if u ≤ c then 0 else 1+L155 cs u
lemma L47 (L:List R) (u:R):L155 L u ≤ L.length:=by
 induction L with
 | nil=>exact le_rfl
 | cons c cs ih =>
  dsimp [L155]
  split_ifs
  · exact Xp _
  · omega
lemma L66 {c u1 u2:R} {cs:List R}
  (h:L155 (c :: cs) u1=L155 (c :: cs) u2) :
  (u1 ≤ c∧u2 ≤ c)∨(c < u1∧c < u2∧L155 cs u1=L155 cs u2):=by
 dsimp [L155] at h
 by_cases h1:u1 ≤ c <;> by_cases h2:u2 ≤ c
 · exact Or.inl ⟨h1,h2⟩
 · simp only [Qe h1,Qa h2] at h;omega
 · simp only [Qa h1,Qe h2] at h;omega
 ·
  simp only [Qa h1,Qa h2] at h
  exact Or.inr ⟨not_le.mp h1,not_le.mp h2,by omega⟩
lemma L5 {lam s:R} (e4:0 < lam) (d1:lam < 1)
  (cl:0 < s) (tz:s < 1/2) (qm:s^6=1-lam) :
  ∃ b:R→Fin 10,∀ u1 u2 y1 y2:R,
   0 ≤ u1→u1 < u2→0 ≤ y1→0 ≤ y2 →
   y1^2=(1+u1)*(u1+(1-lam))*u1 →
   y2^2=(1+u2)*(u2+(1-lam))*u2 →
   b u1=b u2 →
   0 ≤ L170 lam 1 (((y1+y2)/(u2-u1))^2+(1+lam)-(1+u1)-(1+u2)) 1:=by
 let L:List R:=[(1/4:R)*s^4,(1/4:R)*s^3,(1/4:R)*s^2,s^2,3*s^2,2]
 have f11:L.length=6:=rfl
 refine ⟨λ u↦ ⟨L155 L u,by have:=L47 L u;omega⟩,
  λ u1 u2 y1 y2 n2 d4 f4 f2 t0 z7 a96↦ ?_⟩
 have m2:L155 L u1=L155 L u2:=congrArg Fin.val a96
 have d9:=L69 e4 d1 n2 d4 f4 f2 t0 z7
 set xd:=((y1+y2)/(u2-u1))^2+(1+lam)-(1+u1)-(1+u2)
 have pl:xd=1+(xd-1):=by ring
 rw [pl]
 apply L2 e4 d1 cl qm
 have j27:0 < s^2:=Q0 cl 2
 have j26:0 < s^3:=Q0 cl 3
 have j25:0 < s^4:=Q0 cl 4
 have h97:s^2 < 1/4:=by nlinarith
 have h96:s^3 ≤ (1/2:R)*s^2:=by nlinarith
 have h95:s^4 ≤ (1/4:R)*s^2:=by nlinarith
 have i89:1-lam ≤ (1/16:R)*s^2:=by rw [← qm];nlinarith
 have g20:s^2 ≤ (1/2:R)*s:=by nlinarith
 rcases L66 m2 with ⟨_,h0'⟩ | ⟨h0g,_,m2⟩
 ·
  have s7:0 < u2:=by linarith
  have d7:=d9.2.1 s7
  have r9:4*s^2 ≤ (1-lam)/u2:=by
   rw [le_div_iff₀ s7,← qm];nlinarith
  linarith
 rcases L66 m2 with ⟨_,g2⟩ | ⟨h1g,_,m2⟩
 ·
  have dm:0 < u1:=by linarith
  have s7:0 < u2:=by linarith
  have d7:=d9.2.2.1 dm
  have r9:4*s ≤ 4*u1/u2:=by
   rw [le_div_iff₀ s7];nlinarith
  linarith
 rcases L66 m2 with ⟨_,e7⟩ | ⟨h2g,_,m2⟩
 ·
  have dm:0 < u1:=by linarith
  have s7:0 < u2:=by linarith
  have d7:=d9.2.2.1 dm
  have r9:4*s ≤ 4*u1/u2:=by
   rw [le_div_iff₀ s7];nlinarith
  linarith
 rcases L66 m2 with ⟨_,z6⟩ | ⟨h3g,_,m2⟩
 ·
  have dm:0 < u1:=by linarith
  have s7:0 < u2:=by linarith
  have d7:=d9.2.2.1 dm
  have r9:1 ≤ 4*u1/u2:=by
   rw [le_div_iff₀ s7];linarith
  linarith
 rcases L66 m2 with ⟨_,h4'⟩ | ⟨h4g,_,m2⟩
 ·
  have dm:0 < u1:=by linarith
  have s7:0 < u2:=by linarith
  have d7:=d9.2.2.1 dm
  have r9:4/3 ≤ 4*u1/u2:=by
   rw [le_div_iff₀ s7];linarith
  linarith
 rcases L66 m2 with ⟨_,h5'⟩ | ⟨h5g,_,_⟩
 ·
  have dm:0 < u1:=by linarith
  have s7:0 < u2:=by linarith
  have d7:=d9.2.2.1 dm
  have r9:2*u1 ≤ 4*u1/u2:=by
   rw [le_div_iff₀ s7]
   have g9:(2*u1)*u2 ≤ (2*u1)*2:=mll h5' (by linarith)
   linarith
  linarith
 ·
  have d7:=d9.2.2.2.1 (by linarith)
  linarith
lemma L3 {lam:R} (e4:0 < lam) (d1:lam < 1)
  (i90:1/64 ≤ 1-lam) :
  ∃ b:R→Fin 10,∀ u1 u2 y1 y2:R,
   0 ≤ u1→u1 < u2→0 ≤ y1→0 ≤ y2 →
   y1^2=(1+u1)*(u1+(1-lam))*u1 →
   y2^2=(1+u2)*(u2+(1-lam))*u2 →
   b u1=b u2 →
   0 ≤ L170 lam 1 (((y1+y2)/(u2-u1))^2+(1+lam)-(1+u1)-(1+u2)) 1:=by
 let L:List R:=[(1-lam)/3,1/128,1/64,1/32,1/16,1/8,1/4,1/2,1]
 have f11:L.length=9:=rfl
 refine ⟨λ u↦ ⟨L155 L u,by have:=L47 L u;omega⟩,
  λ u1 u2 y1 y2 n2 d4 f4 f2 t0 z7 a96↦ ?_⟩
 have m2:L155 L u1=L155 L u2:=congrArg Fin.val a96
 have d9:=L69 e4 d1 n2 d4 f4 f2 t0 z7
 set xd:=((y1+y2)/(u2-u1))^2+(1+lam)-(1+u1)-(1+u2)
 have pl:xd=1+(xd-1):=by ring
 rw [pl]
 apply L6 e4 d1
 have t4:∀ a:R,a < u1→u2 ≤ 2*a→2*a ≤ 1→1 ≤ xd-1:=fun a h1 h2 h3 =>
  d9.2.2.2.2 (by linarith) (by linarith)
 rcases L66 m2 with ⟨_,h0'⟩ | ⟨h0g,_,m2⟩
 ·
  have s7:0 < u2:=by linarith
  have d7:=d9.2.1 s7
  have r9:3 ≤ (1-lam)/u2:=by rw [le_div_iff₀ s7];linarith
  linarith
 rcases L66 m2 with ⟨_,g2⟩ | ⟨h1g,_,m2⟩
 · exact t4 (1/256) (by linarith) (by linarith) (by norm_num)
 rcases L66 m2 with ⟨_,e7⟩ | ⟨h2g,_,m2⟩
 · exact t4 (1/128) h1g (by linarith) (by norm_num)
 rcases L66 m2 with ⟨_,z6⟩ | ⟨h3g,_,m2⟩
 · exact t4 (1/64) h2g (by linarith) (by norm_num)
 rcases L66 m2 with ⟨_,h4'⟩ | ⟨h4g,_,m2⟩
 · exact t4 (1/32) h3g (by linarith) (by norm_num)
 rcases L66 m2 with ⟨_,h5'⟩ | ⟨h5g,_,m2⟩
 · exact t4 (1/16) h4g (by linarith) (by norm_num)
 rcases L66 m2 with ⟨_,h6'⟩ | ⟨h6g,_,m2⟩
 · exact t4 (1/8) h5g (by linarith) (by norm_num)
 rcases L66 m2 with ⟨_,h7'⟩ | ⟨h7g,_,m2⟩
 · exact t4 (1/4) h6g (by linarith) (by norm_num)
 rcases L66 m2 with ⟨_,h8'⟩ | ⟨h8g,_,_⟩
 · exact t4 (1/2) h7g (by linarith) (by norm_num)
 · exact d9.2.2.2.1 (by linarith)
lemma L17 {lam:R} (e4:0 < lam) (d1:lam < 1) :
  ∃ b:R→Fin 10,∀ u1 u2 y1 y2:R,
   0 ≤ u1→u1 < u2→0 ≤ y1→0 ≤ y2 →
   y1^2=(1+u1)*(u1+(1-lam))*u1 →
   y2^2=(1+u2)*(u2+(1-lam))*u2 →
   b u1=b u2 →
   0 ≤ L170 lam 1 (((y1+y2)/(u2-u1))^2+(1+lam)-(1+u1)-(1+u2)) 1:=by
 by_cases a45:1-lam < 1/64
 ·
  have aa:0 < 1-lam:=by linarith
  set s:=Real.rpow (1-lam) (1/6:R)
  have cl:0 < s:=Xo aa _
  have qm:s^6=1-lam:=by
   dsimp [s];rw [← Real.rpow_natCast,← Real.rpow_mul aa.le];norm_num
  have tz:s < 1/2:=by
   by_contra h;push Not at h
   have h6:(1/2:R)^6 ≤ s^6:=pow_le_pow_left₀ (by norm_num) h 6
   norm_num at h6;linarith
  exact L5 e4 d1 cl tz qm
 · exact L3 e4 d1 (Wn.mp a45)
def L111 {F:Type*} [Field F] [DecidableEq F]
  {W1 W2:WeierstrassCurve.Affine F} (h:W1=W2):W1.Point ≃+ W2.Point:=by
 subst h;exact AddEquiv.refl _
lemma L60 {F:Type*} [Field F] [DecidableEq F]
  {W1 W2:WeierstrassCurve.Affine F} (h:W1=W2):L111 h 0=0:=by
 subst h;rfl
lemma L62 {F:Type*} [Field F] [DecidableEq F]
  {W1 W2:WeierstrassCurve.Affine F} (h:W1=W2) {x y:F} (kg:W1.Nonsingular x y) :
  L111 h (.some x y kg)=.some x y (h ▸ kg):=by
 subst h;rfl
lemma L8 {root1 e2:ℤ}
  (h1:root1≠0) (h2:e2≠0) (f0:root1≠e2) :
  ∃ b:(RatPoint root1 e2)→Fin 42,
   ∀ P Q:(RatPoint root1 e2),P≠Q→b P=b Q→0 ≤ L174 (P-Q):=by
 classical
 have b4:(root1:ℚ)≠0:=icnz h1
 have c8:(e2:ℚ)≠0:=icnz h2
 have b7:(root1:ℚ)≠(e2:ℚ):=fun h=>f0 (Qo h)
 have w4:(root1:ℝ)≠0:=icnz h1
 have w3:(e2:ℝ)≠0:=icnz h2
 have p4:(root1:ℝ)≠(e2:ℝ):=fun h=>f0 (Qo h)
 have g49:∃  (lam:ℝ) (φ:(RatPoint root1 e2) →+ (L179 lam 1).Point),
   0 < lam∧lam < 1∧Injective φ ∧
   ∀ P:(RatPoint root1 e2),
    match φ P with
    | 0=>P=0
    | .some x _ _=>L174 P=L170 lam 1 x 1:=by
  let toR:(RatPoint root1 e2) →+ (L179 (root1:ℝ) (e2:ℝ)).Point :=
   {
    toFun:=fun P=>match P with
     | 0=>0
     | .some x y h=>.some (x:ℝ) (y:ℝ) <| by
       rw [L39 w4 w3 p4]
       have:=(L39 b4 c8 b7 x y).mp h
       exact_mod_cast this
    map_zero':=rfl
    map_add':=by
     rintro (_ | ⟨x₁,y₁,hP⟩) (_ | ⟨x₂,y₂,hQ⟩)
     · rfl
     ·
      have hL:(0:(RatPoint root1 e2))+.some x₂ y₂ hQ=.some x₂ y₂ hQ:=zero_add _
      change (match (0:(RatPoint root1 e2))+.some x₂ y₂ hQ with | _=>_) =
       (0:(L179 (root1:ℝ) (e2:ℝ)).Point)+_
      rw [hL];exact (zero_add _).symm
     ·
      have hL:.some x₁ y₁ hP+(0:(RatPoint root1 e2))=.some x₁ y₁ hP:=add_zero _
      change (match .some x₁ y₁ hP+(0:(RatPoint root1 e2)) with | _=>_) =
       _+(0:(L179 (root1:ℝ) (e2:ℝ)).Point)
      rw [hL];exact (add_zero _).symm
     by_cases f1:x₁=x₂∧y₁=(ratCurve root1 e2).negY x₂ y₂
     ·
      have q3:(x₁:ℝ)=(x₂:ℝ)∧(y₁:ℝ)=(L179 (root1:ℝ) (e2:ℝ)).negY (x₂:ℝ) (y₂:ℝ):=by
       rw [L152] at f1 ⊢;exact ⟨by rw [f1.1],by rw [f1.2];push_cast;rfl⟩
      rw [Point.add_of_Y_eq f1.1 f1.2,
        Point.add_of_Y_eq q3.1 q3.2]
     have q3:¬ ((x₁:ℝ)=(x₂:ℝ)∧(y₁:ℝ)=(L179 (root1:ℝ) (e2:ℝ)).negY (x₂:ℝ) (y₂:ℝ)):=by
      rintro ⟨hx,hy⟩;rw [L152] at hy
      exact f1 ⟨Z4 hx,by rw [L152];exact Z4 (by simpa using hy)⟩
     rw [QF f1,QF q3]
     have eh:(L179 (root1:ℝ) (e2:ℝ)).slope (x₁:ℝ) (x₂:ℝ) (y₁:ℝ) (y₂:ℝ) =
       (((ratCurve root1 e2).slope x₁ x₂ y₁ y₂:ℚ):ℝ):=by
      by_cases hx:x₁=x₂
      ·
       have hy:y₁≠(ratCurve root1 e2).negY x₂ y₂:=fun h=>f1 ⟨hx,h⟩
       have ef:(y₁:ℝ)≠(L179 (root1:ℝ) (e2:ℝ)).negY (x₂:ℝ) (y₂:ℝ):=fun h=>q3 ⟨by rw [hx],h⟩
       rw [slope_of_Y_ne hx hy,
         slope_of_Y_ne (congrArg _ hx) ef,L152,L152]
       simp only [L179,zero_mul,sub_zero];push_cast;rfl
      ·
       have jz:(x₁:ℝ)≠(x₂:ℝ):=fun h=>hx (Z4 h)
       rw [slope_of_X_ne hx,slope_of_X_ne jz]
       push_cast;rfl
     simp only [Point.some.injEq]
     refine ⟨?_,?_⟩
     · rw [eh];simp only [addX,L179,zero_mul,add_zero];push_cast;ring
     ·
      rw [eh,addY,addY,L152,L152]
      simp only [negAddY,addX,L179,zero_mul,add_zero]
      push_cast;ring }
  have a44:Injective toR:=by
   rintro (_ | ⟨x₁,y₁,_⟩) (_ | ⟨x₂,y₂,_⟩) h
   · rfl
   · simp [toR] at h
   · simp [toR] at h
   ·
    simp only [toR,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Point.some.injEq] at h
    exact (Point.some.injEq ..).mpr ⟨Z4 h.1,Z4 h.2⟩
  have vq:∀ (a b:ℝ),0 < a→a < b →
    ∃ (lam:ℝ) (ψ:(L179 a b).Point →+ (L179 lam 1).Point),
     0 < lam∧lam < 1∧Injective ψ ∧
     ∀ R:(L179 a b).Point,match R with
      | 0=>ψ R=0
      | .some x y h=>∃ x' y' h',ψ R=.some x' y' h'∧L170 a b x 1=L170 lam 1 x' 1:=by
   intro a b ha e5
   have hb:0 < b:=lt_trans ha e5
   set u:ℝ:=(Real.sqrt b)⁻¹
   have hu:u≠0:=Xn (X3.mpr hb).ne'
   have g3:u^2=b⁻¹:=by dsimp [u];rw [Xb,X7 hb.le]
   have gt:u^2*a=a/b:=by rw [g3,div_eq_inv_mul]
   have b88:u^2*b=1:=by rw [g3,inv_mul_cancel₀ hb.ne']
   let ψ0:=L151 (F:=ℝ) ha.ne' hb.ne' e5.ne hu
   have qd:L179 (u^2*a) (u^2*b)=L179 (a/b) 1:=by rw [gt,b88]
   let eψ:=L111 qd
   refine ⟨a/b,eψ.toAddMonoidHom.comp ψ0,Wu ha hb,(div_lt_one hb).mpr e5,
    eψ.injective.comp (L50 ha.ne' hb.ne' e5.ne hu),λ R↦ ?_⟩
   cases R with
   | zero=>simp [ψ0,L151,eψ,L60]
   | some x y h =>
    have e84:=L63 ha.ne' hb.ne' e5.ne hu one_ne_zero (X:=x) (Z:=1)
    have d2:eψ (ψ0 (.some x y h))=.some (u^2*x) (u^3*y) _ :=
     L62 qd _
    refine ⟨u^2*x,u^3*y,_,d2,?_⟩
    rw [← e84,gt,b88]
  have k9:∀ a b:ℝ,L179 a b=L179 b a:=fun a b=>by
   simp only [L179,add_comm,QX]
  have o8:∀ {a b:ℝ} (ha:a≠0) (hb:b≠0) (e5:a≠b),
    Injective (L148 ha hb e5):=by
   intro a b ha hb e5
   rintro (_ | ⟨x₁,y₁,_⟩) (_ | ⟨x₂,y₂,_⟩) h
   · rfl
   · simp [L148] at h
   · simp [L148] at h
   ·
    simp only [L148,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Point.some.injEq] at h
    exact (Point.some.injEq ..).mpr ⟨ZZ.mp h.1,h.2⟩
  have ze:∃ (a b:ℝ) (θ:(L179 (root1:ℝ) (e2:ℝ)).Point →+ (L179 a b).Point),
    0 < a∧a < b∧Injective θ ∧
    ∀ R:(L179 (root1:ℝ) (e2:ℝ)).Point,match R with
     | 0=>θ R=0
     | .some x y h=>∃ x' y' h',θ R=.some x' y' h'∧L170 (root1:ℝ) (e2:ℝ) x 1=L170 a b x' 1:=by
   by_cases oo:(0:ℝ) < (root1:ℝ)∧(0:ℝ) < (e2:ℝ)
   ·
    rcases Q9 p4 with d4 | f8
    ·
     exact ⟨root1,e2,AddMonoidHom.id _,oo.1,d4,injective_id,λ R↦ by
      cases R with | zero=>rfl | some x y h=>exact ⟨x,y,h,rfl,rfl⟩⟩
    let e:=L111 (k9 (root1:ℝ) (e2:ℝ))
    refine ⟨e2,root1,e.toAddMonoidHom,oo.2,f8,e.injective,λ R↦ ?_⟩
    cases R with
    | zero=>exact L60 _
    | some x y h =>
     exact ⟨x,y,_,L62 (k9 (root1:ℝ) (e2:ℝ)) h,
      (L131 root1 e2 x 1).symm⟩
   by_cases zv:(root1:ℝ) < 0∧(root1:ℝ) < (e2:ℝ)
   ·
    let sh:=L148 w4 w3 p4
    have ha:0 < -(root1:ℝ):=by linarith
    have hb:0 < (e2:ℝ)-(root1:ℝ):=by linarith
    rcases Q9 (show -(root1:ℝ)≠(e2:ℝ)-(root1:ℝ) from λ h↦ w3 (by linarith)) with d4 | f8
    ·
     refine ⟨-root1,e2-root1,sh,ha,d4,o8 w4 w3 p4,λ R↦ ?_⟩
     cases R with
     | zero=>rfl
     | some x y h =>
      exact ⟨x-root1,y,_,rfl,by simpa using (L119 w4 w3 p4 one_ne_zero (X:=x) (Z:=1)).symm⟩
    let e:=L111 (k9 (-(root1:ℝ)) ((e2:ℝ)-(root1:ℝ)))
    refine ⟨e2-root1,-root1,e.toAddMonoidHom.comp sh,hb,f8,e.injective.comp (o8 w4 w3 p4),λ R↦ ?_⟩
    cases R with
    | zero=>simp [sh,L148,e,L60]
    | some x y h =>
     refine ⟨x-root1,y,_,L62 (k9 (-(root1:ℝ)) ((e2:ℝ)-(root1:ℝ))) _,?_⟩
     rw [← L131 ((e2:ℝ)-(root1:ℝ)) (-(root1:ℝ)) (x-root1) 1]
     simpa using (L119 w4 w3 p4 one_ne_zero (X:=x) (Z:=1)).symm
   have i27:(e2:ℝ) < 0∧(e2:ℝ) < (root1:ℝ):=by
    rcases Q9 w4 with h1n | h1p <;> rcases Q9 w3 with h2n | h2p <;>
     rcases Q9 p4 with a3 | h21
    · exact absurd ⟨h1n,a3⟩ zv
    · exact ⟨h2n,h21⟩
    · exact absurd ⟨h1n,a3⟩ zv
    · linarith
    · linarith
    · exact ⟨h2n,h21⟩
    · exact absurd ⟨h1p,h2p⟩ oo
    · exact absurd ⟨h1p,h2p⟩ oo
   let e0:=L111 (k9 (root1:ℝ) (e2:ℝ))
   let sh:=(L148 w3 w4 p4.symm).comp e0.toAddMonoidHom
   have ha:0 < -(e2:ℝ):=by linarith
   have hb:0 < (root1:ℝ)-(e2:ℝ):=by linarith
   rcases Q9 (show -(e2:ℝ)≠(root1:ℝ)-(e2:ℝ) from λ h↦ w4 (by linarith)) with d4 | f8
   ·
    refine ⟨-e2,root1-e2,sh,ha,d4,(o8 w3 w4 p4.symm).comp e0.injective,λ R↦ ?_⟩
    cases R with
    | zero =>
     change L148 w3 w4 p4.symm (e0 0)=0
     rw [L60];rfl
    | some x y h =>
     have a60:(L179 (-(e2:ℝ)) ((root1:ℝ)-(e2:ℝ))).Nonsingular (x-e2) y:=by
      rw [L39 ha.ne' hb.ne' d4.ne]
      have b3:=(L39 w4 w3 p4 x y).mp h
      linear_combination b3
     refine ⟨x-e2,y,a60,?_,?_⟩
     ·
      change L148 w3 w4 p4.symm (e0 (.some x y h))=_
      rw [L62 (k9 (root1:ℝ) (e2:ℝ)) h];rfl
     ·
      rw [L131 (e2:ℝ) (root1:ℝ) x 1]
      simpa using (L119 w3 w4 p4.symm one_ne_zero (X:=x) (Z:=1)).symm
   let e1:=L111 (k9 (-(e2:ℝ)) ((root1:ℝ)-(e2:ℝ)))
   refine ⟨root1-e2,-e2,e1.toAddMonoidHom.comp sh,hb,f8,
    e1.injective.comp ((o8 w3 w4 p4.symm).comp e0.injective),λ R↦ ?_⟩
   cases R with
   | zero =>
    change e1 (L148 w3 w4 p4.symm (e0 0))=0
    rw [L60];exact L60 _
   | some x y h =>
    have a60:(L179 ((root1:ℝ)-(e2:ℝ)) (-(e2:ℝ))).Nonsingular (x-e2) y:=by
     rw [L39 hb.ne' ha.ne' f8.ne]
     have b3:=(L39 w4 w3 p4 x y).mp h
     linear_combination b3
    refine ⟨x-e2,y,a60,?_,?_⟩
    ·
     change e1 (L148 w3 w4 p4.symm (e0 (.some x y h)))=_
     rw [L62 (k9 (root1:ℝ) (e2:ℝ)) h]
     exact L62 (k9 (-(e2:ℝ)) ((root1:ℝ)-(e2:ℝ))) _
    ·
     rw [← L131 ((root1:ℝ)-(e2:ℝ)) (-(e2:ℝ)) (x-e2) 1,
       L131 (e2:ℝ) (root1:ℝ) x 1]
     simpa using (L119 w3 w4 p4.symm one_ne_zero (X:=x) (Z:=1)).symm
  obtain ⟨a,b,θ,ha,e5,c68,c67⟩:=ze
  obtain ⟨lam,ψ,e4,d1,c62,c61⟩:=vq a b ha e5
  refine ⟨lam,ψ.comp (θ.comp toR),e4,d1,c62.comp (c68.comp a44),λ P↦ ?_⟩
  cases P with
  | zero =>
   change match ψ (θ (toR 0)) with | 0=>(0:(RatPoint root1 e2))=0 | .some x _ _=>_
   rw [map_zero,map_zero,map_zero]
  | some x y hP =>
   obtain ⟨x1,y1,g2,f94,d32⟩:=c67 (toR (.some x y hP))
   obtain ⟨x2,y2,e7,f92,d31⟩:=c61 (.some x1 y1 g2)
   have f93:(ψ.comp (θ.comp toR)) (.some x y hP)=.some x2 y2 e7:=by
    simp only [AddMonoidHom.comp_apply,f94,f92]
   rw [f93]
   dsimp only [L174]
   exact d32.trans d31
 obtain ⟨lam,φ,e4,d1,c64,c63⟩:=g49
 obtain ⟨b10,d67⟩:=L17 e4 d1
 have d82:(L179 lam 1).Nonsingular 0 0:=by
  rw [L39 e4.ne' one_ne_zero d1.ne];ring
 let T0:(L179 lam 1).Point:=.some 0 0 d82
 have m9:∀ (x y:ℝ) (h:(L179 lam 1).Nonsingular x y),
   x < 1→x≠0→∃ x' y' h',(Point.some x y h)+T0=.some x' y' h'∧1 ≤ x':=by
  intro x y h c4 c5
  have b3:=(L39 e4.ne' one_ne_zero d1.ne x y).mp h
  have nx:0 < x∧x ≤ lam:=by
   have n1:0 ≤ x*(x-lam)*(x-1):=by rw [← b3];exact Q4 y
   constructor
   ·
    by_contra e6;push Not at e6
    have d4:x < 0:=QL e6 c5
    nlinarith [Wa (show x-lam < 0 by linarith) (show x-1 < 0 by linarith)]
   ·
    by_contra f8;push Not at f8
    nlinarith [Z9 (show 0 < x by linarith) (show 0 < x-lam by linarith)]
  have a8:¬ (x=0∧y=(L179 lam 1).negY 0 0):=fun h'=>c5 h'.1
  refine ⟨(L179 lam 1).addX x 0 ((L179 lam 1).slope x 0 y 0),_,_,
   QF a8,?_⟩
  rw [slope_of_X_ne c5,addX,L179]
  have jz:((y-0)/(x-0))^2+0*((y-0)/(x-0)) - -(lam+1)-x-0=lam/x:=by
   simp only [sub_zero,zero_mul,add_zero,XK]
   field_simp [c5];linear_combination b3
  rw [jz,one_le_div nx.1];exact nx.2
 let bucketLeg:(L179 lam 1).Point→Fin 42:=fun R =>
  match R with
  | 0=>⟨0,by decide⟩
  | .some x y h =>
    if c4:1 ≤ x then
     if 0 ≤ y then ⟨2+(b10 (x-1)).1,by omega⟩
     else ⟨12+(b10 (x-1)).1,by omega⟩
    else if c5:x=0 then ⟨1,by decide⟩
    else
     match R+T0 with
     | 0=>⟨1,by decide⟩
     | .some x' y' _ =>
       if 0 ≤ y' then ⟨22+(b10 (x'-1)).1,by omega⟩
       else ⟨32+(b10 (x'-1)).1,by omega⟩
 refine ⟨λ P↦ bucketLeg (φ P),λ P Q hPQ hb↦ ?_⟩
 have jx:∀ (x₁ y₁ x₂ y₂:ℝ) (i6:(L179 lam 1).Nonsingular x₁ y₁) (i4:(L179 lam 1).Nonsingular x₂ y₂),
   1 ≤ x₁→1 ≤ x₂→0 ≤ y₁→0 ≤ y₂→b10 (x₁-1)=b10 (x₂-1) →
   (Point.some x₁ y₁ i6)≠.some x₂ y₂ i4 →
   match (Point.some x₁ y₁ i6)-(.some x₂ y₂ i4) with
   | 0=>False
   | .some xd _ _=>0 ≤ L170 lam 1 xd 1:=by
  intro x₁ y₁ x₂ y₂ i6 i4 c4 f7 f4 f2 ux g29
  have a30:x₁≠x₂:=by
   intro c77;apply g29
   have a4:=(L39 e4.ne' one_ne_zero d1.ne x₁ y₁).mp i6
   have a5:=(L39 e4.ne' one_ne_zero d1.ne x₂ y₂).mp i4
   have f96:y₁=y₂:=by
    rw [c77] at a4
    rcases Zh.mp (a4.trans a5.symm) with h | h <;> linarith
   exact (Point.some.injEq ..).mpr ⟨c77,f96⟩
  have c27:¬ (x₁=x₂∧y₁=(L179 lam 1).negY x₂ ((L179 lam 1).negY x₂ y₂)):=fun h=>a30 h.1
  rw [sub_eq_add_neg,Point.neg_some,QF c27]
  dsimp only
  rw [slope_of_X_ne a30,addX,L152,L179]
  have b93:((y₁ - -y₂)/(x₁-x₂))^2+0*((y₁ - -y₂)/(x₁-x₂)) - -(lam+1)-x₁-x₂ =
    ((y₁+y₂)/((x₂-1)-(x₁-1)))^2+(1+lam)-(1+(x₁-1))-(1+(x₂-1)):=by
   have:((y₁ - -y₂)/(x₁-x₂))^2=((y₁+y₂)/((x₂-1)-(x₁-1)))^2:=by
    rw [div_pow,div_pow];congr 1 <;> ring
   rw [this];ring
  have t0:y₁^2=(1+(x₁-1))*((x₁-1)+(1-lam))*(x₁-1):=by
   have:=(L39 e4.ne' one_ne_zero d1.ne x₁ y₁).mp i6;linarith [show (1+(x₁-1))*((x₁-1)+(1-lam))*(x₁-1)=x₁*(x₁-lam)*(x₁-1) by ring]
  have z7:y₂^2=(1+(x₂-1))*((x₂-1)+(1-lam))*(x₂-1):=by
   have:=(L39 e4.ne' one_ne_zero d1.ne x₂ y₂).mp i4;linarith [show (1+(x₂-1))*((x₂-1)+(1-lam))*(x₂-1)=x₂*(x₂-lam)*(x₂-1) by ring]
  rw [b93]
  rcases Q9 a30 with d4 | f8
  · exact d67 (x₁-1) (x₂-1) y₁ y₂ (by linarith) (by linarith) f4 f2 t0 z7 ux
  have g16:((y₁+y₂)/((x₂-1)-(x₁-1)))^2+(1+lam)-(1+(x₁-1))-(1+(x₂-1)) =
    ((y₂+y₁)/((x₁-1)-(x₂-1)))^2+(1+lam)-(1+(x₂-1))-(1+(x₁-1)):=by
   have:((y₁+y₂)/((x₂-1)-(x₁-1)))^2=((y₂+y₁)/((x₁-1)-(x₂-1)))^2:=by
    rw [div_pow,div_pow];congr 1 <;> ring
   rw [this];ring
  rw [g16]
  exact d67 (x₂-1) (x₁-1) y₂ y₁ (by linarith) (by linarith) f2 f4 z7 t0 ux.symm
 have nt:φ P≠φ Q:=fun h=>hPQ (c64 h)
 have c07:φ (P-Q)≠0:=by rw [map_sub];exact snz nt
 have zg:=c63 (P-Q)
 cases hD:φ (P-Q) with
 | zero=>exact (c07 hD).elim
 | some xd yd hDd =>
  rw [hD] at zg
  rw [zg]
  have pa:φ P - φ Q=.some xd yd hDd:=by rw [← map_sub,hD]
  have d3:(bucketLeg (φ P)).1=(bucketLeg (φ Q)).1:=congrArg Fin.val hb
  have rv:(bucketLeg .zero).1=0:=rfl
  have x6:∀ {x y} (h:(L179 lam 1).Nonsingular x y),1 ≤ x→0 ≤ y →
    (bucketLeg (.some x y h)).1=2+(b10 (x-1)).1:=fun h hx hy=>by
   dsimp only [bucketLeg];rw [Zf hx,Qe hy]
  have x7:∀ {x y} (h:(L179 lam 1).Nonsingular x y),1 ≤ x→¬ 0 ≤ y →
    (bucketLeg (.some x y h)).1=12+(b10 (x-1)).1:=fun h hx hy=>by
   dsimp only [bucketLeg];rw [Zf hx,Qa hy]
  have fw:∀ {x y} (h:(L179 lam 1).Nonsingular x y),¬ 1 ≤ x→x=0 →
    (bucketLeg (.some x y h)).1=1:=fun h c4 c5=>by
   dsimp only [bucketLeg];rw [ZH c4,Zf c5]
  have t1:∀ {x y x' y'} (h:(L179 lam 1).Nonsingular x y) (h':(L179 lam 1).Nonsingular x' y'),
    ¬ 1 ≤ x→x≠0→Point.some x y h+T0=.some x' y' h' →
    (bucketLeg (.some x y h)).1=if 0 ≤ y' then 22+(b10 (x'-1)).1 else 32+(b10 (x'-1)).1:=by
   intro x y x' y' h h' c4 c5 b3
   dsimp only [bucketLeg];rw [ZH c4,ZH c5,b3]
   by_cases ef:0 ≤ y'
   · simp only [Qe ef]
   · simp only [Qa ef]
  have fv:∀ {x y} (h:(L179 lam 1).Nonsingular x y),1 ≤ (bucketLeg (.some x y h)).1:=by
   intro x y h
   by_cases c4:1 ≤ x
   ·
    by_cases hy:0 ≤ y
    · rw [x6 h c4 hy];omega
    · rw [x7 h c4 hy];omega
   by_cases c5:x=0
   · rw [fw h c4 c5]
   ·
    obtain ⟨x',y',h',ea,_⟩:=m9 x y h (not_le.mp c4) c5
    rw [t1 h h' c4 c5 ea];split_ifs <;> omega
  cases hFP:φ P with
  | zero =>
   cases hFQ:φ Q with
   | zero=>exact (nt (hFP.trans hFQ.symm)).elim
   | some x₂ y₂ i4 =>
    rw [hFP,hFQ,rv] at d3
    linarith [fv i4]
  | some x₁ y₁ i6 =>
   cases hFQ:φ Q with
   | zero =>
    rw [hFP,hFQ,rv] at d3
    linarith [fv i6]
   | some x₂ y₂ i4 =>
    rw [hFP,hFQ] at d3 pa nt
    have qa:∀ (a₁ b1 a₂ b2:ℝ) (ga:(L179 lam 1).Nonsingular a₁ b1) (ok:(L179 lam 1).Nonsingular a₂ b2),
      1 ≤ a₁→1 ≤ a₂→b1 < 0→b2 < 0→b10 (a₁-1)=b10 (a₂-1) →
      Point.some a₁ b1 ga - .some a₂ b2 ok=.some xd yd hDd →
      0 ≤ L170 lam 1 xd 1:=by
     intro a₁ b1 a₂ b2 ga ok h27 h24 hb1 hb2 hbe c08
     have wc:(L179 lam 1).Nonsingular a₁ (-b1):=by
      rw [L39 e4.ne' one_ne_zero d1.ne,neg_sq]
      exact (L39 e4.ne' one_ne_zero d1.ne a₁ b1).mp ga
     have wb:(L179 lam 1).Nonsingular a₂ (-b2):=by
      rw [L39 e4.ne' one_ne_zero d1.ne,neg_sq]
      exact (L39 e4.ne' one_ne_zero d1.ne a₂ b2).mp ok
     have e72:-(Point.some a₁ b1 ga)=.some a₁ (-b1) wc:=by
      rw [Point.neg_some];simp only [L152]
     have e71:-(Point.some a₂ b2 ok)=.some a₂ (-b2) wb:=by
      rw [Point.neg_some];simp only [L152]
     have ja:(Point.some a₁ (-b1) wc)-(.some a₂ (-b2) wb) =
       -(Point.some xd yd hDd):=by
      rw [← e72,← e71,← c08];abel
     have a63:(Point.some a₁ (-b1) wc)≠.some a₂ (-b2) wb:=by
      intro h;rw [h,sub_self] at ja
      have:(Point.some xd yd hDd)=0:=neg_eq_zero.mp ja.symm
      exact absurd this (by simp)
     have mx:=jx a₁ (-b1) a₂ (-b2) wc wb h27 h24 (by linarith) (by linarith) hbe a63
     rw [ja,Point.neg_some] at mx
     exact mx
    by_cases c4:1 ≤ x₁ <;> by_cases f7:1 ≤ x₂
    ·
     have f01:=(b10 (x₁-1)).2
     have f00:=(b10 (x₂-1)).2
     by_cases f4:0 ≤ y₁ <;> by_cases f2:0 ≤ y₂
     ·
      rw [x6 i6 c4 f4,x6 i4 f7 f2] at d3
      have ec:b10 (x₁-1)=b10 (x₂-1):=Fin.ext (by omega)
      have mx:=jx x₁ y₁ x₂ y₂ i6 i4 c4 f7 f4 f2 ec nt
      rwa [pa] at mx
     · rw [x6 i6 c4 f4,x7 i4 f7 f2] at d3;omega
     · rw [x7 i6 c4 f4,x6 i4 f7 f2] at d3;omega
     ·
      rw [x7 i6 c4 f4,x7 i4 f7 f2] at d3
      have ec:b10 (x₁-1)=b10 (x₂-1):=Fin.ext (by omega)
      exact qa x₁ y₁ x₂ y₂ i6 i4 c4 f7 (not_le.mp f4) (not_le.mp f2) ec pa
    exfalso
    have h29:2 ≤ (bucketLeg (.some x₁ y₁ i6)).1∧(bucketLeg (.some x₁ y₁ i6)).1 ≤ 21:=by
     have:=(b10 (x₁-1)).2
     by_cases f4:0 ≤ y₁
     · rw [x6 i6 c4 f4];omega
     · rw [x7 i6 c4 f4];omega
    by_cases o5:x₂=0
    · rw [fw i4 f7 o5] at d3;omega
    ·
     obtain ⟨x',y',h',ea,_⟩:=m9 x₂ y₂ i4 (not_le.mp f7) o5
     rw [t1 i4 h' f7 o5 ea] at d3
     split_ifs at d3 <;> omega
    exfalso
    have h25:2 ≤ (bucketLeg (.some x₂ y₂ i4)).1∧(bucketLeg (.some x₂ y₂ i4)).1 ≤ 21:=by
     have:=(b10 (x₂-1)).2
     by_cases f2:0 ≤ y₂
     · rw [x6 i4 f7 f2];omega
     · rw [x7 i4 f7 f2];omega
    by_cases ap:x₁=0
    · rw [fw i6 c4 ap] at d3;omega
    ·
     obtain ⟨x',y',h',ea,_⟩:=m9 x₁ y₁ i6 (not_le.mp c4) ap
     rw [t1 i6 h' c4 ap ea] at d3
     split_ifs at d3 <;> omega
    by_cases ap:x₁=0
    ·
     by_cases o5:x₂=0
     ·
      exfalso;apply nt
      have a4:=(L39 e4.ne' one_ne_zero d1.ne x₁ y₁).mp i6
      have a5:=(L39 e4.ne' one_ne_zero d1.ne x₂ y₂).mp i4
      rw [ap] at a4;rw [o5] at a5
      have a29:y₁=0:=by nlinarith
      have f97:y₂=0:=by nlinarith
      exact (Point.some.injEq ..).mpr ⟨ap.trans o5.symm,a29.trans f97.symm⟩
     ·
      exfalso
      obtain ⟨x',y',h',ea,_⟩:=m9 x₂ y₂ i4 (not_le.mp f7) o5
      rw [fw i6 c4 ap,t1 i4 h' f7 o5 ea] at d3
      split_ifs at d3 <;> omega
    by_cases o5:x₂=0
    ·
     exfalso
     obtain ⟨x',y',h',ea,_⟩:=m9 x₁ y₁ i6 (not_le.mp c4) ap
     rw [t1 i6 h' c4 ap ea,fw i4 f7 o5] at d3
     split_ifs at d3 <;> omega
    obtain ⟨x₁',y₁',pf,wt,yg⟩:=m9 x₁ y₁ i6 (not_le.mp c4) ap
    obtain ⟨x₂',y₂',pe,ws,yf⟩:=m9 x₂ y₂ i4 (not_le.mp f7) o5
    have kb:(Point.some x₁' y₁' pf) -
      (.some x₂' y₂' pe)=.some xd yd hDd:=by
     rw [← wt,← ws];abel_nf;exact pa
    have zd:(Point.some x₁' y₁' pf)≠.some x₂' y₂' pe:=by
     intro h;rw [← wt,← ws] at h;exact nt (add_right_cancel h)
    rw [t1 i6 pf c4 ap wt,t1 i4 pe f7 o5 ws] at d3
    have f01:=(b10 (x₁'-1)).2
    have f00:=(b10 (x₂'-1)).2
    by_cases mj:0 ≤ y₁' <;> by_cases eo:0 ≤ y₂'
    ·
     rw [Qe mj,Qe eo] at d3
     have ec:b10 (x₁'-1)=b10 (x₂'-1):=Fin.ext (by omega)
     have mx:=jx x₁' y₁' x₂' y₂' pf pe yg yf mj eo ec zd
     rwa [kb] at mx
    · rw [Qe mj,Qa eo] at d3;omega
    · rw [Qa mj,Qe eo] at d3;omega
    ·
     rw [Qa mj,Qa eo] at d3
     have ec:b10 (x₁'-1)=b10 (x₂'-1):=Fin.ext (by omega)
     exact qa x₁' y₁' x₂' y₂' pf pe yg yf (not_le.mp mj) (not_le.mp eo) ec kb
noncomputable def L149 (t:R):R:=t^2-t+1/6
lemma L71 (t:R):L149 (1-t)=L149 t:=by
 dsimp [L149];ring
lemma L56 {c:ℕ} [NeZero c] :
  ∑ r:ZMod c,L149 ((r.val:R)/(c:R))=1/(6*(c:R)):=by
 have hc:0 < c:=NeZero.pos c
 have ei:(c:R)≠0:=ncnz hc.ne'
 have a95:∑ r:ZMod c,L149 ((r.val:R)/(c:R)) =
   ∑ k∈Finset.range c,L149 ((k:R)/(c:R)):=by
  refine sum_bij (λ r _↦ r.val) (λ r _↦ ZN.mpr (ZK r))
   (λ a _ b _ h↦ Wp c h) (λ k hk↦ ⟨(k:ZMod c),mem_univ _,
    ZMod.val_natCast_of_lt (ZN.mp hk)⟩) (λ _ _↦ rfl)
 rw [a95]
 have tf:∀ m:ℕ,6*(∑ k∈Finset.range m,((k:R)^2)) =
   (m:R)*((m:R)-1)*(2*(m:R)-1):=by
  intro m;induction m with
  | zero=>simp
  | succ m ih =>
   rw [sum_range_succ,mul_add,ih]
   push_cast;ring
 have qe:∀ m:ℕ,2*(∑ k∈Finset.range m,(k:R)) =
   (m:R)*((m:R)-1):=by
  intro m;induction m with
  | zero=>simp
  | succ m ih =>
   rw [sum_range_succ,mul_add,ih]
   push_cast;ring
 have c05:∑ k∈Finset.range c,((k:R)^2) =
   (c:R)*((c:R)-1)*(2*(c:R)-1)/6:=by
  linarith [tf c]
 have a46:∑ k∈Finset.range c,(k:R)=(c:R)*((c:R)-1)/2:=by
  linarith [qe c]
 have cz:∑ k∈Finset.range c,L149 ((k:R)/(c:R)) =
   (∑ k∈Finset.range c,(k:R)^2)/(c:R)^2 -
   (∑ k∈Finset.range c,(k:R))/(c:R)+(c:R)/6:=by
  simp only [L149,sum_add_distrib,sum_sub_distrib,div_pow,
   ← Finset.sum_div,sum_const,card_range,nsmul_eq_mul]
  ring
 rw [cz,c05,a46]
 field_simp [ei];ring
lemma L90 (c:ℕ) [NeZero c]:(-1:ZMod c).val=c-1:=by
 have hc:0 < c:=NeZero.pos c
 have h:(-1:ZMod c)=((c-1:ℕ):ZMod c):=by
  rw [Zn hc,cast_one,ZMod.natCast_self,zero_sub]
 rw [h,ZMod.val_natCast_of_lt (by omega)]
lemma L21 {c:ℕ} [NeZero c] (r:ZMod c) :
  2*L149 ((r.val:R)/(c:R)) -
   L149 (((r+1).val:R)/(c:R)) -
   L149 (((r-1).val:R)/(c:R)) =
  (if r=0 then 2/(c:R) else 0)-2/(c:R)^2:=by
 have hc:0 < c:=NeZero.pos c
 have ei:(c:R)≠0:=ncnz hc.ne'
 by_cases uv:c=1
 ·
  subst uv
  have yw:r=0:=Subsingleton.elim r 0
  subst yw
  have h0:(0:ZMod 1).val=0:=XN.mp (ZK _)
  have h1:((0:ZMod 1)+1).val=0:=XN.mp (ZK _)
  have h2:((0:ZMod 1)-1).val=0:=XN.mp (ZK _)
  rw [Qe rfl,h0,h1,h2]
  norm_num [L149]
 have hc2:2 ≤ c:=by omega
 have:Fact (1 < c):=⟨by omega⟩
 by_cases yw:r=0
 ·
  subst yw
  have ci:((0:ZMod c).val:R)=0:=by simp
  have b8:(((0:ZMod c)+1).val:R)=1:=by
   rw [zero_add,ZMod.val_one c];simp
  have vm:(((0:ZMod c)-1).val:R)=(c:R)-1:=by
   rw [zero_sub,L90 c,Zn hc];simp
  rw [Qe rfl,ci,b8,vm]
  dsimp [L149];field_simp [ei];ring
 rw [Qa yw]
 have b6:0 < r.val:=Qk (λ h↦ yw ((W3 r).mp h))
 have d4:r.val < c:=ZK r
 have vm:((r-1).val:R)=(r.val:R)-1:=by
  have h1:r-1=((r.val-1:ℕ):ZMod c):=by
   rw [Zn b6];simp
  rw [h1,ZMod.val_natCast_of_lt (by omega),Zn b6];simp
 by_cases c92:r.val+1=c
 ·
  have b8:((r+1).val:R)=0:=by
   have h1:r+1=((r.val+1:ℕ):ZMod c):=by simp
   rw [h1,c92,ZMod.natCast_self];simp
  have hrc:(r.val:R)=(c:R)-1:=by
   have:(r.val:R)+1=(c:R):=by exact_mod_cast c92
   linarith
  rw [b8,vm,hrc]
  dsimp [L149];field_simp [ei];ring
 have b8:((r+1).val:R)=(r.val:R)+1:=by
  have h1:r+1=((r.val+1:ℕ):ZMod c):=by simp
  rw [h1,ZMod.val_natCast_of_lt (by omega)];push_cast;rfl
 rw [b8,vm]
 dsimp [L149];field_simp [ei];ring
lemma L34 {c N:ℕ} [NeZero c] (f:Fin N→ZMod c) :
  (N:R)^2/(6*(c:R)^2) ≤
   ∑ i:Fin N,∑ j:Fin N,L149 (((f i-f j).val:R)/(c:R)):=by
 have hc:0 < c:=NeZero.pos c
 have ei:(c:R)≠0:=ncnz hc.ne'
 have b55:(0:R) < (c:R):=Zm.mpr hc
 let K:ZMod c→R:=fun r=>L149 ((r.val:R)/(c:R))
 let n:ZMod c→R:=fun k=>((univ.filter λ i:Fin N↦ f i=k).card:R)
 let d:ZMod c→R:=fun k=>n k-(N:R)/(c:R)
 have c94:∑ k:ZMod c,n k=(N:R):=by
  have v7:∑ k:ZMod c,(univ.filter λ i:Fin N↦ f i=k).card=N:=by
   have:=X4 (f:=f) (s:=univ) (t:=univ)
    (λ i _↦ mem_univ _)
   simpa using this.symm
  dsimp only [n]
  exact_mod_cast v7
 have yr:∑ k:ZMod c,d k=0:=by
  simp only [d,sum_sub_distrib,c94,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  field_simp [ei];ring
 have a78:∑ i:Fin N,∑ j:Fin N,K (f i-f j) =
   ∑ k:ZMod c,∑ l:ZMod c,n k*n l*K (k-l):=by
  have h1:∀ k:ZMod c,∑ l:ZMod c,n k*n l*K (k-l) =
    ∑ i∈univ.filter (λ i:Fin N↦ f i=k),
     ∑ l:ZMod c,n l*K (k-l):=by
   intro k
   rw [sum_const,nsmul_eq_mul,mul_sum]
   apply Qc rfl;intro l _;ring
  have h2:∀ (k:ZMod c) (i:Fin N),f i=k →
    ∑ l:ZMod c,n l*K (k-l)=∑ j:Fin N,K (f i-f j):=by
   intro k i hi
   rw [hi]
   trans ∑ l:ZMod c,∑ j∈univ.filter (λ j:Fin N↦ f j=l),K (k-l)
   · apply Qc rfl;intro l _;rw [sum_const,nsmul_eq_mul]
   trans ∑ l:ZMod c,∑ j∈univ.filter (λ j:Fin N↦ f j=l),K (k-f j)
   ·
    apply Qc rfl;intro l _
    apply Qc rfl;intro j hj
    rw [(Qd.mp hj).2]
   · exact Za (λ _ _↦ mem_univ _) _
  calc
   ∑ i:Fin N,∑ j:Fin N,K (f i-f j)
    = ∑ k:ZMod c,∑ i∈univ.filter (λ i:Fin N↦ f i=k),∑ j:Fin N,K (f i-f j) :=
     (Za (λ _ _↦ mem_univ _) _).symm
   _ = ∑ k:ZMod c,∑ i∈univ.filter (λ i:Fin N↦ f i=k),∑ l:ZMod c,n l*K (k-l):=by
     apply Qc rfl;intro k _
     apply Qc rfl;intro i hi
     exact (h2 k i (Qd.mp hi).2).symm
   _ = ∑ k:ZMod c,∑ l:ZMod c,n k*n l*K (k-l):=by
     apply Qc rfl;intro k _;exact (h1 k).symm
 have e46:∀ a:ZMod c,∑ l:ZMod c,K (a-l)=1/(6*(c:R)):=by
  intro a
  rw [← L56 (c:=c)]
  exact sum_equiv (Equiv.subLeft a) _ _ (λ _↦ rfl)
 have c99:∀ b:ZMod c,∑ k:ZMod c,K (k-b)=1/(6*(c:R)):=by
  intro b
  rw [← L56 (c:=c)]
  exact sum_equiv (Equiv.subRight b) _ _ (λ _↦ rfl)
 have q8:∑ k:ZMod c,∑ l:ZMod c,n k*n l*K (k-l) =
   (N:R)^2/(6*(c:R)^2)+∑ k:ZMod c,∑ l:ZMod c,d k*d l*K (k-l):=by
  have hnk:∀ k:ZMod c,n k=(N:R)/(c:R)+d k:=fun k=>by dsimp [d];ring
  have wr:∑ k:ZMod c,∑ l:ZMod c,n k*n l*K (k-l) =
    ((N:R)/(c:R))^2*(∑ k:ZMod c,∑ l:ZMod c,K (k-l)) +
    ((N:R)/(c:R))*(∑ k:ZMod c,d k*(∑ l:ZMod c,K (k-l))) +
    ((N:R)/(c:R))*(∑ l:ZMod c,d l*(∑ k:ZMod c,K (k-l))) +
    ∑ k:ZMod c,∑ l:ZMod c,d k*d l*K (k-l):=by
   have h1:∀ k l:ZMod c,n k*n l*K (k-l) =
     ((N:R)/(c:R))^2*K (k-l) +
     ((N:R)/(c:R))*(d k*K (k-l)) +
     ((N:R)/(c:R))*(d l*K (k-l)) +
     d k*d l*K (k-l):=fun k l=>by rw [hnk k,hnk l];ring
   simp only [h1,sum_add_distrib]
   have ha:∑ k:ZMod c,∑ l:ZMod c,((N:R)/(c:R))^2*K (k-l) =
     ((N:R)/(c:R))^2*∑ k:ZMod c,∑ l:ZMod c,K (k-l):=by
    rw [mul_sum];apply Qc rfl;intro k _;rw [mul_sum]
   have hb:∑ k:ZMod c,∑ l:ZMod c,((N:R)/(c:R))*(d k*K (k-l)) =
     ((N:R)/(c:R))*∑ k:ZMod c,d k*∑ l:ZMod c,K (k-l):=by
    simp only [← mul_sum]
   have hc':∑ k:ZMod c,∑ l:ZMod c,((N:R)/(c:R))*(d l*K (k-l)) =
     ((N:R)/(c:R))*∑ l:ZMod c,d l*∑ k:ZMod c,K (k-l):=by
    rw [Xs];simp only [← mul_sum]
   rw [ha,hb,hc']
  rw [wr]
  simp only [e46,c99,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
   ← sum_mul,yr,zero_mul,mul_zero,add_zero]
  field_simp [ei]
 let T:ZMod c→R:=fun k=>∑ t∈Finset.range (k.val+1),d (t:ZMod c)
 have b53:∀   k:ZMod c,d k=T k-T (k-1):=by
  intro k
  by_cases ae:k=0
  ·
   subst ae
   have hT0:T 0=d 0:=by dsimp [T];simp
   have g93:T (0-1)=0:=by
    dsimp [T]
    rw [zero_sub,L90 c,Ws hc]
    have a95:∑ t∈Finset.range c,d (t:ZMod c)=∑ x:ZMod c,d x:=by
     symm
     refine sum_bij (λ r _↦ r.val) (λ r _↦ ZN.mpr (ZK r))
      (λ a _ b _ h↦ Wp c h) (λ m hm↦ ⟨(m:ZMod c),mem_univ _,
       ZMod.val_natCast_of_lt (ZN.mp hm)⟩) (λ r _↦ by simp)
    rw [a95,yr]
   rw [hT0,g93,sub_zero]
  have b6:0 < k.val:=Qk (λ h↦ ae ((W3 k).mp h))
  have g52:(k-1).val+1=k.val:=by
   have h1:k-1=((k.val-1:ℕ):ZMod c):=by rw [Zn b6];simp
   rw [h1,ZMod.val_natCast_of_lt (by have:=ZK k;omega)]
   omega
  dsimp [T]
  rw [g52,sum_range_succ,ZMod.natCast_zmod_val];ring
 have g19:∑ k:ZMod c,∑ l:ZMod c,d k*d l*K (k-l) =
   ∑ k:ZMod c,∑ l:ZMod c,T k*T l*(2*K (k-l)-K (k-l+1)-K (k-l-1)):=by
  have yt:∀ (g:ZMod c→R),∑ k:ZMod c,g (k-1)=∑ k:ZMod c,g k:=fun g =>
   sum_equiv (Equiv.subRight (1:ZMod c)) _ _ (λ _↦ rfl)
  have ez:∀ l:ZMod c,∑ k:ZMod c,(T k-T (k-1))*K (k-l) =
    ∑ k:ZMod c,T k*(K (k-l)-K (k-l+1)):=by
   intro l
   simp only [sub_mul,sum_sub_distrib]
   have h1:∑ k:ZMod c,T (k-1)*K (k-l)=∑ k:ZMod c,T k*K (k-l+1):=by
    rw [← yt (λ k↦ T k*K (k-l+1))]
    apply Qc rfl;intro k _;congr 2;abel
   rw [h1,← sum_sub_distrib]
   apply Qc rfl;intro k _;ring
  have ey:∀ k:ZMod c,∑ l:ZMod c,(T l-T (l-1))*(K (k-l)-K (k-l+1)) =
    ∑ l:ZMod c,T l*(2*K (k-l)-K (k-l+1)-K (k-l-1)):=by
   intro k
   simp only [sub_mul,sum_sub_distrib]
   have h1:∑ l:ZMod c,T (l-1)*(K (k-l)-K (k-l+1)) =
     ∑ l:ZMod c,T l*(K (k-l-1)-K (k-l)):=by
    rw [← yt (λ l↦ T l*(K (k-l-1)-K (k-l)))]
    apply Qc rfl;intro l _
    have ha:k-(l-1)-1=k-l:=by abel
    have hb:k-(l-1)=k-l+1:=by abel
    rw [ha,hb]
   rw [h1,← sum_sub_distrib]
   apply Qc rfl;intro l _;ring
  calc
   ∑ k:ZMod c,∑ l:ZMod c,d k*d l*K (k-l)
    = ∑ l:ZMod c,d l*∑ k:ZMod c,(T k-T (k-1))*K (k-l):=by
     rw [Xs];apply Qc rfl;intro l _
     rw [mul_sum];apply Qc rfl;intro k _;rw [b53 k];ring
   _ = ∑ l:ZMod c,d l*∑ k:ZMod c,T k*(K (k-l)-K (k-l+1)):=by
     apply Qc rfl;intro l _;rw [ez l]
   _ = ∑ k:ZMod c,T k*∑ l:ZMod c,(T l-T (l-1))*(K (k-l)-K (k-l+1)):=by
     simp only [mul_sum];rw [Xs]
     apply Qc rfl;intro k _
     apply Qc rfl;intro l _;rw [b53 l];ring
   _ = ∑ k:ZMod c,T k*∑ l:ZMod c,T l*(2*K (k-l)-K (k-l+1)-K (k-l-1)):=by
     apply Qc rfl;intro k _;rw [ey k]
   _ = ∑ k:ZMod c,∑ l:ZMod c,T k*T l*(2*K (k-l)-K (k-l+1)-K (k-l-1)):=by
     apply Qc rfl;intro k _;rw [mul_sum]
     apply Qc rfl;intro l _;ring
 have h43:0 ≤ ∑ k:ZMod c,∑ l:ZMod c,d k*d l*K (k-l):=by
  rw [g19]
  have g51:∀ k l:ZMod c,
    T k*T l*(2*K (k-l)-K (k-l+1)-K (k-l-1)) =
    (if k=l then (2/(c:R))*T k^2 else 0)-(2/(c:R)^2)*(T k*T l):=by
   intro k l
   have h1:=L21 (c:=c) (k-l)
   dsimp only [K]
   rw [h1]
   by_cases hkl:k=l
   · subst hkl;simp only [sub_self,↓reduceIte];ring
   ·
    have a8:k-l≠0:=snz hkl
    simp only [Qa a8,Qa hkl];ring
  simp only [g51,sum_sub_distrib,Finset.sum_ite_eq,mem_univ,↓reduceIte]
  have c11:∑ k:ZMod c,∑ l:ZMod c,(2/(c:R)^2)*(T k*T l) =
    (2/(c:R)^2)*(∑ k:ZMod c,T k)^2:=by
   rw [sq (∑ k:ZMod c,T k),sum_mul,mul_sum]
   apply Qc rfl;intro k _
   rw [mul_sum,mul_sum]
  rw [c11]
  set Tbar:R:=(∑ k:ZMod c,T k)/(c:R)
  have g05:(2/(c:R))*∑ k:ZMod c,(T k-Tbar)^2 =
    (∑ k:ZMod c,(2/(c:R))*T k^2)-(2/(c:R)^2)*(∑ k:ZMod c,T k)^2:=by
   have wr:∑ k:ZMod c,(T k-Tbar)^2 =
     (∑ k:ZMod c,T k^2)-2*Tbar*(∑ k:ZMod c,T k)+(c:R)*Tbar^2:=by
    have:∀ k:ZMod c,(T k-Tbar)^2=T k^2-2*Tbar*T k+Tbar^2:=fun k=>by ring
    simp only [this,sum_add_distrib,sum_sub_distrib,← mul_sum,
     sum_const,card_univ,ZMod.card,nsmul_eq_mul]
   rw [wr,← mul_sum]
   dsimp [Tbar];field_simp [ei];ring
  rw [← g05]
  exact Q6 (by positivity) (Xx λ k _↦ Q4 _)
 change (N:R)^2/(6*(c:R)^2) ≤ ∑ i:Fin N,∑ j:Fin N,K (f i-f j)
 rw [a78,q8]
 linarith
lemma L112 (e1 e2:Z):L163 e2 e1=L163 e1 e2:=by
 dsimp [L163];ring
lemma L101 (e1 e2:Z):L163 (-e1) (e2-e1)=L163 e1 e2:=by
 dsimp [L163];ring
lemma L135 (e1 e2:ℤ) (p:ℕ) (X Z:ℤ) :
  L169 e2 e1 p X Z=L169 e1 e2 p X Z:=by
 dsimp only [L169]
 have e85:∀ n:ℕ,L168 e2 e1 n (X,Z)=L168 e1 e2 n (X,Z) :=
  λ n↦ L132 e1 e2 (X,Z) n
 simp only [e85,L112]
lemma L42 (a b c:Z):Int.gcd (a-c*b) b=Int.gcd a b:=by
 apply ZY
 ·
  refine Xr ?_ (Qf _ _)
  have h1:=Qn (a-c*b) b
  have h2:=Qf (a-c*b) b
  have h3:(Int.gcd (a-c*b) b:Z)∣(a-c*b)+c*b :=
   QH h1 (dvd_mul_r h2 c)
  simpa using h3
 ·
  refine Xr ?_ (Qf _ _)
  have h1:=Qn a b
  have h2:=Qf a b
  exact QV h1 (dvd_mul_r h2 c)
lemma L126 (e1 e2:ℤ) (p:ℕ) (X Z:ℤ) :
  L169 (-e1) (e2-e1) p (X-e1*Z) Z=L169 e1 e2 p X Z:=by
 dsimp only [L169]
 have nl:∀   n:ℕ,
   Int.gcd (L168 (-e1) (e2-e1) n (X-e1*Z,Z)).1
       (L168 (-e1) (e2-e1) n (X-e1*Z,Z)).2 =
   Int.gcd (L168 e1 e2 n (X,Z)).1 (L168 e1 e2 n (X,Z)).2:=by
  intro n
  rw [L124]
  exact L42 _ _ _
 simp only [nl,L101]
lemma L127 {F:Type*} [Field F] (a b:F):L179 a b=L179 b a:=by
 simp only [L179,add_comm,QX]
lemma L164 {e1 e2:Z} (p:ℕ) (P:(RatPoint e1 e2)) :
  lamP e2 e1 p (L111 (L127 (e1:Q) (e2:Q)) P)=lamP e1 e2 p P:=by
 cases P with
 | zero =>
  change lamP e2 e1 p (L111 _ 0)=lamP e1 e2 p 0
  rw [L60];rfl
 | some x y h =>
  rw [L62]
  exact L135 e1 e2 p x.num (x.den:Z)
lemma L61 (x:Q) (c:Z) :
  (x-(c:Q)).num=x.num-c*(x.den:Z)∧(x-(c:Q)).den=x.den:=by
 have j3:Nat.Coprime (x.num-c*(x.den:Z)).natAbs x.den:=by
  have h1:Int.gcd (x.num-c*(x.den:Z)) (x.den:Z)=Int.gcd x.num (x.den:Z) :=
   L42 x.num (x.den:Z) c
  have h2:Int.gcd x.num (x.den:Z)=1:=by simpa [Int.gcd] using x.reduced
  rw [h2] at h1
  simpa [Int.gcd,Nat.Coprime] using h1
 have oy:(x.den:Q)≠0:=ncnz x.den_pos.ne'
 have hq:x-(c:Q)=((x.num-c*(x.den:Z):Z):Q)/(x.den:Q):=by
  calc
   x-(c:Q)=(x.num:Q)/(x.den:Q)-(c:Q):=by rw [Qm x]
   _ = ((x.num-c*(x.den:Z):Z):Q)/(x.den:Q):=by push_cast;field_simp [oy]
 have v6:(x-(c:Q)).num*(x.den:Z)=(x.num-c*(x.den:Z))*((x-(c:Q)).den:Z):=by
  have h1:=Qm (x-(c:Q))
  have kd:((x-(c:Q)).num:Q)/((x-(c:Q)).den:Q) =
    ((x.num-c*(x.den:Z):Z):Q)/(x.den:Q):=by rw [h1,hq]
  have n9:((x-(c:Q)).den:Q)≠0:=ncnz (x-(c:Q)).den_pos.ne'
  have y8:((x-(c:Q)).num:Q)*(x.den:Q) =
    ((x.num-c*(x.den:Z):Z):Q)*((x-(c:Q)).den:Q):=by
   field_simp [n9,oy] at kd;linarith
  exact_mod_cast y8
 have wy:(x-(c:Q)).den=x.den:=by
  have z8:(x-(c:Q)).num.natAbs*x.den=(x.num-c*(x.den:Z)).natAbs*(x-(c:Q)).den:=by
   have:=congrArg natAbs v6
   simpa only [natAbs_mul,natAbs_natCast] using this
  have g2:(x-(c:Q)).den∣(x-(c:Q)).num.natAbs*x.den :=
   ⟨(x.num-c*(x.den:Z)).natAbs,by linarith⟩
  have e7:x.den∣(x.num-c*(x.den:Z)).natAbs*(x-(c:Q)).den :=
   ⟨(x-(c:Q)).num.natAbs,by linarith⟩
  exact ZY (((x-(c:Q)).reduced.symm).dvd_of_dvd_mul_left g2)
   (j3.symm.dvd_of_dvd_mul_left e7)
 have na:(x-(c:Q)).num=x.num-c*(x.den:Z):=by
  rw [wy] at v6
  exact mul_right_cancel₀ (natCast_ne_zero.mpr x.den_pos.ne') v6
 exact ⟨na,wy⟩
lemma L150 {e1 e2:Z} (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2) (p:ℕ)
  (P:(RatPoint e1 e2)) :
  let b4:(e1:Q)≠0:=icnz h1
  let c8:(e2:Q)≠0:=icnz h2
  let b7:(e1:Q)≠(e2:Q):=fun h=>a3 (Qo h)
  have d2:L179 (-(e1:Q)) ((e2:Q)-(e1:Q))=L179 ((-e1:Z):Q) ((e2-e1:Z):Q):=by
   push_cast;rfl
  lamP (-e1) (e2-e1) p (L111 d2 (L148 b4 c8 b7 P))=lamP e1 e2 p P:=by
 intro b4 c8 b7 d2
 cases P with
 | zero =>
  change lamP (-e1) (e2-e1) p (L111 d2 0)=lamP e1 e2 p 0
  rw [L60];rfl
 | some x y h =>
  change lamP (-e1) (e2-e1) p (L111 d2 (.some (x-(e1:Q)) y _))=_
  rw [L62]
  dsimp only [lamP]
  obtain ⟨na,wy⟩:=L61 x e1
  rw [na,wy]
  exact L126 e1 e2 p x.num (x.den:Z)
lemma L32 {p:ℕ} [Fact p.Prime] {a b:Z} (e5:a-b≠0) (ha:a≠0) (hb:b≠0) :
  min (vN p a.natAbs) (vN p b.natAbs) ≤ vN p (a-b).natAbs:=by
 set k:=min (vN p a.natAbs) (vN p b.natAbs)
 have ii:(p:Z)^k∣a:=by
  have h1:p^k∣a.natAbs:=(dvd_iff_ord (inaz ha)).mpr minLeft
  exact indm (by simpa using h1)
 have bz:(p:Z)^k∣b:=by
  have h1:p^k∣b.natAbs:=(dvd_iff_ord (inaz hb)).mpr minRight
  exact indm (by simpa using h1)
 have g68:p^k∣(a-b).natAbs:=by
  have:=QV ii bz
  exact_mod_cast indp (by simpa using this)
 exact (dvd_iff_ord (inaz e5)).mp g68
lemma L55 {e1 e2:Z} {p:ℕ} [Fact p.Prime]
  (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  (q7:∀ q:ℕ,q.Prime→¬ ((q:Z)^2∣e1∧(q:Z)^2∣e2)) :
  ∃ (e₁' e₂':Z) (φ:(RatPoint e1 e2) →+ (RatPoint e₁' e₂')),
   e₁'≠0∧e₂'≠0∧e₁'≠e₂'∧Injective φ ∧
   L163 e₁' e₂'=L163 e1 e2 ∧
   (∀ P,lamP e₁' e₂' p (φ P)=lamP e1 e2 p P) ∧
   vN p e₁'.natAbs=vN p e₂'.natAbs ∧
   vN p e₁'.natAbs ≤ vN p (e₁'-e₂').natAbs ∧
   vN p e₁'.natAbs ≤ 1 ∧
   (p=2→ vN 2 e₁'.natAbs=1→2 ≤ vN 2 (e₁'-e₂').natAbs):=by
 have hp:p.Prime:=Fact.out
 have b4:(e1:Q)≠0:=icnz h1
 have c8:(e2:Q)≠0:=icnz h2
 have b7:(e1:Q)≠(e2:Q):=fun h=>a3 (Qo h)
 have nm:∀ {a b:Z} (ha:a≠0) (hb:b≠0) (e5:a≠b),
   (¬ ((p:Z)^2∣a∧(p:Z)^2∣b)) →
   vN p a.natAbs=vN p b.natAbs →
   vN p a.natAbs ≤ vN p (a-b).natAbs →
   vN p a.natAbs ≤ 1∧(p=2→ vN 2 a.natAbs=1→2 ≤ vN 2 (a-b).natAbs):=by
  intro a b ha hb e5 f5 r2 dk
  have b8:vN p a.natAbs ≤ 1:=by
   by_contra d7;push Not at d7
   have ii:(p:Z)^2∣a:=by
    have:=(dvd_iff_ord (inaz ha)).mpr d7
    exact indm (by simpa using this)
   have bz:(p:Z)^2∣b:=by
    have:=(dvd_iff_ord (inaz hb)).mpr (r2 ▸ d7)
    exact indm (by simpa using this)
   exact f5 ⟨ii,bz⟩
  refine ⟨b8,λ n8 g06↦ ?_⟩
  subst n8
  have j18:vN 2 b.natAbs=1:=r2.symm.trans g06
  have ii:(2:Z)∣a:=indm ((dvd_iff_ord (p:=2) (n:=1) (inaz ha)).mpr (by omega))
  have bz:(2:Z)∣b:=indm ((dvd_iff_ord (p:=2) (n:=1) (inaz hb)).mpr (by omega))
  have wf:¬ (4:Z)∣a:=fun hd=>by
   have:=(dvd_iff_ord (p:=2) (n:=2) (inaz ha)).mp (indp (show ((2^2:ℕ):Z)∣a by norm_num;exact hd))
   omega
  have g32:¬ (4:Z)∣b:=fun hd=>by
   have:=(dvd_iff_ord (p:=2) (n:=2) (inaz hb)).mp (indp (show ((2^2:ℕ):Z)∣b by norm_num;exact hd))
   omega
  obtain ⟨a',rfl⟩:=ii;obtain ⟨b',rfl⟩:=bz
  have h51:a' % 2≠0:=fun h=>wf (by obtain ⟨k,hk⟩:=Z7 h;exact ⟨k,by linarith⟩)
  have h50:b' % 2≠0:=fun h=>g32 (by obtain ⟨k,hk⟩:=Z7 h;exact ⟨k,by linarith⟩)
  have hd4:((2^2:ℕ):Z)∣2*a'-2*b':=by
   have:(2:Z)∣a'-b':=Z7 (by omega)
   obtain ⟨k,hk⟩:=this;exact ⟨k,by push_cast;linarith⟩
  exact (dvd_iff_ord (inaz (snz e5))).mp (indp hd4)
 have o8:∀ {a b:Q} (ha:a≠0) (hb:b≠0) (e5:a≠b),
   Injective (L148 ha hb e5):=by
  intro a b ha hb e5
  rintro (_ | ⟨x1,y1,_⟩) (_ | ⟨x2,y2,_⟩) h
  · rfl
  · simp [L148] at h
  · simp [L148] at h
  ·
   simp only [L148,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Point.some.injEq] at h
   exact (Point.some.injEq ..).mpr ⟨ZZ.mp h.1,h.2⟩
 set v1:=vN p e1.natAbs
 set v2:=vN p e2.natAbs
 set v12:=vN p (e1-e2).natAbs
 by_cases d28:v1 ≤ v12∧v2 ≤ v12
 ·
  have r2:v1=v2:=by
   apply Q7
   ·
    have h:=L32 (p:=p) (a:=e1) (b:=e1-e2) (by simpa using h2) h1 (snz a3)
    have h':min v1 v12 ≤ v2:=by simpa [v1,v2,v12] using h
    omega
   ·
    have h:=L32 (p:=p) (a:=e2) (b:=e2-e1) (by rw [Xj];exact h1) h2 (snz a3.symm)
    rw [Xj,show (e2-e1).natAbs=(e1-e2).natAbs by rw [show e2-e1=-(e1-e2) by ring,natAbs_neg]] at h
    have h':min v2 v12 ≤ v1:=h
    omega
  obtain ⟨b8,n8⟩:=nm h1 h2 a3 (q7 p hp) r2 d28.1
  exact ⟨e1,e2,AddMonoidHom.id _,h1,h2,a3,injective_id,rfl,λ _↦ rfl,r2,d28.1,b8,n8⟩
 by_cases oe:v1 ≤ v2∧v12 ≤ v2
 ·
  have d2:L179 (-(e1:Q)) ((e2:Q)-(e1:Q))=L179 ((-e1:Z):Q) ((e2-e1:Z):Q):=by push_cast;rfl
  let φ:=(L111 d2).toAddMonoidHom.comp (L148 b4 c8 b7)
  have ha:-e1≠0:=Ql.mpr h1
  have hb:e2-e1≠0:=snz a3.symm
  have e5:-e1≠e2-e1:=fun h=>h2 (by linarith)
  have a49:¬ ((p:Z)^2∣-e1∧(p:Z)^2∣e2-e1):=by
   rintro ⟨g2,e7⟩
   have a4:(p:Z)^2∣e1:=X5.mp g2
   have a5:(p:Z)^2∣e2:=by simpa using QH e7 a4
   exact q7 p hp ⟨a4,a5⟩
  have mn:vN p ((-e1)-(e2-e1)).natAbs=v2:=by
   rw [show (-e1)-(e2-e1)=-e2 by ring,natAbs_neg]
  have pu:vN p (-e1).natAbs=v1:=by rw [natAbs_neg]
  have a40:vN p (e2-e1).natAbs=v12:=by
   rw [show e2-e1=-(e1-e2) by ring,natAbs_neg]
  have r2:vN p (-e1).natAbs=vN p (e2-e1).natAbs:=by
   rw [pu,a40]
   apply Q7
   ·
    have h:=L32 (p:=p) (a:=e1) (b:=e2) (snz a3) h1 h2
    have h':min v1 v2 ≤ v12:=h
    omega
   ·
    have h:=L32 (p:=p) (a:=e2) (b:=e2-e1) (by rw [Xj];exact h1) h2 (snz a3.symm)
    rw [Xj,show (e2-e1).natAbs=(e1-e2).natAbs by rw [show e2-e1=-(e1-e2) by ring,natAbs_neg]] at h
    have h':min v2 v12 ≤ v1:=h
    omega
  have dk:vN p (-e1).natAbs ≤ vN p ((-e1)-(e2-e1)).natAbs:=by
   rw [pu,mn];exact oe.1
  obtain ⟨b8,n8⟩:=nm ha hb e5 a49 r2 dk
  exact ⟨-e1,e2-e1,φ,ha,hb,e5,(L111 d2).injective.comp (o8 b4 c8 b7),
   L101 e1 e2,λ P↦ L150 h1 h2 a3 p P,r2,dk,b8,n8⟩
 have m3:v2 ≤ v1∧v12 ≤ v1:=by omega
 let e0:=L111 (L127 (e1:Q) (e2:Q))
 have d2:L179 (-(e2:Q)) ((e1:Q)-(e2:Q))=L179 ((-e2:Z):Q) ((e1-e2:Z):Q):=by push_cast;rfl
 let φ:=((L111 d2).toAddMonoidHom.comp (L148 c8 b4 b7.symm)).comp e0.toAddMonoidHom
 have ha:-e2≠0:=Ql.mpr h2
 have hb:e1-e2≠0:=snz a3
 have e5:-e2≠e1-e2:=fun h=>h1 (by linarith)
 have a49:¬ ((p:Z)^2∣-e2∧(p:Z)^2∣e1-e2):=by
  rintro ⟨g2,e7⟩
  have a5:(p:Z)^2∣e2:=X5.mp g2
  have a4:(p:Z)^2∣e1:=by simpa using QH e7 a5
  exact q7 p hp ⟨a4,a5⟩
 have mn:vN p ((-e2)-(e1-e2)).natAbs=v1:=by
  rw [show (-e2)-(e1-e2)=-e1 by ring,natAbs_neg]
 have pu:vN p (-e2).natAbs=v2:=by rw [natAbs_neg]
 have a40:vN p (e1-e2).natAbs=v12:=rfl
 have r2:vN p (-e2).natAbs=vN p (e1-e2).natAbs:=by
  rw [pu,a40]
  apply Q7
  ·
   have h:=L32 (p:=p) (a:=e1) (b:=e2) (snz a3) h1 h2
   omega
  ·
   have h:=L32 (p:=p) (a:=e1) (b:=e1-e2) (by simpa using h2) h1 (snz a3)
   have h':min v1 v12 ≤ v2:=by simpa [v1,v2,v12] using h
   omega
 have dk:vN p (-e2).natAbs ≤ vN p ((-e2)-(e1-e2)).natAbs:=by
  rw [pu,mn];exact m3.1
 obtain ⟨b8,n8⟩:=nm ha hb e5 a49 r2 dk
 refine ⟨-e2,e1-e2,φ,ha,hb,e5,
  ((L111 d2).injective.comp (o8 c8 b4 b7.symm)).comp e0.injective,
  (L101 e2 e1).trans (L112 e1 e2),λ P↦ ?_,r2,dk,b8,n8⟩
 change lamP (-e2) (e1-e2) p (L111 d2 (L148 c8 b4 b7.symm (e0 P)))=lamP e1 e2 p P
 rw [L150 h2 h1 a3.symm p (e0 P),L164 p P]
lemma L57 {N:ℕ} (f:Fin N→ZMod 2 × ZMod 2)
  (w:ZMod 2 × ZMod 2→R) (a33:w (1,0)=w (1,1))
  (d1:0 ≤ w (0,0)+w (0,1)-2*w (1,0))
  (b43:w (0,1) ≤ w (0,0)) :
  (N:R)^2/4*(w (0,0)+w (0,1)+2*w (1,0)) ≤
   ∑ i:Fin N,∑ j:Fin N,w (f i-f j):=by
 let c:ZMod 2 × ZMod 2→R:=fun g=>((univ.filter λ i:Fin N↦ f i=g).card:R)
 set c0:=c (0,0);set c1:=c (0,1);set c2:=c (1,0);set c3:=c (1,1)
 have e47:∀ F:ZMod 2→R,∑ x:ZMod 2,F x=F 0+F 1:=fun F=>by
  rw [show (univ:Finset (ZMod 2))={0,1} by decide]
  simp
 have oc:∀ F:ZMod 2 × ZMod 2→R,
   ∑ g:ZMod 2 × ZMod 2,F g=F (0,0)+F (0,1)+F (1,0)+F (1,1):=by
  intro F;rw [Fintype.sum_prod_type]
  simp only [e47];ring
 have c96:c0+c1+c2+c3=(N:R):=by
  have v7:∑ g:ZMod 2 × ZMod 2,(univ.filter λ i:Fin N↦ f i=g).card=N:=by
   have:=X4 (f:=f) (s:=univ) (t:=univ)
    (λ i _↦ mem_univ _)
   simpa using this.symm
  have h4:∑ g:ZMod 2 × ZMod 2,c g=c0+c1+c2+c3:=oc c
  rw [← h4];dsimp only [c];exact_mod_cast v7
 have a78:∑ i:Fin N,∑ j:Fin N,w (f i-f j) =
   ∑ g:ZMod 2 × ZMod 2,∑ h:ZMod 2 × ZMod 2,c g*c h*w (g-h):=by
  have h1:∀ g:ZMod 2 × ZMod 2,∑ h:ZMod 2 × ZMod 2,c g*c h*w (g-h) =
    ∑ i∈univ.filter (λ i:Fin N↦ f i=g),
     ∑ h:ZMod 2 × ZMod 2,c h*w (g-h):=by
   intro g;rw [sum_const,nsmul_eq_mul,mul_sum]
   apply Qc rfl;intro h _;ring
  have h2:∀ (g:ZMod 2 × ZMod 2) (i:Fin N),f i=g →
    ∑ h:ZMod 2 × ZMod 2,c h*w (g-h)=∑ j:Fin N,w (f i-f j):=by
   intro g i hi;rw [hi]
   trans ∑ h:ZMod 2 × ZMod 2,∑ j∈univ.filter (λ j:Fin N↦ f j=h),w (g-h)
   · apply Qc rfl;intro h _;rw [sum_const,nsmul_eq_mul]
   trans ∑ h:ZMod 2 × ZMod 2,∑ j∈univ.filter (λ j:Fin N↦ f j=h),w (g-f j)
   ·
    apply Qc rfl;intro h _
    apply Qc rfl;intro j hj;rw [(Qd.mp hj).2]
   · exact Za (λ _ _↦ mem_univ _) _
  calc
   ∑ i:Fin N,∑ j:Fin N,w (f i-f j)
    = ∑ g:ZMod 2 × ZMod 2,∑ i∈univ.filter (λ i:Fin N↦ f i=g),
      ∑ j:Fin N,w (f i-f j) :=
     (Za (λ _ _↦ mem_univ _) _).symm
   _ = ∑ g:ZMod 2 × ZMod 2,∑ i∈univ.filter (λ i:Fin N↦ f i=g),
      ∑ h:ZMod 2 × ZMod 2,c h*w (g-h):=by
     apply Qc rfl;intro g _
     apply Qc rfl;intro i hi
     exact (h2 g i (Qd.mp hi).2).symm
   _ = ∑ g:ZMod 2 × ZMod 2,∑ h:ZMod 2 × ZMod 2,c g*c h*w (g-h):=by
     apply Qc rfl;intro g _;exact (h1 g).symm
 have cz:∑ g:ZMod 2 × ZMod 2,∑ h:ZMod 2 × ZMod 2,c g*c h*w (g-h) =
   (1/4:R)*((w (0,0)+w (0,1)+2*w (1,0))*(c0+c1+c2+c3)^2 +
    (w (0,0)+w (0,1)-2*w (1,0))*(c0+c1-c2-c3)^2 +
    (w (0,0)-w (0,1))*(c0-c1+c2-c3)^2 +
    (w (0,0)-w (0,1))*(c0-c1-c2+c3)^2):=by
  have i8:∀ a b:ZMod 2,a-b=a+b:=fun a b=>by fin_cases a <;> fin_cases b <;> decide
  simp only [oc]
  have h11:((1:ZMod 2)-1)=0:=sub_self _
  have oo:((0:ZMod 2)-1)=1:=by decide
  have h10:((1:ZMod 2)-0)=1:=by decide
  have h00:((0:ZMod 2)-0)=0:=by decide
  simp only [Prod.mk_sub_mk,h00,oo,h10,h11,a33]
  dsimp only [c0,c1,c2,c3]
  ring
 rw [a78,cz,c96]
 nlinarith [Q4 (c0+c1-c2-c3),Q4 (c0-c1+c2-c3),Q4 (c0-c1-c2+c3)]
noncomputable def L121 (p:ℕ) [Fact p.Prime]:(Qˣ⧸L154) →* Multiplicative (ZMod 2) :=
 QuotientGroup.lift L154
  {
   toFun:=fun u=>Multiplicative.ofAdd ((vQ p (u:Q):Z):ZMod 2)
   map_one':=by simp
   map_mul':=fun a b=>by
    rw [Units.val_mul,vQ_mul a.ne_zero b.ne_zero]
    simp [ofAdd_add] }
  (λ   u hu↦ by
   obtain ⟨r,hr⟩:=hu
   have d3:(u:Q)=(r:Q)*(r:Q):=by
    have:=congrArg (Units.val (α:=Q)) hr;simpa [sq] using this.symm
   change Multiplicative.ofAdd ((vQ p (u:Q):Z):ZMod 2)=1
   rw [d3,vQ_mul r.ne_zero r.ne_zero]
   have h0:((vQ p (r:Q)+vQ p (r:Q):Z):ZMod 2)=0:=by
    have h20:(2:ZMod 2)=0:=by decide
    rw [← two_mul];push_cast;rw [h20,zero_mul]
   rw [h0];rfl)
lemma L38 (p:ℕ) [Fact p.Prime] {q:Q} (hq:q≠0) :
  Multiplicative.toAdd (L121 p (L172 q))=((vQ p q:Z):ZMod 2):=by
 simp only [L172,ZH hq,L121,QuotientGroup.lift_mk]
 rfl
noncomputable def L123 {e1 e2:ℚ} (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  (p:ℕ) [Fact p.Prime]:(L179 e1 e2).Point →+ ZMod 2 × ZMod 2 where
 toFun P:=(Multiplicative.toAdd (L121 p (L156 e1 e2 P).1),
       Multiplicative.toAdd (L121 p (L156 e1 e2 P).2))
 map_zero':=by simp [L156]
 map_add' P Q:=by
  rw [L107 h1 h2 a3 P Q]
  simp only [Prod.fst_mul,Prod.snd_mul,map_mul,toAdd_mul,Prod.mk_add_mk]
lemma L27 {e1 e2:Q} (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  (p:ℕ) [Fact p.Prime] (P:(L179 e1 e2).Point) :
  L123 h1 h2 a3 p (2•P)=(0,0):=by
 have h20:(2:ZMod 2)=0:=by decide
 rw [map_nsmul]
 apply Prod.ext
 ·
  change 2•(L123 h1 h2 a3 p P).1=0
  rw [nsmul_eq_mul,cast_ofNat,h20,zero_mul]
 ·
  change 2•(L123 h1 h2 a3 p P).2=0
  rw [nsmul_eq_mul,cast_ofNat,h20,zero_mul]
lemma L76 {e1 e2:ℤ} {p:ℕ} [Fact p.Prime]
  (a4:e1≠0) (a5:e2≠0) (a3:e1≠e2)
  (b8:vN p e1.natAbs=1) (k8:vN p e2.natAbs=1)
  (ew:1 ≤ vN p (e1-e2).natAbs)
  (b37:p=2→2 ≤ vN 2 (e1-e2).natAbs)
  {N:ℕ} (P:Fin N→(RatPoint e1 e2)) (hP:Injective P) :
  ((N:R)^2/48-(N:R)/12)*(vN p (L163 e1 e2).natAbs:R)*log (p:R) ≤
   ∑ i:Fin N,∑ j∈univ.filter (·≠i),lamP e1 e2 p (P i-P j):=by
 have hp:p.Prime:=Fact.out
 have gq:0 ≤ log (p:R):=Qr (by exact_mod_cast hp.one_lt.le)
 have b4:(e1:ℚ)≠0:=icnz a4
 have c8:(e2:ℚ)≠0:=icnz a5
 have b7:(e1:ℚ)≠(e2:ℚ):=fun h=>a3 (Qo h)
 set m:ℕ:=vN p (e1-e2).natAbs-1
 have br:vN p (e1-e2).natAbs=m+1:=by omega
 set a:ℕ:=if p=2 then 4 else 0
 have iy:vN p 16=a:=by
  by_cases h2:p=2
  · subst h2;dsimp [a];rw [show (16:ℕ)=2^4 by norm_num,Xf]
  ·
   dsimp [a];rw [Qa h2]
   apply vN_zero
   intro hd;have:=hp.dvd_of_dvd_pow (show p∣2^4 by simpa using hd)
   exact h2 ((QQ hp prime_two).mp this)
 have ig:vN p (L163 e1 e2).natAbs=2*m+6+a:=by
  have hD:(L163 e1 e2).natAbs=16*e1.natAbs^2*e2.natAbs^2*(e1-e2).natAbs^2:=by
   dsimp [L163];simp only [natAbs_mul,natAbs_pow];norm_num
  have g6:e1.natAbs≠0:=inaz a4
  have r6:e2.natAbs≠0:=inaz a5
  have o1:(e1-e2).natAbs≠0:=inaz (snz a3)
  have u7:∀ {n:ℕ},n≠0→ vN p (n^2)=2*vN p n:=fun hn=>by
   rw [sq,vN_mul hn hn];omega
  rw [hD,vN_mul (mnz (mnz (by norm_num) (pnz 2 g6)) (pnz 2 r6)) (pnz 2 o1),
    vN_mul (mnz (by norm_num) (pnz 2 g6)) (pnz 2 r6),
    vN_mul (by norm_num) (pnz 2 g6),
    iy,u7 g6,u7 r6,u7 o1,b8,k8,br]
  omega
 have d15:(p:ℤ)∣e1:=indm (by simpa using (dvd_iff_ord (p:=p) (n:=1) (inaz a4)).mpr (by omega))
 have g24:(p:ℤ)∣e2:=indm (by simpa using (dvd_iff_ord (p:=p) (n:=1) (inaz a5)).mpr (by omega))
 have dy:∀ {X Z:ℤ},¬ (p:ℤ)∣X →
   ∀ n:ℕ,¬ (p:ℤ)∣(L168 e1 e2 n (X,Z)).1 ∧
    vN p (Int.gcd (L168 e1 e2 n (X,Z)).1 (L168 e1 e2 n (X,Z)).2)=0:=by
  intro X Z hX n
  induction n with
  | zero =>
   simp only [L130]
   refine ⟨hX,vN_zero (λ hd↦ hX ((natCast_dvd_natCast.mpr hd).trans (Qn X Z)))⟩
  | succ k ih =>
   rw [L129]
   set Xk:=(L168 e1 e2 k (X,Z)).1
   set Zk:=(L168 e1 e2 k (X,Z)).2
   have hF:¬ (p:ℤ)∣dupF e1 e2 Xk Zk:=by
    intro hd
    have d12:Prime (p:ℤ):=Zd.mp hp
    have m6:(p:ℤ)∣Xk^2-e1*e2*Zk^2:=d12.dvd_of_dvd_pow (by simpa [dupF] using hd)
    have f0:(p:ℤ)∣e1*e2*Zk^2:=dvd_mul_l (dvd_mul_l d15 e2) _
    have hX2:(p:ℤ)∣Xk^2:=by simpa using QH m6 f0
    exact ih.1 (d12.dvd_of_dvd_pow hX2)
   exact ⟨hF,vN_zero (λ hd↦ hF ((natCast_dvd_natCast.mpr hd).trans (Qn _ _)))⟩
 have bs:∀ {X Z:ℤ} (hZ:Z≠0) (B:ℕ),
   let p1:=L171 e1 e2 (X,Z)
   let g1:=Int.gcd p1.1 p1.2
   vN p g1 ≤ B →
   (p1.2=0∨¬ (p:ℤ)∣(p1.1/(g1:ℤ))) →
   limUnder atTop (λ n:ℕ↦ (4:R)^(-(n:ℤ)) *
    (vN p (Int.gcd (L168 e1 e2 n (X,Z)).1 (L168 e1 e2 n (X,Z)).2):R)) ≤ (B:R)/4:=by
  intro X Z hZ B p1 g1 kp y4
  have p6:=L14 (p:=p) a4 a5 a3 (Or.inr hZ) (X:=X) (Z:=Z)
  have cw:g1≠0:=by
   have a8:=L99 b4 c8 b7 (Or.inr (icnz hZ)) (X:=(X:ℚ)) (Z:=(Z:ℚ))
   have hm:=L142 (castRingHom ℚ) e1 e2 X Z 1
   simp only [L129,L130,coe_castRingHom] at hm
   rw [hm] at a8
   have qz:p1.1≠0∨p1.2≠0:=by
    rcases a8 with h | h <;> [left;right] <;> exact λ h0↦ h (by simp [p1,h0])
   exact (Zg.mpr qz).ne'
  have v8:∀ k:ℕ,
    (4:R)^(-((k+1:ℕ):ℤ)) *
     (vN p (Int.gcd (L168 e1 e2 (k+1) (X,Z)).1 (L168 e1 e2 (k+1) (X,Z)).2):R) ≤
    (B:R)/4:=by
   intro k
   have tl:L168 e1 e2 (k+1) (X,Z)=L168 e1 e2 k p1:=by
    clear y4 p6 kp cw
    induction k with
    | zero=>simp [L129,L130,p1]
    | succ j ih=>rw [L129,ih,← L129]
   rw [tl]
   set A1:ℤ:=p1.1/(g1:ℤ)
   set B1:ℤ:=p1.2/(g1:ℤ)
   have ff:p1=((g1:ℤ)*A1,(g1:ℤ)*B1):=by
    ext
    · exact (Qp (Qn p1.1 p1.2)).symm
    · exact (Qp (Qf p1.1 p1.2)).symm
   rw [ff,L59]
   set qk:=L168 e1 e2 k (A1,B1)
   have d48:Int.gcd ((g1:ℤ)^4^k*qk.1) ((g1:ℤ)^4^k*qk.2) =
     g1^4^k*Int.gcd qk.1 qk.2:=by
    have b6:0 ≤ (g1:ℤ)^4^k:=QA (Int.natCast_nonneg g1) _
    have h1:Int.gcd ((g1:ℤ)^4^k*qk.1) ((g1:ℤ)^4^k*qk.2) =
      ((g1:ℤ)^4^k).natAbs*Int.gcd qk.1 qk.2:=Int.gcd_mul_left _ _ _
    rw [h1,natAbs_pow,natAbs_natCast]
   rw [d48]
   have e56:vN p (Int.gcd qk.1 qk.2)=0:=by
    rcases y4 with f6 | sz
    ·
     have sw:B1=0:=by dsimp [B1];rw [f6];simp
     have b08:A1.natAbs=1:=by
      have hg1:g1=p1.1.natAbs:=by dsimp [g1];rw [f6,Int.gcd_zero_right]
      have hm:(g1:ℤ)*A1=p1.1:=Qp (Qn p1.1 p1.2)
      have of:=congrArg natAbs hm
      rw [natAbs_mul,natAbs_natCast,hg1] at of
      have c24:p1.1.natAbs≠0:=by rwa [← hg1]
      exact Zx (Qk c24) (by simpa using of)
     have qn:qk=(A1^4^k,0):=by dsimp [qk];rw [sw,L115]
     rw [qn,Int.gcd_zero_right,natAbs_pow,b08,one_pow]
     simp
    · exact (dy sz k).2
   have c17:Int.gcd qk.1 qk.2≠0:=by
    rcases y4 with f6 | sz
    ·
     have sw:B1=0:=by dsimp [B1];rw [f6];simp
     have ib:A1≠0:=by
      intro h0
      have hm:(g1:ℤ)*A1=p1.1:=Qp (Qn p1.1 p1.2)
      have g25:p1.1=0:=by rw [← hm,h0,mul_zero]
      exact cw (by dsimp [g1];rw [g25,f6];rfl)
     have qn:qk=(A1^4^k,0):=by dsimp [qk];rw [sw,L115]
     rw [qn,Int.gcd_zero_right]
     exact inaz (pnz _ ib)
    · exact Zg.mpr (Or.inl (λ h0↦ (dy sz k).1 (h0 ▸ QM _))) |>.ne'
   have b97:vN p (g1^4^k*Int.gcd qk.1 qk.2)=4^k*vN p g1:=by
    rw [vN_mul (pnz _ cw) c17,e56,add_zero]
    have a55:∀ n:ℕ,vN p (g1^n)=n*vN p g1:=by
     intro n;induction n with
     | zero=>simp
     | succ j ihj=>rw [Zy,vN_mul (pnz _ cw) cw,ihj];ring
    exact a55 (4^k)
   rw [b97,cast_mul,cast_pow,cast_ofNat]
   have h17:(4:R)^(-((k+1:ℕ):ℤ))*((4:R)^k*(vN p g1:R)) =
     (vN p g1:R)/4:=by
    rw [zpow_neg,zpow_natCast,Zy]
    field_simp [pnz k (by norm_num:(4:R)≠0)]
   rw [h17]
   have:(vN p g1:R) ≤ (B:R):=by exact_mod_cast kp
   linarith
  exact Xw p6 (Filter.eventually_atTop.mpr ⟨1,λ n hn↦ by
   obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le' hn
   exact v8 k⟩)
 let w:ZMod 2 × ZMod 2→R:=fun g =>
  if g=(0,0) then ((2*m+6+a:R)/12)*log (p:R)
  else if g=(0,1) then ((2*m+a:R)/12)*log (p:R)
  else (((a:R)-(m:R))/12)*log (p:R)
 let f:(RatPoint e1 e2) →+ ZMod 2 × ZMod 2:=L123 b4 c8 b7 p
 have yy:∀  Q:(RatPoint e1 e2),Q≠0→w (f Q) ≤ lamP e1 e2 p Q:=by
  intro Q hQ0
  cases Q with
  | zero=>exact (hQ0 rfl).elim
  | some x y hQ =>
   set X:ℤ:=x.num
   set Z:ℤ:=(x.den:ℤ)
   have f6:Z≠0:=natCast_ne_zero.mpr x.den_pos.ne'
   have j3:IsCoprime X Z:=isCoprime_iff_gcd_eq_one.mpr (by simpa [X,Z,Int.gcd] using x.reduced)
   have jj:lamP e1 e2 p (.some x y hQ) =
     -(1/2:R)*limUnder atTop (λ n:ℕ↦ (4:R)^(-(n:ℤ)) *
      (vN p (Int.gcd (L168 e1 e2 n (X,Z)).1 (L168 e1 e2 n (X,Z)).2):R))*log (p:R) +
     (1/2:R)*(vN p Z.natAbs:R)*log (p:R) +
     (1/12:R)*((2*m+6+a:ℕ):R)*log (p:R):=by
    dsimp only [lamP,L169];rw [ig]
   have a98:0 ≤ (1/2:R)*(vN p Z.natAbs:R)*log (p:R):=by positivity
   by_cases qt:(p:ℤ)∣X
   ·
    have fd:¬ (p:ℤ)∣Z:=fun hd =>
     (Zd.mp hp).not_isUnit (j3.isUnit_of_dvd' qt hd)
    have tx:vN p Z.natAbs=0 :=
     vN_zero (λ hd↦ fd (indm hd))
    have ob :
      let p1:=L171 e1 e2 (X,Z)
      let g1:=Int.gcd p1.1 p1.2
      p1.2=0∨¬ (p:ℤ)∣(p1.1/(g1:ℤ)):=by
     intro p1 g1
     have k4:=L37 a4 a5 a3 hQ 1
     simp only [L129,L130,pow_one] at k4
     cases h2Q:(2:ℕ)•Point.some x y hQ with
     | zero=>rw [h2Q] at k4;exact Or.inl k4.2
     | some x2 y2 hQ2 =>
      rw [h2Q] at k4
      rcases k4 with ⟨hZ2,c79⟩
      right
      have hf2:f (.some x2 y2 hQ2)=(0,0):=by
       rw [← h2Q];exact L27 b4 c8 b7 p _
      intro b51
      have us:0 < g1:=Zg.mpr (Or.inr hZ2)
      have e98:IsCoprime (p1.1/(g1:ℤ)) (p1.2/(g1:ℤ)):=by
       rw [isCoprime_iff_gcd_eq_one]
       have h1:=Qp (Qn p1.1 p1.2)
       have h2:=Qp (Qf p1.1 p1.2)
       have h3:Int.gcd ((g1:ℤ)*(p1.1/(g1:ℤ))) ((g1:ℤ)*(p1.2/(g1:ℤ))) =
         g1*Int.gcd (p1.1/(g1:ℤ)) (p1.2/(g1:ℤ)):=by
        rw [Int.gcd_mul_left,natAbs_natCast]
       rw [h1,h2] at h3
       exact Zx us (by simpa [g1] using h3.symm)
      have d21:¬ (p:ℤ)∣(p1.2/(g1:ℤ)):=fun hd =>
       (Zd.mp hp).not_isUnit (e98.isUnit_of_dvd' b51 hd)
      have tt:x2=((p1.1/(g1:ℤ):ℤ):ℚ)/((p1.2/(g1:ℤ):ℤ):ℚ):=by
       have h1:=Qp (Qn p1.1 p1.2)
       have h2:=Qp (Qf p1.1 p1.2)
       have g61:((g1:ℤ):ℚ)≠0:=icnz (natCast_ne_zero.mpr us.ne')
       have h09:((p1.2/(g1:ℤ):ℤ):ℚ)≠0:=by
        intro h0;apply hZ2;rw [← h2,Int.cast_eq_zero.mp h0,mul_zero]
       calc
        x2=(p1.1:ℚ)/(p1.2:ℚ):=c79
        _ = (((g1:ℤ)*(p1.1/(g1:ℤ)):ℤ):ℚ)/(((g1:ℤ)*(p1.2/(g1:ℤ)):ℤ):ℚ):=by rw [h1,h2]
        _ = ((p1.1/(g1:ℤ):ℤ):ℚ)/((p1.2/(g1:ℤ):ℤ):ℚ):=by push_cast;field_simp [g61,h09]
      have c57:p1.2/(g1:ℤ)≠0:=fun h0=>hZ2 (by rw [← Qp (Qf p1.1 p1.2),h0,mul_zero])
      have g10:vQ p ((p1.2/(g1:ℤ):ℤ):ℚ)=0:=by
       rw [vQ_int,vZ]
       exact_mod_cast vN_zero (λ hd↦ d21 (indm hd))
      by_cases o5:x2=0
      ·
       have cx:(f (.some x2 y2 hQ2)).2=1:=by
        simp only [f,L123,AddMonoidHom.coe_mk,ZeroHom.coe_mk,L156,Qe o5]
        rw [L38 p (Ql.mpr b4),vQ_neg]
        have r8:vQ p (e1:ℚ)=1:=by
         rw [vQ_int,vZ,b8];rfl
        rw [r8];rfl
       rw [hf2] at cx;exact absurd cx (by decide)
      have ib:p1.1/(g1:ℤ)≠0:=fun h0=>o5 (by rw [tt,h0];simp)
      have g11:1 ≤ vN p (p1.1/(g1:ℤ)).natAbs :=
       ord_pos_of_dvd (inaz ib) (indp b51)
      have er:1 ≤ vQ p x2:=by
       rw [tt,vQ_div (icnz ib) (icnz c57),
         g10,sub_zero,vQ_int,vZ]
       exact_mod_cast g11
      by_cases a36:vQ p x2=1
      ·
       have ut:(f (.some x2 y2 hQ2)).1=1:=by
        dsimp only [f,L123,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
        rw [L24 hQ2 o5,L38 p o5,a36];rfl
       rw [hf2] at ut;exact absurd ut (by decide)
      have a35:2 ≤ vQ p x2:=by omega
      have r8:vQ p (e1:ℚ)=1:=by
       rw [vQ_int,vZ,b8];rfl
      have ep:x2-(e1:ℚ)≠0:=by
       intro h;have g00:x2=e1:=Qq.mp h
       rw [g00,r8] at a35;omega
      have ps:vQ p (x2-(e1:ℚ))=1:=by
       have:=vQ_add_min (p:=p) (q:=x2) (r:=-(e1:ℚ))
        (by simpa [sub_eq_add_neg] using ep) o5 (Ql.mpr b4)
        (by rw [vQ_neg,r8];omega)
       rw [vQ_neg,r8] at this
       simpa [sub_eq_add_neg,QB (by omega:(1:ℤ) ≤ vQ p x2)] using this
      have cx:(f (.some x2 y2 hQ2)).2=1:=by
       simp only [f,L123,AddMonoidHom.coe_mk,ZeroHom.coe_mk,L156,
        Qa o5,Qa (ZT.mp ep)]
       rw [L38 p ep,ps];rfl
      rw [hf2] at cx;exact absurd cx (by decide)
    by_cases wa:(p:ℤ)^2∣X
    ·
     have d51:f (.some x y hQ)=(0,1)∨(f (.some x y hQ)).1=1:=by
      by_cases c5:x=0
      ·
       left
       simp only [f,L123,AddMonoidHom.coe_mk,ZeroHom.coe_mk,L156,Qe c5]
       rw [L38 p (mnz b4 c8),
         L38 p (Ql.mpr b4),vQ_mul b4 c8,vQ_neg]
       have py:vQ p (e1:ℚ)=1:=by rw [vQ_int,vZ,b8];rfl
       have n5:vQ p (e2:ℚ)=1:=by rw [vQ_int,vZ,k8];rfl
       rw [py,n5];ext <;> decide
      have mc:X≠0:=by intro h;exact c5 (Rat.num_eq_zero.mp h)
      have b95:2 ≤ vQ p x:=by
       have df:x=(X:ℚ)/(Z:ℚ):=by dsimp [X,Z];exact (Qm x).symm
       rw [df,vQ_div (icnz mc) (icnz f6)]
       have mo:vQ p (Z:ℚ)=0:=by rw [vQ_int,vZ,tx];rfl
       rw [mo,sub_zero,vQ_int,vZ]
       exact_mod_cast (dvd_iff_ord (inaz mc)).mp (indp (by simpa using wa))
      have py:vQ p (e1:ℚ)=1:=by rw [vQ_int,vZ,b8];rfl
      have iq:x-(e1:ℚ)≠0:=fun h=>by
       have:=Qq.mp h;rw [this,py] at b95;omega
      have ps:vQ p (x-(e1:ℚ))=1:=by
       have:=vQ_add_min (p:=p) (q:=x) (r:=-(e1:ℚ))
        (by simpa [sub_eq_add_neg] using iq) c5 (Ql.mpr b4)
        (by rw [vQ_neg,py];omega)
       rw [vQ_neg,py] at this
       simpa [sub_eq_add_neg,QB (by omega:(1:ℤ) ≤ vQ p x)] using this
      have d52:(f (.some x y hQ)).2=1:=by
       simp only [f,L123,AddMonoidHom.coe_mk,ZeroHom.coe_mk,L156,
        Qa c5,Qa (ZT.mp iq)]
       rw [L38 p iq,ps];rfl
      rcases eq_or_ne (f (.some x y hQ)).1 0 with h0 | h1
      · left;exact Prod.ext h0 d52
      ·
       right
       have hz:∀ z:ZMod 2,z≠0→z=1:=by decide
       exact hz _ h1
     have i87:w (f (.some x y hQ)) ≤ ((2*m+a:R)/12)*log (p:R):=by
      rcases d51 with b3 | h1
      · rw [b3];dsimp only [w];rw [Qa (by decide),Qe rfl]
      dsimp only [w]
      have az:f (.some x y hQ)≠(0,0):=fun h=>by rw [h] at h1;exact absurd h1 (by decide)
      have ra:f (.some x y hQ)≠(0,1):=fun h=>by rw [h] at h1;exact absurd h1 (by decide)
      rw [Qa az,Qa ra]
      have:((a:R)-(m:R))/12 ≤ (2*(m:R)+(a:R))/12:=by linarith [Qj (α:=R) m]
      exact mlr this gq
     have c85:vN p (dupF e1 e2 X Z).natAbs=4:=by
      have h79:vN p (e1*e2*Z^2).natAbs=2:=by
       have g6:e1.natAbs≠0:=inaz a4
       have r6:e2.natAbs≠0:=inaz a5
       have sa:Z.natAbs≠0:=inaz f6
       simp only [natAbs_mul,natAbs_pow]
       rw [vN_mul (mnz g6 r6) (pnz 2 sa),
         vN_mul g6 r6,sq,vN_mul sa sa,b8,k8,tx]
      have qu:(p:ℤ)^3∣X^2:=by
       obtain ⟨k,hk⟩:=wa;exact ⟨p*k^2,by rw [hk];ring⟩
      have b5:X^2-e1*e2*Z^2≠0:=by
       intro h0
       have:(p:ℤ)^3∣e1*e2*Z^2:=by rw [← Qq.mp h0];exact qu
       have v3:=(dvd_iff_ord (inaz (mnz (mnz a4 a5) (pnz 2 f6)))).mp
        (indp (by simpa using this))
       omega
      have ar:vN p (X^2-e1*e2*Z^2).natAbs=2:=by
       apply Q7
       ·
        by_contra f8;push Not at f8
        have hd3:(p:ℤ)^3∣X^2-e1*e2*Z^2 :=
         indm (by simpa using (dvd_iff_ord (inaz b5)).mpr f8)
        have g71:(p:ℤ)^3∣e1*e2*Z^2:=by simpa using QV qu hd3
        have v3:=(dvd_iff_ord (inaz (mnz (mnz a4 a5) (pnz 2 f6)))).mp
         (indp (by simpa using g71))
        omega
       have d59:(p:ℤ)^2∣X^2:=QJ (by exact ⟨p,by ring⟩) qu
       have e97:(p:ℤ)^2∣e1*e2*Z^2:=by
        obtain ⟨a1,ga⟩:=d15;obtain ⟨a2,ok⟩:=g24;exact ⟨a1*a2*Z^2,by rw [ga,ok];ring⟩
       exact (dvd_iff_ord (inaz b5)).mp
        (indp (by simpa using QV d59 e97))
      dsimp only [dupF]
      rw [natAbs_pow,sq,vN_mul (inaz b5) (inaz b5),ar]
     have c35:vN p (Int.gcd (L171 e1 e2 (X,Z)).1 (L171 e1 e2 (X,Z)).2) ≤ 4:=by
      have p3:(L171 e1 e2 (X,Z)).1≠0:=by
       intro h0;rw [L171] at h0;dsimp only at h0
       have:(dupF e1 e2 X Z).natAbs=0:=by rw [h0];rfl
       rw [this,padicValNat_zero_right] at c85;omega
      have jq:Int.gcd (L171 e1 e2 (X,Z)).1 (L171 e1 e2 (X,Z)).2∣(dupF e1 e2 X Z).natAbs :=
       indp (Qn _ _)
      obtain ⟨k,hk⟩:=jq
      have ae:k≠0:=QW (hk ▸ inaz p3)
      have g8:Int.gcd (L171 e1 e2 (X,Z)).1 (L171 e1 e2 (X,Z)).2≠0 :=
       left_ne_zero_of_mul (hk ▸ inaz p3)
      have hv:=congrArg (vN p) hk
      rw [c85,vN_mul g8 ae] at hv;omega
     have gr:=bs f6 4 c35 ob
     rw [jj]
     have d2:((2*m+6+a:ℕ):R)=2*(m:R)+6+(a:R):=by push_cast;ring
     rw [d2]
     nlinarith
    have mc:X≠0:=fun h=>wa (h ▸ QM _)
    have c5:x≠0:=fun h=>mc (Rat.num_eq_zero.mpr h)
    have g08:vN p X.natAbs=1:=by
     apply Q7
     ·
      by_contra f8;push Not at f8
      exact wa (indm (by simpa using (dvd_iff_ord (inaz mc)).mpr f8))
     · exact ord_pos_of_dvd (inaz mc) (indp qt)
    have ml:vQ p x=1:=by
     have df:x=(X:ℚ)/(Z:ℚ):=(Qm x).symm
     rw [df,vQ_div (icnz mc) (icnz f6)]
     have mo:vQ p (Z:ℚ)=0:=by rw [vQ_int,vZ,tx];rfl
     rw [mo,sub_zero,vQ_int,vZ,g08];rfl
    have ks:(f (.some x y hQ)).1=1:=by
     dsimp only [f,L123,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
     rw [L24 hQ c5,L38 p c5,ml];rfl
    have e39:w (f (.some x y hQ))=(((a:R)-(m:R))/12)*log (p:R):=by
     dsimp only [w]
     have az:f (.some x y hQ)≠(0,0):=fun h=>by rw [h] at ks;exact absurd ks (by decide)
     have ra:f (.some x y hQ)≠(0,1):=fun h=>by rw [h] at ks;exact absurd ks (by decide)
     rw [Qa az,Qa ra]
    have e06:dupF e1 e2 X Z-e1*dupG e1 e2 X Z=((X-e1*Z)^2+e1*(e2-e1)*Z^2)^2:=by
     dsimp [dupF,dupG];ring
    have e05:dupF e1 e2 X Z-e2*dupG e1 e2 X Z=((X-e2*Z)^2+e2*(e1-e2)*Z^2)^2:=by
     dsimp [dupF,dupG];ring
    have c39:(p:ℤ)^(m+3)∣(X-e1*Z)^2∨(p:ℤ)^(m+3)∣(X-e2*Z)^2:=by
     by_cases q4:X-e1*Z=0
     · left;rw [q4,Zb Qh];exact QM _
     by_cases ip:X-e2*Z=0
     · right;rw [ip,Zb Qh];exact QM _
     have a32:x-(e1:ℚ)≠0:=by
      intro h;apply q4
      have hq:(X:ℚ)/(Z:ℚ)=(e1:ℚ):=by rwa [← Qm x,Qq] at h
      have y8:(X:ℚ)=(e1:ℚ)*(Z:ℚ):=(Xc (icnz f6)).mp hq
      exact Qq.mpr (by exact_mod_cast y8)
     have c78:x-(e2:ℚ)≠0:=by
      intro h;apply ip
      have hq:(X:ℚ)/(Z:ℚ)=(e2:ℚ):=by rwa [← Qm x,Qq] at h
      have y8:(X:ℚ)=(e2:ℚ)*(Z:ℚ):=(Xc (icnz f6)).mp hq
      exact Qq.mpr (by exact_mod_cast y8)
     have b3:=(L39 b4 c8 b7 x y).mp hQ
     have n1:y≠0:=fun hy=>by
      rw [hy,Zb Qh] at b3
      exact mnz (mnz c5 a32) c78 b3.symm
     have d3:=congrArg (vQ p) b3
     rw [sq,vQ_mul n1 n1,vQ_mul (mnz c5 a32) c78,
       vQ_mul c5 a32,ml] at d3
     have vn:vQ p (x-(e1:ℚ))≠vQ p (x-(e2:ℚ)):=by
      intro h;omega
     have d10:x-(e1:ℚ)=((X-e1*Z:ℤ):ℚ)/(Z:ℚ):=by
      calc
       x-(e1:ℚ)=(X:ℚ)/(Z:ℚ)-(e1:ℚ):=by
         dsimp [X,Z];rw [cast_natCast,Qm x]
       _ = ((X-e1*Z:ℤ):ℚ)/(Z:ℚ):=by push_cast;field_simp [icnz f6]
     have d09:x-(e2:ℚ)=((X-e2*Z:ℤ):ℚ)/(Z:ℚ):=by
      calc
       x-(e2:ℚ)=(X:ℚ)/(Z:ℚ)-(e2:ℚ):=by
         dsimp [X,Z];rw [cast_natCast,Qm x]
       _ = ((X-e2*Z:ℤ):ℚ)/(Z:ℚ):=by push_cast;field_simp [icnz f6]
     have mo:vQ p (Z:ℚ)=0:=by rw [vQ_int,vZ,tx];rfl
     have g02:vQ p (x-(e1:ℚ))=(vN p (X-e1*Z).natAbs:ℤ):=by
      rw [d10,vQ_div (icnz q4) (icnz f6),mo,sub_zero,
        vQ_int,vZ]
     have g01:vQ p (x-(e2:ℚ))=(vN p (X-e2*Z).natAbs:ℤ):=by
      rw [d09,vQ_div (icnz ip) (icnz f6),mo,sub_zero,
        vQ_int,vZ]
     have e41:vN p (X-e1*Z).natAbs≠vN p (X-e2*Z).natAbs:=by
      intro h;apply vn;rw [g02,g01,h]
     have eu:vN p ((e1-e2)*Z).natAbs=m+1:=by
      rw [natAbs_mul,vN_mul (inaz (snz a3)) (inaz f6),
        br,tx,add_zero]
     have h44:min (vN p (X-e1*Z).natAbs) (vN p (X-e2*Z).natAbs) ≤ m+1:=by
      have e6:=L32 (p:=p) (a:=X-e2*Z) (b:=X-e1*Z)
       (by rw [show (X-e2*Z)-(X-e1*Z)=(e1-e2)*Z by ring];exact mnz (snz a3) f6)
       ip q4
      rw [show (X-e2*Z)-(X-e1*Z)=(e1-e2)*Z by ring,eu] at e6
      rw [min_comm] at e6;exact e6
     have gp:m+2 ≤ max (vN p (X-e1*Z).natAbs) (vN p (X-e2*Z).natAbs):=by
      by_contra d4;push Not at d4
      have uk:max (vN p (X-e1*Z).natAbs) (vN p (X-e2*Z).natAbs) ≤ m+1 :=
       Nat.lt_succ_iff.mp d4
      have h1:vN p (X-e1*Z).natAbs ≤ m+1:=Qw maxLeft uk
      have h2:vN p (X-e2*Z).natAbs ≤ m+1:=Qw maxRight uk
      rcases Q9 e41 with j02 | j08
      ·
       have e6:=L32 (p:=p) (a:=X-e2*Z) (b:=(e1-e2)*Z)
        (by rw [show (X-e2*Z)-(e1-e2)*Z=X-e1*Z by ring];exact q4)
        ip (mnz (snz a3) f6)
       rw [show (X-e2*Z)-(e1-e2)*Z=X-e1*Z by ring,eu] at e6
       omega
      have e6:=L32 (p:=p) (a:=X-e1*Z) (b:=-((e1-e2)*Z))
       (by rw [show (X-e1*Z) - -((e1-e2)*Z)=X-e2*Z by ring];exact ip)
       q4 (Ql.mpr (mnz (snz a3) f6))
      rw [show (X-e1*Z) - -((e1-e2)*Z)=X-e2*Z by ring,natAbs_neg,eu] at e6
      omega
     rcases Zv (vN p (X-e1*Z).natAbs) (vN p (X-e2*Z).natAbs) with e6 | e6
     ·
      right
      rw [Zq e6] at gp
      have n9:p^(m+2)∣(X-e2*Z).natAbs :=
       (dvd_iff_ord (inaz ip)).mpr gp
      have a90:(p:ℤ)^(m+2)∣X-e2*Z:=indm (by simpa using n9)
      obtain ⟨k,hk⟩:=a90
      exact ⟨(p:ℤ)^(m+1)*k^2,by rw [hk];ring⟩
     left
     rw [Zu e6] at gp
     have n9:p^(m+2)∣(X-e1*Z).natAbs :=
      (dvd_iff_ord (inaz q4)).mpr gp
     have a90:(p:ℤ)^(m+2)∣X-e1*Z:=indm (by simpa using n9)
     obtain ⟨k,hk⟩:=a90
     exact ⟨(p:ℤ)^(m+1)*k^2,by rw [hk];ring⟩
    have kp:vN p (Int.gcd (L171 e1 e2 (X,Z)).1 (L171 e1 e2 (X,Z)).2) ≤ 2*m+4:=by
     have kz:∀ {e u:ℤ},
       vN p e.natAbs=1→ vN p u.natAbs=m+1 →
       e≠0→u≠0 →
       (p:ℤ)^(m+3)∣(X-e*Z)^2 →
       (Int.gcd (L171 e1 e2 (X,Z)).1 (L171 e1 e2 (X,Z)).2:ℤ) ∣
        ((X-e*Z)^2+e*u*Z^2)^2 →
       vN p (Int.gcd (L171 e1 e2 (X,Z)).1 (L171 e1 e2 (X,Z)).2) ≤ 2*m+4:=by
      intro e u hve ce zw j5 b50 d57
      have i88:vN p (e*u*Z^2).natAbs=m+2:=by
       have hea:e.natAbs≠0:=inaz zw
       have hua:u.natAbs≠0:=inaz j5
       have sa:Z.natAbs≠0:=inaz f6
       simp only [natAbs_mul,natAbs_pow]
       rw [vN_mul (mnz hea hua) (pnz 2 sa),
         vN_mul hea hua,sq,vN_mul sa sa,hve,ce,tx]
       omega
      have b5:(X-e*Z)^2+e*u*Z^2≠0:=by
       intro h0
       have hd:(p:ℤ)^(m+3)∣e*u*Z^2:=by
        have:e*u*Z^2=-((X-e*Z)^2):=by linarith
        rw [this];exact X5.mpr b50
       have d7:=(dvd_iff_ord (inaz (mnz (mnz zw j5) (pnz 2 f6)))).mp
        (indp (by simpa using hd))
       omega
      have f37:vN p ((X-e*Z)^2+e*u*Z^2).natAbs ≤ m+2:=by
       by_contra f8;push Not at f8
       have hd:(p:ℤ)^(m+3)∣(X-e*Z)^2+e*u*Z^2 :=
        indm (by simpa using (dvd_iff_ord (inaz b5)).mpr f8)
       have ky:(p:ℤ)^(m+3)∣e*u*Z^2:=by simpa using QV hd b50
       have d7:=(dvd_iff_ord (inaz (mnz (mnz zw j5) (pnz 2 f6)))).mp
        (indp (by simpa using ky))
       omega
      have j17:vN p (((X-e*Z)^2+e*u*Z^2)^2).natAbs ≤ 2*m+4:=by
       rw [natAbs_pow,sq,vN_mul (inaz b5) (inaz b5)]
       omega
      have a82:Int.gcd (L171 e1 e2 (X,Z)).1 (L171 e1 e2 (X,Z)).2 ∣
        (((X-e*Z)^2+e*u*Z^2)^2).natAbs:=indp d57
      obtain ⟨k,hk⟩:=a82
      have a8:(((X-e*Z)^2+e*u*Z^2)^2).natAbs≠0 :=
       inaz (pnz 2 b5)
      have g8:Int.gcd (L171 e1 e2 (X,Z)).1 (L171 e1 e2 (X,Z)).2≠0 :=
       Wh (hk ▸ a8)
      have ae:k≠0:=QW (hk ▸ a8)
      have hv:=congrArg (vN p) hk
      rw [vN_mul g8 ae] at hv;omega
     rcases c39 with e94 | e93
     ·
      refine kz b8 (by rw [show e2-e1=-(e1-e2) by ring,natAbs_neg,br])
       a4 (snz a3.symm) e94 ?_
      rw [← e06];exact QV (Qn _ _) (dvd_mul_r (Qf _ _) e1)
     ·
      refine kz k8 br a5 (snz a3) e93 ?_
      rw [← e05];exact QV (Qn _ _) (dvd_mul_r (Qf _ _) e2)
    have gr:=bs f6 (2*m+4) kp ob
    rw [e39,jj]
    have d2:((2*m+6+a:ℕ):R)=2*(m:R)+6+(a:R):=by push_cast;ring
    have d64:((2*m+4:ℕ):R)=2*(m:R)+4:=by push_cast;ring
    rw [d2]
    rw [d64] at gr
    nlinarith
   have wj:limUnder atTop (λ n:ℕ↦ (4:R)^(-(n:ℤ)) *
     (vN p (Int.gcd (L168 e1 e2 n (X,Z)).1 (L168 e1 e2 n (X,Z)).2):R))=0:=by
    have:(λ n:ℕ↦ (4:R)^(-(n:ℤ)) *
      (vN p (Int.gcd (L168 e1 e2 n (X,Z)).1 (L168 e1 e2 n (X,Z)).2):R))=fun _=>0:=by
     ext n;simp [(dy qt n).2]
    rw [this];exact QT.limUnder_eq
   have h76:w (f (.some x y hQ)) ≤ ((2*m+6+a:R)/12)*log (p:R):=by
    dsimp only [w]
    split_ifs
    · exact le_rfl
    · exact mlr (by linarith) gq
    · exact mlr (by linarith [Qj (α:=R) m]) gq
   rw [jj,wj,mul_zero,zero_mul,zero_add]
   have d2:((2*m+6+a:ℕ):R)=2*(m:R)+6+(a:R):=by push_cast;ring
   rw [d2]
   linarith
 have a33:w (1,0)=w (1,1):=by dsimp [w]
 have vk:w (0,0)=((2*m+6+a:R)/12)*log (p:R):=by dsimp [w]
 have a34:w (0,1)=((2*m+a:R)/12)*log (p:R):=by dsimp [w]
 have c80:w (1,0)=(((a:R)-(m:R))/12)*log (p:R):=by dsimp [w]
 have d1:0 ≤ w (0,0)+w (0,1)-2*w (1,0):=by
  rw [vk,a34,c80]
  have:(2*(m:R)+6+(a:R))/12+(2*(m:R)+(a:R))/12-2*(((a:R)-(m:R))/12) =
    ((m:R)+1)/2:=by ring
  nlinarith [Qj (α:=R) m]
 have b43:w (0,1) ≤ w (0,0):=by
  rw [vk,a34];nlinarith
 have hqf:=L57 (λ i↦ f (P i)) w a33 d1 b43
 have tg:∑ i:Fin N,∑ j:Fin N,w (f (P i)-f (P j)) =
   (N:R)*w (0,0)+∑ i:Fin N,∑ j∈univ.filter (·≠i),w (f (P i-P j)):=by
  have h1:∀ i:Fin N,∑ j:Fin N,w (f (P i)-f (P j)) =
    w (0,0)+∑ j∈univ.filter (·≠i),w (f (P i-P j)):=by
   intro i
   rw [← Wg _ _ (mem_univ i),sub_self]
   congr 1
   have kr:univ.erase i=univ.filter (·≠i):=by
    ext j;simp [ne_comm]
   rw [kr]
   apply Qc rfl;intro j _;rw [map_sub]
  simp only [h1,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
 have h41:∑ i:Fin N,∑ j∈univ.filter (·≠i),w (f (P i-P j)) ≤
   ∑ i:Fin N,∑ j∈univ.filter (·≠i),lamP e1 e2 p (P i-P j):=by
  apply Qs;intro i _
  apply Qs;intro j hj
  have af:i≠j:=(Qd.mp hj).2.symm
  exact yy (P i-P j) (snz (λ h↦ af (hP h)))
 rw [ig]
 have d2:((2*m+6+a:ℕ):R)=2*(m:R)+6+(a:R):=by push_cast;ring
 rw [d2]
 have h92:((2*(m:R)+6+(a:R))/12)*log (p:R) ≤ w (0,0)+w (0,1)+2*w (1,0):=by
  rw [vk,a34,c80]
  have:(2*(m:R)+6+(a:R))/12+(2*(m:R)+(a:R))/12+2*(((a:R)-(m:R))/12) =
    (2*(m:R)+6+4*(a:R))/12:=by ring
  nlinarith [Qj (α:=R) a]
 rw [tg,vk] at hqf
 nlinarith [Q4 (N:R)]
lemma L31 {e1 e2 x1 y1 x2 y2:Q}
  (a4:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  (hP:(L179 e1 e2).Nonsingular x1 y1) (hQ:(L179 e1 e2).Nonsingular x2 y2)
  (f1:¬ (x1=x2∧y1=(L179 e1 e2).negY x2 y2)) :
  let ℓ:=(L179 e1 e2).slope x1 x2 y1 y2
  let x3:=(L179 e1 e2).addX x1 x2 ℓ
  let y3:=-((L179 e1 e2).addY x1 x2 y1 ℓ)
  let u1:=x1-e1
  let u2:=x2-e1
  let u3:=x3-e1
  let μ:=y1 - ℓ*u1
  let d:=e2-e1
  y1=ℓ*u1+μ ∧
  y2=ℓ*u2+μ ∧
  y3=ℓ*u3+μ ∧
  u1+u2+u3=ℓ^2-e1+d ∧
  u1*u2+u2*u3+u3*u1=-(e1*d+2*ℓ*μ) ∧
  u1*u2*u3=μ^2:=by
 intro ℓ x3 y3 u1 u2 u3 μ d
 have t0:y1^2=(u1+e1)*u1*(u1-d):=by
  have:=(L39 a4 h2 a3 x1 y1).mp hP
  dsimp [u1,d];linear_combination this
 have z7:y2^2=(u2+e1)*u2*(u2-d):=by
  have:=(L39 a4 h2 a3 x2 y2).mp hQ
  dsimp [u2,d];linear_combination this
 have f4:y1=ℓ*u1+μ:=by dsimp [μ];ring
 have f2:y2=ℓ*u2+μ:=by
  by_cases hx:x1=x2
  ·
   have hy:y1=y2:=by
    have w5:y1^2=y2^2:=by rw [t0,z7,show u1=u2 by dsimp [u1,u2];rw [hx]]
    rcases Zh.mp w5 with h | h
    · exact h
    · exfalso;apply f1;rw [L152];exact ⟨hx,h⟩
   dsimp [u1,u2,μ];rw [hx,hy];ring
  have zx:u2-u1≠0:=by dsimp [u1,u2];intro h;apply hx;linarith
  have hℓ:ℓ=(y1-y2)/(x1-x2):=slope_of_X_ne hx
  have hℓu:ℓ*(u2-u1)=y2-y1:=by
   rw [hℓ];dsimp [u1,u2]
   have jz:x1-x2≠0:=snz hx
   field_simp [jz];ring
  dsimp [μ];linarith
 have t9:y3=ℓ*u3+μ:=by
  dsimp [y3,addY,negAddY,negY,
   addX,L179,u1,u3,x3,μ];ring
 have b8:u1+u2+u3=ℓ^2-e1+d:=by
  dsimp [u1,u2,u3,x3,addX,L179,d];ring
 have k8:u1*u2+u2*u3+u3*u1=-(e1*d+2*ℓ*μ):=by
  by_cases hx:x1=x2
  ·
   have a28:y1≠(L179 e1 e2).negY x2 y2:=fun h=>f1 ⟨hx,h⟩
   have hy:y1=y2:=by
    have w5:y1^2=y2^2:=by rw [t0,z7,show u1=u2 by dsimp [u1,u2];rw [hx]]
    rcases Zh.mp w5 with h | h
    · exact h
    · exfalso;exact a28 (by rw [L152];exact h)
   have hℓ:ℓ=(3*x1^2+2*(-(e1+e2))*x1+e1*e2)/(2*y1):=by
    have h1:=slope_of_Y_ne hx a28
    rw [L152] at h1
    dsimp [ℓ];rw [h1];simp only [L179,zero_mul,sub_zero,XK]
    congr 1;ring
   have a29:y1≠0:=fun h0=>a28 (by rw [L152,← hy,h0,neg_zero])
   have g15:2*y1*ℓ=3*u1^2+2*(e1-d)*u1-e1*d:=by
    have ta:2*y1≠0:=mnz Qh a29
    have g2:ℓ*(2*y1)=3*x1^2+2*(-(e1+e2))*x1+e1*e2:=by
     rw [hℓ];exact div_mul_cancel₀ _ ta
    dsimp [u1,d]
    linear_combination g2
   have g14:u2=u1:=by dsimp [u1,u2];rw [hx]
   rw [g14] at b8 ⊢
   linear_combination g15+(2*u1)*b8-(2*ℓ)*f4
  have zx:u2-u1≠0:=by dsimp [u1,u2];intro h;apply hx;linarith
  have d9:(u2-u1)*(u1^2+u1*u2+u2^2+(e1-d)*(u1+u2)-e1*d - ℓ^2*(u1+u2)-2*ℓ*μ)=0:=by
   linear_combination -z7+t0+(y2+y1)*(f2-f4)+ℓ*(u2-u1)*(f2+f4)
  have hq:u1^2+u1*u2+u2^2+(e1-d)*(u1+u2)-e1*d - ℓ^2*(u1+u2)-2*ℓ*μ=0 :=
   (Z5.mp d9).resolve_left zx
  linear_combination -hq+(u1+u2)*b8
 have hv3:u1*u2*u3=μ^2:=by
  linear_combination -t0+(y1+ℓ*u1+μ)*f4-u1^2*b8+u1*k8
 exact ⟨f4,f2,t9,b8,k8,hv3⟩
lemma L64 {e1 d ℓ μ u1 u2 u3 y1 y2:Q}
  (f4:y1=ℓ*u1+μ) (f2:y2=ℓ*u2+μ)
  (k8:u1*u2+u2*u3+u3*u1=-(e1*d+2*ℓ*μ))
  (hv3:u1*u2*u3=μ^2) (n2:u1≠0) (g3:u2≠0) (hμ:μ≠0) :
  y1/u1+y2/u2=-(e1*d+u1*u2)/μ:=by
 field_simp [n2,g3,hμ]
 have h1:(y1*u2+y2*u1)*μ*u3=-(e1*d+u1*u2)*(u1*u2)*u3:=by
  linear_combination (μ*u2*u3)*f4+(μ*u1*u3)*f2+(u1*u2*u3)*k8-(u3*(u1+u2))*hv3
 have u0:u3≠0:=fun h0=>hμ (QD.mp (by rw [← hv3,h0,mul_zero]))
 exact mul_right_cancel₀ u0 (by linear_combination h1)
lemma L7 {p:ℕ} [Fact p.Prime] {a b:Z}
  (ha:¬ (p:Z)∣a) (hb:¬ (p:Z)∣b):¬ (p:Z)∣a*b:=fun hd =>
 ((Zd.mp Fact.out).dvd_or_dvd hd).elim ha hb
lemma L29 {e1 e2:ℤ} {p:ℕ} [Fact p.Prime]
  (n8:p≠2) (a4:e1≠0) (a5:e2≠0) (a3:e1≠e2)
  (b8:vN p e1.natAbs=0) (k8:vN p e2.natAbs=0)
  (hm:1 ≤ vN p (e1-e2).natAbs)
  {x y:Q} (hP:(ratCurve e1 e2).Nonsingular x y) :
  let m:=vN p (e1-e2).natAbs
  let k0:=if x=(e1:Q) then m else min m (vQ p (x-(e1:Q))).toNat
  (1/2:R)*L149 ((k0:R)/(2*(m:R)))*(2*(m:R))*log (p:R) ≤
   lamP e1 e2 p (.some x y hP):=by
 intro m k0
 have hp:p.Prime:=Fact.out
 have fd:Prime (p:ℤ):=Zd.mp hp
 have gq:0 ≤ log (p:R):=Qr (by exact_mod_cast hp.one_lt.le)
 have e78:(0:R) < (m:R):=Zm.mpr hm
 have rg:(m:R)≠0:=e78.ne'
 have jg:¬ (p:ℤ)∣e1:=fun hd=>by
  have:=ord_pos_of_dvd (inaz a4) (indp hd);omega
 have d22:¬ (p:ℤ)∣e2:=fun hd=>by
  have:=ord_pos_of_dvd (inaz a5) (indp hd);omega
 have a64:¬ (p:ℤ)∣2:=fun hd=>by
  have hdN:p∣2:=natCast_dvd_natCast.mp hd
  exact n8 ((QQ hp prime_two).mp hdN)
 have g35:¬ (p:ℤ)∣4:=fun hd=>a64 (fd.dvd_of_dvd_pow (show (p:ℤ)∣2^2 by simpa using hd))
 have ig:vN p (L163 e1 e2).natAbs=2*m:=by
  have hD:(L163 e1 e2).natAbs=16*e1.natAbs^2*e2.natAbs^2*(e1-e2).natAbs^2:=by
   dsimp [L163];simp only [natAbs_mul,natAbs_pow];norm_num
  have g6:e1.natAbs≠0:=inaz a4
  have r6:e2.natAbs≠0:=inaz a5
  have o1:(e1-e2).natAbs≠0:=inaz (snz a3)
  have iy:vN p 16=0:=vN_zero (λ hd ↦
   n8 ((QQ hp prime_two).mp (hp.dvd_of_dvd_pow (show p∣2^4 by simpa using hd))))
  have u7:∀ {n:ℕ},n≠0→ vN p (n^2)=2*vN p n:=fun hn=>by
   rw [sq,vN_mul hn hn];omega
  rw [hD,vN_mul (mnz (mnz (by norm_num) (pnz 2 g6)) (pnz 2 r6)) (pnz 2 o1),
    vN_mul (mnz (by norm_num) (pnz 2 g6)) (pnz 2 r6),
    vN_mul (by norm_num) (pnz 2 g6),
    iy,u7 g6,u7 r6,u7 o1,b8,k8]
  omega
 let T:ℕ→ℕ:=fun k=>if 2*k ≤ m then 2*k else 2*m-2*k
 let ψ:ℕ→R:=fun k=>(k:R)*(2*(m:R)-(k:R))/(2*(m:R))
 have b89:∀ k:ℕ,k ≤ m→4*ψ k - ψ (T k)=2*(k:R):=by
  intro k um
  dsimp only [T,ψ]
  split_ifs with h2k
  · push_cast;field_simp [rg];ring
  ·
   have e6:2*k ≤ 2*m:=by omega
   rw [Zn e6];push_cast;field_simp [rg];ring
 let kv:ℤ→ℤ→ℕ:=fun A B=>if A-e1*B=0 then m else min m (vN p (A-e1*B).natAbs)
 have e27:∀    {A B:ℤ},IsCoprime A B →
   let F:=dupF e1 e2 A B
   let G:=dupG e1 e2 A B
   let g:=Int.gcd F G
   g≠0∧vN p g=2*kv A B∧kv (F/(g:ℤ)) (G/(g:ℤ))=T (kv A B):=by
  intro A B j3 F G g
  have sx:A≠0∨B≠0:=by
   by_contra h;push Not at h
   have:Int.gcd A B=0:=by rw [h.1,h.2];rfl
   have h1:=isCoprime_iff_gcd_eq_one.mp j3
   omega
  have b4:(e1:Q)≠0:=icnz a4
  have c8:(e2:Q)≠0:=icnz a5
  have b7:(e1:Q)≠(e2:Q):=fun h=>a3 (Qo h)
  have ss:F≠0∨G≠0:=by
   have a8:=L99 b4 c8 b7
    (by rcases sx with h | h <;> [left;right] <;> exact icnz h) (X:=(A:Q)) (Z:=(B:Q))
   have m3:=L142 (castRingHom Q) e1 e2 A B 1
   simp only [L129,L130,coe_castRingHom] at m3
   rw [m3] at a8
   rcases a8 with h | h <;> [left;right] <;> exact λ h0↦ h (by simp [F,G,L171,h0])
  have g8:g≠0:=(Zg.mpr ss).ne'
  set U:ℤ:=A-e1*B
  have ia:F=(U^2+2*e1*B*U+e1*(e1-e2)*B^2)^2:=by
   dsimp [F,dupF,U];ring
  have ed:G=4*A*B*U*(U+(e1-e2)*B):=by
   dsimp [G,dupG,U];ring
  have d8:F-e1*G=(U^2-e1*(e1-e2)*B^2)^2:=by
   dsimp [F,G,dupF,dupG,U];ring
  by_cases e3:¬ (p:ℤ)∣U
  ·
   have d35:kv A B=0:=by
    have g90:U≠0:=fun h0=>e3 (h0 ▸ QM _)
    dsimp [kv];rw [Qa g90,vN_zero (λ hd↦ e3 (indm hd)),QB (Xp _)]
   have qs:(p:ℤ)∣e1-e2:=indm (by simpa using (dvd_iff_ord (p:=p) (n:=1) (inaz (snz a3))).mpr hm)
   have ba:¬ (p:ℤ)∣F-e1*G:=by
    rw [d8];intro hd
    have hb:=fd.dvd_of_dvd_pow hd
    have e7:(p:ℤ)∣e1*(e1-e2)*B^2:=dvd_mul_l (dvd_mul_r qs e1) _
    have me:(p:ℤ)∣U^2:=by simpa using QH hb e7
    exact e3 (fd.dvd_of_dvd_pow me)
   have wg:¬ (p:ℤ)∣(g:ℤ):=fun hd =>
    ba (QJ hd (QV (Qn F G) (dvd_mul_r (Qf F G) e1)))
   have g04:vN p g=0:=vN_zero (λ hd↦ wg (natCast_dvd_natCast.mpr hd))
   have rb:¬ (p:ℤ)∣F/(g:ℤ)-e1*(G/(g:ℤ)):=by
    intro hd;apply ba
    have g9:(g:ℤ)*(F/(g:ℤ)-e1*(G/(g:ℤ)))=F-e1*G:=by
     rw [mul_sub,Qp (Qn F G),← mul_assoc,QX (g:ℤ) e1,mul_assoc,
       Qp (Qf F G)]
    rw [← g9];exact dvd_mul_r hd _
   have s9:kv (F/(g:ℤ)) (G/(g:ℤ))=0:=by
    have a8:F/(g:ℤ)-e1*(G/(g:ℤ))≠0:=fun h0=>rb (h0 ▸ QM _)
    dsimp [kv];rw [Qa a8,vN_zero (λ hd↦ rb (indm hd)),QB (Xp _)]
   refine ⟨g8,by rw [g04,d35],by rw [s9,d35];simp [T]⟩
  push Not at e3
  have jf:¬ (p:ℤ)∣B:=by
   intro zy
   have zz:(p:ℤ)∣A:=by
    have:A=U+e1*B:=by dsimp [U];ring
    rw [this];exact QH e3 (dvd_mul_r zy e1)
   exact fd.not_isUnit (j3.isUnit_of_dvd' zz zy)
  have rc:¬ (p:ℤ)∣A:=by
   intro zz
   have:(p:ℤ)∣e1*B:=by
    have h1:e1*B=A-U:=by dsimp [U];ring
    rw [h1];exact QV zz e3
   exact L7 jg jf this
  have j7:B≠0:=fun h=>jf (h ▸ QM _)
  have bj:A≠0:=fun h=>rc (h ▸ QM _)
  have ym:vN p B.natAbs=0:=vN_zero (λ hd↦ jf (indm hd))
  have hvA:vN p A.natAbs=0:=vN_zero (λ hd↦ rc (indm hd))
  have gl:vN p (e1*(e1-e2)*B^2).natAbs=m:=by
   have g6:=inaz a4
   have o1:=inaz (snz a3)
   have gg:=inaz j7
   simp only [natAbs_mul,natAbs_pow]
   rw [vN_mul (mnz g6 o1) (pnz 2 gg),
     vN_mul g6 o1,sq,vN_mul gg gg,b8,ym]
   omega
  have e9:(g:ℤ)*(F/(g:ℤ)-e1*(G/(g:ℤ)))=F-e1*G:=by
   rw [mul_sub,Qp (Qn F G),← mul_assoc,QX (g:ℤ) e1,mul_assoc,
     Qp (Qf F G)]
  by_cases du:(p:ℤ)^m∣U
  ·
   have d33:kv A B=m:=by
    dsimp [kv];split_ifs with h0
    · rfl
    · exact Zt ((dvd_iff_ord (inaz h0)).mp (indp (by simpa using du)))
   have jd:(p:ℤ)^(m+1)∣U^2:=by
    obtain ⟨q,hq⟩:=du
    exact ⟨(p:ℤ)^(m-1)*q^2,by
     rw [hq];have:m+1+(m-1)=2*m:=by omega
     calc
      ((p:ℤ)^m*q)^2=(p:ℤ)^(2*m)*q^2:=by ring
      _ = (p:ℤ)^(m+1+(m-1))*q^2:=by rw [this]
      _ = (p:ℤ)^(m+1)*((p:ℤ)^(m-1)*q^2):=by rw [pow_add];ring⟩
   have b5:U^2-e1*(e1-e2)*B^2≠0:=by
    intro h0
    have hd:(p:ℤ)^(m+1)∣e1*(e1-e2)*B^2:=by rw [← Qq.mp h0];exact jd
    have d7:=(dvd_iff_ord (inaz (mnz (mnz a4 (snz a3)) (pnz 2 j7)))).mp
     (indp (by simpa using hd))
    omega
   have ar:vN p (U^2-e1*(e1-e2)*B^2).natAbs=m:=by
    apply Q7
    ·
     by_contra f8;push Not at f8
     have hd:(p:ℤ)^(m+1)∣U^2-e1*(e1-e2)*B^2 :=
      indm (by simpa using (dvd_iff_ord (inaz b5)).mpr f8)
     have ky:(p:ℤ)^(m+1)∣e1*(e1-e2)*B^2:=by simpa using QV jd hd
     have d7:=(dvd_iff_ord (inaz (mnz (mnz a4 (snz a3)) (pnz 2 j7)))).mp
      (indp (by simpa using ky))
     omega
    ·
     have n9:(p:ℤ)^m∣U^2:=QJ (QE (p:ℤ) (by omega:m ≤ m+1)) jd
     have s2:(p:ℤ)^m∣e1*(e1-e2)*B^2 :=
      indm (by simpa using (dvd_iff_ord (inaz (mnz (mnz a4 (snz a3)) (pnz 2 j7)))).mpr gl.ge)
     exact (dvd_iff_ord (inaz b5)).mp (indp (by simpa using QV n9 s2))
   have ch:vN p (F-e1*G).natAbs=2*m:=by
    rw [d8,natAbs_pow,sq,vN_mul (inaz b5) (inaz b5),ar];omega
   have qr:(p:ℤ)^m∣e1-e2 :=
    indm (by simpa using (dvd_iff_ord (inaz (snz a3))).mpr le_rfl)
   have e62:(p:ℤ)^(2*m)∣F:=by
    rw [ia]
    have me:(p:ℤ)^m∣U^2:=by
     obtain ⟨q,hq⟩:=du;exact ⟨(p:ℤ)^m*q^2,by rw [hq];ring⟩
    have h1:(p:ℤ)^m∣U^2+2*e1*B*U+e1*(e1-e2)*B^2 :=
     QH      (QH      me (dvd_mul_r du _))
      (dvd_mul_l (dvd_mul_r qr e1) _)
    obtain ⟨q,hq⟩:=h1;exact ⟨q^2,by rw [hq,two_mul,pow_add];ring⟩
   have e61:(p:ℤ)^(2*m)∣G:=by
    rw [ed]
    have e7:(p:ℤ)^m∣U+(e1-e2)*B:=QH du (dvd_mul_l qr B)
    obtain ⟨q1,kd⟩:=du;obtain ⟨q2,y8⟩:=e7
    exact ⟨4*A*B*q1*q2,by rw [y8,kd,two_mul,pow_add];ring⟩
   have e60:p^(2*m)∣g:=by
    have h1:((p^(2*m):ℕ):ℤ)∣F:=by push_cast;exact e62
    have h2:((p^(2*m):ℕ):ℤ)∣G:=by push_cast;exact e61
    exact Xr h1 h2
   have tw:2*m ≤ vN p g:=(dvd_iff_ord g8).mp e60
   have z3:F-e1*G≠0:=by rw [d8];exact pnz 2 b5
   have o4:F/(g:ℤ)-e1*(G/(g:ℤ))≠0:=fun h0=>z3 (by rw [← e9,h0,mul_zero])
   have s6:=congrArg (λ z:ℤ↦ vN p z.natAbs) e9
   rw [natAbs_mul,natAbs_natCast,vN_mul g8 (inaz o4),ch] at s6
   have an:vN p g=2*m:=by omega
   have a39:vN p (F/(g:ℤ)-e1*(G/(g:ℤ))).natAbs=0:=by omega
   have s9:kv (F/(g:ℤ)) (G/(g:ℤ))=0:=by
    dsimp [kv];rw [Qa o4,a39,QB (Xp _)]
   refine ⟨g8,by rw [an,d33],?_⟩
   rw [s9,d33];dsimp [T];rw [Qa (by omega)];omega
  have m7:U≠0:=fun h0=>du (h0 ▸ QM _)
  set k:=vN p U.natAbs
  have ki:1 ≤ k:=ord_pos_of_dvd (inaz m7) (indp e3)
  have gu:k < m:=by
   by_contra d7;push Not at d7
   exact du (indm (by simpa using (dvd_iff_ord (inaz m7)).mpr d7))
  have zh:kv A B=k:=by dsimp [kv];rw [Qa m7,QB gu.le]
  have gz:U+(e1-e2)*B≠0:=by
   intro h0
   have hd:(p:ℤ)^m∣U:=by
    have:U=-((e1-e2)*B):=by linarith
    rw [this];exact X5.mpr (dvd_mul_l (indm (by simpa using (dvd_iff_ord (inaz (snz a3))).mpr le_rfl)) B)
   exact du hd
  have e42:vN p (U+(e1-e2)*B).natAbs=k:=by
   have ud:(p:ℤ)^m∣(e1-e2)*B :=
    dvd_mul_l (indm (by simpa using (dvd_iff_ord (inaz (snz a3))).mpr le_rfl)) B
   have ou:(p:ℤ)^k∣U:=indm (by simpa using (dvd_iff_ord (inaz m7)).mpr le_rfl)
   apply Q7
   ·
    by_contra f8;push Not at f8
    have n9:(p:ℤ)^(k+1)∣U+(e1-e2)*B :=
     indm (by simpa using (dvd_iff_ord (inaz gz)).mpr f8)
    have s2:(p:ℤ)^(k+1)∣(e1-e2)*B:=QJ (QE _ (by omega:k+1 ≤ m)) ud
    have hdU:(p:ℤ)^(k+1)∣U:=by simpa using QV n9 s2
    have:=(dvd_iff_ord (inaz m7)).mp (indp (by simpa using hdU))
    omega
   ·
    exact (dvd_iff_ord (inaz gz)).mp
     (indp (by simpa using QH ou (QJ (QE _ gu.le) ud)))
  have ev:vN p G.natAbs=2*k:=by
   rw [ed]
   have hv4:vN p (4:ℤ).natAbs=0:=vN_zero (λ hd↦ g35 (indm hd))
   have mg:(4:ℤ).natAbs≠0:=by norm_num
   have hAa:=inaz bj
   have gg:=inaz j7
   have hUa:=inaz m7
   have g91:=inaz gz
   simp only [natAbs_mul]
   rw [vN_mul (mnz (mnz (mnz mg hAa) gg) hUa) g91,
     vN_mul (mnz (mnz mg hAa) gg) hUa,
     vN_mul (mnz mg hAa) gg,
     vN_mul mg hAa,hv4,hvA,ym,e42]
   omega
  have ou:(p:ℤ)^k∣U:=indm (by simpa using (dvd_iff_ord (inaz m7)).mpr le_rfl)
  have e63:(p:ℤ)^k∣e1*(e1-e2)*B^2 :=
   indm (by simpa using (dvd_iff_ord (inaz (mnz (mnz a4 (snz a3)) (pnz 2 j7)))).mpr (by omega))
  have d17:(p:ℤ)^(2*k)∣F:=by
   rw [ia]
   have h1:(p:ℤ)^k∣U^2+2*e1*B*U+e1*(e1-e2)*B^2 :=
    QH      (QH      (by obtain ⟨q,hq⟩:=ou;exact ⟨(p:ℤ)^k*q^2,by rw [hq];ring⟩)
     (dvd_mul_r ou _)) e63
   obtain ⟨q,hq⟩:=h1;exact ⟨q^2,by rw [hq,two_mul,pow_add];ring⟩
  have a17:G≠0:=by rw [ed];exact mnz (mnz (mnz (mnz (by norm_num) bj) j7) m7) gz
  have d16:(p:ℤ)^(2*k)∣G :=
   indm (by simpa using (dvd_iff_ord (inaz a17)).mpr ev.ge)
  have tw:2*k ≤ vN p g:=by
   have h1:((p^(2*k):ℕ):ℤ)∣F:=by push_cast;exact d17
   have h2:((p^(2*k):ℕ):ℤ)∣G:=by push_cast;exact d16
   exact (dvd_iff_ord g8).mp (Xr h1 h2)
  have b98:vN p g ≤ 2*k:=by
   obtain ⟨q,hq⟩:=indp (Qf F G)
   have fb:q≠0:=QW (hq ▸ inaz a17)
   have hv:=congrArg (vN p) hq
   rw [ev,vN_mul g8 fb] at hv;omega
  have an:vN p g=2*k:=Q7 b98 tw
  have b99:vN p (U^2).natAbs=2*k:=by
   rw [natAbs_pow,sq,vN_mul (inaz m7) (inaz m7)];omega
  have s9:kv (F/(g:ℤ)) (G/(g:ℤ))=T k:=by
   by_cases gi:2*k < m
   ·
    have b5:U^2-e1*(e1-e2)*B^2≠0:=by
     intro h0
     have:vN p (U^2).natAbs=vN p (e1*(e1-e2)*B^2).natAbs:=by
      rw [Qq.mp h0]
     omega
    have ar:vN p (U^2-e1*(e1-e2)*B^2).natAbs=2*k:=by
     have c43:(p:ℤ)^(2*k)∣U^2 :=
      indm (by simpa using (dvd_iff_ord (inaz (pnz 2 m7))).mpr b99.ge)
     have gv:(p:ℤ)^m∣e1*(e1-e2)*B^2 :=
      indm (by simpa using (dvd_iff_ord (inaz (mnz (mnz a4 (snz a3)) (pnz 2 j7)))).mpr gl.ge)
     apply Q7
     ·
      by_contra f8;push Not at f8
      have n9:(p:ℤ)^(2*k+1)∣U^2-e1*(e1-e2)*B^2 :=
       indm (by simpa using (dvd_iff_ord (inaz b5)).mpr f8)
      have s2:(p:ℤ)^(2*k+1)∣e1*(e1-e2)*B^2:=QJ (QE _ (by omega:2*k+1 ≤ m)) gv
      have g70:(p:ℤ)^(2*k+1)∣U^2:=by simpa using QH n9 s2
      have:=(dvd_iff_ord (inaz (pnz 2 m7))).mp (indp (by simpa using g70))
      omega
     ·
      exact (dvd_iff_ord (inaz b5)).mp
       (indp (by simpa using QV c43 (QJ (QE _ gi.le) gv)))
    have z3:F-e1*G≠0:=by rw [d8];exact pnz 2 b5
    have o4:F/(g:ℤ)-e1*(G/(g:ℤ))≠0:=fun h0=>z3 (by rw [← e9,h0,mul_zero])
    have ch:vN p (F-e1*G).natAbs=4*k:=by
     rw [d8,natAbs_pow,sq,vN_mul (inaz b5) (inaz b5),ar];omega
    have s6:=congrArg (λ z:ℤ↦ vN p z.natAbs) e9
    rw [natAbs_mul,natAbs_natCast,vN_mul g8 (inaz o4),ch,an] at s6
    dsimp [kv,T];rw [Qa o4,Qe gi.le];omega
   by_cases mi:2*k=m
   ·
    have d58:(p:ℤ)^m∣U^2 :=
     indm (by simpa using (dvd_iff_ord (inaz (pnz 2 m7))).mpr (by omega))
    have gv:(p:ℤ)^m∣e1*(e1-e2)*B^2 :=
     indm (by simpa using (dvd_iff_ord (inaz (mnz (mnz a4 (snz a3)) (pnz 2 j7)))).mpr gl.ge)
    have g72:(p:ℤ)^(2*m)∣F-e1*G:=by
     rw [d8];obtain ⟨q,hq⟩:=QV d58 gv
     exact ⟨q^2,by rw [hq,pow_mul,XW];ring⟩
    dsimp [kv,T];rw [Qe mi.le]
    split_ifs with zc
    · omega
    have e43:2*m ≤ vN p (F-e1*G).natAbs :=
     (dvd_iff_ord (inaz (by rw [← e9];exact mnz (natCast_ne_zero.mpr g8) zc))).mp
      (indp (by simpa using g72))
    have s6:=congrArg (λ z:ℤ↦ vN p z.natAbs) e9
    rw [natAbs_mul,natAbs_natCast,vN_mul g8 (inaz zc),an] at s6
    omega
   have e25:m < 2*k:=by omega
   have b5:U^2-e1*(e1-e2)*B^2≠0:=by
    intro h0
    have:vN p (U^2).natAbs=vN p (e1*(e1-e2)*B^2).natAbs:=by rw [Qq.mp h0]
    omega
   have ar:vN p (U^2-e1*(e1-e2)*B^2).natAbs=m:=by
    have b54:(p:ℤ)^(m+1)∣U^2 :=
     indm (by simpa using (dvd_iff_ord (inaz (pnz 2 m7))).mpr (by omega))
    have gv:(p:ℤ)^m∣e1*(e1-e2)*B^2 :=
     indm (by simpa using (dvd_iff_ord (inaz (mnz (mnz a4 (snz a3)) (pnz 2 j7)))).mpr gl.ge)
    apply Q7
    ·
     by_contra f8;push Not at f8
     have n9:(p:ℤ)^(m+1)∣U^2-e1*(e1-e2)*B^2 :=
      indm (by simpa using (dvd_iff_ord (inaz b5)).mpr f8)
     have s2:(p:ℤ)^(m+1)∣e1*(e1-e2)*B^2:=by simpa using QV b54 n9
     have:=(dvd_iff_ord (inaz (mnz (mnz a4 (snz a3)) (pnz 2 j7)))).mp
      (indp (by simpa using s2))
     omega
    ·
     exact (dvd_iff_ord (inaz b5)).mp
      (indp (by simpa using QV (QJ (QE _ (by omega:m ≤ m+1)) b54) gv))
   have z3:F-e1*G≠0:=by rw [d8];exact pnz 2 b5
   have o4:F/(g:ℤ)-e1*(G/(g:ℤ))≠0:=fun h0=>z3 (by rw [← e9,h0,mul_zero])
   have ch:vN p (F-e1*G).natAbs=2*m:=by
    rw [d8,natAbs_pow,sq,vN_mul (inaz b5) (inaz b5),ar];omega
   have s6:=congrArg (λ z:ℤ↦ vN p z.natAbs) e9
   rw [natAbs_mul,natAbs_natCast,vN_mul g8 (inaz o4),ch,an] at s6
   dsimp [kv,T];rw [Qa o4,Qa (by omega)];omega
  exact ⟨g8,by rw [an,zh],by rw [s9,zh]⟩
 set X:ℤ:=x.num
 set Z:ℤ:=(x.den:ℤ)
 have f6:Z≠0:=natCast_ne_zero.mpr x.den_pos.ne'
 have gx:IsCoprime X Z:=isCoprime_iff_gcd_eq_one.mpr (by simpa [X,Z,Int.gcd] using x.reduced)
 have c31:kv X Z=k0:=by
  by_cases q4:x=(e1:Q)
  ·
   have gb:X-e1*Z=0:=by
    have hx:(X:Q)/(Z:Q)=(e1:Q):=by dsimp [X,Z];rw [cast_natCast,Qm x,q4]
    have f7:(X:Q)=(e1:Q)*(Z:Q):=(Xc (icnz f6)).mp hx
    exact Qq.mpr (by exact_mod_cast f7)
   dsimp [kv,k0];rw [Qe gb,Qe q4]
  have gb:X-e1*Z≠0:=by
   intro h0;apply q4
   have f7:(X:Q)=(e1:Q)*(Z:Q):=by exact_mod_cast Qq.mp h0
   calc
    x=(X:Q)/(Z:Q):=by dsimp [X,Z];rw [cast_natCast,Qm x]
    _ = (e1:Q):=(Xc (icnz f6)).mpr f7
  have hq:x-(e1:Q)=((X-e1*Z:ℤ):Q)/(Z:Q):=by
   calc
    x-(e1:Q)=(X:Q)/(Z:Q)-(e1:Q):=by dsimp [X,Z];rw [cast_natCast,Qm x]
    _ = ((X-e1*Z:ℤ):Q)/(Z:Q):=by push_cast;field_simp [icnz f6]
  dsimp [kv,k0];rw [Qa gb,Qa q4]
  rw [hq,vQ_div (icnz gb) (icnz f6),
    vQ_int,vQ_int,vZ,vZ]
  by_cases wu:(p:ℤ)∣Z
  ·
   have g34:¬ (p:ℤ)∣X:=fun hd=>fd.not_isUnit (gx.isUnit_of_dvd' hd wu)
   have je:¬ (p:ℤ)∣X-e1*Z:=fun hd=>g34 (by simpa using QH hd (dvd_mul_r wu e1))
   have g09:vN p (X-e1*Z).natAbs=0:=vN_zero (λ hd↦ je (indm hd))
   rw [g09];simp
  ·
   have g07:vN p Z.natAbs=0:=vN_zero (λ hd↦ wu (indm hd))
   rw [g07];simp
 let gn:ℕ→ℕ:=fun n=>Int.gcd (L168 e1 e2 n (X,Z)).1 (L168 e1 e2 n (X,Z)).2
 let An:ℕ→ℤ:=fun n=>(L168 e1 e2 n (X,Z)).1/(gn n:ℤ)
 let Bn:ℕ→ℤ:=fun n=>(L168 e1 e2 n (X,Z)).2/(gn n:ℤ)
 have jm:∀   n:ℕ,gn n≠0∧IsCoprime (An n) (Bn n)∧kv (An n) (Bn n) ≤ m ∧
   (4:R)^(-(n:ℤ))*(vN p (gn n):R)+(4:R)^(-(n:ℤ))*ψ (kv (An n) (Bn n))=ψ k0:=by
  intro n
  induction n with
  | zero =>
   have g8:gn 0=1:=by simpa [gn,L130,X,Z,Int.gcd] using x.reduced
   have bj:An 0=X:=by simp [An,L130,g8]
   have j7:Bn 0=Z:=by simp [Bn,L130,g8]
   refine ⟨by omega,by rw [bj,j7];exact gx,?_,?_⟩
   · rw [bj,j7];dsimp [kv];split_ifs <;> [exact le_rfl;exact minLeft]
   · rw [g8,bj,j7,c31];simp
  | succ j ih =>
   rcases ih with ⟨p2,wz,d34,oq⟩
   have i5:=e27 wz
   rcases i5 with ⟨jn,c82,s9⟩
   set gs:=Int.gcd (dupF e1 e2 (An j) (Bn j)) (dupG e1 e2 (An j) (Bn j))
   have qq:L168 e1 e2 j (X,Z)=((gn j:ℤ)*An j,(gn j:ℤ)*Bn j):=by
    ext
    · exact (Qp (Qn _ _)).symm
    · exact (Qp (Qf _ _)).symm
   have s8:L168 e1 e2 (j+1) (X,Z) =
     ((gn j:ℤ)^4*dupF e1 e2 (An j) (Bn j),(gn j:ℤ)^4*dupG e1 e2 (An j) (Bn j)):=by
    rw [L129,qq]
    have:=L59 (e1:=e1) (e2:=e2) (c:=(gn j:ℤ)) (X:=An j) (Z:=Bn j) 1
    simpa [L129,L130,L171] using this
   have o9:gn (j+1)=gn j^4*gs:=by
    dsimp [gn];rw [s8,Int.gcd_mul_left,natAbs_pow,natAbs_natCast]
   have fq:gn (j+1)≠0:=by rw [o9];exact mnz (pnz 4 p2) jn
   have bd:0 < (gn j:ℤ)^4:=Q0 (Int.natCast_pos.mpr (Qk p2)) 4
   have bi:An (j+1)=dupF e1 e2 (An j) (Bn j)/(gs:ℤ):=by
    dsimp [An];rw [s8,o9]
    have h1:((gn j^4*gs:ℕ):ℤ)=(gn j:ℤ)^4*(gs:ℤ):=by push_cast;rfl
    rw [h1,Z6 _ _ bd]
   have bg:Bn (j+1)=dupG e1 e2 (An j) (Bn j)/(gs:ℤ):=by
    dsimp [Bn];rw [s8,o9]
    have h1:((gn j^4*gs:ℕ):ℤ)=(gn j:ℤ)^4*(gs:ℤ):=by push_cast;rfl
    rw [h1,Z6 _ _ bd]
   have fu:IsCoprime        (An (j+1)) (Bn (j+1)):=by
    rw [bi,bg,isCoprime_iff_gcd_eq_one]
    have h1:=Qp (Qn (dupF e1 e2 (An j) (Bn j)) (dupG e1 e2 (An j) (Bn j)))
    have h2:=Qp (Qf (dupF e1 e2 (An j) (Bn j)) (dupG e1 e2 (An j) (Bn j)))
    have h3:Int.gcd ((gs:ℤ)*(dupF e1 e2 (An j) (Bn j)/(gs:ℤ)))
             ((gs:ℤ)*(dupG e1 e2 (An j) (Bn j)/(gs:ℤ))) =
      gs*Int.gcd (dupF e1 e2 (An j) (Bn j)/(gs:ℤ)) (dupG e1 e2 (An j) (Bn j)/(gs:ℤ)):=by
     rw [Int.gcd_mul_left,natAbs_natCast]
    rw [h1,h2] at h3
    exact Zx (Qk jn) (by simpa [gs] using h3.symm)
   have mm:vN p (gn (j+1))=4*vN p (gn j)+2*kv (An j) (Bn j):=by
    rw [o9,vN_mul (pnz 4 p2) jn,c82]
    have b30:vN p (gn j^4)=4*vN p (gn j):=by
     have h2:gn j^2≠0:=pnz 2 p2
     have h3:gn j^3≠0:=pnz 3 p2
     rw [show gn j^4=gn j*gn j^3 by ring,vN_mul p2 h3,
       show gn j^3=gn j*gn j^2 by ring,vN_mul p2 h2,
       show gn j^2=gn j*gn j by ring,vN_mul p2 p2];omega
    rw [b30]
   have rj:kv (An (j+1)) (Bn (j+1))=T (kv (An j) (Bn j)):=by
    rw [bi,bg];exact s9
   have tk:kv (An (j+1)) (Bn (j+1)) ≤ m:=by
    rw [rj];dsimp [T];split_ifs <;> omega
   refine ⟨fq,fu,tk,?_⟩
   rw [mm,rj]
   push_cast
   have c09:=b89 (kv (An j) (Bn j)) d34
   have nv:(4:R)^(-((j:ℤ)+1))=(1/4:R)*(4:R)^(-(j:ℤ)):=by
    rw [Z8,zpow_add₀ (by norm_num:(4:R)≠0)];norm_num;ring
   rw [nv]
   linear_combination oq-((1/4:R)*(4:R)^(-(j:ℤ)))*c09
 have gr:limUnder atTop (λ n:ℕ↦ (4:R)^(-(n:ℤ))*(vN p (gn n):R)) ≤ ψ k0:=by
  have p6:=L14 (p:=p) a4 a5 a3 (Or.inr f6) (X:=X) (Z:=Z)
  refine Xw p6 (QK λ n↦ ?_)
  have ⟨_,_,g53,oq⟩:=jm n
  have i86:0 ≤ ψ (kv (An n) (Bn n)):=by
   dsimp [ψ]
   have:(kv (An n) (Bn n):R) ≤ (m:R):=by exact_mod_cast g53
   have:0 ≤ 2*(m:R)-(kv (An n) (Bn n):R):=by linarith
   positivity
  have xu:(0:R) ≤ (4:R)^(-(n:ℤ)):=Xi (by norm_num) _
  nlinarith
 dsimp only [lamP,L169]
 rw [ig]
 have a98:0 ≤ (1/2:R)*(vN p Z.natAbs:R)*log (p:R):=by positivity
 have mf:(1/2:R)*L149 ((k0:R)/(2*(m:R)))*(2*(m:R)) =
   -(1/2:R)*ψ k0+(1/12:R)*((2*m:ℕ):R):=by
  dsimp [L149,ψ];push_cast;field_simp [rg];ring
 rw [mf];nlinarith
def L153 (p:ℕ) (B:Z) (q:Q):Prop:=q=0∨B ≤ vQ p q
lemma padicValGe_zero (p:ℕ) (B:Z):L153 p B 0:=Or.inl rfl
lemma L94 {p:ℕ} {B1 B2:Z} {q:Q} (hB:B1 ≤ B2) (hq:L153 p B2 q) :
  L153 p B1 q:=hq.imp_right (Qw hB)
lemma L108 {p:ℕ} {B:Z} {q:Q} (hq:L153 p B q):L153 p B (-q):=by
 rcases hq with rfl | h
 · exact Or.inl neg_zero
 · exact Or.inr (by rwa [vQ_neg])
lemma L117 {p:ℕ} [Fact p.Prime] {B:Z} {a b:Q}
  (ha:L153 p B a) (hb:L153 p B b):L153 p B (a+b):=by
 by_cases e5:a+b=0
 · exact Or.inl e5
 right
 rcases ha with rfl | ca
 · rw [zero_add] at e5 ⊢;exact hb.resolve_left e5
 ·
  rcases hb with rfl | fx
  · rwa [add_zero]
  · exact Qw (le_min ca fx) (padicValRat.min_le_padicValRat_add e5)
lemma L110 {p:ℕ} [Fact p.Prime] {B:Z} {a b:Q}
  (ha:L153 p B a) (hb:L153 p B b):L153 p B (a-b):=by
 rw [sub_eq_add_neg];exact L117 ha (L108 hb)
lemma L109 {p:ℕ} [Fact p.Prime] {B1 B2:Z} {a b:Q}
  (ha:L153 p B1 a) (hb:L153 p B2 b):L153 p (B1+B2) (a*b):=by
 by_cases e5:a*b=0
 · exact Or.inl e5
 right
 have uz:a≠0:=Wh e5
 have uy:b≠0:=QW e5
 rw [vQ_mul uz uy]
 exact Qu (ha.resolve_left uz) (hb.resolve_left uy)
lemma L84 {p:ℕ} [Fact p.Prime] {a b:Q}
  (ha:a≠0) (hb:L153 p (vQ p a+1) b) :
  a+b≠0∧vQ p (a+b)=vQ p a:=by
 rcases hb with rfl | fx
 · exact ⟨by simpa using ha,by simp⟩
 by_cases np:b=0
 · exact ⟨by simpa [np] using ha,by simp [np]⟩
 have e5:a+b≠0:=fun h0=>by
  have:=congrArg (vQ p) (ZQ h0)
  rw [vQ_neg] at this;omega
 have h:=vQ_add_min (p:=p) e5 ha np (by omega)
 rw [Zt (by omega)] at h
 exact ⟨e5,h⟩
lemma L82 {e1 e2:Z} {p δ c:ℕ} [Fact p.Prime] [NeZero c]
  (r:(RatPoint e1 e2) →+ ZMod c)
  (e58:∀   (x y:Q) (hP:(ratCurve e1 e2).Nonsingular x y),
   (1/2:R)*L149 (((r (.some x y hP)).val:R)/(c:R))*(δ:R)*log (p:R) ≤
    lamP e1 e2 p (.some x y hP))
  {N:ℕ} (P:Fin N→(RatPoint e1 e2)) (hP:Injective P) :
  ((N:R)^2/(12*(c:R)^2)-(N:R)/12)*(δ:R)*log (p:R) ≤
   ∑ i:Fin N,∑ j∈univ.filter (·≠i),lamP e1 e2 p (P i-P j):=by
 have hp:p.Prime:=Fact.out
 have gq:0 ≤ log (p:R):=Qr (by exact_mod_cast hp.one_lt.le)
 have mf:=L34 (c:=c) (λ i:Fin N↦ r (P i))
 have q8:∑ i:Fin N,∑ j:Fin N,L149 (((r (P i)-r (P j)).val:R)/(c:R)) =
   (N:R)*(1/6:R)+∑ i:Fin N,∑ j∈univ.filter (·≠i),
    L149 (((r (P i-P j)).val:R)/(c:R)):=by
  have h1:∀ i:Fin N,∑ j:Fin N,L149 (((r (P i)-r (P j)).val:R)/(c:R)) =
    (1/6:R)+∑ j∈univ.filter (·≠i),L149 (((r (P i-P j)).val:R)/(c:R)):=by
   intro i
   rw [← Wg _ _ (mem_univ i),sub_self]
   have h0:L149 (((0:ZMod c).val:R)/(c:R))=1/6:=by simp [L149]
   rw [h0];congr 1
   have kr:univ.erase i=univ.filter (·≠i):=by ext j;simp [ne_comm]
   rw [kr];apply Qc rfl;intro j _;rw [map_sub]
  simp only [h1,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
 rw [q8] at mf
 have qj:((N:R)^2/(12*(c:R)^2)-(N:R)/12)*(δ:R)*log (p:R) ≤
   ∑ i:Fin N,∑ j∈univ.filter (·≠i),
    (1/2:R)*L149 (((r (P i-P j)).val:R)/(c:R))*(δ:R)*log (p:R):=by
  have jp:∑ i:Fin N,∑ j∈univ.filter (·≠i),
    (1/2:R)*L149 (((r (P i-P j)).val:R)/(c:R))*(δ:R)*log (p:R) =
    (1/2:R)*(δ:R)*log (p:R) *
     ∑ i:Fin N,∑ j∈univ.filter (·≠i),L149 (((r (P i-P j)).val:R)/(c:R)):=by
   rw [mul_sum];apply Qc rfl;intro i _
   rw [mul_sum];apply Qc rfl;intro j _;ring
  rw [jp]
  have fk:0 ≤ (1/2:R)*(δ:R)*log (p:R):=by positivity
  have i8:(N:R)^2/(6*(c:R)^2)-(N:R)*(1/6:R) ≤
    ∑ i:Fin N,∑ j∈univ.filter (·≠i),L149 (((r (P i-P j)).val:R)/(c:R)):=by linarith
  have g9:=mll i8 fk
  have fp:(1/2:R)*(δ:R)*log (p:R)*((N:R)^2/(6*(c:R)^2)-(N:R)*(1/6:R)) =
    ((N:R)^2/(12*(c:R)^2)-(N:R)/12)*(δ:R)*log (p:R):=by ring
  linarith
 refine qj.trans (Qs λ i _↦ Qs λ j hj↦ ?_)
 have a8:P i-P j≠0:=snz (λ h↦ (Qd.mp hj).2 (hP h).symm)
 cases hD:P i-P j with
 | zero=>exact (a8 hD).elim
 | some x y hQ=>exact e58 x y hQ
lemma L95 {e1 e2:Z} {p:ℕ} [Fact p.Prime]
  (a4:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  (b8:vN p e1.natAbs=0)
  {x y:Q} (hP:(ratCurve e1 e2).Nonsingular x y)
  (hu:x-(e1:Q)≠0) (y7:0 < vQ p (x-(e1:Q)))
  (e45:vQ p (x-(e1:Q)) < (vN p (e1-e2).natAbs:Z)) :
  y≠0∧vQ p (y/(x-(e1:Q)))=0 ∧
   L153 p 1 ((y/(x-(e1:Q)))^2-(e1:Q)):=by
 set u:=x-(e1:Q)
 set d:=(e2:Q)-(e1:Q)
 have b4:(e1:Q)≠0:=icnz a4
 have c8:(e2:Q)≠0:=icnz h2
 have b7:(e1:Q)≠(e2:Q):=fun h=>a3 (Qo h)
 have r1:d≠0:=snz b7.symm
 have o6:vQ p (e1:Q)=0:=by rw [vQ_int,vZ,b8];rfl
 have w6:vQ p d=(vN p (e1-e2).natAbs:Z):=by
  have h1:d=(-(e1-e2:Z):Q):=by dsimp [d];push_cast;ring
  rw [h1,vQ_neg,vQ_int,vZ]
 have b3:y^2=(u+(e1:Q))*u*(u-d):=by
  have:=(L39 b4 c8 b7 x y).mp hP;dsimp [u,d];linear_combination this
 have ⟨o7,et⟩:=L84 (p:=p) (a:=(e1:Q)) (b:=u) b4 (Or.inr (by omega))
 rw [add_comm] at o7 et
 have ⟨w7,di⟩:=L84 (p:=p) (a:=u) (b:=-d) hu (Or.inr (by rw [vQ_neg,w6];omega))
 rw [← sub_eq_add_neg] at w7 di
 have n1:y≠0:=fun h0=>by
  rw [h0,Zb Qh] at b3;exact mnz (mnz o7 hu) w7 b3.symm
 have d3:=congrArg (vQ p) b3
 rw [sq,vQ_mul n1 n1,vQ_mul (mnz o7 hu) w7,
   vQ_mul o7 hu,et,o6,di] at d3
 have dg:vQ p (y/u)=0:=by rw [vQ_div n1 hu];omega
 have jb:(y/u)^2-(e1:Q)=(u-d)-(e1:Q)*d/u:=by
  rw [div_pow,b3];field_simp [hu];ring
 have nk:L153 p 1 ((y/u)^2-(e1:Q)):=by
  rw [jb]
  refine L110 (Or.inr (by rw [di];omega)) (Or.inr ?_)
  rw [vQ_div (mnz b4 r1) hu,vQ_mul b4 r1,o6,w6];omega
 exact ⟨n1,dg,nk⟩
noncomputable def L177 (e1 e2:Z) (p:ℕ) (u:Q):ℕ :=
 if u=0 then vN p (e1-e2).natAbs else min (vN p (e1-e2).natAbs) (vQ p u).toNat
lemma L166 (e1 e2:Z) (p:ℕ) (u:Q):L177 e1 e2 p u ≤ vN p (e1-e2).natAbs:=by
 dsimp [L177];split_ifs <;> [exact le_rfl;exact minLeft]
lemma L79 {e1 e2:Z} {p:ℕ} (hm:1 ≤ vN p (e1-e2).natAbs) {u:Q}
  (h:L177 e1 e2 p u=0):u≠0∧vQ p u ≤ 0:=by
 dsimp [L177] at h
 by_cases j5:u=0
 · rw [Qe j5] at h;omega
 ·
  rw [Qa j5] at h
  exact ⟨j5,toNat_eq_zero.mp (by omega)⟩
lemma L120 {e1 e2:Z} {p:ℕ} {u:Q}
  (b6:0 < L177 e1 e2 p u) (d4:L177 e1 e2 p u < vN p (e1-e2).natAbs) :
  u≠0∧vQ p u=(L177 e1 e2 p u:Z):=by
 dsimp [L177] at b6 d4 ⊢
 by_cases j5:u=0
 · rw [Qe j5] at d4;omega
 rw [Qa j5] at b6 d4 ⊢
 have pt:0 < (vQ p u).toNat:=by omega
 have dj:0 ≤ vQ p u:=by
  by_contra h;push Not at h;have:=toNat_eq_zero.mpr h.le;omega
 have e6:(vQ p u).toNat ≤ vN p (e1-e2).natAbs:=by omega
 rw [QB e6,Int.toNat_of_nonneg dj]
 exact ⟨j5,rfl⟩
lemma L91 {e1 e2:Z} {p:ℕ} {u:Q} (b6:0 < L177 e1 e2 p u) :
  L153 p (L177 e1 e2 p u:Z) u:=by
 by_cases j5:u=0
 · exact Or.inl j5
 right
 dsimp [L177] at b6 ⊢;rw [Qa j5] at b6 ⊢
 have pt:0 < (vQ p u).toNat:=by omega
 have dj:0 ≤ vQ p u:=by
  by_contra h;push Not at h;have:=toNat_eq_zero.mpr h.le;omega
 calc
  ((min (vN p (e1-e2).natAbs) (vQ p u).toNat:ℕ):Z)
   ≤ ((vQ p u).toNat:Z):=by exact_mod_cast minRight
  _ = vQ p u:=Int.toNat_of_nonneg dj
lemma L25 {e1 e2:Z} {p:ℕ} [Fact p.Prime]
  (n8:p≠2) (a4:e1≠0) (a5:e2≠0) (f0:e1≠e2)
  (b8:vN p e1.natAbs=0) (hm:1 ≤ vN p (e1-e2).natAbs)
  {x1 y1 x2 y2 x3 y3 ℓ μ:Q}
  (i9:(ratCurve e1 e2).Nonsingular x1 y1)
  (i1:(ratCurve e1 e2).Nonsingular x2 y2)
  (k6:(ratCurve e1 e2).Nonsingular x3 y3)
  (f4:y1=ℓ*(x1-(e1:Q))+μ) (f2:y2=ℓ*(x2-(e1:Q))+μ) (t9:y3=ℓ*(x3-(e1:Q))+μ)
  (r3:(x1-(e1:Q))+(x2-(e1:Q))+(x3-(e1:Q))=ℓ^2-(e1:Q)+((e2:Q)-(e1:Q)))
  (f9:(x1-(e1:Q))*(x2-(e1:Q))+(x2-(e1:Q))*(x3-(e1:Q))+(x3-(e1:Q))*(x1-(e1:Q)) =
   -((e1:Q)*((e2:Q)-(e1:Q))+2*ℓ*μ))
  (d5:(x1-(e1:Q))*(x2-(e1:Q))*(x3-(e1:Q))=μ^2)
  (nh:L177 e1 e2 p (x1-(e1:Q)) ≤ L177 e1 e2 p (x2-(e1:Q)))
  (jk:L177 e1 e2 p (x2-(e1:Q)) ≤ L177 e1 e2 p (x3-(e1:Q))) :
  let m:=vN p (e1-e2).natAbs
  let u1:=x1-(e1:Q);let u2:=x2-(e1:Q);let u3:=x3-(e1:Q)
  let k:=L177 e1 e2 p
  (k u1=0∧k u2=0∧k u3=0) ∨
  (k u1=0∧0 < k u2∧k u2=k u3∧(k u2 < m→u2≠0∧u3≠0∧L153 p 1 (y2/u2+y3/u3))) ∨
  (0 < k u1∧k u3 < m∧k u1+k u2=k u3∧u1≠0∧u2≠0∧u3≠0 ∧
   (y1/u1+y2/u2≠0∧vQ p (y1/u1+y2/u2)=0) ∧
   L153 p 1 (y1/u1+y3/u3)∧L153 p 1 (y2/u2+y3/u3)) ∨
  (0 < k u1∧k u3 < m∧k u1+k u2+k u3=2*m∧u1≠0∧u2≠0∧u3≠0 ∧
   (y1/u1+y2/u2≠0∧vQ p (y1/u1+y2/u2)=0) ∧
   (y1/u1+y3/u3≠0∧vQ p (y1/u1+y3/u3)=0) ∧
   (y2/u2+y3/u3≠0∧vQ p (y2/u2+y3/u3)=0)) ∨
  (0 < k u1∧k u2 < m∧k u3=m∧k u1+k u2=m∧u1≠0∧u2≠0 ∧
   (y1/u1+y2/u2≠0∧vQ p (y1/u1+y2/u2)=0)):=by
 intro m u1 u2 u3 k
 change k u1 ≤ k u2 at nh
 change k u2 ≤ k u3 at jk
 change u1*u2*u3=μ^2 at d5
 set d:=(e2:Q)-(e1:Q)
 have hp:p.Prime:=Fact.out
 have b4:(e1:Q)≠0:=icnz a4
 have r1:d≠0:=snz (λ h↦ f0 (Qo h.symm))
 have o6:vQ p (e1:Q)=0:=by rw [vQ_int,vZ,b8];rfl
 have w6:vQ p d=(m:Z):=by
  have h1:d=(-(e1-e2:Z):Q):=by dsimp [d];push_cast;ring
  rw [h1,vQ_neg,vQ_int,vZ]
 have j4:vQ p ((e1:Q)*d)=(m:Z):=by rw [vQ_mul b4 r1,o6,w6,zero_add]
 have n5:vQ p (2:Q)=0:=by
  rw [show (2:Q)=((2:Z):Q) by rfl,vQ_int,vZ]
  exact_mod_cast vN_zero (λ hd↦ n8 ((QQ hp prime_two).mp hd))
 have ng:∀ u,k u ≤ m:=L166 e1 e2 p
 have zi:∀ {u},k u=0→u≠0∧vQ p u ≤ 0:=L79 hm
 have z1:∀ {u},0 < k u→k u < m→u≠0∧vQ p u=(k u:Z):=L120
 have m4:∀ {u},0 < k u→L153 p (k u:Z) u:=L91
 have p9:u1≠0→u2≠0→u3≠0→μ≠0∧2*vQ p μ=vQ p u1+vQ p u2+vQ p u3:=by
  intro h1 h2 h3
  have t8:μ≠0:=fun h0=>mnz (mnz h1 h2) h3 (by rw [d5,h0,Zb Qh])
  have hv:=congrArg (vQ p) d5
  rw [sq,vQ_mul t8 t8,vQ_mul (mnz h1 h2) h3,vQ_mul h1 h2] at hv
  exact ⟨t8,by omega⟩
 have io:∀ {B:Z},B ≤ 0→L153 p B u1→L153 p B u2→L153 p B u3 →
   ℓ=0∨B ≤ 2*vQ p ℓ:=by
  intro B j7 h1 h2 h3
  by_cases y6:ℓ=0
  · exact Or.inl y6
  right
  have f5:ℓ^2=u1+u2+u3+(e1:Q)-d:=by linear_combination -r3
  have d7:=L110 (L117 (L117 (L117 h1 h2) h3) (Or.inr (by rw [o6];exact j7)))
   (Or.inr (by rw [w6];omega))
  rw [← f5] at d7
  have a75:=d7.resolve_left (pnz 2 y6)
  rw [sq,vQ_mul y6 y6] at a75;omega
 have ay:∀ (n2:u1≠0) (g3:u2≠0),vQ p u1 ≤ 0 →
   vQ p u1+vQ p u2 < (m:Z) →
   L153 p (max (vQ p u1) (vQ p u2)+1) u3 →
   L153 p (min (vQ p u1) (vQ p u2)) u3 →
   False:=by
  intro n2 g3 gk c06 am ir
  have tc:u1*u2≠0:=mnz n2 g3
  have ak:vQ p (u1*u2)=vQ p u1+vQ p u2:=vQ_mul n2 g3
  have vv:L153 p (vQ p (u1*u2)+1) (u2*u3+u3*u1+(e1:Q)*d):=by
   refine L117 (L117 ?_ ?_) (Or.inr (by rw [j4,ak];omega))
   · exact L94 (by rw [ak];omega) (L109 (Or.inr le_rfl) am)
   · exact L94 (by rw [ak];omega) (L109 am (Or.inr le_rfl))
  have nw:-(2*ℓ*μ)=u1*u2+(u2*u3+u3*u1+(e1:Q)*d):=by linear_combination -f9
  have ⟨r5,bk⟩:=L84 tc vv
  rw [← nw] at r5 bk
  rw [Ql] at r5
  rw [vQ_neg,ak] at bk
  have dc:ℓ≠0:=fun h0=>r5 (by rw [h0];ring)
  have b9:μ≠0:=fun h0=>r5 (by rw [h0];ring)
  have a9:u3≠0:=fun h0=>b9 (QD.mp (by rw [← d5,h0,mul_zero]))
  obtain ⟨_,ee⟩:=p9 n2 g3 a9
  have h35:max (vQ p u1) (vQ p u2)+1 ≤ vQ p u3:=am.resolve_left a9
  rw [vQ_mul (mnz Qh dc) b9,vQ_mul Qh dc,n5,zero_add] at bk
  have h19:=(io (B:=min (vQ p u1) (vQ p u2)) (by omega)
   (Or.inr minLeft) (Or.inr minRight) ir).resolve_left dc
  omega
 by_cases ow:k u1=0
 ·
  obtain ⟨a7,gk⟩:=zi ow
  by_cases wm:k u2=0
  ·
   obtain ⟨a6,b96⟩:=zi wm
   left;refine ⟨ow,wm,?_⟩
   by_contra d37
   have cq:0 < k u3:=Qk d37
   have nk:L153 p 1 u3:=L94 (by omega:(1:Z) ≤ (k u3:Z)) (m4 cq)
   exact ay a7 a6 gk (by omega) (L94 (by omega) nk) (L94 (by omega) nk)
  have j9:0 < k u2:=Qk wm
  right;left
  have un:k u2=k u3:=by
   apply Q7 jk
   by_contra f8;push Not at f8
   have cr:k u2 < m:=Qi f8 (ng u3)
   obtain ⟨a6,s5⟩:=z1 j9 cr
   have v3:L153 p (max (vQ p u1) (vQ p u2)+1) u3 :=
    L94 (by omega:max (vQ p u1) (vQ p u2)+1 ≤ (k u3:Z)) (m4 (by omega:0 < k u3))
   exact ay a7 a6 gk (by omega) v3 (L94 (by omega) v3)
  refine ⟨ow,j9,un,λ cr↦ ?_⟩
  obtain ⟨a6,s5⟩:=z1 j9 cr
  obtain ⟨a9,iu⟩:=z1 (by omega) (by omega:k u3 < m)
  obtain ⟨b9,ee⟩:=p9 a7 a6 a9
  refine ⟨a6,a9,?_⟩
  rw [L64 (e1:=(e1:Q)) (d:=d) (ℓ:=ℓ) (μ:=μ) (u1:=u2) (u2:=u3) (u3:=u1)
   f2 t9 (by linear_combination f9) (by linear_combination d5) a6 a9 b9]
  by_cases y0:(e1:Q)*d+u2*u3=0
  · exact Or.inl (by rw [y0,neg_zero,ZO])
  right;rw [vQ_div (Ql.mpr y0) b9,vQ_neg]
  have jh:=(L117 (p:=p) (B:=min (m:Z) (2*(k u2:Z)))
   (Or.inr (by rw [j4];exact minLeft))
   (Or.inr (by rw [vQ_mul a6 a9,s5,iu,← un];exact Qw minRight (by omega)))).resolve_left y0
  omega
 have k1:0 < k u1:=Qk ow
 have j9:0 < k u2:=Qi k1 nh
 have cq:0 < k u3:=Qi j9 jk
 have i2:ℓ≠0∧vQ p ℓ=0:=by
  have f5:ℓ^2=(e1:Q)+(u1+u2+u3-d):=by linear_combination -r3
  have dp:L153 p 1 (u1+u2+u3-d) :=
   L110 (L117 (L117 (L94 (by omega) (m4 k1))
    (L94 (by omega) (m4 j9))) (L94 (by omega) (m4 cq)))
    (Or.inr (by rw [w6];omega))
  have ⟨ek,dd⟩:=L84 (p:=p) (a:=(e1:Q)) (b:=u1+u2+u3-d) b4 (by rw [o6];exact dp)
  rw [← f5] at ek dd;rw [o6] at dd
  have y6:ℓ≠0:=fun h0=>ek (by rw [h0,Zb Qh])
  rw [sq,vQ_mul y6 y6] at dd
  exact ⟨y6,by omega⟩
 by_cases kk:k u3 < m
 ·
  obtain ⟨a7,dh⟩:=z1 k1 (by omega)
  obtain ⟨a6,s5⟩:=z1 j9 (by omega)
  obtain ⟨a9,iu⟩:=z1 cq kk
  obtain ⟨b9,ee⟩:=p9 a7 a6 a9
  have ⟨cd,k7,_⟩:=L95 a4 a5 f0 b8 i9 a7 (by change 0 < vQ p u1;omega) (by change vQ p u1 < (m:Z);omega)
  have ⟨ye,n4,_⟩:=L95 a4 a5 f0 b8 i1 a6 (by change 0 < vQ p u2;omega) (by change vQ p u2 < (m:Z);omega)
  have ⟨yc,r7,_⟩:=L95 a4 a5 f0 b8 k6 a9 (by change 0 < vQ p u3;omega) (by change vQ p u3 < (m:Z);omega)
  change vQ p (y1/u1)=0 at k7
  change vQ p (y2/u2)=0 at n4
  change vQ p (y3/u3)=0 at r7
  have z0:¬ (L153 p 1 (y1/u1+y2/u2)∧L153 p 1 (y1/u1+y3/u3)∧L153 p 1 (y2/u2+y3/u3)):=by
   rintro ⟨a3,om,ag⟩
   have b11:2*(y1/u1)=(y1/u1+y2/u2)+(y1/u1+y3/u3)-(y2/u2+y3/u3):=by ring
   have d7:=L110 (L117 a3 om) ag
   rw [← b11] at d7
   have b6:=d7.resolve_left (mnz Qh (Q3 cd a7))
   rw [vQ_mul Qh (Q3 cd a7),n5,k7] at b6;omega
  have b94:(k u3:Z) ≤ vQ p μ:=by
   have b3:μ/u3=y3/u3 - ℓ:=by rw [t9];field_simp [a9];ring
   have d7:=(L110 (p:=p) (B:=0) (a:=y3/u3) (b:=ℓ) (Or.inr (by omega)) (Or.inr (by omega))).resolve_left (b3 ▸ Q3 b9 a9)
   rw [← b3,vQ_div b9 a9,iu] at d7;omega
  have n7:=L64 (e1:=(e1:Q)) (d:=d) (ℓ:=ℓ) (μ:=μ) (u1:=u1) (u2:=u2) (u3:=u3) f4 f2 f9 d5 a7 a6 b9
  have u6:=L64 (e1:=(e1:Q)) (d:=d) (ℓ:=ℓ) (μ:=μ) (u1:=u1) (u2:=u3) (u3:=u2) f4 t9 (by linear_combination f9) (by linear_combination d5) a7 a9 b9
  have u5:=L64 (e1:=(e1:Q)) (d:=d) (ℓ:=ℓ) (μ:=μ) (u1:=u2) (u2:=u3) (u3:=u1) f2 t9 (by linear_combination f9) (by linear_combination d5) a6 a9 b9
  have o3:∀ {a b:Q} (ha:a≠0) (hb:b≠0),
    vQ p μ < (m:Z)→ vQ p μ < vQ p a+vQ p b →
    L153 p 1 (-(e1*d+a*b)/μ):=by
   intro a b ha hb g38 e81
   by_cases h0:(e1:Q)*d+a*b=0
   · exact Or.inl (by rw [h0,neg_zero,ZO])
   ·
    right;rw [vQ_div (Ql.mpr h0) b9,vQ_neg]
    have jh:=(L117 (p:=p) (B:=vQ p μ+1)
     (Or.inr (by rw [j4];omega)) (Or.inr (by rw [vQ_mul ha hb];omega))).resolve_left h0
    omega
  have bp:∀ {a b:Q} (ha:a≠0) (hb:b≠0),
    (vQ p μ=vQ p a+vQ p b∧vQ p a+vQ p b < (m:Z)) ∨
    (vQ p μ=(m:Z)∧(m:Z) < vQ p a+vQ p b) →
    -(e1*d+a*b)/μ≠0∧vQ p (-(e1*d+a*b)/μ)=0:=by
   intro a b ha hb y4
   rcases y4 with ⟨hμe,d4⟩ | ⟨hμe,f8⟩
   ·
    have ⟨a8,hv⟩:=L84 (p:=p) (a:=a*b) (b:=(e1:Q)*d) (mnz ha hb)
     (Or.inr (by rw [vQ_mul ha hb,j4];omega))
    rw [add_comm] at a8 hv;rw [vQ_mul ha hb] at hv
    exact ⟨Q3 (Ql.mpr a8) b9,by rw [vQ_div (Ql.mpr a8) b9,vQ_neg,hv];omega⟩
   ·
    have ⟨a8,hv⟩:=L84 (p:=p) (a:=(e1:Q)*d) (b:=a*b) (mnz b4 r1)
     (Or.inr (by rw [vQ_mul ha hb,j4];omega))
    rw [j4] at hv
    exact ⟨Q3 (Ql.mpr a8) b9,by rw [vQ_div (Ql.mpr a8) b9,vQ_neg,hv];omega⟩
  by_cases e31:k u1+k u2 < m
  ·
   have a80:k u1+k u2=k u3:=by
    by_contra g30
    apply z0;rw [n7,u6,u5]
    exact ⟨o3 a7 a6 (by omega) (by omega),
        o3 a7 a9 (by omega) (by omega),
        o3 a6 a9 (by omega) (by omega)⟩
   right;right;left
   refine ⟨k1,kk,a80,a7,a6,a9,?_,?_,?_⟩
   · rw [n7];exact bp a7 a6 (Or.inl (by omega))
   · rw [u6];exact o3 a7 a9 (by omega) (by omega)
   · rw [u5];exact o3 a6 a9 (by omega) (by omega)
  have e90:k   u1+k u2+k u3=2*m:=by
   by_contra e75
   rcases Q9 e75 with j00 | j06
   ·
    apply z0;rw [n7,u6,u5]
    exact ⟨o3 a7 a6 (by omega) (by omega),
        o3 a7 a9 (by omega) (by omega),
        o3 a6 a9 (by omega) (by omega)⟩
   have ⟨a8,hv⟩:=L84 (p:=p) (a:=(e1:Q)*d) (b:=u1*u2) (mnz b4 r1)
    (Or.inr (by rw [vQ_mul a7 a6,j4];omega))
   have g60:=(L117 (p:=p) (B:=0) (a:=y1/u1) (b:=y2/u2) (Or.inr (by omega)) (Or.inr (by omega))).resolve_left
    (n7 ▸ Q3 (Ql.mpr a8) b9)
   rw [n7,vQ_div (Ql.mpr a8) b9,vQ_neg,hv,j4] at g60;omega
  right;right;right;left
  refine ⟨k1,kk,e90,a7,a6,a9,?_,?_,?_⟩
  · rw [n7];exact bp a7 a6 (Or.inr (by omega))
  · rw [u6];exact bp a7 a9 (Or.inr (by omega))
  · rw [u5];exact bp a6 a9 (Or.inr (by omega))
 have zj:k u3=m:=Q7 (ng u3) (Wn.mp kk)
 have bu:L153 p (m:Z) u3:=by rw [← zj];exact m4 cq
 have s4:∀ B:Z,(2*B-1 ≤ (k u1:Z)+(k u2:Z)+(m:Z))→L153 p B (2*ℓ*μ):=by
  intro B hB
  by_cases t8:μ=0
  · exact Or.inl (by rw [t8,mul_zero])
  right
  have a7:u1≠0:=fun h=>t8 (QD.mp (by rw [← d5,h];ring))
  have a6:u2≠0:=fun h=>t8 (QD.mp (by rw [← d5,h];ring))
  have a9:u3≠0:=fun h=>t8 (QD.mp (by rw [← d5,h];ring))
  obtain ⟨_,ee⟩:=p9 a7 a6 a9
  have h1:=(m4 k1).resolve_left a7
  have h2:=(m4 j9).resolve_left a6
  have h3:=bu.resolve_left a9
  rw [vQ_mul (mnz Qh i2.1) t8,vQ_mul Qh i2.1,n5,i2.2]
  omega
 have cr:k u2 < m:=by
  by_contra ro;push Not at ro
  have d38:k u2=m:=Q7 (ng u2) ro
  have b48:L153 p (m:Z) u2:=by rw [← d38];exact m4 j9
  have x5:(e1:Q)*d=-(u1*u2+u2*u3+u3*u1+2*ℓ*μ):=by linear_combination f9
  have o0:L153 p ((m:Z)+1) ((e1:Q)*d):=by
   rw [x5];apply L108
   refine L117 (L117 (L117 ?_ ?_) ?_) (s4 ((m:Z)+1) (by omega))
   · exact L94 (by omega) (L109 (m4 k1) b48)
   · exact L94 (by omega) (L109 b48 bu)
   · exact L94 (by omega) (L109 bu (m4 k1))
  have:=o0.resolve_left (mnz b4 r1);omega
 obtain ⟨a7,dh⟩:=z1 k1 (by omega)
 obtain ⟨a6,s5⟩:=z1 j9 cr
 have b12:k u1+k u2=m:=by
  by_contra e73
  rcases Q9 e73 with i98 | j04
  ·
   have mr:u1*u2=-(u2*u3+u3*u1+(e1:Q)*d+2*ℓ*μ):=by linear_combination f9
   have o0:L153 p ((k u1+k u2:Z)+1) (u1*u2):=by
    rw [mr];apply L108
    refine L117 (L117 (L117 ?_ ?_) (Or.inr (by rw [j4];omega)))
     (s4 ((k u1+k u2:Z)+1) (by omega))
    · exact L94 (by omega) (L109 (m4 j9) bu)
    · exact L94 (by omega) (L109 bu (m4 k1))
   have:=o0.resolve_left (mnz a7 a6)
   rw [vQ_mul a7 a6,dh,s5] at this;omega
  have x5:(e1:Q)*d=-(u1*u2+u2*u3+u3*u1+2*ℓ*μ):=by linear_combination f9
  have o0:L153 p ((m:Z)+1) ((e1:Q)*d):=by
   rw [x5];apply L108
   refine L117 (L117 (L117
    (Or.inr (by rw [vQ_mul a7 a6,dh,s5];omega)) ?_) ?_)
    (s4 ((m:Z)+1) (by omega))
   · exact L94 (by omega) (L109 (m4 j9) bu)
   · exact L94 (by omega) (L109 bu (m4 k1))
  have:=o0.resolve_left (mnz b4 r1);omega
 right;right;right;right
 refine ⟨k1,cr,zj,b12,a7,a6,?_⟩
 have mu:y1/u1+y2/u2=2*ℓ+μ*(u1+u2)/(u1*u2):=by
  rw [f4,f2];field_simp [a7,a6];ring
 rw [mu]
 have pw:vQ p (2*ℓ)=0:=by rw [vQ_mul Qh i2.1,n5,i2.2,add_zero]
 have dp:L153 p 1 (μ*(u1+u2)/(u1*u2)):=by
  by_cases aa:μ*(u1+u2)/(u1*u2)=0
  · exact Or.inl aa
  right
  have b9:μ≠0:=fun h=>aa (by rw [h,zero_mul,ZO])
  have w8:u1+u2≠0:=fun h=>aa (by rw [h,mul_zero,ZO])
  have a9:u3≠0:=fun h=>b9 (QD.mp (by rw [← d5,h,mul_zero]))
  obtain ⟨_,ee⟩:=p9 a7 a6 a9
  have j19:=bu.resolve_left a9
  have e40:=(L117 (p:=p) (B:=(k u1:Z)) (L94 (by omega) (m4 k1))
   (L94 (by omega) (m4 j9))).resolve_left w8
  rw [vQ_div (mnz b9 w8) (mnz a7 a6),
    vQ_mul b9 w8,vQ_mul a7 a6,dh,s5]
  omega
 have ⟨a8,hv⟩:=L84 (p:=p) (a:=2*ℓ) (b:=μ*(u1+u2)/(u1*u2))
  (mnz Qh i2.1) (by rw [pw];exact dp)
 rw [pw] at hv;exact ⟨a8,hv⟩
private abbrev SortedChords {e1 e2 : Z} {G : Type*} [AddCommGroup G]
  (k : Q → ℕ) (rFun : (RatPoint e1 e2) → G) : Prop :=
  ∀ {x1 y1 x2 y2 x3 y3 ℓ μ:Q}
    (i9:(ratCurve e1 e2).Nonsingular x1 y1)
    (i1:(ratCurve e1 e2).Nonsingular x2 y2)
    (k6:(ratCurve e1 e2).Nonsingular x3 y3),
    y1=ℓ*(x1-(e1:Q))+μ→y2=ℓ*(x2-(e1:Q))+μ→y3=ℓ*(x3-(e1:Q))+μ →
    (x1-(e1:Q))+(x2-(e1:Q))+(x3-(e1:Q))=ℓ^2-(e1:Q)+((e2:Q)-(e1:Q)) →
    (x1-(e1:Q))*(x2-(e1:Q))+(x2-(e1:Q))*(x3-(e1:Q))+(x3-(e1:Q))*(x1-(e1:Q)) =
     -((e1:Q)*((e2:Q)-(e1:Q))+2*ℓ*μ) →
    (x1-(e1:Q))*(x2-(e1:Q))*(x3-(e1:Q))=μ^2 →
    k (x1-(e1:Q)) ≤ k (x2-(e1:Q))→k (x2-(e1:Q)) ≤ k (x3-(e1:Q)) →
    rFun (.some x1 y1 i9)+rFun (.some x2 y2 i1)+rFun (.some x3 y3 k6)=0

private theorem chordMapAdd {e1 e2 : Z} {G : Type*} [AddCommGroup G]
  (b4 : (e1:ℚ) ≠ 0) (c8 : (e2:ℚ) ≠ 0) (b7 : (e1:ℚ) ≠ (e2:ℚ))
  (rFun : (RatPoint e1 e2) → G) (k : ℚ → ℕ)
  (de : rFun 0 = 0) (j6 : ∀ P, rFun (-P) = -rFun P)
  (j1 : SortedChords k rFun) (P Q : (RatPoint e1 e2)) :
  rFun (P + Q) = rFun P + rFun Q := by
  cases P with
  | zero=>rw [show Point.zero=0 from rfl,zero_add];simp [de]
  | some x1 y1 i9 =>
   cases Q with
   | zero=>rw [show Point.zero=0 from rfl,add_zero];simp [de]
   | some x2 y2 i1 =>
    by_cases f1:x1=x2∧y1=(ratCurve e1 e2).negY x2 y2
    ·
     rw [Point.add_of_Y_eq f1.1 f1.2]
     have xi:Point.some x2 y2 i1=-(.some x1 y1 i9):=by
      rw [Point.neg_some]
      simp only [Point.some.injEq,L152]
      rw [L152] at f1;exact ⟨f1.1.symm,by linear_combination f1.2⟩
     rw [xi,j6,add_neg_cancel,de]
    rw [QF f1]
    have hv:=L31 b4 c8 b7 i9 i1 f1
    let ℓ:=(ratCurve e1 e2).slope x1 x2 y1 y2
    let x3:=(ratCurve e1 e2).addX x1 x2 ℓ
    let y3:=(ratCurve e1 e2).addY x1 x2 y1 ℓ
    have k6:(ratCurve e1 e2).Nonsingular x3 (-y3):=by
     rw [L39 b4 c8 b7,neg_sq]
     exact (L39 b4 c8 b7 x3 y3).mp (Wv i9 i1 f1)
    have xe:rFun (.some x1 y1 i9)+rFun (.some x2 y2 i1)+rFun (.some x3 (-y3) k6)=0:=by
     have vp:∀ {u v w:G},u+v+w=0→v+u+w=0:=fun {u v w} h=>by rwa [add_comm u v] at h
     have mw:∀ {u v w:G},u+v+w=0→v+w+u=0:=fun {u v w} h=>by
      rw [add_assoc,add_comm u (v+w)] at h;exact h
     rcases Zv (k (x1-(e1:ℚ))) (k (x2-(e1:ℚ))) with a3 | h21
     ·
      rcases Zv (k (x2-(e1:ℚ))) (k (x3-(e1:ℚ))) with ag | h32
      · exact j1 i9 i1 k6 hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2 a3 ag
      ·
       rcases Zv (k (x1-(e1:ℚ))) (k (x3-(e1:ℚ))) with om | h31
       · exact vp (mw (mw (j1 i9 k6 i1 hv.1 hv.2.2.1 hv.2.1 (by linear_combination hv.2.2.2.1) (by linear_combination hv.2.2.2.2.1) (by linear_combination hv.2.2.2.2.2) om h32)))
       · exact mw (j1 k6 i9 i1 hv.2.2.1 hv.1 hv.2.1 (by linear_combination hv.2.2.2.1) (by linear_combination hv.2.2.2.2.1) (by linear_combination hv.2.2.2.2.2) h31 a3)
     rcases Zv (k (x1-(e1:ℚ))) (k (x3-(e1:ℚ))) with om | h31
     · exact vp (j1 i1 i9 k6 hv.2.1 hv.1 hv.2.2.1 (by linear_combination hv.2.2.2.1) (by linear_combination hv.2.2.2.2.1) (by linear_combination hv.2.2.2.2.2) h21 om)
     ·
      rcases Zv (k (x2-(e1:ℚ))) (k (x3-(e1:ℚ))) with ag | h32
      · exact mw (mw (j1 i1 k6 i9 hv.2.1 hv.2.2.1 hv.1 (by linear_combination hv.2.2.2.1) (by linear_combination hv.2.2.2.2.1) (by linear_combination hv.2.2.2.2.2) ag h31))
      · exact vp (mw (j1 k6 i1 i9 hv.2.2.1 hv.2.1 hv.1 (by linear_combination hv.2.2.2.1) (by linear_combination hv.2.2.2.2.1) (by linear_combination hv.2.2.2.2.2) h32 h21))
    have e70:Point.some x3 (-y3) k6=-(.some x3 y3 (Wv i9 i1 f1)):=by
     rw [Point.neg_some];simp only [L152]
    rw [e70,j6] at xe
    exact (eq_of_sub_eq_zero (by rwa [← sub_eq_add_neg] at xe)).symm

lemma L75 {e1 e2:Z} {p:ℕ} [Fact p.Prime]
  (n8:p≠2) (a4:e1≠0) (a5:e2≠0) (a3:e1≠e2)
  (b8:vN p e1.natAbs=0) (k8:vN p e2.natAbs=0)
  (hm:1 ≤ vN p (e1-e2).natAbs) :
  let m:=vN p (e1-e2).natAbs
  ∃ c:ℕ,1 ≤ c∧c ≤ 2*m ∧
   ∀ {N:ℕ} (P:Fin N→(RatPoint e1 e2)),Injective P →
    ((N:R)^2/(12*(c:R)^2)-(N:R)/12)*((2*m:ℕ):R)*log (p:R) ≤
     ∑ i:Fin N,∑ j∈univ.filter (·≠i),lamP e1 e2 p (P i-P j):=by
 intro m
 classical
 have hp:p.Prime:=Fact.out
 have b4:(e1:Q)≠0:=icnz a4
 have c8:(e2:Q)≠0:=icnz a5
 have b7:(e1:Q)≠(e2:Q):=fun h=>a3 (Qo h)
 have jg:¬ (p:Z)∣e1:=fun hd=>by
  have:=ord_pos_of_dvd (inaz a4) (indp hd);omega
 have n5:vQ p (2:Q)=0:=by
  rw [show (2:Q)=((2:Z):Q) by rfl,vQ_int,vZ]
  exact_mod_cast vN_zero (λ hd↦ n8 ((QQ hp prime_two).mp hd))
 let k:=L177 e1 e2 p
 by_cases q8:∃ α:Z,(p:Z)∣α^2-e1
 ·
  obtain ⟨α,hα⟩:=q8
  have b18:¬ (p:Z)∣α:=fun hd=>jg (by
   have h1:(p:Z)∣α^2:=by obtain ⟨q,rfl⟩:=hd;exact ⟨p*q^2,by ring⟩
   simpa using QV h1 hα)
  have ya:(α:Q)≠0:=icnz (λ h↦ b18 (h ▸ QM _))
  have hvα:vQ p (α:Q)=0:=by
   rw [vQ_int,vZ]
   exact_mod_cast vN_zero (λ hd↦ b18 (indm hd))
  have c83:L153 p 1 ((α:Q)^2-(e1:Q)):=by
   by_cases h0:(α:Q)^2-(e1:Q)=0
   · exact Or.inl h0
   right
   have d2:(α:Q)^2-(e1:Q)=((α^2-e1:Z):Q):=by push_cast;rfl
   rw [d2,vQ_int,vZ]
   have a8:α^2-e1≠0:=fun h=>h0 (by rw [d2,h,Int.cast_zero])
   exact_mod_cast ord_pos_of_dvd (inaz a8) (indp hα)
  let isPlus (q:Q):Prop:=L153 p 1 (q-(α:Q))
  have f3:∀ {q:Q},vQ p q=0→L153 p 1 (q^2-(e1:Q)) →
    (isPlus q↔¬ isPlus (-q)):=by
   intro q cf f5
   have fj:¬ (isPlus q∧isPlus (-q)):=by
    rintro ⟨h1,h2⟩
    have h2α:-2*(α:Q)=(q-(α:Q))+(-q-(α:Q)):=by ring
    have b6:=(L117 h1 h2).resolve_left (h2α ▸ mnz (Ql.mpr Qh) ya)
    rw [← h2α,vQ_mul (Ql.mpr Qh) ya,vQ_neg,n5,hvα] at b6;omega
   have fy:isPlus q∨isPlus (-q):=by
    by_cases h1:q-(α:Q)=0;· exact Or.inl (Or.inl h1)
    by_cases h2:q+(α:Q)=0;· exact Or.inr (Or.inl (by linarith))
    have p8:(q-(α:Q))*(q+(α:Q))=(q^2-(e1:Q))-((α:Q)^2-(e1:Q)):=by ring
    have d7:=(L110 f5 c83).resolve_left (p8 ▸ mnz h1 h2)
    rw [← p8,vQ_mul h1 h2] at d7
    have hg1:=(L110 (p:=p) (B:=0) (Or.inr cf.ge) (Or.inr hvα.ge)).resolve_left h1
    have hg2:=(L117 (p:=p) (B:=0) (Or.inr cf.ge) (Or.inr hvα.ge)).resolve_left h2
    by_cases cn:1 ≤ vQ p (q-(α:Q))
    · exact Or.inl (Or.inr cn)
    · right;right;rw [show -q-(α:Q)=-(q+(α:Q)) by ring,vQ_neg];omega
   exact ⟨λ h1 h2↦ fj ⟨h1,h2⟩,λ h2↦ fy.resolve_right h2⟩
  have c6:∀ {q1 q2:Q},vQ p q1=0→ vQ p q2=0 →
    L153 p 1 (q1^2-(e1:Q))→L153 p 1 (q2^2-(e1:Q)) →
    ((isPlus q1↔isPlus q2)↔(q1+q2≠0∧vQ p (q1+q2)=0)):=by
   intro q1 q2 iz px q9 s1
   have vo:vQ p (2*(α:Q))=0:=by rw [vQ_mul Qh ya,n5,hvα,add_zero]
   constructor
   ·
    intro x4
    by_cases h1:isPlus q1
    ·
     have h2:isPlus q2:=x4.mp h1
     have d6:q1+q2=2*(α:Q)+((q1-(α:Q))+(q2-(α:Q))):=by ring
     have ⟨a8,hv⟩:=L84 (p:=p) (a:=2*(α:Q)) (b:=(q1-(α:Q))+(q2-(α:Q)))
      (mnz Qh ya) (by rw [vo,zero_add];exact L117 h1 h2)
     rw [← d6] at a8 hv;rw [vo] at hv;exact ⟨a8,hv⟩
    have g2:isPlus (-q1):=by by_contra h;exact h1 ((f3 iz q9).mpr h)
    have e7:isPlus (-q2):=by by_contra h;exact h1 (x4.mpr ((f3 px s1).mpr h))
    have d6:-(q1+q2)=2*(α:Q)+((-q1-(α:Q))+(-q2-(α:Q))):=by ring
    have ⟨a8,hv⟩:=L84 (p:=p) (a:=2*(α:Q)) (b:=(-q1-(α:Q))+(-q2-(α:Q)))
     (mnz Qh ya) (by rw [vo,zero_add];exact L117 g2 e7)
    rw [← d6] at a8 hv;rw [Ql] at a8;rw [vQ_neg,vo] at hv;exact ⟨a8,hv⟩
   rintro ⟨a8,ci⟩
   by_contra p5
   have d9:(isPlus q1∧isPlus (-q2))∨(isPlus (-q1)∧isPlus q2):=by
    by_cases h1:isPlus q1
    · left;refine ⟨h1,?_⟩;by_contra h2;exact p5 ⟨λ _↦ (f3 px s1).mpr h2,λ _↦ h1⟩
    ·
     right;have h2:isPlus q2:=by by_contra e7;exact p5 ⟨λ h↦ absurd h h1,λ h↦ absurd h e7⟩
     refine ⟨?_,h2⟩;by_contra g2;exact h1 ((f3 iz q9).mpr g2)
   rcases d9 with ⟨h1,h2⟩ | ⟨h1,h2⟩
   ·
    have b3:q1+q2=(q1-(α:Q))-(-q2-(α:Q)):=by ring
    have b6:=(L110 h1 h2).resolve_left (b3 ▸ a8);rw [← b3,ci] at b6;omega
   ·
    have b3:q1+q2=(q2-(α:Q))-(-q1-(α:Q)):=by ring
    have b6:=(L110 h2 h1).resolve_left (b3 ▸ a8);rw [← b3,ci] at b6;omega
  have:NeZero (2*m):=⟨by omega⟩
  let rFun:(RatPoint e1 e2)→ZMod (2*m):=fun P =>
   match P with
   | 0=>0
   | .some x y _ =>
    let ku:=k (x-(e1:Q))
    if ku=0 then 0 else if ku=m then (m:ZMod (2*m))
    else if isPlus (y/(x-(e1:Q))) then (ku:ZMod (2*m)) else -(ku:ZMod (2*m))
  have j6:∀ P,rFun (-P)=-rFun P:=fun P=>by
   cases P with
   | zero=>rw [show Point.zero=0 from rfl,neg_zero];simp [rFun]
   | some x y hP =>
    rw [Point.neg_some];dsimp only [rFun];rw [L152]
    set u:=x-(e1:Q)
    by_cases ae:k u=0
    · simp [ae]
    by_cases um:k u=m
    ·
     simp only [Qa ae,Qe um]
     exact ZQ (by rw [← two_mul];norm_cast;exact ZMod.natCast_self (2*m))
    simp only [Qa ae,Qa um]
    have ki:0 < k u:=Qk ae
    have gu:k u < m:=QL (L166 e1 e2 p u) um
    obtain ⟨ah,ce⟩:=L120 ki gu
    rw [show L177 e1 e2 p=k from rfl] at ce
    have ⟨_,dg,f5⟩:=L95 a4 a5 a3 b8 hP ah (by change 0 < vQ p u;omega) (by change vQ p u < (m:Z);omega)
    rw [neg_div]
    have kw:=f3 dg f5
    by_cases cn:isPlus (y/u)
    · rw [Qe cn,Qa (kw.mp cn)]
    · rw [Qa cn,Qe (by by_contra h;exact cn (kw.mpr h)),neg_neg]
  have j1 : SortedChords k rFun := by
   intro x1 y1 x2 y2 x3 y3 ℓ μ i9 i1 k6 f4 f2 t9 r3 f9 d5 nh jk
   set u1:=x1-(e1:Q);set u2:=x2-(e1:Q);set u3:=x3-(e1:Q)
   have h22:((2*m:ℕ):ZMod (2*m))=0:=ZMod.natCast_self (2*m)
   have c9:∀ {x y u:Q} (hP:(ratCurve e1 e2).Nonsingular x y),
     x-(e1:Q)=u→u≠0→0 < k u→k u < m →
     vQ p (y/u)=0∧L153 p 1 ((y/u)^2-(e1:Q)):=by
    intro x y u hP dl hu b6 d4
    obtain ⟨_,ce⟩:=L120 b6 d4
    rw [show L177 e1 e2 p=k from rfl] at ce
    have ⟨_,a,b⟩:=L95 a4 a5 a3 b8 hP (dl.symm ▸ hu) (by rw [dl];omega) (by rw [dl];omega)
    rw [dl] at a b
    exact ⟨a,b⟩
   have av:=L25 n8 a4 a5 a3 b8 hm i9 i1 k6 f4 f2 t9 r3 f9 d5 nh jk
   dsimp only at av
   have q6:x1-(e1:Q)=u1:=rfl
   have n6:x2-(e1:Q)=u2:=rfl
   have q5:x3-(e1:Q)=u3:=rfl
   have kj:L177 e1 e2 p=k:=rfl
   rw [q6,n6,q5,kj] at av
   dsimp only [rFun]
   rw [q6,n6,q5]
   rcases av with ⟨h1,h2,h3⟩ | ⟨h1,cc,ag,bc⟩ | ⟨j2,h3lt,d6,n2,g3,u0,bm,h13p,_⟩ |
     ⟨j2,h3lt,d6,n2,g3,u0,bm,h13u,_⟩ | ⟨j2,bl,h3m,d6,n2,g3,bm⟩
   · rw [Qe h1,Qe h2,Qe h3];simp
   by_cases h2m:k u2=m
   ·
    rw [Qe h1,Qa (by omega),Qe h2m,Qa (by omega),Qe (by omega),zero_add]
    rw [← two_mul];norm_cast
   have bl:k u2 < m:=QL (L166 e1 e2 p u2) h2m
   obtain ⟨g3,u0,xx⟩:=bc bl
   have ⟨n4,s1⟩:=c9 i1 n6 g3 cc bl
   have ⟨r7,fa⟩:=c9 k6 q5 u0 (by omega) (by omega)
   have qv:¬ (isPlus (y2/u2)↔isPlus (y3/u3)):=fun x4=>by
    have ⟨a8,ci⟩:=(c6 n4 r7 s1 fa).mp x4
    have:=xx.resolve_left a8;omega
   rw [Qe h1,Qa (show k u2≠0 by omega),Qa h2m,Qa (show k u3≠0 by omega),Qa (show k u3≠m by omega),zero_add,ag]
   by_cases dw:isPlus (y2/u2)
   · rw [Qe dw,Qa (λ z6↦ qv ⟨λ _↦ z6,λ _↦ dw⟩),add_neg_cancel]
   · rw [Qa dw,Qe (by by_contra z6;exact qv ⟨λ h↦ absurd h dw,λ h↦ absurd h z6⟩),neg_add_cancel]
   have ⟨k7,q9⟩:=c9 i9 q6 n2 j2 (by omega)
   have ⟨n4,s1⟩:=c9 i1 n6 g3 (by omega) (by omega)
   have ⟨r7,fa⟩:=c9 k6 q5 u0 (by omega) h3lt
   have g0:isPlus (y1/u1)↔isPlus (y2/u2):=(c6 k7 n4 q9 s1).mpr bm
   have fh:¬ (isPlus (y1/u1)↔isPlus (y3/u3)):=fun x4=>by
    have ⟨a8,ci⟩:=(c6 k7 r7 q9 fa).mp x4
    have:=h13p.resolve_left a8;omega
   rw [Qa (show k u1≠0 by omega),Qa (show k u1≠m by omega),
     Qa (show k u2≠0 by omega),Qa (show k u2≠m by omega),
     Qa (show k u3≠0 by omega),Qa (show k u3≠m by omega)]
   have m0:((k u1:ZMod (2*m))+(k u2:ZMod (2*m)))=(k u3:ZMod (2*m)):=by norm_cast;rw [d6]
   by_cases e8:isPlus (y1/u1)
   · rw [Qe e8,Qe (g0.mp e8),Qa (λ z6↦ fh ⟨λ _↦ z6,λ _↦ e8⟩),m0,add_neg_cancel]
   ·
    rw [Qa e8,Qa (λ e7↦ e8 (g0.mpr e7)),
      Qe (by by_contra z6;exact fh ⟨λ h↦ absurd h e8,λ h↦ absurd h z6⟩),← Z8,m0,neg_add_cancel]
   have ⟨k7,q9⟩:=c9 i9 q6 n2 j2 (by omega)
   have ⟨n4,s1⟩:=c9 i1 n6 g3 (by omega) (by omega)
   have ⟨r7,fa⟩:=c9 k6 q5 u0 (by omega) h3lt
   have g0:=(c6 k7 n4 q9 s1).mpr bm
   have ck:=(c6 k7 r7 q9 fa).mpr h13u
   rw [Qa (show k u1≠0 by omega),Qa (show k u1≠m by omega),
     Qa (show k u2≠0 by omega),Qa (show k u2≠m by omega),
     Qa (show k u3≠0 by omega),Qa (show k u3≠m by omega)]
   have m0:((k u1:ZMod (2*m))+(k u2:ZMod (2*m))+(k u3:ZMod (2*m)))=0:=by
    norm_cast;rw [d6];exact h22
   by_cases e8:isPlus (y1/u1)
   · rw [Qe e8,Qe (g0.mp e8),Qe (ck.mp e8)];exact m0
   ·
    rw [Qa e8,Qa (λ h↦ e8 (g0.mpr h)),Qa (λ h↦ e8 (ck.mpr h)),
      ← Z8,← Z8,m0,neg_zero]
   have ⟨k7,q9⟩:=c9 i9 q6 n2 j2 (by omega)
   have ⟨n4,s1⟩:=c9 i1 n6 g3 (by omega) bl
   have g0:=(c6 k7 n4 q9 s1).mpr bm
   rw [Qa (show k u1≠0 by omega),Qa (show k u1≠m by omega),
     Qa (show k u2≠0 by omega),Qa (show k u2≠m by omega),
     Qa (show k u3≠0 by omega),Qe h3m]
   have m0:((k u1:ZMod (2*m))+(k u2:ZMod (2*m)))=(m:ZMod (2*m)):=by norm_cast;rw [d6]
   have hmm:(m:ZMod (2*m))+(m:ZMod (2*m))=0:=by rw [← two_mul];norm_cast
   by_cases e8:isPlus (y1/u1)
   · rw [Qe e8,Qe (g0.mp e8),m0,hmm]
   · rw [Qa e8,Qa (λ h↦ e8 (g0.mpr h)),← Z8,m0,neg_add_cancel]
  let rHom:(RatPoint e1 e2) →+ ZMod (2*m) :=
   {
    toFun:=rFun
    map_zero':=rfl
    map_add':=chordMapAdd b4 c8 b7 rFun k rfl j6 j1 }
  refine ⟨2*m,by omega,le_rfl,λ P hP↦ L82 (δ:=2*m) rHom (λ x y hQ↦ ?_) P hP⟩
  have m6:=L29 n8 a4 a5 a3 b8 k8 hm hQ
  set k0:=if x=(e1:Q) then m else min m (vQ p (x-(e1:Q))).toNat
  have kl:k (x-(e1:Q))=k0:=by
   dsimp [k,L177,k0];by_cases h:x=(e1:Q)
   · rw [Qe h,Qe (Qq.mpr h)]
   · rw [Qa h,Qa (snz h)]
  have i19:k0 ≤ m:=by dsimp [k0];split_ifs <;> [exact le_rfl;exact minLeft]
  have bh:L149 (((rHom (.some x y hQ)).val:R)/((2*m:ℕ):R)) =
    L149 ((k0:R)/(2*(m:R))):=by
   change L149 (((rFun (.some x y hQ)).val:R)/((2*m:ℕ):R))=_
   dsimp only [rFun];rw [kl]
   by_cases h0:k0=0
   · rw [Qe h0,h0];simp
   by_cases of:k0=m
   · rw [Qa h0,Qe of,of,ZMod.val_natCast_of_lt (by omega)];push_cast;rfl
   rw [Qa h0,Qa of]
   split_ifs
   · rw [ZMod.val_natCast_of_lt (by omega)];push_cast;rfl
   have iv:(-(k0:ZMod (2*m))).val=2*m-k0:=by
    have h1:(-(k0:ZMod (2*m)))=((2*m-k0:ℕ):ZMod (2*m)):=by
     rw [Zn (by omega:k0 ≤ 2*m),ZMod.natCast_self,zero_sub]
    rw [h1,ZMod.val_natCast_of_lt (by omega)]
   rw [iv,Zn (by omega:k0 ≤ 2*m)]
   push_cast
   have rg:(m:R)≠0:=ncnz (by omega)
   rw [show (2*(m:R)-(k0:R))/(2*(m:R))=1-(k0:R)/(2*(m:R)) by field_simp [rg],
     L71]
  rw [bh];rw [cast_mul,cast_ofNat];exact m6
 have r4:∀      {x y:Q},(ratCurve e1 e2).Nonsingular x y →
   k (x-(e1:Q))=0∨k (x-(e1:Q))=m:=by
  intro x y hP
  set u:=x-(e1:Q)
  by_contra p5;push Not at p5
  have ki:0 < k u:=Qk p5.1
  have gu:k u < m:=QL (L166 e1 e2 p u) p5.2
  obtain ⟨ah,ce⟩:=L120 ki gu
  rw [show L177 e1 e2 p=k from rfl] at ce
  have ⟨n1,dg,f5⟩:=L95 a4 a5 a3 b8 hP ah (by change 0 < vQ p u;omega) (by change vQ p u < (m:Z);omega)
  set q:=y/u
  have fb:q≠0:=Q3 n1 ah
  have od:¬        p∣q.den:=fun hd=>by
   have cf:vQ  p q=(vN p q.num.natAbs:Z)-(vN p q.den:Z):=by
    calc
     vQ p q=vQ p ((q.num:Q)/(q.den:Q)):=by rw [Qm q]
     _ = (vN p q.num.natAbs:Z)-(vN p q.den:Z):=by
       rw [vQ_div (icnz (Xz.mpr fb)) (ncnz q.den_pos.ne'),
         vQ_int,vZ,padicValRat.of_nat]
   have nb:¬ p∣q.num.natAbs:=fun ky=>hp.not_dvd_one (Zl ky hd |> λ h↦ by rwa [q.reduced] at h)
   rw [vN_zero nb] at cf
   have:=ord_pos_of_dvd q.den_pos.ne' hd;omega
  obtain ⟨s,t,hst⟩:IsCoprime (q.den:Z) (p:Z):=by
   rw [isCoprime_iff_gcd_eq_one];exact (hp.coprime_iff_not_dvd.mpr od).symm
  have jr:(p:Z)∣q.num^2-e1*(q.den:Z)^2:=by
   have cm:q^2-(e1:Q)=((q.num^2-e1*(q.den:Z)^2:Z):Q)/((q.den:Z)^2:Q):=by
    have r1:(q.den:Q)≠0:=ncnz q.den_pos.ne'
    calc
     q^2-(e1:Q)=((q.num:Q)/(q.den:Q))^2-(e1:Q):=by rw [Qm q]
     _ = _:=by push_cast;field_simp [r1]
   by_cases h0:q.num^2-e1*(q.den:Z)^2=0
   · rw [h0];exact QM _
   have d7:=f5.resolve_left (by rw [cm];exact Q3 (icnz h0) (pnz 2 (icnz (natCast_ne_zero.mpr q.den_pos.ne'))))
   have pr:vQ p (((q.den:Z):Q)^2)=0:=by
    rw [sq,vQ_mul (icnz (natCast_ne_zero.mpr q.den_pos.ne'))
      (icnz (natCast_ne_zero.mpr q.den_pos.ne')),
      vQ_int,vZ,natAbs_natCast,vN_zero od];simp
   rw [cm,vQ_div (icnz h0) (pnz 2 (icnz (natCast_ne_zero.mpr q.den_pos.ne'))),
     vQ_int,vZ,pr] at d7
   exact indm (by simpa using (dvd_iff_ord (p:=p) (n:=1) (inaz h0)).mpr (by omega))
  apply q8;refine ⟨q.num*s,?_⟩
  have h1:(q.num*s)^2-e1=s^2*(q.num^2-e1*(q.den:Z)^2)-e1*(t*(p:Z))*(s*(q.den:Z)+1):=by
   linear_combination (e1*(s*(q.den:Z)+1))*hst
  rw [h1]
  exact QV (dvd_mul_r jr _) (dvd_mul_l (dvd_mul_r (dvd_mul_left (p:Z) t) e1) _)
 let rFun:(RatPoint e1 e2)→ZMod 2:=fun P =>
  match P with | 0=>0 | .some x _ _=>if k (x-(e1:Q))=0 then 0 else 1
 have j6:∀ P,rFun (-P)=rFun P:=fun P=>by
  cases P with | zero=>rw [show Point.zero=0 from rfl,neg_zero] | some x y hP=>rw [Point.neg_some]
 have j1 : SortedChords k rFun := by
  intro x1 y1 x2 y2 x3 y3 ℓ μ i9 i1 k6 f4 f2 t9 r3 f9 d5 nh jk
  have h1m:=r4 i9;have h2m:=r4 i1;have h3m:=r4 k6
  have av:=L25 n8 a4 a5 a3 b8 hm i9 i1 k6 f4 f2 t9 r3 f9 d5 nh jk
  dsimp only at av
  have kj:L177 e1 e2 p=k:=rfl
  rw [kj] at av
  dsimp only [rFun]
  rcases av with ⟨h1,h2,h3⟩ | ⟨h1,cc,ag,_⟩ | ⟨j2,h3lt,_⟩ | ⟨j2,h3lt,_⟩ | ⟨j2,bl,_⟩
  · rw [Qe h1,Qe h2,Qe h3];decide
  · rw [Qe h1,Qa (by omega),Qa (by omega)];decide
  · omega
  · omega
  · omega
 let rHom:(RatPoint e1 e2) →+ ZMod 2 :=
  {
   toFun:=rFun
   map_zero':=rfl
   map_add':=chordMapAdd b4 c8 b7 rFun k rfl (λ P ↦ by rw [j6, XT]) j1 }
 refine ⟨2,by omega,by omega,λ P hP↦ L82 (δ:=2*m) rHom (λ x y hQ↦ ?_) P hP⟩
 have m6:=L29 n8 a4 a5 a3 b8 k8 hm hQ
 set k0:=if x=(e1:Q) then m else min m (vQ p (x-(e1:Q))).toNat
 have kl:k (x-(e1:Q))=k0:=by
  dsimp [k,L177,k0];by_cases h:x=(e1:Q)
  · rw [Qe h,Qe (Qq.mpr h)]
  · rw [Qa h,Qa (snz h)]
 have h0m:=r4 hQ
 rw [kl] at h0m
 have bh:L149 (((rHom (.some x y hQ)).val:R)/((2:ℕ):R)) =
   L149 ((k0:R)/(2*(m:R))):=by
  change L149 (((rFun (.some x y hQ)).val:R)/((2:ℕ):R))=_
  dsimp only [rFun];rw [kl]
  rcases h0m with h0 | of
  · rw [Qe h0,h0];simp
  rw [Qa (by omega),of]
  have rg:(m:R)≠0:=ncnz (by omega)
  have h1:((1:ZMod 2).val:R)/((2:ℕ):R)=(m:R)/(2*(m:R)):=by
   rw [show (1:ZMod 2).val=1 by decide];push_cast;field_simp [rg]
  rw [h1]
 rw [bh];rw [cast_mul,cast_ofNat];exact m6
lemma L49 {e1 e2:Z} (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  (b8:vN 2 e1.natAbs=0) (k8:vN 2 e2.natAbs=0) :
  vN 2 (L163 e1 e2).natAbs=2*vN 2 (e1-e2).natAbs+4:=by
 have hD:(L163 e1 e2).natAbs=16*e1.natAbs^2*e2.natAbs^2*(e1-e2).natAbs^2:=by
  dsimp [L163];simp only [natAbs_mul,natAbs_pow];norm_num
 have g6:=inaz h1
 have r6:=inaz h2
 have o1:=inaz (snz a3)
 have iy:vN 2 16=4:=by
  rw [show (16:ℕ)=2^4 by norm_num,Xf]
 have u7:∀ {n:ℕ},n≠0→ vN 2 (n^2)=2*vN 2 n:=fun hn=>by
  rw [sq,vN_mul hn hn];omega
 rw [hD,vN_mul (mnz (mnz (by norm_num) (pnz 2 g6)) (pnz 2 r6)) (pnz 2 o1),
   vN_mul (mnz (by norm_num) (pnz 2 g6)) (pnz 2 r6),
   vN_mul (by norm_num) (pnz 2 g6),
   iy,u7 g6,u7 r6,u7 o1,b8,k8]
 omega
lemma L9 {e1 e2:ℤ} {p:ℕ} [Fact p.Prime]
  (a4:e1≠0) (a5:e2≠0) (a3:e1≠e2)
  (φ:ℤ→ℤ→R) (vh:∀ A B,0 ≤ φ A B)
  (i5:∀ {A B:ℤ},IsCoprime A B →
   let F:=dupF e1 e2 A B;let G:=dupG e1 e2 A B;let g:=Int.gcd F G
   g≠0∧(vN p g:R) ≤ 4*φ A B - φ (F/(g:ℤ)) (G/(g:ℤ)))
  {x:Q} :
  limUnder atTop (λ n:ℕ↦ (4:R)^(-(n:ℤ)) *
   (vN p (Int.gcd (L168 e1 e2 n (x.num,(x.den:ℤ))).1 (L168 e1 e2 n (x.num,(x.den:ℤ))).2):R)) ≤
   φ x.num (x.den:ℤ):=by
 set X:ℤ:=x.num;set Z:ℤ:=(x.den:ℤ)
 have f6:Z≠0:=natCast_ne_zero.mpr x.den_pos.ne'
 have gx:IsCoprime X Z:=isCoprime_iff_gcd_eq_one.mpr (by simpa [X,Z,Int.gcd] using x.reduced)
 let gn:ℕ→ℕ:=fun n=>Int.gcd (L168 e1 e2 n (X,Z)).1 (L168 e1 e2 n (X,Z)).2
 let An:ℕ→ℤ:=fun n=>(L168 e1 e2 n (X,Z)).1/(gn n:ℤ)
 let Bn:ℕ→ℤ:=fun n=>(L168 e1 e2 n (X,Z)).2/(gn n:ℤ)
 have jm:∀   n:ℕ,gn n≠0∧IsCoprime (An n) (Bn n) ∧
   (4:R)^(-(n:ℤ))*(vN p (gn n):R)+(4:R)^(-(n:ℤ))*φ (An n) (Bn n) ≤ φ X Z:=by
  intro n;induction n with
  | zero =>
   have g8:gn 0=1:=by simpa [gn,L130,X,Z,Int.gcd] using x.reduced
   have bj:An 0=X:=by simp [An,L130,g8]
   have j7:Bn 0=Z:=by simp [Bn,L130,g8]
   refine ⟨by omega,by rw [bj,j7];exact gx,?_⟩
   rw [g8,bj,j7];simp
  | succ j ih =>
   rcases ih with ⟨p2,wz,oq⟩
   obtain ⟨jn,c82⟩:=i5 wz
   set gs:=Int.gcd (dupF e1 e2 (An j) (Bn j)) (dupG e1 e2 (An j) (Bn j))
   have qq:L168 e1 e2 j (X,Z)=((gn j:ℤ)*An j,(gn j:ℤ)*Bn j):=by
    ext <;> exact (Qp (by first | exact Qn _ _ | exact Qf _ _)).symm
   have s8:L168 e1 e2 (j+1) (X,Z) =
     ((gn j:ℤ)^4*dupF e1 e2 (An j) (Bn j),(gn j:ℤ)^4*dupG e1 e2 (An j) (Bn j)):=by
    rw [L129,qq]
    simpa [L129,L130,L171] using
     L59 (e1:=e1) (e2:=e2) (c:=(gn j:ℤ)) (X:=An j) (Z:=Bn j) 1
   have o9:gn (j+1)=gn j^4*gs:=by
    dsimp [gn];rw [s8,Int.gcd_mul_left,natAbs_pow,natAbs_natCast]
   have fq:gn (j+1)≠0:=by rw [o9];exact mnz (pnz 4 p2) jn
   have bd:0 < (gn j:ℤ)^4:=Q0 (Int.natCast_pos.mpr (Qk p2)) 4
   have bi:An (j+1)=dupF e1 e2 (An j) (Bn j)/(gs:ℤ):=by
    dsimp [An];rw [s8,o9,show ((gn j^4*gs:ℕ):ℤ)=(gn j:ℤ)^4*(gs:ℤ) by push_cast;rfl,
     Z6 _ _ bd]
   have bg:Bn (j+1)=dupG e1 e2 (An j) (Bn j)/(gs:ℤ):=by
    dsimp [Bn];rw [s8,o9,show ((gn j^4*gs:ℕ):ℤ)=(gn j:ℤ)^4*(gs:ℤ) by push_cast;rfl,
     Z6 _ _ bd]
   have fu:IsCoprime        (An (j+1)) (Bn (j+1)):=by
    rw [bi,bg,isCoprime_iff_gcd_eq_one]
    have h1:=Qp (Qn (dupF e1 e2 (An j) (Bn j)) (dupG e1 e2 (An j) (Bn j)))
    have h2:=Qp (Qf (dupF e1 e2 (An j) (Bn j)) (dupG e1 e2 (An j) (Bn j)))
    have h3:Int.gcd ((gs:ℤ)*(dupF e1 e2 (An j) (Bn j)/(gs:ℤ)))
             ((gs:ℤ)*(dupG e1 e2 (An j) (Bn j)/(gs:ℤ))) =
      gs*Int.gcd (dupF e1 e2 (An j) (Bn j)/(gs:ℤ)) (dupG e1 e2 (An j) (Bn j)/(gs:ℤ)):=by
     rw [Int.gcd_mul_left,natAbs_natCast]
    rw [h1,h2] at h3
    exact Zx (Qk jn) (by simpa [gs] using h3.symm)
   have mm:vN p (gn (j+1))=4*vN p (gn j)+vN p gs:=by
    rw [o9,vN_mul (pnz 4 p2) jn]
    have h2:gn j^2≠0:=pnz 2 p2
    have h3:gn j^3≠0:=pnz 3 p2
    rw [show gn j^4=gn j*gn j^3 by ring,vN_mul p2 h3,
      show gn j^3=gn j*gn j^2 by ring,vN_mul p2 h2,
      show gn j^2=gn j*gn j by ring,vN_mul p2 p2];omega
   refine ⟨fq,fu,?_⟩
   rw [mm,bi,bg];push_cast
   have nv:(4:R)^(-((j:ℤ)+1))=(1/4:R)*(4:R)^(-(j:ℤ)):=by
    rw [Z8,zpow_add₀ (by norm_num:(4:R)≠0)];norm_num;ring
   have xu:(0:R) ≤ (4:R)^(-(j:ℤ)):=Xi (by norm_num) _
   rw [nv];nlinarith
 have p6:=L14 (p:=p) a4 a5 a3 (Or.inr f6) (X:=X) (Z:=Z)
 refine Xw p6 (QK λ n↦ ?_)
 have ⟨_,_,oq⟩:=jm n
 have xu:(0:R) ≤ (4:R)^(-(n:ℤ)):=Xi (by norm_num) _
 have fk:=vh (An n) (Bn n)
 nlinarith
lemma L16 {z:Z} {n:ℕ} (hz:z≠0) :
  (2:Z)^n∣z↔n ≤ vN 2 z.natAbs:=by
 rw [show (2:Z)^n=((2^n:ℕ):Z) by push_cast;rfl,natCast_dvd,
   dvd_iff_ord (inaz hz)]
lemma L92 {e1 e2:ℤ} (a4:e1≠0) (a5:e2≠0) (a3:e1≠e2)
  (b8:vN 2 e1.natAbs=0)
  (hm:1 ≤ vN 2 (e1-e2).natAbs)
  {A B:ℤ} (j3:IsCoprime A B) :
  let m:=vN 2 (e1-e2).natAbs
  let F:=dupF e1 e2 A B;let G:=dupG e1 e2 A B;let g:=Int.gcd F G
  let U:=A-e1*B;let U':=F/(g:ℤ)-e1*(G/(g:ℤ))
  g≠0 ∧
  (¬ (2:ℤ)∣U→ vN 2 g=0∧¬ (2:ℤ)∣U') ∧
  ((2:ℤ)∣U →
   (U≠0∧vN 2 U.natAbs=1 →
    (m=1→ vN 2 g ≤ 2) ∧
    (m=2→ vN 2 g ≤ 4) ∧
    (3 ≤ m→ vN 2 g=4∧¬ (2:ℤ)∣U')) ∧
   (U≠0∧2 ≤ vN 2 U.natAbs∧vN 2 U.natAbs+1 < m →
    vN 2 g=2*vN 2 U.natAbs+2 ∧
    ((2*vN 2 U.natAbs < m→U'≠0∧vN 2 U'.natAbs=2*vN 2 U.natAbs-2) ∧
     (2*vN 2 U.natAbs=m→(2:ℤ)^m∣U') ∧
     (m < 2*vN 2 U.natAbs→U'≠0∧vN 2 U'.natAbs=2*m-2*vN 2 U.natAbs-2))) ∧
   ((2:ℤ)^(m-1)∣U →
    (m=1→ vN 2 g ≤ 2) ∧
    (m=2→ vN 2 g ≤ 4) ∧
    (3 ≤ m→ vN 2 g=2*m∧¬ (2:ℤ)∣U'))):=by
 intro m F G g U U'
 have n8:Nat.Prime 2:=prime_two
 have fd:Prime (2:ℤ):=Zd.mp n8
 have b4:(e1:Q)≠0:=icnz a4
 have c8:(e2:Q)≠0:=icnz a5
 have b7:(e1:Q)≠(e2:Q):=fun h=>a3 (Qo h)
 have jg:¬ (2:ℤ)∣e1:=fun hd=>by
  have:=(L16 (n:=1) a4).mp (by simpa using hd);omega
 have sx:A≠0∨B≠0:=by
  by_contra h;push Not at h
  have h1:=isCoprime_iff_gcd_eq_one.mp j3
  rw [h.1,h.2] at h1;norm_num at h1
 have ss:F≠0∨G≠0:=by
  have a8:=L99 b4 c8 b7
   (by rcases sx with h | h <;> [left;right] <;> exact icnz h) (X:=(A:Q)) (Z:=(B:Q))
  have m3:=L142 (castRingHom Q) e1 e2 A B 1
  simp only [L129,L130,coe_castRingHom] at m3
  rw [m3] at a8
  rcases a8 with h | h <;> [left;right] <;> exact λ h0↦ h (by simp [F,G,L171,h0])
 have g8:g≠0:=(Zg.mpr ss).ne'
 have ia:F=(U^2+2*e1*B*U+e1*(e1-e2)*B^2)^2:=by dsimp [F,dupF,U];ring
 have ed:G=4*A*B*U*(U+(e1-e2)*B):=by dsimp [G,dupG,U];ring
 have d8:F-e1*G=(U^2-e1*(e1-e2)*B^2)^2:=by dsimp [F,G,dupF,dupG,U];ring
 have e9:(g:ℤ)*U'=F-e1*G:=by
  dsimp [U']
  rw [mul_sub,Qp (Qn F G),← mul_assoc,QX (g:ℤ) e1,mul_assoc,
    Qp (Qf F G)]
 have gm:(2:ℤ)^m∣e1-e2:=(L16 (snz a3)).mpr le_rfl
 have tu:∀ {z:ℤ} {n:ℕ},z≠0→(2:ℤ)^n∣z→¬ (2:ℤ)^(n+1)∣z→ vN 2 z.natAbs=n:=by
  intro z n hz h1 h2
  have e6:=(L16 hz).mp h1
  have d4:¬ n+1 ≤ vN 2 z.natAbs:=fun d7=>h2 ((L16 hz).mpr d7)
  omega
 have ie:∀ {a b:ℤ} {n:ℕ},a≠0→ vN 2 a.natAbs=n→(2:ℤ)^(n+1)∣b →
   a+b≠0∧vN 2 (a+b).natAbs=n:=by
  intro a b n ha yi bz
  have ii:(2:ℤ)^n∣a:=(L16 ha).mpr yi.ge
  have wf:¬ (2:ℤ)^(n+1)∣a:=fun h=>by
   have:=(L16 ha).mp h;omega
  have a8:a+b≠0:=fun h0=>wf (by rw [show a=-b by linarith];exact X5.mpr bz)
  refine ⟨a8,tu a8 (QH ii (QJ (QE _ (Nat.le_succ n)) bz)) (λ hd↦ wf (by simpa using QV hd bz))⟩
 have m8:∀ {a b:ℤ} {n:ℕ},a≠0→ vN 2 a.natAbs=n→(2:ℤ)^(n+1)∣b →
   a-b≠0∧vN 2 (a-b).natAbs=n:=fun ha yi bz=>by
  have ⟨a8,hv⟩:=ie ha yi (X5.mpr bz)
  rw [← sub_eq_add_neg] at a8 hv;exact ⟨a8,hv⟩
 refine ⟨g8,?_,?_⟩
 ·
  intro e3
  have qs:(2:ℤ)∣e1-e2:=by simpa using QJ (QE (2:ℤ) hm) gm
  have ba:¬ (2:ℤ)∣F-e1*G:=by
   rw [d8];intro hd
   have hb:=fd.dvd_of_dvd_pow hd
   have e7:(2:ℤ)∣e1*(e1-e2)*B^2:=dvd_mul_l (dvd_mul_r qs e1) _
   exact e3 (fd.dvd_of_dvd_pow (by simpa using QH hb e7))
  have wg:¬ (2:ℤ)∣(g:ℤ):=fun hd =>
   ba (QJ hd (QV (Qn F G) (dvd_mul_r (Qf F G) e1)))
  exact ⟨vN_zero (λ hd↦ wg (natCast_dvd_natCast.mpr hd)),
   λ hd↦ ba (by rw [← e9];exact dvd_mul_r hd _)⟩
 intro me
 have jf:¬ (2:ℤ)∣B:=fun zy=>fd.not_isUnit (j3.isUnit_of_dvd'
  (by rw [show A=U+e1*B by dsimp [U];ring];exact QH me (dvd_mul_r zy e1)) zy)
 have rc:¬ (2:ℤ)∣A:=fun zz =>
  L7 jg jf (by rw [show e1*B=A-U by dsimp [U];ring];exact QV zz me)
 have bj:A≠0:=fun h=>rc (h ▸ QM _)
 have j7:B≠0:=fun h=>jf (h ▸ QM _)
 have hvA:vN 2 A.natAbs=0:=vN_zero (λ hd↦ rc (indm hd))
 have ym:vN 2 B.natAbs=0:=vN_zero (λ hd↦ jf (indm hd))
 have ve:e1*(e1-e2)*B^2≠0:=mnz (mnz a4 (snz a3)) (pnz 2 j7)
 have yj:vN 2 (e1*(e1-e2)*B^2).natAbs=m:=by
  have g6:=inaz a4;have o1:=inaz (snz a3);have gg:=inaz j7
  simp only [natAbs_mul,natAbs_pow]
  rw [vN_mul (mnz g6 o1) (pnz 2 gg),vN_mul g6 o1,sq,vN_mul gg gg,b8,ym];omega
 have ic:(2:ℤ)^m∣e1*(e1-e2)*B^2:=dvd_mul_l (dvd_mul_r gm e1) _
 have ka:∀ {k:ℕ},U≠0→ vN 2 U.natAbs=k→k < m→G≠0∧vN 2 G.natAbs=2*k+2:=by
  intro k e3 hvU um
  have ⟨b66,iw⟩:=ie e3 hvU (QJ (QE _ (by omega:k+1 ≤ m)) (dvd_mul_l gm B))
  have bf:G≠0:=by rw [ed];exact mnz (mnz (mnz (mnz (by norm_num) bj) j7) e3) b66
  refine ⟨bf,?_⟩
  rw [ed]
  have mg:(4:ℤ).natAbs≠0:=by norm_num
  have hv4:vN 2 (4:ℤ).natAbs=2:=by rw [show (4:ℤ).natAbs=2^2 by norm_num,Xf]
  simp only [natAbs_mul]
  rw [vN_mul (mnz (mnz (mnz mg (inaz bj)) (inaz j7)) (inaz e3)) (inaz b66),
    vN_mul (mnz (mnz mg (inaz bj)) (inaz j7)) (inaz e3),
    vN_mul (mnz mg (inaz bj)) (inaz j7),
    vN_mul mg (inaz bj),hv4,hvA,ym,hvU,iw];omega
 have g7:∀ {z:ℤ},z≠0→(g:ℤ)∣z→ vN 2 g ≤ vN 2 z.natAbs:=by
  intro z hz hdz
  obtain ⟨q,hq⟩:=indp hdz
  have fb:q≠0:=QW (hq ▸ inaz hz)
  have hv:=congrArg (vN 2) hq
  rw [vN_mul g8 fb] at hv;omega
 have es:∀ {n:ℕ},(2:ℤ)^n∣F→(2:ℤ)^n∣G→n ≤ vN 2 g:=fun hF hG =>
  (dvd_iff_ord g8).mp (Xr (by push_cast;exact hF) (by push_cast;exact hG))
 have ai:∀ {n:ℕ},F-e1*G≠0→ vN 2 (F-e1*G).natAbs=n →
   U'≠0∧vN 2 g+vN 2 U'.natAbs=n:=by
  intro n p3 z9
  have y5:U'≠0:=fun h0=>p3 (by rw [← e9,h0,mul_zero])
  have hv:=congrArg (λ z:ℤ↦ vN 2 z.natAbs) e9
  rw [natAbs_mul,natAbs_natCast,vN_mul g8 (inaz y5),z9] at hv
  exact ⟨y5,hv⟩
 refine ⟨?_,?_,?_⟩
 ·
  rintro ⟨e3,pv⟩
  have t7:(2:ℤ)∣U:=me
  have b82:(2:ℤ)^2∣U^2:=by obtain ⟨q,hq⟩:=t7;exact ⟨q^2,by rw [hq];ring⟩
  have iw:vN 2 (U^2).natAbs=2:=by
   rw [natAbs_pow,sq,vN_mul (inaz e3) (inaz e3),pv]
  refine ⟨λ m3↦ ?_,λ oe↦ ?_,λ hm3↦ ?_⟩
  ·
   have ⟨i3,au⟩:=m8 (b:=U^2) ve yj (by rw [m3];exact b82)
   have p3:F-e1*G≠0:=by rw [d8];exact pnz 2 (by intro h;apply i3;linarith)
   have z9:vN 2 (F-e1*G).natAbs=2:=by
    rw [d8,show U^2-e1*(e1-e2)*B^2=-(e1*(e1-e2)*B^2-U^2) by ring,neg_sq,
      natAbs_pow,sq,vN_mul (inaz i3) (inaz i3),au,m3]
   exact (g7 p3 (by rw [← e9];exact ZG _ _)).trans_eq z9
  ·
   have ⟨bf,ev⟩:=ka e3 pv (by omega)
   exact (g7 bf (Qf F G)).trans_eq ev
  have ⟨bf,ev⟩:=ka e3 pv (by omega)
  have f33:(2:ℤ)^4∣G:=(L16 bf).mpr (by omega)
  have c59:(2:ℤ)^2∣U^2+2*e1*B*U+e1*(e1-e2)*B^2 :=
   QH      (QH      b82 (by obtain ⟨q,hq⟩:=t7;exact ⟨e1*B*q,by rw [hq];ring⟩))
    (QJ (QE _ (by omega:2 ≤ m)) ic)
  have f34:(2:ℤ)^4∣F:=by rw [ia];obtain ⟨q,hq⟩:=c59;exact ⟨q^2,by rw [hq];ring⟩
  have cg:vN 2 g=4:=Q7 ((g7 bf (Qf F G)).trans_eq ev) (es f34 f33)
  have ⟨i3,au⟩:=m8 (pnz 2 e3) iw (QJ (QE _ (by omega:3 ≤ m)) ic)
  have p3:F-e1*G≠0:=by rw [d8];exact pnz 2 i3
  have z9:vN 2 (F-e1*G).natAbs=4:=by
   rw [d8,natAbs_pow,sq,vN_mul (inaz i3) (inaz i3),au]
  have ⟨y5,hsp⟩:=ai p3 z9
  exact ⟨cg,λ hd↦ by have:=(L16 (n:=1) y5).mp (by simpa using hd);omega⟩
 rintro ⟨e3,hk2,um⟩
 set k:=vN 2 U.natAbs
 have ⟨bf,ev⟩:=ka e3 rfl (by omega)
 have b85:(2:ℤ)^k∣U:=(L16 e3).mpr le_rfl
 have a25:(2:ℤ)^(k+1)∣U^2+2*e1*B*U+e1*(e1-e2)*B^2:=by
  have b00:(2:ℤ)^(k+1)∣U^2:=by
   obtain ⟨q,hq⟩:=b85
   exact ⟨(2:ℤ)^(k-1)*q^2,by
    rw [hq];have:k+1+(k-1)=k+k:=by omega
    calc
     ((2:ℤ)^k*q)^2=(2:ℤ)^(k+k)*q^2:=by rw [pow_add];ring
     _ = (2:ℤ)^(k+1+(k-1))*q^2:=by rw [this]
     _ = (2:ℤ)^(k+1)*((2:ℤ)^(k-1)*q^2):=by rw [pow_add];ring⟩
  have bc:(2:ℤ)^(k+1)∣2*e1*B*U:=by
   obtain ⟨q,hq⟩:=b85;exact ⟨e1*B*q,by rw [hq,Zy];ring⟩
  exact QH (QH b00 bc) (QJ (QE _ (by omega:k+1 ≤ m)) ic)
 have e07:(2:ℤ)^(2*k+2)∣F:=by
  rw [ia];obtain ⟨q,hq⟩:=a25
  exact ⟨q^2,by rw [hq,show 2*k+2=(k+1)+(k+1) by omega,pow_add];ring⟩
 have e03:(2:ℤ)^(2*k+2)∣G:=(L16 bf).mpr ev.ge
 have cg:vN 2 g=2*k+2 :=
  Q7 ((g7 bf (Qf F G)).trans_eq ev) (es e07 e03)
 have iw:vN 2 (U^2).natAbs=2*k:=by
  rw [natAbs_pow,sq,vN_mul (inaz e3) (inaz e3)];omega
 refine ⟨cg,?_,?_,?_⟩
 ·
  intro gi
  have ⟨i3,au⟩:=m8 (pnz 2 e3) iw (QJ (QE _ (by omega:2*k+1 ≤ m)) ic)
  have p3:F-e1*G≠0:=by rw [d8];exact pnz 2 i3
  have z9:vN 2 (F-e1*G).natAbs=4*k:=by
   rw [d8,natAbs_pow,sq,vN_mul (inaz i3) (inaz i3),au];omega
  have ⟨y5,hsp⟩:=ai p3 z9
  exact ⟨y5,by omega⟩
 intro mi
 have e24:(2:ℤ)^m∣U^2:=(L16 (pnz 2 e3)).mpr (by omega)
 obtain ⟨q1,kd⟩:=e24;obtain ⟨q2,y8⟩:=ic
 have i96:¬ (2:ℤ)∣q1:=fun hd=>by
  have ky:(2:ℤ)^(m+1)∣U^2:=by obtain ⟨r,rfl⟩:=hd;exact ⟨r,by rw [kd,Zy];ring⟩
  have:=(L16 (pnz 2 e3)).mp ky;omega
 have i95:¬ (2:ℤ)∣q2:=fun hd=>by
  have ky:(2:ℤ)^(m+1)∣e1*(e1-e2)*B^2:=by obtain ⟨r,rfl⟩:=hd;exact ⟨r,by rw [y8,Zy];ring⟩
  have:=(L16 ve).mp ky;omega
 have e26:(2:ℤ)∣q1-q2:=by
  have h1:q1 % 2=1:=by omega
  have h2:q2 % 2=1:=by omega
  omega
 have e95:(2:ℤ)^(m+1)∣U^2-e1*(e1-e2)*B^2:=by
  obtain ⟨r,hr⟩:=e26
  exact ⟨r,by rw [kd,y8,Zy];linear_combination (2:ℤ)^m*hr⟩
 have c42:(2:ℤ)^(2*m+2)∣F-e1*G:=by
  rw [d8];obtain ⟨r,hr⟩:=e95
  exact ⟨r^2,by rw [hr,show 2*m+2=(m+1)+(m+1) by omega,pow_add];ring⟩
 by_cases x8:U'=0
 · rw [x8];exact QM _
 have h82:2*m+2 ≤ vN 2 (F-e1*G).natAbs :=
  (L16 (by rw [← e9];exact mnz (natCast_ne_zero.mpr g8) x8)).mp c42
 have hv:=congrArg (λ z:ℤ↦ vN 2 z.natAbs) e9
 rw [natAbs_mul,natAbs_natCast,vN_mul g8 (inaz x8),cg] at hv
 exact (L16 x8).mpr (by omega)
 intro e25
 have ho:(2:ℤ)^(m+1)∣U^2:=(L16 (pnz 2 e3)).mpr (by omega)
 have ⟨i3,au⟩:=m8 ve yj ho
 have p3:F-e1*G≠0:=by rw [d8];exact pnz 2 (by intro h;apply i3;linarith)
 have z9:vN 2 (F-e1*G).natAbs=2*m:=by
  rw [d8,show U^2-e1*(e1-e2)*B^2=-(e1*(e1-e2)*B^2-U^2) by ring,neg_sq,
    natAbs_pow,sq,vN_mul (inaz i3) (inaz i3),au];omega
 have ⟨y5,hsp⟩:=ai p3 z9
 exact ⟨y5,by omega⟩
 intro s0
 refine ⟨λ m3↦ ?_,λ oe↦ ?_,λ hm3↦ ?_⟩
 ·
  have b00:(2:ℤ)^2∣U^2:=by obtain ⟨q,hq⟩:=me;exact ⟨q^2,by rw [hq];ring⟩
  have ⟨i3,au⟩:=m8 (b:=U^2) ve yj (by rw [m3];exact b00)
  have p3:F-e1*G≠0:=by rw [d8];exact pnz 2 (by intro h;apply i3;linarith)
  have z9:vN 2 (F-e1*G).natAbs=2:=by
   rw [d8,show U^2-e1*(e1-e2)*B^2=-(e1*(e1-e2)*B^2-U^2) by ring,neg_sq,
     natAbs_pow,sq,vN_mul (inaz i3) (inaz i3),au,m3]
  exact (g7 p3 (by rw [← e9];exact ZG _ _)).trans_eq z9
 by_cases h4U:(2:ℤ)^2∣U
 ·
  have e28:(2:ℤ)^4∣U^2:=by obtain ⟨q,hq⟩:=h4U;exact ⟨q^2,by rw [hq];ring⟩
  have ⟨i3,au⟩:=m8 ve yj (QJ (QE _ (by omega:m+1 ≤ 4)) e28)
  have p3:F-e1*G≠0:=by rw [d8];exact pnz 2 (by intro h;apply i3;linarith)
  have z9:vN 2 (F-e1*G).natAbs=4:=by
   rw [d8,show U^2-e1*(e1-e2)*B^2=-(e1*(e1-e2)*B^2-U^2) by ring,neg_sq,
     natAbs_pow,sq,vN_mul (inaz i3) (inaz i3),au,oe]
  exact (g7 p3 (by rw [← e9];exact ZG _ _)).trans_eq z9
 ·
  have e3:U≠0:=fun h0=>h4U (h0 ▸ QM _)
  have pv:vN 2 U.natAbs=1:=tu e3 (by simpa using me) h4U
  have ⟨bf,ev⟩:=ka e3 pv (by omega)
  exact (g7 bf (Qf F G)).trans_eq ev
 have ho:(2:ℤ)^(m+1)∣U^2:=by
  obtain ⟨q,hq⟩:=s0
  exact ⟨(2:ℤ)^(m-3)*q^2,by
   rw [hq];have:m+1+(m-3)=(m-1)+(m-1):=by omega
   calc
    ((2:ℤ)^(m-1)*q)^2=(2:ℤ)^((m-1)+(m-1))*q^2:=by rw [pow_add];ring
    _ = (2:ℤ)^(m+1+(m-3))*q^2:=by rw [this]
    _ = (2:ℤ)^(m+1)*((2:ℤ)^(m-3)*q^2):=by rw [pow_add];ring⟩
 have ⟨i3,au⟩:=m8 ve yj ho
 have p3:F-e1*G≠0:=by rw [d8];exact pnz 2 (by intro h;apply i3;linarith)
 have z9:vN 2 (F-e1*G).natAbs=2*m:=by
  rw [d8,show U^2-e1*(e1-e2)*B^2=-(e1*(e1-e2)*B^2-U^2) by ring,neg_sq,
    natAbs_pow,sq,vN_mul (inaz i3) (inaz i3),au];omega
 have f32:(2:ℤ)^(2*m)∣F:=by
  rw [ia]
  have h1:(2:ℤ)^m∣U^2:=QJ (QE _ (Nat.le_succ m)) ho
  have h2:(2:ℤ)^m∣2*e1*B*U:=by
   have g37:(2:ℤ)^m=(2:ℤ)^(m-1)*2:=by rw [← Zy,Ws (by omega)]
   obtain ⟨q,hq⟩:=s0;exact ⟨e1*B*q,by rw [hq,g37];ring⟩
  obtain ⟨q,hq⟩:=QH (QH h1 h2) ic
  exact ⟨q^2,by rw [hq,two_mul,pow_add];ring⟩
 have f31:(2:ℤ)^(2*m)∣G:=by
  rw [ed]
  have h2:(2:ℤ)^(m-1)∣U+(e1-e2)*B :=
   QH s0 (dvd_mul_l (QJ (QE _ (by omega:m-1 ≤ m)) gm) B)
  obtain ⟨q1,kd⟩:=s0;obtain ⟨q2,y8⟩:=h2
  exact ⟨A*B*q1*q2,by
   rw [y8,kd];have:2*m=(m-1)+(m-1)+2:=by omega
   rw [this,pow_add,pow_add];norm_num;ring⟩
 have cg:vN 2 g=2*m :=
  Q7 ((g7 p3 (by rw [← e9];exact ZG _ _)).trans_eq z9) (es f32 f31)
 have ⟨y5,hsp⟩:=ai p3 z9
 exact ⟨cg,λ hd↦ by have:=(L16 (n:=1) y5).mp (by simpa using hd);omega⟩
lemma L28 {e1 e2:ℤ}
  (a4:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  (b8:vN 2 e1.natAbs=0) (k8:vN 2 e2.natAbs=0)
  (hm:5 ≤ vN 2 (e1-e2).natAbs)
  {x y:Q} (hP:(ratCurve e1 e2).Nonsingular x y) :
  let m:=vN 2 (e1-e2).natAbs
  let M:=m-4
  let j0:=if x=(e1:Q) then M else min M (vQ 2 (x-(e1:Q))-2).toNat
  (1/2:R)*L149 ((j0:R)/(2*(M:R)))*(2*(M:R))*log 2 ≤
   lamP e1 e2 2 (.some x y hP):=by
 intro m M j0
 have i0:(0:R) < (M:R):=Zm.mpr (by omega)
 have il:(M:R)≠0:=i0.ne'
 have kh:0 ≤ log 2:=Qr (by norm_num)
 have ig:=L49 a4 h2 a3 b8 k8
 let ψ2:ℕ→R:=fun j=>2+(j:R)*(2*(M:R)-(j:R))/(2*(M:R))
 let T:ℕ→ℕ:=fun j=>if 2*j ≤ M then 2*j else 2*M-2*j
 have a27:∀ j ≤ M,4*ψ2 j - ψ2 (T j)=2*(j:R)+6:=by
  intro j hj;dsimp only [T,ψ2]
  split_ifs with h2j
  · push_cast;field_simp [il];ring
  · rw [Zn (by omega:2*j ≤ 2*M)];push_cast;field_simp [il];ring
 let φ:ℤ→ℤ→R:=fun A B =>
  let U:=A-e1*B
  if ¬ (2:ℤ)∣U then 0
  else if U=0 then ψ2 M
  else if vN 2 U.natAbs=1 then 1
  else ψ2 (min M (vN 2 U.natAbs-2))
 have xy:∀ j ≤ M,0 ≤ ψ2 j:=fun j hj=>by
  dsimp [ψ2];have:(j:R) ≤ (M:R):=by exact_mod_cast hj
  have:0 ≤ 2*(M:R)-(j:R):=by linarith
  positivity
 have vh:∀ A B,0 ≤ φ A B:=fun A B=>by
  dsimp only [φ];split_ifs <;> first | exact le_rfl | exact zero_le_one | exact xy _ le_rfl | exact xy _ minLeft
 have i5:∀    {A B:ℤ},IsCoprime A B →
   let F:=dupF e1 e2 A B;let G:=dupG e1 e2 A B;let g:=Int.gcd F G
   g≠0∧(vN 2 g:R) ≤ 4*φ A B - φ (F/(g:ℤ)) (G/(g:ℤ)):=by
  intro A B j3 F G g
  have hdp:=L92 a4 h2 a3 b8 (by omega) j3
  rcases hdp with ⟨g8,fi,bw⟩
  refine ⟨g8,?_⟩
  set U:=A-e1*B;set U':=F/(g:ℤ)-e1*(G/(g:ℤ))
  by_cases t7:(2:ℤ)∣U
  ·
   rcases bw t7 with ⟨hk1,bc,o0⟩
   by_cases s0:(2:ℤ)^(m-1)∣U
   ·
    obtain ⟨aq,u8⟩:=(o0 s0).2.2 (by omega)
    have n3:φ A B=ψ2 M:=by
     dsimp only [φ];change (if ¬ (2:ℤ)∣U then 0 else if U=0 then ψ2 M else if vN 2 U.natAbs=1 then 1 else ψ2 (min M (vN 2 U.natAbs-2)))=ψ2 M
     rw [Qa (not_not.mpr t7)]
     by_cases e3:U=0
     · rw [Qe e3]
     ·
      have d7:=(L16 e3).mp s0
      rw [Qa e3,Qa (by omega),Zt (by omega)]
    have j8:φ (F/(g:ℤ)) (G/(g:ℤ))=0:=by dsimp [φ];rw [Qe u8]
    rw [aq,n3,j8];dsimp [ψ2]
    have br:(m:R)=(M:R)+4:=by dsimp [M];rw [Zn (by omega:4 ≤ m)];push_cast;ring
    push_cast;rw [br];field_simp [il];linarith
   have e3:U≠0:=fun h0=>s0 (h0 ▸ QM _)
   have c84:vN 2 U.natAbs < m-1:=by
    by_contra d7;push Not at d7
    exact s0 ((L16 e3).mpr d7)
   have c00:1 ≤ vN 2 U.natAbs:=(L16 (n:=1) e3).mp (by simpa using t7)
   by_cases pz:vN 2 U.natAbs=1
   ·
    obtain ⟨aq,u8⟩:=(hk1 ⟨e3,pz⟩).2.2 (by omega)
    have n3:φ A B=1:=by dsimp [φ];rw [Qa (not_not.mpr t7),Qa e3,Qe pz]
    have j8:φ (F/(g:ℤ)) (G/(g:ℤ))=0:=by dsimp [φ];rw [Qe u8]
    rw [aq,n3,j8];norm_num
   set k:=vN 2 U.natAbs
   set j:=k-2
   have b44:j ≤ M:=by omega
   obtain ⟨aq,d4,b3,f8⟩:=bc ⟨e3,by omega,by omega⟩
   have n3:φ A B=ψ2 j:=by
    dsimp [φ];rw [Qa (not_not.mpr t7),Qa e3,Qa pz,QB b44]
   have j8:φ (F/(g:ℤ)) (G/(g:ℤ))=ψ2 (T j):=by
    by_cases gi:2*k < m
    ·
     obtain ⟨x8,a41⟩:=d4 gi
     have tb:(2:ℤ)∣U':=by simpa using (L16 (n:=1) x8).mpr (by omega)
     dsimp only [φ,T]
     change (if ¬ (2:ℤ)∣U' then 0 else if U'=0 then ψ2 M else if vN 2 U'.natAbs=1 then 1 else ψ2 (min M (vN 2 U'.natAbs-2))) =
      ψ2 (if 2*j ≤ M then 2*j else 2*M-2*j)
     rw [Qa (not_not.mpr tb),Qa x8,Qa (show vN 2 U'.natAbs≠1 by omega),
       Qe (show 2*j ≤ M by omega),a41,QB (by omega)]
     congr 1;omega
    by_cases mi:2*k=m
    ·
     have xv:=b3 mi
     have tb:(2:ℤ)∣U':=by simpa using QJ (QE (2:ℤ) (by omega:1 ≤ m)) xv
     dsimp only [φ,T]
     change (if ¬ (2:ℤ)∣U' then 0 else if U'=0 then ψ2 M else if vN 2 U'.natAbs=1 then 1 else ψ2 (min M (vN 2 U'.natAbs-2))) =
      ψ2 (if 2*j ≤ M then 2*j else 2*M-2*j)
     rw [Qa (not_not.mpr tb),Qe (show 2*j ≤ M by omega)]
     split_ifs with x8 h1
     · congr 1;omega
     · have:=(L16 x8).mp xv;omega
     · have:=(L16 x8).mp xv;rw [Zt (by omega)];congr 1;omega
    obtain ⟨x8,a41⟩:=f8 (by omega)
    have tb:(2:ℤ)∣U':=by simpa using (L16 (n:=1) x8).mpr (by omega)
    dsimp only [φ,T]
    change (if ¬ (2:ℤ)∣U' then 0 else if U'=0 then ψ2 M else if vN 2 U'.natAbs=1 then 1 else ψ2 (min M (vN 2 U'.natAbs-2))) =
     ψ2 (if 2*j ≤ M then 2*j else 2*M-2*j)
    rw [Qa (not_not.mpr tb),Qa x8,Qa (show vN 2 U'.natAbs≠1 by omega),
      Qa (show ¬ 2*j ≤ M by omega),a41,QB (by omega)]
    congr 1;omega
   rw [aq,n3,j8,a27 j b44]
   have kj:(k:R)=(j:R)+2:=by dsimp [j];rw [Zn (by omega:2 ≤ k)];push_cast;ring
   push_cast;rw [kj];linarith
  ·
   obtain ⟨aq,u8⟩:=fi t7
   have n3:φ A B=0:=by dsimp [φ];rw [Qe t7]
   have j8:φ (F/(g:ℤ)) (G/(g:ℤ))=0:=by dsimp [φ];rw [Qe u8]
   rw [aq,n3,j8];norm_num
 have gr:=L9 a4 h2 a3 φ vh i5 (x:=x)
 have c65:φ x.num (x.den:ℤ) ≤ ψ2 j0:=by
  set X:ℤ:=x.num;set Z:ℤ:=(x.den:ℤ)
  have f6:Z≠0:=natCast_ne_zero.mpr x.den_pos.ne'
  have gx:IsCoprime X Z:=isCoprime_iff_gcd_eq_one.mpr (by simpa [X,Z,Int.gcd] using x.reduced)
  have tq:∀ j ≤ M,(2:R) ≤ ψ2 j:=fun j hj=>by
   dsimp [ψ2];have:(j:R) ≤ (M:R):=by exact_mod_cast hj
   have:0 ≤ (j:R)*(2*(M:R)-(j:R))/(2*(M:R)):=by
    have:0 ≤ 2*(M:R)-(j:R):=by linarith
    positivity
   linarith
  have rm:j0 ≤ M:=by dsimp [j0];split_ifs <;> [exact le_rfl;exact minLeft]
  by_cases q4:x=(e1:Q)
  ·
   have gb:X-e1*Z=0:=by
    have hx:(X:Q)=(e1:Q)*(Z:Q):=(Xc (icnz f6)).mp (by dsimp [X,Z];rw [cast_natCast,Qm x,q4])
    exact Qq.mpr (by exact_mod_cast hx)
   dsimp [φ,j0];rw [Qa (not_not.mpr (gb ▸ QM _)),Qe gb,Qe q4]
  have gb:X-e1*Z≠0:=fun h0=>q4 (by
   have f7:(X:Q)=(e1:Q)*(Z:Q):=by exact_mod_cast Qq.mp h0
   calc
    x=(X:Q)/(Z:Q):=by dsimp [X,Z];rw [cast_natCast,Qm x]
    _ = (e1:Q):=(Xc (icnz f6)).mpr f7)
  dsimp only [φ]
  change (if ¬ (2:ℤ)∣X-e1*Z then 0 else if X-e1*Z=0 then ψ2 M else if vN 2 (X-e1*Z).natAbs=1 then 1 else ψ2 (min M (vN 2 (X-e1*Z).natAbs-2))) ≤ ψ2 j0
  by_cases je:¬ (2:ℤ)∣X-e1*Z
  · rw [Qe je];linarith [tq j0 rm]
  rw [Qa je,Qa gb]
  by_cases h1:vN 2 (X-e1*Z).natAbs=1
  · rw [Qe h1];linarith [tq j0 rm]
  rw [Qa h1]
  push Not at je
  have g33:¬ (2:ℤ)∣Z:=fun hdZ=>(Zd.mp prime_two).not_isUnit
   (gx.isUnit_of_dvd' (by rw [show X=(X-e1*Z)+e1*Z by ring];exact QH je (dvd_mul_r hdZ e1)) hdZ)
  have hq:x-(e1:Q)=((X-e1*Z:ℤ):Q)/(Z:Q):=by
   calc
    x-(e1:Q)=(X:Q)/(Z:Q)-(e1:Q):=by dsimp [X,Z];rw [cast_natCast,Qm x]
    _ = _:=by push_cast;field_simp [icnz f6]
  have r2:vQ 2 (x-(e1:Q))=(vN 2 (X-e1*Z).natAbs:ℤ):=by
   rw [hq,vQ_div (icnz gb) (icnz f6),
     vQ_int,vZ,vQ_int,vZ,
     vN_zero (λ hd↦ g33 (indm hd)),Nat.cast_zero,sub_zero]
  have h81:2 ≤ vN 2 (X-e1*Z).natAbs:=by
   have:=(L16 (n:=1) gb).mp (by simpa using je);omega
  have wo:j0=min M (vN 2 (X-e1*Z).natAbs-2):=by
   dsimp [j0];rw [Qa q4,r2];congr 1;omega
  rw [wo]
 dsimp only [lamP,L169];rw [ig]
 have a98:0 ≤ (1/2:R)*(vN 2 (x.den:ℤ).natAbs:R)*log 2:=by positivity
 have mf:(1/2:R)*L149 ((j0:R)/(2*(M:R)))*(2*(M:R)) =
   -(1/2:R)*ψ2 j0+(1/12:R)*((2*m+4:ℕ):R):=by
  dsimp [L149,ψ2]
  have br:(m:R)=(M:R)+4:=by dsimp [M];rw [Zn (by omega:4 ≤ m)];push_cast;ring
  push_cast;rw [br];field_simp [il];ring
 rw [mf];nlinarith
lemma L58 {e1 e2:Z}
  (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  (b8:vN 2 e1.natAbs=0) (k8:vN 2 e2.natAbs=0)
  (m3:1 ≤ vN 2 (e1-e2).natAbs) (hm4:vN 2 (e1-e2).natAbs ≤ 4)
  {x y:Q} (hP:(ratCurve e1 e2).Nonsingular x y) :
  (if vN 2 (e1-e2).natAbs=1 then (1/6:R)*log 2 else 0) ≤
   lamP e1 e2 2 (.some x y hP):=by
 set m:=vN 2 (e1-e2).natAbs
 have ig:=L49 h1 h2 a3 b8 k8
 have kh:0 ≤ log 2:=Qr (by norm_num)
 have a98:0 ≤ (1/2:R)*(vN 2 (x.den:Z).natAbs:R)*log 2:=by positivity
 by_cases i12:m ≤ 2
 ·
  let c0:R:=if m=1 then 2/3 else 4/3
  have i5:∀ {A B:Z},IsCoprime A B →
    let F:=dupF e1 e2 A B;let G:=dupG e1 e2 A B;let g:=Int.gcd F G
    g≠0∧(vN 2 g:R) ≤ 4*c0-c0:=by
   intro A B j3 F G g
   obtain ⟨g8,fi,bw⟩:=L92 h1 h2 a3 b8 m3 j3
   refine ⟨g8,?_⟩
   by_cases t7:(2:Z)∣A-e1*B
   ·
    obtain ⟨_,_,o0⟩:=bw t7
    have s0:(2:Z)^(m-1)∣A-e1*B:=by
     rcases (show m=1∨m=2 by omega) with h | h
     · rw [h];norm_num
     · rw [h];simpa using t7
    rcases (show m=1∨m=2 by omega) with h | h
    ·
     have hv:=(o0 s0).1 h
     dsimp [c0];rw [Qe h];have:(vN 2 g:R) ≤ 2:=by exact_mod_cast hv
     linarith
    ·
     have hv:=(o0 s0).2.1 h
     dsimp [c0];rw [Qa (by omega)];have:(vN 2 g:R) ≤ 4:=by exact_mod_cast hv
     linarith
   · rw [(fi t7).1];dsimp [c0];split_ifs <;> norm_num
  have p6:=L9 h1 h2 a3 (λ _ _↦ c0) (λ _ _↦ by dsimp [c0];split_ifs <;> norm_num) i5 (x:=x)
  dsimp only [lamP,L169];rw [ig,show vN 2 (e1-e2).natAbs=m from rfl]
  rcases (show m=1∨m=2 by omega) with h | h
  · rw [Qe h];dsimp [c0] at p6;rw [Qe h] at p6;rw [h];push_cast;nlinarith
  · rw [Qa (by omega)];dsimp [c0] at p6;rw [Qa (by omega)] at p6;rw [h];push_cast;nlinarith
 let φ:Z→Z→R:=fun A B=>if (2:Z)∣A-e1*B then (m:R)/2 else 0
 have i5:∀ {A B:Z},IsCoprime A B →
   let F:=dupF e1 e2 A B;let G:=dupG e1 e2 A B;let g:=Int.gcd F G
   g≠0∧(vN 2 g:R) ≤ 4*φ A B - φ (F/(g:Z)) (G/(g:Z)):=by
  intro A B j3 F G g
  obtain ⟨g8,fi,bw⟩:=L92 h1 h2 a3 b8 m3 j3
  refine ⟨g8,?_⟩
  set U:=A-e1*B
  by_cases t7:(2:Z)∣U
  ·
   obtain ⟨hk1,bc,o0⟩:=bw t7
   have n3:φ A B=(m:R)/2:=by dsimp [φ];rw [Qe t7]
   have e36:φ (F/(g:Z)) (G/(g:Z)) ≤ (m:R)/2:=by dsimp [φ];split_ifs <;> [exact le_rfl;positivity]
   by_cases s0:(2:Z)^(m-1)∣U
   ·
    obtain ⟨aq,u8⟩:=(o0 s0).2.2 (by omega)
    have j8:φ (F/(g:Z)) (G/(g:Z))=0:=by dsimp [φ];rw [Qa u8]
    rw [aq,n3,j8];push_cast;linarith
   have e3:U≠0:=fun h0=>s0 (h0 ▸ QM _)
   have c84:vN 2 U.natAbs < m-1:=by
    by_contra d7;push Not at d7
    exact s0 ((L16 e3).mpr d7)
   have c00:1 ≤ vN 2 U.natAbs:=(L16 (n:=1) e3).mp (by simpa using t7)
   by_cases pz:vN 2 U.natAbs=1
   ·
    obtain ⟨aq,u8⟩:=(hk1 ⟨e3,pz⟩).2.2 (by omega)
    have j8:φ (F/(g:Z)) (G/(g:Z))=0:=by dsimp [φ];rw [Qa u8]
    rw [aq,n3,j8];have:(3:R) ≤ (m:R):=by exact_mod_cast (by omega:3 ≤ m)
    push_cast;linarith
   ·
    obtain ⟨aq,_⟩:=bc ⟨e3,by omega,by omega⟩
    have g36:m=4:=by omega
    have iw:vN 2 U.natAbs=2:=by omega
    rw [aq,iw,n3];rw [g36] at e36 ⊢;push_cast;linarith
  ·
   obtain ⟨aq,u8⟩:=fi t7
   have n3:φ A B=0:=by dsimp [φ];rw [Qa t7]
   have j8:φ (F/(g:Z)) (G/(g:Z))=0:=by dsimp [φ];rw [Qa u8]
   rw [aq,n3,j8];norm_num
 have p6:=L9 h1 h2 a3 φ (λ A B↦ by dsimp [φ];split_ifs <;> positivity) i5 (x:=x)
 have c65:φ x.num (x.den:Z) ≤ (m:R)/2:=by dsimp [φ];split_ifs <;> [exact le_rfl;positivity]
 dsimp only [lamP,L169];rw [ig,show vN 2 (e1-e2).natAbs=m from rfl,Qa (by omega)]
 have i11:(m:R) ≤ 4:=by exact_mod_cast hm4
 push_cast;nlinarith
noncomputable def L178 (e1 e2:Z) (u:Q):ℕ :=
 let M:=vN 2 (e1-e2).natAbs-4
 if u=0 then M else min M (vQ 2 u-2).toNat
lemma L165 (e1 e2:Z) (u:Q):L178 e1 e2 u ≤ vN 2 (e1-e2).natAbs-4:=by
 dsimp [L178];split_ifs <;> [exact le_rfl;exact minLeft]
lemma L78 {e1 e2:Z} (hm:5 ≤ vN 2 (e1-e2).natAbs) {u:Q}
  (h:L178 e1 e2 u=0):u≠0∧vQ 2 u ≤ 2:=by
 dsimp [L178] at h
 by_cases j5:u=0
 · rw [Qe j5] at h;omega
 ·
  rw [Qa j5] at h
  have h0:(vQ 2 u-2).toNat=0:=by omega
  have e6:vQ 2 u-2 ≤ 0:=toNat_eq_zero.mp h0
  exact ⟨j5,by omega⟩
lemma L128 {e1 e2:Z} {u:Q}
  (b6:0 < L178 e1 e2 u) (d4:L178 e1 e2 u < vN 2 (e1-e2).natAbs-4) :
  u≠0∧vQ 2 u=(L178 e1 e2 u:Z)+2:=by
 dsimp [L178] at b6 d4 ⊢
 by_cases j5:u=0
 · rw [Qe j5] at d4;omega
 rw [Qa j5] at b6 d4 ⊢
 have pt:0 < (vQ 2 u-2).toNat:=by omega
 have dj:0 ≤ vQ 2 u-2:=by
  by_contra h;push Not at h;have:=toNat_eq_zero.mpr h.le;omega
 have e6:(vQ 2 u-2).toNat ≤ vN 2 (e1-e2).natAbs-4:=by omega
 rw [QB e6,Int.toNat_of_nonneg dj];exact ⟨j5,by omega⟩
lemma L89 {e1 e2:Z} {u:Q} (b6:0 < L178 e1 e2 u) :
  L153 2 ((L178 e1 e2 u:Z)+2) u:=by
 by_cases j5:u=0
 · exact Or.inl j5
 right;dsimp [L178] at b6 ⊢;rw [Qa j5] at b6 ⊢
 have pt:0 < (vQ 2 u-2).toNat:=by omega
 have dj:0 ≤ vQ 2 u-2:=by
  by_contra h;push Not at h;have:=toNat_eq_zero.mpr h.le;omega
 have e6:((min (vN 2 (e1-e2).natAbs-4) (vQ 2 u-2).toNat:ℕ):Z) ≤
   vQ 2 u-2:=by
  calc
   _ ≤ ((vQ 2 u-2).toNat:Z):=by exact_mod_cast minRight
   _ = vQ 2 u-2:=Int.toNat_of_nonneg dj
 omega
lemma L105 {e1 e2:Z}
  (a4:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  (b8:vN 2 e1.natAbs=0) (_hm:5 ≤ vN 2 (e1-e2).natAbs)
  {x y:Q} (hP:(ratCurve e1 e2).Nonsingular x y)
  (hu:x-(e1:Q)≠0) (y7:2 < vQ 2 (x-(e1:Q)))
  (e45:vQ 2 (x-(e1:Q)) < (vN 2 (e1-e2).natAbs:Z)-2) :
  y≠0∧vQ 2 (y/(x-(e1:Q)))=0 ∧
   L153 2 3 ((y/(x-(e1:Q)))^2-(e1:Q)):=by
 set u:=x-(e1:Q);set d:=(e2:Q)-(e1:Q)
 have b4:(e1:Q)≠0:=icnz a4
 have c8:(e2:Q)≠0:=icnz h2
 have b7:(e1:Q)≠(e2:Q):=fun h=>a3 (Qo h)
 have r1:d≠0:=snz b7.symm
 have o6:vQ 2 (e1:Q)=0:=by rw [vQ_int,vZ,b8];rfl
 have w6:vQ 2 d=(vN 2 (e1-e2).natAbs:Z):=by
  have h1:d=(-(e1-e2:Z):Q):=by dsimp [d];push_cast;ring
  rw [h1,vQ_neg,vQ_int,vZ]
 have b3:y^2=(u+(e1:Q))*u*(u-d):=by
  have:=(L39 b4 c8 b7 x y).mp hP;dsimp [u,d];linear_combination this
 have ⟨o7,et⟩:=L84 (p:=2) (a:=(e1:Q)) (b:=u) b4 (Or.inr (by omega))
 rw [add_comm] at o7 et
 have ⟨w7,di⟩:=L84 (p:=2) (a:=u) (b:=-d) hu (Or.inr (by rw [vQ_neg,w6];omega))
 rw [← sub_eq_add_neg] at w7 di
 have n1:y≠0:=fun h0=>by
  rw [h0,Zb Qh] at b3;exact mnz (mnz o7 hu) w7 b3.symm
 have d3:=congrArg (vQ 2) b3
 rw [sq,vQ_mul n1 n1,vQ_mul (mnz o7 hu) w7,
   vQ_mul o7 hu,et,o6,di] at d3
 have dg:vQ 2 (y/u)=0:=by rw [vQ_div n1 hu];omega
 have jb:(y/u)^2-(e1:Q)=(u-d)-(e1:Q)*d/u:=by
  rw [div_pow,b3];field_simp [hu];ring
 have v3:L153 2 3 ((y/u)^2-(e1:Q)):=by
  rw [jb]
  refine L110 (Or.inr (by rw [di];omega)) (Or.inr ?_)
  rw [vQ_div (mnz b4 r1) hu,vQ_mul b4 r1,o6,w6];omega
 exact ⟨n1,dg,v3⟩
lemma L22 {e1 e2:Z}
  (a4:e1≠0) (a5:e2≠0) (f0:e1≠e2)
  (b8:vN 2 e1.natAbs=0) (hm:5 ≤ vN 2 (e1-e2).natAbs)
  {x1 y1 x2 y2 x3 y3 ℓ μ:Q}
  (i9:(ratCurve e1 e2).Nonsingular x1 y1)
  (i1:(ratCurve e1 e2).Nonsingular x2 y2)
  (k6:(ratCurve e1 e2).Nonsingular x3 y3)
  (f4:y1=ℓ*(x1-(e1:Q))+μ) (f2:y2=ℓ*(x2-(e1:Q))+μ) (t9:y3=ℓ*(x3-(e1:Q))+μ)
  (r3:(x1-(e1:Q))+(x2-(e1:Q))+(x3-(e1:Q))=ℓ^2-(e1:Q)+((e2:Q)-(e1:Q)))
  (f9:(x1-(e1:Q))*(x2-(e1:Q))+(x2-(e1:Q))*(x3-(e1:Q))+(x3-(e1:Q))*(x1-(e1:Q)) =
   -((e1:Q)*((e2:Q)-(e1:Q))+2*ℓ*μ))
  (d5:(x1-(e1:Q))*(x2-(e1:Q))*(x3-(e1:Q))=μ^2)
  (nj:L178 e1 e2 (x1-(e1:Q)) ≤ L178 e1 e2 (x2-(e1:Q)))
  (jl:L178 e1 e2 (x2-(e1:Q)) ≤ L178 e1 e2 (x3-(e1:Q))) :
  let m:=vN 2 (e1-e2).natAbs
  let M:=m-4
  let u1:=x1-(e1:Q);let u2:=x2-(e1:Q);let u3:=x3-(e1:Q)
  let j:=L178 e1 e2
  (j u1=0∧j u2=0∧j u3=0) ∨
  (j u1=0∧0 < j u2∧j u2=j u3∧(j u2 < M→u2≠0∧u3≠0∧L153 2 2 (y2/u2+y3/u3))) ∨
  (0 < j u1∧j u3 < M∧j u1+j u2=j u3∧u1≠0∧u2≠0∧u3≠0 ∧
   (y1/u1+y2/u2≠0∧vQ 2 (y1/u1+y2/u2)=1) ∧
   L153 2 2 (y1/u1+y3/u3)∧L153 2 2 (y2/u2+y3/u3)) ∨
  (0 < j u1∧j u3 < M∧j u1+j u2+j u3=2*M∧u1≠0∧u2≠0∧u3≠0 ∧
   (y1/u1+y2/u2≠0∧vQ 2 (y1/u1+y2/u2)=1) ∧
   (y1/u1+y3/u3≠0∧vQ 2 (y1/u1+y3/u3)=1) ∧
   (y2/u2+y3/u3≠0∧vQ 2 (y2/u2+y3/u3)=1)) ∨
  (0 < j u1∧j u2 < M∧j u3=M∧j u1+j u2=M∧u1≠0∧u2≠0 ∧
   (y1/u1+y2/u2≠0∧vQ 2 (y1/u1+y2/u2)=1)):=by
 intro m M u1 u2 u3 j
 change j u1 ≤ j u2 at nj;change j u2 ≤ j u3 at jl
 change u1*u2*u3=μ^2 at d5
 set d:=(e2:Q)-(e1:Q)
 have b4:(e1:Q)≠0:=icnz a4
 have r1:d≠0:=snz (λ h↦ f0 (Qo h.symm))
 have o6:vQ 2 (e1:Q)=0:=by rw [vQ_int,vZ,b8];rfl
 have w6:vQ 2 d=(m:Z):=by
  have h1:d=(-(e1-e2:Z):Q):=by dsimp [d];push_cast;ring
  rw [h1,vQ_neg,vQ_int,vZ]
 have j4:vQ 2 ((e1:Q)*d)=(m:Z):=by rw [vQ_mul b4 r1,o6,w6,zero_add]
 have n5:vQ 2 (2:Q)=1:=by
  rw [show (2:Q)=((2:ℕ):Q) by rfl,padicValRat.of_nat,padicValNat.self (by norm_num)];rfl
 have ni:∀ u,j u ≤ M:=L165 e1 e2
 have zk:∀ {u},j u=0→u≠0∧vQ 2 u ≤ 2:=L78 hm
 have z2:∀ {u},0 < j u→j u < M→u≠0∧vQ 2 u=(j u:Z)+2:=L128
 have m5:∀ {u},0 < j u→L153 2 ((j u:Z)+2) u:=L89
 have p9:u1≠0→u2≠0→u3≠0→μ≠0∧2*vQ 2 μ=vQ 2 u1+vQ 2 u2+vQ 2 u3:=by
  intro h1 h2 h3
  have t8:μ≠0:=fun h0=>mnz (mnz h1 h2) h3 (by rw [d5,h0,Zb Qh])
  have hv:=congrArg (vQ 2) d5
  rw [sq,vQ_mul t8 t8,vQ_mul (mnz h1 h2) h3,vQ_mul h1 h2] at hv
  exact ⟨t8,by omega⟩
 have io:∀ {B:Z},B ≤ 0→L153 2 B u1→L153 2 B u2→L153 2 B u3 →
   ℓ=0∨B ≤ 2*vQ 2 ℓ:=by
  intro B j7 h1 h2 h3
  by_cases y6:ℓ=0
  · exact Or.inl y6
  right
  have f5:ℓ^2=u1+u2+u3+(e1:Q)-d:=by linear_combination -r3
  have d7:=L110 (L117 (L117 (L117 h1 h2) h3) (Or.inr (by rw [o6];exact j7)))
   (Or.inr (by rw [w6];omega))
  rw [← f5] at d7
  have a75:=d7.resolve_left (pnz 2 y6)
  rw [sq,vQ_mul y6 y6] at a75;omega
 have ay:∀ (n2:u1≠0) (g3:u2≠0),
   vQ 2 u1+vQ 2 u2 < (m:Z) →
   L153 2 (max (vQ 2 u1) (vQ 2 u2)+1) u3 →
   L153 2 (min (vQ 2 u1) (min (vQ 2 u2) 0)) u3 →
   L153 2 (vQ 2 u1+vQ 2 u2-min (vQ 2 u1) (min (vQ 2 u2) 0)-1) u3 →
   False:=by
  intro n2 g3 c06 am ir a38
  have tc:u1*u2≠0:=mnz n2 g3
  have ak:vQ 2 (u1*u2)=vQ 2 u1+vQ 2 u2:=vQ_mul n2 g3
  have vv:L153 2 (vQ 2 (u1*u2)+1) (u2*u3+u3*u1+(e1:Q)*d):=by
   refine L117 (L117 ?_ ?_) (Or.inr (by rw [j4,ak];omega))
   · exact L94 (by rw [ak];omega) (L109 (Or.inr le_rfl) am)
   · exact L94 (by rw [ak];omega) (L109 am (Or.inr le_rfl))
  have nw:-(2*ℓ*μ)=u1*u2+(u2*u3+u3*u1+(e1:Q)*d):=by linear_combination -f9
  have ⟨r5,bk⟩:=L84 tc vv
  rw [← nw] at r5 bk;rw [Ql] at r5;rw [vQ_neg,ak] at bk
  have dc:ℓ≠0:=fun h0=>r5 (by rw [h0];ring)
  have b9:μ≠0:=fun h0=>r5 (by rw [h0];ring)
  have a9:u3≠0:=fun h0=>b9 (QD.mp (by rw [← d5,h0,mul_zero]))
  obtain ⟨_,ee⟩:=p9 n2 g3 a9
  have g12:=a38.resolve_left a9
  rw [vQ_mul (mnz Qh dc) b9,vQ_mul Qh dc,n5] at bk
  have h19:=(io (B:=min (vQ 2 u1) (min (vQ 2 u2) 0)) (by omega)
   (Or.inr minLeft) (Or.inr (Qw minRight minLeft)) ir).resolve_left dc
  omega
 by_cases ox:j u1=0
 ·
  obtain ⟨a7,gk⟩:=zk ox
  by_cases wp:j u2=0
  ·
   obtain ⟨a6,b96⟩:=zk wp
   left;refine ⟨ox,wp,?_⟩
   by_contra d41
   have ct:0 < j u3:=Qk d41
   have v3:L153 2 3 u3:=L94 (by omega:(3:Z) ≤ (j u3:Z)+2) (m5 ct)
   exact ay a7 a6 (by omega) (L94 (by omega) v3) (L94 (by omega) v3) (L94 (by omega) v3)
  have k2:0 < j u2:=Qk wp
  right;left
  have uo:j u2=j u3:=by
   apply Q7 jl
   by_contra f8;push Not at f8
   have cu:j u2 < M:=Qi f8 (ni u3)
   obtain ⟨a6,s5⟩:=z2 k2 cu
   have v3:L153 2 (vQ 2 u2+1) u3 :=
    L94 (by omega:vQ 2 u2+1 ≤ (j u3:Z)+2) (m5 (by omega:0 < j u3))
   exact ay a7 a6 (by omega) (L94 (by omega) v3) (L94 (by omega) v3) (L94 (by omega) v3)
  refine ⟨ox,k2,uo,λ cu↦ ?_⟩
  obtain ⟨a6,s5⟩:=z2 k2 cu
  obtain ⟨a9,iu⟩:=z2 (by omega) (by omega:j u3 < M)
  obtain ⟨b9,ee⟩:=p9 a7 a6 a9
  refine ⟨a6,a9,?_⟩
  rw [L64 (e1:=(e1:Q)) (d:=d) (ℓ:=ℓ) (μ:=μ) (u1:=u2) (u2:=u3) (u3:=u1)
   f2 t9 (by linear_combination f9) (by linear_combination d5) a6 a9 b9]
  by_cases y0:(e1:Q)*d+u2*u3=0
  · exact Or.inl (by rw [y0,neg_zero,ZO])
  right;rw [vQ_div (Ql.mpr y0) b9,vQ_neg]
  have jh:=(L117 (p:=2) (B:=min (m:Z) (2*(j u2:Z)+4))
   (Or.inr (by rw [j4];exact minLeft))
   (Or.inr (by rw [vQ_mul a6 a9,s5,iu,← uo];exact Qw minRight (by omega)))).resolve_left y0
  omega
 have k3:0 < j u1:=Qk ox
 have k2:0 < j u2:=Qi k3 nj
 have ct:0 < j u3:=Qi k2 jl
 have i2:ℓ≠0∧vQ 2 ℓ=0:=by
  have f5:ℓ^2=(e1:Q)+(u1+u2+u3-d):=by linear_combination -r3
  have dp:L153 2 1 (u1+u2+u3-d) :=
   L110 (L117 (L117 (L94 (by omega) (m5 k3))
    (L94 (by omega) (m5 k2))) (L94 (by omega) (m5 ct)))
    (Or.inr (by rw [w6];omega))
  have ⟨ek,dd⟩:=L84 (p:=2) (a:=(e1:Q)) (b:=u1+u2+u3-d) b4 (by rw [o6];exact dp)
  rw [← f5] at ek dd;rw [o6] at dd
  have y6:ℓ≠0:=fun h0=>ek (by rw [h0,Zb Qh])
  rw [sq,vQ_mul y6 y6] at dd
  exact ⟨y6,by omega⟩
 have eg:∀            {a b:Q},a≠0→b≠0→ vQ 2 a=0→ vQ 2 b=0→L153 2 1 (a+b):=by
  intro a b uz uy yi au
  by_cases e5:a+b=0
  · exact Or.inl e5
  right
  have uf:∀      {q:Q},q≠0→ vQ 2 q=0→¬ 2∣q.den∧¬ 2∣q.num.natAbs:=by
   intro q fb cf
   have vx:vQ   2 q=(vN 2 q.num.natAbs:Z)-(vN 2 q.den:Z):=by
    calc
     vQ 2 q=vQ 2 ((q.num:Q)/(q.den:Q)):=by rw [Qm q]
     _ = _:=by rw [vQ_div (icnz (Xz.mpr fb)) (ncnz q.den_pos.ne'),
             vQ_int,vZ,padicValRat.of_nat]
   have h1:¬ 2∣q.den:=fun hd=>by
    have hn:¬ 2∣q.num.natAbs:=fun h=>prime_two.not_dvd_one (q.reduced ▸ Zl h hd)
    rw [vN_zero hn] at vx
    have:=ord_pos_of_dvd q.den_pos.ne' hd;omega
   have h2:¬ 2∣q.num.natAbs:=fun hn=>by
    rw [vN_zero h1] at vx
    have:=ord_pos_of_dvd (inaz (Xz.mpr fb)) hn;omega
   exact ⟨h1,h2⟩
  have ⟨ii,hna⟩:=uf uz yi;have ⟨bz,hnb⟩:=uf uy au
  have ao:a+b=((a.num*(b.den:Z)+b.num*(a.den:Z):Z):Q)/(((a.den*b.den:ℕ):Q)):=by
   have ca:(a.den:Q)≠0:=ncnz a.den_pos.ne'
   have fx:(b.den:Q)≠0:=ncnz b.den_pos.ne'
   calc
    a+b=(a.num:Q)/(a.den:Q)+(b.num:Q)/(b.den:Q):=by rw [Qm a,Qm b]
    _ = _:=by push_cast;field_simp [ca,fx]
  have y0:a.num*(b.den:Z)+b.num*(a.den:Z)≠0:=fun h0=>e5 (by rw [ao,h0,Int.cast_zero,ZO])
  have oy:a.den*b.den≠0:=mnz a.den_pos.ne' b.den_pos.ne'
  have f30:(2:Z)∣a.num*(b.den:Z)+b.num*(a.den:Z):=by
   have h1:¬ (2:Z)∣a.num:=fun h=>hna (indp h)
   have h2:¬ (2:Z)∣b.num:=fun h=>hnb (indp h)
   have h3:¬ (2:Z)∣(a.den:Z):=fun h=>ii (natCast_dvd_natCast.mp h)
   have h4:¬ (2:Z)∣(b.den:Z):=fun h=>bz (natCast_dvd_natCast.mp h)
   have ga:a.num=2*(a.num/2)+1:=by omega
   have hb1:b.num=2*(b.num/2)+1:=by omega
   have g69:(a.den:Z)=2*((a.den:Z)/2)+1:=by omega
   have g67:(b.den:Z)=2*((b.den:Z)/2)+1:=by omega
   refine ⟨2*(a.num/2)*((b.den:Z)/2)+(a.num/2)+((b.den:Z)/2) +
       2*(b.num/2)*((a.den:Z)/2)+(b.num/2)+((a.den:Z)/2)+1,?_⟩
   linear_combination (b.den:Z)*ga+(2*(a.num/2)+1)*g67+(a.den:Z)*hb1+(2*(b.num/2)+1)*g69
  rw [ao,vQ_div (icnz y0) (ncnz oy),
    vQ_int,vZ,padicValRat.of_nat,
    vN_mul a.den_pos.ne' b.den_pos.ne',
    vN_zero ii,vN_zero bz]
  simp only [add_zero,Nat.cast_zero,sub_zero]
  exact_mod_cast (L16 (n:=1) y0).mp (by simpa using f30)
 by_cases km:j u3 < M
 ·
  obtain ⟨a7,dh⟩:=z2 k3 (by omega)
  obtain ⟨a6,s5⟩:=z2 k2 (by omega)
  obtain ⟨a9,iu⟩:=z2 ct km
  obtain ⟨b9,ee⟩:=p9 a7 a6 a9
  have ⟨cd,k7,_⟩:=L105 a4 a5 f0 b8 hm i9 a7 (by change 2 < vQ 2 u1;omega) (by change vQ 2 u1 < (m:Z)-2;omega)
  have ⟨ye,n4,_⟩:=L105 a4 a5 f0 b8 hm i1 a6 (by change 2 < vQ 2 u2;omega) (by change vQ 2 u2 < (m:Z)-2;omega)
  have ⟨yc,r7,_⟩:=L105 a4 a5 f0 b8 hm k6 a9 (by change 2 < vQ 2 u3;omega) (by change vQ 2 u3 < (m:Z)-2;omega)
  change vQ 2 (y1/u1)=0 at k7;change vQ 2 (y2/u2)=0 at n4;change vQ 2 (y3/u3)=0 at r7
  have z0:¬ (L153 2 2 (y1/u1+y2/u2)∧L153 2 2 (y1/u1+y3/u3)∧L153 2 2 (y2/u2+y3/u3)):=by
   rintro ⟨a3,om,ag⟩
   have b11:2*(y1/u1)=(y1/u1+y2/u2)+(y1/u1+y3/u3)-(y2/u2+y3/u3):=by ring
   have d7:=L110 (L117 a3 om) ag
   rw [← b11] at d7
   have b6:=d7.resolve_left (mnz Qh (Q3 cd a7))
   rw [vQ_mul Qh (Q3 cd a7),n5,k7] at b6;omega
  have b94:(j u3:Z)+3 ≤ vQ 2 μ:=by
   have b3:μ/u3=y3/u3+(-ℓ):=by rw [t9];field_simp [a9];ring
   have d7:=(eg (Q3 yc a9) (Ql.mpr i2.1) r7 (by rw [vQ_neg,i2.2])).resolve_left
    (b3 ▸ Q3 b9 a9)
   rw [← b3,vQ_div b9 a9,iu] at d7;omega
  have n7:=L64 (e1:=(e1:Q)) (d:=d) (ℓ:=ℓ) (μ:=μ) (u1:=u1) (u2:=u2) (u3:=u3) f4 f2 f9 d5 a7 a6 b9
  have u6:=L64 (e1:=(e1:Q)) (d:=d) (ℓ:=ℓ) (μ:=μ) (u1:=u1) (u2:=u3) (u3:=u2) f4 t9 (by linear_combination f9) (by linear_combination d5) a7 a9 b9
  have u5:=L64 (e1:=(e1:Q)) (d:=d) (ℓ:=ℓ) (μ:=μ) (u1:=u2) (u2:=u3) (u3:=u1) f2 t9 (by linear_combination f9) (by linear_combination d5) a6 a9 b9
  have o2:∀ {a b:Q} (ha:a≠0) (hb:b≠0),
    vQ 2 μ+2 ≤ (m:Z)→ vQ 2 μ+2 ≤ vQ 2 a+vQ 2 b →
    L153 2 2 (-(e1*d+a*b)/μ):=by
   intro a b ha hb g38 e81
   by_cases h0:(e1:Q)*d+a*b=0
   · exact Or.inl (by rw [h0,neg_zero,ZO])
   ·
    right;rw [vQ_div (Ql.mpr h0) b9,vQ_neg]
    have jh:=(L117 (p:=2) (B:=vQ 2 μ+2)
     (Or.inr (by rw [j4];omega)) (Or.inr (by rw [vQ_mul ha hb];omega))).resolve_left h0
    omega
  have bo:∀ {a b:Q} (ha:a≠0) (hb:b≠0),
    (vQ 2 μ+1=vQ 2 a+vQ 2 b∧vQ 2 a+vQ 2 b < (m:Z)) ∨
    (vQ 2 μ+1=(m:Z)∧(m:Z) < vQ 2 a+vQ 2 b) →
    -(e1*d+a*b)/μ≠0∧vQ 2 (-(e1*d+a*b)/μ)=1:=by
   intro a b ha hb y4
   rcases y4 with ⟨hμe,d4⟩ | ⟨hμe,f8⟩
   ·
    have ⟨a8,hv⟩:=L84 (p:=2) (a:=a*b) (b:=(e1:Q)*d) (mnz ha hb)
     (Or.inr (by rw [vQ_mul ha hb,j4];omega))
    rw [add_comm] at a8 hv;rw [vQ_mul ha hb] at hv
    exact ⟨Q3 (Ql.mpr a8) b9,by rw [vQ_div (Ql.mpr a8) b9,vQ_neg,hv];omega⟩
   ·
    have ⟨a8,hv⟩:=L84 (p:=2) (a:=(e1:Q)*d) (b:=a*b) (mnz b4 r1)
     (Or.inr (by rw [vQ_mul ha hb,j4];omega))
    rw [j4] at hv
    exact ⟨Q3 (Ql.mpr a8) b9,by rw [vQ_div (Ql.mpr a8) b9,vQ_neg,hv];omega⟩
  by_cases e31:j u1+j u2 < M
  ·
   have a80:j u1+j u2=j u3:=by
    by_contra g30
    apply z0;rw [n7,u6,u5]
    exact ⟨o2 a7 a6 (by omega) (by omega),
        o2 a7 a9 (by omega) (by omega),
        o2 a6 a9 (by omega) (by omega)⟩
   right;right;left
   refine ⟨k3,km,a80,a7,a6,a9,?_,?_,?_⟩
   · rw [n7];exact bo a7 a6 (Or.inl (by omega))
   · rw [u6];exact o2 a7 a9 (by omega) (by omega)
   · rw [u5];exact o2 a6 a9 (by omega) (by omega)
  have e91:j   u1+j u2+j u3=2*M:=by
   by_contra e76
   rcases Q9 e76 with j01 | j07
   ·
    apply z0;rw [n7,u6,u5]
    exact ⟨o2 a7 a6 (by omega) (by omega),
        o2 a7 a9 (by omega) (by omega),
        o2 a6 a9 (by omega) (by omega)⟩
   have ⟨a8,hv⟩:=L84 (p:=2) (a:=(e1:Q)*d) (b:=u1*u2) (mnz b4 r1)
    (Or.inr (by rw [vQ_mul a7 a6,j4];omega))
   have nk:=(eg (Q3 cd a7) (Q3 ye a6) k7 n4).resolve_left
    (n7 ▸ Q3 (Ql.mpr a8) b9)
   rw [n7,vQ_div (Ql.mpr a8) b9,vQ_neg,hv,j4] at nk;omega
  right;right;right;left
  refine ⟨k3,km,e91,a7,a6,a9,?_,?_,?_⟩
  · rw [n7];exact bo a7 a6 (Or.inr (by omega))
  · rw [u6];exact bo a7 a9 (Or.inr (by omega))
  · rw [u5];exact bo a6 a9 (Or.inr (by omega))
 have zl:j u3=M:=Q7 (ni u3) (Wn.mp km)
 have bv:L153 2 ((M:Z)+2) u3:=by rw [← zl];exact m5 ct
 have s4:∀ B:Z,(2*B-1 ≤ (j u1:Z)+(j u2:Z)+(M:Z)+8)→L153 2 B (2*ℓ*μ):=by
  intro B hB
  by_cases t8:μ=0
  · exact Or.inl (by rw [t8,mul_zero])
  right
  have a7:u1≠0:=fun h=>t8 (QD.mp (by rw [← d5,h];ring))
  have a6:u2≠0:=fun h=>t8 (QD.mp (by rw [← d5,h];ring))
  have a9:u3≠0:=fun h=>t8 (QD.mp (by rw [← d5,h];ring))
  obtain ⟨_,ee⟩:=p9 a7 a6 a9
  have h1:=(m5 k3).resolve_left a7
  have h2:=(m5 k2).resolve_left a6
  have h3:=bv.resolve_left a9
  rw [vQ_mul (mnz Qh i2.1) t8,vQ_mul Qh i2.1,n5,i2.2]
  omega
 have cu:j u2 < M:=by
  by_contra ro;push Not at ro
  have d42:j u2=M:=Q7 (ni u2) ro
  have b49:L153 2 ((M:Z)+2) u2:=by rw [← d42];exact m5 k2
  have x5:(e1:Q)*d=-(u1*u2+u2*u3+u3*u1+2*ℓ*μ):=by linear_combination f9
  have o0:L153 2 ((m:Z)+1) ((e1:Q)*d):=by
   rw [x5];apply L108
   refine L117 (L117 (L117 ?_ ?_) ?_) (s4 ((m:Z)+1) (by omega))
   · exact L94 (by omega) (L109 (m5 k3) b49)
   · exact L94 (by omega) (L109 b49 bv)
   · exact L94 (by omega) (L109 bv (m5 k3))
  have:=o0.resolve_left (mnz b4 r1);omega
 obtain ⟨a7,dh⟩:=z2 k3 (by omega)
 obtain ⟨a6,s5⟩:=z2 k2 cu
 have b13:j u1+j u2=M:=by
  by_contra e74
  rcases Q9 e74 with i99 | j05
  ·
   have mr:u1*u2=-(u2*u3+u3*u1+(e1:Q)*d+2*ℓ*μ):=by linear_combination f9
   have o0:L153 2 ((j u1+j u2:Z)+5) (u1*u2):=by
    rw [mr];apply L108
    refine L117 (L117 (L117 ?_ ?_) (Or.inr (by rw [j4];omega)))
     (s4 ((j u1+j u2:Z)+5) (by omega))
    · exact L94 (by omega) (L109 (m5 k2) bv)
    · exact L94 (by omega) (L109 bv (m5 k3))
   have:=o0.resolve_left (mnz a7 a6)
   rw [vQ_mul a7 a6,dh,s5] at this;omega
  have x5:(e1:Q)*d=-(u1*u2+u2*u3+u3*u1+2*ℓ*μ):=by linear_combination f9
  have o0:L153 2 ((m:Z)+1) ((e1:Q)*d):=by
   rw [x5];apply L108
   refine L117 (L117 (L117
    (Or.inr (by rw [vQ_mul a7 a6,dh,s5];omega)) ?_) ?_)
    (s4 ((m:Z)+1) (by omega))
   · exact L94 (by omega) (L109 (m5 k2) bv)
   · exact L94 (by omega) (L109 bv (m5 k3))
  have:=o0.resolve_left (mnz b4 r1);omega
 right;right;right;right
 refine ⟨k3,cu,zl,b13,a7,a6,?_⟩
 have mu:y1/u1+y2/u2=2*ℓ+μ*(u1+u2)/(u1*u2):=by
  rw [f4,f2];field_simp [a7,a6];ring
 rw [mu]
 have pw:vQ 2 (2*ℓ)=1:=by rw [vQ_mul Qh i2.1,n5,i2.2,add_zero]
 have dp:L153 2 2 (μ*(u1+u2)/(u1*u2)):=by
  by_cases aa:μ*(u1+u2)/(u1*u2)=0
  · exact Or.inl aa
  right
  have b9:μ≠0:=fun h=>aa (by rw [h,zero_mul,ZO])
  have w8:u1+u2≠0:=fun h=>aa (by rw [h,mul_zero,ZO])
  have a9:u3≠0:=fun h=>b9 (QD.mp (by rw [← d5,h,mul_zero]))
  obtain ⟨_,ee⟩:=p9 a7 a6 a9
  have j20:=bv.resolve_left a9
  have e40:=(L117 (p:=2) (B:=(j u1:Z)+2) (L94 (by omega) (m5 k3))
   (L94 (by omega) (m5 k2))).resolve_left w8
  rw [vQ_div (mnz b9 w8) (mnz a7 a6),
    vQ_mul b9 w8,vQ_mul a7 a6,dh,s5]
  omega
 have ⟨a8,hv⟩:=L84 (p:=2) (a:=2*ℓ) (b:=μ*(u1+u2)/(u1*u2))
  (mnz Qh i2.1) (by rw [pw];exact dp)
 rw [pw] at hv;exact ⟨a8,hv⟩
lemma L83 {e1 e2:Z}
  (a4:e1≠0) (a5:e2≠0) (a3:e1≠e2)
  (b8:vN 2 e1.natAbs=0) (k8:vN 2 e2.natAbs=0)
  (hm:1 ≤ vN 2 (e1-e2).natAbs) :
  ∃ δ c:ℕ,1 ≤ c∧(δ=0→c=1)∧(0 < δ→c ≤ δ) ∧
   δ ≤ vN 2 (L163 e1 e2).natAbs ∧
   vN 2 (L163 e1 e2).natAbs ≤ δ+12 ∧
   (vN 2 (e1-e2).natAbs=1→0 < δ) ∧
   ∀ {N:ℕ} (P:Fin N→(RatPoint e1 e2)),Injective P →
    ((N:R)^2/(12*(c:R)^2)-(N:R)/12)*(δ:R)*log 2 ≤
     ∑ i:Fin N,∑ j∈univ.filter (·≠i),lamP e1 e2 2 (P i-P j):=by
 classical
 set m:=vN 2 (e1-e2).natAbs
 have ig:=L49 a4 a5 a3 b8 k8
 have b4:(e1:Q)≠0:=icnz a4
 have c8:(e2:Q)≠0:=icnz a5
 have b7:(e1:Q)≠(e2:Q):=fun h=>a3 (Qo h)
 by_cases hm4:m ≤ 4
 ·
  by_cases m3:m=1
  ·
   refine ⟨2,1,le_rfl,by omega,by omega,by omega,by omega,by omega,λ {N} P hP↦ ?_⟩
   have v7:∀ i:Fin N,(univ.filter (·≠i)).card=N-1:=fun i=>by
    have h1:univ.filter (·≠i)=univ.erase i:=by ext j;simp [ne_comm]
    rw [h1,XR (mem_univ i),card_univ,Fintype.card_fin]
   have yy:∀ i:Fin N,∀ j∈univ.filter (·≠i),(1/6:R)*log 2 ≤ lamP e1 e2 2 (P i-P j):=by
    intro i j hj
    have a8:P i-P j≠0:=snz (λ h↦ (Qd.mp hj).2 (hP h).symm)
    cases hD:P i-P j with
    | zero=>exact (a8 hD).elim
    | some x y hQ=>have h:=L58 a4 a5 a3 b8 k8 hm hm4 hQ;rwa [Qe m3] at h
   push_cast
   calc
    ((N:R)^2/(12*(1:R)^2)-(N:R)/12)*(2:R)*log 2
     = ∑ _i:Fin N,∑ _j∈univ.filter (·≠_i),((1/6:R)*log 2):=by
      simp only [sum_const,v7,nsmul_eq_mul,card_univ,Fintype.card_fin]
      cases N with
      | zero=>simp
      | succ n=>rw [Zn (Nat.succ_pos n)];push_cast;ring
    _ ≤ _:=Qs λ i _↦ Qs λ j hj↦ yy i j hj
  refine ⟨0,1,le_rfl,λ _↦ rfl,by omega,by omega,by omega,λ h↦ absurd h m3,λ {N} P hP↦ ?_⟩
  simp only [Nat.cast_zero,mul_zero,zero_mul]
  refine Xx λ i _↦ Xx λ j hj↦ ?_
  have a8:P i-P j≠0:=snz (λ h↦ (Qd.mp hj).2 (hP h).symm)
  cases hD:P i-P j with
  | zero=>exact (a8 hD).elim
  | some x y hQ=>have h:=L58 a4 a5 a3 b8 k8 hm hm4 hQ;rwa [Qa m3] at h
 have rf:5 ≤ m:=by omega
 set M:=m-4
 let j:=L178 e1 e2
 have n5:vQ 2 (2:Q)=1:=by
  rw [show (2:Q)=((2:ℕ):Q) by rfl,padicValRat.of_nat,padicValNat.self (by norm_num)];rfl
 by_cases q8:(8:Z)∣e1-1
 ·
  have e44:L153 2 3 ((1:Q)-(e1:Q)):=by
   by_cases h0:(1:Q)-(e1:Q)=0
   · exact Or.inl h0
   right
   have d2:(1:Q)-(e1:Q)=((1-e1:Z):Q):=by push_cast;rfl
   rw [d2,vQ_int,vZ]
   have a8:1-e1≠0:=fun h=>h0 (by rw [d2,h,Int.cast_zero])
   have h8:(2:Z)^3∣1-e1:=by obtain ⟨q,hq⟩:=q8;exact ⟨-q,by linarith⟩
   exact_mod_cast (dvd_iff_ord (inaz a8)).mp (indp (by simpa using h8))
  let isPlus (q:Q):Prop:=L153 2 2 (q-1)
  have f3:∀ {q:Q},vQ 2 q=0→L153 2 3 (q^2-(e1:Q)) →
    (isPlus q↔¬ isPlus (-q)):=by
   intro q cf f5
   have fj:¬ (isPlus q∧isPlus (-q)):=by
    rintro ⟨h1,h2⟩
    have xw:(-2:Q)=(q-1)+(-q-1):=by ring
    have b6:=(L117 h1 h2).resolve_left (by rw [← xw];norm_num)
    rw [← xw,vQ_neg,n5] at b6;omega
   have fy:isPlus q∨isPlus (-q):=by
    by_cases h1:q-1=0;· exact Or.inl (Or.inl h1)
    by_cases h2:q+1=0;· exact Or.inr (Or.inl (by linarith))
    have p8:(q-1)*(q+1)=(q^2-(e1:Q))-((1:Q)-(e1:Q)):=by ring
    have d7:=(L110 f5 e44).resolve_left (p8 ▸ mnz h1 h2)
    rw [← p8,vQ_mul h1 h2] at d7
    by_cases cn:2 ≤ vQ 2 (q-1)
    · exact Or.inl (Or.inr cn)
    · right;right;rw [show -q-1=-(q+1) by ring,vQ_neg];omega
   exact ⟨λ h1 h2↦ fj ⟨h1,h2⟩,λ h2↦ fy.resolve_right h2⟩
  have c6:∀ {q1 q2:Q},vQ 2 q1=0→ vQ 2 q2=0 →
    L153 2 3 (q1^2-(e1:Q))→L153 2 3 (q2^2-(e1:Q)) →
    ((isPlus q1↔isPlus q2)↔(q1+q2≠0∧vQ 2 (q1+q2)=1)):=by
   intro q1 q2 iz px q9 s1
   constructor
   ·
    intro x4
    by_cases h1:isPlus q1
    ·
     have h2:isPlus q2:=x4.mp h1
     have d6:q1+q2=(2:Q)+((q1-1)+(q2-1)):=by ring
     have ⟨a8,hv⟩:=L84 (p:=2) (a:=(2:Q)) (b:=(q1-1)+(q2-1))
      Qh (by rw [n5];exact L117 h1 h2)
     rw [← d6] at a8 hv;rw [n5] at hv;exact ⟨a8,hv⟩
    have g2:isPlus (-q1):=by by_contra h;exact h1 ((f3 iz q9).mpr h)
    have e7:isPlus (-q2):=by by_contra h;exact h1 (x4.mpr ((f3 px s1).mpr h))
    have d6:-(q1+q2)=(2:Q)+((-q1-1)+(-q2-1)):=by ring
    have ⟨a8,hv⟩:=L84 (p:=2) (a:=(2:Q)) (b:=(-q1-1)+(-q2-1))
     Qh (by rw [n5];exact L117 g2 e7)
    rw [← d6] at a8 hv;rw [Ql] at a8;rw [vQ_neg,n5] at hv;exact ⟨a8,hv⟩
   rintro ⟨a8,yo⟩
   by_contra p5
   have d9:(isPlus q1∧isPlus (-q2))∨(isPlus (-q1)∧isPlus q2):=by
    by_cases h1:isPlus q1
    · left;refine ⟨h1,?_⟩;by_contra h2;exact p5 ⟨λ _↦ (f3 px s1).mpr h2,λ _↦ h1⟩
    ·
     right;have h2:isPlus q2:=by by_contra e7;exact p5 ⟨λ h↦ absurd h h1,λ h↦ absurd h e7⟩
     refine ⟨?_,h2⟩;by_contra g2;exact h1 ((f3 iz q9).mpr g2)
   rcases d9 with ⟨h1,h2⟩ | ⟨h1,h2⟩
   ·
    have b3:q1+q2=(q1-1)-(-q2-1):=by ring
    have b6:=(L110 h1 h2).resolve_left (b3 ▸ a8);rw [← b3,yo] at b6;omega
   ·
    have b3:q1+q2=(q2-1)-(-q1-1):=by ring
    have b6:=(L110 h2 h1).resolve_left (b3 ▸ a8);rw [← b3,yo] at b6;omega
  have:NeZero (2*M):=⟨by omega⟩
  let rFun:(RatPoint e1 e2)→ZMod (2*M):=fun P =>
   match P with
   | 0=>0
   | .some x y _ =>
    let ju:=j (x-(e1:Q))
    if ju=0 then 0 else if ju=M then (M:ZMod (2*M))
    else if isPlus (y/(x-(e1:Q))) then (ju:ZMod (2*M)) else -(ju:ZMod (2*M))
  have j6:∀ P,rFun (-P)=-rFun P:=fun P=>by
   cases P with
   | zero=>rw [show Point.zero=0 from rfl,neg_zero];simp [rFun]
   | some x y hP =>
    rw [Point.neg_some];dsimp only [rFun];rw [L152]
    set u:=x-(e1:Q)
    by_cases og:j u=0
    · simp [og]
    by_cases hjM:j u=M
    ·
     simp only [Qa og,Qe hjM]
     exact ZQ (by rw [← two_mul];norm_cast;exact ZMod.natCast_self (2*M))
    simp only [Qa og,Qa hjM]
    have rl:0 < j u:=Qk og
    have wn:j u < M:=QL (L165 e1 e2 u) hjM
    obtain ⟨ah,ce⟩:=L128 rl wn
    rw [show L178 e1 e2=j from rfl] at ce
    have ⟨_,dg,f5⟩:=L105 a4 a5 a3 b8 rf hP ah (by change 2 < vQ 2 u;omega) (by change vQ 2 u < (m:Z)-2;omega)
    rw [neg_div]
    have kw:=f3 dg f5
    by_cases cn:isPlus (y/u)
    · rw [Qe cn,Qa (kw.mp cn)]
    · rw [Qa cn,Qe (by by_contra h;exact cn (kw.mpr h)),neg_neg]
  have j1 : SortedChords j rFun := by
   intro x1 y1 x2 y2 x3 y3 ℓ μ i9 i1 k6 f4 f2 t9 r3 f9 d5 nj jl
   set u1:=x1-(e1:Q);set u2:=x2-(e1:Q);set u3:=x3-(e1:Q)
   have h26:((2*M:ℕ):ZMod (2*M))=0:=ZMod.natCast_self (2*M)
   have c9:∀ {x y u:Q} (hP:(ratCurve e1 e2).Nonsingular x y),
     x-(e1:Q)=u→u≠0→0 < j u→j u < M →
     vQ 2 (y/u)=0∧L153 2 3 ((y/u)^2-(e1:Q)):=by
    intro x y u hP dl hu b6 d4
    obtain ⟨_,ce⟩:=L128 b6 d4
    rw [show L178 e1 e2=j from rfl] at ce
    have ⟨_,a,b⟩:=L105 a4 a5 a3 b8 rf hP (dl.symm ▸ hu) (by rw [dl];omega) (by rw [dl];omega)
    rw [dl] at a b;exact ⟨a,b⟩
   have av:=L22 a4 a5 a3 b8 rf i9 i1 k6 f4 f2 t9 r3 f9 d5 nj jl
   dsimp only at av
   have q6:x1-(e1:Q)=u1:=rfl;have n6:x2-(e1:Q)=u2:=rfl;have q5:x3-(e1:Q)=u3:=rfl
   have wo:L178 e1 e2=j:=rfl
   rw [q6,n6,q5,wo] at av
   dsimp only [rFun];rw [q6,n6,q5]
   rcases av with ⟨h1,h2,h3⟩ | ⟨h1,cc,ag,bc⟩ | ⟨j2,h3lt,d6,n2,g3,u0,bm,h13p,_⟩ |
     ⟨j2,h3lt,d6,n2,g3,u0,bm,h13u,_⟩ | ⟨j2,bl,h3M,d6,n2,g3,bm⟩
   · rw [Qe h1,Qe h2,Qe h3];simp
   by_cases h2M:j u2=M
   ·
    rw [Qe h1,Qa (show j u2≠0 by omega),Qe h2M,Qa (show j u3≠0 by omega),Qe (show j u3=M by omega),zero_add]
    rw [← two_mul];norm_cast
   have bl:j u2 < M:=QL (L165 e1 e2 u2) h2M
   obtain ⟨g3,u0,xx⟩:=bc bl
   have ⟨n4,s1⟩:=c9 i1 n6 g3 cc bl
   have ⟨r7,fa⟩:=c9 k6 q5 u0 (by omega) (by omega)
   have qv:¬ (isPlus (y2/u2)↔isPlus (y3/u3)):=fun x4=>by
    have ⟨a8,iz⟩:=(c6 n4 r7 s1 fa).mp x4
    have:=xx.resolve_left a8;omega
   rw [Qe h1,Qa (show j u2≠0 by omega),Qa h2M,Qa (show j u3≠0 by omega),Qa (show j u3≠M by omega),zero_add,ag]
   by_cases dw:isPlus (y2/u2)
   · rw [Qe dw,Qa (λ z6↦ qv ⟨λ _↦ z6,λ _↦ dw⟩),add_neg_cancel]
   · rw [Qa dw,Qe (by by_contra z6;exact qv ⟨λ h↦ absurd h dw,λ h↦ absurd h z6⟩),neg_add_cancel]
   have ⟨k7,q9⟩:=c9 i9 q6 n2 j2 (by omega)
   have ⟨n4,s1⟩:=c9 i1 n6 g3 (by omega) (by omega)
   have ⟨r7,fa⟩:=c9 k6 q5 u0 (by omega) h3lt
   have g0:=(c6 k7 n4 q9 s1).mpr bm
   have fh:¬ (isPlus (y1/u1)↔isPlus (y3/u3)):=fun x4=>by
    have ⟨a8,iz⟩:=(c6 k7 r7 q9 fa).mp x4
    have:=h13p.resolve_left a8;omega
   rw [Qa (show j u1≠0 by omega),Qa (show j u1≠M by omega),
     Qa (show j u2≠0 by omega),Qa (show j u2≠M by omega),
     Qa (show j u3≠0 by omega),Qa (show j u3≠M by omega)]
   have m0:((j u1:ZMod (2*M))+(j u2:ZMod (2*M)))=(j u3:ZMod (2*M)):=by norm_cast;rw [d6]
   by_cases e8:isPlus (y1/u1)
   · rw [Qe e8,Qe (g0.mp e8),Qa (λ z6↦ fh ⟨λ _↦ z6,λ _↦ e8⟩),m0,add_neg_cancel]
   ·
    rw [Qa e8,Qa (λ e7↦ e8 (g0.mpr e7)),
      Qe (by by_contra z6;exact fh ⟨λ h↦ absurd h e8,λ h↦ absurd h z6⟩),← Z8,m0,neg_add_cancel]
   have ⟨k7,q9⟩:=c9 i9 q6 n2 j2 (by omega)
   have ⟨n4,s1⟩:=c9 i1 n6 g3 (by omega) (by omega)
   have ⟨r7,fa⟩:=c9 k6 q5 u0 (by omega) h3lt
   have g0:=(c6 k7 n4 q9 s1).mpr bm
   have ck:=(c6 k7 r7 q9 fa).mpr h13u
   rw [Qa (show j u1≠0 by omega),Qa (show j u1≠M by omega),
     Qa (show j u2≠0 by omega),Qa (show j u2≠M by omega),
     Qa (show j u3≠0 by omega),Qa (show j u3≠M by omega)]
   have m0:((j u1:ZMod (2*M))+(j u2:ZMod (2*M))+(j u3:ZMod (2*M)))=0:=by
    norm_cast;rw [d6];exact h26
   by_cases e8:isPlus (y1/u1)
   · rw [Qe e8,Qe (g0.mp e8),Qe (ck.mp e8)];exact m0
   ·
    rw [Qa e8,Qa (λ h↦ e8 (g0.mpr h)),Qa (λ h↦ e8 (ck.mpr h)),
      ← Z8,← Z8,m0,neg_zero]
   have ⟨k7,q9⟩:=c9 i9 q6 n2 j2 (by omega)
   have ⟨n4,s1⟩:=c9 i1 n6 g3 (by omega) bl
   have g0:=(c6 k7 n4 q9 s1).mpr bm
   rw [Qa (show j u1≠0 by omega),Qa (show j u1≠M by omega),
     Qa (show j u2≠0 by omega),Qa (show j u2≠M by omega),
     Qa (show j u3≠0 by omega),Qe h3M]
   have m0:((j u1:ZMod (2*M))+(j u2:ZMod (2*M)))=(M:ZMod (2*M)):=by norm_cast;rw [d6]
   have hMM:(M:ZMod (2*M))+(M:ZMod (2*M))=0:=by rw [← two_mul];norm_cast
   by_cases e8:isPlus (y1/u1)
   · rw [Qe e8,Qe (g0.mp e8),m0,hMM]
   · rw [Qa e8,Qa (λ h↦ e8 (g0.mpr h)),← Z8,m0,neg_add_cancel]
  let rHom:(RatPoint e1 e2) →+ ZMod (2*M) :=
   {
    toFun:=rFun
    map_zero':=rfl
    map_add':=chordMapAdd b4 c8 b7 rFun j rfl j6 j1 }
  refine ⟨2*M,2*M,by omega,by omega,λ _↦ le_rfl,by omega,by omega,by omega,λ P hP ↦
   L82 (p:=2) (δ:=2*M) rHom (λ x y hQ↦ ?_) P hP⟩
  have m6:=L28 a4 a5 a3 b8 k8 rf hQ
  set j0:=if x=(e1:Q) then M else min M (vQ 2 (x-(e1:Q))-2).toNat
  have kn:j (x-(e1:Q))=j0:=by
   dsimp [j,L178,j0];by_cases h:x=(e1:Q)
   · rw [Qe h,Qe (Qq.mpr h)]
   · rw [Qa h,Qa (snz h)]
  have rm:j0 ≤ M:=by dsimp [j0];split_ifs <;> [exact le_rfl;exact minLeft]
  have bh:L149 (((rHom (.some x y hQ)).val:R)/((2*M:ℕ):R)) =
    L149 ((j0:R)/(2*(M:R))):=by
   change L149 (((rFun (.some x y hQ)).val:R)/((2*M:ℕ):R))=_
   dsimp only [rFun];rw [kn]
   by_cases h0:j0=0
   · rw [Qe h0,h0];simp
   by_cases hM':j0=M
   · rw [Qa h0,Qe hM',hM',ZMod.val_natCast_of_lt (by omega)];push_cast;rfl
   rw [Qa h0,Qa hM']
   split_ifs
   · rw [ZMod.val_natCast_of_lt (by omega)];push_cast;rfl
   have iv:(-(j0:ZMod (2*M))).val=2*M-j0:=by
    have h1:(-(j0:ZMod (2*M)))=((2*M-j0:ℕ):ZMod (2*M)):=by
     rw [Zn (by omega:j0 ≤ 2*M),ZMod.natCast_self,zero_sub]
    rw [h1,ZMod.val_natCast_of_lt (by omega)]
   rw [iv,Zn (by omega:j0 ≤ 2*M)];push_cast
   have il:(M:R)≠0:=ncnz (by omega)
   rw [show (2*(M:R)-(j0:R))/(2*(M:R))=1-(j0:R)/(2*(M:R)) by field_simp [il],
     L71]
  rw [bh];rw [cast_mul,cast_ofNat];exact m6
 have r4:∀      {x y:Q},(ratCurve e1 e2).Nonsingular x y →
   j (x-(e1:Q))=0∨j (x-(e1:Q))=M:=by
  intro x y hP;set u:=x-(e1:Q)
  by_contra p5;push Not at p5
  have rl:0 < j u:=Qk p5.1
  have wn:j u < M:=QL (L165 e1 e2 u) p5.2
  obtain ⟨ah,ce⟩:=L128 rl wn
  rw [show L178 e1 e2=j from rfl] at ce
  have ⟨n1,dg,f5⟩:=L105 a4 a5 a3 b8 rf hP ah (by change 2 < vQ 2 u;omega) (by change vQ 2 u < (m:Z)-2;omega)
  set q:=y/u
  have fb:q≠0:=Q3 n1 ah
  have cf:vQ  2 q=(vN 2 q.num.natAbs:Z)-(vN 2 q.den:Z):=by
   calc
    vQ 2 q=vQ 2 ((q.num:Q)/(q.den:Q)):=by rw [Qm q]
    _ = _:=by rw [vQ_div (icnz (Xz.mpr fb)) (ncnz q.den_pos.ne'),
            vQ_int,vZ,padicValRat.of_nat]
  have nc:¬ 2∣q.den:=fun hd=>by
   have hn:¬ 2∣q.num.natAbs:=fun h=>prime_two.not_dvd_one (q.reduced ▸ Zl h hd)
   rw [vN_zero hn] at cf
   have:=ord_pos_of_dvd q.den_pos.ne' hd;omega
  have nb:¬ 2∣q.num.natAbs:=fun hn=>by
   rw [vN_zero nc] at cf
   have:=ord_pos_of_dvd (inaz (Xz.mpr fb)) hn;omega
  have jr:(8:Z)∣q.num^2-e1*(q.den:Z)^2:=by
   have cm:q^2-(e1:Q)=((q.num^2-e1*(q.den:Z)^2:Z):Q)/((q.den:Z)^2:Q):=by
    have r1:(q.den:Q)≠0:=ncnz q.den_pos.ne'
    calc
     q^2-(e1:Q)=((q.num:Q)/(q.den:Q))^2-(e1:Q):=by rw [Qm q]
     _ = _:=by push_cast;field_simp [r1]
   by_cases h0:q.num^2-e1*(q.den:Z)^2=0
   · rw [h0];exact QM _
   have d7:=f5.resolve_left (by rw [cm];exact Q3 (icnz h0) (pnz 2 (icnz (natCast_ne_zero.mpr q.den_pos.ne'))))
   have pr:vQ 2 (((q.den:Z):Q)^2)=0:=by
    rw [sq,vQ_mul (icnz (natCast_ne_zero.mpr q.den_pos.ne'))
      (icnz (natCast_ne_zero.mpr q.den_pos.ne')),
      vQ_int,vZ,natAbs_natCast,vN_zero nc];simp
   rw [cm,vQ_div (icnz h0) (pnz 2 (icnz (natCast_ne_zero.mpr q.den_pos.ne'))),
     vQ_int,vZ,pr] at d7
   have h8:=(dvd_iff_ord (p:=2) (n:=3) (inaz h0)).mpr (by omega)
   exact indm (by simpa using h8)
  have ue:∀ z:Z,¬ (2:Z)∣z→(8:Z)∣z^2-1:=fun z hz=>by
   have:z % 8=1∨z % 8=3∨z % 8=5∨z % 8=7:=by omega
   rcases this with h | h | h | h <;> exact Z7 (by rw [sq,Int.sub_emod,Int.mul_emod,h];norm_num)
  have ha8:(8:Z)∣q.num^2-1:=ue q.num (λ h↦ nb (indp h))
  have hb8:(8:Z)∣(q.den:Z)^2-1:=ue (q.den:Z) (λ h↦ nc (natCast_dvd_natCast.mp h))
  apply q8
  have b3:e1-1=(q.num^2-1)-(q.num^2-e1*(q.den:Z)^2)-e1*((q.den:Z)^2-1):=by ring
  rw [b3];exact QV (QV ha8 jr) (dvd_mul_r hb8 e1)
 let rFun:(RatPoint e1 e2)→ZMod 2:=fun P =>
  match P with | 0=>0 | .some x _ _=>if j (x-(e1:Q))=0 then 0 else 1
 have j6:∀ P,rFun (-P)=rFun P:=fun P=>by
  cases P with | zero=>rw [show Point.zero=0 from rfl,neg_zero] | some x y hP=>rw [Point.neg_some]
 have j1 : SortedChords j rFun := by
  intro x1 y1 x2 y2 x3 y3 ℓ μ i9 i1 k6 f4 f2 t9 r3 f9 d5 nj jl
  have h1M:=r4 i9;have h2M:=r4 i1;have h3M:=r4 k6
  have av:=L22 a4 a5 a3 b8 rf i9 i1 k6 f4 f2 t9 r3 f9 d5 nj jl
  dsimp only at av;rw [show L178 e1 e2=j from rfl] at av
  dsimp only [rFun]
  rcases av with ⟨h1,h2,h3⟩ | ⟨h1,cc,ag,_⟩ | ⟨j2,h3lt,_⟩ | ⟨j2,h3lt,_⟩ | ⟨j2,bl,_⟩
  · rw [Qe h1,Qe h2,Qe h3];decide
  · rw [Qe h1,Qa (by omega),Qa (by omega)];decide
  · omega
  · omega
  · omega
 let rHom:(RatPoint e1 e2) →+ ZMod 2 :=
  {
   toFun:=rFun
   map_zero':=rfl
   map_add':=chordMapAdd b4 c8 b7 rFun j rfl (λ P ↦ by rw [j6, XT]) j1 }
 refine ⟨2*M,2,by omega,by omega,by omega,by omega,by omega,by omega,λ P hP ↦
  L82 (p:=2) (δ:=2*M) rHom (λ x y hQ↦ ?_) P hP⟩
 have m6:=L28 a4 a5 a3 b8 k8 rf hQ
 set j0:=if x=(e1:Q) then M else min M (vQ 2 (x-(e1:Q))-2).toNat
 have kn:j (x-(e1:Q))=j0:=by
  dsimp [j,L178,j0];by_cases h:x=(e1:Q)
  · rw [Qe h,Qe (Qq.mpr h)]
  · rw [Qa h,Qa (snz h)]
 have h0M:=r4 hQ;rw [kn] at h0M
 have bh:L149 (((rHom (.some x y hQ)).val:R)/((2:ℕ):R)) =
   L149 ((j0:R)/(2*(M:R))):=by
  change L149 (((rFun (.some x y hQ)).val:R)/((2:ℕ):R))=_
  dsimp only [rFun];rw [kn]
  rcases h0M with h0 | hM'
  · rw [Qe h0,h0];simp
  rw [Qa (by omega),hM']
  have il:(M:R)≠0:=ncnz (by omega)
  have h1:((1:ZMod 2).val:R)/((2:ℕ):R)=(M:R)/(2*(M:R)):=by
   rw [show (1:ZMod 2).val=1 by decide];push_cast;field_simp [il]
  rw [h1]
 rw [bh];rw [cast_mul,cast_ofNat];exact m6
lemma L40 {e1 e2:Z} {p:ℕ} [Fact p.Prime]
  (h1:e1≠0) (a5:e2≠0) (a3:e1≠e2)
  (q7:∀ q:ℕ,q.Prime→¬ ((q:Z)^2∣e1∧(q:Z)^2∣e2))
  (hpD:p∣(L163 e1 e2).natAbs) :
  ∃ δ c:ℕ,1 ≤ c∧(δ=0→c=1)∧(0 < δ→c ≤ δ) ∧
   δ ≤ vN p (L163 e1 e2).natAbs ∧
   (p≠2→δ=vN p (L163 e1 e2).natAbs∧0 < δ) ∧
   (δ=0→∃ q∈(L163 e1 e2).natAbs.primeFactors,q≠2) ∧
   ∀ {N:ℕ} (P:Fin N→(RatPoint e1 e2)),Injective P →
    ((N:R)^2/(12*(c:R)^2)-(N:R)/12)*(δ:R)*log (p:R) ≤
     ∑ i:Fin N,∑ j∈univ.filter (·≠i),lamP e1 e2 p (P i-P j):=by
 have hp:p.Prime:=Fact.out
 obtain ⟨e₁',e₂',φ,i6,i4,el,vg,w2,gt,h37,dk,h36,b37⟩ :=
  L55 (p:=p) h1 a5 a3 q7
 have s3:(L163 e₁' e₂').natAbs≠0:=by
  rw [natAbs_ne_zero];dsimp [L163]
  exact mnz (mnz (mnz (by norm_num) (pnz 2 i6)) (pnz 2 i4))
   (pnz 2 (snz el))
 have vy:∀ {N:ℕ} (P:Fin N→(RatPoint e1 e2)),
   ∑ i:Fin N,∑ j∈univ.filter (·≠i),lamP e₁' e₂' p (φ (P i) - φ (P j)) =
   ∑ i:Fin N,∑ j∈univ.filter (·≠i),lamP e1 e2 p (P i-P j):=fun P =>
  Qc rfl λ i _↦ Qc rfl λ j _↦ by rw [← map_sub,gt]
 have h33:1 ≤ vN p (L163 e₁' e₂').natAbs :=
  ord_pos_of_dvd s3 (w2.symm ▸ hpD)
 by_cases b8:vN p e₁'.natAbs=1
 ·
  have k8:vN p e₂'.natAbs=1:=by omega
  have ew:1 ≤ vN p (e₁'-e₂').natAbs:=by omega
  have h34:2 ≤ vN p (L163 e₁' e₂').natAbs:=by
   have g6:=inaz i6;have r6:=inaz i4
   have o1:=inaz (snz el)
   have hD:(L163 e₁' e₂').natAbs=16*e₁'.natAbs^2*e₂'.natAbs^2*(e₁'-e₂').natAbs^2:=by
    dsimp [L163];simp only [natAbs_mul,natAbs_pow];norm_num
   rw [hD,vN_mul (mnz (mnz (by norm_num) (pnz 2 g6)) (pnz 2 r6)) (pnz 2 o1),
     vN_mul (mnz (by norm_num) (pnz 2 g6)) (pnz 2 r6),
     vN_mul (by norm_num) (pnz 2 g6),
     sq,vN_mul g6 g6,b8];omega
  refine ⟨vN p (L163 e1 e2).natAbs,2,by omega,by rw [← w2];omega,
   by rw [← w2];omega,le_rfl,λ _↦ ⟨rfl,by rw [← w2];omega⟩,
   λ h0↦ by rw [← w2] at h0;omega,λ {N} P hP↦ ?_⟩
  rw [← vy P,← w2]
  have v9:=L76 i6 i4 el b8 k8 ew (λ h2↦ b37 h2 (h2 ▸ b8)) (λ i↦ φ (P i)) (vg.comp hP)
  have h48:(12*((2:ℕ):R)^2:R)=48:=by norm_num
  rwa [h48]
 have a43:vN p e₁'.natAbs=0:=by omega
 have a42:vN p e₂'.natAbs=0:=by omega
 by_cases n8:p=2
 ·
  subst n8
  have jg:¬ (2:Z)∣e₁':=fun hd=>by have:=(L16 (n:=1) i6).mp (by simpa using hd);omega
  have d22:¬ (2:Z)∣e₂':=fun hd=>by have:=(L16 (n:=1) i4).mp (by simpa using hd);omega
  have f29:(2:Z)∣e₁'-e₂':=by omega
  have m3:1 ≤ vN 2 (e₁'-e₂').natAbs:=(L16 (n:=1) (snz el)).mp (by simpa using f29)
  obtain ⟨δ,c,uv,hδ0,vi,f95,j03,d27,d6⟩:=L83 i6 i4 el a43 a42 m3
  refine ⟨δ,c,uv,hδ0,vi,w2 ▸ f95,λ h↦ (h rfl).elim,λ hδz↦ ?_,λ P hP↦ ?_⟩
  ·
   have oe:2 ≤ vN 2 (e₁'-e₂').natAbs:=by
    by_contra e80;push Not at e80
    have:=d27 (by omega);omega
   have j15:(4:Z)∣e₁'-e₂':=by
    simpa using (L16 (n:=2) (snz el)).mpr oe
   have f45:3 ≤ e₁'.natAbs*e₂'.natAbs:=by
    by_contra d4;push Not at d4
    have j45:e₁'.natAbs ≤ 2:=by nlinarith [natAbs_pos.mpr i4]
    have j43:e₂'.natAbs ≤ 2:=by nlinarith [natAbs_pos.mpr i6]
    have h28:e₁'=1∨e₁'=-1:=by omega
    have xw:e₂'=1∨e₂'=-1:=by omega
    rcases h28 with rfl | rfl <;> rcases xw with rfl | rfl <;> omega
   have za:¬ 2∣e₁'.natAbs*e₂'.natAbs:=fun hd =>
    (prime_two.dvd_mul.mp hd).elim (λ h↦ jg (indm h)) (λ h↦ d22 (indm h))
   obtain ⟨q,hqp,hqd⟩:=Nat.exists_prime_and_dvd (by omega:e₁'.natAbs*e₂'.natAbs≠1)
   refine ⟨q,mem_primeFactors.mpr ⟨hqp,?_,w2 ▸ s3⟩,λ y8↦ za (y8 ▸ hqd)⟩
   rw [← w2]
   have hD:(L163 e₁' e₂').natAbs=(e₁'.natAbs*e₂'.natAbs)*(16*e₁'.natAbs*e₂'.natAbs*(e₁'-e₂').natAbs^2):=by
    dsimp [L163];simp only [natAbs_mul,natAbs_pow];ring
   rw [hD];exact dvd_mul_l hqd _
  · rw [← vy P];exact d6 (λ i↦ φ (P i)) (vg.comp hP)
 have yl:vN p (L163 e₁' e₂').natAbs=2*vN p (e₁'-e₂').natAbs:=by
  have hD:(L163 e₁' e₂').natAbs=16*e₁'.natAbs^2*e₂'.natAbs^2*(e₁'-e₂').natAbs^2:=by
   dsimp [L163];simp only [natAbs_mul,natAbs_pow];norm_num
  have g6:=inaz i6;have r6:=inaz i4
  have o1:=inaz (snz el)
  have iy:vN p 16=0:=vN_zero (λ hd ↦
   n8 ((QQ hp prime_two).mp (hp.dvd_of_dvd_pow (show p∣2^4 by simpa using hd))))
  rw [hD,vN_mul (mnz (mnz (by norm_num) (pnz 2 g6)) (pnz 2 r6)) (pnz 2 o1),
    vN_mul (mnz (by norm_num) (pnz 2 g6)) (pnz 2 r6),
    vN_mul (by norm_num) (pnz 2 g6),iy,
    sq,vN_mul g6 g6,sq,vN_mul r6 r6,sq,vN_mul o1 o1,a43,a42];omega
 have m3:1 ≤ vN p (e₁'-e₂').natAbs:=by omega
 obtain ⟨c,uv,d63,d6⟩:=L75 n8 i6 i4 el a43 a42 m3
 refine ⟨2*vN p (e₁'-e₂').natAbs,c,uv,by omega,λ _↦ d63,by rw [← w2,yl],
  λ _↦ ⟨by rw [← w2,yl],by omega⟩,by omega,λ P hP↦ ?_⟩
 rw [← vy P];exact d6 (λ i↦ φ (P i)) (vg.comp hP)
lemma L159 {e1 e2:Z} (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  (P:(RatPoint e1 e2)) (n:ℕ) :
  canH (n•P)=(n:R)^2*canH P:=by
 induction n using Nat.strong_induction_on with
 | _ n ih =>
  match n with
  | 0=>simp [L162 h1 h2 a3]
  | 1=>simp
  | k+2 =>
   have my:=L73 h1 h2 a3 ((k+1)•P) P
   have v9:(k+1)•P+P=(k+2)•P:=by rw [← Wm]
   have i8:(k+1)•P-P=k•P:=by rw [Wm,add_sub_cancel_right]
   rw [v9,i8,ih (k+1) (by omega),ih k (by omega)] at my
   push_cast at my ⊢;linarith
theorem L48 {e1 e2:Z}
  (a4:e1≠0) (a5:e2≠0) (a3:e1≠e2)
  (q7:∀ q:ℕ,q.Prime→¬ ((q:Z)^2∣e1∧(q:Z)^2∣e2)) :
  let S_bad:=(L163 e1 e2).natAbs.primeFactors
  let D_log:=log ((L163 e1 e2).natAbs:R)
  let N_log:=∑ p∈S_bad,log (p:R)
  let σ:=max (1:R) (D_log/N_log)
  0 < D_log∧0 < N_log ∧
  ∀ (S:Finset (RatPoint e1 e2)),
   (∀ P∈S,canH P ≤ D_log/(600*σ^2))→(S.card:R) ≤ 252*σ^2:=by
 classical
 intro S_bad D_log N_log σ
 have s3:(L163 e1 e2).natAbs≠0:=by
  rw [natAbs_ne_zero];dsimp [L163]
  exact mnz (mnz (mnz (by norm_num) (pnz 2 a4)) (pnz 2 a5))
   (pnz 2 (snz a3))
 have vf:16 ≤ (L163 e1 e2).natAbs:=by
  have hD:(L163 e1 e2).natAbs=16*(e1.natAbs^2*e2.natAbs^2*(e1-e2).natAbs^2):=by
   dsimp [L163];simp only [natAbs_mul,natAbs_pow];ring
  have b6:1 ≤ e1.natAbs^2*e2.natAbs^2*(e1-e2).natAbs^2 :=
   Qk                 (mnz (mnz (pnz 2 (inaz a4))
    (pnz 2 (inaz a5))) (pnz 2 (inaz (snz a3))))
  rw [hD];nlinarith
 have mh:2∈S_bad:=mem_primeFactors.mpr ⟨prime_two,by
  have hD:(L163 e1 e2).natAbs=2*(8*e1.natAbs^2*e2.natAbs^2*(e1-e2).natAbs^2):=by
   dsimp [L163];simp only [natAbs_mul,natAbs_pow];ring
  rw [hD];exact ZG _ _,s3⟩
 have z4:0 < D_log:=X9 (by exact_mod_cast (by omega:1 < (L163 e1 e2).natAbs))
 have sk:0 < N_log:=Qi (X9 (by norm_num:(1:R) < 2))
  (Wy (f:=fun p:ℕ=>log (p:R))
   (λ p hp↦ Qr (by exact_mod_cast (pmn hp).one_lt.le)) mh)
 have pg:(1:R) ≤ σ:=maxLeft
 have i7:0 < σ:=by linarith
 refine ⟨z4,sk,λ S hS↦ ?_⟩
 have no:∀ p∈S_bad,∃ δ c:ℕ,1 ≤ c∧(δ=0→c=1)∧(0 < δ→c ≤ δ) ∧
   δ ≤ vN p (L163 e1 e2).natAbs ∧
   (p≠2→δ=vN p (L163 e1 e2).natAbs∧0 < δ) ∧
   (δ=0→∃ q∈S_bad,q≠2) ∧
   ∀ {N:ℕ} (P:Fin N→(RatPoint e1 e2)),Injective P →
    ((N:R)^2/(12*(c:R)^2)-(N:R)/12)*(δ:R)*log (p:R) ≤
     ∑ i:Fin N,∑ j∈univ.filter (·≠i),lamP e1 e2 p (P i-P j):=fun p hp=>by
  have:Fact p.Prime:=⟨pmn hp⟩
  exact L40 a4 a5 a3 q7 (Nat.dvd_of_mem_primeFactors hp)
 let δ:ℕ→ℕ:=fun p=>if hp:p∈S_bad then (no p hp).choose else 0
 let c:ℕ→ℕ:=fun p=>if hp:p∈S_bad then (no p hp).choose_spec.choose else 1
 have bn:∀ p∈S_bad,1 ≤ c p∧(δ p=0→c p=1)∧(0 < δ p→c p ≤ δ p) ∧
   δ p ≤ vN p (L163 e1 e2).natAbs ∧
   (p≠2→δ p=vN p (L163 e1 e2).natAbs∧0 < δ p) ∧
   (δ p=0→∃ q∈S_bad,q≠2) ∧
   ∀ {N:ℕ} (P:Fin N→(RatPoint e1 e2)),Injective P →
    ((N:R)^2/(12*(c p:R)^2)-(N:R)/12)*(δ p:R)*log (p:R) ≤
     ∑ i:Fin N,∑ j∈univ.filter (·≠i),lamP e1 e2 p (P i-P j):=fun p hp=>by
  dsimp only [δ,c];rw [Zf hp,Zf hp];exact (no p hp).choose_spec.choose_spec
 have e16:∑ p∈S_bad,(vN p (L163 e1 e2).natAbs:R)*log (p:R)=D_log:=by
  have jp:=QO s3
  have p8:((L163 e1 e2).natAbs:R)=∏ p∈S_bad,((p:R)^vN p (L163 e1 e2).natAbs):=by
   have h1:(L163 e1 e2).natAbs=∏ p∈S_bad,p^vN p (L163 e1 e2).natAbs:=by
    conv_lhs=>rw [← jp]
    rw [Finsupp.prod];apply XJ (by ext p;simp [S_bad,XQ])
    intro p hp;rw [ZF _ (pmn hp)]
   exact_mod_cast h1
  dsimp [D_log];rw [p8,log_prod (λ p hp↦ pnz _ (ncnz (pmn hp).ne_zero))]
  apply Qc rfl;intro p _;rw [log_pow]
 set S_pos:=S_bad.filter (λ p↦ 0 < δ p)
 have c51:N_log/2     ≤ ∑ p∈S_pos,log (p:R):=by
  by_cases cc:0 < δ 2
  ·
   have hEq:S_pos=S_bad:=by
    ext p;simp only [S_pos,mem_filter,and_iff_left_iff_imp];intro hp
    by_cases h2:p=2
    · exact h2 ▸ cc
    · exact ((bn p hp).2.2.2.2.1 h2).2
   rw [hEq];linarith
  have hδ2:δ 2=0:=by omega
  obtain ⟨q,hqS,y8⟩:=(bn 2 mh).2.2.2.2.2.1 hδ2
  have e55:q∈S_pos:=Qd.mpr ⟨hqS,((bn q hqS).2.2.2.2.1 y8).2⟩
  have i02:3 ≤ q:=by have:=(pmn hqS).two_le;omega
  have g48:log 2 ≤ ∑ p∈S_pos,log (p:R) :=
   Qw       (Qv         (by norm_num) (by exact_mod_cast (by omega:2 ≤ q)))
    (Wy (λ p hp↦ Qr (by exact_mod_cast (pmn (Qd.mp hp).1).one_lt.le)) e55)
  have i8:S_bad⊆insert 2 S_pos:=fun p hp=>by
   by_cases h2:p=2
   · exact Wl.mpr (Or.inl h2)
   · exact Wl.mpr (Or.inr (Qd.mpr ⟨hp,((bn p hp).2.2.2.2.1 h2).2⟩))
  have j12:N_log ≤ log 2+∑ p∈S_pos,log (p:R):=by
   calc
    N_log ≤ ∑ p∈insert 2 S_pos,log (p:R) :=
      QZ                             i8 (λ   p hp _↦ by
       rcases Wl.mp hp with rfl | fg
       · exact Qr (by norm_num)
       · exact Qr (by exact_mod_cast (pmn (Qd.mp fg).1).one_lt.le))
    _ = log 2+∑ p∈S_pos,log (p:R):=by
      rw [XI (a:=2) (s:=S_pos) (λ h↦ cc (Qd.mp h).2)];norm_num
  linarith
 set W:R:=∑ p∈S_pos,((δ p:R)/(c p:R)^2)*log (p:R)
 have ph:∑ p∈S_pos,(δ p:R)*log (p:R) ≤ D_log:=by
  rw [← e16]
  calc
   ∑ p∈S_pos,(δ p:R)*log (p:R)
    ≤ ∑ p∈S_pos,(vN p (L163 e1 e2).natAbs:R)*log (p:R) :=
     Qs         λ   p hp↦ mlr (by exact_mod_cast (bn p (Qd.mp         hp).1).2.2.2.1)
      (Qr (by exact_mod_cast (pmn (Qd.mp hp).1).one_lt.le))
   _ ≤ _:=QZ (Xg _ _) λ p hp _ ↦
     Q6 (Qj _) (Qr (by exact_mod_cast (pmn hp).one_lt.le))
 have f04:D_log/(4*σ^2) ≤ W:=by
  have hCS:=Finset.sum_mul_sq_le_sq_mul_sq S_pos
   (λ p↦ Real.sqrt ((δ p:R)*log (p:R)))
   (λ p↦ Real.sqrt (log (p:R)/(δ p:R)))
  have fp:∑ p∈S_pos,Real.sqrt ((δ p:R)*log (p:R))*Real.sqrt (log (p:R)/(δ p:R)) =
    ∑ p∈S_pos,log (p:R):=by
   apply Qc rfl;intro p hp
   have hδp:(0:R) < (δ p:R):=Zm.mpr (Qd.mp hp).2
   have ui:0 ≤ log (p:R):=Qr (by exact_mod_cast (pmn (Qd.mp hp).1).one_lt.le)
   rw [← Real.sqrt_mul (by positivity),show (δ p:R)*log (p:R)*(log (p:R)/(δ p:R))=log (p:R)^2 by field_simp [hδp.ne'],
     sqrt_sq ui]
  have e52:∑ p∈S_pos,Real.sqrt ((δ p:R)*log (p:R))^2=∑ p∈S_pos,(δ p:R)*log (p:R) :=
   Qc        rfl λ   p hp↦ X7      (Q6         (Qj              _)
    (Qr (by exact_mod_cast (pmn (Qd.mp hp).1).one_lt.le)))
  have e51:∑ p∈S_pos,Real.sqrt (log (p:R)/(δ p:R))^2 ≤ W:=by
   apply Qs;intro p hp
   have fe:=(Qd.mp hp).1
   have tr:0 < δ p:=(Qd.mp hp).2
   have ui:0 ≤ log (p:R):=Qr (by exact_mod_cast (pmn fe).one_lt.le)
   rw [X7 (Z3 ui (Qj _))]
   have d63:(c p:R) ≤ (δ p:R):=by exact_mod_cast (bn p fe).2.2.1 tr
   have b55:(0:R) < (c p:R):=Zm.mpr (bn p fe).1
   have vi:(0:R) < (δ p:R):=Zm.mpr tr
   have jm:1/(δ p:R) ≤ (δ p:R)/(c p:R)^2:=by
    rw [div_le_div_iff₀ vi (QU b55)];nlinarith
   calc
    log (p:R)/(δ p:R)=(1/(δ p:R))*log (p:R):=by ring
    _ ≤ ((δ p:R)/(c p:R)^2)*log (p:R):=mlr jm ui
  rw [fp,e52] at hCS
  have j10:0 ≤ W:=Xx λ p hp↦ Q6 (Z3 (Qj _) (Q4 _))
   (Qr (by exact_mod_cast (pmn (Qd.mp hp).1).one_lt.le))
  have hN2:(N_log/2)^2 ≤ D_log*W:=calc
   (N_log/2)^2 ≤ (∑ p∈S_pos,log (p:R))^2:=pow_le_pow_left₀ (by positivity) c51 2
   _ ≤ (∑ p∈S_pos,(δ p:R)*log (p:R))*(∑ p∈S_pos,Real.sqrt (log (p:R)/(δ p:R))^2):=hCS
   _ ≤ D_log*W:=Qt ph e51 (Xx λ _ _↦ Q4 _) z4.le
  have hDN:D_log/σ ≤ N_log:=by
   rw [div_le_iff₀ i7]
   have e6:D_log/N_log ≤ σ:=maxRight
   rwa [div_le_iff₀ sk,QX] at e6
  have g96:(D_log/(2*σ))^2 ≤ D_log*W :=
   Qw (pow_le_pow_left₀ (by positivity) (by rw [show D_log/(2*σ)=(D_log/σ)/2 by ring];linarith) 2) hN2
  rw [div_le_iff₀ (by positivity:(0:R) < 4*σ^2)]
  have h1:D_log^2/(4*σ^2) ≤ D_log*W:=by convert g96 using 1;ring
  have h2:D_log^2 ≤ D_log*W*(4*σ^2):=(div_le_iff₀ (by positivity:(0:R) < 4*σ^2)).mp h1
  nlinarith
 by_contra o0;push Not at o0
 obtain ⟨b,hb⟩:=L8 a4 a5 a3
 have oa:∑ k:Fin 42,(S.filter (λ P↦ b P=k)).card=S.card:=by
  rw [← Finset.card_biUnion (λ i _ j _ af↦ Finset.disjoint_filter.mpr λ _ _ h1 h2↦ af (h1.symm.trans h2))]
  congr 1;ext P;simp
 have e89:∃ k:Fin 42,6*σ^2 < ((S.filter (λ P↦ b P=k)).card:R):=by
  by_contra rx;push Not at rx
  have e6:(S.card:R) ≤ ∑ _k:Fin 42,(6*σ^2):=by
   rw [← oa,Nat.cast_sum];exact Qs λ k _↦ rx k
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e6
  push_cast at e6;linarith
 obtain ⟨k0,ae⟩:=e89
 set T:=S.filter (λ P↦ b P=k0)
 set N:=T.card
 let e:Fin N≃T:=(Fintype.equivFinOfCardEq (card_coe T)).symm
 let P:Fin N→(RatPoint e1 e2):=fun i=>(e i).1
 have b68:Injective P:=fun i j h=>e.injective (Subtype.ext h)
 have hPT:∀ i,P i∈T:=fun i=>(e i).2
 have d81:∑ i:Fin N,∑ j∈univ.filter (·≠i),canH (P i-P j) ≤
   (N:R)^2*(D_log/(150*σ^2)):=by
  have ov:∀ i j:Fin N,canH (P i-P j) ≤ D_log/(150*σ^2):=fun i j=>by
   have my:=L73 a4 a5 a3 (P i) (P j)
   have fk:=L138 a4 a5 a3 (P i+P j)
   have hi:=hS (P i) (Qd.mp (hPT i)).1
   have hj:=hS (P j) (Qd.mp (hPT j)).1
   have j46:2*(D_log/(600*σ^2))+2*(D_log/(600*σ^2))=D_log/(150*σ^2):=by ring
   linarith
  calc
   ∑ i:Fin N,∑ j∈univ.filter (·≠i),canH (P i-P j)
    ≤ ∑ i:Fin N,∑ j∈univ.filter (·≠i),(D_log/(150*σ^2)) :=
     Qs λ i _↦ Qs λ j _↦ ov i j
   _ ≤ ∑ _i:Fin N,∑ _j:Fin N,(D_log/(150*σ^2)) :=
     Qs λ i _↦ QZ (Xg _ _) (λ _ _ _↦ by positivity)
   _ = (N:R)^2*(D_log/(150*σ^2)):=by
     simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring
 have d97:((N:R)^2/(48*σ^2)-(N:R)/12)*D_log ≤
   ∑ i:Fin N,∑ j∈univ.filter (·≠i),canH (P i-P j):=by
  have ez:∑ p∈S_bad,∑ i:Fin N,∑ j∈univ.filter (·≠i),lamP e1 e2 p (P i-P j) ≤
    ∑ i:Fin N,∑ j∈univ.filter (·≠i),canH (P i-P j):=by
   rw [Xs]
   refine Qs λ i _↦ ?_
   rw [Xs]
   refine Qs λ j hj↦ ?_
   have a8:P i≠P j:=fun h=>(Qd.mp hj).2 (b68 h).symm
   have hbi:b (P i)=b (P j):=by rw [(Qd.mp (hPT i)).2,(Qd.mp (hPT j)).2]
   have j31:=hb (P i) (P j) a8 hbi
   have j22:=L12 a4 a5 a3 (P i-P j)
   linarith
  have ey:∑ p∈S_bad,((N:R)^2/(12*(c p:R)^2)-(N:R)/12)*(δ p:R)*log (p:R) ≤
    ∑ p∈S_bad,∑ i:Fin N,∑ j∈univ.filter (·≠i),lamP e1 e2 p (P i-P j) :=
   Qs λ p hp↦ (bn p hp).2.2.2.2.2.2 P b68
  have qg:∑ p∈S_bad,((N:R)^2/(12*(c p:R)^2)-(N:R)/12)*(δ p:R)*log (p:R) =
    ((N:R)^2/12)*W-((N:R)/12)*∑ p∈S_pos,(δ p:R)*log (p:R):=by
   have kr:∑ p∈S_bad,((N:R)^2/(12*(c p:R)^2)-(N:R)/12)*(δ p:R)*log (p:R) =
     ∑ p∈S_pos,((N:R)^2/(12*(c p:R)^2)-(N:R)/12)*(δ p:R)*log (p:R):=by
    symm;apply Wk (Xg _ _)
    intro p hp p5;simp only [mem_filter,not_and,not_lt,Nat.le_zero] at p5
    rw [p5 hp];simp
   rw [kr,mul_sum,mul_sum,← sum_sub_distrib]
   apply Qc rfl;intro p _;ring
  have g95:(0:R) ≤ (N:R):=Qj N
  have qf:((N:R)^2/(48*σ^2)-(N:R)/12)*D_log ≤
    ((N:R)^2/12)*W-((N:R)/12)*∑ p∈S_pos,(δ p:R)*log (p:R):=by
   have h1:(N:R)^2/(48*σ^2)*D_log ≤ ((N:R)^2/12)*W:=by
    have g9:=mll f04 (Z3 (Q4 (N:R)) (by norm_num:(0:R) ≤ 12))
    have fp:((N:R)^2/12)*(D_log/(4*σ^2))=(N:R)^2/(48*σ^2)*D_log:=by ring
    rwa [fp] at g9
   have h2:((N:R)/12)*∑ p∈S_pos,(δ p:R)*log (p:R) ≤ ((N:R)/12)*D_log :=
    mll ph (Z3 g95 (by norm_num:(0:R) ≤ 12))
   rw [sub_mul]
   exact sub_le_sub h1 h2
  exact qf.trans (by rw [← qg];exact ey.trans ez)
 have b56:((N:R)^2/(48*σ^2)-(N:R)/12)*D_log ≤ (N:R)^2*(D_log/(150*σ^2)) :=
  d97.trans d81
 have r9:(N:R)^2/(48*σ^2)-(N:R)/12 ≤ (N:R)^2/(150*σ^2):=by
  have hr:(N:R)^2*(D_log/(150*σ^2))=(N:R)^2/(150*σ^2)*D_log:=by ring
  rw [hr] at b56
  exact ZB b56 z4
 have oz:(0:R) < (N:R):=by linarith [QU i7]
 have g9:(N:R)^2*(17/1200) ≤ (N:R)*(σ^2/12):=by
  have h1:=mlr r9 (QU i7).le
  have hσ2:σ^2≠0:=(QU i7).ne'
  have fp:((N:R)^2/(48*σ^2)-(N:R)/12)*σ^2=(N:R)^2/48-(N:R)*σ^2/12:=by
   field_simp [hσ2]
  have a50:(N:R)^2/(150*σ^2)*σ^2=(N:R)^2/150:=by field_simp [hσ2]
  rw [fp,a50] at h1;linarith
 nlinarith
lemma L118 {e1 e2:Z}
  (a4:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  (q7:∀ q:ℕ,q.Prime→¬ ((q:Z)^2∣e1∧(q:Z)^2∣e2))
  {P:(RatPoint e1 e2)} (hP:0 < canH P) :
  let S_bad:=(L163 e1 e2).natAbs.primeFactors
  let D_log:=log ((L163 e1 e2).natAbs:R)
  let N_log:=∑ p∈S_bad,log (p:R)
  let σ:=max (1:R) (D_log/N_log)
  D_log/(40000000*σ^6) ≤ canH P:=by
 classical
 intro S_bad D_log N_log σ
 obtain ⟨z4,_,a57⟩:=L48 a4 h2 a3 q7
 have pg:(1:R) ≤ σ:=maxLeft
 have i7:0 < σ:=by linarith
 by_contra d4;push Not at d4
 set K:ℕ:=Nat.floor (252*σ^2)+1
 have j14:252*σ^2 < (K:R):=by dsimp [K];push_cast;exact Zw _
 have f12:(K:R) ≤ 253*σ^2:=by
  have hfl:(Nat.floor (252*σ^2):R) ≤ 252*σ^2:=Xq (by positivity)
  have h1:(1:R) ≤ σ^2:=by nlinarith
  dsimp [K];push_cast;linarith
 set S:=(Finset.range K).image (λ k↦ (k+1)•P)
 have v7:S.card=K:=by
  rw [card_image_of_injOn]
  · exact card_range K
  intro a _ b _ e5
  have h:=congrArg canH e5
  rw [L159 a4 h2 a3,L159 a4 h2 a3] at h
  have f5:((a+1:ℕ):R)^2=((b+1:ℕ):R)^2:=mul_right_cancel₀ hP.ne' h
  have d20:(0:R) ≤ ((a+1:ℕ):R):=Qj _
  have a62:(0:R) ≤ ((b+1:ℕ):R):=Qj _
  have b3:((a+1:ℕ):R)=((b+1:ℕ):R):=by nlinarith
  have:a+1=b+1:=by exact_mod_cast b3
  omega
 have v8:∀ Q∈S,canH Q ≤ D_log/(600*σ^2):=by
  intro Q hQ;obtain ⟨k,hk,rfl⟩:=QC.mp hQ
  rw [L159 a4 h2 a3]
  have wl:((k+1:ℕ):R) ≤ (K:R):=by exact_mod_cast ZN.mp hk
  have d01:((k+1:ℕ):R)^2 ≤ (253*σ^2)^2 :=
   pow_le_pow_left₀ (Qj _) (wl.trans f12) 2
  have g9:=Qt d01 d4.le hP.le (by positivity)
  have na:(253*σ^2)^2*(D_log/(40000000*σ^6)) ≤ D_log/(600*σ^2):=by
   have hσ6:(0:R) < σ^6:=Q0 i7 6
   have hσ2:(0:R) < σ^2:=QU i7
   have fp:(253*σ^2)^2*(D_log/(40000000*σ^6))=(64009/40000000:R)*(D_log/σ^2):=by
    field_simp [i7.ne'];ring
   have a50:D_log/(600*σ^2)=(1/600:R)*(D_log/σ^2):=by ring
   rw [fp,a50];apply mlr (by norm_num) (Z3 z4.le hσ2.le)
  exact g9.trans na
 have e6:=a57 S v8
 rw [v7] at e6;linarith
lemma L85 {e1 e2:Z}
  (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  (q7:∀ q:ℕ,q.Prime→¬ ((q:Z)^2∣e1∧(q:Z)^2∣e2))
  (S:Finset (RatPoint e1 e2)) (hS:∀ P∈S,canH P=0) :
  let S_bad:=(L163 e1 e2).natAbs.primeFactors
  let D_log:=log ((L163 e1 e2).natAbs:R)
  let N_log:=∑ p∈S_bad,log (p:R)
  let σ:=max (1:R) (D_log/N_log)
  (S.card:R) ≤ 252*σ^2:=by
 intro S_bad D_log N_log σ
 obtain ⟨z4,_,a57⟩:=L48 h1 h2 a3 q7
 exact a57 S λ P hP↦ by rw [hS P hP];positivity
noncomputable def L176 {e1 e2:Z} (P Q:(RatPoint e1 e2)):R :=
 (canH (P+Q)-canH P-canH Q)/2
lemma L140 {e1 e2:Z} (P Q:(RatPoint e1 e2)) :
  L176 P Q=L176 Q P:=by
 dsimp [L176];rw [add_comm];ring
lemma L144 {e1 e2:Z} (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  (P:(RatPoint e1 e2)):L176 P P=canH P:=by
 dsimp [L176];rw [L147 h1 h2 a3];ring
lemma L100 {e1 e2:Z} (a4:e1≠0) (a5:e2≠0) (a3:e1≠e2)
  (P Q R:(RatPoint e1 e2)) :
  L176 (P+Q) R=L176 P R+L176 Q R:=by
 have h1:=L73 a4 a5 a3 (P+R) Q
 have h2:=L73 a4 a5 a3 (Q+R) P
 have h3:=L73 a4 a5 a3 (P-Q) R
 have h4:=L73 a4 a5 a3 P Q
 have ga:(P+R)+Q=P+Q+R:=by abel
 have ok:(P+R)-Q=P-Q+R:=by abel
 have ha3:(Q+R)+P=P+Q+R:=by abel
 have ha4:(Q+R)-P=-(P-Q-R):=by abel
 rw [ga,ok] at h1
 rw [ha3,ha4,L167 a4 a5 a3] at h2
 dsimp [L176];linarith
lemma L88 {e1 e2:Z} (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  (Q:(RatPoint e1 e2)):L176 0 Q=0:=by
 dsimp [L176];rw [zero_add,L162 h1 h2 a3];ring
lemma L97 {e1 e2:Z} (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  (P Q:(RatPoint e1 e2)):L176 (-P) Q=-L176 P Q:=by
 have h:=L100 h1 h2 a3 P (-P) Q
 rw [add_neg_cancel,L88 h1 h2 a3] at h;linarith
lemma L80 {e1 e2:Z} (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  (z:Z) (P Q:(RatPoint e1 e2)):L176 (z•P) Q=(z:R)*L176 P Q:=by
 have fl:∀ n:ℕ,L176 (n•P) Q=(n:R)*L176 P Q:=fun n=>by
  induction n with
  | zero=>rw [zero_nsmul,L88 h1 h2 a3];simp
  | succ k ih=>rw [Wm,L100 h1 h2 a3,ih];push_cast;ring
 cases z with
 | ofNat n=>simpa using fl n
 | negSucc n =>
  rw [negSucc_zsmul,L97 h1 h2 a3,fl (n+1)]
  push_cast;ring
lemma L157 {e1 e2:Z} (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  (z:Z) (P:(RatPoint e1 e2)):canH (z•P)=(z:R)^2*canH P:=by
 rw [← L144 h1 h2 a3,L80 h1 h2 a3,L140,
   L80 h1 h2 a3,L144 h1 h2 a3];ring
lemma L98 {e1 e2:Z} {ι:Type*} (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  (s:Finset ι) (f:ι→(RatPoint e1 e2)) (Q:(RatPoint e1 e2)) :
  L176 (∑ i∈s,f i) Q=∑ i∈s,L176 (f i) Q:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp [L88 h1 h2 a3]
 | insert a s ha ih=>rw [XI ha,XI ha,L100 h1 h2 a3,ih]
lemma L116 {e1 e2:Z} {ι:Type*} (h1:e1≠0) (h2:e2≠0) (a3:e1≠e2)
  (s:Finset ι) (c:ι→Z) (v:ι→(RatPoint e1 e2)) :
  canH (∑ i∈s,c i•v i)=∑ i∈s,∑ j∈s,(c i:R)*(c j:R)*L176 (v i) (v j):=by
 rw [← L144 h1 h2 a3,L98 h1 h2 a3]
 apply Qc rfl;intro i _
 rw [L80 h1 h2 a3,L140,L98 h1 h2 a3,mul_sum]
 apply Qc rfl;intro j _
 rw [L80 h1 h2 a3,L140];ring
lemma L133 {e1 e2:Z} (a4:e1≠0) (a5:e2≠0) (a3:e1≠e2)
  (P Q:(RatPoint e1 e2)) :
  L176 P Q^2 ≤ canH P*canH Q:=by
 have vw:∀ a b:Z,0 ≤ (a:R)^2*canH P+2*(a:R)*(b:R)*L176 P Q+(b:R)^2*canH Q:=by
  intro a b
  have fk:=L138 a4 a5 a3 (a•P+b•Q)
  have wr:canH (a•P+b•Q)=(a:R)^2*canH P+2*(a:R)*(b:R)*L176 P Q+(b:R)^2*canH Q:=by
   have hbi:L176 (a•P) (b•Q)=(a:R)*(b:R)*L176 P Q:=by
    rw [L80 a4 a5 a3,L140,L80 a4 a5 a3,L140];ring
   dsimp [L176] at hbi ⊢
   rw [L157 a4 a5 a3,L157 a4 a5 a3] at hbi
   linarith
  linarith
 have b26:∀ t:R,0 ≤ t^2*canH P+2*t*L176 P Q+canH Q:=fun t=>by
  have a51:∀ q:ℚ,0 ≤ (q:R)^2*canH P+2*(q:R)*L176 P Q+canH Q:=fun q=>by
   have h:=vw q.num (q.den:Z)
   have hd:(0:R) < (q.den:R)^2:=QU (Zm.mpr q.den_pos)
   have hq:(q:R)=(q.num:R)/(q.den:R):=by exact_mod_cast (Qm q).symm
   rw [hq]
   have h1:((q.num:R)/(q.den:R))^2*canH P+2*((q.num:R)/(q.den:R))*L176 P Q+canH Q =
     ((q.num:R)^2*canH P+2*(q.num:R)*(q.den:R)*L176 P Q+(q.den:R)^2*canH Q)/(q.den:R)^2:=by
    field_simp [hd.ne']
   rw [h1];exact Z3 (by push_cast at h;linarith) hd.le
  by_contra d4;push Not at d4
  have xc:Continuous (λ s:R↦ s^2*canH P+2*s*L176 P Q+canH Q):=by fun_prop
  obtain ⟨ε,hε,gy⟩:=Metric.continuousAt_iff.mp xc.continuousAt (-(t^2*canH P+2*t*L176 P Q+canH Q)/2) (by linarith)
  obtain ⟨q,kd,y8⟩:=exists_rat_btwn (show t - ε < t+ε by linarith)
  have wv:dist (q:R) t < ε:=by rw [XH,XM];constructor <;> linarith
  have d3:=gy wv
  rw [XH,XM] at d3
  linarith [a51 q]
 by_cases ij:canH P=0
 ·
  rw [ij,zero_mul]
  have h0:L176 P Q=0:=by
   by_contra a8
   have h1:=b26 (-(canH Q+1)/(2*L176 P Q))
   rw [ij,mul_zero,zero_add] at h1
   have h2:2*(-(canH Q+1)/(2*L176 P Q))*L176 P Q=-(canH Q+1):=by field_simp [a8]
   linarith
  rw [h0];norm_num
 have f09:0 < canH P:=QL (L138 a4 a5 a3 P) (Ne.symm ij)
 have h:=b26 (-L176 P Q/canH P)
 have h1:(-L176 P Q/canH P)^2*canH P+2*(-L176 P Q/canH P)*L176 P Q+canH Q =
   (canH P*canH Q-L176 P Q^2)/canH P:=by field_simp [f09.ne'];ring
 rw [h1] at h
 have:=(div_nonneg_iff.mp h).resolve_right (λ hc↦ by linarith)
 linarith
lemma L35 {e1 e2:Z} (a4:e1≠0) (a5:e2≠0) (a3:e1≠e2)
  (R:ℝ) (S:Finset (RatPoint e1 e2)) (hS:∀ P∈S,canH P ≤ R) :
  let M:ℝ:=max 2 (max (e1.natAbs:ℝ) (e2.natAbs:ℝ))
  let H:ℕ:=Nat.ceil (exp (2*(max 0 R+2*log M+3)))
  S.card ≤ 1+2*((2*H+1)*H):=by
 classical
 intro M H
 have b4:(e1:ℚ)≠0:=icnz a4
 have c8:(e2:ℚ)≠0:=icnz a5
 have b7:(e1:ℚ)≠(e2:ℚ):=fun h=>a3 (Qo h)
 let xCoord:(RatPoint e1 e2)→ℚ:=fun P=>match P with | 0=>0 | .some x _ _=>x
 let B:=(Icc (-(H:Z)) (H:Z)) ×ˢ (Icc (1:ℕ) H)
 let S0:=S.erase 0
 have j11:S.card ≤ 1+S0.card:=by
  dsimp [S0]
  by_cases h0:(0:(RatPoint e1 e2))∈S
  · rw [XR h0];have:=card_pos.mpr ⟨0,h0⟩;omega
  · rw [Finset.erase_eq_of_notMem h0];omega
 let enc:(RatPoint e1 e2)→(Z × ℕ) × Bool:=fun P =>
  match P with | 0=>((0,1),true) | .some x y _=>((x.num,x.den),decide (0 ≤ y))
 have g55:Set.InjOn enc S0:=by
  intro P hP Q hQ b3
  have ij:P≠0:=(Xt.mp hP).1
  have hQ0:Q≠0:=(Xt.mp hQ).1
  cases P with
  | zero=>exact (ij rfl).elim
  | some x1 y1 h1 =>
   cases Q with
   | zero=>exact (hQ0 rfl).elim
   | some x2 y2 h2 =>
    simp only [enc,Prod.mk.injEq] at b3
    have hx:x1=x2:=by
     rw [← Qm x1,← Qm x2,b3.1.1,b3.1.2]
    have f2:y1^2=y2^2:=by
     rw [(L39 b4 c8 b7 x1 y1).mp h1,(L39 b4 c8 b7 x2 y2).mp h2,hx]
    have hy:y1=y2:=by
     rcases Zh.mp f2 with h | h
     · exact h
     have hb:=b3.2
     by_cases f4:0 ≤ y1
     ·
      rw [decide_eq_true f4] at hb
      have eo:0 ≤ y2:=of_decide_eq_true hb.symm
      linarith
     ·
      rw [decide_eq_false f4] at hb
      have eo:¬ 0 ≤ y2:=of_decide_eq_false hb.symm
      linarith
    subst hx;subst hy;rfl
 have a74:S0.image enc⊆B ×ˢ (univ:Finset Bool):=by
  intro z hz;obtain ⟨P,hP,rfl⟩:=QC.mp hz
  have ij:P≠0:=(Xt.mp hP).1
  have hPS:P∈S:=(Xt.mp hP).2
  cases P with
  | zero=>exact (ij rfl).elim
  | some x y hQ =>
   simp only [enc,Finset.mem_product,mem_univ,and_true,B,mem_Icc]
   have z8:=L13 a4 a5 a3 (.some x y hQ)
   have j35:=hS _ hPS
   have g23:L173 (.some x y hQ) ≤ 2*(max 0 R+2*log M+3):=by
    have h1:=(ZR.mp z8).1
    have h2:R ≤ max 0 R:=maxRight
    linarith
   have d23:log (max (x.num.natAbs:ℝ) (x.den:ℝ)) ≤ 2*(max 0 R+2*log M+3):=by
    simpa [L173,L175] using g23
   have x0:(0:ℝ) < max (x.num.natAbs:ℝ) (x.den:ℝ):=Qi (Zm.mpr x.den_pos) maxRight
   have go:max (x.num.natAbs:ℝ) (x.den:ℝ) ≤ (H:ℝ) :=
    Qw ((XX x0).mp d23) (Wd _)
   have h42:x.num.natAbs ≤ H:=by
    have:(x.num.natAbs:ℝ) ≤ (H:ℝ):=maxLeft.trans go
    exact_mod_cast this
   have c41:x.den ≤ H:=by
    have:(x.den:ℝ) ≤ (H:ℝ):=maxRight.trans go
    exact_mod_cast this
   exact ⟨⟨by omega,by omega⟩,x.den_pos,c41⟩
 have i56:S0.card ≤ 2*((2*H+1)*H):=by
  calc
   S0.card=(S0.image enc).card:=(card_image_of_injOn g55).symm
   _ ≤ (B ×ˢ (univ:Finset Bool)).card:=ZD a74
   _ = B.card*2:=by rw [Xh,card_univ,card_bool]
   _ = 2*((2*H+1)*H):=by
     dsimp [B];rw [Xh,Int.card_Icc,Nat.card_Icc]
     have:(H:Z)+1 - -(H:Z)=((2*H+1:ℕ):Z):=by omega
     rw [this,Int.toNat_natCast,Nat.add_sub_cancel];ring
 omega
lemma L20 {e1 e2:Z} (a4:e1≠0) (a5:e2≠0) (a3:e1≠e2)
  (v:Fin (2*((e1*e2*(e1-e2)).natAbs.primeFactors.card+1)+1)→(RatPoint e1 e2)) :
  ∃ c:Fin (2*((e1*e2*(e1-e2)).natAbs.primeFactors.card+1)+1)→Z,
   c≠0∧canH (∑ i,c i•v i)=0:=by
 classical
 let d0:=2*((e1*e2*(e1-e2)).natAbs.primeFactors.card+1)
 let k:=d0+1
 let D:ℕ:=2^d0
 have b4:(e1:ℚ)≠0:=icnz a4
 have c8:(e2:ℚ)≠0:=icnz a5
 have b7:(e1:ℚ)≠(e2:ℚ):=fun h=>a3 (Qo h)
 have d60:∀ (t:ℕ) (A:Finset (RatPoint e1 e2)),
   ∃ R:Finset (RatPoint e1 e2),R.card ≤ D^t ∧
    ∀ P∈A,∃ r∈R,∃ W,P=r+(2^t)•W:=by
  intro t;induction t with
  | zero =>
   intro A;refine ⟨{0},by simp,λ P _↦ ⟨0,Finset.mem_singleton_self 0,P,by simp⟩⟩
  | succ t ih =>
   intro A
   let f:=L156 (e1:ℚ) (e2:ℚ)
   let I:=A.image f
   have f16:I.card ≤ D:=by convert L26 a4 a5 a3 A
   have d05:∀ g∈I,∃ P0∈A,f P0=g:=fun g hg=>QC.mp hg
   let rep:(ℚˣ⧸L154) × (ℚˣ⧸L154)→(RatPoint e1 e2) :=
    λ g↦ if hg:g∈I then (d05 g hg).choose else 0
   have c15:∀ g (hg:g∈I),f (rep g)=g:=fun g hg=>by
    dsimp [rep];rw [Zf hg];exact (d05 g hg).choose_spec.2
   have wq:∀ P∈A,∃ Q,P-rep (f P)=2•Q:=fun P hP=>by
    have hg:f P∈I:=Zr f hP
    have e87:f (P-rep (f P))=(1,1):=by
     have h1:P=(P-rep (f P))+rep (f P):=by abel
     have h2:=congrArg f h1
     dsimp [f] at h2
     rw [L107 b4 c8 b7] at h2
     have h3:L156 (↑e1) (↑e2) (rep (f P))=f P:=c15 (f P) hg
     rw [h3] at h2
     have h4:f (P-rep (f P))*f P=1*f P:=by rw [Zs];exact h2.symm
     exact ZX h4
    obtain ⟨Q,hQ⟩:=L0 b4 c8 b7 e87
    exact ⟨Q,by rw [two_nsmul];exact hQ.symm⟩
   let qMap:(RatPoint e1 e2)→(RatPoint e1 e2) :=
    λ P↦ if hP:P∈A then (wq P hP).choose else 0
   have e57:∀ P (hP:P∈A),P=rep (f P)+2•qMap P:=fun P hP=>by
    dsimp [qMap];rw [Zf hP]
    have h:=(wq P hP).choose_spec
    calc
     P=rep (f P)+(P-rep (f P)):=by abel
     _ = rep (f P)+2•(wq P hP).choose:=congrArg (rep (f P)+·) h
   obtain ⟨R',d89,c49⟩:=ih (A.image qMap)
   let R:=I.biUnion (λ g↦ R'.image (λ r'↦ rep g+2•r'))
   refine ⟨R,?_,λ P hP↦ ?_⟩
   ·
    calc R.card ≤ ∑ g∈I,(R'.image (λ r'↦ rep g+2•r')).card:=card_biUnion_le
     _ ≤ ∑ _g∈I,R'.card:=Qs λ _ _↦ XU
     _ = I.card*R'.card:=by simp
     _ ≤ D*D^t:=QG f16 d89
     _ = D^(t+1):=by rw [ZW]
   ·
    obtain ⟨r',hr',W,hW⟩:=c49 (qMap P) (Zr qMap hP)
    refine ⟨rep (f P)+2•r',mem_biUnion.mpr ⟨f P,Zr f hP,Zr _ hr'⟩,W,?_⟩
    conv_lhs=>rw [e57 P hP]
    rw [hW,nsmul_add,← mul_nsmul,← Zy,add_assoc]
 by_contra hno;push Not at hno
 have g56:∀ c:Fin k→Z,c≠0→0 < canH (∑ i,c i•v i):=fun c hc =>
  QL (L138 a4 a5 a3 _) (Ne.symm (hno c hc))
 set Bv:ℝ:=∑ i:Fin k,Real.sqrt (canH (v i))
 have xf:∀ (a:Fin k→Z) (L:ℝ),(∀ i,|(a i:ℝ)| ≤ L) →
   canH (∑ i,a i•v i) ≤ (L*Bv)^2:=by
  intro a L ha
  rw [L116 a4 a5 a3]
  have dn:∀ i j:Fin k,(a i:ℝ)*(a j:ℝ)*L176 (v i) (v j) ≤
    (L*Real.sqrt (canH (v i)))*(L*Real.sqrt (canH (v j))):=fun i j=>by
   have z8:|L176 (v i) (v j)| ≤ Real.sqrt (canH (v i))*Real.sqrt (canH (v j)):=by
    rw [← Real.sqrt_mul (L138 a4 a5 a3 _),← Real.sqrt_sq_eq_abs]
    exact ZI (L133 a4 a5 a3 _ _)
   have h1:|(a i:ℝ)*(a j:ℝ)*L176 (v i) (v j)| ≤ (L*Real.sqrt (canH (v i)))*(L*Real.sqrt (canH (v j))):=by
    rw [abs_mul,abs_mul]
    have b03:0 ≤ L:=(Qg _).trans (ha i)
    have e77:|(a i:ℝ)| * |(a j:ℝ)| ≤ L*L:=Qt (ha i) (ha j) (Qg _) b03
    have i97:=Qt e77 z8 (Qg _) (Q6 b03 b03)
    linarith
   exact (Xm _).trans h1
  calc
   ∑ i:Fin k,∑ j:Fin k,(a i:ℝ)*(a j:ℝ)*L176 (v i) (v j)
    ≤ ∑ i:Fin k,∑ j:Fin k,(L*Real.sqrt (canH (v i)))*(L*Real.sqrt (canH (v j))) :=
     Qs λ i _↦ Qs λ j _↦ dn i j
   _ = (L*Bv)^2:=by
     dsimp [Bv];rw [sq,mul_sum]
     simp only [sum_mul,mul_sum];apply Qc rfl;intro i _
     apply Qc rfl;intro j _;ring
 set M:ℝ:=max 2 (max (e1.natAbs:ℝ) (e2.natAbs:ℝ))
 set H:ℕ:=Nat.ceil (exp (2*(max 0 (Bv^2)+2*log M+3)))
 set N0:ℕ:=1+2*((2*H+1)*H)
 set t:ℕ:=N0+1
 have i80:N0 < 2^t:=lt_trans (Nat.lt_succ_self N0) (Nat.lt_two_pow_self)
 let comb:(Fin k→Fin (2^t))→(RatPoint e1 e2):=fun a=>∑ i,((a i:ℕ):Z)•v i
 have a02:Injective comb:=by
  intro a b e5
  by_contra a8
  have a85:(λ i↦ ((a i:ℕ):Z)-((b i:ℕ):Z))≠0:=by
   intro h0;apply a8;ext i
   have:=congrFun h0 i;simp at this;omega
  have e48:∑ i:Fin k,(((a i:ℕ):Z)-((b i:ℕ):Z))•v i=0:=by
   dsimp [comb] at e5
   rw [Qc rfl (λ i _↦ sub_zsmul _ _ _),sum_add_distrib,Finset.sum_neg_distrib,e5,add_neg_cancel]
  have b6:=g56 _ a85
  rw [e48,L162 a4 a5 a3] at b6;linarith
 set At:=univ.image comb
 have b05:At.card=2^t*D^t:=by
  rw [XV _ a02,card_univ,card_fun,Fintype.card_fin,Fintype.card_fin]
  dsimp [D,k];rw [ZW,← pow_mul,QX t d0,pow_mul]
 obtain ⟨R,f08,d88⟩:=d60 t At
 have e88:∃   r∈R,N0 < (At.filter (λ P↦ ∃ W,P=r+(2^t)•W)).card:=by
  by_contra rx;push Not at rx
  have e6:At.card ≤ ∑ r∈R,(At.filter (λ P↦ ∃ W,P=r+(2^t)•W)).card:=by
   calc
    At.card ≤ (R.biUnion (λ r↦ At.filter (λ P↦ ∃ W,P=r+(2^t)•W))).card :=
      ZD           λ   P hP↦ by
       obtain ⟨r,hr,W,hW⟩:=d88 P hP
       exact mem_biUnion.mpr ⟨r,hr,Qd.mpr ⟨hP,W,hW⟩⟩
    _ ≤ _:=card_biUnion_le
  have a71:At.card ≤ R.card*N0:=by
   calc
    At.card ≤ ∑ _r∈R,N0:=e6.trans (Qs rx)
    _ = R.card*N0:=by simp
  have d29:At.card ≤ D^t*N0:=a71.trans (ZL N0 f08)
  rw [b05,QX (D^t) N0] at d29
  have f22:0 < D^t:=Q0 (Q0 (by norm_num) _) _
  have:=XO d29 f22
  omega
 obtain ⟨r0,_,c16⟩:=e88
 set C:=At.filter (λ P↦ ∃ W,P=r0+(2^t)•W)
 obtain ⟨P0,ij⟩:=card_pos.mp (lt_of_le_of_lt (Xp N0) c16)
 obtain ⟨W0,hW0⟩:=(Qd.mp ij).2
 have b67:∀ P∈C,∃ Q,P-P0=(2^t)•Q:=fun P hP=>by
  obtain ⟨W,hW⟩:=(Qd.mp hP).2
  exact ⟨W-W0,by rw [hW,hW0,nsmul_sub];abel⟩
 let qPt:(RatPoint e1 e2)→(RatPoint e1 e2) :=
  λ P↦ if hP:P∈C then (b67 P hP).choose else 0
 have a53:∀ P (hP:P∈C),P-P0=(2^t)•qPt P:=fun P hP=>by
  dsimp [qPt];rw [Zf hP];exact (b67 P hP).choose_spec
 set QS:=C.image qPt
 have g94:QS.card=C.card:=by
  apply card_image_of_injOn
  intro P1 i9 P2 i1 hq
  have h1:=a53 P1 i9;have h2:=a53 P2 i1
  rw [hq] at h1;exact ZZ.mp (h1.trans h2.symm)
 have a11:∀ Q∈QS,canH Q ≤ Bv^2:=by
  intro Q hQ;obtain ⟨P,hPC,rfl⟩:=QC.mp hQ
  obtain ⟨a,_,ha⟩:=QC.mp (Qd.mp hPC).1
  obtain ⟨b,_,hb⟩:=QC.mp (Qd.mp ij).1
  have d9:P-P0=∑ i:Fin k,(((a i:ℕ):Z)-((b i:ℕ):Z))•v i:=by
   rw [← ha,← hb];dsimp [comb]
   rw [Qc rfl (λ i _↦ sub_zsmul _ _ _),sum_add_distrib,Finset.sum_neg_distrib,sub_eq_add_neg]
  have uu:=xf (λ i↦ ((a i:ℕ):Z)-((b i:ℕ):Z)) (2^t:ℝ) λ i↦ by
   have ca:((a i:ℕ):ℝ) < (2^t:ℝ):=by exact_mod_cast (a i).isLt
   have fx:((b i:ℕ):ℝ) < (2^t:ℝ):=by exact_mod_cast (b i).isLt
   have uz:(0:ℝ) ≤ ((a i:ℕ):ℝ):=Qj _
   have uy:(0:ℝ) ≤ ((b i:ℕ):ℝ):=Qj _
   rw [ZR];push_cast;constructor <;> linarith
  rw [← d9,a53 P hPC,L159 a4 a5 a3] at uu
  have h4t:(0:ℝ) < ((2^t:ℕ):ℝ)^2:=QU (Zm.mpr (Q0 (by norm_num) _))
  have e20:((2^t:ℕ):ℝ)^2=((2^t:ℝ))^2:=by push_cast;rfl
  rw [e20] at uu
  nlinarith [QU (Q0 (by norm_num:(0:ℝ) < 2) t)]
 have zb:=L35 a4 a5 a3 (Bv^2) QS a11
 dsimp only at zb
 change QS.card ≤ N0 at zb
 omega
lemma L53 {ι:Type*} [Fintype ι] [DecidableEq ι]
  (β:(ι→R)→(ι→R)→R)
  (v9:∀ x y z,β (x+y) z=β x z+β y z)
  (m1:∀ (a:R) x y,β (a•x) y=a*β x y)
  (g4:∀ x y,β x y=β y x)
  (jc:∀ x,0 ≤ β x x)
  (J:Finset ι)
  (hpd:∀ c:ι→R,(∀ i∉J,c i=0)→β c c=0→c=0)
  (dx:∀ i:ι,i∉J→∃ c:ι→R,(∀ j∉insert i J,c j=0)∧c i=1∧β c c=0) :
  ∃ L:Fin J.card→((ι→R) →ₗ[R] R),∀ x,β x x=∑ k:Fin J.card,(L k x)^2:=by
 classical
 suffices ∀ (d:ℕ) (β:(ι→R)→(ι→R)→R),
   (∀ x y z,β (x+y) z=β x z+β y z) →
   (∀ (a:R) x y,β (a•x) y=a*β x y) →
   (∀ x y,β x y=β y x)→(∀ x,0 ≤ β x x) →
   ∀ (J:Finset ι),J.card=d →
   (∀ c:ι→R,(∀ i∉J,c i=0)→β c c=0→c=0) →
   (∀ i:ι,i∉J→∃ c:ι→R,(∀ j∉insert i J,c j=0)∧c i=1∧β c c=0) →
   ∃ L:Fin d→((ι→R) →ₗ[R] R),∀ x,β x x=∑ k:Fin d,(L k x)^2 by
  exact this J.card β v9 m1 g4 jc J rfl hpd dx
 intro d;induction d with
 | zero =>
  intro β v9 m1 g4 jc J hJc _ dx
  have hJ0:J=∅:=Finset.card_eq_zero.mp hJc
  have e54:∀ x y,β x x=0→β x y=0:=fun x y hx=>by
   by_contra a8
   set t:R:=-(β y y+1)/(2*β x y)
   have h0:=jc (t•x+y)
   have fz:∀ a b c,β a (b+c)=β a b+β a c:=fun a b c=>by rw [g4,v9,g4 b a,g4 c a]
   have t2:∀ (a:R) u w,β u (a•w)=a*β u w:=fun a u w=>by rw [g4,m1,g4]
   rw [v9,fz,fz,m1,t2,hx,m1,t2,g4 y x] at h0
   have h2:t*(β x y)+t*(β x y)=-(β y y+1):=by dsimp [t];field_simp [a8];ring
   linarith
  have zw:∀ i:ι,β (Pi.single i 1) (Pi.single i 1)=0:=fun i=>by
   obtain ⟨c,u4,hci,uw⟩:=dx i (by rw [hJ0];exact Finset.notMem_empty i)
   have g75:c=Pi.single i 1:=by
    ext j;by_cases af:j=i
    · subst af;simp [hci]
    · rw [Q8 af];exact u4 j (by simp [hJ0,af])
   rwa [← g75]
  have yq:∀ (s:Finset ι) (f:ι→(ι→R)) (y:ι→R),β (∑ i∈s,f i) y=∑ i∈s,β (f i) y:=by
   intro s f y;induction s using Finset.induction_on with
   | empty =>
    have h0:β 0 y=0:=by have:=m1 0 0 y;simp at this;exact this
    simpa using h0
   | insert a s ha ih=>rw [XI ha,XI ha,v9,ih]
  refine ⟨Fin.elim0,λ x↦ ?_⟩
  simp only [Finset.univ_eq_empty,W6]
  have df:x=∑ i:ι,x i•Pi.single i 1:=by
   ext j;simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs=>arg 1;rw [df]
  rw [yq];apply Wf;intro i _
  rw [m1,e54 (Pi.single i 1) x (zw i),mul_zero]
 | succ d ih =>
  intro β v9 m1 g4 jc J hJc hpd dx
  obtain ⟨j0,og⟩:=card_pos.mp (by omega:0 < J.card)
  set v0:ι→R:=Pi.single j0 1
  have mq:0 < β v0 v0:=by
   refine QL (jc v0) (λ h0↦ ?_)
   have c01:=hpd v0 (λ i hi↦ by
    dsimp [v0];rw [Q8 (show i≠j0 from λ h↦ by subst h;exact hi og)]) h0.symm
   have:=congrFun c01 j0;simp [v0] at this
  set r0:R:=Real.sqrt (β v0 v0)
  have uc:0 < r0:=X3.mpr mq
  have yv:r0^2=β v0 v0:=X7 mq.le
  let f:(ι→R) →ₗ[R] R :=
   {
    toFun:=fun x=>β x v0/r0
    map_add':=fun x y=>by rw [v9,add_div]
    map_smul':=fun a x=>by simp [m1,mul_div_assoc] }
  let β':(ι→R)→(ι→R)→R:=fun x y=>β x y-f x*f y
  have b60:∀ x y z,β' (x+y) z=β' x z+β' y z:=fun x y z=>by
   dsimp [β'];rw [v9,map_add];ring
  have kc:∀ (a:R) x y,β' (a•x) y=a*β' x y:=fun a x y=>by
   dsimp [β'];rw [m1,map_smul];simp;ring
  have qc:∀ x y,β' x y=β' y x:=fun x y=>by dsimp [β'];rw [g4];ring
  have pj:∀ x y,β' x y=β (x-(β x v0/β v0 v0)•v0) (y-(β y v0/β v0 v0)•v0):=fun x y=>by
   have i8:∀ u w z,β (u-w) z=β u z - β w z:=fun u w z=>by
    rw [sub_eq_add_neg,v9,show -w=(-1:R)•w by simp,m1];ring
   have ex:∀ u w z,β u (w-z)=β u w - β u z:=fun u w z=>by rw [g4,i8,g4 w u,g4 z u]
   have t2:∀ (a:R) u w,β u (a•w)=a*β u w:=fun a u w=>by rw [g4,m1,g4]
   rw [i8,ex,ex,m1,t2,m1,t2,g4 v0 y]
   dsimp [β',f];field_simp [uc.ne',mq.ne'];rw [yv];ring
  have e59:∀ x,0 ≤ β' x x:=fun x=>by rw [pj];exact jc _
  set J':=J.erase j0
  have h05:J'.card=d:=by rw [XR og,hJc];omega
  have a58:∀ c:ι→R,(∀ i∉J',c i=0)→β' c c=0→c=0:=by
   intro c u4 h0
   rw [pj] at h0
   have c93:∀ i∉J,(c-(β c v0/β v0 v0)•v0) i=0:=fun i hi=>by
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,v0]
    rw [u4 i (λ h↦ hi (Finset.mem_of_mem_erase h)),Q8 (show i≠j0 from λ h↦ by subst h;exact hi og)];ring
   have g64:=hpd _ c93 h0
   ext i;by_cases af:i=j0
   · subst af;exact u4 i (Finset.notMem_erase i J)
   ·
    have:=congrFun g64 i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,v0,Q8 af,mul_zero,sub_zero] at this
    exact this
  have vj:∀ y,β' v0 y=0:=fun y=>by
   dsimp [β',f];rw [g4 y v0];field_simp [uc.ne'];rw [yv];ring
  have wi:∀ i:ι,i∉J'→∃ c:ι→R,(∀ j∉insert i J',c j=0)∧c i=1∧β' c c=0:=by
   intro i g57
   by_cases hi:i=j0
   ·
    subst hi
    refine ⟨v0,λ j hj↦ by dsimp [v0];rw [Q8 (show j≠i from λ h↦ by subst h;exact hj (XZ _ _))],by simp [v0],vj v0⟩
   have hiJ:i∉J:=fun h=>g57 (Xt.mpr ⟨hi,h⟩)
   obtain ⟨c,u4,hci,uw⟩:=dx i hiJ
   set c':ι→R:=c-c j0•v0
   have g79:β' c' c'=0:=by
    have or:∀ u w z,β' (u-w) z=β' u z - β' w z:=fun u w z=>by
     rw [sub_eq_add_neg,b60,show -w=(-1:R)•w by simp,kc];ring
    have h1:β' c' c'=β' c c:=by
     dsimp [c'];rw [or,kc,vj,mul_zero,sub_zero,qc,or,kc,vj,mul_zero,sub_zero,qc]
    rw [h1];dsimp [β',f]
    have e53:β c v0=0:=by
     by_contra a8
     set t:R:=-(β v0 v0+1)/(2*β c v0)
     have h0:=jc (t•c+v0)
     have fz:∀ a b e,β a (b+e)=β a b+β a e:=fun a b e=>by rw [g4,v9,g4 b a,g4 e a]
     have t2:∀ (a:R) u w,β u (a•w)=a*β u w:=fun a u w=>by rw [g4,m1,g4]
     rw [v9,fz,fz,m1,t2,uw,m1,t2,g4 v0 c] at h0
     have h2:t*(β c v0)+t*(β c v0)=-(β v0 v0+1):=by dsimp [t];field_simp [a8];ring
     linarith
    rw [uw,e53];norm_num
   refine ⟨c',λ j hj↦ ?_,?_,g79⟩
   ·
    simp only [c',Pi.sub_apply,Pi.smul_apply,smul_eq_mul,v0]
    by_cases a73:j=j0
    · subst a73;simp
    rw [Q8 a73,mul_zero,sub_zero]
    exact u4 j (λ h↦ hj (by
     rcases Wl.mp h with rfl | hJ
     · exact XZ _ _
     · exact Finset.mem_insert_of_mem (Xt.mpr ⟨a73,hJ⟩)))
   · simp [c',v0,Q8 hi,hci]
  obtain ⟨L',hL'⟩:=ih β' b60 kc qc e59 J' h05 a58 wi
  refine ⟨Fin.cons f L',λ x↦ ?_⟩
  rw [Fin.sum_univ_succ];simp only [Fin.cons_zero,Fin.cons_succ]
  rw [← hL' x];dsimp [β'];ring
lemma L36 {α:Type*} [DecidableEq α] {d:ℕ}
  (T:Finset α) (φ:α→EuclideanSpace ℝ (Fin d)) {R ρ:ℝ}
  (hR:0 ≤ R) (hρ:0 < ρ)
  (wd:∀ x∈T,‖φ x‖ ≤ R)
  (dr:∀ x∈T,∀ y∈T,x≠y→ρ ≤ ‖φ x - φ y‖) :
  (T.card:ℝ) ≤ (1+2*R/ρ)^d:=by
 by_cases hd:d=0
 ·
  subst hd
  have a72:T.card ≤ 1:=Finset.card_le_one.mpr λ x hx y hy↦ by
   by_contra a8
   have h:=dr x hx y hy a8
   have h0:φ x - φ y=0:=Subsingleton.elim _ _
   rw [h0,norm_zero] at h;linarith
  have:(T.card:ℝ) ≤ 1:=by exact_mod_cast a72
  simpa using this
 have:Nonempty (Fin d):=⟨⟨0,Qk hd⟩⟩
 have ww:Set.PairwiseDisjoint (T:Set α) (λ x↦ Metric.ball (φ x) (ρ/2)):=by
  intro x hx y hy f1
  rw [onFun,Ww]
  intro z hzx hzy
  rw [XE,dist_eq_norm] at hzx hzy
  have ms:‖φ x - φ y‖ ≤ ‖φ x-z‖+‖z - φ y‖:=by
   simpa [sub_add_sub_cancel] using norm_add_le (φ x-z) (z - φ y)
  rw [norm_sub_rev (φ x) z] at ms
  have hs:=dr x hx y hy f1
  linarith
 have i8:(⋃ x∈T,Metric.ball (φ x) (ρ/2))⊆Metric.ball (0:EuclideanSpace ℝ (Fin d)) (R+ρ/2):=by
  intro z hz;obtain ⟨x,hx,hzx⟩:=Set.mem_iUnion₂.mp hz
  rw [XE,dist_zero_right]
  rw [XE,dist_eq_norm] at hzx
  have ms:‖z‖ ≤ ‖z - φ x‖+‖φ x‖:=by simpa [sub_add_cancel] using norm_add_le (z - φ x) (φ x)
  linarith [wd x hx]
 have ji:∑ x∈T,MeasureTheory.volume (Metric.ball (φ x) (ρ/2)) ≤
   MeasureTheory.volume (Metric.ball (0:EuclideanSpace ℝ (Fin d)) (R+ρ/2)):=by
  rw [← MeasureTheory.measure_biUnion_finset ww (λ _ _↦ Metric.isOpen_ball.measurableSet)]
  exact MeasureTheory.measure_mono i8
 simp only [EuclideanSpace.volume_ball,Fintype.card_fin,sum_const,nsmul_eq_mul] at ji
 set c_d:ℝ:=√Real.pi^d/Real.Gamma ((d:ℝ)/2+1)
 have c44:0 < c_d:=Wu (Q0 (X3.mpr Real.pi_pos) d)
  (Real.Gamma_pos_of_pos (by positivity))
 have h1:(T.card:ℝ)*(ρ/2)^d*c_d ≤ (R+ρ/2)^d*c_d:=by
  have hL:(T.card:ENNReal)*(ENNReal.ofReal (ρ/2)^d*ENNReal.ofReal c_d) =
    ENNReal.ofReal ((T.card:ℝ)*(ρ/2)^d*c_d):=by
   rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
     ← ENNReal.ofReal_mul (by positivity)];ring_nf
  have hR':ENNReal.ofReal (R+ρ/2)^d*ENNReal.ofReal c_d=ENNReal.ofReal ((R+ρ/2)^d*c_d):=by
   rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity)]
  rw [hL,hR'] at ji
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ji
 have h2:(T.card:ℝ)*(ρ/2)^d ≤ (R+ρ/2)^d:=ZB h1 c44
 have h3:(T.card:ℝ) ≤ ((R+ρ/2)/(ρ/2))^d:=by
  rw [div_pow,le_div_iff₀ (Q0 (by positivity) d)];exact h2
 rwa [show (R+ρ/2)/(ρ/2)=1+2*R/ρ by field_simp [hρ.ne'];ring] at h3
theorem L81 {e1 e2:Z}
  (a4:e1≠0) (a5:e2≠0) (f0:e1≠e2)
  (q7:∀ q:ℕ,q.Prime→¬ ((q:Z)^2∣e1∧(q:Z)^2∣e2))
  {R_sq:ℝ} (f07:0 ≤ R_sq)
  (S:Finset (RatPoint e1 e2)) (hS:∀ P∈S,canH P ≤ R_sq) :
  let S_bad:=(L163 e1 e2).natAbs.primeFactors
  let D_log:=log ((L163 e1 e2).natAbs:ℝ)
  let N_log:=∑ p∈S_bad,log (p:ℝ)
  let σ:=max (1:ℝ) (D_log/N_log)
  let c7:=D_log/(40000000*σ^6)
  (S.card:ℝ) ≤ 252*σ^2*(1+2*Real.sqrt (R_sq/c7))^(2*S_bad.card+2):=by
 classical
 intro S_bad D_log N_log σ c7
 obtain ⟨z4,sk,_⟩:=L48 a4 a5 f0 q7
 have i7:0 < σ:=Qi Zp maxLeft
 have oh:0 < c7:=Wu z4 (by positivity)
 let eqv (P Q:(RatPoint e1 e2)):Prop:=canH (P-Q)=0
 have aj:∀ P Q R,eqv P Q→eqv Q R→eqv P R:=fun P Q R h1 h2=>by
  have my:=L73 a4 a5 f0 (P-Q) (Q-R)
  have fk:=L138 a4 a5 f0 ((P-Q)-(Q-R))
  have a62:=L138 a4 a5 f0 (P-R)
  have d6:(P-Q)+(Q-R)=P-R:=by abel
  rw [d6,h1,h2] at my;dsimp [eqv];linarith
 have oi:∀ P Q,eqv P Q→eqv Q P:=fun P Q h=>by
  dsimp [eqv];rw [show Q-P=-(P-Q) by abel,L167 a4 a5 f0];exact h
 let cls (P:(RatPoint e1 e2)):Finset (RatPoint e1 e2) :=
  S.filter (λ Q↦ eqv P Q)
 let Cs:=S.image cls
 have c55:∀ C∈Cs,(C.card:ℝ) ≤ 252*σ^2:=by
  intro C hC;obtain ⟨P0,_,rfl⟩:=QC.mp hC
  let shiftC:=(cls P0).image (λ Q↦ P0-Q)
  have hsc:shiftC.card=(cls P0).card :=
   card_image_of_injOn λ Q1 _ Q2 _ h↦ sub_right_inj.mp h
  rw [← hsc]
  exact L85 a4 a5 f0 q7 shiftC λ R hR↦ by
   obtain ⟨Q,hQ,rfl⟩:=QC.mp hR;exact (Qd.mp hQ).2
 have d84:(S.card:ℝ)    ≤ 252*σ^2*(Cs.card:ℝ):=by
  have e6:S.card  ≤ ∑ C∈Cs,C.card:=by
   calc
    S.card ≤ (Cs.biUnion id).card:=ZD λ P hP ↦
       mem_biUnion.mpr ⟨cls P,Zr cls hP,
        Qd.mpr ⟨hP,by dsimp [eqv];rw [sub_self,L162 a4 a5 f0]⟩⟩
    _ ≤ _:=card_biUnion_le
  calc
   (S.card:ℝ) ≤ ∑ C∈Cs,(C.card:ℝ):=by exact_mod_cast e6
   _ ≤ ∑ _C∈Cs,(252*σ^2):=Qs c55
   _ = 252*σ^2*(Cs.card:ℝ):=by simp [QX]
 have b78:∀ C∈Cs,C.Nonempty:=fun C hC=>by
  obtain ⟨P,hP,rfl⟩:=QC.mp hC
  exact ⟨P,Qd.mpr ⟨hP,by dsimp [eqv];rw [sub_self,L162 a4 a5 f0]⟩⟩
 let pick:Finset (RatPoint e1 e2)→(RatPoint e1 e2) :=
  λ C↦ if hC:C∈Cs then (b78 C hC).choose else 0
 have fc:∀ C (hC:C∈Cs),pick C∈C:=fun C hC=>by dsimp [pick];rw [Zf hC];exact (b78 C hC).choose_spec
 have c22:∀ C (hC:C∈Cs),pick C∈S:=fun C hC=>by
  obtain ⟨P0,_,rfl⟩:=QC.mp hC
  exact (Qd.mp (fc _ hC)).1
 have yz:∀ C1 (hC1:C1∈Cs),∀ C2 (hC2:C2∈Cs),C1≠C2→c7 ≤ canH (pick C1-pick C2):=by
  intro C1 hC1 C2 hC2 a8
  apply L118 a4 a5 f0 q7
  refine QL (L138 a4 a5 f0 _) (λ h0↦ a8 ?_)
  obtain ⟨P1,_,rfl⟩:=QC.mp hC1
  obtain ⟨P2,_,rfl⟩:=QC.mp hC2
  have h1:=(Qd.mp (fc _ hC1)).2
  have h2:=(Qd.mp (fc _ hC2)).2
  have a3:eqv P1 P2:=aj P1 (pick (cls P1)) P2 h1 (aj _ (pick (cls P2)) P2 h0.symm (oi _ _ h2))
  ext Q;simp only [cls,mem_filter,and_congr_right_iff];intro _
  exact ⟨λ h↦ aj P2 P1 Q (oi _ _ a3) h,λ h↦ aj P1 P2 Q a3 h⟩
 let ι:=↥Cs
 let β:(ι→ℝ)→(ι→ℝ)→ℝ:=fun x y=>∑ i:ι,∑ j:ι,x i*y j*L176 (pick i.1) (pick j.1)
 have xz:∀ x y z,β (x+y) z=β x z+β y z:=fun x y z=>by
  dsimp [β];simp only [add_mul,sum_add_distrib]
 have gj:∀ (a:ℝ) x y,β (a•x) y=a*β x y:=fun a x y=>by
  dsimp [β];rw [mul_sum];apply Qc rfl;intro i _
  rw [mul_sum];apply Qc rfl;intro j _;ring
 have al:∀ x y,β x y=β y x:=fun x y=>by
  dsimp [β];rw [Xs];apply Qc rfl;intro i _
  apply Qc rfl;intro j _;rw [L140];ring
 have c71:∀ x,0 ≤ β x x:=fun x=>by
  have a51:∀ q:ι→ℚ,0 ≤ β (λ i↦ (q i:ℝ)) (λ i↦ (q i:ℝ)):=fun q=>by
   set Dq:ℕ:=∏ i:ι,(q i).den
   have c53:0 < Dq:=Finset.prod_pos λ i _↦ (q i).den_pos
   let a:ι→Z:=fun i=>(q i).num*((Dq/(q i).den:ℕ):Z)
   have b61:∀ i:ι,(a i:ℝ)=(Dq:ℝ)*(q i:ℝ):=fun i=>by
    have jq:(q i).den∣Dq:=Finset.dvd_prod_of_mem _ (mem_univ i)
    have yx:(q i:ℝ)=((q i).num:ℝ)/((q i).den:ℝ):=by exact_mod_cast (Qm (q i)).symm
    have hz:a i*((q i).den:Z)=(Dq:Z)*(q i).num:=by
     dsimp [a];rw [mul_assoc,Int.ediv_mul_cancel (natCast_dvd_natCast.mpr jq)];ring
    have hr:(a i:ℝ)*((q i).den:ℝ)=(Dq:ℝ)*((q i).num:ℝ):=by exact_mod_cast hz
    rw [yx]
    have g66:((q i).den:ℝ)≠0:=ncnz (q i).den_pos.ne'
    field_simp [g66];linarith only [hr]
   have fk:=L138 a4 a5 f0 (∑ i:ι,a i•pick i.1)
   rw [L116 a4 a5 f0] at fk
   have qj:∑ i:ι,∑ j:ι,(a i:ℝ)*(a j:ℝ)*L176 (pick i.1) (pick j.1) =
     (Dq:ℝ)^2*β (λ i↦ (q i:ℝ)) (λ i↦ (q i:ℝ)):=by
    dsimp [β];rw [mul_sum];apply Qc rfl;intro i _
    rw [mul_sum];apply Qc rfl;intro j _;rw [b61 i,b61 j];ring
   rw [qj] at fk
   exact nonneg_of_mul_nonneg_right fk (QU (Zm.mpr c53))
  by_contra d4;push Not at d4
  have xc:Continuous (λ y:ι→ℝ↦ β y y):=by
   dsimp [β];fun_prop
  obtain ⟨ε,hε,gy⟩:=Metric.continuousAt_iff.mp xc.continuousAt (-β x x/2) (by linarith)
  have b28:∀ i:ι,∃ q:ℚ,|(q:ℝ)-x i| < ε:=fun i=>by
   obtain ⟨q,h1,h2⟩:=exists_rat_btwn (show x i - ε < x i+ε by linarith)
   exact ⟨q,XM.mpr ⟨by linarith,by linarith⟩⟩
  let q:ι→ℚ:=fun i=>(b28 i).choose
  have wv:dist (λ i↦ (q i:ℝ)) x < ε:=by
   rw [dist_pi_lt_iff hε];intro i;rw [XH];exact (b28 i).choose_spec
  have d3:=gy wv;rw [XH,XM] at d3
  linarith [a51 q]
 let isPD (J:Finset ι):Prop:=∀ c:ι→ℝ,(∀ i∉J,c i=0)→β c c=0→c=0
 have a13:isPD ∅:=fun c u4 _=>funext λ i↦ u4 i (Finset.notMem_empty i)
 let PDs:=univ.filter isPD
 have c50:PDs.Nonempty:=⟨∅,Qd.mpr ⟨mem_univ _,a13⟩⟩
 obtain ⟨J,f15,f13⟩:=Finset.exists_max_image PDs Finset.card c50
 have b04:isPD J:=(Qd.mp f15).2
 have d98:∀ i:ι,i∉J→∃ c:ι→ℝ,(∀ j∉insert i J,c j=0)∧c i=1∧β c c=0:=by
  intro i hi
  have qx:¬ isPD (insert i J):=fun a58=>by
   have e6:=f13 (insert i J) (Qd.mpr ⟨mem_univ _,a58⟩)
   rw [Finset.card_insert_of_notMem hi] at e6;omega
  dsimp [isPD] at qx;push Not at qx
  obtain ⟨c,u4,uw,a93⟩:=qx
  have hci:c i≠0:=fun h0=>a93 (b04 c (λ j hj↦ by
   by_cases hji:j=i
   · exact hji ▸ h0
   · exact u4 j (by simp [hji,hj])) uw)
  refine ⟨(c i)⁻¹•c,λ j hj↦ by simp [u4 j hj],by simp [hci],?_⟩
  rw [gj,al,gj,uw,mul_zero,mul_zero]
 have f14:J.card   ≤ 2*S_bad.card+2:=by
  have d93:(e1*e2*(e1-e2)).natAbs.primeFactors⊆S_bad:=by
   intro p hp
   have s3:(L163 e1 e2).natAbs≠0:=by
    rw [natAbs_ne_zero];dsimp [L163]
    exact mnz (mnz (mnz (by norm_num) (pnz 2 a4)) (pnz 2 a5))
     (pnz 2 (snz f0))
   have hD:(L163 e1 e2).natAbs=(e1*e2*(e1-e2)).natAbs*(16*(e1*e2*(e1-e2)).natAbs):=by
    dsimp [L163];simp only [natAbs_mul,natAbs_pow];ring
   exact mem_primeFactors.mpr ⟨pmn hp,
    by rw [hD];exact dvd_mul_l (Nat.dvd_of_mem_primeFactors hp) _,s3⟩
  have b74:(e1*e2*(e1-e2)).natAbs.primeFactors.card ≤ S_bad.card:=ZD d93
  set k:=2*((e1*e2*(e1-e2)).natAbs.primeFactors.card+1)+1
  by_contra f8;push Not at f8
  have wl:k ≤ J.card:=by omega
  let eJ:Fin J.card≃↥J:=(Fintype.equivFinOfCardEq (card_coe J)).symm
  let emb:Fin k→Fin J.card:=fun m=>⟨m.val,Qi m.isLt wl⟩
  have a81:Injective emb:=fun a b h=>Fin.ext (by simpa [emb] using congrArg Fin.val h)
  let v:Fin k→(RatPoint e1 e2):=fun m=>pick (eJ (emb m)).1.1
  obtain ⟨c,a93,b58⟩:=L20 a4 a5 f0 v
  let c':ι→ℝ:=fun i =>
   if hi:i∈J then
    let idx:=(eJ.symm ⟨i,hi⟩).val
    if d4:idx < k then (c ⟨idx,d4⟩:ℝ) else 0
   else 0
  have b24:∀ y:ι→ℝ,∑ i:ι,c' i*y i=∑ m:Fin k,(c m:ℝ)*y (eJ (emb m)).1:=by
   intro y
   calc
    ∑ i:ι,c' i*y i=∑ i∈J,c' i*y i:=by
       symm;apply Wk (subset_univ _)
       intro i _ hi;dsimp [c'];rw [ZH hi,zero_mul]
    _ = ∑ i:↥J,c' i.1*y i.1:=(Finset.sum_coe_sort J (λ i↦ c' i*y i)).symm
    _ = ∑ n:Fin J.card,c' (eJ n).1*y (eJ n).1:=(Equiv.sum_comp eJ _).symm
    _ = ∑ n∈univ.image emb,c' (eJ n).1*y (eJ n).1:=by
       symm;apply Wk (subset_univ _)
       intro n _ hn;dsimp [c'];rw [Zf (eJ n).2,Equiv.symm_apply_apply]
       have d7:¬ n.val < k:=fun d4=>hn (QC.mpr ⟨⟨n.val,d4⟩,mem_univ _,Fin.ext rfl⟩)
       rw [ZH d7,zero_mul]
    _ = ∑ m:Fin k,c' (eJ (emb m)).1*y (eJ (emb m)).1:=Finset.sum_image (λ a _ b _ h↦ a81 h)
    _ = ∑ m:Fin k,(c m:ℝ)*y (eJ (emb m)).1:=by
       apply Qc rfl;intro m _
       dsimp [c'];rw [Zf (eJ (emb m)).2,Equiv.symm_apply_apply,Zf m.isLt]
  have hβ0:β c' c'=0:=by
   rw [L116 a4 a5 f0] at b58
   rw [← b58];dsimp [β]
   have h1:∀ i:ι,∑ j:ι,c' i*c' j*L176 (pick i.1) (pick j.1) =
     c' i*∑ j:ι,c' j*L176 (pick i.1) (pick j.1):=fun i=>by
    rw [mul_sum];apply Qc rfl;intro j _;ring
   simp only [h1]
   rw [b24]
   apply Qc rfl;intro m _
   rw [b24,mul_sum]
   apply Qc rfl;intro n _;dsimp [v];ring
  have g76:=b04 c' (λ i hi↦ by dsimp [c'];rw [ZH hi]) hβ0
  apply a93;ext m
  have h1:=congrFun g76 (eJ (emb m)).1
  dsimp [c'] at h1
  rw [Zf (eJ (emb m)).2,Equiv.symm_apply_apply,Zf m.isLt] at h1
  exact_mod_cast h1
 obtain ⟨L,hL⟩:=L53 β xz gj al c71 J b04 d98
 let φ:ι→EuclideanSpace ℝ (Fin J.card):=fun i =>
  (EuclideanSpace.equiv (Fin J.card) ℝ).symm (λ k↦ L k (Pi.single i 1))
 have qy:∀ x:ι→ℝ,‖(EuclideanSpace.equiv (Fin J.card) ℝ).symm (λ k↦ L k x)‖^2=β x x:=fun x=>by
  rw [EuclideanSpace.norm_eq,X7 (Xx λ _ _↦ Q4 _),hL x]
  apply Qc rfl;intro k _;simp [XD,sq_abs]
 have en:∀ i:ι,β (Pi.single i 1) (Pi.single i 1)=canH (pick i.1):=fun i=>by
  dsimp [β]
  rw [XF i (λ j _ hj↦ by simp [Q8 hj]) (λ h↦ (h (mem_univ i)).elim)]
  rw [XF i (λ j _ hj↦ by simp [Q8 hj]) (λ h↦ (h (mem_univ i)).elim)]
  simp [L144 a4 a5 f0]
 have b91:∀ i j:ι,β (Pi.single i 1-Pi.single j 1) (Pi.single i 1-Pi.single j 1)=canH (pick i.1-pick j.1):=fun i j=>by
  have i8:∀ u w z,β (u-w) z=β u z - β w z:=fun u w z=>by
   rw [sub_eq_add_neg,xz,show -w=(-1:ℝ)•w by simp,gj];ring
  have ex:∀ u w z,β u (w-z)=β u w - β u z:=fun u w z=>by rw [al,i8,al w u,al z u]
  rw [i8,ex,ex]
  have v6:β (Pi.single i 1) (Pi.single j 1)=L176 (pick i.1) (pick j.1):=by
   dsimp [β]
   rw [XF i (λ k _ hk↦ by simp [Q8 hk]) (λ h↦ (h (mem_univ i)).elim)]
   rw [XF j (λ k _ hk↦ by simp [Q8 hk]) (λ h↦ (h (mem_univ j)).elim)]
   simp
  rw [en i,en j,v6,al (Pi.single j 1),v6]
  have my:=L73 a4 a5 f0 (pick i.1) (pick j.1)
  dsimp [L176];linarith
 have a61:∀ i∈(univ:Finset ι),‖φ i‖ ≤ Real.sqrt R_sq:=fun i _=>by
  have f5:‖φ i‖^2 ≤ R_sq:=by rw [qy,en i];exact hS _ (c22 i.1 i.2)
  calc
   ‖φ i‖=Real.sqrt (‖φ i‖^2):=(sqrt_sq (Wb _)).symm
   _ ≤ Real.sqrt R_sq:=ZI f5
 have dr:∀ i∈(univ:Finset ι),∀ j∈(univ:Finset ι),i≠j→Real.sqrt c7 ≤ ‖φ i - φ j‖:=fun i _ j _ af=>by
  have d00:φ i - φ j=(EuclideanSpace.equiv (Fin J.card) ℝ).symm (λ k↦ L k (Pi.single i 1-Pi.single j 1)):=by
   ext k;simp [φ,map_sub]
  have f5:c7 ≤ ‖φ i - φ j‖^2:=by
   rw [d00,qy,b91 i j]
   exact yz i.1 i.2 j.1 j.2 (λ h↦ af (Subtype.ext h))
  calc
   Real.sqrt c7 ≤ Real.sqrt (‖φ i - φ j‖^2):=ZI f5
   _ = ‖φ i - φ j‖:=sqrt_sq (Wb _)
 have b36:=L36 (univ:Finset ι) φ (ZM R_sq) (X3.mpr oh) a61 dr
 have a94:((univ:Finset ι).card:ℝ)=(Cs.card:ℝ):=by simp [ι]
 rw [a94,mul_div_assoc,← Real.sqrt_div f07] at b36
 have t5:(1:ℝ) ≤ 1+2*Real.sqrt (R_sq/c7):=by linarith [ZM (R_sq/c7)]
 have c20:(1+2*Real.sqrt (R_sq/c7))^J.card ≤ (1+2*Real.sqrt (R_sq/c7))^(2*S_bad.card+2) :=
  pow_le_pow_right₀ t5 f14
 exact d84.trans (mll (b36.trans c20) (by positivity))
lemma L46 (S:Finset ℕ) (h1:∀ p∈S,1 ≤ p) (h4:4 ≤ S.card) :
  ((S.card:R)/2)*log ((S.card:R)/2) ≤ ∑ p∈S,log (p:R):=by
 set k:=S.card/2
 set S_lo:=S.filter (· ≤ k)
 set S_hi:=S.filter (λ p↦ k < p)
 have c29:S_lo⊆Icc 1 k:=fun p hp =>
  mem_Icc.mpr ⟨h1 p (Qd.mp hp).1,(Qd.mp hp).2⟩
 have i17:S_lo.card ≤ k:=(ZD c29).trans (by rw [Nat.card_Icc];omega)
 have oa:S_lo.card+S_hi.card=S.card:=by
  simpa [S_lo,S_hi,not_le] using Finset.card_filter_add_card_filter_not (s:=S) (p:=(· ≤ k))
 have d45:(S.card:R)/2 ≤ (S_hi.card:R):=by
  have:S.card ≤ 2*S_hi.card:=by omega
  have h2:(S.card:R) ≤ 2*(S_hi.card:R):=by exact_mod_cast this
  linarith
 have c28:0 ≤ log ((S.card:R)/2):=Qr (by
  have:(4:R) ≤ (S.card:R):=by exact_mod_cast h4
  linarith)
 calc
  ((S.card:R)/2)*log ((S.card:R)/2)
   ≤ (S_hi.card:R)*log ((S.card:R)/2):=mlr d45 c28
  _ = ∑ _p∈S_hi,log ((S.card:R)/2):=by simp
  _ ≤ ∑ p∈S_hi,log (p:R):=Qs λ p hp↦ by
    apply Qv (by have:(4:R) ≤ (S.card:R):=(by exact_mod_cast h4);linarith)
    have f8:k < p:=(Qd.mp hp).2
    have h2p:S.card ≤ 2*p:=by omega
    have j42:(S.card:R) ≤ 2*(p:R):=by exact_mod_cast h2p
    linarith
  _ ≤ ∑ p∈S,log (p:R):=QZ (Xg _ _) λ p hp _ ↦
    Qr (by exact_mod_cast h1 p hp)
lemma L30 (η:R) (hη:0 < η) :
  ∃ X0:ℕ,25 ≤ X0∧∀ X:ℕ,X0 ≤ X →
   ∀ (s:ℕ) (D_log N_log:R),
    1 ≤ s→log 2 ≤ N_log →
    (4 ≤ s→((s:R)/2)*log ((s:R)/2) ≤ N_log) →
    N_log ≤ D_log→2 ≤ D_log→D_log ≤ 52*log (X:R) →
    let σ:=max (1:R) (D_log/N_log)
    let c7:=D_log/(40000000*σ^6)
    252*σ^2*(1+2*Real.sqrt (22*log (X:R)/c7))^(2*s+2) ≤ (X:R)^η:=by
 set δ:R:=min 1 (η/100)
 have q0:0 < δ:=ZP Zp (by positivity)
 have c70:δ ≤ 1:=minLeft
 have c69:δ ≤ η/100:=minRight
 set Cδ:R:=1+2*Real.sqrt (880000000*(8/δ)*(416/δ)^6)
 have c54:1 ≤ Cδ:=by dsimp [Cδ];linarith [ZM (880000000*(8/δ)*(416/δ)^6)]
 have f51:0 ≤ log Cδ:=Qr c54
 set U0:R:=max 20 (max (100/η) (32/δ))
 have g92:20 ≤ U0:=maxLeft
 set A0:R:=max (U0^4) (exp (3000*log Cδ/η))
 set X0:ℕ:=max 25 (Nat.ceil (exp A0)+1)
 refine ⟨X0,maxLeft,λ X hX s D_log N_log hs gf ot hND hD2 su↦ ?_⟩
 intro σ c7
 set A:R:=log (X:R)
 have sb:(0:R) < (X:R):=Zm.mpr (by omega)
 have a09:exp A0 ≤ (X:R):=by
  have h1:exp A0 ≤ (Nat.ceil (exp A0):R):=Wd _
  have h2:(Nat.ceil (exp A0):R) ≤ (X:R):=by exact_mod_cast (by omega:Nat.ceil (exp A0) ≤ X)
  linarith
 have b80:A0 ≤ A:=by
  rw [show A0=log (exp A0) from (log_exp A0).symm]
  exact Qv (exp_pos A0) a09
 have h15:U0^4 ≤ A:=maxLeft.trans b80
 have gh:160000 ≤ A:=by
  have h2:(400:R) ≤ U0^2:=by nlinarith
  have h4:(160000:R) ≤ U0^4:=by nlinarith
  linarith
 have g5:1000 ≤ A:=by linarith
 set u:R:=Real.sqrt (Real.sqrt A)
 have y7:0 < u:=X3.mpr (X3.mpr (by linarith))
 have hu4:u^4=A:=by
  have h1:u^2=Real.sqrt A:=X7 (ZM A)
  calc
   u^4=(u^2)^2:=by ring
   _ = Real.sqrt A^2:=by rw [h1]
   _ = A:=X7 (by linarith)
 have qb:U0 ≤ u:=by
  by_contra d4;push Not at d4
  have h4:u^4 < U0^4:=pow_lt_pow_left₀ d4 y7.le (by norm_num)
  linarith
 have cj:10 ≤ u:=by linarith
 have c02:100/η ≤ u:=(Qw maxLeft maxRight).trans qb
 have c03:32/δ ≤ u:=(Qw maxRight maxRight).trans qb
 have ri:log A=4*log u:=by rw [← hu4,log_pow];ring
 have t3:0 < log A:=X9 (by linarith)
 have rh:log A ≤ 4*u:=by
  rw [ri];linarith [Real.log_le_sub_one_of_pos y7]
 have pg:1 ≤ σ:=maxLeft
 have i7:0 < σ:=by linarith
 have oh:0 < c7:=Wu (by linarith) (by positivity)
 have t5:1 ≤ 1+2*Real.sqrt (22*A/c7):=by linarith [ZM (22*A/c7)]
 have jy:σ ≤ 100*A:=by
  apply max_le (by linarith only [g5])
  rw [div_le_iff₀ (Qi (X9 (by norm_num:(1:R) < 2)) gf)]
  have a68:(52/100:R) ≤ log 2:=by linarith only [Wq]
  nlinarith only [su,gf,a68,g5]
 have f48:log (252*σ^2) ≤ (η/3)*A:=by
  have h1:252*σ^2 ≤ A^4:=by
   have g6:252*σ^2 ≤ 2520000*A^2:=by
    have f5:σ^2 ≤ (100*A)^2:=pow_le_pow_left₀ i7.le jy 2
    have hr:(100*A)^2=10000*A^2:=by ring
    linarith only [f5,hr]
   have sy:(2520000:R) ≤ A^2:=by nlinarith only [gh]
   have h1b:2520000*A^2 ≤ A^4:=by
    rw [show A^4=A^2*A^2 by ring]
    exact mlr sy (Q4 A)
   exact g6.trans h1b
  have h2:log (252*σ^2) ≤ 4*log A:=by
   calc
    log (252*σ^2) ≤ log (A^4):=Qv (Z9 (by norm_num) (QU i7)) h1
    _ = 4*log A:=by rw [log_pow];ring
  have h3:16*u ≤ (η/3)*A:=by
   rw [← hu4]
   have hηu:100 ≤ u*η:=(div_le_iff₀ hη).mp c02
   have g3:100 ≤ u^2:=by nlinarith only [cj]
   have u0:1000 ≤ u^3:=by nlinarith only [cj,g3]
   have g2:100*u^3 ≤ (u*η)*u^3:=mlr hηu (QA y7.le 3)
   have e7:16*u ≤ 100/3*u^3:=by nlinarith only [cj,g3,u0]
   have hr:(u*η)*u^3/3=(η/3)*u^4:=by ring
   linarith only [g2,e7,hr]
  linarith only [h2,rh,h3]
 have g46:(4*(s:R))*log      (1+2*Real.sqrt (22*A/c7))    ≤ (2*η/3)*A:=by
  by_cases ds:(s:R) ≤ δ*A/log A
  ·
   have a97:1+2*Real.sqrt      (22*A/c7)    ≤ A^8:=by
    have g22:22*A/c7 ≤ 440000000*A*σ^6:=by
     dsimp [c7]
     rw [Wo,div_le_iff₀ (by linarith only [hD2]:(0:R) < D_log)]
     calc
      22*A*(40000000*σ^6)=440000000*A*σ^6*2:=by ring
      _ ≤ 440000000*A*σ^6*D_log :=
       mll hD2 (Q6 (Q6 (by norm_num) (by linarith only [g5])) (QA i7.le 6))
    have f5:Real.sqrt  (22*A/c7)    ≤ 21000*A*σ^3:=by
     calc
      Real.sqrt (22*A/c7) ≤ Real.sqrt (440000000*A*σ^6):=ZI g22
      _ ≤ Real.sqrt ((21000*A*σ^3)^2):=ZI (by
        calc
         440000000*A*σ^6 ≤ 441000000*A^2*σ^6 :=
           mlr (by nlinarith only [g5]) (QA i7.le 6)
         _ = (21000*A*σ^3)^2:=by ring)
      _ = 21000*A*σ^3 :=
       sqrt_sq (Q6 (Q6 (by norm_num) (by linarith only [g5])) (QA i7.le 3))
    have a69:1+2*Real.sqrt (22*A/c7) ≤ 50000*A*σ^3:=by
     have b90:(1:R) ≤ σ^3:=one_le_pow₀ pg
     have g2:1 ≤ A*σ^3:=by nlinarith only [g5,b90]
     linarith only [f5,g2]
    have hσ3:σ^3 ≤ (100*A)^3:=pow_le_pow_left₀ i7.le jy 3
    have sy:(160000:R)^2 ≤ A^2:=pow_le_pow_left₀ (by norm_num) gh 2
    have hA4:(50000*100^3:R) ≤ A^4:=by nlinarith only [sy]
    have h1:50000*A*σ^3 ≤ 50000*100^3*A^4:=by
     have g9:=mll hσ3 (Q6 (by norm_num) (by linarith only [g5]):(0:R) ≤ 50000*A)
     have hr:50000*A*(100*A)^3=50000*100^3*A^4:=by ring
     linarith only [g9,hr]
    have h2:50000*100^3*A^4 ≤ A^8:=by
     rw [show A^8=A^4*A^4 by ring]
     exact mlr hA4 (QA (by linarith only [g5]) 4)
    linarith only [a69,h1,h2]
   have fn:log (1+2*Real.sqrt (22*A/c7)) ≤ 8*log A:=by
    calc
     log (1+2*Real.sqrt (22*A/c7)) ≤ log (A^8):=Qv (by linarith only [t5]) a97
     _ = 8*log A:=by rw [log_pow];ring
   calc
    (4*(s:R))*log (1+2*Real.sqrt (22*A/c7))
     ≤ (4*(δ*A/log A))*(8*log A) :=
      Qt         (by linarith only [ds]) fn (Qr         t5)
       (Q6 (by norm_num) (Z3 (Q6 q0.le (by linarith only [g5])) t3.le))
    _ = 32*δ*A:=by field_simp [t3.ne'];ring
    _ ≤ (2*η/3)*A:=by nlinarith only [c69,hη,g5]
  push Not at ds
  have hδu:32 ≤ u*δ:=(div_le_iff₀ q0).mp c03
  have ql:u ≤ (s:R)/2:=by
   have h1:δ*A/(4*u) ≤ δ*A/log A :=
    div_le_div_of_nonneg_left (Q6 q0.le (by linarith only [g5])) t3 rh
   have h2:2*u ≤ δ*A/(4*u):=by
    rw [le_div_iff₀ (Z9 (by norm_num) y7),← hu4]
    have g3:100 ≤ u^2:=by nlinarith only [cj]
    have g2:32*u^3 ≤ (u*δ)*u^3:=mlr hδu (QA y7.le 3)
    have e7:8*u^2 ≤ 32*u^3:=by nlinarith only [cj,g3]
    have hr:(u*δ)*u^3=δ*u^4:=by ring
    linarith only [g2,e7,hr]
   linarith only [ds,h1,h2]
  have yu:4 ≤ s:=by
   have:(20:R) ≤ (s:R):=by linarith
   exact_mod_cast (by linarith:(4:R) ≤ (s:R))
  have uj:log A/4 ≤ log ((s:R)/2):=by
   rw [ri,show 4*log u/4=log u by ring]
   exact Qv y7 ql
  have b71:(δ/8)*A ≤ N_log:=by
   have h1:=ot yu
   have g6:δ*A/(2*log A)=(δ*A/log A)/2:=by ring
   have h2:(δ*A/(2*log A))*(log A/4) ≤ ((s:R)/2)*log ((s:R)/2) :=
    Qt (by linarith only [ds,g6]) uj (by positivity) (by positivity)
   have h3:(δ*A/(2*log A))*(log A/4)=(δ/8)*A:=by
    field_simp [t3.ne'];ring
   linarith only [h1,h2,h3]
  have f24:(δ/8)*A ≤ D_log:=b71.trans hND
  have te:σ ≤ 416/δ:=by
   apply max_le (by rw [le_div_iff₀ q0];linarith only [c70])
   rw [div_le_iff₀ (Qi (X9 (by norm_num:(1:R) < 2)) gf)]
   have h18:(416/δ)*((δ/8)*A)=52*A:=by field_simp [q0.ne'];ring
   have g9:=mll b71 (Z3 (by norm_num) q0.le:(0:R) ≤ 416/δ)
   linarith only [su,h18,g9]
  have e33:(s:R) ≤ 416*A/log A:=by
   have h1:=ot yu
   have h2:((s:R)/2)*(log A/4) ≤ 52*A:=by
    have g9:=mll uj (Z3 (Qj s) (by norm_num):(0:R) ≤ (s:R)/2)
    linarith only [h1,hND,su,g9]
   rw [le_div_iff₀ t3];linarith only [h2]
  have tn:1+2*Real.sqrt (22*A/c7) ≤ Cδ:=by
   dsimp [Cδ];apply Qu (le_refl 1);apply mll _ (by norm_num)
   apply ZI
   dsimp [c7]
   rw [Wo,div_le_iff₀ (by linarith:(0:R) < D_log)]
   have hσ6:σ^6 ≤ (416/δ)^6:=pow_le_pow_left₀ i7.le te 6
   have h1:22*A*(40000000*σ^6) ≤ 880000000*A*(416/δ)^6:=by
    have:=mll hσ6 (by positivity:(0:R) ≤ 880000000*A)
    linarith
   have h2:880000000*A*(416/δ)^6=880000000*(8/δ)*(416/δ)^6*((δ/8)*A):=by
    field_simp [q0.ne']
   have h3:=mll f24 (by positivity:(0:R) ≤ 880000000*(8/δ)*(416/δ)^6)
   linarith
  have fn:log (1+2*Real.sqrt (22*A/c7)) ≤ log Cδ :=
   Qv (by linarith) tn
  have a67:3000*log Cδ/η ≤ log A:=by
   have h1:exp (3000*log Cδ/η) ≤ A:=maxRight.trans b80
   rw [show 3000*log Cδ/η=log (exp (3000*log Cδ/η)) from (log_exp _).symm]
   exact Qv (exp_pos _) h1
  calc
   (4*(s:R))*log (1+2*Real.sqrt (22*A/c7))
    ≤ (4*(416*A/log A))*log Cδ :=
     Qt (by linarith) fn (Qr t5) (by positivity)
   _ = (1664*log Cδ/log A)*A:=by ring
   _ ≤ (2*η/3)*A:=by
     apply mlr _ (by linarith)
     rw [div_le_iff₀ t3]
     have h1:3000*log Cδ ≤ η*log A:=by
      have:=(div_le_iff₀ hη).mp a67;linarith
     linarith
 have c30:252*σ^2*(1+2*Real.sqrt (22*A/c7))^(2*s+2) ≤
   252*σ^2*(1+2*Real.sqrt (22*A/c7))^(4*s) :=
  mll (pow_le_pow_right₀ t5 (by omega)) (by positivity)
 have a70:0 < 252*σ^2*(1+2*Real.sqrt (22*A/c7))^(4*s):=by positivity
 have a66:log (252*σ^2*(1+2*Real.sqrt (22*A/c7))^(4*s)) ≤ η*A:=by
  rw [QY (by positivity) (by positivity),log_pow];push_cast;linarith
 have c38:252*σ^2*(1+2*Real.sqrt (22*A/c7))^(4*s) ≤ (X:R)^η:=by
  rw [Real.rpow_def_of_pos sb,QX A η]
  exact (XX a70).mp a66
 exact c30.trans c38
end Erdos1109R2H1
private theorem konyaginStep1 : OMA.R_Erdos1109_erdos_1109_variants_konyagin_upper_R2.H1:=by
 classical
 open Erdos1109R2H1 in
 intro η hη
 obtain ⟨X0,d77,v8⟩:=L30 η hη
 rw [Filter.eventually_atTop]
 refine ⟨X0,λ X hX D hD p7 U hU↦ ?_⟩
 by_cases e3:U=∅
 ·
  rw [e3,Finset.card_empty,Nat.cast_zero]
  exact XC (Qj X) η
 obtain ⟨p0,g26⟩:=Finset.nonempty_iff_ne_empty.mpr e3
 obtain ⟨_,g27,e69⟩:=hU p0 g26
 have hpl:=L43 D p0 (g27 0).1.ne_zero e69
 set E1:Z:=D 0 3*D 1 2
 set E2:Z:=D 0 2*D 1 3
 have hE₁:E1≠0:=QP (p7 0 3 (by decide)) (p7 1 2 (by decide))
 have hE₂:E2≠0:=QP (p7 0 2 (by decide)) (p7 1 3 (by decide))
 have e12:E1≠E2:=fun h=>QP (p7 0 1 (by decide)) (p7 2 3 (by decide)) (by linear_combination hpl-h)
 obtain ⟨d,e1,e2,rt,cy,fr,q7⟩:=L11 E1 E2 hE₁ hE₂
 have a4:e1≠0:=fun h=>hE₁ (by rw [cy,h,mul_zero])
 have a5:e2≠0:=fun h=>hE₂ (by rw [fr,h,mul_zero])
 have a3:e1≠e2:=fun h=>e12 (by rw [cy,fr,h])
 have kx:(d:ℚ)≠0:=Ze.mpr rt.ne'
 have e13:(E1:ℚ)≠0:=Zo.mpr hE₁
 have e09:(E2:ℚ)≠0:=Zo.mpr hE₂
 have b76:(E1:ℚ)≠(E2:ℚ):=fun h=>e12 (Qo h)
 have b4:(e1:ℚ)≠0:=Zo.mpr a4
 have c8:(e2:ℚ)≠0:=Zo.mpr a5
 have b7:(e1:ℚ)≠(e2:ℚ):=fun h=>a3 (Qo h)
 have oj:L179 (((d:ℚ)⁻¹)^2*(E1:ℚ)) (((d:ℚ)⁻¹)^2*(E2:ℚ))=L179 (e1:ℚ) (e2:ℚ):=by
  have h1:((d:ℚ)⁻¹)^2*(E1:ℚ)=(e1:ℚ):=by rw [cy];push_cast;field_simp [kx]
  have h2:((d:ℚ)⁻¹)^2*(E2:ℚ)=(e2:ℚ):=by rw [fr];push_cast;field_simp [kx]
  rw [h1,h2]
 let toPt:(Fin 4→ℕ)→(RatPoint e1 e2):=fun p =>
  if hp:p∈U then
   let kg:=L65 D p7 hpl p (λ i↦ (hU p hp).2.1 i |>.1) (hU p hp).2.2
   L111 oj (L151 e13 e09 b76 (Xn kx) (.some _ _ kg))
  else 0
 have yp:Set.InjOn toPt U:=by
  intro p hp q hq b3
  have bq:p∈U:=mem_coe.mp hp
  have qp:q∈U:=mem_coe.mp hq
  dsimp [toPt] at b3;rw [Zf bq,Zf qp] at b3
  have a04:∀ {W1 W2:WeierstrassCurve.Affine ℚ} (h:W1=W2),Injective (L111 h):=fun h=>by
   subst h;exact λ _ _ h↦ h
  have t0:=L50 e13 e09 b76 (Xn kx) (a04 oj b3)
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at t0
  have f25:((D 0 2*D 0 3:Z):ℚ)≠0:=Zo.mpr (QP (p7 0 2 (by decide)) (p7 0 3 (by decide)))
  have hx:((p 1:ℚ)^2/(p 0:ℚ)^2)=((q 1:ℚ)^2/(q 0:ℚ)^2):=by
   have h1:=t0.1
   rw [mul_div_assoc,mul_div_assoc] at h1
   exact mul_left_cancel₀ f25 h1
  have d18:(p 0:ℚ)≠0:=Ze.mpr ((hU p bq).2.1 0).1.ne_zero
  have d11:(q 0:ℚ)≠0:=Ze.mpr ((hU q qp).2.1 0).1.ne_zero
  have a91:((p 1:ℚ)*(q 0:ℚ))^2=((q 1:ℚ)*(p 0:ℚ))^2:=by
   have h1:=(div_eq_div_iff (Zi 2 d18) (Zi 2 d11)).mp hx
   linear_combination h1
  have a92:(p 1*q 0)^2=(q 1*p 0)^2:=by exact_mod_cast a91
  have v6:p 1*q 0=q 1*p 0:=Xe (by norm_num:2≠0) a92
  have d62:Nat.Coprime (p 1) (p 0) :=
   (ZS ((hU p bq).2.1 1).1 ((hU p bq).2.1 0).1).mpr (λ h↦ by have:=(hU p bq).1 h;omega)
  have d61:Nat.Coprime (q 1) (q 0) :=
   (ZS ((hU q qp).2.1 1).1 ((hU q qp).2.1 0).1).mpr (λ h↦ by have:=(hU q qp).1 h;omega)
  have ke:p 0=q 0:=ZY
   (d62.symm.dvd_of_dvd_mul_left ⟨q 1,by linarith⟩)
   (d61.symm.dvd_of_dvd_mul_left ⟨p 1,by linarith⟩)
  have ff:p 1=q 1:=Nat.eq_of_mul_eq_mul_right ((hU p bq).2.1 0).1.pos (by rw [← ke] at v6;exact v6)
  have ag:∀ k:Fin 4,p k=q k:=fun k=>by
   fin_cases k
   · exact ke
   · exact ff
   have rr:=(hU p bq).2.2 0 1 2;have a79:=(hU q qp).2.2 0 1 2
   rw [ke,ff] at rr
   have f5:((p 2:Z)^2-(q 2:Z)^2)*D 0 1=0:=by linear_combination rr-a79
   have a48:(p 2:Z)^2=(q 2:Z)^2:=Qq.mp ((Z5.mp f5).resolve_right (p7 0 1 (by decide)))
   have a47:p 2^2=q 2^2:=by exact_mod_cast a48
   exact Xe (by norm_num:2≠0) a47
   have rr:=(hU p bq).2.2 0 1 3;have a79:=(hU q qp).2.2 0 1 3
   rw [ke,ff] at rr
   have f5:((p 3:Z)^2-(q 3:Z)^2)*D 0 1=0:=by linear_combination rr-a79
   have a48:(p 3:Z)^2=(q 3:Z)^2:=Qq.mp ((Z5.mp f5).resolve_right (p7 0 1 (by decide)))
   have a47:p 3^2=q 3^2:=by exact_mod_cast a48
   exact Xe (by norm_num:2≠0) a47
  exact funext ag
 have va:25 ≤ X:=Qw d77 hX
 have sb:(0:R) < (X:R):=Zm.mpr (by omega)
 have f49:3 ≤ log (X:R):=by
  have:exp 3 ≤ (X:R):=by
   have h1:exp 1 < 2.72:=Wr.trans (by norm_num)
   have j2:0 < exp 1:=exp_pos 1
   have h3:exp 3 < 25:=by
    rw [show (3:R)=1+1+1 by norm_num,Real.exp_add,Real.exp_add]
    have h2:exp 1*exp 1 < 2.72*2.72:=mul_lt_mul'' h1 h1 j2.le j2.le
    nlinarith
   have h2:(25:R) ≤ (X:R):=by exact_mod_cast va
   linarith
  exact (XY sb).mpr this
 have f50:1 ≤ log (X:R):=by linarith
 have a19:E1.natAbs ≤ X^8:=by
  dsimp [E1];rw [natAbs_mul]
  calc
   (D 0 3).natAbs*(D 1 2).natAbs ≤ X^4*X^4:=QG (hD 0 3).2 (hD 1 2).2
   _ = X^8:=by ring
 have e10:E2.natAbs ≤ X^8:=by
  dsimp [E2];rw [natAbs_mul]
  calc
   (D 0 2).natAbs*(D 1 3).natAbs ≤ X^4*X^4:=QG (hD 0 2).2 (hD 1 3).2
   _ = X^8:=by ring
 have c52:(E1-E2).natAbs ≤ X^8:=by
  have b3:E1-E2=-(D 0 1*D 2 3):=by linear_combination hpl
  rw [b3,natAbs_neg,natAbs_mul]
  calc
   (D 0 1).natAbs*(D 2 3).natAbs ≤ X^4*X^4:=QG (hD 0 1).2 (hD 2 3).2
   _ = X^8:=by ring
 have nn:1 ≤ d^2:=Qk (Zi 2 rt.ne')
 have zt:e1.natAbs ≤ X^8:=by
  have h1:E1.natAbs=d^2*e1.natAbs:=by rw [cy,natAbs_mul,natAbs_pow,natAbs_natCast]
  calc
   e1.natAbs=1*e1.natAbs:=(Zs _).symm
   _ ≤ d^2*e1.natAbs:=ZL _ nn
   _ = E1.natAbs:=h1.symm
   _ ≤ X^8:=a19
 have zs:e2.natAbs ≤ X^8:=by
  have h1:E2.natAbs=d^2*e2.natAbs:=by rw [fr,natAbs_mul,natAbs_pow,natAbs_natCast]
  calc
   e2.natAbs=1*e2.natAbs:=(Zs _).symm
   _ ≤ d^2*e2.natAbs:=ZL _ nn
   _ = E2.natAbs:=h1.symm
   _ ≤ X^8:=e10
 have c37:(e1-e2).natAbs ≤ X^8:=by
  have h1:(E1-E2).natAbs=d^2*(e1-e2).natAbs:=by
   rw [show E1-E2=(d:Z)^2*(e1-e2) by rw [cy,fr];ring,natAbs_mul,natAbs_pow,natAbs_natCast]
  calc
   (e1-e2).natAbs=1*(e1-e2).natAbs:=(Zs _).symm
   _ ≤ d^2*(e1-e2).natAbs:=ZL _ nn
   _ = (E1-E2).natAbs:=h1.symm
   _ ≤ X^8:=c52
 have e96:d^2 ≤ X^8:=by
  have h1:E1.natAbs=d^2*e1.natAbs:=by rw [cy,natAbs_mul,natAbs_pow,natAbs_natCast]
  have g65:1 ≤ e1.natAbs:=natAbs_pos.mpr a4
  calc
   d^2=d^2*1:=(mul_one _).symm
   _ ≤ d^2*e1.natAbs:=Wj _ g65
   _ = E1.natAbs:=h1.symm
   _ ≤ X^8:=a19
 set S:=U.image toPt
 have c46:S.card=U.card:=card_image_of_injOn yp
 have c47:∀     Q∈S,canH Q ≤ 22*log (X:R):=by
  intro Q hQ;obtain ⟨p,bq,rfl⟩:=QC.mp hQ
  have z8:=L13 a4 a5 a3 (toPt p)
  set M:R:=max 2 (max (e1.natAbs:R) (e2.natAbs:R))
  have b74:M ≤ (X:R)^8:=by
   apply max_le
   ·
    have g86:(25:R) ≤ (X:R):=by exact_mod_cast va
    have aw:=pow_le_pow_left₀ (by norm_num:(0:R) ≤ 25) g86 8
    linarith
   · exact max_le (by exact_mod_cast zt) (by exact_mod_cast zs)
  have g47:log M ≤ 8*log (X:R):=by
   calc
    log M ≤ log ((X:R)^8):=Qv (Qi (by norm_num) maxLeft) b74
    _ = 8*log (X:R):=by rw [log_pow];ring
  have h40:L173 (toPt p) ≤ 10*log (X:R):=by
   dsimp [toPt];rw [Zf bq,L151,AddMonoidHom.coe_mk,ZeroHom.coe_mk,L62]
   dsimp [L173,L175]
   set numZ:Z:=(D 0 2*D 0 3)*(p 1:Z)^2
   set denN:ℕ:=d^2*(p 0)^2
   have ft:0 < denN:=Z9 (Q0 rt 2) (Q0 ((hU p bq).2.1 0).1.pos 2)
   have df:((d:ℚ)⁻¹)^2*(((D 0 2*D 0 3:Z):ℚ)*(p 1:ℚ)^2/(p 0:ℚ)^2) =
     (numZ:ℚ)/(denN:ℚ):=by
    dsimp [numZ,denN];push_cast;field_simp [kx,Ze.mpr ((hU p bq).2.1 0).1.ne_zero]
   rw [df]
   set q:=(numZ:ℚ)/(denN:ℚ)
   have dt:q.num*(denN:Z)=numZ*(q.den:Z):=by
    have h1:(q.num:ℚ)/(q.den:ℚ)=(numZ:ℚ)/(denN:ℚ):=Qm q
    have h2:=(div_eq_div_iff (Ze.mpr q.den_pos.ne') (Ze.mpr ft.ne')).mp h1
    exact_mod_cast h2
   have qo:q.den ≤ denN:=by
    have jq:q.den∣denN:=by
     have h1:(q.den:Z)∣q.num*(denN:Z):=⟨numZ,by linarith⟩
     have h2:q.den∣q.num.natAbs*denN:=by
      have:=natCast_dvd.mp h1;rwa [natAbs_mul,natAbs_natCast] at this
     exact q.reduced.symm.dvd_of_dvd_mul_left h2
    exact le_of_dvd ft jq
   have a52:q.num.natAbs ≤ numZ.natAbs:=by
    have h1:q.num.natAbs*denN=numZ.natAbs*q.den:=by
     have:=congrArg natAbs dt;simpa only [natAbs_mul,natAbs_natCast] using this
    have h2:q.num.natAbs*denN ≤ numZ.natAbs*denN:=by
     rw [h1];exact Wj _ qo
    exact XO h2 ft
   have a59:numZ.natAbs ≤ X^10:=by
    dsimp [numZ];rw [natAbs_mul,natAbs_mul,natAbs_pow,natAbs_natCast]
    calc
     (D 0 2).natAbs*(D 0 3).natAbs*p 1^2 ≤ X^4*X^4*X^2 :=
       QG (QG (hD 0 2).2 (hD 0 3).2) (Qx ((hU p bq).2.1 1).2 2)
     _ = X^10:=by ring
   have a87:denN ≤ X^10:=by
    dsimp [denN]
    calc
     d^2*p 0^2 ≤ X^8*X^2:=QG e96 (Qx ((hU p bq).2.1 0).2 2)
     _ = X^10:=by ring
   have go:max (q.num.natAbs:R) (q.den:R) ≤ (X:R)^10 :=
    max_le (by exact_mod_cast a52.trans a59) (by exact_mod_cast qo.trans a87)
   calc
    log (max (q.num.natAbs:R) (q.den:R))
     ≤ log ((X:R)^10):=Qv (Qi (Zm.mpr q.den_pos) maxRight) go
    _ = 10*log (X:R):=by rw [log_pow];ring
  have h1:=(ZR.mp z8).2
  linarith
 have gy:=L81 a4 a5 a3 q7 (R_sq:=22*log (X:R)) (by linarith) S c47
 rw [c46] at gy
 set S_bad:=(L163 e1 e2).natAbs.primeFactors
 set D_log:=log ((L163 e1 e2).natAbs:R)
 set N_log:=∑ p∈S_bad,log (p:R)
 have s3:(L163 e1 e2).natAbs≠0:=by
  rw [natAbs_ne_zero];dsimp [L163]
  exact QP (QP (QP (by norm_num) (Zi 2 a4)) (Zi 2 a5))
   (Zi 2 (ZT.mpr a3))
 have mh:2∈S_bad:=mem_primeFactors.mpr ⟨prime_two,by
  have sv:(L163 e1 e2).natAbs=2*(8*e1.natAbs^2*e2.natAbs^2*(e1-e2).natAbs^2):=by
   dsimp [L163];simp only [natAbs_mul,natAbs_pow];ring
  rw [sv];exact ZG _ _,s3⟩
 have q9:1 ≤ S_bad.card:=card_pos.mpr ⟨2,mh⟩
 have gf:log 2 ≤ N_log:=Wy (f:=fun p:ℕ=>log (p:R))
  (λ p hp↦ Qr (by exact_mod_cast (prime_of_mem_primeFactors hp).one_lt.le)) mh
 have ot:4 ≤ S_bad.card→((S_bad.card:R)/2)*log ((S_bad.card:R)/2) ≤ N_log:=fun h4 =>
  L46 S_bad (λ p hp↦ (prime_of_mem_primeFactors hp).one_lt.le) h4
 have hND:N_log ≤ D_log:=by
  have jp:=QO s3
  have e15:((L163 e1 e2).natAbs:R)=∏ p∈S_bad,((p:R)^vN p (L163 e1 e2).natAbs):=by
   have h1:(L163 e1 e2).natAbs=∏ p∈S_bad,p^vN p (L163 e1 e2).natAbs:=by
    conv_lhs=>rw [← jp]
    rw [Finsupp.prod];apply XJ (by ext p;simp [S_bad,XQ])
    intro p hp;rw [ZF _ (prime_of_mem_primeFactors hp)]
   exact_mod_cast h1
  dsimp [D_log,N_log]
  rw [e15,log_prod (λ p hp↦ Zi _ (Ze.mpr (prime_of_mem_primeFactors hp).ne_zero))]
  refine Qs λ p hp↦ ?_
  rw [log_pow]
  have hvp:1 ≤ vN p (L163 e1 e2).natAbs :=
   have:Fact p.Prime:=⟨prime_of_mem_primeFactors hp⟩
   ord_pos_of_dvd s3 (Nat.dvd_of_mem_primeFactors hp)
  have g03:(1:R) ≤ (vN p (L163 e1 e2).natAbs:R):=by exact_mod_cast hvp
  have ui:0 ≤ log (p:R):=Qr (by exact_mod_cast (prime_of_mem_primeFactors hp).one_lt.le)
  nlinarith only [g03,ui]
 have hD2:2 ≤ D_log:=by
  have vf:16 ≤ (L163 e1 e2).natAbs:=by
   have sv:(L163 e1 e2).natAbs=16*(e1.natAbs^2*e2.natAbs^2*(e1-e2).natAbs^2):=by
    dsimp [L163];simp only [natAbs_mul,natAbs_pow];ring
   have b6:1 ≤ e1.natAbs^2*e2.natAbs^2*(e1-e2).natAbs^2 :=
    Qk                 (QP          (QP          (Zi          2 (natAbs_ne_zero.mpr a4))
     (Zi 2 (natAbs_ne_zero.mpr a5))) (Zi 2 (natAbs_ne_zero.mpr (ZT.mpr a3))))
   rw [sv];exact Nat.le_mul_of_pos_right 16 b6
  have h16:exp 2 ≤ 16:=by
   have he:exp 1 < 3:=Wr.trans (by norm_num)
   rw [show (2:R)=1+1 by norm_num,Real.exp_add];nlinarith only [he,exp_pos 1]
  exact (XY (Zm.mpr (by omega))).mpr (h16.trans (by exact_mod_cast vf))
 have su:D_log   ≤ 52*log (X:R):=by
  have f23:(L163 e1 e2).natAbs ≤ X^52:=by
   have sv:(L163 e1 e2).natAbs=16*e1.natAbs^2*e2.natAbs^2*(e1-e2).natAbs^2:=by
    dsimp [L163];simp only [natAbs_mul,natAbs_pow];norm_num
   rw [sv]
   have h16:16 ≤ X^4:=Qw (by norm_num:16 ≤ 2^4) (Qx (by omega) 4)
   calc
    16*e1.natAbs^2*e2.natAbs^2*(e1-e2).natAbs^2
     ≤ X^4*(X^8)^2*(X^8)^2*(X^8)^2 :=
      QG             (QG             (QG             h16 (Qx                  zt 2))
       (Qx zs 2)) (Qx c37 2)
    _ = X^52:=by ring
  calc
   D_log ≤ log ((X:R)^52):=Qv (Zm.mpr (Qk s3)) (by exact_mod_cast f23)
   _ = 52*log (X:R):=by rw [log_pow];ring
 exact gy.trans (v8 X hX S_bad.card D_log N_log q9 gf ot hND hD2 su)

end

section
open Real (cos pi_pos sin)
open Finset (mul_sum sum_congr sum_le_sum)
open Complex (conj_ofReal continuous_im continuous_re exp imCLM normSq_apply normSq_eq_norm_sq reCLM re_sum)
open Function (onFun)
open Finset

private lemma integral_cos_two_pi_int (k : ℤ) :
    ∫ t in (0 : ℝ)..1, cos (2 * Real.pi * (k : ℝ) * t) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [Qa     hk]
    have hc : 2 * Real.pi * (k : ℝ) ≠ 0 := by
      have hk' : (k : ℝ) ≠ 0 := Zo.mpr hk
      exact QP (QP Qh Real.pi_ne_zero) hk'
    have rs     : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (λ x : ℝ ↦ sin (2 * Real.pi * (k : ℝ) * x) / (2 * Real.pi * (k : ℝ)))
          (cos (2 * Real.pi * (k : ℝ) * t)) t := by
      intro t _
      have h1 : HasDerivAt (λ x : ℝ ↦ 2 * Real.pi * (k : ℝ) * x) (2 * Real.pi * (k : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * (k : ℝ))
      have h2 := (Real.hasDerivAt_sin (2 * Real.pi * (k : ℝ) * t)).comp t h1
      have h3 := h2.div_const (2 * Real.pi * (k : ℝ))
      simpa [mul_div_cancel_right₀ _ hc] using h3
    have hint : IntervalIntegrable (λ t : ℝ ↦ cos (2 * Real.pi * (k : ℝ) * t))
        MeasureTheory.volume 0 1 := by
      exact (Xv.comp (Qz.mul XS)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt rs hint]
    have e50 : sin (2 * Real.pi * (k : ℝ)) = 0 := by
      have g80 : 2 * Real.pi * (k : ℝ) = ((2 * k : ℤ) : ℝ) * Real.pi := by
        push_cast
        ring
      rw [g80]
      exact Real.sin_int_mul_pi (2 * k)
    simp [e50]

private lemma integral_norm_exp_sum_sq (A : Finset ℕ) (c : ℕ) (r : ℕ → ℝ) :
    ∫ t in (0 : ℝ)..1,
      ‖∑ a ∈ A, (r a : ℂ) * exp (2 * Real.pi * Complex.I * (((a : ℝ) - (c : ℝ)) * t))‖ ^ 2 =
      ∑ a ∈ A, r a ^ 2 := by
  have cz      : ∀ t : ℝ,
      ‖∑ a ∈ A, (r a : ℂ) * exp (2 * Real.pi * Complex.I * (((a : ℝ) - (c : ℝ)) * t))‖ ^ 2 =
      ∑ a ∈ A, ∑ b ∈ A,
        (r a * r b) * cos (2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * t) := by
    intro t
    set z : ℂ := ∑ a ∈ A, (r a : ℂ) * exp (2 * Real.pi * Complex.I * (((a : ℝ) - (c : ℝ)) * t))
    have f5 : ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, normSq_eq_norm_sq]
    rw [f5]
    have g9   : z * starRingEnd ℂ z =
        ∑ a ∈ A, ∑ b ∈ A,
          ((r a * r b : ℝ) : ℂ) *
            exp (Complex.I * ((2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * t : ℝ) : ℂ)) := by
      simp only [z, map_sum, Finset.sum_mul_sum]
      refine Qc rfl λ a _ ↦ Qc rfl λ b _ ↦ ?_
      rw [map_mul, conj_ofReal, ← Complex.exp_conj]
      have e99 : starRingEnd ℂ (2 * Real.pi * Complex.I * (((b : ℝ) - (c : ℝ)) * t)) =
          -(2 * Real.pi * Complex.I * (((b : ℝ) - (c : ℝ)) * t)) := by
        simp only [map_mul, map_sub, map_ofNat, conj_ofReal, Complex.conj_I]
        ring
      rw [e99]
      calc
        (r a : ℂ) * exp (2 * Real.pi * Complex.I * (((a : ℝ) - (c : ℝ)) * t)) *
            ((r b : ℂ) * exp (-(2 * Real.pi * Complex.I * (((b : ℝ) - (c : ℝ)) * t))))
          = ((r a : ℂ) * (r b : ℂ)) *
              (exp (2 * Real.pi * Complex.I * (((a : ℝ) - (c : ℝ)) * t)) *
                exp (-(2 * Real.pi * Complex.I * (((b : ℝ) - (c : ℝ)) * t)))) := by ring
        _ = ((r a * r b : ℝ) : ℂ) *
              exp (2 * Real.pi * Complex.I * (((a : ℝ) - (c : ℝ)) * t) +
                -(2 * Real.pi * Complex.I * (((b : ℝ) - (c : ℝ)) * t))) := by
              rw [Complex.ofReal_mul, ← Complex.exp_add]
        _ = ((r a * r b : ℝ) : ℂ) *
              exp (Complex.I * ((2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * t : ℝ) : ℂ)) := by
              congr 2
              push_cast
              ring
    rw [g9, re_sum]
    refine Qc rfl λ a _ ↦ ?_
    rw [re_sum]
    refine Qc rfl λ b _ ↦ ?_
    rw [Complex.re_ofReal_mul]
    have hre : (exp (Complex.I * ((2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * t : ℝ) : ℂ))).re =
        cos (2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * t) := by
      rw [QX, Complex.exp_ofReal_mul_I_re]
    rw [hre]
  simp_rw [cz]
  rw [intervalIntegral.integral_finsetSum]
  · refine Qc        rfl λ   a ha ↦  ?_
    rw [intervalIntegral.integral_finsetSum]
    · have dn    : ∀ b ∈ A,
          (∫ t in (0 : ℝ)..1,
            (r a * r b) * cos (2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * t)) =
          if b = a then r a ^ 2 else 0 := by
        intro b _
        rw [intervalIntegral.integral_const_mul, integral_cos_two_pi_int ((a : ℤ) - (b : ℤ))]
        by_cases ma : b = a
        · subst ma
          simp [sq]
        · have a8 : (a : ℤ) - (b : ℤ) ≠ 0 := by omega
          rw [Qa a8, Qa ma, mul_zero]
      rw [Qc rfl dn]
      simp [ha]
    · intro b _
      exact (Qz.mul
        (Xv.comp (Qz.mul XS))).intervalIntegrable 0 1
  · intro a _
    exact (continuous_finsetSum A λ b _ ↦
      Qz.mul
        (Xv.comp (Qz.mul XS))).intervalIntegrable 0 1

private lemma gallagher_sobolev (g g' : ℝ → ℝ)
    (hg : ∀ t, HasDerivAt g (g' t) t) (zr : Continuous g')
    (x δ : ℝ) (hδ : 0 < δ) :
    g x ≤ (1 / δ) * (∫ u in (x - δ / 2)..(x + δ / 2), g u) +
      ∫ t in (x - δ / 2)..(x + δ / 2), |g' t| := by
  set a := x - δ / 2
  set b := x + δ / 2
  have e5 : a ≤ b := by dsimp [a, b]; linarith
  have hax : a ≤ x := by dsimp [a]; linarith
  have hxb : x ≤ b := by dsimp [b]; linarith
  have cv : Continuous g := continuous_iff_continuousAt.mpr λ t ↦ (hg t).continuousAt
  have n0 : ∀ p q : ℝ, IntervalIntegrable (λ t ↦ |g' t|) MeasureTheory.volume p q :=
    λ p q ↦ zr.abs.intervalIntegrable p q
  have d13    : ∀ u ∈ Set.Icc a b, g x ≤ g u + ∫ t in a..b, |g' t| := by
    intro u hu
    have hau : a ≤ u := hu.1
    have hub : u ≤ b := hu.2
    rcases Zv u x with hux | hxu
    · have i8 : ∫ t in u..x, g' t = g x - g u :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (λ t _ ↦ hg t) (zr.intervalIntegrable u x)
      have h1 : ∫ t in u..x, g' t ≤ ∫ t in u..x, |g' t| :=
        intervalIntegral.integral_mono_on hux (zr.intervalIntegrable u x) (n0 u x)
          (λ t _ ↦ Xm (g' t))
      have h2 : ∫ t in u..x, |g' t| ≤ ∫ t in a..b, |g' t| := by
        have c13 : (∫ t in a..u, |g' t|) + (∫ t in u..x, |g' t|) = ∫ t in a..x, |g' t| :=
          QI (n0 a u) (n0 u x)
        have c12 : (∫ t in a..x, |g' t|) + (∫ t in x..b, |g' t|) = ∫ t in a..b, |g' t| :=
          QI (n0 a x) (n0 x b)
        have d20 : 0 ≤ ∫ t in a..u, |g' t| :=
          Zj hau (λ t _ ↦ Qg _)
        have a62 : 0 ≤ ∫ t in x..b, |g' t| :=
          Zj hxb (λ t _ ↦ Qg _)
        linarith
      linarith
    · have i8 : ∫ t in x..u, g' t = g u - g x :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (λ t _ ↦ hg t) (zr.intervalIntegrable x u)
      have h1 : ∫ t in x..u, (-g' t) ≤ ∫ t in x..u, |g' t| :=
        intervalIntegral.integral_mono_on hxu (zr.neg.intervalIntegrable x u) (n0 x u)
          (λ t _ ↦ neg_le_abs (g' t))
      rw [intervalIntegral.integral_neg] at h1
      have h2 : ∫ t in x..u, |g' t| ≤ ∫ t in a..b, |g' t| := by
        have c13 : (∫ t in a..x, |g' t|) + (∫ t in x..u, |g' t|) = ∫ t in a..u, |g' t| :=
          QI (n0 a x) (n0 x u)
        have c12 : (∫ t in a..u, |g' t|) + (∫ t in u..b, |g' t|) = ∫ t in a..b, |g' t| :=
          QI (n0 a u) (n0 u b)
        have d20 : 0 ≤ ∫ t in a..x, |g' t| :=
          Zj hax (λ t _ ↦ Qg _)
        have a62 : 0 ≤ ∫ t in u..b, |g' t| :=
          intervalIntegral.integral_nonneg hub (λ t _ ↦ Qg _)
        linarith
      linarith
  set C := ∫ t in a..b, |g' t|
  have bt : (∫ _u in a..b, g x) ≤ ∫ u in a..b, (g u + C) :=
    intervalIntegral.integral_mono_on e5 intervalIntegrable_const
      ((cv.add Qz).intervalIntegrable a b) d13
  rw [XB, ZJ
    (cv.intervalIntegrable a b) intervalIntegrable_const,
    XB] at bt
  simp only [smul_eq_mul] at bt
  have ma : b - a = δ := by dsimp [a, b]; ring
  rw [ma] at bt
  have g9 : δ * g x ≤ (∫ u in a..b, g u) + δ * C := bt
  have r9 : g x ≤ ((∫ u in a..b, g u) + δ * C) / δ := (le_div_iff₀ hδ).mpr (by linarith)
  calc
    g x ≤ ((∫ u in a..b, g u) + δ * C) / δ := r9
    _ = (1 / δ) * (∫ u in a..b, g u) + C := by field_simp [hδ.ne']

private lemma sum_intervalIntegral_le_periodic {ι : Type*} [DecidableEq ι]
    (h : ℝ → ℝ) (d69 : Continuous h) (ry : ∀ t, 0 ≤ h t)
    (f02 : Function.Periodic h 1)
    (J : Finset ι) (α : ι → ℝ) (δ : ℝ) (q0 : 0 < δ) (b17 : δ ≤ 1)
    (dr : ∀ x ∈ J, ∀ y ∈ J, x ≠ y → δ ≤ |α x - α y| ∧ δ ≤ 1 - |α x - α y|) :
    ∑ x ∈ J, ∫ t in (α x - δ / 2)..(α x + δ / 2), h t ≤ ∫ t in (0 : ℝ)..1, h t := by
  by_cases hJ : J.Nonempty
  · obtain ⟨x₀, f99, b92⟩ := J.exists_min_image α hJ
    set a₀ := α x₀ - δ / 2
    have i8   : ∀ x ∈ J, Set.Ioc (α x - δ / 2) (α x + δ / 2) ⊆ Set.Ioc a₀ (a₀ + 1) := by
      intro x ts t ht
      have jh : α x₀ ≤ α x := b92 x ts
      have hhi : α x + δ / 2 ≤ a₀ + 1 := by
        by_cases c75 : x = x₀
        · subst c75
          dsimp [a₀]
          linarith
        · have d49 := (dr x ts x₀ f99 c75).2
          rw [Qb (sub_nonneg.mpr jh)] at d49
          dsimp [a₀]
          linarith
      exact ⟨by dsimp [a₀]; linarith [ht.1], by linarith [ht.2]⟩
    have ww : Set.PairwiseDisjoint (J : Set ι) (λ x ↦ Set.Ioc (α x - δ / 2) (α x + δ / 2)) := by
      intro x ts y hyJ a8
      rw [onFun, Ww]
      intro t htx hty
      have d49 := (dr x ts y hyJ a8).1
      have g39 : α x - α y < δ := by linarith [htx.1, hty.2]
      have j30 : α y - α x < δ := by linarith [hty.1, htx.2]
      have z8 : |α x - α y| < δ := XM.mpr ⟨by linarith, g39⟩
      linarith
    have rn : MeasureTheory.IntegrableOn h (Set.Ioc a₀ (a₀ + 1)) MeasureTheory.volume :=
      d69.integrableOn_Ioc
    have g21 : ∀ x ∈ J,
        (∫ t in (α x - δ / 2)..(α x + δ / 2), h t) =
        ∫ t in Set.Ioc (α x - δ / 2) (α x + δ / 2), h t := by
      intro x _
      exact XA (by linarith)
    calc
      ∑ x ∈ J, ∫ t in (α x - δ / 2)..(α x + δ / 2), h t
          = ∑ x ∈ J, ∫ t in Set.Ioc (α x - δ / 2) (α x + δ / 2), h t :=
            Qc rfl g21
      _ = ∫ t in ⋃ x ∈ J, Set.Ioc (α x - δ / 2) (α x + δ / 2), h t :=
            (MeasureTheory.integral_biUnion_finset J
              (λ _ _ ↦ measurableSet_Ioc) ww
              (λ x ts ↦ rn.mono_set (i8 x ts))).symm
      _ ≤ ∫ t in Set.Ioc a₀ (a₀ + 1), h t :=
            MeasureTheory.setIntegral_mono_set rn
              (QK ry)
              (QK (Set.iUnion₂_subset i8))
      _ = ∫ t in a₀..(a₀ + 1), h t :=
            (XA (by linarith)).symm
      _ = ∫ t in (0 : ℝ)..1, h t := by
            simpa using f02.intervalIntegral_add_eq a₀ 0
  · rw [Finset.not_nonempty_iff_eq_empty.mp hJ, W6]
    exact Zj (by norm_num) (λ t _ ↦ ry t)

private theorem konyaginStep2 : OMA.R_Erdos1109_erdos_1109_variants_konyagin_upper_R2.H2 := by
  intro J M hM A hA α _ dr
  set c : ℕ := (M + 1) / 2
  set δ : ℝ := 1 / (M : ℝ)
  set L : ℝ := Real.pi * (M : ℝ)
  have a14 : (0 : ℝ) < M := Zm.mpr hM
  have d94 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have q0 : 0 < δ := by positivity
  have b17 : δ ≤ 1 := div_le_one_of_le₀ d94 a14.le
  have sl : 0 < L := Z9 pi_pos a14
  have d43 : 1 / δ = (M : ℝ) := by
    dsimp [δ]
    rw [one_div_one_div]
  let S : ℝ → ℂ := λ t ↦
    ∑ a ∈ A, exp (2 * Real.pi * Complex.I * (((a : ℝ) - (c : ℝ)) * t))
  let S' : ℝ → ℂ := λ t ↦
    ∑ a ∈ A, (2 * Real.pi * Complex.I * ((a : ℝ) - (c : ℝ))) *
      exp (2 * Real.pi * Complex.I * (((a : ℝ) - (c : ℝ)) * t))
  let g : ℝ → ℝ := λ t ↦ (S t).re ^ 2 + (S t).im ^ 2
  let g' : ℝ → ℝ := λ t ↦ 2 * ((S t).re * (S' t).re + (S t).im * (S' t).im)
  have jt       : ∀ t : ℝ, HasDerivAt S (S' t) t := by
    intro t
    have dn    : ∀ a ∈ A, HasDerivAt
        (λ x : ℝ ↦ exp (2 * Real.pi * Complex.I * (((a : ℝ) - (c : ℝ)) * x)))
        ((2 * Real.pi * Complex.I * ((a : ℝ) - (c : ℝ))) *
          exp (2 * Real.pi * Complex.I * (((a : ℝ) - (c : ℝ)) * t))) t := by
      intro a _
      set k : ℂ := 2 * Real.pi * Complex.I * (((a : ℝ) - (c : ℝ) : ℝ) : ℂ)
      have hkt : ∀ x : ℝ, 2 * Real.pi * Complex.I * (((a : ℝ) - (c : ℝ)) * x) = k * (x : ℂ) := by
        intro x
        dsimp [k]
        push_cast
        ring
      have h1 : HasDerivAt (λ x : ℝ ↦ k * (x : ℂ)) k t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul k
      have h2 := (Complex.hasDerivAt_exp (k * (t : ℂ))).comp t h1
      have hfn : (λ x : ℝ ↦ exp (2 * Real.pi * Complex.I * (((a : ℝ) - (c : ℝ)) * x))) =
          exp ∘ (λ x : ℝ ↦ k * (x : ℂ)) := by
        ext x
        simp only [Function.comp_apply, hkt]
      rw [hfn, hkt t]
      refine h2.congr_deriv ?_
      rw [QX]
      congr 1
      dsimp [k]
      push_cast
      ring
    simpa [S, S'] using HasDerivAt.fun_sum dn
  have a77 : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have hre : HasDerivAt (λ x ↦ (S x).re) (S' t).re t :=
      reCLM.hasFDerivAt.comp_hasDerivAt t (jt t)
    have him : HasDerivAt (λ x ↦ (S x).im) (S' t).im t :=
      imCLM.hasFDerivAt.comp_hasDerivAt t (jt t)
    have d6 := (hre.pow 2).add (him.pow 2)
    refine d6.congr_deriv ?_
    dsimp [g']
    ring
  have db : Continuous S := continuous_iff_continuousAt.mpr λ t ↦ (jt t).continuousAt
  have jv : Continuous S' := by
    refine continuous_finsetSum A λ a _ ↦ ?_
    refine Qz.mul (Complex.continuous_exp.comp ?_)
    exact Qz.mul (Qz.mul Complex.continuous_ofReal)
  have cv : Continuous g :=
    ((W7.comp db).pow 2).add ((W8.comp db).pow 2)
  have jo : Continuous g' := by
    refine Qz.mul ?_
    exact ((W7.comp db).mul (W7.comp jv)).add
      ((W8.comp db).mul (W8.comp jv))
  have dz : ∀ t : ℝ, g t = ‖S t‖ ^ 2 := by
    intro t
    dsimp [g]
    rw [← normSq_eq_norm_sq, normSq_apply]
    ring
  have rq       : ∀ (a : ℕ) (t : ℝ),
      exp (2 * Real.pi * Complex.I * (((a : ℂ) - (c : ℂ)) * ((t + 1 : ℝ) : ℂ))) =
      exp (2 * Real.pi * Complex.I * (((a : ℂ) - (c : ℂ)) * (t : ℂ))) := by
    intro a t
    have h1 : exp (2 * Real.pi * Complex.I * (((a : ℂ) - (c : ℂ)) * ((t + 1 : ℝ) : ℂ))) =
        exp (2 * Real.pi * Complex.I * (((a : ℂ) - (c : ℂ)) * (t : ℂ)) +
          (((a : ℤ) - (c : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      congr 1
      push_cast
      ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have d83 : Function.Periodic S 1 := by
    intro t
    dsimp [S]
    exact Qc rfl λ a _ ↦ rq a t
  have c48 : Function.Periodic S' 1 := by
    intro t
    dsimp [S']
    exact Qc rfl λ a _ ↦ congrArg _ (rq a t)
  let h : ℝ → ℝ := λ t ↦ (1 / δ) * g t + |g' t|
  have up : Continuous h := (Qz.mul cv).add jo.abs
  have zm : ∀ t : ℝ, 0 ≤ h t := λ t ↦ by
    dsimp [h]
    rw [dz]
    positivity
  have d46 : Function.Periodic h 1 := by
    intro t
    dsimp [h, g, g']
    rw [d83 t, c48 t]
  have th          : ∀ t : ℝ,
      ‖∑ a ∈ A, exp (2 * Real.pi * Complex.I * ↑(t * a))‖ ^ 2 = g t := by
    intro t
    rw [dz]
    congr 1
    have jp : (∑ a ∈ A, exp (2 * Real.pi * Complex.I * ↑(t * a))) =
        exp (Complex.I * ((2 * Real.pi * (c : ℝ) * t : ℝ) : ℂ)) * S t := by
      rw [mul_sum]
      refine Qc rfl λ a _ ↦ ?_
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [jp, norm_mul, QX Complex.I, Complex.norm_exp_ofReal_mul_I, Zs]
  have ez     : ∑ x ∈ J, ‖∑ a ∈ A, exp (2 * Real.pi * Complex.I * ↑(α x * a))‖ ^ 2 ≤
      ∑ x ∈ J, ∫ t in (α x - δ / 2)..(α x + δ / 2), h t := by
    refine Qs λ x _ ↦ ?_
    rw [th (α x)]
    calc
      g (α x) ≤ (1 / δ) * (∫ u in (α x - δ / 2)..(α x + δ / 2), g u) +
          ∫ t in (α x - δ / 2)..(α x + δ / 2), |g' t| :=
        gallagher_sobolev g g' a77 jo (α x) δ q0
      _ = ∫ t in (α x - δ / 2)..(α x + δ / 2), h t := by
        dsimp [h]
        have d44 : IntervalIntegrable (λ t ↦ (1 / δ) * g t) MeasureTheory.volume
            (α x - δ / 2) (α x + δ / 2) :=
          (Qz.mul cv).intervalIntegrable _ _
        rw [ZJ d44 (jo.abs.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul]
  have ey : ∑ x ∈ J, ∫ t in (α x - δ / 2)..(α x + δ / 2), h t ≤ ∫ t in (0 : ℝ)..1, h t :=
    sum_intervalIntegral_le_periodic h up zm d46 J α δ q0 b17 dr
  have a56      : ∀ t : ℝ, h t ≤ ((M : ℝ) + L) * ‖S t‖ ^ 2 + L⁻¹ * ‖S' t‖ ^ 2 := by
    intro t
    have h1 : |g' t| ≤ L * ‖S t‖ ^ 2 + L⁻¹ * ‖S' t‖ ^ 2 := by
      have f05 : ‖S t‖ ^ 2 = (S t).re ^ 2 + (S t).im ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply]; ring
      have d85 : ‖S' t‖ ^ 2 = (S' t).re ^ 2 + (S' t).im ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply]; ring
      rw [f05, d85]
      dsimp [g']
      rw [ZR]
      have a8 : L ≠ 0 := sl.ne'
      constructor
      · have f5  : 0 ≤ (L * (S t).re + (S' t).re) ^ 2 + (L * (S t).im + (S' t).im) ^ 2 := by
          positivity
        have g9   : 0 ≤ L * (L * ((S t).re ^ 2 + (S t).im ^ 2) +
            L⁻¹ * ((S' t).re ^ 2 + (S' t).im ^ 2) +
            2 * ((S t).re * (S' t).re + (S t).im * (S' t).im)) := by
          have : L * (L * ((S t).re ^ 2 + (S t).im ^ 2) +
              L⁻¹ * ((S' t).re ^ 2 + (S' t).im ^ 2) +
              2 * ((S t).re * (S' t).re + (S t).im * (S' t).im)) =
              (L * (S t).re + (S' t).re) ^ 2 + (L * (S t).im + (S' t).im) ^ 2 := by
            field_simp [a8]
            ring
          linarith
        nlinarith
      · have f5  : 0 ≤ (L * (S t).re - (S' t).re) ^ 2 + (L * (S t).im - (S' t).im) ^ 2 := by
          positivity
        have g9   : 0 ≤ L * (L * ((S t).re ^ 2 + (S t).im ^ 2) +
            L⁻¹ * ((S' t).re ^ 2 + (S' t).im ^ 2) -
            2 * ((S t).re * (S' t).re + (S t).im * (S' t).im)) := by
          have : L * (L * ((S t).re ^ 2 + (S t).im ^ 2) +
              L⁻¹ * ((S' t).re ^ 2 + (S' t).im ^ 2) -
              2 * ((S t).re * (S' t).re + (S t).im * (S' t).im)) =
              (L * (S t).re - (S' t).re) ^ 2 + (L * (S t).im - (S' t).im) ^ 2 := by
            field_simp [a8]
            ring
          linarith
        nlinarith
    dsimp [h]
    rw [d43, dz]
    linarith
  have tp : ∫ t in (0 : ℝ)..1, ‖S t‖ ^ 2 = (A.card : ℝ) := by
    have h1 := integral_norm_exp_sum_sq A c (λ _ ↦ (1 : ℝ))
    simpa [S] using h1
  have sj           : ∫ t in (0 : ℝ)..1, ‖S' t‖ ^ 2 =
      ∑ a ∈ A, (2 * Real.pi * ((a : ℝ) - (c : ℝ))) ^ 2 := by
    have wd    : ∀ t : ℝ, ‖S' t‖ ^ 2 =
        ‖∑ a ∈ A, ((2 * Real.pi * ((a : ℝ) - (c : ℝ)) : ℝ) : ℂ) *
          exp (2 * Real.pi * Complex.I * (((a : ℝ) - (c : ℝ)) * t))‖ ^ 2 := by
      intro t
      have hI : S' t = Complex.I *
          ∑ a ∈ A, ((2 * Real.pi * ((a : ℝ) - (c : ℝ)) : ℝ) : ℂ) *
            exp (2 * Real.pi * Complex.I * (((a : ℝ) - (c : ℝ)) * t)) := by
        rw [mul_sum]
        dsimp [S']
        refine Qc rfl λ a _ ↦ ?_
        push_cast
        ring
      rw [hI, norm_mul, Complex.norm_I, Zs]
    simp_rw [wd]
    exact integral_norm_exp_sum_sq A c (λ a ↦ 2 * Real.pi * ((a : ℝ) - (c : ℝ)))
  have a10       : ∫ t in (0 : ℝ)..1, ‖S' t‖ ^ 2 ≤ (A.card : ℝ) * L ^ 2 := by
    rw [sj]
    have dn    : ∀ a ∈ A, (2 * Real.pi * ((a : ℝ) - (c : ℝ))) ^ 2 ≤ L ^ 2 := by
      intro a ha
      have b63 := Finset.mem_Icc.mp (hA ha)
      have ga : (1 : ℝ) ≤ a := by exact_mod_cast b63.1
      have haM : (a : ℝ) ≤ M := by exact_mod_cast b63.2
      have uv : (2 * c : ℝ) ≤ M + 1 := by
        have : 2 * c ≤ M + 1 := by dsimp [c]; omega
        exact_mod_cast this
      have hc2 : (M : ℝ) ≤ 2 * c := by
        have : M ≤ 2 * c := by dsimp [c]; omega
        exact_mod_cast this
      have d9 : |(a : ℝ) - (c : ℝ)| ≤ (M : ℝ) / 2 := ZR.mpr ⟨by linarith, by linarith⟩
      have g9 : |2 * Real.pi * ((a : ℝ) - (c : ℝ))| ≤ L := by
        rw [abs_mul, XL (Z9 two_pos pi_pos)]
        dsimp [L]
        nlinarith [pi_pos]
      calc
        (2 * Real.pi * ((a : ℝ) - (c : ℝ))) ^ 2 = |2 * Real.pi * ((a : ℝ) - (c : ℝ))| ^ 2 :=
          (sq_abs _).symm
        _ ≤ L ^ 2 := pow_le_pow_left₀ (Qg _) g9 2
    calc
      ∑ a ∈ A, (2 * Real.pi * ((a : ℝ) - (c : ℝ))) ^ 2 ≤ ∑ _a ∈ A, L ^ 2 :=
        Qs dn
      _ = (A.card : ℝ) * L ^ 2 := by simp
  have qg     : ∫ t in (0 : ℝ)..1, h t ≤ (1 + 2 * Real.pi) * (M : ℝ) * A.card := by
    have b46 : IntervalIntegrable (λ t ↦ ((M : ℝ) + L) * ‖S t‖ ^ 2) MeasureTheory.volume 0 1 :=
      (Qz.mul (db.norm.pow 2)).intervalIntegrable 0 1
    have b45 : IntervalIntegrable (λ t ↦ L⁻¹ * ‖S' t‖ ^ 2) MeasureTheory.volume 0 1 :=
      (Qz.mul (jv.norm.pow 2)).intervalIntegrable 0 1
    have e79 : ∫ t in (0 : ℝ)..1, h t ≤
        ∫ t in (0 : ℝ)..1, (((M : ℝ) + L) * ‖S t‖ ^ 2 + L⁻¹ * ‖S' t‖ ^ 2) :=
      intervalIntegral.integral_mono_on (by norm_num)
        (up.intervalIntegrable 0 1) (b46.add b45) (λ t _ ↦ a56 t)
    rw [ZJ b46 b45,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      tp] at e79
    have h49 : L⁻¹ * (∫ t in (0 : ℝ)..1, ‖S' t‖ ^ 2) ≤ L⁻¹ * ((A.card : ℝ) * L ^ 2) :=
      XP a10 (inv_nonneg.mpr sl.le)
    have os : ((M : ℝ) + L) * (A.card : ℝ) + L⁻¹ * ((A.card : ℝ) * L ^ 2) =
        (1 + 2 * Real.pi) * (M : ℝ) * A.card := by
      have b75 : L ≠ 0 := sl.ne'
      dsimp [L] at b75 ⊢
      field_simp [b75]
      ring
    linarith
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have qf : (1 + 2 * Real.pi) * (M : ℝ) * A.card ≤ 8 * (M : ℝ) * A.card := by
    have hMA : 0 ≤ (M : ℝ) * A.card := by positivity
    nlinarith
  exact ez.trans (ey.trans (qg.trans qf))

theorem OMA.solution : type_of% @Erdos1109.erdos_1109.variants.konyagin_upper :=
  OMA.R_Erdos1109_erdos_1109_variants_konyagin_upper_R2.main konyaginStep1 konyaginStep2

end
