import OMAReductions.R_Erdos912_erdos_912_variants_selfridge_R1
import Mathlib
open ArithmeticFunction renaming prodPrimeFactors_apply → 𝒲,IsMultiplicative → 𝓇,natCoe_apply → 𝓍,pdiv_apply → 𝓒,id_apply → 𝓖,sum_eq_iff_sum_smul_moebius_eq_on → 𝔶,sum_eq_iff_sum_mul_moebius_eq_on → 𝔷,prodPrimeFactors → 𝔸,pmul_apply → 𝔹,cardDistinctFactors_apply → 𝔾,cardDistinctFactors → 𝕀
open Finset renaming Icc → 𝒜,mem_filter → 𝒞,mem_Icc → 𝒦,Ioc → 𝒩,sum_le_sum → 𝒪,sum_le_sum_of_subset_of_nonneg → 𝒬,range → 𝒯,sum_congr → 𝒳,mem_range → 𝒴,mem_coe → 𝒷,mem_product → 𝒸,sum_const → 𝒽,card_le_card → 𝓃,mem_Ioc → 𝓅,prod_congr → 𝓉,Ico → 𝓊,mem_singleton → 𝓋,mem_powerset → 𝓏,filter_congr → 𝓐,mem_univ → 𝓓,mem_erase → 𝓜,card_le_card_of_injOn → 𝓣,mul_sum → 𝓪,sum_product → 𝓫,mem_biUnion → 𝓬,sum_filter → 𝓰,prod_const → 𝓱,mem_image → 𝓴,filter_filter → 𝓹,card_filter_add_card_filter_not → 𝓺,prod_le_prod → 𝓼,sum_filter_add_sum_filter_not → 𝓽,sum_image → 𝔅,prod_dvd_prod_of_subset → 𝔇,disjoint_filter_filter → 𝔈,card_insert_of_notMem → 𝔉,filter_subset_filter → 𝔊,filter → 𝔑,mem_of_mem_filter → 𝔒,prod_div_distrib → 𝔖,sum_add_distrib → 𝔘,dvd_prod_of_mem → 𝔙,card_biUnion_le → 𝔚,card_filter_le → 𝔜,sum_erase_add → 𝔢,sum_mul_sum → 𝔦,sum_biUnion → 𝔧,mem_insert → 𝔪,sum_comm' → 𝔮,prod_add → 𝔱,card_bij → 𝔲,mem_Ico → 𝔴,le_sup → 𝕊,univ → 𝕒,univ_product_univ → 𝕤,sum_sub_distrib → 𝕥,sum_singleton → 𝕦,sum_range_sub' → 𝕧,sum_product' → 𝕨,sum_nonneg → 𝕩,sum_mul → 𝕪,sum_eq_zero → 𝕫,sum_comp → 𝕬,sum_boole → 𝕭,sum_Icc_succ_top → 𝕮,prod_singleton → 𝕯,prod_primes_dvd → 𝕰,prod_pow → 𝕱,prod_pos → 𝕲,prod_nonneg → 𝕳,mul_prod_erase → 𝕴,mem_image_of_mem → 𝕵,image_subset_iff → 𝕶,filter_union → 𝕷,filter_subset → 𝕸,filter_product → 𝕹,filter_insert → 𝕺,disjoint_left → 𝕻,coe_Icc → 𝕼,card_union_of_disjoint → 𝕽,card_singleton → 𝕾,card_product → 𝕿,card_powerset → 𝖀,card_le_one → 𝖁,card_image_le → 𝖂,card_eq_sum_ones → 𝖃,card_eq_sum_card_fiberwise → 𝖄,card → 𝖅,abs_sum_le_sum_abs → 𝖆,Nonempty → 𝖇,Ioc_disjoint_Ioc → 𝖈,Ico_union_Ico_eq_Ico → 𝖉,Ico_subset_Ico → 𝖊,Ico_disjoint_Ico_consecutive → 𝖋,Icc_eq_empty → 𝖌
open Nat renaming totient → 𝒰,prime_of_mem_primeFactors → 𝒱,gcd_dvd_left → 𝒵,mul_div_cancel' → 𝒶,sqrt → 𝒹,prod_primeFactors_of_squarefree → 𝒾,div_mul_cancel → 𝒿,prime_dvd_prime_iff_eq → 𝓀,gcd_dvd_right → 𝓁,le_of_dvd → 𝓂,dvd_of_mem_primeFactors → 𝓌,le_floor → 𝓑,pos_of_ne_zero → 𝓗,eq_zero_or_pos → 𝓘,one_le_iff_ne_zero → 𝓚,modEq_zero_iff_dvd → 𝓛,divisors_filter_dvd_of_dvd → 𝓢,div_le_div_right → 𝓥,div_le_self → 𝓦,cast_nonneg → 𝓧,sum_divisorsAntidiagonal → 𝓩,floor_le → 𝓭,card_Icc → 𝓮,zero_le → 𝓲,mem_divisors → 𝓵,totient_pos → 𝓷,mul_ne_zero → 𝓸,primeFactors_prod → 𝓻,pow_le_pow_right → 𝓾,succ_eq_add_one → 𝔀,squarefree_iff_prime_squarefree → 𝔂,div_pos → 𝔍,sum_divisorsAntidiagonal' → 𝔎,div_add_mod → 𝔏,cast_div_le → 𝔐,mod_lt → 𝔓,prod_primeFactors_dvd → 𝔗,lt_pow_succ_log_self → 𝔛,pos_of_mem_divisors → 𝔟,ne_of_lt → 𝔣,le_div_iff_mul_le → 𝔤,mem_primeFactors → 𝔩,pow_log_le_self → 𝔬,gcd_eq_zero_iff → 𝔭,one_le_two_pow → 𝔯,add_sub_cancel → 𝔰,dvd_mul_right → 𝔳,mod_eq_of_lt → 𝕃,le_induction → 𝕄,gcd_mul_left → 𝕆,lt_succ_iff → 𝕌,lcm_dvd_iff → 𝕍,mul_le_mul → 𝕏,floor_mono → 𝕐,mod_modEq → 𝕓,zero_mod → 𝕔,sqrt_le' → 𝕕,cast_sum → 𝕖,cast_sub → 𝕗,odd_iff → 𝕚,mul_pos → 𝕛,le_sqrt → 𝕜,floor → 𝕟,cast → 𝕠
open Nat.Coprime renaming coprime_dvd_left → 𝓆,mul_left → 𝕝,mul_dvd_of_dvd_of_dvd → 𝕞
open Nat.Prime renaming dvd_mul → 𝔡,prime → 𝔥,ne_zero → 𝕡,coprime_iff_not_dvd → 𝕢
open Real renaming log → 𝒢,sqrt → 𝒥,exp → 𝒻,log_le_log → 𝓈,le_sqrt → 𝓎,log_pow → 𝓙,sqrt_nonneg → 𝓠,add_one_le_exp → 𝓨,log_two_lt_d9 → 𝓯,log_sqrt → 𝓳,log_nonneg → 𝓶,sqrt_pos → 𝓿,mul_self_sqrt → 𝔁,sq_sqrt → 𝔃,log_mul → 𝔄,exp_pos → 𝔞,log_two_gt_d9 → 𝔫,log_lt_log → 𝕂,sqrt_mul → 𝕎,sqrt_le_left → 𝖐,sqrt_div → 𝖑,log_natCast_nonneg → 𝖒,log_le_sub_one_of_pos → 𝖓,log_exp → 𝖔,log_div → 𝖕,exp_sum → 𝖖,exp_one_pow → 𝖗,exp_one_lt_d9 → 𝖘,exp_nat_mul → 𝖙,exp_log → 𝖚,exp_le_exp → 𝖛
open Set renaming InjOn → 𝕁
open ZMod renaming natCast_eq_zero_iff → 𝓔,natCast_rightInverse → 𝔔,val_cast_of_lt → 𝔨,val_lt → 𝖍,val → 𝖎,chineseRemainder → 𝖏


/-! Prime-pair sieve estimates of Daniel Larsen, formalized by Jake Mallen and adapted in PR 2505. The Selberg sieve development incorporates work by Arend Mellendijk, copyright 2023, released under the Apache 2.0 license. -/

namespace Erdos884

/-- `Real.sqrt_le_self` does not exist in Mathlib (only `Nat.sqrt_le_self`).
Reconstructed here from `Real.sqrt_le_left : 0 ≤ y → (√x ≤ y ↔ x ≤ y ^ 2)`. -/
theorem _root_.Real.sqrt_le_self (x : ℝ) (hx : 1 ≤ x) : 𝒥         x ≤ x :=
  (𝖐                 (by linarith)).2 (by nlinarith)

section

/- ### Vendored from PrimeNumberTheoremAnd/Mathlib/NumberTheory/Sieve/AuxResults.lean -/
/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module aux_results
-/

noncomputable section

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega

open Nat ArithmeticFunction Finset


namespace ArithmeticFunction.IsMultiplicative
open _root_.ArithmeticFunction.IsMultiplicative

variable {R : Type*}

end ArithmeticFunction.IsMultiplicative

namespace Aux
theorem _root_.Aux.sum_over_dvd_ite {α : Type _} [Ring α] {P : ℕ} (hP : P ≠ 0) {n : ℕ} (hn : n ∣ P)
    {f : ℕ → α} : ∑ d ∈ n.divisors, f d = ∑ d ∈ P.divisors, if d ∣ n then f d else 0 :=
  by
  rw [←𝓰                , 𝓢                              hP hn]

theorem _root_.Aux.ite_sum_zero {p : Prop} [Decidable p] (s : Finset ℕ) (f : ℕ → ℝ) :
    (if p then (∑ x ∈ s, f x) else 0) = ∑ x ∈ s, if p then f x else 0 := by
  split_ifs <;> simp

theorem _root_.Aux.conv_lambda_sq_larger_sum (f : ℕ → ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ d ∈ n.divisors,
        ∑ d1 ∈ d.divisors,
          ∑ d2 ∈ d.divisors, if d = Nat.lcm d1 d2 then f d1 d2 d else 0) =
      ∑ d ∈ n.divisors,
        ∑ d1 ∈ n.divisors,
          ∑ d2 ∈ n.divisors, if d = Nat.lcm d1 d2 then f d1 d2 d else 0 := by
  apply sum_congr rfl; intro d hd
  rw [mem_divisors] at hd
  simp_rw [←𝓢                              hd.2 hd.1, sum_filter, ←ite_and, ite_sum_zero,
    ←ite_and]
  congr with d1
  congr with d2
  congr
  rw [eq_iff_iff]
  refine ⟨fun ⟨_, _, h⟩ ↦ h, ?_⟩
  rintro rfl
  exact ⟨Nat.dvd_lcm_left d1 d2, Nat.dvd_lcm_right d1 d2, rfl⟩

theorem _root_.Aux.moebius_inv_dvd_lower_bound (l m : ℕ) (hm : Squarefree m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d:ℤ) else 0) = if l = m then (μ l:ℤ) else 0 := by
  have hm_pos : 0 < m := 𝓗                  hm.ne_zero
  revert hm
  revert m
  apply (𝔶                                                   
    {n | Squarefree n} (fun _ _ => Squarefree.squarefree_of_dvd)).mpr
  intro m hm_pos hm
  rw [sum_divisorsAntidiagonal' (f:= fun x y => μ x • if l=y then μ l else 0)]--
  by_cases hl : l ∣ m
  · rw [if_pos hl, sum_eq_single l]
    · have hmul : m / l * l = m := 𝒿                  hl
      rw [if_pos rfl, smul_eq_mul, ←isMultiplicative_moebius.map_mul_of_coprime,
        hmul]

      apply coprime_of_squarefree_mul; rw [hmul]; exact hm
    · intro d _ hdl; rw [if_neg hdl.symm, smul_zero]
    · intro h; rw[mem_divisors] at h; exfalso; exact h ⟨hl, (𝔣            hm_pos).symm⟩
  · rw [if_neg hl, sum_eq_zero]; intro d hd
    rw [if_neg, smul_zero]
    by_contra h; rw [←h] at hd; exact hl (dvd_of_mem_divisors hd)


theorem _root_.Aux.moebius_inv_dvd_lower_bound' {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then μ d else 0) = if l = m then μ l else 0 := by
  rw [←Aux.moebius_inv_dvd_lower_bound _ _ (Squarefree.squarefree_of_dvd hm hP),
    Aux.sum_over_dvd_ite hP.ne_zero hm]
  simp_rw[ite_and, ←sum_filter, filter_comm]

theorem _root_.Aux.moebius_inv_dvd_lower_bound_real {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      if l = m then (μ l : ℝ) else 0 := by
  norm_cast
  apply Aux.moebius_inv_dvd_lower_bound' hP l m hm

theorem _root_.Aux.multiplicative_zero_of_zero_dvd (f : ArithmeticFunction ℝ) (h_mult : IsMultiplicative f)
    {m n : ℕ} (h_sq : Squarefree n) (hmn : m ∣ n) (h_zero : f m = 0) : f n = 0 := by
  rcases hmn with ⟨k, rfl⟩
  simp only [MulZeroClass.zero_mul,
    h_mult.map_mul_of_coprime (coprime_of_squarefree_mul h_sq), h_zero]

theorem _root_.Aux.div_mult_of_dvd_squarefree (f : ArithmeticFunction ℝ) (h_mult : IsMultiplicative f)
    (l d : ℕ) (hdl : d ∣ l) (hl : Squarefree l) (hd : f d ≠ 0) : f l / f d = f (l / d) := by
  apply div_eq_of_eq_mul hd
  rw [← h_mult.right, 𝒿                  hdl]
  apply coprime_of_squarefree_mul
  convert hl
  exact 𝒿                  hdl

end Aux

/- ### Vendored from PrimeNumberTheoremAnd/Mathlib/NumberTheory/Sieve/Basic.lean -/
/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module sieve
-/



noncomputable section

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius

open Finset Real Nat Aux BoundingSieve

namespace SelbergSieve
open _root_.SelbergSieve

variable (s : BoundingSieve)

-- S = ∑_{l|P, l≤√y} g(l)
-- Used in statement of the simple form of the selberg bound
def _root_.SelbergSieve.selbergTerms : ArithmeticFunction ℝ :=
  s.nu.pmul (.prodPrimeFactors fun p =>  1 / (1 - s.nu p))


theorem _root_.SelbergSieve.selbergTerms_apply (d : ℕ) :
    (SelbergSieve.selbergTerms s) d = s.nu d * ∏ p ∈ d.primeFactors, 1/(1 - s.nu p) := by
  unfold SelbergSieve.selbergTerms
  by_cases h : d=0
  · rw [h]; simp
  rw [𝔹                            , 𝒲                                         h]

section UpperBoundSieve

structure _root_.SelbergSieve.UpperBoundSieve where mk ::
  μPlus : ℕ → ℝ
  hμPlus : IsUpperMoebius μPlus

instance _root_.SelbergSieve.ubToμPlus : CoeFun UpperBoundSieve fun _ => ℕ → ℝ where coe ub := ub.μPlus

def _root_.SelbergSieve.IsLowerMoebius (μMinus : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∑ d ∈ n.divisors, μMinus d ≤ (if n=1 then 1 else 0)

structure _root_.SelbergSieve.LowerBoundSieve where mk ::
  μMinus : ℕ → ℝ
  hμMinus : IsLowerMoebius μMinus

instance _root_.SelbergSieve.lbToμMinus : CoeFun LowerBoundSieve fun _ => ℕ → ℝ where coe lb := lb.μMinus

end UpperBoundSieve

section SieveLemmas

theorem _root_.SelbergSieve.selbergTerms_pos (l : ℕ) (hl : l ∣ s.prodPrimes) : 0 < (SelbergSieve.selbergTerms s) l := by
  rw [SelbergSieve.selbergTerms_apply]
  apply mul_pos
  · exact nu_pos_of_dvd_prodPrimes hl
  apply prod_pos
  intro p hp
  rw [one_div_pos]
  have hp_prime : p.Prime := prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ s.prodPrimes := (𝓌                           hp).trans hl
  linarith only [s.nu_lt_one_of_prime p hp_prime hp_dvd]

theorem _root_.SelbergSieve.selbergTerms_mult : 𝓇                                   (SelbergSieve.selbergTerms s) := by
  unfold SelbergSieve.selbergTerms
  arith_mult

theorem _root_.SelbergSieve.one_div_selbergTerms_eq_conv_moebius_nu (l : ℕ) (hl : Squarefree l)
    (hnu_nonzero : s.nu l ≠ 0) : 1 / (SelbergSieve.selbergTerms s) l = ∑ d ∈ l.divisors, (μ <| l / d) * (s.nu d)⁻¹ :=
  by
  rw [SelbergSieve.selbergTerms_apply]
  simp only [one_div, prod_inv_distrib, mul_inv, inv_inv]
  rw [(s.nu_mult).prodPrimeFactors_one_sub_of_squarefree _ hl]
  rw [mul_sum]
  apply symm
  rw [← 𝔎                             fun d e : ℕ => ↑(μ d) * (s.nu e)⁻¹]
  rw [𝓩                            fun d e : ℕ => ↑(μ d) * (s.nu e)⁻¹]
  apply sum_congr rfl; intro d hd
  have hd_dvd : d ∣ l := dvd_of_mem_divisors hd
  rw [←Aux.div_mult_of_dvd_squarefree s.nu s.nu_mult l d (dvd_of_mem_divisors hd) hl, inv_div]
  · ring
  revert hnu_nonzero; contrapose!
  exact Aux.multiplicative_zero_of_zero_dvd s.nu s.nu_mult hl hd_dvd

theorem _root_.SelbergSieve.nu_eq_conv_one_div_selbergTerms (d : ℕ) (hdP : d ∣ s.prodPrimes) :
    (s.nu d)⁻¹ = ∑ l ∈ divisors s.prodPrimes, if l ∣ d then 1 / (SelbergSieve.selbergTerms s) l else 0 := by
  apply symm
  rw [←sum_filter, 𝓢                              prodPrimes_ne_zero hdP]
  have hd_pos : 0 < d := 𝓗                  <| ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
  revert hdP; revert d
  apply (𝔷                                                   _ (fun _ _ => Nat.dvd_trans)).mpr
  intro l _ hlP
  rw [sum_divisorsAntidiagonal' (f:=fun x y => (μ <| x) * (s.nu y)⁻¹) (n:=l)]
  apply symm
  exact one_div_selbergTerms_eq_conv_moebius_nu _ l
    (Squarefree.squarefree_of_dvd hlP s.prodPrimes_squarefree)
    (_root_.ne_of_gt <| nu_pos_of_dvd_prodPrimes hlP)

theorem _root_.SelbergSieve.conv_selbergTerms_eq_selbergTerms_mul_nu {d : ℕ} (hd : d ∣ s.prodPrimes) :
    (∑ l ∈ divisors s.prodPrimes, if l ∣ d then (SelbergSieve.selbergTerms s) l else 0) = (SelbergSieve.selbergTerms s) d * (s.nu d)⁻¹ := by
  calc
    (∑ l ∈ divisors s.prodPrimes, if l ∣ d then (SelbergSieve.selbergTerms s) l else 0) =
        ∑ l ∈ divisors s.prodPrimes, if l ∣ d then (SelbergSieve.selbergTerms s) (d / l) else 0 := by
      rw [← Aux.sum_over_dvd_ite prodPrimes_ne_zero hd,
        ← 𝓩                            fun x _ => (SelbergSieve.selbergTerms s) x,
        𝔎                             fun x _ => (SelbergSieve.selbergTerms s) x, Aux.sum_over_dvd_ite prodPrimes_ne_zero hd]
    _ = (SelbergSieve.selbergTerms s) d * ∑ l ∈ divisors s.prodPrimes, if l ∣ d then 1 / (SelbergSieve.selbergTerms s) l else 0 := by
      rw [mul_sum]; apply sum_congr rfl; intro l hl
      rw [mul_ite_zero]; apply if_ctx_congr Iff.rfl _ (fun _ => rfl); intro h
      rw [← Aux.div_mult_of_dvd_squarefree (SelbergSieve.selbergTerms s) (SelbergSieve.selbergTerms_mult s) d l h]
      · ring
      · apply Squarefree.squarefree_of_dvd hd s.prodPrimes_squarefree
      · apply _root_.ne_of_gt; rw [mem_divisors] at hl; apply SelbergSieve.selbergTerms_pos; exact hl.left
    _ = (SelbergSieve.selbergTerms s) d * (s.nu d)⁻¹ := by rw [← nu_eq_conv_one_div_selbergTerms s d hd]

theorem _root_.SelbergSieve.siftedSum_le_mainSum_errSum_of_UpperBoundSieve (μPlus : UpperBoundSieve) :
    siftedSum (s := s) ≤ s.totalMass * mainSum (s := s) μPlus + errSum (s := s) μPlus := by
  apply siftedSum_le_mainSum_errSum_of_upperMoebius _ μPlus.hμPlus

end SieveLemmas

-- Results about Lambda Squared Sieves
section LambdaSquared

def _root_.SelbergSieve.lambdaSquared (weights : ℕ → ℝ) : ℕ → ℝ := fun d =>
  ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
    if d = Nat.lcm d1 d2 then weights d1 * weights d2 else 0

private theorem _root_.SelbergSieve.lambdaSquared_eq_zero_of_support_wlog {w : ℕ → ℝ} {y : ℝ}
    (hw : ∀ (d : ℕ), ¬d ^ 2 ≤ y → w d = 0)
    {d : ℕ} (hd : ¬↑d ≤ y) (d1 : ℕ) (d2 : ℕ) (h : d = Nat.lcm d1 d2) (hle : d1 ≤ d2) :
    w d1 * w d2 = 0 := by
  rw [hw d2, mul_zero]
  by_contra hyp; apply hd
  apply le_trans _ hyp
  norm_cast
  calc _ ≤ (d1.lcm d2) := by rw [h]
      _ ≤ (d1*d2) := 𝓦               _ _
      _ ≤ _       := ?_
  · rw [sq]; gcongr

theorem _root_.SelbergSieve.lambdaSquared_eq_zero_of_support (w : ℕ → ℝ) (y : ℝ)
    (hw : ∀ d : ℕ, ¬d ^ 2 ≤ y → w d = 0) (d : ℕ) (hd : ¬d ≤ y) :
    SelbergSieve.lambdaSquared w d = 0 := by
  dsimp only [SelbergSieve.lambdaSquared]
  by_cases hy : 0 ≤ y
  swap
  · push Not at hd hy
    have : ∀ d' : ℕ, w d' = 0 := by
      intro d'; apply hw
      have : (0:ℝ) ≤ (d') ^ 2 := by norm_num
      linarith
    apply sum_eq_zero; intro d1 _
    apply sum_eq_zero; intro d2 _
    rw [this d1, this d2]
    simp only [mul_zero, ite_self]
  apply sum_eq_zero; intro d1 _
  apply sum_eq_zero; intro d2 _
  split_ifs with h
  swap
  · rfl
  rcases Nat.le_or_le d1 d2 with hle | hle
  · apply lambdaSquared_eq_zero_of_support_wlog hw hd d1 d2 h hle
  · rw [mul_comm]
    apply lambdaSquared_eq_zero_of_support_wlog hw hd d2 d1
      (Nat.lcm_comm d1 d2 ▸ h) hle

theorem _root_.SelbergSieve.upperMoebius_of_lambda_sq (weights : ℕ → ℝ) (hw : weights 1 = 1) :
    IsUpperMoebius <| SelbergSieve.lambdaSquared weights := by
  dsimp [IsUpperMoebius, SelbergSieve.lambdaSquared]
  intro n
  have h_sq :
    (∑ d ∈ n.divisors, ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
      if d = Nat.lcm d1 d2 then weights d1 * weights d2 else 0) =
      (∑ d ∈ n.divisors, weights d) ^ 2 := by
    rw [sq, mul_sum, Aux.conv_lambda_sq_larger_sum _ n, sum_comm]
    apply sum_congr rfl; intro d1 hd1
    rw [sum_mul, sum_comm]
    apply sum_congr rfl; intro d2 hd2
    rw [sum_ite_eq_of_mem']
    · ring
    rw [mem_divisors, 𝕍              ]
    exact ⟨⟨dvd_of_mem_divisors hd1, dvd_of_mem_divisors hd2⟩, (mem_divisors.mp hd1).2⟩
  rw [h_sq]
  split_ifs with hn
  · rw [hn]; simp [hw]
  · apply sq_nonneg

-- set_option quotPrecheck false
-- variable (s : Sieve)

-- local notation3 "ν" => Sieve.nu s
-- local notation3 "P" => Sieve.prodPrimes s
-- local notation3 "a" => Sieve.weights s
-- local notation3 "X" => Sieve.totalMass s
-- local notation3 "R" => Sieve.rem s
-- local notation3 "g" => Sieve.selbergTerms s

theorem _root_.SelbergSieve.lambdaSquared_mainSum_eq_quad_form (w : ℕ → ℝ) :
    mainSum (s := s) (SelbergSieve.lambdaSquared w) =
      ∑ d1 ∈ divisors s.prodPrimes, ∑ d2 ∈ divisors s.prodPrimes,
        s.nu d1 * w d1 * s.nu d2 * w d2 * (s.nu (d1.gcd d2))⁻¹ := by
  dsimp only [mainSum, SelbergSieve.lambdaSquared]
  trans (∑ d ∈ divisors s.prodPrimes, ∑ d1 ∈ divisors d, ∑ d2 ∈ divisors d,
          if d = d1.lcm d2 then w d1 * w d2 * s.nu d else 0)
  · rw [sum_congr rfl]; intro d _
    rw [sum_mul, sum_congr rfl]; intro d1 _
    rw [sum_mul, sum_congr rfl]; intro d2 _
    rw [ite_zero_mul]

  trans (∑ d ∈ divisors s.prodPrimes, ∑ d1 ∈ divisors s.prodPrimes, ∑ d2 ∈ divisors s.prodPrimes,
          if d = d1.lcm d2 then w d1 * w d2 * s.nu d else 0)
  · apply Aux.conv_lambda_sq_larger_sum
  rw [sum_comm, sum_congr rfl]; intro d1 hd1
  rw [sum_comm, sum_congr rfl]; intro d2 hd2
  have h : d1.lcm d2 ∣ s.prodPrimes :=
    𝕍.mpr               ⟨dvd_of_mem_divisors hd1, dvd_of_mem_divisors hd2⟩
  rw [sum_ite_eq_of_mem' (divisors s.prodPrimes) (d1.lcm d2) _ (mem_divisors.mpr ⟨h, prodPrimes_ne_zero⟩)]
  rw [s.nu_mult.map_lcm]
  · ring
  refine _root_.ne_of_gt (nu_pos_of_dvd_prodPrimes ?_)
  trans d1
  · exact 𝒵                d1 d2
  · exact dvd_of_mem_divisors hd1

theorem _root_.SelbergSieve.lambdaSquared_mainSum_eq_diag_quad_form (w : ℕ → ℝ) :
    mainSum (s := s) (SelbergSieve.lambdaSquared w) =
      ∑ l ∈ divisors s.prodPrimes,
        1 / (SelbergSieve.selbergTerms s) l * (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * w d else 0) ^ 2 :=
  by
  rw [SelbergSieve.lambdaSquared_mainSum_eq_quad_form s w]
  trans (∑ d1 ∈ divisors s.prodPrimes, ∑ d2 ∈ divisors s.prodPrimes, (∑ l ∈ divisors s.prodPrimes,
          if l ∣ d1.gcd d2 then 1 / (SelbergSieve.selbergTerms s) l * (s.nu d1 * w d1) * (s.nu d2 * w d2) else 0))
  · apply sum_congr rfl; intro d1 hd1; apply sum_congr rfl; intro d2 _
    have hgcd_dvd: d1.gcd d2 ∣ s.prodPrimes := Trans.trans (𝒵                d1 d2) (dvd_of_mem_divisors hd1)
    rw [SelbergSieve.nu_eq_conv_one_div_selbergTerms s _ hgcd_dvd, mul_sum]
    apply sum_congr rfl; intro l _
    rw [mul_ite_zero]; apply if_congr Iff.rfl _ rfl
    ring
  trans (∑ l ∈ divisors s.prodPrimes, ∑ d1 ∈ divisors s.prodPrimes, ∑ d2 ∈ divisors s.prodPrimes,
        if l ∣ Nat.gcd d1 d2 then 1 / SelbergSieve.selbergTerms s l * (s.nu d1 * w d1) * (s.nu d2 * w d2) else 0)
  · apply symm; rw [sum_comm, sum_congr rfl]; intro d1 _
    rw [sum_comm]
  apply sum_congr rfl; intro l _
  rw [sq, sum_mul, mul_sum, sum_congr rfl]; intro d1 _
  rw [mul_sum, mul_sum, sum_congr rfl]; intro d2 _
  rw [ite_zero_mul_ite_zero, mul_ite_zero]
  apply if_congr (Nat.dvd_gcd_iff) _ rfl;
  ring

end LambdaSquared

end SelbergSieve

/- ### Vendored from PrimeNumberTheoremAnd/Mathlib/NumberTheory/Sieve/Selberg.lean -/
/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module selberg
-/



/-
# The Selberg Sieve

This file proves `selberg_bound_simple`, the main theorem of the Selberg.
-/


noncomputable section

open scoped BigOperators Classical SelbergSieve ArithmeticFunction.Moebius ArithmeticFunction.omega

open Finset Real Nat SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve

namespace SelbergSieve

variable (s : SelbergSieve)

@[simp]
def _root_.SelbergSieve.selbergBoundingSum : ℝ :=
  ∑ l ∈ divisors s.prodPrimes, if l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l else 0


theorem _root_.SelbergSieve.selbergBoundingSum_pos :
    0 < (SelbergSieve.selbergBoundingSum s) := by
  dsimp only [SelbergSieve.selbergBoundingSum]
  rw [← sum_filter]
  apply sum_pos;
  · intro l hl
    rw [mem_filter, mem_divisors] at hl
    · apply SelbergSieve.selbergTerms_pos _ _ (hl.1.1)
  · simp_rw [𝖇              , mem_filter]; use 1
    constructor
    · apply one_mem_divisors.mpr prodPrimes_ne_zero
    rw [cast_one, one_pow]
    exact s.one_le_level

theorem _root_.SelbergSieve.selbergBoundingSum_ne_zero : (SelbergSieve.selbergBoundingSum s) ≠ 0 := by
  apply _root_.ne_of_gt
  exact s.selbergBoundingSum_pos

theorem _root_.SelbergSieve.selbergBoundingSum_nonneg : 0 ≤ (SelbergSieve.selbergBoundingSum s) := _root_.le_of_lt s.selbergBoundingSum_pos

def _root_.SelbergSieve.selbergWeights : ℕ → ℝ := fun d =>
  if d ∣ s.prodPrimes then
    (s.nu d)⁻¹ * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) d * μ d * (SelbergSieve.selbergBoundingSum s)⁻¹ *
      ∑ m ∈ divisors s.prodPrimes, if (d * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧ m.Coprime d then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) m else 0
  else 0

-- This notation traditionally uses λ, which is unavailable in lean

theorem _root_.SelbergSieve.selbergWeights_eq_zero_of_not_dvd {d : ℕ} (hd : ¬ d ∣ s.prodPrimes) :
    (SelbergSieve.selbergWeights s) d = 0 := by
  rw [SelbergSieve.selbergWeights, if_neg hd]

theorem _root_.SelbergSieve.selbergWeights_eq_zero (d : ℕ) (hd : ¬d ^ 2 ≤ (SelbergSieve.level (self := s))) :
    (SelbergSieve.selbergWeights s) d = 0 := by
  dsimp only [SelbergSieve.selbergWeights]
  split_ifs with h
  · rw [mul_eq_zero_of_right _]
    apply 𝕫                 
    refine fun m hm => if_neg ?_
    intro hyp
    have : (d^2:ℝ) ≤ (d*m)^2 := by
      norm_cast;
      refine Nat.pow_le_pow_left ?h 2
      exact Nat.le_mul_of_pos_right _ (𝔟                       hm)
    linarith [hyp.1]
  · rfl

theorem _root_.SelbergSieve.selbergWeights_mul_mu_nonneg (d : ℕ) (hdP : d ∣ s.prodPrimes) :
    0 ≤ (SelbergSieve.selbergWeights s) d * μ d := by
  dsimp only [SelbergSieve.selbergWeights]
  rw [if_pos hdP, mul_assoc]
  trans ((μ d :ℝ)^2 * (s.nu d)⁻¹ * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) d * (SelbergSieve.selbergBoundingSum s)⁻¹ * ∑ m ∈ divisors s.prodPrimes,
          if (d * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧ Coprime m d then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) m else 0)
  swap
  · apply le_of_eq; ring
  refine mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_
  · apply sq_nonneg
  · rw [inv_nonneg]
    exact le_of_lt <| nu_pos_of_dvd_prodPrimes hdP
  · exact le_of_lt <| SelbergSieve.selbergTerms_pos _ d hdP
  · exact s.selbergBoundingSum_nonneg
  apply sum_nonneg; intro m hm
  split_ifs with h
  · exact le_of_lt <| SelbergSieve.selbergTerms_pos _ m (dvd_of_mem_divisors hm)
  · rfl

lemma _root_.SelbergSieve.sum_mul_subst (k n : ℕ) {f : ℕ → ℝ} (h : ∀ l, l ∣ n → ¬ k ∣ l → f l = 0) :
      ∑ l ∈ n.divisors, f l
    = ∑ m ∈ n.divisors, if k*m ∣ n then f (k*m) else 0 := by
  by_cases hn: n = 0
  · simp [hn]
  by_cases hkn : k ∣ n
  swap
  · rw [sum_eq_zero, sum_eq_zero]
    · rintro m _
      rw [if_neg]
      rintro h
      apply hkn
      exact (𝔳                 k m).trans h
    · intro l hl; apply h l (dvd_of_mem_divisors hl)
      apply fun hkl => hkn <| hkl.trans (dvd_of_mem_divisors hl)
  trans (∑ l ∈ n.divisors, ∑ m ∈ n.divisors, if l=k*m then f l else 0)
  · rw [sum_congr rfl]; intro l hl
    by_cases hkl : k ∣ l
    swap
    · rw [h l (dvd_of_mem_divisors hl) hkl, sum_eq_zero];
      intro m _; rw [ite_id]
    rw [sum_eq_single (l/k)]
    · rw[if_pos]; rw [𝒶                   hkl]
    · intro m _ hmlk
      apply if_neg; revert hmlk; contrapose!; intro hlkm
      rw [hlkm, mul_comm, Nat.mul_div_cancel];
      apply Nat.pos_of_dvd_of_pos hkn (𝓗                  hn)
    · contrapose!; intro _
      rw [mem_divisors]
      exact ⟨Trans.trans (Nat.div_dvd_of_dvd hkl) (dvd_of_mem_divisors hl), hn⟩
  · rw [sum_comm, sum_congr rfl]; intro m _
    split_ifs with hdvd
    · rw [sum_ite_eq_of_mem']
      simp only [mem_divisors, hdvd, ne_eq, hn, not_false_eq_true, and_self]
    · apply sum_eq_zero; intro l hl
      apply if_neg;
      rintro rfl
      simp only [mem_divisors, ne_eq] at hl
      exact hdvd hl.1

--Important facts about the selberg weights
theorem _root_.SelbergSieve.selbergWeights_eq_dvds_sum (d : ℕ) :
    s.nu d * (SelbergSieve.selbergWeights s) d =
      (SelbergSieve.selbergBoundingSum s)⁻¹ * μ d *
        ∑ l ∈ divisors s.prodPrimes, if d ∣ l ∧ l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l else 0 := by
  by_cases h_dvd : d ∣ s.prodPrimes
  swap
  · dsimp only [SelbergSieve.selbergWeights]; rw [if_neg h_dvd]
    rw [sum_eq_zero]
    · ring
    intro l hl; rw [mem_divisors] at hl
    rw [if_neg]; push Not; intro h
    exfalso; exact h_dvd (dvd_trans h hl.left)
  dsimp only [SelbergSieve.selbergWeights]
  rw [if_pos h_dvd]
  repeat rw [mul_sum]
  -- change of variables l=m*d
  apply symm
  rw [SelbergSieve.sum_mul_subst d s.prodPrimes]
  · apply sum_congr rfl
    intro m hm
    rw [mul_ite_zero, ←ite_and, mul_ite_zero, mul_ite_zero]
    apply if_ctx_congr _ _ fun _ => rfl
    · rw [coprime_comm]
      constructor
      · intro h
        push_cast at h
        exact ⟨h.2.2, coprime_of_squarefree_mul
          <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree⟩
      · intro h
        push_cast
        exact ⟨ Coprime.mul_dvd_of_dvd_of_dvd h.2 h_dvd (dvd_of_mem_divisors hm),
          𝔳                 d m, h.1⟩
    · intro h
      trans ((s.nu d)⁻¹ * (s.nu d) * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) d * μ d / (SelbergSieve.selbergBoundingSum s) * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) m)
      · rw [inv_mul_cancel₀ (nu_ne_zero h_dvd),
          (SelbergSieve.selbergTerms_mult _).map_mul_of_coprime <| coprime_comm.mp h.2]
        ring
      ring
  · intro l _ hdl
    rw [if_neg, mul_zero]
    push Not; intro h; contradiction

theorem _root_.SelbergSieve.selbergWeights_diagonalisation (l : ℕ) (hl : l ∈ divisors s.prodPrimes) :
    (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * (SelbergSieve.selbergWeights s) d else 0) =
      if l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0 := by
  calc
    (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * (SelbergSieve.selbergWeights s) d else 0) =
        ∑ d ∈ divisors s.prodPrimes, ∑ k ∈ divisors s.prodPrimes,
          if l ∣ d ∧ d ∣ k ∧ k ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) k * (SelbergSieve.selbergBoundingSum s)⁻¹ * (μ d:ℝ) else 0 := by
      apply sum_congr rfl; intro d _
      rw [SelbergSieve.selbergWeights_eq_dvds_sum, ← boole_mul, mul_sum, mul_sum]
      apply sum_congr rfl; intro k _
      rw [mul_ite_zero, ite_zero_mul_ite_zero]
      apply if_ctx_congr Iff.rfl _ (fun _ => rfl);
      intro _; ring
    _ = ∑ k ∈ divisors s.prodPrimes, if k ^ 2 ≤ (SelbergSieve.level (self := s)) then
            (∑ d ∈ divisors s.prodPrimes, if l ∣ d ∧ d ∣ k then (μ d:ℝ) else 0) * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) k * (SelbergSieve.selbergBoundingSum s)⁻¹
          else 0 := by
      rw [sum_comm]; apply sum_congr rfl; intro k _
      apply symm
      rw [← boole_mul, sum_mul, sum_mul, mul_sum, sum_congr rfl]
      intro d _
      rw [ite_zero_mul, ite_zero_mul, ite_zero_mul, one_mul, ←ite_and]
      apply if_ctx_congr _ _ (fun _ => rfl)
      · tauto
      intro _; ring
    _ = if l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0 := by
      rw [← sum_ite_eq_of_mem' (divisors s.prodPrimes) l (fun _ => if l^2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0) hl]
      apply sum_congr rfl; intro k hk
      rw [Aux.moebius_inv_dvd_lower_bound_real s.prodPrimes_squarefree l _ (dvd_of_mem_divisors hk),
        ←ite_and, ite_zero_mul, ite_zero_mul, ← ite_and]
      apply if_ctx_congr _ _ fun _ => rfl
      · rw [and_comm, eq_comm]; apply and_congr_right
        intro heq; rw [heq]
      · intro h; rw [h.1]; ring

def _root_.SelbergSieve.selbergMuPlus : ℕ → ℝ :=
  SelbergSieve.lambdaSquared (SelbergSieve.selbergWeights s)


theorem _root_.SelbergSieve.weight_one_of_selberg : (SelbergSieve.selbergWeights s) 1 = 1 := by
  dsimp only [SelbergSieve.selbergWeights]
  rw [if_pos (one_dvd s.prodPrimes), s.nu_mult.left, (SelbergSieve.selbergTerms_mult _).map_one]
  simp only [inv_one, mul_one, isUnit_one, IsUnit.squarefree, moebius_apply_of_squarefree,
    cardFactors_one, _root_.pow_zero, Int.cast_one, SelbergSieve.selbergBoundingSum, one_mul,
    coprime_one_right_eq_true, and_true, cast_one]
  rw [inv_mul_cancel₀]
  convert! s.selbergBoundingSum_ne_zero

theorem _root_.SelbergSieve.selbergμPlus_eq_zero (d : ℕ) (hd : ¬d ≤ (SelbergSieve.level (self := s))) : (SelbergSieve.selbergMuPlus s) d = 0 := by
  apply SelbergSieve.lambdaSquared_eq_zero_of_support _ (SelbergSieve.level (self := s)) _ d hd
  apply s.selbergWeights_eq_zero

def _root_.SelbergSieve.selbergUbSieve : SelbergSieve.UpperBoundSieve :=
  ⟨(SelbergSieve.selbergMuPlus s), SelbergSieve.upperMoebius_of_lambda_sq (SelbergSieve.selbergWeights s) (s.weight_one_of_selberg)⟩

-- proved for general lambda squared sieves
theorem _root_.SelbergSieve.mainSum_eq_diag_quad_form :
    mainSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) =
      ∑ l ∈ divisors s.prodPrimes,
        1 / (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l *
          (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * (SelbergSieve.selbergWeights s) d else 0) ^ 2 :=
  by apply SelbergSieve.lambdaSquared_mainSum_eq_diag_quad_form

theorem _root_.SelbergSieve.selberg_bound_simple_mainSum :
    mainSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) = (SelbergSieve.selbergBoundingSum s)⁻¹ := by
  rw [SelbergSieve.mainSum_eq_diag_quad_form]
  trans (∑ l ∈ divisors s.prodPrimes, (if l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * ((SelbergSieve.selbergBoundingSum s)⁻¹) ^ 2 else 0))
  · apply sum_congr rfl; intro l hl
    rw [s.selbergWeights_diagonalisation l hl, ite_pow, zero_pow two_ne_zero, mul_ite_zero]
    apply if_congr Iff.rfl _ rfl
    trans (1/(SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * (μ l:ℝ)^2  * ((SelbergSieve.selbergBoundingSum s)⁻¹) ^ 2)
    · ring
    norm_cast; rw [moebius_sq_eq_one_of_squarefree <| squarefree_of_mem_divisors_prodPrimes hl]
    rw [one_div_mul_cancel <| _root_.ne_of_gt <| SelbergSieve.selbergTerms_pos _ l <| dvd_of_mem_divisors hl]
    ring
  conv => {lhs; congr; {skip}; {ext i; rw [← ite_zero_mul]}}
  dsimp only [SelbergSieve.selbergBoundingSum]
  rw [←sum_mul, sq, ←mul_assoc, mul_inv_cancel₀]
  · ring
  · apply _root_.ne_of_gt; apply SelbergSieve.selbergBoundingSum_pos

lemma _root_.SelbergSieve.eq_gcd_mul_of_dvd_of_coprime {k d m : ℕ} (hkd : k ∣ d) (hmd : Coprime m d) (hk : k ≠ 0) :
    k = d.gcd (k*m) := by
  obtain ⟨r, hr⟩ := hkd
  have hrdvd : r ∣ d := by use k; rw [mul_comm]; exact hr
  apply symm; rw [hr, 𝕆               , mul_eq_left₀ hk, Nat.gcd_comm]
  apply Coprime.coprime_dvd_right hrdvd hmd

private lemma _root_.SelbergSieve._helper {k m d : ℕ} (hkd : k ∣ d) (hk : k ∈ divisors s.prodPrimes) (hm : m ∈ divisors s.prodPrimes) :
    k * m ∣ s.prodPrimes ∧ k = Nat.gcd d (k * m) ∧ (k * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ↔
    (k * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧ Coprime m d := by
  constructor
  · intro h
    constructor
    · exact h.2.2
    · obtain ⟨r, hr⟩ := hkd
      rw [hr, 𝕆               , eq_comm, mul_eq_left₀ (by rintro rfl; simp at hk ⊢)] at h
      rw [hr, coprime_comm]; apply Coprime.mul_left
      · apply coprime_of_squarefree_mul <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree
      · exact h.2.1
  · intro h
    constructor
    · apply 𝕞                                
      · rw [coprime_comm]; exact Coprime.coprime_dvd_right hkd h.2
      · exact dvd_of_mem_divisors hk
      · exact dvd_of_mem_divisors hm
    constructor
    · exact SelbergSieve.eq_gcd_mul_of_dvd_of_coprime hkd h.2 (by rintro rfl; simp at hk ⊢)
    · exact h.1

theorem _root_.SelbergSieve.selbergBoundingSum_ge {d : ℕ} (hdP : d ∣ s.prodPrimes) :
    (SelbergSieve.selbergBoundingSum s) ≥ (SelbergSieve.selbergWeights s) d * ↑(μ d) * (SelbergSieve.selbergBoundingSum s) := by
  calc
  _ = (∑ k ∈ divisors s.prodPrimes, ∑ l ∈ divisors s.prodPrimes, if k = d.gcd l ∧ l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l else 0) := by
    dsimp only [SelbergSieve.selbergBoundingSum]
    rw [sum_comm, sum_congr rfl]; intro l _
    simp_rw [ite_and]
    rw [sum_ite_eq_of_mem']
    · rw [mem_divisors]
      exact ⟨(𝒵                d l).trans (hdP), prodPrimes_ne_zero⟩
  _ = (∑ k ∈ divisors s.prodPrimes,
          if k ∣ d then
            (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) k * ∑ m ∈ divisors s.prodPrimes, if (k * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧ m.Coprime d then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) m else 0
          else 0) := by
    apply sum_congr rfl; intro k hk
    rw [mul_sum]
    split_ifs with hkd
    swap
    · rw [sum_eq_zero]; intro l _
      rw [if_neg]
      push Not; intro h; exfalso
      rw [h] at hkd
      exact hkd <| 𝒵                d l
    rw [SelbergSieve.sum_mul_subst k s.prodPrimes, sum_congr rfl]
    · intro m hm
      rw [mul_ite_zero, ← ite_and]
      apply if_ctx_congr _ _ fun _ => rfl
      · exact_mod_cast s._helper hkd hk hm
      · intro h
        apply (SelbergSieve.selbergTerms_mult _).map_mul_of_coprime
        rw [gcd_comm]; apply h.2.coprime_dvd_right hkd
    · intro l _ hkl; apply if_neg
      push Not; intro h; exfalso
      rw [h] at hkl; exact hkl (𝓁                 d l)
  _ ≥ (∑ k ∈ divisors s.prodPrimes, if k ∣ d
          then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) k * ∑ m ∈ divisors s.prodPrimes, if (d * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧ m.Coprime d then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) m else 0
          else 0 ) := by
    apply sum_le_sum; intro k _
    split_ifs with hkd
    swap
    · rfl
    apply mul_le_mul le_rfl _ _ (le_of_lt <| SelbergSieve.selbergTerms_pos _ k <| hkd.trans hdP)
    · apply sum_le_sum; intro m hm
      split_ifs with h h' h'
      · rfl
      · exfalso; apply h'
        refine ⟨?_, h.2⟩
        · trans ((d*m)^2:ℝ)
          · norm_cast; gcongr
            refine 𝓂             ?_ hkd
            apply 𝓗                 ; apply ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
          exact h.1
      · refine le_of_lt <| SelbergSieve.selbergTerms_pos _ m <| dvd_of_mem_divisors hm
      · rfl
    apply sum_nonneg; intro m hm
    split_ifs
    · apply le_of_lt <| SelbergSieve.selbergTerms_pos _ m <| dvd_of_mem_divisors hm
    · rfl
  _ = _ := by
    conv => enter [1, 2, k]; rw [← ite_zero_mul]
    rw [←sum_mul, SelbergSieve.conv_selbergTerms_eq_selbergTerms_mul_nu _ hdP]
    trans ((SelbergSieve.selbergBoundingSum s) * (SelbergSieve.selbergBoundingSum s)⁻¹ * (μ d:ℝ)^2 * (s.nu d)⁻¹ * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) d * (∑ m ∈ divisors s.prodPrimes, if (d*m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧
      Coprime m d then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) m else 0))
    · rw [mul_inv_cancel₀, ←Int.cast_pow, moebius_sq_eq_one_of_squarefree]
      · ring
      · exact Squarefree.squarefree_of_dvd hdP s.prodPrimes_squarefree
      · exact _root_.ne_of_gt <| s.selbergBoundingSum_pos
    dsimp only [SelbergSieve.selbergWeights]; rw [if_pos hdP]
    ring

theorem _root_.SelbergSieve.selberg_bound_weights (d : ℕ) : |(SelbergSieve.selbergWeights s) d| ≤ 1 := by
  by_cases hdP : d ∣ s.prodPrimes
  swap
  · rw [s.selbergWeights_eq_zero_of_not_dvd hdP]; simp only [zero_le_one, abs_zero]
  have : 1*(SelbergSieve.selbergBoundingSum s) ≥ (SelbergSieve.selbergWeights s) d * ↑(μ d) * (SelbergSieve.selbergBoundingSum s) := by
    rw[one_mul]
    exact s.selbergBoundingSum_ge hdP
  replace this : (SelbergSieve.selbergWeights s) d * μ d ≤ 1 := by
    apply le_of_mul_le_mul_of_pos_right this (s.selbergBoundingSum_pos)
  convert this using 1
  rw [← abs_of_nonneg <| s.selbergWeights_mul_mu_nonneg d hdP,
    abs_mul, ←Int.cast_abs, abs_moebius_eq_one_of_squarefree <|
    (s.prodPrimes_squarefree.squarefree_of_dvd hdP), Int.cast_one, mul_one]


theorem _root_.SelbergSieve.selberg_bound_muPlus (n : ℕ) (hn : n ∈ divisors s.prodPrimes) :
    |(SelbergSieve.selbergMuPlus s) n| ≤ (3:ℝ) ^ ω n := by
  let f : ℕ → ℕ → ℝ := fun x z : ℕ => if n = x.lcm z then 1 else 0
  dsimp only [SelbergSieve.selbergMuPlus, SelbergSieve.lambdaSquared]
  calc
    |∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, if n = d1.lcm d2 then (SelbergSieve.selbergWeights s) d1 * (SelbergSieve.selbergWeights s) d2 else 0| ≤
        ∑ d1 ∈ n.divisors, |∑ d2 ∈ n.divisors, if n = d1.lcm d2 then (SelbergSieve.selbergWeights s) d1 * (SelbergSieve.selbergWeights s) d2 else 0| := ?_
    _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, |if n = d1.lcm d2 then (SelbergSieve.selbergWeights s) d1 * (SelbergSieve.selbergWeights s) d2 else 0| := ?_
    _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, f d1 d2 := ?_
    _ = (n.divisors ×ˢ n.divisors).sum fun p => f p.fst p.snd := ?_
    _ = 𝖅           ((n.divisors ×ˢ n.divisors).filter fun p : ℕ × ℕ => n = p.fst.lcm p.snd) := ?_
    _ = (3:ℕ) ^ ω n := ?_
    _ = (3:ℝ) ^ ω n := ?_
  · apply abs_sum_le_sum_abs
  · gcongr; apply abs_sum_le_sum_abs
  · gcongr with d1 _ d2
    rw [apply_ite abs, abs_zero, abs_mul]
    simp only [f]
    by_cases h : n = d1.lcm d2
    · rw [if_pos h, if_pos h]
      apply mul_le_one₀ (s.selberg_bound_weights d1) (abs_nonneg <| (SelbergSieve.selbergWeights s) d2)
        (s.selberg_bound_weights d2)
    rw [if_neg h, if_neg h]
  · rw [← 𝕨                  ]
  · rw [← sum_filter, 𝒽               , smul_one_eq_cast]
  · norm_cast
    simp [← card_pair_lcm_eq (squarefree_of_mem_divisors_prodPrimes hn), eq_comm]
  norm_num

theorem _root_.SelbergSieve.selberg_bound_simple_errSum :
    errSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) ≤
      ∑ d ∈ divisors s.prodPrimes, if (d : ℝ) ≤ (SelbergSieve.level (self := s)) then (3:ℝ) ^ ω d * |s.rem d| else 0 := by
  dsimp only [errSum]
  gcongr with d hd
  split_ifs with h
  · apply mul_le_mul _ le_rfl (abs_nonneg <| s.rem d) (pow_nonneg _ <| ω d)
    · apply s.selberg_bound_muPlus d hd
    · norm_num
  · rw [s.selbergμPlus_eq_zero d h, abs_zero, zero_mul]

theorem _root_.SelbergSieve.selberg_bound_simple :
    siftedSum (s := s.toBoundingSieve) ≤
      s.totalMass / (SelbergSieve.selbergBoundingSum s) +
        ∑ d ∈ divisors s.prodPrimes, if (d : ℝ) ≤ (SelbergSieve.level (self := s)) then (3:ℝ) ^ ω d * |s.rem d| else 0 := by
  let μPlus := SelbergSieve.selbergUbSieve s
  calc
    siftedSum ≤ s.totalMass * mainSum μPlus + errSum μPlus :=
      SelbergSieve.siftedSum_le_mainSum_errSum_of_UpperBoundSieve _ μPlus
    _ ≤ _ := ?_
  gcongr
  · erw [s.selberg_bound_simple_mainSum, div_eq_mul_inv]
  · apply s.selberg_bound_simple_errSum

end SelbergSieve

/- ### Vendored from PrimeNumberTheoremAnd/Mathlib/NumberTheory/Sieve/SelbergBounds.lean -/
/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk
-/





/-
# Bounds for the Selberg sieve
This file proves a number of results to help bound `Sieve.selbergSum`

## Main Results
* `selbergBoundingSum_ge_sum_div`: If `ν` is completely multiplicative then `S ≥ ∑_{n ≤ √y}, ν n`
* `boundingSum_ge_log`: If `ν n = 1 / n` then `S ≥ log y / 2`
* `rem_sum_le_of_const`: If `R_d ≤ C` then the error term is at most `C * y * (1 + log y)^3`
-/


open scoped Nat ArithmeticFunction BigOperators Classical ArithmeticFunction.zeta
  ArithmeticFunction.omega
open BoundingSieve SelbergSieve

noncomputable section
namespace Sieve

lemma _root_.Sieve.prodDistinctPrimes_squarefree (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  refine Iff.mpr 𝔂                                   ?_
  intro p hp; by_contra h_dvd
  by_cases hps : p ∈ s
  · rw [←𝕴                     (a:=p) (h := hps), mul_dvd_mul_iff_left (𝕡                 hp)]
      at h_dvd
    obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd h_dvd
    rw [𝓜               ] at hq
    exact hq.1.1 <| symm <| (𝓀                          hp (h q hq.1.2)).mp hq.2
  · have : p ∣ ∏ p ∈ s, p := Trans.trans (dvd_mul_right p p) h_dvd
    obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd this
    have heq : p = q := by
      rw [←𝓀                          hp (h q hq.1)]
      exact hq.2
    rw [heq] at hps; exact hps hq.1

lemma _root_.Sieve.primorial_squarefree (n : ℕ) : Squarefree (primorial n) := by
  apply Sieve.prodDistinctPrimes_squarefree
  simp_rw [𝒞                ];
  exact fun _ h => h.2

theorem _root_.Sieve.prime_dvd_primorial_iff (n p : ℕ) (hp : p.Prime) :
    p ∣ primorial n ↔ p ≤ n := by
  unfold primorial
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ i, i ∈ 𝔑             Nat.Prime (𝒯            (n + 1)) ∧ p ∣ i :=
      hp.prime.exists_mem_finset_dvd h
    rw [𝒞                , 𝒴               ] at hq
    rw [prime_dvd_prime_iff_eq (𝔥               hp) (𝔥               hq.1.2)] at hq
    rw [hq.2]
    exact 𝕌.mp               hq.1.1
  · intro h
    apply 𝔙                     
    rw [𝒞                , 𝒴               ]
    exact ⟨𝕌.mpr               h, hp⟩

theorem _root_.Sieve.siftedSum_eq (s : SelbergSieve) (hw : ∀ i ∈ s.support, s.weights i = 1) (z : ℝ)
    (hz : 1 ≤ z) (hP : s.prodPrimes = primorial (𝕟         z)) :
    siftedSum (s := s.toBoundingSieve) =
    (s.support.filter (fun d => ∀ p:ℕ, p.Prime → p ≤ z → ¬p ∣ d)).card := by
  dsimp only [siftedSum]
  rw [𝖃                      , ←𝓰                , 𝕖           ]
  apply 𝒳               
  · rw [hP]
    ext d; constructor
    · intro hd
      rw [𝒞                ] at *
      constructor
      · exact hd.1
      · intro p hpp hpy
        rw [←𝕢                             hpp]
        apply 𝓆                            _ hd.2
        rw [Sieve.prime_dvd_primorial_iff _ _ hpp]
        apply 𝓑            hpy
    · intro h
      rw [𝒞                ] at *
      constructor
      · exact h.1
      refine Nat.coprime_of_dvd ?_
      intro p hp
      erw [Sieve.prime_dvd_primorial_iff _ _ hp]
      intro hpy
      apply h.2 p hp
      trans ↑(𝕟         z)
      · norm_cast
      · apply 𝓭           
        linarith only [hz]
  simp_rw [Nat.cast_one]
  intro x hx
  simp only [𝒞                ] at hx
  apply hw x hx.1

theorem _root_.Sieve.prod_primes_dvd_of_dvd (P : ℕ) {s : Finset ℕ} (h : ∀ p ∈ s, p ∣ P) (h' : ∀ p ∈ s, p.Prime) :
    ∏ p ∈ s, p ∣ P := by
  simp_rw [Nat.prime_iff] at h'
  apply 𝕰                      _ h' h

end Sieve
end

end
end
end

end

section
/-
# Erdős 884 — Lemma B auxiliary sums (TauBound and B.4)

Exports:
* `sum_inv_le_one_add_log` : `∑_{1 ≤ e ≤ y} 1/e ≤ 1 + log y`
* `sum_pow_primeFactors_le` : `∑_{1 ≤ d ≤ y} c^{ω(d)} ≤ y (1 + log y)^{c-1}` for `c ≥ 1`
* `sum_totient_ratio_sq_le` : `∑_{1 ≤ h ≤ N} (h/φ(h))² ≤ 200 N`
-/


/- ### Harmonic sum: `∑_{e ≤ y} 1/e ≤ 1 + log y` -/

lemma one_add_log_natCast_nonneg (y : ℕ) : (0:ℝ) ≤ 1 + 𝒢        y := by
  have := 𝖒                       y
  linarith

theorem sum_inv_le_one_add_log (y : ℕ) :
    ∑ e ∈ 𝒜          1 y, ((e:ℝ))⁻¹ ≤ 1 + 𝒢        y := by
  have h1 : ((harmonic y : ℚ) : ℝ) = ∑ e ∈ 𝒜          1 y, ((e:ℝ))⁻¹ := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rfl
  rw [← h1]
  exact_mod_cast harmonic_le_one_add_log y

/- ### Telescoping: `∑_{2 ≤ n ≤ M} 2/(n-1)² ≤ 4 - 4/M` -/

lemma sum_two_div_sq_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ 𝒜          2 M, 2 / (((n:ℝ) - 1) ^ 2) ≤ 4 - 4 / (M:ℝ) := by
  induction M, hM using 𝕄                with
  | base =>
    rw [𝖌                   (by omega)]
    norm_num
  | succ M hM ih =>
    rw [𝕮                       (by omega : 2 ≤ M + 1)]
    have hM' : (1:ℝ) ≤ (M:ℝ) := by exact_mod_cast hM
    have hM0 : (0:ℝ) < (M:ℝ) := by linarith
    have hM1 : (0:ℝ) < (M:ℝ) + 1 := by linarith
    have key : 2 / ((M:ℝ)) ^ 2 ≤ 4 / (M:ℝ) - 4 / ((M:ℝ) + 1) := by
      rw [div_sub_div _ _ hM0.ne' hM1.ne']
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ((M:ℝ) - 1)]
    push_cast
    have e1 : (M:ℝ) + 1 - 1 = (M:ℝ) := by ring
    rw [e1]
    linarith [ih]

/- ### Pointwise bound `(c+1)^{ω d} ≤ ∑_{e ∣ d} c^{ω e}` -/

lemma pow_card_powerset_expand (c : ℕ) (P : Finset ℕ) :
    ((c:ℝ) + 1) ^ P.card = ∑ S ∈ P.powerset, (c:ℝ) ^ S.card := by
  classical
  calc ((c:ℝ) + 1) ^ P.card
      = ∏ _p ∈ P, ((c:ℝ) + 1) := by rw [𝓱                ]
    _ = ∑ S ∈ P.powerset, (∏ _p ∈ S, (c:ℝ)) * ∏ _p ∈ P \ S, 1 := 𝔱               _ _ _
    _ = ∑ S ∈ P.powerset, (c:ℝ) ^ S.card := by simp [𝓱                ]

lemma pow_omega_le_sum_divisors (c : ℕ) {d : ℕ} (hd : d ≠ 0) :
    ((c:ℝ) + 1) ^ d.primeFactors.card
      ≤ ∑ e ∈ d.divisors, (c:ℝ) ^ e.primeFactors.card := by
  classical
  have hprime : ∀ S ∈ d.primeFactors.powerset, ∀ p ∈ S, Nat.Prime p := fun S hS p hp =>
    𝒱                             (𝓏.mp                   hS hp)
  have hinj : 𝕁         (fun S : Finset ℕ => ∏ p ∈ S, p) ↑d.primeFactors.powerset := by
    intro S hS T hT hST
    rw [𝒷             ] at hS hT
    have h1 := 𝓻                     (hprime S hS)
    have h2 := 𝓻                     (hprime T hT)
    dsimp only at hST
    rw [← h1, ← h2, hST]
  calc ((c:ℝ) + 1) ^ d.primeFactors.card
      = ∑ S ∈ d.primeFactors.powerset, (c:ℝ) ^ S.card := pow_card_powerset_expand c _
    _ = ∑ S ∈ d.primeFactors.powerset, (c:ℝ) ^ (∏ p ∈ S, p).primeFactors.card :=
        𝒳                rfl fun S hS => by rw [𝓻                     (hprime S hS)]
    _ = ∑ e ∈ d.primeFactors.powerset.image (fun S => ∏ p ∈ S, p),
          (c:ℝ) ^ e.primeFactors.card :=
        (𝔅                (f := fun e => (c:ℝ) ^ e.primeFactors.card) hinj).symm
    _ ≤ ∑ e ∈ d.divisors, (c:ℝ) ^ e.primeFactors.card := by
        apply 𝒬                                    
        · intro e he
          rw [𝓴               ] at he
          obtain ⟨S, hS, rfl⟩ := he
          rw [𝓵               ]
          exact ⟨(𝔇                              S d.primeFactors (fun p => p)
            (𝓏.mp                   hS)).trans (𝔗                         d), hd⟩
        · intro e _ _
          positivity

/- ### Hyperbola-style swap for `∑_{d ≤ y} ∑_{ef = d}` -/

lemma sum_sum_divisorsAntidiagonal_le (F : ℕ → ℝ) (_hF : ∀ n, 0 ≤ F n) (y : ℕ) :
    ∑ d ∈ 𝒜          1 y, ∑ p ∈ d.divisorsAntidiagonal, F p.2
      ≤ ∑ e ∈ 𝒜          1 y, ∑ f ∈ 𝒜          1 (y / e), F f := by
  classical
  have swap : ∑ d ∈ 𝒜          1 y, ∑ p ∈ d.divisorsAntidiagonal, F p.2
      = ∑ p ∈ (𝒜          1 y ×ˢ 𝒜          1 y).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ y),
          ∑ _d ∈ ({p.1 * p.2} : Finset ℕ), F p.2 := by
    apply 𝔮               
    intro d p
    simp only [Nat.mem_divisorsAntidiagonal, 𝒦             , 𝒞                ,
      𝒸                 , 𝓋                   ]
    constructor
    · rintro ⟨⟨hd1, hd2⟩, heq, hne⟩
      have hp1 : 1 ≤ p.1 := 𝓚.mpr                      fun h => hne (by rw [← heq, h, zero_mul])
      have hp2 : 1 ≤ p.2 := 𝓚.mpr                      fun h => hne (by rw [← heq, h, mul_zero])
      have hle1 : p.1 ≤ y :=
        le_trans (le_trans (le_mul_of_one_le_right (𝓲           _) hp2) heq.le) hd2
      have hle2 : p.2 ≤ y :=
        le_trans (le_trans (le_mul_of_one_le_left (𝓲           _) hp1) heq.le) hd2
      exact ⟨heq.symm, ⟨⟨hp1, hle1⟩, hp2, hle2⟩, le_of_eq_of_le heq hd2⟩
    · rintro ⟨hdeq, ⟨⟨hp11, hp12⟩, hp21, hp22⟩, hmul⟩
      subst hdeq
      refine ⟨⟨?_, hmul⟩, rfl, ?_⟩
      · exact 𝓚.mpr                      (𝓸               (by omega) (by omega))
      · exact 𝓸               (by omega) (by omega)
  have hdisj : (↑(𝒜          1 y) : Set ℕ).PairwiseDisjoint
      (fun e => ({e} : Finset ℕ) ×ˢ 𝒜          1 (y / e)) := by
    intro e1 _ e2 _ hne
    simp only [Function.onFun]
    rw [𝕻                   ]
    rintro ⟨a, b⟩ h1 h2
    simp only [𝒸                 , 𝓋                   ] at h1 h2
    exact hne (h1.1.symm.trans h2.1)
  have hTU : (𝒜          1 y ×ˢ 𝒜          1 y).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ y)
      = (𝒜          1 y).biUnion (fun e => ({e} : Finset ℕ) ×ˢ 𝒜          1 (y / e)) := by
    ext ⟨a, b⟩
    simp only [𝒞                , 𝒸                 , 𝒦             , 𝓬                 ,
      𝓋                   ]
    constructor
    · rintro ⟨⟨⟨ha1, ha2⟩, hb1, hb2⟩, hab⟩
      exact ⟨a, ⟨ha1, ha2⟩, rfl,
        hb1, (𝔤                     (by omega : 0 < a)).mpr (by rw [mul_comm]; exact hab)⟩
    · rintro ⟨e, ⟨he1, he2⟩, rfl, hb1, hb2⟩
      have hba : b * a ≤ y := (𝔤                     (by omega : 0 < a)).mp hb2
      exact ⟨⟨⟨he1, he2⟩, hb1, le_trans hb2 (𝓦               y a)⟩,
        by rw [mul_comm]; exact hba⟩
  rw [swap]
  simp only [𝕦                   ]
  rw [hTU, 𝔧                  hdisj]
  apply le_of_eq
  refine 𝒳                rfl fun e _ => ?_
  rw [𝓫                 ]
  simp

/- ### TauBound: `∑_{d ≤ y} c^{ω(d)} ≤ y (1 + log y)^{c-1}` -/

theorem sum_pow_primeFactors_le (c y : ℕ) (hc : 1 ≤ c) :
    ∑ d ∈ 𝒜          1 y, (c:ℝ) ^ (d.primeFactors.card) ≤ (y:ℝ) * (1 + 𝒢        y)^(c-1) := by
  induction c, hc using 𝕄                generalizing y with
  | base => simp [𝓮           ]
  | succ c hc ih =>
    have step1 : ∑ d ∈ 𝒜          1 y, ((c:ℝ) + 1) ^ d.primeFactors.card
        ≤ ∑ d ∈ 𝒜          1 y, ∑ p ∈ d.divisorsAntidiagonal, (c:ℝ) ^ p.2.primeFactors.card := by
      apply 𝒪                
      intro d hd
      rw [𝒦             ] at hd
      have hconv : ∑ p ∈ d.divisorsAntidiagonal, (c:ℝ) ^ p.2.primeFactors.card
          = ∑ e ∈ d.divisors, (c:ℝ) ^ e.primeFactors.card := by
        rw [𝓩                            (M := ℝ)
          (fun _ j => (c:ℝ) ^ j.primeFactors.card) (n := d)]
        exact Nat.sum_div_divisors (α := ℝ) d (fun e => (c:ℝ) ^ e.primeFactors.card)
      rw [hconv]
      exact pow_omega_le_sum_divisors c (by omega)
    have step2 := sum_sum_divisorsAntidiagonal_le (fun n => (c:ℝ) ^ n.primeFactors.card)
      (fun n => by positivity) y
    have step3 : ∑ e ∈ 𝒜          1 y, ∑ f ∈ 𝒜          1 (y / e), (c:ℝ) ^ f.primeFactors.card
        ≤ ∑ e ∈ 𝒜          1 y, (y:ℝ) / e * (1 + 𝒢        y) ^ (c - 1) := by
      apply 𝒪                
      intro e he
      rw [𝒦             ] at he
      have h1 : (((y / e : ℕ)):ℝ) ≤ (y:ℝ) / e := 𝔐              
      have hde : 1 ≤ y / e := (Nat.one_le_div_iff (by omega)).mpr he.2
      have h2 : 𝒢        ((y / e : ℕ):ℝ) ≤ 𝒢        (y:ℝ) := by
        apply 𝓈              
        · exact_mod_cast hde
        · exact_mod_cast 𝓦               y e
      have h3 : (0:ℝ) ≤ 1 + 𝒢        ((y / e : ℕ):ℝ) := one_add_log_natCast_nonneg _
      calc ∑ f ∈ 𝒜          1 (y / e), (c:ℝ) ^ f.primeFactors.card
          ≤ ((y / e : ℕ):ℝ) * (1 + 𝒢        ((y / e : ℕ):ℝ)) ^ (c - 1) := ih (y / e)
        _ ≤ (y:ℝ) / e * (1 + 𝒢        (y:ℝ)) ^ (c - 1) := by
            apply mul_le_mul h1 _ (pow_nonneg h3 _) (by positivity)
            exact pow_le_pow_left₀ h3 (by linarith) _
    have step5 : ∑ e ∈ 𝒜          1 y, (y:ℝ) / e * (1 + 𝒢        y) ^ (c - 1)
        ≤ (y:ℝ) * (1 + 𝒢        y) ^ c := by
      have h0 : (0:ℝ) ≤ 1 + 𝒢        y := one_add_log_natCast_nonneg y
      have hb : (0:ℝ) ≤ (y:ℝ) * (1 + 𝒢        y) ^ (c - 1) :=
        mul_nonneg (𝓧               y) (pow_nonneg h0 _)
      have hrw : ∑ e ∈ 𝒜          1 y, (y:ℝ) / e * (1 + 𝒢        y) ^ (c - 1)
          = (y:ℝ) * (1 + 𝒢        y) ^ (c - 1) * ∑ e ∈ 𝒜          1 y, ((e:ℝ))⁻¹ := by
        rw [𝓪             ]
        refine 𝒳                rfl fun e _ => ?_
        rw [div_eq_mul_inv]
        ring
      rw [hrw]
      calc (y:ℝ) * (1 + 𝒢        y) ^ (c - 1) * ∑ e ∈ 𝒜          1 y, ((e:ℝ))⁻¹
          ≤ (y:ℝ) * (1 + 𝒢        y) ^ (c - 1) * (1 + 𝒢        y) :=
            mul_le_mul_of_nonneg_left (sum_inv_le_one_add_log y) hb
        _ = (y:ℝ) * (1 + 𝒢        y) ^ (c - 1 + 1) := by rw [pow_succ]; ring
        _ = (y:ℝ) * (1 + 𝒢        y) ^ c := by rw [Nat.sub_add_cancel hc]
    rw [𝔰                 ]
    push_cast
    exact le_trans step1 (le_trans step2 (le_trans step3 step5))

/- ### B.4: `∑_{h ≤ N} (h/φ(h))² ≤ 200 N` -/

/-- The weight `(2p-1)/(p-1)²`, so that `(p/(p-1))² = 1 + totientWeight p`. -/
noncomputable def totientWeight (p : ℕ) : ℝ := (2 * (p:ℝ) - 1) / ((p:ℝ) - 1) ^ 2

lemma totientWeight_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ totientWeight p := by
  have h2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
  unfold totientWeight
  apply div_nonneg
  · linarith
  · positivity

/-- Expansion of a product of `1 + g p` as a sum over subsets. -/
lemma prod_one_add_expand (P : Finset ℕ) (g : ℕ → ℝ) :
    ∏ p ∈ P, (1 + g p) = ∑ S ∈ P.powerset, ∏ p ∈ S, g p := by
  classical
  calc ∏ p ∈ P, (1 + g p)
      = ∏ p ∈ P, (g p + 1) := 𝓉                 rfl fun p _ => add_comm 1 (g p)
    _ = ∑ S ∈ P.powerset, (∏ p ∈ S, g p) * ∏ p ∈ P \ S, 1 := 𝔱               _ _ _
    _ = ∑ S ∈ P.powerset, ∏ p ∈ S, g p := by simp

/-- `(h/φ(h))² = ∏_{p ∣ h} (1 + (2p-1)/(p-1)²)`. -/
lemma totient_ratio_sq_eq_prod {h : ℕ} (hh : 1 ≤ h) :
    ((h:ℝ) / (𝒰           h)) ^ 2 = ∏ p ∈ h.primeFactors, (1 + totientWeight p) := by
  have hφpos : 0 < 𝒰           h := 𝓷.mpr               (by omega)
  have hφ : (0:ℝ) < (𝒰           h : ℝ) := by exact_mod_cast hφpos
  have hfac : ∀ p ∈ h.primeFactors, (2:ℝ) ≤ (p:ℝ) := fun p hp => by
    exact_mod_cast (𝒱                             hp).two_le
  have hprodpos : (0:ℝ) < ∏ p ∈ h.primeFactors, ((p:ℝ) - 1) := by
    apply 𝕲              
    intro p hp
    have := hfac p hp
    linarith
  have hkeyR : (𝒰           h : ℝ) * ∏ p ∈ h.primeFactors, (p:ℝ)
      = (h:ℝ) * ∏ p ∈ h.primeFactors, ((p:ℝ) - 1) := by
    have hcast : ∏ p ∈ h.primeFactors, ((p:ℝ) - 1)
        = ((∏ p ∈ h.primeFactors, (p - 1) : ℕ) : ℝ) := by
      push_cast
      refine 𝓉                 rfl fun p hp => ?_
      rw [Nat.cast_pred (𝒱                             hp).pos]
    have hcast2 : ∏ p ∈ h.primeFactors, (p:ℝ) = ((∏ p ∈ h.primeFactors, p : ℕ) : ℝ) := by
      push_cast
      rfl
    rw [hcast, hcast2]
    exact_mod_cast congrArg (𝕠        (R := ℝ)) (Nat.totient_mul_prod_primeFactors h)
  have hratio : (h:ℝ) / (𝒰           h : ℝ)
      = ∏ p ∈ h.primeFactors, ((p:ℝ) / ((p:ℝ) - 1)) := by
    rw [𝔖                      ]
    rw [div_eq_div_iff hφ.ne' hprodpos.ne']
    linear_combination -hkeyR
  rw [hratio, ← 𝕱              ]
  refine 𝓉                 rfl fun p hp => ?_
  have h2 := hfac p hp
  have hne : (p:ℝ) - 1 ≠ 0 := by linarith
  unfold totientWeight
  field_simp
  ring

/-- Swap the sum over `h` and over subsets of prime factors of `h`. -/
lemma totient_powerset_swap (N : ℕ) (g : Finset ℕ → ℝ) :
    ∑ h ∈ 𝒜          1 N, ∑ S ∈ h.primeFactors.powerset, g S
      = ∑ S ∈ ((𝒜          1 N).filter Nat.Prime).powerset,
          ∑ _h ∈ (𝒜          1 N).filter (fun h => (∏ p ∈ S, p) ∣ h), g S := by
  classical
  apply 𝔮               
  intro h S
  simp only [𝒦             , 𝓏                  , 𝒞                ]
  constructor
  · rintro ⟨⟨h1, h2⟩, hS⟩
    refine ⟨⟨⟨h1, h2⟩, ?_⟩, ?_⟩
    · exact (𝔇                              S h.primeFactors (fun p => p) hS).trans
        (𝔗                         h)
    · intro p hp
      have hp' := hS hp
      rw [𝔩                   ] at hp'
      obtain ⟨hpp, hpd, -⟩ := hp'
      rw [𝒞                , 𝒦             ]
      exact ⟨⟨hpp.one_lt.le, (𝓂             (by omega) hpd).trans h2⟩, hpp⟩
  · rintro ⟨⟨⟨h1, h2⟩, hdvd⟩, hS⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    intro p hp
    have hpP := hS hp
    rw [𝒞                ] at hpP
    rw [𝔩                   ]
    exact ⟨hpP.2, dvd_trans (𝔙                      (fun p => p) hp) hdvd, by omega⟩

lemma exp_four_le_55 : 𝒻        4 ≤ 55 := by
  have h1 : 𝒻        1 ≤ 2.7182818286 := 𝖘.le                 
  have h4 : 𝒻        4 = 𝒻        1 ^ 4 := by
    rw [𝖗               ]
    norm_num
  rw [h4]
  calc 𝒻        1 ^ 4 ≤ (2.7182818286:ℝ) ^ 4 :=
        pow_le_pow_left₀ (𝔞            1).le h1 4
    _ ≤ 55 := by norm_num

theorem sum_totient_ratio_sq_le (N : ℕ) :
    ∑ h ∈ 𝒜          1 N, ((h:ℝ) / (𝒰           h))^2 ≤ 200 * N := by
  classical
  rcases 𝓘                  N with rfl | hN
  · simp
  have hN0 : (0:ℝ) ≤ (N:ℝ) := 𝓧               N
  set P := (𝒜          1 N).filter Nat.Prime with hPdef
  have hPprime : ∀ p ∈ P, Nat.Prime p := fun p hp => (𝒞.mp                 hp).2
  have hSprime : ∀ S ∈ P.powerset, ∀ p ∈ S, Nat.Prime p := fun S hS p hp =>
    hPprime p (𝓏.mp                   hS hp)
  have hwtS : ∀ S ∈ P.powerset, 0 ≤ ∏ p ∈ S, totientWeight p := fun S hS =>
    𝕳                  fun p hp => totientWeight_nonneg (hSprime S hS p hp).two_le
  -- the exponent bound
  have hexp4 : ∑ p ∈ P, totientWeight p / (p:ℝ) ≤ 4 := by
    have hstep : ∀ p ∈ P, totientWeight p / (p:ℝ) ≤ 2 / (((p:ℝ) - 1) ^ 2) := by
      intro p hp
      have h2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast (hPprime p hp).two_le
      have hp1 : (0:ℝ) < (p:ℝ) - 1 := by linarith
      have hp0 : (0:ℝ) < (p:ℝ) := by linarith
      unfold totientWeight
      rw [div_div, div_le_div_iff₀ (mul_pos (pow_pos hp1 2) hp0) (pow_pos hp1 2)]
      nlinarith [sq_nonneg ((p:ℝ) - 1)]
    calc ∑ p ∈ P, totientWeight p / (p:ℝ)
        ≤ ∑ p ∈ P, 2 / (((p:ℝ) - 1) ^ 2) := 𝒪                 hstep
      _ ≤ ∑ n ∈ 𝒜          2 N, 2 / (((n:ℝ) - 1) ^ 2) := by
          apply 𝒬                                    
          · intro p hp
            rw [𝒦             ]
            exact ⟨(hPprime p hp).two_le, (𝒦.mp              (𝒞.mp                 hp).1).2⟩
          · intro n _ _
            positivity
      _ ≤ 4 - 4 / (N:ℝ) := sum_two_div_sq_le N hN
      _ ≤ 4 := by
          have : (0:ℝ) ≤ 4 / (N:ℝ) := by positivity
          linarith
  -- rewrite the summand and swap
  have hstep1 : ∑ h ∈ 𝒜          1 N, ((h:ℝ) / (𝒰           h)) ^ 2
      = ∑ S ∈ P.powerset, ∑ h ∈ (𝒜          1 N).filter (fun h => (∏ p ∈ S, p) ∣ h),
          ∏ p ∈ S, totientWeight p := by
    rw [← totient_powerset_swap N (fun S => ∏ p ∈ S, totientWeight p)]
    refine 𝒳                rfl fun h hh => ?_
    rw [totient_ratio_sq_eq_prod (𝒦.mp              hh).1, prod_one_add_expand]
  -- count multiples of ∏ S
  have hcount : ∀ S ∈ P.powerset,
      ∑ h ∈ (𝒜          1 N).filter (fun h => (∏ p ∈ S, p) ∣ h), ∏ p ∈ S, totientWeight p
        = ((N / ∏ p ∈ S, p : ℕ) : ℝ) * ∏ p ∈ S, totientWeight p := by
    intro S _
    rw [𝒽               ]
    rw [show 𝒜          1 N = 𝒩          0 N from rfl, Nat.Ioc_filter_dvd_card_eq_div]
    rw [nsmul_eq_mul]
  rw [hstep1, 𝒳                rfl hcount]
  calc ∑ S ∈ P.powerset, ((N / ∏ p ∈ S, p : ℕ) : ℝ) * ∏ p ∈ S, totientWeight p
      ≤ ∑ S ∈ P.powerset, (N:ℝ) * ∏ p ∈ S, (totientWeight p / (p:ℝ)) := by
        apply 𝒪                
        intro S hS
        have h1 : ((N / ∏ p ∈ S, p : ℕ) : ℝ) ≤ (N:ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) :=
          𝔐              
        calc ((N / ∏ p ∈ S, p : ℕ) : ℝ) * ∏ p ∈ S, totientWeight p
            ≤ (N:ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) * ∏ p ∈ S, totientWeight p :=
              mul_le_mul_of_nonneg_right h1 (hwtS S hS)
          _ = (N:ℝ) * ∏ p ∈ S, (totientWeight p / (p:ℝ)) := by
              rw [Nat.cast_prod, 𝔖                      ]
              ring
    _ = (N:ℝ) * ∑ S ∈ P.powerset, ∏ p ∈ S, (totientWeight p / (p:ℝ)) := by
        rw [𝓪             ]
    _ = (N:ℝ) * ∏ p ∈ P, (1 + totientWeight p / (p:ℝ)) := by
        rw [prod_one_add_expand]
    _ ≤ (N:ℝ) * ∏ p ∈ P, 𝒻        (totientWeight p / (p:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hN0
        apply 𝓼                  
        · intro p hp
          have hw := totientWeight_nonneg (hPprime p hp).two_le
          have hp0 : (0:ℝ) < (p:ℝ) := by exact_mod_cast (hPprime p hp).pos
          positivity
        · intro p hp
          have := 𝓨                   (totientWeight p / (p:ℝ))
          linarith
    _ = (N:ℝ) * 𝒻        (∑ p ∈ P, totientWeight p / (p:ℝ)) := by
        rw [𝖖           ]
    _ ≤ (N:ℝ) * 𝒻        4 :=
        mul_le_mul_of_nonneg_left (𝖛.mpr               hexp4) hN0
    _ ≤ 200 * (N:ℝ) := by
        nlinarith [exp_four_le_55, hN0, 𝔞            (4:ℝ)]


end

section
/-
# Erdős 884 — Lemma B.3: lower bound for the weighted sum over squarefree numbers
coprime to `m`.

Exports `Erdos884.coprime_squarefree_sum_lower`:
`∃ c₀ > 0, ∃ w₀, ∀ w ≥ w₀, ∀ m ≥ 1 with m ≤ (log w)³,`
`  c₀ · (φ(m)/m)² · (log w)² ≤ Σ_{ℓ ≤ w, squarefree, coprime to m} 2^ω(ℓ)/ℓ`.
-/


open Finset

/- ## Counting integers coprime to `m` in intervals -/

/-- A general "sum over an injection" helper. -/
lemma cs_sum_le_sum_inj {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    (e : α → β) (f : α → ℝ) (g : β → ℝ)
    (hmaps : ∀ a ∈ s, e a ∈ t) (hinj : 𝕁         e ↑s)
    (hval : ∀ a ∈ s, f a ≤ g (e a)) (hg : ∀ b ∈ t, 0 ≤ g b) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  calc ∑ a ∈ s, f a ≤ ∑ a ∈ s, g (e a) := 𝒪                 hval
    _ = ∑ b ∈ s.image e, g b := (𝔅                hinj).symm
    _ ≤ ∑ b ∈ t, g b := 𝒬                                    
        (𝕶.mpr                       hmaps) (fun b hb _ => hg b hb)

/-- Exact count of integers coprime to `m` in a run of `q` full blocks of length `m`. -/
lemma cs_cnt_blocks (m n q : ℕ) :
    ((𝓊          n (n + q * m)).filter (fun a => Nat.Coprime a m)).card = q * m.totient := by
  induction q with
  | zero => simp
  | succ k ih =>
    have hblock : ((𝓊          (n + k * m) (n + k * m + m)).filter
        (fun a => Nat.Coprime a m)).card = m.totient := by
      rw [show (𝔑             (fun a => Nat.Coprime a m)
            (𝓊          (n + k * m) (n + k * m + m)))
          = (𝔑             (fun x => Nat.Coprime m x)
            (𝓊          (n + k * m) (n + k * m + m))) from
        𝓐                   (fun x _ => Nat.coprime_comm)]
      exact Nat.filter_coprime_Ico_eq_totient m (n + k * m)
    have hkey : n + (k + 1) * m = (n + k * m) + m := by ring
    rw [hkey, ← 𝖉                           (a := n) (b := n + k * m) (c := n + k * m + m)
        (by omega) (by omega), 𝕷                  ,
      𝕽                            
        (𝔈                             (𝖋                                   _ _ _)),
      ih, hblock]
    ring

/-- Upper bound for the number of integers coprime to `m` in any interval of length `L`. -/
lemma cs_cnt_upper (m : ℕ) (hm : 0 < m) (n L : ℕ) :
    ((𝓊          n (n + L)).filter (fun a => Nat.Coprime a m)).card
      ≤ (L / m + 1) * m.totient := by
  have hL : L < (L / m + 1) * m := by
    have h1 := 𝔏               L m
    have h2 : L % m < m := 𝔓          L hm
    calc L = m * (L / m) + L % m := h1.symm
      _ < m * (L / m) + m := by omega
      _ = (L / m + 1) * m := by ring
  have hsub : 𝓊          n (n + L) ⊆ 𝓊          n (n + (L / m + 1) * m) :=
    𝖊                     le_rfl (by omega)
  exact le_of_le_of_eq (𝓃                   (𝔊                           _ hsub))
    (cs_cnt_blocks m n (L / m + 1))

/-- Lower bound for the number of integers coprime to `m` in the block `(v, 2v]`. -/
lemma cs_cnt_lower (m v : ℕ) :
    (v / m) * m.totient ≤ ((𝒩          v (2 * v)).filter (fun a => Nat.Coprime a m)).card := by
  have hsub : 𝓊          (v + 1) (v + 1 + (v / m) * m) ⊆ 𝒩          v (2 * v) := by
    intro a ha
    simp only [𝔴             ] at ha
    simp only [𝓅             ]
    have := Nat.div_mul_le_self v m
    omega
  calc (v / m) * m.totient
      = ((𝓊          (v + 1) (v + 1 + (v / m) * m)).filter (fun a => Nat.Coprime a m)).card :=
        (cs_cnt_blocks m (v + 1) (v / m)).symm
    _ ≤ _ := 𝓃                   (𝔊                           _ hsub)

lemma cs_two_mul_div_le (A c : ℕ) (hc : 0 < c) : 2 * A / c ≤ 2 * (A / c) + 1 := by
  rw [two_mul, Nat.add_div hc]
  split <;> omega

/-- Count of multiples of `c = p²` coprime to `m` in the block `(v, 2v]`. -/
lemma cs_cnt_sq_dvd (m : ℕ) (hm : 0 < m) (v p : ℕ) (hp : 0 < p) :
    ((𝒩          v (2 * v)).filter (fun a => p * p ∣ a ∧ Nat.Coprime a m)).card
      ≤ (v / (p * p) / m + 2) * m.totient := by
  set c := p * p with hcdef
  have hc0 : 0 < c := 𝕛           hp hp
  have hle : v / c ≤ 2 * v / c := 𝓥                    (by omega)
  -- Step 1: inject `a ↦ a / c` into the coprime elements of `Ioc (v/c) (2v/c)`.
  have hcard : ((𝒩          v (2 * v)).filter (fun a => c ∣ a ∧ Nat.Coprime a m)).card
      ≤ ((𝒩          (v / c) (2 * v / c)).filter (fun b => Nat.Coprime b m)).card := by
    apply 𝓣                            (fun a => a / c)
    · intro a ha
      simp only [𝒷             , 𝒞                , 𝓅             ] at ha ⊢
      obtain ⟨⟨hva, ha2v⟩, hdvd, hcop⟩ := ha
      refine ⟨⟨?_, 𝓥                    ha2v⟩, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hc0, 𝒿                  hdvd]
        exact hva
      · exact 𝓆                            ⟨c, (𝒿                  hdvd).symm⟩ hcop
    · intro a₁ h₁ a₂ h₂ heq
      simp only [𝒷             , 𝒞                , 𝓅             ] at h₁ h₂
      have e₁ : c * (a₁ / c) = a₁ := 𝒶                   h₁.2.1
      have e₂ : c * (a₂ / c) = a₂ := 𝒶                   h₂.2.1
      simp only at heq
      rw [← e₁, ← e₂, heq]
  -- Step 2: bound the target cardinality.
  have hIoc : 𝒩          (v / c) (2 * v / c)
      = 𝓊          (v / c + 1) ((v / c + 1) + (2 * v / c - v / c)) := by
    ext y
    simp only [𝓅             , 𝔴             ]
    omega
  have h2 : ((𝒩          (v / c) (2 * v / c)).filter (fun b => Nat.Coprime b m)).card
      ≤ ((2 * v / c - v / c) / m + 1) * m.totient := by
    rw [hIoc]
    exact cs_cnt_upper m hm _ _
  have h3 : (2 * v / c - v / c) / m + 1 ≤ v / c / m + 2 := by
    have hlen : 2 * v / c - v / c ≤ v / c + 1 := by
      have := cs_two_mul_div_le v c hc0
      omega
    have : (2 * v / c - v / c) / m ≤ (v / c + 1) / m := 𝓥                    hlen
    have h4 : (v / c + 1) / m ≤ (v / c + m) / m := 𝓥                    (by omega)
    rw [Nat.add_div_right _ hm] at h4
    omega
  calc ((𝒩          v (2 * v)).filter (fun a => c ∣ a ∧ Nat.Coprime a m)).card
      ≤ ((2 * v / c - v / c) / m + 1) * m.totient := le_trans hcard h2
    _ ≤ (v / c / m + 2) * m.totient := Nat.mul_le_mul_right _ h3

/- ## Inverse-square sums via telescoping -/

lemma cs_telescope_le (B : ℕ) (f : ℕ → ℝ) (hfB : 0 ≤ f B) :
    ∑ i ∈ 𝒯            B, (f i - f (i + 1)) ≤ f 0 := by
  rw [𝕧                     f B]
  linarith

lemma cs_real_ineq1 (x : ℝ) (hx : 0 ≤ x) :
    1 / ((x + 3) * (x + 3)) ≤ 1 / (x + 2) - 1 / (x + 1 + 2) := by
  have h1 : (0:ℝ) < x + 2 := by linarith
  have h2 : (0:ℝ) < x + 3 := by linarith
  have key : 1 / (x + 2) - 1 / (x + 1 + 2) = 1 / ((x + 2) * (x + 3)) := by
    rw [show x + 1 + 2 = x + 3 by ring]
    field_simp
    ring
  rw [key]
  apply one_div_le_one_div_of_le
  · positivity
  · nlinarith

lemma cs_real_ineq2 (x : ℝ) (hx : 0 ≤ x) :
    1 / ((2 * x + 3) * (2 * x + 3)) ≤ 1 / (4 * (x + 1)) - 1 / (4 * (x + 1 + 1)) := by
  have key : 1 / (4 * (x + 1)) - 1 / (4 * (x + 1 + 1)) = 1 / (4 * ((x + 1) * (x + 2))) := by
    rw [show x + 1 + 1 = x + 2 by ring]
    field_simp
    ring
  rw [key]
  apply one_div_le_one_div_of_le
  · positivity
  · nlinarith

/-- Sum of `1/g²` over a finite set of naturals all `≥ 3` is at most `1/2`. -/
lemma cs_inv_sq_sum_ge3 (Q : Finset ℕ) (hQ : ∀ g ∈ Q, 3 ≤ g) :
    ∑ g ∈ Q, (1 : ℝ) / ((g : ℝ) * g) ≤ 1 / 2 := by
  set B := Q.sup id + 1 with hB
  set F : ℕ → ℝ := fun i => (1:ℝ) / ((i:ℝ) + 2) with hF
  have hchain : ∑ g ∈ Q, (1 : ℝ) / ((g : ℝ) * g)
      ≤ ∑ i ∈ 𝒯            B, (F i - F (i + 1)) := by
    apply cs_sum_le_sum_inj (fun g => g - 3)
    · intro g hg
      simp only [𝒴               ]
      have := 𝕊             (f := id) hg
      simp only [id_eq] at this
      omega
    · intro g₁ h₁ g₂ h₂ heq
      simp only [𝒷             ] at h₁ h₂
      have := hQ g₁ h₁
      have := hQ g₂ h₂
      simp only at heq
      omega
    · intro g hg
      obtain ⟨d, rfl⟩ : ∃ d, g = d + 3 := ⟨g - 3, by have := hQ g hg; omega⟩
      simp only [𝔰                 , hF]
      push_cast
      exact cs_real_ineq1 (d:ℝ) (𝓧               d)
    · intro b _
      simp only [hF, sub_nonneg]
      apply one_div_le_one_div_of_le
      · positivity
      · push_cast
        linarith
  have hend : ∑ i ∈ 𝒯            B, (F i - F (i + 1)) ≤ F 0 :=
    cs_telescope_le B F (by simp only [hF]; positivity)
  have hF0 : F 0 = 1/2 := by simp only [hF]; norm_num
  exact hchain.trans (hend.trans hF0.le)

/-- Sum of `1/g²` over a finite set of odd naturals all `≥ 3` is at most `1/4`. -/
lemma cs_inv_sq_sum_odd (Q : Finset ℕ) (hQ : ∀ g ∈ Q, 3 ≤ g ∧ g % 2 = 1) :
    ∑ g ∈ Q, (1 : ℝ) / ((g : ℝ) * g) ≤ 1 / 4 := by
  set B := Q.sup id + 1 with hB
  set F : ℕ → ℝ := fun i => (1:ℝ) / (4 * ((i:ℝ) + 1)) with hF
  have hchain : ∑ g ∈ Q, (1 : ℝ) / ((g : ℝ) * g)
      ≤ ∑ i ∈ 𝒯            B, (F i - F (i + 1)) := by
    apply cs_sum_le_sum_inj (fun g => (g - 3) / 2)
    · intro g hg
      simp only [𝒴               ]
      have := 𝕊             (f := id) hg
      simp only [id_eq] at this
      omega
    · intro g₁ h₁ g₂ h₂ heq
      simp only [𝒷             ] at h₁ h₂
      have := hQ g₁ h₁
      have := hQ g₂ h₂
      simp only at heq
      omega
    · intro g hg
      obtain ⟨d, rfl⟩ : ∃ d, g = 2 * d + 3 :=
        ⟨(g - 3) / 2, by have := hQ g hg; omega⟩
      have hidx : (2 * d + 3 - 3) / 2 = d := by omega
      rw [hidx]
      simp only [hF]
      push_cast
      exact cs_real_ineq2 (d:ℝ) (𝓧               d)
    · intro b _
      simp only [hF, sub_nonneg]
      apply one_div_le_one_div_of_le
      · positivity
      · push_cast
        linarith
  have hend : ∑ i ∈ 𝒯            B, (F i - F (i + 1)) ≤ F 0 :=
    cs_telescope_le B F (by simp only [hF]; positivity)
  have hF0 : F 0 = 1/4 := by simp only [hF]; norm_num
  exact hchain.trans (hend.trans hF0.le)

/-- Sum of `1/p²` over a finite set of primes is at most `1/2`. -/
lemma cs_prime_inv_sq_sum (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * p) ≤ 1 / 2 := by
  have hodd : ∀ p ∈ P.erase 2, 3 ≤ p ∧ p % 2 = 1 := by
    intro p hp
    obtain ⟨hne, hp'⟩ := 𝓜.mp                hp
    have hprime := hP p hp'
    have h1 : p % 2 = 1 := 𝕚.mp           (hprime.odd_of_ne_two hne)
    have h2 := hprime.two_le
    omega
  by_cases h2 : 2 ∈ P
  · rw [← 𝔢                    P _ h2]
    have herase := cs_inv_sq_sum_odd _ hodd
    have hval : (1:ℝ) / (((2:ℕ):ℝ) * ((2:ℕ):ℝ)) = 1/4 := by norm_num
    rw [hval]
    linarith
  · have hall : ∀ p ∈ P, 3 ≤ p ∧ p % 2 = 1 := fun p hp =>
      hodd p (𝓜.mpr                ⟨fun e => h2 (e ▸ hp), hp⟩)
    have := cs_inv_sq_sum_odd P hall
    linarith

/-- Sum of `1/g²` over a finite set of naturals all `≥ 2` is at most `3/4`. -/
lemma cs_inv_sq_sum_ge2 (Q : Finset ℕ) (hQ : ∀ g ∈ Q, 2 ≤ g) :
    ∑ g ∈ Q, (1 : ℝ) / ((g : ℝ) * g) ≤ 3 / 4 := by
  have hge3 : ∀ g ∈ Q.erase 2, 3 ≤ g := by
    intro g hg
    obtain ⟨hne, hg'⟩ := 𝓜.mp                hg
    have := hQ g hg'
    omega
  by_cases h2 : 2 ∈ Q
  · rw [← 𝔢                    Q _ h2]
    have herase := cs_inv_sq_sum_ge3 _ hge3
    have hval : (1:ℝ) / (((2:ℕ):ℝ) * ((2:ℕ):ℝ)) = 1/4 := by norm_num
    rw [hval]
    linarith
  · have hall : ∀ g ∈ Q, 3 ≤ g := fun g hg =>
      hge3 g (𝓜.mpr                ⟨fun e => h2 (e ▸ hg), hg⟩)
    have := cs_inv_sq_sum_ge3 Q hall
    linarith

/- ## Squarefree numbers coprime to `m` in dyadic blocks -/

/-- Non-squarefree coprime elements of `(v, 2v]` are covered by multiples of `p²`, `p ≤ √(2v)`. -/
lemma cs_nonsq_subset (m v : ℕ) :
    (𝒩          v (2 * v)).filter (fun a => ¬ Squarefree a ∧ Nat.Coprime a m) ⊆
      ((𝒜          2 (𝒹        (2 * v))).filter Nat.Prime).biUnion
        (fun p => (𝒩          v (2 * v)).filter (fun a => p * p ∣ a ∧ Nat.Coprime a m)) := by
  intro a ha
  simp only [𝒞                , 𝓅             ] at ha
  obtain ⟨⟨hva, ha2v⟩, hnsq, hcop⟩ := ha
  rw [𝔂                                  ] at hnsq
  push Not at hnsq
  obtain ⟨p, hp, hpd⟩ := hnsq
  have hpa : p * p ≤ a := 𝓂             (by omega) hpd
  simp only [𝓬                 , 𝒞                , 𝒦             , 𝓅             ]
  exact ⟨p, ⟨⟨hp.two_le, 𝕜.mpr           (by omega)⟩, hp⟩, ⟨hva, ha2v⟩, hpd, hcop⟩

/-- Real bound on the number of non-squarefree coprime elements of `(v, 2v]`. -/
lemma cs_nonsq_card (m v : ℕ) (hm : 0 < m) :
    (((𝒩          v (2 * v)).filter (fun a => ¬ Squarefree a ∧ Nat.Coprime a m)).card : ℝ)
      ≤ (v : ℝ) * m.totient / (2 * m) + 2 * (𝒹        (2 * v) : ℝ) * m.totient := by
  set P := (𝒜          2 (𝒹        (2 * v))).filter Nat.Prime with hPdef
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hcards : ((𝒩          v (2 * v)).filter (fun a => ¬ Squarefree a ∧ Nat.Coprime a m)).card
      ≤ ∑ p ∈ P, ((𝒩          v (2 * v)).filter (fun a => p * p ∣ a ∧ Nat.Coprime a m)).card :=
    le_trans (𝓃                   (cs_nonsq_subset m v)) 𝔚                     
  have hterm : ∀ p ∈ P,
      (((𝒩          v (2 * v)).filter (fun a => p * p ∣ a ∧ Nat.Coprime a m)).card : ℝ)
        ≤ (v:ℝ) * m.totient / m * (1 / ((p:ℝ) * p)) + 2 * m.totient := by
    intro p hp
    have hprime : Nat.Prime p := (𝒞.mp                 hp).2
    have hp0 : 0 < p := hprime.pos
    have hpR : (0:ℝ) < p := by exact_mod_cast hp0
    have h1 := cs_cnt_sq_dvd m hm v p hp0
    have h1R : (((𝒩          v (2 * v)).filter
          (fun a => p * p ∣ a ∧ Nat.Coprime a m)).card : ℝ)
        ≤ (((v / (p * p) / m : ℕ) : ℝ) + 2) * (m.totient : ℝ) := by
      exact_mod_cast h1
    have h2 : ((v / (p * p) / m : ℕ) : ℝ) ≤ (v:ℝ) / ((p:ℝ) * p * m) := by
      rw [Nat.div_div_eq_div_mul]
      calc ((v / (p * p * m) : ℕ) : ℝ) ≤ (v:ℝ) / ((p * p * m : ℕ) : ℝ) := 𝔐              
        _ = (v:ℝ) / ((p:ℝ) * p * m) := by push_cast; ring
    calc (((𝒩          v (2 * v)).filter
          (fun a => p * p ∣ a ∧ Nat.Coprime a m)).card : ℝ)
        ≤ (((v / (p * p) / m : ℕ) : ℝ) + 2) * (m.totient : ℝ) := h1R
      _ ≤ ((v:ℝ) / ((p:ℝ) * p * m) + 2) * (m.totient : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (v:ℝ) * m.totient / m * (1 / ((p:ℝ) * p)) + 2 * m.totient := by
          field_simp
  have hPcard : (P.card : ℝ) ≤ (𝒹        (2 * v) : ℝ) := by
    have h1 : P.card ≤ (𝒜          2 (𝒹        (2 * v))).card :=
      𝓃                   (𝕸                    _ _)
    rw [𝓮           ] at h1
    have : P.card ≤ 𝒹        (2 * v) := by omega
    exact_mod_cast this
  have hsum := cs_prime_inv_sq_sum P (fun p hp => (𝒞.mp                 hp).2)
  calc (((𝒩          v (2 * v)).filter (fun a => ¬ Squarefree a ∧ Nat.Coprime a m)).card : ℝ)
      ≤ ∑ p ∈ P, (((𝒩          v (2 * v)).filter
          (fun a => p * p ∣ a ∧ Nat.Coprime a m)).card : ℝ) := by exact_mod_cast hcards
    _ ≤ ∑ p ∈ P, ((v:ℝ) * m.totient / m * (1 / ((p:ℝ) * p)) + 2 * m.totient) :=
        𝒪                 hterm
    _ = (v:ℝ) * m.totient / m * (∑ p ∈ P, 1 / ((p:ℝ) * p)) + P.card * (2 * m.totient) := by
        rw [𝔘                     , ← 𝓪             , 𝒽               , nsmul_eq_mul]
    _ ≤ (v:ℝ) * m.totient / m * (1/2) + (𝒹        (2 * v) : ℝ) * (2 * m.totient) := by
        have hnn : (0:ℝ) ≤ (v:ℝ) * m.totient / m := by positivity
        have h1 := mul_le_mul_of_nonneg_left hsum hnn
        have h2 := mul_le_mul_of_nonneg_right hPcard
          (show (0:ℝ) ≤ 2 * m.totient by positivity)
        linarith
    _ = (v : ℝ) * m.totient / (2 * m) + 2 * (𝒹        (2 * v) : ℝ) * m.totient := by ring

/-- The pure real-arithmetic core of the block-count bound. -/
lemma cs_real_block_core (mR vR D s : ℝ) (hm : 1 ≤ mR)
    (hv : 256 * mR^2 ≤ vR) (hD : vR - mR ≤ D * mR) (hs : s ≤ 𝒥         2 * 𝒥         vR) :
    vR/(4*mR) + vR/(2*mR) + 2*s ≤ D := by
  have hm0 : (0:ℝ) < mR := by linarith
  have hv0 : (0:ℝ) ≤ vR := by nlinarith
  set x := 𝒥         vR with hx
  have hxnn : (0:ℝ) ≤ x := 𝓠                vR
  have hxx : x * x = vR := 𝔁                  hv0
  have hx16 : 16 * mR ≤ x := by
    rw [hx]
    rw [show vR = vR from rfl]
    refine (𝓎            (by positivity) hv0).mpr ?_
    nlinarith
  have hsqrt2 : 𝒥         2 ≤ 3/2 := by
    nlinarith [𝔃            (show (0:ℝ) ≤ 2 by norm_num), 𝓠                2]
  have hs' : s ≤ (3/2) * x := by
    calc s ≤ 𝒥         2 * x := hs
      _ ≤ (3/2) * x := mul_le_mul_of_nonneg_right hsqrt2 hxnn
  set u := vR / (4 * mR) with hu
  have h4x : 4 * x ≤ u := by
    rw [hu, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx16) hxnn]
  have hx1 : (1:ℝ) ≤ x := by nlinarith
  have e2 : vR / (2 * mR) = 2 * u := by
    rw [hu]; field_simp; ring
  have hDm : 4 * u - 1 ≤ D := by
    have h5 : (vR - mR) / mR ≤ D := (div_le_iff₀ hm0).mpr hD
    have e4 : (vR - mR) / mR = 4 * u - 1 := by
      rw [hu]; field_simp
    linarith [e4 ▸ h5]
  have hkey : 1 + 2 * s ≤ u := by
    calc 1 + 2*s ≤ 1 + 3*x := by linarith
      _ ≤ 4*x := by linarith
      _ ≤ u := h4x
  linarith

/-- Core counting bound: the block `(v, 2v]` contains at least `v·φ(m)/(4m)` squarefree
numbers coprime to `m`, provided `v ≥ 256·m²`. -/
lemma cs_block_count (m v : ℕ) (hm : 1 ≤ m) (hv : 256 * m^2 ≤ v) :
    (v : ℝ) * m.totient / (4 * m)
      ≤ (((𝒩          v (2 * v)).filter (fun a => Squarefree a ∧ Nat.Coprime a m)).card : ℝ) := by
  have hm0 : 0 < m := hm
  have hmR : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hφ : 0 < m.totient := 𝓷.mpr               hm0
  have hφR : (0:ℝ) < (m.totient : ℝ) := by exact_mod_cast hφ
  -- partition of the coprime elements into squarefree / non-squarefree
  have e1 : (𝒩          v (2*v)).filter (fun a => Squarefree a ∧ Nat.Coprime a m)
      = ((𝒩          v (2*v)).filter (fun a => Nat.Coprime a m)).filter Squarefree := by
    rw [𝓹                   ]
    exact 𝓐                   (fun x _ => and_comm)
  have e2 : (𝒩          v (2*v)).filter (fun a => ¬ Squarefree a ∧ Nat.Coprime a m)
      = ((𝒩          v (2*v)).filter (fun a => Nat.Coprime a m)).filter
          (fun a => ¬ Squarefree a) := by
    rw [𝓹                   ]
    exact 𝓐                   (fun x _ => and_comm)
  have hpart : ((𝒩          v (2*v)).filter (fun a => Squarefree a ∧ Nat.Coprime a m)).card
      + ((𝒩          v (2*v)).filter (fun a => ¬ Squarefree a ∧ Nat.Coprime a m)).card
      = ((𝒩          v (2*v)).filter (fun a => Nat.Coprime a m)).card := by
    rw [e1, e2]
    exact 𝓺                                      _
  have hcast : (((𝒩          v (2*v)).filter (fun a => Squarefree a ∧ Nat.Coprime a m)).card : ℝ)
      = (((𝒩          v (2*v)).filter (fun a => Nat.Coprime a m)).card : ℝ)
        - (((𝒩          v (2*v)).filter (fun a => ¬ Squarefree a ∧ Nat.Coprime a m)).card : ℝ) := by
    have h := congrArg (𝕠        : ℕ → ℝ) hpart
    push_cast at h
    linarith
  -- lower bound for the coprime count
  have hDR : ((v / m : ℕ) : ℝ) * (m.totient : ℝ)
      ≤ (((𝒩          v (2*v)).filter (fun a => Nat.Coprime a m)).card : ℝ) := by
    exact_mod_cast cs_cnt_lower m v
  -- upper bound for the non-squarefree coprime count
  have hNS := cs_nonsq_card m v hm0
  -- the real core
  have hD' : (v:ℝ) - m ≤ ((v / m : ℕ) : ℝ) * m := by
    have h1 := 𝔏               v m
    have h2 : v % m < m := 𝔓          v hm0
    have h3 : (m:ℝ) * ((v / m : ℕ) : ℝ) + ((v % m : ℕ) : ℝ) = (v:ℝ) := by exact_mod_cast h1
    have h4 : ((v % m : ℕ) : ℝ) < m := by exact_mod_cast h2
    nlinarith [mul_comm ((v / m : ℕ) : ℝ) ((m:ℕ) : ℝ)]
  have hs' : ((𝒹        (2 * v) : ℕ) : ℝ) ≤ 𝒥         2 * 𝒥         v := by
    have h1 : (𝒹        (2 * v))^2 ≤ 2 * v := 𝕕            (2 * v)
    have h2 : ((𝒹        (2 * v) : ℕ) : ℝ) ≤ 𝒥         ((2 * v : ℕ) : ℝ) := by
      refine (𝓎            (by positivity) (by positivity)).mpr ?_
      exact_mod_cast h1
    have h3 : 𝒥         ((2 * v : ℕ) : ℝ) = 𝒥         2 * 𝒥         v := by
      rw [show ((2 * v : ℕ) : ℝ) = 2 * (v:ℝ) by push_cast; ring]
      exact 𝕎             (by norm_num) _
    linarith [h3 ▸ h2]
  have hvR : 256 * (m:ℝ)^2 ≤ (v:ℝ) := by exact_mod_cast hv
  have hcore := cs_real_block_core (m:ℝ) (v:ℝ) ((v / m : ℕ) : ℝ)
    ((𝒹        (2 * v) : ℕ) : ℝ) hmR hvR hD' hs'
  -- combine everything
  have hmul := mul_le_mul_of_nonneg_right hcore hφR.le
  have r1 : ((v:ℝ)/(4*(m:ℝ)) + (v:ℝ)/(2*(m:ℝ)) + 2*((𝒹        (2 * v) : ℕ) : ℝ))
        * (m.totient : ℝ)
      = (v:ℝ) * m.totient / (4*m) + (v:ℝ) * m.totient / (2*m)
        + 2 * ((𝒹        (2 * v) : ℕ) : ℝ) * m.totient := by ring
  linarith [hmul, r1, hcast, hDR, hNS]

/- ## The dyadic harmonic sum -/

/-- Each dyadic block `(2^j, 2^{j+1}]` with `2^j ≥ 256·m²` contributes at least
`φ(m)/(8m)` to the harmonic sum over squarefree numbers coprime to `m`. -/
lemma cs_block_harmonic (m j : ℕ) (hm : 1 ≤ m) (hv : 256 * m^2 ≤ 2^j) :
    (m.totient : ℝ) / (8 * m)
      ≤ ∑ a ∈ (𝒩          (2^j) (2^(j+1))).filter (fun a => Squarefree a ∧ Nat.Coprime a m),
          (1:ℝ)/a := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hpow : (2:ℕ)^(j+1) = 2 * 2^j := by rw [pow_succ]; ring
  have hcount := cs_block_count m (2^j) hm hv
  rw [show (2:ℕ) * 2^j = 2^(j+1) from hpow.symm] at hcount
  have hterm : ∀ a ∈ (𝒩          (2^j) (2^(j+1))).filter
      (fun a => Squarefree a ∧ Nat.Coprime a m),
      (1:ℝ)/((2^(j+1) : ℕ) : ℝ) ≤ (1:ℝ)/(a : ℝ) := by
    intro a ha
    obtain ⟨hmem, -⟩ := 𝒞.mp                 ha
    obtain ⟨h1, h2⟩ := 𝓅.mp              hmem
    have ha0 : 0 < a := by
      have := pow_pos (show 0 < 2 by norm_num) j
      omega
    apply one_div_le_one_div_of_le
    · exact_mod_cast ha0
    · exact_mod_cast h2
  have h5 : ((((𝒩          (2^j) (2^(j+1))).filter
        (fun a => Squarefree a ∧ Nat.Coprime a m)).card : ℝ)) * (1/((2^(j+1) : ℕ) : ℝ))
      ≤ ∑ a ∈ (𝒩          (2^j) (2^(j+1))).filter
          (fun a => Squarefree a ∧ Nat.Coprime a m), (1:ℝ)/a := by
    rw [← nsmul_eq_mul, ← 𝒽               ]
    exact 𝒪                 hterm
  have heq : ((2^j : ℕ) : ℝ) * m.totient / (4 * m) * (1/((2^(j+1) : ℕ) : ℝ))
      = (m.totient : ℝ) / (8 * m) := by
    have c1 : ((2^j : ℕ) : ℝ) = (2:ℝ)^j := by push_cast; ring
    have c2 : ((2^(j+1) : ℕ) : ℝ) = 2 * (2:ℝ)^j := by
      rw [hpow]; push_cast; ring
    rw [c1, c2]
    have hne : ((2:ℝ))^j ≠ 0 := by positivity
    have hmne : ((m:ℕ) : ℝ) ≠ 0 := ne_of_gt hmR
    field_simp
    ring
  have h6 := mul_le_mul_of_nonneg_right hcount
    (show (0:ℝ) ≤ 1/((2^(j+1) : ℕ) : ℝ) by positivity)
  calc (m.totient : ℝ)/(8*m)
      = ((2^j : ℕ) : ℝ) * m.totient / (4 * m) * (1/((2^(j+1) : ℕ) : ℝ)) := heq.symm
    _ ≤ _ := h6
    _ ≤ _ := h5

/-- Dyadic decomposition: `j₁ - j₀ + 1` disjoint blocks each contribute `φ(m)/(8m)`. -/
lemma cs_dyadic (m x : ℕ) (hm : 1 ≤ m) (j₀ j₁ : ℕ) (hj : j₀ ≤ j₁)
    (h₀ : 256 * m^2 ≤ 2^j₀) (h₁ : 2^(j₁+1) ≤ x) :
    ((j₁ - j₀ + 1 : ℕ) : ℝ) * m.totient / (8 * m)
      ≤ ∑ a ∈ (𝒜          1 x).filter (fun a => Squarefree a ∧ Nat.Coprime a m), (1:ℝ)/a := by
  have hdisj : (↑(𝒜          j₀ j₁) : Set ℕ).PairwiseDisjoint
      (fun j => (𝒩          (2^j) (2^(j+1))).filter
        (fun a => Squarefree a ∧ Nat.Coprime a m)) := by
    have key : ∀ i' j' : ℕ, i' < j' → Disjoint
        ((𝒩          (2^i') (2^(i'+1))).filter (fun a => Squarefree a ∧ Nat.Coprime a m))
        ((𝒩          (2^j') (2^(j'+1))).filter (fun a => Squarefree a ∧ Nat.Coprime a m)) := by
      intro i' j' hij
      apply 𝔈                            
      rw [𝖈                      ]
      calc min (2^(i'+1)) (2^(j'+1)) ≤ 2^(i'+1) := min_le_left _ _
        _ ≤ 2^j' := 𝓾                    (by norm_num) (by omega)
        _ ≤ max (2^i') (2^j') := le_max_right _ _
    intro i _ j _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key i j h
    · exact (key j i h).symm
  have hsub : (𝒜          j₀ j₁).biUnion
      (fun j => (𝒩          (2^j) (2^(j+1))).filter
        (fun a => Squarefree a ∧ Nat.Coprime a m))
      ⊆ (𝒜          1 x).filter (fun a => Squarefree a ∧ Nat.Coprime a m) := by
    intro a ha
    simp only [𝓬                 , 𝒞                , 𝓅             , 𝒦             ] at ha ⊢
    obtain ⟨j, ⟨_, hjj1⟩, ⟨hja, haj⟩, hprops⟩ := ha
    refine ⟨⟨?_, ?_⟩, hprops⟩
    · have := pow_pos (show 0 < 2 by norm_num) j
      omega
    · calc a ≤ 2^(j+1) := haj
        _ ≤ 2^(j₁+1) := 𝓾                    (by norm_num) (by omega)
        _ ≤ x := h₁
  calc ((j₁ - j₀ + 1 : ℕ) : ℝ) * m.totient / (8 * m)
      = ∑ _j ∈ 𝒜          j₀ j₁, (m.totient : ℝ) / (8 * m) := by
        rw [𝒽               , nsmul_eq_mul, 𝓮           ,
          show j₁ + 1 - j₀ = j₁ - j₀ + 1 from by omega]
        ring
    _ ≤ ∑ j ∈ 𝒜          j₀ j₁, ∑ a ∈ (𝒩          (2^j) (2^(j+1))).filter
          (fun a => Squarefree a ∧ Nat.Coprime a m), (1:ℝ)/a := by
        apply 𝒪                
        intro j hjmem
        have hj0 : j₀ ≤ j := (𝒦.mp              hjmem).1
        exact cs_block_harmonic m j hm
          (le_trans h₀ (𝓾                    (by norm_num) hj0))
    _ = ∑ a ∈ (𝒜          j₀ j₁).biUnion (fun j => (𝒩          (2^j) (2^(j+1))).filter
          (fun a => Squarefree a ∧ Nat.Coprime a m)), (1:ℝ)/a :=
        (𝔧                  hdisj).symm
    _ ≤ ∑ a ∈ (𝒜          1 x).filter (fun a => Squarefree a ∧ Nat.Coprime a m), (1:ℝ)/a := by
        apply 𝒬                                     hsub
        intro a _ _
        positivity

/- ## From coprime pairs to the weighted sum over products -/

/-- The sum of `1/(ab)` over coprime pairs of squarefree numbers `≤ x` coprime to `m` is
dominated by the sum of `2^ω(ℓ)/ℓ` over squarefree `ℓ ≤ w` coprime to `m`, when `x² ≤ w`. -/
lemma cs_pairs_to_sum (m x w : ℕ) (hxx : x * x ≤ w) :
    ∑ q ∈ (((𝒜          1 x).filter (fun a => Squarefree a ∧ Nat.Coprime a m)) ×ˢ
          ((𝒜          1 x).filter (fun a => Squarefree a ∧ Nat.Coprime a m))).filter
          (fun q => Nat.Coprime q.1 q.2), (1:ℝ)/((q.1 : ℝ) * q.2)
      ≤ ∑ ℓ ∈ (𝒜          1 w).filter (fun ℓ => Squarefree ℓ ∧ Nat.Coprime ℓ m),
          (2:ℝ)^(ℓ.primeFactors.card) / ℓ := by
  classical
  set T := (𝒜          1 x).filter (fun a => Squarefree a ∧ Nat.Coprime a m) with hT
  set Q := (T ×ˢ T).filter (fun q : ℕ × ℕ => Nat.Coprime q.1 q.2) with hQ
  have hmem : ∀ q ∈ Q, (1 ≤ q.1 ∧ q.1 ≤ x ∧ Squarefree q.1 ∧ Nat.Coprime q.1 m) ∧
      (1 ≤ q.2 ∧ q.2 ≤ x ∧ Squarefree q.2 ∧ Nat.Coprime q.2 m) ∧ Nat.Coprime q.1 q.2 := by
    intro q hq
    simp only [hQ, hT, 𝒞                , 𝒸                 , 𝒦             ] at hq
    tauto
  have himg : Q.image (fun q : ℕ × ℕ => q.1 * q.2)
      ⊆ (𝒜          1 w).filter (fun ℓ => Squarefree ℓ ∧ Nat.Coprime ℓ m) := by
    intro ℓ hℓ
    obtain ⟨q, hq, rfl⟩ := 𝓴.mp                hℓ
    obtain ⟨⟨h11, h1x, h1sq, h1m⟩, ⟨h21, h2x, h2sq, h2m⟩, h12⟩ := hmem q hq
    simp only [𝒞                , 𝒦             ]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact 𝓚.mpr                      (𝓸               (by omega) (by omega))
    · exact le_trans (𝕏              h1x h2x) hxx
    · exact (Nat.squarefree_mul h12).mpr ⟨h1sq, h2sq⟩
    · exact 𝕝                    h1m h2m
  have hfiber : ∀ ℓ ∈ Q.image (fun q : ℕ × ℕ => q.1 * q.2),
      ((Q.filter (fun q : ℕ × ℕ => q.1 * q.2 = ℓ)).card : ℝ)
        ≤ (2:ℝ)^(ℓ.primeFactors.card) := by
    intro ℓ hℓ
    have hℓ0 : ℓ ≠ 0 := by
      obtain ⟨q, hq, rfl⟩ := 𝓴.mp                hℓ
      obtain ⟨⟨h11, _, _, _⟩, ⟨h21, _, _, _⟩, _⟩ := hmem q hq
      exact 𝓸               (by omega) (by omega)
    have hcard : (Q.filter (fun q : ℕ × ℕ => q.1 * q.2 = ℓ)).card
        ≤ (ℓ.primeFactors.powerset).card := by
      apply 𝓣                            (fun q : ℕ × ℕ => q.1.primeFactors)
      · intro q hq
        simp only [𝒷             , 𝒞                ] at hq
        obtain ⟨hqQ, hqℓ⟩ := hq
        simp only [𝒷             , 𝓏                  ]
        exact Nat.primeFactors_mono ⟨q.2, hqℓ.symm⟩ hℓ0
      · intro q hq q' hq' heq
        simp only [𝒷             , 𝒞                ] at hq hq'
        obtain ⟨hqQ, hqℓ⟩ := hq
        obtain ⟨hq'Q, hq'ℓ⟩ := hq'
        obtain ⟨⟨h11, _, h1sq, _⟩, ⟨h21, _, _, _⟩, _⟩ := hmem q hqQ
        obtain ⟨⟨h11', _, h1sq', _⟩, ⟨h21', _, _, _⟩, _⟩ := hmem q' hq'Q
        have e1 : q.1 = q'.1 := by
          have p1 := 𝒾                                   h1sq
          have p2 := 𝒾                                   h1sq'
          rw [← p1, ← p2]
          exact 𝓉                 heq (fun _ _ => rfl)
        have e2 : q.2 = q'.2 := by
          have h := hqℓ.trans hq'ℓ.symm
          rw [e1] at h
          exact Nat.eq_of_mul_eq_mul_left (by omega) h
        exact Prod.ext e1 e2
    rw [𝖀                   ] at hcard
    calc ((Q.filter (fun q : ℕ × ℕ => q.1 * q.2 = ℓ)).card : ℝ)
        ≤ ((2^(ℓ.primeFactors.card) : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = (2:ℝ)^(ℓ.primeFactors.card) := by push_cast; ring
  calc ∑ q ∈ Q, (1:ℝ)/((q.1 : ℝ) * q.2)
      = ∑ q ∈ Q, (fun ℓ : ℕ => (1:ℝ)/(ℓ:ℝ)) (q.1 * q.2) := by
        apply 𝒳                rfl
        intro q _
        push_cast
        ring
    _ = ∑ ℓ ∈ Q.image (fun q : ℕ × ℕ => q.1 * q.2),
          (Q.filter (fun q : ℕ × ℕ => q.1 * q.2 = ℓ)).card • ((1:ℝ)/(ℓ:ℝ)) :=
        𝕬               (fun ℓ : ℕ => (1:ℝ)/(ℓ:ℝ)) (fun q : ℕ × ℕ => q.1 * q.2)
    _ ≤ ∑ ℓ ∈ Q.image (fun q : ℕ × ℕ => q.1 * q.2), (2:ℝ)^(ℓ.primeFactors.card) / ℓ := by
        apply 𝒪                
        intro ℓ hℓ
        rw [nsmul_eq_mul]
        have h1 := hfiber ℓ hℓ
        have h2 : (0:ℝ) ≤ 1/(ℓ:ℝ) := by positivity
        calc ((Q.filter (fun q : ℕ × ℕ => q.1 * q.2 = ℓ)).card : ℝ) * ((1:ℝ)/(ℓ:ℝ))
            ≤ (2:ℝ)^(ℓ.primeFactors.card) * ((1:ℝ)/(ℓ:ℝ)) :=
              mul_le_mul_of_nonneg_right h1 h2
          _ = (2:ℝ)^(ℓ.primeFactors.card) / ℓ := by rw [mul_one_div]
    _ ≤ ∑ ℓ ∈ (𝒜          1 w).filter (fun ℓ => Squarefree ℓ ∧ Nat.Coprime ℓ m),
          (2:ℝ)^(ℓ.primeFactors.card) / ℓ := by
        apply 𝒬                                     himg
        intro ℓ _ _
        positivity

/-- Pairs with a common factor contribute at most `(3/4)·S²`. -/
lemma cs_noncop_bound (m x : ℕ) :
    ∑ q ∈ (((𝒜          1 x).filter (fun a => Squarefree a ∧ Nat.Coprime a m)) ×ˢ
          ((𝒜          1 x).filter (fun a => Squarefree a ∧ Nat.Coprime a m))).filter
          (fun q => ¬ Nat.Coprime q.1 q.2), (1:ℝ)/((q.1 : ℝ) * q.2)
      ≤ 3/4 * ((∑ a ∈ (𝒜          1 x).filter (fun a => Squarefree a ∧ Nat.Coprime a m),
            (1:ℝ)/a)
          * (∑ a ∈ (𝒜          1 x).filter (fun a => Squarefree a ∧ Nat.Coprime a m),
            (1:ℝ)/a)) := by
  classical
  set T := (𝒜          1 x).filter (fun a => Squarefree a ∧ Nat.Coprime a m) with hT
  set S := ∑ a ∈ T, (1:ℝ)/a with hS
  have hbound : ∑ q ∈ (T ×ˢ T).filter (fun q : ℕ × ℕ => ¬ Nat.Coprime q.1 q.2),
        (1:ℝ)/((q.1 : ℝ) * q.2)
      ≤ ∑ r ∈ (𝒜          2 x) ×ˢ (T ×ˢ T),
          (1:ℝ)/((r.1:ℝ) * r.1) * ((1:ℝ)/((r.2.1:ℝ)) * ((1:ℝ)/(r.2.2:ℝ))) := by
    apply cs_sum_le_sum_inj (fun q : ℕ × ℕ =>
      (Nat.gcd q.1 q.2, (q.1 / Nat.gcd q.1 q.2, q.2 / Nat.gcd q.1 q.2)))
    · -- maps to
      intro q hq
      simp only [hT, 𝒞                , 𝒸                 , 𝒦             ] at hq
      obtain ⟨⟨⟨⟨h11, h1x⟩, h1sq, h1m⟩, ⟨h21, h2x⟩, h2sq, h2m⟩, hncop⟩ := hq
      have hd0 : 0 < Nat.gcd q.1 q.2 := by
        rcases 𝓘                  (Nat.gcd q.1 q.2) with h | h
        · rw [𝔭                  ] at h
          omega
        · exact h
      have hd2 : 2 ≤ Nat.gcd q.1 q.2 := by
        rcases Nat.lt_or_ge (Nat.gcd q.1 q.2) 2 with h | h
        · have h1 : Nat.gcd q.1 q.2 = 1 := by omega
          exact absurd h1 hncop
        · exact h
      have hdx : Nat.gcd q.1 q.2 ≤ x :=
        le_trans (𝓂             (by omega) (𝒵                _ _)) h1x
      have ha1 : q.1 / Nat.gcd q.1 q.2 ∣ q.1 :=
        ⟨Nat.gcd q.1 q.2, (𝒿                  (𝒵                _ _)).symm⟩
      have hb1 : q.2 / Nat.gcd q.1 q.2 ∣ q.2 :=
        ⟨Nat.gcd q.1 q.2, (𝒿                  (𝓁                 _ _)).symm⟩
      simp only [hT, 𝒸                 , 𝒞                , 𝒦             ]
      refine ⟨⟨hd2, hdx⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
      · exact 𝔍           (𝓂             (by omega) (𝒵                _ _)) hd0
      · exact le_trans (𝓦               _ _) h1x
      · exact Squarefree.squarefree_of_dvd ha1 h1sq
      · exact 𝓆                            ha1 h1m
      · exact 𝔍           (𝓂             (by omega) (𝓁                 _ _)) hd0
      · exact le_trans (𝓦               _ _) h2x
      · exact Squarefree.squarefree_of_dvd hb1 h2sq
      · exact 𝓆                            hb1 h2m
    · -- injective
      intro q hq q' hq' heq
      simp only [𝒷             , hT, 𝒞                , 𝒸                 ,
        𝒦             ] at hq hq'
      obtain ⟨⟨⟨⟨h11, _⟩, _, _⟩, ⟨h21, _⟩, _, _⟩, _⟩ := hq
      obtain ⟨⟨⟨⟨h11', _⟩, _, _⟩, ⟨h21', _⟩, _, _⟩, _⟩ := hq'
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hd, h1, h2⟩ := heq
      have a1 : Nat.gcd q.1 q.2 * (q.1 / Nat.gcd q.1 q.2) = q.1 :=
        𝒶                   (𝒵                _ _)
      have a2 : Nat.gcd q'.1 q'.2 * (q'.1 / Nat.gcd q'.1 q'.2) = q'.1 :=
        𝒶                   (𝒵                _ _)
      have b1 : Nat.gcd q.1 q.2 * (q.2 / Nat.gcd q.1 q.2) = q.2 :=
        𝒶                   (𝓁                 _ _)
      have b2 : Nat.gcd q'.1 q'.2 * (q'.2 / Nat.gcd q'.1 q'.2) = q'.2 :=
        𝒶                   (𝓁                 _ _)
      have e1 : q.1 = q'.1 := by
        calc q.1 = Nat.gcd q.1 q.2 * (q.1 / Nat.gcd q.1 q.2) := a1.symm
          _ = Nat.gcd q'.1 q'.2 * (q'.1 / Nat.gcd q'.1 q'.2) := by rw [h1, hd]
          _ = q'.1 := a2
      have e2 : q.2 = q'.2 := by
        calc q.2 = Nat.gcd q.1 q.2 * (q.2 / Nat.gcd q.1 q.2) := b1.symm
          _ = Nat.gcd q'.1 q'.2 * (q'.2 / Nat.gcd q'.1 q'.2) := by rw [h2, hd]
          _ = q'.2 := b2
      exact Prod.ext e1 e2
    · -- value inequality (in fact equality)
      intro q hq
      simp only [hT, 𝒞                , 𝒸                 , 𝒦             ] at hq
      obtain ⟨⟨⟨⟨h11, _⟩, _, _⟩, ⟨h21, _⟩, _, _⟩, _⟩ := hq
      have hd0 : 0 < Nat.gcd q.1 q.2 := by
        rcases 𝓘                  (Nat.gcd q.1 q.2) with h | h
        · rw [𝔭                  ] at h
          omega
        · exact h
      have ha : Nat.gcd q.1 q.2 * (q.1 / Nat.gcd q.1 q.2) = q.1 :=
        𝒶                   (𝒵                _ _)
      have hb : Nat.gcd q.1 q.2 * (q.2 / Nat.gcd q.1 q.2) = q.2 :=
        𝒶                   (𝓁                 _ _)
      have ha0 : 0 < q.1 / Nat.gcd q.1 q.2 :=
        𝔍           (𝓂             (by omega) (𝒵                _ _)) hd0
      have hb0 : 0 < q.2 / Nat.gcd q.1 q.2 :=
        𝔍           (𝓂             (by omega) (𝓁                 _ _)) hd0
      have haR : (q.1 : ℝ) = (Nat.gcd q.1 q.2 : ℝ) * ((q.1 / Nat.gcd q.1 q.2 : ℕ) : ℝ) := by
        exact_mod_cast ha.symm
      have hbR : (q.2 : ℝ) = (Nat.gcd q.1 q.2 : ℝ) * ((q.2 / Nat.gcd q.1 q.2 : ℕ) : ℝ) := by
        exact_mod_cast hb.symm
      have hdR : (0:ℝ) < (Nat.gcd q.1 q.2 : ℝ) := by exact_mod_cast hd0
      have haR0 : (0:ℝ) < ((q.1 / Nat.gcd q.1 q.2 : ℕ) : ℝ) := by exact_mod_cast ha0
      have hbR0 : (0:ℝ) < ((q.2 / Nat.gcd q.1 q.2 : ℕ) : ℝ) := by exact_mod_cast hb0
      apply le_of_eq
      rw [haR, hbR]
      field_simp
    · -- nonnegativity on the target
      intro r _
      positivity
  have hinner : ∑ p ∈ T ×ˢ T, ((1:ℝ)/(p.1:ℝ)) * ((1:ℝ)/(p.2:ℝ)) = S * S := by
    calc ∑ p ∈ T ×ˢ T, ((1:ℝ)/(p.1:ℝ)) * ((1:ℝ)/(p.2:ℝ))
        = ∑ a ∈ T, ∑ b ∈ T, ((1:ℝ)/(a:ℝ)) * ((1:ℝ)/(b:ℝ)) := 𝓫                  _ _ _
      _ = S * S := (𝔦                  T T (fun a => (1:ℝ)/(a:ℝ)) (fun b => (1:ℝ)/(b:ℝ))).symm
  have hteval : ∑ r ∈ (𝒜          2 x) ×ˢ (T ×ˢ T),
        (1:ℝ)/((r.1:ℝ) * r.1) * ((1:ℝ)/((r.2.1:ℝ)) * ((1:ℝ)/(r.2.2:ℝ)))
      = (∑ d ∈ 𝒜          2 x, (1:ℝ)/((d:ℝ)*d)) * (S * S) := by
    calc ∑ r ∈ (𝒜          2 x) ×ˢ (T ×ˢ T),
          (1:ℝ)/((r.1:ℝ) * r.1) * ((1:ℝ)/((r.2.1:ℝ)) * ((1:ℝ)/(r.2.2:ℝ)))
        = ∑ d ∈ 𝒜          2 x, ∑ p ∈ T ×ˢ T,
            (1:ℝ)/((d:ℝ) * d) * (((1:ℝ)/(p.1:ℝ)) * ((1:ℝ)/(p.2:ℝ))) := 𝓫                  _ _ _
      _ = ∑ d ∈ 𝒜          2 x, (1:ℝ)/((d:ℝ) * d) * (S * S) := by
          apply 𝒳                rfl
          intro d _
          rw [← 𝓪             , hinner]
      _ = (∑ d ∈ 𝒜          2 x, (1:ℝ)/((d:ℝ)*d)) * (S * S) :=
          (𝕪              (𝒜          2 x) (fun d => (1:ℝ)/((d:ℝ)*d)) (S * S)).symm
  have hd34 := cs_inv_sq_sum_ge2 (𝒜          2 x) (fun d hd => (𝒦.mp              hd).1)
  have hSS : (0:ℝ) ≤ S * S := mul_self_nonneg S
  calc ∑ q ∈ (T ×ˢ T).filter (fun q : ℕ × ℕ => ¬ Nat.Coprime q.1 q.2),
        (1:ℝ)/((q.1 : ℝ) * q.2)
      ≤ ∑ r ∈ (𝒜          2 x) ×ˢ (T ×ˢ T),
          (1:ℝ)/((r.1:ℝ) * r.1) * ((1:ℝ)/((r.2.1:ℝ)) * ((1:ℝ)/(r.2.2:ℝ))) := hbound
    _ = (∑ d ∈ 𝒜          2 x, (1:ℝ)/((d:ℝ)*d)) * (S * S) := hteval
    _ ≤ 3/4 * (S * S) := mul_le_mul_of_nonneg_right hd34 hSS

/-- The coprime-pair sum is at least a quarter of the squared harmonic sum. -/
lemma cs_coprime_pairs_lower (m x : ℕ) :
    (∑ a ∈ (𝒜          1 x).filter (fun a => Squarefree a ∧ Nat.Coprime a m), (1:ℝ)/a)
    * (∑ a ∈ (𝒜          1 x).filter (fun a => Squarefree a ∧ Nat.Coprime a m), (1:ℝ)/a) / 4
      ≤ ∑ q ∈ (((𝒜          1 x).filter (fun a => Squarefree a ∧ Nat.Coprime a m)) ×ˢ
            ((𝒜          1 x).filter (fun a => Squarefree a ∧ Nat.Coprime a m))).filter
            (fun q => Nat.Coprime q.1 q.2), (1:ℝ)/((q.1 : ℝ) * q.2) := by
  classical
  set T := (𝒜          1 x).filter (fun a => Squarefree a ∧ Nat.Coprime a m) with hT
  set S := ∑ a ∈ T, (1:ℝ)/a with hS
  have htotal : ∑ q ∈ T ×ˢ T, (1:ℝ)/((q.1:ℝ) * q.2) = S * S := by
    calc ∑ q ∈ T ×ˢ T, (1:ℝ)/((q.1:ℝ) * q.2)
        = ∑ a ∈ T, ∑ b ∈ T, (1:ℝ)/((a:ℝ) * b) := 𝓫                  _ _ _
      _ = ∑ a ∈ T, ∑ b ∈ T, ((1:ℝ)/(a:ℝ)) * ((1:ℝ)/(b:ℝ)) := by
          apply 𝒳                rfl
          intro a _
          apply 𝒳                rfl
          intro b _
          rw [div_mul_div_comm, one_mul]
      _ = S * S := (𝔦                  T T (fun a => (1:ℝ)/(a:ℝ)) (fun b => (1:ℝ)/(b:ℝ))).symm
  have hsplit := 𝓽                                    (T ×ˢ T)
    (fun q : ℕ × ℕ => Nat.Coprime q.1 q.2) (fun q : ℕ × ℕ => (1:ℝ)/((q.1:ℝ) * q.2))
  have hnon := cs_noncop_bound m x
  rw [← hT, ← hS] at hnon
  linarith [hsplit, htotal, hnon]

/- ## Choice of dyadic parameters -/

/-- `log y ≤ 2√y - 2` for positive `y`. -/
lemma cs_log_le_two_sqrt (y : ℝ) (hy : 0 < y) : 𝒢        y ≤ 2 * 𝒥         y - 2 := by
  have h1 : 𝒢        (𝒥         y) ≤ 𝒥         y - 1 :=
    𝖓                          (𝓿.mpr             hy)
  have h2 : 𝒢        (𝒥         y) = 𝒢        y / 2 := 𝓳             hy.le
  linarith

/-- For `w ≥ 2^15000` and `1 ≤ m ≤ (log w)³` there is a long run of dyadic blocks
between `256·m²` and `√w`. -/
lemma cs_params (w m : ℕ) (hw : 2^15000 ≤ w) (hm : 1 ≤ m)
    (hmw : (m:ℝ) ≤ (𝒢        w)^3) :
    ∃ j₀ j₁ : ℕ, j₀ ≤ j₁ ∧ 256 * m^2 ≤ 2^j₀ ∧ 2^(j₁+1) ≤ 𝒹        w ∧
      𝒢        w / 8 ≤ ((j₁ - j₀ + 1 : ℕ) : ℝ) := by
  set x := 𝒹        w with hxdef
  set a := Nat.log 2 (256 * m^2) with hadef
  set b := Nat.log 2 x with hbdef
  set L := 𝒢        w with hLdef
  have hw1 : 1 ≤ w := le_trans 𝔯                  hw
  have hwR : (1:ℝ) ≤ (w:ℝ) := by exact_mod_cast hw1
  have hwR0 : (0:ℝ) < (w:ℝ) := by linarith
  have hx1 : 1 ≤ x := by
    rw [hxdef]
    exact 𝕜.mpr           (by omega)
  have hxR0 : (0:ℝ) < (x:ℝ) := by exact_mod_cast hx1
  have hmR1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hlog2pos : (0:ℝ) < 𝒢        2 := by linarith [𝔫                 ]
  have h256 : 0 < 256 * m^2 := 𝕛           (by norm_num) (pow_pos hm 2)
  -- `L` is large
  have hL : 10397 ≤ L := by
    have h1 : ((2:ℝ))^(15000:ℕ) ≤ (w:ℝ) := by exact_mod_cast hw
    have h2 : 𝒢        ((2:ℝ)^(15000:ℕ)) ≤ L := 𝓈               (by positivity) h1
    rw [𝓙           ] at h2
    push_cast at h2
    linarith [𝔫                 ]
  have hL0 : (0:ℝ) < L := by linarith
  -- `log x > L/2 - log 2`
  have hXlow : L/2 - 𝒢        2 < 𝒢        x := by
    have h1 := Nat.lt_succ_sqrt w
    simp only [𝔀                  ] at h1
    rw [← hxdef] at h1
    have hxx : w < 4*(x*x) := by
      calc w < (x+1)*(x+1) := h1
        _ ≤ (2*x)*(2*x) := 𝕏              (by omega) (by omega)
        _ = 4*(x*x) := by ring
    have hcast : (w:ℝ) < 4*((x:ℝ)*(x:ℝ)) := by exact_mod_cast hxx
    have hxne : (x:ℝ) ≠ 0 := ne_of_gt hxR0
    have h3 : L < 𝒢        (4*((x:ℝ)*(x:ℝ))) := 𝕂               hwR0 hcast
    rw [𝔄            (by norm_num) (mul_ne_zero hxne hxne), 𝔄            hxne hxne] at h3
    have h4 : 𝒢        4 = 2 * 𝒢        2 := by
      rw [show (4:ℝ) = 2^(2:ℕ) by norm_num, 𝓙           ]
      push_cast
      ring
    linarith
  -- upper bound on `a·log 2`
  have haR : (a:ℝ) * 𝒢        2 ≤ 8 * 𝒢        2 + 6 * 𝒢        L := by
    have h1 : (2:ℕ)^(Nat.log 2 (256 * m^2)) ≤ 256 * m^2 := 𝔬                   2 h256.ne'
    rw [← hadef] at h1
    have h2 : ((2:ℝ))^a ≤ ((256 * m^2 : ℕ):ℝ) := by exact_mod_cast h1
    have h3 : 𝒢        ((2:ℝ)^a) ≤ 𝒢        ((256*m^2 : ℕ):ℝ) :=
      𝓈               (by positivity) h2
    rw [𝓙           ] at h3
    have hmne : (m:ℝ) ≠ 0 := by linarith
    have h4 : 𝒢        ((256*m^2 : ℕ):ℝ) = 8*𝒢        2 + 2*𝒢        m := by
      have hc : ((256*m^2 : ℕ):ℝ) = 256 * (m:ℝ)^2 := by push_cast; ring
      rw [hc, 𝔄            (by norm_num) (pow_ne_zero 2 hmne), 𝓙           ,
        show (256:ℝ) = 2^(8:ℕ) by norm_num, 𝓙           ]
      push_cast
      ring
    have h5 : 𝒢        (m:ℝ) ≤ 3 * 𝒢        L := by
      have h6 : 𝒢        (m:ℝ) ≤ 𝒢        (L^(3:ℕ)) :=
        𝓈               (by linarith) hmw
      rwa [𝓙           , show ((3:ℕ):ℝ) = 3 by norm_num] at h6
    linarith
  -- lower bound on `b·log 2`
  have hbR : 𝒢        x < (b:ℝ) * 𝒢        2 + 𝒢        2 := by
    have h1 := 𝔛                        (show (1:ℕ) < 2 by norm_num) x
    simp only [𝔀                  ] at h1
    rw [← hbdef] at h1
    have h2 : (x:ℝ) < (2:ℝ)^(b+1) := by exact_mod_cast h1
    have h3 : 𝒢        x < 𝒢        ((2:ℝ)^(b+1)) := 𝕂               hxR0 h2
    rw [𝓙           ] at h3
    push_cast at h3
    linarith
  -- `√L` bounds
  have hsq : 𝒥         L * 𝒥         L = L := 𝔁                  hL0.le
  have hsq101 : (101:ℝ) ≤ 𝒥         L := by
    refine (𝓎            (by norm_num) hL0.le).mpr ?_
    norm_num
    linarith
  have hsqL : 𝒥         L ≤ L / 101 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [hsq, hsq101, 𝓠                L]
  have hlogL : 𝒢        L ≤ 2 * 𝒥         L - 2 := cs_log_le_two_sqrt L hL0
  have hLlog2 : L * 𝒢        2 ≤ 0.6931471808 * L := by
    have := mul_le_mul_of_nonneg_left (le_of_lt 𝓯                 ) hL0.le
    linarith
  -- `b - a` is large
  have hba : (a:ℝ) + 3 < (b:ℝ) := by
    by_contra hcon
    push Not at hcon
    have h1 : (b:ℝ) * 𝒢        2 ≤ ((a:ℝ) + 3) * 𝒢        2 :=
      mul_le_mul_of_nonneg_right hcon hlog2pos.le
    have h2 : ((a:ℝ)+3) * 𝒢        2 = (a:ℝ)*𝒢        2 + 3*𝒢        2 := by ring
    linarith [𝓯                 ]
  have hban : a + 3 < b := by exact_mod_cast hba
  -- the block count is large
  have hcnt : L/8 + 1 ≤ (b:ℝ) - a := by
    by_contra hcon
    push Not at hcon
    have h1 : ((b:ℝ) - a) * 𝒢        2 ≤ (L/8 + 1) * 𝒢        2 :=
      mul_le_mul_of_nonneg_right (le_of_lt hcon) hlog2pos.le
    have h2 : ((b:ℝ) - a) * 𝒢        2 = (b:ℝ)*𝒢        2 - (a:ℝ)*𝒢        2 := by ring
    have h3 : (L/8 + 1) * 𝒢        2 = L*𝒢        2/8 + 𝒢        2 := by ring
    linarith [𝓯                 ]
  refine ⟨a + 1, b - 1, by omega, ?_, ?_, ?_⟩
  · have h1 := 𝔛                        (show (1:ℕ) < 2 by norm_num) (256*m^2)
    simp only [𝔀                  ] at h1
    rw [← hadef] at h1
    exact h1.le
  · rw [show b - 1 + 1 = b from by omega, hbdef]
    exact 𝔬                   2 (by omega)
  · rw [show (b - 1) - (a + 1) + 1 = b - a - 1 from by omega]
    have hc : ((b - a - 1 : ℕ):ℝ) = (b:ℝ) - a - 1 := by
      rw [show b - a - 1 = b - (a + 1) from by omega,
        𝕗            (by omega : a + 1 ≤ b)]
      push_cast
      ring
    rw [hc]
    linarith

/- ## The exported theorem -/

/-- **Lemma B.3** (blueprint): for all large `w` and all `1 ≤ m ≤ (log w)³`,
`Σ_{ℓ ≤ w, squarefree, coprime to m} 2^ω(ℓ)/ℓ ≥ c₀·(φ(m)/m)²·(log w)²`. -/
theorem coprime_squarefree_sum_lower :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w → ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ (𝒢        w)^3 →
      c₀ * ((𝒰           m : ℝ)/m)^2 * (𝒢        w)^2
        ≤ ∑ ℓ ∈ (𝒜          1 w).filter (fun ℓ => Squarefree ℓ ∧ ℓ.Coprime m),
            (2:ℝ)^(ℓ.primeFactors.card) / ℓ := by
  refine ⟨1/16384, by norm_num, 2^15000, ?_⟩
  intro w hw m hm hmw
  obtain ⟨j₀, j₁, hj, h0, h1, hcount⟩ := cs_params w m hw hm hmw
  have hxx : 𝒹        w * 𝒹        w ≤ w := by
    have := 𝕕            w
    rwa [pow_two] at this
  have hS := cs_dyadic m (𝒹        w) hm j₀ j₁ hj h0 h1
  have hpair := cs_coprime_pairs_lower m (𝒹        w)
  have hsum := cs_pairs_to_sum m (𝒹        w) w hxx
  set S := ∑ a ∈ (𝒜          1 (𝒹        w)).filter
      (fun a => Squarefree a ∧ Nat.Coprime a m), (1:ℝ)/a with hSdef
  set L := 𝒢        w with hLdef
  set φ := (m.totient : ℝ) with hφdef
  set M := (m : ℝ) with hMdef
  have hM1 : (1:ℝ) ≤ M := by
    rw [hMdef]
    exact_mod_cast hm
  have hM0 : (0:ℝ) < M := by linarith
  have hMne : M ≠ 0 := ne_of_gt hM0
  have hφ0 : (0:ℝ) < φ := by
    rw [hφdef]
    exact_mod_cast 𝓷.mpr               hm
  have hL0 : (0:ℝ) ≤ L := by
    rw [hLdef]
    apply 𝓶              
    have hw1 : 1 ≤ w := le_trans 𝔯                  hw
    exact_mod_cast hw1
  have hS0 : (0:ℝ) ≤ S := by
    rw [hSdef]
    exact 𝕩                 (fun a _ => by positivity)
  have hφM : (0:ℝ) ≤ φ/(8*M) := div_nonneg hφ0.le (by linarith)
  -- S is large
  have hc1 : L/8 * (φ/(8*M)) ≤ ((j₁ - j₀ + 1 : ℕ):ℝ) * (φ/(8*M)) :=
    mul_le_mul_of_nonneg_right hcount hφM
  have he : ((j₁ - j₀ + 1 : ℕ):ℝ) * (φ/(8*M)) = ((j₁ - j₀ + 1 : ℕ):ℝ) * φ/(8*M) := by
    ring
  have hSlow : L/8 * (φ/(8*M)) ≤ S := by linarith [hS, hc1, he]
  have hSlow0 : (0:ℝ) ≤ L/8 * (φ/(8*M)) :=
    mul_nonneg (div_nonneg hL0 (by norm_num)) hφM
  have hsq := mul_self_le_mul_self hSlow0 hSlow
  have heq : 1/16384 * (φ/M)^2 * L^2
      = (L/8 * (φ/(8*M))) * (L/8 * (φ/(8*M))) / 4 := by
    field_simp
    ring
  calc 1/16384 * (φ/M)^2 * L^2
      = (L/8 * (φ/(8*M))) * (L/8 * (φ/(8*M))) / 4 := heq
    _ ≤ S * S / 4 := by linarith [hsq]
    _ ≤ _ := hpair
    _ ≤ _ := hsum


end

/- ═════ MODULE: PairSieveCore884.lean ═════ -/
section
/-
# Erdős 884 — the pair sieve (Lemma B, bullets 1–5)

A Selberg sieve detecting prime pairs `(n, n+h)`: we sieve the values `n(n+h)` for
`n ∈ [1, M]` by the primes up to `z`.  The density is `ν(d) = ρ_h(d)/d` where `ρ_h` is
multiplicative with `ρ_h(p) = 1` if `p ∣ 2h` and `2` otherwise (the number of roots of
`X(X+h) mod p` for even `h`; using `2h` instead of `h` makes `ν(2) = 1/2 < 1`
unconditionally, and agrees with the root count whenever `h` is even).
-/


open Finset ArithmeticFunction
open scoped ArithmeticFunction.omega

/-- `ρ_h`: the multiplicative function with `ρ_h(p) = 1` if `p ∣ 2h` and `2` otherwise. -/
noncomputable def rhoFun (h : ℕ) : ArithmeticFunction ℝ :=
  𝔸                                   (fun p => if p ∣ 2 * h then (1 : ℝ) else 2)

lemma rhoFun_apply_prime {p : ℕ} (hp : p.Prime) (h : ℕ) :
    rhoFun h p = if p ∣ 2 * h then (1 : ℝ) else 2 := by
  rw [rhoFun, 𝒲                                         hp.ne_zero, hp.primeFactors,
    𝕯                    ]

/-- The density function of the pair sieve: `ν(d) = ρ_h(d)/d`. -/
noncomputable def pairNu (h : ℕ) : ArithmeticFunction ℝ := (rhoFun h).pdiv .id

lemma pairNu_apply (h d : ℕ) : pairNu h d = rhoFun h d / d := by
  simp [pairNu, 𝓒                            , 𝓍                              ,
    𝓖                          ]

/-- The Selberg sieve detecting prime pairs `(n, n+h)`, `n ∈ [1,M]`, sieving by primes
`≤ z`.  Support: the values `n(n+h)`; weights `1`; total mass `M`; level `z`. -/
noncomputable def pairSieve (M h : ℕ) (z : ℝ) (hz : 1 ≤ z) : SelbergSieve where
  support := (𝒜          1 M).image (fun n => n * (n + h))
  prodPrimes := primorial ⌊z⌋₊
  prodPrimes_squarefree := Sieve.primorial_squarefree _
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (M : ℝ)
  nu := pairNu h
  nu_mult := by unfold pairNu rhoFun; arith_mult
  nu_pos_of_prime := fun p hp _ => by
    simp only [pairNu, 𝓒                            , rhoFun_apply_prime hp,
      𝓍                              , 𝓖                          ]
    have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
    split_ifs <;> positivity
  nu_lt_one_of_prime := fun p hp _ => by
    simp only [pairNu, 𝓒                            , rhoFun_apply_prime hp,
      𝓍                              , 𝓖                          ]
    have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
    rw [div_lt_one hp0]
    split_ifs with hdvd
    · exact_mod_cast hp.one_lt
    · have hp2 : p ≠ 2 := fun h2 => hdvd (h2 ▸ ⟨h, rfl⟩)
      have h3 : 3 ≤ p := by have := hp.two_le; omega
      exact_mod_cast (by omega : 2 < p)
  level := z
  one_le_level := hz

@[simp] lemma pairSieve_prodPrimes (M h : ℕ) (z : ℝ) (hz : 1 ≤ z) :
    (pairSieve M h z hz).prodPrimes = primorial ⌊z⌋₊ := rfl

@[simp] lemma pairSieve_level (M h : ℕ) (z : ℝ) (hz : 1 ≤ z) :
    (pairSieve M h z hz).level = z := rfl

@[simp] lemma pairSieve_nu (M h : ℕ) (z : ℝ) (hz : 1 ≤ z) :
    (pairSieve M h z hz).nu = pairNu h := rfl

@[simp] lemma pairSieve_totalMass (M h : ℕ) (z : ℝ) (hz : 1 ≤ z) :
    (pairSieve M h z hz).totalMass = (M : ℝ) := rfl

/-- Positivity of the Selberg bounding sum of the pair sieve (re-export of
`SelbergSieve.selbergBoundingSum_pos` for downstream use). -/
theorem pairSieve_boundingSum_pos (M h : ℕ) (z : ℝ) (hz : 1 ≤ z) :
    (pairSieve M h z hz).selbergBoundingSum > 0 :=
  SelbergSieve.selbergBoundingSum_pos _

/- ## Counting the roots of `X(X+h)` modulo `d` -/

/-- The number of residues `r < d` with `d ∣ r(r+h)`. -/
def nroots (h d : ℕ) : ℕ := ((𝒯            d).filter (fun r => d ∣ r * (r + h))).card

lemma nroots_zero (h : ℕ) : nroots h 0 = 0 := by simp [nroots]

lemma nroots_one (h : ℕ) : nroots h 1 = 1 := by simp [nroots]

/-- Divisibility of `n(n+h)` by `d` only depends on `n mod d`. -/
lemma dvd_shift_iff_mod (d h n : ℕ) : d ∣ n * (n + h) ↔ d ∣ (n % d) * (n % d + h) := by
  have h1 : (n % d) * (n % d + h) ≡ n * (n + h) [MOD d] :=
    (𝕓             n d).mul ((𝕓             n d).add_right h)
  constructor
  · intro hdvd
    exact 𝓛.mp                      (h1.trans (𝓛.mpr                      hdvd))
  · intro hdvd
    exact 𝓛.mp                      (h1.symm.trans (𝓛.mpr                      hdvd))

/-- The root count as the size of the zero set of `x(x+h)` in `ZMod d`. -/
lemma nroots_eq_card_zmod (h d : ℕ) [NeZero d] :
    nroots h d =
      (𝕒.filter           (fun x : ZMod d => x * (x + (h : ZMod d)) = 0)).card := by
  unfold nroots
  apply 𝔲               (fun (r : ℕ) _ => (r : ZMod d))
  · intro r hr
    simp only [𝒞                , 𝒴               ] at hr
    simp only [𝒞                , 𝓓              , true_and]
    have hc : ((r * (r + h) : ℕ) : ZMod d) = 0 := (𝓔                        _ _).mpr hr.2
    push_cast at hc
    exact hc
  · intro r₁ hr₁ r₂ hr₂ heq
    simp only [𝒞                , 𝒴               ] at hr₁ hr₂
    have := congrArg 𝖎        heq
    rwa [𝔨                   hr₁.1, 𝔨                   hr₂.1] at this
  · intro x hx
    simp only [𝒞                , 𝓓              , true_and] at hx
    have hval : x.val ∈ (𝒯            d).filter (fun r => d ∣ r * (r + h)) := by
      simp only [𝒞                , 𝒴               ]
      refine ⟨𝖍           x, (𝓔                        _ _).mp ?_⟩
      push_cast
      rw [𝔔                         x]
      exact hx
    exact ⟨x.val, hval, 𝔔                         x⟩

/-- CRT: the root count is multiplicative. -/
lemma nroots_mul (h : ℕ) {m n : ℕ} (hcop : Nat.Coprime m n) :
    nroots h (m * n) = nroots h m * nroots h n := by
  rcases 𝓘                  m with rfl | hm
  · have hn1 : n = 1 := by simpa using hcop
    subst hn1; simp [nroots_zero, nroots_one]
  rcases 𝓘                  n with rfl | hn
  · have hm1 : m = 1 := by simpa using hcop
    subst hm1; simp [nroots_zero, nroots_one]
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  haveI : NeZero (m * n) := ⟨by positivity⟩
  rw [nroots_eq_card_zmod, nroots_eq_card_zmod, nroots_eq_card_zmod,
    ← 𝕿                  , ← 𝕹                    , 𝕤                       ]
  have crt := 𝖏                     hcop
  have hiff : ∀ x : ZMod (m * n),
      (x * (x + (h : ZMod (m * n))) = 0) ↔
        ((crt x).1 * ((crt x).1 + (h : ZMod m)) = 0 ∧
          (crt x).2 * ((crt x).2 + (h : ZMod n)) = 0) := by
    intro x
    rw [← EmbeddingLike.map_eq_zero_iff (f := crt), map_mul, map_add, map_natCast,
      Prod.ext_iff]
    simp [Prod.fst_mul, Prod.fst_add, Prod.snd_mul, Prod.snd_add]
  apply 𝔲               (fun x _ => crt x)
  · intro x hxmem
    simp only [𝒞                , 𝓓              , true_and] at hxmem ⊢
    exact (hiff x).mp hxmem
  · intro x₁ _ x₂ _ heq
    exact crt.injective heq
  · intro y hy
    simp only [𝒞                , 𝓓              , true_and] at hy
    refine ⟨crt.symm y, ?_, crt.apply_symm_apply y⟩
    simp only [𝒞                , 𝓓              , true_and]
    rw [hiff (crt.symm y), crt.apply_symm_apply y]
    exact hy

/-- Root count at a prime: `1` root if `p ∣ 2h`, else `2` (`h` even). -/
lemma nroots_prime {p : ℕ} (hp : p.Prime) {h : ℕ} (heven : 2 ∣ h) :
    nroots h p = if p ∣ 2 * h then 1 else 2 := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact p.Prime := ⟨hp⟩
  rw [nroots_eq_card_zmod]
  have hset : (𝕒.filter           (fun x : ZMod p => x * (x + (h : ZMod p)) = 0))
      = {0, -(h : ZMod p)} := by
    ext x
    simp only [𝒞                , 𝓓              , true_and, 𝔪                ,
      𝓋                   ]
    constructor
    · intro hx
      rcases mul_eq_zero.mp hx with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (eq_neg_of_add_eq_zero_left h1)
    · rintro (rfl | rfl)
      · simp
      · simp
  rw [hset]
  by_cases hph : p ∣ h
  · have h0 : (h : ZMod p) = 0 := (𝓔                        _ _).mpr hph
    rw [if_pos (hph.mul_left 2), h0, neg_zero]
    simp
  · have h0 : (h : ZMod p) ≠ 0 := fun hc => hph ((𝓔                        _ _).mp hc)
    have hnodvd : ¬ p ∣ 2 * h := by
      intro hc
      rcases (𝔡                 hp).mp hc with h2 | hh
      · have hp2 : p = 2 := (𝓀                          hp Nat.prime_two).mp h2
        exact hph (hp2 ▸ heven)
      · exact hph hh
    rw [if_neg hnodvd]
    have hne : (0 : ZMod p) ∉ ({-(h : ZMod p)} : Finset (ZMod p)) := by
      simp only [𝓋                   ]
      intro hc
      exact h0 (neg_eq_zero.mp hc.symm)
    rw [𝔉                            hne, 𝕾                    ]

/- ## `ρ_h` equals the root count on squarefree numbers (for even `h`) -/

/-- The root count as an arithmetic function. -/
def nrootsA (h : ℕ) : ArithmeticFunction ℕ := ⟨nroots h, nroots_zero h⟩

@[simp] lemma nrootsA_apply (h d : ℕ) : nrootsA h d = nroots h d := rfl

lemma nrootsA_isMultiplicative (h : ℕ) : (nrootsA h).IsMultiplicative := by
  constructor
  · exact nroots_one h
  · intro m n hcop
    exact nroots_mul h hcop

lemma nroots_eq_prod_primeFactors (h : ℕ) {d : ℕ} (hd : Squarefree d) :
    nroots h d = ∏ p ∈ d.primeFactors, nroots h p := by
  have hmap := (nrootsA_isMultiplicative h).map_prod_of_subset_primeFactors d
    d.primeFactors Finset.Subset.rfl
  simp only [nrootsA_apply] at hmap
  conv_lhs => rw [← 𝒾                                   hd]
  exact hmap

lemma rhoFun_eq_nroots {h : ℕ} (heven : 2 ∣ h) {d : ℕ} (hd : Squarefree d) :
    rhoFun h d = (nroots h d : ℝ) := by
  rw [rhoFun, 𝒲                                         hd.ne_zero,
    nroots_eq_prod_primeFactors h hd]
  push_cast
  apply 𝓉                 rfl
  intro p hp
  rw [nroots_prime (𝒱                             hp) heven]
  split_ifs <;> norm_num

lemma rhoFun_le_two_pow (h : ℕ) {d : ℕ} (hd : d ≠ 0) :
    rhoFun h d ≤ 2 ^ d.primeFactors.card := by
  rw [rhoFun, 𝒲                                         hd]
  calc ∏ p ∈ d.primeFactors, (if p ∣ 2 * h then (1:ℝ) else 2)
      ≤ ∏ p ∈ d.primeFactors, (2:ℝ) := by
        apply 𝓼                  
        · intro p _; split_ifs <;> norm_num
        · intro p _; split_ifs <;> norm_num
    _ = 2 ^ d.primeFactors.card := by rw [𝓱                ]

/- ## Counting a residue class in `[1, M]` -/

lemma range_succ_eq_insert_Icc (M : ℕ) :
    𝒯            (M + 1) = insert 0 (𝒜          1 M) := by
  ext n
  simp only [𝒴               , 𝔪                , 𝒦             ]
  omega

/-- The number of `n ∈ [1, M]` in a fixed residue class mod `d` is within `1`
of `M/d`. -/
lemma card_Icc_filter_mod (M : ℕ) {d r : ℕ} (hd : 0 < d) (hr : r < d) :
    |(((𝒜          1 M).filter (fun n => n % d = r)).card : ℝ) - M / d| ≤ 1 := by
  have hcount : ((𝒯            (M + 1)).filter (fun n => n % d = r)).card
      = (M + 1) / d + if r < (M + 1) % d then 1 else 0 := by
    have h1 : (𝒯            (M + 1)).filter (fun n => n % d = r)
        = (𝒯            (M + 1)).filter (fun x => x ≡ r [MOD d]) := by
      apply 𝓐                  
      intro n _
      simp [Nat.ModEq, 𝕃                hr]
    rw [h1, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hd r,
      𝕃                hr]
  have hsplit : ((𝒯            (M + 1)).filter (fun n => n % d = r)).card
      = ((𝒜          1 M).filter (fun n => n % d = r)).card
        + if r = 0 then 1 else 0 := by
    rw [range_succ_eq_insert_Icc, 𝕺                   ]
    by_cases hr0 : r = 0
    · rw [if_pos (show (0:ℕ) % d = r by rw [𝕔           , hr0]), if_pos hr0,
        𝔉                            (by simp)]
    · rw [if_neg (show ¬ (0:ℕ) % d = r by
        rw [𝕔           ]; exact fun hc => hr0 hc.symm), if_neg hr0, add_zero]
  have hkey : ((𝒜          1 M).filter (fun n => n % d = r)).card
        + (if r = 0 then 1 else 0)
      = (M + 1) / d + if r < (M + 1) % d then 1 else 0 := by
    rw [← hsplit, hcount]
  have hdm : d * ((M + 1) / d) + (M + 1) % d = M + 1 := 𝔏               (M + 1) d
  have hsd : (M + 1) % d < d := 𝔓          _ hd
  set c := ((𝒜          1 M).filter (fun n => n % d = r)).card with hcdef
  set a := (M + 1) / d with hadef
  set s := (M + 1) % d with hsdef
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hdmR : (d:ℝ) * a + s = M + 1 := by exact_mod_cast hdm
  have hsdR : (s:ℝ) + 1 ≤ d := by exact_mod_cast hsd
  have hs0 : (0:ℝ) ≤ s := by positivity
  have hub : (M:ℝ) / d ≤ c + 1 := by
    rw [div_le_iff₀ hdR]
    rcases eq_or_ne r 0 with hr0 | hr0
    · rw [if_pos hr0] at hkey
      by_cases hε : r < s
      · rw [if_pos hε] at hkey
        have hca : (c:ℝ) = a := by exact_mod_cast (by omega : c = a)
        rw [hca]; nlinarith
      · rw [if_neg hε] at hkey
        have hs0' : s = 0 := by omega
        have hca : (c:ℝ) + 1 = a := by exact_mod_cast hkey
        have : (s:ℝ) = 0 := by exact_mod_cast hs0'
        nlinarith
    · rw [if_neg hr0] at hkey
      by_cases hε : r < s
      · rw [if_pos hε] at hkey
        have hca : (c:ℝ) = a + 1 := by exact_mod_cast hkey
        rw [hca]; nlinarith
      · rw [if_neg hε] at hkey
        have hca : (c:ℝ) = a := by exact_mod_cast (by omega : c = a)
        rw [hca]; nlinarith
  have hlb : (c:ℝ) - 1 ≤ M / d := by
    rw [le_div_iff₀ hdR]
    rcases eq_or_ne r 0 with hr0 | hr0
    · rw [if_pos hr0] at hkey
      by_cases hε : r < s
      · rw [if_pos hε] at hkey
        have hs1 : (1:ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
        have hca : (c:ℝ) = a := by exact_mod_cast (by omega : c = a)
        rw [hca]; nlinarith
      · rw [if_neg hε] at hkey
        have hca : (c:ℝ) + 1 = a := by exact_mod_cast hkey
        nlinarith
    · rw [if_neg hr0] at hkey
      by_cases hε : r < s
      · rw [if_pos hε] at hkey
        have hs1 : (1:ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
        have hca : (c:ℝ) = a + 1 := by exact_mod_cast hkey
        rw [hca]; nlinarith
      · rw [if_neg hε] at hkey
        have hca : (c:ℝ) = a := by exact_mod_cast (by omega : c = a)
        rw [hca]; nlinarith
  rw [abs_le]
  constructor <;> linarith

/- ## The multiplicity sum and remainder of the pair sieve -/

@[simp] lemma pairSieve_support (M h : ℕ) (z : ℝ) (hz : 1 ≤ z) :
    (pairSieve M h z hz).support = (𝒜          1 M).image (fun n => n * (n + h)) := rfl

@[simp] lemma pairSieve_weights (M h : ℕ) (z : ℝ) (hz : 1 ≤ z) :
    (pairSieve M h z hz).weights = fun _ => 1 := rfl

lemma mul_shift_injOn (h M : ℕ) :
    𝕁         (fun n => n * (n + h)) ((𝒜          1 M : Finset ℕ) : Set ℕ) := by
  intro a ha b hb heq
  simp only [𝕼             , Set.mem_Icc] at ha hb
  dsimp only at heq
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · exact absurd heq
      (𝔣            (mul_lt_mul'' hab (by omega) (𝓲           _) (𝓲           _)))
  · exact hab
  · exact absurd heq.symm
      (𝔣            (mul_lt_mul'' hab (by omega) (𝓲           _) (𝓲           _)))

lemma pairSieve_multSum (M h : ℕ) (z : ℝ) (hz : 1 ≤ z) (d : ℕ) :
    BoundingSieve.multSum (s := (pairSieve M h z hz).toBoundingSieve) d
      = (((𝒜          1 M).filter (fun n => d ∣ n * (n + h))).card : ℝ) := by
  unfold BoundingSieve.multSum
  simp only [pairSieve_support, pairSieve_weights]
  rw [𝔅                (mul_shift_injOn h M)]
  simp only [𝕭               ]

/-- The key remainder estimate: for squarefree `d` and even `h`,
`|multSum d − ν(d)·M| ≤ 2^ω(d)`. -/
lemma pairSieve_abs_rem_le (M h : ℕ) (z : ℝ) (hz : 1 ≤ z) (heven : 2 ∣ h)
    {d : ℕ} (hd : Squarefree d) :
    |BoundingSieve.rem (s := (pairSieve M h z hz).toBoundingSieve) d|
      ≤ 2 ^ d.primeFactors.card := by
  have hd0 : 0 < d := 𝓗                  hd.ne_zero
  have hmaps : Set.MapsTo (fun n => n % d)
      (((𝒜          1 M).filter (fun n => d ∣ n * (n + h)) : Finset ℕ) : Set ℕ)
      (((𝒯            d).filter (fun r => d ∣ r * (r + h)) : Finset ℕ) : Set ℕ) := by
    intro n hn
    rw [𝒷             , 𝒞                ] at hn
    rw [𝒷             , 𝒞                , 𝒴               ]
    exact ⟨𝔓          n hd0, (dvd_shift_iff_mod d h n).mp hn.2⟩
  have hdecomp := 𝖄                                 hmaps
  have hfib : ∀ r ∈ (𝒯            d).filter (fun r => d ∣ r * (r + h)),
      (((𝒜          1 M).filter (fun n => d ∣ n * (n + h))).filter
          (fun n => n % d = r))
        = (𝒜          1 M).filter (fun n => n % d = r) := by
    intro r hr
    rw [𝒞                , 𝒴               ] at hr
    rw [𝓹                   ]
    apply 𝓐                  
    intro n _
    constructor
    · exact fun hx => hx.2
    · intro hx
      exact ⟨(dvd_shift_iff_mod d h n).mpr (by rw [hx]; exact hr.2), hx⟩
  have hdecomp' : (((𝒜          1 M).filter (fun n => d ∣ n * (n + h))).card : ℝ)
      = ∑ r ∈ (𝒯            d).filter (fun r => d ∣ r * (r + h)),
          (((𝒜          1 M).filter (fun n => n % d = r)).card : ℝ) := by
    rw [hdecomp, 𝕖           ]
    apply 𝒳                rfl
    intro r hr
    rw [hfib r hr]
  have hnu : pairNu h d * (M : ℝ)
      = ∑ _r ∈ (𝒯            d).filter (fun r => d ∣ r * (r + h)), (M : ℝ) / d := by
    rw [𝒽               , nsmul_eq_mul, pairNu_apply, rhoFun_eq_nroots heven hd]
    have hcard : (((𝒯            d).filter (fun r => d ∣ r * (r + h))).card : ℝ)
        = (nroots h d : ℝ) := rfl
    rw [hcard]
    ring
  unfold BoundingSieve.rem
  rw [pairSieve_multSum, pairSieve_nu, pairSieve_totalMass]
  calc |(((𝒜          1 M).filter (fun n => d ∣ n * (n + h))).card : ℝ)
        - pairNu h d * (M : ℝ)|
      = |∑ r ∈ (𝒯            d).filter (fun r => d ∣ r * (r + h)),
          ((((𝒜          1 M).filter (fun n => n % d = r)).card : ℝ) - (M : ℝ) / d)| := by
        rw [hdecomp', hnu, 𝕥                     ]
    _ ≤ ∑ r ∈ (𝒯            d).filter (fun r => d ∣ r * (r + h)),
          |(((𝒜          1 M).filter (fun n => n % d = r)).card : ℝ) - (M : ℝ) / d| :=
        𝖆                         _ _
    _ ≤ ∑ _r ∈ (𝒯            d).filter (fun r => d ∣ r * (r + h)), (1 : ℝ) := by
        apply 𝒪                
        intro r hr
        rw [𝒞                , 𝒴               ] at hr
        exact card_Icc_filter_mod M hd0 hr.1
    _ = (nroots h d : ℝ) := by
        rw [𝒽               , nsmul_eq_mul, mul_one]
        rfl
    _ = rhoFun h d := (rhoFun_eq_nroots heven hd).symm
    _ ≤ 2 ^ d.primeFactors.card := rhoFun_le_two_pow h hd.ne_zero

/- ## The error sum bound -/

lemma omega_eq_card_primeFactors (d : ℕ) :
    𝕀                                      d = d.primeFactors.card := by
  rw [𝔾                                           , ← List.card_toFinset]
  rfl

/- ## Prime pairs land in the sifted set -/

open scoped Classical in
lemma pairs_card_le_siftedSum_add (M h : ℕ) (z : ℝ) (hz : 1 ≤ z) (hh : 0 < h)
    (_hM : 1 ≤ M) :
    (((𝒜          1 M).filter (fun n => Nat.Prime n ∧ Nat.Prime (n + h))).card : ℝ)
      ≤ BoundingSieve.siftedSum (s := (pairSieve M h z hz).toBoundingSieve) + (z + 1) := by
  have hsift := Sieve.siftedSum_eq (pairSieve M h z hz) (fun _ _ => rfl) z hz rfl
  set A := (𝒜          1 M).filter (fun n => Nat.Prime n ∧ Nat.Prime (n + h)) with hA
  have hsplit : A.card = (A.filter (fun n : ℕ => (n:ℝ) ≤ z)).card
      + (A.filter (fun n : ℕ => ¬ ((n:ℝ) ≤ z))).card :=
    (𝓺                                      (fun n : ℕ => (n:ℝ) ≤ z)).symm
  have h1 : (A.filter (fun n : ℕ => (n:ℝ) ≤ z)).card ≤ ⌊z⌋₊ := by
    have hsub : A.filter (fun n : ℕ => (n:ℝ) ≤ z) ⊆ 𝒜          1 ⌊z⌋₊ := by
      intro n hn
      rw [𝒞                , hA, 𝒞                , 𝒦             ] at hn
      rw [𝒦             ]
      exact ⟨hn.1.1.1, 𝓑            hn.2⟩
    calc (A.filter (fun n : ℕ => (n:ℝ) ≤ z)).card ≤ (𝒜          1 ⌊z⌋₊).card :=
          𝓃                   hsub
      _ = ⌊z⌋₊ := by rw [𝓮           ]; omega
  have h2 : (A.filter (fun n : ℕ => ¬ ((n:ℝ) ≤ z))).card
      ≤ (((pairSieve M h z hz).support).filter
          (fun d => ∀ p : ℕ, p.Prime → (p:ℝ) ≤ z → ¬ p ∣ d)).card := by
    apply 𝓣                            (fun n => n * (n + h))
    · intro n hn
      have hn' : n ∈ A.filter (fun n : ℕ => ¬ ((n:ℝ) ≤ z)) := hn
      rw [𝒞                , hA, 𝒞                , 𝒦             ] at hn'
      obtain ⟨⟨⟨hn1, hnM⟩, hp, hq⟩, hzn⟩ := hn'
      have hgoal : n * (n + h) ∈ ((pairSieve M h z hz).support).filter
          (fun d => ∀ p : ℕ, p.Prime → (p:ℝ) ≤ z → ¬ p ∣ d) := by
        rw [𝒞                ]
        constructor
        · rw [pairSieve_support]
          exact 𝕵                       _ (𝒦.mpr              ⟨hn1, hnM⟩)
        · intro p hpp hpz hpdvd
          rcases (𝔡                 hpp).mp hpdvd with hd | hd
          · rcases (𝓀                          hpp hp).mp hd with rfl
            exact hzn hpz
          · have hpn : p = n + h := (𝓀                          hpp hq).mp hd
            apply hzn
            have hle : ((n + h : ℕ) : ℝ) ≤ z := by rw [← hpn]; exact hpz
            push_cast at hle
            have hh0 : (0:ℝ) ≤ h := by positivity
            linarith
      exact hgoal
    · apply (mul_shift_injOn h M).mono
      intro n hn
      have hn' : n ∈ A.filter (fun n : ℕ => ¬ ((n:ℝ) ≤ z)) := hn
      have hnA : n ∈ A := 𝔒                        _ hn'
      rw [hA] at hnA
      exact 𝒷.mpr              (𝔒                        _ hnA)
  rw [hsift]
  have hfloor : ((⌊z⌋₊ : ℕ) : ℝ) ≤ z := 𝓭            (by linarith)
  have h1R : ((A.filter (fun n : ℕ => (n:ℝ) ≤ z)).card : ℝ) ≤ z :=
    le_trans (by exact_mod_cast h1) hfloor
  have h2R : ((A.filter (fun n : ℕ => ¬ ((n:ℝ) ≤ z))).card : ℝ)
      ≤ ((((pairSieve M h z hz).support).filter
          (fun d => ∀ p : ℕ, p.Prime → (p:ℝ) ≤ z → ¬ p ∣ d)).card : ℝ) := by
    exact_mod_cast h2
  have hAR : (A.card : ℝ) = ((A.filter (fun n : ℕ => (n:ℝ) ≤ z)).card : ℝ)
      + ((A.filter (fun n : ℕ => ¬ ((n:ℝ) ≤ z))).card : ℝ) := by
    exact_mod_cast hsplit
  rw [hAR]
  linarith

/- ## The main sieve bound for prime pairs -/

theorem pairSieve_pairs_le (M h : ℕ) (z : ℝ) (hz : 1 ≤ z) (heven : 2 ∣ h) (hh : 0 < h)
    (hM : 1 ≤ M) :
    (((𝒜          1 M).filter (fun n => Nat.Prime n ∧ Nat.Prime (n+h))).card : ℝ)
      ≤ (M : ℝ) / (pairSieve M h z hz).selbergBoundingSum
        + ∑ d ∈ 𝒜          1 ⌊z⌋₊, (6:ℝ)^(d.primeFactors.card) + (z + 1) := by
  have hpairs := pairs_card_le_siftedSum_add M h z hz hh hM
  refine hpairs.trans ?_
  have hb := SelbergSieve.selberg_bound_simple (pairSieve M h z hz)
  simp only [pairSieve_totalMass, pairSieve_prodPrimes, pairSieve_level] at hb
  refine ((add_le_add_iff_right (z + 1)).mpr hb).trans ?_
  refine (add_le_add_iff_right (z + 1)).mpr ?_
  refine (add_le_add_iff_left _).mpr ?_
  -- error sum ≤ ∑_{d ≤ ⌊z⌋} 6^ω(d)
  refine le_trans (𝒪                
    (g := fun d : ℕ => if (d:ℝ) ≤ z then (6:ℝ) ^ d.primeFactors.card else 0) ?_) ?_
  · intro d hd
    have hsq : Squarefree d :=
      (Sieve.primorial_squarefree _).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
    change (if (d : ℝ) ≤ z then
      (3 : ℝ) ^ (ω d) * |(pairSieve M h z hz).toBoundingSieve.rem d| else 0) ≤
      (if (d : ℝ) ≤ z then (6 : ℝ) ^ d.primeFactors.card else 0)
    by_cases hdz : (d : ℝ) ≤ z
    · rw [if_pos hdz, if_pos hdz]
      calc (3:ℝ) ^ (ω d)
            * |BoundingSieve.rem (s := (pairSieve M h z hz).toBoundingSieve) d|
          ≤ (3:ℝ) ^ (ω d) * 2 ^ d.primeFactors.card := by
            apply mul_le_mul_of_nonneg_left (pairSieve_abs_rem_le M h z hz heven hsq)
            positivity
        _ = (6:ℝ) ^ d.primeFactors.card := by
            rw [omega_eq_card_primeFactors, ← mul_pow]
            norm_num
    · simp [hdz]
  · rw [← 𝓰                ]
    apply 𝒬                                    
    · intro d hd
      rw [𝒞                ] at hd
      rw [𝒦             ]
      exact ⟨𝔟                       hd.1, 𝓑            hd.2⟩
    · intro d _ _
      positivity

/- ## Lower bound for the Selberg bounding sum -/

theorem pairSieve_boundingSum_ge (M h : ℕ) (z : ℝ) (hz : 1 ≤ z) (_heven : 2 ∣ h)
    (_hh : 0 < h) :
    ∑ ℓ ∈ (𝒜          1 ⌊𝒥         z⌋₊).filter
        (fun ℓ => Squarefree ℓ ∧ ℓ.Coprime (2*h)),
        (2:ℝ)^(ℓ.primeFactors.card) / ℓ
      ≤ (pairSieve M h z hz).selbergBoundingSum := by
  have hz0 : (0:ℝ) ≤ z := by linarith
  -- every ℓ in the index set is a divisor of the primorial with ℓ² ≤ z
  have hmem : ∀ ℓ ∈ (𝒜          1 ⌊𝒥         z⌋₊).filter
      (fun ℓ => Squarefree ℓ ∧ ℓ.Coprime (2*h)),
      ℓ ∈ (primorial ⌊z⌋₊).divisors.filter (fun l : ℕ => (l:ℝ)^2 ≤ z) := by
    intro ℓ hℓ
    rw [𝒞                , 𝒦             ] at hℓ
    obtain ⟨⟨hℓ1, hℓsqrt⟩, hℓsq, hℓcop⟩ := hℓ
    have hℓR : (ℓ:ℝ) ≤ 𝒥         z :=
      le_trans (Nat.cast_le.mpr hℓsqrt) (𝓭            (𝓠                z))
    have hsq : ((ℓ:ℝ))^2 ≤ z := by
      calc ((ℓ:ℝ))^2 ≤ (𝒥         z)^2 := by gcongr
        _ = z := 𝔃            hz0
    have hdvd : ℓ ∣ primorial ⌊z⌋₊ := by
      rw [← 𝒾                                   hℓsq]
      apply Sieve.prod_primes_dvd_of_dvd
      · intro p hp
        rw [Sieve.prime_dvd_primorial_iff _ _ (𝒱                             hp)]
        have hpl : p ≤ ℓ := 𝓂             (by omega) (𝓌                           hp)
        have hsz : 𝒥         z ≤ z := Real.sqrt_le_self z hz
        exact le_trans hpl (le_trans hℓsqrt (𝕐              hsz))
      · intro p hp
        exact 𝒱                             hp
    rw [𝒞                , 𝓵               ]
    exact ⟨⟨hdvd, (Sieve.primorial_squarefree _).ne_zero⟩, hsq⟩
  -- termwise: 2^ω(ℓ)/ℓ = ν(ℓ) ≤ g(ℓ)
  have hterm : ∀ ℓ ∈ (𝒜          1 ⌊𝒥         z⌋₊).filter
      (fun ℓ => Squarefree ℓ ∧ ℓ.Coprime (2*h)),
      (2:ℝ)^(ℓ.primeFactors.card) / ℓ
        ≤ SelbergSieve.selbergTerms (pairSieve M h z hz).toBoundingSieve ℓ := by
    intro ℓ hℓ
    have hℓdvd : ℓ ∣ primorial ⌊z⌋₊ := by
      have hm := hmem ℓ hℓ
      rw [𝒞                , 𝓵               ] at hm
      exact hm.1.1
    rw [𝒞                , 𝒦             ] at hℓ
    obtain ⟨⟨hℓ1, _⟩, hℓsq, hℓcop⟩ := hℓ
    have hnu_eq : pairNu h ℓ = (2:ℝ)^(ℓ.primeFactors.card) / ℓ := by
      rw [pairNu_apply, rhoFun, 𝒲                                         hℓsq.ne_zero]
      congr 1
      calc (∏ p ∈ ℓ.primeFactors, if p ∣ 2*h then (1:ℝ) else 2)
          = ∏ _p ∈ ℓ.primeFactors, (2:ℝ) := by
            apply 𝓉                 rfl
            intro p hp
            rw [if_neg]
            intro hpdvd
            have hpp := 𝒱                             hp
            have hone : p ∣ 1 :=
              hℓcop ▸ Nat.dvd_gcd (𝓌                           hp) hpdvd
            exact hpp.ne_one (Nat.dvd_one.mp hone)
        _ = (2:ℝ) ^ ℓ.primeFactors.card := by rw [𝓱                ]
    rw [SelbergSieve.selbergTerms_apply, pairSieve_nu, ← hnu_eq]
    have hν : 0 ≤ pairNu h ℓ := by rw [hnu_eq]; positivity
    have hfac : ∀ p ∈ ℓ.primeFactors, (1:ℝ) ≤ 1 / (1 - pairNu h p) := by
      intro p hp
      have hpp := 𝒱                             hp
      have hpP : p ∣ primorial ⌊z⌋₊ := (𝓌                           hp).trans hℓdvd
      have h1 : 0 < pairNu h p := by
        have hpos := BoundingSieve.nu_pos_of_dvd_prodPrimes
          (s := (pairSieve M h z hz).toBoundingSieve) (d := p) hpP
        simpa [pairSieve_nu] using hpos
      have h2 : pairNu h p < 1 := by
        have hlt := (pairSieve M h z hz).nu_lt_one_of_prime p hpp hpP
        simpa [pairSieve_nu] using hlt
      have hpos : 0 < 1 - pairNu h p := by linarith
      rw [le_div_iff₀ hpos, one_mul]
      linarith
    have hprod : (1:ℝ) ≤ ∏ p ∈ ℓ.primeFactors, 1 / (1 - pairNu h p) := by
      have hle : ∏ _p ∈ ℓ.primeFactors, (1:ℝ)
          ≤ ∏ p ∈ ℓ.primeFactors, 1 / (1 - pairNu h p) := by
        apply 𝓼                  
        · intro p _
          norm_num
        · intro p hp
          exact hfac p hp
      simpa using hle
    linarith [mul_le_mul_of_nonneg_left hprod hν]
  calc ∑ ℓ ∈ (𝒜          1 ⌊𝒥         z⌋₊).filter
        (fun ℓ => Squarefree ℓ ∧ ℓ.Coprime (2*h)),
        (2:ℝ)^(ℓ.primeFactors.card) / ℓ
      ≤ ∑ ℓ ∈ (𝒜          1 ⌊𝒥         z⌋₊).filter
          (fun ℓ => Squarefree ℓ ∧ ℓ.Coprime (2*h)),
          SelbergSieve.selbergTerms (pairSieve M h z hz).toBoundingSieve ℓ :=
        𝒪                 hterm
    _ ≤ ∑ l ∈ (primorial ⌊z⌋₊).divisors.filter (fun l : ℕ => (l:ℝ)^2 ≤ z),
          SelbergSieve.selbergTerms (pairSieve M h z hz).toBoundingSieve l := by
        apply 𝒬                                     (fun ℓ hℓ => hmem ℓ hℓ)
        intro l hl _
        apply le_of_lt
        apply SelbergSieve.selbergTerms_pos
        rw [𝒞                , 𝓵               ] at hl
        exact hl.1.1
    _ = (pairSieve M h z hz).selbergBoundingSum := by
        rw [𝓰                ]
        simp only [SelbergSieve.selbergBoundingSum, pairSieve_prodPrimes, pairSieve_level]
        apply 𝒳                rfl
        intro l _
        by_cases hl : (l : ℝ) ^ 2 ≤ z <;> simp [hl]


end

section
/-
# Erdős 884 — Lemma B: counting prime pairs with small gap

Exports `Erdos884.prime_pairs_bound`: the number of prime pairs `(p, q)` with
`p < q ≤ 9t` and `q - p ≤ N ≤ (log t)²` is at most `C_B · N · t / (log t)²`.

Route: fiber the pairs over the gap `h = q - p`.  Odd gaps contribute at most `1`
each (`p = 2` forced).  Even gaps are handled by the Selberg pair sieve
(`pairSieve_pairs_le`), whose bounding sum is bounded below via
`pairSieve_boundingSum_ge` + `coprime_squarefree_sum_lower`; the sum of the
resulting `(2h/φ(2h))²` weights is controlled by `sum_totient_ratio_sq_le`.
-/


/- ## Fibering the pair count over the gap `h` -/

lemma pc_pair_fiber (M N : ℕ) :
    ((𝒜          1 M ×ˢ 𝒜          1 M).filter
        (fun pq => Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ pq.1 < pq.2 ∧ pq.2 - pq.1 ≤ N)).card
      ≤ ∑ h ∈ 𝒜          1 N,
          ((𝒜          1 M).filter (fun n => Nat.Prime n ∧ Nat.Prime (n + h))).card := by
  have hsub : (𝒜          1 M ×ˢ 𝒜          1 M).filter
        (fun pq => Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ pq.1 < pq.2 ∧ pq.2 - pq.1 ≤ N)
      ⊆ (𝒜          1 N).biUnion (fun h =>
          ((𝒜          1 M).filter (fun n => Nat.Prime n ∧ Nat.Prime (n + h))).image
            (fun p => (p, p + h))) := by
    intro pq hpq
    obtain ⟨a, b⟩ := pq
    rw [𝒞                , 𝒸                 ] at hpq
    obtain ⟨⟨h1, h2⟩, hp, hq, hlt, hle⟩ := hpq
    rw [𝒦             ] at h1 h2
    rw [𝓬                 ]
    refine ⟨b - a, 𝒦.mpr              ⟨by omega, hle⟩, ?_⟩
    rw [𝓴               ]
    have he : a + (b - a) = b := by omega
    refine ⟨a, ?_, ?_⟩
    · rw [𝒞                , 𝒦             ]
      exact ⟨⟨h1.1, h1.2⟩, hp, by rw [he]; exact hq⟩
    · rw [he]
  calc ((𝒜          1 M ×ˢ 𝒜          1 M).filter
        (fun pq => Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ pq.1 < pq.2 ∧ pq.2 - pq.1 ≤ N)).card
      ≤ ((𝒜          1 N).biUnion (fun h =>
          ((𝒜          1 M).filter (fun n => Nat.Prime n ∧ Nat.Prime (n + h))).image
            (fun p => (p, p + h)))).card := 𝓃                   hsub
    _ ≤ ∑ h ∈ 𝒜          1 N, (((𝒜          1 M).filter
          (fun n => Nat.Prime n ∧ Nat.Prime (n + h))).image (fun p => (p, p + h))).card :=
        𝔚                     
    _ ≤ _ := 𝒪                 (fun h _ => 𝖂                   )

/- ## Odd gaps: at most one pair -/

lemma pc_odd_card (M h : ℕ) (hodd : ¬ 2 ∣ h) :
    ((𝒜          1 M).filter (fun n => Nat.Prime n ∧ Nat.Prime (n + h))).card ≤ 1 := by
  have hmem : ∀ n ∈ (𝒜          1 M).filter (fun n => Nat.Prime n ∧ Nat.Prime (n + h)),
      n = 2 := by
    intro n hn
    rw [𝒞                ] at hn
    obtain ⟨-, hp, hq⟩ := hn
    by_contra hne
    have hn3 : 3 ≤ n := by have := hp.two_le; omega
    have hnodd : n % 2 = 1 := 𝕚.mp           (hp.odd_of_ne_two hne)
    have hdvd : 2 ∣ n + h := by omega
    rcases hq.eq_one_or_self_of_dvd 2 hdvd with h1 | h1 <;> omega
  rw [𝖁                 ]
  intro a ha b hb
  rw [hmem a ha, hmem b hb]

/- ## The error-sum bound -/

lemma pc_err_sum (z : ℝ) (hz : 1 ≤ z) :
    ∑ d ∈ 𝒜          1 ⌊z⌋₊, (6:ℝ)^(d.primeFactors.card) ≤ z * (1 + 𝒢        z)^5 := by
  have h0 := sum_pow_primeFactors_le 6 ⌊z⌋₊ (by norm_num)
  norm_num at h0
  have h1 : (1:ℝ) ≤ ((⌊z⌋₊ : ℕ) : ℝ) := by
    have : (1:ℕ) ≤ ⌊z⌋₊ := 𝓑            (by exact_mod_cast hz)
    exact_mod_cast this
  have h2 : ((⌊z⌋₊ : ℕ) : ℝ) ≤ z := 𝓭            (by linarith)
  have h3 : 𝒢        ((⌊z⌋₊ : ℕ) : ℝ) ≤ 𝒢        z := 𝓈               (by linarith) h2
  have h4 : (0:ℝ) ≤ 1 + 𝒢        ((⌊z⌋₊ : ℕ) : ℝ) := by
    have := 𝓶               h1
    linarith
  refine h0.trans ?_
  exact mul_le_mul h2 (pow_le_pow_left₀ h4 (by linarith) 5) (pow_nonneg h4 5) (by linarith)

/- ## The totient-ratio sum over even gaps -/

lemma pc_totient_sum (N : ℕ) :
    ∑ h ∈ (𝒜          1 N).filter (fun h => 2 ∣ h),
        (((2*h : ℕ) : ℝ) / (𝒰           (2*h) : ℝ))^2 ≤ 400 * N := by
  have h1 : ∑ h ∈ (𝒜          1 N).filter (fun h => 2 ∣ h),
        (((2*h : ℕ) : ℝ) / (𝒰           (2*h) : ℝ))^2
      ≤ ∑ h' ∈ 𝒜          1 (2*N), ((h' : ℝ) / (𝒰           h' : ℝ))^2 := by
    apply cs_sum_le_sum_inj (fun h => 2*h)
    · intro a ha
      rw [𝒞                , 𝒦             ] at ha
      rw [𝒦             ]
      omega
    · intro a _ b _ hab
      simp only at hab
      omega
    · intro a _
      exact le_rfl
    · intro b _
      positivity
  have h2 := sum_totient_ratio_sq_le (2*N)
  have h3 : (200:ℝ) * ((2*N : ℕ) : ℝ) = 400 * N := by push_cast; ring
  linarith

/- ## Junk-term absorption: `4√t(1+log t)⁵ ≤ t/(log t)²` for large `t` -/

lemma pc_sqrt_lower (t : ℝ) (ht : 1 ≤ t) (hL : (2:ℝ)^40 ≤ 𝒢        t) :
    4 * (1 + 𝒢        t)^5 * (𝒢        t)^2 ≤ 𝒥         t := by
  set L := 𝒢        t with hLdef
  have hL1 : (1:ℝ) ≤ L := le_trans (by norm_num) hL
  have hL0 : (0:ℝ) < L := by linarith
  have ht0 : (0:ℝ) < t := by linarith
  have hspos : 0 < 𝒥         t := 𝓿.mpr             ht0
  -- `√t = exp (L/2) ≥ (L/16)⁸`
  have hlogs : 𝒢        (𝒥         t) = L / 2 := by
    rw [𝓳             ht0.le]
  have hs_eq : 𝒥         t = 𝒻        (L / 2) := by
    rw [← hlogs, 𝖚            hspos]
  have hexp8 : 𝒻        (L/16) ^ 8 = 𝒻        (L / 2) := by
    rw [← 𝖙               ]
    congr 1
    push_cast
    ring
  have he3 : L/16 ≤ 𝒻        (L/16) := by
    linarith [𝓨                   (L/16)]
  have hexp_low : (L/16)^8 ≤ 𝒻        (L / 2) := by
    calc (L/16)^8 ≤ 𝒻        (L/16) ^ 8 := pow_le_pow_left₀ (by positivity) he3 8
      _ = 𝒻        (L / 2) := hexp8
  have hmid : 128 * L^7 ≤ (L/16)^8 := by
    have hpow : (L/16)^8 = L^8 / 16^8 := by
      rw [div_pow]
    rw [hpow, le_div_iff₀ (by positivity : (0:ℝ) < 16^8)]
    have hLbig : (128:ℝ) * 16^8 ≤ L := by
      norm_num at hL ⊢
      linarith
    calc 128 * L^7 * 16^8 = (128 * 16^8) * L^7 := by ring
      _ ≤ L * L^7 := mul_le_mul_of_nonneg_right hLbig (by positivity)
      _ = L^8 := by ring
  calc 4 * (1 + L)^5 * L^2
      ≤ 4 * (2*L)^5 * L^2 := by
        have h5 : (1 + L)^5 ≤ (2*L)^5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h5 (by norm_num : (0:ℝ) ≤ 4))
          (by positivity : (0:ℝ) ≤ L^2)
        linarith
    _ = 128 * L^7 := by ring
    _ ≤ (L/16)^8 := hmid
    _ ≤ 𝒻        (L / 2) := hexp_low
    _ = 𝒥         t := hs_eq.symm

lemma pc_junk_le (t : ℝ) (ht : 1 ≤ t) (hL : (2:ℝ)^40 ≤ 𝒢        t) :
    4 * 𝒥         t * (1 + 𝒢        t)^5 ≤ t / (𝒢        t)^2 := by
  set L := 𝒢        t with hLdef
  have hL0 : (0:ℝ) < L := lt_of_lt_of_le (by norm_num) hL
  have key := pc_sqrt_lower t ht hL
  have hs : 𝒥         t * 𝒥         t = t := 𝔁                  (by linarith)
  rw [le_div_iff₀ (by positivity : (0:ℝ) < L^2)]
  calc 4 * 𝒥         t * (1 + L)^5 * L^2
      = 𝒥         t * (4 * (1 + L)^5 * L^2) := by ring
    _ ≤ 𝒥         t * 𝒥         t :=
        mul_le_mul_of_nonneg_left key (𝓠                t)
    _ = t := hs

/- ## The main theorem -/

theorem prime_pairs_bound :
    ∃ C_B : ℝ, 1 ≤ C_B ∧ ∃ T_B : ℝ, 3 ≤ T_B ∧ ∀ t : ℝ, T_B ≤ t → ∀ N : ℕ, 2 ≤ N →
      (N:ℝ) ≤ (𝒢        t)^2 →
      (((𝒜          1 ⌊9*t⌋₊ ×ˢ 𝒜          1 ⌊9*t⌋₊).filter
          (fun pq => Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ pq.1 < pq.2 ∧ pq.2 - pq.1 ≤ N)).card : ℝ)
        ≤ C_B * N * t / (𝒢        t)^2 := by
  obtain ⟨c₀, hc₀, w₀, hlower⟩ := coprime_squarefree_sum_lower
  have hCB1 : (1:ℝ) ≤ 90000 / c₀ + 1 := by
    have : (0:ℝ) ≤ 90000 / c₀ := by positivity
    linarith
  have hTB3 : (3:ℝ) ≤ max (𝒻        ((2:ℝ)^40)) (((w₀:ℝ)+1)^4) := by
    have h1 : (3:ℝ) ≤ 𝒻        ((2:ℝ)^40) := by
      have h2 := 𝓨                   ((2:ℝ)^40)
      have h3 : (3:ℝ) ≤ (2:ℝ)^40 + 1 := by norm_num
      linarith
    exact le_trans h1 (le_max_left _ _)
  refine ⟨90000 / c₀ + 1, hCB1, max (𝒻        ((2:ℝ)^40)) (((w₀:ℝ)+1)^4), hTB3, ?_⟩
  intro t ht N hN2 hNlog
  -- basic facts about `t`
  have htexp : 𝒻        ((2:ℝ)^40) ≤ t := le_trans (le_max_left _ _) ht
  have htw : ((w₀:ℝ)+1)^4 ≤ t := le_trans (le_max_right _ _) ht
  have hL : (2:ℝ)^40 ≤ 𝒢        t := by
    have h1 := 𝓈               (𝔞            _) htexp
    rwa [𝖔           ] at h1
  set L := 𝒢        t with hLdef
  have hL0 : (0:ℝ) < L := lt_of_lt_of_le (by norm_num) hL
  have hL250 : (250:ℝ) ≤ L := le_trans (by norm_num) hL
  have ht16 : (16:ℝ) ≤ t := by
    have h1 := 𝓨                   ((2:ℝ)^40)
    have h2 : (16:ℝ) ≤ (2:ℝ)^40 + 1 := by norm_num
    linarith
  have ht1 : (1:ℝ) ≤ t := by linarith
  have ht0 : (0:ℝ) < t := by linarith
  -- the sieve level `z = √t`
  set z := 𝒥         t with hzdef
  have hz : (1:ℝ) ≤ z := by
    rw [hzdef]
    refine (𝓎            (by norm_num) (by linarith)).mpr ?_
    norm_num
    linarith
  have hz4 : (4:ℝ) ≤ z := by
    rw [hzdef]
    refine (𝓎            (by norm_num) (by linarith)).mpr ?_
    norm_num
    linarith
  have hlogz : 𝒢        z = L / 2 := by
    rw [hzdef, 𝓳             ht0.le]
  -- the total mass `M = ⌊9t⌋₊`
  set M := ⌊9*t⌋₊ with hMdef
  have hM1 : 1 ≤ M := 𝓑            (by push_cast; linarith)
  have hM9t : (M:ℝ) ≤ 9*t := 𝓭            (by linarith)
  -- the fourth-root scale `w = ⌊√z⌋₊`
  have hu2 : (2:ℝ) ≤ 𝒥         z := by
    refine (𝓎            (by norm_num) (by linarith)).mpr ?_
    norm_num
    linarith
  have hfloorw : 𝒥         z / 2 ≤ ((⌊𝒥         z⌋₊ : ℕ) : ℝ) := by
    have h1 := Nat.lt_floor_add_one (𝒥         z)
    linarith
  have hw₀w : w₀ ≤ ⌊𝒥         z⌋₊ := by
    apply 𝓑           
    have hx4 : (((w₀:ℝ)+1)^2)^2 ≤ t := by
      calc (((w₀:ℝ)+1)^2)^2 = ((w₀:ℝ)+1)^4 := by ring
        _ ≤ t := htw
    have hx2 : ((w₀:ℝ)+1)^2 ≤ z := by
      rw [hzdef]
      exact (𝓎            (by positivity) (by linarith)).mpr hx4
    have hx1 : (w₀:ℝ)+1 ≤ 𝒥         z :=
      (𝓎            (by positivity) (by linarith)).mpr hx2
    linarith
  have hw1R : (1:ℝ) ≤ ((⌊𝒥         z⌋₊ : ℕ) : ℝ) := by linarith
  have hlogw : L/5 ≤ 𝒢        ((⌊𝒥         z⌋₊ : ℕ) : ℝ) := by
    have hlogu : 𝒢        (𝒥         z) = L/4 := by
      rw [𝓳             (by linarith : (0:ℝ) ≤ z), hlogz]
      ring
    have h1 : 𝒢        (𝒥         z / 2) ≤ 𝒢        ((⌊𝒥         z⌋₊ : ℕ) : ℝ) :=
      𝓈               (by linarith) hfloorw
    have h2 : 𝒢        (𝒥         z / 2) = L/4 - 𝒢        2 := by
      rw [𝖕            (ne_of_gt (by linarith : (0:ℝ) < 𝒥         z)) (by norm_num), hlogu]
    have h3 : 𝒢        2 < 1 := by linarith [𝓯                 ]
    linarith
  -- the per-`h` bound for even gaps
  have hkey : ∀ h ∈ (𝒜          1 N).filter (fun h => 2 ∣ h),
      (((𝒜          1 M).filter (fun n => Nat.Prime n ∧ Nat.Prime (n + h))).card : ℝ)
        ≤ 225 * t / (c₀ * L^2) * (((2*h : ℕ) : ℝ) / (𝒰           (2*h) : ℝ))^2
          + (z * (1 + L)^5 + (z + 1)) := by
    intro h hh
    rw [𝒞                , 𝒦             ] at hh
    obtain ⟨⟨hh1, hhN⟩, heven⟩ := hh
    have hh0 : 0 < h := hh1
    have hbound := pairSieve_pairs_le M h z hz heven hh0 hM1
    have hSpos := pairSieve_boundingSum_pos M h z hz
    have hge := pairSieve_boundingSum_ge M h z hz heven hh0
    -- lower bound on the Selberg bounding sum
    have hm1 : 1 ≤ 2*h := by omega
    have hmw : ((2*h : ℕ) : ℝ) ≤ (𝒢        ((⌊𝒥         z⌋₊ : ℕ) : ℝ))^3 := by
      have h1 : ((2*h : ℕ) : ℝ) ≤ 2*(N:ℝ) := by
        push_cast
        have : (h:ℝ) ≤ (N:ℝ) := by exact_mod_cast hhN
        linarith
      have h2 : 2*(N:ℝ) ≤ 2*L^2 := by linarith
      have h3 : 2*L^2 ≤ (L/5)^3 := by
        have h4 := mul_le_mul_of_nonneg_right hL250 (sq_nonneg L)
        nlinarith [h4]
      have h5 : (L/5)^3 ≤ (𝒢        ((⌊𝒥         z⌋₊ : ℕ) : ℝ))^3 :=
        pow_le_pow_left₀ (by linarith) hlogw 3
      linarith
    have hlow := hlower ⌊𝒥         z⌋₊ hw₀w (2*h) hm1 hmw
    have hφpos : (0:ℝ) < (𝒰           (2*h) : ℝ) := by
      exact_mod_cast 𝓷.mpr               (by omega : 0 < 2*h)
    have hmpos : (0:ℝ) < ((2*h : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < 2*h)
    have hlow2 : c₀ * ((𝒰           (2*h) : ℝ) / ((2*h : ℕ) : ℝ))^2 * (L/5)^2
        ≤ (pairSieve M h z hz).selbergBoundingSum := by
      have hsq : (L/5)^2 ≤ (𝒢        ((⌊𝒥         z⌋₊ : ℕ) : ℝ))^2 :=
        pow_le_pow_left₀ (by linarith) hlogw 2
      calc c₀ * ((𝒰           (2*h) : ℝ) / ((2*h : ℕ) : ℝ))^2 * (L/5)^2
          ≤ c₀ * ((𝒰           (2*h) : ℝ) / ((2*h : ℕ) : ℝ))^2
              * (𝒢        ((⌊𝒥         z⌋₊ : ℕ) : ℝ))^2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ ≤ ∑ ℓ ∈ (𝒜          1 ⌊𝒥         z⌋₊).filter
              (fun ℓ => Squarefree ℓ ∧ ℓ.Coprime (2*h)),
              (2:ℝ)^(ℓ.primeFactors.card) / ℓ := hlow
        _ ≤ _ := hge
    -- `M / S ≤ 225·t·(2h/φ(2h))²/(c₀ L²)`
    have hX0 : (0:ℝ) ≤ 225 * t / (c₀ * L^2)
        * (((2*h : ℕ) : ℝ) / (𝒰           (2*h) : ℝ))^2 := by positivity
    have hXlow : (225 * t / (c₀ * L^2) * (((2*h : ℕ) : ℝ) / (𝒰           (2*h) : ℝ))^2)
          * (c₀ * ((𝒰           (2*h) : ℝ) / ((2*h : ℕ) : ℝ))^2 * (L/5)^2) = 9 * t := by
      field_simp
      ring
    have hMX : (M:ℝ) / (pairSieve M h z hz).selbergBoundingSum
        ≤ 225 * t / (c₀ * L^2) * (((2*h : ℕ) : ℝ) / (𝒰           (2*h) : ℝ))^2 := by
      rw [div_le_iff₀ hSpos]
      calc (M:ℝ) ≤ 9 * t := hM9t
        _ = _ := hXlow.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hlow2 hX0
    -- the error term
    have herr : ∑ d ∈ 𝒜          1 ⌊z⌋₊, (6:ℝ)^(d.primeFactors.card) ≤ z * (1 + L)^5 := by
      have h1 := pc_err_sum z hz
      have h2 : (0:ℝ) ≤ 1 + 𝒢        z := by
        have := 𝓶               hz
        linarith
      calc ∑ d ∈ 𝒜          1 ⌊z⌋₊, (6:ℝ)^(d.primeFactors.card)
          ≤ z * (1 + 𝒢        z)^5 := h1
        _ ≤ z * (1 + L)^5 := by
            have h3 : (1 + 𝒢        z)^5 ≤ (1 + L)^5 :=
              pow_le_pow_left₀ h2 (by rw [hlogz]; linarith) 5
            exact mul_le_mul_of_nonneg_left h3 (by linarith)
    calc (((𝒜          1 M).filter (fun n => Nat.Prime n ∧ Nat.Prime (n + h))).card : ℝ)
        ≤ (M:ℝ) / (pairSieve M h z hz).selbergBoundingSum
          + ∑ d ∈ 𝒜          1 ⌊z⌋₊, (6:ℝ)^(d.primeFactors.card) + (z + 1) := hbound
      _ ≤ 225 * t / (c₀ * L^2) * (((2*h : ℕ) : ℝ) / (𝒰           (2*h) : ℝ))^2
          + (z * (1 + L)^5 + (z + 1)) := by linarith
  -- assemble: fiber the pair count over the gap
  have hfiberR : (((𝒜          1 M ×ˢ 𝒜          1 M).filter
        (fun pq => Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ pq.1 < pq.2 ∧ pq.2 - pq.1 ≤ N)).card : ℝ)
      ≤ ∑ h ∈ 𝒜          1 N, (((𝒜          1 M).filter
          (fun n => Nat.Prime n ∧ Nat.Prime (n + h))).card : ℝ) := by
    exact_mod_cast pc_pair_fiber M N
  have hsplit : ∑ h ∈ 𝒜          1 N, (((𝒜          1 M).filter
        (fun n => Nat.Prime n ∧ Nat.Prime (n + h))).card : ℝ)
      = ∑ h ∈ (𝒜          1 N).filter (fun h => 2 ∣ h), (((𝒜          1 M).filter
          (fun n => Nat.Prime n ∧ Nat.Prime (n + h))).card : ℝ)
        + ∑ h ∈ (𝒜          1 N).filter (fun h => ¬ 2 ∣ h), (((𝒜          1 M).filter
          (fun n => Nat.Prime n ∧ Nat.Prime (n + h))).card : ℝ) :=
    (𝓽                                    (𝒜          1 N) (fun h => 2 ∣ h) _).symm
  -- even gaps
  have hJ0 : (0:ℝ) ≤ z * (1 + L)^5 + (z + 1) := by
    have := mul_nonneg (show (0:ℝ) ≤ z by linarith)
      (pow_nonneg (show (0:ℝ) ≤ 1 + L by linarith) 5)
    linarith
  have heven_sum : ∑ h ∈ (𝒜          1 N).filter (fun h => 2 ∣ h),
        (((𝒜          1 M).filter (fun n => Nat.Prime n ∧ Nat.Prime (n + h))).card : ℝ)
      ≤ 225 * t / (c₀ * L^2) * (400 * N) + (N:ℝ) * (z * (1 + L)^5 + (z + 1)) := by
    calc ∑ h ∈ (𝒜          1 N).filter (fun h => 2 ∣ h),
          (((𝒜          1 M).filter (fun n => Nat.Prime n ∧ Nat.Prime (n + h))).card : ℝ)
        ≤ ∑ h ∈ (𝒜          1 N).filter (fun h => 2 ∣ h),
            (225 * t / (c₀ * L^2) * (((2*h : ℕ) : ℝ) / (𝒰           (2*h) : ℝ))^2
              + (z * (1 + L)^5 + (z + 1))) := 𝒪                 hkey
      _ = 225 * t / (c₀ * L^2) * (∑ h ∈ (𝒜          1 N).filter (fun h => 2 ∣ h),
            (((2*h : ℕ) : ℝ) / (𝒰           (2*h) : ℝ))^2)
          + (((𝒜          1 N).filter (fun h => 2 ∣ h)).card : ℝ)
            * (z * (1 + L)^5 + (z + 1)) := by
          rw [𝔘                     , 𝓪             , 𝒽               , nsmul_eq_mul]
      _ ≤ 225 * t / (c₀ * L^2) * (400 * N) + (N:ℝ) * (z * (1 + L)^5 + (z + 1)) := by
          have hE400 := pc_totient_sum N
          have hEcard : ((𝒜          1 N).filter (fun h => 2 ∣ h)).card ≤ N := by
            calc ((𝒜          1 N).filter (fun h => 2 ∣ h)).card
                ≤ (𝒜          1 N).card := 𝔜                     _ _
              _ = N := by rw [𝓮           ]; omega
          have hEcardR : (((𝒜          1 N).filter (fun h => 2 ∣ h)).card : ℝ) ≤ (N:ℝ) := by
            exact_mod_cast hEcard
          have t1 := mul_le_mul_of_nonneg_left hE400
            (show (0:ℝ) ≤ 225 * t / (c₀ * L^2) by positivity)
          have t2 := mul_le_mul_of_nonneg_right hEcardR hJ0
          linarith
  -- odd gaps
  have hodd_sum : ∑ h ∈ (𝒜          1 N).filter (fun h => ¬ 2 ∣ h),
        (((𝒜          1 M).filter (fun n => Nat.Prime n ∧ Nat.Prime (n + h))).card : ℝ)
      ≤ (N:ℝ) := by
    calc ∑ h ∈ (𝒜          1 N).filter (fun h => ¬ 2 ∣ h),
          (((𝒜          1 M).filter (fun n => Nat.Prime n ∧ Nat.Prime (n + h))).card : ℝ)
        ≤ ∑ _h ∈ (𝒜          1 N).filter (fun h => ¬ 2 ∣ h), (1:ℝ) := by
          apply 𝒪                
          intro h hh
          rw [𝒞                ] at hh
          exact_mod_cast pc_odd_card M h hh.2
      _ = (((𝒜          1 N).filter (fun h => ¬ 2 ∣ h)).card : ℝ) := by
          rw [𝒽               , nsmul_eq_mul, mul_one]
      _ ≤ (N:ℝ) := by
          have h1 : ((𝒜          1 N).filter (fun h => ¬ 2 ∣ h)).card ≤ N := by
            calc ((𝒜          1 N).filter (fun h => ¬ 2 ∣ h)).card
                ≤ (𝒜          1 N).card := 𝔜                     _ _
              _ = N := by rw [𝓮           ]; omega
          exact_mod_cast h1
  -- absorb the junk terms
  have hjunk := pc_junk_le t ht1 hL
  rw [← hzdef] at hjunk
  have hp1 : (1:ℝ) ≤ (1 + L)^5 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (by linarith : (1:ℝ) ≤ 1 + L) 5
    simpa using this
  have h1z : (1:ℝ) ≤ z * (1 + L)^5 := by
    have := mul_le_mul hz hp1 (by norm_num) (by linarith)
    linarith
  have hzz : z ≤ z * (1 + L)^5 :=
    le_mul_of_one_le_right (by linarith) hp1
  have hjunk2 : (N:ℝ) * (z * (1 + L)^5 + (z + 1)) + (N:ℝ) ≤ (N:ℝ) * (t / L^2) := by
    have hN0 : (0:ℝ) ≤ (N:ℝ) := 𝓧               N
    have hchain : z * (1 + L)^5 + (z + 1) + 1 ≤ 4 * (z * (1 + L)^5) := by linarith
    calc (N:ℝ) * (z * (1 + L)^5 + (z + 1)) + (N:ℝ)
        = (N:ℝ) * (z * (1 + L)^5 + (z + 1) + 1) := by ring
      _ ≤ (N:ℝ) * (4 * (z * (1 + L)^5)) := mul_le_mul_of_nonneg_left hchain hN0
      _ ≤ (N:ℝ) * (t / L^2) := by
          apply mul_le_mul_of_nonneg_left _ hN0
          linarith [hjunk]
  -- conclusion
  have hmain : 225 * t / (c₀ * L^2) * (400 * (N:ℝ)) = 90000/c₀ * ((N:ℝ) * (t / L^2)) := by
    field_simp
    ring
  have hfinal : 90000/c₀ * ((N:ℝ) * (t / L^2)) + (N:ℝ) * (t / L^2)
      = (90000 / c₀ + 1) * (N:ℝ) * t / L^2 := by
    ring
  calc (((𝒜          1 M ×ˢ 𝒜          1 M).filter
        (fun pq => Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ pq.1 < pq.2 ∧ pq.2 - pq.1 ≤ N)).card : ℝ)
      ≤ ∑ h ∈ 𝒜          1 N, (((𝒜          1 M).filter
          (fun n => Nat.Prime n ∧ Nat.Prime (n + h))).card : ℝ) := hfiberR
    _ ≤ 225 * t / (c₀ * L^2) * (400 * N) + (N:ℝ) * (z * (1 + L)^5 + (z + 1)) + (N:ℝ) := by
        rw [hsplit]
        linarith
    _ ≤ 90000/c₀ * ((N:ℝ) * (t / L^2)) + (N:ℝ) * (t / L^2) := by
        rw [← hmain]
        linarith
    _ = (90000 / c₀ + 1) * (N:ℝ) * t / L^2 := hfinal


end

end Erdos884

open Real Filter Finset

theorem close_prime_pairs
    (sieve : ∃ C : ℝ, 1 ≤ C ∧ ∃ T : ℝ, 3 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∀ D : ℕ, 2 ≤ D →
      (D : ℝ) ≤ (log t)^2 →
      (((Icc 1 ⌊9*t⌋₊ ×ˢ Icc 1 ⌊9*t⌋₊).filter
        (fun pq => Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ pq.1 < pq.2 ∧ pq.2 - pq.1 ≤ D)).card : ℝ)
        ≤ C * D * t / (log t)^2) :
    OMA.R_Erdos912_erdos_912_variants_selfridge_R1.H2 := by
  classical
  obtain ⟨C,hC,T,hT,sieve⟩ := sieve
  refine ⟨8*C, by linarith, ?_⟩
  have hg : Tendsto (fun n : ℕ => 𝒢        (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hg.eventually_ge_atTop 4, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (T^2),
    eventually_ge_atTop 2] with n hn hnT hn2
  let L := log (n : ℝ)
  let t := √((n : ℝ)*L)
  let D := ⌊L⌋₊
  let P := Nat.primesLE ⌊t⌋₊
  let Q := (P ×ˢ P).filter fun x => x.1 ≠ x.2 ∧ |(x.1 : ℝ)-x.2| < L
  let F := ((Icc 1 ⌊9*t⌋₊ ×ˢ Icc 1 ⌊9*t⌋₊).filter
        (fun pq => Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ pq.1 < pq.2 ∧ pq.2 - pq.1 ≤ D))
  have hL : 4 ≤ L := hn
  have hLpos : 0 < L := by linarith
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0<n by omega)
  have htpos : 0 < t := 𝓿.mpr             (mul_pos hnpos hLpos)
  have ht2 : t^2 = (n : ℝ)*L := 𝔃            (by positivity)
  have htT : T ≤ t := by nlinarith only [ht2,hnT, mul_le_mul_of_nonneg_left (show 1 ≤ L by linarith) hnpos.le, htpos, hT]
  have hlog : L/2 ≤ log t := by
    dsimp [t]
    rw [𝓳             (by positivity), 𝔄            hnpos.ne' hLpos.ne']
    have := 𝓶               (by linarith : 1 ≤ L)
    dsimp [L] at *
    linarith
  have hD : (D : ℝ) ≤ L := 𝓭            hLpos.le
  have hD2 : 2 ≤ D := 𝓑            (by norm_num; linarith)
  have hsquare : L^2 ≤ 4*(log t)^2 := by nlinarith [sq_nonneg (log t - L/2), mul_nonneg (sub_nonneg.mpr hlog) hLpos.le]
  have hDlog : (D : ℝ) ≤ (log t)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hL) hLpos.le]
  have hF : (F.card : ℝ) ≤ C*D*t/(log t)^2 := sieve t htT D hD2 hDlog
  have hpoint {p : ℕ} (hp : p ∈ P) : p.Prime ∧ p ∈ Icc 1 ⌊9*t⌋₊ := by
    have h := Nat.mem_primesLE.mp hp
    exact ⟨h.2, mem_Icc.mpr ⟨h.2.one_lt.le, h.1.trans (𝕐              (by linarith))⟩⟩
  have gain {a b : ℕ} (ha : a ∈ P) (hb : b ∈ P) (hab : a < b) (hd : |(a : ℝ)-b| < L) :
      (a,b) ∈ F := by
    have ha' := hpoint ha
    have hb' := hpoint hb
    have hle : (a : ℝ) ≤ b := by exact_mod_cast hab.le
    rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hd
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha'.2,hb'.2⟩,ha'.1,hb'.1,hab,
      𝓑            (by rw [𝕗            hab.le]; linarith)⟩
  have sub : Q ⊆ F ∪ F.image Prod.swap := by
    rintro ⟨a,b⟩ h
    obtain ⟨prod,hne,hd⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp prod
    rcases lt_or_gt_of_ne hne with h|h
    · exact mem_union_left _ (gain ha hb h hd)
    · exact mem_union_right _ (mem_image.mpr ⟨(b,a), gain hb ha h (by rwa [abs_sub_comm]), rfl⟩)
  have hq : Q.card ≤ 2*F.card := by
    have := card_le_card sub
    have := card_union_le F (F.image Prod.swap)
    have := card_image_le (f := Prod.swap) (s := F)
    omega
  have hlogpos : 0 < log t := by linarith
  have hby : C*D*t/(log t)^2 ≤ 4*C*(t/L) := by
    apply (div_le_iff₀ (by positivity : 0 < (log t)^2)).mpr
    rw [show 4*C*(t/L)*(log t)^2 = C*t * (4*(log t)^2/L) by ring]
    have hratio : L ≤ 4*(log t)^2/L := (le_div_iff₀ hLpos).mpr (by nlinarith only [hsquare])
    calc C*D*t = C*t*D := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (hD.trans hratio) (by positivity)
  have hroot : t/L = √((n : ℝ)/L) := by
    rw [𝖑             hnpos.le, show t = √(n : ℝ) * √L from 𝕎             hnpos.le L]
    field_simp [hLpos.ne', (𝓿.mpr             hLpos).ne']
    nlinarith [𝔃            hLpos.le]
  change (Q.card : ℝ) ≤ 8*C*√((n : ℝ)/L)
  rw [← hroot]
  have hqr : (Q.card : ℝ) ≤ 2*F.card := by exact_mod_cast hq
  linarith


theorem OMA.solution : OMA.R_Erdos912_erdos_912_variants_selfridge_R1.H2 :=
  close_prime_pairs Erdos884.prime_pairs_bound
