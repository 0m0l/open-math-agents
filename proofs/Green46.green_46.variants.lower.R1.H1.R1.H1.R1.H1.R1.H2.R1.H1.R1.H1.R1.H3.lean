import OMAReductions.R_Green46_green_46_variants_lower_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib
open ArithmeticFunction renaming vonMangoldt → 𝒞,vonMangoldt_nonneg → 𝒨,vonMangoldt_sum → 𝓓,vonMangoldt_ne_zero_iff → 𝓔
open Complex renaming ofReal_sum → 𝒿,norm_real → 𝓋,ofReal_zero → 𝓡,ofReal_sub → 𝓢,ofReal_natCast → 𝓣,ofReal_mul → 𝓥,norm_of_nonneg → 𝓦
open Finset renaming sum → 𝒜,Icc → 𝒝,mem_sigma → 𝒢,univ → 𝒤,sum_le_sum → 𝒥,sum_le_sum_of_subset_of_nonneg → 𝒦,sum_congr → 𝒧,mem_Icc → 𝒩,sum_nonneg → 𝒬,mem_filter → 𝒭,mem_erase → 𝒯,sigma → 𝒰,sum_const → 𝒸,sum_sub_distrib → 𝒻,sum_add_distrib → 𝒼,mem_univ → 𝒽,mem_product → 𝓀,sum_filter → 𝓁,filter_subset → 𝓇,sum_product → 𝓉,sum_mul_sum → 𝓊,sum_sigma → 𝓍,sum_image → 𝓎,sum_div → 𝓑,mul_sum → 𝓒,sum_sigma' → 𝓧,sum_filter_ne_zero → 𝓨,sum_erase_add → 𝓩,sum_comm → 𝓪,sum_bij → 𝓫,mem_range → 𝓬,mem_image → 𝓭,le_sup' → 𝓮,image_subset_iff → 𝓯,card_univ → 𝓰,card_erase_add_one → 𝓱
open Nat renaming Coprime → 𝒡,dvd_of_mem_divisors → 𝒣,divisors → 𝒪,cast_pos → 𝒱,lt_of_lt_of_le → 𝒲,totient_pos → 𝒳,cast_nonneg → 𝒴,zero_lt_one → 𝒵,mul_div_cancel' → 𝒶,floor → 𝒷,cast_le → 𝒾,le_of_dvd → 𝓄,pos_of_mem_divisors → 𝓆,cast_mul → 𝓈,mem_primeFactors → 𝓌,pos_of_ne_zero → 𝓏,lt_succ_of_le → 𝓐,mem_divisors → 𝓗,succ_le_iff → 𝓘,ne_of_gt → 𝓚,cast_pow → 𝓛,div_pos → 𝓜,Prime → 𝓠
open Real renaming log → 𝒠,log_natCast_nonneg → 𝒺,log_nonneg → 𝓂,log_le_log → 𝓃,log_pos → 𝓅,log_pow → 𝓙,norm_of_nonneg → 𝓳,norm_eq_abs → 𝓴
open ZMod renaming isUnit_iff_coprime → 𝒹,inv_coe_unit → 𝓲

noncomputable section
open Finset
open scoped BigOperators
open scoped Classical

-- Step Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3: hypothesis H3 of reduction Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H1.R1
-- Credit: @carterleffen (coprime-filtered adapter). Character orthogonality, induction to primitive
-- conductors, and divisor-totient bounds adapted from Jonas Whidden (kimihiro64),
-- Bombieri-Vinogradov in Lean, commit 7a1748306e026825ed6a5555516cc2f28989b2ac (Apache-2.0),
-- via proofs/ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov.R1.H1.R1.H1.lean.

/-!
# Coprime-filtered character reduction to primitive conductors

Proves `OMA.R_Green46_green_46_variants_lower_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3`:
for all `x > 2` and all moduli cutoffs `Q` and exceptional moduli `B`, the maximal von Mangoldt
arithmetic progression discrepancy `M q` summed over `q ∈ [1, Q]` with `Nat.Coprime q B` is
bounded by `(1 + log Q)^2` times the primitive nonprincipal conductor mean summed only over
conductors `d ∈ [1, Q]` with `Nat.Coprime d B`, plus `Q * log Q * log x / log 2`.

Since every divisor `d ∣ q` of a modulus coprime to `B` is itself coprime to `B`, applying the
unconditional divisor-totient bound to the indicator-weighted primitive sum preserves coprimality
to `B`.
-/



namespace BombieriVinogradov.LargeSieve


def primitiveCharacters (q : Nat) : Finset (DirichletCharacter Complex q) := by
  classical
  exact 𝒤.filter DirichletCharacter.IsPrimitive


end BombieriVinogradov.LargeSieve



namespace BombieriVinogradov.VaughanMeanValue

open BombieriVinogradov.LargeSieve


def psiCharacterSum (y q : Nat) (chi : DirichletCharacter Complex q) : Complex :=
  ∑ n ∈ Icc 1 y,
    (𝒞 n : Complex) * chi (n : ZMod q)


def maximalPsiNorm (x : Real) {q : Nat}
    (chi : DirichletCharacter Complex q) : Real :=
  (range (⌊x⌋₊ + 1)).sup' (by simp) fun y => ‖psiCharacterSum y q chi‖


end BombieriVinogradov.VaughanMeanValue


namespace BombieriVinogradov.WeightedBombieriVinogradov


noncomputable def nonprincipalPrimitiveMaximalSum (X : Real) (q : Nat) : Real := 𝒜 ((LargeSieve.primitiveCharacters q).erase 1)
    (fun chi => VaughanMeanValue.maximalPsiNorm X chi)


noncomputable def primitiveConductorMean (X : Real) (Q : Nat) : Real := 𝒜 (𝒝 1 Q)
    (fun d => nonprincipalPrimitiveMaximalSum X d / (d.totient : Real))




noncomputable def psiGlobal (x : Nat) : Real := 𝒜 (𝒝 1 x) 𝒞


noncomputable def psiProgression (x N : Nat) (a : ZMod N) : Real := 𝒜 (𝒝 1 x)
    (fun n => if a = (n : ZMod N) then 𝒞 n else 0)




noncomputable def maximalWeightedDiscrepancy (X : Real) (q : Nat) : Real :=
  iSup (fun a : Units (ZMod q) => iSup (fun y : Fin (𝒷 X + 1) =>
    abs (psiProgression y.val q (a : ZMod q) - psiGlobal y.val / (q.totient : Real))))


noncomputable def averageWeightedDiscrepancy (X : Real) (Q : Nat) : Real := 𝒜 (𝒝 1 Q) (maximalWeightedDiscrepancy X)

end BombieriVinogradov.WeightedBombieriVinogradov

namespace BombieriVinogradov.VaughanMeanValue

theorem norm_psiCharacterSum_le_maximalPsiNorm {X : Real} {y q : Nat}
    (chi : _root_.DirichletCharacter Complex q) (hy : y <= 𝒷 X) :
    norm (psiCharacterSum y q chi) <= maximalPsiNorm X chi := by
  unfold maximalPsiNorm
  exact 𝓮 (fun n => norm (psiCharacterSum n q chi))
    (𝓬.mpr (𝓐 hy))

theorem maximalPsiNorm_nonneg (X : Real) {q : Nat}
    (chi : _root_.DirichletCharacter Complex q) : 0 <= maximalPsiNorm X chi :=
  (norm_nonneg (psiCharacterSum 0 q chi)).trans
    (norm_psiCharacterSum_le_maximalPsiNorm chi (Nat.zero_le _))

end BombieriVinogradov.VaughanMeanValue

namespace BombieriVinogradov.WeightedBombieriVinogradov


theorem nonprincipalPrimitiveMaximalSum_nonneg (X : Real) (q : Nat) :
    0 <= nonprincipalPrimitiveMaximalSum X q := by
  unfold nonprincipalPrimitiveMaximalSum
  exact 𝒬 (fun chi _ => VaughanMeanValue.maximalPsiNorm_nonneg X chi)


end BombieriVinogradov.WeightedBombieriVinogradov

namespace BombieriVinogradov

theorem divisorSigma_pair_inj (Q : Nat) :
    Set.InjOn (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2))
      (𝒰 (𝒝 1 Q) 𝒪 : Set (Sigma (fun _ : Nat => Nat))) := by
  intro p hp q hq h
  have hDivisor : p.2 = q.2 := congrArg Prod.fst h
  have hQuotient : p.1 / p.2 = q.1 / q.2 := congrArg Prod.snd h
  have hpDvd := 𝒣 (𝒢.mp hp).2
  have hqDvd := 𝒣 (𝒢.mp hq).2
  have hLevel : p.1 = q.1 := by
    calc
      p.1 = p.2 * (p.1 / p.2) := (𝒶 hpDvd).symm
      _ = q.2 * (q.1 / q.2) := by rw [hQuotient, hDivisor]
      _ = q.1 := 𝒶 hqDvd
  exact Sigma.ext hLevel (heq_of_eq hDivisor)

theorem divisorSigma_pair_mem_product {Q : Nat} (p : Sigma (fun _ : Nat => Nat))
    (hp : (𝒰 (𝒝 1 Q) 𝒪 :
      Set (Sigma (fun _ : Nat => Nat))) p) :
    ((𝒝 1 Q).product (𝒝 1 Q) : Set (Prod Nat Nat))
      (Prod.mk p.2 (p.1 / p.2)) := by
  have hData := 𝒢.mp hp
  have hRange := 𝒩.mp hData.1
  have hLevelPos := 𝒲 𝒵 hRange.1
  have hDvd := 𝒣 hData.2
  have hDivisorPos := 𝓆 hData.2
  have hDivisorLe := 𝓄 hLevelPos hDvd
  exact 𝓀.mpr (And.intro
    (𝒩.mpr (And.intro (𝓘.mpr hDivisorPos)
      (hDivisorLe.trans hRange.2)))
    (𝒩.mpr (And.intro
      (𝓘.mpr (𝓜 hDivisorLe hDivisorPos))
      ((Nat.div_le_self p.1 p.2).trans hRange.2))))



theorem sum_divisors_le_sum_product (Q : Nat) (h g : Nat -> Nat -> Real)
    (hBound : forall n d : Nat, (𝒝 1 Q : Set Nat) n ->
      (n.divisors : Set Nat) d -> h n d <= g d (n / d))
    (hNonneg : forall a b : Nat, (𝒝 1 Q : Set Nat) a ->
      (𝒝 1 Q : Set Nat) b -> 0 <= g a b) :
    𝒜 (𝒝 1 Q) (fun n => 𝒜 n.divisors (h n)) <= 𝒜 (𝒝 1 Q) (fun a => 𝒜 (𝒝 1 Q) (g a)) := by
  calc
    𝒜 (𝒝 1 Q) (fun n => 𝒜 n.divisors (h n)) = 𝒜 (𝒰 (𝒝 1 Q) 𝒪)
          (fun p : Sigma (fun _ : Nat => Nat) => h p.1 p.2) :=
      (𝓍 (𝒝 1 Q) 𝒪
        (fun p : Sigma (fun _ : Nat => Nat) => h p.1 p.2)).symm
    _ <= 𝒜 (𝒰 (𝒝 1 Q) 𝒪)
        (fun p : Sigma (fun _ : Nat => Nat) => g p.2 (p.1 / p.2)) := 𝒥 (fun p hp =>
        hBound p.1 p.2 (𝒢.mp hp).1 (𝒢.mp hp).2)
    _ = 𝒜 ((𝒰 (𝒝 1 Q) 𝒪).image
        (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2)))
        (fun z => g z.1 z.2) :=
      (𝓎 (f := fun z : Prod Nat Nat => g z.1 z.2) (divisorSigma_pair_inj Q)).symm
    _ <= 𝒜 ((𝒝 1 Q).product (𝒝 1 Q))
        (fun z => g z.1 z.2) := 𝒦
        (𝓯.mpr (fun p hp => divisorSigma_pair_mem_product p hp))
        (fun z hz _ => hNonneg z.1 z.2 (𝓀.mp hz).1
          (𝓀.mp hz).2)
    _ = 𝒜 (𝒝 1 Q) (fun a => 𝒜 (𝒝 1 Q) (g a)) := 𝓉 (𝒝 1 Q) (𝒝 1 Q) (fun z : Prod Nat Nat => g z.1 z.2)



theorem one_div_nat_eq_divisor_reciprocal_product {n d : Nat} (hd : Dvd.dvd d n) :
    1 / (n : Real) = 1 / (d : Real) * (1 / ((n / d : Nat) : Real)) := by
  rw [one_div_mul_one_div, <- 𝓈, 𝒶 hd]



theorem sum_divisor_card_div_le_sum_one_div_sq (Q : Nat) :
    𝒜 (𝒝 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) <=
      (𝒜 (𝒝 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 := by
  have hExpand :
      𝒜 (𝒝 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) = 𝒜 (𝒰 (𝒝 1 Q) 𝒪)
          (fun p : Sigma (fun _ : Nat => Nat) => 1 / (p.1 : Real)) := by
    rw [𝓍 (𝒝 1 Q) 𝒪
      (fun p : Sigma (fun _ : Nat => Nat) => 1 / (p.1 : Real))]
    apply 𝒧 rfl
    intro n _hn
    change (n.divisors.card : Real) / (n : Real) = 𝒜 n.divisors (fun _ => 1 / (n : Real))
    rw [𝒸, nsmul_eq_mul]
    ring
  have hSubset : forall z : Prod Nat Nat,
      ((𝒰 (𝒝 1 Q) 𝒪).image
        (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2)) :
          Set (Prod Nat Nat)) z ->
      ((𝒝 1 Q).product (𝒝 1 Q) : Set (Prod Nat Nat)) z := by
    intro z hz
    have hData := 𝓭.mp hz
    rw [<- hData.choose_spec.2]
    exact divisorSigma_pair_mem_product hData.choose hData.choose_spec.1
  calc
    𝒜 (𝒝 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) = 𝒜 (𝒰 (𝒝 1 Q) 𝒪)
          (fun p : Sigma (fun _ : Nat => Nat) => 1 / (p.1 : Real)) := hExpand
    _ = 𝒜 ((𝒰 (𝒝 1 Q) 𝒪).image
          (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2)))
        (fun z => 1 / (z.1 : Real) * (1 / (z.2 : Real))) := by
      rw [𝓎 (divisorSigma_pair_inj Q)]
      apply 𝒧 rfl
      intro p hp
      exact one_div_nat_eq_divisor_reciprocal_product
        (𝒣 (𝒢.mp hp).2)
    _ <= 𝒜 ((𝒝 1 Q).product (𝒝 1 Q))
        (fun z => 1 / (z.1 : Real) * (1 / (z.2 : Real))) := 𝒦 hSubset (fun z _ _ =>
        mul_nonneg (one_div_nonneg.mpr (𝒴 z.1))
          (one_div_nonneg.mpr (𝒴 z.2)))
    _ = 𝒜 (𝒝 1 Q) (fun a => 𝒜 (𝒝 1 Q)
        (fun b => 1 / (a : Real) * (1 / (b : Real)))) := 𝓉 (𝒝 1 Q) (𝒝 1 Q)
        (fun z : Prod Nat Nat => 1 / (z.1 : Real) * (1 / (z.2 : Real)))
    _ = (𝒜 (𝒝 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 := by
      rw [<- 𝓊]
      ring

end BombieriVinogradov

namespace BombieriVinogradov.RealAnalysis

theorem sum_one_div_Icc_le_one_add_log (Q : Nat) :
    𝒜 (𝒝 1 Q) (fun n : Nat => 1 / (n : Real)) <=
      1 + 𝒠 (Q : Real) := by
  calc
    𝒜 (𝒝 1 Q) (fun n : Nat => 1 / (n : Real)) = (harmonic Q : Real) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
    _ <= 1 + 𝒠 (Q : Real) := harmonic_le_one_add_log Q

end BombieriVinogradov.RealAnalysis

namespace BombieriVinogradov

theorem le_totient_mul_card_divisors {n : Nat} (hn : 0 < n) :
    n <= n.totient * n.divisors.card := by
  calc
    n = 𝒜 n.divisors Nat.totient := (Nat.sum_totient n).symm
    _ <= 𝒜 n.divisors (fun _ => n.totient) := 𝒥 (fun d hd => 𝓄 (𝒳.mpr hn)
        (Nat.totient_dvd_of_dvd (𝒣 hd)))
    _ = n.totient * n.divisors.card := by
      rw [𝒸, Nat.nsmul_eq_mul, Nat.mul_comm]



theorem one_div_totient_le_divisor_card_div {n : Nat} (hn : 0 < n) :
    1 / (n.totient : Real) <= (n.divisors.card : Real) / (n : Real) := by
  have hnReal : (0 : Real) < (n : Real) := 𝒱.mpr hn
  have hPhi : (0 : Real) < (n.totient : Real) :=
    𝒱.mpr (𝒳.mpr hn)
  have hCast : (n : Real) <= ((n.totient * n.divisors.card : Nat) : Real) :=
    𝒾.mpr (le_totient_mul_card_divisors hn)
  rw [𝓈] at hCast
  have hFirst := div_le_div_of_nonneg_right hCast hPhi.le
  have hCancel :
      ((n.totient : Real) * (n.divisors.card : Real)) / (n.totient : Real) =
        (n.divisors.card : Real) := by field_simp
  rw [hCancel] at hFirst
  have hSecond := div_le_div_of_nonneg_right hFirst hnReal.le
  have hNormalize :
      (n : Real) / (n.totient : Real) / (n : Real) = 1 / (n.totient : Real) := by field_simp
  rw [hNormalize] at hSecond
  exact hSecond



theorem sum_one_div_totient_le_sum_one_div_sq (Q : Nat) :
    𝒜 (𝒝 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
      (𝒜 (𝒝 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 := by
  calc
    𝒜 (𝒝 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <= 𝒜 (𝒝 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) := 𝒥 (fun n hn => one_div_totient_le_divisor_card_div
        (𝒲 𝒵 (𝒩.mp hn).1))
    _ <= (𝒜 (𝒝 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 :=
      sum_divisor_card_div_le_sum_one_div_sq Q

theorem sum_one_div_totient_le_one_add_log_sq (Q : Nat) :
    𝒜 (𝒝 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
      (1 + 𝒠 (Q : Real)) ^ 2 := by
  have hUpper := RealAnalysis.sum_one_div_Icc_le_one_add_log Q
  have hNonneg : 0 <= 𝒜 (𝒝 1 Q) (fun n : Nat => 1 / (n : Real)) := 𝒬 (fun n _ => one_div_nonneg.mpr (𝒴 n))
  have hSquare :
      𝒜 (𝒝 1 Q) (fun n : Nat => 1 / (n : Real)) * 𝒜 (𝒝 1 Q) (fun n : Nat => 1 / (n : Real)) <=
      (1 + 𝒠 (Q : Real)) * (1 + 𝒠 (Q : Real)) :=
    (mul_le_mul_of_nonneg_right hUpper hNonneg).trans
      (mul_le_mul_of_nonneg_left hUpper (hNonneg.trans hUpper))
  calc
    𝒜 (𝒝 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
        (𝒜 (𝒝 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 :=
      sum_one_div_totient_le_sum_one_div_sq Q
    _ = 𝒜 (𝒝 1 Q) (fun n : Nat => 1 / (n : Real)) * 𝒜 (𝒝 1 Q) (fun n : Nat => 1 / (n : Real)) := by ring
    _ <= (1 + 𝒠 (Q        : Real)) * (1 + 𝒠 (Q : Real)) := hSquare
    _ = (1 + 𝒠 (Q        : Real)) ^ 2 := by ring



theorem one_div_totient_mul_le_product {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    1 / ((a * b).totient : Real) <=
      1 / (a.totient : Real) * (1 / (b.totient : Real)) := by
  have hPositive : (0 : Real) < (a.totient : Real) * (b.totient : Real) :=
    mul_pos (𝒱.mpr (𝒳.mpr ha))
      (𝒱.mpr (𝒳.mpr hb))
  have hCast : ((a.totient * b.totient : Nat) : Real) <= ((a * b).totient : Real) :=
    𝒾.mpr (Nat.totient_super_multiplicative a b)
  rw [𝓈] at hCast
  calc
    1 / ((a * b).totient : Real) <= 1 / ((a.totient : Real) * (b.totient : Real)) :=
      one_div_le_one_div_of_le hPositive hCast
    _ = 1 / (a.totient : Real) * (1 / (b.totient : Real)) :=
      (one_div_mul_one_div (a := (a.totient : Real)) (b := (b.totient : Real))).symm

theorem div_totient_le_divisor_quotient_weight {n d : Nat}
    (hn : 0 < n) (hd : Dvd.dvd d n) (hdPos : 0 < d) (w : Real) (hw : 0 <= w) :
    w / (n.totient : Real) <=
      w / (d.totient : Real) * (1 / ((n / d).totient : Real)) := by
  have hQuotientPos := 𝓜 (𝓄 hn hd) hdPos
  have hWeight := one_div_totient_mul_le_product hdPos hQuotientPos
  rw [𝒶 hd] at hWeight
  calc
    w / (n.totient : Real) = w * (1 / (n.totient : Real)) := by ring
    _ <= w * (1 / (d.totient : Real) * (1 / ((n / d).totient : Real))) :=
      mul_le_mul_of_nonneg_left hWeight hw
    _ = w / (d.totient : Real) * (1 / ((n / d).totient : Real)) := by ring




theorem sum_weighted_divisors_div_totient_le_product (Q : Nat) (F : Nat -> Real)
    (hF : forall n, 0 <= F n) :
    𝒜 (𝒝 1 Q)
        (fun n => 𝒜 n.divisors F / (n.totient : Real)) <=
      (𝒜 (𝒝 1 Q) (fun d => F d / (d.totient : Real))) * 𝒜 (𝒝 1 Q) (fun k => 1 / (k.totient : Real)) := by
  calc
    𝒜 (𝒝 1 Q)
        (fun n => 𝒜 n.divisors F / (n.totient : Real)) = 𝒜 (𝒝 1 Q)
          (fun n => 𝒜 n.divisors (fun d => F d / (n.totient : Real))) := 𝒧 rfl (fun n _ => 𝓑 n.divisors F (n.totient : Real))
    _ <= 𝒜 (𝒝 1 Q) (fun d => 𝒜 (𝒝 1 Q)
        (fun k => F d / (d.totient : Real) * (1 / (k.totient : Real)))) :=
      sum_divisors_le_sum_product Q
        (fun n d => F d / (n.totient : Real))
        (fun d k => F d / (d.totient : Real) * (1 / (k.totient : Real)))
        (fun n d hn hd => div_totient_le_divisor_quotient_weight
          (𝒲 𝒵 (𝒩.mp hn).1)
          (𝒣 hd) (𝓆 hd) (F d) (hF d))
        (fun a b _ _ => mul_nonneg (div_nonneg (hF a) (𝒴 a.totient))
          (one_div_nonneg.mpr (𝒴 b.totient)))
    _ = (𝒜 (𝒝 1 Q) (fun d => F d / (d.totient : Real))) * 𝒜 (𝒝 1 Q) (fun k => 1 / (k.totient : Real)) :=
      (𝓊 (𝒝 1 Q) (𝒝 1 Q)
        (fun d => F d / (d.totient : Real)) (fun k => 1 / (k.totient : Real))).symm


theorem sum_weighted_divisors_div_totient_le_log_sq (Q : Nat) (F : Nat -> Real)
    (hF : forall n, 0 <= F n) :
    𝒜 (𝒝 1 Q)
        (fun n => 𝒜 n.divisors F / (n.totient : Real)) <=
      (1 + 𝒠 Q) ^ 2 * 𝒜 (𝒝 1 Q) (fun d => F d / (d.totient : Real)) := by
  have hNonneg : 0 <= 𝒜 (𝒝 1 Q) (fun d => F d / (d.totient : Real)) := 𝒬 (fun d _ => div_nonneg (hF d) (𝒴 d.totient))
  calc
    𝒜 (𝒝 1 Q)
        (fun n => 𝒜 n.divisors F / (n.totient : Real)) <=
        (𝒜 (𝒝 1 Q) (fun d => F d / (d.totient : Real))) * 𝒜 (𝒝 1 Q) (fun k => 1 / (k.totient : Real)) :=
      sum_weighted_divisors_div_totient_le_product Q F hF
    _ <= (𝒜 (𝒝 1 Q) (fun d => F d / (d.totient : Real))) *
        (1 + 𝒠 Q) ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_one_div_totient_le_one_add_log_sq Q) hNonneg
    _ = (1 + 𝒠 Q) ^ 2 * 𝒜 (𝒝 1 Q) (fun d => F d / (d.totient : Real)) :=
      mul_comm _ _

end BombieriVinogradov

namespace BombieriVinogradov.RealAnalysis


theorem sum_log_mul_log_div_log_two_le (Q : Nat) {X : Real} (hX : 1 <= X) :
    𝒜 (𝒝 1 Q)
        (fun q => 𝒠 q * 𝒠 X / 𝒠 (2 : Real)) <=
      (Q : Real) * 𝒠 Q * 𝒠 X / 𝒠 (2 : Real) := by
  have hLogX : 0 <= 𝒠 X := 𝓂 hX
  have hLogTwo : 0 <= 𝒠 (2 : Real) := 𝓂 (by norm_num)
  calc
    𝒜 (𝒝 1 Q)
        (fun q => 𝒠 q * 𝒠 X / 𝒠 (2 : Real)) <= 𝒜 (𝒝 1 Q)
          (fun _ => 𝒠 Q * 𝒠 X / 𝒠 (2 : Real)) := by
      apply 𝒥
      intro q hq
      have hqPos : 0 < q := 𝒲 𝒵 (𝒩.mp hq).1
      have hCast : (q : Real) <= (Q : Real) :=
        𝒾.mpr (𝒩.mp hq).2
      have hLog : 𝒠 q <= 𝒠 Q := 𝓃 (𝒱.mpr hqPos) hCast
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hLog hLogX) hLogTwo
    _ = (Q : Real) * (𝒠 Q * 𝒠 X / 𝒠 (2 : Real)) := by
      rw [𝒸, nsmul_eq_mul]
      simp
    _ = (Q : Real) * 𝒠 Q * 𝒠 X / 𝒠 (2 : Real) := by ring

end BombieriVinogradov.RealAnalysis

namespace BombieriVinogradov.WeightedBombieriVinogradov

theorem psiGlobal_zero : psiGlobal 0 = 0 := by
  simp [psiGlobal]

theorem psiProgression_zero (N : Nat) (a : ZMod N) : psiProgression 0 N a = 0 := by
  simp [psiProgression]

end BombieriVinogradov.WeightedBombieriVinogradov

namespace BombieriVinogradov.RealAnalysis

theorem log_mul_log_nat_le_of_le_floor {N y : Nat} {X : Real}
    (hX : 0 <= X) (hy : 0 < y) (hyX : y <= 𝒷 X) :
    𝒠 N * 𝒠 y / 𝒠 (2 : Real) <= 𝒠 N * 𝒠 X / 𝒠 (2 : Real) := by
  have hLog := 𝓃 (𝒱.mpr hy)
    ((𝒾.mpr hyX).trans (Nat.floor_le hX))
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hLog (𝒺 N))
    (𝓅 (by norm_num : (1 : Real) < 2)).le

theorem log_mul_log_div_log_two_nonneg (N : Nat) {X : Real} (hX : 1 <= X) :
    0 <= 𝒠 N * 𝒠 X / 𝒠 (2 : Real) :=
  div_nonneg (mul_nonneg (𝒺 N) (𝓂 hX))
    (𝓅 (by norm_num : (1 : Real) < 2)).le

end BombieriVinogradov.RealAnalysis

namespace BombieriVinogradov.DirichletCharacter


theorem primitiveCharacter_ne_one_of_ne_one {N : Nat} [NeZero N]
    (chi : _root_.DirichletCharacter Complex N) (hchi : chi ≠ 1) :
    chi.primitiveCharacter ≠ 1 := by
  intro hprimitive
  apply hchi
  rw [← chi.changeLevel_primitiveCharacter, hprimitive]
  simp



theorem primitive_sigma_eq_of_lift_eq {d e N : Nat} [NeZero N]
    (hd : Dvd.dvd d N) (he : Dvd.dvd e N)
    (chi : _root_.DirichletCharacter Complex d) (psi : _root_.DirichletCharacter Complex e)
    (hchi : chi.IsPrimitive) (hpsi : psi.IsPrimitive)
    (h : _root_.DirichletCharacter.changeLevel hd chi =
      _root_.DirichletCharacter.changeLevel he psi) :
    (Sigma.mk d chi : Sigma (fun q : Nat => _root_.DirichletCharacter Complex q)) =
      Sigma.mk e psi := by
  have hConductor := congrArg
    (fun eta : _root_.DirichletCharacter Complex N => eta.conductor) h
  rw [_root_.DirichletCharacter.conductor_changeLevel,
    _root_.DirichletCharacter.conductor_changeLevel] at hConductor
  rw [(_root_.DirichletCharacter.isPrimitive_def chi).mp hchi,
    (_root_.DirichletCharacter.isPrimitive_def psi).mp hpsi] at hConductor
  subst e
  have hChar := _root_.DirichletCharacter.changeLevel_injective hd h
  cases hChar
  rfl

theorem primitiveCharacter_sigma_changeLevel_eq {d N : Nat} [NeZero N]
    (hd : Dvd.dvd d N) (chi : _root_.DirichletCharacter Complex d)
    (hchi : chi.IsPrimitive) :
    (Sigma.mk (_root_.DirichletCharacter.changeLevel hd chi).conductor
      (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter :
        Sigma (fun q : Nat => _root_.DirichletCharacter Complex q)) = Sigma.mk d chi := by
  exact primitive_sigma_eq_of_lift_eq
    (_root_.DirichletCharacter.changeLevel hd chi).conductor_dvd_level hd
    (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter chi
    (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter_isPrimitive hchi
    (_root_.DirichletCharacter.changeLevel hd chi).changeLevel_primitiveCharacter




theorem sum_nonprincipal_eq_sum_primitive_conductors {N : Nat} [NeZero N]
    (F : (q : Nat) -> _root_.DirichletCharacter Complex q -> Real) :
    𝒜 (𝒤.erase (1 : _root_.DirichletCharacter Complex N))
      (fun chi => F chi.conductor chi.primitiveCharacter) = 𝒜 N.divisors (fun q => 𝒜 ((LargeSieve.primitiveCharacters q).erase 1) (F q)) := by
  symm
  rw [𝓧]
  refine 𝓫
    (fun p hp => _root_.DirichletCharacter.changeLevel
      (𝒣 (𝒢.mp hp).1) p.2)
    ?mem ?inj ?surj ?weight
  case mem =>
    intro p hp
    have hChar := (𝒯.mp (𝒢.mp hp).2).1
    apply 𝒯.mpr
    exact And.intro
      (fun h => hChar ((_root_.DirichletCharacter.changeLevel_eq_one_iff _).mp h))
      (𝒽 _)
  case inj =>
    intro p hp q hq h
    exact primitive_sigma_eq_of_lift_eq _ _ p.2 q.2
      (𝒭.mp (𝒯.mp (𝒢.mp hp).2).2).2
      (𝒭.mp (𝒯.mp (𝒢.mp hq).2).2).2 h
  case surj =>
    intro chi hchi
    exact Exists.intro (Sigma.mk chi.conductor chi.primitiveCharacter)
      (Exists.intro (𝒢.mpr (And.intro
        (𝓗.mpr (And.intro chi.conductor_dvd_level (NeZero.ne N)))
        (𝒯.mpr (And.intro
          (primitiveCharacter_ne_one_of_ne_one chi (𝒯.mp hchi).1)
          (𝒭.mpr (And.intro (𝒽 _)
            chi.primitiveCharacter_isPrimitive)))))) chi.changeLevel_primitiveCharacter)
  case weight =>
    intro p hp
    exact (congrArg (fun z : Sigma (fun q : Nat => _root_.DirichletCharacter Complex q) =>
      F z.1 z.2) (primitiveCharacter_sigma_changeLevel_eq
        (𝒣 (𝒢.mp hp).1) p.2
        (𝒭.mp (𝒯.mp (𝒢.mp hp).2).2).2)).symm




theorem card_nonprincipal_add_one_eq_totient {N : Nat} [NeZero N] :
    (𝒤.erase (1 : _root_.DirichletCharacter Complex N)).card + 1 = N.totient := by
  have hCard := 𝓱
    (𝒽 (1 : _root_.DirichletCharacter Complex N))
  rw [𝓰, <- Nat.card_eq_fintype_card,
    _root_.DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity Complex N] at hCard
  exact hCard

end BombieriVinogradov.DirichletCharacter

namespace BombieriVinogradov

theorem exists_primeFactor_pow_with_log_bound
    {N n x : Nat} (hN : Ne N 0) (hn : n <= x)
    (hBad : Not (𝒡 n N)) (hPrimePow : IsPrimePow n) :
    exists p k : Nat, And ((N.primeFactors : Set Nat) p)
      (And (0 < k) (And (k <= Nat.log 2 x) (n = p ^ k))) := by
  have hWitness := (isPrimePow_nat_iff_bounded_log n).mp hPrimePow
  let k : Nat := hWitness.choose
  have hkBound : k <= Nat.log 2 n := hWitness.choose_spec.1
  have hkPos : 0 < k := hWitness.choose_spec.2.1
  have hPrimeWitness : exists p : Nat,
      And (p <= n) (And (n = p ^ k) (𝓠 p)) := hWitness.choose_spec.2.2
  let p : Nat := hPrimeWitness.choose
  have hPower : n = p ^ k := hPrimeWitness.choose_spec.2.1
  have hPrime : 𝓠 p := hPrimeWitness.choose_spec.2.2
  have hDiv : Dvd.dvd p N := by
    by_cases h : Dvd.dvd p N
    case pos => exact h
    case neg =>
      have hCoprime : 𝒡 p N := hPrime.coprime_iff_not_dvd.mpr h
      have hPowerCoprime : 𝒡 (p ^ k) N := hCoprime.pow_left k
      have hNCoprime : 𝒡 n N := by
        rw [hPower]
        exact hPowerCoprime
      exact False.elim (hBad hNCoprime)
  have hpMem : (N.primeFactors : Set Nat) p :=
    𝓌.mpr (And.intro hPrime (And.intro hDiv hN))
  have hLogMono : Nat.log 2 n <= Nat.log 2 x := Nat.log_mono_right hn
  exact Exists.intro p (Exists.intro k
    (And.intro hpMem (And.intro hkPos (And.intro (hkBound.trans hLogMono) hPower))))



theorem badPrimePower_dvd_level_pow_log
    {N n x : Nat} (hN : Ne N 0) (hn : n <= x)
    (hBad : Not (𝒡 n N)) (hPrimePow : IsPrimePow n) :
    Dvd.dvd n (N ^ Nat.log 2 x) := by
  have hWitness := exists_primeFactor_pow_with_log_bound hN hn hBad hPrimePow
  let p : Nat := hWitness.choose
  let k : Nat := hWitness.choose_spec.choose
  have hData := hWitness.choose_spec.choose_spec
  have hDiv : Dvd.dvd p N := (𝓌.mp hData.1).2.1
  have hExponent : k <= Nat.log 2 x := hData.2.2.1
  have hPower : n = p ^ k := hData.2.2.2
  have hPowerDiv : Dvd.dvd (p ^ k) (N ^ Nat.log 2 x) :=
    pow_dvd_pow_of_dvd_of_le hDiv hExponent
  rw [hPower]
  exact hPowerDiv



theorem nonCoprimeMangoldtSum_le_natLog_mul_log
    {N : Nat} (hN : Ne N 0) (x : Nat) :
    𝒜 ((𝒝 1 x).filter (fun n => Not (𝒡 n N)))
      𝒞 <=
        (Nat.log 2 x : Real) * 𝒠 N := by
  classical
  let s : Finset Nat := (𝒝 1 x).filter (fun n => Not (𝒡 n N))
  have hPowerNe : Ne (N ^ Nat.log 2 x) 0 := pow_ne_zero _ hN
  have hCover : forall n : Nat,
      (s.filter (fun m => Ne (𝒞 m) 0) : Set Nat) n ->
        ((N ^ Nat.log 2 x).divisors : Set Nat) n := by
    intro n hn
    have hNonzeroData :
        And ((s : Set Nat) n) (Ne (𝒞 n) 0) :=
      (𝒭 (s := s) (a := n)
        (p := fun m : Nat => Ne (𝒞 m) 0)).mp hn
    have hBadData :
        And ((𝒝 1 x : Set Nat) n) (Not (𝒡 n N)) :=
      (𝒭 (s := 𝒝 1 x) (a := n)
        (p := fun m : Nat => Not (𝒡 m N))).mp hNonzeroData.1
    have hnLe : n <= x := (𝒩.mp hBadData.1).2
    have hDiv := badPrimePower_dvd_level_pow_log hN hnLe hBadData.2
      (𝓔.mp hNonzeroData.2)
    exact 𝓗.mpr (And.intro hDiv hPowerNe)
  change 𝒜 s 𝒞 <= _
  calc
    𝒜 s 𝒞 = 𝒜 (s.filter (fun n => Ne (𝒞 n) 0))
          𝒞 :=
      (𝓨 s).symm
    _ <= 𝒜 (N ^ Nat.log 2 x).divisors 𝒞 := 𝒦 hCover
        (fun _ _ _ => 𝒨)
    _ = 𝒠 ((N ^ Nat.log 2 x : Nat) : Real) := 𝓓
    _ = (Nat.log 2 x : Real) * 𝒠 N := by
      rw [𝓛, 𝓙]

end BombieriVinogradov

namespace BombieriVinogradov.RealAnalysis

theorem natLog_two_le_real_log_div {x : Nat} (hx : 0 < x) :
    (Nat.log 2 x : Real) <= 𝒠 x / 𝒠 (2 : Real) := by
  have hxNe : Ne x 0 := by omega
  have hPower : 2 ^ Nat.log 2 x <= x := Nat.pow_log_le_self 2 hxNe
  have hRaw : ((2 ^ Nat.log 2 x : Nat) : Real) <= (x : Real) :=
    𝒾.mpr hPower
  norm_num only [𝓛] at hRaw
  have hLogPower : 𝒠 ((2 : Real) ^ Nat.log 2 x) <= 𝒠 x := 𝓃 (by positivity) hRaw
  rw [𝓙] at hLogPower
  have hLogTwo : 0 < 𝒠 (2 : Real) := 𝓅 (by norm_num)
  have hLogTwoNe : Ne (𝒠 (2 : Real)) 0 := by linarith
  have hCancel :
      (𝒠 x / 𝒠 (2               : Real)) * 𝒠 (2 : Real) = 𝒠 x := by
    field_simp [hLogTwoNe]
  nlinarith

end BombieriVinogradov.RealAnalysis

namespace BombieriVinogradov

theorem nonCoprimeMangoldtSum_le_log_mul_log
    {N x : Nat} (hN : Ne N 0) (hx : 0 < x) :
    𝒜 ((𝒝 1 x).filter (fun n => Not (𝒡 n N)))
      𝒞 <= 𝒠 N * 𝒠 x / 𝒠 (2 : Real) := by
  calc
    𝒜 ((𝒝 1 x).filter (fun n => Not (𝒡 n N)))
        𝒞 <=
          (Nat.log 2 x : Real) * 𝒠 N :=
      nonCoprimeMangoldtSum_le_natLog_mul_log hN x
    _ <= (𝒠 x / 𝒠 (2 : Real)) * 𝒠 N :=
      mul_le_mul_of_nonneg_right (RealAnalysis.natLog_two_le_real_log_div hx)
        (𝒺 N)
    _ = 𝒠 N * 𝒠 x / 𝒠 (2 : Real) := by ring

end BombieriVinogradov

namespace BombieriVinogradov.DirichletCharacter

theorem natCast_sub_primitiveCharacter_eq {N : Nat}
    (chi : _root_.DirichletCharacter Complex N) (n : Nat) :
    chi (n : ZMod N) - chi.primitiveCharacter (n : ZMod chi.conductor) =
      if 𝒡 n N then 0
      else -chi.primitiveCharacter (n : ZMod chi.conductor) := by
  by_cases h : 𝒡 n N
  case pos =>
    rw [if_pos h]
    have hInt := chi.primitiveCharacter_apply_of_isCoprime
      (Nat.isCoprime_iff_coprime.mpr h)
    have hNat :
        chi.primitiveCharacter (n : ZMod chi.conductor) = chi (n : ZMod N) := by
      simpa only [Int.cast_natCast] using hInt
    rw [hNat]
    ring
  case neg =>
    rw [if_neg h]
    have hZero : chi (n : ZMod N) = 0 :=
      chi.map_nonunit (fun hUnit => h ((𝒹 n N).mp hUnit))
    rw [hZero]
    ring



theorem norm_mangoldt_mul_natCast_sub_primitive_le
    {N : Nat} (chi : _root_.DirichletCharacter Complex N) (n : Nat) :
    norm ((𝒞 n : Complex) *
      (chi (n : ZMod N) - chi.primitiveCharacter (n : ZMod chi.conductor))) <=
        if 𝒡 n N then 0 else 𝒞 n := by
  rw [natCast_sub_primitiveCharacter_eq]
  by_cases h : 𝒡 n N
  case pos =>
    rw [if_pos h, if_pos h]
    simp only [mul_zero, norm_zero, le_refl]
  case neg =>
    simp only [h, if_false]
    rw [norm_mul, norm_neg, 𝓋, 𝓳 𝒨]
    exact mul_le_of_le_one_right 𝒨
      (chi.primitiveCharacter.norm_le_one n)

end BombieriVinogradov.DirichletCharacter

namespace BombieriVinogradov.VaughanMeanValue

theorem norm_psiCharacterSum_sub_primitive_le_mangoldt
    {N : Nat} (chi : _root_.DirichletCharacter Complex N) (x : Nat) :
    norm (psiCharacterSum x N chi -
      psiCharacterSum x chi.conductor chi.primitiveCharacter) <= 𝒜 ((𝒝 1 x).filter (fun n => Not (𝒡 n N)))
          𝒞 := by
  classical
  unfold psiCharacterSum
  rw [<- 𝒻]
  calc
    norm (𝒜 (𝒝 1 x) (fun n =>
        (𝒞 n : Complex) * chi (n : ZMod N) -
          (𝒞 n : Complex) *
            chi.primitiveCharacter (n : ZMod chi.conductor))) <= 𝒜 (𝒝 1 x) (fun n => norm
          ((𝒞 n : Complex) * chi (n : ZMod N) -
            (𝒞 n : Complex) *
              chi.primitiveCharacter (n : ZMod chi.conductor))) := norm_sum_le _ _
    _ <= 𝒜 (𝒝 1 x) (fun n =>
        if 𝒡 n N then 0 else 𝒞 n) := by
      apply 𝒥
      intro n hn
      rw [<- mul_sub]
      exact DirichletCharacter.norm_mangoldt_mul_natCast_sub_primitive_le chi n
    _ = 𝒜 ((𝒝 1 x).filter (fun n => Not (𝒡 n N)))
        𝒞 := by
      rw [𝓁]
      apply 𝒧 rfl
      intro n hn
      by_cases h : 𝒡 n N
      case pos =>
        have hh : Not (Not (𝒡 n N)) := fun hn => hn h
        rw [if_pos h, if_neg hh]
      case neg => rw [if_neg h, if_pos h]



theorem norm_psiCharacterSum_le_primitive_add_log_mul_log
    {N x : Nat} [NeZero N] (chi : _root_.DirichletCharacter Complex N) (hx : 0 < x) :
    norm (psiCharacterSum x N chi) <=
      norm (psiCharacterSum x chi.conductor chi.primitiveCharacter) + 𝒠 N * 𝒠 x / 𝒠 (2 : Real) := by
  exact (norm_le_norm_add_norm_sub' (psiCharacterSum x N chi)
    (psiCharacterSum x chi.conductor chi.primitiveCharacter)).trans
    (add_le_add (le_refl _) ((norm_psiCharacterSum_sub_primitive_le_mangoldt chi x).trans
      (nonCoprimeMangoldtSum_le_log_mul_log (NeZero.ne N) hx)))

end BombieriVinogradov.VaughanMeanValue

namespace BombieriVinogradov.RealAnalysis

theorem sum_div_add_error_div_le_sum_div_add_error
    {I : Type} (s : Finset I) (f g : I -> Real) {B t : Real}
    (ht : 0 < t) (hCard : (s.card : Real) + 1 = t)
    (hfg : forall i : I, (s : Set I) i -> f i <= g i + B) :
    𝒜 s f / t + B / t <= 𝒜 s g / t + B := by
  have hSum := 𝒥 hfg
  rw [𝒼, 𝒸, nsmul_eq_mul] at hSum
  have hDiv := div_le_div_of_nonneg_right hSum ht.le
  have hCancel : t * B / t = B := by field_simp
  calc
    𝒜 s f / t + B / t <=
        (𝒜 s g + (s.card : Real) * B) / t + B / t :=
      add_le_add hDiv (le_refl _)
    _ = 𝒜 s g / t + ((s.card : Real) + 1) * B / t := by ring
    _ = 𝒜 s g / t + B := by rw [hCard, hCancel]

end BombieriVinogradov.RealAnalysis

namespace BombieriVinogradov.WeightedBombieriVinogradov

theorem ofReal_psiGlobal (x : Nat) :
    (psiGlobal x : Complex) = 𝒜 (𝒝 1 x) (fun n => (𝒞 n : Complex)) := by
  rw [psiGlobal, 𝒿]

theorem ofReal_psiProgression (x N : Nat) (a : ZMod N) :
    (psiProgression x N a : Complex) = 𝒜 (𝒝 1 x) (fun n =>
        if a = (n : ZMod N) then (𝒞 n : Complex) else 0) := by
  rw [psiProgression, 𝒿]
  apply 𝒧 rfl
  intro n _hn
  by_cases h : a = (n : ZMod N)
  case pos => simp only [if_pos h]
  case neg => simp only [if_neg h, 𝓡]

end BombieriVinogradov.WeightedBombieriVinogradov

namespace BombieriVinogradov.DirichletCharacter

theorem sum_characters_weighted_eq_totient_mul_residue
    {N : Nat} [NeZero N] (a : Units (ZMod N))
    (s : Finset Nat) (f : Nat -> Complex) :
    𝒜 𝒤 (fun chi : _root_.DirichletCharacter Complex N =>
      chi (Inv.inv (a : ZMod N)) * 𝒜 s (fun n => f n * chi (n : ZMod N))) =
      (N.totient : Complex) * 𝒜 s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) := by
  classical
  simp_rw [𝓒]
  rw [𝓪]
  apply 𝒧 rfl
  intro n _hn
  calc
    𝒜 𝒤 (fun chi : _root_.DirichletCharacter Complex N =>
        chi (Inv.inv (a : ZMod N)) * (f n * chi (n : ZMod N))) =
        f n * 𝒜 𝒤 (fun chi : _root_.DirichletCharacter Complex N =>
          chi (Inv.inv (a : ZMod N)) * chi (n : ZMod N)) := by
      rw [𝓒]
      apply 𝒧 rfl
      intro chi _hchi
      ring
    _ = f n * (if (a : ZMod N) = (n : ZMod N) then (N.totient : Complex) else 0) := by
      rw [_root_.DirichletCharacter.sum_char_inv_mul_char_eq (R := Complex) a.isUnit]
    _ = (N.totient : Complex) *
        (if (a : ZMod N) = (n : ZMod N) then f n else 0) := by
      by_cases h : (a : ZMod N) = (n : ZMod N)
      case pos => rw [if_pos h, if_pos h]; ring
      case neg => rw [if_neg h, if_neg h]; ring




theorem totient_mul_residue_eq_nonprincipal_add_principal
    {N : Nat} [NeZero N] (a : Units (ZMod N))
    (s : Finset Nat) (f : Nat -> Complex) :
    (N.totient : Complex) * 𝒜 s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) = 𝒜 (𝒤.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) * 𝒜 s (fun n => f n * chi (n : ZMod N))) + 𝒜 s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N)) := by
  have hOne : (1 : _root_.DirichletCharacter Complex N)
      (Inv.inv (a : ZMod N)) = 1 := by
    rw [𝓲]
    exact MulChar.one_apply_coe (Inv.inv a)
  have hSplit := 𝓩
    (𝒤 : Finset (_root_.DirichletCharacter Complex N))
    (fun chi => chi (Inv.inv (a : ZMod N)) * 𝒜 s (fun n => f n * chi (n : ZMod N)))
    (𝒽 (1 : _root_.DirichletCharacter Complex N))
  rw [hOne, one_mul, sum_characters_weighted_eq_totient_mul_residue] at hSplit
  exact hSplit.symm




theorem norm_totient_mul_residue_sub_sum_le
    {N : Nat} [NeZero N] (a : Units (ZMod N))
    (s : Finset Nat) (f : Nat -> Complex) :
    norm ((N.totient : Complex) * 𝒜 s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) - 𝒜 s f) <= 𝒜 (𝒤.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (𝒜 s (fun n => f n * chi (n : ZMod N)))) +
      norm (𝒜 s f - 𝒜 s (fun n => f n *
        (1 : _root_.DirichletCharacter Complex N) (n : ZMod N))) := by
  have hRest :
      norm (𝒜 (𝒤.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) * 𝒜 s (fun n => f n * chi (n : ZMod N)))) <= 𝒜 (𝒤.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (𝒜 s (fun n => f n * chi (n : ZMod N)))) := by
    apply (norm_sum_le _ _).trans
    apply 𝒥
    intro chi _hchi
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (chi.norm_le_one (Inv.inv (a : ZMod N)))
  calc
    norm ((N.totient : Complex) * 𝒜 s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) - 𝒜 s f) =
      norm (𝒜 (𝒤.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) * 𝒜 s (fun n => f n * chi (n : ZMod N))) -
        (𝒜 s f - 𝒜 s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N)))) := by
      rw [totient_mul_residue_eq_nonprincipal_add_principal]
      congr 1
      ring
    _ <= norm (𝒜 (𝒤.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) * 𝒜 s (fun n => f n * chi (n : ZMod N)))) +
        norm (𝒜 s f - 𝒜 s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N))) := norm_sub_le _ _
    _ <= 𝒜 (𝒤.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (𝒜 s (fun n => f n * chi (n : ZMod N)))) +
        norm (𝒜 s f - 𝒜 s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N))) :=
      add_le_add hRest (le_refl _)



theorem principal_natCast_eq_indicator (N n : Nat) :
    (1 : _root_.DirichletCharacter Complex N) (n : ZMod N) =
      if 𝒡 n N then 1 else 0 := by
  by_cases h : 𝒡 n N
  case pos =>
    rw [if_pos h]
    exact MulChar.one_apply ((𝒹 n N).mpr h)
  case neg =>
    rw [if_neg h]
    exact (1 : _root_.DirichletCharacter Complex N).map_nonunit
      (fun hUnit => h ((𝒹 n N).mp hUnit))



theorem sum_sub_principal_eq_sum_filter (N : Nat)
    (s : Finset Nat) (f : Nat -> Complex) :
    𝒜 s f - 𝒜 s (fun n =>
      f n * (1 : _root_.DirichletCharacter Complex N) (n : ZMod N)) = 𝒜 (s.filter (fun n => Not (𝒡 n N))) f := by
  rw [<- 𝒻, 𝓁]
  apply 𝒧 rfl
  intro n _hn
  rw [principal_natCast_eq_indicator]
  by_cases h : 𝒡 n N
  case pos =>
    have hNot : Not (Not (𝒡 n N)) := fun hBad => hBad h
    rw [if_pos h, if_neg hNot, mul_one, sub_self]
  case neg =>
    rw [if_neg h, if_pos h, mul_zero, sub_zero]



theorem norm_psiGlobal_sub_principal_le_log_mul_log
    {N x : Nat} [NeZero N] (hx : 0 < x) :
    norm ((WeightedBombieriVinogradov.psiGlobal x : Complex) -
      VaughanMeanValue.psiCharacterSum x N (1 : _root_.DirichletCharacter Complex N)) <= 𝒠 N * 𝒠 x / 𝒠 (2 : Real) := by
  rw [WeightedBombieriVinogradov.ofReal_psiGlobal, VaughanMeanValue.psiCharacterSum,
    sum_sub_principal_eq_sum_filter, <- 𝒿]
  rw [𝓦
    (𝒬 (fun _ _ => 𝒨))]
  exact nonCoprimeMangoldtSum_le_log_mul_log (NeZero.ne N) hx

end BombieriVinogradov.DirichletCharacter

namespace BombieriVinogradov.RealAnalysis

theorem abs_sub_div_le_of_abs_mul_sub_le {t p q B : Real}
    (ht : 0 < t) (h : abs (t * p - q) <= B) :
    abs (p - q / t) <= B / t := by
  have hId : t * (p - q / t) = t * p - q := by field_simp
  have hQuotient : t * (B / t) = B := by field_simp
  have hAbs : abs (t * p - q) = t * abs (p - q / t) := by
    rw [<- hId, abs_mul, abs_of_pos ht]
  have hScaled : t * abs (p - q / t) <= t * (B / t) := by
    rw [<- hAbs, hQuotient]
    exact h
  exact le_of_mul_le_mul_left hScaled ht

end BombieriVinogradov.RealAnalysis


namespace BombieriVinogradov.WeightedBombieriVinogradov

theorem abs_psiProgression_sub_psiGlobal_div_totient_le
    {N x : Nat} [NeZero N] (a : Units (ZMod N)) (hx : 0 < x) :
    abs (psiProgression x N (a : ZMod N) - psiGlobal x / (N.totient : Real)) <= 𝒜 (𝒤.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (VaughanMeanValue.psiCharacterSum x N chi)) / (N.totient : Real) + 𝒠 N * 𝒠 x / ((N.totient : Real) * 𝒠 (2 : Real)) := by
  have hFinite := DirichletCharacter.norm_totient_mul_residue_sub_sum_le a
    (𝒝 1 x) (fun n => (𝒞 n : Complex))
  rw [<- ofReal_psiProgression, <- ofReal_psiGlobal] at hFinite
  change norm ((N.totient : Complex) * (psiProgression x N (a : ZMod N) : Complex) -
      (psiGlobal x : Complex)) <= 𝒜 (𝒤.erase (1 : _root_.DirichletCharacter Complex N))
      (fun chi => norm (VaughanMeanValue.psiCharacterSum x N chi)) +
    norm ((psiGlobal x : Complex) - VaughanMeanValue.psiCharacterSum x N
      (1 : _root_.DirichletCharacter Complex N)) at hFinite
  have hBound := hFinite.trans (add_le_add (le_refl _)
    (DirichletCharacter.norm_psiGlobal_sub_principal_le_log_mul_log hx))
  rw [<- 𝓣 N.totient, <- 𝓥,
    <- 𝓢, 𝓋, 𝓴] at hBound
  have hTotient : (0 : Real) < (N.totient : Real) :=
    𝒱.mpr (𝒳.mpr (NeZero.pos N))
  have hNormalized := RealAnalysis.abs_sub_div_le_of_abs_mul_sub_le hTotient hBound
  simpa only [add_div, div_div, mul_comm (𝒠 (2 : Real)) (N.totient : Real)]
    using hNormalized




theorem abs_psiProgression_sub_psiGlobal_div_totient_le_primitive
    {N x : Nat} [NeZero N] (a : Units (ZMod N)) (hx : 0 < x) :
    abs (psiProgression x N (a : ZMod N) - psiGlobal x / (N.totient : Real)) <= 𝒜 N.divisors (fun d => 𝒜 ((LargeSieve.primitiveCharacters d).erase 1)
          (fun chi => norm (VaughanMeanValue.psiCharacterSum x d chi))) / (N.totient : Real) + 𝒠 N * 𝒠 x / 𝒠 (2 : Real) := by
  have hCard :
      ((𝒤.erase (1 : _root_.DirichletCharacter Complex N)).card : Real) + 1 =
        (N.totient : Real) := by
    have hCast := congrArg (fun m : Nat => (m : Real))
      (DirichletCharacter.card_nonprincipal_add_one_eq_totient (N := N))
    simpa only [Nat.cast_add, Nat.cast_one] using hCast
  have hTotient : (0 : Real) < (N.totient : Real) :=
    𝒱.mpr (𝒳.mpr (NeZero.pos N))
  have hAverage := RealAnalysis.sum_div_add_error_div_le_sum_div_add_error
    (𝒤.erase (1 : _root_.DirichletCharacter Complex N))
    (fun chi => norm (VaughanMeanValue.psiCharacterSum x N chi))
    (fun chi => norm (VaughanMeanValue.psiCharacterSum x chi.conductor chi.primitiveCharacter))
    hTotient hCard
    (fun chi _ => VaughanMeanValue.norm_psiCharacterSum_le_primitive_add_log_mul_log chi hx)
  simp only [div_div, mul_comm (𝒠 (2 : Real)) (N.totient : Real)] at hAverage
  have hCombined := (abs_psiProgression_sub_psiGlobal_div_totient_le a hx).trans hAverage
  rw [DirichletCharacter.sum_nonprincipal_eq_sum_primitive_conductors (N := N)
    (fun d chi => norm (VaughanMeanValue.psiCharacterSum x d chi))] at hCombined
  exact hCombined




theorem abs_psiProgression_sub_psiGlobal_div_totient_le_maximal_primitive
    {X : Real} {N y : Nat} [NeZero N] (a : Units (ZMod N))
    (hX : 2 <= X) (hy : y <= 𝒷 X) :
    abs (psiProgression y N (a : ZMod N) - psiGlobal y / (N.totient : Real)) <= 𝒜 N.divisors (fun d => 𝒜 ((LargeSieve.primitiveCharacters d).erase 1)
          (fun chi => VaughanMeanValue.maximalPsiNorm X chi)) / (N.totient : Real) + 𝒠 N * 𝒠 X / 𝒠 (2 : Real) := by
  have hX0 : 0 <= X := by linarith
  have hX1 : 1 <= X := by linarith
  have hTotient : (0 : Real) < (N.totient : Real) :=
    𝒱.mpr (𝒳.mpr (NeZero.pos N))
  by_cases hZero : y = 0
  case pos =>
    subst y
    rw [psiProgression_zero, psiGlobal_zero, zero_div, sub_zero, abs_zero]
    exact add_nonneg (div_nonneg
      (𝒬 (fun d _ => 𝒬
        (fun chi _ => VaughanMeanValue.maximalPsiNorm_nonneg X chi))) hTotient.le)
      (RealAnalysis.log_mul_log_div_log_two_nonneg N hX1)
  case neg =>
    apply (abs_psiProgression_sub_psiGlobal_div_totient_le_primitive a
      (𝓏 hZero)).trans
    exact add_le_add (div_le_div_of_nonneg_right
      (𝒥 (fun d _ => 𝒥
        (fun chi _ => VaughanMeanValue.norm_psiCharacterSum_le_maximalPsiNorm chi hy)))
      hTotient.le) (RealAnalysis.log_mul_log_nat_le_of_le_floor hX0
        (𝓏 hZero) hy)




theorem maximalWeightedDiscrepancy_le_primitive
    {X : Real} {N : Nat} [NeZero N] (hX : 2 <= X) :
    maximalWeightedDiscrepancy X N <= 𝒜 N.divisors (nonprincipalPrimitiveMaximalSum X) / (N.totient : Real) + 𝒠 N * 𝒠 X / 𝒠 (2 : Real) := by
  unfold maximalWeightedDiscrepancy
  exact ciSup_le (fun a => ciSup_le (fun y =>
    abs_psiProgression_sub_psiGlobal_div_totient_le_maximal_primitive
      a hX (Nat.le_of_lt_succ y.isLt)))




theorem averageWeightedDiscrepancy_le_primitiveConductorMean
    (Q : Nat) {X : Real} (hX : 2 <= X) :
    averageWeightedDiscrepancy X Q <=
      (1 + 𝒠 Q) ^ 2 * primitiveConductorMean X Q +
        (Q : Real) * 𝒠 Q * 𝒠 X / 𝒠 (2 : Real) := by
  have hX1 : 1 <= X := by linarith
  unfold averageWeightedDiscrepancy
  calc
    𝒜 (𝒝 1 Q) (maximalWeightedDiscrepancy X) <= 𝒜 (𝒝 1 Q) (fun q => 𝒜 q.divisors (nonprincipalPrimitiveMaximalSum X) / (q.totient : Real) + 𝒠 q * 𝒠 X / 𝒠 (2 : Real)) := by
      apply 𝒥
      intro q hq
      have hqPos : 0 < q := 𝒲 𝒵 (𝒩.mp hq).1
      let : NeZero q := NeZero.mk (𝓚 hqPos)
      exact maximalWeightedDiscrepancy_le_primitive hX
    _ = 𝒜 (𝒝 1 Q)
          (fun q => 𝒜 q.divisors (nonprincipalPrimitiveMaximalSum X) /
            (q.totient : Real)) + 𝒜 (𝒝 1 Q)
          (fun q => 𝒠 q * 𝒠 X / 𝒠 (2 : Real)) := 𝒼
    _ <= (1 + 𝒠 Q) ^ 2 * primitiveConductorMean X Q +
        (Q : Real) * 𝒠 Q * 𝒠 X / 𝒠 (2 : Real) :=
      add_le_add
        (sum_weighted_divisors_div_totient_le_log_sq Q
          (nonprincipalPrimitiveMaximalSum X) (nonprincipalPrimitiveMaximalSum_nonneg X))
        (RealAnalysis.sum_log_mul_log_div_log_two_le Q (X := X) hX1)

end BombieriVinogradov.WeightedBombieriVinogradov

namespace BombieriVinogradov.PrimeCountingConversion


noncomputable def centeredPsiCoefficient (n q : Nat) (a : ZMod q) : Real :=
  (if a = (n : ZMod q) then 𝒞 n else 0) - 𝒞 n / (q.totient : Real)





theorem sum_centeredPsiCoefficient (N q : Nat) (a : ZMod q) :
    𝒜 (𝒝 1 N) (fun n => centeredPsiCoefficient n q a) =
      WeightedBombieriVinogradov.psiProgression N q a -
        WeightedBombieriVinogradov.psiGlobal N / (q.totient : Real) := by
  unfold centeredPsiCoefficient WeightedBombieriVinogradov.psiProgression
    WeightedBombieriVinogradov.psiGlobal
  rw [𝒻, 𝓑]





theorem abs_sum_centeredPsiCoefficient_le_maximal {X : Real} {q k : Nat}
    (a : Units (ZMod q)) (hk : k <= 𝒷 X) :
    abs (𝒜 (𝒝 1 k)
      (fun n => centeredPsiCoefficient n q (a : ZMod q))) <=
      WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q := by
  let F : Units (ZMod q) -> Real := fun u =>
    iSup (fun y : Fin (𝒷 X + 1) =>
      abs (WeightedBombieriVinogradov.psiProgression y.val q (u : ZMod q) -
        WeightedBombieriVinogradov.psiGlobal y.val / (q.totient : Real)))
  let H : Fin (𝒷 X + 1) -> Real := fun y =>
    abs (WeightedBombieriVinogradov.psiProgression y.val q (a : ZMod q) -
      WeightedBombieriVinogradov.psiGlobal y.val / (q.totient : Real))
  let y : Fin (𝒷 X + 1) :=
    { val := k, isLt := 𝓐 hk }
  unfold WeightedBombieriVinogradov.maximalWeightedDiscrepancy
  change abs (𝒜 (𝒝 1 k)
    (fun n => centeredPsiCoefficient n q (a : ZMod q))) <= iSup F
  calc
    abs (𝒜 (𝒝 1 k)
      (fun n => centeredPsiCoefficient n q (a : ZMod q))) = H y := by
        dsimp [H, y]
        rw [sum_centeredPsiCoefficient]
    _ <= iSup H := le_ciSup (Set.finite_range H).bddAbove y
    _ = F a := by rfl
    _ <= iSup F := le_ciSup (Set.finite_range F).bddAbove a

end BombieriVinogradov.PrimeCountingConversion

open Finset ArithmeticFunction BombieriVinogradov BombieriVinogradov.WeightedBombieriVinogradov

theorem OMA.solution : OMA.R_Green46_green_46_variants_lower_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  classical
  intro x Q B hx
  refine ⟨maximalWeightedDiscrepancy x, ?_, ?_⟩
  · intro q _ a t ht
    have he := PrimeCountingConversion.abs_sum_centeredPsiCoefficient_le_maximal (X := (x : ℝ)) a
      (show t ≤ ⌊(x : ℝ)⌋₊ by simpa using ht)
    have ee : (∑ n ∈ Icc 1 t, ((if (n : ZMod q) = (a : ZMod q) then (1 : ℝ) else 0)
        - 1 / (q.totient : ℝ)) * (Λ n : ℝ)) =
        ∑ n ∈ Icc 1 t, PrimeCountingConversion.centeredPsiCoefficient n q a := by
      apply sum_congr rfl
      intro n _
      unfold PrimeCountingConversion.centeredPsiCoefficient
      by_cases h : (n : ZMod q) = (a : ZMod q)
      · simp [h, sub_mul, div_eq_mul_inv, mul_comm]
      · simp [h, Ne.symm h, div_eq_mul_inv, mul_comm]
    simpa only [ee] using he
  · have hx' : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx.le
    have hx1 : (1 : ℝ) ≤ (x : ℝ) := by linarith
    let F : ℕ → ℝ := fun d => if 𝒡 d B then nonprincipalPrimitiveMaximalSum (x : ℝ) d else 0
    have hF_nn : ∀ d : ℕ, 0 ≤ F d := fun d => by
      dsimp only [F]
      split_ifs
      · exact nonprincipalPrimitiveMaximalSum_nonneg (x : ℝ) d
      · exact le_refl 0
    have hS1 : ∑ q ∈ (Icc 1 Q).filter (fun q => 𝒡 q B), maximalWeightedDiscrepancy (x : ℝ) q ≤
        (∑ q ∈ (Icc 1 Q).filter (fun q => 𝒡 q B), (∑ d ∈ q.divisors, F d) / (q.totient : ℝ)) +
        ∑ q ∈ (Icc 1 Q).filter (fun q => 𝒡 q B), 𝒠 (q : ℝ) * 𝒠 (x : ℝ) / 𝒠 2 := by
      rw [← 𝒼]
      apply 𝒥
      intro q hq
      obtain ⟨hqIcc, hqCop⟩ := 𝒭.mp hq
      have hqPos : 0 < q := 𝒲 𝒵 (𝒩.mp hqIcc).1
      have : NeZero q := NeZero.mk (𝓚 hqPos)
      have hprim := maximalWeightedDiscrepancy_le_primitive (X := (x : ℝ)) (N := q) hx'
      have hdiv_eq : ∑ d ∈ q.divisors, nonprincipalPrimitiveMaximalSum (x : ℝ) d = ∑ d ∈ q.divisors, F d := by
        apply 𝒧 rfl
        intro d hd
        dsimp only [F]
        rw [if_pos (hqCop.coprime_dvd_left (𝒣 hd))]
      rwa [hdiv_eq] at hprim
    have hPart1 : ∑ q ∈ (Icc 1 Q).filter (fun q => 𝒡 q B), (∑ d ∈ q.divisors, F d) / (q.totient : ℝ) ≤
        (1 + 𝒠 (Q : ℝ)) ^ 2 *
          ∑ d ∈ (Icc 1 Q).filter (fun d => 𝒡 d B),
            nonprincipalPrimitiveMaximalSum (x : ℝ) d / (d.totient : ℝ) := by
      have hSub : ∑ q ∈ (Icc 1 Q).filter (fun q => 𝒡 q B), (∑ d ∈ q.divisors, F d) / (q.totient : ℝ) ≤
          ∑ q ∈ Icc 1 Q, (∑ d ∈ q.divisors, F d) / (q.totient : ℝ) := 𝒦 (𝓇 _ _) (fun q _ _ =>
          div_nonneg (𝒬 fun d _ => hF_nn d) (𝒴 _))
      have hLogSq := sum_weighted_divisors_div_totient_le_log_sq Q F hF_nn
      have hFilt : ∑ d ∈ Icc 1 Q, F d / (d.totient : ℝ) =
          ∑ d ∈ (Icc 1 Q).filter (fun d => 𝒡 d B),
            nonprincipalPrimitiveMaximalSum (x : ℝ) d / (d.totient : ℝ) := by
        rw [𝓁]
        apply 𝒧 rfl
        intro d _
        dsimp only [F]
        split_ifs <;> simp
      rw [hFilt] at hLogSq
      exact hSub.trans hLogSq
    have hPart2 : ∑ q ∈ (Icc 1 Q).filter (fun q => 𝒡 q B), 𝒠 (q : ℝ) * 𝒠 (x : ℝ) / 𝒠 2 ≤
        (Q : ℝ) * 𝒠 (Q : ℝ) * 𝒠 (x : ℝ) / 𝒠 2 := by
      have hSub : ∑ q ∈ (Icc 1 Q).filter (fun q => 𝒡 q B), 𝒠 (q : ℝ) * 𝒠 (x : ℝ) / 𝒠 2 ≤
          ∑ q ∈ Icc 1 Q, 𝒠 (q : ℝ) * 𝒠 (x : ℝ) / 𝒠 2 := 𝒦 (𝓇 _ _) (fun q _ _ =>
          RealAnalysis.log_mul_log_div_log_two_nonneg q hx1)
      exact hSub.trans (RealAnalysis.sum_log_mul_log_div_log_two_le Q (X := (x : ℝ)) hx1)
    have hTotal := hS1.trans (add_le_add hPart1 hPart2)
    simpa only [nonprincipalPrimitiveMaximalSum, LargeSieve.primitiveCharacters,
      VaughanMeanValue.maximalPsiNorm, VaughanMeanValue.psiCharacterSum, Nat.floor_natCast] using hTotal
