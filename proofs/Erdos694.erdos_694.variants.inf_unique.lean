import FormalConjectures.ErdosProblems.«694»
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
open ArithmeticFunction renaming prodPrimeFactors_apply → 𝒱,prodPrimeFactors → 𝒷,zeta → 𝔜,one_apply → 𝕘,mul_apply → 𝕙,moebius_sq_eq_one_of_squarefree → 𝕚,isMultiplicative_moebius → 𝕛,coe_zeta_mul_coe_moebius → 𝕜,abs_moebius_eq_one_of_squarefree → 𝕝
open ArithmeticFunction.IsMultiplicative renaming prodPrimeFactors → 𝓛
open Finset renaming mem_filter → 𝒜,Icc → 𝒢,mem_Icc → 𝒩,sum_le_sum_of_subset_of_nonneg → 𝒪,sum_congr → 𝒳,mem_product → 𝒵,sum_le_sum → 𝒸,mem_coe → 𝒻,Ico → 𝓀,mul_sum → 𝓁,card_le_card → 𝓂,sum_const → 𝓋,mem_image → 𝓐,prod_singleton → 𝓑,sum_nonneg → 𝓒,mem_cons_self → 𝓓,filter_subset → 𝓔,range → 𝓘,sum_product → 𝓙,mem_union_right → 𝓚,card_le_card_of_injOn → 𝓠,sum_mul → 𝓢,mem_singleton → 𝓣,prod_mul_distrib → 𝓨,mem_Ico → 𝓪,mem_cons_of_mem → 𝓫,card_biUnion_le → 𝓬,mem_union_left → 𝓯,cons_induction → 𝓰,mem_sigma → 𝓱,prod_dvd_prod_of_subset → 𝓲,cons → 𝓳,prod_le_prod' → 𝓶,sum_image_le_of_nonneg → 𝓷,mem_univ → 𝓹,card_insert_of_notMem → 𝓺,erase_insert → 𝓼,mem_biUnion → 𝔀,univ → 𝔂,sum_subset → 𝔃,sum_filter → 𝔄,mem_insert → 𝔅,sum_image → 𝔏,prod_cons → 𝔐,singleton_union → 𝔑,dvd_prod_of_mem → 𝔒,card_union_le → 𝔙,card_filter_add_card_filter_not → 𝔚,sum_filter_add_sum_filter_not → 𝔛,sum_eq_zero → 𝔟,prod_const → 𝔢,sum_fiberwise_of_maps_to → 𝔤,mem_range → 𝔥,card_union_of_disjoint → 𝔧,filter_subset_filter → 𝔫,Ico_subset_Ico_right → 𝔬,abs_sum_le_sum_abs → 𝔰,sum_Icc_succ_top → 𝔴,card_singleton → 𝔶,card_filter_le → 𝔷,filter_insert → 𝕁,disjoint_left → 𝕂,prod_le_prod → 𝕄,sum_sigma' → 𝕎,prod_congr → 𝕏,sum_nbij' → 𝕓,sum_div → 𝕗,erase → 𝕤,sum_union → 𝕶,sum_singleton → 𝕷,sum_product' → 𝕸,sum_ite_eq' → 𝕹,sum_insert → 𝕺,sum_erase_add → 𝕻,sum_empty → 𝕼,sum_add_distrib → 𝕽,sum_Ico_consecutive → 𝕾,single_le_sum → 𝕿,prod_pos → 𝖀,prod_nonneg → 𝖁,prod_filter_mul_prod_filter_not → 𝖂,prod_eq_one → 𝖃,prod_dvd_prod_of_dvd → 𝖄,prod_div_distrib → 𝖅,notMem_empty → 𝖆,ne_of_mem_erase → 𝖇,mem_union → 𝖈,mem_of_mem_erase → 𝖉,mem_erase → 𝖊,mem_cons → 𝖋,max'_mem → 𝖌,le_max' → 𝖍,filter_union → 𝖎,erase_subset → 𝖏,erase_eq_of_notMem → 𝖐,card_product → 𝖑,card_pair → 𝖒,card_image_of_injective → 𝖓,card_erase_add_one → 𝖔,card_eq_zero → 𝖕,card_bij → 𝖖,Ico_union_Ico_eq_Ico → 𝖗,Icc_self → 𝖘,Icc_eq_empty → 𝖙
open Finset.Nonempty renaming ne_empty → 𝓸
open Function renaming Injective → 𝕀
open Nat renaming totient → 𝒞,prime_of_mem_primeFactors → 𝒥,mul_div_cancel' → 𝒬,pow_le_pow_right → 𝒯,dvd_of_mem_divisors → 𝒰,mul_le_mul_right → 𝒲,mul_le_mul_left → 𝒴,pos_of_mem_divisors → 𝒶,dvd_of_mem_primeFactors → 𝒹,prime_dvd_prime_iff_eq → 𝒽,le_of_dvd → 𝒾,pow_le_pow_left → 𝒿,lt_one_iff → 𝓅,mem_divisors → 𝓆,mem_primeFactors → 𝓇,mul_le_mul → 𝓈,ordProj_mul_ordCompl_eq_self → 𝓉,lt_two_pow_self → 𝓊,eq_of_mul_eq_mul_left → 𝓌,mul_pos → 𝓎,div_le_self → 𝓖,mul_div_cancel_left → 𝓗,mul_div_le → 𝓥,not_dvd_ordCompl → 𝓦,nonempty_primeFactors → 𝓧,prod_primeFactors_of_squarefree → 𝓩,card_Icc → 𝓭,one_le_pow → 𝓮,totient_prime_pow → 𝓴,le_div_iff_mul_le → 𝓵,primeFactors_mul → 𝓻,totient_pos → 𝓽,totient_mul → 𝓾,cast_pow → 𝔁,primeFactors_prime_pow → 𝔇,eq_of_mul_eq_mul_right → 𝔈,prod_primeFactors_dvd → 𝔉,le_of_mul_le_mul_left → 𝔊,pow_pos → 𝔍,totient_prime → 𝔎,pow_le_pow_iff_left → 𝔓,le_mul_of_pos_right → 𝔔,totient_dvd_of_dvd → 𝔗,cast_nonneg → 𝔘,prime_two → 𝔡,pos_of_ne_zero → 𝔣,cast_sub → 𝔦,gcd_dvd_left → 𝔩,coprime_comm → 𝔪,le_zero → 𝔭,dvd_gcd → 𝔮,recOnPosPrimePosCoprime → 𝔱,mul_lt_mul_of_pos_right → 𝔲,coprime_div_gcd_div_gcd → 𝔳,reduceSub → 𝔵,gcd_pos_of_pos_left → 𝔾,le_succ → 𝕆,cast_le → 𝕊,pow_lt_pow_right → 𝕌,one_mem_divisors → 𝕍,lt_mul_div_succ → 𝕐,coprime_of_dvd' → 𝕒,sub_le → 𝕔,sub_add_cancel → 𝕕,gcd_dvd_right → 𝕖,le_add_right → 𝕟,dvd_add_left → 𝕠,pow_dvd_pow → 𝕢,gcd_eq_left → 𝕣,cast_ofNat → 𝕦,cast_prod → 𝕪,add_assoc → 𝕫,cast_pos → 𝕮,cast_one → 𝕯,cast_mul → 𝕰,zero_le → 𝕱,cast_lt → 𝕲
open Nat.Prime renaming factorization_pos_of_dvd → 𝓏
open Real renaming log → 𝒦,exp → 𝓍,log_pow → 𝓜,log_pos → 𝓿,log_le_log → 𝔖,add_one_le_exp → 𝔞,log_nonneg → 𝔯,exp_le_exp → 𝕞,exp_sum → 𝕧,exp_log → 𝕨,exp_add → 𝕩,sqrt → 𝕴,sqrt_sq → 𝖟,log_le_sub_one_of_pos → Ā,exp_neg → ā,exp_nat_mul → Ă
open Set renaming InjOn → 𝔨,MapsTo → 𝕳
open ZMod renaming natCast_eq_zero_iff → 𝓃,val_natCast_of_lt → 𝔸,coe_unitOfCoprime → 𝔹,natCast_zmod_val → 𝕃,val → 𝕡,val_lt → 𝕬,val_injective → 𝖜,unitOfCoprime → 𝖝,chineseRemainder → 𝖞


/-!
# Erdos Problem 694 (Infinitely Many Unique Totient Fibres)

We prove Erdos's 1958 theorem (`Erdos694.erdos_694.variants.inf_unique`): if there exists `n > 0`
whose totient fibre `{m | Nat.totient m = n}` is a singleton, then there are infinitely many such
integers.
-/

namespace Erdos694InfUnique

open Finset Real Nat
open scoped ArithmeticFunction.Moebius Chebyshev Topology

noncomputable section

/- ## Part 1: Fundamental Selberg Upper Bound on `BoundingSieve` -/

private lemma moebius_sq_cast_of_squarefree {m : ℕ} (hm : Squarefree m) :
    ((μ m : ℝ)) ^ 2 = 1 := by
  exact_mod_cast 𝕚                                                  hm

private lemma abs_moebius_cast_of_squarefree {m : ℕ} (hm : Squarefree m) :
    |(μ m : ℝ)| = 1 := by
  exact_mod_cast 𝕝                                                   hm

private lemma sum_div_moebius_eq_ite {t : ℕ} :
    (∑ k ∈ t.divisors, (μ (t / k) : ℝ)) = if t = 1 then 1 else 0 := by
  have h1 : (∑ k ∈ t.divisors, (μ (t / k) : ℝ)) =
      ((𝔜                       : ArithmeticFunction ℝ) * (μ : ArithmeticFunction ℝ)) t := by
    rw [𝕙                           , Nat.sum_divisorsAntidiagonal (f := fun x y =>
      (𝔜                       : ArithmeticFunction ℝ) x * (μ : ArithmeticFunction ℝ) y)]
    refine 𝒳                rfl fun k hk => ?_
    have hk0 : k ≠ 0 := (𝒶                       hk).ne'
    simp [hk0]
  rw [h1, 𝕜                                          ]
  simp [𝕘                           ]

private def selbergDz (s : BoundingSieve) (z : ℝ) : Finset ℕ :=
  s.prodPrimes.divisors.filter (fun l : ℕ => (l : ℝ) ≤ z)

private def selbergSum (s : BoundingSieve) (z : ℝ) : ℝ :=
  ∑ l ∈ selbergDz s z, s.selbergTerms l

private lemma one_mem_selbergDz (s : BoundingSieve) {z : ℝ} (hz : 1 ≤ z) :
    1 ∈ selbergDz s z := by
  simp [selbergDz, s.prodPrimes_ne_zero, hz]

private lemma one_le_selbergSum (s : BoundingSieve) {z : ℝ} (hz : 1 ≤ z) :
    1 ≤ selbergSum s z := by
  have h1 : (1 : ℝ) = s.selbergTerms 1 := s.selbergTerms_isMultiplicative.map_one.symm
  rw [h1, selbergSum]
  refine 𝕿                    (fun l hl => ?_) (one_mem_selbergDz s hz)
  have hlP : l ∣ s.prodPrimes := 𝒰                       (𝒜.mp                 hl).1
  exact (s.selbergTerms_pos hlP).le

private lemma selbergSum_pos (s : BoundingSieve) {z : ℝ} (hz : 1 ≤ z) :
    0 < selbergSum s z :=
  lt_of_lt_of_le zero_lt_one (one_le_selbergSum s hz)

private def selbergY (s : BoundingSieve) (z : ℝ) (l : ℕ) : ℝ :=
  if l ∈ selbergDz s z then (μ l : ℝ) * s.selbergTerms l / selbergSum s z else 0

private def selbergW (s : BoundingSieve) (z : ℝ) (d : ℕ) : ℝ :=
  if d ∈ s.prodPrimes.divisors then
    (s.nu d)⁻¹ * ∑ m ∈ (s.prodPrimes / d).divisors, (μ m : ℝ) * selbergY s z (d * m)
  else 0

private lemma selbergW_one (s : BoundingSieve) {z : ℝ} (hz : 1 ≤ z) :
    selbergW s z 1 = 1 := by
  have hP0 : s.prodPrimes ≠ 0 := s.prodPrimes_ne_zero
  have hS0 : selbergSum s z ≠ 0 := (selbergSum_pos s hz).ne'
  have h1mem : 1 ∈ s.prodPrimes.divisors := 𝕍.mpr                    hP0
  rw [selbergW, if_pos h1mem, s.nu_mult.map_one, inv_one, one_mul, Nat.div_one]
  have hsub : selbergDz s z ⊆ s.prodPrimes.divisors := 𝓔                    _ _
  have hsum : (∑ m ∈ s.prodPrimes.divisors, (μ m : ℝ) * selbergY s z (1 * m)) =
      ∑ m ∈ selbergDz s z, s.selbergTerms m / selbergSum s z := by
    rw [← 𝔃                 hsub]
    · refine 𝒳                rfl fun m hm => ?_
      have hmsq : Squarefree m :=
        s.squarefree_of_mem_divisors_prodPrimes (hsub hm)
      simp only [one_mul, selbergY, if_pos hm]
      calc (μ m : ℝ) * ((μ m : ℝ) * s.selbergTerms m / selbergSum s z)
        _ = ((μ m : ℝ) ^ 2) * s.selbergTerms m / selbergSum s z := by ring
        _ = s.selbergTerms m / selbergSum s z := by rw [moebius_sq_cast_of_squarefree hmsq, one_mul]
    · intro m _ hmnot
      simp [selbergY, hmnot]
  rw [hsum, ← 𝕗             ]
  exact div_self hS0

private lemma sum_nu_mul_selbergW (s : BoundingSieve) (z : ℝ) {l : ℕ}
    (hl : l ∈ s.prodPrimes.divisors) :
    (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergW s z d else 0) =
      selbergY s z l := by
  have hP0 : s.prodPrimes ≠ 0 := s.prodPrimes_ne_zero
  have hlP : l ∣ s.prodPrimes := 𝒰                       hl
  have hl0 : l ≠ 0 := (𝒶                       hl).ne'
  set Q := s.prodPrimes / l with hQ_def
  have hQ0 : Q ≠ 0 := by
    intro h
    have : s.prodPrimes = l * Q := (𝒬                   hlP).symm
    rw [h, mul_zero] at this
    exact hP0 this
  have hbij : (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergW s z d else 0) =
      ∑ k ∈ Q.divisors, ∑ m ∈ (Q / k).divisors, (μ m : ℝ) * selbergY s z (l * (k * m)) := by
    rw [← 𝔄                ]
    refine 𝕓                (fun d => d / l) (fun k => l * k) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      simp only [𝒜                , 𝓆               ] at hd ⊢
      refine ⟨?_, hQ0⟩
      have hdP : d ∣ s.prodPrimes := hd.1.1
      have hdl : d = l * (d / l) := (𝒬                   hd.2).symm
      have hPQ : s.prodPrimes = l * Q := (𝒬                   hlP).symm
      have hdvd : l * (d / l) ∣ l * Q := by rwa [← hdl, ← hPQ]
      exact (mul_dvd_mul_iff_left hl0).mp hdvd
    · intro k hk
      simp only [𝒜                , 𝓆               ] at hk ⊢
      refine ⟨⟨?_, hP0⟩, dvd_mul_right l k⟩
      have hPQ : s.prodPrimes = l * Q := (𝒬                   hlP).symm
      rw [hPQ]
      exact mul_dvd_mul_left l hk.1
    · intro d hd
      simp only [𝒜                ] at hd
      exact 𝒬                   hd.2
    · intro k _
      exact 𝓗                       k (𝔣                  hl0)
    · intro d hd
      simp only [𝒜                ] at hd
      have hdP : d ∣ s.prodPrimes := 𝒰                       hd.1
      have hnu0 : s.nu d ≠ 0 := s.nu_ne_zero hdP
      have hdl : l * (d / l) = d := 𝒬                   hd.2
      have hQdiv : s.prodPrimes / d = Q / (d / l) := by
        rw [hQ_def, Nat.div_div_eq_div_mul, hdl]
      rw [selbergW, if_pos hd.1, ← mul_assoc, mul_inv_cancel₀ hnu0, one_mul, hQdiv]
      refine 𝒳                rfl fun m _ => ?_
      rw [← mul_assoc, hdl]
  rw [hbij]
  have hswap : (∑ k ∈ Q.divisors, ∑ m ∈ (Q / k).divisors,
        (μ m : ℝ) * selbergY s z (l * (k * m))) =
      ∑ t ∈ Q.divisors, selbergY s z (l * t) * (∑ k ∈ t.divisors, (μ (t / k) : ℝ)) := by
    rw [𝕎                ]
    symm
    simp_rw [𝓁             ]
    rw [𝕎                ]
    refine 𝕓                (fun p => ⟨p.2, p.1 / p.2⟩) (fun p => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨t, k⟩ htk
      simp only [𝓱               , 𝓆               ] at htk ⊢
      have htQ : t ∣ Q := htk.1.1
      have hkt : k ∣ t := htk.2.1
      have ht0 : t ≠ 0 := htk.2.2
      have hk0 : k ≠ 0 := by
        intro h0
        rw [h0] at hkt
        exact ht0 (zero_dvd_iff.mp hkt)
      have htk_eq : k * (t / k) = t := 𝒬                   hkt
      have hkQ : k ∣ Q := hkt.trans htQ
      have hQ_eq : Q = k * (Q / k) := (𝒬                   hkQ).symm
      have hQk_ne : Q / k ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hQ_eq
        exact hQ0 hQ_eq
      refine ⟨⟨hkQ, hQ0⟩, ?_, hQk_ne⟩
      have hdvd : k * (t / k) ∣ k * (Q / k) := by rwa [htk_eq, ← hQ_eq]
      exact (mul_dvd_mul_iff_left hk0).mp hdvd
    · rintro ⟨k, m⟩ hkm
      simp only [𝓱               , 𝓆               ] at hkm ⊢
      have hkQ : k ∣ Q := hkm.1.1
      have hmQk : m ∣ Q / k := hkm.2.1
      have hQk0 : Q / k ≠ 0 := hkm.2.2
      have hk_ne : k ≠ 0 := by
        intro h0
        rw [h0] at hkQ
        exact hQ0 (zero_dvd_iff.mp hkQ)
      have hm0 : m ≠ 0 := by
        intro h0
        rw [h0] at hmQk
        exact hQk0 (zero_dvd_iff.mp hmQk)
      have hkm_ne : k * m ≠ 0 := mul_ne_zero hk_ne hm0
      refine ⟨⟨?_, hQ0⟩, dvd_mul_right k m, hkm_ne⟩
      have hQ_eq : Q = k * (Q / k) := (𝒬                   hkQ).symm
      rw [hQ_eq]
      exact mul_dvd_mul_left k hmQk
    · rintro ⟨t, k⟩ htk
      simp only [𝓱               , 𝓆               ] at htk
      ext <;> simp [𝒬                   htk.2.1]
    · rintro ⟨k, m⟩ hkm
      simp only [𝓱               , 𝓆               ] at hkm
      have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkm.1.1 (𝔣                  hQ0)
      ext <;> simp [𝓗                       m hk_pos]
    · rintro ⟨t, k⟩ htk
      simp only [𝓱               , 𝓆               ] at htk
      rw [𝒬                   htk.2.1, mul_comm]
  rw [hswap]
  have hcollapse : (∑ t ∈ Q.divisors, selbergY s z (l * t) *
      (∑ k ∈ t.divisors, (μ (t / k) : ℝ))) =
      ∑ t ∈ Q.divisors, if t = 1 then selbergY s z l else 0 := by
    refine 𝒳                rfl fun t _ => ?_
    rw [sum_div_moebius_eq_ite]
    split_ifs with ht1
    · subst ht1; simp
    · simp
  rw [hcollapse, 𝕹                  Q.divisors 1]
  simp [𝕍.mpr                    hQ0]

private lemma selberg_mainSum_eq (s : BoundingSieve) {z : ℝ} (hz : 1 ≤ z) :
    s.mainSum (BoundingSieve.lambdaSquared (selbergW s z)) = (selbergSum s z)⁻¹ := by
  have hS0 : selbergSum s z ≠ 0 := (selbergSum_pos s hz).ne'
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have h1 : (∑ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ *
        (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergW s z d else 0) ^ 2) =
      ∑ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ * (selbergY s z l) ^ 2 := by
    refine 𝒳                rfl fun l hl => ?_
    rw [sum_nu_mul_selbergW s z hl]
  rw [h1]
  have hsub : selbergDz s z ⊆ s.prodPrimes.divisors := 𝓔                    _ _
  rw [← 𝔃                 hsub]
  · have h2 : (∑ l ∈ selbergDz s z, (s.selbergTerms l)⁻¹ * (selbergY s z l) ^ 2) =
        ∑ l ∈ selbergDz s z, s.selbergTerms l / (selbergSum s z) ^ 2 := by
      refine 𝒳                rfl fun l hl => ?_
      have hlP : l ∣ s.prodPrimes := 𝒰                       (hsub hl)
      have hl_pos : s.selbergTerms l ≠ 0 := (s.selbergTerms_pos hlP).ne'
      have hlsq : Squarefree l := s.squarefree_of_dvd_prodPrimes hlP
      simp only [selbergY, if_pos hl]
      calc (s.selbergTerms l)⁻¹ * ((μ l : ℝ) * s.selbergTerms l / selbergSum s z) ^ 2
        _ = ((μ l : ℝ) ^ 2) * ((s.selbergTerms l)⁻¹ * s.selbergTerms l) *
            s.selbergTerms l / (selbergSum s z) ^ 2 := by ring
        _ = s.selbergTerms l / (selbergSum s z) ^ 2 := by
          rw [moebius_sq_cast_of_squarefree hlsq, inv_mul_cancel₀ hl_pos, one_mul, one_mul]
    rw [h2, ← 𝕗             ]
    change selbergSum s z / (selbergSum s z) ^ 2 = (selbergSum s z)⁻¹
    rw [sq, div_mul_eq_div_div, div_self hS0, one_div]
  · intro l _ hlnot
    simp [selbergY, hlnot]

private lemma selbergW_eq_zero_of_gt (s : BoundingSieve) {z : ℝ} {d : ℕ} (hd : z < (d : ℝ)) :
    selbergW s z d = 0 := by
  by_cases hdP : d ∈ s.prodPrimes.divisors
  · rw [selbergW, if_pos hdP]
    suffices (∑ m ∈ (s.prodPrimes / d).divisors, (μ m : ℝ) * selbergY s z (d * m)) = 0 by
      rw [this, mul_zero]
    refine 𝔟                  fun m hm => ?_
    have hm_pos : 1 ≤ m := 𝒶                       hm
    have hdm_gt : z < ((d * m : ℕ) : ℝ) := by
      calc z < (d : ℝ) := hd
        _ = (d : ℝ) * 1 := (mul_one _).symm
        _ ≤ (d : ℝ) * (m : ℝ) := by gcongr; exact_mod_cast hm_pos
        _ = ((d * m : ℕ) : ℝ) := by push_cast; rfl
    have hnot : d * m ∉ selbergDz s z := fun hmem =>
      not_le.mpr hdm_gt (𝒜.mp                 hmem).2
    simp [selbergY, hnot]
  · simp [selbergW, hdP]

private lemma abs_selbergW_le_one (s : BoundingSieve) {z : ℝ} (hz : 1 ≤ z) (d : ℕ) :
    |selbergW s z d| ≤ 1 := by
  by_cases hd_mem : d ∈ s.prodPrimes.divisors
  · have hdP : d ∣ s.prodPrimes := 𝒰                       hd_mem
    have hPsq : Squarefree s.prodPrimes := s.prodPrimes_squarefree
    have hdsq : Squarefree d := s.squarefree_of_dvd_prodPrimes hdP
    have hd_pos : 0 < d := 𝒶                       hd_mem
    have hPd_eq : d * (s.prodPrimes / d) = s.prodPrimes := 𝒬                   hdP
    have hcop_Pd : d.Coprime (s.prodPrimes / d) :=
      Nat.coprime_of_squarefree_mul (hPd_eq.symm ▸ hPsq)
    have hS_pos : 0 < selbergSum s z := selbergSum_pos s hz
    have hnu_pos : 0 < s.nu d := s.nu_pos_of_dvd_prodPrimes hdP
    set M := ((s.prodPrimes / d).divisors).filter (fun m : ℕ => d * m ∈ selbergDz s z)
    have hw_eq : selbergW s z d =
        (μ d : ℝ) * ((s.nu d)⁻¹ * s.selbergTerms d *
          (∑ m ∈ M, s.selbergTerms m) / selbergSum s z) := by
      rw [selbergW, if_pos hd_mem]
      have hsub : M ⊆ (s.prodPrimes / d).divisors := 𝓔                    _ _
      have hsum : (∑ m ∈ (s.prodPrimes / d).divisors, (μ m : ℝ) * selbergY s z (d * m)) =
          ((μ d : ℝ) * s.selbergTerms d / selbergSum s z) * ∑ m ∈ M, s.selbergTerms m := by
        rw [← 𝔃                 hsub, 𝓁             ]
        · refine 𝒳                rfl fun m hm => ?_
          have hm_mem : m ∈ (s.prodPrimes / d).divisors := (𝒜.mp                 hm).1
          have hm_dz : d * m ∈ selbergDz s z := (𝒜.mp                 hm).2
          have hm_dvd : m ∣ s.prodPrimes / d := 𝒰                       hm_mem
          have hcop_dm : d.Coprime m := hcop_Pd.coprime_dvd_right hm_dvd
          have hmsq : Squarefree m :=
            s.squarefree_of_dvd_prodPrimes (hm_dvd.trans ⟨d, by rw [mul_comm, hPd_eq]⟩)
          have hmu_mul : (μ (d * m) : ℝ) = (μ d : ℝ) * (μ m : ℝ) := by
            exact_mod_cast 𝕛.map_mul_of_coprime                                           hcop_dm
          have hg_mul : s.selbergTerms (d * m) = s.selbergTerms d * s.selbergTerms m :=
            s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop_dm
          simp only [selbergY, if_pos hm_dz, hmu_mul, hg_mul]
          calc (μ m : ℝ) * ((μ d : ℝ) * (μ m : ℝ) *
                (s.selbergTerms d * s.selbergTerms m) / selbergSum s z)
            _ = (μ d : ℝ) * ((μ m : ℝ) ^ 2) *
                (s.selbergTerms d * s.selbergTerms m) / selbergSum s z := by ring
            _ = ((μ d : ℝ) * s.selbergTerms d / selbergSum s z) * s.selbergTerms m := by
              rw [moebius_sq_cast_of_squarefree hmsq]; ring
        · intro m hmdiv hmnot
          have hnotdz : d * m ∉ selbergDz s z := fun h => hmnot (𝒜.mpr                 ⟨hmdiv, h⟩)
          simp [selbergY, hnotdz]
      rw [hsum]
      ring
    rw [hw_eq, abs_mul, abs_moebius_cast_of_squarefree hdsq, one_mul]
    have hnonneg : 0 ≤ (s.nu d)⁻¹ * s.selbergTerms d *
        (∑ m ∈ M, s.selbergTerms m) / selbergSum s z := by
      refine div_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hnu_pos.le)
        (s.selbergTerms_pos hdP).le) ?_) hS_pos.le
      refine 𝓒                 fun m hm => ?_
      have hm_dvd : m ∣ s.prodPrimes / d := 𝒰                       (𝒜.mp                 hm).1
      exact (s.selbergTerms_pos (hm_dvd.trans ⟨d, by rw [mul_comm, hPd_eq]⟩)).le
    rw [abs_of_nonneg hnonneg, div_le_one hS_pos]
    have hid : (s.nu d)⁻¹ * s.selbergTerms d = ∑ a ∈ d.divisors, s.selbergTerms a := by
      rw [mul_comm, ← s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP,
        ← 𝔄                , Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hdP]
    rw [hid, 𝓢             ]
    simp_rw [𝓁             ]
    rw [← 𝕸                  ]
    have hprod_eq : (∑ p ∈ d.divisors ×ˢ M, s.selbergTerms p.1 * s.selbergTerms p.2) =
        ∑ p ∈ d.divisors ×ˢ M, s.selbergTerms (p.1 * p.2) := by
      refine 𝒳                rfl fun p hp => ?_
      have ha : p.1 ∣ d := 𝒰                       (𝒵.mp                  hp).1
      have hm : p.2 ∣ s.prodPrimes / d :=
        𝒰                       (𝒜.mp                 (𝒵.mp                  hp).2).1
      exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime
        ((hcop_Pd.coprime_dvd_left ha).coprime_dvd_right hm)).symm
    rw [hprod_eq]
    have hinj : 𝔨         (fun p : ℕ × ℕ => p.1 * p.2) ↑(d.divisors ×ˢ M) := by
      rintro ⟨a1, m1⟩ h1 ⟨a2, m2⟩ h2 (heq : a1 * m1 = a2 * m2)
      rcases 𝒵.mp                  (𝒻.mp              h1) with ⟨ha1_mem, hm1_mem⟩
      rcases 𝒵.mp                  (𝒻.mp              h2) with ⟨ha2_mem, hm2_mem⟩
      have ha1 : a1 ∣ d := 𝒰                       ha1_mem
      have ha2 : a2 ∣ d := 𝒰                       ha2_mem
      have hm1 : m1 ∣ s.prodPrimes / d := 𝒰                       (𝒜.mp                 hm1_mem).1
      have hm2 : m2 ∣ s.prodPrimes / d := 𝒰                       (𝒜.mp                 hm2_mem).1
      have hc1 : d.Coprime m1 := hcop_Pd.coprime_dvd_right hm1
      have hc2 : d.Coprime m2 := hcop_Pd.coprime_dvd_right hm2
      have hg1 : (a1 * m1).gcd d = a1 := by
        rw [mul_comm, hc1.symm.gcd_mul_left_cancel, 𝕣               ha1]
      have hg2 : (a2 * m2).gcd d = a2 := by
        rw [mul_comm, hc2.symm.gcd_mul_left_cancel, 𝕣               ha2]
      have ha_eq : a1 = a2 := by rw [← hg1, heq, hg2]
      subst ha_eq
      have ha1_pos : 0 < a1 := 𝒶                       ha1_mem
      exact Prod.ext rfl (𝓌                         ha1_pos heq)
    rw [← 𝔏                (f := s.selbergTerms) hinj]
    refine 𝒪                                     ?_ fun l hl _ => ?_
    · intro l hl
      rcases 𝓐.mp                hl with ⟨⟨a, m⟩, ham, rfl⟩
      rcases 𝒵.mp                  ham with ⟨ha_div, hm_M⟩
      have ha_dvd : a ∣ d := 𝒰                       ha_div
      have hm_dvd : m ∣ s.prodPrimes / d := 𝒰                       (𝒜.mp                 hm_M).1
      have hdm_dz : d * m ∈ selbergDz s z := (𝒜.mp                 hm_M).2
      have ham_dvd : a * m ∣ s.prodPrimes := by
        rw [← hPd_eq]
        exact mul_dvd_mul ha_dvd hm_dvd
      have ha_le : a ≤ d := 𝒾             hd_pos ha_dvd
      have ham_le_z : ((a * m : ℕ) : ℝ) ≤ z := by
        calc ((a * m : ℕ) : ℝ) ≤ ((d * m : ℕ) : ℝ) := by exact_mod_cast 𝒲                    m ha_le
          _ ≤ z := (𝒜.mp                 hdm_dz).2
      exact 𝒜.mpr                 ⟨𝓆.mpr                ⟨ham_dvd, s.prodPrimes_ne_zero⟩, ham_le_z⟩
    · exact (s.selbergTerms_pos (𝒰                       (𝒜.mp                 hl).1)).le
  · simp [selbergW, hd_mem]

private lemma siftedSum_le_selberg (s : BoundingSieve) {z : ℝ} (hz : 1 ≤ z) :
    s.siftedSum ≤ s.totalMass / selbergSum s z +
      ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z ^ 2),
        (d : ℝ) ^ 2 * |s.rem d| := by
  have hupper : BoundingSieve.IsUpperMoebius (BoundingSieve.lambdaSquared (selbergW s z)) :=
    BoundingSieve.upperMoebius_lambdaSquared _ (selbergW_one s hz)
  have hbase := s.siftedSum_le_mainSum_errSum_of_upperMoebius _ hupper
  rw [selberg_mainSum_eq s hz, ← div_eq_mul_inv] at hbase
  refine hbase.trans (add_le_add_right ?_ _)
  rw [BoundingSieve.errSum]
  set D2 := s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z ^ 2)
  have hvanish : (∑ d ∈ s.prodPrimes.divisors,
        |BoundingSieve.lambdaSquared (selbergW s z) d| * |s.rem d|) =
      ∑ d ∈ D2, |BoundingSieve.lambdaSquared (selbergW s z) d| * |s.rem d| := by
    symm
    refine 𝔃                 (𝓔                    _ _) fun d hd hdnot => ?_
    have hgt : z ^ 2 < (d : ℝ) := not_le.mp fun hle => hdnot (𝒜.mpr                 ⟨hd, hle⟩)
    suffices BoundingSieve.lambdaSquared (selbergW s z) d = 0 by simp [this]
    rw [BoundingSieve.lambdaSquared]
    refine 𝔟                  fun d1 hd1 => 𝔟                  fun d2 hd2 => ?_
    split_ifs with hlcm
    · have hd1_pos : 0 < d1 := 𝒶                       hd1
      have hd2_pos : 0 < d2 := 𝒶                       hd2
      have hd_le_mul : d ≤ d1 * d2 := by
        rw [hlcm]
        exact 𝒾             (mul_pos hd1_pos hd2_pos) (Nat.lcm_dvd_mul d1 d2)
      have hmul_gt : z ^ 2 < (d1 : ℝ) * (d2 : ℝ) :=
        lt_of_lt_of_le hgt (by exact_mod_cast hd_le_mul)
      by_cases h1 : z < (d1 : ℝ)
      · rw [selbergW_eq_zero_of_gt s h1, zero_mul]
      · have h2 : z < (d2 : ℝ) := by
          by_contra h2not
          have h1le : (d1 : ℝ) ≤ z := not_lt.mp h1
          have h2le : (d2 : ℝ) ≤ z := not_lt.mp h2not
          have hprod_le : (d1 : ℝ) * (d2 : ℝ) ≤ z ^ 2 := by
            rw [sq]
            exact mul_le_mul h1le h2le (𝔘               d2) (by linarith)
          linarith
        rw [selbergW_eq_zero_of_gt s h2, mul_zero]
    · rfl
  rw [hvanish]
  refine 𝒸                 fun d _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [BoundingSieve.lambdaSquared]
  calc |∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
        if d = d1.lcm d2 then selbergW s z d1 * selbergW s z d2 else 0|
    _ ≤ ∑ d1 ∈ d.divisors, |∑ d2 ∈ d.divisors,
        if d = d1.lcm d2 then selbergW s z d1 * selbergW s z d2 else 0| :=
      𝔰                         _ _
    _ ≤ ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
        |if d = d1.lcm d2 then selbergW s z d1 * selbergW s z d2 else 0| :=
      𝒸                 fun _ _ => 𝔰                         _ _
    _ ≤ ∑ _d1 ∈ d.divisors, ∑ _d2 ∈ d.divisors, (1 : ℝ) := by
      refine 𝒸                 fun d1 _ => 𝒸                 fun d2 _ => ?_
      split_ifs
      · rw [abs_mul]
        exact mul_le_one₀ (abs_selbergW_le_one s hz d1) (abs_nonneg _)
          (abs_selbergW_le_one s hz d2)
      · simp
    _ = (#d.divisors : ℝ) ^ 2 := by
      simp [𝓋               , sq]
    _ ≤ (d : ℝ) ^ 2 := by
      gcongr
      exact_mod_cast Nat.card_divisors_le_self d

/- ## Part 2: Elementary Totient, Harmonic, and Dyadic Prime-Reciprocal Estimates -/

private def primesLE (N : ℕ) : Finset ℕ :=
  (𝓘            (N + 1)).filter Nat.Prime

private lemma mem_primesLE {N r : ℕ} : r ∈ primesLE N ↔ r.Prime ∧ r ≤ N := by
  simp only [primesLE, 𝒜                , 𝔥               , Nat.lt_succ_iff, and_comm]

private lemma card_primesLE (N : ℕ) : #(primesLE N) = N.primeCounting := by
  simp [primesLE, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

private lemma one_half_le_log_two : (1 / 2 : ℝ) ≤ 𝒦        2 := by
  have h := 𝔞                   (-𝒦        2)
  rw [ā           , 𝕨            two_pos] at h
  linarith

private lemma odd_le_totient_sq : ∀ m : ℕ, Odd m → m ≤ (𝒞           m) ^ 2 := by
  intro m
  refine 𝔱                           ?_ ?_ ?_ ?_ m
  · intro p e hp he hodd
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      have h2 : 2 ∣ 2 ^ e := dvd_pow_self 2 he.ne'
      obtain ⟨k, hk⟩ := hodd
      omega
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    rw [𝓴                     hp he, mul_pow, ← pow_mul]
    have hp_le : p ≤ (p - 1) ^ 2 := by
      have h1 : 1 ≤ p - 2 := by omega
      nlinarith [𝕕                  hp.one_le]
    have he_le : e - 1 ≤ (e - 1) * 2 := by omega
    calc p ^ e = p ^ (e - 1) * p := by
          rw [← pow_succ, 𝕕                  he]
      _ ≤ p ^ ((e - 1) * 2) * (p - 1) ^ 2 :=
        𝓈              (𝒯                    hp.pos he_le) hp_le
  · intro hodd
    simp at hodd
  · intro _
    simp
  · intro a b _ _ hcop iha ihb hodd
    rcases Nat.odd_mul.mp hodd with ⟨ha_odd, hb_odd⟩
    rw [𝓾               hcop, mul_pow]
    exact 𝓈              (iha ha_odd) (ihb hb_odd)

private lemma self_le_two_mul_totient_sq (k : ℕ) : k ≤ 2 * (𝒞           k) ^ 2 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  set a := k.factorization 2
  set m := k / 2 ^ a
  have hkm : 2 ^ a * m = k := 𝓉                                k 2
  have hnot2 : ¬ 2 ∣ m := 𝓦                    𝔡             hk0
  have hm_odd : Odd m := Nat.not_even_iff_odd.mp (fun he => hnot2 (even_iff_two_dvd.mp he))
  have hcop : (2 ^ a).Coprime m :=
    (𝔡.coprime_iff_not_dvd.mpr             hnot2).pow_left a
  have h2a : 2 ^ a ≤ 2 * (𝒞           (2 ^ a)) ^ 2 := by
    rcases eq_or_ne a 0 with ha0 | ha0
    · rw [ha0]; simp
    · have ha_pos : 0 < a := 𝔣                  ha0
      rw [𝓴                     𝔡             ha_pos]
      simp only [𝔵            , mul_one, ← pow_mul]
      calc 2 ^ a ≤ 2 ^ (1 + (a - 1) * 2) :=
            𝒯                    (by norm_num) (by omega)
        _ = 2 * 2 ^ ((a - 1) * 2) := by rw [pow_add, pow_one]
  calc k = 2 ^ a * m := hkm.symm
    _ ≤ (2 * (𝒞           (2 ^ a)) ^ 2) * (𝒞           m) ^ 2 :=
      𝓈              h2a (odd_le_totient_sq m hm_odd)
    _ = 2 * (𝒞           (2 ^ a) * 𝒞           m) ^ 2 := by ring
    _ = 2 * (𝒞           k) ^ 2 := by rw [← 𝓾               hcop, hkm]

private lemma sum_inv_mul_totient_dyadic_block (j : ℕ) :
    (∑ k ∈ (𝓀          (2 * 4 ^ j) (2 * 4 ^ (j + 1)) : Finset ℕ),
      (1 : ℝ) / ((k : ℝ) * (𝒞           k : ℝ))) ≤ (3 : ℝ) / (2 : ℝ) ^ j := by
  set B : Finset ℕ := 𝓀          (2 * 4 ^ j) (2 * 4 ^ (j + 1))
  have hle : ∀ k ∈ B,
      (1 : ℝ) / ((k : ℝ) * (𝒞           k : ℝ)) ≤
        (1 : ℝ) / ((2 * 4 ^ j : ℝ) * (2 ^ j : ℝ)) := by
    intro k hk
    have hk_ge : 2 * 4 ^ j ≤ k := (𝓪.mp              hk).1
    have hsq : 2 * (2 ^ j) ^ 2 ≤ 2 * (𝒞           k) ^ 2 := by
      calc 2 * (2 ^ j) ^ 2 = 2 * 4 ^ j := by rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
        _ ≤ k := hk_ge
        _ ≤ 2 * (𝒞           k) ^ 2 := self_le_two_mul_totient_sq k
    have htot_sq : (2 ^ j) ^ 2 ≤ (𝒞           k) ^ 2 := by omega
    have htot_ge : 2 ^ j ≤ 𝒞           k := (𝔓                       (by norm_num)).mp htot_sq
    have hpos : (0 : ℝ) < (2 * 4 ^ j : ℝ) * (2 ^ j : ℝ) := by positivity
    refine one_div_le_one_div_of_le hpos ?_
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · exact_mod_cast hk_ge
    · exact_mod_cast htot_ge
  calc (∑ k ∈ B, (1 : ℝ) / ((k : ℝ) * (𝒞           k : ℝ)))
    _ ≤ ∑ _k ∈ B, (1 : ℝ) / ((2 * 4 ^ j : ℝ) * (2 ^ j : ℝ)) := 𝒸                 hle
    _ = ((#B : ℕ) : ℝ) * ((1 : ℝ) / ((2 * 4 ^ j : ℝ) * (2 ^ j : ℝ))) := by
      simp [𝓋               ]
    _ = (3 : ℝ) / (2 : ℝ) ^ j := by
      have hcard : #B = 6 * 4 ^ j := by
        dsimp [B]
        rw [Nat.card_Ico, pow_succ]
        omega
      rw [hcard]
      have h4_eq : ((4 ^ j : ℕ) : ℝ) = ((2 : ℝ) ^ j) ^ 2 := by
        have hnat : 4 ^ j = (2 ^ j) ^ 2 := by
          calc 4 ^ j = (2 ^ 2) ^ j := rfl
            _ = 2 ^ (2 * j) := (pow_mul 2 2 j).symm
            _ = 2 ^ (j * 2) := by rw [mul_comm]
            _ = (2 ^ j) ^ 2 := pow_mul 2 j 2
        exact_mod_cast hnat
      have h20 : (2 : ℝ) ^ j ≠ 0 := by positivity
      push_cast
      rw [show (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 by exact_mod_cast h4_eq]
      field_simp [h20]
      ring

private lemma sum_inv_mul_totient_tail_gen (J N : ℕ) :
    (∑ k ∈ (𝒢          (2 * 4 ^ J + 1) N : Finset ℕ),
      (1 : ℝ) / ((k : ℝ) * (𝒞           k : ℝ))) ≤ (6 : ℝ) / (2 : ℝ) ^ J := by
  let f : ℕ → ℝ := fun k => (1 : ℝ) / ((k : ℝ) * (𝒞           k : ℝ))
  have hM : ∀ M : ℕ,
      (∑ k ∈ (𝓀          (2 * 4 ^ J) (2 * 4 ^ (J + M)) : Finset ℕ), f k) ≤
        ((6 : ℝ) / (2 : ℝ) ^ J) * (1 - (1 / 2 : ℝ) ^ M) := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      have h1 : 2 * 4 ^ J ≤ 2 * 4 ^ (J + m) :=
        𝒴                   2 (𝒯                    (by norm_num) (by omega))
      have h2 : 2 * 4 ^ (J + m) ≤ 2 * 4 ^ (J + (m + 1)) :=
        𝒴                   2 (𝒯                    (by norm_num) (by omega))
      rw [← 𝕾                          f h1 h2]
      have hblk : (∑ k ∈ (𝓀          (2 * 4 ^ (J + m)) (2 * 4 ^ (J + (m + 1))) : Finset ℕ), f k) ≤
          (3 : ℝ) / (2 : ℝ) ^ (J + m) := by
        rw [← 𝕫             J m 1]
        exact sum_inv_mul_totient_dyadic_block (J + m)
      have h2J : (2 : ℝ) ^ J ≠ 0 := by positivity
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      calc (∑ k ∈ (𝓀          (2 * 4 ^ J) (2 * 4 ^ (J + m)) : Finset ℕ), f k) +
            (∑ k ∈ (𝓀          (2 * 4 ^ (J + m)) (2 * 4 ^ (J + (m + 1))) : Finset ℕ), f k)
        _ ≤ ((6 : ℝ) / (2 : ℝ) ^ J) * (1 - (1 / 2 : ℝ) ^ m) + (3 : ℝ) / (2 : ℝ) ^ (J + m) :=
          add_le_add ih hblk
        _ = ((6 : ℝ) / (2 : ℝ) ^ J) * (1 - (1 / 2 : ℝ) ^ (m + 1)) := by
          rw [one_div_pow, one_div_pow, pow_add, pow_succ]
          field_simp [h2J, h2m]
          ring
  have hsub : (𝒢          (2 * 4 ^ J + 1) N : Finset ℕ) ⊆
      𝓀          (2 * 4 ^ J) (2 * 4 ^ (J + N)) := by
    intro k hk
    simp only [𝒩             , 𝓪             ] at hk ⊢
    refine ⟨by omega, ?_⟩
    have hlt : N < 4 ^ N := by
      calc N < 2 ^ N := 𝓊                  
        _ ≤ 4 ^ N := 𝒿                   (by norm_num) N
    have hpow : 4 ^ N ≤ 2 * 4 ^ (J + N) := by
      have hJ_pos : 1 ≤ 2 * 4 ^ J := 𝓎           two_pos (by positivity)
      calc 4 ^ N = 1 * 4 ^ N := (one_mul _).symm
        _ ≤ (2 * 4 ^ J) * 4 ^ N := 𝒲                    _ hJ_pos
        _ = 2 * 4 ^ (J + N) := by rw [pow_add, mul_assoc]
    omega
  change (∑ k ∈ 𝒢          (2 * 4 ^ J + 1) N, f k) ≤ (6 : ℝ) / (2 : ℝ) ^ J
  refine (𝒪                                     hsub fun x _ _ => by dsimp [f]; positivity).trans ?_
  refine (hM N).trans ?_
  have h1 : (0 : ℝ) ≤ ((6 : ℝ) / (2 : ℝ) ^ J) * (1 / 2 : ℝ) ^ N := by positivity
  linarith

private lemma totient_cast_real_eq_mul_prod (D : ℕ) :
    (𝒞           D : ℝ) = (D : ℝ) * ∏ p ∈ D.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have hq := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors D)
  simpa using hq

private lemma prod_one_sub_inv_mul_harmonic_le_coprime_sum (D N : ℕ) (hD : 1 ≤ D) :
    ((𝒞           D : ℝ) / (D : ℝ)) * (∑ w ∈ 𝒢          1 N, (1 : ℝ) / (w : ℝ)) ≤
      ∑ u ∈ (𝒢          1 N).filter (fun u : ℕ => u.Coprime D), (1 : ℝ) / (u : ℝ) := by
  let invR : ℕ → ℝ := fun u => (1 : ℝ) / (u : ℝ)
  have hind : ∀ F : Finset ℕ, (∀ p ∈ F, p.Prime) →
      (∏ p ∈ F, (1 - (p : ℝ)⁻¹)) * (∑ w ∈ 𝒢          1 N, invR w) ≤
        ∑ u ∈ (𝒢          1 N).filter (fun u : ℕ => ∀ p ∈ F, ¬ p ∣ u), invR u := by
    intro F
    induction F using 𝓰                     with
    | empty =>
      intro _
      simp
    | cons p F hpNotMem ih =>
      intro hFprime
      have hp : p.Prime := hFprime p (𝓓                    p F)
      have hF' : ∀ q ∈ F, q.Prime := fun q hq => hFprime q (𝓫                      hq)
      set SF := (𝒢          1 N).filter (fun u : ℕ => ∀ q ∈ F, ¬ q ∣ u)
      have hsplit : (∑ u ∈ SF.filter (fun u => p ∣ u), invR u) +
          (∑ u ∈ SF.filter (fun u => ¬ p ∣ u), invR u) = ∑ u ∈ SF, invR u :=
        𝔛                                    SF (fun u => p ∣ u) invR
      have hdvd_le : (∑ u ∈ SF.filter (fun u => p ∣ u), invR u) ≤
          (p : ℝ)⁻¹ * ∑ v ∈ SF, invR v := by
        have hrew : (∑ u ∈ SF.filter (fun u => p ∣ u), invR u) =
            (p : ℝ)⁻¹ * ∑ u ∈ SF.filter (fun u => p ∣ u), invR (u / p) := by
          rw [𝓁             ]
          refine 𝒳                rfl fun u hu => ?_
          dsimp [invR]
          have hpdvd : p ∣ u := (𝒜.mp                 hu).2
          have hup : (u : ℝ) = (p : ℝ) * ((u / p : ℕ) : ℝ) := by
            exact_mod_cast (𝒬                   hpdvd).symm
          rw [hup]
          field_simp
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hinj : 𝔨         (fun u : ℕ => u / p) ↑(SF.filter (fun u => p ∣ u)) := by
          intro u1 hu1 u2 hu2 heq
          dsimp at heq
          have hd1 : p ∣ u1 := (𝒜.mp                 (𝒻.mp              hu1)).2
          have hd2 : p ∣ u2 := (𝒜.mp                 (𝒻.mp              hu2)).2
          calc u1 = p * (u1 / p) := (𝒬                   hd1).symm
            _ = p * (u2 / p) := by rw [heq]
            _ = u2 := 𝒬                   hd2
        rw [← 𝔏                (f := invR) hinj]
        refine 𝒪                                     ?_ fun x _ _ => by dsimp [invR]; positivity
        intro v hv
        rcases 𝓐.mp                hv with ⟨u, hu, rfl⟩
        rcases 𝒜.mp                 hu with ⟨huSF, hpdvd⟩
        rcases 𝒜.mp                 huSF with ⟨huIcc, huF⟩
        rcases 𝒩.mp              huIcc with ⟨hu1, huN⟩
        have hup_pos : 1 ≤ u / p := by
          rcases hpdvd with ⟨c, rfl⟩
          rw [𝓗                       c hp.pos]
          by_contra hc0
          have hc_eq0 : c = 0 := 𝓅.mp              (not_le.mp hc0)
          rw [hc_eq0, mul_zero] at hu1
          omega
        refine 𝒜.mpr                 ⟨𝒩.mpr              ⟨hup_pos, (𝓖               u p).trans huN⟩, ?_⟩
        intro q hq hqdvd
        exact huF q hq (hqdvd.trans (Nat.div_dvd_of_dvd hpdvd))
      have hstep : (1 - (p : ℝ)⁻¹) * (∑ u ∈ SF, invR u) ≤
          ∑ u ∈ SF.filter (fun u => ¬ p ∣ u), invR u := by
        linarith
      have h1sub_nonneg : 0 ≤ 1 - (p : ℝ)⁻¹ := by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
        linarith
      rw [𝔐               , mul_assoc]
      calc (1 - (p : ℝ)⁻¹) * ((∏ q ∈ F, (1 - (q : ℝ)⁻¹)) * ∑ w ∈ 𝒢          1 N, invR w)
        _ ≤ (1 - (p : ℝ)⁻¹) * (∑ u ∈ SF, invR u) :=
          mul_le_mul_of_nonneg_left (ih hF') h1sub_nonneg
        _ ≤ ∑ u ∈ SF.filter (fun u => ¬ p ∣ u), invR u := hstep
        _ = ∑ u ∈ (𝒢          1 N).filter (fun u : ℕ => ∀ q ∈ 𝓳           p F hpNotMem, ¬ q ∣ u),
              invR u := by
          congr 1
          ext u
          simp only [SF, 𝒜                , 𝖋              , forall_eq_or_imp]
          tauto
  have hD0 : D ≠ 0 := by omega
  have htot : ((𝒞           D : ℝ) / (D : ℝ)) = ∏ p ∈ D.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hD_real : (D : ℝ) ≠ 0 := by exact_mod_cast hD0
    rw [totient_cast_real_eq_mul_prod D, mul_div_cancel_left₀ _ hD_real]
  rw [htot]
  refine (hind D.primeFactors fun p hp => 𝒥                             hp).trans (le_of_eq ?_)
  congr 1
  ext u
  simp only [𝒜                , and_congr_right_iff]
  intro _
  constructor
  · intro h
    refine 𝕒                   fun p hp hpu hpD => ?_
    exact (h p (𝓇.mpr                    ⟨hp, hpD, hD0⟩) hpu).elim
  · intro hcop p hp hpu
    have hp_prime : p.Prime := 𝒥                             hp
    have hpD : p ∣ D := 𝒹                           hp
    have hdvd1 : p ∣ 1 := hcop.gcd_eq_one ▸ 𝔮           hpu hpD
    exact hp_prime.not_dvd_one hdvd1

private lemma pi_four_pow_succ_le (k : ℕ) :
    ((4 ^ (k + 1)).primeCounting : ℝ) ≤ 3 * (4 : ℝ) ^ (k + 1) / ((k : ℝ) + 1) := by
  have hx : (1 : ℝ) < ((4 ^ (k + 1) : ℕ) : ℝ) := by
    have : 1 < 4 ^ (k + 1) := Nat.one_lt_pow (Nat.succ_ne_zero k) (by norm_num)
    exact_mod_cast this
  have hpi := Chebyshev.pi_le_log4_mul_div hx
  rw [Nat.floor_natCast] at hpi
  have h4sq : ((4 ^ (k + 1) : ℕ) : ℝ) = ((2 : ℝ) ^ (k + 1)) ^ 2 := by
    have hnat : 4 ^ (k + 1) = (2 ^ (k + 1)) ^ 2 := by
      calc 4 ^ (k + 1) = (2 ^ 2) ^ (k + 1) := rfl
        _ = 2 ^ (2 * (k + 1)) := (pow_mul 2 2 (k + 1)).symm
        _ = 2 ^ ((k + 1) * 2) := by rw [mul_comm]
        _ = (2 ^ (k + 1)) ^ 2 := pow_mul 2 (k + 1) 2
    exact_mod_cast hnat
  have hsqrt : 𝕴         ((4 ^ (k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by
    rw [h4sq, 𝖟            (by positivity)]
  have hlog2_pos : 0 < 𝒦        2 := lt_of_lt_of_le (by norm_num) one_half_le_log_two
  have hlog4 : 𝒦        4 = 2 * 𝒦        2 := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, 𝓜           ]; ring
  have hlog_sqrt : 𝒦        (𝕴         ((4 ^ (k + 1) : ℕ) : ℝ)) = ((k : ℝ) + 1) * 𝒦        2 := by
    rw [hsqrt, 𝓜           ]; push_cast; ring
  rw [hlog4, hlog_sqrt, hsqrt] at hpi
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hterm1 : 2 * 𝒦        2 * ((4 ^ (k + 1) : ℕ) : ℝ) / (((k : ℝ) + 1) * 𝒦        2) =
      2 * (4 : ℝ) ^ (k + 1) / ((k : ℝ) + 1) := by
    push_cast
    field_simp [hlog2_pos.ne', hk1_pos.ne']
  have hterm2 : (2 : ℝ) ^ (k + 1) ≤ (4 : ℝ) ^ (k + 1) / ((k : ℝ) + 1) := by
    rw [le_div_iff₀ hk1_pos]
    have hk_lt : k + 1 ≤ 2 ^ (k + 1) := 𝓊.le                  
    have hk_real : (k : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hk_lt
    calc (2 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) ≤ (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left hk_real (by positivity)
      _ = ((2 : ℝ) ^ (k + 1)) ^ 2 := (sq _).symm
      _ = (4 : ℝ) ^ (k + 1) := by exact_mod_cast h4sq.symm
  calc ((4 ^ (k + 1)).primeCounting : ℝ)
    _ ≤ 2 * (4 : ℝ) ^ (k + 1) / ((k : ℝ) + 1) + (2 : ℝ) ^ (k + 1) := by rwa [hterm1] at hpi
    _ ≤ 2 * (4 : ℝ) ^ (k + 1) / ((k : ℝ) + 1) + (4 : ℝ) ^ (k + 1) / ((k : ℝ) + 1) := by gcongr
    _ = 3 * (4 : ℝ) ^ (k + 1) / ((k : ℝ) + 1) := by ring

private lemma sum_primesLE_four_pow (K : ℕ) :
    (∑ r ∈ primesLE (4 ^ K), (1 : ℝ) / (r : ℝ)) ≤ 12 * (1 + 𝒦        (K : ℝ)) := by
  let invR : ℕ → ℝ := fun r => (1 : ℝ) / (r : ℝ)
  have hind : ∀ M : ℕ,
      (∑ r ∈ primesLE (4 ^ M), invR r) ≤ 12 * (harmonic M : ℝ) := by
    intro M
    induction M with
    | zero =>
      have hemp : primesLE (4 ^ 0) = ∅ := by
        ext r
        simp only [mem_primesLE, 𝖆                  , iff_false, not_and]
        intro hr
        have := hr.two_le
        omega
      rw [hemp]
      simp
    | succ k ih =>
      set P1 := primesLE (4 ^ (k + 1))
      have hsplit : (∑ r ∈ P1.filter (fun r => r ≤ 4 ^ k), invR r) +
          (∑ r ∈ P1.filter (fun r => ¬ r ≤ 4 ^ k), invR r) = ∑ r ∈ P1, invR r :=
        𝔛                                    P1 (fun r => r ≤ 4 ^ k) invR
      have hfilt1 : P1.filter (fun r => r ≤ 4 ^ k) = primesLE (4 ^ k) := by
        ext r
        simp only [P1, 𝒜                , mem_primesLE]
        refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans ?_⟩, h.2⟩⟩
        exact 𝒯                    (by norm_num) (𝕆           k)
      have hfilt2_le : (∑ r ∈ P1.filter (fun r => ¬ r ≤ 4 ^ k), invR r) ≤
          12 / ((k : ℝ) + 1) := by
        have hterm_le : ∀ r ∈ P1.filter (fun r => ¬ r ≤ 4 ^ k),
            invR r ≤ (4 : ℝ) / (4 : ℝ) ^ (k + 1) := by
          intro r hr
          dsimp [invR]
          have hr_gt : 4 ^ k < r := not_le.mp (𝒜.mp                 hr).2
          have hr_ge : (4 : ℝ) ^ k ≤ (r : ℝ) := by exact_mod_cast hr_gt.le
          calc (1 : ℝ) / (r : ℝ) ≤ (1 : ℝ) / (4 : ℝ) ^ k :=
                one_div_le_one_div_of_le (by positivity) hr_ge
            _ = (4 : ℝ) / (4 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
        have hcard_le : (#(P1.filter (fun r => ¬ r ≤ 4 ^ k)) : ℝ) ≤
            ((4 ^ (k + 1)).primeCounting : ℝ) := by
          have h1 : #(P1.filter (fun r => ¬ r ≤ 4 ^ k)) ≤ #P1 :=
            𝔷                     _ _
          have hP1 : #P1 = (4 ^ (k + 1)).primeCounting := card_primesLE (4 ^ (k + 1))
          exact_mod_cast (hP1 ▸ h1)
        calc (∑ r ∈ P1.filter (fun r => ¬ r ≤ 4 ^ k), invR r)
          _ ≤ ∑ _r ∈ P1.filter (fun r => ¬ r ≤ 4 ^ k), (4 : ℝ) / (4 : ℝ) ^ (k + 1) :=
            𝒸                 hterm_le
          _ = (#(P1.filter (fun r => ¬ r ≤ 4 ^ k)) : ℝ) * ((4 : ℝ) / (4 : ℝ) ^ (k + 1)) := by
            simp [𝓋               ]
          _ ≤ (3 * (4 : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) * ((4 : ℝ) / (4 : ℝ) ^ (k + 1)) :=
            mul_le_mul_of_nonneg_right (hcard_le.trans (pi_four_pow_succ_le k)) (by positivity)
          _ = 12 / ((k : ℝ) + 1) := by
            have h40 : (4 : ℝ) ^ (k + 1) ≠ 0 := by positivity
            field_simp [h40]
            ring
      have hharm : (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + 1 / ((k : ℝ) + 1) := by
        rw [harmonic_succ]
        push_cast
        ring
      rw [← hsplit, hfilt1, hharm, mul_add, mul_one_div]
      exact add_le_add ih hfilt2_le
  exact (hind K).trans (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log K) (by norm_num))

private lemma ratio_div_totient_le_poly (L s D : ℕ) (hs : 1 ≤ s) (hD1 : 1 ≤ D)
    (hD_le : D ≤ 4 ^ (L * 4 ^ s)) :
    (D : ℝ) / (𝒞           D : ℝ) ≤ 𝓍        (24 + 2 * (L : ℝ)) * (s : ℝ) ^ 24 := by
  have htot_pos : 0 < 𝒞           D := 𝓽.mpr               hD1
  have hprod_id : (D : ℝ) / (𝒞           D : ℝ) =
      ∏ r ∈ D.primeFactors, ((r : ℝ) / ((r : ℝ) - 1)) := by
    have hreal := totient_cast_real_eq_mul_prod D
    have hinv : (∏ r ∈ D.primeFactors, (1 - (r : ℝ)⁻¹)) *
        (∏ r ∈ D.primeFactors, ((r : ℝ) / ((r : ℝ) - 1))) = 1 := by
      rw [← 𝓨                      ]
      refine 𝖃                  fun r hr => ?_
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (𝒥                             hr).two_le
      have hr0 : (r : ℝ) ≠ 0 := by linarith
      have hr1 : (r : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hr0, hr1]
    rw [div_eq_iff (by positivity)]
    calc (D : ℝ) = (D : ℝ) * 1 := (mul_one _).symm
      _ = (D : ℝ) * ((∏ r ∈ D.primeFactors, (1 - (r : ℝ)⁻¹)) *
            (∏ r ∈ D.primeFactors, ((r : ℝ) / ((r : ℝ) - 1)))) := by rw [hinv]
      _ = (∏ r ∈ D.primeFactors, ((r : ℝ) / ((r : ℝ) - 1))) * (𝒞           D : ℝ) := by
        rw [hreal]; ring
  rw [hprod_id]
  set F1 := D.primeFactors.filter (fun r => r ≤ 4 ^ s)
  set F2 := D.primeFactors.filter (fun r => ¬ r ≤ 4 ^ s)
  have hsplit : (∏ r ∈ D.primeFactors, ((r : ℝ) / ((r : ℝ) - 1))) =
      (∏ r ∈ F1, ((r : ℝ) / ((r : ℝ) - 1))) * (∏ r ∈ F2, ((r : ℝ) / ((r : ℝ) - 1))) :=
    (𝖂                                      D.primeFactors (fun r => r ≤ 4 ^ s) _).symm
  rw [hsplit]
  have hF1_le : (∏ r ∈ F1, ((r : ℝ) / ((r : ℝ) - 1))) ≤
      𝓍        24 * (s : ℝ) ^ 24 := by
    have hterm : ∀ r ∈ F1, ((r : ℝ) / ((r : ℝ) - 1)) ≤ 𝓍        (2 / (r : ℝ)) := by
      intro r hr
      have hrp : r.Prime := 𝒥                             (𝒜.mp                 hr).1
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrp.two_le
      have hle : (r : ℝ) / ((r : ℝ) - 1) ≤ 2 / (r : ℝ) + 1 := by
        have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
        have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
        rw [div_le_iff₀ hr1_pos]
        field_simp [hr_pos.ne']
        nlinarith
      exact hle.trans (𝔞                   (2 / (r : ℝ)))
    have hsub : F1 ⊆ primesLE (4 ^ s) := by
      intro r hr
      rcases 𝒜.mp                 hr with ⟨hrD, hrs⟩
      exact mem_primesLE.mpr ⟨𝒥                             hrD, hrs⟩
    have hsum_le : (∑ r ∈ F1, 2 / (r : ℝ)) ≤ 24 + 24 * 𝒦        (s : ℝ) := by
      have h1 : (∑ r ∈ F1, 2 / (r : ℝ)) = 2 * ∑ r ∈ F1, (1 : ℝ) / (r : ℝ) := by
        rw [𝓁             ]
        refine 𝒳                rfl fun r _ => by ring
      rw [h1]
      have h2 : (∑ r ∈ F1, (1 : ℝ) / (r : ℝ)) ≤
          ∑ r ∈ primesLE (4 ^ s), (1 : ℝ) / (r : ℝ) :=
        𝒪                                     hsub fun x _ _ => by positivity
      linarith [sum_primesLE_four_pow s]
    calc (∏ r ∈ F1, ((r : ℝ) / ((r : ℝ) - 1)))
      _ ≤ ∏ r ∈ F1, 𝓍        (2 / (r : ℝ)) :=
        𝕄                   (fun r hr => by
          have hr2 : (2 : ℝ) ≤ (r : ℝ) := by
            exact_mod_cast (𝒥                             (𝒜.mp                 hr).1).two_le
          exact div_nonneg (by positivity) (by linarith)) hterm
      _ = 𝓍        (∑ r ∈ F1, 2 / (r : ℝ)) := (𝕧            F1 _).symm
      _ ≤ 𝓍        (24 + 24 * 𝒦        (s : ℝ)) := 𝕞.mpr               hsum_le
      _ = 𝓍        24 * (𝓍        (𝒦        (s : ℝ))) ^ 24 := by
        rw [𝕩           , show (24 : ℝ) * 𝒦        (s : ℝ) = ((24 : ℕ) : ℝ) * 𝒦        (s : ℝ) by norm_num,
          Ă               ]
      _ = 𝓍        24 * (s : ℝ) ^ 24 := by
        have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
        rw [𝕨            hs_pos]
  have hF2_le : (∏ r ∈ F2, ((r : ℝ) / ((r : ℝ) - 1))) ≤ 𝓍        (2 * (L : ℝ)) := by
    have hcard_D : #D.primeFactors ≤ 2 * L * 4 ^ s := by
      have h2pow : 2 ^ (#D.primeFactors) ≤ D := by
        calc 2 ^ (#D.primeFactors) = ∏ _r ∈ D.primeFactors, 2 := by simp
          _ ≤ ∏ r ∈ D.primeFactors, r :=
            𝓶                    fun r hr => (𝒥                             hr).two_le
          _ ≤ D := 𝒾             hD1 (𝔉                         D)
      have h4eq : 4 ^ (L * 4 ^ s) = 2 ^ (2 * L * 4 ^ s) := by
        calc 4 ^ (L * 4 ^ s) = (2 ^ 2) ^ (L * 4 ^ s) := rfl
          _ = 2 ^ (2 * (L * 4 ^ s)) := (pow_mul 2 2 (L * 4 ^ s)).symm
          _ = 2 ^ (2 * L * 4 ^ s) := by rw [mul_assoc]
      have hpow_le : 2 ^ (#D.primeFactors) ≤ 2 ^ (2 * L * 4 ^ s) :=
        h2pow.trans (h4eq ▸ hD_le)
      exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hpow_le
    have hcard_F2 : (#F2 : ℝ) ≤ (2 * L * 4 ^ s : ℕ) := by
      exact_mod_cast (𝔷                     _ _).trans hcard_D
    have hterm2 : ∀ r ∈ F2, ((r : ℝ) / ((r : ℝ) - 1)) ≤ 𝓍        (1 / (4 : ℝ) ^ s) := by
      intro r hr
      have hrp : r.Prime := 𝒥                             (𝒜.mp                 hr).1
      have hr_gt : 4 ^ s < r := not_le.mp (𝒜.mp                 hr).2
      have hr1_nat : 4 ^ s ≤ r - 1 := Nat.le_sub_one_of_lt hr_gt
      have hr1_ge : (4 : ℝ) ^ s ≤ (r : ℝ) - 1 := by
        have hcast : ((4 ^ s : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hr1_nat
        simpa [𝔦            hrp.one_le] using hcast
      have h1 : (r : ℝ) / ((r : ℝ) - 1) = 1 / ((r : ℝ) - 1) + 1 := by
        have : (r : ℝ) - 1 ≠ 0 := by
          have : (1 : ℝ) ≤ (4 : ℝ) ^ s := one_le_pow₀ (by norm_num)
          linarith
        field_simp [this]
        ring
      rw [h1]
      have h2 : 1 / ((r : ℝ) - 1) + 1 ≤ 1 / (4 : ℝ) ^ s + 1 := by
        have := one_div_le_one_div_of_le (by positivity) hr1_ge
        linarith
      exact h2.trans (𝔞                   (1 / (4 : ℝ) ^ s))
    calc (∏ r ∈ F2, ((r : ℝ) / ((r : ℝ) - 1)))
      _ ≤ ∏ _r ∈ F2, 𝓍        (1 / (4 : ℝ) ^ s) :=
        𝕄                   (fun r hr => by
          have hr2 : (2 : ℝ) ≤ (r : ℝ) := by
            exact_mod_cast (𝒥                             (𝒜.mp                 hr).1).two_le
          exact div_nonneg (by positivity) (by linarith)) hterm2
      _ = 𝓍        ((#F2 : ℝ) * (1 / (4 : ℝ) ^ s)) := by
        rw [← 𝕧           , 𝓋               , nsmul_eq_mul]
      _ ≤ 𝓍        (2 * (L : ℝ)) := by
        refine 𝕞.mpr               ?_
        calc (#F2 : ℝ) * (1 / (4 : ℝ) ^ s)
          _ ≤ ((2 * L * 4 ^ s : ℕ) : ℝ) * (1 / (4 : ℝ) ^ s) :=
            mul_le_mul_of_nonneg_right hcard_F2 (by positivity)
          _ = 2 * (L : ℝ) := by
            push_cast
            have h40 : (4 : ℝ) ^ s ≠ 0 := by positivity
            field_simp [h40]
  calc (∏ r ∈ F1, ((r : ℝ) / ((r : ℝ) - 1))) * (∏ r ∈ F2, ((r : ℝ) / ((r : ℝ) - 1)))
    _ ≤ (𝓍        24 * (s : ℝ) ^ 24) * 𝓍        (2 * (L : ℝ)) :=
      mul_le_mul hF1_le hF2_le (𝖁                  fun r hr => by
        have hr2 : (2 : ℝ) ≤ (r : ℝ) := by
          exact_mod_cast (𝒥                             (𝒜.mp                 hr).1).two_le
        exact div_nonneg (by positivity) (by linarith)) (by positivity)
    _ = 𝓍        (24 + 2 * (L : ℝ)) * (s : ℝ) ^ 24 := by
      rw [𝕩           ]; ring

private lemma sum_geom_inv_le (r M : ℕ) (hr : 2 ≤ r) :
    (∑ e ∈ 𝒢          1 M, (1 : ℝ) / (r : ℝ) ^ e) ≤ (1 : ℝ) / ((r : ℝ) - 1) := by
  have hr_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  rw [le_div_iff₀ hr1_pos]
  have hident : ∀ k : ℕ, ((∑ e ∈ 𝒢          1 k, (1 : ℝ) / (r : ℝ) ^ e) * ((r : ℝ) - 1)) =
      1 - (1 : ℝ) / (r : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ j ihj =>
      rw [𝔴                       (Nat.le_add_left 1 j), add_mul, ihj, pow_succ]
      have hr0 : (r : ℝ) ≠ 0 := by linarith
      field_simp [hr0]
      ring
  rw [hident M]
  have : (0 : ℝ) ≤ (1 : ℝ) / (r : ℝ) ^ M := by positivity
  linarith

private lemma sum_inv_bounded_omega_le (M R : ℕ) :
    (∑ z ∈ (𝒢          1 M).filter (fun z : ℕ => #z.primeFactors ≤ R), (1 : ℝ) / (z : ℝ)) ≤
      (1 + ∑ r ∈ primesLE M, (2 : ℝ) / (r : ℝ)) ^ R := by
  let invR : ℕ → ℝ := fun z => (1 : ℝ) / (z : ℝ)
  set S := ∑ r ∈ primesLE M, (2 : ℝ) / (r : ℝ)
  have hS_nonneg : 0 ≤ S := 𝓒                 fun r _ => by positivity
  induction R with
  | zero =>
    have hsub : (𝒢          1 M).filter (fun z : ℕ => #z.primeFactors ≤ 0) ⊆ {1} := by
      intro z hz
      simp only [𝒜                , 𝒩             , 𝓣                   ] at hz ⊢
      have hcard0 : z.primeFactors = ∅ := 𝖕.mp                   (𝔭.mp           hz.2)
      by_contra hz1
      have hz_gt1 : 1 < z := by omega
      exact 𝓸                        (𝓧.mpr                         hz_gt1) hcard0
    calc (∑ z ∈ (𝒢          1 M).filter (fun z : ℕ => #z.primeFactors ≤ 0), invR z)
      _ ≤ ∑ z ∈ ({1} : Finset ℕ), invR z :=
        𝒪                                     hsub fun x _ _ => by dsimp [invR]; positivity
      _ = 1 := by simp [invR]
      _ = (1 + S) ^ 0 := by simp
  | succ k ih =>
    set A := (𝒢          1 M).filter (fun z : ℕ => #z.primeFactors ≤ k)
    set B := (𝒢          1 M).filter (fun z : ℕ => #z.primeFactors = k + 1)
    have hunion : (𝒢          1 M).filter (fun z : ℕ => #z.primeFactors ≤ k + 1) = A ∪ B := by
      ext z
      simp only [A, B, 𝖈               , 𝒜                ]
      exact ⟨fun ⟨h1, h2⟩ => (Nat.le_succ_iff.mp h2).imp (fun h => ⟨h1, h⟩) (fun h => ⟨h1, h⟩),
        fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, Nat.le_succ_of_le h2⟩)
          (fun ⟨h1, h2⟩ => ⟨h1, h2.le⟩)⟩
    have hdisj : Disjoint A B := by
      rw [𝕂                   ]
      intro z hzA hzB
      have h1 := (𝒜.mp                 hzA).2
      have h2 := (𝒜.mp                 hzB).2
      omega
    change (∑ z ∈ (𝒢          1 M).filter (fun z : ℕ => #z.primeFactors ≤ k + 1), invR z) ≤ _
    rw [hunion, 𝕶                hdisj]
    set T := (primesLE M ×ˢ 𝒢          1 M) ×ˢ A
    let mulMap : (ℕ × ℕ) × ℕ → ℕ := fun p => p.1.1 ^ p.1.2 * p.2
    have hB_sub : B ⊆ T.image mulMap := by
      intro z hzB
      rcases 𝒜.mp                 hzB with ⟨hzIcc, hzcard⟩
      rcases 𝒩.mp              hzIcc with ⟨hz1, hzM⟩
      have hz0 : z ≠ 0 := by omega
      set r := z.minFac
      have hrp : r.Prime := Nat.minFac_prime (by
        intro h
        subst h
        simp at hzcard)
      have hrdvd : r ∣ z := Nat.minFac_dvd z
      set e := z.factorization r
      set w := z / r ^ e
      have he_pos : 1 ≤ e := 𝓏                                  hrp hz0 hrdvd
      have hrew : r ^ e * w = z := 𝓉                                z r
      have he_le_M : e ≤ M := by
        have h1 : e < 2 ^ e := 𝓊                  
        have h2 : 2 ^ e ≤ r ^ e := 𝒿                   hrp.two_le e
        have h3 : r ^ e ≤ z := 𝒾             hz1 ⟨w, hrew.symm⟩
        omega
      have hw_pos : 1 ≤ w := by
        by_contra hw0
        have hw_eq0 : w = 0 := 𝓅.mp              (not_le.mp hw0)
        rw [hw_eq0, mul_zero] at hrew
        exact hz0 hrew.symm
      have hw_le_M : w ≤ M := (𝓖               z (r ^ e)).trans hzM
      have hnot_r_w : ¬ r ∣ w := 𝓦                    hrp hz0
      have hpf_z : z.primeFactors = (r ^ e).primeFactors ∪ w.primeFactors := by
        rw [← hrew, 𝓻                    (pow_ne_zero e hrp.ne_zero) (by omega)]
      have hpf_re : (r ^ e).primeFactors = {r} :=
        𝔇                          (by omega) hrp
      have hr_not_w : r ∉ w.primeFactors := fun hmem => hnot_r_w (𝒹                           hmem)
      have hw_card : #w.primeFactors = k := by
        rw [hpf_z, hpf_re, 𝔑                     , 𝓺                            hr_not_w] at hzcard
        omega
      have hr_le_M : r ≤ M := (𝒾             hz1 hrdvd).trans hzM
      refine 𝓐.mpr                ⟨((r, e), w), ?_, hrew⟩
      refine 𝒵.mpr                  ⟨𝒵.mpr                 
        ⟨mem_primesLE.mpr ⟨hrp, hr_le_M⟩, 𝒩.mpr              ⟨he_pos, he_le_M⟩⟩,
        𝒜.mpr                 ⟨𝒩.mpr              ⟨hw_pos, hw_le_M⟩, hw_card.le⟩⟩
    have hB_le : (∑ z ∈ B, invR z) ≤ S * (1 + S) ^ k := by
      calc (∑ z ∈ B, invR z)
        _ ≤ ∑ z ∈ T.image mulMap, invR z :=
          𝒪                                     hB_sub fun x _ _ => by dsimp [invR]; positivity
        _ ≤ ∑ p ∈ T, invR (mulMap p) :=
          𝓷                             fun p _ => by dsimp [invR]; positivity
        _ = (∑ r ∈ primesLE M, ∑ e ∈ 𝒢          1 M, (1 : ℝ) / (r : ℝ) ^ e) *
            (∑ w ∈ A, invR w) := by
          simp only [T, invR, mulMap]
          rw [𝓙                 , 𝓙                 , 𝓢             ]
          refine 𝒳                rfl fun r _ => ?_
          rw [𝓢             ]
          refine 𝒳                rfl fun e _ => ?_
          rw [𝓁             ]
          refine 𝒳                rfl fun w _ => ?_
          push_cast; ring
        _ ≤ S * (1 + S) ^ k := by
          have h1 : (∑ r ∈ primesLE M, ∑ e ∈ 𝒢          1 M, (1 : ℝ) / (r : ℝ) ^ e) ≤ S := by
            refine 𝒸                 fun r hr => ?_
            have hrp : r.Prime := (mem_primesLE.mp hr).1
            have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrp.two_le
            refine (sum_geom_inv_le r M hrp.two_le).trans ?_
            have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
            have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
            rw [div_le_div_iff₀ hr1_pos hr_pos]
            linarith
          exact mul_le_mul h1 ih (𝓒                 fun w _ =>
            by dsimp [invR]; positivity) (by positivity)
    calc (∑ z ∈ A, invR z) + (∑ z ∈ B, invR z)
      _ ≤ (1 + S) ^ k + S * (1 + S) ^ k := add_le_add ih hB_le
      _ = (1 + S) ^ (k + 1) := by ring

/- ## Part 3: Periodic Counting, CRT via ZMod, and Sieve Corollaries 2A & 2B -/

private lemma abs_card_filter_Icc_sub_le (M d : ℕ) (hd : 0 < d) (P : ℕ → Prop) [DecidablePred P]
    (hper : ∀ t, P (t + d) ↔ P t) :
    |((#(𝒢          1 M |>.filter P) : ℕ) : ℝ) -
      ((#(𝓘            d |>.filter P) : ℕ) : ℝ) / (d : ℝ) * (M : ℝ)| ≤
      ((#(𝓘            d |>.filter P) : ℕ) : ℝ) := by
  set c := #((𝓘            d).filter P)
  have hshift : ∀ a : ℕ, #((𝓀          a (a + d)).filter P) = c := by
    intro a
    induction a with
    | zero => simp [c]
    | succ k ih =>
      have hk1 : 𝓀          k (k + d) = insert k (𝓀          (k + 1) (k + d)) := by
        ext x; simp only [𝓪             , 𝔅                ]; omega
      have hk2 : 𝓀          (k + 1) (k + 1 + d) = insert (k + d) (𝓀          (k + 1) (k + d)) := by
        ext x; simp only [𝓪             , 𝔅                ]; omega
      have hnot1 : k ∉ (𝓀          (k + 1) (k + d)).filter P := by simp
      have hnot2 : k + d ∉ (𝓀          (k + 1) (k + d)).filter P := by simp
      rw [hk2, 𝕁                   ]
      rw [hk1, 𝕁                   ] at ih
      by_cases hPk : P k
      · have hPkd : P (k + d) := (hper k).mpr hPk
        rw [if_pos hPkd, 𝓺                            hnot2]
        rw [if_pos hPk, 𝓺                            hnot1] at ih
        exact ih
      · have hPkd : ¬ P (k + d) := fun h => hPk ((hper k).mp h)
        rw [if_neg hPkd]
        rw [if_neg hPk] at ih
        exact ih
  have hmult : ∀ q : ℕ, #((𝓀          1 (1 + d * q)).filter P) = c * q := by
    intro q
    induction q with
    | zero => simp
    | succ m ihm =>
      have hle1 : 1 ≤ 1 + d * m := 𝕟                1 _
      have hle2 : 1 + d * m ≤ 1 + d * m + d := 𝕟                _ _
      have hunion : 𝓀          1 (1 + d * (m + 1)) =
          𝓀          1 (1 + d * m) ∪ 𝓀          (1 + d * m) (1 + d * m + d) := by
        rw [show 1 + d * (m + 1) = 1 + d * m + d by ring]
        exact (𝖗                           hle1 hle2).symm
      have hdisj : Disjoint (𝓀          1 (1 + d * m)) (𝓀          (1 + d * m) (1 + d * m + d)) := by
        rw [𝕂                   ]
        intro x hx1 hx2
        simp only [𝓪             ] at hx1 hx2
        omega
      rw [hunion, 𝖎                  ,
        𝔧                             (Disjoint.mono (𝓔                    _ _) (𝓔                    _ _) hdisj),
        ihm, hshift (1 + d * m), mul_add, mul_one]
  set q := M / d
  have hIcc : 𝒢          1 M = 𝓀          1 (1 + M) := by
    ext x; simp only [𝒩             , 𝓪             ]; omega
  have hsub_lo : (𝓀          1 (1 + d * q)).filter P ⊆ (𝒢          1 M).filter P := by
    rw [hIcc]
    refine 𝔫                           _ (𝔬                           ?_)
    dsimp only [q]
    have := 𝓥              M d
    omega
  have hsub_hi : (𝒢          1 M).filter P ⊆ (𝓀          1 (1 + d * (q + 1))).filter P := by
    rw [hIcc]
    refine 𝔫                           _ (𝔬                           ?_)
    dsimp only [q]
    have := 𝕐                   M hd
    omega
  have hcard_lo : c * q ≤ #((𝒢          1 M).filter P) := by
    rw [← hmult q]
    exact 𝓂                   hsub_lo
  have hcard_hi : #((𝒢          1 M).filter P) ≤ c * q + c := by
    have := (𝓂                   hsub_hi).trans_eq (hmult (q + 1))
    linarith
  have hA_lo : (c : ℝ) * (q : ℝ) ≤ ((#((𝒢          1 M).filter P) : ℕ) : ℝ) := by
    exact_mod_cast hcard_lo
  have hA_hi : ((#((𝒢          1 M).filter P) : ℕ) : ℝ) ≤ (c : ℝ) * (q : ℝ) + (c : ℝ) := by
    exact_mod_cast hcard_hi
  have hd_pos_real : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hM_lo : (d : ℝ) * (q : ℝ) ≤ (M : ℝ) := by exact_mod_cast 𝓥              M d
  have hM_hi : (M : ℝ) ≤ (d : ℝ) * ((q : ℝ) + 1) := by
    exact_mod_cast (𝕐                   M hd).le
  have hB_lo : (c : ℝ) * (q : ℝ) ≤ (c : ℝ) / (d : ℝ) * (M : ℝ) := by
    have := mul_le_mul_of_nonneg_left hM_lo (show (0 : ℝ) ≤ (c : ℝ) / (d : ℝ) by positivity)
    have hd0 : (d : ℝ) ≠ 0 := hd_pos_real.ne'
    have hsimp : (c : ℝ) / (d : ℝ) * ((d : ℝ) * (q : ℝ)) = (c : ℝ) * (q : ℝ) := by
      field_simp [hd0]
    linarith
  have hB_hi : (c : ℝ) / (d : ℝ) * (M : ℝ) ≤ (c : ℝ) * (q : ℝ) + (c : ℝ) := by
    have := mul_le_mul_of_nonneg_left hM_hi (show (0 : ℝ) ≤ (c : ℝ) / (d : ℝ) by positivity)
    have hd0 : (d : ℝ) ≠ 0 := hd_pos_real.ne'
    have hsimp : (c : ℝ) / (d : ℝ) * ((d : ℝ) * ((q : ℝ) + 1)) = (c : ℝ) * (q : ℝ) + (c : ℝ) := by
      field_simp [hd0]
    linarith
  rw [abs_sub_le_iff]
  constructor <;> linarith

private lemma squarefree_prod_primes {F : Finset ℕ} (hF : ∀ r ∈ F, r.Prime) :
    Squarefree (∏ r ∈ F, r) := by
  induction F using 𝓰                     with
  | empty => simp
  | cons p F hpNotMem ih =>
    have hp : p.Prime := hF p (𝓓                    p F)
    have hF' : ∀ r ∈ F, r.Prime := fun r hr => hF r (𝓫                      hr)
    rw [𝔐               , Nat.squarefree_mul_iff]
    refine ⟨?_, hp.squarefree, ih hF'⟩
    rw [hp.coprime_iff_not_dvd]
    intro hdvd
    rcases (hp.prime.dvd_finsetProd_iff _).mp hdvd with ⟨r, hrF, hpr⟩
    have hrp : r.Prime := hF' r hrF
    have heq : p = r := (𝒽                          hp hrp).mp hpr
    subst heq
    exact hpNotMem hrF

private lemma card_range_dvd_linear_eq_one {d m : ℕ} (hd : 0 < d) (hcop : m.Coprime d) :
    #((𝓘            d).filter (fun t => d ∣ m * t + 1)) = 1 := by
  have : NeZero d := ⟨hd.ne'⟩
  set u : (ZMod d)ˣ := 𝖝                  m hcop
  set x0 : ZMod d := -((↑u⁻¹ : ZMod d))
  have heq_set : (𝓘            d).filter (fun t => d ∣ m * t + 1) = {𝕡        x0} := by
    ext t
    simp only [𝒜                , 𝔥               , 𝓣                   ]
    constructor
    · rintro ⟨ht, hdvd⟩
      have hz : (((m * t + 1 : ℕ) : ZMod d)) = 0 :=
        (𝓃                        (m * t + 1) d).mpr hdvd
      push_cast at hz
      have hu : (u : ZMod d) = (m : ZMod d) := 𝔹                      m hcop
      rw [← hu] at hz
      have hx : (t : ZMod d) = x0 := by
        have h1 : (↑u⁻¹ : ZMod d) * ((u : ZMod d) * (t : ZMod d) + 1) = 0 := by
          rw [hz, mul_zero]
        have h2 : (↑u⁻¹ : ZMod d) * (u : ZMod d) = 1 := Units.inv_mul u
        have h3 : (t : ZMod d) + (↑u⁻¹ : ZMod d) = 0 := by
          calc (t : ZMod d) + (↑u⁻¹ : ZMod d)
            _ = ((↑u⁻¹ : ZMod d) * (u : ZMod d)) * (t : ZMod d) + (↑u⁻¹ : ZMod d) * 1 := by
              rw [h2, one_mul, mul_one]
            _ = (↑u⁻¹ : ZMod d) * ((u : ZMod d) * (t : ZMod d) + 1) := by ring
            _ = 0 := h1
        exact eq_neg_of_add_eq_zero_left h3
      have hval := congrArg 𝕡        hx
      rwa [𝔸                      ht] at hval
    · rintro rfl
      refine ⟨𝕬           x0, ?_⟩
      rw [← 𝓃                       ]
      push_cast
      rw [𝕃                     x0]
      have hu : (u : ZMod d) = (m : ZMod d) := 𝔹                      m hcop
      rw [← hu]
      simp [x0]
  rw [heq_set, 𝔶                    ]

private lemma card_range_eq_card_zmod_two_linear (a n0 d : ℕ) [NeZero d] :
    #((𝓘            d).filter (fun t => d ∣ (a * t + 1) * (n0 * t + 1))) =
      #(𝔂.filter           (fun x : ZMod d =>
        ((a : ZMod d) * x + 1) * ((n0 : ZMod d) * x + 1) = 0)) := by
  set SZ := 𝔂.filter           (fun x : ZMod d =>
    ((a : ZMod d) * x + 1) * ((n0 : ZMod d) * x + 1) = 0)
  have himg : (𝓘            d).filter (fun t => d ∣ (a * t + 1) * (n0 * t + 1)) =
      SZ.image 𝕡        := by
    ext t
    simp only [𝒜                , 𝔥               , 𝓐               , SZ, 𝓹              , true_and]
    constructor
    · rintro ⟨ht, hdvd⟩
      refine ⟨(t : ZMod d), ?_, 𝔸                      ht⟩
      have hz := (𝓃                        ((a * t + 1) * (n0 * t + 1)) d).mpr hdvd
      simpa using hz
    · rintro ⟨x, hx, rfl⟩
      refine ⟨𝕬           x, ?_⟩
      rw [← 𝓃                       ]
      push_cast
      rwa [𝕃                    ]
  rw [himg, 𝖓                              _ (𝖜                  d)]

private lemma card_range_two_linear {a n0 d : ℕ} (hd : 0 < d) (hsq : Squarefree d)
    (hD : ∀ r ∈ d.primeFactors, ¬ r ∣ 2 * a * n0 * (max a n0 - min a n0)) :
    #((𝓘            d).filter (fun t => d ∣ (a * t + 1) * (n0 * t + 1))) =
      2 ^ (#d.primeFactors) := by
  revert hd hsq hD
  refine 𝔱                           ?_ ?_ ?_ ?_ d
  · intro r e hr _ _ hsq hD
    have he1 : e = 1 := by
      by_contra he_ne
      have he2 : 2 ≤ e := by
        rcases eq_or_ne e 0 with rfl | he0
        · simp at hsq; omega
        · omega
      have hdvd : r * r ∣ r ^ e := by
        calc r * r = r ^ 2 := (sq r).symm
          _ ∣ r ^ e := 𝕢               r he2
      exact hr.ne_one (Nat.isUnit_iff.mp (hsq r hdvd))
    subst he1
    rw [pow_one] at hD ⊢
    have : Fact r.Prime := ⟨hr⟩
    have : NeZero r := ⟨hr.ne_zero⟩
    rw [card_range_eq_card_zmod_two_linear a n0 r]
    have hr_mem : r ∈ r.primeFactors := 𝓇.mpr                    ⟨hr, dvd_refl r, hr.ne_zero⟩
    have hnotD : ¬ r ∣ 2 * a * n0 * (max a n0 - min a n0) := hD r hr_mem
    have ha0 : (a : ZMod r) ≠ 0 := by
      intro h0
      have hra : r ∣ a := (𝓃                        a r).mp h0
      exact hnotD (hra.trans ⟨2 * n0 * (max a n0 - min a n0), by ring⟩)
    have hn0_ne : (n0 : ZMod r) ≠ 0 := by
      intro h0
      have hrn : r ∣ n0 := (𝓃                        n0 r).mp h0
      exact hnotD (hrn.trans ⟨2 * a * (max a n0 - min a n0), by ring⟩)
    set x1 : ZMod r := -(a : ZMod r)⁻¹
    set x2 : ZMod r := -(n0 : ZMod r)⁻¹
    have hne : x1 ≠ x2 := by
      intro heq
      have hinv : (a : ZMod r)⁻¹ = (n0 : ZMod r)⁻¹ := neg_inj.mp heq
      have han : (a : ZMod r) = (n0 : ZMod r) := inv_inj.mp hinv
      have hdiff_zero : (((max a n0 - min a n0 : ℕ) : ZMod r)) = 0 := by
        rcases le_total a n0 with hle | hle
        · rw [max_eq_right hle, min_eq_left hle, 𝔦            hle, han, sub_self]
        · rw [max_eq_left hle, min_eq_right hle, 𝔦            hle, han, sub_self]
      have hrdiff : r ∣ max a n0 - min a n0 :=
        (𝓃                        _ r).mp hdiff_zero
      exact hnotD (hrdiff.trans ⟨2 * a * n0, by ring⟩)
    have hset : 𝔂.filter           (fun x : ZMod r =>
        ((a : ZMod r) * x + 1) * ((n0 : ZMod r) * x + 1) = 0) = {x1, x2} := by
      ext x
      simp only [𝒜                , 𝓹              , true_and,
        𝔅                , 𝓣                   ]
      constructor
      · intro hmul
        rcases mul_eq_zero.mp hmul with h1 | h2
        · left
          have : (a : ZMod r)⁻¹ * ((a : ZMod r) * x + 1) = 0 := by rw [h1, mul_zero]
          have : x + (a : ZMod r)⁻¹ = 0 := by
            calc x + (a : ZMod r)⁻¹ = ((a : ZMod r)⁻¹ * (a : ZMod r)) * x + (a : ZMod r)⁻¹ * 1 := by
                  rw [inv_mul_cancel₀ ha0, one_mul, mul_one]
              _ = (a : ZMod r)⁻¹ * ((a : ZMod r) * x + 1) := by ring
              _ = 0 := this
          exact eq_neg_of_add_eq_zero_left this
        · right
          have : (n0 : ZMod r)⁻¹ * ((n0 : ZMod r) * x + 1) = 0 := by rw [h2, mul_zero]
          have : x + (n0 : ZMod r)⁻¹ = 0 := by
            calc x + (n0 : ZMod r)⁻¹ = ((n0 : ZMod r)⁻¹ * (n0 : ZMod r)) * x + (n0 : ZMod r)⁻¹ * 1 := by
                  rw [inv_mul_cancel₀ hn0_ne, one_mul, mul_one]
              _ = (n0 : ZMod r)⁻¹ * ((n0 : ZMod r) * x + 1) := by ring
              _ = 0 := this
          exact eq_neg_of_add_eq_zero_left this
      · rintro (rfl | rfl)
        · simp [x1, mul_neg, mul_inv_cancel₀ ha0]
        · simp [x2, mul_neg, mul_inv_cancel₀ hn0_ne]
    rw [hset, 𝖒                hne, hr.primeFactors, 𝔶                    , pow_one]
  · intro hd
    omega
  · intro _ _ _
    simp
  · intro d1 d2 hd1 hd2 hcop ih1 ih2 _ hsq hD
    have hd1_pos : 0 < d1 := by omega
    have hd2_pos : 0 < d2 := by omega
    have : NeZero d1 := ⟨hd1_pos.ne'⟩
    have : NeZero d2 := ⟨hd2_pos.ne'⟩
    have : NeZero (d1 * d2) := ⟨(mul_pos hd1_pos hd2_pos).ne'⟩
    have hsq1 : Squarefree d1 := hsq.squarefree_of_dvd (dvd_mul_right d1 d2)
    have hsq2 : Squarefree d2 := hsq.squarefree_of_dvd (dvd_mul_left d2 d1)
    have hpf_union : (d1 * d2).primeFactors = d1.primeFactors ∪ d2.primeFactors :=
      𝓻                    hd1_pos.ne' hd2_pos.ne'
    have hD1 : ∀ r ∈ d1.primeFactors, ¬ r ∣ 2 * a * n0 * (max a n0 - min a n0) :=
      fun r hr => hD r (hpf_union ▸ 𝓯                     _ hr)
    have hD2 : ∀ r ∈ d2.primeFactors, ¬ r ∣ 2 * a * n0 * (max a n0 - min a n0) :=
      fun r hr => hD r (hpf_union ▸ 𝓚                      _ hr)
    rw [card_range_eq_card_zmod_two_linear a n0 (d1 * d2)]
    set e := 𝖞                     hcop
    set S12 := 𝔂.filter           (fun x : ZMod (d1 * d2) =>
      ((a : ZMod (d1 * d2)) * x + 1) * ((n0 : ZMod (d1 * d2)) * x + 1) = 0)
    set S1 := 𝔂.filter           (fun x : ZMod d1 =>
      ((a : ZMod d1) * x + 1) * ((n0 : ZMod d1) * x + 1) = 0)
    set S2 := 𝔂.filter           (fun x : ZMod d2 =>
      ((a : ZMod d2) * x + 1) * ((n0 : ZMod d2) * x + 1) = 0)
    have hcard_prod : #S12 = #(S1 ×ˢ S2) := by
      refine 𝖖               (fun x _ => e x) ?_ ?_ ?_
      · intro x hx
        have hx0 : ((a : ZMod (d1 * d2)) * x + 1) * ((n0 : ZMod (d1 * d2)) * x + 1) = 0 :=
          (𝒜.mp                 hx).2
        have hex : e (((a : ZMod (d1 * d2)) * x + 1) * ((n0 : ZMod (d1 * d2)) * x + 1)) = 0 := by
          rw [hx0, map_zero]
        simp only [map_mul, map_add, map_natCast, map_one] at hex
        rcases Prod.ext_iff.mp hex with ⟨h1, h2⟩
        exact 𝒵.mpr                  ⟨𝒜.mpr                 ⟨𝓹               _, h1⟩,
          𝒜.mpr                 ⟨𝓹               _, h2⟩⟩
      · intro x _ y _ hxy
        exact e.injective hxy
      · rintro ⟨y1, y2⟩ hy
        rcases 𝒵.mp                  hy with ⟨hy1, hy2⟩
        refine ⟨e.symm (y1, y2), 𝒜.mpr                 ⟨𝓹               _, ?_⟩, e.apply_symm_apply _⟩
        apply e.injective
        rw [map_zero]
        simp only [map_mul, map_add, map_natCast, map_one, e.apply_symm_apply]
        exact Prod.ext (𝒜.mp                 hy1).2 (𝒜.mp                 hy2).2
    have hc1 : #S1 = 2 ^ (#d1.primeFactors) := by
      rw [← card_range_eq_card_zmod_two_linear a n0 d1]
      exact ih1 hd1_pos hsq1 hD1
    have hc2 : #S2 = 2 ^ (#d2.primeFactors) := by
      rw [← card_range_eq_card_zmod_two_linear a n0 d2]
      exact ih2 hd2_pos hsq2 hD2
    rw [hcard_prod, 𝖑                  , hc1, hc2,
      ← pow_add, hpf_union, 𝔧                             hcop.disjoint_primeFactors]

private lemma sum_inv_exact_primeFactors_le (N : ℕ) (F : Finset ℕ) (hF : ∀ r ∈ F, r.Prime) :
    (∑ u ∈ (𝒢          1 N).filter (fun u : ℕ => u.primeFactors = F), (1 : ℝ) / (u : ℝ)) ≤
      ∏ r ∈ F, ((1 : ℝ) / ((r : ℝ) - 1)) := by
  let invR : ℕ → ℝ := fun u => (1 : ℝ) / (u : ℝ)
  induction F using 𝓰                     with
  | empty =>
    have hsub : (𝒢          1 N).filter (fun u : ℕ => u.primeFactors = ∅) ⊆ {1} := by
      intro u hu
      rcases 𝒜.mp                 hu with ⟨huIcc, hpf⟩
      rcases 𝒩.mp              huIcc with ⟨hu1, _⟩
      simp only [𝓣                   ]
      by_contra hu_ne1
      have : 1 < u := by omega
      exact 𝓸                        (𝓧.mpr                         this) hpf
    calc (∑ u ∈ (𝒢          1 N).filter (fun u : ℕ => u.primeFactors = ∅), invR u)
      _ ≤ ∑ u ∈ ({1} : Finset ℕ), invR u :=
        𝒪                                     hsub fun x _ _ => by dsimp [invR]; positivity
      _ = 1 := by simp [invR]
      _ = ∏ r ∈ (∅ : Finset ℕ), ((1 : ℝ) / ((r : ℝ) - 1)) := by simp
  | cons p F hpNotMem ih =>
    have hp : p.Prime := hF p (𝓓                    p F)
    have hF' : ∀ r ∈ F, r.Prime := fun r hr => hF r (𝓫                      hr)
    set WF := (𝒢          1 N).filter (fun w : ℕ => w.primeFactors = F)
    set T := 𝒢          1 N ×ˢ WF
    let mulMap : ℕ × ℕ → ℕ := fun ew => p ^ ew.1 * ew.2
    have hsub : (𝒢          1 N).filter (fun u : ℕ => u.primeFactors = 𝓳           p F hpNotMem) ⊆
        T.image mulMap := by
      intro u hu
      rcases 𝒜.mp                 hu with ⟨huIcc, hupf⟩
      rcases 𝒩.mp              huIcc with ⟨hu1, huN⟩
      have hu0 : u ≠ 0 := by omega
      have hp_mem : p ∈ u.primeFactors := by rw [hupf]; exact 𝓓                    p F
      have hpdvd : p ∣ u := 𝒹                           hp_mem
      set e := u.factorization p
      set w := u / p ^ e
      have he1 : 1 ≤ e := 𝓏                                  hp hu0 hpdvd
      have hrew : p ^ e * w = u := 𝓉                                u p
      have heN : e ≤ N := by
        have h1 : e < 2 ^ e := 𝓊                  
        have h2 : 2 ^ e ≤ p ^ e := 𝒿                   hp.two_le e
        have h3 : p ^ e ≤ u := 𝒾             hu1 ⟨w, hrew.symm⟩
        omega
      have hw1 : 1 ≤ w := by
        by_contra hw0
        have hw_eq0 : w = 0 := 𝓅.mp              (not_le.mp hw0)
        rw [hw_eq0, mul_zero] at hrew
        exact hu0 hrew.symm
      have hwN : w ≤ N := (𝓖               u (p ^ e)).trans huN
      have hnot_pw : ¬ p ∣ w := 𝓦                    hp hu0
      have hpf_u : u.primeFactors = {p} ∪ w.primeFactors := by
        rw [← hrew, 𝓻                    (pow_ne_zero e hp.ne_zero) (by omega),
          𝔇                          (by omega) hp]
      have hp_not_w : p ∉ w.primeFactors := fun hm => hnot_pw (𝒹                           hm)
      have hwpf : w.primeFactors = F := by
        have h1 : insert p w.primeFactors = insert p F := by
          simpa [𝔑                     ] using hpf_u.symm.trans hupf
        have h2 := congrArg (fun s => 𝕤            s p) h1
        rwa [𝓼                   hp_not_w, 𝓼                   hpNotMem] at h2
      refine 𝓐.mpr                ⟨(e, w), ?_, hrew⟩
      exact 𝒵.mpr                  ⟨𝒩.mpr              ⟨he1, heN⟩,
        𝒜.mpr                 ⟨𝒩.mpr              ⟨hw1, hwN⟩, hwpf⟩⟩
    calc (∑ u ∈ (𝒢          1 N).filter (fun u : ℕ => u.primeFactors = 𝓳           p F hpNotMem),
          invR u)
      _ ≤ ∑ u ∈ T.image mulMap, invR u :=
        𝒪                                     hsub fun x _ _ => by dsimp [invR]; positivity
      _ ≤ ∑ ew ∈ T, invR (mulMap ew) :=
        𝓷                             fun x _ => by dsimp [invR]; positivity
      _ = (∑ e ∈ 𝒢          1 N, (1 : ℝ) / (p : ℝ) ^ e) * (∑ w ∈ WF, invR w) := by
        simp only [T, invR, mulMap, 𝓙                 , 𝓢             ]
        refine 𝒳                rfl fun e _ => ?_
        rw [𝓁             ]
        refine 𝒳                rfl fun w _ => ?_
        push_cast; ring
      _ ≤ ((1 : ℝ) / ((p : ℝ) - 1)) * (∏ r ∈ F, ((1 : ℝ) / ((r : ℝ) - 1))) := by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have hp1_nonneg : (0 : ℝ) ≤ (1 : ℝ) / ((p : ℝ) - 1) :=
          div_nonneg zero_le_one (by linarith)
        exact mul_le_mul (sum_geom_inv_le p N hp.two_le) (ih hF')
          (𝓒                 fun x _ => by dsimp [invR]; positivity) hp1_nonneg
      _ = ∏ r ∈ 𝓳           p F hpNotMem, ((1 : ℝ) / ((r : ℝ) - 1)) := by
        rw [𝔐               ]

private lemma sum_inv_pair_exact_primeFactors_le (N : ℕ) (F : Finset ℕ)
    (hF : ∀ r ∈ F, r.Prime ∧ 3 ≤ r) :
    (∑ x ∈ (𝒢          1 N ×ˢ 𝒢          1 N).filter
      (fun x : ℕ × ℕ => (x.1 * x.2).primeFactors = F),
      (1 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) ≤
      ∏ r ∈ F, ((2 : ℝ) / ((r : ℝ) - 2)) := by
  let invR2 : ℕ × ℕ → ℝ := fun x => (1 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))
  induction F using 𝓰                     with
  | empty =>
    have hsub : (𝒢          1 N ×ˢ 𝒢          1 N).filter
        (fun x : ℕ × ℕ => (x.1 * x.2).primeFactors = ∅) ⊆ {(1, 1)} := by
      rintro ⟨u1, u2⟩ hu
      rcases 𝒜.mp                 hu with ⟨huProd, hpf⟩
      rcases 𝒵.mp                  huProd with ⟨hu1, hu2⟩
      have h1 : 1 ≤ u1 := (𝒩.mp              hu1).1
      have h2 : 1 ≤ u2 := (𝒩.mp              hu2).1
      simp only [𝓣                   ]
      have hmul1 : u1 * u2 = 1 := by
        by_contra hne
        have hge1 : 1 ≤ u1 * u2 := 𝓈              h1 h2
        have hgt : 1 < u1 * u2 := by omega
        exact 𝓸                        (𝓧.mpr                         hgt) hpf
      exact Prod.ext (Nat.eq_one_of_mul_eq_one_right hmul1) (Nat.eq_one_of_mul_eq_one_left hmul1)
    calc (∑ x ∈ (𝒢          1 N ×ˢ 𝒢          1 N).filter
          (fun x : ℕ × ℕ => (x.1 * x.2).primeFactors = ∅), invR2 x)
      _ ≤ ∑ x ∈ ({(1, 1)} : Finset (ℕ × ℕ)), invR2 x :=
        𝒪                                     hsub fun x _ _ => by dsimp [invR2]; positivity
      _ = 1 := by simp [invR2]
      _ = ∏ r ∈ (∅ : Finset ℕ), ((2 : ℝ) / ((r : ℝ) - 2)) := by simp
  | cons p F hpNotMem ih =>
    rcases hF p (𝓓                    p F) with ⟨hp, hp3⟩
    have hF' : ∀ r ∈ F, r.Prime ∧ 3 ≤ r := fun r hr => hF r (𝓫                      hr)
    set E2 := ((𝒢          0 N ×ˢ 𝒢          0 N)).erase (0, 0)
    set WF := (𝒢          1 N ×ˢ 𝒢          1 N).filter
      (fun w : ℕ × ℕ => (w.1 * w.2).primeFactors = F)
    set T := E2 ×ˢ WF
    let mulMap2 : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ := fun q => (p ^ q.1.1 * q.2.1, p ^ q.1.2 * q.2.2)
    have hsub : (𝒢          1 N ×ˢ 𝒢          1 N).filter
        (fun x : ℕ × ℕ => (x.1 * x.2).primeFactors = 𝓳           p F hpNotMem) ⊆
        T.image mulMap2 := by
      rintro ⟨u1, u2⟩ hu
      rcases 𝒜.mp                 hu with ⟨huProd, hupf⟩
      rcases 𝒵.mp                  huProd with ⟨hu1, hu2⟩
      rcases 𝒩.mp              hu1 with ⟨hu1_lo, hu1_hi⟩
      rcases 𝒩.mp              hu2 with ⟨hu2_lo, hu2_hi⟩
      have hu10 : u1 ≠ 0 := by omega
      have hu20 : u2 ≠ 0 := by omega
      set e1 := u1.factorization p
      set e2 := u2.factorization p
      set w1 := u1 / p ^ e1
      set w2 := u2 / p ^ e2
      have hrew1 : p ^ e1 * w1 = u1 := 𝓉                                u1 p
      have hrew2 : p ^ e2 * w2 = u2 := 𝓉                                u2 p
      have he1_N : e1 ≤ N := by
        have h1 : e1 < 2 ^ e1 := 𝓊                  
        have h2 : 2 ^ e1 ≤ p ^ e1 := 𝒿                   hp.two_le e1
        have h3 : p ^ e1 ≤ u1 := 𝒾             hu1_lo ⟨w1, hrew1.symm⟩
        omega
      have he2_N : e2 ≤ N := by
        have h1 : e2 < 2 ^ e2 := 𝓊                  
        have h2 : 2 ^ e2 ≤ p ^ e2 := 𝒿                   hp.two_le e2
        have h3 : p ^ e2 ≤ u2 := 𝒾             hu2_lo ⟨w2, hrew2.symm⟩
        omega
      have hp_mem : p ∈ (u1 * u2).primeFactors := by rw [hupf]; exact 𝓓                    p F
      have hp_dvd_mul : p ∣ u1 * u2 := 𝒹                           hp_mem
      have he_not00 : (e1, e2) ≠ (0, 0) := by
        intro h00
        rcases Prod.mk.inj h00 with ⟨he10, he20⟩
        rcases hp.dvd_mul.mp hp_dvd_mul with hd1 | hd2
        · have := 𝓏                                  hp hu10 hd1; omega
        · have := 𝓏                                  hp hu20 hd2; omega
      have hw1_lo : 1 ≤ w1 := by
        by_contra h0
        have hw1_0 : w1 = 0 := 𝓅.mp              (not_le.mp h0)
        rw [hw1_0, mul_zero] at hrew1
        exact hu10 hrew1.symm
      have hw2_lo : 1 ≤ w2 := by
        by_contra h0
        have hw2_0 : w2 = 0 := 𝓅.mp              (not_le.mp h0)
        rw [hw2_0, mul_zero] at hrew2
        exact hu20 hrew2.symm
      have hw1_hi : w1 ≤ N := (𝓖               u1 _).trans hu1_hi
      have hw2_hi : w2 ≤ N := (𝓖               u2 _).trans hu2_hi
      have hnot_pw1 : ¬ p ∣ w1 := 𝓦                    hp hu10
      have hnot_pw2 : ¬ p ∣ w2 := 𝓦                    hp hu20
      have hnot_pw12 : ¬ p ∣ w1 * w2 := fun hd =>
        (hp.dvd_mul.mp hd).elim hnot_pw1 hnot_pw2
      have hmul_eq : p ^ (e1 + e2) * (w1 * w2) = u1 * u2 := by
        calc p ^ (e1 + e2) * (w1 * w2) = (p ^ e1 * w1) * (p ^ e2 * w2) := by rw [pow_add]; ring
          _ = u1 * u2 := by rw [hrew1, hrew2]
      have he12_ne0 : e1 + e2 ≠ 0 := by
        intro h0
        exact he_not00 (Prod.ext (by omega) (by omega))
      have hpf_mul : (u1 * u2).primeFactors = {p} ∪ (w1 * w2).primeFactors := by
        rw [← hmul_eq, 𝓻                    (pow_ne_zero _ hp.ne_zero) (by positivity),
          𝔇                          he12_ne0 hp]
      have hp_not_w12 : p ∉ (w1 * w2).primeFactors :=
        fun hm => hnot_pw12 (𝒹                           hm)
      have hwpf : (w1 * w2).primeFactors = F := by
        have h1 : insert p (w1 * w2).primeFactors = insert p F := by
          simpa [𝔑                     ] using hpf_mul.symm.trans hupf
        have h2 := congrArg (fun s => 𝕤            s p) h1
        rwa [𝓼                   hp_not_w12, 𝓼                   hpNotMem] at h2
      refine 𝓐.mpr                ⟨((e1, e2), (w1, w2)), ?_, Prod.ext hrew1 hrew2⟩
      refine 𝒵.mpr                  ⟨𝖊.mpr                ⟨he_not00, 𝒵.mpr                 
        ⟨𝒩.mpr              ⟨𝕱           _, he1_N⟩, 𝒩.mpr              ⟨𝕱           _, he2_N⟩⟩⟩,
        𝒜.mpr                 ⟨𝒵.mpr                 
          ⟨𝒩.mpr              ⟨hw1_lo, hw1_hi⟩, 𝒩.mpr              ⟨hw2_lo, hw2_hi⟩⟩, hwpf⟩⟩
    have hE2_le : (∑ e ∈ E2, (1 : ℝ) / ((p : ℝ) ^ e.1 * (p : ℝ) ^ e.2)) ≤
        (2 : ℝ) / ((p : ℝ) - 2) := by
      let fp : ℕ × ℕ → ℝ := fun e => (1 : ℝ) / ((p : ℝ) ^ e.1 * (p : ℝ) ^ e.2)
      have h00_mem : (0, 0) ∈ (𝒢          0 N ×ˢ 𝒢          0 N : Finset (ℕ × ℕ)) := by simp
      have herase : (∑ e ∈ E2, fp e) + 1 =
          ∑ e ∈ (𝒢          0 N ×ˢ 𝒢          0 N : Finset (ℕ × ℕ)), fp e := by
        have h := 𝕻                    (𝒢          0 N ×ˢ 𝒢          0 N : Finset (ℕ × ℕ)) fp h00_mem
        have hf00 : fp (0, 0) = 1 := by simp [fp]
        rw [← h, hf00]
      have hprod_sq : (∑ e ∈ (𝒢          0 N ×ˢ 𝒢          0 N : Finset (ℕ × ℕ)), fp e) =
          (∑ a ∈ 𝒢          0 N, (1 : ℝ) / (p : ℝ) ^ a) ^ 2 := by
        dsimp [fp]
        rw [𝓙                 , sq, 𝓢             ]
        refine 𝒳                rfl fun a _ => ?_
        rw [𝓁             ]
        refine 𝒳                rfl fun b _ => by ring
      have hsum0 : (∑ a ∈ 𝒢          0 N, (1 : ℝ) / (p : ℝ) ^ a) ≤
          (p : ℝ) / ((p : ℝ) - 1) := by
        have hsplit0 : (𝒢          0 N : Finset ℕ) = insert 0 (𝒢          1 N) := by
          ext x; simp only [𝒩             , 𝔅                ]; omega
        rw [hsplit0, 𝕺                 (by simp)]
        simp only [pow_zero, div_one]
        have hp_real3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        calc 1 + ∑ e ∈ 𝒢          1 N, (1 : ℝ) / (p : ℝ) ^ e
          _ ≤ 1 + (1 : ℝ) / ((p : ℝ) - 1) := by linarith [sum_geom_inv_le p N hp.two_le]
          _ = (p : ℝ) / ((p : ℝ) - 1) := by field_simp [hp1_pos.ne']; ring
      have hp_real3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hp2_pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      have hsq_le : (∑ a ∈ 𝒢          0 N, (1 : ℝ) / (p : ℝ) ^ a) ^ 2 ≤
          ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 :=
        pow_le_pow_left₀ (𝓒                 fun a _ => by positivity) hsum0 2
      have halg : ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 - 1 ≤ (2 : ℝ) / ((p : ℝ) - 2) := by
        rw [sub_le_iff_le_add]
        field_simp [hp1_pos.ne', hp2_pos.ne']
        nlinarith
      linarith
    calc (∑ x ∈ (𝒢          1 N ×ˢ 𝒢          1 N).filter
          (fun x : ℕ × ℕ => (x.1 * x.2).primeFactors = 𝓳           p F hpNotMem), invR2 x)
      _ ≤ ∑ x ∈ T.image mulMap2, invR2 x :=
        𝒪                                     hsub fun x _ _ => by dsimp [invR2]; positivity
      _ ≤ ∑ q ∈ T, invR2 (mulMap2 q) :=
        𝓷                             fun q _ => by dsimp [invR2]; positivity
      _ = (∑ e ∈ E2, (1 : ℝ) / ((p : ℝ) ^ e.1 * (p : ℝ) ^ e.2)) *
          (∑ w ∈ WF, invR2 w) := by
        simp only [T, invR2, mulMap2, 𝓙                 , 𝓢             ]
        refine 𝒳                rfl fun e _ => ?_
        rw [𝓁             ]
        refine 𝒳                rfl fun w _ => ?_
        push_cast; ring
      _ ≤ ((2 : ℝ) / ((p : ℝ) - 2)) * (∏ r ∈ F, ((2 : ℝ) / ((r : ℝ) - 2))) := by
        have hp_real3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        refine mul_le_mul hE2_le (ih hF') (𝓒                 fun w _ => by dsimp [invR2]; positivity)
          (div_nonneg (by norm_num) (by linarith))
      _ = ∏ r ∈ 𝓳           p F hpNotMem, ((2 : ℝ) / ((r : ℝ) - 2)) := by
        rw [𝔐               ]

/- Corollary 2A: 1-linear-form Selberg sieve for primes `p ≤ X` with `k ^ 2 ∣ p - 1`. -/
private lemma card_primes_mod_sq_le (k X z1 : ℕ) (hk : 2 ≤ k) (hz1 : 1 ≤ z1) :
    ((#((primesLE X).filter (fun p => k ^ 2 ∣ p - 1)) : ℕ) : ℝ) ≤
      (z1 : ℝ) +
      (X : ℝ) / ((k : ℝ) * (𝒞           k : ℝ) * 𝒦        ((z1 + 1 : ℕ) : ℝ)) +
      (z1 : ℝ) ^ 6 := by
  set M1 := X / k ^ 2
  set F1 := (primesLE z1).filter (fun r => ¬ r ∣ k)
  set P1 := ∏ r ∈ F1, r
  have hF1_prime : ∀ r ∈ F1, r.Prime :=
    fun r hr => (mem_primesLE.mp (𝒜.mp                 hr).1).1
  have hP1_sq : Squarefree P1 := squarefree_prod_primes hF1_prime
  let s1 : BoundingSieve := {
    support := (𝒢          1 M1).image (fun t => k ^ 2 * t + 1)
    prodPrimes := P1
    prodPrimes_squarefree := hP1_sq
    weights := fun _ => 1
    weights_nonneg := fun _ => zero_le_one
    totalMass := (M1 : ℝ)
    nu := 𝒷                                   (fun r => (1 : ℝ) / (r : ℝ))
    nu_mult := 𝓛                                                    _
    nu_pos_of_prime := by
      intro p hp _
      rw [𝒱                                         hp.ne_zero, hp.primeFactors,
        𝓑                    ]
      have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      positivity
    nu_lt_one_of_prime := by
      intro p hp _
      rw [𝒱                                         hp.ne_zero, hp.primeFactors,
        𝓑                    ]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      rw [div_lt_one (by linarith)]
      linarith
  }
  have hk2_pos : 0 < k ^ 2 := by positivity
  have hinj1 : 𝕀                  (fun t : ℕ => k ^ 2 * t + 1) := by
    intro t1 t2 h
    dsimp at h
    have hmul : k ^ 2 * t1 = k ^ 2 * t2 := by omega
    exact 𝓌                         hk2_pos hmul
  have hrem1 : ∀ d ∈ P1.divisors, |s1.rem d| ≤ 1 := by
    intro d hd
    have hd_dvd : d ∣ P1 := 𝒰                       hd
    have hd_pos : 0 < d := 𝒶                       hd
    have hd_sq : Squarefree d := hP1_sq.squarefree_of_dvd hd_dvd
    have hnu_d : s1.nu d = (1 : ℝ) / (d : ℝ) := by
      change 𝒷                                   (fun r => (1 : ℝ) / (r : ℝ)) d = _
      rw [𝒱                                         hd_pos.ne']
      calc (∏ r ∈ d.primeFactors, (1 : ℝ) / (r : ℝ))
        _ = (1 : ℝ) / (∏ r ∈ d.primeFactors, (r : ℝ)) := by simp
        _ = (1 : ℝ) / (d : ℝ) := by
          rw [← 𝕪            , 𝓩                                   hd_sq]
    have hcop_dk2 : (k ^ 2).Coprime d := by
      refine (𝕒                   fun r hr hrk hrd => ?_).pow_left 2
      have hrP1 : r ∣ P1 := hrd.trans hd_dvd
      rcases (hr.prime.dvd_finsetProd_iff _).mp hrP1 with ⟨q, hqF1, hrq⟩
      have hqp : q.Prime := hF1_prime q hqF1
      have heq : r = q := (𝒽                          hr hqp).mp hrq
      subst heq
      exact ((𝒜.mp                 hqF1).2 hrk).elim
    have hmult_eq : s1.multSum d =
        ((#((𝒢          1 M1).filter (fun t => d ∣ k ^ 2 * t + 1)) : ℕ) : ℝ) := by
      simp only [BoundingSieve.multSum, s1, 𝔏                hinj1.injOn, ← 𝔄                ,
        𝓋               , nsmul_eq_mul, mul_one]
    have hper : ∀ t, d ∣ k ^ 2 * (t + d) + 1 ↔ d ∣ k ^ 2 * t + 1 := by
      intro t
      have hadd : k ^ 2 * (t + d) + 1 = (k ^ 2 * t + 1) + d * k ^ 2 := by ring
      rw [hadd]
      exact 𝕠                ⟨k ^ 2, rfl⟩
    have hc1 := card_range_dvd_linear_eq_one hd_pos hcop_dk2
    have habs := abs_card_filter_Icc_sub_le M1 d hd_pos (fun t => d ∣ k ^ 2 * t + 1) hper
    rw [hc1, 𝕯           ] at habs
    rw [BoundingSieve.rem, hmult_eq, hnu_d]
    exact habs
  have hS1_ge : ((𝒞           k : ℝ) / (k : ℝ)) * 𝒦        ((z1 + 1 : ℕ) : ℝ) ≤
      selbergSum s1 (z1 : ℝ) := by
    set U1 := (𝒢          1 z1).filter (fun u : ℕ => u.Coprime k)
    let rad : ℕ → ℕ := fun u => ∏ r ∈ u.primeFactors, r
    have hmaps : 𝕳          rad ↑U1 ↑(selbergDz s1 (z1 : ℝ)) := by
      intro u hu
      rcases 𝒜.mp                 (𝒻.mp              hu) with ⟨huIcc, hucop⟩
      rcases 𝒩.mp              huIcc with ⟨hu1, huz1⟩
      have hsub_pf : u.primeFactors ⊆ F1 := by
        intro r hr
        have hrp : r.Prime := 𝒥                             hr
        have hru : r ∣ u := 𝒹                           hr
        have hrz1 : r ≤ z1 := (𝒾             hu1 hru).trans huz1
        have hr_not_k : ¬ r ∣ k := fun hrk => by
          have hdvd1 : r ∣ 1 := hucop.gcd_eq_one ▸ 𝔮           hru hrk
          exact hrp.not_dvd_one hdvd1
        exact 𝒜.mpr                 ⟨mem_primesLE.mpr ⟨hrp, hrz1⟩, hr_not_k⟩
      have hrad_dvd_P1 : rad u ∣ P1 := 𝓲                              _ _ _ hsub_pf
      have hrad_le_u : rad u ≤ u := 𝒾             hu1 (𝔉                         u)
      exact 𝒻.mpr              (𝒜.mpr                
        ⟨𝓆.mpr                ⟨hrad_dvd_P1, s1.prodPrimes_ne_zero⟩,
          by exact_mod_cast hrad_le_u.trans huz1⟩)
    have hfiber : ∀ l ∈ selbergDz s1 (z1 : ℝ),
        (∑ u ∈ U1.filter (fun u => rad u = l), (1 : ℝ) / (u : ℝ)) ≤ s1.selbergTerms l := by
      intro l hl
      have hl_dvd : l ∣ P1 := 𝒰                       (𝒜.mp                 hl).1
      have hl_pos : 0 < l := 𝒶                       (𝒜.mp                 hl).1
      have hsel_l : s1.selbergTerms l = ∏ r ∈ l.primeFactors, ((1 : ℝ) / ((r : ℝ) - 1)) := by
        rw [BoundingSieve.selbergTerms_apply]
        change 𝒷                                   (fun r => (1 : ℝ) / (r : ℝ)) l * _ = _
        rw [𝒱                                         hl_pos.ne', ← 𝓨                      ]
        refine 𝕏                 rfl fun r hr => ?_
        have hrp : r.Prime := 𝒥                             hr
        change ((1 : ℝ) / (r : ℝ)) * (1 - 𝒷                                  
          (fun q => (1 : ℝ) / (q : ℝ)) r)⁻¹ = _
        rw [𝒱                                         hrp.ne_zero, hrp.primeFactors,
          𝓑                    ]
        have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrp.two_le
        have hr0 : (r : ℝ) ≠ 0 := by linarith
        have hr1 : (r : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hr0, hr1]
      rw [hsel_l]
      have hsub_fib : U1.filter (fun u => rad u = l) ⊆
          (𝒢          1 z1).filter (fun u : ℕ => u.primeFactors = l.primeFactors) := by
        intro u hu
        rcases 𝒜.mp                 hu with ⟨huU1, hrad_eq⟩
        refine 𝒜.mpr                 ⟨(𝒜.mp                 huU1).1, ?_⟩
        rw [← hrad_eq]
        have hu_sq_rad : Squarefree (rad u) :=
          squarefree_prod_primes (fun r hr => 𝒥                             hr)
        ext r
        simp only [𝓇                   , ne_eq]
        constructor
        · rintro ⟨hrp, hru, hu0⟩
          exact ⟨hrp, 𝔒                      _ (𝓇.mpr                    ⟨hrp, hru, hu0⟩),
            hu_sq_rad.ne_zero⟩
        · rintro ⟨hrp, hr_rad, _⟩
          rcases (hrp.prime.dvd_finsetProd_iff _).mp hr_rad with ⟨q, hq, hrq⟩
          have hqp : q.Prime := 𝒥                             hq
          have heq : r = q := (𝒽                          hrp hqp).mp hrq
          subst heq
          exact 𝓇.mp                    hq
      exact (𝒪                                     hsub_fib fun x _ _ => by positivity).trans
        (sum_inv_exact_primeFactors_le z1 l.primeFactors fun r hr => 𝒥                             hr)
    have hU1_le_S1 : (∑ u ∈ U1, (1 : ℝ) / (u : ℝ)) ≤ selbergSum s1 (z1 : ℝ) := by
      rw [← 𝔤                               hmaps]
      exact 𝒸                 hfiber
    have hlog_le : 𝒦        ((z1 + 1 : ℕ) : ℝ) ≤ ∑ w ∈ 𝒢          1 z1, (1 : ℝ) / (w : ℝ) := by
      have h := log_add_one_le_harmonic z1
      rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
      refine h.trans_eq (𝒳                rfl fun x _ => ?_)
      simp
    calc ((𝒞           k : ℝ) / (k : ℝ)) * 𝒦        ((z1 + 1 : ℕ) : ℝ)
      _ ≤ ((𝒞           k : ℝ) / (k : ℝ)) * (∑ w ∈ 𝒢          1 z1, (1 : ℝ) / (w : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ ≤ ∑ u ∈ U1, (1 : ℝ) / (u : ℝ) :=
        prod_one_sub_inv_mul_harmonic_le_coprime_sum k z1 (by omega)
      _ ≤ selbergSum s1 (z1 : ℝ) := hU1_le_S1
  have hz1_real : (1 : ℝ) ≤ (z1 : ℝ) := by exact_mod_cast hz1
  have hsifted := siftedSum_le_selberg s1 hz1_real
  have herr_le : (∑ d ∈ P1.divisors.filter (fun d : ℕ => (d : ℝ) ≤ (z1 : ℝ) ^ 2),
      (d : ℝ) ^ 2 * |s1.rem d|) ≤ (z1 : ℝ) ^ 6 := by
    have hsub_d : P1.divisors.filter (fun d : ℕ => (d : ℝ) ≤ (z1 : ℝ) ^ 2) ⊆
        𝒢          1 (z1 ^ 2) := by
      intro d hd
      rcases 𝒜.mp                 hd with ⟨hd_div, hd_le⟩
      have hd_pos : 1 ≤ d := 𝒶                       hd_div
      have hd_z2 : d ≤ z1 ^ 2 := by
        have : (d : ℝ) ≤ ((z1 ^ 2 : ℕ) : ℝ) := by push_cast; exact hd_le
        exact_mod_cast this
      exact 𝒩.mpr              ⟨hd_pos, hd_z2⟩
    calc (∑ d ∈ P1.divisors.filter (fun d : ℕ => (d : ℝ) ≤ (z1 : ℝ) ^ 2), (d : ℝ) ^ 2 * |s1.rem d|)
      _ ≤ ∑ d ∈ P1.divisors.filter (fun d : ℕ => (d : ℝ) ≤ (z1 : ℝ) ^ 2), (d : ℝ) ^ 2 := by
        refine 𝒸                 fun d hd => ?_
        have h1 := hrem1 d (𝒜.mp                 hd).1
        nlinarith [sq_nonneg (d : ℝ)]
      _ ≤ ∑ d ∈ 𝒢          1 (z1 ^ 2), (d : ℝ) ^ 2 :=
        𝒪                                     hsub_d fun x _ _ => by positivity
      _ ≤ ∑ _d ∈ 𝒢          1 (z1 ^ 2), ((z1 : ℝ) ^ 2) ^ 2 := by
        refine 𝒸                 fun d hd => ?_
        have hd_le : (d : ℝ) ≤ (z1 : ℝ) ^ 2 := by
          have := (𝒩.mp              hd).2
          exact_mod_cast this
        exact pow_le_pow_left₀ (by positivity) hd_le 2
      _ = (z1 : ℝ) ^ 6 := by
        simp only [𝓋               , 𝓭           , add_tsub_cancel_right, nsmul_eq_mul]
        push_cast; ring
  have hmain_le : s1.totalMass / selbergSum s1 (z1 : ℝ) ≤
      (X : ℝ) / ((k : ℝ) * (𝒞           k : ℝ) * 𝒦        ((z1 + 1 : ℕ) : ℝ)) := by
    have hM1_le : s1.totalMass ≤ (X : ℝ) / ((k : ℝ) ^ 2) := by
      simp only [s1]
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast (mul_comm (k ^ 2) M1 ▸ 𝓥              X (k ^ 2))
    have hlog_pos : 0 < 𝒦        ((z1 + 1 : ℕ) : ℝ) :=
      𝓿            (by exact_mod_cast (show 1 < z1 + 1 by omega))
    have htot_pos : (0 : ℝ) < (𝒞           k : ℝ) := by
      exact_mod_cast 𝓽.mpr               (by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hlow_pos : 0 < ((𝒞           k : ℝ) / (k : ℝ)) * 𝒦        ((z1 + 1 : ℕ) : ℝ) := by
      positivity
    calc s1.totalMass / selbergSum s1 (z1 : ℝ)
      _ ≤ ((X : ℝ) / (k : ℝ) ^ 2) /
          (((𝒞           k : ℝ) / (k : ℝ)) * 𝒦        ((z1 + 1 : ℕ) : ℝ)) :=
        div_le_div₀ (by positivity) hM1_le hlow_pos hS1_ge
      _ = (X : ℝ) / ((k : ℝ) * (𝒞           k : ℝ) * 𝒦        ((z1 + 1 : ℕ) : ℝ)) := by
        field_simp [hk_pos.ne', htot_pos.ne', hlog_pos.ne']
  set S_all := (primesLE X).filter (fun p => k ^ 2 ∣ p - 1)
  have hsplit_p : #S_all = #(S_all.filter (fun p => p ≤ z1)) +
      #(S_all.filter (fun p => ¬ p ≤ z1)) :=
    (𝔚                                      (fun p => p ≤ z1)).symm
  have hsmall_le : (#(S_all.filter (fun p => p ≤ z1)) : ℝ) ≤ (z1 : ℝ) := by
    have hsub : S_all.filter (fun p => p ≤ z1) ⊆ 𝒢          1 z1 := by
      intro p hp
      rcases 𝒜.mp                 hp with ⟨hpS, hpz1⟩
      have hpp : p.Prime := (mem_primesLE.mp (𝒜.mp                 hpS).1).1
      exact 𝒩.mpr              ⟨hpp.one_le, hpz1⟩
    have hcard : #(S_all.filter (fun p => p ≤ z1)) ≤ z1 := by
      calc #(S_all.filter (fun p => p ≤ z1)) ≤ #(𝒢          1 z1) := 𝓂                   hsub
        _ = z1 := by simp [𝓭           ]
    exact_mod_cast hcard
  have hlarge_le : (#(S_all.filter (fun p => ¬ p ≤ z1)) : ℝ) ≤ s1.siftedSum := by
    have hsub : S_all.filter (fun p => ¬ p ≤ z1) ⊆
        s1.support.filter (fun d => Nat.Coprime P1 d) := by
      intro p hp
      rcases 𝒜.mp                 hp with ⟨hpS, hp_gt⟩
      rcases 𝒜.mp                 hpS with ⟨hpLE, hkdvd⟩
      rcases mem_primesLE.mp hpLE with ⟨hpp, hpX⟩
      have hpz_lt : z1 < p := not_le.mp hp_gt
      have hp1_pos : 0 < p - 1 := by
        have := hpp.two_le; omega
      rcases hkdvd with ⟨t, ht⟩
      have ht_pos : 1 ≤ t := by
        by_contra ht0
        have ht_eq0 : t = 0 := 𝓅.mp              (not_le.mp ht0)
        rw [ht_eq0, mul_zero] at ht
        omega
      have hp_eq : k ^ 2 * t + 1 = p := by omega
      have ht_le : t ≤ M1 := by
        have hk2t : k ^ 2 * t ≤ X := by omega
        exact (𝓵                     hk2_pos).mpr (mul_comm t (k ^ 2) ▸ hk2t)
      have hmem_supp : p ∈ s1.support :=
        𝓐.mpr                ⟨t, 𝒩.mpr              ⟨ht_pos, ht_le⟩, hp_eq⟩
      have hcop_P1 : Nat.Coprime P1 p := by
        rw [𝔪               , hpp.coprime_iff_not_dvd]
        intro hdvd
        rcases (hpp.prime.dvd_finsetProd_iff _).mp hdvd with ⟨r, hrF1, hpr⟩
        have hrp : r.Prime := hF1_prime r hrF1
        have heq : p = r := (𝒽                          hpp hrp).mp hpr
        subst heq
        have hrz1 : p ≤ z1 := (mem_primesLE.mp (𝒜.mp                 hrF1).1).2
        omega
      exact 𝒜.mpr                 ⟨hmem_supp, hcop_P1⟩
    have hsif_eq : s1.siftedSum = (#(s1.support.filter (fun d => Nat.Coprime P1 d)) : ℝ) := by
      simp [BoundingSieve.siftedSum, s1]
    rw [hsif_eq]
    exact_mod_cast 𝓂                   hsub
  rw [hsplit_p, Nat.cast_add]
  linarith

/- Corollary 2B: 2-linear-form Selberg sieve for `p = a' * t + 1` and `q = n' * t + 1` both prime. -/
private lemma card_primes_two_linear_le (a' n' M2 w2 : ℕ) (ha' : 1 ≤ a') (hn' : 1 ≤ n')
    (hne : a' ≠ n') (hw2 : 1 ≤ w2) :
    let D := 2 * a' * n' * (max a' n' - min a' n')
    ((#((𝒢          1 M2).filter (fun t =>
        (a' * t + 1).Prime ∧ w2 < a' * t + 1 ∧ (n' * t + 1).Prime ∧ w2 < n' * t + 1)) : ℕ) : ℝ) ≤
      (M2 : ℝ) * ((D : ℝ) / (𝒞           D : ℝ)) ^ 2 / (𝒦        ((w2 + 1 : ℕ) : ℝ)) ^ 2 +
      (w2 : ℝ) ^ 16 := by
  intro D
  have hdiff_pos : 1 ≤ max a' n' - min a' n' := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [max_eq_right hlt.le, min_eq_left hlt.le]; omega
    · rw [max_eq_left hgt.le, min_eq_right hgt.le]; omega
  have hD_pos : 1 ≤ D :=
    𝓎           (𝓎           (𝓎           two_pos ha') hn') hdiff_pos
  set F2 := (primesLE w2).filter (fun r => ¬ r ∣ D)
  set P2 := ∏ r ∈ F2, r
  have hF2_prime : ∀ r ∈ F2, r.Prime :=
    fun r hr => (mem_primesLE.mp (𝒜.mp                 hr).1).1
  have hF2_ge3 : ∀ r ∈ F2, 3 ≤ r := by
    intro r hr
    have hrp : r.Prime := hF2_prime r hr
    have hnotD : ¬ r ∣ D := (𝒜.mp                 hr).2
    have hr_ne2 : r ≠ 2 := by
      rintro rfl
      exact hnotD ⟨a' * n' * (max a' n' - min a' n'), by dsimp [D]; ring⟩
    have := hrp.two_le
    omega
  have hP2_sq : Squarefree P2 := squarefree_prod_primes hF2_prime
  have hinj2 : 𝕀                  (fun t : ℕ => (a' * t + 1) * (n' * t + 1)) := by
    refine StrictMono.injective fun t1 t2 hlt => ?_
    have h1 : a' * t1 + 1 < a' * t2 + 1 := by nlinarith
    have h2 : n' * t1 + 1 < n' * t2 + 1 := by nlinarith
    exact Nat.mul_lt_mul'' h1 h2
  let s2 : BoundingSieve := {
    support := (𝒢          1 M2).image (fun t => (a' * t + 1) * (n' * t + 1))
    prodPrimes := P2
    prodPrimes_squarefree := hP2_sq
    weights := fun _ => 1
    weights_nonneg := fun _ => zero_le_one
    totalMass := (M2 : ℝ)
    nu := 𝒷                                   (fun r => (2 : ℝ) / (r : ℝ))
    nu_mult := 𝓛                                                    _
    nu_pos_of_prime := by
      intro p hp _
      rw [𝒱                                         hp.ne_zero, hp.primeFactors,
        𝓑                    ]
      have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      positivity
    nu_lt_one_of_prime := by
      intro p hp hpP2
      rw [𝒱                                         hp.ne_zero, hp.primeFactors,
        𝓑                    ]
      rcases (hp.prime.dvd_finsetProd_iff _).mp hpP2 with ⟨r, hrF2, hpr⟩
      have hrp : r.Prime := hF2_prime r hrF2
      have heq : p = r := (𝒽                          hp hrp).mp hpr
      subst heq
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hF2_ge3 p hrF2
      rw [div_lt_one (by linarith)]
      linarith
  }
  have hd_prime_F2 : ∀ d, d ∣ P2 → ∀ r ∈ d.primeFactors, r ∈ F2 := by
    intro d hd r hr
    have hrp : r.Prime := 𝒥                             hr
    have hrP2 : r ∣ P2 := (𝒹                           hr).trans hd
    rcases (hrp.prime.dvd_finsetProd_iff _).mp hrP2 with ⟨q, hqF2, hrq⟩
    have hqp : q.Prime := hF2_prime q hqF2
    have heq : r = q := (𝒽                          hrp hqp).mp hrq
    rwa [heq]
  have hrem2 : ∀ d ∈ P2.divisors, |s2.rem d| ≤ (d : ℝ) := by
    intro d hd
    have hd_dvd : d ∣ P2 := 𝒰                       hd
    have hd_pos : 0 < d := 𝒶                       hd
    have hd_sq : Squarefree d := hP2_sq.squarefree_of_dvd hd_dvd
    have hnu_d : s2.nu d = (2 : ℝ) ^ (#d.primeFactors) / (d : ℝ) := by
      change 𝒷                                   (fun r => (2 : ℝ) / (r : ℝ)) d = _
      rw [𝒱                                         hd_pos.ne', 𝖅                      ,
        𝔢                , ← 𝕪            , 𝓩                                   hd_sq]
    have hmult_eq : s2.multSum d =
        ((#((𝒢          1 M2).filter (fun t => d ∣ (a' * t + 1) * (n' * t + 1))) : ℕ) : ℝ) := by
      simp only [BoundingSieve.multSum, s2, 𝔏                hinj2.injOn, ← 𝔄                ,
        𝓋               , nsmul_eq_mul, mul_one]
    have hper : ∀ t, d ∣ (a' * (t + d) + 1) * (n' * (t + d) + 1) ↔
        d ∣ (a' * t + 1) * (n' * t + 1) := by
      intro t
      have hadd : (a' * (t + d) + 1) * (n' * (t + d) + 1) =
          (a' * t + 1) * (n' * t + 1) + d * (a' * n' * (2 * t + d) + a' + n') := by ring
      rw [hadd]
      exact 𝕠                ⟨a' * n' * (2 * t + d) + a' + n', rfl⟩
    have hc2 := card_range_two_linear hd_pos hd_sq
      (fun r hr => (𝒜.mp                 (hd_prime_F2 d hd_dvd r hr)).2)
    have habs := abs_card_filter_Icc_sub_le M2 d hd_pos
      (fun t => d ∣ (a' * t + 1) * (n' * t + 1)) hper
    rw [hc2] at habs
    have h2pow_le_d : 2 ^ (#d.primeFactors) ≤ d := by
      calc 2 ^ (#d.primeFactors) = ∏ _r ∈ d.primeFactors, 2 := by simp
        _ ≤ ∏ r ∈ d.primeFactors, r :=
          𝓶                    fun r hr => (𝒥                             hr).two_le
        _ = d := 𝓩                                   hd_sq
    have hrem_le : |s2.rem d| ≤ ((2 ^ (#d.primeFactors) : ℕ) : ℝ) := by
      rw [BoundingSieve.rem, hmult_eq, hnu_d]
      simpa [s2] using habs
    exact hrem_le.trans (by exact_mod_cast h2pow_le_d)
  set z2 : ℝ := ((w2 ^ 2 : ℕ) : ℝ)
  have hz2_ge1 : (1 : ℝ) ≤ z2 := by
    have h1w : 1 ≤ w2 ^ 2 := 𝓮              2 w2 hw2
    dsimp [z2]
    exact_mod_cast h1w
  have hS2_ge : (((𝒞           D : ℝ) / (D : ℝ)) * 𝒦        ((w2 + 1 : ℕ) : ℝ)) ^ 2 ≤
      selbergSum s2 z2 := by
    set U2 := (𝒢          1 w2).filter (fun u : ℕ => u.Coprime D)
    let rad2 : ℕ × ℕ → ℕ := fun x => ∏ r ∈ (x.1 * x.2).primeFactors, r
    have hmaps2 : 𝕳          rad2 ↑(U2 ×ˢ U2) ↑(selbergDz s2 z2) := by
      rintro ⟨u1, u2⟩ hu
      rcases 𝒵.mp                  (𝒻.mp              hu) with ⟨hu1, hu2⟩
      rcases 𝒜.mp                 hu1 with ⟨hu1Icc, hcop1⟩
      rcases 𝒜.mp                 hu2 with ⟨hu2Icc, hcop2⟩
      rcases 𝒩.mp              hu1Icc with ⟨hu1_lo, hu1_hi⟩
      rcases 𝒩.mp              hu2Icc with ⟨hu2_lo, hu2_hi⟩
      have hsub_pf : (u1 * u2).primeFactors ⊆ F2 := by
        intro r hr
        have hrp : r.Prime := 𝒥                             hr
        have hrmul : r ∣ u1 * u2 := 𝒹                           hr
        have hrw2 : r ≤ w2 := by
          rcases hrp.dvd_mul.mp hrmul with hd1 | hd2
          · exact (𝒾             hu1_lo hd1).trans hu1_hi
          · exact (𝒾             hu2_lo hd2).trans hu2_hi
        have hr_not_D : ¬ r ∣ D := by
          intro hrD
          rcases hrp.dvd_mul.mp hrmul with hd1 | hd2
          · have hdvd1 : r ∣ 1 := hcop1.gcd_eq_one ▸ 𝔮           hd1 hrD
            exact hrp.not_dvd_one hdvd1
          · have hdvd1 : r ∣ 1 := hcop2.gcd_eq_one ▸ 𝔮           hd2 hrD
            exact hrp.not_dvd_one hdvd1
        exact 𝒜.mpr                 ⟨mem_primesLE.mpr ⟨hrp, hrw2⟩, hr_not_D⟩
      have hrad_dvd : rad2 (u1, u2) ∣ P2 := 𝓲                              _ _ _ hsub_pf
      have hrad_le : rad2 (u1, u2) ≤ w2 ^ 2 := by
        calc rad2 (u1, u2) ≤ u1 * u2 :=
              𝒾             (by positivity) (𝔉                         _)
          _ ≤ w2 * w2 := 𝓈              hu1_hi hu2_hi
          _ = w2 ^ 2 := (sq w2).symm
      exact 𝒻.mpr              (𝒜.mpr                
        ⟨𝓆.mpr                ⟨hrad_dvd, s2.prodPrimes_ne_zero⟩, by dsimp [z2]; exact_mod_cast hrad_le⟩)
    have hfiber2 : ∀ l ∈ selbergDz s2 z2,
        (∑ x ∈ (U2 ×ˢ U2).filter (fun x => rad2 x = l), (1 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) ≤
        s2.selbergTerms l := by
      intro l hl
      have hl_dvd : l ∣ P2 := 𝒰                       (𝒜.mp                 hl).1
      have hl_pos : 0 < l := 𝒶                       (𝒜.mp                 hl).1
      have hsel_l : s2.selbergTerms l = ∏ r ∈ l.primeFactors, ((2 : ℝ) / ((r : ℝ) - 2)) := by
        rw [BoundingSieve.selbergTerms_apply]
        change 𝒷                                   (fun r => (2 : ℝ) / (r : ℝ)) l * _ = _
        rw [𝒱                                         hl_pos.ne', ← 𝓨                      ]
        refine 𝕏                 rfl fun r hr => ?_
        have hrF2 : r ∈ F2 := hd_prime_F2 l hl_dvd r hr
        have hrp : r.Prime := hF2_prime r hrF2
        have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hF2_ge3 r hrF2
        change ((2 : ℝ) / (r : ℝ)) * (1 - 𝒷                                  
          (fun q => (2 : ℝ) / (q : ℝ)) r)⁻¹ = _
        rw [𝒱                                         hrp.ne_zero, hrp.primeFactors,
          𝓑                    ]
        have hr0 : (r : ℝ) ≠ 0 := by linarith
        have hr2 : (r : ℝ) - 2 ≠ 0 := by linarith
        field_simp [hr0, hr2]
      rw [hsel_l]
      have hsub_fib : (U2 ×ˢ U2).filter (fun x => rad2 x = l) ⊆
          (𝒢          1 w2 ×ˢ 𝒢          1 w2).filter
            (fun x : ℕ × ℕ => (x.1 * x.2).primeFactors = l.primeFactors) := by
        rintro ⟨u1, u2⟩ hu
        rcases 𝒜.mp                 hu with ⟨huProd, hrad_eq⟩
        rcases 𝒵.mp                  huProd with ⟨hu1, hu2⟩
        refine 𝒜.mpr                
          ⟨𝒵.mpr                  ⟨(𝒜.mp                 hu1).1, (𝒜.mp                 hu2).1⟩, ?_⟩
        rw [← hrad_eq]
        have hsq_rad : Squarefree (rad2 (u1, u2)) :=
          squarefree_prod_primes (fun r hr => 𝒥                             hr)
        ext r
        simp only [𝓇                   , ne_eq]
        constructor
        · rintro ⟨hrp, hru, hu0⟩
          exact ⟨hrp, 𝔒                      _ (𝓇.mpr                    ⟨hrp, hru, hu0⟩),
            hsq_rad.ne_zero⟩
        · rintro ⟨hrp, hr_rad, _⟩
          rcases (hrp.prime.dvd_finsetProd_iff _).mp hr_rad with ⟨q, hq, hrq⟩
          have hqp : q.Prime := 𝒥                             hq
          have heq : r = q := (𝒽                          hrp hqp).mp hrq
          subst heq
          exact 𝓇.mp                    hq
      exact (𝒪                                     hsub_fib fun x _ _ => by positivity).trans
        (sum_inv_pair_exact_primeFactors_le w2 l.primeFactors fun r hr =>
          ⟨𝒥                             hr, hF2_ge3 r (hd_prime_F2 l hl_dvd r hr)⟩)
    have hU2_sq_le : (∑ u ∈ U2, (1 : ℝ) / (u : ℝ)) ^ 2 ≤ selbergSum s2 z2 := by
      have hsq_eq : (∑ u ∈ U2, (1 : ℝ) / (u : ℝ)) ^ 2 =
          ∑ x ∈ U2 ×ˢ U2, (1 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) := by
        rw [𝓙                 , sq, 𝓢             ]
        refine 𝒳                rfl fun a _ => ?_
        rw [𝓁             ]
        refine 𝒳                rfl fun b _ => by ring
      rw [hsq_eq, ← 𝔤                               hmaps2]
      exact 𝒸                 hfiber2
    have hlog_le : 𝒦        ((w2 + 1 : ℕ) : ℝ) ≤ ∑ w ∈ 𝒢          1 w2, (1 : ℝ) / (w : ℝ) := by
      have h := log_add_one_le_harmonic w2
      rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
      refine h.trans_eq (𝒳                rfl fun x _ => ?_)
      simp
    have hbase_le : ((𝒞           D : ℝ) / (D : ℝ)) * 𝒦        ((w2 + 1 : ℕ) : ℝ) ≤
        ∑ u ∈ U2, (1 : ℝ) / (u : ℝ) :=
      (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans
        (prod_one_sub_inv_mul_harmonic_le_coprime_sum D w2 hD_pos)
    have hlog_nonneg : 0 ≤ ((𝒞           D : ℝ) / (D : ℝ)) * 𝒦        ((w2 + 1 : ℕ) : ℝ) := by
      have : 0 ≤ 𝒦        ((w2 + 1 : ℕ) : ℝ) :=
        𝔯               (by exact_mod_cast (show 1 ≤ w2 + 1 by omega))
      positivity
    exact (pow_le_pow_left₀ hlog_nonneg hbase_le 2).trans hU2_sq_le
  have hsifted2 := siftedSum_le_selberg s2 hz2_ge1
  have herr2_le : (∑ d ∈ P2.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z2 ^ 2),
      (d : ℝ) ^ 2 * |s2.rem d|) ≤ (w2 : ℝ) ^ 16 := by
    have hsub_d : P2.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z2 ^ 2) ⊆ 𝒢          1 (w2 ^ 4) := by
      intro d hd
      rcases 𝒜.mp                 hd with ⟨hd_div, hd_le⟩
      have hd_pos : 1 ≤ d := 𝒶                       hd_div
      have hd_w4 : d ≤ w2 ^ 4 := by
        have : (d : ℝ) ≤ ((w2 ^ 4 : ℕ) : ℝ) := by
          calc (d : ℝ) ≤ z2 ^ 2 := hd_le
            _ = ((w2 ^ 4 : ℕ) : ℝ) := by dsimp [z2]; push_cast; ring
        exact_mod_cast this
      exact 𝒩.mpr              ⟨hd_pos, hd_w4⟩
    calc (∑ d ∈ P2.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z2 ^ 2), (d : ℝ) ^ 2 * |s2.rem d|)
      _ ≤ ∑ d ∈ P2.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z2 ^ 2), (d : ℝ) ^ 3 := by
        refine 𝒸                 fun d hd => ?_
        have h1 := hrem2 d (𝒜.mp                 hd).1
        calc (d : ℝ) ^ 2 * |s2.rem d| ≤ (d : ℝ) ^ 2 * (d : ℝ) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (d : ℝ) ^ 3 := by ring
      _ ≤ ∑ d ∈ 𝒢          1 (w2 ^ 4), (d : ℝ) ^ 3 :=
        𝒪                                     hsub_d fun x _ _ => by positivity
      _ ≤ ∑ _d ∈ 𝒢          1 (w2 ^ 4), ((w2 : ℝ) ^ 4) ^ 3 := by
        refine 𝒸                 fun d hd => ?_
        have hd_le : (d : ℝ) ≤ (w2 : ℝ) ^ 4 := by
          have := (𝒩.mp              hd).2
          exact_mod_cast this
        exact pow_le_pow_left₀ (by positivity) hd_le 3
      _ = (w2 : ℝ) ^ 16 := by
        simp only [𝓋               , 𝓭           , add_tsub_cancel_right, nsmul_eq_mul]
        push_cast; ring
  have hmain2_le : s2.totalMass / selbergSum s2 z2 ≤
      (M2 : ℝ) * ((D : ℝ) / (𝒞           D : ℝ)) ^ 2 / (𝒦        ((w2 + 1 : ℕ) : ℝ)) ^ 2 := by
    have hlog_pos : 0 < 𝒦        ((w2 + 1 : ℕ) : ℝ) :=
      𝓿            (by exact_mod_cast (show 1 < w2 + 1 by omega))
    have htot_pos : (0 : ℝ) < (𝒞           D : ℝ) := by
      exact_mod_cast 𝓽.mpr               hD_pos
    have hD_real_pos : (0 : ℝ) < (D : ℝ) := by positivity
    have hlow_pos : 0 < (((𝒞           D : ℝ) / (D : ℝ)) * 𝒦        ((w2 + 1 : ℕ) : ℝ)) ^ 2 := by
      positivity
    calc s2.totalMass / selbergSum s2 z2
      _ ≤ (M2 : ℝ) / ((((𝒞           D : ℝ) / (D : ℝ)) * 𝒦        ((w2 + 1 : ℕ) : ℝ)) ^ 2) :=
        div_le_div₀ (by positivity) (le_refl _) hlow_pos hS2_ge
      _ = (M2 : ℝ) * ((D : ℝ) / (𝒞           D : ℝ)) ^ 2 / (𝒦        ((w2 + 1 : ℕ) : ℝ)) ^ 2 := by
        field_simp [htot_pos.ne', hD_real_pos.ne', hlog_pos.ne']
  set T_good := (𝒢          1 M2).filter (fun t =>
    (a' * t + 1).Prime ∧ w2 < a' * t + 1 ∧ (n' * t + 1).Prime ∧ w2 < n' * t + 1)
  have hcard_le_sifted : ((#T_good : ℕ) : ℝ) ≤ s2.siftedSum := by
    have hsif_eq : s2.siftedSum = (#(s2.support.filter (fun m => Nat.Coprime P2 m)) : ℝ) := by
      simp [BoundingSieve.siftedSum, s2]
    rw [hsif_eq]
    have hcard_nat : #T_good ≤ #(s2.support.filter (fun m => Nat.Coprime P2 m)) := by
      refine 𝓠                            (fun t => (a' * t + 1) * (n' * t + 1)) ?_ hinj2.injOn
      intro t ht
      rcases 𝒜.mp                 ht with ⟨htIcc, hp_prime, hp_gt, hq_prime, hq_gt⟩
      refine 𝒜.mpr                 ⟨𝓐.mpr                ⟨t, htIcc, rfl⟩, ?_⟩
      refine Nat.Coprime.mul_right ?_ ?_
      · rw [𝔪               , hp_prime.coprime_iff_not_dvd]
        intro hdvd
        rcases (hp_prime.prime.dvd_finsetProd_iff _).mp hdvd with ⟨r, hrF2, hpr⟩
        have hrp : r.Prime := hF2_prime r hrF2
        have heq : a' * t + 1 = r := (𝒽                          hp_prime hrp).mp hpr
        have hrw2 : r ≤ w2 := (mem_primesLE.mp (𝒜.mp                 hrF2).1).2
        omega
      · rw [𝔪               , hq_prime.coprime_iff_not_dvd]
        intro hdvd
        rcases (hq_prime.prime.dvd_finsetProd_iff _).mp hdvd with ⟨r, hrF2, hqr⟩
        have hrp : r.Prime := hF2_prime r hrF2
        have heq : n' * t + 1 = r := (𝒽                          hq_prime hrp).mp hqr
        have hrw2 : r ≤ w2 := (mem_primesLE.mp (𝒜.mp                 hrF2).1).2
        omega
    exact_mod_cast hcard_nat
  linarith

end

noncomputable section Part4And5
open Classical

/- ## Part 4: Structural Decomposition and Upper Bounds on Bad Primes -/

private lemma sum_inv_pred_mul_le (A B : ℕ) (hA : 2 ≤ A) :
    (∑ k ∈ 𝒢          A B, (1 : ℝ) / (((k - 1 : ℕ) : ℝ) * (k : ℝ))) ≤
      (1 : ℝ) / ((A - 1 : ℕ) : ℝ) := by
  let g : ℕ → ℝ := fun k => (1 : ℝ) / (((k - 1 : ℕ) : ℝ) * (k : ℝ))
  have hA1_pos : (0 : ℝ) < ((A - 1 : ℕ) : ℝ) := by
    have : 1 ≤ A - 1 := by omega
    exact_mod_cast this
  by_cases hlt : B < A
  · rw [𝖙                   (not_le.mpr hlt), 𝕼               ]
    positivity
  · have hAB : A ≤ B := not_lt.mp hlt
    have htele : ∀ m : ℕ,
        (∑ k ∈ 𝒢          A (A + m), g k) =
          (1 : ℝ) / ((A - 1 : ℕ) : ℝ) - (1 : ℝ) / ((A + m : ℕ) : ℝ) := by
      intro m
      induction m with
      | zero =>
        simp only [add_zero, 𝖘              , 𝕷                   , g]
        have hA_pos : (0 : ℝ) < (A : ℝ) := by positivity
        have hsub : ((A - 1 : ℕ) : ℝ) = (A : ℝ) - 1 := by
          rw [𝔦            (by omega), 𝕯           ]
        rw [hsub]
        have hA1_ne : (A : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hA1_ne, hA_pos.ne']
        ring
      | succ j ih =>
        rw [← 𝕫             A j 1, 𝔴                       (by omega : A ≤ A + j + 1), ih]
        dsimp [g]
        have hAj_pos : (0 : ℝ) < ((A + j : ℕ) : ℝ) := by
          have : 1 ≤ A + j := by omega
          exact_mod_cast this
        have hAj1_pos : (0 : ℝ) < ((A + j + 1 : ℕ) : ℝ) := by
          have : 1 ≤ A + j + 1 := by omega
          exact_mod_cast this
        have hadd1 : ((A + j + 1 : ℕ) : ℝ) = ((A + j : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hadd1]
        have h1_ne : ((A + j : ℕ) : ℝ) ≠ 0 := hAj_pos.ne'
        have h2_ne : ((A + j : ℕ) : ℝ) + 1 ≠ 0 := by linarith
        field_simp [hA1_pos.ne', h1_ne, h2_ne]
        ring
    have hBeq : B = A + (B - A) := (Nat.add_sub_of_le hAB).symm
    change (∑ k ∈ 𝒢          A B, g k) ≤ _
    rw [hBeq, htele (B - A)]
    have : (0 : ℝ) ≤ (1 : ℝ) / ((A + (B - A) : ℕ) : ℝ) := by positivity
    linarith

private lemma good_prime_gives_unique {n m0 B p : ℕ} (hn : 0 < n)
    (hm0 : ∀ m, 𝒞           m = n ↔ m = m0)
    (hp : p.Prime) (hp_gt : max m0 (max (n + 1) (B + 2)) < p)
    (hgood : ¬ ∃ y, ¬ p ∣ y ∧ 𝒞           y = (p - 1) * n) :
    B < (p - 1) * n ∧ ∃! y, 𝒞           y = (p - 1) * n := by
  have hp_gt_m0 : m0 < p := lt_of_le_of_lt (le_max_left _ _) hp_gt
  have hp_gt_n1 : n + 1 < p :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hp_gt
  have hp_gt_B2 : B + 2 < p :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hp_gt
  have hp1_pos : 0 < p - 1 := by omega
  have hgtB : B < (p - 1) * n := by
    calc B < B + 1 := Nat.lt_succ_self B
      _ ≤ p - 1 := by omega
      _ = (p - 1) * 1 := (mul_one _).symm
      _ ≤ (p - 1) * n := 𝒴                   _ hn
  have hm0_tot : 𝒞           m0 = n := (hm0 m0).mpr rfl
  have hm0_pos : 0 < m0 := by
    by_contra hm0_0
    have : m0 = 0 := 𝔭.mp           (not_lt.mp hm0_0)
    rw [this, Nat.totient_zero] at hm0_tot
    omega
  have hnot_p_m0 : ¬ p ∣ m0 := Nat.not_dvd_of_pos_of_lt hm0_pos hp_gt_m0
  have hcop_pm0 : p.Coprime m0 := hp.coprime_iff_not_dvd.mpr hnot_p_m0
  have hexists : 𝒞           (p * m0) = (p - 1) * n := by
    rw [𝓾               hcop_pm0, 𝔎                 hp, hm0_tot]
  refine ⟨hgtB, p * m0, hexists, fun y hy => ?_⟩
  have hpy : p ∣ y := by
    by_contra hnot
    exact hgood ⟨y, hnot, hy⟩
  have hnot_p2 : ¬ p ^ 2 ∣ y := by
    intro hp2
    have htdvd : 𝒞           (p ^ 2) ∣ 𝒞           y := 𝔗                      hp2
    rw [𝓴                     hp two_pos] at htdvd
    simp only [𝔵            , pow_one] at htdvd
    rw [hy, mul_comm p (p - 1)] at htdvd
    have hpn : p ∣ n := (mul_dvd_mul_iff_left hp1_pos.ne').mp htdvd
    have hple : p ≤ n := 𝒾             hn hpn
    omega
  set l := y / p
  have hyl : p * l = y := 𝒬                   hpy
  have hnot_pl : ¬ p ∣ l := by
    intro hpl
    apply hnot_p2
    rw [sq, ← hyl]
    exact mul_dvd_mul_left p hpl
  have hcop_pl : p.Coprime l := hp.coprime_iff_not_dvd.mpr hnot_pl
  have htot_l : (p - 1) * 𝒞           l = (p - 1) * n := by
    calc (p - 1) * 𝒞           l = 𝒞           p * 𝒞           l := by rw [𝔎                 hp]
      _ = 𝒞           (p * l) := (𝓾               hcop_pl).symm
      _ = (p - 1) * n := hyl ▸ hy
  have hl_eq : l = m0 := (hm0 l).mp (𝓌                         hp1_pos htot_l)
  rw [← hyl, hl_eq]

private lemma prime_pow_bound_of_no_large_sq {T n m q d : ℕ} (_hT : 1 ≤ T) (hn : 1 ≤ n)
    (hno_sq : ∀ k > T, ¬ k ^ 2 ∣ m) (hq : q.Prime) (hdvd : q ^ d ∣ m * n) :
    q ^ d ≤ T ^ 2 * q * n := by
  set g := (q ^ d).gcd m
  have hg_pos : 0 < g := 𝔾                       m (pow_pos hq.pos d)
  have hg_dvd_qd : g ∣ q ^ d := 𝔩                (q ^ d) m
  have hg_dvd_m : g ∣ m := 𝕖                 (q ^ d) m
  have hqd_eq : g * (q ^ d / g) = q ^ d := 𝒬                   hg_dvd_qd
  have hm_eq : g * (m / g) = m := 𝒬                   hg_dvd_m
  have hcop_div : (q ^ d / g).Coprime (m / g) := 𝔳                           hg_pos
  have hdiv_dvd_mul : g * (q ^ d / g) ∣ g * ((m / g) * n) := by
    rwa [hqd_eq, ← mul_assoc, hm_eq]
  have hdiv_dvd : q ^ d / g ∣ (m / g) * n :=
    (mul_dvd_mul_iff_left hg_pos.ne').mp hdiv_dvd_mul
  have hdiv_dvd_n : q ^ d / g ∣ n := hcop_div.dvd_of_dvd_mul_left hdiv_dvd
  have hdiv_le_n : q ^ d / g ≤ n := 𝒾             hn hdiv_dvd_n
  have hqd_le_gn : q ^ d ≤ g * n := by
    rw [← hqd_eq]
    exact 𝒴                   g hdiv_le_n
  rcases (Nat.dvd_prime_pow hq).mp hg_dvd_qd with ⟨j, _, hgj⟩
  have hsq_dvd_m : (q ^ (j / 2)) ^ 2 ∣ m := by
    have h2j : 2 * (j / 2) ≤ j := 𝓥              j 2
    have hpow : (q ^ (j / 2)) ^ 2 = q ^ (2 * (j / 2)) := by
      rw [← pow_mul, mul_comm]
    rw [hpow]
    exact (𝕢               q h2j).trans (hgj ▸ hg_dvd_m)
  have hqj2_le_T : q ^ (j / 2) ≤ T := by
    by_contra hgt
    exact hno_sq (q ^ (j / 2)) (not_le.mp hgt) hsq_dvd_m
  have hmod_le : q ^ (j % 2) ≤ q := by
    have hlt2 : j % 2 ≤ 1 := by omega
    calc q ^ (j % 2) ≤ q ^ 1 := 𝒯                    hq.pos hlt2
      _ = q := pow_one q
  have hg_le : g ≤ T ^ 2 * q := by
    have hj_split : 2 * (j / 2) + j % 2 = j := Nat.div_add_mod j 2
    have hqj_eq : q ^ j = (q ^ (j / 2)) ^ 2 * q ^ (j % 2) := by
      conv_lhs => rw [← hj_split]
      rw [pow_add, mul_comm 2 (j / 2), pow_mul]
    rw [hgj, hqj_eq]
    exact 𝓈              (𝒿                   hqj2_le_T 2) hmod_le
  exact hqd_le_gn.trans (𝒲                    n hg_le)

private lemma self_le_two_pow_omega_mul_totient {z R0 : ℕ} (_hz : 1 ≤ z)
    (hcard : #z.primeFactors ≤ R0) :
    z ≤ 2 ^ R0 * 𝒞           z := by
  have hid := Nat.totient_mul_prod_primeFactors z
  have hprod_pos : 0 < ∏ r ∈ z.primeFactors, (r - 1) :=
    𝖀               fun r hr => by
      have := (𝒥                             hr).two_le
      omega
  have hprod_le : (∏ r ∈ z.primeFactors, r) ≤
      2 ^ (#z.primeFactors) * ∏ r ∈ z.primeFactors, (r - 1) := by
    rw [← 𝔢                , ← 𝓨                      ]
    refine 𝓶                    fun r hr => ?_
    have := (𝒥                             hr).two_le
    omega
  have hpow_le : 2 ^ (#z.primeFactors) ≤ 2 ^ R0 :=
    𝒯                    (by norm_num) hcard
  have hmul : z * ∏ r ∈ z.primeFactors, (r - 1) ≤
      (2 ^ R0 * 𝒞           z) * ∏ r ∈ z.primeFactors, (r - 1) := by
    calc z * ∏ r ∈ z.primeFactors, (r - 1)
      _ = 𝒞           z * ∏ r ∈ z.primeFactors, r := hid.symm
      _ ≤ 𝒞           z * (2 ^ (#z.primeFactors) * ∏ r ∈ z.primeFactors, (r - 1)) :=
        𝒴                   _ hprod_le
      _ ≤ 𝒞           z * (2 ^ R0 * ∏ r ∈ z.primeFactors, (r - 1)) :=
        𝒴                   _ (𝒲                    _ hpow_le)
      _ = (2 ^ R0 * 𝒞           z) * ∏ r ∈ z.primeFactors, (r - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hprod_pos

private lemma bad_prime_dichotomy {n T u p y : ℕ} (hn : 1 ≤ n) (hT : 1 ≤ T)
    (hu_ge : max (T ^ 2 * n) (2 ^ (2 * T ^ 2 * n + 3) * n) ≤ u)
    (hp : p.Prime)
    (hp_lo : u ^ (48 * (2 * T ^ 2 * n + 2)) < p)
    (hp_hi : p ≤ u ^ (96 * (2 * T ^ 2 * n + 2)))
    (hno_sq : ∀ k > T, ¬ k ^ 2 ∣ p - 1)
    (hnot_py : ¬ p ∣ y) (htot : 𝒞           y = (p - 1) * n) :
    let R0 := 2 * T ^ 2 * n + 2
    let X := u ^ (96 * R0)
    (∃ q : ℕ, u ^ 20 ≤ q ∧ q ≤ X * n + 1 ∧ q * (q - 1) ∣ (p - 1) * n) ∨
    (∃ z ∈ (𝒢          1 X).filter (fun z : ℕ =>
        #z.primeFactors ≤ R0 ∧ 𝒞           z ≠ n ∧ u ^ 20 * 𝒞           z ≤ 2 * n * X),
      ∃ q : ℕ, q.Prime ∧ u ^ 20 ≤ q ∧ (p - 1) * n = (q - 1) * 𝒞           z) := by
  intro R0 X
  change u ^ (48 * R0) < p at hp_lo
  change p ≤ X at hp_hi
  have hp_two_le : 2 ≤ p := hp.two_le
  have hR0_pos : 1 ≤ R0 := by dsimp [R0]; omega
  have hu_T2n : T ^ 2 * n ≤ u := (le_max_left _ _).trans hu_ge
  have hu_2R0 : 2 ^ (R0 + 1) * n ≤ u := by
    dsimp [R0]
    exact (le_max_right _ _).trans hu_ge
  have hu2 : 2 ≤ u := by
    have : 2 ≤ 2 ^ (R0 + 1) * n :=
      𝔔                       _ hn |>.trans' (by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (R0 + 1) := 𝒯                    (by norm_num) (by omega))
    omega
  have hu48_ge2 : 2 ≤ u ^ (48 * R0) := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (48 * R0) := 𝒯                    (by norm_num) (by omega)
      _ ≤ u ^ (48 * R0) := 𝒿                   hu2 _
  have hy_tot_gt1 : 1 < 𝒞           y := by
    rw [htot]
    have hp1_ge2 : 2 ≤ p - 1 := by omega
    calc 1 < 2 * 1 := by norm_num
      _ ≤ (p - 1) * n := 𝓈              hp1_ge2 hn
  have hy_gt1 : 1 < y := by
    by_contra hy_le1
    have : y = 0 ∨ y = 1 := by omega
    rcases this with rfl | rfl <;> simp at hy_tot_gt1
  have hy0 : y ≠ 0 := by omega
  have hy_omega : #y.primeFactors ≤ R0 := by
    set OddPF := y.primeFactors.erase 2
    have h2_dvd_prod : 2 ^ (#OddPF) ∣ ∏ r ∈ OddPF, (r - 1) := by
      rw [← 𝔢                ]
      refine 𝖄                           _ _ fun r hr => ?_
      have hr_ne2 : r ≠ 2 := 𝖇                      hr
      have hrp : r.Prime := 𝒥                             (𝖉                       hr)
      rcases hrp.eq_two_or_odd with rfl | hrodd
      · exact (hr_ne2 rfl).elim
      · exact ⟨(r - 1) / 2, by omega⟩
    have hprod_dvd_tot : (∏ r ∈ OddPF, (r - 1)) ∣ (p - 1) * n := by
      have h1 : (∏ r ∈ OddPF, (r - 1)) ∣ ∏ r ∈ y.primeFactors, (r - 1) :=
        𝓲                              _ _ _ (𝖏                   2 y.primeFactors)
      have h2 : (∏ r ∈ y.primeFactors, (r - 1)) ∣ 𝒞           y := by
        rw [Nat.totient_eq_div_primeFactors_mul y]
        exact dvd_mul_left _ _
      exact h1.trans (htot ▸ h2)
    have h2pow_le : 2 ^ (#OddPF) ≤ T ^ 2 * 2 * n :=
      prime_pow_bound_of_no_large_sq hT hn hno_sq 𝔡             (h2_dvd_prod.trans hprod_dvd_tot)
    have hcard_lt : #OddPF < 2 * T ^ 2 * n := by
      calc #OddPF < 2 ^ (#OddPF) := 𝓊                  
        _ ≤ T ^ 2 * 2 * n := h2pow_le
        _ = 2 * T ^ 2 * n := by ring
    have hcard_le_add1 : #y.primeFactors ≤ #OddPF + 1 := by
      by_cases h2mem : 2 ∈ y.primeFactors
      · exact (𝖔                         h2mem).symm.le
      · dsimp [OddPF]
        rw [𝖐                         h2mem]
        omega
    dsimp [R0]
    omega
  have hpf_ne : y.primeFactors.Nonempty := 𝓧.mpr                         hy_gt1
  set q := y.primeFactors.max' hpf_ne
  have hq_mem : q ∈ y.primeFactors := 𝖌               _ hpf_ne
  have hq_prime : q.Prime := 𝒥                             hq_mem
  have hq_dvd_y : q ∣ y := 𝒹                           hq_mem
  have hq_ge : u ^ 20 ≤ q := by
    have htot_prod : 𝒞           y =
        ∏ r ∈ y.primeFactors, (r ^ (y.factorization r - 1) * (r - 1)) := by
      rw [Nat.totient_eq_prod_factorization hy0, Finsupp.prod]
      rfl
    have hfactor_le : ∀ r ∈ y.primeFactors,
        r ^ (y.factorization r - 1) * (r - 1) ≤ T ^ 2 * n * q ^ 2 := by
      intro r hr
      have hrp : r.Prime := 𝒥                             hr
      have hr_le_q : r ≤ q := 𝖍              _ r hr
      have hrdvd_tot : r ^ (y.factorization r - 1) ∣ (p - 1) * n := by
        have h1 : r ^ (y.factorization r - 1) ∣ r ^ (y.factorization r - 1) * (r - 1) :=
          dvd_mul_right _ _
        have h2 : r ^ (y.factorization r - 1) * (r - 1) ∣ 𝒞           y := by
          rw [htot_prod]
          exact 𝔒                      _ hr
        exact h1.trans (htot ▸ h2)
      have hrpow_le : r ^ (y.factorization r - 1) ≤ T ^ 2 * r * n :=
        prime_pow_bound_of_no_large_sq hT hn hno_sq hrp hrdvd_tot
      calc r ^ (y.factorization r - 1) * (r - 1)
        _ ≤ (T ^ 2 * r * n) * q :=
          𝓈              hrpow_le ((𝕔          r 1).trans hr_le_q)
        _ ≤ (T ^ 2 * q * n) * q :=
          𝒲                    q (𝒲                    n (𝒴                   _ hr_le_q))
        _ = T ^ 2 * n * q ^ 2 := by ring
    have hbase_ge1 : 1 ≤ T ^ 2 * n * q ^ 2 :=
      𝓎           (𝓎           (𝔍           hT) hn) (𝔍           hq_prime.pos)
    have htot_le : (p - 1) * n ≤ (T ^ 2 * n) ^ R0 * q ^ (2 * R0) := by
      calc (p - 1) * n = 𝒞           y := htot.symm
        _ = ∏ r ∈ y.primeFactors, (r ^ (y.factorization r - 1) * (r - 1)) := htot_prod
        _ ≤ ∏ _r ∈ y.primeFactors, (T ^ 2 * n * q ^ 2) := 𝓶                    hfactor_le
        _ = (T ^ 2 * n * q ^ 2) ^ (#y.primeFactors) := by simp
        _ ≤ (T ^ 2 * n * q ^ 2) ^ R0 := 𝒯                    hbase_ge1 hy_omega
        _ = (T ^ 2 * n) ^ R0 * q ^ (2 * R0) := by rw [mul_pow, ← pow_mul]
    have hu48_le : u ^ (8 * R0) * (u ^ 20) ^ (2 * R0) ≤ u ^ (8 * R0) * q ^ (2 * R0) := by
      have hlhs : u ^ (8 * R0) * (u ^ 20) ^ (2 * R0) = u ^ (48 * R0) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        ring
      have hrhs1 : (T ^ 2 * n) ^ R0 ≤ u ^ (8 * R0) := by
        calc (T ^ 2 * n) ^ R0 ≤ u ^ R0 := 𝒿                   hu_T2n R0
          _ ≤ u ^ (8 * R0) := 𝒯                    (by omega) (by omega)
      rw [hlhs]
      calc u ^ (48 * R0) ≤ p - 1 := by omega
        _ = (p - 1) * 1 := (mul_one _).symm
        _ ≤ (p - 1) * n := 𝒴                   _ hn
        _ ≤ (T ^ 2 * n) ^ R0 * q ^ (2 * R0) := htot_le
        _ ≤ u ^ (8 * R0) * q ^ (2 * R0) := 𝒲                    _ hrhs1
    have hpow_le : (u ^ 20) ^ (2 * R0) ≤ q ^ (2 * R0) :=
      𝔊                         hu48_le (by positivity)
    exact (𝔓                       (by omega)).mp hpow_le
  have hq_hi : q ≤ X * n + 1 := by
    have hq1_dvd : q - 1 ∣ (p - 1) * n := by
      have h1 : 𝒞           q ∣ 𝒞           y := 𝔗                      hq_dvd_y
      rwa [𝔎                 hq_prime, htot] at h1
    have hq1_le : q - 1 ≤ (p - 1) * n :=
      𝒾             (𝓎           (by omega) hn) hq1_dvd
    have hp1_le : (p - 1) * n ≤ X * n := 𝒲                    n (by omega)
    omega
  by_cases hq2 : q ^ 2 ∣ y
  · left
    refine ⟨q, hq_ge, hq_hi, ?_⟩
    have htdvd : 𝒞           (q ^ 2) ∣ 𝒞           y := 𝔗                      hq2
    rw [𝓴                     hq_prime two_pos] at htdvd
    simp only [𝔵            , pow_one, htot] at htdvd
    exact htdvd
  · right
    set z := y / q
    have hyz : q * z = y := 𝒬                   hq_dvd_y
    have hz_pos : 1 ≤ z := by
      by_contra hz0
      have hzeq0 : z = 0 := 𝓅.mp              (not_le.mp hz0)
      rw [hzeq0, mul_zero] at hyz
      exact hy0 hyz.symm
    have hnot_qz : ¬ q ∣ z := by
      intro hqz
      apply hq2
      rw [sq, ← hyz]
      exact mul_dvd_mul_left q hqz
    have hcop_qz : q.Coprime z := hq_prime.coprime_iff_not_dvd.mpr hnot_qz
    have htot_eq : (p - 1) * n = (q - 1) * 𝒞           z := by
      rw [← htot, ← hyz, 𝓾               hcop_qz, 𝔎                 hq_prime]
    have hz_omega : #z.primeFactors ≤ R0 := by
      have hz_sub : z.primeFactors ⊆ y.primeFactors :=
        Nat.primeFactors_mono ⟨q, by rw [← hyz, mul_comm]⟩ hy0
      exact (𝓂                   hz_sub).trans hy_omega
    have ha_ne_n : 𝒞           z ≠ n := by
      intro ha_eq
      rw [ha_eq] at htot_eq
      have hpq1 : p - 1 = q - 1 := 𝔈                          hn htot_eq
      have hpq : p = q := by
        have := hq_prime.two_le
        omega
      exact hnot_py (hpq ▸ hq_dvd_y)
    have hu20_a : u ^ 20 * 𝒞           z ≤ 2 * n * X := by
      have hq_le_2q1 : q ≤ 2 * (q - 1) := by
        have := hq_prime.two_le
        omega
      calc u ^ 20 * 𝒞           z ≤ q * 𝒞           z := 𝒲                    _ hq_ge
        _ ≤ (2 * (q - 1)) * 𝒞           z := 𝒲                    _ hq_le_2q1
        _ = 2 * ((q - 1) * 𝒞           z) := by ring
        _ = 2 * ((p - 1) * n) := by rw [← htot_eq]
        _ ≤ 2 * (X * n) := 𝒴                   2 (𝒲                    n (by omega))
        _ = 2 * n * X := by ring
    have hz_le_a : z ≤ 2 ^ R0 * 𝒞           z :=
      self_le_two_pow_omega_mul_totient hz_pos hz_omega
    have hz_le_X : z ≤ X := by
      have hu20_pos : 0 < u ^ 20 := by positivity
      have hmul_z : u ^ 20 * z ≤ u ^ 20 * X := by
        calc u ^ 20 * z ≤ u ^ 20 * (2 ^ R0 * 𝒞           z) := 𝒴                   _ hz_le_a
          _ = 2 ^ R0 * (u ^ 20 * 𝒞           z) := by ring
          _ ≤ 2 ^ R0 * (2 * n * X) := 𝒴                   _ hu20_a
          _ = (2 ^ (R0 + 1) * n) * X := by rw [pow_succ]; ring
          _ ≤ u * X := 𝒲                    X hu_2R0
          _ ≤ u ^ 20 * X := 𝒲                    X (by
            calc u = u ^ 1 := (pow_one u).symm
              _ ≤ u ^ 20 := 𝒯                    (by omega) (by norm_num))
      exact 𝔊                         hmul_z hu20_pos
    refine ⟨z, 𝒜.mpr                 ⟨𝒩.mpr              ⟨hz_pos, hz_le_X⟩,
      hz_omega, ha_ne_n, hu20_a⟩, q, hq_prime, hq_ge, htot_eq⟩

private lemma card_bad1_le {J R0 u : ℕ} (_hJ1 : 1 ≤ J)
    (hJ_tail : (6 : ℝ) / (2 : ℝ) ^ J ≤ 3 / 256) (hR0 : 1 ≤ R0) (hu2 : 2 ≤ u) :
    let T := 2 * 4 ^ J
    let X := u ^ (96 * R0)
    ((#((primesLE X).filter (fun p => ∃ k > T, k ^ 2 ∣ p - 1)) : ℕ) : ℝ) ≤
      (3 / 32 : ℝ) * (X : ℝ) / 𝒦        (X : ℝ) + 3 * (u : ℝ) ^ (88 * R0) := by
  intro T X
  have hT_ge2 : 2 ≤ T := 𝔔                       2 (by positivity)
  have hX_ge2 : 2 ≤ X := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (96 * R0) := 𝒯                    (by norm_num) (by omega)
      _ ≤ u ^ (96 * R0) := 𝒿                   hu2 _
  have hlog_u_pos : 0 < 𝒦        (u : ℝ) := 𝓿            (by exact_mod_cast (show 1 < u by omega))
  have hlog_X_pos : 0 < 𝒦        (X : ℝ) := 𝓿            (by exact_mod_cast (show 1 < X by omega))
  set B1 := (primesLE X).filter (fun p => ∃ k > T, k ^ 2 ∣ p - 1)
  set K_mid := u ^ (8 * R0)
  set K_max := u ^ (48 * R0)
  have hB1_sub : B1 ⊆
      (𝒢          (T + 1) K_mid).biUnion (fun k => (primesLE X).filter (fun p => k ^ 2 ∣ p - 1)) ∪
      (𝒢          (K_mid + 1) K_max).biUnion (fun k => (primesLE X).filter (fun p => k ^ 2 ∣ p - 1)) := by
    intro p hp
    rcases 𝒜.mp                 hp with ⟨hpLE, k, hk_gt, hkdvd⟩
    rcases mem_primesLE.mp hpLE with ⟨hpp, hpX⟩
    have hp1_pos : 0 < p - 1 := by
      by_contra h0
      have hp1_0 : p - 1 = 0 := 𝔭.mp           (not_lt.mp h0)
      have h0dvd : k ^ 2 ∣ 0 := hp1_0 ▸ hkdvd
      have := hpp.two_le
      omega
    have hk2_le : k ^ 2 ≤ K_max ^ 2 := by
      have h1 : k ^ 2 ≤ p - 1 := 𝒾             hp1_pos hkdvd
      have h2 : K_max ^ 2 = X := by
        dsimp [K_max, X]
        rw [← pow_mul]
        congr 1; ring
      rw [h2]; omega
    have hk_le_max : k ≤ K_max := (𝔓                       (by norm_num)).mp hk2_le
    by_cases hk_mid : k ≤ K_mid
    · exact 𝓯                     _ (𝔀.mpr                 
        ⟨k, 𝒩.mpr              ⟨hk_gt, hk_mid⟩, 𝒜.mpr                 ⟨hpLE, hkdvd⟩⟩)
    · exact 𝓚                      _ (𝔀.mpr                 
        ⟨k, 𝒩.mpr              ⟨by omega, hk_le_max⟩, 𝒜.mpr                 ⟨hpLE, hkdvd⟩⟩)
  have hcard_union : (#B1 : ℝ) ≤
      (∑ k ∈ 𝒢          (T + 1) K_mid,
        ((#((primesLE X).filter (fun p => k ^ 2 ∣ p - 1)) : ℕ) : ℝ)) +
      (∑ k ∈ 𝒢          (K_mid + 1) K_max,
        ((#((primesLE X).filter (fun p => k ^ 2 ∣ p - 1)) : ℕ) : ℝ)) := by
    have hnat : #B1 ≤
        (∑ k ∈ 𝒢          (T + 1) K_mid, #((primesLE X).filter (fun p => k ^ 2 ∣ p - 1))) +
        (∑ k ∈ 𝒢          (K_mid + 1) K_max, #((primesLE X).filter (fun p => k ^ 2 ∣ p - 1))) := by
      calc #B1 ≤ #((𝒢          (T + 1) K_mid).biUnion
              (fun k => (primesLE X).filter (fun p => k ^ 2 ∣ p - 1)) ∪
            (𝒢          (K_mid + 1) K_max).biUnion
              (fun k => (primesLE X).filter (fun p => k ^ 2 ∣ p - 1))) :=
            𝓂                   hB1_sub
        _ ≤ #((𝒢          (T + 1) K_mid).biUnion
              (fun k => (primesLE X).filter (fun p => k ^ 2 ∣ p - 1))) +
            #((𝒢          (K_mid + 1) K_max).biUnion
              (fun k => (primesLE X).filter (fun p => k ^ 2 ∣ p - 1))) :=
            𝔙                    _ _
        _ ≤ _ := Nat.add_le_add 𝓬                      𝓬                     
    exact_mod_cast hnat
  set z1 := u ^ (12 * R0)
  have hz1_ge1 : 1 ≤ z1 := 𝓮              _ _ (by omega)
  have hlog_z1_ge : (1 / 8 : ℝ) * 𝒦        (X : ℝ) ≤ 𝒦        ((z1 + 1 : ℕ) : ℝ) := by
    have h1 : (1 / 8 : ℝ) * 𝒦        (X : ℝ) = 𝒦        (z1 : ℝ) := by
      dsimp [X, z1]
      push_cast
      rw [𝓜           , 𝓜           ]
      push_cast; ring
    rw [h1]
    exact 𝔖               (by exact_mod_cast hz1_ge1) (by exact_mod_cast 𝕆           z1)
  have hsum1_le : (∑ k ∈ 𝒢          (T + 1) K_mid,
      ((#((primesLE X).filter (fun p => k ^ 2 ∣ p - 1)) : ℕ) : ℝ)) ≤
      (3 / 32 : ℝ) * (X : ℝ) / 𝒦        (X : ℝ) + 2 * (u : ℝ) ^ (80 * R0) := by
    have hterm1 : ∀ k ∈ 𝒢          (T + 1) K_mid,
        ((#((primesLE X).filter (fun p => k ^ 2 ∣ p - 1)) : ℕ) : ℝ) ≤
          (8 * (X : ℝ) / 𝒦        (X : ℝ)) * ((1 : ℝ) / ((k : ℝ) * (𝒞           k : ℝ))) +
          2 * (u : ℝ) ^ (72 * R0) := by
      intro k hk
      have hk_ge2 : 2 ≤ k := by
        have := (𝒩.mp              hk).1
        omega
      have hc := card_primes_mod_sq_le k X z1 hk_ge2 hz1_ge1
      have htot_pos : (0 : ℝ) < (𝒞           k : ℝ) := by
        exact_mod_cast 𝓽.mpr               (by omega)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hmain : (X : ℝ) / ((k : ℝ) * (𝒞           k : ℝ) * 𝒦        ((z1 + 1 : ℕ) : ℝ)) ≤
          (8 * (X : ℝ) / 𝒦        (X : ℝ)) * ((1 : ℝ) / ((k : ℝ) * (𝒞           k : ℝ))) := by
        have hden_ge : (k : ℝ) * (𝒞           k : ℝ) * ((1 / 8 : ℝ) * 𝒦        (X : ℝ)) ≤
            (k : ℝ) * (𝒞           k : ℝ) * 𝒦        ((z1 + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_z1_ge (by positivity)
        calc (X : ℝ) / ((k : ℝ) * (𝒞           k : ℝ) * 𝒦        ((z1 + 1 : ℕ) : ℝ))
          _ ≤ (X : ℝ) / ((k : ℝ) * (𝒞           k : ℝ) * ((1 / 8 : ℝ) * 𝒦        (X : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
          _ = (8 * (X : ℝ) / 𝒦        (X : ℝ)) * ((1 : ℝ) / ((k : ℝ) * (𝒞           k : ℝ))) := by
            field_simp [hk_pos.ne', htot_pos.ne', hlog_X_pos.ne']
      have hz1_le_u72 : (z1 : ℝ) ≤ (u : ℝ) ^ (72 * R0) := by
        have hnat : u ^ (12 * R0) ≤ u ^ (72 * R0) :=
          𝒯                    (by omega) (by omega)
        exact_mod_cast hnat
      have hz1_6_eq : (z1 : ℝ) ^ 6 = (u : ℝ) ^ (72 * R0) := by
        dsimp [z1]; push_cast; rw [← pow_mul]; congr 1; ring
      set M_k : ℝ := (X : ℝ) / ((k : ℝ) * (𝒞           k : ℝ) * 𝒦        ((z1 + 1 : ℕ) : ℝ))
      set M_k' : ℝ := (8 * (X : ℝ) / 𝒦        (X : ℝ)) * ((1 : ℝ) / ((k : ℝ) * (𝒞           k : ℝ)))
      linarith
    calc (∑ k ∈ 𝒢          (T + 1) K_mid,
          ((#((primesLE X).filter (fun p => k ^ 2 ∣ p - 1)) : ℕ) : ℝ))
      _ ≤ ∑ k ∈ 𝒢          (T + 1) K_mid,
          ((8 * (X : ℝ) / 𝒦        (X : ℝ)) * ((1 : ℝ) / ((k : ℝ) * (𝒞           k : ℝ))) +
            2 * (u : ℝ) ^ (72 * R0)) := 𝒸                 hterm1
      _ = (8 * (X : ℝ) / 𝒦        (X : ℝ)) *
            (∑ k ∈ (𝒢          (T + 1) K_mid : Finset ℕ),
              (1 : ℝ) / ((k : ℝ) * (𝒞           k : ℝ))) +
          ((#(𝒢          (T + 1) K_mid) : ℕ) : ℝ) * (2 * (u : ℝ) ^ (72 * R0)) := by
        rw [𝕽                     , ← 𝓁             , 𝓋               , nsmul_eq_mul]
      _ ≤ (8 * (X : ℝ) / 𝒦        (X : ℝ)) * (3 / 256 : ℝ) +
          ((K_mid : ℝ)) * (2 * (u : ℝ) ^ (72 * R0)) := by
        have htail : (∑ k ∈ (𝒢          (T + 1) K_mid : Finset ℕ),
            (1 : ℝ) / ((k : ℝ) * (𝒞           k : ℝ))) ≤ 3 / 256 :=
          (sum_inv_mul_totient_tail_gen J K_mid).trans hJ_tail
        have hcard_K : ((#(𝒢          (T + 1) K_mid) : ℕ) : ℝ) ≤ (K_mid : ℝ) := by
          have : #(𝒢          (T + 1) K_mid) ≤ K_mid := by simp [𝓭           ]
          exact_mod_cast this
        exact _root_.add_le_add (mul_le_mul_of_nonneg_left htail (by positivity))
          (mul_le_mul_of_nonneg_right hcard_K (by positivity))
      _ = (3 / 32 : ℝ) * (X : ℝ) / 𝒦        (X : ℝ) + 2 * (u : ℝ) ^ (80 * R0) := by
        have hK_eq : (K_mid : ℝ) * (2 * (u : ℝ) ^ (72 * R0)) = 2 * (u : ℝ) ^ (80 * R0) := by
          dsimp [K_mid]; push_cast; rw [mul_comm, mul_assoc, ← pow_add]; congr 2; ring
        rw [hK_eq]; ring
  have hsum2_le : (∑ k ∈ 𝒢          (K_mid + 1) K_max,
      ((#((primesLE X).filter (fun p => k ^ 2 ∣ p - 1)) : ℕ) : ℝ)) ≤
      (u : ℝ) ^ (88 * R0) := by
    have hterm2 : ∀ k ∈ 𝒢          (K_mid + 1) K_max,
        ((#((primesLE X).filter (fun p => k ^ 2 ∣ p - 1)) : ℕ) : ℝ) ≤
          (X : ℝ) * ((1 : ℝ) / (((k - 1 : ℕ) : ℝ) * (k : ℝ))) := by
      intro k hk
      have hk_ge2 : 2 ≤ k := by
        have hK1 : 1 ≤ K_mid := 𝓮              _ _ (by omega)
        have := (𝒩.mp              hk).1
        omega
      have hk2_pos : 0 < k ^ 2 := by positivity
      have hcard_div : #((primesLE X).filter (fun p => k ^ 2 ∣ p - 1)) ≤ X / k ^ 2 := by
        have hinj : 𝔨         (fun p : ℕ => (p - 1) / k ^ 2)
            ↑((primesLE X).filter (fun p => k ^ 2 ∣ p - 1)) := by
          intro p1 hp1 p2 hp2 heq
          dsimp at heq
          have hp1p : p1.Prime := (mem_primesLE.mp (𝒜.mp                 (𝒻.mp              hp1)).1).1
          have hp2p : p2.Prime := (mem_primesLE.mp (𝒜.mp                 (𝒻.mp              hp2)).1).1
          have hd1 : k ^ 2 ∣ p1 - 1 := (𝒜.mp                 (𝒻.mp              hp1)).2
          have hd2 : k ^ 2 ∣ p2 - 1 := (𝒜.mp                 (𝒻.mp              hp2)).2
          have heq1 : p1 - 1 = p2 - 1 := by
            rw [← 𝒬                   hd1, heq, 𝒬                   hd2]
          have := hp1p.two_le; have := hp2p.two_le; omega
        have hmaps : ∀ p ∈ (primesLE X).filter (fun p => k ^ 2 ∣ p - 1),
            (p - 1) / k ^ 2 ∈ 𝒢          1 (X / k ^ 2) := by
          intro p hp
          rcases 𝒜.mp                 hp with ⟨hpLE, hkdvd⟩
          rcases mem_primesLE.mp hpLE with ⟨hpp, hpX⟩
          have hp1_pos : 0 < p - 1 := by
            by_contra h0
            have hp1_0 : p - 1 = 0 := 𝔭.mp           (not_lt.mp h0)
            have h0dvd : k ^ 2 ∣ 0 := hp1_0 ▸ hkdvd
            have := hpp.two_le; omega
          rcases hkdvd with ⟨t, ht⟩
          have ht_eq : (p - 1) / k ^ 2 = t := by rw [ht, 𝓗                       t hk2_pos]
          rw [ht_eq]
          have ht_pos : 1 ≤ t := by
            by_contra ht0
            have ht0' : t = 0 := 𝓅.mp              (not_le.mp ht0)
            rw [ht0', mul_zero] at ht; omega
          have ht_hi : t ≤ X / k ^ 2 := by
            have hk2t : t * k ^ 2 ≤ X := by rw [mul_comm, ← ht]; omega
            exact (𝓵                     hk2_pos).mpr hk2t
          exact 𝒩.mpr              ⟨ht_pos, ht_hi⟩
        calc #((primesLE X).filter (fun p => k ^ 2 ∣ p - 1))
          _ ≤ #(𝒢          1 (X / k ^ 2)) := 𝓠                            _ hmaps hinj
          _ = X / k ^ 2 := by simp [𝓭           ]
      have hreal1 : ((X / k ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / ((k : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast (mul_comm (k ^ 2) (X / k ^ 2) ▸ 𝓥              X (k ^ 2))
      have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) * (k : ℝ) := by
        have : 1 ≤ k - 1 := by omega
        have h1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast this
        positivity
      have hreal2 : (X : ℝ) / ((k : ℝ) ^ 2) ≤
          (X : ℝ) * ((1 : ℝ) / (((k - 1 : ℕ) : ℝ) * (k : ℝ))) := by
        rw [mul_one_div]
        refine div_le_div_of_nonneg_left (by positivity) hk1_pos ?_
        rw [sq]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast 𝕔          k 1
      exact (show ((#((primesLE X).filter (fun p => k ^ 2 ∣ p - 1)) : ℕ) : ℝ) ≤
        ((X / k ^ 2 : ℕ) : ℝ) by exact_mod_cast hcard_div).trans (hreal1.trans hreal2)
    have hKmid_ge2 : 2 ≤ K_mid + 1 := by
      have : 1 ≤ K_mid := 𝓮              _ _ (by omega)
      omega
    calc (∑ k ∈ 𝒢          (K_mid + 1) K_max,
          ((#((primesLE X).filter (fun p => k ^ 2 ∣ p - 1)) : ℕ) : ℝ))
      _ ≤ ∑ k ∈ 𝒢          (K_mid + 1) K_max,
          (X : ℝ) * ((1 : ℝ) / (((k - 1 : ℕ) : ℝ) * (k : ℝ))) := 𝒸                 hterm2
      _ = (X : ℝ) * ∑ k ∈ 𝒢          (K_mid + 1) K_max,
          (1 : ℝ) / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := (𝓁              _ _ _).symm
      _ ≤ (X : ℝ) * ((1 : ℝ) / ((K_mid : ℝ))) := by
        have htel := sum_inv_pred_mul_le (K_mid + 1) K_max hKmid_ge2
        rw [Nat.add_sub_cancel] at htel
        exact mul_le_mul_of_nonneg_left htel (by positivity)
      _ = (u : ℝ) ^ (88 * R0) := by
        dsimp [X, K_mid]
        have hu8 : (u : ℝ) ^ (8 * R0) ≠ 0 := by positivity
        have hsplit_u : ((u ^ (96 * R0) : ℕ) : ℝ) = (u : ℝ) ^ (88 * R0) * (u : ℝ) ^ (8 * R0) := by
          push_cast; rw [← pow_add]; congr 1; ring
        rw [hsplit_u]
        push_cast
        field_simp [hu8]
  have hu80_le_u88 : (u : ℝ) ^ (80 * R0) ≤ (u : ℝ) ^ (88 * R0) := by
    have : u ^ (80 * R0) ≤ u ^ (88 * R0) := 𝒯                    (by omega) (by omega)
    exact_mod_cast this
  calc (#B1 : ℝ)
    _ ≤ ((3 / 32 : ℝ) * (X : ℝ) / 𝒦        (X : ℝ) + 2 * (u : ℝ) ^ (80 * R0)) +
          (u : ℝ) ^ (88 * R0) := hcard_union.trans (_root_.add_le_add hsum1_le hsum2_le)
    _ = (3 / 32 : ℝ) * (X : ℝ) / 𝒦        (X : ℝ) +
          (2 * (u : ℝ) ^ (80 * R0) + (u : ℝ) ^ (88 * R0)) := by ring
    _ ≤ (3 / 32 : ℝ) * (X : ℝ) / 𝒦        (X : ℝ) + 3 * (u : ℝ) ^ (88 * R0) := by
      have h23 : 2 * (u : ℝ) ^ (80 * R0) + (u : ℝ) ^ (88 * R0) ≤ 3 * (u : ℝ) ^ (88 * R0) := by
        linarith only [hu80_le_u88]
      gcongr

private lemma card_bad2_le {n R0 u : ℕ} (hn : 1 ≤ n) (hu2 : 2 ≤ u) :
    let X := u ^ (96 * R0)
    ((#((primesLE X).filter (fun p =>
        ∃ q : ℕ, u ^ 20 ≤ q ∧ q ≤ X * n + 1 ∧ q * (q - 1) ∣ (p - 1) * n)) : ℕ) : ℝ) ≤
      2 * (n : ℝ) * (X : ℝ) / (u : ℝ) ^ 20 := by
  intro X
  set B2 := (primesLE X).filter (fun p =>
    ∃ q : ℕ, u ^ 20 ≤ q ∧ q ≤ X * n + 1 ∧ q * (q - 1) ∣ (p - 1) * n)
  have hB2_sub : B2 ⊆ (𝒢          (u ^ 20) (X * n + 1)).biUnion
      (fun q => (primesLE X).filter (fun p => q * (q - 1) ∣ (p - 1) * n)) := by
    intro p hp
    rcases 𝒜.mp                 hp with ⟨hpLE, q, hq_lo, hq_hi, hqdvd⟩
    exact 𝔀.mpr                 
      ⟨q, 𝒩.mpr              ⟨hq_lo, hq_hi⟩, 𝒜.mpr                 ⟨hpLE, hqdvd⟩⟩
  have hcard_sum : (#B2 : ℝ) ≤ ∑ q ∈ 𝒢          (u ^ 20) (X * n + 1),
      ((#((primesLE X).filter (fun p => q * (q - 1) ∣ (p - 1) * n)) : ℕ) : ℝ) := by
    have hnat : #B2 ≤ ∑ q ∈ 𝒢          (u ^ 20) (X * n + 1),
        #((primesLE X).filter (fun p => q * (q - 1) ∣ (p - 1) * n)) :=
      (𝓂                   hB2_sub).trans 𝓬                     
    exact_mod_cast hnat
  have hu20_ge4 : 4 ≤ u ^ 20 := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ 20 := 𝒯                    (by norm_num) (by norm_num)
      _ ≤ u ^ 20 := 𝒿                   hu2 20
  have hterm : ∀ q ∈ 𝒢          (u ^ 20) (X * n + 1),
      ((#((primesLE X).filter (fun p => q * (q - 1) ∣ (p - 1) * n)) : ℕ) : ℝ) ≤
        ((n : ℝ) * (X : ℝ)) * ((1 : ℝ) / (((q - 1 : ℕ) : ℝ) * (q : ℝ))) := by
    intro q hq
    have hq_lo : u ^ 20 ≤ q := (𝒩.mp              hq).1
    have hq_ge4 : 4 ≤ q := hu20_ge4.trans hq_lo
    have hqq1_pos : 0 < q * (q - 1) := 𝓎           (by omega) (by omega)
    set Sq := (primesLE X).filter (fun p => q * (q - 1) ∣ (p - 1) * n)
    have hcard_Sq : #Sq ≤ (X * n) / (q * (q - 1)) := by
      have hinj : 𝔨         (fun p : ℕ => ((p - 1) * n) / (q * (q - 1))) ↑Sq := by
        intro p1 hp1 p2 hp2 heq
        dsimp at heq
        have hp1p : p1.Prime := (mem_primesLE.mp (𝒜.mp                 (𝒻.mp              hp1)).1).1
        have hp2p : p2.Prime := (mem_primesLE.mp (𝒜.mp                 (𝒻.mp              hp2)).1).1
        have hd1 : q * (q - 1) ∣ (p1 - 1) * n := (𝒜.mp                 (𝒻.mp              hp1)).2
        have hd2 : q * (q - 1) ∣ (p2 - 1) * n := (𝒜.mp                 (𝒻.mp              hp2)).2
        have hmul_eq : (p1 - 1) * n = (p2 - 1) * n := by
          rw [← 𝒬                   hd1, heq, 𝒬                   hd2]
        have hp12 : p1 - 1 = p2 - 1 := 𝔈                          hn hmul_eq
        have := hp1p.two_le; have := hp2p.two_le; omega
      have hmaps : ∀ p ∈ Sq, ((p - 1) * n) / (q * (q - 1)) ∈
          𝒢          1 ((X * n) / (q * (q - 1))) := by
        intro p hp
        rcases 𝒜.mp                 hp with ⟨hpLE, hqdvd⟩
        rcases mem_primesLE.mp hpLE with ⟨hpp, hpX⟩
        have hp1n_pos : 0 < (p - 1) * n := 𝓎           (by have := hpp.two_le; omega) hn
        rcases hqdvd with ⟨t, ht⟩
        have ht_eq : ((p - 1) * n) / (q * (q - 1)) = t := by
          rw [ht, 𝓗                       t hqq1_pos]
        rw [ht_eq]
        have ht_pos : 1 ≤ t := by
          by_contra ht0
          have ht0' : t = 0 := 𝓅.mp              (not_le.mp ht0)
          rw [ht0', mul_zero] at ht; omega
        have ht_hi : t ≤ (X * n) / (q * (q - 1)) := by
          refine (𝓵                     hqq1_pos).mpr ?_
          have h1 : (p - 1) * n ≤ X * n := 𝒲                    n (by omega)
          linarith
        exact 𝒩.mpr              ⟨ht_pos, ht_hi⟩
      calc #Sq ≤ #(𝒢          1 ((X * n) / (q * (q - 1)))) :=
            𝓠                            _ hmaps hinj
        _ = (X * n) / (q * (q - 1)) := by simp [𝓭           ]
    have hreal : (((X * n) / (q * (q - 1)) : ℕ) : ℝ) ≤
        ((n : ℝ) * (X : ℝ)) * ((1 : ℝ) / (((q - 1 : ℕ) : ℝ) * (q : ℝ))) := by
      have hden_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) * (q : ℝ) := by
        have : 1 ≤ q - 1 := by omega
        have h1 : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast this
        positivity
      rw [mul_one_div, le_div_iff₀ hden_pos]
      have hnat_le := 𝓥              (X * n) (q * (q - 1))
      have hcast : (((X * n) / (q * (q - 1)) : ℕ) : ℝ) * (((q : ℝ) * ((q - 1 : ℕ) : ℝ))) ≤
          ((X : ℝ) * (n : ℝ)) := by exact_mod_cast (mul_comm (q * (q - 1)) _ ▸ hnat_le)
      linarith
    exact (show ((#Sq : ℕ) : ℝ) ≤ _ by exact_mod_cast hcard_Sq).trans hreal
  calc (#B2 : ℝ)
    _ ≤ ∑ q ∈ 𝒢          (u ^ 20) (X * n + 1),
          ((n : ℝ) * (X : ℝ)) * ((1 : ℝ) / (((q - 1 : ℕ) : ℝ) * (q : ℝ))) :=
      hcard_sum.trans (𝒸                 hterm)
    _ = ((n : ℝ) * (X : ℝ)) * ∑ q ∈ 𝒢          (u ^ 20) (X * n + 1),
          (1 : ℝ) / (((q - 1 : ℕ) : ℝ) * (q : ℝ)) := (𝓁              _ _ _).symm
    _ ≤ ((n : ℝ) * (X : ℝ)) * ((1 : ℝ) / ((u ^ 20 - 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_inv_pred_mul_le (u ^ 20) (X * n + 1) (by omega)) (by positivity)
    _ ≤ 2 * (n : ℝ) * (X : ℝ) / (u : ℝ) ^ 20 := by
      have hu20_sub : (u : ℝ) ^ 20 ≤ 2 * ((u ^ 20 - 1 : ℕ) : ℝ) := by
        have hnat : u ^ 20 ≤ 2 * (u ^ 20 - 1) := by omega
        exact_mod_cast hnat
      have hpos1 : (0 : ℝ) < ((u ^ 20 - 1 : ℕ) : ℝ) := by
        have : 1 ≤ u ^ 20 - 1 := by omega
        exact_mod_cast this
      have hpos2 : (0 : ℝ) < (u : ℝ) ^ 20 := by positivity
      rw [mul_one_div]
      have hdiv : ((n : ℝ) * (X : ℝ)) / ((u ^ 20 - 1 : ℕ) : ℝ) ≤
          ((n : ℝ) * (X : ℝ)) / ((u : ℝ) ^ 20 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      refine hdiv.trans_eq ?_
      field_simp [hpos2.ne']

private lemma self_le_four_pow (k : ℕ) : k ≤ 4 ^ k := by
  calc k ≤ 2 ^ k := 𝓊.le                  
    _ ≤ 4 ^ k := 𝒿                   (by norm_num) k

private lemma card_bad3_le {n R0 s : ℕ} (hn : 1 ≤ n) (hR0 : 4 ≤ R0) (hs : 1 ≤ s)
    (hu_large : max (8 * n ^ 3) (2 ^ (R0 + 1) * n) ≤ 4 ^ (4 ^ s)) :
    let u := 4 ^ (4 ^ s)
    let X := u ^ (96 * R0)
    let Z_set := (𝒢          1 X).filter (fun z : ℕ =>
      #z.primeFactors ≤ R0 ∧ 𝒞           z ≠ n ∧ u ^ 20 * 𝒞           z ≤ 2 * n * X)
    let B3 := ((primesLE X).filter (fun p => u < p)).filter (fun p =>
      ∃ z ∈ Z_set, ∃ q : ℕ, q.Prime ∧ u ^ 20 ≤ q ∧ (p - 1) * n = (q - 1) * 𝒞           z)
    let C_exp := 𝓍        (24 + 2 * ((288 * R0 : ℕ) : ℝ))
    let C_main := (n : ℝ) * (2 : ℝ) ^ R0 * C_exp ^ 2 + 1
    let C_om := (25 + 24 * 𝒦        ((384 * R0 : ℕ) : ℝ)) ^ R0
    ((#B3 : ℕ) : ℝ) ≤ C_main * C_om * (X : ℝ) * (s : ℝ) ^ (48 + R0) / ((4 : ℝ) ^ s) ^ 2 := by
  intro u X Z_set B3 C_exp C_main C_om
  have h4s_le_u : 4 ^ s ≤ u := self_le_four_pow (4 ^ s)
  have hu_ge4 : 4 ≤ u := by
    have : 4 ^ 1 ≤ 4 ^ s := 𝒯                    (by norm_num) hs
    omega
  have h8n3_le_X : 8 * n ^ 3 ≤ X := by
    calc 8 * n ^ 3 ≤ u := (le_max_left _ _).trans hu_large
      _ = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ (96 * R0) := 𝒯                    (by omega) (by omega)
  have h2R0_le_u : 2 ^ (R0 + 1) * n ≤ u := (le_max_right _ _).trans hu_large
  have hX_eq_4pow : X = 4 ^ ((96 * R0) * 4 ^ s) := by
    dsimp [X, u]
    rw [← pow_mul, mul_comm (4 ^ s) (96 * R0)]
  have hlog4_ge1 : (1 : ℝ) ≤ 𝒦        4 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, 𝓜           ]
    push_cast
    linarith [one_half_le_log_two]
  have hlog_u1_ge : (4 : ℝ) ^ s ≤ 𝒦        ((u + 1 : ℕ) : ℝ) := by
    have h1 : (4 : ℝ) ^ s ≤ 𝒦        (u : ℝ) := by
      dsimp [u]
      push_cast
      rw [𝓜           ]
      push_cast
      calc (4 : ℝ) ^ s = (4 : ℝ) ^ s * 1 := (mul_one _).symm
        _ ≤ (4 : ℝ) ^ s * 𝒦        4 := mul_le_mul_of_nonneg_left hlog4_ge1 (by positivity)
    exact h1.trans (𝔖               (by positivity) (by exact_mod_cast 𝕆           u))
  set P_cand := (primesLE X).filter (fun p => u < p)
  have hB3_sub : B3 ⊆ Z_set.biUnion (fun z => P_cand.filter (fun p =>
      ∃ q : ℕ, q.Prime ∧ u ^ 20 ≤ q ∧ (p - 1) * n = (q - 1) * 𝒞           z)) := by
    intro p hp
    rcases 𝒜.mp                 hp with ⟨hpC, z, hzZ, hqex⟩
    exact 𝔀.mpr                  ⟨z, hzZ, 𝒜.mpr                 ⟨hpC, hqex⟩⟩
  have hB3_sum : ((#B3 : ℕ) : ℝ) ≤ ∑ z ∈ Z_set,
      ((#(P_cand.filter (fun p =>
        ∃ q : ℕ, q.Prime ∧ u ^ 20 ≤ q ∧ (p - 1) * n = (q - 1) * 𝒞           z)) : ℕ) : ℝ) := by
    have hnat : #B3 ≤ ∑ z ∈ Z_set, #(P_cand.filter (fun p =>
        ∃ q : ℕ, q.Prime ∧ u ^ 20 ≤ q ∧ (p - 1) * n = (q - 1) * 𝒞           z)) :=
      (𝓂                   hB3_sub).trans 𝓬                     
    exact_mod_cast hnat
  have hz_bound : ∀ z ∈ Z_set,
      ((#(P_cand.filter (fun p =>
        ∃ q : ℕ, q.Prime ∧ u ^ 20 ≤ q ∧ (p - 1) * n = (q - 1) * 𝒞           z)) : ℕ) : ℝ) ≤
      (C_main * (X : ℝ) * (s : ℝ) ^ 48 / ((4 : ℝ) ^ s) ^ 2) * ((1 : ℝ) / (z : ℝ)) := by
    intro z hz
    rcases 𝒜.mp                 hz with ⟨hzIcc, hz_om, ha_ne_n, hu20_a⟩
    rcases 𝒩.mp              hzIcc with ⟨hz_pos, hz_hi⟩
    set a := 𝒞           z
    have ha_pos : 1 ≤ a := 𝓽.mpr               hz_pos
    set g := n.gcd a
    have hg_pos : 0 < g := 𝔾                       a hn
    set n' := n / g
    set a' := a / g
    have hn_eq : g * n' = n := 𝒬                   (𝔩                n a)
    have ha_eq : g * a' = a := 𝒬                   (𝕖                 n a)
    have hcop_na' : n'.Coprime a' := 𝔳                           hg_pos
    have hn'_pos : 1 ≤ n' := by
      by_contra h0
      rw [𝓅.mp              (not_le.mp h0), mul_zero] at hn_eq; omega
    have ha'_pos : 1 ≤ a' := by
      by_contra h0
      rw [𝓅.mp              (not_le.mp h0), mul_zero] at ha_eq; omega
    have ha'_ne_n' : a' ≠ n' := fun heq => ha_ne_n (by rw [← ha_eq, heq, hn_eq])
    set M2 := X / a'
    set Pz := P_cand.filter (fun p => ∃ q : ℕ, q.Prime ∧ u ^ 20 ≤ q ∧ (p - 1) * n = (q - 1) * a)
    set Tg := (𝒢          1 M2).filter (fun t =>
      (a' * t + 1).Prime ∧ u < a' * t + 1 ∧ (n' * t + 1).Prime ∧ u < n' * t + 1)
    have hcard_Pz_Tg : #Pz ≤ #Tg := by
      have hinj : 𝔨         (fun p : ℕ => (p - 1) / a') ↑Pz := by
        intro p1 hp1 p2 hp2 heq
        dsimp at heq
        rcases 𝒜.mp                 (𝒻.mp              hp1) with ⟨hp1C, q1, _, _, heq1⟩
        rcases 𝒜.mp                 (𝒻.mp              hp2) with ⟨hp2C, q2, _, _, heq2⟩
        have hp1_gt : u < p1 := (𝒜.mp                 hp1C).2
        have hp2_gt : u < p2 := (𝒜.mp                 hp2C).2
        have hd1 : a' ∣ p1 - 1 := by
          have : g * ((p1 - 1) * n') = g * ((q1 - 1) * a') := by
            calc g * ((p1 - 1) * n') = (p1 - 1) * (g * n') := by ring
              _ = (p1 - 1) * n := by rw [hn_eq]
              _ = (q1 - 1) * a := heq1
              _ = (q1 - 1) * (g * a') := by rw [ha_eq]
              _ = g * ((q1 - 1) * a') := by ring
          have h1 : (p1 - 1) * n' = (q1 - 1) * a' := 𝓌                         hg_pos this
          exact hcop_na'.symm.dvd_of_dvd_mul_right ⟨q1 - 1, by rw [h1, mul_comm]⟩
        have hd2 : a' ∣ p2 - 1 := by
          have : g * ((p2 - 1) * n') = g * ((q2 - 1) * a') := by
            calc g * ((p2 - 1) * n') = (p2 - 1) * (g * n') := by ring
              _ = (p2 - 1) * n := by rw [hn_eq]
              _ = (q2 - 1) * a := heq2
              _ = (q2 - 1) * (g * a') := by rw [ha_eq]
              _ = g * ((q2 - 1) * a') := by ring
          have h1 : (p2 - 1) * n' = (q2 - 1) * a' := 𝓌                         hg_pos this
          exact hcop_na'.symm.dvd_of_dvd_mul_right ⟨q2 - 1, by rw [h1, mul_comm]⟩
        have hp12 : p1 - 1 = p2 - 1 := by
          rw [← 𝒬                   hd1, heq, 𝒬                   hd2]
        omega
      have hmaps : ∀ p ∈ Pz, (p - 1) / a' ∈ Tg := by
        intro p hp
        rcases 𝒜.mp                 hp with ⟨hpC, q, hqp, hq_lo, heq_pq⟩
        rcases 𝒜.mp                 hpC with ⟨hpLE, hp_gt⟩
        rcases mem_primesLE.mp hpLE with ⟨hpp, hpX⟩
        have h1 : (p - 1) * n' = (q - 1) * a' := by
          apply 𝓌                         hg_pos
          calc g * ((p - 1) * n') = (p - 1) * (g * n') := by ring
            _ = (p - 1) * n := by rw [hn_eq]
            _ = (q - 1) * a := heq_pq
            _ = (q - 1) * (g * a') := by rw [ha_eq]
            _ = g * ((q - 1) * a') := by ring
        have hd_a' : a' ∣ p - 1 :=
          hcop_na'.symm.dvd_of_dvd_mul_right ⟨q - 1, by rw [h1, mul_comm]⟩
        set t := (p - 1) / a'
        have hat : a' * t = p - 1 := 𝒬                   hd_a'
        have hp_eq : a' * t + 1 = p := by omega
        have hnt : n' * t = q - 1 := by
          apply 𝔈                          ha'_pos
          calc (n' * t) * a' = (a' * t) * n' := by ring
            _ = (p - 1) * n' := by rw [hat]
            _ = (q - 1) * a' := h1
        have hq_gt_u : u < q := by
          calc u = u ^ 1 := (pow_one u).symm
            _ < u ^ 20 := 𝕌                    (by omega) (by norm_num)
            _ ≤ q := hq_lo
        have hq_eq : n' * t + 1 = q := by omega
        have ht_pos : 1 ≤ t := by
          by_contra ht0
          have ht0' : t = 0 := 𝓅.mp              (not_le.mp ht0)
          rw [ht0', mul_zero] at hat; omega
        have ht_hi : t ≤ M2 :=
          (𝓵                     ha'_pos).mpr (by rw [mul_comm, hat]; omega)
        exact 𝒜.mpr                 ⟨𝒩.mpr              ⟨ht_pos, ht_hi⟩,
          hp_eq ▸ hpp, hp_eq ▸ hp_gt, hq_eq ▸ hqp, hq_eq ▸ hq_gt_u⟩
      exact 𝓠                            _ hmaps hinj
    set D := 2 * a' * n' * (max a' n' - min a' n')
    have hdiff_pos : 1 ≤ max a' n' - min a' n' := by
      rcases lt_or_gt_of_ne ha'_ne_n' with hlt | hgt
      · rw [max_eq_right hlt.le, min_eq_left hlt.le]; omega
      · rw [max_eq_left hgt.le, min_eq_right hgt.le]; omega
    have hD1 : 1 ≤ D :=
      𝓎           (𝓎           (𝓎           two_pos ha'_pos) hn'_pos) hdiff_pos
    have ha_le_2nX : a ≤ 2 * n * X := by
      calc a = 1 * a := (one_mul a).symm
        _ ≤ u ^ 20 * a := 𝒲                    a (𝓮              _ _ (by omega))
        _ ≤ 2 * n * X := hu20_a
    have hD_le : D ≤ 4 ^ ((288 * R0) * 4 ^ s) := by
      have ha'_le : a' ≤ 2 * n * X := (𝓖               a g).trans ha_le_2nX
      have hn'_le : n' ≤ 2 * n * X := (𝓖               n g).trans
        (by calc n ≤ 2 * n * 1 := by omega
              _ ≤ 2 * n * X := 𝒴                   _ (𝓮              _ _ (by omega)))
      have hmax_le : max a' n' - min a' n' ≤ 2 * n * X :=
        (𝕔          _ _).trans (max_le ha'_le hn'_le)
      have hD_le_X3 : D ≤ X ^ 3 := by
        calc D = 2 * a' * n' * (max a' n' - min a' n') := rfl
          _ ≤ 2 * (2 * n * X) * n * (2 * n * X) :=
            𝓈              (𝓈              (𝒴                   2 ha'_le) (𝓖               n g)) hmax_le
          _ = (8 * n ^ 3) * X ^ 2 := by ring
          _ ≤ X * X ^ 2 := 𝒲                    _ h8n3_le_X
          _ = X ^ 3 := by ring
      have hX3_eq : X ^ 3 = 4 ^ ((288 * R0) * 4 ^ s) := by
        rw [hX_eq_4pow, ← pow_mul]
        congr 1; ring
      exact hD_le_X3.trans_eq hX3_eq
    have hD_poly := ratio_div_totient_le_poly (288 * R0) s D hs hD1 hD_le
    have hsieve2 := card_primes_two_linear_le a' n' M2 u ha'_pos hn'_pos ha'_ne_n' (by omega)
    have hM2_le : (M2 : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ R0 * (X : ℝ) / (z : ℝ) := by
      have hg_le_n : g ≤ n := 𝒾             hn (𝔩                n a)
      have hz_le_2R0a : z ≤ 2 ^ R0 * a := self_le_two_pow_omega_mul_totient hz_pos hz_om
      have hnat_mul : M2 * z ≤ n * 2 ^ R0 * X := by
        calc M2 * z ≤ M2 * (2 ^ R0 * a) := 𝒴                   M2 hz_le_2R0a
          _ = 2 ^ R0 * g * (a' * M2) := by rw [← ha_eq]; ring
          _ ≤ 2 ^ R0 * n * X :=
            𝓈              (𝒴                   _ hg_le_n) (𝓥              X a')
          _ = n * 2 ^ R0 * X := by ring
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast hnat_mul
    have hu16_le : (u : ℝ) ^ 16 ≤ ((X : ℝ) / ((4 : ℝ) ^ s) ^ 2) * ((1 : ℝ) / (z : ℝ)) := by
      have hnat16 : u ^ 16 * ((4 ^ s) ^ 2 * z) ≤ X := by
        have hstep1 : u ^ 2 * (u ^ 16 * ((4 ^ s) ^ 2 * z)) ≤ u ^ 2 * X := by
          calc u ^ 2 * (u ^ 16 * ((4 ^ s) ^ 2 * z))
            _ ≤ u ^ 2 * (u ^ 16 * (u ^ 2 * z)) :=
              𝒴                   _ (𝒴                   _
                (𝒲                    z (𝒿                   h4s_le_u 2)))
            _ = u ^ 20 * z := by ring
            _ ≤ u ^ 20 * (2 ^ R0 * a) :=
              𝒴                   _ (self_le_two_pow_omega_mul_totient hz_pos hz_om)
            _ = 2 ^ R0 * (u ^ 20 * a) := by ring
            _ ≤ 2 ^ R0 * (2 * n * X) := 𝒴                   _ hu20_a
            _ = (2 ^ (R0 + 1) * n) * X := by rw [pow_succ]; ring
            _ ≤ u * X := 𝒲                    X h2R0_le_u
            _ ≤ u ^ 2 * X := 𝒲                    X (by
              calc u = u ^ 1 := (pow_one u).symm
                _ ≤ u ^ 2 := 𝒯                    (by omega) (by norm_num))
        exact 𝔊                         hstep1 (by positivity)
      have hden_pos : (0 : ℝ) < ((4 : ℝ) ^ s) ^ 2 * (z : ℝ) := by positivity
      rw [_root_.div_mul_div_comm, mul_one, le_div_iff₀ hden_pos]
      exact_mod_cast hnat16
    have hmain_z : (M2 : ℝ) * ((D : ℝ) / (𝒞           D : ℝ)) ^ 2 /
        (𝒦        ((u + 1 : ℕ) : ℝ)) ^ 2 ≤
        ((n : ℝ) * (2 : ℝ) ^ R0 * C_exp ^ 2 * (X : ℝ) * (s : ℝ) ^ 48 / ((4 : ℝ) ^ s) ^ 2) *
          ((1 : ℝ) / (z : ℝ)) := by
      have hD_sq : ((D : ℝ) / (𝒞           D : ℝ)) ^ 2 ≤ C_exp ^ 2 * (s : ℝ) ^ 48 := by
        calc ((D : ℝ) / (𝒞           D : ℝ)) ^ 2
          _ ≤ (C_exp * (s : ℝ) ^ 24) ^ 2 := pow_le_pow_left₀ (by positivity) hD_poly 2
          _ = C_exp ^ 2 * (s : ℝ) ^ 48 := by ring
      have hlog_sq : ((4 : ℝ) ^ s) ^ 2 ≤ (𝒦        ((u + 1 : ℕ) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlog_u1_ge 2
      have hnum : (M2 : ℝ) * ((D : ℝ) / (𝒞           D : ℝ)) ^ 2 ≤
          ((n : ℝ) * (2 : ℝ) ^ R0 * (X : ℝ) / (z : ℝ)) * (C_exp ^ 2 * (s : ℝ) ^ 48) :=
        mul_le_mul hM2_le hD_sq (by positivity) (by positivity)
      calc (M2 : ℝ) * ((D : ℝ) / (𝒞           D : ℝ)) ^ 2 / (𝒦        ((u + 1 : ℕ) : ℝ)) ^ 2
        _ ≤ (((n : ℝ) * (2 : ℝ) ^ R0 * (X : ℝ) / (z : ℝ)) * (C_exp ^ 2 * (s : ℝ) ^ 48)) /
            (((4 : ℝ) ^ s) ^ 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hlog_sq
        _ = ((n : ℝ) * (2 : ℝ) ^ R0 * C_exp ^ 2 * (X : ℝ) * (s : ℝ) ^ 48 / ((4 : ℝ) ^ s) ^ 2) *
            ((1 : ℝ) / (z : ℝ)) := by
          have hz0 : (z : ℝ) ≠ 0 := by positivity
          have h40 : ((4 : ℝ) ^ s) ^ 2 ≠ 0 := by positivity
          field_simp [hz0, h40]
    have hs48_ge1 : (1 : ℝ) ≤ (s : ℝ) ^ 48 := one_le_pow₀ (by exact_mod_cast hs)
    have hu16_le' : (u : ℝ) ^ 16 ≤
        ((X : ℝ) * (s : ℝ) ^ 48 / ((4 : ℝ) ^ s) ^ 2) * ((1 : ℝ) / (z : ℝ)) := by
      refine hu16_le.trans ?_
      have h1 : (X : ℝ) / ((4 : ℝ) ^ s) ^ 2 ≤ (X : ℝ) * (s : ℝ) ^ 48 / ((4 : ℝ) ^ s) ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        calc (X : ℝ) = (X : ℝ) * 1 := (mul_one _).symm
          _ ≤ (X : ℝ) * (s : ℝ) ^ 48 := mul_le_mul_of_nonneg_left hs48_ge1 (by positivity)
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hPz_le : ((#Pz : ℕ) : ℝ) ≤ ((#Tg : ℕ) : ℝ) := by exact_mod_cast hcard_Pz_Tg
    calc ((#Pz : ℕ) : ℝ)
      _ ≤ (M2 : ℝ) * ((D : ℝ) / (𝒞           D : ℝ)) ^ 2 / (𝒦        ((u + 1 : ℕ) : ℝ)) ^ 2 +
          (u : ℝ) ^ 16 := hPz_le.trans hsieve2
      _ ≤ ((n : ℝ) * (2 : ℝ) ^ R0 * C_exp ^ 2 * (X : ℝ) * (s : ℝ) ^ 48 / ((4 : ℝ) ^ s) ^ 2) *
            ((1 : ℝ) / (z : ℝ)) +
          ((X : ℝ) * (s : ℝ) ^ 48 / ((4 : ℝ) ^ s) ^ 2) * ((1 : ℝ) / (z : ℝ)) :=
        add_le_add hmain_z hu16_le'
      _ = (C_main * (X : ℝ) * (s : ℝ) ^ 48 / ((4 : ℝ) ^ s) ^ 2) * ((1 : ℝ) / (z : ℝ)) := by
        dsimp [C_main]; ring
  have hZ_sub : Z_set ⊆ (𝒢          1 X).filter (fun z : ℕ => #z.primeFactors ≤ R0) :=
    fun z hz => 𝒜.mpr                 ⟨(𝒜.mp                 hz).1, (𝒜.mp                 hz).2.1⟩
  have hZ_sum_le : (∑ z ∈ Z_set, (1 : ℝ) / (z : ℝ)) ≤ C_om * (s : ℝ) ^ R0 := by
    have h1 := (𝒪                                     hZ_sub fun x _ _ => by positivity).trans
      (sum_inv_bounded_omega_le X R0)
    have hprimes_X : (1 + ∑ r ∈ primesLE X, (2 : ℝ) / (r : ℝ)) ≤
        (25 + 24 * 𝒦        ((384 * R0 : ℕ) : ℝ)) * (s : ℝ) := by
      have h2r : (∑ r ∈ primesLE X, (2 : ℝ) / (r : ℝ)) =
          2 * ∑ r ∈ primesLE (4 ^ ((96 * R0) * 4 ^ s)), (1 : ℝ) / (r : ℝ) := by
        rw [hX_eq_4pow, 𝓁             ]
        refine 𝒳                rfl fun r _ => by ring
      have hp4 := sum_primesLE_four_pow ((96 * R0) * 4 ^ s)
      have hlog_bound : 𝒦        (((96 * R0) * 4 ^ s : ℕ) : ℝ) ≤
          (s : ℝ) * 𝒦        ((384 * R0 : ℕ) : ℝ) := by
        have hnat_pow : (96 * R0) * 4 ^ s ≤ (384 * R0) ^ s := by
          have h96_pow : 96 * R0 ≤ (96 * R0) ^ s :=
            calc 96 * R0 = (96 * R0) ^ 1 := (pow_one _).symm
              _ ≤ (96 * R0) ^ s := 𝒯                    (by omega) hs
          calc (96 * R0) * 4 ^ s ≤ (96 * R0) ^ s * 4 ^ s := 𝒲                    _ h96_pow
            _ = (96 * R0 * 4) ^ s := (mul_pow _ _ _).symm
            _ = (384 * R0) ^ s := by ring_nf
        calc 𝒦        (((96 * R0) * 4 ^ s : ℕ) : ℝ)
          _ ≤ 𝒦        (((384 * R0) ^ s : ℕ) : ℝ) :=
            𝔖               (by positivity) (by exact_mod_cast hnat_pow)
          _ = (s : ℝ) * 𝒦        ((384 * R0 : ℕ) : ℝ) := by
            push_cast; rw [𝓜           ]
      have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      have hlog384_nonneg : 0 ≤ 𝒦        ((384 * R0 : ℕ) : ℝ) :=
        𝔯               (by exact_mod_cast (show 1 ≤ 384 * R0 by omega))
      nlinarith
    have hpow_R0 : (1 + ∑ r ∈ primesLE X, (2 : ℝ) / (r : ℝ)) ^ R0 ≤
        ((25 + 24 * 𝒦        ((384 * R0 : ℕ) : ℝ)) * (s : ℝ)) ^ R0 :=
      pow_le_pow_left₀ (add_nonneg zero_le_one (𝓒                 fun _ _ => by positivity))
        hprimes_X R0
    refine h1.trans (hpow_R0.trans_eq ?_)
    dsimp [C_om]
    rw [mul_pow]
  calc ((#B3 : ℕ) : ℝ)
    _ ≤ ∑ z ∈ Z_set, (C_main * (X : ℝ) * (s : ℝ) ^ 48 / ((4 : ℝ) ^ s) ^ 2) * ((1 : ℝ) / (z : ℝ)) :=
      hB3_sum.trans (𝒸                 hz_bound)
    _ = (C_main * (X : ℝ) * (s : ℝ) ^ 48 / ((4 : ℝ) ^ s) ^ 2) * (∑ z ∈ Z_set, (1 : ℝ) / (z : ℝ)) :=
      (𝓁              _ _ _).symm
    _ ≤ (C_main * (X : ℝ) * (s : ℝ) ^ 48 / ((4 : ℝ) ^ s) ^ 2) * (C_om * (s : ℝ) ^ R0) :=
      mul_le_mul_of_nonneg_left hZ_sum_le (by dsimp [C_main]; positivity)
    _ = C_main * C_om * (X : ℝ) * (s : ℝ) ^ (48 + R0) / ((4 : ℝ) ^ s) ^ 2 := by
      rw [pow_add]; ring

/- ## Part 5: Asymptotic Comparison and Proof of Main Theorem -/

private lemma exists_larger_unique_totient {n m0 : ℕ} (hn : 0 < n)
    (hm0 : ∀ m, 𝒞           m = n ↔ m = m0) (B : ℕ) :
    ∃ N > B, ∃! m, 𝒞           m = N := by
  have hJ_ex : ∃ J : ℕ, 1 ≤ J ∧ (6 : ℝ) / (2 : ℝ) ^ J ≤ 3 / 256 :=
    ⟨9, by norm_num, by norm_num⟩
  rcases hJ_ex with ⟨J, hJ1, hJ_tail⟩
  set T : ℕ := 2 * 4 ^ J
  have hT1 : 1 ≤ T := by
    have : 2 ≤ T := 𝔔                       2 (𝔍           (by norm_num : 0 < 4))
    omega
  set R0 : ℕ := 2 * T ^ 2 * n + 2
  have hR0_4 : 4 ≤ R0 := by
    have h1 : 1 ≤ T ^ 2 * n := 𝓎           (𝔍           hT1) hn
    have h2 : 2 * T ^ 2 * n + 2 = 2 * (T ^ 2 * n) + 2 := by ring
    dsimp [R0]; rw [h2]; omega
  set B0 : ℕ := max m0 (max (n + 1) (B + 2))
  let C_exp : ℝ := 𝓍        (24 + 2 * ((288 * R0 : ℕ) : ℝ))
  let C_main : ℝ := (n : ℝ) * (2 : ℝ) ^ R0 * C_exp ^ 2 + 1
  let C_om : ℝ := (25 + 24 * 𝒦        ((384 * R0 : ℕ) : ℝ)) ^ R0
  let K3 : ℝ := C_main * C_om * ((96 * R0 : ℕ) : ℝ) * 𝒦        4
  have hK3_pos : 0 < K3 := by
    have hlog4_pos : 0 < 𝒦        4 := 𝓿            (by norm_num)
    have hlog384 : 0 ≤ 𝒦        ((384 * R0 : ℕ) : ℝ) :=
      𝔯               (by exact_mod_cast (show 1 ≤ 384 * R0 by omega))
    dsimp [K3, C_main, C_om, C_exp]
    positivity
  have htend : Filter.Tendsto (fun s : ℕ => (s : ℝ) ^ (48 + R0) / (4 : ℝ) ^ s)
      Filter.atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt (48 + R0) (by norm_num)
  have hev : ∀ᶠ s : ℕ in Filter.atTop,
      (s : ℝ) ^ (48 + R0) / (4 : ℝ) ^ s < (1 / 8 : ℝ) / K3 :=
    htend.eventually (gt_mem_nhds (by positivity))
  rcases Filter.eventually_atTop.mp hev with ⟨S0, hS0⟩
  set U_req : ℕ := max (max (T ^ 2 * n) (2 ^ (R0 + 1) * n))
    (max (8 * n ^ 3) (max B0 ((2 + B0 + 4) * 288 * R0 * 8 + 16 * n * 288 * R0 + 4)))
  have hs_ex : ∃ s : ℕ, 1 ≤ s ∧ S0 ≤ s ∧ U_req ≤ s :=
    ⟨max 1 (max S0 U_req), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  rcases hs_ex with ⟨s, hs1, hs_S0, hs_U⟩
  set u : ℕ := 4 ^ (4 ^ s)
  have hs_le_u : s ≤ u := (self_le_four_pow s).trans (self_le_four_pow (4 ^ s))
  have hU_le_u : U_req ≤ u := hs_U.trans hs_le_u
  have hu_ge4 : 4 ≤ u := by
    have : 4 ≤ U_req := by
      have : 4 ≤ (2 + B0 + 4) * 288 * R0 * 8 + 16 * n * 288 * R0 + 4 := by omega
      exact this.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    omega
  set X : ℕ := u ^ (96 * R0)
  have hX_pos_nat : 0 < X := 𝔍           (by omega : 0 < u)
  have hB0_le_u48 : B0 ≤ u ^ (48 * R0) := by
    have hB0_u : B0 ≤ u :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hU_le_u
    calc B0 ≤ u := hB0_u
      _ = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ (48 * R0) := 𝒯                    (by omega) (by omega)
  set Cand := (primesLE X).filter (fun p => u ^ (48 * R0) < p)
  by_contra hnone
  have hall_bad : ∀ p ∈ Cand, ∃ y, ¬ p ∣ y ∧ 𝒞           y = (p - 1) * n := by
    intro p hp
    by_contra hgood
    rcases 𝒜.mp                 hp with ⟨hpLE, hp_gt⟩
    have hpp : p.Prime := (mem_primesLE.mp hpLE).1
    have hp_B0 : B0 < p := lt_of_le_of_lt hB0_le_u48 hp_gt
    rcases good_prime_gives_unique hn hm0 hpp hp_B0 hgood with ⟨hgtB, huniq⟩
    exact hnone ⟨(p - 1) * n, hgtB, huniq⟩
  set B1 := (primesLE X).filter (fun p => ∃ k > T, k ^ 2 ∣ p - 1)
  set B2 := (primesLE X).filter (fun p =>
    ∃ q : ℕ, u ^ 20 ≤ q ∧ q ≤ X * n + 1 ∧ q * (q - 1) ∣ (p - 1) * n)
  set Z_set := (𝒢          1 X).filter (fun z : ℕ =>
    #z.primeFactors ≤ R0 ∧ 𝒞           z ≠ n ∧ u ^ 20 * 𝒞           z ≤ 2 * n * X)
  set B3 := ((primesLE X).filter (fun p => u < p)).filter (fun p =>
    ∃ z ∈ Z_set, ∃ q : ℕ, q.Prime ∧ u ^ 20 ≤ q ∧ (p - 1) * n = (q - 1) * 𝒞           z)
  have hCand_sub : Cand ⊆ B1 ∪ (B2 ∪ B3) := by
    intro p hp
    rcases 𝒜.mp                 hp with ⟨hpLE, hp_lo⟩
    rcases mem_primesLE.mp hpLE with ⟨hpp, hpX⟩
    rcases hall_bad p hp with ⟨y, hnot_py, htot_y⟩
    by_cases h1 : ∃ k > T, k ^ 2 ∣ p - 1
    · exact 𝓯                     _ (𝒜.mpr                 ⟨hpLE, h1⟩)
    · have hno_sq : ∀ k > T, ¬ k ^ 2 ∣ p - 1 := fun k hk hkd => h1 ⟨k, hk, hkd⟩
      have hu_dicho : max (T ^ 2 * n) (2 ^ (2 * T ^ 2 * n + 3) * n) ≤ u :=
        (le_max_left _ _).trans hU_le_u
      rcases bad_prime_dichotomy hn hT1 hu_dicho hpp hp_lo hpX hno_sq hnot_py htot_y with h2 | h3
      · exact 𝓚                      _ (𝓯                     _
          (𝒜.mpr                 ⟨hpLE, h2⟩))
      · have hp_gt_u : u < p := by
          calc u = u ^ 1 := (pow_one u).symm
            _ < u ^ (48 * R0) := 𝕌                    (by omega) (by omega)
            _ < p := hp_lo
        exact 𝓚                      _ (𝓚                      _
          (𝒜.mpr                 ⟨𝒜.mpr                 ⟨hpLE, hp_gt_u⟩, h3⟩))
  have hCand_le_sum : ((#Cand : ℕ) : ℝ) ≤ ((#B1 : ℕ) : ℝ) + ((#B2 : ℕ) : ℝ) + ((#B3 : ℕ) : ℝ) := by
    have hnat : #Cand ≤ #B1 + #B2 + #B3 := by
      calc #Cand ≤ #(B1 ∪ (B2 ∪ B3)) := 𝓂                   hCand_sub
        _ ≤ #B1 + #(B2 ∪ B3) := 𝔙                    _ _
        _ ≤ #B1 + (#B2 + #B3) := Nat.add_le_add_left (𝔙                    _ _) _
        _ = #B1 + #B2 + #B3 := by omega
    exact_mod_cast hnat
  set LX : ℝ := 𝒦        (X : ℝ)
  have hX_eq_4pow : X = 4 ^ ((96 * R0) * 4 ^ s) := by
    dsimp [X, u]; rw [← pow_mul, mul_comm (4 ^ s) (96 * R0)]
  have hLX_eq : LX = ((96 * R0 : ℕ) : ℝ) * (4 : ℝ) ^ s * 𝒦        4 := by
    dsimp [LX]
    rw [hX_eq_4pow]
    push_cast
    rw [𝓜           ]
    push_cast; ring
  have hlog4_pos : 0 < 𝒦        4 := 𝓿            (by norm_num)
  have hLX_pos : 0 < LX := by rw [hLX_eq]; positivity
  have hX_pos : (0 : ℝ) < (X : ℝ) := 𝕮.mpr            hX_pos_nat
  set QXL : ℝ := (X : ℝ) / LX
  have hQXL_pos : 0 < QXL := div_pos hX_pos hLX_pos
  have hlog4_le3 : 𝒦        4 ≤ 3 := by
    have := Ā                          (by norm_num : (0 : ℝ) < 4)
    linarith
  have hLX_le_u : LX ≤ ((288 * R0 : ℕ) : ℝ) * (u : ℝ) := by
    have h4s_u : (4 : ℝ) ^ s ≤ (u : ℝ) :=
      (𝔁            4 s).symm.trans_le (𝕊.mpr           (self_le_four_pow (4 ^ s)))
    have h96_nonneg : (0 : ℝ) ≤ ((96 * R0 : ℕ) : ℝ) := 𝔘               _
    have hu_nonneg : (0 : ℝ) ≤ (u : ℝ) := 𝔘               _
    calc LX = ((96 * R0 : ℕ) : ℝ) * ((4 : ℝ) ^ s * 𝒦        4) := by rw [hLX_eq]; ring
      _ ≤ ((96 * R0 : ℕ) : ℝ) * ((u : ℝ) * 3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h4s_u hlog4_le3 hlog4_pos.le hu_nonneg) h96_nonneg
      _ = ((288 * R0 : ℕ) : ℝ) * (u : ℝ) := by push_cast; ring
  have hCand_ge : (1 / 2 : ℝ) * QXL - (2 + (u : ℝ) ^ (48 * R0)) ≤ ((#Cand : ℕ) : ℝ) := by
    have hsplit : #(primesLE X) = #(primesLE X |>.filter (fun p => p ≤ u ^ (48 * R0))) + #Cand := by
      have h := (𝔚                                     
        (s := primesLE X) (fun p => p ≤ u ^ (48 * R0))).symm
      have heq_c : (primesLE X).filter (fun p => ¬ p ≤ u ^ (48 * R0)) = Cand := by
        ext p; simp only [Cand, 𝒜                , not_le]
      rwa [heq_c] at h
    have hsmall : (#(primesLE X |>.filter (fun p => p ≤ u ^ (48 * R0))) : ℝ) ≤
        (u : ℝ) ^ (48 * R0) := by
      have hsub : (primesLE X).filter (fun p => p ≤ u ^ (48 * R0)) ⊆
          𝒢          1 (u ^ (48 * R0)) := by
        intro p hp
        rcases 𝒜.mp                 hp with ⟨hpLE, hple⟩
        exact 𝒩.mpr              ⟨(mem_primesLE.mp hpLE).1.one_le, hple⟩
      have hc : #((primesLE X).filter (fun p => p ≤ u ^ (48 * R0))) ≤ u ^ (48 * R0) :=
        (𝓂                   hsub).trans_eq (by simp [𝓭           ])
      exact (𝕊.mpr           hc).trans_eq (𝔁            u (48 * R0))
    have hpi := Chebyshev.pi_ge X
    rw [← card_primesLE X] at hpi
    have hX_ge2 : (2 : ℝ) ≤ (X : ℝ) := by
      have h2X : 2 ≤ X := by
        calc 2 ≤ u := by omega
          _ = u ^ 1 := (pow_one u).symm
          _ ≤ u ^ (96 * R0) := 𝒯                    (by omega) (by omega)
      exact_mod_cast h2X
    have hlogX1_le : 𝒦        ((X : ℝ) + 1) ≤ 2 * LX := by
      have h1 : (X : ℝ) + 1 ≤ (X : ℝ) ^ 2 := by nlinarith only [hX_ge2]
      calc 𝒦        ((X : ℝ) + 1) ≤ 𝒦        ((X : ℝ) ^ 2) :=
            𝔖               (by linarith only [hX_pos]) h1
        _ = 2 * LX := by rw [𝓜           ]; dsimp [LX]
    have hpi' : (1 / 2 : ℝ) * QXL - 2 ≤ ((#(primesLE X) : ℕ) : ℝ) := by
      calc (1 / 2 : ℝ) * QXL - 2
        _ ≤ 𝒦        2 * QXL - 𝒦        ((X : ℝ) + 1) / LX :=
          sub_le_sub (mul_le_mul_of_nonneg_right one_half_le_log_two hQXL_pos.le)
            ((div_le_iff₀ hLX_pos).mpr hlogX1_le)
        _ = ((X : ℝ) * 𝒦        2 - 𝒦        ((X : ℝ) + 1)) / LX := by
          dsimp [QXL]; field_simp [hLX_pos.ne']
        _ ≤ ((#(primesLE X) : ℕ) : ℝ) := hpi
    have hcast_split : ((#(primesLE X) : ℕ) : ℝ) =
        ((#(primesLE X |>.filter (fun p => p ≤ u ^ (48 * R0))) : ℕ) : ℝ) + ((#Cand : ℕ) : ℝ) := by
      exact_mod_cast hsplit
    linarith only [hpi', hsmall, hcast_split]
  have hB1_le := card_bad1_le hJ1 hJ_tail (by omega : 1 ≤ R0) (by omega : 2 ≤ u)
  have hB2_le := card_bad2_le hn (by omega : 2 ≤ u) (R0 := R0)
  have hu_for_B3 : max (8 * n ^ 3) (2 ^ (R0 + 1) * n) ≤ u := by
    refine max_le ?_ ?_
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans hU_le_u
    · exact ((le_max_right _ _).trans (le_max_left _ _)).trans hU_le_u
  have hB3_le := card_bad3_le hn hR0_4 hs1 hu_for_B3
  have hB3_lt : ((#B3 : ℕ) : ℝ) < (1 / 8 : ℝ) * QXL := by
    have hs_small : (s : ℝ) ^ (48 + R0) / (4 : ℝ) ^ s < (1 / 8 : ℝ) / K3 := hS0 s hs_S0
    have hrew : C_main * C_om * (X : ℝ) * (s : ℝ) ^ (48 + R0) / ((4 : ℝ) ^ s) ^ 2 =
        QXL * K3 * ((s : ℝ) ^ (48 + R0) / (4 : ℝ) ^ s) := by
      dsimp [QXL, K3]
      rw [hLX_eq]
      have h40 : (4 : ℝ) ^ s ≠ 0 := by positivity
      have h96 : ((96 * R0 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 96 * R0 ≠ 0 by omega)
      field_simp [h40, h96, hlog4_pos.ne']
    calc ((#B3 : ℕ) : ℝ)
      _ ≤ QXL * K3 * ((s : ℝ) ^ (48 + R0) / (4 : ℝ) ^ s) := hB3_le.trans_eq hrew
      _ < QXL * K3 * ((1 / 8 : ℝ) / K3) :=
        mul_lt_mul_of_pos_left hs_small (mul_pos hQXL_pos hK3_pos)
      _ = ((1 / 8 : ℝ) * QXL) * (K3 / K3) := by ring
      _ = (1 / 8 : ℝ) * QXL := by rw [div_self hK3_pos.ne', mul_one]
  have h8_eq : (1 / 8 : ℝ) * QXL = (X : ℝ) / (8 * LX) := by
    dsimp [QXL]
    calc (1 / 8 : ℝ) * ((X : ℝ) / LX) = (X : ℝ) / 8 / LX := by ring
      _ = (X : ℝ) / (8 * LX) := div_div (X : ℝ) 8 LX
  have herr1_lt : 2 + (u : ℝ) ^ (48 * R0) + 3 * (u : ℝ) ^ (88 * R0) <
      (1 / 8 : ℝ) * QXL := by
    have hu_big : (2 + B0 + 4) * 288 * R0 * 8 < u := by
      have : (2 + B0 + 4) * 288 * R0 * 8 <
          (2 + B0 + 4) * 288 * R0 * 8 + 16 * n * 288 * R0 + 4 := by omega
      exact lt_of_lt_of_le this
        (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hU_le_u)
    have hu48_le_u88 : (u : ℝ) ^ (48 * R0) ≤ (u : ℝ) ^ (88 * R0) := by
      rw [← 𝔁           , ← 𝔁           ]
      exact 𝕊.mpr           (𝒯                    (by omega) (by omega))
    have h1_le_u88 : (1 : ℝ) ≤ (u : ℝ) ^ (88 * R0) :=
      one_le_pow₀ (by exact_mod_cast (show 1 ≤ u by omega))
    have hlhs_le : 2 + (u : ℝ) ^ (48 * R0) + 3 * (u : ℝ) ^ (88 * R0) ≤
        6 * (u : ℝ) ^ (88 * R0) := by linarith only [hu48_le_u88, h1_le_u88]
    have hnat_lt : 6 * u ^ (88 * R0) * (8 * ((288 * R0) * u)) < X := by
      have h6_lt_u : 6 * 8 * (288 * R0) < u := by
        have h6B : 6 ≤ 2 + B0 + 4 := by omega
        calc 6 * 8 * (288 * R0) = 6 * (288 * R0 * 8) := by ring
          _ ≤ (2 + B0 + 4) * (288 * R0 * 8) := 𝒲                    _ h6B
          _ = (2 + B0 + 4) * 288 * R0 * 8 := by ring
          _ < u := hu_big
      calc 6 * u ^ (88 * R0) * (8 * ((288 * R0) * u))
        _ = (6 * 8 * (288 * R0)) * u ^ (88 * R0 + 1) := by rw [pow_succ]; ring
        _ < u * u ^ (88 * R0 + 1) :=
          𝔲                           h6_lt_u (𝔍           (by omega : 0 < u))
        _ = u ^ (88 * R0 + 2) := (_root_.pow_succ' u (88 * R0 + 1)).symm
        _ ≤ u ^ (96 * R0) := 𝒯                    (by omega) (by omega)
    have hreal_lt : (6 * (u : ℝ) ^ (88 * R0)) * (8 * (((288 * R0 : ℕ) : ℝ) * (u : ℝ))) < (X : ℝ) := by
      have hc : (((6 * u ^ (88 * R0) * (8 * ((288 * R0) * u))) : ℕ) : ℝ) < (X : ℝ) :=
        𝕲.mpr           hnat_lt
      simpa only [𝕰           , 𝔁           , 𝕦             ] using hc
    rw [h8_eq, lt_div_iff₀ (mul_pos (by norm_num) hLX_pos)]
    calc (2 + (u : ℝ) ^ (48 * R0) + 3 * (u : ℝ) ^ (88 * R0)) * (8 * LX)
      _ ≤ (6 * (u : ℝ) ^ (88 * R0)) * (8 * (((288 * R0 : ℕ) : ℝ) * (u : ℝ))) :=
        mul_le_mul hlhs_le (mul_le_mul_of_nonneg_left hLX_le_u (by norm_num))
          (mul_nonneg (by norm_num) hLX_pos.le)
          (mul_nonneg (by norm_num) (by linarith only [h1_le_u88]))
      _ < (X : ℝ) := hreal_lt
  have hB2_lt : ((#B2 : ℕ) : ℝ) < (1 / 8 : ℝ) * QXL := by
    have hu_big2 : 16 * n * (288 * R0) < u := by
      have : 16 * n * (288 * R0) <
          (2 + B0 + 4) * 288 * R0 * 8 + 16 * n * 288 * R0 + 4 := by
        calc 16 * n * (288 * R0) = 16 * n * 288 * R0 := by ring
          _ < (2 + B0 + 4) * 288 * R0 * 8 + 16 * n * 288 * R0 + 4 := by omega
      exact lt_of_lt_of_le this
        (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hU_le_u)
    have hnat_u20 : 16 * n * ((288 * R0) * u) < u ^ 20 := by
      calc 16 * n * ((288 * R0) * u) = (16 * n * (288 * R0)) * u := by ring
        _ < u * u := 𝔲                           hu_big2 (by omega)
        _ = u ^ 2 := (sq u).symm
        _ ≤ u ^ 20 := 𝒯                    (by omega) (by norm_num)
    have hreal_u20 : 16 * (n : ℝ) * (((288 * R0 : ℕ) : ℝ) * (u : ℝ)) < (u : ℝ) ^ 20 := by
      have hc : (((16 * n * ((288 * R0) * u)) : ℕ) : ℝ) < (((u ^ 20) : ℕ) : ℝ) :=
        𝕲.mpr           hnat_u20
      simpa only [𝕰           , 𝔁           , 𝕦             ] using hc
    have h16LX : 16 * (n : ℝ) * LX < (u : ℝ) ^ 20 := by
      calc 16 * (n : ℝ) * LX ≤ 16 * (n : ℝ) * (((288 * R0 : ℕ) : ℝ) * (u : ℝ)) :=
            mul_le_mul_of_nonneg_left hLX_le_u (mul_nonneg (by norm_num) (𝔘               n))
        _ < (u : ℝ) ^ 20 := hreal_u20
    have h2n_lt : 2 * (n : ℝ) * (X : ℝ) / (u : ℝ) ^ 20 < (1 / 8 : ℝ) * QXL := by
      have hu20_pos : (0 : ℝ) < (u : ℝ) ^ 20 :=
        pow_pos (𝕮.mpr            (by omega : 0 < u)) 20
      rw [h8_eq, div_lt_div_iff₀ hu20_pos (mul_pos (by norm_num) hLX_pos)]
      calc (2 * (n : ℝ) * (X : ℝ)) * (8 * LX)
        _ = (X : ℝ) * (16 * (n : ℝ) * LX) := by ring
        _ < (X : ℝ) * (u : ℝ) ^ 20 := mul_lt_mul_of_pos_left h16LX hX_pos
    exact lt_of_le_of_lt hB2_le h2n_lt
  have hB1_le' : ((#B1 : ℕ) : ℝ) ≤ (3 / 32 : ℝ) * QXL + 3 * (u : ℝ) ^ (88 * R0) := by
    calc ((#B1 : ℕ) : ℝ)
      _ ≤ (3 / 32 : ℝ) * (X : ℝ) / 𝒦        (X : ℝ) + 3 * (u : ℝ) ^ (88 * R0) := hB1_le
      _ = (3 / 32 : ℝ) * QXL + 3 * (u : ℝ) ^ (88 * R0) := by dsimp [QXL, LX]; ring
  linarith only [hCand_ge, hCand_le_sum, hB1_le', hB2_lt, hB3_lt, herr1_lt, hQXL_pos]

end Part4And5
end Erdos694InfUnique

theorem OMA.solution : type_of% @Erdos694.erdos_694.variants.inf_unique := by
  intro h
  rcases h with ⟨n, hn, m0, hm0_tot, hm0_uniq⟩
  have hm0_iff : ∀ m, 𝒞           m = n ↔ m = m0 :=
    fun m => ⟨fun hm => hm0_uniq m hm, fun hm => hm ▸ hm0_tot⟩
  rw [Set.infinite_iff_exists_gt]
  intro B
  rcases Erdos694InfUnique.exists_larger_unique_totient hn hm0_iff B with ⟨N, hNB, hN_uniq⟩
  exact ⟨N, hN_uniq, hNB⟩

