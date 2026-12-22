import OMAStatements.S_oeis_a303112
import Mathlib
open ArithmeticFunction renaming prodPrimeFactors_apply → 𝓉,zeta → 𝔲,prodPrimeFactors → 𝔳,one_apply → 𝔴,moebius_sq_eq_one_of_squarefree → 𝔵,moebius_mul_coe_zeta → 𝔶,moebius_apply_one → 𝔷,isMultiplicative_moebius → 𝔸,coe_mul_zeta_apply → 𝔹,abs_moebius_le_one → 𝔾
open Filter renaming atTop → 𝓆,Tendsto → 𝔃,eventually_ge_atTop → 𝕹
open Finset renaming mem_filter → 𝒜,Icc → 𝒢,mem_Icc → 𝒥,mem_range → 𝒬,sum_congr → 𝒯,sum_le_sum → 𝒰,sum_le_sum_of_subset_of_nonneg → 𝒱,range → 𝒵,sum_filter → 𝒸,card_le_card_of_injOn → 𝒻,mul_sum → 𝒾,mem_coe → 𝒿,card_le_card → 𝓁,mem_image → 𝓅,prod_congr → 𝓇,prod_coe_sort → 𝓈,mem_powerset → 𝓋,prod_inv_distrib → 𝓌,mem_product → 𝓎,sum_nonneg → 𝓑,sum_const → 𝓓,sum_ite_eq' → 𝓗,dvd_prod_of_mem → 𝓛,univ_eq_attach → 𝓜,prod_singleton → 𝓠,sum_image → 𝓢,prod_le_prod → 𝓣,prod_nonneg → 𝓦,prod_insert → 𝓧,abs_sum_le_sum_abs → 𝓨,mem_image_of_mem → 𝓫,sum_comm → 𝓯,prod_pos → 𝓰,sum_mul → 𝓴,card_union_le → 𝓵,sum_eq_zero → 𝓹,prod_sdiff → 𝓺,induction → 𝓿,card_insert_of_notMem → 𝔀,sum_bij → 𝔂,mem_insert_of_mem → 𝔄,sum_Icc_succ_top → 𝔇,mem_insert_self → 𝔎,mul_prod_erase → 𝔐,prod_univ_sum → 𝔒,prod_le_prod' → 𝔓,mem_singleton → 𝔔,filter_subset → 𝔖,prod_one_add → 𝔙,Ioc → 𝔚,mem_biUnion → 𝔞,prod_union → 𝔣,mem_insert → 𝔤,mem_union → 𝔨,mem_sdiff → 𝔩,sum_pow' → 𝔬,card_pos → 𝔭,mem_Ioc → 𝔱,univ → 𝕗,union_sdiff_of_subset → 𝕘,sum_sub_distrib → 𝕙,sum_singleton → 𝕚,sum_product' → 𝕛,sum_product → 𝕜,sum_nonpos → 𝕝,sum_fiberwise_of_maps_to → 𝕞,sum_erase_add → 𝕟,sum_div → 𝕠,sum_add_distrib → 𝕡,subset_union_left → 𝕢,single_le_sum → 𝕣,range_one → 𝕤,prod_subset → 𝕥,prod_pow → 𝕦,prod_mul_distrib → 𝕧,prod_div_distrib → 𝕨,prod_comm → 𝕩,mem_univ → 𝕪,mem_union_right → 𝕫,mem_union_left → 𝕬,mem_erase → 𝕭,disjoint_singleton_left → 𝕮,disjoint_left → 𝕯,card_singleton → 𝕰,card_range → 𝕱,card_product → 𝕲,card_image_of_injOn → 𝕳,card_image_le → 𝕴,card_bij → 𝕵,card_biUnion_le → 𝕶,card_biUnion → 𝕷,Icc_self → 𝕸
open Fintype renaming piFinset → 𝒪,mem_piFinset → 𝒳
open Nat renaming prime_of_mem_primeFactors → 𝒞,dvd_of_mem_divisors → 𝒩,mem_divisors → 𝒲,dvd_of_mem_primeFactors → 𝒴,prod_primeFactors_of_squarefree → 𝒶,pos_of_ne_zero → 𝒷,mod_eq_of_lt → 𝒹,dvd_of_mod_eq_zero → 𝒽,primesLE → 𝓀,mul_div_cancel_left → 𝓂,infinite_setOfPred_prime → 𝓃,primeCounting → 𝓊,mul_div_cancel' → 𝓍,mod_lt → 𝓏,cast_nonneg → 𝓐,le_of_dvd → 𝓒,mem_primeFactors → 𝓔,eq_of_mul_eq_mul_left → 𝓖,add_mod → 𝓘,nth_mem_of_infinite → 𝓙,dvd_iff_mod_eq_zero → 𝓚,mul_le_mul_left → 𝓥,minFac_dvd → 𝓩,eq_zero_or_pos → 𝓪,Prime → 𝓮,mod_self → 𝓱,squarefree_mul_iff → 𝓲,div_add_mod → 𝓳,div_le_div_right → 𝓶,chineseRemainder → 𝓷,nth_strictMono → 𝓻,div_mul_cancel → 𝓼,minFac_prime → 𝔁,coprime_iff_gcd_eq_one → 𝔅,support_factorization → 𝔊,prod_primeFactors_dvd → 𝔍,factorial → 𝔏,sub_zero → 𝔗,factorization_prod → 𝔘,primeFactors_mono → 𝔛,factorization_pow → 𝔜,mod_mod → 𝔟,sub_one_lt_floor → 𝔡,primeFactors_mul → 𝔢,pow_le_pow_left → 𝔥,lt_two_pow_self → 𝔦,div_mul_le_self → 𝔧,modEq_iff_dvd' → 𝔫,gcd_dvd_right → 𝔯,dvd_factorial → 𝔰,mem_primesLE → 𝕁,gcd_dvd_left → 𝕂,ordProj_dvd → 𝕄,le_self_pow → 𝕆,div_le_self → 𝕊,mul_div_le → 𝕌,cast_prod → 𝕍,floor_le → 𝕎,dvd_one → 𝕏,dvd_gcd → 𝕐
open Real renaming log → 𝒦,exp → 𝓬,rpow_nonneg → 𝓭,log_pos → 𝓾,rpow_one → 𝔈,rpow_mul → 𝔉,tendsto_log_atTop → 𝔑,rpow_natCast → 𝔪,norm_eq_abs → 𝔮,log_le_log → 𝕀,tendsto_pow_log_div_mul_add_atTop → 𝕺,rpow_pos_of_pos → 𝕻,rpow_le_rpow_of_exponent_le → 𝕼,rpow_le_rpow_of_exponent_ge → 𝕽,rpow_le_rpow → 𝕾,mul_rpow → 𝕿,log_two_gt_d9 → 𝖀,log_rpow → 𝖁,log_nonneg → 𝖂,log_mul → 𝖃,log_le_sub_one_of_pos → 𝖄,log_inv → 𝖅,log_div → 𝖆,exp_sum → 𝖇,exp_pos → 𝖈,exp_le_exp → 𝖉,add_one_le_exp → 𝖊
open Set renaming InjOn → 𝓸,ofPred → 𝕒



open scoped BigOperators ArithmeticFunction.Moebius

namespace PrimeGapRatio

open OMA.S_oeis_a303112

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a339148.lean
-- The general Selberg tuple estimate, totient-ratio moment bound, and sieve scale
-- are reused from the proof linked above.


/-- Euler totient inverse ratio `n / φ(n) = ∏_{p ∣ n} (1 - 1/p)⁻¹`. -/
private noncomputable def phiRatio (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹

private lemma one_le_inv_one_sub_inv {p : ℕ} (hp : p.Prime) : 1 ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : 0 < 1 - (p : ℝ)⁻¹ := by
    have : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; gcongr
    linarith
  rw [one_le_inv₀ hpos]
  have : 0 < (p : ℝ)⁻¹ := by positivity
  linarith

private lemma one_le_prod_of_one_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using 𝓿                with
  | empty => simp
  | insert a s ha ih =>
    rw [𝓧                  ha]
    have ha1 : 1 ≤ f a := hf a (𝔎                      a s)
    have hs1 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi => hf i (𝔄                        hi)
    nlinarith

private lemma prod_le_prod_of_subset_one_le {ι : Type*} {s t : Finset ι} (hst : s ⊆ t)
    (f : ι → ℝ) (hf : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  classical
  rw [← 𝓺                 hst]
  have hs_nonneg : 0 ≤ ∏ i ∈ s, f i :=
    𝓦                  fun i hi => by linarith [hf i (hst hi)]
  have hdiff_ge : 1 ≤ ∏ i ∈ t \ s, f i :=
    one_le_prod_of_one_le (t \ s) f fun i hi => hf i (𝔩.mp                hi).1
  nlinarith

private lemma one_le_phiRatio (n : ℕ) : 1 ≤ phiRatio n := by
  unfold phiRatio
  exact one_le_prod_of_one_le _ _ fun p hp =>
    one_le_inv_one_sub_inv (𝒞                             hp)

private lemma phiRatio_pos (n : ℕ) : 0 < phiRatio n := by
  linarith [one_le_phiRatio n]

private lemma phiRatio_le_of_dvd {a b : ℕ} (hab : a ∣ b) (hb : b ≠ 0) :
    phiRatio a ≤ phiRatio b := by
  unfold phiRatio
  exact prod_le_prod_of_subset_one_le (𝔛                     hab hb) _ fun p hp =>
    one_le_inv_one_sub_inv (𝒞                             hp)

private lemma phiRatio_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    phiRatio (a * b) ≤ phiRatio a * phiRatio b := by
  unfold phiRatio
  rw [𝔢                    ha hb]
  rw [← 𝕘                            𝕢                       ]
  have hdisj : Disjoint a.primeFactors ((a.primeFactors ∪ b.primeFactors) \ a.primeFactors) :=
    disjoint_sdiff_self_right
  rw [𝔣                 hdisj]
  have ha_nonneg : 0 ≤ ∏ p ∈ a.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ :=
    𝓦                  fun p hp => by
      linarith [one_le_inv_one_sub_inv (𝒞                             hp)]
  have hdiff_sub : (a.primeFactors ∪ b.primeFactors) \ a.primeFactors ⊆ b.primeFactors := by
    intro p hp
    simp only [𝔩               , 𝔨               ] at hp
    tauto
  have hdiff_le :
      ∏ p ∈ (a.primeFactors ∪ b.primeFactors) \ a.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ ≤
        ∏ p ∈ b.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ :=
    prod_le_prod_of_subset_one_le hdiff_sub _ fun p hp =>
      one_le_inv_one_sub_inv (𝒞                             hp)
  exact mul_le_mul_of_nonneg_left hdiff_le ha_nonneg

private noncomputable def tupleProd (h : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ a ∈ h, (n + a)

private lemma tupleProd_strictMono {h : Finset ℕ} (hh : h.Nonempty) :
    StrictMono (tupleProd h) := by
  intro m n hmn
  unfold tupleProd
  obtain ⟨a₀, ha₀⟩ := hh
  have h1 : m + a₀ < n + a₀ := by omega
  have h2 : ∏ a ∈ h.erase a₀, (m + a) ≤ ∏ a ∈ h.erase a₀, (n + a) :=
    𝔓                    fun a _ => by omega
  have hpos : 0 < ∏ a ∈ h.erase a₀, (n + a) := 𝓰               fun a _ => by omega
  rw [← 𝔐                     h _ ha₀, ← 𝔐                     h _ ha₀]
  calc (m + a₀) * ∏ a ∈ h.erase a₀, (m + a)
      ≤ (m + a₀) * ∏ a ∈ h.erase a₀, (n + a) := 𝓥                   _ h2
    _ < (n + a₀) * ∏ a ∈ h.erase a₀, (n + a) := Nat.mul_lt_mul_of_pos_right h1 hpos

private noncomputable def badRes (h : Finset ℕ) (d : ℕ) : Finset ℕ :=
  (𝒵            d).filter (fun r => d ∣ tupleProd h r)

private lemma tupleProd_modEq {h : Finset ℕ} {m n d : ℕ} (hmn : m ≡ n [MOD d]) :
    tupleProd h m ≡ tupleProd h n [MOD d] := by
  classical
  unfold tupleProd
  induction h using 𝓿                with
  | empty => simp [Nat.ModEq.refl]
  | insert a s ha ih =>
    rw [𝓧                  ha, 𝓧                  ha]
    exact (hmn.add_right a).mul ih

private lemma dvd_tupleProd_iff_mem_badRes {h : Finset ℕ} {n d : ℕ} (hd : 0 < d) :
    d ∣ tupleProd h n ↔ n % d ∈ badRes h d := by
  have hmod : n % d ≡ n [MOD d] := Nat.mod_modEq n d
  have htp : tupleProd h (n % d) ≡ tupleProd h n [MOD d] := tupleProd_modEq hmod
  simp only [badRes, 𝒜                , 𝒬               ]
  constructor
  · intro hdvd
    refine ⟨𝓏          n hd, ?_⟩
    exact 𝒽                      (htp.symm ▸ 𝓚.mp                       hdvd)
  · intro ⟨_, hdvd⟩
    exact 𝒽                      (htp ▸ 𝓚.mp                       hdvd)

private lemma badRes_prime_subset {h : Finset ℕ} {p : ℕ} (hp : p.Prime) :
    badRes h p ⊆ h.image (fun a => (p - a % p) % p) := by
  intro r hr
  have hr_mem := 𝒜.mp                 hr
  have hrp : r < p := 𝒬.mp                hr_mem.1
  have hdvd : p ∣ ∏ a ∈ h, (r + a) := hr_mem.2
  rw [Prime.dvd_finsetProd_iff hp.prime] at hdvd
  rcases hdvd with ⟨a, ha, hpa⟩
  rw [𝓅               ]
  refine ⟨a, ha, ?_⟩
  have h1 : (r + a) % p = 0 := Nat.mod_eq_zero_of_dvd hpa
  have hap : a % p < p := 𝓏          a hp.pos
  have h2 : (r + a % p) % p = 0 := by
    have : (r + a) % p = (r + a % p) % p := by rw [𝓘           r a p, 𝓘           r (a % p) p, 𝔟          ]
    rwa [← this]
  by_cases ha0 : a % p = 0
  · rw [ha0] at h2 ⊢
    simp only [𝔗           , 𝓱           ]
    rw [Nat.add_zero, 𝒹                hrp] at h2
    exact h2.symm
  · have hsum : r + a % p = p := by
      have hpos : 0 < r + a % p := by omega
      have hlt2 : r + a % p < 2 * p := by omega
      rcases 𝒽                      h2 with ⟨q, hq⟩
      have hq1 : q = 1 := by
        rcases q with _ | _ | q
        · simp only [mul_zero] at hq; omega
        · rfl
        · nlinarith
      rw [hq1, mul_one] at hq
      exact hq
    rw [show p - a % p = r by omega, 𝒹                hrp]

private lemma card_badRes_prime_ge_one {h : Finset ℕ} (hh : h.Nonempty) {p : ℕ} (hp : p.Prime) :
    1 ≤ (badRes h p).card := by
  obtain ⟨a, ha⟩ := hh
  let r := (p - a % p) % p
  have hrp : r < p := 𝓏          _ hp.pos
  have hpa : p ∣ r + a := by
    have hap : a % p < p := 𝓏          a hp.pos
    have hmod : (r + a) % p = 0 := by
      dsimp [r]
      rw [𝓘          , 𝔟          , ← 𝓘          ]
      by_cases ha0 : a % p = 0
      · simp [ha0]
      · rw [𝓘          , 𝒹                (by omega : p - a % p < p),
          show p - a % p + a % p = p by omega, 𝓱           ]
    exact 𝒽                      hmod
  have hdvd : p ∣ tupleProd h r := by
    unfold tupleProd
    exact hpa.trans (𝓛                      _ ha)
  exact 𝔭.mpr               ⟨r, 𝒜.mpr                 ⟨𝒬.mpr                hrp, hdvd⟩⟩

private lemma card_badRes_prime_le {h : Finset ℕ} {p : ℕ} (hp : p.Prime) :
    (badRes h p).card ≤ h.card := by
  exact (𝓁                   (badRes_prime_subset hp)).trans 𝕴                   

private lemma card_badRes_prime_eq {h : Finset ℕ} {Δ p : ℕ} (hp : p.Prime)
    (hΔ_dvd : ∀ a ∈ h, ∀ b ∈ h, a < b → b - a ∣ Δ) (hpΔ : ¬ p ∣ Δ) :
    (badRes h p).card = h.card := by
  apply le_antisymm (card_badRes_prime_le hp)
  have hsub : h.image (fun a => (p - a % p) % p) ⊆ badRes h p := by
    intro r hr
    rw [𝓅               ] at hr
    rcases hr with ⟨a, ha, rfl⟩
    refine 𝒜.mpr                 ⟨𝒬.mpr                (𝓏          _ hp.pos), ?_⟩
    unfold tupleProd
    have hap : a % p < p := 𝓏          a hp.pos
    have hmod : ((p - a % p) % p + a) % p = 0 := by
      rw [𝓘          , 𝔟          , ← 𝓘          ]
      by_cases ha0 : a % p = 0
      · simp [ha0]
      · rw [𝓘          , 𝒹                (by omega : p - a % p < p),
          show p - a % p + a % p = p by omega, 𝓱           ]
    have hpa : p ∣ (p - a % p) % p + a := 𝒽                      hmod
    exact hpa.trans (𝓛                      (fun x => (p - a % p) % p + x) ha)
  have hinj : 𝓸         (fun a => (p - a % p) % p) (h : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    by_contra hne
    have hmod : a % p = b % p := by
      have hap : a % p < p := 𝓏          a hp.pos
      have hbp : b % p < p := 𝓏          b hp.pos
      by_cases ha0 : a % p = 0 <;> by_cases hb0 : b % p = 0
      · omega
      · have hlt_b : p - b % p < p := by omega
        rw [ha0, 𝔗           , 𝓱           , 𝒹                hlt_b] at hab
        omega
      · have hlt_a : p - a % p < p := by omega
        rw [hb0, 𝔗           , 𝓱           , 𝒹                hlt_a] at hab
        omega
      · have hlt_a : p - a % p < p := by omega
        have hlt_b : p - b % p < p := by omega
        rw [𝒹                hlt_a, 𝒹                hlt_b] at hab
        omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdvd : p ∣ b - a := (𝔫                  hlt.le).mp hmod
      exact hpΔ (hdvd.trans (hΔ_dvd a ha b hb hlt))
    · have hdvd : p ∣ a - b := (𝔫                  hgt.le).mp hmod.symm
      exact hpΔ (hdvd.trans (hΔ_dvd b hb a ha hgt))
  calc h.card = (h.image (fun a => (p - a % p) % p)).card := (𝕳                          hinj).symm
    _ ≤ (badRes h p).card := 𝓁                   hsub

private lemma card_badRes_mul {h : Finset ℕ} {d₁ d₂ : ℕ}
    (hcop : d₁.Coprime d₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (badRes h (d₁ * d₂)).card = (badRes h d₁).card * (badRes h d₂).card := by
  rw [← 𝕲                  ]
  refine 𝕵               (fun r _ => (r % d₁, r % d₂)) ?_ ?_ ?_
  · intro r hr
    simp only [badRes, 𝒜                , 𝒬               ] at hr
    refine 𝓎.mpr                  ⟨?_, ?_⟩
    · have hmem := (dvd_tupleProd_iff_mem_badRes hd₁).mp ((dvd_mul_right d₁ d₂).trans hr.2)
      exact 𝒜.mpr                 ⟨𝒬.mpr                (𝓏          r hd₁), (𝒜.mp                 hmem).2⟩
    · have hmem := (dvd_tupleProd_iff_mem_badRes hd₂).mp ((dvd_mul_left d₂ d₁).trans hr.2)
      exact 𝒜.mpr                 ⟨𝒬.mpr                (𝓏          r hd₂), (𝒜.mp                 hmem).2⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    simp only [Prod.mk.injEq] at heq
    have hlt1 : r₁ < d₁ * d₂ := 𝒬.mp                (𝒜.mp                 hr₁).1
    have hlt2 : r₂ < d₁ * d₂ := 𝒬.mp                (𝒜.mp                 hr₂).1
    have hmod1 : r₁ ≡ r₂ [MOD d₁] := heq.1
    have hmod2 : r₁ ≡ r₂ [MOD d₂] := heq.2
    have hmod : r₁ ≡ r₂ [MOD d₁ * d₂] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod1, hmod2⟩
    exact Nat.ModEq.eq_of_lt_of_lt hmod hlt1 hlt2
  · intro ⟨a, b⟩ hab
    rw [𝓎                 ] at hab
    have ha := 𝒜.mp                 hab.1
    have hb := 𝒜.mp                 hab.2
    have ha_lt : a < d₁ := 𝒬.mp                ha.1
    have hb_lt : b < d₂ := 𝒬.mp                hb.1
    let r := (𝓷                    hcop a b).1
    have hr_lt : r < d₁ * d₂ := Nat.chineseRemainder_lt_mul hcop a b hd₁.ne' hd₂.ne'
    have hmod_a : r ≡ a [MOD d₁] := (𝓷                    hcop a b).2.1
    have hmod_b : r ≡ b [MOD d₂] := (𝓷                    hcop a b).2.2
    have hr_mod1 : r % d₁ = a := by simpa [Nat.ModEq, 𝒹                ha_lt] using hmod_a
    have hr_mod2 : r % d₂ = b := by simpa [Nat.ModEq, 𝒹                hb_lt] using hmod_b
    have hdvd1 : d₁ ∣ tupleProd h r := by
      have htp := tupleProd_modEq (h := h) hmod_a
      exact 𝒽                      ((𝓚.mp                       ha.2) ▸ htp)
    have hdvd2 : d₂ ∣ tupleProd h r := by
      have htp := tupleProd_modEq (h := h) hmod_b
      exact 𝒽                      ((𝓚.mp                       hb.2) ▸ htp)
    have hdvd : d₁ * d₂ ∣ tupleProd h r := hcop.mul_dvd_of_dvd_of_dvd hdvd1 hdvd2
    exact ⟨r, 𝒜.mpr                 ⟨𝒬.mpr                hr_lt, hdvd⟩, Prod.ext hr_mod1 hr_mod2⟩

private lemma card_badRes_squarefree {h : Finset ℕ} {d : ℕ} (hd : Squarefree d) :
    (badRes h d).card = ∏ p ∈ d.primeFactors, (badRes h p).card := by
  induction d using Nat.strong_induction_on with | h d ih =>
  by_cases hd1 : d ≤ 1
  · have hd_eq : d = 1 := by
      rcases 𝓪                  d with rfl | hpos
      · exfalso; exact hd.ne_zero rfl
      · omega
    subst hd_eq
    simp [badRes, 𝕤               ]
  · have hpos : 1 < d := by omega
    let p := d.minFac
    have hp : p.Prime := 𝔁                (by omega)
    have hpd : p ∣ d := 𝓩              d
    let q := d / p
    have hdpq : p * q = d := 𝓍                   hpd
    have hq_pos : 0 < q := Nat.div_pos (Nat.minFac_le (by omega)) hp.pos
    have hq_lt : q < d := Nat.div_lt_self (by omega) hp.one_lt
    have hq_sf : Squarefree q := hd.squarefree_of_dvd (Nat.div_dvd_of_dvd hpd)
    have hpq_cop : p.Coprime q := by
      rw [hp.coprime_iff_not_dvd]
      intro hpq
      have hp2 : p * p ∣ d := by
        rw [← hdpq]
        exact mul_dvd_mul_left p hpq
      exact hp.prime.not_isUnit (hd p hp2)
    have ihq := ih q hq_lt hq_sf
    rw [← hdpq, card_badRes_mul hpq_cop hp.pos hq_pos, ihq]
    rw [𝔢                    hp.ne_zero hq_pos.ne', hp.primeFactors]
    have hp_not_mem : p ∉ q.primeFactors := by
      intro hmem
      exact (hp.coprime_iff_not_dvd.mp hpq_cop) (𝒴                           hmem)
    rw [𝔣                 (𝕮.mpr                              hp_not_mem), 𝓠                    ]

private lemma card_Icc_mod_eq_bounds (X d r : ℕ) (hd : 0 < d) (hr : r < d) :
    X / d ≤ ((𝒢          1 X).filter (fun n => n % d = r)).card ∧
    ((𝒢          1 X).filter (fun n => n % d = r)).card ≤ X / d + 1 := by
  set S := (𝒢          1 X).filter (fun n => n % d = r)
  constructor
  · by_cases hr0 : r = 0
    · subst hr0
      calc X / d = (𝒢          1 (X / d)).card := by simp
        _ ≤ S.card := by
          refine 𝒻                            (fun q => d * q) ?_ ?_
          · intro q hq
            rw [𝒿             , 𝒥             ] at hq
            refine 𝒿.mpr              (𝒜.mpr                 ⟨𝒥.mpr              ⟨?_, ?_⟩, ?_⟩)
            · nlinarith
            · exact (𝓥                   d hq.2).trans (𝕌              X d)
            · simp
          · intro q₁ _ q₂ _ heq
            exact 𝓖                         hd heq
    · calc X / d = (𝒵            (X / d)).card := by simp
        _ ≤ S.card := by
          refine 𝒻                            (fun q => d * q + r) ?_ ?_
          · intro q hq
            rw [𝒿             , 𝒬               ] at hq
            refine 𝒿.mpr              (𝒜.mpr                 ⟨𝒥.mpr              ⟨?_, ?_⟩, ?_⟩)
            · have : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
              nlinarith
            · have h1 : d * q + r < d * (q + 1) := by nlinarith
              have h2 : d * (q + 1) ≤ d * (X / d) := 𝓥                   d hq
              have h3 : d * (X / d) ≤ X := 𝕌              X d
              nlinarith
            · rw [Nat.mul_add_mod, 𝒹                hr]
          · intro q₁ _ q₂ _ heq
            dsimp only at heq
            have h1 : d * q₁ = d * q₂ := by omega
            exact 𝓖                         hd h1
  · calc S.card ≤ (𝒢          0 (X / d)).card := by
          refine 𝒻                            (fun n => n / d) ?_ ?_
          · intro n hn
            rw [𝒿             , 𝒜                , 𝒥             ] at hn
            exact 𝒿.mpr              (𝒥.mpr              ⟨Nat.zero_le _, 𝓶                    hn.1.2⟩)
          · intro n₁ hn₁ n₂ hn₂ heq
            dsimp only at heq
            have h1 := 𝓳               n₁ d
            have h2 := 𝓳               n₂ d
            have hm1 : n₁ % d = r := (𝒜.mp                 hn₁).2
            have hm2 : n₂ % d = r := (𝒜.mp                 hn₂).2
            rw [← h1, ← h2, heq, hm1, hm2]
      _ = X / d + 1 := by simp

private lemma abs_card_Icc_mod_sub_div_le_one (X d r : ℕ) (hd : 0 < d) (hr : r < d) :
    |(((𝒢          1 X).filter (fun n => n % d = r)).card : ℝ) - (X : ℝ) / d| ≤ 1 := by
  obtain ⟨hl, hu⟩ := card_Icc_mod_eq_bounds X d r hd hr
  have hlR : ((X / d : ℕ) : ℝ) ≤ ((𝒢          1 X).filter (fun n => n % d = r)).card := by
    exact_mod_cast hl
  have huR : (((𝒢          1 X).filter (fun n => n % d = r)).card : ℝ) ≤ (X / d : ℕ) + 1 := by
    exact_mod_cast hu
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hdiv_le : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / d := by
    rw [le_div_iff₀ hd_pos]
    exact_mod_cast 𝔧                   X d
  have hlt_div : (X : ℝ) / d < ((X / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hd_pos]
    have hnat : X < (X / d + 1) * d := by
      rw [mul_comm]
      exact Nat.lt_mul_div_succ X hd
    exact_mod_cast hnat
  rw [abs_le]
  constructor <;> linarith

private lemma bernoulli_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℝ) * x ≤ (1 - x) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := bernoulli_sub_le hx0 hx1 k
    have h1x : 0 ≤ 1 - x := by linarith
    have hmul : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hquad : 1 - ((k + 1 : ℕ) : ℝ) * x ≤ (1 - (k : ℝ) * x) * (1 - x) := by
      push_cast
      nlinarith [sq_nonneg x]
    simpa [pow_succ] using hquad.trans hmul

private lemma bernoulli_inv_pow_sub_one_le {p k : ℕ} (hp : k < p) :
    ((1 - (p : ℝ)⁻¹)⁻¹) ^ k - 1 ≤ (k : ℝ) / ((p : ℝ) - k) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hk_lt_p : (k : ℝ) < p := by exact_mod_cast hp
  have hpk_pos : 0 < (p : ℝ) - k := by linarith
  have hpx0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have hpx1 : (p : ℝ)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right; exact_mod_cast (by omega : 1 ≤ p)
  have hbern : 1 - (k : ℝ) * (p : ℝ)⁻¹ ≤ (1 - (p : ℝ)⁻¹) ^ k := bernoulli_sub_le hpx0 hpx1 k
  have h1kp_pos : 0 < 1 - (k : ℝ) * (p : ℝ)⁻¹ := by
    rw [sub_pos, mul_inv_lt_iff₀ hp_pos, one_mul]
    exact hk_lt_p
  have hinv_le : ((1 - (p : ℝ)⁻¹) ^ k)⁻¹ ≤ (1 - (k : ℝ) * (p : ℝ)⁻¹)⁻¹ :=
    inv_anti₀ h1kp_pos hbern
  have hpow : ((1 - (p : ℝ)⁻¹)⁻¹) ^ k = ((1 - (p : ℝ)⁻¹) ^ k)⁻¹ := by
    rw [inv_pow]
  rw [hpow]
  have hid : (1 - (k : ℝ) * (p : ℝ)⁻¹)⁻¹ - 1 = (k : ℝ) / ((p : ℝ) - k) := by
    have hp0 : (p : ℝ) ≠ 0 := hp_pos.ne'
    have hpk0 : (p : ℝ) - k ≠ 0 := hpk_pos.ne'
    field_simp [hp0, hpk0]
    ring
  linarith

private lemma log_add_one_eq_sum :
    ∀ m : ℕ, 1 ≤ m →
      𝒦        ((m : ℝ) + 1) = ∑ n ∈ 𝒢          1 m, (𝒦        ((n : ℝ) + 1) - 𝒦        n)
  | 0, hm => by omega
  | 1, _ => by simp
  | m + 2, _ => by
    have ih := log_add_one_eq_sum (m + 1) (by omega)
    rw [𝔇                       (by omega), ← ih]
    push_cast
    ring

private lemma log_le_harmonic (m : ℕ) (hm : 1 ≤ m) :
    𝒦        m ≤ ∑ n ∈ 𝒢          1 m, (n : ℝ)⁻¹ := by
  have hle1 : 𝒦        m ≤ 𝒦        ((m : ℝ) + 1) := by
    apply 𝕀               (by exact_mod_cast hm)
    linarith
  have htel := log_add_one_eq_sum m hm
  have hstep : ∀ n ∈ 𝒢          1 m, 𝒦        ((n : ℝ) + 1) - 𝒦        n ≤ (n : ℝ)⁻¹ := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (𝒥.mp              hn).1
    have hn_pos : (0 : ℝ) < n := by linarith
    have hdiv : ((n : ℝ) + 1) / n = 1 + (n : ℝ)⁻¹ := by
      field_simp [hn_pos.ne']
    rw [← 𝖆            (by linarith) hn_pos.ne', hdiv]
    simpa using 𝖄                          (by positivity : 0 < 1 + (n : ℝ)⁻¹)
  exact hle1.trans (htel ▸ 𝒰                 hstep)

private lemma rpow_div_nat_pow_le {z : ℝ} (hz : 0 ≤ z) {k : ℕ} (hk : 1 ≤ k) :
    (⌊z ^ ((1 : ℝ) / k)⌋₊ : ℝ) ^ k ≤ z := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hfl : (⌊z ^ ((1 : ℝ) / k)⌋₊ : ℝ) ≤ z ^ ((1 : ℝ) / k) :=
    𝕎            (𝓭                hz _)
  calc (⌊z ^ ((1 : ℝ) / k)⌋₊ : ℝ) ^ k
      ≤ (z ^ ((1 : ℝ) / k)) ^ k := pow_le_pow_left₀ (𝓐               _) hfl k
    _ = z ^ (((1 : ℝ) / k) * k) := by rw [← 𝔪                , ← 𝔉             hz]
    _ = z := by rw [one_div_mul_cancel hk_pos.ne', 𝔈            ]

private lemma sum_moebius_divisors (n : ℕ) :
    ∑ e ∈ n.divisors, (μ e : ℝ) = if n = 1 then 1 else 0 := by
  have h1 : (μ * 𝔲                       : ArithmeticFunction ℤ) n = (1 : ArithmeticFunction ℤ) n :=
    congr_arg (fun f => f n) 𝔶                                      
  rw [𝔹                                    , 𝔴                           ] at h1
  have h2 := congr_arg (Int.cast : ℤ → ℝ) h1
  push_cast at h2
  simpa using h2

private lemma squarefree_prod_primes :
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → Squarefree (∏ p ∈ S, p) := by
  classical
  intro S hS
  induction S using 𝓿                with
  | empty => simp
  | insert p s hp ih =>
    rw [𝓧                  hp]
    have hp_prime : p.Prime := hS p (𝔎                      p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (𝔄                        hq)
    have hcop : p.Coprime (∏ q ∈ s, q) := by
      rw [hp_prime.coprime_iff_not_dvd]
      intro hdvd
      rw [Prime.dvd_finsetProd_iff hp_prime.prime] at hdvd
      rcases hdvd with ⟨q, hq, hpq⟩
      have hq_prime : q.Prime := hs_prime q hq
      rcases hq_prime.eq_one_or_self_of_dvd p hpq with rfl | rfl
      · exact hp_prime.ne_one rfl
      · exact hp hq
    exact (Nat.squarefree_mul hcop).mpr ⟨hp_prime.squarefree, ih hs_prime⟩

private lemma prime_dvd_prod_primes_iff {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {p : ℕ} (hp : p.Prime) : p ∣ (∏ q ∈ S, q) ↔ p ∈ S := by
  rw [Prime.dvd_finsetProd_iff hp.prime]
  constructor
  · rintro ⟨q, hq, hpq⟩
    rcases (hS q hq).eq_one_or_self_of_dvd p hpq with rfl | rfl
    · exact absurd rfl hp.ne_one
    · exact hq
  · intro hpS
    exact ⟨p, hpS, dvd_rfl⟩

private lemma sum_inv_smooth_le_phiRatio {B m : ℕ} (hB : 0 < B) :
    ∑ n ∈ 𝒢          1 m, (n : ℝ)⁻¹ ≤
      (∑ u ∈ (𝒢          1 m).filter (fun n => n.Coprime B), (u : ℝ)⁻¹) * phiRatio B := by
  classical
  let A := (𝒢          1 m).filter (fun n => n.Coprime B)
  let v : ℕ → ℕ := fun n => ∏ p ∈ B.primeFactors, p ^ (n.factorization p)
  let u : ℕ → ℕ := fun n => n / v n
  have hv_pos : ∀ n, 0 < v n := fun n =>
    𝓰               fun p hp => pow_pos (𝒞                             hp).pos _
  have hv_dvd : ∀ n ∈ 𝒢          1 m, v n ∣ n := by
    intro n hn
    have hn0 : n ≠ 0 := by have := (𝒥.mp              hn).1; omega
    rw [← Nat.factorization_le_iff_dvd (hv_pos n).ne' hn0]
    intro q
    by_cases hq_prime : q.Prime
    · have hprod : (v n).factorization q = ∑ p ∈ B.primeFactors, (p ^ (n.factorization p)).factorization q := by
        unfold v
        rw [𝔘                      (fun p hp => (pow_pos (𝒞                             hp).pos _).ne'),
          Finsupp.finsetSum_apply]
      rw [hprod]
      have hterm : ∀ p ∈ B.primeFactors,
          (p ^ (n.factorization p)).factorization q = if p = q then n.factorization p else 0 := by
        intro p hp
        have hp_prime := 𝒞                             hp
        rw [𝔜                    , Finsupp.smul_apply, smul_eq_mul, hp_prime.factorization]
        simp [Finsupp.single_apply]
      rw [𝒯                rfl hterm]
      simp [𝓗                 ]
      split_ifs <;> omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hq_prime]
  have hu_mul_v : ∀ n ∈ 𝒢          1 m, u n * v n = n :=
    fun n hn => 𝓼                  (hv_dvd n hn)
  have hu_mem : ∀ n ∈ 𝒢          1 m, u n ∈ A := by
    intro n hn
    have hn_icc := 𝒥.mp              hn
    have hn0 : n ≠ 0 := by omega
    have hu_pos : 0 < u n := by
      have := hu_mul_v n hn
      nlinarith [hv_pos n]
    have hu_le : u n ≤ m := (𝕊               n (v n)).trans hn_icc.2
    refine 𝒜.mpr                 ⟨𝒥.mpr              ⟨hu_pos, hu_le⟩, ?_⟩
    rw [𝔅                         ]
    by_contra hgcd
    set q := (Nat.gcd (u n) B).minFac
    have hq_prime : q.Prime := 𝔁                hgcd
    have hq_dvd_u : q ∣ u n := (𝓩              _).trans (𝕂                _ _)
    have hq_dvd_B : q ∣ B := (𝓩              _).trans (𝔯                 _ _)
    have hq_mem_B : q ∈ B.primeFactors := 𝓔.mpr                    ⟨hq_prime, hq_dvd_B, hB.ne'⟩
    have hfac_u : (u n).factorization q = 0 := by
      dsimp [u]
      rw [Nat.factorization_div (hv_dvd n hn)]
      have hfac_v : (v n).factorization q = n.factorization q := by
        dsimp [v]
        rw [𝔘                      (fun p hp => (pow_pos (𝒞                             hp).pos _).ne'),
          Finsupp.finsetSum_apply]
        have hterm : ∀ p ∈ B.primeFactors,
            (p ^ (n.factorization p)).factorization q = if p = q then n.factorization p else 0 := by
          intro p hp
          rw [𝔜                    , Finsupp.smul_apply, smul_eq_mul,
            (𝒞                             hp).factorization, Finsupp.single_apply]
          simp
        rw [𝒯                rfl hterm, 𝓗                 , if_pos hq_mem_B]
      simp [hfac_v]
    have hpos_fac : 0 < (u n).factorization q :=
      hq_prime.factorization_pos_of_dvd hu_pos.ne' hq_dvd_u
    omega
  have hfac_lt : ∀ n ∈ 𝒢          1 m, ∀ p ∈ B.primeFactors, n.factorization p < m + 1 := by
    intro n hn p hp
    have hn_le : n ≤ m := (𝒥.mp              hn).2
    have hn0 : n ≠ 0 := by have := (𝒥.mp              hn).1; omega
    have hp_prime := 𝒞                             hp
    have hpow_le : p ^ (n.factorization p) ≤ n := 𝓒             (𝒷                  hn0) (𝕄               n p)
    have hlt_pow : n.factorization p < 2 ^ (n.factorization p) := 𝔦                  
    have h2_le_p : 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) :=
      𝔥                   hp_prime.two_le _
    omega
  let φ : ℕ → ℕ × (B.primeFactors → ℕ) := fun n => (u n, fun p => n.factorization p.1)
  let G : ℕ × (B.primeFactors → ℕ) → ℝ :=
    fun x => (x.1 : ℝ)⁻¹ * ∏ p : B.primeFactors, ((p.1 : ℝ)⁻¹) ^ (x.2 p)
  have hG_eq : ∀ n ∈ 𝒢          1 m, G (φ n) = (n : ℝ)⁻¹ := by
    intro n hn
    dsimp [G, φ]
    have hprod_eq : (∏ p : B.primeFactors, ((p.1 : ℝ)⁻¹) ^ (n.factorization p.1)) = ((v n : ℝ))⁻¹ := by
      have hcoe : (v n : ℝ) = ∏ p : B.primeFactors, (p.1 : ℝ) ^ (n.factorization p.1) := by
        unfold v
        rw [← 𝓈                    B.primeFactors (fun p => p ^ (n.factorization p))]
        push_cast
        rfl
      rw [hcoe, ← 𝓌                      ]
      refine 𝓇                 rfl fun p _ => ?_
      rw [inv_pow]
    rw [← 𝓜                    , hprod_eq, ← mul_inv, ← Nat.cast_mul, hu_mul_v n hn]
  have hφ_inj : 𝓸         φ (𝒢          1 m : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    have h1 : u n₁ = u n₂ := congr_arg Prod.fst heq
    have h2 : (fun p : B.primeFactors => n₁.factorization p.1) =
        fun p : B.primeFactors => n₂.factorization p.1 := congr_arg Prod.snd heq
    have hv_eq : v n₁ = v n₂ := by
      unfold v
      rw [← 𝓈                    B.primeFactors (fun p => p ^ (n₁.factorization p)),
        ← 𝓈                    B.primeFactors (fun p => p ^ (n₂.factorization p))]
      refine 𝓇                 rfl fun p _ => ?_
      have h2p := congr_fun h2 p
      rw [h2p]
    rw [← hu_mul_v n₁ hn₁, ← hu_mul_v n₂ hn₂, h1, hv_eq]
  have hφ_sub : (𝒢          1 m).image φ ⊆
      A ×ˢ 𝒪                (fun _ : B.primeFactors => 𝒵            (m + 1)) := by
    intro x hx
    rw [𝓅               ] at hx
    rcases hx with ⟨n, hn, rfl⟩
    refine 𝓎.mpr                  ⟨hu_mem n hn, 𝒳.mpr                    fun p => ?_⟩
    exact 𝒬.mpr                (hfac_lt n hn p.1 p.2)
  have hsum_le : ∑ n ∈ 𝒢          1 m, (n : ℝ)⁻¹ ≤
      ∑ x ∈ A ×ˢ 𝒪                (fun _ : B.primeFactors => 𝒵            (m + 1)), G x := by
    calc ∑ n ∈ 𝒢          1 m, (n : ℝ)⁻¹
        = ∑ n ∈ 𝒢          1 m, G (φ n) := 𝒯                rfl fun n hn => (hG_eq n hn).symm
      _ = ∑ x ∈ (𝒢          1 m).image φ, G x := (𝓢                (fun a ha b hb => hφ_inj ha hb)).symm
      _ ≤ ∑ x ∈ A ×ˢ 𝒪                (fun _ : B.primeFactors => 𝒵            (m + 1)), G x := by
        refine 𝒱                                     hφ_sub fun x _ _ => ?_
        dsimp [G]
        positivity
  have hprod_split :
      ∑ x ∈ A ×ˢ 𝒪                (fun _ : B.primeFactors => 𝒵            (m + 1)), G x =
        (∑ a ∈ A, (a : ℝ)⁻¹) *
          ∏ p : B.primeFactors, ∑ e ∈ 𝒵            (m + 1), ((p.1 : ℝ)⁻¹) ^ e := by
    dsimp [G]
    rw [𝕜                 ]
    simp_rw [← 𝒾             ]
    rw [← 𝓴             ]
    simp_rw [← 𝓜                    ]
    rw [𝔒                   ]
  have hgeom :
      ∏ p : B.primeFactors, ∑ e ∈ 𝒵            (m + 1), ((p.1 : ℝ)⁻¹) ^ e ≤ phiRatio B := by
    unfold phiRatio
    rw [← 𝓈                    B.primeFactors (fun p => (1 - (p : ℝ)⁻¹)⁻¹)]
    refine 𝓣                   (fun p _ => 𝓑                 fun _ _ => by positivity) fun p _ => ?_
    have hp_prime := 𝒞                             p.2
    have hp2 : (2 : ℝ) ≤ p.1 := by exact_mod_cast hp_prime.two_le
    have hlt1 : (p.1 : ℝ)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]
      right
      linarith
    have hne1 : (p.1 : ℝ)⁻¹ ≠ 1 := hlt1.ne
    rw [geom_sum_eq hne1]
    have hnum : ((p.1 : ℝ)⁻¹) ^ (m + 1) - 1 ≤ 0 := by
      have : ((p.1 : ℝ)⁻¹) ^ (m + 1) ≤ 1 := pow_le_one₀ (by positivity) hlt1.le
      linarith
    have hden_neg : (p.1 : ℝ)⁻¹ - 1 < 0 := by linarith
    calc (((p.1 : ℝ)⁻¹) ^ (m + 1) - 1) / ((p.1 : ℝ)⁻¹ - 1)
        = (1 - ((p.1 : ℝ)⁻¹) ^ (m + 1)) / (1 - (p.1 : ℝ)⁻¹) := by
          rw [← neg_div_neg_eq]; ring_nf
      _ ≤ 1 / (1 - (p.1 : ℝ)⁻¹) := by
          gcongr
          have : 0 ≤ ((p.1 : ℝ)⁻¹) ^ (m + 1) := by positivity
          linarith
      _ = (1 - (p.1 : ℝ)⁻¹)⁻¹ := one_div _
  have hA_nonneg : 0 ≤ ∑ a ∈ A, (a : ℝ)⁻¹ := 𝓑                 fun _ _ => by positivity
  exact hsum_le.trans (hprod_split.symm ▸ mul_le_mul_of_nonneg_left hgeom hA_nonneg)

private lemma sum_ktuple_rad_eq_le {k m l : ℕ} (hl : Squarefree l) (hkl : ∀ p ∈ l.primeFactors, k < p)
    {A : Finset ℕ} (hA : A ⊆ 𝒢          1 m) :
    ∑ t ∈ (𝒪                (fun _ : Fin k => A)).filter
        (fun t => ∏ p ∈ (∏ i : Fin k, t i).primeFactors, p = l),
      (∏ i : Fin k, (t i : ℝ))⁻¹ ≤
      ∏ p ∈ l.primeFactors, ((k : ℝ) / ((p : ℝ) - k)) := by
  classical
  let T := (𝒪                (fun _ : Fin k => A)).filter
    (fun t => ∏ p ∈ (∏ i : Fin k, t i).primeFactors, p = l)
  let E := (𝒪                (fun _ : Fin k => 𝒵            (m + 1))).erase (fun _ : Fin k => 0)
  let ψ : (Fin k → ℕ) → (l.primeFactors → Fin k → ℕ) :=
    fun t p i => (t i).factorization p.1
  let H : (l.primeFactors → Fin k → ℕ) → ℝ :=
    fun f => ∏ p : l.primeFactors, ∏ i : Fin k, ((p.1 : ℝ)⁻¹) ^ (f p i)
  have ht_sub : ∀ t ∈ T, ∀ i : Fin k, (t i).primeFactors ⊆ l.primeFactors := by
    intro t ht i p hp
    have ht_mem := 𝒜.mp                 ht
    have hti_mem : t i ∈ A := 𝒳.mp                    ht_mem.1 i
    have hti_pos : 0 < t i := (𝒥.mp              (hA hti_mem)).1
    have hp_prime := 𝒞                             hp
    have hp_dvd_ti : p ∣ t i := 𝒴                           hp
    have hp_dvd_prod : p ∣ ∏ j : Fin k, t j :=
      hp_dvd_ti.trans (𝓛                      t (𝕪               i))
    have hprod_pos : 0 < ∏ j : Fin k, t j :=
      𝓰               fun j _ => (𝒥.mp              (hA (𝒳.mp                    ht_mem.1 j))).1
    have hp_in_prod : p ∈ (∏ j : Fin k, t j).primeFactors :=
      𝓔.mpr                    ⟨hp_prime, hp_dvd_prod, hprod_pos.ne'⟩
    have hp_dvd_l : p ∣ l := by
      rw [← ht_mem.2]
      exact 𝓛                      _ hp_in_prod
    exact 𝓔.mpr                    ⟨hp_prime, hp_dvd_l, hl.ne_zero⟩
  have ht_fac_eq : ∀ t ∈ T, ∀ i : Fin k,
      t i = ∏ p : l.primeFactors, p.1 ^ ((t i).factorization p.1) := by
    intro t ht i
    have hti_mem : t i ∈ A := 𝒳.mp                    (𝒜.mp                 ht).1 i
    have hti_pos : 0 < t i := (𝒥.mp              (hA hti_mem)).1
    have h1 : ∏ p ∈ (t i).primeFactors, p ^ ((t i).factorization p) = t i := by
      simpa [Finsupp.prod, 𝔊                        ] using Nat.prod_factorization_pow_eq_self hti_pos.ne'
    have hsub := ht_sub t ht i
    have h2 : ∏ p ∈ (t i).primeFactors, p ^ ((t i).factorization p) =
        ∏ p ∈ l.primeFactors, p ^ ((t i).factorization p) := by
      refine 𝕥                  hsub fun p _ hp_not => ?_
      have h0 : (t i).factorization p = 0 := by
        by_contra hne
        have hp_mem : p ∈ (t i).primeFactors :=
          𝔊                         (t i) ▸ (Finsupp.mem_support_iff.mpr hne)
        exact hp_not hp_mem
      simp [h0]
    conv_lhs => rw [← h1, h2, ← 𝓈                    l.primeFactors (fun p => p ^ ((t i).factorization p))]
  have hH_eq : ∀ t ∈ T, H (ψ t) = (∏ i : Fin k, (t i : ℝ))⁻¹ := by
    intro t ht
    dsimp [H, ψ]
    rw [𝕩               , ← 𝓌                      ]
    refine 𝓇                 rfl fun i _ => ?_
    have hti : (t i : ℝ) = ∏ p : l.primeFactors, (p.1 : ℝ) ^ ((t i).factorization p.1) := by
      exact_mod_cast ht_fac_eq t ht i
    rw [← 𝓜                    , hti, ← 𝓌                      ]
    refine 𝓇                 rfl fun p _ => ?_
    rw [inv_pow]
  have hψ_inj : 𝓸         ψ (T : Set (Fin k → ℕ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    ext i
    rw [ht_fac_eq t₁ ht₁ i, ht_fac_eq t₂ ht₂ i]
    refine 𝓇                 rfl fun p _ => ?_
    have hcon := congr_fun (congr_fun heq p) i
    dsimp [ψ] at hcon
    rw [hcon]
  have hψ_sub : T.image ψ ⊆ 𝒪                (fun _ : l.primeFactors => E) := by
    intro f hf
    rw [𝓅               ] at hf
    rcases hf with ⟨t, ht, rfl⟩
    refine 𝒳.mpr                    fun p => 𝕭.mpr                ⟨?_, ?_⟩
    · intro hzero
      have ht_mem := 𝒜.mp                 ht
      have hp_prime := 𝒞                             p.2
      have hp_dvd_l : p.1 ∣ l := 𝒴                           p.2
      have hp_dvd_rad : p.1 ∣ ∏ q ∈ (∏ i : Fin k, t i).primeFactors, q := ht_mem.2 ▸ hp_dvd_l
      rw [Prime.dvd_finsetProd_iff hp_prime.prime] at hp_dvd_rad
      rcases hp_dvd_rad with ⟨q, hq_in, hpq⟩
      have hq_prime := 𝒞                             hq_in
      have hpq_eq : p.1 = q := by
        rcases hq_prime.eq_one_or_self_of_dvd p.1 hpq with h1 | h2
        · exact absurd h1 hp_prime.ne_one
        · exact h2
      have hq_dvd_prod : q ∣ ∏ i : Fin k, t i := 𝒴                           hq_in
      rw [Prime.dvd_finsetProd_iff hq_prime.prime] at hq_dvd_prod
      rcases hq_dvd_prod with ⟨i, _, hqi⟩
      have hti_pos : 0 < t i :=
        (𝒥.mp              (hA (𝒳.mp                    ht_mem.1 i))).1
      have hfac_pos : 0 < (t i).factorization p.1 := by
        rw [hpq_eq]
        exact hq_prime.factorization_pos_of_dvd hti_pos.ne' hqi
      have h0 := congr_fun hzero i
      dsimp [ψ] at h0
      omega
    · refine 𝒳.mpr                    fun i => 𝒬.mpr                ?_
      have hti_icc := 𝒥.mp              (hA (𝒳.mp                    (𝒜.mp                 ht).1 i))
      have hp_prime := 𝒞                             p.2
      have hpow_le : p.1 ^ ((t i).factorization p.1) ≤ t i :=
        𝓒             hti_icc.1 (𝕄               (t i) p.1)
      have hlt_pow : (t i).factorization p.1 < 2 ^ ((t i).factorization p.1) := 𝔦                  
      have h2_le_p : 2 ^ ((t i).factorization p.1) ≤ p.1 ^ ((t i).factorization p.1) :=
        𝔥                   hp_prime.two_le _
      dsimp [ψ]
      omega
  have hsum_le :
      ∑ t ∈ T, (∏ i : Fin k, (t i : ℝ))⁻¹ ≤
        ∑ f ∈ 𝒪                (fun _ : l.primeFactors => E), H f := by
    calc ∑ t ∈ T, (∏ i : Fin k, (t i : ℝ))⁻¹
        = ∑ t ∈ T, H (ψ t) := 𝒯                rfl fun t ht => (hH_eq t ht).symm
      _ = ∑ f ∈ T.image ψ, H f := (𝓢                (fun a ha b hb => hψ_inj ha hb)).symm
      _ ≤ ∑ f ∈ 𝒪                (fun _ : l.primeFactors => E), H f := by
        refine 𝒱                                     hψ_sub fun f _ _ => ?_
        dsimp [H]
        positivity
  have hprod_factor :
      ∑ f ∈ 𝒪                (fun _ : l.primeFactors => E), H f =
        ∏ p : l.primeFactors, ∑ e ∈ E, ∏ i : Fin k, ((p.1 : ℝ)⁻¹) ^ (e i) := by
    dsimp [H]
    simp_rw [← 𝓜                    ]
    rw [𝔒                   ]
  have hterm_le : ∀ p : l.primeFactors,
      ∑ e ∈ E, ∏ i : Fin k, ((p.1 : ℝ)⁻¹) ^ (e i) ≤ (k : ℝ) / ((p.1 : ℝ) - k) := by
    intro p
    have h0_mem : (fun _ : Fin k => 0) ∈ 𝒪                (fun _ : Fin k => 𝒵            (m + 1)) :=
      𝒳.mpr                    fun _ => 𝒬.mpr                (Nat.zero_lt_succ m)
    have hsplit :
        ∑ e ∈ E, ∏ i : Fin k, ((p.1 : ℝ)⁻¹) ^ (e i) + 1 =
          ∑ e ∈ 𝒪                (fun _ : Fin k => 𝒵            (m + 1)),
            ∏ i : Fin k, ((p.1 : ℝ)⁻¹) ^ (e i) := by
      have h1 : (∏ i : Fin k, ((p.1 : ℝ)⁻¹) ^ (0 : ℕ)) = 1 := by simp
      dsimp [E]
      rw [← h1]
      exact 𝕟                    _ (fun e => ∏ i : Fin k, ((p.1 : ℝ)⁻¹) ^ (e i)) h0_mem
    have hpow :
        ∑ e ∈ 𝒪                (fun _ : Fin k => 𝒵            (m + 1)),
          ∏ i : Fin k, ((p.1 : ℝ)⁻¹) ^ (e i) =
          (∑ r ∈ 𝒵            (m + 1), ((p.1 : ℝ)⁻¹) ^ r) ^ k :=
      (𝔬               (𝒵            (m + 1)) (fun r => ((p.1 : ℝ)⁻¹) ^ r) k).symm
    have hp_prime := 𝒞                             p.2
    have hp_gt_k : k < p.1 := hkl p.1 p.2
    have hlt1 : (p.1 : ℝ)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]
      right
      exact_mod_cast hp_prime.one_lt
    have hgeom :
        ∑ r ∈ 𝒵            (m + 1), ((p.1 : ℝ)⁻¹) ^ r ≤ (1 - (p.1 : ℝ)⁻¹)⁻¹ := by
      rw [geom_sum_eq hlt1.ne]
      have hden : 0 < 1 - (p.1 : ℝ)⁻¹ := by linarith
      calc (((p.1 : ℝ)⁻¹) ^ (m + 1) - 1) / ((p.1 : ℝ)⁻¹ - 1)
          = (1 - ((p.1 : ℝ)⁻¹) ^ (m + 1)) / (1 - (p.1 : ℝ)⁻¹) := by
            rw [← neg_div_neg_eq]; ring_nf
        _ ≤ 1 / (1 - (p.1 : ℝ)⁻¹) := by
            gcongr
            have : 0 ≤ ((p.1 : ℝ)⁻¹) ^ (m + 1) := by positivity
            linarith
        _ = (1 - (p.1 : ℝ)⁻¹)⁻¹ := one_div _
    have hgeom_nonneg : 0 ≤ ∑ r ∈ 𝒵            (m + 1), ((p.1 : ℝ)⁻¹) ^ r :=
      𝓑                 fun _ _ => by positivity
    have hpow_le :
        (∑ r ∈ 𝒵            (m + 1), ((p.1 : ℝ)⁻¹) ^ r) ^ k ≤ ((1 - (p.1 : ℝ)⁻¹)⁻¹) ^ k :=
      pow_le_pow_left₀ hgeom_nonneg hgeom k
    have hbern := bernoulli_inv_pow_sub_one_le (p := p.1) (k := k) hp_gt_k
    linarith
  have hprod_le :
      ∏ p : l.primeFactors, ∑ e ∈ E, ∏ i : Fin k, ((p.1 : ℝ)⁻¹) ^ (e i) ≤
        ∏ p : l.primeFactors, ((k : ℝ) / ((p.1 : ℝ) - k)) := by
    refine 𝓣                   (fun p _ => 𝓑                 fun _ _ => by positivity)
      fun p _ => hterm_le p
  rw [← 𝓈                    l.primeFactors (fun p => (k : ℝ) / ((p : ℝ) - k))]
  exact hsum_le.trans (hprod_factor ▸ hprod_le)

private noncomputable def selbergD (s : BoundingSieve) (z : ℕ) : Finset ℕ :=
  s.prodPrimes.divisors.filter (fun d => d ≤ z)

private noncomputable def selbergS (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ l ∈ selbergD s z, s.selbergTerms l

private noncomputable def selbergWeights (s : BoundingSieve) (z : ℕ) (d : ℕ) : ℝ :=
  if d ∈ selbergD s z then
    (μ d : ℝ) * (s.nu d)⁻¹ * ((selbergS s z)⁻¹ * ∑ l ∈ selbergD s z, if d ∣ l then s.selbergTerms l else 0)
  else 0

private lemma selbergS_ge_one (s : BoundingSieve) (z : ℕ) (hz : 1 ≤ z) : 1 ≤ selbergS s z := by
  have h1 : 1 ∈ selbergD s z :=
    𝒜.mpr                 ⟨𝒲.mpr                ⟨one_dvd _, BoundingSieve.prodPrimes_ne_zero⟩, hz⟩
  have hg1 : s.selbergTerms 1 = 1 := BoundingSieve.selbergTerms_isMultiplicative.map_one
  have hpos : ∀ l ∈ selbergD s z, 0 ≤ s.selbergTerms l := fun l hl =>
    (BoundingSieve.selbergTerms_pos (𝒩                       (𝒜.mp                 hl).1)).le
  unfold selbergS
  calc (1 : ℝ) = s.selbergTerms 1 := hg1.symm
    _ ≤ ∑ l ∈ selbergD s z, s.selbergTerms l := 𝕣                    hpos h1

private lemma selbergWeights_one (s : BoundingSieve) (z : ℕ) (hz : 1 ≤ z) :
    selbergWeights s z 1 = 1 := by
  have hS_pos : 0 < selbergS s z := by linarith [selbergS_ge_one s z hz]
  have h1 : 1 ∈ selbergD s z :=
    𝒜.mpr                 ⟨𝒲.mpr                ⟨one_dvd _, BoundingSieve.prodPrimes_ne_zero⟩, hz⟩
  unfold selbergWeights
  rw [if_pos h1, 𝔷                                   , Int.cast_one, s.nu_mult.map_one, inv_one]
  have hsum1 : ∑ l ∈ selbergD s z, (if (1 : ℕ) ∣ l then s.selbergTerms l else 0) = selbergS s z := by
    unfold selbergS
    refine 𝒯                rfl fun l _ => by simp
  rw [hsum1]
  field_simp [hS_pos.ne']

private lemma selberg_mainSum_eq (s : BoundingSieve) (z : ℕ) (hz : 1 ≤ z) :
    s.mainSum (BoundingSieve.lambdaSquared (selbergWeights s z)) = (selbergS s z)⁻¹ := by
  have hS_pos : 0 < selbergS s z := by linarith [selbergS_ge_one s z hz]
  rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hinner : ∀ l ∈ s.prodPrimes.divisors,
      ∑ d ∈ s.prodPrimes.divisors, (if l ∣ d then s.nu d * selbergWeights s z d else 0) =
        if l ∈ selbergD s z then (selbergS s z)⁻¹ * (μ l : ℝ) * s.selbergTerms l else 0 := by
    intro l hl
    have hl_dvd : l ∣ s.prodPrimes := 𝒩                       hl
    have hterm_d : ∀ d ∈ s.prodPrimes.divisors,
        (if l ∣ d then s.nu d * selbergWeights s z d else 0) =
          if d ∈ selbergD s z then
            (if l ∣ d then (μ d : ℝ) * ((selbergS s z)⁻¹ * ∑ m ∈ selbergD s z, if d ∣ m then s.selbergTerms m else 0) else 0)
          else 0 := by
      intro d hd
      by_cases hd_mem : d ∈ selbergD s z
      · rw [if_pos hd_mem]
        have hnu_ne : s.nu d ≠ 0 := BoundingSieve.nu_ne_zero (𝒩                       hd)
        by_cases hld : l ∣ d
        · rw [if_pos hld, if_pos hld]
          unfold selbergWeights
          rw [if_pos hd_mem]
          field_simp [hnu_ne]
        · simp [hld]
      · rw [if_neg hd_mem]
        split_ifs with hld
        · unfold selbergWeights; rw [if_neg hd_mem, mul_zero]
        · rfl
    rw [𝒯                rfl hterm_d, ← 𝒸                ]
    have hfilt_eq : s.prodPrimes.divisors.filter (fun d => d ∈ selbergD s z) = selbergD s z := by
      ext d; simp only [𝒜                , selbergD]; tauto
    rw [hfilt_eq]
    have hswap :
        ∑ d ∈ selbergD s z,
            (if l ∣ d then (μ d : ℝ) * ((selbergS s z)⁻¹ * ∑ m ∈ selbergD s z, if d ∣ m then s.selbergTerms m else 0) else 0) =
          ∑ m ∈ selbergD s z, (selbergS s z)⁻¹ * s.selbergTerms m *
            ∑ d ∈ selbergD s z, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0 := by
      have h1 : ∀ d ∈ selbergD s z,
          (if l ∣ d then (μ d : ℝ) * ((selbergS s z)⁻¹ * ∑ m ∈ selbergD s z, if d ∣ m then s.selbergTerms m else 0) else 0) =
            ∑ m ∈ selbergD s z, (selbergS s z)⁻¹ * s.selbergTerms m * (if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) := by
        intro d _
        by_cases hld : l ∣ d
        · rw [if_pos hld]
          simp only [𝒾             ]
          refine 𝒯                rfl fun m _ => ?_
          by_cases hdm : d ∣ m <;> simp [hld, hdm]; ring
        · rw [if_neg hld]
          symm
          refine 𝓹                  fun m _ => ?_
          simp [hld]
      rw [𝒯                rfl h1, 𝓯              ]
      refine 𝒯                rfl fun m _ => (𝒾              _ _ _).symm
    rw [hswap]
    have hmoeb_sum : ∀ m ∈ selbergD s z,
        ∑ d ∈ selbergD s z, (if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
          if m = l then (μ l : ℝ) else 0 := by
      intro m hm
      have hm_dvd : m ∣ s.prodPrimes := 𝒩                       (𝒜.mp                 hm).1
      have hm_le_z : m ≤ z := (𝒜.mp                 hm).2
      have hm_sf : Squarefree m := BoundingSieve.squarefree_of_dvd_prodPrimes hm_dvd
      have hm_pos : 0 < m := 𝒷                  hm_sf.ne_zero
      have hl_pos : 0 < l := 𝒷                  (BoundingSieve.squarefree_of_dvd_prodPrimes hl_dvd).ne_zero
      by_cases hlm : l ∣ m
      · obtain ⟨q, hq⟩ := hlm
        have hq_pos : 0 < q := by
          rcases 𝓪                  q with rfl | hqp
          · simp only [mul_zero] at hq; omega
          · exact hqp
        have hlq_cop : l.Coprime q := (𝓲.mp                      (hq ▸ hm_sf)).1
        have hbij :
            ∑ d ∈ selbergD s z, (if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
              ∑ e ∈ q.divisors, (μ (l * e) : ℝ) := by
          rw [← 𝒸                ]
          refine 𝔂              (fun d _ => d / l) ?_ ?_ ?_ ?_
          · intro d hd
            have hd_mem := 𝒜.mp                 hd
            have hld : l ∣ d := hd_mem.2.1
            have hdm : d ∣ m := hd_mem.2.2
            have hd_dvd_q : d / l ∣ q := by
              rcases hld with ⟨e, rfl⟩
              rw [𝓂                       _ hl_pos]
              rw [hq] at hdm
              exact Nat.dvd_of_mul_dvd_mul_left hl_pos hdm
            exact 𝒲.mpr                ⟨hd_dvd_q, hq_pos.ne'⟩
          · intro d₁ hd₁ d₂ hd₂ heq
            have hld1 := (𝒜.mp                 hd₁).2.1
            have hld2 := (𝒜.mp                 hd₂).2.1
            rw [← 𝓍                   hld1, ← 𝓍                   hld2, heq]
          · intro e he
            have heq := (𝒲.mp                he).1
            have hdm : l * e ∣ m := hq ▸ Nat.mul_dvd_mul_left l heq
            have hd_dvd : l * e ∣ s.prodPrimes := hdm.trans hm_dvd
            have hd_le_z : l * e ≤ z := (𝓒             hm_pos hdm).trans hm_le_z
            have hd_Dz : l * e ∈ selbergD s z :=
              𝒜.mpr                 ⟨𝒲.mpr                ⟨hd_dvd, BoundingSieve.prodPrimes_ne_zero⟩, hd_le_z⟩
            exact ⟨l * e, 𝒜.mpr                 ⟨hd_Dz, dvd_mul_right l e, hdm⟩,
              𝓂                       e hl_pos⟩
          · intro d hd
            rw [𝓍                   (𝒜.mp                 hd).2.1]
        rw [hbij]
        have hmul_mu : ∀ e ∈ q.divisors, (μ (l * e) : ℝ) = (μ l : ℝ) * (μ e : ℝ) := by
          intro e he
          have he_cop : l.Coprime e := hlq_cop.coprime_dvd_right (𝒲.mp                he).1
          rw [𝔸.map_mul_of_coprime                                           he_cop]
          push_cast; rfl
        rw [𝒯                rfl hmul_mu, ← 𝒾             , sum_moebius_divisors]
        by_cases hq1 : q = 1
        · have hml : m = l := by rw [hq, hq1, mul_one]
          simp [hq1, hml]
        · have hml : m ≠ l := by
            intro h_eq
            rw [h_eq] at hq
            have : l * 1 = l * q := by simpa using hq
            exact hq1 (𝓖                         hl_pos this).symm
          simp [hq1, hml]
      · have hzero : ∑ d ∈ selbergD s z, (if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) = 0 := by
          refine 𝓹                  fun d _ => ?_
          split_ifs with hcond
          · exfalso; exact hlm (hcond.1.trans hcond.2)
          · rfl
        have hml : m ≠ l := by intro h_eq; subst h_eq; exact hlm dvd_rfl
        rw [hzero, if_neg hml]
    have hterm_m : ∀ m ∈ selbergD s z,
        (selbergS s z)⁻¹ * s.selbergTerms m * (∑ d ∈ selbergD s z, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
          if m = l then (selbergS s z)⁻¹ * (μ l : ℝ) * s.selbergTerms l else 0 := by
      intro m hm
      rw [hmoeb_sum m hm]
      split_ifs with hml
      · subst hml; ring
      · simp
    rw [𝒯                rfl hterm_m]
    by_cases hl_Dz : l ∈ selbergD s z
    · rw [if_pos hl_Dz, 𝓗                 , if_pos hl_Dz]
    · rw [if_neg hl_Dz]
      refine 𝓹                  fun m hm => ?_
      rw [if_neg (fun hml => hl_Dz (by rwa [← hml]))]
  have hmain_term : ∀ l ∈ s.prodPrimes.divisors,
      (s.selbergTerms l)⁻¹ * (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergWeights s z d else 0) ^ 2 =
        if l ∈ selbergD s z then (selbergS s z)⁻¹ ^ 2 * s.selbergTerms l else 0 := by
    intro l hl
    rw [hinner l hl]
    by_cases hl_Dz : l ∈ selbergD s z
    · rw [if_pos hl_Dz, if_pos hl_Dz]
      have hl_sf : Squarefree l := BoundingSieve.squarefree_of_dvd_prodPrimes (𝒩                       hl)
      have hmu2 : (μ l : ℝ) ^ 2 = 1 := by
        exact_mod_cast 𝔵                                                  hl_sf
      have hg_ne : s.selbergTerms l ≠ 0 :=
        (BoundingSieve.selbergTerms_pos (𝒩                       hl)).ne'
      calc (s.selbergTerms l)⁻¹ * ((selbergS s z)⁻¹ * (μ l : ℝ) * s.selbergTerms l) ^ 2
          = (selbergS s z)⁻¹ ^ 2 * ((μ l : ℝ) ^ 2) * ((s.selbergTerms l)⁻¹ * s.selbergTerms l * s.selbergTerms l) := by ring
        _ = (selbergS s z)⁻¹ ^ 2 * 1 * (1 * s.selbergTerms l) := by rw [hmu2, inv_mul_cancel₀ hg_ne]
        _ = (selbergS s z)⁻¹ ^ 2 * s.selbergTerms l := by ring
    · simp [hl_Dz]
  rw [𝒯                rfl hmain_term, ← 𝒸                ]
  have hfilt_eq : s.prodPrimes.divisors.filter (fun l => l ∈ selbergD s z) = selbergD s z := by
    ext l; simp only [𝒜                , selbergD]; tauto
  rw [hfilt_eq, ← 𝒾             ]
  change (selbergS s z)⁻¹ ^ 2 * selbergS s z = (selbergS s z)⁻¹
  field_simp [hS_pos.ne']

private lemma selberg_weights_abs_le_one (s : BoundingSieve) (z : ℕ) (hz : 1 ≤ z) :
    ∀ d, |selbergWeights s z d| ≤ 1 := by
  have hS_pos : 0 < selbergS s z := by linarith [selbergS_ge_one s z hz]
  intro d
  by_cases hd_Dz : d ∈ selbergD s z
  · have hd_dvd : d ∣ s.prodPrimes := 𝒩                       (𝒜.mp                 hd_Dz).1
    have hd_sf : Squarefree d := BoundingSieve.squarefree_of_dvd_prodPrimes hd_dvd
    have hd_pos : 0 < d := 𝒷                  hd_sf.ne_zero
    let E := (selbergD s z).filter (fun e => d.Coprime e ∧ d * e ≤ z)
    have hsum_l :
        ∑ l ∈ selbergD s z, (if d ∣ l then s.selbergTerms l else 0) =
          s.selbergTerms d * ∑ e ∈ E, s.selbergTerms e := by
      rw [← 𝒸                , 𝒾             ]
      refine 𝔂              (fun l _ => l / d) ?_ ?_ ?_ ?_
      · intro l hl
        have hl_mem := 𝒜.mp                 hl
        have hdl : d ∣ l := hl_mem.2
        have hl_dvd : l ∣ s.prodPrimes := 𝒩                       (𝒜.mp                 hl_mem.1).1
        have hl_le_z : l ≤ z := (𝒜.mp                 hl_mem.1).2
        have hl_sf : Squarefree l := BoundingSieve.squarefree_of_dvd_prodPrimes hl_dvd
        obtain ⟨e, he⟩ := hdl
        have he_eq : l / d = e := by rw [he, 𝓂                       e hd_pos]
        have hde_cop : d.Coprime e := (𝓲.mp                      (he ▸ hl_sf)).1
        have he_dvd : e ∣ s.prodPrimes := (dvd_mul_left e d).trans (he ▸ hl_dvd)
        have he_pos : 0 < e := by
          rcases 𝓪                  e with rfl | hep
          · simp only [mul_zero] at he; exact absurd he hl_sf.ne_zero
          · exact hep
        have he_le_z : e ≤ z := by nlinarith
        have he_Dz : e ∈ selbergD s z :=
          𝒜.mpr                 ⟨𝒲.mpr                ⟨he_dvd, BoundingSieve.prodPrimes_ne_zero⟩, he_le_z⟩
        rw [he_eq]
        exact 𝒜.mpr                 ⟨he_Dz, hde_cop, he ▸ hl_le_z⟩
      · intro l₁ hl₁ l₂ hl₂ heq
        rw [← 𝓍                   (𝒜.mp                 hl₁).2,
          ← 𝓍                   (𝒜.mp                 hl₂).2, heq]
      · intro e he
        have he_mem := 𝒜.mp                 he
        have he_dvd : e ∣ s.prodPrimes := 𝒩                       (𝒜.mp                 he_mem.1).1
        have hde_cop : d.Coprime e := he_mem.2.1
        have hde_dvd : d * e ∣ s.prodPrimes := hde_cop.mul_dvd_of_dvd_of_dvd hd_dvd he_dvd
        have hde_Dz : d * e ∈ selbergD s z :=
          𝒜.mpr                 ⟨𝒲.mpr                ⟨hde_dvd, BoundingSieve.prodPrimes_ne_zero⟩, he_mem.2.2⟩
        exact ⟨d * e, 𝒜.mpr                 ⟨hde_Dz, dvd_mul_right d e⟩,
          𝓂                       e hd_pos⟩
      · intro l hl
        obtain ⟨e, he⟩ := (𝒜.mp                 hl).2
        have he_eq : l / d = e := by rw [he, 𝓂                       e hd_pos]
        have hl_dvd : l ∣ s.prodPrimes :=
          𝒩                       (𝒜.mp                 (𝒜.mp                 hl).1).1
        have hde_cop : d.Coprime e :=
          (𝓲.mp                      (he ▸ BoundingSieve.squarefree_of_dvd_prodPrimes hl_dvd)).1
        rw [he_eq, he]
        exact BoundingSieve.selbergTerms_isMultiplicative.map_mul_of_coprime hde_cop
    have hprod_le_S :
        (∑ r ∈ d.divisors, s.selbergTerms r) * (∑ e ∈ E, s.selbergTerms e) ≤ selbergS s z := by
      rw [𝓴             ]
      simp_rw [𝒾             ]
      rw [← 𝕛                  ]
      have hinj : 𝓸         (fun x : ℕ × ℕ => x.1 * x.2) ((d.divisors ×ˢ E : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro ⟨r₁, e₁⟩ hx1 ⟨r₂, e₂⟩ hx2 heq
        dsimp only at heq
        rw [𝒿             , 𝓎                 ] at hx1 hx2
        have hr1 : r₁ ∣ d := (𝒲.mp                hx1.1).1
        have hr2 : r₂ ∣ d := (𝒲.mp                hx2.1).1
        have he1 : d.Coprime e₁ := (𝒜.mp                 hx1.2).2.1
        have he2 : d.Coprime e₂ := (𝒜.mp                 hx2.2).2.1
        have hr1_dvd_r2 : r₁ ∣ r₂ := (he2.coprime_dvd_left hr1).dvd_of_dvd_mul_right (heq ▸ dvd_mul_right r₁ e₁)
        have hr2_dvd_r1 : r₂ ∣ r₁ := (he1.coprime_dvd_left hr2).dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right r₂ e₂)
        have hr_eq : r₁ = r₂ := Nat.dvd_antisymm hr1_dvd_r2 hr2_dvd_r1
        have hr2_pos : 0 < r₂ := 𝒷                  (ne_zero_of_dvd_ne_zero hd_pos.ne' hr2)
        have he_eq : e₁ = e₂ := by
          rw [hr_eq] at heq
          exact 𝓖                         hr2_pos heq
        exact Prod.ext hr_eq he_eq
      have hsub : (d.divisors ×ˢ E).image (fun x : ℕ × ℕ => x.1 * x.2) ⊆ selbergD s z := by
        intro m hm
        rw [𝓅               ] at hm
        rcases hm with ⟨⟨r, e⟩, hx, rfl⟩
        rw [𝓎                 ] at hx
        have hr : r ∣ d := (𝒲.mp                hx.1).1
        have he_mem := 𝒜.mp                 hx.2
        have he_dvd : e ∣ s.prodPrimes := 𝒩                       (𝒜.mp                 he_mem.1).1
        have hre_cop : r.Coprime e := he_mem.2.1.coprime_dvd_left hr
        have hre_dvd : r * e ∣ s.prodPrimes := hre_cop.mul_dvd_of_dvd_of_dvd (hr.trans hd_dvd) he_dvd
        have hr_le_d : r ≤ d := 𝓒             hd_pos hr
        have hre_le_z : r * e ≤ z := (Nat.mul_le_mul_right e hr_le_d).trans he_mem.2.2
        exact 𝒜.mpr                 ⟨𝒲.mpr                ⟨hre_dvd, BoundingSieve.prodPrimes_ne_zero⟩, hre_le_z⟩
      have hsum_eq :
          ∑ x ∈ d.divisors ×ˢ E, s.selbergTerms x.1 * s.selbergTerms x.2 =
            ∑ m ∈ (d.divisors ×ˢ E).image (fun x : ℕ × ℕ => x.1 * x.2), s.selbergTerms m := by
        have h1 : ∀ x ∈ d.divisors ×ˢ E, s.selbergTerms x.1 * s.selbergTerms x.2 = s.selbergTerms (x.1 * x.2) := by
          intro ⟨r, e⟩ hx
          rw [𝓎                 ] at hx
          have hr : r ∣ d := (𝒲.mp                hx.1).1
          have he_cop : d.Coprime e := (𝒜.mp                 hx.2).2.1
          exact (BoundingSieve.selbergTerms_isMultiplicative.map_mul_of_coprime
            (he_cop.coprime_dvd_left hr)).symm
        rw [𝒯                rfl h1, 𝓢                (fun a ha b hb => hinj ha hb)]
      rw [hsum_eq]
      exact 𝒱                                     hsub fun m hm _ =>
        (BoundingSieve.selbergTerms_pos (𝒩                       (𝒜.mp                 hm).1)).le
    have hsum_div : ∑ r ∈ d.divisors, s.selbergTerms r = s.selbergTerms d * (s.nu d)⁻¹ := by
      have h1 := BoundingSieve.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv (s := s) hd_dvd
      rw [← 𝒸                , Nat.divisors_filter_dvd_of_dvd BoundingSieve.prodPrimes_ne_zero hd_dvd] at h1
      exact h1
    rw [hsum_div] at hprod_le_S
    have hratio_le :
        (s.nu d)⁻¹ * ((selbergS s z)⁻¹ * ∑ l ∈ selbergD s z, if d ∣ l then s.selbergTerms l else 0) ≤ 1 := by
      rw [hsum_l]
      have hmul_le : (s.nu d)⁻¹ * (s.selbergTerms d * ∑ e ∈ E, s.selbergTerms e) ≤ selbergS s z := by
        nlinarith [hprod_le_S]
      have hre :
          (s.nu d)⁻¹ * ((selbergS s z)⁻¹ * (s.selbergTerms d * ∑ e ∈ E, s.selbergTerms e)) =
            (selbergS s z)⁻¹ * ((s.nu d)⁻¹ * (s.selbergTerms d * ∑ e ∈ E, s.selbergTerms e)) := by ring
      rw [hre]
      calc (selbergS s z)⁻¹ * ((s.nu d)⁻¹ * (s.selbergTerms d * ∑ e ∈ E, s.selbergTerms e))
          ≤ (selbergS s z)⁻¹ * selbergS s z :=
            mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr hS_pos.le)
        _ = 1 := inv_mul_cancel₀ hS_pos.ne'
    have hratio_nonneg :
        0 ≤ (s.nu d)⁻¹ * ((selbergS s z)⁻¹ * ∑ l ∈ selbergD s z, if d ∣ l then s.selbergTerms l else 0) := by
      have h1 : 0 ≤ (s.nu d)⁻¹ := inv_nonneg.mpr (BoundingSieve.nu_pos_of_dvd_prodPrimes hd_dvd).le
      have h2 : 0 ≤ ∑ l ∈ selbergD s z, if d ∣ l then s.selbergTerms l else 0 :=
        𝓑                 fun l hl => by
          split_ifs
          · exact (BoundingSieve.selbergTerms_pos (𝒩                       (𝒜.mp                 hl).1)).le
          · exact le_rfl
      positivity
    unfold selbergWeights
    rw [if_pos hd_Dz, mul_assoc, abs_mul, abs_of_nonneg hratio_nonneg]
    have hmu_abs : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast 𝔾                                    
    nlinarith [abs_nonneg (μ d : ℝ)]
  · unfold selbergWeights; rw [if_neg hd_Dz, abs_zero]; exact zero_le_one

private lemma selberg_errSum_le (s : BoundingSieve) (z : ℕ) (hz : 1 ≤ z)
    (hrem : ∀ d, d ∣ s.prodPrimes → |s.rem d| ≤ (d : ℝ)) :
    s.errSum (BoundingSieve.lambdaSquared (selbergWeights s z)) ≤ (z : ℝ) ^ 4 := by
  have hw := selberg_weights_abs_le_one s z hz
  let D := selbergD s z
  let w := selbergWeights s z
  have hterm_le : ∀ d ∈ s.prodPrimes.divisors,
      |BoundingSieve.lambdaSquared w d| * |s.rem d| ≤
        ∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then (z : ℝ) ^ 2 else 0 := by
    intro d hd
    have hd_dvd : d ∣ s.prodPrimes := 𝒩                       hd
    have hrem_d : |s.rem d| ≤ (d : ℝ) := hrem d hd_dvd
    have hlam_abs :
        |BoundingSieve.lambdaSquared w d| ≤
          ∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then (1 : ℝ) else 0 := by
      unfold BoundingSieve.lambdaSquared
      calc |∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, if d = d1.lcm d2 then w d1 * w d2 else 0|
          ≤ ∑ d1 ∈ d.divisors, |∑ d2 ∈ d.divisors, if d = d1.lcm d2 then w d1 * w d2 else 0| :=
            𝓨                         _ _
        _ ≤ ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, |if d = d1.lcm d2 then w d1 * w d2 else 0| :=
            𝒰                 fun d1 _ => 𝓨                         _ _
        _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then (1 : ℝ) else 0 := by
            have hsub1 : ∀ d1 ∈ d.divisors,
                ∑ d2 ∈ d.divisors, |if d = d1.lcm d2 then w d1 * w d2 else 0| ≤
                  if d1 ∈ D then ∑ d2 ∈ D, if d = d1.lcm d2 then (1 : ℝ) else 0 else 0 := by
              intro d1 _
              by_cases h1 : d1 ∈ D
              · rw [if_pos h1]
                have hsub2 : ∀ d2 ∈ d.divisors,
                    |if d = d1.lcm d2 then w d1 * w d2 else 0| ≤
                      if d2 ∈ D then if d = d1.lcm d2 then (1 : ℝ) else 0 else 0 := by
                  intro d2 _
                  by_cases h2 : d2 ∈ D
                  · rw [if_pos h2]
                    split_ifs
                    · rw [abs_mul]
                      exact mul_le_one₀ (hw d1) (abs_nonneg _) (hw d2)
                    · simp
                  · rw [if_neg h2]
                    split_ifs
                    · have hw2 : w d2 = 0 := by unfold w selbergWeights; rw [if_neg h2]
                      simp [hw2]
                    · simp
                calc ∑ d2 ∈ d.divisors, |if d = d1.lcm d2 then w d1 * w d2 else 0|
                    ≤ ∑ d2 ∈ d.divisors, if d2 ∈ D then if d = d1.lcm d2 then (1 : ℝ) else 0 else 0 :=
                      𝒰                 hsub2
                  _ = ∑ d2 ∈ d.divisors.filter (fun x => x ∈ D), if d = d1.lcm d2 then (1 : ℝ) else 0 := by
                      rw [𝒸                ]
                  _ ≤ ∑ d2 ∈ D, if d = d1.lcm d2 then (1 : ℝ) else 0 :=
                      𝒱                                     (fun _ hx => (𝒜.mp                 hx).2)
                        fun _ _ _ => by split_ifs <;> norm_num
              · rw [if_neg h1]
                refine 𝕝                 fun d2 _ => ?_
                split_ifs
                · have hw1 : w d1 = 0 := by unfold w selbergWeights; rw [if_neg h1]
                  simp [hw1]
                · simp
            calc ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, |if d = d1.lcm d2 then w d1 * w d2 else 0|
                ≤ ∑ d1 ∈ d.divisors, if d1 ∈ D then ∑ d2 ∈ D, if d = d1.lcm d2 then (1 : ℝ) else 0 else 0 :=
                  𝒰                 hsub1
              _ = ∑ d1 ∈ d.divisors.filter (fun x => x ∈ D), ∑ d2 ∈ D, if d = d1.lcm d2 then (1 : ℝ) else 0 := by
                  rw [𝒸                ]
              _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then (1 : ℝ) else 0 :=
                  𝒱                                     (fun _ hx => (𝒜.mp                 hx).2)
                    fun _ _ _ => 𝓑                 fun _ _ => by split_ifs <;> norm_num
    calc |BoundingSieve.lambdaSquared w d| * |s.rem d|
        ≤ (∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then (1 : ℝ) else 0) * |s.rem d| :=
          mul_le_mul_of_nonneg_right hlam_abs (abs_nonneg _)
      _ = ∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then |s.rem d| else 0 := by
          rw [𝓴             ]
          refine 𝒯                rfl fun d1 _ => ?_
          rw [𝓴             ]
          refine 𝒯                rfl fun d2 _ => by split_ifs <;> ring
      _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then (z : ℝ) ^ 2 else 0 := by
          refine 𝒰                 fun d1 hd1 => 𝒰                 fun d2 hd2 => ?_
          split_ifs with heq
          · have hd1_le : d1 ≤ z := (𝒜.mp                 hd1).2
            have hd2_le : d2 ≤ z := (𝒜.mp                 hd2).2
            have hlcm_le : d1.lcm d2 ≤ d1 * d2 := 𝕊               (d1 * d2) (d1.gcd d2)
            have hd_le_z2 : d ≤ z ^ 2 := by
              rw [heq]
              calc d1.lcm d2 ≤ d1 * d2 := hlcm_le
                _ ≤ z * z := Nat.mul_le_mul hd1_le hd2_le
                _ = z ^ 2 := by ring
            have hd_R : (d : ℝ) ≤ (z : ℝ) ^ 2 := by exact_mod_cast hd_le_z2
            exact hrem_d.trans hd_R
          · exact le_rfl
  unfold BoundingSieve.errSum
  calc ∑ d ∈ s.prodPrimes.divisors, |BoundingSieve.lambdaSquared w d| * |s.rem d|
      ≤ ∑ d ∈ s.prodPrimes.divisors, ∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then (z : ℝ) ^ 2 else 0 :=
        𝒰                 hterm_le
    _ = ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ d ∈ s.prodPrimes.divisors, if d = d1.lcm d2 then (z : ℝ) ^ 2 else 0 := by
        rw [𝓯              ]
        refine 𝒯                rfl fun d1 _ => 𝓯              
    _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, (z : ℝ) ^ 2 := by
        refine 𝒰                 fun d1 _ => 𝒰                 fun d2 _ => ?_
        by_cases hmem : d1.lcm d2 ∈ s.prodPrimes.divisors
        · rw [𝓗                 , if_pos hmem]
        · rw [𝓗                 , if_neg hmem]; positivity
    _ = (D.card : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        simp only [𝓓               , nsmul_eq_mul]; ring
    _ ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        have hcard : D.card ≤ z := by
          calc D.card ≤ (𝒢          1 z).card := by
                refine 𝓁                   fun d hd => ?_
                have hd_mem := 𝒜.mp                 hd
                have hd_pos : 0 < d :=
                  𝒷                  (ne_zero_of_dvd_ne_zero BoundingSieve.prodPrimes_ne_zero
                    (𝒲.mp                hd_mem.1).1)
                exact 𝒥.mpr              ⟨hd_pos, hd_mem.2⟩
            _ = z := by simp
        have hcardR : (D.card : ℝ) ≤ z := by exact_mod_cast hcard
        gcongr
    _ = (z : ℝ) ^ 4 := by ring

/-- Selberg upper bound sieve for prime `k`-tuples. -/
private lemma selberg_ktuple_bound {k X z Δ : ℕ} {h : Finset ℕ}
    (hk : 1 ≤ k) (hh : h.card = k) (hkz : k < z) (hΔ_pos : 0 < Δ)
    (hΔ_dvd : ∀ a ∈ h, ∀ b ∈ h, a < b → b - a ∣ Δ)
    (hm : 2 ≤ ⌊(z : ℝ) ^ ((1 : ℝ) / k)⌋₊) :
    (((𝒢          1 X).filter (fun n => ∀ a ∈ h, (n + a).Prime)).card : ℝ) ≤
      (z : ℝ) + (z : ℝ) ^ 4 +
        (X : ℝ) * (phiRatio (k.factorial * Δ) / 𝒦        (⌊(z : ℝ) ^ ((1 : ℝ) / k)⌋₊ : ℝ)) ^ k := by
  classical
  have hh_ne : h.Nonempty := 𝔭.mp               (by omega)
  let P_k : ℕ := ∏ p ∈ (𝔚          k z).filter 𝓮        , p
  have hPk_primes : ∀ p ∈ (𝔚          k z).filter 𝓮        , p.Prime :=
    fun p hp => (𝒜.mp                 hp).2
  have hPk_sf : Squarefree P_k := squarefree_prod_primes _ hPk_primes
  have hPk_pos : 0 < P_k := 𝒷                  hPk_sf.ne_zero
  have hp_dvd_Pk_iff : ∀ {p : ℕ}, p.Prime → (p ∣ P_k ↔ k < p ∧ p ≤ z) := by
    intro p hp
    rw [prime_dvd_prod_primes_iff hPk_primes hp, 𝒜                , 𝔱             ]
    exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, hp⟩⟩
  let nu : ArithmeticFunction ℝ := 𝔳                                   (fun p => ((badRes h p).card : ℝ) / p)
  have hnu_mult : nu.IsMultiplicative := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  have hnu_pos : ∀ p : ℕ, p.Prime → p ∣ P_k → 0 < nu p := by
    intro p hp _
    dsimp [nu]
    rw [𝓉                                         hp.ne_zero, hp.primeFactors, 𝓠                    ]
    have hc : 1 ≤ (badRes h p).card := card_badRes_prime_ge_one hh_ne hp
    have hc_pos : (0 : ℝ) < (badRes h p).card := by exact_mod_cast hc
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    exact div_pos hc_pos hp_pos
  have hnu_lt_one : ∀ p : ℕ, p.Prime → p ∣ P_k → nu p < 1 := by
    intro p hp hp_dvd
    dsimp [nu]
    rw [𝓉                                         hp.ne_zero, hp.primeFactors, 𝓠                    ]
    have hkp : k < p := ((hp_dvd_Pk_iff hp).mp hp_dvd).1
    have hle : (badRes h p).card ≤ k := hh ▸ card_badRes_prime_le hp
    have hlt_R : ((badRes h p).card : ℝ) < p := by exact_mod_cast (lt_of_le_of_lt hle hkp)
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    exact (div_lt_one hp_pos).mpr hlt_R
  let s : BoundingSieve :=
    { support := (𝒢          1 X).image (tupleProd h)
      prodPrimes := P_k
      prodPrimes_squarefree := hPk_sf
      weights := fun _ => 1
      weights_nonneg := fun _ => zero_le_one
      totalMass := (X : ℝ)
      nu := nu
      nu_mult := hnu_mult
      nu_pos_of_prime := hnu_pos
      nu_lt_one_of_prime := hnu_lt_one }
  have hnu_eq : ∀ {d : ℕ}, d ∣ P_k → s.nu d = ((badRes h d).card : ℝ) / d := by
    intro d hd
    have hd_sf : Squarefree d := hPk_sf.squarefree_of_dvd hd
    have hd0 : d ≠ 0 := hd_sf.ne_zero
    dsimp [s, nu]
    rw [𝓉                                         hd0, card_badRes_squarefree hd_sf, 𝕍            ,
      𝕨                      ]
    congr 1
    rw [← 𝕍            , 𝒶                                   hd_sf]
  have hmult_eq : ∀ {d : ℕ}, d ∣ P_k →
      s.multSum d = ∑ r ∈ badRes h d, (((𝒢          1 X).filter (fun n => n % d = r)).card : ℝ) := by
    intro d hd
    have hd_pos : 0 < d := 𝒷                  (hPk_sf.squarefree_of_dvd hd).ne_zero
    dsimp [s, BoundingSieve.multSum]
    rw [𝓢                (fun a _ b _ hab => (tupleProd_strictMono hh_ne).injective hab),
      ← 𝒸                ]
    simp only [𝓓               , nsmul_eq_mul, mul_one]
    have hpart : ((𝒢          1 X).filter (fun n => d ∣ tupleProd h n)) =
        (badRes h d).biUnion (fun r => (𝒢          1 X).filter (fun n => n % d = r)) := by
      ext n
      simp only [𝒜                , 𝔞                 ]
      constructor
      · intro ⟨hn, hdvd⟩
        exact ⟨n % d, (dvd_tupleProd_iff_mem_badRes hd_pos).mp hdvd, hn, rfl⟩
      · rintro ⟨r, hr, hn, rfl⟩
        exact ⟨hn, (dvd_tupleProd_iff_mem_badRes hd_pos).mpr hr⟩
    rw [hpart, 𝕷                  ]
    · push_cast; rfl
    · intro r₁ _ r₂ _ hne
      dsimp [Function.onFun]
      rw [𝕯                   ]
      intro n hn₁ hn₂
      have hm1 := (𝒜.mp                 hn₁).2
      have hm2 := (𝒜.mp                 hn₂).2
      exact hne (hm1.symm.trans hm2)
  have hrem_le : ∀ d, d ∣ s.prodPrimes → |s.rem d| ≤ (d : ℝ) := by
    intro d hd
    have hd_Pk : d ∣ P_k := hd
    have hd_pos : 0 < d := 𝒷                  (hPk_sf.squarefree_of_dvd hd_Pk).ne_zero
    unfold BoundingSieve.rem
    rw [hmult_eq hd_Pk, hnu_eq hd_Pk]
    dsimp [s]
    have hcard_mul : ((badRes h d).card : ℝ) / d * (X : ℝ) = ∑ _r ∈ badRes h d, (X : ℝ) / d := by
      simp only [𝓓               , nsmul_eq_mul]
      ring
    rw [hcard_mul, ← 𝕙                     ]
    calc |∑ r ∈ badRes h d, ((((𝒢          1 X).filter (fun n => n % d = r)).card : ℝ) - (X : ℝ) / d)|
        ≤ ∑ r ∈ badRes h d, |(((𝒢          1 X).filter (fun n => n % d = r)).card : ℝ) - (X : ℝ) / d| :=
          𝓨                         _ _
      _ ≤ ∑ _r ∈ badRes h d, (1 : ℝ) := by
          refine 𝒰                 fun r hr => ?_
          have hr_lt : r < d := 𝒬.mp                (𝒜.mp                 hr).1
          exact abs_card_Icc_mod_sub_div_le_one X d r hd_pos hr_lt
      _ = ((badRes h d).card : ℝ) := by simp
      _ ≤ (d : ℝ) := by
          exact_mod_cast (𝓁                   (𝔖                    _ (𝒵            d))).trans_eq
            (𝕱                 d)
  have hsifted_ge :
      (((𝒢          1 X).filter (fun n => ∀ a ∈ h, (n + a).Prime)).card : ℝ) ≤
        (z : ℝ) + s.siftedSum := by
    let F := (𝒢          1 X).filter (fun n => ∀ a ∈ h, (n + a).Prime)
    let F₁ := F.filter (fun n => n ≤ z)
    let F₂ := F.filter (fun n => z < n)
    have hF_card : F.card ≤ F₁.card + F₂.card := by
      have hsub : F ⊆ F₁ ∪ F₂ := by
        intro n hn
        by_cases hnz : n ≤ z
        · exact 𝕬                     _ (𝒜.mpr                 ⟨hn, hnz⟩)
        · exact 𝕫                      _ (𝒜.mpr                 ⟨hn, by omega⟩)
      exact (𝓁                   hsub).trans (𝓵                    _ _)
    have hF1_le : F₁.card ≤ z := by
      calc F₁.card ≤ (𝒢          1 z).card := by
            refine 𝓁                   fun n hn => ?_
            have hn1 := 𝒜.mp                 hn
            have hn2 := 𝒥.mp              (𝒜.mp                 hn1.1).1
            exact 𝒥.mpr              ⟨hn2.1, hn1.2⟩
        _ = z := by simp
    have hF2_le : (F₂.card : ℝ) ≤ s.siftedSum := by
      dsimp [s, BoundingSieve.siftedSum]
      rw [← 𝒸                ]
      simp only [𝓓               , nsmul_eq_mul, mul_one]
      norm_cast
      refine 𝒻                            (tupleProd h) ?_ ?_
      · intro n hn
        rw [𝒿             , 𝒜                ] at hn ⊢
        have hnF := 𝒜.mp                 hn.1
        refine ⟨𝓫                       _ hnF.1, ?_⟩
        rw [Nat.coprime_comm, 𝔅                         ]
        by_contra hgcd
        set p := (Nat.gcd (tupleProd h n) P_k).minFac
        have hp_prime : p.Prime := 𝔁                hgcd
        have hp_dvd_tp : p ∣ tupleProd h n := (𝓩              _).trans (𝕂                _ _)
        have hp_dvd_Pk : p ∣ P_k := (𝓩              _).trans (𝔯                 _ _)
        have hp_le_z : p ≤ z := ((hp_dvd_Pk_iff hp_prime).mp hp_dvd_Pk).2
        unfold tupleProd at hp_dvd_tp
        rw [Prime.dvd_finsetProd_iff hp_prime.prime] at hp_dvd_tp
        rcases hp_dvd_tp with ⟨a, ha, hpa⟩
        have hna_prime : (n + a).Prime := hnF.2 a ha
        rcases hna_prime.eq_one_or_self_of_dvd p hpa with h1 | h2
        · exact hp_prime.ne_one h1
        · have : z < n + a := by omega
          omega
      · intro a _ b _ hab
        exact (tupleProd_strictMono hh_ne).injective hab
    have hF_R : (F.card : ℝ) ≤ (F₁.card : ℝ) + (F₂.card : ℝ) := by exact_mod_cast hF_card
    have hF1_R : (F₁.card : ℝ) ≤ z := by exact_mod_cast hF1_le
    linarith
  have hz1 : 1 ≤ z := by omega
  let D_z := selbergD s z
  let g := s.selbergTerms
  let S : ℝ := selbergS s z
  let w := selbergWeights s z
  have hupper : BoundingSieve.IsUpperMoebius (BoundingSieve.lambdaSquared w) :=
    BoundingSieve.upperMoebius_lambdaSquared w (selbergWeights_one s z hz1)
  have hmain_eq : s.mainSum (BoundingSieve.lambdaSquared w) = S⁻¹ :=
    selberg_mainSum_eq s z hz1
  have herr_le : s.errSum (BoundingSieve.lambdaSquared w) ≤ (z : ℝ) ^ 4 :=
    selberg_errSum_le s z hz1 hrem_le
  have hg_pos : ∀ l ∈ D_z, 0 < g l :=
    fun l hl => BoundingSieve.selbergTerms_pos (𝒩                       (𝒜.mp                 hl).1)
  have hS_pos : 0 < S := by linarith [selbergS_ge_one s z hz1]
  let m := ⌊(z : ℝ) ^ ((1 : ℝ) / k)⌋₊
  have hm_ge1 : 1 ≤ m := by omega
  have hmk_le_z : (m : ℝ) ^ k ≤ z := rpow_div_nat_pow_le (𝓐               z) hk
  have hmk_le_z_nat : m ^ k ≤ z := by exact_mod_cast hmk_le_z
  have hm_le_z_nat : m ≤ z := (𝕆               (by omega : k ≠ 0) m).trans hmk_le_z_nat
  let B := k.factorial * Δ
  have hB_pos : 0 < B := Nat.mul_pos (Nat.factorial_pos k) hΔ_pos
  let A := (𝒢          1 m).filter (fun n => n.Coprime B)
  have hlog_le : 𝒦        m ≤ (∑ u ∈ A, (u : ℝ)⁻¹) * phiRatio B :=
    (log_le_harmonic m hm_ge1).trans (sum_inv_smooth_le_phiRatio hB_pos)
  have hpow_A : (𝒦        m / phiRatio B) ^ k ≤ (∑ u ∈ A, (u : ℝ)⁻¹) ^ k := by
    have hdiv : 𝒦        m / phiRatio B ≤ ∑ u ∈ A, (u : ℝ)⁻¹ :=
      (div_le_iff₀ (phiRatio_pos B)).mpr hlog_le
    have hlog_nonneg : 0 ≤ 𝒦        m := 𝖂               (by exact_mod_cast hm_ge1)
    have hdiv_nonneg : 0 ≤ 𝒦        m / phiRatio B := div_nonneg hlog_nonneg (phiRatio_pos B).le
    exact pow_le_pow_left₀ hdiv_nonneg hdiv k
  have hsum_A_pow :
      (∑ u ∈ A, (u : ℝ)⁻¹) ^ k ≤ S := by
    rw [𝔬              ]
    have hprod_eq : ∀ t : Fin k → ℕ, (∏ i : Fin k, (t i : ℝ)⁻¹) = (∏ i : Fin k, (t i : ℝ))⁻¹ :=
      fun t => 𝓌                       (s := 𝕗          ) (f := fun i : Fin k => (t i : ℝ))
    simp_rw [hprod_eq]
    let rad : (Fin k → ℕ) → ℕ := fun t => ∏ p ∈ (∏ i : Fin k, t i).primeFactors, p
    let L_set := (𝒪                (fun _ : Fin k => A)).image rad
    have hpart :
        ∑ t ∈ 𝒪                (fun _ : Fin k => A), (∏ i : Fin k, (t i : ℝ))⁻¹ =
          ∑ l ∈ L_set, ∑ t ∈ (𝒪                (fun _ : Fin k => A)).filter (fun t => rad t = l),
            (∏ i : Fin k, (t i : ℝ))⁻¹ :=
      (𝕞                               (fun t ht => 𝓫                       rad ht) _).symm
    rw [hpart]
    have hL_sub : L_set ⊆ D_z := by
      intro l hl
      rw [𝓅               ] at hl
      rcases hl with ⟨t, ht, rfl⟩
      have ht_mem := 𝒳.mp                    ht
      have hprod_pos : 0 < ∏ i : Fin k, t i :=
        𝓰               fun i _ => (𝒥.mp              (𝒜.mp                 (ht_mem i)).1).1
      have hprod_le_z : ∏ i : Fin k, t i ≤ z := by
        calc ∏ i : Fin k, t i ≤ ∏ _i : Fin k, m :=
              𝔓                    fun i _ => (𝒥.mp              (𝒜.mp                 (ht_mem i)).1).2
          _ = m ^ k := by simp
          _ ≤ z := hmk_le_z_nat
      have hrad_dvd_prod : rad t ∣ ∏ i : Fin k, t i :=
        𝔍                         (∏ i : Fin k, t i)
      have hrad_le_z : rad t ≤ z := (𝓒             hprod_pos hrad_dvd_prod).trans hprod_le_z
      have hrad_sub : (∏ i : Fin k, t i).primeFactors ⊆ (𝔚          k z).filter 𝓮         := by
        intro p hp
        have hp_prime := 𝒞                             hp
        have hp_dvd_prod : p ∣ ∏ i : Fin k, t i := 𝒴                           hp
        rw [Prime.dvd_finsetProd_iff hp_prime.prime] at hp_dvd_prod
        rcases hp_dvd_prod with ⟨i, _, hpi⟩
        have hti_mem := 𝒜.mp                 (ht_mem i)
        have hti_cop : (t i).Coprime B := hti_mem.2
        have hnot_dvd_B : ¬ p ∣ B := by
          intro hpB
          have : p ∣ Nat.gcd (t i) B := 𝕐           hpi hpB
          rw [hti_cop.gcd_eq_one] at this
          exact hp_prime.ne_one (𝕏.mp           this)
        have hkp : k < p := by
          by_contra hle
          have hp_le_k : p ≤ k := by omega
          have hdvd_fac : p ∣ k.factorial := 𝔰                 hp_prime.pos hp_le_k
          exact hnot_dvd_B (hdvd_fac.trans (dvd_mul_right _ _))
        have hp_le_z : p ≤ z :=
          ((𝓒             (𝒥.mp              hti_mem.1).1 hpi).trans
            (𝒥.mp              hti_mem.1).2).trans hm_le_z_nat
        exact 𝒜.mpr                 ⟨𝔱.mpr              ⟨hkp, hp_le_z⟩, hp_prime⟩
      have hrad_dvd_Pk : rad t ∣ P_k := by
        dsimp [rad, P_k]
        rw [← 𝓺                 hrad_sub]
        exact dvd_mul_left _ _
      exact 𝒜.mpr                 ⟨𝒲.mpr                ⟨hrad_dvd_Pk, hPk_pos.ne'⟩, hrad_le_z⟩
    have hl_bound : ∀ l ∈ L_set,
        ∑ t ∈ (𝒪                (fun _ : Fin k => A)).filter (fun t => rad t = l),
          (∏ i : Fin k, (t i : ℝ))⁻¹ ≤ g l := by
      intro l hl
      rw [𝓅               ] at hl
      rcases hl with ⟨t, ht, rfl⟩
      have ht_mem := 𝒳.mp                    ht
      have hrad_primes : ∀ p ∈ (∏ i : Fin k, t i).primeFactors, p.Prime :=
        fun p hp => 𝒞                             hp
      have hrad_sf : Squarefree (rad t) := squarefree_prod_primes _ hrad_primes
      have hrad_pf : (rad t).primeFactors = (∏ i : Fin k, t i).primeFactors := by
        ext p
        rw [𝓔                   ]
        constructor
        · rintro ⟨hp, hp_dvd, _⟩
          exact (prime_dvd_prod_primes_iff hrad_primes hp).mp hp_dvd
        · intro hp
          have hp_prime := 𝒞                             hp
          exact ⟨hp_prime, (prime_dvd_prod_primes_iff hrad_primes hp_prime).mpr hp, hrad_sf.ne_zero⟩
      have hrad_prop : ∀ p ∈ (rad t).primeFactors, k < p ∧ ¬ p ∣ Δ := by
        intro p hp
        rw [hrad_pf] at hp
        have hp_prime := 𝒞                             hp
        have hp_dvd_prod : p ∣ ∏ i : Fin k, t i := 𝒴                           hp
        rw [Prime.dvd_finsetProd_iff hp_prime.prime] at hp_dvd_prod
        rcases hp_dvd_prod with ⟨i, _, hpi⟩
        have hti_cop : (t i).Coprime B := (𝒜.mp                 (ht_mem i)).2
        have hnot_dvd_B : ¬ p ∣ B := by
          intro hpB
          have : p ∣ Nat.gcd (t i) B := 𝕐           hpi hpB
          rw [hti_cop.gcd_eq_one] at this
          exact hp_prime.ne_one (𝕏.mp           this)
        have hkp : k < p := by
          by_contra hle
          exact hnot_dvd_B ((𝔰                 hp_prime.pos (by omega)).trans (dvd_mul_right _ _))
        exact ⟨hkp, fun hpΔ => hnot_dvd_B (hpΔ.trans (dvd_mul_left _ _))⟩
      have hkl : ∀ p ∈ (rad t).primeFactors, k < p := fun p hp => (hrad_prop p hp).1
      have hA_sub : A ⊆ 𝒢          1 m := 𝔖                    _ _
      have h1 := sum_ktuple_rad_eq_le hrad_sf hkl hA_sub
      have hg_eq : g (rad t) = ∏ p ∈ (rad t).primeFactors, ((k : ℝ) / ((p : ℝ) - k)) := by
        have hmult := BoundingSieve.selbergTerms_isMultiplicative (s := s)
        dsimp [g]
        conv_lhs =>
          rw [← 𝒶                                   hrad_sf,
            hmult.map_prod_of_subset_primeFactors (rad t) (rad t).primeFactors subset_rfl]
        refine 𝓇                 rfl fun p hp => ?_
        have hp_prime := 𝒞                             hp
        have hkp : k < p := (hrad_prop p hp).1
        have hpΔ : ¬ p ∣ Δ := (hrad_prop p hp).2
        have hp_dvd_Pk : p ∣ P_k :=
          (𝒴                           hp).trans
            (𝒩                       (𝒜.mp                 (hL_sub (𝓫                       rad ht))).1)
        have hg_p := BoundingSieve.selbergTerms_apply (s := s) p
        have hnu_p : s.nu p = (k : ℝ) / p := by
          rw [hnu_eq hp_dvd_Pk, card_badRes_prime_eq hp_prime hΔ_dvd hpΔ, hh]
        rw [hg_p, hp_prime.primeFactors, 𝓠                    , hnu_p]
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
        have hpk_pos : (0 : ℝ) < (p : ℝ) - k := by
          have : (k : ℝ) < p := by exact_mod_cast hkp
          linarith
        field_simp [hp_pos.ne', hpk_pos.ne']
      exact h1.trans_eq hg_eq.symm
    calc ∑ l ∈ L_set, ∑ t ∈ (𝒪                (fun _ : Fin k => A)).filter (fun t => rad t = l),
            (∏ i : Fin k, (t i : ℝ))⁻¹
        ≤ ∑ l ∈ L_set, g l := 𝒰                 hl_bound
      _ ≤ ∑ l ∈ D_z, g l := 𝒱                                     hL_sub fun l hl _ => (hg_pos l hl).le
  have hS_lower : (𝒦        m / phiRatio B) ^ k ≤ S := hpow_A.trans hsum_A_pow
  have hlogm_pos : 0 < 𝒦        m := by
    apply 𝓾           
    exact_mod_cast (by omega : 1 < m)
  have hratio_pos : 0 < (𝒦        m / phiRatio B) ^ k :=
    pow_pos (div_pos hlogm_pos (phiRatio_pos B)) k
  have hS_inv_le : S⁻¹ ≤ (phiRatio B / 𝒦        m) ^ k := by
    calc S⁻¹ ≤ ((𝒦        m / phiRatio B) ^ k)⁻¹ := inv_anti₀ hratio_pos hS_lower
      _ = ((𝒦        m / phiRatio B)⁻¹) ^ k := (inv_pow _ k).symm
      _ = (phiRatio B / 𝒦        m) ^ k := by rw [inv_div]
  have hsifted_ub := s.siftedSum_le_mainSum_errSum_of_upperMoebius (BoundingSieve.lambdaSquared w) hupper
  rw [hmain_eq] at hsifted_ub
  have hX_nonneg : (0 : ℝ) ≤ X := 𝓐               X
  calc (((𝒢          1 X).filter (fun n => ∀ a ∈ h, (n + a).Prime)).card : ℝ)
      ≤ (z : ℝ) + s.siftedSum := hsifted_ge
    _ ≤ (z : ℝ) + ((X : ℝ) * S⁻¹ + s.errSum (BoundingSieve.lambdaSquared w)) := by
        dsimp [s] at hsifted_ub ⊢; linarith
    _ ≤ (z : ℝ) + ((X : ℝ) * (phiRatio B / 𝒦        m) ^ k + (z : ℝ) ^ 4) := by
        gcongr
    _ = (z : ℝ) + (z : ℝ) ^ 4 + (X : ℝ) * (phiRatio B / 𝒦        m) ^ k := by ring

private lemma one_add_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ m : ℕ, (1 + x) ^ m ≤ 1 + ((2 : ℝ) ^ m - 1) * x
  | 0 => by norm_num
  | m + 1 => by
    have ih := one_add_pow_le hx0 hx1 m
    have h1x : 0 ≤ 1 + x := by linarith
    have hmul : (1 + x) ^ (m + 1) ≤ (1 + ((2 : ℝ) ^ m - 1) * x) * (1 + x) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih h1x
    have hm1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hx2 : x ^ 2 ≤ x := by nlinarith
    have hpoly : (1 + ((2 : ℝ) ^ m - 1) * x) * (1 + x) ≤ 1 + ((2 : ℝ) ^ (m + 1) - 1) * x := by
      have h1 : ((2 : ℝ) ^ m - 1) * x ^ 2 ≤ ((2 : ℝ) ^ m - 1) * x :=
        mul_le_mul_of_nonneg_left hx2 (by linarith)
      rw [pow_succ]
      nlinarith
    exact hmul.trans hpoly

private lemma sum_inv_sq_Icc_two_le_sub :
    ∀ A : ℕ, ∑ n ∈ 𝒢          2 A, ((n : ℝ) ^ 2)⁻¹ ≤ if A ≤ 1 then 0 else 1 - (A : ℝ)⁻¹
  | 0 => by simp
  | 1 => by simp
  | 2 => by
    simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte, 𝕸              , 𝕚                   ]
    norm_num
  | A + 3 => by
    have ih := sum_inv_sq_Icc_two_le_sub (A + 2)
    have hnot1 : ¬ (A + 2 ≤ 1) := by omega
    have hnot2 : ¬ (A + 3 ≤ 1) := by omega
    rw [if_neg hnot1] at ih
    rw [if_neg hnot2, 𝔇                       (by omega)]
    have hA2 : (2 : ℝ) ≤ ((A + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ A + 2)
    have hA3 : ((A + 3 : ℕ) : ℝ) = ((A + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hstep : (((A + 3 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (((A + 2 : ℕ) : ℝ))⁻¹ - (((A + 3 : ℕ) : ℝ))⁻¹ := by
      rw [hA3]
      have hp1 : (0 : ℝ) < ((A + 2 : ℕ) : ℝ) := by linarith
      have hp2 : (0 : ℝ) < ((A + 2 : ℕ) : ℝ) + 1 := by linarith
      rw [inv_sub_inv hp1.ne' hp2.ne', inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

private lemma sum_inv_sq_Icc_two_le_one (A : ℕ) :
    ∑ n ∈ 𝒢          2 A, ((n : ℝ) ^ 2)⁻¹ ≤ 1 := by
  refine (sum_inv_sq_Icc_two_le_sub A).trans ?_
  split_ifs with h
  · norm_num
  · have hA : (0 : ℝ) ≤ (A : ℝ)⁻¹ := by positivity
    linarith

private lemma sum_phiRatio_pow_le (m A : ℕ) :
    ∑ n ∈ 𝒢          1 A, (phiRatio n) ^ m ≤ 𝓬        ((2 : ℝ) ^ (m + 1)) * (A : ℝ) := by
  classical
  let K : ℝ := (2 : ℝ) ^ (m + 1)
  have hK_pos : 0 < K := by positivity
  have hprime_pow : ∀ p : ℕ, p.Prime →
      ((1 - (p : ℝ)⁻¹)⁻¹) ^ m ≤ 1 + K / (p : ℝ) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp_pos : (0 : ℝ) < p := by linarith
    have h1p : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 1 + 2 / (p : ℝ) := by
      have hsub_pos : 0 < 1 - (p : ℝ)⁻¹ := by
        have : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; gcongr
        linarith
      rw [inv_eq_one_div, div_le_iff₀ hsub_pos]
      have hmul : (1 + 2 / (p : ℝ)) * (1 - (p : ℝ)⁻¹) = 1 + ((p : ℝ) - 2) / (p : ℝ) ^ 2 := by
        field_simp [hp_pos.ne']
        ring
      rw [hmul]
      have : 0 ≤ ((p : ℝ) - 2) / (p : ℝ) ^ 2 := div_nonneg (by linarith) (by positivity)
      linarith
    have hinv_nonneg : 0 ≤ (1 - (p : ℝ)⁻¹)⁻¹ := zero_le_one.trans (one_le_inv_one_sub_inv hp)
    have h2p0 : 0 ≤ 2 / (p : ℝ) := by positivity
    have h2p1 : 2 / (p : ℝ) ≤ 1 := by rw [div_le_one hp_pos]; exact hp2
    have hpow := (pow_le_pow_left₀ hinv_nonneg h1p m).trans (one_add_pow_le h2p0 h2p1 m)
    have hrhs : 1 + ((2 : ℝ) ^ m - 1) * (2 / (p : ℝ)) ≤ 1 + K / (p : ℝ) := by
      have : ((2 : ℝ) ^ m - 1) * (2 / (p : ℝ)) ≤ K / (p : ℝ) := by
        dsimp [K]
        rw [pow_succ]
        have : ((2 : ℝ) ^ m - 1) * 2 ≤ (2 : ℝ) ^ m * 2 := by linarith
        rw [mul_div_assoc']
        gcongr
      linarith
    exact hpow.trans hrhs
  let D_sf := (𝒢          1 A).filter Squarefree
  have hterm_n : ∀ n ∈ 𝒢          1 A,
      (phiRatio n) ^ m ≤
        ∑ d ∈ D_sf, if d ∣ n then ∏ p ∈ d.primeFactors, (K / (p : ℝ)) else 0 := by
    intro n hn
    have hn_icc := 𝒥.mp              hn
    have hn_pos : 0 < n := hn_icc.1
    have hphi_le : (phiRatio n) ^ m ≤ ∏ p ∈ n.primeFactors, (1 + K / (p : ℝ)) := by
      unfold phiRatio
      rw [← 𝕦              ]
      refine 𝓣                   (fun p hp => by
        have := (one_le_inv_one_sub_inv (𝒞                             hp))
        positivity) fun p hp => hprime_pow p (𝒞                             hp)
    rw [𝔙                  ] at hphi_le
    have hpow_eq :
        ∑ s ∈ n.primeFactors.powerset, ∏ p ∈ s, (K / (p : ℝ)) =
          ∑ d ∈ D_sf, if d ∣ n then ∏ p ∈ d.primeFactors, (K / (p : ℝ)) else 0 := by
      rw [← 𝒸                ]
      refine 𝔂              (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_
      · intro s hs
        have hs_sub := 𝓋.mp                   hs
        have hs_primes : ∀ p ∈ s, p.Prime := fun p hp => 𝒞                             (hs_sub hp)
        have hd_sf : Squarefree (∏ p ∈ s, p) := squarefree_prod_primes s hs_primes
        have hd_dvd : (∏ p ∈ s, p) ∣ n := by
          have h1 : (∏ p ∈ s, p) ∣ ∏ p ∈ n.primeFactors, p := by
            rw [← 𝓺                 hs_sub]; exact dvd_mul_left _ _
          exact h1.trans (𝔍                         n)
        have hd_pos : 0 < ∏ p ∈ s, p := 𝒷                  hd_sf.ne_zero
        have hd_le : ∏ p ∈ s, p ≤ A := (𝓒             hn_pos hd_dvd).trans hn_icc.2
        exact 𝒜.mpr                 ⟨𝒜.mpr                 ⟨𝒥.mpr              ⟨hd_pos, hd_le⟩, hd_sf⟩, hd_dvd⟩
      · intro s₁ hs₁ s₂ hs₂ heq
        have hs1_primes : ∀ p ∈ s₁, p.Prime :=
          fun p hp => 𝒞                             (𝓋.mp                   hs₁ hp)
        have hs2_primes : ∀ p ∈ s₂, p.Prime :=
          fun p hp => 𝒞                             (𝓋.mp                   hs₂ hp)
        ext p
        by_cases hp : p.Prime
        · rw [← prime_dvd_prod_primes_iff hs1_primes hp, ← prime_dvd_prod_primes_iff hs2_primes hp, heq]
        · constructor <;> intro hmem
          · exact absurd (hs1_primes p hmem) hp
          · exact absurd (hs2_primes p hmem) hp
      · intro d hd
        have hd_mem := 𝒜.mp                 hd
        have hd_sf : Squarefree d := (𝒜.mp                 hd_mem.1).2
        have hd_dvd : d ∣ n := hd_mem.2
        have hsub : d.primeFactors ⊆ n.primeFactors := 𝔛                     hd_dvd hn_pos.ne'
        exact ⟨d.primeFactors, 𝓋.mpr                   hsub, 𝒶                                   hd_sf⟩
      · intro s hs
        have hs_primes : ∀ p ∈ s, p.Prime :=
          fun p hp => 𝒞                             (𝓋.mp                   hs hp)
        have hd_sf : Squarefree (∏ p ∈ s, p) := squarefree_prod_primes s hs_primes
        have hpf : (∏ p ∈ s, p).primeFactors = s := by
          ext p
          rw [𝓔                   ]
          constructor
          · rintro ⟨hp, hp_dvd, _⟩
            exact (prime_dvd_prod_primes_iff hs_primes hp).mp hp_dvd
          · intro hp_mem
            have hp_prime := hs_primes p hp_mem
            exact ⟨hp_prime, (prime_dvd_prod_primes_iff hs_primes hp_prime).mpr hp_mem, hd_sf.ne_zero⟩
        rw [hpf]
    exact hphi_le.trans_eq hpow_eq
  have hsum_swap :
      ∑ n ∈ 𝒢          1 A, (phiRatio n) ^ m ≤
        ∑ d ∈ D_sf,
          (((𝒢          1 A).filter (fun n => d ∣ n)).card : ℝ) * ∏ p ∈ d.primeFactors, (K / (p : ℝ)) := by
    calc ∑ n ∈ 𝒢          1 A, (phiRatio n) ^ m
        ≤ ∑ n ∈ 𝒢          1 A, ∑ d ∈ D_sf, if d ∣ n then ∏ p ∈ d.primeFactors, (K / (p : ℝ)) else 0 :=
          𝒰                 hterm_n
      _ = ∑ d ∈ D_sf, ∑ n ∈ 𝒢          1 A, if d ∣ n then ∏ p ∈ d.primeFactors, (K / (p : ℝ)) else 0 :=
          𝓯              
      _ = ∑ d ∈ D_sf, (((𝒢          1 A).filter (fun n => d ∣ n)).card : ℝ) *
            ∏ p ∈ d.primeFactors, (K / (p : ℝ)) := by
          refine 𝒯                rfl fun d _ => ?_
          rw [← 𝒸                , 𝓓               , nsmul_eq_mul]
  have hterm_d : ∀ d ∈ D_sf,
      (((𝒢          1 A).filter (fun n => d ∣ n)).card : ℝ) * ∏ p ∈ d.primeFactors, (K / (p : ℝ)) ≤
        (A : ℝ) * ∏ p ∈ d.primeFactors, (K / (p : ℝ) ^ 2) := by
    intro d hd
    have hd_icc := 𝒥.mp              (𝒜.mp                 hd).1
    have hd_pos : 0 < d := hd_icc.1
    have hd_sf : Squarefree d := (𝒜.mp                 hd).2
    have hcard_le : ((𝒢          1 A).filter (fun n => d ∣ n)).card ≤ A / d := by
      calc ((𝒢          1 A).filter (fun n => d ∣ n)).card
          ≤ (𝒢          1 (A / d)).card := by
            refine 𝒻                            (fun n => n / d) ?_ ?_
            · intro n hn
              rw [𝒿             , 𝒜                , 𝒥             ] at hn
              have hq_pos : 0 < n / d := by
                rcases hn.2 with ⟨q, rfl⟩
                rw [𝓂                       q hd_pos]
                rcases 𝓪                  q with rfl | hqp
                · simp at hn
                · exact hqp
              exact 𝒿.mpr              (𝒥.mpr              ⟨hq_pos, 𝓶                    hn.1.2⟩)
            · intro n₁ hn₁ n₂ hn₂ heq
              dsimp only at heq
              have h1 := (𝒜.mp                 hn₁).2
              have h2 := (𝒜.mp                 hn₂).2
              rw [← 𝓼                  h1, ← 𝓼                  h2, heq]
        _ = A / d := by simp
    have hcard_R : (((𝒢          1 A).filter (fun n => d ∣ n)).card : ℝ) ≤ (A : ℝ) / d := by
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd_pos
      have h1 : (((𝒢          1 A).filter (fun n => d ∣ n)).card : ℝ) ≤ (A / d : ℕ) := by
        exact_mod_cast hcard_le
      have h2 : ((A / d : ℕ) : ℝ) ≤ (A : ℝ) / d := by
        rw [le_div_iff₀ hdR]; exact_mod_cast 𝔧                   A d
      exact h1.trans h2
    have hprod_nonneg : 0 ≤ ∏ p ∈ d.primeFactors, (K / (p : ℝ)) :=
      𝓦                  fun p _ => by positivity
    have hmul : (((𝒢          1 A).filter (fun n => d ∣ n)).card : ℝ) * ∏ p ∈ d.primeFactors, (K / (p : ℝ)) ≤
        ((A : ℝ) / d) * ∏ p ∈ d.primeFactors, (K / (p : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard_R hprod_nonneg
    have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      conv_lhs => rw [← 𝒶                                   hd_sf]
      push_cast
      rfl
    have heq_rhs : ((A : ℝ) / d) * ∏ p ∈ d.primeFactors, (K / (p : ℝ)) =
        (A : ℝ) * ∏ p ∈ d.primeFactors, (K / (p : ℝ) ^ 2) := by
      rw [hd_prod, div_eq_mul_inv, mul_assoc]
      congr 1
      rw [← 𝓌                      , ← 𝕧                      ]
      refine 𝓇                 rfl fun p hp => ?_
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (𝒞                             hp).pos
      field_simp [hp_pos.ne']
    exact hmul.trans_eq heq_rhs
  have hinj_pf : 𝓸         (fun d : ℕ => d.primeFactors) (D_sf : Set ℕ) := by
    intro d₁ hd1 d₂ hd2 heq
    dsimp only at heq
    have hsf1 : Squarefree d₁ := (𝒜.mp                 hd1).2
    have hsf2 : Squarefree d₂ := (𝒜.mp                 hd2).2
    rw [← 𝒶                                   hsf1, ← 𝒶                                   hsf2, heq]
  have hsub_pf : D_sf.image (fun d => d.primeFactors) ⊆ (𝓀            A).powerset := by
    intro s hs
    rw [𝓅               ] at hs
    rcases hs with ⟨d, hd, rfl⟩
    rw [𝓋                  ]
    intro p hp
    have hd_icc := 𝒥.mp              (𝒜.mp                 hd).1
    have hp_prime := 𝒞                             hp
    have hp_le : p ≤ A := (𝓒             hd_icc.1 (𝒴                           hp)).trans hd_icc.2
    exact 𝕁.mpr                ⟨hp_le, hp_prime⟩
  have hsum_pf_le :
      ∑ d ∈ D_sf, ∏ p ∈ d.primeFactors, (K / (p : ℝ) ^ 2) ≤
        ∏ p ∈ 𝓀            A, (1 + K / (p : ℝ) ^ 2) := by
    let g_pf : Finset ℕ → ℝ := fun s => ∏ p ∈ s, (K / (p : ℝ) ^ 2)
    have h1 : ∑ d ∈ D_sf, g_pf d.primeFactors = ∑ s ∈ D_sf.image (fun d => d.primeFactors), g_pf s :=
      (𝓢                (fun a ha b hb => hinj_pf ha hb)).symm
    have h2 : ∑ s ∈ D_sf.image (fun d => d.primeFactors), g_pf s ≤
        ∑ s ∈ (𝓀            A).powerset, g_pf s :=
      𝒱                                     hsub_pf fun s _ _ =>
        𝓦                  fun p _ => by positivity
    have h3 : ∑ s ∈ (𝓀            A).powerset, g_pf s = ∏ p ∈ 𝓀            A, (1 + K / (p : ℝ) ^ 2) :=
      (𝔙                   _).symm
    exact h1.trans_le (h2.trans_eq h3)
  have hexp_le : ∏ p ∈ 𝓀            A, (1 + K / (p : ℝ) ^ 2) ≤ 𝓬        K := by
    have h1 : ∏ p ∈ 𝓀            A, (1 + K / (p : ℝ) ^ 2) ≤
        𝓬        (∑ p ∈ 𝓀            A, K / (p : ℝ) ^ 2) := by
      rw [𝖇           ]
      refine 𝓣                   (fun p _ => by positivity) fun p _ => ?_
      linarith [𝖊                   (K / (p : ℝ) ^ 2)]
    have hsum_le : ∑ p ∈ 𝓀            A, K / (p : ℝ) ^ 2 ≤ K := by
      have hsub : 𝓀            A ⊆ 𝒢          2 A := by
        intro p hp
        have hmem := 𝕁.mp                hp
        exact 𝒥.mpr              ⟨hmem.2.two_le, hmem.1⟩
      calc ∑ p ∈ 𝓀            A, K / (p : ℝ) ^ 2
          = K * ∑ p ∈ 𝓀            A, ((p : ℝ) ^ 2)⁻¹ := by
            simp_rw [div_eq_mul_inv, ← 𝒾             ]
        _ ≤ K * ∑ n ∈ 𝒢          2 A, ((n : ℝ) ^ 2)⁻¹ := by
            gcongr
        _ ≤ K * 1 := by gcongr; exact sum_inv_sq_Icc_two_le_one A
        _ = K := mul_one K
    exact h1.trans (𝖉.mpr               hsum_le)
  calc ∑ n ∈ 𝒢          1 A, (phiRatio n) ^ m
      ≤ ∑ d ∈ D_sf, (((𝒢          1 A).filter (fun n => d ∣ n)).card : ℝ) *
          ∏ p ∈ d.primeFactors, (K / (p : ℝ)) := hsum_swap
    _ ≤ ∑ d ∈ D_sf, (A : ℝ) * ∏ p ∈ d.primeFactors, (K / (p : ℝ) ^ 2) := 𝒰                 hterm_d
    _ = (A : ℝ) * ∑ d ∈ D_sf, ∏ p ∈ d.primeFactors, (K / (p : ℝ) ^ 2) := (𝒾              _ _ _).symm
    _ ≤ (A : ℝ) * 𝓬        K := mul_le_mul_of_nonneg_left (hsum_pf_le.trans hexp_le) (𝓐               A)
    _ = 𝓬        K * (A : ℝ) := mul_comm _ _

private lemma eventually_log_floor_rpow_ge {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ X : ℕ in 𝓆           ,
      4 < ⌊(X : ℝ) ^ ((1 : ℝ) / 10)⌋₊ ∧
        2 ≤ ⌊(⌊(X : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) ^ ((1 : ℝ) / k)⌋₊ ∧
        (1 / (10 * ((k : ℝ) + 1))) * 𝒦        (X : ℝ) ≤
          𝒦        (⌊(⌊(X : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) ^ ((1 : ℝ) / k)⌋₊ : ℝ) := by
  have htend_z : 𝔃              (fun X : ℕ => (X : ℝ) ^ ((1 : ℝ) / 10)) 𝓆            𝓆            :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop
  have hz_big : ∀ᶠ X : ℕ in 𝓆           , (200 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10) :=
    htend_z.eventually_ge_atTop 200
  have hlog_tend : 𝔃              (fun X : ℕ => 𝒦        (X : ℝ)) 𝓆            𝓆            :=
    𝔑.comp                      tendsto_natCast_atTop_atTop
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  let C_gap : ℝ := 1 / (10 * (k : ℝ)) - 1 / (10 * ((k : ℝ) + 1))
  have hC_pos : 0 < C_gap := by
    dsimp [C_gap]
    rw [sub_pos, one_div_lt_one_div (by positivity) (by positivity)]
    linarith
  have hlog_big : ∀ᶠ X : ℕ in 𝓆           , 𝒦        4 / C_gap ≤ 𝒦        (X : ℝ) :=
    hlog_tend.eventually_ge_atTop (𝒦        4 / C_gap)
  have hzk_big : ∀ᶠ X : ℕ in 𝓆           ,
      (100 : ℝ) ≤ ((X : ℝ) ^ ((1 : ℝ) / 10) / 2) ^ ((1 : ℝ) / k) := by
    have htend_zk : 𝔃             
        (fun X : ℕ => ((X : ℝ) ^ ((1 : ℝ) / 10) / 2) ^ ((1 : ℝ) / k)) 𝓆            𝓆            :=
      (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / k)).comp
        (htend_z.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    exact htend_zk.eventually_ge_atTop 100
  filter_upwards [𝕹                          2, hz_big, hzk_big, hlog_big] with X hX2 hXz hXzk hXlog
  have hX_pos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  let z := ⌊(X : ℝ) ^ ((1 : ℝ) / 10)⌋₊
  have hz_floor : (X : ℝ) ^ ((1 : ℝ) / 10) / 2 ≤ (z : ℝ) := by
    have h1 := 𝔡                    ((X : ℝ) ^ ((1 : ℝ) / 10))
    have h2 : (X : ℝ) ^ ((1 : ℝ) / 10) - 1 ≥ (X : ℝ) ^ ((1 : ℝ) / 10) / 2 := by linarith
    exact h2.trans h1.le
  have hz_ge100 : (100 : ℝ) ≤ z := by linarith
  have hz_gt4 : 4 < z := by
    have h1 : (4 : ℝ) < z := by linarith
    exact_mod_cast h1
  have hz_pow_ge100 : (100 : ℝ) ≤ (z : ℝ) ^ ((1 : ℝ) / k) := by
    refine hXzk.trans ?_
    exact 𝕾                 (by positivity) hz_floor (by positivity)
  let m := ⌊(z : ℝ) ^ ((1 : ℝ) / k)⌋₊
  have hm_floor : (z : ℝ) ^ ((1 : ℝ) / k) / 2 ≤ (m : ℝ) := by
    have h1 := 𝔡                    ((z : ℝ) ^ ((1 : ℝ) / k))
    have h2 : (z : ℝ) ^ ((1 : ℝ) / k) - 1 ≥ (z : ℝ) ^ ((1 : ℝ) / k) / 2 := by linarith
    exact h2.trans h1.le
  have hm_ge50 : (50 : ℝ) ≤ m := by linarith
  have hm_ge2 : 2 ≤ m := by
    have h1 : (2 : ℝ) ≤ m := by linarith
    exact_mod_cast h1
  have hhalf_le : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / k) := by
    have hk1 : (1 : ℝ) / k ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) hk_pos.le
    simpa only [𝔈            ] using
      𝕽                                (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hk1
  have hm_lower : (1 / 4 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / (10 * k)) ≤ m := by
    have hpow_mul : ((X : ℝ) ^ ((1 : ℝ) / 10)) ^ ((1 : ℝ) / k) = (X : ℝ) ^ ((1 : ℝ) / (10 * k)) := by
      rw [← 𝔉             hX_pos.le]
      congr 1; ring
    have hmul_eq : (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ ((1 : ℝ) / k) * ((X : ℝ) ^ ((1 : ℝ) / 10)) ^ ((1 : ℝ) / k)) =
        ((X : ℝ) ^ ((1 : ℝ) / 10) / 2) ^ ((1 : ℝ) / k) / 2 := by
      rw [← 𝕿             (by norm_num : (0 : ℝ) ≤ 1 / 2) (𝓭                hX_pos.le _),
        mul_comm (1 / 2 : ℝ) ((X : ℝ) ^ ((1 : ℝ) / 10)), div_eq_mul_inv]
      norm_num
      ring
    calc (1 / 4 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / (10 * k))
        = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / (10 * k))) := by ring
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ ((1 : ℝ) / k) * ((X : ℝ) ^ ((1 : ℝ) / 10)) ^ ((1 : ℝ) / k)) := by
          gcongr; rw [hpow_mul]
      _ = ((X : ℝ) ^ ((1 : ℝ) / 10) / 2) ^ ((1 : ℝ) / k) / 2 := hmul_eq
      _ ≤ (z : ℝ) ^ ((1 : ℝ) / k) / 2 := by gcongr
      _ ≤ m := hm_floor
  have hlog_m : 𝒦        ((1 / 4 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / (10 * k))) ≤ 𝒦        m :=
    𝕀               (by positivity) hm_lower
  have hlog_lhs : 𝒦        ((1 / 4 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / (10 * k))) =
      (1 / (10 * (k : ℝ))) * 𝒦        (X : ℝ) - 𝒦        4 := by
    rw [𝖃            (by norm_num) (𝕻                    hX_pos _).ne',
      𝖁             hX_pos, one_div, 𝖅           ]
    ring
  have hC_mul : 𝒦        4 ≤ C_gap * 𝒦        (X : ℝ) := by
    have h1 := (div_le_iff₀ hC_pos).mp hXlog
    linarith
  have hlog_final : (1 / (10 * ((k : ℝ) + 1))) * 𝒦        (X : ℝ) ≤ 𝒦        m := by
    dsimp [C_gap] at hC_mul
    linarith
  exact ⟨hz_gt4, hm_ge2, hlog_final⟩

open Finset Filter
open scoped Classical Topology BigOperators

private def offsets (u d : ℕ) : Finset ℕ := {0, u * d, 3 * d}

private noncomputable def tripleStarts (u X d : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun p => ∀ a ∈ offsets u d, (p + a).Prime

private noncomputable def ratioStarts (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter InA303112

private noncomputable def largeStarts (X G : ℕ) : Finset ℕ :=
  (ratioStarts X).filter fun p => ∀ q : ℕ, q.Prime → p < q → p + G < q

private noncomputable def shortStarts (X G : ℕ) : Finset ℕ :=
  (Icc 1 G).biUnion fun d => tripleStarts 1 X d ∪ tripleStarts 2 X d

private theorem ratio_prime {p : ℕ} (hp : InA303112 p) : p.Prime := by
  obtain ⟨i, rfl, _⟩ := hp
  exact 𝓙                       𝓃                            i

private theorem nextPrime_le {i p : ℕ} (hp : p.Prime)
    (hlt : Nat.nth 𝓮         i < p) : Nat.nth 𝓮         (i + 1) ≤ p := by
  rw [← Nat.nth_count hp] at hlt ⊢
  have hmono := 𝓻                  𝓃                           
  exact hmono.monotone (hmono.lt_iff_lt.mp hlt)

private theorem startCover (X G : ℕ) : ratioStarts X ⊆ largeStarts X G ∪ shortStarts X G := by
  intro p hp
  obtain ⟨hpX, hpr⟩ := 𝒜.mp                 hp
  have hpprime := ratio_prime hpr
  obtain ⟨i, hi, hratio⟩ := hpr
  let q := Nat.nth 𝓮         (i + 1)
  let r := Nat.nth 𝓮         (i + 2)
  change r - q = 2 * (q - p) ∨ 2 * (r - q) = q - p at hratio
  have hmono := 𝓻                  𝓃                           
  have hpq : p < q := hi.symm ▸ hmono (by omega : i < i + 1)
  have hqr : q < r := hmono (by omega : i + 1 < i + 2)
  have hqprime : q.Prime := 𝓙                       𝓃                            (i + 1)
  have hrprime : r.Prime := 𝓙                       𝓃                            (i + 2)
  obtain ⟨u, d, hu, hd, hq, hr⟩ :
      ∃ u d : ℕ, (u = 1 ∨ u = 2) ∧ 0 < d ∧ q = p + u * d ∧ r = p + 3 * d := by
    rcases hratio with h | h
    · exact ⟨1, q - p, Or.inl rfl, by omega, by omega, by omega⟩
    · exact ⟨2, r - q, Or.inr rfl, by omega, by omega, by omega⟩
  rw [𝔨               ]
  by_cases hsmall : d ≤ G
  · right
    have htriple : p ∈ tripleStarts u X d := by
      refine 𝒜.mpr                 ⟨hpX, ?_⟩
      intro a ha
      simp only [offsets, mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · simpa using hpprime
      · rwa [← hq]
      · rwa [← hr]
    refine 𝔞.mpr                  ⟨d, 𝒥.mpr              ⟨hd, hsmall⟩, ?_⟩
    rcases hu with rfl | rfl
    · exact mem_union.mpr (Or.inl htriple)
    · exact mem_union.mpr (Or.inr htriple)
  · left
    refine 𝒜.mpr                 ⟨hp, ?_⟩
    intro n hn hpn
    have hqn : q ≤ n := nextPrime_le hn (hi ▸ hpn)
    rcases hu with rfl | rfl <;> omega

private theorem largeCount (X G : ℕ) (hG : 0 < G) :
    (largeStarts X G).card ≤ X / G + 1 := by
  have hseparate : ∀ p ∈ largeStarts X G, ∀ q ∈ largeStarts X G, p < q → p / G < q / G := by
    intro p hp q hq hpq
    have hqprime := ratio_prime (𝒜.mp                 (𝒜.mp                 hq).1).2
    have hgap := (𝒜.mp                 hp).2 q hqprime hpq
    by_contra! hle
    have hmul := 𝓥                   G hle
    have hpdiv := 𝓳               p G
    have hqdiv := 𝓳               q G
    have hqmod := 𝓏          q hG
    omega
  have hmem : ∀ p ∈ largeStarts X G, p / G ∈ range (X / G + 1) := by
    intro p hp
    have hpX := (𝒥.mp              (𝒜.mp                 (𝒜.mp                 hp).1).1).2
    exact 𝒬.mpr                (Nat.lt_succ_of_le (𝓶                    hpX))
  have hinj : 𝓸         (fun p : ℕ => p / G) (largeStarts X G) := by
    intro p hp q hq he
    rcases lt_trichotomy p q with h | h | h
    · exact ((hseparate p hp q hq h).ne he).elim
    · exact h
    · exact ((hseparate q hq p hp h).ne he.symm).elim
  simpa using 𝒻                            (fun p : ℕ => p / G) hmem hinj

private theorem countStarts (X G : ℕ) (hG : 0 < G) :
    (ratioStarts X).card ≤ X / G + 1 +
      (∑ d ∈ Icc 1 G, (tripleStarts 1 X d).card) +
      (∑ d ∈ Icc 1 G, (tripleStarts 2 X d).card) := by
  have hshort : (shortStarts X G).card ≤
      ∑ d ∈ Icc 1 G, ((tripleStarts 1 X d).card + (tripleStarts 2 X d).card) := by
    calc (shortStarts X G).card ≤
        ∑ d ∈ Icc 1 G, (tripleStarts 1 X d ∪ tripleStarts 2 X d).card := 𝕶                     
      _ ≤ _ := 𝒰                 fun _ _ => 𝓵                    _ _
  have hsubset := (𝓁                   (startCover X G)).trans (𝓵                    _ _)
  have hlarge := largeCount X G hG
  rw [sum_add_distrib] at hshort
  omega

private noncomputable def sieveCoefficient : ℝ := (phiRatio 36) ^ 3 * 𝓬        16

private theorem sieveCoefficient_pos : 0 < sieveCoefficient := by
  exact mul_pos (pow_pos (phiRatio_pos _) _) (𝖈            _)

private theorem averageTriples (X G z u : ℕ) (hu : u = 1 ∨ u = 2)
    (hz : 3 < z) (hm : 2 ≤ ⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊) :
    ∑ d ∈ 𝒢          1 G, ((tripleStarts u X d).card : ℝ) ≤
      (G : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) +
        (X : ℝ) * sieveCoefficient * (G : ℝ) /
          (𝒦        (⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)) ^ 3 := by
  let m : ℕ := ⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊
  have hlog : 0 < 𝒦        (m : ℝ) := 𝓾            (by exact_mod_cast (by omega : 1 < m))
  change ∑ d ∈ 𝒢          1 G, ((tripleStarts u X d).card : ℝ) ≤
    (G : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) +
      (X : ℝ) * sieveCoefficient * (G : ℝ) / (𝒦        (m : ℝ)) ^ 3
  have hterm (d : ℕ) (hd : d ∈ 𝒢          1 G) :
      ((tripleStarts u X d).card : ℝ) ≤ (z : ℝ) + (z : ℝ) ^ 4 +
        (X : ℝ) * ((phiRatio 36) ^ 3 * (phiRatio d) ^ 3) / (𝒦        (m : ℝ)) ^ 3 := by
    have hdpos : 0 < d := (𝒥.mp              hd).1
    have hmidpos : 0 < u * d := by
      rcases hu with rfl | rfl <;> omega
    have hmidlt : u * d < 3 * d := by
      rcases hu with rfl | rfl <;> omega
    have hcard : (offsets u d).card = 3 := by
      unfold offsets
      rw [𝔀                           , 𝔀                           , 𝕰                    ]
      · simpa using hmidlt.ne
      · simp only [𝔤                , 𝔔                   , not_or]
        exact ⟨hmidpos.ne, by omega⟩
    have hdiff : ∀ a ∈ offsets u d, ∀ b ∈ offsets u d, a < b → b - a ∣ 6 * d := by
      intro a ha b hb hab
      simp only [offsets, 𝔤                , 𝔔                   ] at ha hb
      have hchoices : b - a = d ∨ b - a = 2 * d ∨ b - a = 3 * d := by
        rcases hu with rfl | rfl <;> omega
      rcases hchoices with he | he | he
      · rw [he]; exact ⟨6, by ring⟩
      · rw [he]; exact ⟨3, by ring⟩
      · rw [he]; exact ⟨2, by ring⟩
    have hs := selberg_ktuple_bound (k := 3) (X := X) (z := z) (Δ := 6 * d)
      (by decide) hcard hz (by omega) hdiff hm
    have hphi : phiRatio (𝔏             3 * (6 * d)) ≤ phiRatio 36 * phiRatio d := by
      rw [show 𝔏             3 * (6 * d) = 36 * d by norm_num [Nat.factorial_succ]; ring]
      exact phiRatio_mul_le (by decide) hdpos.ne'
    calc ((tripleStarts u X d).card : ℝ)
        ≤ (z : ℝ) + (z : ℝ) ^ 4 + (X : ℝ) *
            (phiRatio (𝔏             3 * (6 * d)) / 𝒦        (m : ℝ)) ^ 3 := hs
      _ ≤ (z : ℝ) + (z : ℝ) ^ 4 + (X : ℝ) *
            ((phiRatio 36 * phiRatio d) / 𝒦        (m : ℝ)) ^ 3 := by
        gcongr
        exact div_nonneg (phiRatio_pos _).le hlog.le
      _ = _ := by rw [div_pow, mul_pow]; ring
  have hsum : ∑ d ∈ 𝒢          1 G, (phiRatio d) ^ 3 ≤ 𝓬        16 * (G : ℝ) := by
    have h := sum_phiRatio_pow_le 3 G
    norm_num at h
    exact h
  calc ∑ d ∈ 𝒢          1 G, ((tripleStarts u X d).card : ℝ)
      ≤ ∑ d ∈ 𝒢          1 G, ((z : ℝ) + (z : ℝ) ^ 4 +
          (X : ℝ) * ((phiRatio 36) ^ 3 * (phiRatio d) ^ 3) / (𝒦        (m : ℝ)) ^ 3) :=
        𝒰                 hterm
    _ = (G : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) +
          (X : ℝ) * (phiRatio 36) ^ 3 *
            (∑ d ∈ 𝒢          1 G, (phiRatio d) ^ 3) / (𝒦        (m : ℝ)) ^ 3 := by
      simp only [𝕡                     , 𝓓               , nsmul_eq_mul, Nat.card_Icc,
        Nat.add_sub_cancel, ← 𝕠             , ← 𝒾             , ← mul_assoc]
      ring
    _ ≤ (G : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) +
          (X : ℝ) * (phiRatio 36) ^ 3 *
            (𝓬        16 * (G : ℝ)) / (𝒦        (m : ℝ)) ^ 3 := by
      gcongr
      exact mul_nonneg (𝓐               X) (pow_nonneg (phiRatio_pos 36).le 3)
    _ = _ := by unfold sieveCoefficient; ring

private theorem logDivAtTop :
    Tendsto (fun x : ℝ => 𝒦        x / x) atTop (𝓝 0) := by
  simpa using 𝕺                                      1 0 1 one_ne_zero

private theorem eventuallyChebyshev :
    ∀ᶠ X : ℕ in atTop,
      (1 / 4 : ℝ) * ((X : ℝ) / 𝒦        (X : ℝ)) ≤ (𝓊                 X : ℝ) := by
  have hshift : Tendsto (fun X : ℕ => (X : ℝ) + 1) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hsmall := (logDivAtTop.comp hshift).eventually_lt_const (show (0 : ℝ) < 1 / 8 by norm_num)
  filter_upwards [hsmall, eventually_ge_atTop (2 : ℕ)] with X hs hX
  have hx : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
  have hlog := 𝓾            hx
  have hle : 𝒦        ((X : ℝ) + 1) ≤ (X : ℝ) / 4 := by
    have hsmall' := (div_lt_iff₀ (by positivity : 0 < (X : ℝ) + 1)).mp hs
    linarith
  have hhalf : (1 / 2 : ℝ) * X ≤ (X : ℝ) * 𝒦        2 := by
    have hlog2 : (1 / 2 : ℝ) ≤ 𝒦        2 := by linarith [𝖀                 ]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hlog2 (𝓐               X)
  calc (1 / 4 : ℝ) * ((X : ℝ) / 𝒦        (X : ℝ))
      ≤ ((X : ℝ) * 𝒦        2 - 𝒦        ((X : ℝ) + 1)) / 𝒦        (X : ℝ) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) hlog.le
    _ ≤ _ := Chebyshev.pi_ge X

private theorem shortBound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ G : ℕ,
      (∑ d ∈ Icc 1 G, ((tripleStarts 1 X d).card : ℝ)) +
        (∑ d ∈ Icc 1 G, ((tripleStarts 2 X d).card : ℝ)) ≤
          C * (G : ℝ) * (X : ℝ) / (𝒦        (X : ℝ)) ^ 3 := by
  let C : ℝ := 2 * (2 + sieveCoefficient * 40 ^ 3)
  have hCpos : 0 < C := by dsimp [C]; positivity [sieveCoefficient_pos]
  refine ⟨C, hCpos, ?_⟩
  have hlogSmall := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).bound
    (show (0 : ℝ) < 1 by norm_num)
  have hscale := eventually_log_floor_rpow_ge (k := 3) (by decide)
  filter_upwards [hscale, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlogSmall,
    eventually_ge_atTop (2 : ℕ)] with X hscale hsmall hX
  intro G
  let x : ℝ := X
  let L := 𝒦        x
  let z : ℕ := ⌊x ^ ((1 : ℝ) / 10)⌋₊
  let m : ℕ := ⌊(z : ℝ) ^ ((1 : ℝ) / 3)⌋₊
  have hx1 : 1 < x := by
    dsimp only [x]
    exact_mod_cast (by omega : 1 < X)
  have hx0 : 0 ≤ x := hx1.le.trans' (by norm_num)
  have hL : 0 < L := 𝓾            hx1
  have hz : 4 < z := hscale.1
  have hm : 2 ≤ m := hscale.2.1
  have hlogm : L / 40 ≤ 𝒦        (m : ℝ) := by
    calc L / 40 = (1 / (10 * (((3 : ℕ) : ℝ) + 1))) * L := by
          norm_num [div_eq_mul_inv, mul_comm]
      _ ≤ _ := hscale.2.2
  have hroot : L ≤ x ^ ((1 : ℝ) / 10) := by
    change ‖L‖ ≤ 1 * ‖x ^ ((1 : ℝ) / 10)‖ at hsmall
    rwa [𝔮               , 𝔮               , abs_of_nonneg hL.le,
      abs_of_nonneg (𝓭                hx0 _), one_mul] at hsmall
  have hzupper : (z : ℝ) ≤ x ^ ((1 : ℝ) / 10) := 𝕎            (𝓭                hx0 _)
  have hzpow : (z : ℝ) ^ 4 * L ^ 3 ≤ x := by
    calc (z : ℝ) ^ 4 * L ^ 3 ≤ (x ^ ((1 : ℝ) / 10)) ^ 4 * (x ^ ((1 : ℝ) / 10)) ^ 3 :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hzupper 4)
            (pow_le_pow_left₀ hL.le hroot 3) (by positivity) (by positivity)
      _ = (x ^ ((1 : ℝ) / 10)) ^ 7 := by ring
      _ = x ^ ((7 : ℝ) / 10) := by rw [← 𝔪                , ← 𝔉             hx0]; norm_num
      _ ≤ x := by
        simpa only [𝔈            ] using
          𝕼                                hx1.le (by norm_num : (7 : ℝ) / 10 ≤ 1)
  have herror : (z : ℝ) + (z : ℝ) ^ 4 ≤ 2 * x / L ^ 3 := by
    apply (le_div_iff₀ (pow_pos hL 3)).mpr
    have hzz : (z : ℝ) ≤ (z : ℝ) ^ 4 := by
      exact_mod_cast 𝕆               (by decide : 4 ≠ 0) z
    calc ((z : ℝ) + (z : ℝ) ^ 4) * L ^ 3 ≤ (2 * (z : ℝ) ^ 4) * L ^ 3 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 2 * x := by linarith
  have hboth (u : ℕ) (hu : u = 1 ∨ u = 2) :
      ∑ d ∈ Icc 1 G, ((tripleStarts u X d).card : ℝ) ≤
        (2 + sieveCoefficient * 40 ^ 3) * (G : ℝ) * x / L ^ 3 := by
    have hs := averageTriples X G z u hu (by omega) hm
    have hmain : x * sieveCoefficient * (G : ℝ) / (𝒦        (m : ℝ)) ^ 3 ≤
        (x * sieveCoefficient * (G : ℝ)) / (L / 40) ^ 3 :=
      div_le_div_of_nonneg_left (by positivity [sieveCoefficient_pos]) (by positivity)
        (pow_le_pow_left₀ (by positivity) hlogm 3)
    calc ∑ d ∈ Icc 1 G, ((tripleStarts u X d).card : ℝ)
        ≤ (G : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) +
            x * sieveCoefficient * (G : ℝ) / (𝒦        (m : ℝ)) ^ 3 := hs
      _ ≤ (G : ℝ) * (2 * x / L ^ 3) + (x * sieveCoefficient * (G : ℝ)) / (L / 40) ^ 3 :=
        add_le_add (mul_le_mul_of_nonneg_left herror (𝓐               G)) hmain
      _ = _ := by field_simp [hL.ne']
  have hfirst := hboth 1 (Or.inl rfl)
  have hsecond := hboth 2 (Or.inr rfl)
  change _ ≤ C * (G : ℝ) * x / L ^ 3
  calc _ ≤ _ := add_le_add hfirst hsecond
    _ = _ := by dsimp [C]; ring

private theorem arbitrarilySmallDensity (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ((ratioStarts X).card : ℝ) ≤ ε * (𝓊                 X : ℝ) := by
  obtain ⟨C, hC, hshort⟩ := shortBound
  let K : ℝ := 16 / ε
  have hK : 0 < K := div_pos (by norm_num) hε
  have htendLog : Tendsto (fun X : ℕ => 𝒦        (X : ℝ)) atTop atTop :=
    𝔑.comp                      tendsto_natCast_atTop_atTop
  have htendDiv := logDivAtTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hshort, eventuallyChebyshev,
    htendLog.eventually_ge_atTop (max 1 (C * (K + 1) / (ε / 8))),
    htendDiv.eventually_lt_const (show (0 : ℝ) < ε / 16 by positivity),
    eventually_ge_atTop (2 : ℕ)] with X hs hpi hlog_big hsmall hX
  let x : ℝ := X
  let L := 𝒦        x
  have hx : 0 < x := by
    dsimp only [x]
    exact_mod_cast (by omega : 0 < X)
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hlog_big
  have hL : 0 < L := by linarith
  let G : ℕ := ⌈K * L⌉₊
  have hGlo : K * L ≤ (G : ℝ) := Nat.le_ceil _
  have hGup : (G : ℝ) ≤ (K + 1) * L := by
    have := Nat.ceil_lt_add_one (mul_nonneg hK.le hL.le)
    change (G : ℝ) < K * L + 1 at this
    linarith
  have hG : 0 < G := by exact_mod_cast (mul_pos hK hL).trans_le hGlo
  have hlarge : ((X / G : ℕ) : ℝ) + 1 ≤ (ε / 8) * (x / L) := by
    have hdiv : ((X / G : ℕ) : ℝ) ≤ (ε / 16) * (x / L) := calc
      _ ≤ x / (G : ℝ) := Nat.cast_div_le
      _ ≤ x / (K * L) := div_le_div_of_nonneg_left hx.le (mul_pos hK hL) hGlo
      _ = _ := by dsimp [K]; field_simp [hε.ne', hL.ne']
    have hone : (1 : ℝ) ≤ (ε / 16) * (x / L) := by
      rw [← mul_div_assoc, le_div_iff₀ hL, one_mul]
      exact ((div_lt_iff₀ hx).mp hsmall).le
    linarith
  have hshort' : C * (G : ℝ) * x / L ^ 3 ≤ (ε / 8) * (x / L) := by
    have hlogC : C * (K + 1) ≤ L * (ε / 8) :=
      (div_le_iff₀ (by positivity : 0 < ε / 8)).mp ((le_max_right _ _).trans hlog_big)
    calc C * (G : ℝ) * x / L ^ 3 ≤ C * ((K + 1) * L) * x / L ^ 3 := by gcongr
      _ = (C * (K + 1) / L) * (x / L) := by field_simp [hL.ne']
      _ ≤ (ε / 8) * (x / L) := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hL).mpr (by simpa only [mul_comm] using hlogC)) (by positivity)
  have hcount : ((ratioStarts X).card : ℝ) ≤ ((X / G : ℕ) : ℝ) + 1 +
      (∑ d ∈ Icc 1 G, ((tripleStarts 1 X d).card : ℝ)) +
      (∑ d ∈ Icc 1 G, ((tripleStarts 2 X d).card : ℝ)) := by
    exact_mod_cast countStarts X G hG
  calc ((ratioStarts X).card : ℝ) ≤ (ε / 4) * (x / L) := by linarith [hs G]
    _ = ε * ((1 / 4) * (x / L)) := by ring
    _ ≤ ε * (𝓊                 X : ℝ) := mul_le_mul_of_nonneg_left hpi hε.le

private theorem ratioCard (X : ℕ) :
    (ratioStarts X).card = Nat.count InA303112 (X + 1) := by
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [ratioStarts, 𝒜                , 𝒥             , 𝒬               ]
  constructor
  · rintro ⟨⟨_, hp⟩, h⟩
    exact ⟨by omega, h⟩
  · rintro ⟨hp, h⟩
    exact ⟨⟨(ratio_prime h).pos, by omega⟩, h⟩

/-- Both prime-gap patterns have relative density zero. -/
theorem limitZero :
    Tendsto
      (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (𝓊                 (a303112 (n + 1)) : ℝ))
      atTop (𝓝 0) := by
  by_cases hfin : (𝕒          InA303112).Finite
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop hfin.toFinset.card] with n hn
    have hz := Nat.nth_of_card_le hfin hn
    simp [a303112, hz]
  · have hinf : (𝕒          InA303112).Infinite := hfin
    have ht : Tendsto (Nat.nth InA303112) atTop atTop :=
      (𝓻                  hinf).tendsto_atTop
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro t ht0
      exact Filter.Eventually.of_forall fun n => ht0.trans_le (by positivity)
    · intro t ht0
      have h := ht.eventually (arbitrarilySmallDensity (t / 2) (half_pos ht0))
      filter_upwards [h] with n hn
      let X := Nat.nth InA303112 n
      have hp : InA303112 X := 𝓙                       hinf n
      have hcard : (ratioStarts X).card = n + 1 := by
        rw [ratioCard, Nat.count_succ, if_pos hp]
        exact congrArg (· + 1) (Nat.count_nth_of_infinite hinf n)
      have hpi : 0 < (𝓊                 X : ℝ) := by
        exact_mod_cast 𝒷                 
          (fun he => (not_le_of_gt (ratio_prime hp).one_lt) (Nat.primeCounting_eq_zero_iff.mp he))
      have hX : a303112 (n + 1) = X := by simp [a303112, X]
      have hquot : ((n + 1 : ℕ) : ℝ) / (𝓊                 X : ℝ) ≤ t / 2 := by
        apply (div_le_iff₀ hpi).mpr
        change ((ratioStarts X).card : ℝ) ≤ (t / 2) * (𝓊                 X : ℝ) at hn
        simpa only [hcard] using hn
      rw [hX]
      exact hquot.trans_lt (by linarith)

end PrimeGapRatio

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a303112.main) := by
  rintro ⟨L, hL, ht⟩
  exact hL.ne (tendsto_nhds_unique PrimeGapRatio.limitZero ht)
