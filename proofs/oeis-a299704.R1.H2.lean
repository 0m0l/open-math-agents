import OMAReductions.R_oeis_a299704_R1
import Mathlib
open ArithmeticFunction renaming prodPrimeFactors_apply → 𝒾,zeta → 𝔒,prodPrimeFactors → 𝔓,one_apply → 𝔔,moebius_sq_eq_one_of_squarefree → 𝔖,moebius_mul_coe_zeta → 𝔗,moebius_apply_one → 𝔘,isMultiplicative_moebius → 𝔙,coe_mul_zeta_apply → 𝔚,abs_moebius_le_one → 𝔛
open Finset renaming mem_filter → 𝒜,Icc → 𝒢,mem_Icc → 𝒦,mem_range → 𝒪,sum_congr → 𝒬,range → 𝒯,sum_le_sum_of_subset_of_nonneg → 𝒳,sum_le_sum → 𝒴,sum_filter → 𝒸,card_le_card → 𝒹,prod_coe_sort → 𝒽,mem_coe → 𝓀,mem_image → 𝓁,mem_product → 𝓅,card_le_card_of_injOn → 𝓆,sum_nonneg → 𝓇,prod_congr → 𝓈,mul_sum → 𝓉,sum_ite_eq' → 𝓌,prod_inv_distrib → 𝓍,dvd_prod_of_mem → 𝓐,univ_eq_attach → 𝓑,prod_singleton → 𝓒,mem_singleton → 𝓓,prod_insert → 𝓘,abs_sum_le_sum_abs → 𝓙,sum_image → 𝓛,sum_const → 𝓜,mem_image_of_mem → 𝓠,prod_pos → 𝓢,sum_mul → 𝓦,filter_subset → 𝓧,sum_eq_zero → 𝓩,mem_insert → 𝓬,induction → 𝓱,sum_comm → 𝓳,mem_insert_of_mem → 𝓶,mem_insert_self → 𝓹,mul_prod_erase → 𝓺,prod_univ_sum → 𝓼,prod_le_prod' → 𝓽,prod_le_prod → 𝔀,Ioc → 𝔁,card_range → 𝔅,sum_pow' → 𝔊,card_pos → 𝔍,sum_bij → 𝔐,mem_Ioc → 𝔑,univ → 𝔭,sum_sub_distrib → 𝔮,sum_product' → 𝔯,sum_product → 𝔰,sum_nonpos → 𝔱,sum_fiberwise_of_maps_to → 𝔲,sum_erase_add → 𝔳,sum_Icc_succ_top → 𝔴,single_le_sum → 𝔵,range_one → 𝔶,prod_union → 𝔷,prod_subset → 𝔸,prod_sdiff → 𝔹,prod_div_distrib → 𝔾,prod_comm → 𝕀,mem_univ → 𝕁,mem_union_right → 𝕂,mem_union_left → 𝕃,mem_erase → 𝕄,mem_biUnion → 𝕆,forall_mem_insert → 𝕊,disjoint_singleton_left → 𝕌,disjoint_left → 𝕍,card_union_le → 𝕎,card_product → 𝕏,card_image_of_injOn → 𝕐,card_image_le → 𝕒,card_bij → 𝕓,card_biUnion → 𝕔
open Fintype renaming piFinset → 𝒩,mem_piFinset → 𝒲
open Nat renaming prime_of_mem_primeFactors → 𝒞,dvd_of_mem_divisors → 𝒥,mem_divisors → 𝒱,dvd_of_mem_primeFactors → 𝒵,mod_eq_of_lt → 𝒶,pos_of_ne_zero → 𝒷,dvd_of_mod_eq_zero → 𝒻,factorial → 𝒿,mul_div_cancel' → 𝓂,mul_div_cancel_left → 𝓃,mod_lt → 𝓊,eq_of_mul_eq_mul_left → 𝓋,add_mod → 𝓎,dvd_iff_mod_eq_zero → 𝓏,le_of_dvd → 𝓔,mem_primeFactors → 𝓖,cast_nonneg → 𝓗,minFac_dvd → 𝓚,mod_self → 𝓣,squarefree_mul_iff → 𝓥,chineseRemainder → 𝓨,pow_le_pow_left → 𝓪,mul_le_mul_left → 𝓫,prod_primeFactors_of_squarefree → 𝓭,eq_zero_or_pos → 𝓮,dvd_factorial → 𝓲,minFac_prime → 𝓴,le_self_pow → 𝓵,coprime_iff_gcd_eq_one → 𝓷,support_factorization → 𝓸,sub_zero → 𝓾,factorization_prod → 𝓿,factorization_pow → 𝔂,mod_mod → 𝔃,pow_le_pow_right → 𝔄,lt_two_pow_self → 𝔇,lt_mul_div_succ → 𝔈,modEq_iff_dvd' → 𝔉,gcd_dvd_right → 𝔎,factorial_pos → 𝔏,Prime → 𝔜,gcd_dvd_left → 𝔞,ordProj_dvd → 𝔟,div_le_self → 𝔡,div_add_mod → 𝔢,mul_div_le → 𝔤,cast_prod → 𝔥,add_zero → 𝔦,dvd_one → 𝔧,dvd_gcd → 𝔨,cast_le → 𝔩
open Real renaming log → 𝒰,log_pos → 𝓰,rpow_mul → 𝔣,rpow_one → 𝕕,rpow_nonneg → 𝕖,rpow_natCast → 𝕗,pow_div_factorial_le_exp → 𝕘,log_pow → 𝕙,log_nonneg → 𝕚,log_le_sub_one_of_pos → 𝕛,log_le_log → 𝕜,log_div → 𝕝,exp_log → 𝕞
open Set renaming InjOn → 𝓻


/-!
The Selberg sieve estimates the count of five shifted primes by separating
small starting values, the sieve remainder, and the main term.
The general tuple estimate in this section comes from the merged proof of
oeis-a339148.
-/

open scoped BigOperators ArithmeticFunction.Moebius

namespace OMA.A299704

section SelbergKTuple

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
  induction s using 𝓱                with
  | empty => simp
  | insert a s ha ih =>
    rw [𝓘                  ha]
    have ha1 : 1 ≤ f a := hf a (𝓹                      a s)
    have hs1 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi => hf i (𝓶                        hi)
    nlinarith

private lemma one_le_phiRatio (n : ℕ) : 1 ≤ phiRatio n := by
  unfold phiRatio
  exact one_le_prod_of_one_le _ _ fun p hp =>
    one_le_inv_one_sub_inv (𝒞                             hp)

private lemma phiRatio_pos (n : ℕ) : 0 < phiRatio n := by
  linarith [one_le_phiRatio n]

private noncomputable def tupleProd (h : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ a ∈ h, (n + a)

private lemma tupleProd_strictMono {h : Finset ℕ} (hh : h.Nonempty) :
    StrictMono (tupleProd h) := by
  intro m n hmn
  unfold tupleProd
  obtain ⟨a₀, ha₀⟩ := hh
  have h1 : m + a₀ < n + a₀ := by omega
  have h2 : ∏ a ∈ h.erase a₀, (m + a) ≤ ∏ a ∈ h.erase a₀, (n + a) :=
    𝓽                    fun a _ => by omega
  have hpos : 0 < ∏ a ∈ h.erase a₀, (n + a) := 𝓢               fun a _ => by omega
  rw [← 𝓺                     h _ ha₀, ← 𝓺                     h _ ha₀]
  calc (m + a₀) * ∏ a ∈ h.erase a₀, (m + a)
      ≤ (m + a₀) * ∏ a ∈ h.erase a₀, (n + a) := 𝓫                   _ h2
    _ < (n + a₀) * ∏ a ∈ h.erase a₀, (n + a) := Nat.mul_lt_mul_of_pos_right h1 hpos

private noncomputable def badRes (h : Finset ℕ) (d : ℕ) : Finset ℕ :=
  (𝒯            d).filter (fun r => d ∣ tupleProd h r)

private lemma tupleProd_modEq {h : Finset ℕ} {m n d : ℕ} (hmn : m ≡ n [MOD d]) :
    tupleProd h m ≡ tupleProd h n [MOD d] := by
  classical
  unfold tupleProd
  induction h using 𝓱                with
  | empty => simp [Nat.ModEq.refl]
  | insert a s ha ih =>
    rw [𝓘                  ha, 𝓘                  ha]
    exact (hmn.add_right a).mul ih

private lemma dvd_tupleProd_iff_mem_badRes {h : Finset ℕ} {n d : ℕ} (hd : 0 < d) :
    d ∣ tupleProd h n ↔ n % d ∈ badRes h d := by
  have hmod : n % d ≡ n [MOD d] := Nat.mod_modEq n d
  have htp : tupleProd h (n % d) ≡ tupleProd h n [MOD d] := tupleProd_modEq hmod
  simp only [badRes, 𝒜                , 𝒪               ]
  constructor
  · intro hdvd
    refine ⟨𝓊          n hd, ?_⟩
    exact 𝒻                      (htp.symm ▸ 𝓏.mp                       hdvd)
  · intro ⟨_, hdvd⟩
    exact 𝒻                      (htp ▸ 𝓏.mp                       hdvd)

private lemma badRes_prime_subset {h : Finset ℕ} {p : ℕ} (hp : p.Prime) :
    badRes h p ⊆ h.image (fun a => (p - a % p) % p) := by
  intro r hr
  have hr_mem := 𝒜.mp                 hr
  have hrp : r < p := 𝒪.mp                hr_mem.1
  have hdvd : p ∣ ∏ a ∈ h, (r + a) := hr_mem.2
  rw [Prime.dvd_finsetProd_iff hp.prime] at hdvd
  rcases hdvd with ⟨a, ha, hpa⟩
  rw [𝓁               ]
  refine ⟨a, ha, ?_⟩
  have h1 : (r + a) % p = 0 := Nat.mod_eq_zero_of_dvd hpa
  have hap : a % p < p := 𝓊          a hp.pos
  have h2 : (r + a % p) % p = 0 := by
    have : (r + a) % p = (r + a % p) % p := by rw [𝓎           r a p, 𝓎           r (a % p) p, 𝔃          ]
    rwa [← this]
  by_cases ha0 : a % p = 0
  · rw [ha0] at h2 ⊢
    simp only [𝓾           , 𝓣           ]
    rw [𝔦           , 𝒶                hrp] at h2
    exact h2.symm
  · have hsum : r + a % p = p := by
      have hpos : 0 < r + a % p := by omega
      have hlt2 : r + a % p < 2 * p := by omega
      rcases 𝒻                      h2 with ⟨q, hq⟩
      have hq1 : q = 1 := by
        rcases q with _ | _ | q
        · simp only [mul_zero] at hq; omega
        · rfl
        · nlinarith
      rw [hq1, mul_one] at hq
      exact hq
    rw [show p - a % p = r by omega, 𝒶                hrp]

private lemma card_badRes_prime_ge_one {h : Finset ℕ} (hh : h.Nonempty) {p : ℕ} (hp : p.Prime) :
    1 ≤ (badRes h p).card := by
  obtain ⟨a, ha⟩ := hh
  let r := (p - a % p) % p
  have hrp : r < p := 𝓊          _ hp.pos
  have hpa : p ∣ r + a := by
    have hap : a % p < p := 𝓊          a hp.pos
    have hmod : (r + a) % p = 0 := by
      dsimp [r]
      rw [𝓎          , 𝔃          , ← 𝓎          ]
      by_cases ha0 : a % p = 0
      · simp [ha0]
      · rw [𝓎          , 𝒶                (by omega : p - a % p < p),
          show p - a % p + a % p = p by omega, 𝓣           ]
    exact 𝒻                      hmod
  have hdvd : p ∣ tupleProd h r := by
    unfold tupleProd
    exact hpa.trans (𝓐                      _ ha)
  exact 𝔍.mpr               ⟨r, 𝒜.mpr                 ⟨𝒪.mpr                hrp, hdvd⟩⟩

private lemma card_badRes_prime_le {h : Finset ℕ} {p : ℕ} (hp : p.Prime) :
    (badRes h p).card ≤ h.card := by
  exact (𝒹                   (badRes_prime_subset hp)).trans 𝕒                   

private lemma card_badRes_prime_eq {h : Finset ℕ} {Δ p : ℕ} (hp : p.Prime)
    (hΔ_dvd : ∀ a ∈ h, ∀ b ∈ h, a < b → b - a ∣ Δ) (hpΔ : ¬ p ∣ Δ) :
    (badRes h p).card = h.card := by
  apply le_antisymm (card_badRes_prime_le hp)
  have hsub : h.image (fun a => (p - a % p) % p) ⊆ badRes h p := by
    intro r hr
    rw [𝓁               ] at hr
    rcases hr with ⟨a, ha, rfl⟩
    refine 𝒜.mpr                 ⟨𝒪.mpr                (𝓊          _ hp.pos), ?_⟩
    unfold tupleProd
    have hap : a % p < p := 𝓊          a hp.pos
    have hmod : ((p - a % p) % p + a) % p = 0 := by
      rw [𝓎          , 𝔃          , ← 𝓎          ]
      by_cases ha0 : a % p = 0
      · simp [ha0]
      · rw [𝓎          , 𝒶                (by omega : p - a % p < p),
          show p - a % p + a % p = p by omega, 𝓣           ]
    have hpa : p ∣ (p - a % p) % p + a := 𝒻                      hmod
    exact hpa.trans (𝓐                      (fun x => (p - a % p) % p + x) ha)
  have hinj : 𝓻         (fun a => (p - a % p) % p) (h : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    by_contra hne
    have hmod : a % p = b % p := by
      have hap : a % p < p := 𝓊          a hp.pos
      have hbp : b % p < p := 𝓊          b hp.pos
      by_cases ha0 : a % p = 0 <;> by_cases hb0 : b % p = 0
      · omega
      · have hlt_b : p - b % p < p := by omega
        rw [ha0, 𝓾           , 𝓣           , 𝒶                hlt_b] at hab
        omega
      · have hlt_a : p - a % p < p := by omega
        rw [hb0, 𝓾           , 𝓣           , 𝒶                hlt_a] at hab
        omega
      · have hlt_a : p - a % p < p := by omega
        have hlt_b : p - b % p < p := by omega
        rw [𝒶                hlt_a, 𝒶                hlt_b] at hab
        omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdvd : p ∣ b - a := (𝔉                  hlt.le).mp hmod
      exact hpΔ (hdvd.trans (hΔ_dvd a ha b hb hlt))
    · have hdvd : p ∣ a - b := (𝔉                  hgt.le).mp hmod.symm
      exact hpΔ (hdvd.trans (hΔ_dvd b hb a ha hgt))
  calc h.card = (h.image (fun a => (p - a % p) % p)).card := (𝕐                          hinj).symm
    _ ≤ (badRes h p).card := 𝒹                   hsub

private lemma card_badRes_mul {h : Finset ℕ} {d₁ d₂ : ℕ}
    (hcop : d₁.Coprime d₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (badRes h (d₁ * d₂)).card = (badRes h d₁).card * (badRes h d₂).card := by
  rw [← 𝕏                  ]
  refine 𝕓               (fun r _ => (r % d₁, r % d₂)) ?_ ?_ ?_
  · intro r hr
    simp only [badRes, 𝒜                , 𝒪               ] at hr
    refine 𝓅.mpr                  ⟨?_, ?_⟩
    · have hmem := (dvd_tupleProd_iff_mem_badRes hd₁).mp ((dvd_mul_right d₁ d₂).trans hr.2)
      exact 𝒜.mpr                 ⟨𝒪.mpr                (𝓊          r hd₁), (𝒜.mp                 hmem).2⟩
    · have hmem := (dvd_tupleProd_iff_mem_badRes hd₂).mp ((dvd_mul_left d₂ d₁).trans hr.2)
      exact 𝒜.mpr                 ⟨𝒪.mpr                (𝓊          r hd₂), (𝒜.mp                 hmem).2⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    simp only [Prod.mk.injEq] at heq
    have hlt1 : r₁ < d₁ * d₂ := 𝒪.mp                (𝒜.mp                 hr₁).1
    have hlt2 : r₂ < d₁ * d₂ := 𝒪.mp                (𝒜.mp                 hr₂).1
    have hmod1 : r₁ ≡ r₂ [MOD d₁] := heq.1
    have hmod2 : r₁ ≡ r₂ [MOD d₂] := heq.2
    have hmod : r₁ ≡ r₂ [MOD d₁ * d₂] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod1, hmod2⟩
    exact Nat.ModEq.eq_of_lt_of_lt hmod hlt1 hlt2
  · intro ⟨a, b⟩ hab
    rw [𝓅                 ] at hab
    have ha := 𝒜.mp                 hab.1
    have hb := 𝒜.mp                 hab.2
    have ha_lt : a < d₁ := 𝒪.mp                ha.1
    have hb_lt : b < d₂ := 𝒪.mp                hb.1
    let r := (𝓨                    hcop a b).1
    have hr_lt : r < d₁ * d₂ := Nat.chineseRemainder_lt_mul hcop a b hd₁.ne' hd₂.ne'
    have hmod_a : r ≡ a [MOD d₁] := (𝓨                    hcop a b).2.1
    have hmod_b : r ≡ b [MOD d₂] := (𝓨                    hcop a b).2.2
    have hr_mod1 : r % d₁ = a := by simpa [Nat.ModEq, 𝒶                ha_lt] using hmod_a
    have hr_mod2 : r % d₂ = b := by simpa [Nat.ModEq, 𝒶                hb_lt] using hmod_b
    have hdvd1 : d₁ ∣ tupleProd h r := by
      have htp := tupleProd_modEq (h := h) hmod_a
      exact 𝒻                      ((𝓏.mp                       ha.2) ▸ htp)
    have hdvd2 : d₂ ∣ tupleProd h r := by
      have htp := tupleProd_modEq (h := h) hmod_b
      exact 𝒻                      ((𝓏.mp                       hb.2) ▸ htp)
    have hdvd : d₁ * d₂ ∣ tupleProd h r := hcop.mul_dvd_of_dvd_of_dvd hdvd1 hdvd2
    exact ⟨r, 𝒜.mpr                 ⟨𝒪.mpr                hr_lt, hdvd⟩, Prod.ext hr_mod1 hr_mod2⟩

private lemma card_badRes_squarefree {h : Finset ℕ} {d : ℕ} (hd : Squarefree d) :
    (badRes h d).card = ∏ p ∈ d.primeFactors, (badRes h p).card := by
  induction d using Nat.strong_induction_on with | h d ih =>
  by_cases hd1 : d ≤ 1
  · have hd_eq : d = 1 := by
      rcases 𝓮                  d with rfl | hpos
      · exfalso; exact hd.ne_zero rfl
      · omega
    subst hd_eq
    simp [badRes, 𝔶               ]
  · have hpos : 1 < d := by omega
    let p := d.minFac
    have hp : p.Prime := 𝓴                (by omega)
    have hpd : p ∣ d := 𝓚              d
    let q := d / p
    have hdpq : p * q = d := 𝓂                   hpd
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
    rw [Nat.primeFactors_mul hp.ne_zero hq_pos.ne', hp.primeFactors]
    have hp_not_mem : p ∉ q.primeFactors := by
      intro hmem
      exact (hp.coprime_iff_not_dvd.mp hpq_cop) (𝒵                           hmem)
    rw [𝔷                 (𝕌.mpr                              hp_not_mem), 𝓒                    ]

private lemma card_Icc_mod_eq_bounds (X d r : ℕ) (hd : 0 < d) (hr : r < d) :
    X / d ≤ ((𝒢          1 X).filter (fun n => n % d = r)).card ∧
    ((𝒢          1 X).filter (fun n => n % d = r)).card ≤ X / d + 1 := by
  set S := (𝒢          1 X).filter (fun n => n % d = r)
  constructor
  · by_cases hr0 : r = 0
    · subst hr0
      calc X / d = (𝒢          1 (X / d)).card := by simp
        _ ≤ S.card := by
          refine 𝓆                            (fun q => d * q) ?_ ?_
          · intro q hq
            rw [𝓀             , 𝒦             ] at hq
            refine 𝓀.mpr              (𝒜.mpr                 ⟨𝒦.mpr              ⟨?_, ?_⟩, ?_⟩)
            · nlinarith
            · exact (𝓫                   d hq.2).trans (𝔤              X d)
            · simp
          · intro q₁ _ q₂ _ heq
            exact 𝓋                         hd heq
    · calc X / d = (𝒯            (X / d)).card := by simp
        _ ≤ S.card := by
          refine 𝓆                            (fun q => d * q + r) ?_ ?_
          · intro q hq
            rw [𝓀             , 𝒪               ] at hq
            refine 𝓀.mpr              (𝒜.mpr                 ⟨𝒦.mpr              ⟨?_, ?_⟩, ?_⟩)
            · have : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
              nlinarith
            · have h1 : d * q + r < d * (q + 1) := by nlinarith
              have h2 : d * (q + 1) ≤ d * (X / d) := 𝓫                   d hq
              have h3 : d * (X / d) ≤ X := 𝔤              X d
              nlinarith
            · rw [Nat.mul_add_mod, 𝒶                hr]
          · intro q₁ _ q₂ _ heq
            dsimp only at heq
            have h1 : d * q₁ = d * q₂ := by omega
            exact 𝓋                         hd h1
  · calc S.card ≤ (𝒢          0 (X / d)).card := by
          refine 𝓆                            (fun n => n / d) ?_ ?_
          · intro n hn
            rw [𝓀             , 𝒜                , 𝒦             ] at hn
            exact 𝓀.mpr              (𝒦.mpr              ⟨Nat.zero_le _, Nat.div_le_div_right hn.1.2⟩)
          · intro n₁ hn₁ n₂ hn₂ heq
            dsimp only at heq
            have h1 := 𝔢               n₁ d
            have h2 := 𝔢               n₂ d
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
    exact_mod_cast Nat.div_mul_le_self X d
  have hlt_div : (X : ℝ) / d < ((X / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hd_pos]
    have hnat : X < (X / d + 1) * d := by
      rw [mul_comm]
      exact 𝔈                   X hd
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
      𝒰        ((m : ℝ) + 1) = ∑ n ∈ 𝒢          1 m, (𝒰        ((n : ℝ) + 1) - 𝒰        n)
  | 0, hm => by omega
  | 1, _ => by simp
  | m + 2, _ => by
    have ih := log_add_one_eq_sum (m + 1) (by omega)
    rw [𝔴                       (by omega), ← ih]
    push_cast
    ring_nf

private lemma log_le_harmonic (m : ℕ) (hm : 1 ≤ m) :
    𝒰        m ≤ ∑ n ∈ 𝒢          1 m, (n : ℝ)⁻¹ := by
  have hle1 : 𝒰        m ≤ 𝒰        ((m : ℝ) + 1) := by
    apply 𝕜               (by exact_mod_cast hm)
    linarith
  have htel := log_add_one_eq_sum m hm
  have hstep : ∀ n ∈ 𝒢          1 m, 𝒰        ((n : ℝ) + 1) - 𝒰        n ≤ (n : ℝ)⁻¹ := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (𝒦.mp              hn).1
    have hn_pos : (0 : ℝ) < n := by linarith
    have hdiv : ((n : ℝ) + 1) / n = 1 + (n : ℝ)⁻¹ := by
      field_simp [hn_pos.ne']
    rw [← 𝕝            (by linarith) hn_pos.ne', hdiv]
    simpa using 𝕛                          (by positivity : 0 < 1 + (n : ℝ)⁻¹)
  exact hle1.trans (htel ▸ 𝒴                 hstep)

private lemma rpow_div_nat_pow_le {z : ℝ} (hz : 0 ≤ z) {k : ℕ} (hk : 1 ≤ k) :
    (⌊z ^ ((1 : ℝ) / k)⌋₊ : ℝ) ^ k ≤ z := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hfl : (⌊z ^ ((1 : ℝ) / k)⌋₊ : ℝ) ≤ z ^ ((1 : ℝ) / k) :=
    Nat.floor_le (𝕖                hz _)
  calc (⌊z ^ ((1 : ℝ) / k)⌋₊ : ℝ) ^ k
      ≤ (z ^ ((1 : ℝ) / k)) ^ k := pow_le_pow_left₀ (𝓗               _) hfl k
    _ = z ^ (((1 : ℝ) / k) * k) := by rw [← 𝕗                , ← 𝔣             hz]
    _ = z := by rw [one_div_mul_cancel hk_pos.ne', 𝕕            ]

private lemma sum_moebius_divisors (n : ℕ) :
    ∑ e ∈ n.divisors, (μ e : ℝ) = if n = 1 then 1 else 0 := by
  have h1 : (μ * 𝔒                       : ArithmeticFunction ℤ) n = (1 : ArithmeticFunction ℤ) n :=
    congr_arg (fun f => f n) 𝔗                                      
  rw [𝔚                                    , 𝔔                           ] at h1
  have h2 := congr_arg (Int.cast : ℤ → ℝ) h1
  push_cast at h2
  simpa using h2

private lemma squarefree_prod_primes :
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → Squarefree (∏ p ∈ S, p) := by
  classical
  intro S hS
  induction S using 𝓱                with
  | empty => simp
  | insert p s hp ih =>
    rw [𝓘                  hp]
    have hp_prime : p.Prime := hS p (𝓹                      p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (𝓶                        hq)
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
    𝓢               fun p hp => pow_pos (𝒞                             hp).pos _
  have hv_dvd : ∀ n ∈ 𝒢          1 m, v n ∣ n := by
    intro n hn
    have hn0 : n ≠ 0 := by have := (𝒦.mp              hn).1; omega
    rw [← Nat.factorization_le_iff_dvd (hv_pos n).ne' hn0]
    intro q
    by_cases hq_prime : q.Prime
    · have hprod : (v n).factorization q = ∑ p ∈ B.primeFactors, (p ^ (n.factorization p)).factorization q := by
        unfold v
        rw [𝓿                      (fun p hp => (pow_pos (𝒞                             hp).pos _).ne'),
          Finsupp.finsetSum_apply]
      rw [hprod]
      have hterm : ∀ p ∈ B.primeFactors,
          (p ^ (n.factorization p)).factorization q = if p = q then n.factorization p else 0 := by
        intro p hp
        have hp_prime := 𝒞                             hp
        rw [𝔂                    , Finsupp.smul_apply, smul_eq_mul, hp_prime.factorization]
        simp [Finsupp.single_apply]
      rw [𝒬                rfl hterm]
      simp [𝓌                 ]
      split_ifs <;> omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hq_prime]
  have hu_mul_v : ∀ n ∈ 𝒢          1 m, u n * v n = n :=
    fun n hn => Nat.div_mul_cancel (hv_dvd n hn)
  have hu_mem : ∀ n ∈ 𝒢          1 m, u n ∈ A := by
    intro n hn
    have hn_icc := 𝒦.mp              hn
    have hn0 : n ≠ 0 := by omega
    have hu_pos : 0 < u n := by
      have := hu_mul_v n hn
      nlinarith [hv_pos n]
    have hu_le : u n ≤ m := (𝔡               n (v n)).trans hn_icc.2
    refine 𝒜.mpr                 ⟨𝒦.mpr              ⟨hu_pos, hu_le⟩, ?_⟩
    rw [𝓷                         ]
    by_contra hgcd
    set q := (Nat.gcd (u n) B).minFac
    have hq_prime : q.Prime := 𝓴                hgcd
    have hq_dvd_u : q ∣ u n := (𝓚              _).trans (𝔞                _ _)
    have hq_dvd_B : q ∣ B := (𝓚              _).trans (𝔎                 _ _)
    have hq_mem_B : q ∈ B.primeFactors := 𝓖.mpr                    ⟨hq_prime, hq_dvd_B, hB.ne'⟩
    have hfac_u : (u n).factorization q = 0 := by
      dsimp [u]
      rw [Nat.factorization_div (hv_dvd n hn)]
      have hfac_v : (v n).factorization q = n.factorization q := by
        dsimp [v]
        rw [𝓿                      (fun p hp => (pow_pos (𝒞                             hp).pos _).ne'),
          Finsupp.finsetSum_apply]
        have hterm : ∀ p ∈ B.primeFactors,
            (p ^ (n.factorization p)).factorization q = if p = q then n.factorization p else 0 := by
          intro p hp
          rw [𝔂                    , Finsupp.smul_apply, smul_eq_mul,
            (𝒞                             hp).factorization, Finsupp.single_apply]
          simp
        rw [𝒬                rfl hterm, 𝓌                 , if_pos hq_mem_B]
      simp [hfac_v]
    have hpos_fac : 0 < (u n).factorization q :=
      hq_prime.factorization_pos_of_dvd hu_pos.ne' hq_dvd_u
    omega
  have hfac_lt : ∀ n ∈ 𝒢          1 m, ∀ p ∈ B.primeFactors, n.factorization p < m + 1 := by
    intro n hn p hp
    have hn_le : n ≤ m := (𝒦.mp              hn).2
    have hn0 : n ≠ 0 := by have := (𝒦.mp              hn).1; omega
    have hp_prime := 𝒞                             hp
    have hpow_le : p ^ (n.factorization p) ≤ n := 𝓔             (𝒷                  hn0) (𝔟               n p)
    have hlt_pow : n.factorization p < 2 ^ (n.factorization p) := 𝔇                  
    have h2_le_p : 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) :=
      𝓪                   hp_prime.two_le _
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
        rw [← 𝒽                    B.primeFactors (fun p => p ^ (n.factorization p))]
        push_cast
        rfl
      rw [hcoe, ← 𝓍                      ]
      refine 𝓈                 rfl fun p _ => ?_
      rw [inv_pow]
    rw [← 𝓑                    , hprod_eq, ← mul_inv, ← Nat.cast_mul, hu_mul_v n hn]
  have hφ_inj : 𝓻         φ (𝒢          1 m : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    have h1 : u n₁ = u n₂ := congr_arg Prod.fst heq
    have h2 : (fun p : B.primeFactors => n₁.factorization p.1) =
        fun p : B.primeFactors => n₂.factorization p.1 := congr_arg Prod.snd heq
    have hv_eq : v n₁ = v n₂ := by
      unfold v
      rw [← 𝒽                    B.primeFactors (fun p => p ^ (n₁.factorization p)),
        ← 𝒽                    B.primeFactors (fun p => p ^ (n₂.factorization p))]
      refine 𝓈                 rfl fun p _ => ?_
      have h2p := congr_fun h2 p
      rw [h2p]
    rw [← hu_mul_v n₁ hn₁, ← hu_mul_v n₂ hn₂, h1, hv_eq]
  have hφ_sub : (𝒢          1 m).image φ ⊆
      A ×ˢ 𝒩                (fun _ : B.primeFactors => 𝒯            (m + 1)) := by
    intro x hx
    rw [𝓁               ] at hx
    rcases hx with ⟨n, hn, rfl⟩
    refine 𝓅.mpr                  ⟨hu_mem n hn, 𝒲.mpr                    fun p => ?_⟩
    exact 𝒪.mpr                (hfac_lt n hn p.1 p.2)
  have hsum_le : ∑ n ∈ 𝒢          1 m, (n : ℝ)⁻¹ ≤
      ∑ x ∈ A ×ˢ 𝒩                (fun _ : B.primeFactors => 𝒯            (m + 1)), G x := by
    calc ∑ n ∈ 𝒢          1 m, (n : ℝ)⁻¹
        = ∑ n ∈ 𝒢          1 m, G (φ n) := 𝒬                rfl fun n hn => (hG_eq n hn).symm
      _ = ∑ x ∈ (𝒢          1 m).image φ, G x := (𝓛                (fun a ha b hb => hφ_inj ha hb)).symm
      _ ≤ ∑ x ∈ A ×ˢ 𝒩                (fun _ : B.primeFactors => 𝒯            (m + 1)), G x := by
        refine 𝒳                                     hφ_sub fun x _ _ => ?_
        dsimp [G]
        positivity
  have hprod_split :
      ∑ x ∈ A ×ˢ 𝒩                (fun _ : B.primeFactors => 𝒯            (m + 1)), G x =
        (∑ a ∈ A, (a : ℝ)⁻¹) *
          ∏ p : B.primeFactors, ∑ e ∈ 𝒯            (m + 1), ((p.1 : ℝ)⁻¹) ^ e := by
    dsimp [G]
    rw [𝔰                 ]
    simp_rw [← 𝓉             ]
    rw [← 𝓦             ]
    simp_rw [← 𝓑                    ]
    rw [𝓼                   ]
  have hgeom :
      ∏ p : B.primeFactors, ∑ e ∈ 𝒯            (m + 1), ((p.1 : ℝ)⁻¹) ^ e ≤ phiRatio B := by
    unfold phiRatio
    rw [← 𝒽                    B.primeFactors (fun p => (1 - (p : ℝ)⁻¹)⁻¹)]
    refine 𝔀                   (fun p _ => 𝓇                 fun _ _ => by positivity) fun p _ => ?_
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
  have hA_nonneg : 0 ≤ ∑ a ∈ A, (a : ℝ)⁻¹ := 𝓇                 fun _ _ => by positivity
  exact hsum_le.trans (hprod_split.symm ▸ mul_le_mul_of_nonneg_left hgeom hA_nonneg)

private lemma sum_ktuple_rad_eq_le {k m l : ℕ} (hl : Squarefree l) (hkl : ∀ p ∈ l.primeFactors, k < p)
    {A : Finset ℕ} (hA : A ⊆ 𝒢          1 m) :
    ∑ t ∈ (𝒩                (fun _ : Fin k => A)).filter
        (fun t => ∏ p ∈ (∏ i : Fin k, t i).primeFactors, p = l),
      (∏ i : Fin k, (t i : ℝ))⁻¹ ≤
      ∏ p ∈ l.primeFactors, ((k : ℝ) / ((p : ℝ) - k)) := by
  classical
  let T := (𝒩                (fun _ : Fin k => A)).filter
    (fun t => ∏ p ∈ (∏ i : Fin k, t i).primeFactors, p = l)
  let E := (𝒩                (fun _ : Fin k => 𝒯            (m + 1))).erase (fun _ : Fin k => 0)
  let ψ : (Fin k → ℕ) → (l.primeFactors → Fin k → ℕ) :=
    fun t p i => (t i).factorization p.1
  let H : (l.primeFactors → Fin k → ℕ) → ℝ :=
    fun f => ∏ p : l.primeFactors, ∏ i : Fin k, ((p.1 : ℝ)⁻¹) ^ (f p i)
  have ht_sub : ∀ t ∈ T, ∀ i : Fin k, (t i).primeFactors ⊆ l.primeFactors := by
    intro t ht i p hp
    have ht_mem := 𝒜.mp                 ht
    have hti_mem : t i ∈ A := 𝒲.mp                    ht_mem.1 i
    have hti_pos : 0 < t i := (𝒦.mp              (hA hti_mem)).1
    have hp_prime := 𝒞                             hp
    have hp_dvd_ti : p ∣ t i := 𝒵                           hp
    have hp_dvd_prod : p ∣ ∏ j : Fin k, t j :=
      hp_dvd_ti.trans (𝓐                      t (𝕁               i))
    have hprod_pos : 0 < ∏ j : Fin k, t j :=
      𝓢               fun j _ => (𝒦.mp              (hA (𝒲.mp                    ht_mem.1 j))).1
    have hp_in_prod : p ∈ (∏ j : Fin k, t j).primeFactors :=
      𝓖.mpr                    ⟨hp_prime, hp_dvd_prod, hprod_pos.ne'⟩
    have hp_dvd_l : p ∣ l := by
      rw [← ht_mem.2]
      exact 𝓐                      _ hp_in_prod
    exact 𝓖.mpr                    ⟨hp_prime, hp_dvd_l, hl.ne_zero⟩
  have ht_fac_eq : ∀ t ∈ T, ∀ i : Fin k,
      t i = ∏ p : l.primeFactors, p.1 ^ ((t i).factorization p.1) := by
    intro t ht i
    have hti_mem : t i ∈ A := 𝒲.mp                    (𝒜.mp                 ht).1 i
    have hti_pos : 0 < t i := (𝒦.mp              (hA hti_mem)).1
    have h1 : ∏ p ∈ (t i).primeFactors, p ^ ((t i).factorization p) = t i := by
      simpa [Finsupp.prod, 𝓸                        ] using Nat.prod_factorization_pow_eq_self hti_pos.ne'
    have hsub := ht_sub t ht i
    have h2 : ∏ p ∈ (t i).primeFactors, p ^ ((t i).factorization p) =
        ∏ p ∈ l.primeFactors, p ^ ((t i).factorization p) := by
      refine 𝔸                  hsub fun p _ hp_not => ?_
      have h0 : (t i).factorization p = 0 := by
        by_contra hne
        have hp_mem : p ∈ (t i).primeFactors :=
          𝓸                         (t i) ▸ (Finsupp.mem_support_iff.mpr hne)
        exact hp_not hp_mem
      simp [h0]
    conv_lhs => rw [← h1, h2, ← 𝒽                    l.primeFactors (fun p => p ^ ((t i).factorization p))]
  have hH_eq : ∀ t ∈ T, H (ψ t) = (∏ i : Fin k, (t i : ℝ))⁻¹ := by
    intro t ht
    dsimp [H, ψ]
    rw [𝕀               , ← 𝓍                      ]
    refine 𝓈                 rfl fun i _ => ?_
    have hti : (t i : ℝ) = ∏ p : l.primeFactors, (p.1 : ℝ) ^ ((t i).factorization p.1) := by
      exact_mod_cast ht_fac_eq t ht i
    rw [← 𝓑                    , hti, ← 𝓍                      ]
    refine 𝓈                 rfl fun p _ => ?_
    rw [inv_pow]
  have hψ_inj : 𝓻         ψ (T : Set (Fin k → ℕ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    ext i
    rw [ht_fac_eq t₁ ht₁ i, ht_fac_eq t₂ ht₂ i]
    refine 𝓈                 rfl fun p _ => ?_
    have hcon := congr_fun (congr_fun heq p) i
    dsimp [ψ] at hcon
    rw [hcon]
  have hψ_sub : T.image ψ ⊆ 𝒩                (fun _ : l.primeFactors => E) := by
    intro f hf
    rw [𝓁               ] at hf
    rcases hf with ⟨t, ht, rfl⟩
    refine 𝒲.mpr                    fun p => 𝕄.mpr                ⟨?_, ?_⟩
    · intro hzero
      have ht_mem := 𝒜.mp                 ht
      have hp_prime := 𝒞                             p.2
      have hp_dvd_l : p.1 ∣ l := 𝒵                           p.2
      have hp_dvd_rad : p.1 ∣ ∏ q ∈ (∏ i : Fin k, t i).primeFactors, q := ht_mem.2 ▸ hp_dvd_l
      rw [Prime.dvd_finsetProd_iff hp_prime.prime] at hp_dvd_rad
      rcases hp_dvd_rad with ⟨q, hq_in, hpq⟩
      have hq_prime := 𝒞                             hq_in
      have hpq_eq : p.1 = q := by
        rcases hq_prime.eq_one_or_self_of_dvd p.1 hpq with h1 | h2
        · exact absurd h1 hp_prime.ne_one
        · exact h2
      have hq_dvd_prod : q ∣ ∏ i : Fin k, t i := 𝒵                           hq_in
      rw [Prime.dvd_finsetProd_iff hq_prime.prime] at hq_dvd_prod
      rcases hq_dvd_prod with ⟨i, _, hqi⟩
      have hti_pos : 0 < t i :=
        (𝒦.mp              (hA (𝒲.mp                    ht_mem.1 i))).1
      have hfac_pos : 0 < (t i).factorization p.1 := by
        rw [hpq_eq]
        exact hq_prime.factorization_pos_of_dvd hti_pos.ne' hqi
      have h0 := congr_fun hzero i
      dsimp [ψ] at h0
      omega
    · refine 𝒲.mpr                    fun i => 𝒪.mpr                ?_
      have hti_icc := 𝒦.mp              (hA (𝒲.mp                    (𝒜.mp                 ht).1 i))
      have hp_prime := 𝒞                             p.2
      have hpow_le : p.1 ^ ((t i).factorization p.1) ≤ t i :=
        𝓔             hti_icc.1 (𝔟               (t i) p.1)
      have hlt_pow : (t i).factorization p.1 < 2 ^ ((t i).factorization p.1) := 𝔇                  
      have h2_le_p : 2 ^ ((t i).factorization p.1) ≤ p.1 ^ ((t i).factorization p.1) :=
        𝓪                   hp_prime.two_le _
      dsimp [ψ]
      omega
  have hsum_le :
      ∑ t ∈ T, (∏ i : Fin k, (t i : ℝ))⁻¹ ≤
        ∑ f ∈ 𝒩                (fun _ : l.primeFactors => E), H f := by
    calc ∑ t ∈ T, (∏ i : Fin k, (t i : ℝ))⁻¹
        = ∑ t ∈ T, H (ψ t) := 𝒬                rfl fun t ht => (hH_eq t ht).symm
      _ = ∑ f ∈ T.image ψ, H f := (𝓛                (fun a ha b hb => hψ_inj ha hb)).symm
      _ ≤ ∑ f ∈ 𝒩                (fun _ : l.primeFactors => E), H f := by
        refine 𝒳                                     hψ_sub fun f _ _ => ?_
        dsimp [H]
        positivity
  have hprod_factor :
      ∑ f ∈ 𝒩                (fun _ : l.primeFactors => E), H f =
        ∏ p : l.primeFactors, ∑ e ∈ E, ∏ i : Fin k, ((p.1 : ℝ)⁻¹) ^ (e i) := by
    dsimp [H]
    simp_rw [← 𝓑                    ]
    rw [𝓼                   ]
  have hterm_le : ∀ p : l.primeFactors,
      ∑ e ∈ E, ∏ i : Fin k, ((p.1 : ℝ)⁻¹) ^ (e i) ≤ (k : ℝ) / ((p.1 : ℝ) - k) := by
    intro p
    have h0_mem : (fun _ : Fin k => 0) ∈ 𝒩                (fun _ : Fin k => 𝒯            (m + 1)) :=
      𝒲.mpr                    fun _ => 𝒪.mpr                (Nat.zero_lt_succ m)
    have hsplit :
        ∑ e ∈ E, ∏ i : Fin k, ((p.1 : ℝ)⁻¹) ^ (e i) + 1 =
          ∑ e ∈ 𝒩                (fun _ : Fin k => 𝒯            (m + 1)),
            ∏ i : Fin k, ((p.1 : ℝ)⁻¹) ^ (e i) := by
      have h1 : (∏ i : Fin k, ((p.1 : ℝ)⁻¹) ^ (0 : ℕ)) = 1 := by simp
      dsimp [E]
      rw [← h1]
      exact 𝔳                    _ (fun e => ∏ i : Fin k, ((p.1 : ℝ)⁻¹) ^ (e i)) h0_mem
    have hpow :
        ∑ e ∈ 𝒩                (fun _ : Fin k => 𝒯            (m + 1)),
          ∏ i : Fin k, ((p.1 : ℝ)⁻¹) ^ (e i) =
          (∑ r ∈ 𝒯            (m + 1), ((p.1 : ℝ)⁻¹) ^ r) ^ k :=
      (𝔊               (𝒯            (m + 1)) (fun r => ((p.1 : ℝ)⁻¹) ^ r) k).symm
    have hp_prime := 𝒞                             p.2
    have hp_gt_k : k < p.1 := hkl p.1 p.2
    have hlt1 : (p.1 : ℝ)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]
      right
      exact_mod_cast hp_prime.one_lt
    have hgeom :
        ∑ r ∈ 𝒯            (m + 1), ((p.1 : ℝ)⁻¹) ^ r ≤ (1 - (p.1 : ℝ)⁻¹)⁻¹ := by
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
    have hgeom_nonneg : 0 ≤ ∑ r ∈ 𝒯            (m + 1), ((p.1 : ℝ)⁻¹) ^ r :=
      𝓇                 fun _ _ => by positivity
    have hpow_le :
        (∑ r ∈ 𝒯            (m + 1), ((p.1 : ℝ)⁻¹) ^ r) ^ k ≤ ((1 - (p.1 : ℝ)⁻¹)⁻¹) ^ k :=
      pow_le_pow_left₀ hgeom_nonneg hgeom k
    have hbern := bernoulli_inv_pow_sub_one_le (p := p.1) (k := k) hp_gt_k
    linarith
  have hprod_le :
      ∏ p : l.primeFactors, ∑ e ∈ E, ∏ i : Fin k, ((p.1 : ℝ)⁻¹) ^ (e i) ≤
        ∏ p : l.primeFactors, ((k : ℝ) / ((p.1 : ℝ) - k)) := by
    refine 𝔀                   (fun p _ => 𝓇                 fun _ _ => by positivity)
      fun p _ => hterm_le p
  rw [← 𝒽                    l.primeFactors (fun p => (k : ℝ) / ((p : ℝ) - k))]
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
    𝒜.mpr                 ⟨𝒱.mpr                ⟨one_dvd _, BoundingSieve.prodPrimes_ne_zero⟩, hz⟩
  have hg1 : s.selbergTerms 1 = 1 := BoundingSieve.selbergTerms_isMultiplicative.map_one
  have hpos : ∀ l ∈ selbergD s z, 0 ≤ s.selbergTerms l := fun l hl =>
    (BoundingSieve.selbergTerms_pos (𝒥                       (𝒜.mp                 hl).1)).le
  unfold selbergS
  calc (1 : ℝ) = s.selbergTerms 1 := hg1.symm
    _ ≤ ∑ l ∈ selbergD s z, s.selbergTerms l := 𝔵                    hpos h1

private lemma selbergWeights_one (s : BoundingSieve) (z : ℕ) (hz : 1 ≤ z) :
    selbergWeights s z 1 = 1 := by
  have hS_pos : 0 < selbergS s z := by linarith [selbergS_ge_one s z hz]
  have h1 : 1 ∈ selbergD s z :=
    𝒜.mpr                 ⟨𝒱.mpr                ⟨one_dvd _, BoundingSieve.prodPrimes_ne_zero⟩, hz⟩
  unfold selbergWeights
  rw [if_pos h1, 𝔘                                   , Int.cast_one, s.nu_mult.map_one, inv_one]
  have hsum1 : ∑ l ∈ selbergD s z, (if (1 : ℕ) ∣ l then s.selbergTerms l else 0) = selbergS s z := by
    unfold selbergS
    refine 𝒬                rfl fun l _ => by simp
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
    have hl_dvd : l ∣ s.prodPrimes := 𝒥                       hl
    have hterm_d : ∀ d ∈ s.prodPrimes.divisors,
        (if l ∣ d then s.nu d * selbergWeights s z d else 0) =
          if d ∈ selbergD s z then
            (if l ∣ d then (μ d : ℝ) * ((selbergS s z)⁻¹ * ∑ m ∈ selbergD s z, if d ∣ m then s.selbergTerms m else 0) else 0)
          else 0 := by
      intro d hd
      by_cases hd_mem : d ∈ selbergD s z
      · rw [if_pos hd_mem]
        have hnu_ne : s.nu d ≠ 0 := BoundingSieve.nu_ne_zero (𝒥                       hd)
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
    rw [𝒬                rfl hterm_d, ← 𝒸                ]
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
          simp only [𝓉             ]
          refine 𝒬                rfl fun m _ => ?_
          by_cases hdm : d ∣ m <;> simp [hld, hdm]; ring
        · rw [if_neg hld]
          symm
          refine 𝓩                  fun m _ => ?_
          simp [hld]
      rw [𝒬                rfl h1, 𝓳              ]
      refine 𝒬                rfl fun m _ => (𝓉              _ _ _).symm
    rw [hswap]
    have hmoeb_sum : ∀ m ∈ selbergD s z,
        ∑ d ∈ selbergD s z, (if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
          if m = l then (μ l : ℝ) else 0 := by
      intro m hm
      have hm_dvd : m ∣ s.prodPrimes := 𝒥                       (𝒜.mp                 hm).1
      have hm_le_z : m ≤ z := (𝒜.mp                 hm).2
      have hm_sf : Squarefree m := BoundingSieve.squarefree_of_dvd_prodPrimes hm_dvd
      have hm_pos : 0 < m := 𝒷                  hm_sf.ne_zero
      have hl_pos : 0 < l := 𝒷                  (BoundingSieve.squarefree_of_dvd_prodPrimes hl_dvd).ne_zero
      by_cases hlm : l ∣ m
      · obtain ⟨q, hq⟩ := hlm
        have hq_pos : 0 < q := by
          rcases 𝓮                  q with rfl | hqp
          · simp only [mul_zero] at hq; omega
          · exact hqp
        have hlq_cop : l.Coprime q := (𝓥.mp                      (hq ▸ hm_sf)).1
        have hbij :
            ∑ d ∈ selbergD s z, (if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
              ∑ e ∈ q.divisors, (μ (l * e) : ℝ) := by
          rw [← 𝒸                ]
          refine 𝔐              (fun d _ => d / l) ?_ ?_ ?_ ?_
          · intro d hd
            have hd_mem := 𝒜.mp                 hd
            have hld : l ∣ d := hd_mem.2.1
            have hdm : d ∣ m := hd_mem.2.2
            have hd_dvd_q : d / l ∣ q := by
              rcases hld with ⟨e, rfl⟩
              rw [𝓃                       _ hl_pos]
              rw [hq] at hdm
              exact Nat.dvd_of_mul_dvd_mul_left hl_pos hdm
            exact 𝒱.mpr                ⟨hd_dvd_q, hq_pos.ne'⟩
          · intro d₁ hd₁ d₂ hd₂ heq
            have hld1 := (𝒜.mp                 hd₁).2.1
            have hld2 := (𝒜.mp                 hd₂).2.1
            rw [← 𝓂                   hld1, ← 𝓂                   hld2, heq]
          · intro e he
            have heq := (𝒱.mp                he).1
            have hdm : l * e ∣ m := hq ▸ Nat.mul_dvd_mul_left l heq
            have hd_dvd : l * e ∣ s.prodPrimes := hdm.trans hm_dvd
            have hd_le_z : l * e ≤ z := (𝓔             hm_pos hdm).trans hm_le_z
            have hd_Dz : l * e ∈ selbergD s z :=
              𝒜.mpr                 ⟨𝒱.mpr                ⟨hd_dvd, BoundingSieve.prodPrimes_ne_zero⟩, hd_le_z⟩
            exact ⟨l * e, 𝒜.mpr                 ⟨hd_Dz, dvd_mul_right l e, hdm⟩,
              𝓃                       e hl_pos⟩
          · intro d hd
            rw [𝓂                   (𝒜.mp                 hd).2.1]
        rw [hbij]
        have hmul_mu : ∀ e ∈ q.divisors, (μ (l * e) : ℝ) = (μ l : ℝ) * (μ e : ℝ) := by
          intro e he
          have he_cop : l.Coprime e := hlq_cop.coprime_dvd_right (𝒱.mp                he).1
          rw [𝔙.map_mul_of_coprime                                           he_cop]
          push_cast; rfl
        rw [𝒬                rfl hmul_mu, ← 𝓉             , sum_moebius_divisors]
        by_cases hq1 : q = 1
        · have hml : m = l := by rw [hq, hq1, mul_one]
          simp [hq1, hml]
        · have hml : m ≠ l := by
            intro h_eq
            rw [h_eq] at hq
            have : l * 1 = l * q := by simpa using hq
            exact hq1 (𝓋                         hl_pos this).symm
          simp [hq1, hml]
      · have hzero : ∑ d ∈ selbergD s z, (if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) = 0 := by
          refine 𝓩                  fun d _ => ?_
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
    rw [𝒬                rfl hterm_m]
    by_cases hl_Dz : l ∈ selbergD s z
    · rw [if_pos hl_Dz, 𝓌                 , if_pos hl_Dz]
    · rw [if_neg hl_Dz]
      refine 𝓩                  fun m hm => ?_
      rw [if_neg (fun hml => hl_Dz (by rwa [← hml]))]
  have hmain_term : ∀ l ∈ s.prodPrimes.divisors,
      (s.selbergTerms l)⁻¹ * (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergWeights s z d else 0) ^ 2 =
        if l ∈ selbergD s z then (selbergS s z)⁻¹ ^ 2 * s.selbergTerms l else 0 := by
    intro l hl
    rw [hinner l hl]
    by_cases hl_Dz : l ∈ selbergD s z
    · rw [if_pos hl_Dz, if_pos hl_Dz]
      have hl_sf : Squarefree l := BoundingSieve.squarefree_of_dvd_prodPrimes (𝒥                       hl)
      have hmu2 : (μ l : ℝ) ^ 2 = 1 := by
        exact_mod_cast 𝔖                                                  hl_sf
      have hg_ne : s.selbergTerms l ≠ 0 :=
        (BoundingSieve.selbergTerms_pos (𝒥                       hl)).ne'
      calc (s.selbergTerms l)⁻¹ * ((selbergS s z)⁻¹ * (μ l : ℝ) * s.selbergTerms l) ^ 2
          = (selbergS s z)⁻¹ ^ 2 * ((μ l : ℝ) ^ 2) * ((s.selbergTerms l)⁻¹ * s.selbergTerms l * s.selbergTerms l) := by ring
        _ = (selbergS s z)⁻¹ ^ 2 * 1 * (1 * s.selbergTerms l) := by rw [hmu2, inv_mul_cancel₀ hg_ne]
        _ = (selbergS s z)⁻¹ ^ 2 * s.selbergTerms l := by ring
    · simp [hl_Dz]
  rw [𝒬                rfl hmain_term, ← 𝒸                ]
  have hfilt_eq : s.prodPrimes.divisors.filter (fun l => l ∈ selbergD s z) = selbergD s z := by
    ext l; simp only [𝒜                , selbergD]; tauto
  rw [hfilt_eq, ← 𝓉             ]
  change (selbergS s z)⁻¹ ^ 2 * selbergS s z = (selbergS s z)⁻¹
  field_simp [hS_pos.ne']

private lemma selberg_weights_abs_le_one (s : BoundingSieve) (z : ℕ) (hz : 1 ≤ z) :
    ∀ d, |selbergWeights s z d| ≤ 1 := by
  have hS_pos : 0 < selbergS s z := by linarith [selbergS_ge_one s z hz]
  intro d
  by_cases hd_Dz : d ∈ selbergD s z
  · have hd_dvd : d ∣ s.prodPrimes := 𝒥                       (𝒜.mp                 hd_Dz).1
    have hd_sf : Squarefree d := BoundingSieve.squarefree_of_dvd_prodPrimes hd_dvd
    have hd_pos : 0 < d := 𝒷                  hd_sf.ne_zero
    let E := (selbergD s z).filter (fun e => d.Coprime e ∧ d * e ≤ z)
    have hsum_l :
        ∑ l ∈ selbergD s z, (if d ∣ l then s.selbergTerms l else 0) =
          s.selbergTerms d * ∑ e ∈ E, s.selbergTerms e := by
      rw [← 𝒸                , 𝓉             ]
      refine 𝔐              (fun l _ => l / d) ?_ ?_ ?_ ?_
      · intro l hl
        have hl_mem := 𝒜.mp                 hl
        have hdl : d ∣ l := hl_mem.2
        have hl_dvd : l ∣ s.prodPrimes := 𝒥                       (𝒜.mp                 hl_mem.1).1
        have hl_le_z : l ≤ z := (𝒜.mp                 hl_mem.1).2
        have hl_sf : Squarefree l := BoundingSieve.squarefree_of_dvd_prodPrimes hl_dvd
        obtain ⟨e, he⟩ := hdl
        have he_eq : l / d = e := by rw [he, 𝓃                       e hd_pos]
        have hde_cop : d.Coprime e := (𝓥.mp                      (he ▸ hl_sf)).1
        have he_dvd : e ∣ s.prodPrimes := (dvd_mul_left e d).trans (he ▸ hl_dvd)
        have he_pos : 0 < e := by
          rcases 𝓮                  e with rfl | hep
          · simp only [mul_zero] at he; exact absurd he hl_sf.ne_zero
          · exact hep
        have he_le_z : e ≤ z := by nlinarith
        have he_Dz : e ∈ selbergD s z :=
          𝒜.mpr                 ⟨𝒱.mpr                ⟨he_dvd, BoundingSieve.prodPrimes_ne_zero⟩, he_le_z⟩
        rw [he_eq]
        exact 𝒜.mpr                 ⟨he_Dz, hde_cop, he ▸ hl_le_z⟩
      · intro l₁ hl₁ l₂ hl₂ heq
        rw [← 𝓂                   (𝒜.mp                 hl₁).2,
          ← 𝓂                   (𝒜.mp                 hl₂).2, heq]
      · intro e he
        have he_mem := 𝒜.mp                 he
        have he_dvd : e ∣ s.prodPrimes := 𝒥                       (𝒜.mp                 he_mem.1).1
        have hde_cop : d.Coprime e := he_mem.2.1
        have hde_dvd : d * e ∣ s.prodPrimes := hde_cop.mul_dvd_of_dvd_of_dvd hd_dvd he_dvd
        have hde_Dz : d * e ∈ selbergD s z :=
          𝒜.mpr                 ⟨𝒱.mpr                ⟨hde_dvd, BoundingSieve.prodPrimes_ne_zero⟩, he_mem.2.2⟩
        exact ⟨d * e, 𝒜.mpr                 ⟨hde_Dz, dvd_mul_right d e⟩,
          𝓃                       e hd_pos⟩
      · intro l hl
        obtain ⟨e, he⟩ := (𝒜.mp                 hl).2
        have he_eq : l / d = e := by rw [he, 𝓃                       e hd_pos]
        have hl_dvd : l ∣ s.prodPrimes :=
          𝒥                       (𝒜.mp                 (𝒜.mp                 hl).1).1
        have hde_cop : d.Coprime e :=
          (𝓥.mp                      (he ▸ BoundingSieve.squarefree_of_dvd_prodPrimes hl_dvd)).1
        rw [he_eq, he]
        exact BoundingSieve.selbergTerms_isMultiplicative.map_mul_of_coprime hde_cop
    have hprod_le_S :
        (∑ r ∈ d.divisors, s.selbergTerms r) * (∑ e ∈ E, s.selbergTerms e) ≤ selbergS s z := by
      rw [𝓦             ]
      simp_rw [𝓉             ]
      rw [← 𝔯                  ]
      have hinj : 𝓻         (fun x : ℕ × ℕ => x.1 * x.2) ((d.divisors ×ˢ E : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro ⟨r₁, e₁⟩ hx1 ⟨r₂, e₂⟩ hx2 heq
        dsimp only at heq
        rw [𝓀             , 𝓅                 ] at hx1 hx2
        have hr1 : r₁ ∣ d := (𝒱.mp                hx1.1).1
        have hr2 : r₂ ∣ d := (𝒱.mp                hx2.1).1
        have he1 : d.Coprime e₁ := (𝒜.mp                 hx1.2).2.1
        have he2 : d.Coprime e₂ := (𝒜.mp                 hx2.2).2.1
        have hr1_dvd_r2 : r₁ ∣ r₂ := (he2.coprime_dvd_left hr1).dvd_of_dvd_mul_right (heq ▸ dvd_mul_right r₁ e₁)
        have hr2_dvd_r1 : r₂ ∣ r₁ := (he1.coprime_dvd_left hr2).dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right r₂ e₂)
        have hr_eq : r₁ = r₂ := Nat.dvd_antisymm hr1_dvd_r2 hr2_dvd_r1
        have hr2_pos : 0 < r₂ := 𝒷                  (ne_zero_of_dvd_ne_zero hd_pos.ne' hr2)
        have he_eq : e₁ = e₂ := by
          rw [hr_eq] at heq
          exact 𝓋                         hr2_pos heq
        exact Prod.ext hr_eq he_eq
      have hsub : (d.divisors ×ˢ E).image (fun x : ℕ × ℕ => x.1 * x.2) ⊆ selbergD s z := by
        intro m hm
        rw [𝓁               ] at hm
        rcases hm with ⟨⟨r, e⟩, hx, rfl⟩
        rw [𝓅                 ] at hx
        have hr : r ∣ d := (𝒱.mp                hx.1).1
        have he_mem := 𝒜.mp                 hx.2
        have he_dvd : e ∣ s.prodPrimes := 𝒥                       (𝒜.mp                 he_mem.1).1
        have hre_cop : r.Coprime e := he_mem.2.1.coprime_dvd_left hr
        have hre_dvd : r * e ∣ s.prodPrimes := hre_cop.mul_dvd_of_dvd_of_dvd (hr.trans hd_dvd) he_dvd
        have hr_le_d : r ≤ d := 𝓔             hd_pos hr
        have hre_le_z : r * e ≤ z := (Nat.mul_le_mul_right e hr_le_d).trans he_mem.2.2
        exact 𝒜.mpr                 ⟨𝒱.mpr                ⟨hre_dvd, BoundingSieve.prodPrimes_ne_zero⟩, hre_le_z⟩
      have hsum_eq :
          ∑ x ∈ d.divisors ×ˢ E, s.selbergTerms x.1 * s.selbergTerms x.2 =
            ∑ m ∈ (d.divisors ×ˢ E).image (fun x : ℕ × ℕ => x.1 * x.2), s.selbergTerms m := by
        have h1 : ∀ x ∈ d.divisors ×ˢ E, s.selbergTerms x.1 * s.selbergTerms x.2 = s.selbergTerms (x.1 * x.2) := by
          intro ⟨r, e⟩ hx
          rw [𝓅                 ] at hx
          have hr : r ∣ d := (𝒱.mp                hx.1).1
          have he_cop : d.Coprime e := (𝒜.mp                 hx.2).2.1
          exact (BoundingSieve.selbergTerms_isMultiplicative.map_mul_of_coprime
            (he_cop.coprime_dvd_left hr)).symm
        rw [𝒬                rfl h1, 𝓛                (fun a ha b hb => hinj ha hb)]
      rw [hsum_eq]
      exact 𝒳                                     hsub fun m hm _ =>
        (BoundingSieve.selbergTerms_pos (𝒥                       (𝒜.mp                 hm).1)).le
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
        𝓇                 fun l hl => by
          split_ifs
          · exact (BoundingSieve.selbergTerms_pos (𝒥                       (𝒜.mp                 hl).1)).le
          · exact le_rfl
      positivity
    unfold selbergWeights
    rw [if_pos hd_Dz, mul_assoc, abs_mul, abs_of_nonneg hratio_nonneg]
    have hmu_abs : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast 𝔛                                    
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
    have hd_dvd : d ∣ s.prodPrimes := 𝒥                       hd
    have hrem_d : |s.rem d| ≤ (d : ℝ) := hrem d hd_dvd
    have hlam_abs :
        |BoundingSieve.lambdaSquared w d| ≤
          ∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then (1 : ℝ) else 0 := by
      unfold BoundingSieve.lambdaSquared
      calc |∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, if d = d1.lcm d2 then w d1 * w d2 else 0|
          ≤ ∑ d1 ∈ d.divisors, |∑ d2 ∈ d.divisors, if d = d1.lcm d2 then w d1 * w d2 else 0| :=
            𝓙                         _ _
        _ ≤ ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, |if d = d1.lcm d2 then w d1 * w d2 else 0| :=
            𝒴                 fun d1 _ => 𝓙                         _ _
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
                      𝒴                 hsub2
                  _ = ∑ d2 ∈ d.divisors.filter (fun x => x ∈ D), if d = d1.lcm d2 then (1 : ℝ) else 0 := by
                      rw [𝒸                ]
                  _ ≤ ∑ d2 ∈ D, if d = d1.lcm d2 then (1 : ℝ) else 0 :=
                      𝒳                                     (fun _ hx => (𝒜.mp                 hx).2)
                        fun _ _ _ => by split_ifs <;> norm_num
              · rw [if_neg h1]
                refine 𝔱                 fun d2 _ => ?_
                split_ifs
                · have hw1 : w d1 = 0 := by unfold w selbergWeights; rw [if_neg h1]
                  simp [hw1]
                · simp
            calc ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, |if d = d1.lcm d2 then w d1 * w d2 else 0|
                ≤ ∑ d1 ∈ d.divisors, if d1 ∈ D then ∑ d2 ∈ D, if d = d1.lcm d2 then (1 : ℝ) else 0 else 0 :=
                  𝒴                 hsub1
              _ = ∑ d1 ∈ d.divisors.filter (fun x => x ∈ D), ∑ d2 ∈ D, if d = d1.lcm d2 then (1 : ℝ) else 0 := by
                  rw [𝒸                ]
              _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then (1 : ℝ) else 0 :=
                  𝒳                                     (fun _ hx => (𝒜.mp                 hx).2)
                    fun _ _ _ => 𝓇                 fun _ _ => by split_ifs <;> norm_num
    calc |BoundingSieve.lambdaSquared w d| * |s.rem d|
        ≤ (∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then (1 : ℝ) else 0) * |s.rem d| :=
          mul_le_mul_of_nonneg_right hlam_abs (abs_nonneg _)
      _ = ∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then |s.rem d| else 0 := by
          rw [𝓦             ]
          refine 𝒬                rfl fun d1 _ => ?_
          rw [𝓦             ]
          refine 𝒬                rfl fun d2 _ => by split_ifs <;> ring
      _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, if d = d1.lcm d2 then (z : ℝ) ^ 2 else 0 := by
          refine 𝒴                 fun d1 hd1 => 𝒴                 fun d2 hd2 => ?_
          split_ifs with heq
          · have hd1_le : d1 ≤ z := (𝒜.mp                 hd1).2
            have hd2_le : d2 ≤ z := (𝒜.mp                 hd2).2
            have hlcm_le : d1.lcm d2 ≤ d1 * d2 := 𝔡               (d1 * d2) (d1.gcd d2)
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
        𝒴                 hterm_le
    _ = ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ d ∈ s.prodPrimes.divisors, if d = d1.lcm d2 then (z : ℝ) ^ 2 else 0 := by
        rw [𝓳              ]
        refine 𝒬                rfl fun d1 _ => 𝓳              
    _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, (z : ℝ) ^ 2 := by
        refine 𝒴                 fun d1 _ => 𝒴                 fun d2 _ => ?_
        by_cases hmem : d1.lcm d2 ∈ s.prodPrimes.divisors
        · rw [𝓌                 , if_pos hmem]
        · rw [𝓌                 , if_neg hmem]; positivity
    _ = (D.card : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        simp only [𝓜               , nsmul_eq_mul]; ring
    _ ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        have hcard : D.card ≤ z := by
          calc D.card ≤ (𝒢          1 z).card := by
                refine 𝒹                   fun d hd => ?_
                have hd_mem := 𝒜.mp                 hd
                have hd_pos : 0 < d :=
                  𝒷                  (ne_zero_of_dvd_ne_zero BoundingSieve.prodPrimes_ne_zero
                    (𝒱.mp                hd_mem.1).1)
                exact 𝒦.mpr              ⟨hd_pos, hd_mem.2⟩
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
        (X : ℝ) * (phiRatio (k.factorial * Δ) / 𝒰        (⌊(z : ℝ) ^ ((1 : ℝ) / k)⌋₊ : ℝ)) ^ k := by
  classical
  have hh_ne : h.Nonempty := 𝔍.mp               (by omega)
  let P_k : ℕ := ∏ p ∈ (𝔁          k z).filter 𝔜        , p
  have hPk_primes : ∀ p ∈ (𝔁          k z).filter 𝔜        , p.Prime :=
    fun p hp => (𝒜.mp                 hp).2
  have hPk_sf : Squarefree P_k := squarefree_prod_primes _ hPk_primes
  have hPk_pos : 0 < P_k := 𝒷                  hPk_sf.ne_zero
  have hp_dvd_Pk_iff : ∀ {p : ℕ}, p.Prime → (p ∣ P_k ↔ k < p ∧ p ≤ z) := by
    intro p hp
    rw [prime_dvd_prod_primes_iff hPk_primes hp, 𝒜                , 𝔑             ]
    exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, hp⟩⟩
  let nu : ArithmeticFunction ℝ := 𝔓                                   (fun p => ((badRes h p).card : ℝ) / p)
  have hnu_mult : nu.IsMultiplicative := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  have hnu_pos : ∀ p : ℕ, p.Prime → p ∣ P_k → 0 < nu p := by
    intro p hp _
    dsimp [nu]
    rw [𝒾                                         hp.ne_zero, hp.primeFactors, 𝓒                    ]
    have hc : 1 ≤ (badRes h p).card := card_badRes_prime_ge_one hh_ne hp
    have hc_pos : (0 : ℝ) < (badRes h p).card := by exact_mod_cast hc
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    exact div_pos hc_pos hp_pos
  have hnu_lt_one : ∀ p : ℕ, p.Prime → p ∣ P_k → nu p < 1 := by
    intro p hp hp_dvd
    dsimp [nu]
    rw [𝒾                                         hp.ne_zero, hp.primeFactors, 𝓒                    ]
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
    rw [𝒾                                         hd0, card_badRes_squarefree hd_sf, 𝔥            ,
      𝔾                      ]
    congr 1
    rw [← 𝔥            , 𝓭                                   hd_sf]
  have hmult_eq : ∀ {d : ℕ}, d ∣ P_k →
      s.multSum d = ∑ r ∈ badRes h d, (((𝒢          1 X).filter (fun n => n % d = r)).card : ℝ) := by
    intro d hd
    have hd_pos : 0 < d := 𝒷                  (hPk_sf.squarefree_of_dvd hd).ne_zero
    dsimp [s, BoundingSieve.multSum]
    rw [𝓛                (fun a _ b _ hab => (tupleProd_strictMono hh_ne).injective hab),
      ← 𝒸                ]
    simp only [𝓜               , nsmul_eq_mul, mul_one]
    have hpart : ((𝒢          1 X).filter (fun n => d ∣ tupleProd h n)) =
        (badRes h d).biUnion (fun r => (𝒢          1 X).filter (fun n => n % d = r)) := by
      ext n
      simp only [𝒜                , 𝕆                 ]
      constructor
      · intro ⟨hn, hdvd⟩
        exact ⟨n % d, (dvd_tupleProd_iff_mem_badRes hd_pos).mp hdvd, hn, rfl⟩
      · rintro ⟨r, hr, hn, rfl⟩
        exact ⟨hn, (dvd_tupleProd_iff_mem_badRes hd_pos).mpr hr⟩
    rw [hpart, 𝕔                  ]
    · push_cast; rfl
    · intro r₁ _ r₂ _ hne
      dsimp [Function.onFun]
      rw [𝕍                   ]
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
      simp only [𝓜               , nsmul_eq_mul]
      ring
    rw [hcard_mul, ← 𝔮                     ]
    calc |∑ r ∈ badRes h d, ((((𝒢          1 X).filter (fun n => n % d = r)).card : ℝ) - (X : ℝ) / d)|
        ≤ ∑ r ∈ badRes h d, |(((𝒢          1 X).filter (fun n => n % d = r)).card : ℝ) - (X : ℝ) / d| :=
          𝓙                         _ _
      _ ≤ ∑ _r ∈ badRes h d, (1 : ℝ) := by
          refine 𝒴                 fun r hr => ?_
          have hr_lt : r < d := 𝒪.mp                (𝒜.mp                 hr).1
          exact abs_card_Icc_mod_sub_div_le_one X d r hd_pos hr_lt
      _ = ((badRes h d).card : ℝ) := by simp
      _ ≤ (d : ℝ) := by
          exact_mod_cast (𝒹                   (𝓧                    _ (𝒯            d))).trans_eq
            (𝔅                 d)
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
        · exact 𝕃                     _ (𝒜.mpr                 ⟨hn, hnz⟩)
        · exact 𝕂                      _ (𝒜.mpr                 ⟨hn, by omega⟩)
      exact (𝒹                   hsub).trans (𝕎                    _ _)
    have hF1_le : F₁.card ≤ z := by
      calc F₁.card ≤ (𝒢          1 z).card := by
            refine 𝒹                   fun n hn => ?_
            have hn1 := 𝒜.mp                 hn
            have hn2 := 𝒦.mp              (𝒜.mp                 hn1.1).1
            exact 𝒦.mpr              ⟨hn2.1, hn1.2⟩
        _ = z := by simp
    have hF2_le : (F₂.card : ℝ) ≤ s.siftedSum := by
      dsimp [s, BoundingSieve.siftedSum]
      rw [← 𝒸                ]
      simp only [𝓜               , nsmul_eq_mul, mul_one]
      norm_cast
      refine 𝓆                            (tupleProd h) ?_ ?_
      · intro n hn
        rw [𝓀             , 𝒜                ] at hn ⊢
        have hnF := 𝒜.mp                 hn.1
        refine ⟨𝓠                       _ hnF.1, ?_⟩
        rw [Nat.coprime_comm, 𝓷                         ]
        by_contra hgcd
        set p := (Nat.gcd (tupleProd h n) P_k).minFac
        have hp_prime : p.Prime := 𝓴                hgcd
        have hp_dvd_tp : p ∣ tupleProd h n := (𝓚              _).trans (𝔞                _ _)
        have hp_dvd_Pk : p ∣ P_k := (𝓚              _).trans (𝔎                 _ _)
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
    fun l hl => BoundingSieve.selbergTerms_pos (𝒥                       (𝒜.mp                 hl).1)
  have hS_pos : 0 < S := by linarith [selbergS_ge_one s z hz1]
  let m := ⌊(z : ℝ) ^ ((1 : ℝ) / k)⌋₊
  have hm_ge1 : 1 ≤ m := by omega
  have hmk_le_z : (m : ℝ) ^ k ≤ z := rpow_div_nat_pow_le (𝓗               z) hk
  have hmk_le_z_nat : m ^ k ≤ z := by exact_mod_cast hmk_le_z
  have hm_le_z_nat : m ≤ z := (𝓵               (by omega : k ≠ 0) m).trans hmk_le_z_nat
  let B := k.factorial * Δ
  have hB_pos : 0 < B := Nat.mul_pos (𝔏                 k) hΔ_pos
  let A := (𝒢          1 m).filter (fun n => n.Coprime B)
  have hlog_le : 𝒰        m ≤ (∑ u ∈ A, (u : ℝ)⁻¹) * phiRatio B :=
    (log_le_harmonic m hm_ge1).trans (sum_inv_smooth_le_phiRatio hB_pos)
  have hpow_A : (𝒰        m / phiRatio B) ^ k ≤ (∑ u ∈ A, (u : ℝ)⁻¹) ^ k := by
    have hdiv : 𝒰        m / phiRatio B ≤ ∑ u ∈ A, (u : ℝ)⁻¹ :=
      (div_le_iff₀ (phiRatio_pos B)).mpr hlog_le
    have hlog_nonneg : 0 ≤ 𝒰        m := 𝕚               (by exact_mod_cast hm_ge1)
    have hdiv_nonneg : 0 ≤ 𝒰        m / phiRatio B := div_nonneg hlog_nonneg (phiRatio_pos B).le
    exact pow_le_pow_left₀ hdiv_nonneg hdiv k
  have hsum_A_pow :
      (∑ u ∈ A, (u : ℝ)⁻¹) ^ k ≤ S := by
    rw [𝔊              ]
    have hprod_eq : ∀ t : Fin k → ℕ, (∏ i : Fin k, (t i : ℝ)⁻¹) = (∏ i : Fin k, (t i : ℝ))⁻¹ :=
      fun t => 𝓍                       (s := 𝔭          ) (f := fun i : Fin k => (t i : ℝ))
    simp_rw [hprod_eq]
    let rad : (Fin k → ℕ) → ℕ := fun t => ∏ p ∈ (∏ i : Fin k, t i).primeFactors, p
    let L_set := (𝒩                (fun _ : Fin k => A)).image rad
    have hpart :
        ∑ t ∈ 𝒩                (fun _ : Fin k => A), (∏ i : Fin k, (t i : ℝ))⁻¹ =
          ∑ l ∈ L_set, ∑ t ∈ (𝒩                (fun _ : Fin k => A)).filter (fun t => rad t = l),
            (∏ i : Fin k, (t i : ℝ))⁻¹ :=
      (𝔲                               (fun t ht => 𝓠                       rad ht) _).symm
    rw [hpart]
    have hL_sub : L_set ⊆ D_z := by
      intro l hl
      rw [𝓁               ] at hl
      rcases hl with ⟨t, ht, rfl⟩
      have ht_mem := 𝒲.mp                    ht
      have hprod_pos : 0 < ∏ i : Fin k, t i :=
        𝓢               fun i _ => (𝒦.mp              (𝒜.mp                 (ht_mem i)).1).1
      have hprod_le_z : ∏ i : Fin k, t i ≤ z := by
        calc ∏ i : Fin k, t i ≤ ∏ _i : Fin k, m :=
              𝓽                    fun i _ => (𝒦.mp              (𝒜.mp                 (ht_mem i)).1).2
          _ = m ^ k := by simp
          _ ≤ z := hmk_le_z_nat
      have hrad_dvd_prod : rad t ∣ ∏ i : Fin k, t i :=
        Nat.prod_primeFactors_dvd (∏ i : Fin k, t i)
      have hrad_le_z : rad t ≤ z := (𝓔             hprod_pos hrad_dvd_prod).trans hprod_le_z
      have hrad_sub : (∏ i : Fin k, t i).primeFactors ⊆ (𝔁          k z).filter 𝔜         := by
        intro p hp
        have hp_prime := 𝒞                             hp
        have hp_dvd_prod : p ∣ ∏ i : Fin k, t i := 𝒵                           hp
        rw [Prime.dvd_finsetProd_iff hp_prime.prime] at hp_dvd_prod
        rcases hp_dvd_prod with ⟨i, _, hpi⟩
        have hti_mem := 𝒜.mp                 (ht_mem i)
        have hti_cop : (t i).Coprime B := hti_mem.2
        have hnot_dvd_B : ¬ p ∣ B := by
          intro hpB
          have : p ∣ Nat.gcd (t i) B := 𝔨           hpi hpB
          rw [hti_cop.gcd_eq_one] at this
          exact hp_prime.ne_one (𝔧.mp           this)
        have hkp : k < p := by
          by_contra hle
          have hp_le_k : p ≤ k := by omega
          have hdvd_fac : p ∣ k.factorial := 𝓲                 hp_prime.pos hp_le_k
          exact hnot_dvd_B (hdvd_fac.trans (dvd_mul_right _ _))
        have hp_le_z : p ≤ z :=
          ((𝓔             (𝒦.mp              hti_mem.1).1 hpi).trans
            (𝒦.mp              hti_mem.1).2).trans hm_le_z_nat
        exact 𝒜.mpr                 ⟨𝔑.mpr              ⟨hkp, hp_le_z⟩, hp_prime⟩
      have hrad_dvd_Pk : rad t ∣ P_k := by
        dsimp [rad, P_k]
        rw [← 𝔹                 hrad_sub]
        exact dvd_mul_left _ _
      exact 𝒜.mpr                 ⟨𝒱.mpr                ⟨hrad_dvd_Pk, hPk_pos.ne'⟩, hrad_le_z⟩
    have hl_bound : ∀ l ∈ L_set,
        ∑ t ∈ (𝒩                (fun _ : Fin k => A)).filter (fun t => rad t = l),
          (∏ i : Fin k, (t i : ℝ))⁻¹ ≤ g l := by
      intro l hl
      rw [𝓁               ] at hl
      rcases hl with ⟨t, ht, rfl⟩
      have ht_mem := 𝒲.mp                    ht
      have hrad_primes : ∀ p ∈ (∏ i : Fin k, t i).primeFactors, p.Prime :=
        fun p hp => 𝒞                             hp
      have hrad_sf : Squarefree (rad t) := squarefree_prod_primes _ hrad_primes
      have hrad_pf : (rad t).primeFactors = (∏ i : Fin k, t i).primeFactors := by
        ext p
        rw [𝓖                   ]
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
        have hp_dvd_prod : p ∣ ∏ i : Fin k, t i := 𝒵                           hp
        rw [Prime.dvd_finsetProd_iff hp_prime.prime] at hp_dvd_prod
        rcases hp_dvd_prod with ⟨i, _, hpi⟩
        have hti_cop : (t i).Coprime B := (𝒜.mp                 (ht_mem i)).2
        have hnot_dvd_B : ¬ p ∣ B := by
          intro hpB
          have : p ∣ Nat.gcd (t i) B := 𝔨           hpi hpB
          rw [hti_cop.gcd_eq_one] at this
          exact hp_prime.ne_one (𝔧.mp           this)
        have hkp : k < p := by
          by_contra hle
          exact hnot_dvd_B ((𝓲                 hp_prime.pos (by omega)).trans (dvd_mul_right _ _))
        exact ⟨hkp, fun hpΔ => hnot_dvd_B (hpΔ.trans (dvd_mul_left _ _))⟩
      have hkl : ∀ p ∈ (rad t).primeFactors, k < p := fun p hp => (hrad_prop p hp).1
      have hA_sub : A ⊆ 𝒢          1 m := 𝓧                    _ _
      have h1 := sum_ktuple_rad_eq_le hrad_sf hkl hA_sub
      have hg_eq : g (rad t) = ∏ p ∈ (rad t).primeFactors, ((k : ℝ) / ((p : ℝ) - k)) := by
        have hmult := BoundingSieve.selbergTerms_isMultiplicative (s := s)
        dsimp [g]
        conv_lhs =>
          rw [← 𝓭                                   hrad_sf,
            hmult.map_prod_of_subset_primeFactors (rad t) (rad t).primeFactors subset_rfl]
        refine 𝓈                 rfl fun p hp => ?_
        have hp_prime := 𝒞                             hp
        have hkp : k < p := (hrad_prop p hp).1
        have hpΔ : ¬ p ∣ Δ := (hrad_prop p hp).2
        have hp_dvd_Pk : p ∣ P_k :=
          (𝒵                           hp).trans
            (𝒥                       (𝒜.mp                 (hL_sub (𝓠                       rad ht))).1)
        have hg_p := BoundingSieve.selbergTerms_apply (s := s) p
        have hnu_p : s.nu p = (k : ℝ) / p := by
          rw [hnu_eq hp_dvd_Pk, card_badRes_prime_eq hp_prime hΔ_dvd hpΔ, hh]
        rw [hg_p, hp_prime.primeFactors, 𝓒                    , hnu_p]
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
        have hpk_pos : (0 : ℝ) < (p : ℝ) - k := by
          have : (k : ℝ) < p := by exact_mod_cast hkp
          linarith
        field_simp [hp_pos.ne', hpk_pos.ne']
      exact h1.trans_eq hg_eq.symm
    calc ∑ l ∈ L_set, ∑ t ∈ (𝒩                (fun _ : Fin k => A)).filter (fun t => rad t = l),
            (∏ i : Fin k, (t i : ℝ))⁻¹
        ≤ ∑ l ∈ L_set, g l := 𝒴                 hl_bound
      _ ≤ ∑ l ∈ D_z, g l := 𝒳                                     hL_sub fun l hl _ => (hg_pos l hl).le
  have hS_lower : (𝒰        m / phiRatio B) ^ k ≤ S := hpow_A.trans hsum_A_pow
  have hlogm_pos : 0 < 𝒰        m := by
    apply 𝓰           
    exact_mod_cast (by omega : 1 < m)
  have hratio_pos : 0 < (𝒰        m / phiRatio B) ^ k :=
    pow_pos (div_pos hlogm_pos (phiRatio_pos B)) k
  have hS_inv_le : S⁻¹ ≤ (phiRatio B / 𝒰        m) ^ k := by
    calc S⁻¹ ≤ ((𝒰        m / phiRatio B) ^ k)⁻¹ := inv_anti₀ hratio_pos hS_lower
      _ = ((𝒰        m / phiRatio B)⁻¹) ^ k := (inv_pow _ k).symm
      _ = (phiRatio B / 𝒰        m) ^ k := by rw [inv_div]
  have hsifted_ub := s.siftedSum_le_mainSum_errSum_of_upperMoebius (BoundingSieve.lambdaSquared w) hupper
  rw [hmain_eq] at hsifted_ub
  have hX_nonneg : (0 : ℝ) ≤ X := 𝓗               X
  calc (((𝒢          1 X).filter (fun n => ∀ a ∈ h, (n + a).Prime)).card : ℝ)
      ≤ (z : ℝ) + s.siftedSum := hsifted_ge
    _ ≤ (z : ℝ) + ((X : ℝ) * S⁻¹ + s.errSum (BoundingSieve.lambdaSquared w)) := by
        dsimp [s] at hsifted_ub ⊢; linarith
    _ ≤ (z : ℝ) + ((X : ℝ) * (phiRatio B / 𝒰        m) ^ k + (z : ℝ) ^ 4) := by
        gcongr
    _ = (z : ℝ) + (z : ℝ) ^ 4 + (X : ℝ) * (phiRatio B / 𝒰        m) ^ k := by ring

end SelbergKTuple

private noncomputable def logConversion : ℝ := 80 / 𝒰        2

private noncomputable def sieveConstant : ℝ :=
  2 * (logConversion ^ 5 * (𝒿             5 : ℝ)) +
    (logConversion * phiRatio (𝒿             5 * 𝒿             44)) ^ 5

private lemma logConversion_pos : 0 < logConversion :=
  div_pos (by norm_num) (𝓰            (by norm_num))

/-- The dyadic parameter `m` relates the sieve cutoff and its logarithm
to the binary logarithm of `X`. -/
private lemma five_tuple_bound {X d : ℕ} (hX : 2 ^ 40 ≤ X)
    (hd : d ∈ ({2, 8, 12, 18, 20, 24, 26, 30, 32, 36, 38, 42} : Finset ℕ)) :
    (((𝒯            X).filter fun n =>
      (n.Prime ∧ (n + 6).Prime ∧ (n + 14).Prime ∧ (n + 44).Prime) ∧ (n + d).Prime).card : ℝ) ≤
      sieveConstant * ((X : ℝ) / ((Nat.log 2 X : ℝ) + 1)^5) := by
  let h : Finset ℕ := {0, 6, 14, 44, d}
  have hh : h.card = 5 := by
    dsimp [h]
    simp only [𝓬                , 𝓓                   ] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hd44 : d ≤ 44 := by
    simp only [𝓬                , 𝓓                   ] at hd
    omega
  have hdiff : ∀ a ∈ h, ∀ b ∈ h, a < b → b - a ∣ 𝒿             44 := by
    intro a _ b hb hab
    simp only [h, 𝓬                , 𝓓                   ] at hb
    exact 𝓲                 (by omega) (by omega)
  have hcount :
      ((𝒯            X).filter fun n =>
        (n.Prime ∧ (n + 6).Prime ∧ (n + 14).Prime ∧ (n + 44).Prime) ∧ (n + d).Prime).card ≤
        ((𝒢          1 X).filter fun n => ∀ a ∈ h, (n + a).Prime).card := by
    apply 𝒹                  
    intro n hn
    obtain ⟨hnX, ⟨hp0, hp6, hp14, hp44⟩, hpd⟩ := 𝒜.mp                 hn
    refine 𝒜.mpr                
      ⟨𝒦.mpr              ⟨hp0.pos, (𝒪.mp                hnX).le⟩, ?_⟩
    simpa only [h, 𝕊                       , 𝓓                   , forall_eq, 𝔦           ]
      using And.intro hp0 (And.intro hp6 (And.intro hp14 (And.intro hp44 hpd)))

  let q := Nat.log 2 X / 40
  let m := 2 ^ q
  let z := m ^ 5
  let L : ℝ := (Nat.log 2 X : ℝ) + 1
  let E : ℝ := logConversion ^ 5 * (𝒿             5 : ℝ)
  let F : ℝ := phiRatio (𝒿             5 * 𝒿             44)
  have hq : 1 ≤ q := by
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) hX
    dsimp [q]
    omega
  have hm : 2 ≤ m := by
    change 2 ^ 1 ≤ 2 ^ q
    exact 𝔄                    (by decide) hq
  have hz : 5 < z := (by decide : 5 < 2 ^ 5).trans_le (𝓪                   hm 5)
  have hmR : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hlog : 0 < 𝒰        (m : ℝ) := 𝓰            hmR
  have hm_floor : ⌊(z : ℝ) ^ ((1 : ℝ) / (↑(5 : ℕ) : ℝ))⌋₊ = m := by
    rw [show (z : ℝ) = (m : ℝ) ^ (5 : ℝ) by simp [z],
      ← 𝔣             (by positivity)]
    norm_num
  have hsieve := selberg_ktuple_bound (X := X) (z := z) (Δ := 𝒿             44)
    (by decide) hh hz (𝔏                 _) hdiff (by rwa [hm_floor])
  rw [hm_floor] at hsieve
  have hcount_sieve := (𝔩.mpr           hcount : (_ : ℝ) ≤ _).trans hsieve
  have hL : 0 < L := by dsimp [L]; positivity
  have hF : 0 < F := phiRatio_pos _
  have hE : 0 ≤ E := by unfold E; positivity [logConversion_pos]
  have hLlog : L ≤ logConversion * 𝒰        (m : ℝ) := by
    calc
      L ≤ 80 * (q : ℝ) := by
        dsimp [L]
        exact_mod_cast (show Nat.log 2 X + 1 ≤ 80 * q by dsimp [q]; omega)
      _ = logConversion * 𝒰        (m : ℝ) := by
        rw [show (m : ℝ) = (2 : ℝ) ^ q by simp [m], 𝕙           , logConversion]
        field_simp [(𝓰            (by norm_num : (1 : ℝ) < 2)).ne']
  have hzX : (z : ℝ)^8 ≤ X := by
    exact_mod_cast (show z ^ 8 ≤ X from calc
      z ^ 8 = 2 ^ (40 * q) := by dsimp [z, m]; rw [← pow_mul, ← pow_mul]; congr 1; omega
      _ ≤ 2 ^ Nat.log 2 X := 𝔄                    (by decide) (by dsimp [q]; omega)
      _ ≤ X := Nat.pow_log_le_self _ (by omega))
  have hmz : (m : ℝ) ≤ (z : ℝ)^4 := by
    exact_mod_cast (show m ≤ z ^ 4 by
      dsimp [z]
      rw [← pow_mul]
      exact 𝓵               (by decide) m)
  have hLpow : L^5 ≤ E * (z : ℝ)^4 := by
    have hlogPow := 𝕘                             _ hlog.le 5
    rw [𝕞            (by linarith)] at hlogPow
    calc
      L^5 ≤ (logConversion * 𝒰        (m : ℝ))^5 :=
        pow_le_pow_left₀ hL.le hLlog 5
      _ ≤ logConversion^5 * ((m : ℝ) * (𝒿             5 : ℝ)) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left
          ((div_le_iff₀ (by positivity)).mp hlogPow) (by positivity [logConversion_pos])
      _ = E * (m : ℝ) := by dsimp [E]; ring
      _ ≤ E * (z : ℝ)^4 := mul_le_mul_of_nonneg_left hmz hE
  have herror : ((z : ℝ) + (z : ℝ)^4) * L^5 ≤ (2 * E) * (X : ℝ) := by
    have hzz : (z : ℝ) ≤ (z : ℝ)^4 := by
      exact_mod_cast 𝓵               (by decide : 4 ≠ 0) z
    calc
      ((z : ℝ) + (z : ℝ)^4) * L^5 ≤ (2 * (z : ℝ)^4) * (E * (z : ℝ)^4) :=
        mul_le_mul (by linarith) hLpow (by positivity) (by positivity)
      _ = (2 * E) * (z : ℝ)^8 := by ring
      _ ≤ (2 * E) * (X : ℝ) := mul_le_mul_of_nonneg_left hzX (by positivity)
  have hmain : (F / 𝒰        (m : ℝ))^5 * L^5 ≤ (logConversion * F)^5 := by
    have hratio : F / 𝒰        (m : ℝ) * L ≤ logConversion * F := calc
      _ ≤ F / 𝒰        (m : ℝ) * (logConversion * 𝒰        (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hLlog (div_nonneg hF.le hlog.le)
      _ = logConversion * F := by field_simp [hlog.ne']
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hratio 5
  change _ ≤ sieveConstant * ((X : ℝ) / L^5)
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos hL 5)).mpr
  calc
    _ ≤ ((z : ℝ) + (z : ℝ)^4 + (X : ℝ) * (F / 𝒰        (m : ℝ))^5) * L^5 :=
      mul_le_mul_of_nonneg_right hcount_sieve (by positivity)
    _ = ((z : ℝ) + (z : ℝ)^4) * L^5 + (X : ℝ) * ((F / 𝒰        (m : ℝ))^5 * L^5) := by ring
    _ ≤ (2 * E) * (X : ℝ) + (X : ℝ) * (logConversion * F)^5 :=
      add_le_add herror (mul_le_mul_of_nonneg_left hmain (𝓗               _))
    _ = sieveConstant * (X : ℝ) := by dsimp [sieveConstant, E, F]; ring

end OMA.A299704

open OMA.A299704 in
theorem OMA.solution : OMA.R_oeis_a299704_R1.H2 := by
  unfold OMA.R_oeis_a299704_R1.H2
  let C : ℕ := 2 ^ 40 + ⌈sieveConstant⌉₊
  refine ⟨C, fun X d hd => ?_⟩
  let B := (Nat.log 2 X + 1)^5
  let S := X / B + 1
  change _ ≤ C * S
  by_cases hX : 2 ^ 40 ≤ X
  · have hB : 0 < B := by dsimp [B]; positivity
    have hscale : (X : ℝ) / ((Nat.log 2 X : ℝ) + 1)^5 ≤ (S : ℝ) := by
      have h := (𝔈                   X hB).le
      have hr : (X : ℝ) ≤ (B : ℝ) * (S : ℝ) := by exact_mod_cast h
      rw [show ((Nat.log 2 X : ℝ) + 1)^5 = (B : ℝ) by simp [B]]
      apply (div_le_iff₀ (by exact_mod_cast hB)).mpr
      simpa only [mul_comm] using hr
    have hC : sieveConstant ≤ (C : ℝ) :=
      (Nat.le_ceil _).trans (𝔩.mpr           (Nat.le_add_left _ _))
    have h := (five_tuple_bound hX hd).trans
      (mul_le_mul hC hscale (by positivity) (𝓗               C))
    exact_mod_cast h
  · calc
      _ ≤ (𝒯            X).card := 𝒹                   (𝓧                    _ _)
      _ = X := 𝔅                 X
      _ ≤ 2 ^ 40 := by omega
      _ ≤ C := Nat.le_add_right _ _
      _ ≤ C * S := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
