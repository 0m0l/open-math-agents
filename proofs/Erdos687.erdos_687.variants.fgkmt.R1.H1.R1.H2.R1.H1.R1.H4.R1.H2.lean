import OMAReductions.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib
open ArithmeticFunction renaming moebius → 𝒞,isMultiplicative_moebius → 𝓙,moebius_apply_of_squarefree → 𝓰,moebius_apply_prime → 𝔘,zeta → 𝔰,zeta_apply → 𝕛,one_apply → 𝕜,mul_apply → 𝕝,moebius_mul_coe_zeta → 𝕞
open ArithmeticFunction.IsMultiplicative renaming map_mul_of_coprime → 𝓎
open Finset renaming mem_filter → 𝒜,mem_univ → 𝒥,mem_Icc → 𝒩,sum_le_sum_of_subset_of_nonneg → 𝒬,univ → 𝒯,sum_congr → 𝒰,dvd_prod_of_mem → 𝒲,prod_congr → 𝒴,mem_erase → 𝒵,mem_coe → 𝒹,mul_sum → 𝒾,prod_nonneg → 𝒿,mem_insert_of_mem → 𝓀,prod_dvd_prod_of_dvd → 𝓁,prod_pos → 𝓂,Icc → 𝓅,prod_insert → 𝓆,sum_nonneg → 𝓇,prod_mul_distrib → 𝓈,sum_le_sum → 𝓉,card_univ → 𝓋,mem_product → 𝓍,prod_univ_sum → 𝓏,mul_prod_erase → 𝓒,sum_mul → 𝓓,card_erase_of_mem → 𝓔,mem_powerset → 𝓖,induction_on → 𝓗,prod_eq_single → 𝓚,prod_inv_distrib → 𝓠,sum_filter → 𝓥,filter_subset → 𝓧,prod_const → 𝓩,prod_div_distrib → 𝓪,sum_nbij → 𝓫,sum_comm → 𝓬,sum_filter_add_sum_filter_not → 𝓭,mem_insert_self → 𝓯,sum_image → 𝓱,prod_pow → 𝓶,prod_le_prod → 𝓽,prod_eq_zero → 𝓾,sum_sub_distrib → 𝓿,mem_union → 𝔂,mem_image → 𝔃,prod_one_add → 𝔄,sum_product → 𝔅,Ioc → 𝔊,prod_nbij → 𝔍,mem_sigma → 𝔎,disjoint_left → 𝔏,prod_eq_one → 𝔖,mem_biUnion → 𝔗,abs_sum_le_sum_abs → 𝔙,sum_subset → 𝔛,prod_union → 𝔜,mem_insert → 𝔞,sum_const → 𝔤,image_subset_iff → 𝔥,univ_eq_attach → 𝔧,sum_div → 𝔫,filter_filter → 𝔬,add_sum_erase → 𝔭,prod_attach → 𝔱,sum_insert → 𝔴,sum_empty → 𝔷,prod_dvd_prod_of_subset → 𝔸,mem_Ioc → 𝕃,filter_eq_empty_iff → 𝕄,prod_ne_zero_iff → 𝕊,sum_eq_single → 𝕏,single_le_sum → 𝕐,sum_sigma → 𝕘,sum_union_inter → 𝕦,sum_range_zero → 𝕧,sum_range_succ → 𝕨,sum_product_right → 𝕩,sum_mul_sum → 𝕪,sum_image_le_of_nonneg → 𝕫,sum_eq_zero → 𝕬,sum_add_distrib → 𝕭,prod_le_one → 𝕮,prod_comm → 𝕯,card_union_of_disjoint → 𝕰,card_nbij → 𝕱,card_filter_le → 𝕲,card → 𝕳,biUnion_insert → 𝕴,abs_prod → 𝕵,Ioc_eq_empty → 𝕶
open Fintype renaming mem_piFinset → 𝒢,card → 𝒷,piFinset → 𝒽,card_fin → 𝓜,card_coe → 𝓼,prod_prod_type → 𝔇,card_congr → 𝔓,card_prod → 𝕓,equivFinOfCardEq → 𝕥
open Nat renaming Coprime → 𝒦,cast_nonneg → 𝒱,prime_of_mem_primeFactors → 𝒳,squarefree_mul_iff → 𝒶,le_of_dvd → 𝒸,mul_div_cancel' → 𝒻,prod_primeFactors_of_squarefree → 𝓃,dvd_of_mem_divisors → 𝓌,lt_of_lt_of_le → 𝓐,dvd_of_mem_primeFactors → 𝓑,zero_lt_one → 𝓘,div_dvd_of_dvd → 𝓢,pos_of_mem_divisors → 𝓣,coprime_prod_left_iff → 𝓦,div_pos → 𝓨,totient_mul → 𝓮,cast_prod → 𝓲,mem_primesLE → 𝓳,mem_divisors → 𝓴,coprime_prod_right_iff → 𝓵,eq_of_mul_eq_mul_left → 𝓷,totient_pos → 𝓸,cast_sub → 𝓹,mul_dvd_mul_left → 𝓺,coprime_one_left → 𝓻,pos_of_ne_zero → 𝔁,gcd_pos_of_pos_left → 𝔈,primesLE → 𝔉,sub_le → 𝔐,gcd_eq_left → 𝔑,div_le_self → 𝔒,factorization_le_iff_dvd → 𝔔,div_mul_cancel → 𝔚,prime_dvd_prime_iff_eq → 𝔟,dvd_gcd → 𝔡,totient_prime → 𝔢,gcd_dvd_right → 𝔣,le_mul_of_pos_left → 𝔪,factorization_pow → 𝔮,factorization_eq_zero_of_not_prime → 𝔯,pos_iff_ne_zero → 𝔲,factorization_eq_zero_of_not_dvd → 𝔳,eq_zero_or_pos → 𝔵,coprime_primes → 𝔶,le_floor → 𝔹,cast_one → 𝔾,gcd_dvd_left → 𝕁,zero_le → 𝕂,lcm_dvd_mul → 𝕆,coprime_mul_iff_left → 𝕍,primeFactors_mono → 𝕒,mul_pos → 𝕔,lcm_pos → 𝕕,succ_le_of_lt → 𝕚,floor_mono → 𝕡,div_self → 𝕣,cast_mul → 𝕤
open Real renaming log → 𝒪,exp → 𝓊,log_nonneg → 𝓛,log_le_iff_le_exp → 𝔀,exp_nat_mul → 𝔦,log_le_log → 𝔨,exp_le_exp → 𝔩,sqrt_nonneg → 𝕀,log_prod → 𝕌,add_one_le_exp → 𝕖,mul_self_sqrt → 𝕗,sqrt_eq_rpow → 𝕙,exp_nonneg → 𝕟,sqrt_pos → 𝕠,exp_sum → 𝕢,rpow_nonneg → 𝕷,rpow_natCast → 𝕸,rpow_mul → 𝕹,lt_log_iff_exp_lt → 𝕺,log_mul → 𝕻,exp_bound → 𝕼
open Set renaming InjOn → 𝕎


-- Step Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H4.R1.H2: hypothesis H2 of reduction Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H4.R1
-- Credit: @carterleffen

/-!
# Multidimensional Selberg Sieve Diagonalization and Maynard Quadratic Forms Q1 and Q2

Proves `OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2`: given an antitone product weight `g` supported on `[0, r^(1/4)]` with
1D discrete sums `S1`, `S2` and bounded discrete first/second moments `μ ≤ 1/3`, `σ² ≤ 2 r^(1/2)`,
the Möbius-inverted Selberg sieve weights `lam` satisfy:

1. `|Q1 - S2 ^ r| ≤ (20 * r ^ 2 / D₀ + 20 / √r) * S2 ^ r`, and
2. `|Q2(i₀) - S2 ^ (r - 1) * S1 ^ 2| ≤ (200 * r ^ 2 / D₀ + 20 / √r) * (S2 ^ (r - 1) * S1 ^ 2)`
   for every coordinate `i₀ : Fin r`.

The proof carries out exact Selberg diagonalization for both `Q1` (in `1 / d`) and `Q2`
(in `1 / φ(d)` via `phi2`), decouples the product support `∏ d_i ≤ R` using discrete Chebyshev
concentration, and bounds pairwise coprimality losses via `∑_{p > D₀} 1 / (p - 1)^2 ≪ 1 / D₀`.
-/

namespace SelbergPart2

open Finset Filter Real
open scoped Classical

/- ## Section 1: Squarefree Tuples, `phi2`, and Elementary Tail Bounds -/

lemma squarefree_prod_iff {ι : Type*} [DecidableEq ι] (s : Finset ι) (d : ι → ℕ)
    (hpos : ∀ i ∈ s, 1 ≤ d i) :
    Squarefree (∏ i ∈ s, d i) ↔
      (∀ i ∈ s, Squarefree (d i)) ∧ (∀ i ∈ s, ∀ j ∈ s, i ≠ j → 𝒦           (d i) (d j)) := by
  induction s using 𝓗                   with
  | empty => simp
  | @insert a s ha ih =>
    rw [𝓆                  ha, 𝒶                     ]
    have hpos_s : ∀ i ∈ s, 1 ≤ d i := fun i hi => hpos i (𝓀                        hi)
    rw [ih hpos_s, 𝓵                         ]
    constructor
    · rintro ⟨hcop, hsqa, hsqs, hpair⟩
      refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
      · rcases 𝔞.mp                 hi with rfl | his
        · exact hsqa
        · exact hsqs i his
      · rcases 𝔞.mp                 hi with rfl | his <;>
        rcases 𝔞.mp                 hj with rfl | hjs
        · exact absurd rfl hij
        · exact hcop j hjs
        · exact (hcop i his).symm
        · exact hpair i his j hjs hij
    · rintro ⟨hsq, hpair⟩
      refine ⟨fun j hj => hpair a (𝓯                      a s) j (𝓀                        hj) (fun h => ha (h ▸ hj)),
        hsq a (𝓯                      a s),
        fun i hi => hsq i (𝓀                        hi),
        fun i hi j hj hij => hpair i (𝓀                        hi) j (𝓀                        hj) hij⟩

lemma totient_prod_of_squarefree {ι : Type*} [DecidableEq ι] (s : Finset ι) (d : ι → ℕ)
    (hpos : ∀ i ∈ s, 1 ≤ d i) (hsq : Squarefree (∏ i ∈ s, d i)) :
    (∏ i ∈ s, d i).totient = ∏ i ∈ s, (d i).totient := by
  induction s using 𝓗                   with
  | empty => simp
  | @insert a s ha ih =>
    rw [𝓆                  ha, 𝓆                  ha]
    rw [𝓆                  ha, 𝒶                     ] at hsq
    rw [𝓮               hsq.1, ih (fun i hi => hpos i (𝓀                        hi)) hsq.2.2]

lemma moebius_prod_of_squarefree {ι : Type*} [DecidableEq ι] (s : Finset ι) (d : ι → ℕ)
    (hpos : ∀ i ∈ s, 1 ≤ d i) (hsq : Squarefree (∏ i ∈ s, d i)) :
    𝒞                          (∏ i ∈ s, d i) = ∏ i ∈ s, 𝒞                          (d i) := by
  induction s using 𝓗                   with
  | empty => simp
  | @insert a s ha ih =>
    rw [𝓆                  ha, 𝓆                  ha]
    rw [𝓆                  ha, 𝒶                     ] at hsq
    rw [𝓎                                                     
      𝓙                                           hsq.1,
      ih (fun i hi => hpos i (𝓀                        hi)) hsq.2.2]

def phi2 (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (p - 2)

lemma phi2_one : phi2 1 = 1 := by simp [phi2]

lemma phi2_prime {p : ℕ} (hp : p.Prime) : phi2 p = p - 2 := by
  simp [phi2, hp.primeFactors]

lemma phi2_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : 𝒦           a b) :
    phi2 (a * b) = phi2 a * phi2 b := by
  dsimp only [phi2]
  rw [Nat.primeFactors_mul ha hb, 𝔜                 hcop.disjoint_primeFactors]

lemma phi2_prod_of_squarefree {ι : Type*} [DecidableEq ι] (s : Finset ι) (d : ι → ℕ)
    (hpos : ∀ i ∈ s, 1 ≤ d i) (hsq : Squarefree (∏ i ∈ s, d i)) :
    phi2 (∏ i ∈ s, d i) = ∏ i ∈ s, phi2 (d i) := by
  induction s using 𝓗                   with
  | empty => simp [phi2]
  | @insert a s ha ih =>
    rw [𝓆                  ha, 𝓆                  ha]
    rw [𝓆                  ha, 𝒶                     ] at hsq
    have ha0 : d a ≠ 0 := by have := hpos a (𝓯                      a s); omega
    have hs0 : (∏ i ∈ s, d i) ≠ 0 :=
      𝕊.mpr                       fun i hi => by have := hpos i (𝓀                        hi); omega
    rw [phi2_mul_of_coprime ha0 hs0 hsq.1,
      ih (fun i hi => hpos i (𝓀                        hi)) hsq.2.2]

lemma phi2_pos {n : ℕ} (hodd : ∀ p ∈ n.primeFactors, 3 ≤ p) : 1 ≤ phi2 n := by
  dsimp only [phi2]
  exact 𝓂               fun p hp => Nat.sub_pos_of_lt (by have := hodd p hp; omega)

lemma primeFactors_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).primeFactors = s := by
  have hs_pos : (∏ p ∈ s, p) ≠ 0 :=
    𝕊.mpr                       fun p hp => (hs p hp).ne_zero
  ext q
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hq, hqdvd, _⟩
    obtain ⟨p, hps, hqp⟩ := (hq.prime.dvd_finsetProd_iff id).mp hqdvd
    exact ((𝔟                          hq (hs p hps)).mp hqp) ▸ hps
  · intro hqs
    exact ⟨hs q hqs, 𝒲                      _ hqs, hs_pos⟩

lemma prod_inj_on_powerset_primes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    𝕎         (fun s : Finset ℕ => ∏ p ∈ s, p) (P.powerset : Set (Finset ℕ)) := by
  intro s₁ hs₁ s₂ hs₂ heq
  dsimp only at heq
  rw [𝒹             , 𝓖                  ] at hs₁ hs₂
  rw [← primeFactors_prod_primes (fun p hp => hP p (hs₁ hp)),
      ← primeFactors_prod_primes (fun p hp => hP p (hs₂ hp)), heq]

lemma divisors_eq_powerset_image {n : ℕ} (hsq : Squarefree n) :
    n.divisors = n.primeFactors.powerset.image (fun s => ∏ p ∈ s, p) := by
  have hn0 : n ≠ 0 := hsq.ne_zero
  ext d
  rw [𝓴               , 𝔃               ]
  constructor
  · rintro ⟨hdvd, _⟩
    refine ⟨d.primeFactors, 𝓖.mpr                   (𝕒                     hdvd hn0),
      𝓃                                   (hsq.squarefree_of_dvd hdvd)⟩
  · rintro ⟨s, hs, rfl⟩
    rw [𝓖                  ] at hs
    refine ⟨?_, hn0⟩
    rw [← 𝓃                                   hsq]
    exact 𝔸                              _ _ _ hs

lemma totient_eq_prod_primeFactors_of_squarefree {n : ℕ} (hsq : Squarefree n) :
    n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
  conv_lhs => rw [← 𝓃                                   hsq]
  have hsqp : Squarefree (∏ p ∈ n.primeFactors, p) := by
    rwa [𝓃                                   hsq]
  rw [totient_prod_of_squarefree _ _ (fun p hp => (𝒳                             hp).pos) hsqp]
  exact 𝒴                 rfl fun p hp => 𝔢                 (𝒳                             hp)

lemma sum_divisors_phi2 {n : ℕ} (hsq : Squarefree n) (hodd : ∀ p ∈ n.primeFactors, 3 ≤ p) :
    ∑ u ∈ n.divisors, phi2 u = n.totient := by
  rw [divisors_eq_powerset_image hsq,
    𝓱                (prod_inj_on_powerset_primes fun p hp => 𝒳                             hp)]
  have hrew : ∀ s ∈ n.primeFactors.powerset, phi2 (∏ p ∈ s, p) = ∏ p ∈ s, (p - 2) := by
    intro s hs
    rw [𝓖                  ] at hs
    dsimp only [phi2]
    rw [primeFactors_prod_primes fun p hp => 𝒳                             (hs hp)]
  rw [𝒰                rfl hrew, ← 𝔄                  , totient_eq_prod_primeFactors_of_squarefree hsq]
  apply 𝒴                 rfl
  intro p hp; have := hodd p hp; omega

lemma inv_phi2_eq_sum_inv_phi {n : ℕ} (hsq : Squarefree n) (hodd : ∀ p ∈ n.primeFactors, 3 ≤ p) :
    (1 : ℝ) / (phi2 n : ℝ) =
      ∑ b ∈ n.divisors, (1 : ℝ) / (((n / b).totient : ℝ) * (b.totient : ℝ) * (phi2 b : ℝ)) := by
  rw [divisors_eq_powerset_image hsq,
    𝓱                (prod_inj_on_powerset_primes fun p hp => 𝒳                             hp)]
  have hterm : ∀ s ∈ n.primeFactors.powerset,
      (1 : ℝ) / (((n / ∏ p ∈ s, p).totient : ℝ) * ((∏ p ∈ s, p).totient : ℝ) *
          (phi2 (∏ p ∈ s, p) : ℝ)) =
        (1 / (n.totient : ℝ)) * ∏ p ∈ s, (1 : ℝ) / ((p : ℝ) - 2) := by
    intro s hs
    rw [𝓖                  ] at hs
    have hdvd : (∏ p ∈ s, p) ∣ n := by
      rw [← 𝓃                                   hsq]
      exact 𝔸                              _ _ _ hs
    have hcop : 𝒦           (n / ∏ p ∈ s, p) (∏ p ∈ s, p) := by
      have hmul : (n / ∏ p ∈ s, p) * (∏ p ∈ s, p) = n := 𝔚                  hdvd
      rw [← hmul, 𝒶                     ] at hsq
      exact hsq.1
    have htot_mul : (n / ∏ p ∈ s, p).totient * (∏ p ∈ s, p).totient = n.totient := by
      rw [← 𝓮               hcop, 𝔚                  hdvd]
    have hphi2_s : (phi2 (∏ p ∈ s, p) : ℝ) = ∏ p ∈ s, ((p : ℝ) - 2) := by
      dsimp only [phi2]
      rw [primeFactors_prod_primes fun p hp => 𝒳                             (hs hp)]
      push_cast
      apply 𝒴                 rfl; intro p hp
      rw [𝓹            (by have := hodd p (hs hp); omega)]; norm_num
    have htot_cast : ((n / ∏ p ∈ s, p).totient : ℝ) * ((∏ p ∈ s, p).totient : ℝ) = (n.totient : ℝ) := by
      exact_mod_cast htot_mul
    rw [htot_cast, hphi2_s]
    have hinv_prod : (1 : ℝ) / (∏ p ∈ s, ((p : ℝ) - 2)) = ∏ p ∈ s, (1 : ℝ) / ((p : ℝ) - 2) := by
      rw [one_div, ← 𝓠                      ]
      exact 𝒴                 rfl fun p _ => (one_div _).symm
    rw [← hinv_prod]; ring
  rw [𝒰                rfl hterm, ← 𝒾             , ← 𝔄                  ]
  have htot_r : (n.totient : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    rw [totient_eq_prod_primeFactors_of_squarefree hsq]; push_cast
    apply 𝒴                 rfl; intro p hp
    rw [𝓹            (𝒳                             hp).one_lt.le]; norm_num
  have hphi2_r : (phi2 n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) - 2) := by
    dsimp only [phi2]; push_cast
    apply 𝒴                 rfl; intro p hp
    rw [𝓹            (by have := hodd p hp; omega)]; norm_num
  rw [htot_r, hphi2_r, one_div, ← 𝓠                      , one_div, ← 𝓠                      ,
    ← 𝓈                      ]
  apply 𝒴                 rfl
  intro p hp
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hodd p hp
  field_simp [show (p : ℝ) - 1 ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]
  ring

lemma sum_inv_pred_sq_primes_le (D₀ R : ℕ) (hD : 4 ≤ D₀) :
    ∑ p ∈ (𝔉            R).filter (fun p => D₀ < p), (1 : ℝ) / (((p : ℝ) - 1) ^ 2) ≤ 2 / (D₀ : ℝ) := by
  have hsub : (𝔉            R).filter (fun p => D₀ < p) ⊆ 𝔊          D₀ R := fun p hp => by
    rw [𝒜                , 𝓳               ] at hp
    exact 𝕃.mpr              ⟨hp.2, hp.1.1⟩
  have h1 : ∑ p ∈ (𝔉            R).filter (fun p => D₀ < p), (1 : ℝ) / (((p : ℝ) - 1) ^ 2) ≤
      ∑ p ∈ 𝔊          D₀ R, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) :=
    𝒬                                     hsub (fun _ _ _ => by positivity)
  by_cases hDR : D₀ ≤ R
  · have htele : ∑ p ∈ 𝔊          D₀ R, (1 : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) - 2)) =
        1 / ((D₀ : ℝ) - 1) - 1 / ((R : ℝ) - 1) := by
      clear h1 hsub
      have hD4 : (4 : ℝ) ≤ D₀ := by exact_mod_cast hD
      induction R, hDR using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hins : 𝔊          D₀ (m + 1) = insert (m + 1) (𝔊          D₀ m) := by
          ext k; simp only [𝕃             , 𝔞                ]; omega
        rw [hins, 𝔴                 (by simp), ih]
        have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast (hD.trans hm)
        rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring,
            show ((m + 1 : ℕ) : ℝ) - 2 = (m : ℝ) - 1 by push_cast; ring]
        field_simp [show (D₀ : ℝ) - 1 ≠ 0 by linarith,
          show (m : ℝ) - 1 ≠ 0 by linarith, show (m : ℝ) ≠ 0 by linarith]
        ring
    have hstep : ∑ p ∈ 𝔊          D₀ R, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) ≤
        ∑ p ∈ 𝔊          D₀ R, (1 : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) - 2)) := by
      apply 𝓉                ; intro p hp
      have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (by have := (𝕃.mp              hp).1; omega : 5 ≤ p)
      rw [one_div_le_one_div (sq_pos_of_pos (by linarith)) (by nlinarith)]
      nlinarith
    have hD4 : (4 : ℝ) ≤ D₀ := by exact_mod_cast hD
    have hR4 : (4 : ℝ) ≤ R := by exact_mod_cast (hD.trans hDR)
    have hbound : 1 / ((D₀ : ℝ) - 1) ≤ 2 / (D₀ : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have hR0 : (0 : ℝ) ≤ 1 / ((R : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
    linarith
  · have hemp : 𝔊          D₀ R = ∅ := 𝕶                   (by omega)
    rw [hemp, 𝔷               ] at h1
    linarith [show (0 : ℝ) ≤ 2 / (D₀ : ℝ) by positivity]

lemma sum_inv_totient_sq_le {K D₀ R : ℕ} (hD : 4 ≤ D₀)
    (hK_primes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K) :
    ∑ n ∈ (𝓅          1 R).filter (fun n => Squarefree n ∧ 𝒦           n K),
      (1 : ℝ) / ((n.totient : ℝ) ^ 2) ≤ 𝓊        (2 / (D₀ : ℝ)) := by
  set P := (𝔉            R).filter (fun p => D₀ < p)
  set S := (𝓅          1 R).filter (fun n => Squarefree n ∧ 𝒦           n K)
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (𝓳.mp                (𝒜.mp                 hp).1).2
  have hsub : S ⊆ P.powerset.image (fun s => ∏ p ∈ s, p) := by
    intro n hn
    simp only [S, 𝒜                , 𝒩             ] at hn
    rw [𝔃               ]
    refine ⟨n.primeFactors, 𝓖.mpr                   ?_, 𝓃                                   hn.2.1⟩
    intro p hp
    have hpp := 𝒳                             hp
    have hple : p ≤ R := (𝒸             (by omega) (𝓑                           hp)).trans hn.1.2
    have hpgt : D₀ < p := by
      by_contra hle
      have := 𝔡           (𝓑                           hp) (hK_primes p hpp (by omega))
      rw [hn.2.2.gcd_eq_one] at this; exact hpp.not_dvd_one this
    exact 𝒜.mpr                 ⟨𝓳.mpr                ⟨hple, hpp⟩, hpgt⟩
  have h1 : ∑ n ∈ S, (1 : ℝ) / ((n.totient : ℝ) ^ 2) ≤
      ∑ s ∈ P.powerset, (1 : ℝ) / (((∏ p ∈ s, p).totient : ℝ) ^ 2) := by
    rw [← 𝓱                (f := fun n : ℕ => (1 : ℝ) / ((n.totient : ℝ) ^ 2))
      (prod_inj_on_powerset_primes hP)]
    exact 𝒬                                     hsub (fun _ _ _ => by positivity)
  have hrew : ∀ s ∈ P.powerset,
      (1 : ℝ) / (((∏ p ∈ s, p).totient : ℝ) ^ 2) = ∏ p ∈ s, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) := by
    intro s hs
    rw [𝓖                  ] at hs
    have hsq : Squarefree (∏ p ∈ s, p) := by
      rw [squarefree_prod_iff s (fun p => p) (fun p hp => (hP p (hs hp)).pos)]
      exact ⟨fun p hp => (hP p (hs hp)).squarefree,
        fun p hp q hq hpq => (𝔶                  (hP p (hs hp)) (hP q (hs hq))).mpr hpq⟩
    rw [totient_prod_of_squarefree s (fun p => p) (fun p hp => (hP p (hs hp)).pos) hsq]
    have htot_p : ∀ p ∈ s, (p.totient : ℝ) = (p : ℝ) - 1 := fun p hp => by
      have hpp := hP p (hs hp)
      rw [𝔢                 hpp, 𝓹            hpp.one_lt.le, 𝔾           ]
    push_cast
    rw [𝒴                 rfl htot_p, ← 𝓶              , one_div, ← 𝓠                      ]
    exact 𝒴                 rfl fun p _ => (one_div _).symm
  rw [𝒰                rfl hrew, ← 𝔄                  ] at h1
  have h2 : ∏ p ∈ P, (1 + (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) ≤
      ∏ p ∈ P, 𝓊        ((1 : ℝ) / (((p : ℝ) - 1) ^ 2)) :=
    𝓽                   (fun _ _ => by positivity) (fun p _ => by linarith [𝕖                   ((1 : ℝ) / (((p : ℝ) - 1) ^ 2))])
  rw [← 𝕢           ] at h2
  exact (h1.trans h2).trans (𝔩.mpr               (sum_inv_pred_sq_primes_le D₀ R hD))

lemma sum_inv_phi2_sq_le {K D₀ R : ℕ} (hD : 6 ≤ D₀)
    (hK_primes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K) :
    ∑ n ∈ (𝓅          1 R).filter (fun n => Squarefree n ∧ 𝒦           n K),
      (1 : ℝ) / ((phi2 n : ℝ) ^ 2) ≤ 𝓊        (4 / (D₀ : ℝ)) := by
  set P := (𝔉            R).filter (fun p => D₀ < p)
  set S := (𝓅          1 R).filter (fun n => Squarefree n ∧ 𝒦           n K)
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (𝓳.mp                (𝒜.mp                 hp).1).2
  have hsub : S ⊆ P.powerset.image (fun s => ∏ p ∈ s, p) := by
    intro n hn
    simp only [S, 𝒜                , 𝒩             ] at hn
    rw [𝔃               ]
    refine ⟨n.primeFactors, 𝓖.mpr                   ?_, 𝓃                                   hn.2.1⟩
    intro p hp
    have hpp := 𝒳                             hp
    have hple : p ≤ R := (𝒸             (by omega) (𝓑                           hp)).trans hn.1.2
    have hpgt : D₀ < p := by
      by_contra hle
      have := 𝔡           (𝓑                           hp) (hK_primes p hpp (by omega))
      rw [hn.2.2.gcd_eq_one] at this; exact hpp.not_dvd_one this
    exact 𝒜.mpr                 ⟨𝓳.mpr                ⟨hple, hpp⟩, hpgt⟩
  have h1 : ∑ n ∈ S, (1 : ℝ) / ((phi2 n : ℝ) ^ 2) ≤
      ∑ s ∈ P.powerset, (1 : ℝ) / ((phi2 (∏ p ∈ s, p) : ℝ) ^ 2) := by
    rw [← 𝓱                (f := fun n : ℕ => (1 : ℝ) / ((phi2 n : ℝ) ^ 2))
      (prod_inj_on_powerset_primes hP)]
    exact 𝒬                                     hsub (fun _ _ _ => by positivity)
  have hrew : ∀ s ∈ P.powerset,
      (1 : ℝ) / ((phi2 (∏ p ∈ s, p) : ℝ) ^ 2) = ∏ p ∈ s, (1 : ℝ) / (((p : ℝ) - 2) ^ 2) := by
    intro s hs
    rw [𝓖                  ] at hs
    have hsq : Squarefree (∏ p ∈ s, p) := by
      rw [squarefree_prod_iff s (fun p => p) (fun p hp => (hP p (hs hp)).pos)]
      exact ⟨fun p hp => (hP p (hs hp)).squarefree,
        fun p hp q hq hpq => (𝔶                  (hP p (hs hp)) (hP q (hs hq))).mpr hpq⟩
    rw [phi2_prod_of_squarefree s (fun p => p) (fun p hp => (hP p (hs hp)).pos) hsq]
    have hphi2_p : ∀ p ∈ s, (phi2 p : ℝ) = (p : ℝ) - 2 := fun p hp => by
      have hpp := hP p (hs hp)
      have hpgt : 6 < p := lt_of_le_of_lt hD (𝒜.mp                 (hs hp)).2
      rw [phi2_prime hpp, 𝓹            (by omega)]; norm_num
    push_cast
    rw [𝒴                 rfl hphi2_p, ← 𝓶              , one_div, ← 𝓠                      ]
    exact 𝒴                 rfl fun p _ => (one_div _).symm
  rw [𝒰                rfl hrew, ← 𝔄                  ] at h1
  have h2 : ∏ p ∈ P, (1 + (1 : ℝ) / (((p : ℝ) - 2) ^ 2)) ≤
      ∏ p ∈ P, 𝓊        ((1 : ℝ) / (((p : ℝ) - 2) ^ 2)) :=
    𝓽                   (fun _ _ => by positivity) (fun p _ => by linarith [𝕖                   ((1 : ℝ) / (((p : ℝ) - 2) ^ 2))])
  rw [← 𝕢           ] at h2
  have hsum2 : ∑ p ∈ P, (1 : ℝ) / (((p : ℝ) - 2) ^ 2) ≤ 2 * ∑ p ∈ P, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) := by
    rw [𝒾             ]
    apply 𝓉                ; intro p hp
    have hp7 : (7 : ℝ) ≤ p := by exact_mod_cast (by have := (𝒜.mp                 hp).2; omega : 7 ≤ p)
    have hmul : ((p : ℝ) - 1) ^ 2 ≤ 2 * ((p : ℝ) - 2) ^ 2 := by nlinarith
    rw [show 2 * ((1 : ℝ) / ((p : ℝ) - 1) ^ 2) = 2 / ((p : ℝ) - 1) ^ 2 by ring,
      div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith))]
    linarith
  have h3 := sum_inv_pred_sq_primes_le D₀ R (by omega)
  have h4 : ∑ p ∈ P, (1 : ℝ) / (((p : ℝ) - 2) ^ 2) ≤ 4 / (D₀ : ℝ) := by
    have h3' : ∑ p ∈ P, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) ≤ 2 / (D₀ : ℝ) := h3
    have h22 : 2 * (2 / (D₀ : ℝ)) = 4 / (D₀ : ℝ) := by ring
    linarith
  exact (h1.trans h2).trans (𝔩.mpr               h4)

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  induction s using 𝓗                   with
  | empty => simp
  | @insert a s ha ih =>
    rw [𝔴                 ha, 𝓆                  ha]
    have hfa := hf a (𝓯                      a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 := fun i hi => hf i (𝓀                        hi)
    have hih := ih hfs
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i := 𝓇                 fun i hi => (hfs i hi).1
    nlinarith

lemma phi2_mul_div_totient_sq_bounds {K D₀ n : ℕ} (hD : 4 ≤ D₀)
    (hK_primes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K)
    (hsq : Squarefree n) (hcop : 𝒦           n K) :
    1 - 2 / (D₀ : ℝ) ≤ (phi2 n : ℝ) * (n : ℝ) / ((n.totient : ℝ) ^ 2) ∧
      (phi2 n : ℝ) * (n : ℝ) / ((n.totient : ℝ) ^ 2) ≤ 1 := by
  have hgt : ∀ p ∈ n.primeFactors, D₀ < p := by
    intro p hp
    have hpp := 𝒳                             hp
    by_contra hle
    have := 𝔡           (𝓑                           hp) (hK_primes p hpp (by omega))
    rw [hcop.gcd_eq_one] at this; exact hpp.not_dvd_one this
  have hprod_eq : (phi2 n : ℝ) * (n : ℝ) / ((n.totient : ℝ) ^ 2) =
      ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) := by
    have hn_r : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
      have h1 : n = ∏ p ∈ n.primeFactors, p := (𝓃                                   hsq).symm
      conv_lhs => rw [h1]
      rw [𝓲            ]
    have htot_r : (n.totient : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
      rw [totient_eq_prod_primeFactors_of_squarefree hsq, 𝓲            ]
      apply 𝒴                 rfl; intro p hp
      rw [𝓹            (𝒳                             hp).one_lt.le]; norm_num
    have hphi2_r : (phi2 n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) - 2) := by
      dsimp only [phi2]; rw [𝓲            ]
      apply 𝒴                 rfl; intro p hp
      rw [𝓹            (by have := hgt p hp; omega)]; norm_num
    rw [hn_r, htot_r, hphi2_r, ← 𝓶              , ← 𝓈                      , ← 𝓪                      ]
    apply 𝒴                 rfl; intro p hp
    have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (by have := hgt p hp; omega : 5 ≤ p)
    field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]; ring
  rw [hprod_eq]
  constructor
  · have hweier : 1 - ∑ p ∈ n.primeFactors, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) ≤
        ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) := by
      apply one_sub_sum_le_prod_one_sub
      intro p hp
      have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (by have := hgt p hp; omega : 5 ≤ p)
      exact ⟨by positivity, by rw [div_le_one (sq_pos_of_pos (by linarith))]; nlinarith⟩
    have hsum_le : ∑ p ∈ n.primeFactors, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) ≤ 2 / (D₀ : ℝ) := by
      have hsub : n.primeFactors ⊆ (𝔉            n).filter (fun p => D₀ < p) := fun p hp =>
        𝒜.mpr                 ⟨𝓳.mpr               
          ⟨𝒸             (𝔁                  hsq.ne_zero) (𝓑                           hp),
            𝒳                             hp⟩, hgt p hp⟩
      exact (𝒬                                     hsub (fun _ _ _ => by positivity)).trans
        (sum_inv_pred_sq_primes_le D₀ n hD)
    linarith
  · apply 𝕮                 
    · intro p hp
      have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (by have := hgt p hp; omega : 5 ≤ p)
      have : (1 : ℝ) / (((p : ℝ) - 1) ^ 2) ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos (by linarith))]; nlinarith
      linarith
    · intro p _
      have : (0 : ℝ) ≤ 1 / (((p : ℝ) - 1) ^ 2) := by positivity
      linarith

/- ## Section 2: Discrete Chebyshev Inequality -/

lemma discrete_chebyshev {α : Type*} [DecidableEq α] (U : Finset α)
    (w Y : α → ℝ) (hw : ∀ a ∈ U, 0 ≤ w a) (_hY : ∀ a ∈ U, 0 ≤ Y a)
    (m : ℕ) (T_cut : ℝ)
    (hS : 0 < ∑ a ∈ U, w a)
    (hcut : (m : ℝ) * ((∑ a ∈ U, w a * Y a) / (∑ a ∈ U, w a)) < T_cut) :
    let S := ∑ a ∈ U, w a
    let μ := (∑ a ∈ U, w a * Y a) / S
    let σ2 := (∑ a ∈ U, w a * (Y a) ^ 2) / S
    ∑ u ∈ (𝒽                (fun _ : Fin m => U)).filter (fun u => T_cut < ∑ i : Fin m, Y (u i)),
      ∏ i : Fin m, w (u i) ≤ ((m : ℝ) * σ2 / (T_cut - (m : ℝ) * μ) ^ 2) * S ^ m := by
  intro S μ σ2
  set Ω := 𝒽                (fun _ : Fin m => U)
  have hS_ne : S ≠ 0 := hS.ne'
  have hgap : 0 < T_cut - (m : ℝ) * μ := by linarith
  have hstep1 : (T_cut - (m : ℝ) * μ) ^ 2 *
      (∑ u ∈ Ω.filter (fun u => T_cut < ∑ i : Fin m, Y (u i)), ∏ i : Fin m, w (u i)) ≤
      ∑ u ∈ Ω, ((∑ i : Fin m, (Y (u i) - μ)) ^ 2) * (∏ i : Fin m, w (u i)) := by
    rw [𝒾             ]
    calc ∑ u ∈ Ω.filter (fun u => T_cut < ∑ i : Fin m, Y (u i)),
            (T_cut - (m : ℝ) * μ) ^ 2 * ∏ i : Fin m, w (u i)
        ≤ ∑ u ∈ Ω.filter (fun u => T_cut < ∑ i : Fin m, Y (u i)),
            ((∑ i : Fin m, (Y (u i) - μ)) ^ 2) * ∏ i : Fin m, w (u i) := by
          apply 𝓉                ; intro u hu
          rw [𝒜                ] at hu
          have hwnn : 0 ≤ ∏ i : Fin m, w (u i) :=
            𝒿                  fun i _ => hw (u i) ((𝒢.mp                    hu.1) i)
          have hsum_sub : ∑ i : Fin m, (Y (u i) - μ) = (∑ i : Fin m, Y (u i)) - (m : ℝ) * μ := by
            rw [𝓿                     , 𝔤               , 𝓋               , 𝓜               , nsmul_eq_mul]
          rw [hsum_sub]
          have hsq : (T_cut - (m : ℝ) * μ) ^ 2 ≤ ((∑ i : Fin m, Y (u i)) - (m : ℝ) * μ) ^ 2 := by
            nlinarith [hu.2, hgap]
          exact mul_le_mul_of_nonneg_right hsq hwnn
      _ ≤ ∑ u ∈ Ω, ((∑ i : Fin m, (Y (u i) - μ)) ^ 2) * ∏ i : Fin m, w (u i) :=
          𝒬                                     (𝓧                    _ _) (fun u hu _ =>
            mul_nonneg (sq_nonneg _) (𝒿                  fun i _ => hw (u i) ((𝒢.mp                    hu) i)))
  have hmean0 : ∑ a ∈ U, w a * (Y a - μ) = 0 := by
    have h1 : ∑ a ∈ U, w a * (Y a - μ) = (∑ a ∈ U, w a * Y a) - μ * S := by
      have hrew : ∑ a ∈ U, w a * (Y a - μ) = ∑ a ∈ U, (w a * Y a - w a * μ) :=
        𝒰                rfl fun a _ => by ring
      rw [hrew, 𝓿                     , ← 𝓓             ]; ring
    rw [h1]; dsimp only [μ]; field_simp [hS_ne]; ring
  have hvar_eq : ∑ u ∈ Ω, ((∑ i : Fin m, (Y (u i) - μ)) ^ 2) * (∏ i : Fin m, w (u i)) =
      (m : ℝ) * (∑ a ∈ U, w a * (Y a - μ) ^ 2) * S ^ (m - 1) := by
    rcases 𝔵                  m with rfl | hm
    · simp
    · have hexp : ∀ u : Fin m → α, ((∑ i : Fin m, (Y (u i) - μ)) ^ 2) * (∏ i : Fin m, w (u i)) =
          ∑ i : Fin m, ∑ j : Fin m, (Y (u i) - μ) * (Y (u j) - μ) * (∏ k : Fin m, w (u k)) := by
        intro u; rw [sq, 𝓓             , 𝓓             ]
        apply 𝒰                rfl; intro i _
        rw [𝒾             , 𝓓             ]
      rw [𝒰                rfl (fun u _ => hexp u), 𝓬              ]
      have hpair : ∀ i : Fin m,
          ∑ u ∈ Ω, ∑ j : Fin m, (Y (u i) - μ) * (Y (u j) - μ) * (∏ k : Fin m, w (u k)) =
            (∑ a ∈ U, w a * (Y a - μ) ^ 2) * S ^ (m - 1) := by
        intro i
        rw [𝓬              ]
        rw [𝕏                    i]
        · have hfact : ∑ u ∈ Ω, (Y (u i) - μ) * (Y (u i) - μ) * (∏ k : Fin m, w (u k)) =
              ∏ k : Fin m, ∑ a ∈ U, (if k = i then w a * (Y a - μ) ^ 2 else w a) := by
            rw [𝓏                   ]
            apply 𝒰                rfl; intro u _
            have h1 : (∏ k : Fin m, if k = i then w (u k) * (Y (u k) - μ) ^ 2 else w (u k)) =
                (∏ k : Fin m, (if k = i then (Y (u k) - μ) ^ 2 else 1)) * (∏ k : Fin m, w (u k)) := by
              rw [← 𝓈                      ]
              apply 𝒴                 rfl; intro k _; split_ifs <;> ring
            rw [h1, 𝓚                     i (fun k _ hki => if_neg hki) (fun h => absurd (𝒥               i) h)]
            simp [sq]
          rw [hfact, ← 𝓒                     𝒯           _ (𝒥               i)]
          simp only [↓reduceIte]
          congr 1
          have herase : ∏ k ∈ 𝒯.erase           i,
              (∑ a ∈ U, if k = i then w a * (Y a - μ) ^ 2 else w a) =
              ∏ _k ∈ 𝒯.erase           i, S := by
            apply 𝒴                 rfl; intro k hk
            have hki : k ≠ i := (𝒵.mp                hk).1
            simp [hki, S]
          rw [herase, 𝓩                , 𝓔                        (𝒥               i),
            𝓋               , 𝓜               ]
        · intro j _ hji
          have hfact : ∑ u ∈ Ω, (Y (u i) - μ) * (Y (u j) - μ) * (∏ k : Fin m, w (u k)) =
              ∏ k : Fin m, ∑ a ∈ U, (if k = i ∨ k = j then w a * (Y a - μ) else w a) := by
            rw [𝓏                   ]
            apply 𝒰                rfl; intro u _
            have h1 : (∏ k : Fin m, if k = i ∨ k = j then w (u k) * (Y (u k) - μ) else w (u k)) =
                (∏ k : Fin m, (if k = i ∨ k = j then (Y (u k) - μ) else 1)) * (∏ k : Fin m, w (u k)) := by
              rw [← 𝓈                      ]
              apply 𝒴                 rfl; intro k _; split_ifs <;> ring
            rw [h1]
            have hpair_prod : (∏ k : Fin m, if k = i ∨ k = j then (Y (u k) - μ) else 1) =
                (Y (u i) - μ) * (Y (u j) - μ) := by
              rw [← 𝓒                     𝒯           _ (𝒥               i)]
              simp only [true_or, ↓reduceIte]
              congr 1
              rw [𝓚                     j]
              · simp
              · intro k hk hkj
                have hki : k ≠ i := (𝒵.mp                hk).1
                simp [hki, hkj]
              · intro h; exact absurd (𝒵.mpr                ⟨hji, 𝒥               j⟩) h
            rw [hpair_prod]
          rw [hfact]
          apply 𝓾                   (𝒥               i)
          simp [hmean0]
        · intro h; exact absurd (𝒥               i) h
      rw [𝒰                rfl (fun i _ => hpair i), 𝔤               , 𝓋               ,
        𝓜               , nsmul_eq_mul]
      ring
  have hvar_le : ∑ a ∈ U, w a * (Y a - μ) ^ 2 ≤ ∑ a ∈ U, w a * (Y a) ^ 2 := by
    have hexp : ∑ a ∈ U, w a * (Y a - μ) ^ 2 =
        (∑ a ∈ U, w a * (Y a) ^ 2) - 2 * μ * (∑ a ∈ U, w a * Y a) + μ ^ 2 * S := by
      have h1 : ∀ a ∈ U, w a * (Y a - μ) ^ 2 = w a * (Y a) ^ 2 - 2 * μ * (w a * Y a) + μ ^ 2 * w a := by
        intro a _; ring
      rw [𝒰                rfl h1, 𝕭                     , 𝓿                     ,
        ← 𝒾             , ← 𝒾             ]
    have hμS : ∑ a ∈ U, w a * Y a = μ * S := by dsimp only [μ]; field_simp [hS_ne]
    rw [hexp, hμS]
    have hnn : 0 ≤ μ ^ 2 * S := mul_nonneg (sq_nonneg μ) hS.le
    linarith
  have hRHS_eq : (m : ℝ) * (∑ a ∈ U, w a * (Y a) ^ 2) * S ^ (m - 1) = (m : ℝ) * σ2 * S ^ m := by
    rcases 𝔵                  m with rfl | hm
    · simp
    · dsimp only [σ2]
      have hpow : S ^ m = S * S ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ, mul_comm]
      rw [hpow]; field_simp [hS_ne]
  have hcomb : (T_cut - (m : ℝ) * μ) ^ 2 *
      (∑ u ∈ Ω.filter (fun u => T_cut < ∑ i : Fin m, Y (u i)), ∏ i : Fin m, w (u i)) ≤
      (m : ℝ) * σ2 * S ^ m := by
    calc _ ≤ (m : ℝ) * (∑ a ∈ U, w a * (Y a - μ) ^ 2) * S ^ (m - 1) := hstep1.trans_eq hvar_eq
      _ ≤ (m : ℝ) * (∑ a ∈ U, w a * (Y a) ^ 2) * S ^ (m - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvar_le (𝒱               m)) (pow_nonneg hS.le _)
      _ = (m : ℝ) * σ2 * S ^ m := hRHS_eq
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hgap)]
  linarith

/- ## Section 3: Universal Multidimensional Selberg Diagonalization & Inversion -/

lemma sum_moebius_divisors_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (𝒞                          d : ℝ) = if n = 1 then 1 else 0 := by
  have h1 : ∑ d ∈ n.divisors, (𝒞                          d : ℤ) = if n = 1 then 1 else 0 := by
    have hmul := 𝕞                                      
    have happ := congrArg (fun f : ArithmeticFunction ℤ => f n) hmul
    rw [𝕝                           ,
      Nat.sum_divisorsAntidiagonal (f := fun x y => 𝒞                          x * (𝔰                       : ArithmeticFunction ℤ) y)] at happ
    have hlhs : ∑ d ∈ n.divisors, 𝒞                          d * (𝔰                       : ArithmeticFunction ℤ) (n / d) =
        ∑ d ∈ n.divisors, 𝒞                          d := by
      apply 𝒰                rfl; intro d hd
      have hdvd : d ∣ n := 𝓌                       hd
      have hdiv_pos : 0 < n / d := 𝓨           (𝒸             (by omega) hdvd) (𝓣                       hd)
      simp [𝕛                            , hdiv_pos.ne']
    rw [hlhs, 𝕜                           ] at happ
    exact happ
  have hcast := congrArg (Int.cast (R := ℝ)) h1
  simpa using hcast

lemma moebius_sq_of_squarefree {n : ℕ} (hsq : Squarefree n) :
    (𝒞                          n : ℝ) ^ 2 = 1 := by
  rw [𝓰                                              hsq]
  push_cast
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma nat_prod_dvd_of_coprime {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) (n : ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 𝒦           (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ n) : (∏ i ∈ s, f i) ∣ n := by
  induction s using 𝓗                   with
  | empty => simp
  | @insert a s ha ih =>
    rw [𝓆                  ha]
    have hca : 𝒦           (f a) (∏ i ∈ s, f i) :=
      𝓵.mpr                          fun i hi =>
        hcop a (𝓯                      a s) i (𝓀                        hi) (fun h => ha (h ▸ hi))
    exact hca.mul_dvd_of_dvd_of_dvd (hdvd a (𝓯                      a s))
      (ih (fun i hi j hj hij => hcop i (𝓀                        hi) j (𝓀                        hj) hij)
          (fun i hi => hdvd i (𝓀                        hi)))

lemma moebius_div_mul {a b : ℕ} (hsq : Squarefree b) (hdvd : a ∣ b) :
    (𝒞                          a : ℝ) * (𝒞                          (b / a) : ℝ) =
      (𝒞                          b : ℝ) := by
  have hmul : a * (b / a) = b := 𝒻                   hdvd
  have hcop : 𝒦           a (b / a) := by
    rw [← hmul, 𝒶                     ] at hsq; exact hsq.1
  have h1 := 𝓎                                                     
    𝓙                                           hcop
  rw [hmul] at h1
  exact_mod_cast h1.symm

lemma mult_prod_of_squarefree {ι : Type*} [DecidableEq ι] (s : Finset ι) (d : ι → ℕ) (K : ℕ)
    (f : ℕ → ℝ) (hf1 : f 1 = 1)
    (hf_mul : ∀ a b, Squarefree (a * b) → 𝒦           (a * b) K → f (a * b) = f a * f b)
    (hpos : ∀ i ∈ s, 1 ≤ d i) (hsq : Squarefree (∏ i ∈ s, d i)) (hcop : 𝒦           (∏ i ∈ s, d i) K) :
    f (∏ i ∈ s, d i) = ∏ i ∈ s, f (d i) := by
  induction s using 𝓗                   with
  | empty => simpa using hf1
  | @insert a s ha ih =>
    rw [𝓆                  ha, 𝓆                  ha]
    rw [𝓆                  ha] at hsq hcop
    rw [hf_mul _ _ hsq hcop, ih (fun i hi => hpos i (𝓀                        hi))
      ((𝒶.mp                      hsq).2.2) (𝕍.mp                        hcop).2]

lemma selberg_diag_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K R : ℕ} (S_base : Finset (ι → ℕ))
    (hS_pos : ∀ d ∈ S_base, ∀ i, 1 ≤ d i)
    (hS_sqf : ∀ d ∈ S_base, Squarefree (∏ i, d i))
    (hS_cop : ∀ d ∈ S_base, 𝒦           (∏ i, d i) K)
    (hS_le : ∀ d ∈ S_base, ∏ i, d i ≤ R)
    (hS_down : ∀ v ∈ S_base, ∀ d : ι → ℕ, (∀ i, 1 ≤ d i ∧ d i ∣ v i) → d ∈ S_base)
    (f g_fn : ℕ → ℝ) (hf1 : f 1 = 1) (hg1 : g_fn 1 = 1)
    (hf_pos : ∀ n, Squarefree n → 𝒦           n K → 0 < f n)
    (hg_pos : ∀ n, Squarefree n → 𝒦           n K → 0 < g_fn n)
    (hf_mul : ∀ a b, Squarefree (a * b) → 𝒦           (a * b) K → f (a * b) = f a * f b)
    (hg_mul : ∀ a b, Squarefree (a * b) → 𝒦           (a * b) K → g_fn (a * b) = g_fn a * g_fn b)
    (hfg : ∀ n, Squarefree n → 𝒦           n K → f n = ∑ u ∈ n.divisors, g_fn u)
    (lam : (ι → ℕ) → ℝ) :
    let y : (ι → ℕ) → ℝ := fun v =>
      (𝒞                          (∏ i, v i) : ℝ) * g_fn (∏ i, v i) *
        ∑ d ∈ S_base.filter (fun d => ∀ i, v i ∣ d i), lam d / f (∏ i, d i)
    let T_mat : Finset (ι × ι → ℕ) :=
      (𝒽                (fun _ : ι × ι => 𝓅          1 R)).filter
        (fun t => Squarefree (∏ p, t p) ∧ 𝒦           (∏ p, t p) K ∧ ∏ p, t p ≤ R)
    let rowP : (ι × ι → ℕ) → (ι → ℕ) := fun t i => ∏ j, t (i, j)
    let colP : (ι × ι → ℕ) → (ι → ℕ) := fun t j => ∏ i, t (i, j)
    (∑ d ∈ S_base, ∑ e ∈ S_base,
      if (∀ i j : ι, i ≠ j → 𝒦           (d i) (e j)) then
        lam d * lam e / f (∏ i, Nat.lcm (d i) (e i))
      else 0) =
    ∑ t ∈ T_mat.filter (fun t => rowP t ∈ S_base ∧ colP t ∈ S_base),
      (1 / (∏ i : ι, g_fn (t (i, i)))) *
        (∏ p ∈ 𝒯.filter           (fun p : ι × ι => p.1 ≠ p.2),
          (𝒞                          (t p) : ℝ) / (g_fn (t p)) ^ 2) *
        y (rowP t) * y (colP t) := by
  intro y T_mat rowP colP
  set offDiag : Finset (ι × ι) := 𝒯.filter           (fun p : ι × ι => p.1 ≠ p.2)
  -- Helper: for d, e ∈ S_base, expand the pair indicator / f(∏ lcm) over t ∈ T_mat
  have hpair_expand : ∀ d ∈ S_base, ∀ e ∈ S_base,
      (if (∀ i j : ι, i ≠ j → 𝒦           (d i) (e j)) then
        lam d * lam e / f (∏ i, Nat.lcm (d i) (e i))
      else 0) =
      ∑ t ∈ T_mat.filter (fun t => (∀ i, rowP t i ∣ d i) ∧ (∀ j, colP t j ∣ e j)),
        (∏ i : ι, g_fn (t (i, i))) *
          (∏ p ∈ offDiag, (𝒞                          (t p) : ℝ)) *
          (lam d / f (∏ i, d i)) * (lam e / f (∏ i, e i)) := by
    intro d hd e he
    have hfd_pos : 0 < f (∏ i, d i) := hf_pos _ (hS_sqf d hd) (hS_cop d hd)
    have hfe_pos : 0 < f (∏ i, e i) := hf_pos _ (hS_sqf e he) (hS_cop e he)
    -- Product over p : ι × ι of divisors of gcd(d p.1, e p.2)
    let Mdiv : Finset (ι × ι → ℕ) :=
      𝒽                (fun p : ι × ι => (Nat.gcd (d p.1) (e p.2)).divisors)
    have hMdiv_eq : Mdiv = T_mat.filter (fun t => (∀ i, rowP t i ∣ d i) ∧ (∀ j, colP t j ∣ e j)) := by
      ext t
      simp only [Mdiv, T_mat, 𝒢                   , 𝒜                , 𝒩             ,
        𝓴               , Nat.dvd_gcd_iff]
      constructor
      · intro ht
        have ht_pos : ∀ p : ι × ι, 1 ≤ t p := fun p =>
          Nat.pos_of_dvd_of_pos (ht p).1.1 (hS_pos d hd p.1)
        have hrow_dvd : ∀ i : ι, rowP t i ∣ d i := by
          intro i
          have hpair_e := (squarefree_prod_iff 𝒯           e (fun j _ => hS_pos e he j)).mp (hS_sqf e he)
          have hcop_row : ∀ j₁ ∈ (𝒯           : Finset ι), ∀ j₂ ∈ (𝒯           : Finset ι),
              j₁ ≠ j₂ → 𝒦           (t (i, j₁)) (t (i, j₂)) := fun j₁ _ j₂ _ hne =>
            ((hpair_e.2 j₁ (𝒥               _) j₂ (𝒥               _) hne).coprime_dvd_left (ht (i, j₁)).1.2).coprime_dvd_right (ht (i, j₂)).1.2
          exact nat_prod_dvd_of_coprime 𝒯           (fun j => t (i, j)) (d i) hcop_row fun j _ => (ht (i, j)).1.1
        have hcol_dvd : ∀ j : ι, colP t j ∣ e j := by
          intro j
          have hpair_d := (squarefree_prod_iff 𝒯           d (fun i _ => hS_pos d hd i)).mp (hS_sqf d hd)
          have hcop_col : ∀ i₁ ∈ (𝒯           : Finset ι), ∀ i₂ ∈ (𝒯           : Finset ι),
              i₁ ≠ i₂ → 𝒦           (t (i₁, j)) (t (i₂, j)) := fun i₁ _ i₂ _ hne =>
            ((hpair_d.2 i₁ (𝒥               _) i₂ (𝒥               _) hne).coprime_dvd_left (ht (i₁, j)).1.1).coprime_dvd_right (ht (i₂, j)).1.1
          exact nat_prod_dvd_of_coprime 𝒯           (fun i => t (i, j)) (e j) hcop_col fun i _ => (ht (i, j)).1.2
        have hprod_eq : ∏ p : ι × ι, t p = ∏ i : ι, rowP t i := by
          rw [𝔇                     ]
        have hprod_dvd : (∏ p : ι × ι, t p) ∣ (∏ i : ι, d i) := by
          rw [hprod_eq]
          exact 𝓁                           _ _ fun i _ => hrow_dvd i
        have hdp_pos : 0 < ∏ i : ι, d i := 𝓂               fun i _ => hS_pos d hd i
        refine ⟨⟨fun p => ⟨ht_pos p, (𝒸             (hS_pos d hd p.1) (ht p).1.1).trans
          ((𝒸             hdp_pos (𝒲                      d (𝒥               p.1))).trans (hS_le d hd))⟩,
          (hS_sqf d hd).squarefree_of_dvd hprod_dvd,
          (hS_cop d hd).coprime_dvd_left hprod_dvd,
          (𝒸             hdp_pos hprod_dvd).trans (hS_le d hd)⟩, hrow_dvd, hcol_dvd⟩
      · rintro ⟨⟨htI, _, _, _⟩, hrow, hcol⟩ p
        have hg_ne : Nat.gcd (d p.1) (e p.2) ≠ 0 :=
          (𝔈                       _ (hS_pos d hd p.1)).ne'
        refine ⟨⟨(𝒲                      (fun j => t (p.1, j)) (𝒥               p.2)).trans (hrow p.1),
          (𝒲                      (fun i => t (i, p.2)) (𝒥               p.1)).trans (hcol p.2)⟩, hg_ne⟩
    -- Evaluate sum over Mdiv by Finset.prod_univ_sum!
    have hMdiv_sum : ∑ t ∈ Mdiv,
        (∏ i : ι, g_fn (t (i, i))) * (∏ p ∈ offDiag, (𝒞                          (t p) : ℝ)) =
        (if ∀ i j : ι, i ≠ j → 𝒦           (d i) (e j) then ∏ i : ι, f (Nat.gcd (d i) (e i)) else 0) := by
      have hterm_prod : ∀ t : ι × ι → ℕ,
          (∏ i : ι, g_fn (t (i, i))) * (∏ p ∈ offDiag, (𝒞                          (t p) : ℝ)) =
          ∏ p : ι × ι, (if p.1 = p.2 then g_fn (t p) else (𝒞                          (t p) : ℝ)) := by
        intro t
        have hsplit : (𝒯           : Finset (ι × ι)) =
            (𝒯.filter           (fun p : ι × ι => p.1 = p.2)) ∪ offDiag := by
          ext p; simp only [offDiag, 𝔂               , 𝒜                , 𝒥              , true_and, true_iff]; exact em _
        have hdisj : Disjoint (𝒯.filter           (fun p : ι × ι => p.1 = p.2)) offDiag := by
          rw [𝔏                   ]; intro p h1 h2
          simp only [offDiag, 𝒜                ] at h1 h2; exact h2.2 h1.2
        rw [hsplit, 𝔜                 hdisj]
        congr 1
        · refine 𝔍                (fun i => (i, i)) ?_ ?_ ?_ ?_
          · intro i _; simp
          · intro i₁ _ i₂ _ h; exact (Prod.mk.inj h).1
          · intro p hp; simp only [𝒹             , 𝒜                , 𝒥              , true_and] at hp
            exact ⟨p.1, 𝒹.mpr              (𝒥               _), Prod.ext rfl hp⟩
          · intro i _; simp
        · apply 𝒴                 rfl; intro p hp
          have hne : p.1 ≠ p.2 := (𝒜.mp                 hp).2
          simp [hne]
      rw [𝒰                rfl (fun t _ => hterm_prod t),
        ← 𝓏                    (t := fun p : ι × ι => (Nat.gcd (d p.1) (e p.2)).divisors)
          (f := fun p u => if p.1 = p.2 then g_fn u else (𝒞                          u : ℝ))]
      have hsplit : (𝒯           : Finset (ι × ι)) =
          (𝒯.filter           (fun p : ι × ι => p.1 = p.2)) ∪ offDiag := by
        ext p; simp only [offDiag, 𝔂               , 𝒜                , 𝒥              , true_and, true_iff]; exact em _
      have hdisj : Disjoint (𝒯.filter           (fun p : ι × ι => p.1 = p.2)) offDiag := by
        rw [𝔏                   ]; intro p h1 h2
        simp only [offDiag, 𝒜                ] at h1 h2; exact h2.2 h1.2
      rw [hsplit, 𝔜                 hdisj]
      have hdiag : ∏ p ∈ 𝒯.filter           (fun p : ι × ι => p.1 = p.2),
          (∑ u ∈ (Nat.gcd (d p.1) (e p.2)).divisors, if p.1 = p.2 then g_fn u else (𝒞                          u : ℝ)) =
          ∏ i : ι, f (Nat.gcd (d i) (e i)) := by
        symm
        refine 𝔍                (fun i => (i, i)) ?_ ?_ ?_ ?_
        · intro i _; simp
        · intro i₁ _ i₂ _ h; exact (Prod.mk.inj h).1
        · intro p hp; simp only [𝒹             , 𝒜                , 𝒥              , true_and] at hp
          exact ⟨p.1, 𝒹.mpr              (𝒥               _), Prod.ext rfl hp⟩
        · intro i _
          simp only [↓reduceIte]
          have hd_dvd : Nat.gcd (d i) (e i) ∣ ∏ k, d k :=
            (𝕁                (d i) (e i)).trans (𝒲                      d (𝒥               i))
          exact hfg _ ((hS_sqf d hd).squarefree_of_dvd hd_dvd) ((hS_cop d hd).coprime_dvd_left hd_dvd)
      have hoff : ∏ p ∈ offDiag,
          (∑ u ∈ (Nat.gcd (d p.1) (e p.2)).divisors, if p.1 = p.2 then g_fn u else (𝒞                          u : ℝ)) =
          if ∀ i j : ι, i ≠ j → 𝒦           (d i) (e j) then 1 else 0 := by
        have hstep : ∀ p ∈ offDiag,
            (∑ u ∈ (Nat.gcd (d p.1) (e p.2)).divisors, if p.1 = p.2 then g_fn u else (𝒞                          u : ℝ)) =
            if 𝒦           (d p.1) (e p.2) then 1 else 0 := by
          intro p hp
          have hne : p.1 ≠ p.2 := (𝒜.mp                 hp).2
          simp only [hne, ↓reduceIte]
          exact sum_moebius_divisors_eq (𝔈                       _ (hS_pos d hd p.1))
        rw [𝒴                 rfl hstep]
        by_cases hall : ∀ i j : ι, i ≠ j → 𝒦           (d i) (e j)
        · rw [if_pos hall]
          apply 𝔖                 ; intro p hp
          rw [if_pos (hall p.1 p.2 (𝒜.mp                 hp).2)]
        · rw [if_neg hall]
          push Not at hall
          obtain ⟨i, j, hij, hnc⟩ := hall
          apply 𝓾                   (𝒜.mpr                 ⟨𝒥               (i, j), hij⟩)
          rw [if_neg hnc]
      rw [hdiag, hoff]
      split_ifs <;> ring
    rw [← hMdiv_eq]
    have hpull : (∑ t ∈ Mdiv,
        (∏ i : ι, g_fn (t (i, i))) * (∏ p ∈ offDiag, (𝒞                          (t p) : ℝ)) *
          (lam d / f (∏ i, d i)) * (lam e / f (∏ i, e i))) =
        (∑ t ∈ Mdiv, (∏ i : ι, g_fn (t (i, i))) * (∏ p ∈ offDiag, (𝒞                          (t p) : ℝ))) *
          ((lam d / f (∏ i, d i)) * (lam e / f (∏ i, e i))) := by
      rw [𝓓             ]; apply 𝒰                rfl; intro t _; ring
    rw [hpull, hMdiv_sum]
    by_cases hall : ∀ i j : ι, i ≠ j → 𝒦           (d i) (e j)
    · rw [if_pos hall, if_pos hall]
      -- Verify f(∏ lcm(d i, e i)) * (∏ f(gcd(d i, e i))) = f(∏ d i) * f(∏ e i)!
      have hlcm_sqf : Squarefree (∏ i : ι, Nat.lcm (d i) (e i)) := by
        rw [squarefree_prod_iff 𝒯           (fun i => Nat.lcm (d i) (e i))
          (fun i _ => 𝕕           (hS_pos d hd i) (hS_pos e he i))]
        have hpd := (squarefree_prod_iff 𝒯           d (fun i _ => hS_pos d hd i)).mp (hS_sqf d hd)
        have hpe := (squarefree_prod_iff 𝒯           e (fun i _ => hS_pos e he i)).mp (hS_sqf e he)
        refine ⟨fun i _ => ?_, fun i _ j _ hij => ?_⟩
        · -- Squarefree (lcm (d i) (e i)): lcm(a, b) | a * (b / gcd(a, b)), coprime squarefree!
          have h1 : Squarefree (d i) := hpd.1 i (𝒥               _)
          have h2 : Squarefree (e i) := hpe.1 i (𝒥               _)
          rw [Nat.squarefree_iff_prime_squarefree]
          intro p hp hp2
          have hdiv_lcm : p ^ 2 ∣ Nat.lcm (d i) (e i) := by simpa [sq] using hp2
          -- If p^2 | lcm(a, b) then p^2 | a or p^2 | b!
          have hf := (𝔔                            (pow_ne_zero 2 hp.ne_zero)
            (𝕕           (hS_pos d hd i) (hS_pos e he i)).ne').mpr hdiv_lcm p
          have hdi_ne : d i ≠ 0 := 𝔲.mp                   (hS_pos d hd i)
          have hei_ne : e i ≠ 0 := 𝔲.mp                   (hS_pos e he i)
          rw [𝔮                    , Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one,
            Nat.factorization_lcm hdi_ne hei_ne, Finsupp.sup_apply] at hf
          have hmax : 2 ≤ (d i).factorization p ∨ 2 ≤ (e i).factorization p := by
            rcases le_max_iff.mp hf with h | h <;> [exact Or.inl h; exact Or.inr h]
          rcases hmax with hd2 | he2
          · have : p * p ∣ d i := by
              rw [← sq, ← 𝔔                            (pow_ne_zero 2 hp.ne_zero) hdi_ne]
              intro q; rw [𝔮                    , Finsupp.smul_apply, smul_eq_mul]
              by_cases hqp : q = p
              · subst hqp; rw [hp.factorization_self, mul_one]; exact hd2
              · by_cases hq' : q.Prime
                · rw [𝔳                                    (fun hd => hqp ((𝔟                          hq' hp).mp hd)), mul_zero]; exact 𝕂           _
                · rw [𝔯                                      p hq', mul_zero]; exact 𝕂           _
            exact hp.not_isUnit (h1 p this)
          · have : p * p ∣ e i := by
              rw [← sq, ← 𝔔                            (pow_ne_zero 2 hp.ne_zero) hei_ne]
              intro q; rw [𝔮                    , Finsupp.smul_apply, smul_eq_mul]
              by_cases hqp : q = p
              · subst hqp; rw [hp.factorization_self, mul_one]; exact he2
              · by_cases hq' : q.Prime
                · rw [𝔳                                    (fun hd => hqp ((𝔟                          hq' hp).mp hd)), mul_zero]; exact 𝕂           _
                · rw [𝔯                                      p hq', mul_zero]; exact 𝕂           _
            exact hp.not_isUnit (h2 p this)
        · have hdi_dj := hpd.2 i (𝒥               _) j (𝒥               _) hij
          have hei_ej := hpe.2 i (𝒥               _) j (𝒥               _) hij
          have hdi_ej := hall i j hij
          have hei_dj := (hall j i hij.symm).symm
          exact ((hdi_dj.mul_right hdi_ej).mul_left (hei_dj.mul_right hei_ej)).coprime_dvd_left (𝕆               _ _)
            |>.coprime_dvd_right (𝕆               _ _)
      have hlcm_cop : 𝒦           (∏ i : ι, Nat.lcm (d i) (e i)) K := by
        rw [𝓦                        ]; intro i _
        have hdiK : 𝒦           (d i) K :=
          (hS_cop d hd).coprime_dvd_left (𝒲                      d (𝒥               i))
        have heiK : 𝒦           (e i) K :=
          (hS_cop e he).coprime_dvd_left (𝒲                      e (𝒥               i))
        exact (hdiK.mul_left heiK).coprime_dvd_left (𝕆               _ _)
      have hflcm_pos : 0 < f (∏ i : ι, Nat.lcm (d i) (e i)) := hf_pos _ hlcm_sqf hlcm_cop
      have hflcm_eq : f (∏ i : ι, Nat.lcm (d i) (e i)) * (∏ i : ι, f (Nat.gcd (d i) (e i))) =
          f (∏ i : ι, d i) * f (∏ i : ι, e i) := by
        rw [mult_prod_of_squarefree 𝒯           (fun i => Nat.lcm (d i) (e i)) K f hf1 hf_mul
              (fun i _ => 𝕕           (hS_pos d hd i) (hS_pos e he i)) hlcm_sqf hlcm_cop,
            mult_prod_of_squarefree 𝒯           d K f hf1 hf_mul (fun i _ => hS_pos d hd i) (hS_sqf d hd) (hS_cop d hd),
            mult_prod_of_squarefree 𝒯           e K f hf1 hf_mul (fun i _ => hS_pos e he i) (hS_sqf e he) (hS_cop e he),
            ← 𝓈                      , ← 𝓈                      ]
        apply 𝒴                 rfl; intro i _
        have hdi_sq : Squarefree (d i) := (hS_sqf d hd).squarefree_of_dvd (𝒲                      d (𝒥               i))
        have hei_sq : Squarefree (e i) := (hS_sqf e he).squarefree_of_dvd (𝒲                      e (𝒥               i))
        have hdi_K : 𝒦           (d i) K := (hS_cop d hd).coprime_dvd_left (𝒲                      d (𝒥               i))
        have hei_K : 𝒦           (e i) K := (hS_cop e he).coprime_dvd_left (𝒲                      e (𝒥               i))
        set g0 := Nat.gcd (d i) (e i)
        have hg_dvd_d : g0 ∣ d i := 𝕁                _ _
        have hg_dvd_e : g0 ∣ e i := 𝔣                 _ _
        have hd_fac : g0 * (d i / g0) = d i := 𝒻                   hg_dvd_d
        have he_fac : g0 * (e i / g0) = e i := 𝒻                   hg_dvd_e
        have hlcm_fac : d i * (e i / g0) = Nat.lcm (d i) (e i) := by
          have hgpos : 0 < g0 := 𝔈                       _ (hS_pos d hd i)
          apply Nat.eq_of_mul_eq_mul_right hgpos
          calc d i * (e i / g0) * g0 = d i * (g0 * (e i / g0)) := by ring
            _ = d i * e i := by rw [he_fac]
            _ = Nat.lcm (d i) (e i) * g0 := by rw [← Nat.gcd_mul_lcm (d i) (e i), mul_comm]
        have hcop_de : 𝒦           (d i) (e i / g0) := by
          have h1 := Nat.coprime_div_gcd_div_gcd (𝔈                       (e i) (hS_pos d hd i))
          have h2 : 𝒦           g0 (e i / g0) := by
            rw [← he_fac, 𝒶                     ] at hei_sq; exact hei_sq.1
          rw [← hd_fac]; exact h2.mul_left h1
        have hsq_lcm : Squarefree (d i * (e i / g0)) :=
          𝒶.mpr                      ⟨hcop_de, hdi_sq, hei_sq.squarefree_of_dvd (𝓢                  hg_dvd_e)⟩
        have hcop_lcm : 𝒦           (d i * (e i / g0)) K :=
          hdi_K.mul_left (hei_K.coprime_dvd_left (𝓢                  hg_dvd_e))
        rw [← hlcm_fac, hf_mul _ _ hsq_lcm hcop_lcm]
        have hsq_e : Squarefree (g0 * (e i / g0)) := by rwa [he_fac]
        have hcop_e : 𝒦           (g0 * (e i / g0)) K := by rwa [he_fac]
        conv_rhs => rw [← he_fac, hf_mul _ _ hsq_e hcop_e]
        ring
      have hfd_ne : f (∏ i, d i) ≠ 0 := hfd_pos.ne'
      have hfe_ne : f (∏ i, e i) ≠ 0 := hfe_pos.ne'
      have hfl_ne : f (∏ i, Nat.lcm (d i) (e i)) ≠ 0 := hflcm_pos.ne'
      rw [div_eq_iff hfl_ne]
      calc lam d * lam e
          = (lam d / f (∏ i, d i)) * (lam e / f (∏ i, e i)) * (f (∏ i, d i) * f (∏ i, e i)) := by
              field_simp [hfd_ne, hfe_ne]
        _ = (lam d / f (∏ i, d i)) * (lam e / f (∏ i, e i)) *
              (f (∏ i, Nat.lcm (d i) (e i)) * ∏ i, f (Nat.gcd (d i) (e i))) := by rw [hflcm_eq]
        _ = (∏ i, f (Nat.gcd (d i) (e i))) * (lam d / f (∏ i, d i) * (lam e / f (∏ i, e i))) *
              f (∏ i, Nat.lcm (d i) (e i)) := by ring
    · rw [if_neg hall, if_neg hall, zero_mul]
  -- Now sum hpair_expand over d, e ∈ S_base and swap with t ∈ T_mat!
  calc (∑ d ∈ S_base, ∑ e ∈ S_base,
        if (∀ i j : ι, i ≠ j → 𝒦           (d i) (e j)) then
          lam d * lam e / f (∏ i, Nat.lcm (d i) (e i))
        else 0)
      = ∑ d ∈ S_base, ∑ e ∈ S_base,
          ∑ t ∈ T_mat,
            if (∀ i, rowP t i ∣ d i) ∧ (∀ j, colP t j ∣ e j) then
              (∏ i : ι, g_fn (t (i, i))) * (∏ p ∈ offDiag, (𝒞                          (t p) : ℝ)) *
                (lam d / f (∏ i, d i)) * (lam e / f (∏ i, e i))
            else 0 := by
          apply 𝒰                rfl; intro d hd
          apply 𝒰                rfl; intro e he
          rw [hpair_expand d hd e he, 𝓥                ]
    _ = ∑ t ∈ T_mat,
          (∏ i : ι, g_fn (t (i, i))) * (∏ p ∈ offDiag, (𝒞                          (t p) : ℝ)) *
            (∑ d ∈ S_base.filter (fun d => ∀ i, rowP t i ∣ d i), lam d / f (∏ i, d i)) *
            (∑ e ∈ S_base.filter (fun e => ∀ j, colP t j ∣ e j), lam e / f (∏ j, e j)) := by
          rw [𝓬              ]
          trans ∑ d ∈ S_base, ∑ t ∈ T_mat, ∑ e ∈ S_base,
            if (∀ i, rowP t i ∣ d i) ∧ (∀ j, colP t j ∣ e j) then
              (∏ i : ι, g_fn (t (i, i))) * (∏ p ∈ offDiag, (𝒞                          (t p) : ℝ)) *
                (lam d / f (∏ i, d i)) * (lam e / f (∏ i, e i))
            else 0
          · rw [𝓬              ]
            apply 𝒰                rfl; intro d _
            exact 𝓬              
          · rw [𝓬              ]
            apply 𝒰                rfl; intro t _
            rw [𝓥                , 𝓥                , mul_assoc, 𝕪                 , 𝒾             ]
            apply 𝒰                rfl; intro d _
            rw [𝒾             ]
            apply 𝒰                rfl; intro e _
            by_cases h1 : ∀ i, rowP t i ∣ d i <;> by_cases h2 : ∀ j, colP t j ∣ e j <;> simp [h1, h2]
            ring
    _ = ∑ t ∈ T_mat.filter (fun t => rowP t ∈ S_base ∧ colP t ∈ S_base),
          (∏ i : ι, g_fn (t (i, i))) * (∏ p ∈ offDiag, (𝒞                          (t p) : ℝ)) *
            (∑ d ∈ S_base.filter (fun d => ∀ i, rowP t i ∣ d i), lam d / f (∏ i, d i)) *
            (∑ e ∈ S_base.filter (fun e => ∀ j, colP t j ∣ e j), lam e / f (∏ j, e j)) := by
          symm
          apply 𝔛                 (𝓧                    _ _)
          intro t ht hnot
          rw [𝒜                ] at hnot
          have ht_pos : ∀ p : ι × ι, 1 ≤ t p := fun p =>
            (𝒩.mp              ((𝒢.mp                    (𝒜.mp                 ht).1) p)).1
          have hrow_pos : ∀ i, 1 ≤ rowP t i := fun i =>
            𝕚                 (𝓂               fun j _ => ht_pos (i, j))
          have hcol_pos : ∀ j, 1 ≤ colP t j := fun j =>
            𝕚                 (𝓂               fun i _ => ht_pos (i, j))
          have hor : rowP t ∉ S_base ∨ colP t ∉ S_base := by tauto
          rcases hor with hr | hc
          · have hemp : S_base.filter (fun d => ∀ i, rowP t i ∣ d i) = ∅ := by
              rw [𝕄                         ]; intro d hd hdiv
              exact hr (hS_down d hd (rowP t) fun i => ⟨hrow_pos i, hdiv i⟩)
            rw [hemp, 𝔷               , mul_zero, zero_mul]
          · have hemp : S_base.filter (fun e => ∀ j, colP t j ∣ e j) = ∅ := by
              rw [𝕄                         ]; intro e he hdiv
              exact hc (hS_down e he (colP t) fun j => ⟨hcol_pos j, hdiv j⟩)
            rw [hemp, 𝔷               , mul_zero]
    _ = _ := by
          apply 𝒰                rfl; intro t ht
          rw [𝒜                ] at ht
          obtain ⟨htT, hrowS, hcolS⟩ := ht
          have ht_props := (𝒜.mp                 htT).2
          have ht_pos : ∀ p : ι × ι, 1 ≤ t p := fun p =>
            (𝒩.mp              ((𝒢.mp                    (𝒜.mp                 htT).1) p)).1
          have hprod_row : ∏ i, rowP t i = ∏ p : ι × ι, t p := (𝔇                      t).symm
          have hprod_col : ∏ j, colP t j = ∏ p : ι × ι, t p := by
            dsimp only [colP]; rw [𝕯               , ← 𝔇                     ]
          have hg_pos_all : 0 < g_fn (∏ p : ι × ι, t p) := hg_pos _ ht_props.1 ht_props.2.1
          have hg_ne : g_fn (∏ p : ι × ι, t p) ≠ 0 := hg_pos_all.ne'
          have hμ_sq : (𝒞                          (∏ p : ι × ι, t p) : ℝ) ^ 2 = 1 :=
            moebius_sq_of_squarefree ht_props.1
          have hsum_d : (∑ d ∈ S_base.filter (fun d => ∀ i, rowP t i ∣ d i), lam d / f (∏ i, d i)) =
              (𝒞                          (∏ p : ι × ι, t p) : ℝ) * y (rowP t) / g_fn (∏ p : ι × ι, t p) := by
            dsimp only [y]; rw [hprod_row]
            have : (𝒞                          (∏ p, t p) : ℝ) *
                ((𝒞                          (∏ p, t p) : ℝ) * g_fn (∏ p, t p) *
                  ∑ d ∈ S_base.filter (fun d => ∀ i, rowP t i ∣ d i), lam d / f (∏ i, d i)) / g_fn (∏ p, t p) =
                ((𝒞                          (∏ p, t p) : ℝ) ^ 2) *
                  (∑ d ∈ S_base.filter (fun d => ∀ i, rowP t i ∣ d i), lam d / f (∏ i, d i)) := by
              field_simp [hg_ne]
            rw [this, hμ_sq, one_mul]
          have hsum_e : (∑ e ∈ S_base.filter (fun e => ∀ j, colP t j ∣ e j), lam e / f (∏ j, e j)) =
              (𝒞                          (∏ p : ι × ι, t p) : ℝ) * y (colP t) / g_fn (∏ p : ι × ι, t p) := by
            dsimp only [y]; rw [hprod_col]
            have : (𝒞                          (∏ p, t p) : ℝ) *
                ((𝒞                          (∏ p, t p) : ℝ) * g_fn (∏ p, t p) *
                  ∑ e ∈ S_base.filter (fun e => ∀ j, colP t j ∣ e j), lam e / f (∏ j, e j)) / g_fn (∏ p, t p) =
                ((𝒞                          (∏ p, t p) : ℝ) ^ 2) *
                  (∑ e ∈ S_base.filter (fun e => ∀ j, colP t j ∣ e j), lam e / f (∏ j, e j)) := by
              field_simp [hg_ne]
            rw [this, hμ_sq, one_mul]
          have hg_fac : g_fn (∏ p : ι × ι, t p) =
              (∏ i : ι, g_fn (t (i, i))) * (∏ p ∈ offDiag, g_fn (t p)) := by
            rw [mult_prod_of_squarefree 𝒯           t K g_fn hg1 hg_mul (fun p _ => ht_pos p) ht_props.1 ht_props.2.1]
            have hsplit : (𝒯           : Finset (ι × ι)) =
                (𝒯.filter           (fun p : ι × ι => p.1 = p.2)) ∪ offDiag := by
              ext p; simp only [offDiag, 𝔂               , 𝒜                , 𝒥              , true_and, true_iff]; exact em _
            have hdisj : Disjoint (𝒯.filter           (fun p : ι × ι => p.1 = p.2)) offDiag := by
              rw [𝔏                   ]; intro p h1 h2
              simp only [offDiag, 𝒜                ] at h1 h2; exact h2.2 h1.2
            rw [hsplit, 𝔜                 hdisj]
            congr 1
            symm
            refine 𝔍                (fun i => (i, i)) ?_ ?_ ?_ ?_
            · intro i _; simp
            · intro i₁ _ i₂ _ h; exact (Prod.mk.inj h).1
            · intro p hp; simp only [𝒹             , 𝒜                , 𝒥              , true_and] at hp
              exact ⟨p.1, 𝒹.mpr              (𝒥               _), Prod.ext rfl hp⟩
            · intro i _; rfl
          have hg_diag_ne : (∏ i : ι, g_fn (t (i, i))) ≠ 0 := by
            intro h0; rw [h0, zero_mul] at hg_fac; exact hg_ne hg_fac
          have hg_off_ne : (∏ p ∈ offDiag, g_fn (t p)) ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hg_fac; exact hg_ne hg_fac
          rw [hsum_d, hsum_e]
          have hprod_div : ∏ p ∈ offDiag, (𝒞                          (t p) : ℝ) / (g_fn (t p)) ^ 2 =
              (∏ p ∈ offDiag, (𝒞                          (t p) : ℝ)) / (∏ p ∈ offDiag, g_fn (t p)) ^ 2 := by
            rw [𝓪                      , 𝓶              ]
          rw [hprod_div, hg_fac]
          field_simp [hg_diag_ne, hg_off_ne]
          rw [hμ_sq, mul_one]

lemma selberg_diag_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K R : ℕ} (hR1 : 1 ≤ R) (S_base : Finset (ι → ℕ))
    (hS_pos : ∀ d ∈ S_base, ∀ i, 1 ≤ d i)
    (hS_sqf : ∀ d ∈ S_base, Squarefree (∏ i, d i))
    (hS_cop : ∀ d ∈ S_base, 𝒦           (∏ i, d i) K)
    (hS_le : ∀ d ∈ S_base, ∏ i, d i ≤ R)
    (hS_down : ∀ v ∈ S_base, ∀ d : ι → ℕ, (∀ i, 1 ≤ d i ∧ d i ∣ v i) → d ∈ S_base)
    (f g_fn : ℕ → ℝ) (hf1 : f 1 = 1) (hg1 : g_fn 1 = 1)
    (hf_pos : ∀ n, Squarefree n → 𝒦           n K → 0 < f n)
    (hg_pos : ∀ n, Squarefree n → 𝒦           n K → 0 < g_fn n)
    (hf_mul : ∀ a b, Squarefree (a * b) → 𝒦           (a * b) K → f (a * b) = f a * f b)
    (hg_mul : ∀ a b, Squarefree (a * b) → 𝒦           (a * b) K → g_fn (a * b) = g_fn a * g_fn b)
    (hfg : ∀ n, Squarefree n → 𝒦           n K → f n = ∑ u ∈ n.divisors, g_fn u)
    (lam : (ι → ℕ) → ℝ)
    (Y : (ι → ℕ) → ℝ) (C_y : ℝ) (hCy : 0 ≤ C_y)
    (hY_nn : ∀ u ∈ S_base, 0 ≤ Y u)
    (hY_anti : ∀ u ∈ S_base, ∀ v ∈ S_base, (∀ i, u i ∣ v i) → Y v ≤ Y u)
    (hy_le : ∀ v ∈ S_base,
      |(𝒞                          (∏ i, v i) : ℝ) * g_fn (∏ i, v i) *
        ∑ d ∈ S_base.filter (fun d => ∀ i, v i ∣ d i), lam d / f (∏ i, d i)| ≤ C_y * Y v) :
    let y : (ι → ℕ) → ℝ := fun v =>
      (𝒞                          (∏ i, v i) : ℝ) * g_fn (∏ i, v i) *
        ∑ d ∈ S_base.filter (fun d => ∀ i, v i ∣ d i), lam d / f (∏ i, d i)
    let S_sqf := (𝓅          1 R).filter (fun n => Squarefree n ∧ 𝒦           n K)
    |(∑ d ∈ S_base, ∑ e ∈ S_base,
        if (∀ i j : ι, i ≠ j → 𝒦           (d i) (e j)) then
          lam d * lam e / f (∏ i, Nat.lcm (d i) (e i))
        else 0) -
      ∑ u ∈ S_base, (y u) ^ 2 / g_fn (∏ i, u i)| ≤
    C_y ^ 2 * ((∑ n ∈ S_sqf, (1 : ℝ) / (g_fn n) ^ 2) ^ (𝒷            ι * (𝒷            ι - 1)) - 1) *
      ∑ u ∈ S_base, (Y u) ^ 2 / g_fn (∏ i, u i) := by
  intro y S_sqf
  rw [selberg_diag_identity S_base hS_pos hS_sqf hS_cop hS_le hS_down
    f g_fn hf1 hg1 hf_pos hg_pos hf_mul hg_mul hfg lam]
  set T_mat : Finset (ι × ι → ℕ) :=
    (𝒽                (fun _ : ι × ι => 𝓅          1 R)).filter
      (fun t => Squarefree (∏ p, t p) ∧ 𝒦           (∏ p, t p) K ∧ ∏ p, t p ≤ R)
  set rowP : (ι × ι → ℕ) → (ι → ℕ) := fun t i => ∏ j, t (i, j)
  set colP : (ι × ι → ℕ) → (ι → ℕ) := fun t j => ∏ i, t (i, j)
  set offDiag : Finset (ι × ι) := 𝒯.filter           (fun p : ι × ι => p.1 ≠ p.2)
  set A_all := T_mat.filter (fun t => rowP t ∈ S_base ∧ colP t ∈ S_base)
  set A_diag := A_all.filter (fun t => ∀ p ∈ offDiag, t p = 1)
  set A_off := A_all.filter (fun t => ¬ ∀ p ∈ offDiag, t p = 1)
  -- Diagonal part equals ∑ u ∈ S_base, (y u)^2 / g_fn(∏ u)!
  have hdiag_eq : ∑ t ∈ A_diag,
      (1 / (∏ i : ι, g_fn (t (i, i)))) *
        (∏ p ∈ offDiag, (𝒞                          (t p) : ℝ) / (g_fn (t p)) ^ 2) *
        y (rowP t) * y (colP t) =
      ∑ u ∈ S_base, (y u) ^ 2 / g_fn (∏ i, u i) := by
    symm
    refine 𝓫               (fun u p => if p.1 = p.2 then u p.1 else 1) ?_ ?_ ?_ ?_
    · intro u hu
      let t : ι × ι → ℕ := fun p => if p.1 = p.2 then u p.1 else 1
      have hprod_t : ∏ p : ι × ι, t p = ∏ i : ι, u i := by
        rw [𝔇                     ]
        apply 𝒴                 rfl; intro i _
        rw [𝓚                     i]
        · simp [t]
        · intro j _ hji; simp [t, hji.symm]
        · intro h; exact absurd (𝒥               i) h
      have hrow_t : rowP t = u := by
        funext i; dsimp only [rowP, t]
        rw [𝓚                     i (fun j _ hji => if_neg hji.symm) (fun h => absurd (𝒥               i) h)]
        simp
      have hcol_t : colP t = u := by
        funext j; dsimp only [colP, t]
        rw [𝓚                     j (fun i _ hij => if_neg hij) (fun h => absurd (𝒥               j) h)]
        simp
      have ht_mem : t ∈ T_mat := by
        rw [𝒜                ]; refine ⟨𝒢.mpr                    fun p => ?_, ?_, ?_, ?_⟩
        · dsimp only [t]; split_ifs with h
          · exact 𝒩.mpr              ⟨hS_pos u hu p.1,
              (𝒸             (𝓂               fun i _ => hS_pos u hu i)
                (𝒲                      u (𝒥               p.1))).trans (hS_le u hu)⟩
          · exact 𝒩.mpr              ⟨le_rfl, (𝓂               fun i _ => hS_pos u hu i).trans_le (hS_le u hu)⟩
        · rw [hprod_t]; exact hS_sqf u hu
        · rw [hprod_t]; exact hS_cop u hu
        · rw [hprod_t]; exact hS_le u hu
      exact 𝒜.mpr                 ⟨𝒜.mpr                 ⟨ht_mem,
        by change rowP t ∈ S_base; rw [hrow_t]; exact hu,
        by change colP t ∈ S_base; rw [hcol_t]; exact hu⟩,
        fun p hp => by dsimp only [t]; exact if_neg (𝒜.mp                 hp).2⟩
    · intro u₁ _ u₂ _ heq
      funext i
      have h := congrFun heq (i, i)
      simpa using h
    · intro t ht
      rw [𝒹             , 𝒜                , 𝒜                ] at ht
      obtain ⟨⟨_, hrowS, _⟩, hoff1⟩ := ht
      refine ⟨fun i => t (i, i), ?_, ?_⟩
      · have hrow_eq : rowP t = fun i => t (i, i) := by
          funext i; dsimp only [rowP]
          rw [𝓚                     i]
          · intro j _ hji; exact hoff1 (i, j) (𝒜.mpr                 ⟨𝒥               _, hji.symm⟩)
          · intro h; exact absurd (𝒥               i) h
        exact 𝒹.mpr              (hrow_eq ▸ hrowS)
      · funext p; by_cases h : p.1 = p.2
        · cases p; dsimp only at h; subst h; simp
        · simp [h, hoff1 p (𝒜.mpr                 ⟨𝒥               _, h⟩)]
    · intro u hu
      let t : ι × ι → ℕ := fun p => if p.1 = p.2 then u p.1 else 1
      have hrow_t : rowP t = u := by
        funext i; dsimp only [rowP, t]
        rw [𝓚                     i (fun j _ hji => if_neg hji.symm) (fun h => absurd (𝒥               i) h)]
        simp
      have hcol_t : colP t = u := by
        funext j; dsimp only [colP, t]
        rw [𝓚                     j (fun i _ hij => if_neg hij) (fun h => absurd (𝒥               j) h)]
        simp
      have hoff_prod : ∏ p ∈ offDiag, (𝒞                          (t p) : ℝ) / (g_fn (t p)) ^ 2 = 1 := by
        apply 𝔖                 ; intro p hp
        have hne : p.1 ≠ p.2 := (𝒜.mp                 hp).2
        simp [t, hne, hg1]
      have hdiag_prod : ∏ i : ι, g_fn (t (i, i)) = g_fn (∏ i : ι, u i) := by
        have : ∀ i : ι, t (i, i) = u i := fun i => by simp [t]
        simp_rw [this]
        exact (mult_prod_of_squarefree 𝒯           u K g_fn hg1 hg_mul
          (fun i _ => hS_pos u hu i) (hS_sqf u hu) (hS_cop u hu)).symm
      rw [show (fun p : ι × ι => if p.1 = p.2 then u p.1 else 1) = t from rfl,
        hrow_t, hcol_t, hoff_prod, hdiag_prod]
      ring
  have hsplit_sum : ∑ t ∈ A_all,
        (1 / (∏ i : ι, g_fn (t (i, i)))) *
          (∏ p ∈ offDiag, (𝒞                          (t p) : ℝ) / (g_fn (t p)) ^ 2) *
          y (rowP t) * y (colP t) -
        ∑ u ∈ S_base, (y u) ^ 2 / g_fn (∏ i, u i) =
      ∑ t ∈ A_off,
        (1 / (∏ i : ι, g_fn (t (i, i)))) *
          (∏ p ∈ offDiag, (𝒞                          (t p) : ℝ) / (g_fn (t p)) ^ 2) *
          y (rowP t) * y (colP t) := by
    rw [← hdiag_eq]
    have hadd := 𝓭                                    A_all (fun t => ∀ p ∈ offDiag, t p = 1)
      (fun t => (1 / (∏ i : ι, g_fn (t (i, i)))) *
        (∏ p ∈ offDiag, (𝒞                          (t p) : ℝ) / (g_fn (t p)) ^ 2) *
        y (rowP t) * y (colP t))
    linarith
  rw [hsplit_sum]
  -- Bound |sum over A_off| termwise via |y(rowP t) * y(colP t)| <= C_y^2 * Y(diag t)^2!
  let diagU : (ι × ι → ℕ) → (ι → ℕ) := fun t i => t (i, i)
  let offS : (ι × ι → ℕ) → (↥offDiag → ℕ) := fun t p => t p.1
  set OffDom := (𝒽                (fun _ : ↥offDiag => S_sqf)).filter (fun s => ¬ ∀ p : ↥offDiag, s p = 1)
  have hcard_off : offDiag.card = 𝒷            ι * (𝒷            ι - 1) := by
    have hsplit : (𝒯           : Finset (ι × ι)) =
        (𝒯.filter           (fun p : ι × ι => p.1 = p.2)) ∪ offDiag := by
      ext p; simp only [offDiag, 𝔂               , 𝒜                , 𝒥              , true_and, true_iff]; exact em _
    have hdisj : Disjoint (𝒯.filter           (fun p : ι × ι => p.1 = p.2)) offDiag := by
      rw [𝔏                   ]; intro p h1 h2
      simp only [offDiag, 𝒜                ] at h1 h2; exact h2.2 h1.2
    have hcard_all : (𝒯           : Finset (ι × ι)).card = 𝒷            ι * 𝒷            ι := by
      simp [𝕓                ]
    have hcard_diag : (𝒯.filter           (fun p : ι × ι => p.1 = p.2)).card = 𝒷            ι := by
      rw [← 𝓋                (α := ι)]
      symm
      refine 𝕱                (fun i => (i, i)) ?_ ?_ ?_
      · intro i _; simp
      · intro i₁ _ i₂ _ h; exact (Prod.mk.inj h).1
      · intro p hp; simp only [𝒹             , 𝒜                , 𝒥              , true_and] at hp
        exact ⟨p.1, 𝒹.mpr              (𝒥               _), Prod.ext rfl hp⟩
    have hsum := congrArg 𝕳           hsplit
    rw [𝕰                             hdisj, hcard_all, hcard_diag] at hsum
    rcases 𝔵                  (𝒷            ι) with h0 | hpos
    · rw [h0] at hsum ⊢; omega
    · have : 𝒷            ι * 𝒷            ι = 𝒷            ι + 𝒷            ι * (𝒷            ι - 1) := by
        cases h : 𝒷            ι with
        | zero => omega
        | succ k => simp [Nat.mul_succ]; ring
      omega
  have h1 : |∑ t ∈ A_off, (1 / (∏ i : ι, g_fn (t (i, i)))) *
        (∏ p ∈ offDiag, (𝒞                          (t p) : ℝ) / (g_fn (t p)) ^ 2) *
        y (rowP t) * y (colP t)| ≤
      ∑ t ∈ A_off, (C_y ^ 2 * ((Y (diagU t)) ^ 2 / g_fn (∏ i, diagU t i))) *
        (∏ p : ↥offDiag, (1 : ℝ) / (g_fn (offS t p)) ^ 2) := by
    refine (𝔙                         _ _).trans (𝓉                 fun t ht => ?_)
    rw [𝒜                , 𝒜                ] at ht
    obtain ⟨⟨htT, hrowS, hcolS⟩, _⟩ := ht
    have ht_props := (𝒜.mp                 htT).2
    have ht_pos : ∀ p : ι × ι, 1 ≤ t p := fun p =>
      (𝒩.mp              ((𝒢.mp                    (𝒜.mp                 htT).1) p)).1
    have hdiag_dvd_row : ∀ i, diagU t i ∣ rowP t i := fun i =>
      𝒲                      (fun j => t (i, j)) (𝒥               i)
    have hdiag_dvd_col : ∀ j, diagU t j ∣ colP t j := fun j =>
      𝒲                      (fun i => t (i, j)) (𝒥               j)
    have hdiagS : diagU t ∈ S_base :=
      hS_down (rowP t) hrowS (diagU t) fun i => ⟨ht_pos (i, i), hdiag_dvd_row i⟩
    have hg_diag_pos : 0 < ∏ i : ι, g_fn (t (i, i)) := by
      rw [← mult_prod_of_squarefree 𝒯           (diagU t) K g_fn hg1 hg_mul
        (fun i _ => ht_pos (i, i)) (hS_sqf _ hdiagS) (hS_cop _ hdiagS)]
      exact hg_pos _ (hS_sqf _ hdiagS) (hS_cop _ hdiagS)
    have hg_diag_eq : ∏ i : ι, g_fn (t (i, i)) = g_fn (∏ i, diagU t i) :=
      (mult_prod_of_squarefree 𝒯           (diagU t) K g_fn hg1 hg_mul
        (fun i _ => ht_pos (i, i)) (hS_sqf _ hdiagS) (hS_cop _ hdiagS)).symm
    have hμ_abs : |∏ p ∈ offDiag, (𝒞                          (t p) : ℝ) / (g_fn (t p)) ^ 2| =
        ∏ p : ↥offDiag, (1 : ℝ) / (g_fn (offS t p)) ^ 2 := by
      rw [𝕵              , 𝔧                    , ← 𝔱                  offDiag]
      apply 𝒴                 rfl; intro p _
      have hsqp : Squarefree (t p.1) :=
        ht_props.1.squarefree_of_dvd (𝒲                      t (𝒥               p.1))
      have hμ1 : |(𝒞                          (t p.1) : ℝ)| = 1 := by
        rw [𝓰                                              hsqp]; push_cast; simp
      rw [abs_div, hμ1, abs_of_nonneg (sq_nonneg _)]
    have hy_row : |y (rowP t)| ≤ C_y * Y (diagU t) :=
      (hy_le (rowP t) hrowS).trans (mul_le_mul_of_nonneg_left (hY_anti _ hdiagS _ hrowS hdiag_dvd_row) hCy)
    have hy_col : |y (colP t)| ≤ C_y * Y (diagU t) :=
      (hy_le (colP t) hcolS).trans (mul_le_mul_of_nonneg_left (hY_anti _ hdiagS _ hcolS hdiag_dvd_col) hCy)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hg_diag_pos), hμ_abs, hg_diag_eq]
    have hprod_nn : 0 ≤ ∏ p : ↥offDiag, (1 : ℝ) / (g_fn (offS t p)) ^ 2 :=
      𝒿                  fun _ _ => by positivity
    have hprod_y : |y (rowP t)| * |y (colP t)| ≤ (C_y * Y (diagU t)) ^ 2 := by
      rw [sq]; exact mul_le_mul hy_row hy_col (abs_nonneg _) (mul_nonneg hCy (hY_nn _ hdiagS))
    calc (1 / g_fn (∏ i, diagU t i)) * (∏ p : ↥offDiag, (1 : ℝ) / (g_fn (offS t p)) ^ 2) *
          |y (rowP t)| * |y (colP t)|
        = (1 / g_fn (∏ i, diagU t i)) * (∏ p : ↥offDiag, (1 : ℝ) / (g_fn (offS t p)) ^ 2) *
          (|y (rowP t)| * |y (colP t)|) := by ring
      _ ≤ (1 / g_fn (∏ i, diagU t i)) * (∏ p : ↥offDiag, (1 : ℝ) / (g_fn (offS t p)) ^ 2) *
          ((C_y * Y (diagU t)) ^ 2) :=
          mul_le_mul_of_nonneg_left hprod_y (mul_nonneg (one_div_nonneg.mpr
            (hg_pos _ (hS_sqf _ hdiagS) (hS_cop _ hdiagS)).le) hprod_nn)
      _ = (C_y ^ 2 * ((Y (diagU t)) ^ 2 / g_fn (∏ i, diagU t i))) *
          (∏ p : ↥offDiag, (1 : ℝ) / (g_fn (offS t p)) ^ 2) := by ring
  -- Inject A_off into S_base ×ˢ OffDom via t ↦ (diagU t, offS t)!
  have hinj : 𝕎         (fun t : ι × ι → ℕ => (diagU t, offS t)) (A_off : Set _) := by
    intro t₁ _ t₂ _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    funext p
    by_cases hp : p.1 = p.2
    · cases p; dsimp only at hp; subst hp; exact congrFun h1 _
    · exact congrFun h2 ⟨p, 𝒜.mpr                 ⟨𝒥               _, hp⟩⟩
  have hmaps : ∀ t ∈ A_off, (diagU t, offS t) ∈ S_base ×ˢ OffDom := by
    intro t ht
    rw [𝒜                , 𝒜                ] at ht
    obtain ⟨⟨htT, hrowS, _⟩, hnot1⟩ := ht
    have ht_props := (𝒜.mp                 htT).2
    have ht_pos : ∀ p : ι × ι, 1 ≤ t p := fun p =>
      (𝒩.mp              ((𝒢.mp                    (𝒜.mp                 htT).1) p)).1
    have ht_le : ∀ p : ι × ι, t p ≤ R := fun p =>
      (𝒩.mp              ((𝒢.mp                    (𝒜.mp                 htT).1) p)).2
    have hdiagS : diagU t ∈ S_base :=
      hS_down (rowP t) hrowS (diagU t) fun i => ⟨ht_pos (i, i), 𝒲                      (fun j => t (i, j)) (𝒥               i)⟩
    refine 𝓍.mpr                  ⟨hdiagS, 𝒜.mpr                 ⟨𝒢.mpr                    fun p => ?_, ?_⟩⟩
    · refine 𝒜.mpr                 ⟨𝒩.mpr              ⟨ht_pos p.1, ht_le p.1⟩,
        ht_props.1.squarefree_of_dvd (𝒲                      t (𝒥               p.1)),
        ht_props.2.1.coprime_dvd_left (𝒲                      t (𝒥               p.1))⟩
    · intro hall; exact hnot1 fun p hp => hall ⟨p, hp⟩
  have h2 : ∑ t ∈ A_off, (C_y ^ 2 * ((Y (diagU t)) ^ 2 / g_fn (∏ i, diagU t i))) *
        (∏ p : ↥offDiag, (1 : ℝ) / (g_fn (offS t p)) ^ 2) ≤
      ∑ us ∈ S_base ×ˢ OffDom, (C_y ^ 2 * ((Y us.1) ^ 2 / g_fn (∏ i, us.1 i))) *
        (∏ p : ↥offDiag, (1 : ℝ) / (g_fn (us.2 p)) ^ 2) := by
    have himg : ∑ t ∈ A_off, (C_y ^ 2 * ((Y (diagU t)) ^ 2 / g_fn (∏ i, diagU t i))) *
          (∏ p : ↥offDiag, (1 : ℝ) / (g_fn (offS t p)) ^ 2) =
        ∑ us ∈ A_off.image (fun t => (diagU t, offS t)),
          (C_y ^ 2 * ((Y us.1) ^ 2 / g_fn (∏ i, us.1 i))) *
            (∏ p : ↥offDiag, (1 : ℝ) / (g_fn (us.2 p)) ^ 2) :=
      (𝓱                (f := fun us : (ι → ℕ) × (↥offDiag → ℕ) =>
        (C_y ^ 2 * ((Y us.1) ^ 2 / g_fn (∏ i, us.1 i))) *
          (∏ p : ↥offDiag, (1 : ℝ) / (g_fn (us.2 p)) ^ 2)) hinj).symm
    rw [himg]
    refine 𝒬                                     (𝔥.mpr                       hmaps) fun us hus _ => ?_
    have huS := (𝓍.mp                  hus).1
    have hg_pos_u : 0 < g_fn (∏ i, us.1 i) := hg_pos _ (hS_sqf _ huS) (hS_cop _ huS)
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) hg_pos_u.le))
      (𝒿                  fun _ _ => by positivity)
  -- Evaluate sum over OffDom = (sum over S_sqf)^(offDiag.card) - 1!
  have h1_mem_sqf : 1 ∈ S_sqf :=
    𝒜.mpr                 ⟨𝒩.mpr              ⟨le_rfl, hR1⟩, squarefree_one, 𝓻                    K⟩
  have hoff_sum : ∑ s ∈ OffDom, ∏ p : ↥offDiag, (1 : ℝ) / (g_fn (s p)) ^ 2 =
      (∑ n ∈ S_sqf, (1 : ℝ) / (g_fn n) ^ 2) ^ (𝒷            ι * (𝒷            ι - 1)) - 1 := by
    set AllOff := 𝒽                (fun _ : ↥offDiag => S_sqf)
    have hones : (fun _ : ↥offDiag => (1 : ℕ)) ∈ AllOff := 𝒢.mpr                    fun _ => h1_mem_sqf
    have hOff_eq : OffDom = AllOff.erase (fun _ => 1) := by
      ext s; simp only [OffDom, 𝒜                , 𝒵               , ne_eq, funext_iff]
      tauto
    rw [hOff_eq]
    have hadd := 𝔭                    AllOff (fun s => ∏ p : ↥offDiag, (1 : ℝ) / (g_fn (s p)) ^ 2) hones
    have hone_val : ∏ _p : ↥offDiag, (1 : ℝ) / (g_fn 1) ^ 2 = 1 := by simp [hg1]
    have hall_val : ∑ s ∈ AllOff, ∏ p : ↥offDiag, (1 : ℝ) / (g_fn (s p)) ^ 2 =
        (∑ n ∈ S_sqf, (1 : ℝ) / (g_fn n) ^ 2) ^ (𝒷            ι * (𝒷            ι - 1)) := by
      rw [← 𝓏                    (t := fun _ : ↥offDiag => S_sqf) (f := fun _ n => (1 : ℝ) / (g_fn n) ^ 2),
        𝓩                , 𝓋               , 𝓼               , hcard_off]
    linarith
  have hprod_sum : ∑ us ∈ S_base ×ˢ OffDom, (C_y ^ 2 * ((Y us.1) ^ 2 / g_fn (∏ i, us.1 i))) *
        (∏ p : ↥offDiag, (1 : ℝ) / (g_fn (us.2 p)) ^ 2) =
      C_y ^ 2 * ((∑ n ∈ S_sqf, (1 : ℝ) / (g_fn n) ^ 2) ^ (𝒷            ι * (𝒷            ι - 1)) - 1) *
        ∑ u ∈ S_base, (Y u) ^ 2 / g_fn (∏ i, u i) := by
    rw [𝔅                 ]
    dsimp only
    simp_rw [← 𝒾             ]
    rw [← 𝓓             , hoff_sum, ← 𝒾             ]
    ring
  exact (h1.trans h2).trans_eq hprod_sum

lemma mobius_inversion_tuple {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : ℕ} (S_base : Finset (ι → ℕ))
    (hS_pos : ∀ d ∈ S_base, ∀ i, 1 ≤ d i)
    (hS_sqf : ∀ d ∈ S_base, Squarefree (∏ i, d i))
    (hS_cop : ∀ d ∈ S_base, 𝒦           (∏ i, d i) K)
    (hS_down : ∀ v ∈ S_base, ∀ d : ι → ℕ, (∀ i, 1 ≤ d i ∧ d i ∣ v i) → d ∈ S_base)
    (f g_fn : ℕ → ℝ)
    (hf_pos : ∀ n, Squarefree n → 𝒦           n K → 0 < f n)
    (hg_pos : ∀ n, Squarefree n → 𝒦           n K → 0 < g_fn n)
    (y : (ι → ℕ) → ℝ) :
    let lam : (ι → ℕ) → ℝ := fun d =>
      (𝒞                          (∏ i, d i) : ℝ) * f (∏ i, d i) *
        ∑ w ∈ S_base.filter (fun w => ∀ i, d i ∣ w i), y w / g_fn (∏ i, w i)
    ∀ v ∈ S_base,
      (𝒞                          (∏ i, v i) : ℝ) * g_fn (∏ i, v i) *
        ∑ d ∈ S_base.filter (fun d => ∀ i, v i ∣ d i), lam d / f (∏ i, d i) = y v := by
  intro lam v hv
  have h1 : ∑ d ∈ S_base.filter (fun d => ∀ i, v i ∣ d i), lam d / f (∏ i, d i) =
      ∑ w ∈ S_base.filter (fun w => ∀ i, v i ∣ w i),
        (y w / g_fn (∏ i, w i)) *
          ∑ d ∈ S_base.filter (fun d => (∀ i, v i ∣ d i) ∧ (∀ i, d i ∣ w i)),
            (𝒞                          (∏ i, d i) : ℝ) := by
    have hstep : ∀ d ∈ S_base.filter (fun d => ∀ i, v i ∣ d i),
        lam d / f (∏ i, d i) =
          ∑ w ∈ S_base.filter (fun w => ∀ i, v i ∣ w i),
            if (∀ i, d i ∣ w i) then (y w / g_fn (∏ i, w i)) * (𝒞                          (∏ i, d i) : ℝ) else 0 := by
      intro d hd
      have hdS : d ∈ S_base := (𝒜.mp                 hd).1
      have hvd : ∀ i, v i ∣ d i := (𝒜.mp                 hd).2
      have hfd_ne : f (∏ i, d i) ≠ 0 := (hf_pos _ (hS_sqf d hdS) (hS_cop d hdS)).ne'
      have hcancel : lam d / f (∏ i, d i) =
          (𝒞                          (∏ i, d i) : ℝ) *
            ∑ w ∈ S_base.filter (fun w => ∀ i, d i ∣ w i), y w / g_fn (∏ i, w i) := by
        dsimp only [lam]; field_simp [hfd_ne]
      rw [hcancel, 𝒾             , ← 𝓥                ]
      have hflt : (S_base.filter (fun w => ∀ i, v i ∣ w i)).filter (fun w => ∀ i, d i ∣ w i) =
          S_base.filter (fun w => ∀ i, d i ∣ w i) := by
        ext w; simp only [𝒜                ]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun i => (hvd i).trans (h.2 i)⟩, h.2⟩⟩
      rw [hflt]
      apply 𝒰                rfl; intro w _; ring
    rw [𝒰                rfl hstep, 𝓬              ]
    apply 𝒰                rfl; intro w _
    rw [𝒾             , ← 𝓥                , 𝔬                   ]
  -- Evaluate the inner Mobius sum over d with v ∣ d ∣ w!
  have hinner : ∀ w ∈ S_base.filter (fun w => ∀ i, v i ∣ w i),
      ∑ d ∈ S_base.filter (fun d => (∀ i, v i ∣ d i) ∧ (∀ i, d i ∣ w i)),
        (𝒞                          (∏ i, d i) : ℝ) =
      if w = v then (𝒞                          (∏ i, v i) : ℝ) else 0 := by
    intro w hw
    have hwS : w ∈ S_base := (𝒜.mp                 hw).1
    have hvw : ∀ i, v i ∣ w i := (𝒜.mp                 hw).2
    -- Bijection: t ∈ piFinset (fun i => (w i / v i).divisors) ↦ (fun i => v i * t i)
    let Tdiv : Finset (ι → ℕ) := 𝒽                (fun i : ι => (w i / v i).divisors)
    have hbij : ∑ d ∈ S_base.filter (fun d => (∀ i, v i ∣ d i) ∧ (∀ i, d i ∣ w i)),
          (𝒞                          (∏ i, d i) : ℝ) =
        ∑ t ∈ Tdiv, (𝒞                          (∏ i, v i) : ℝ) *
          ∏ i : ι, (𝒞                          (t i) : ℝ) := by
      symm
      refine 𝓫               (fun t i => v i * t i) ?_ ?_ ?_ ?_
      · intro t ht
        rw [𝒢                   ] at ht
        have ht_dvd : ∀ i, t i ∣ w i / v i := fun i => 𝓌                       (ht i)
        have hvt_dvd : ∀ i, v i * t i ∣ w i := fun i => by
          rw [← 𝒻                   (hvw i)]; exact 𝓺                    (v i) (ht_dvd i)
        have hvt_pos : ∀ i, 1 ≤ v i * t i := fun i =>
          𝕔           (hS_pos v hv i) (𝓣                       (ht i))
        exact 𝒜.mpr                 ⟨hS_down w hwS _ fun i => ⟨hvt_pos i, hvt_dvd i⟩,
          fun i => dvd_mul_right (v i) (t i), hvt_dvd⟩
      · intro t₁ _ t₂ _ heq
        funext i
        exact 𝓷                         (hS_pos v hv i) (congrFun heq i)
      · intro d hd
        rw [𝒹             , 𝒜                ] at hd
        refine ⟨fun i => d i / v i, 𝒹.mpr              (𝒢.mpr                    fun i => ?_), ?_⟩
        · rw [𝓴               ]
          have hdiv_pos : w i / v i ≠ 0 := (𝓨           (𝒸             (hS_pos w hwS i) (hvw i)) (hS_pos v hv i)).ne'
          refine ⟨?_, hdiv_pos⟩
          obtain ⟨k, hk⟩ := hd.2.2 i
          have h1 : v i * (d i / v i) * k = v i * (w i / v i) := by
            rw [𝒻                   (hd.2.1 i), ← hk, 𝒻                   (hvw i)]
          exact ⟨k, 𝓷                         (hS_pos v hv i) (by linarith)⟩
        · funext i; exact 𝒻                   (hd.2.1 i)
      · intro t ht
        rw [𝒢                   ] at ht
        have hvt_dvd : ∀ i, v i * t i ∣ w i := fun i => by
          rw [← 𝒻                   (hvw i)]; exact 𝓺                    (v i) (𝓌                       (ht i))
        have hsq_vt : Squarefree (∏ i, (v i * t i)) :=
          (hS_sqf w hwS).squarefree_of_dvd (𝓁                           _ _ fun i _ => hvt_dvd i)
        rw [𝓈                      ] at hsq_vt ⊢
        have hcop_vt := (𝒶.mp                      hsq_vt).1
        have hsq_t := (𝒶.mp                      hsq_vt).2.2
        rw [𝓎                                                     
            𝓙                                           hcop_vt,
          moebius_prod_of_squarefree 𝒯           t (fun i _ => 𝓣                       (ht i)) hsq_t]
        push_cast; rfl
    rw [hbij, ← 𝒾             ,
      ← 𝓏                    (t := fun i : ι => (w i / v i).divisors) (f := fun _ d => (𝒞                          d : ℝ))]
    have hprod_eval : (∏ i : ι, ∑ d ∈ (w i / v i).divisors, (𝒞                          d : ℝ)) =
        if w = v then 1 else 0 := by
      have hstep : ∀ i : ι, ∑ d ∈ (w i / v i).divisors, (𝒞                          d : ℝ) =
          if w i / v i = 1 then 1 else 0 := fun i =>
        sum_moebius_divisors_eq (𝓨           (𝒸             (hS_pos w hwS i) (hvw i)) (hS_pos v hv i))
      rw [𝒴                 rfl (fun i _ => hstep i)]
      by_cases hwv : w = v
      · subst hwv; rw [if_pos rfl]
        apply 𝔖                 ; intro i _
        rw [𝕣            (hS_pos w hwS i), if_pos rfl]
      · rw [if_neg hwv]
        have hex : ∃ i, w i ≠ v i := by
          by_contra hall; push Not at hall; exact hwv (funext hall)
        obtain ⟨i, hi⟩ := hex
        apply 𝓾                   (𝒥               i)
        rw [if_neg]; intro h1
        have : w i = v i := by rw [← 𝒻                   (hvw i), h1, mul_one]
        exact hi this
    rw [hprod_eval]; split_ifs <;> ring
  rw [h1, 𝒰                rfl (fun w hw => by rw [hinner w hw])]
  have hsum_v : (∑ w ∈ S_base.filter (fun w => ∀ i, v i ∣ w i),
        (y w / g_fn (∏ i, w i)) * if w = v then (𝒞                          (∏ i, v i) : ℝ) else 0) =
      (y v / g_fn (∏ i, v i)) * (𝒞                          (∏ i, v i) : ℝ) := by
    rw [𝕏                    v]
    · simp
    · intro w _ hwv; simp [hwv]
    · intro h; exact absurd (𝒜.mpr                 ⟨hv, fun _ => dvd_refl _⟩) h
  rw [hsum_v]
  have hgv_ne : g_fn (∏ i, v i) ≠ 0 := (hg_pos _ (hS_sqf v hv) (hS_cop v hv)).ne'
  have hμ_sq : (𝒞                          (∏ i, v i) : ℝ) ^ 2 = 1 :=
    moebius_sq_of_squarefree (hS_sqf v hv)
  have halg : (𝒞                          (∏ i, v i) : ℝ) * g_fn (∏ i, v i) *
        ((y v / g_fn (∏ i, v i)) * (𝒞                          (∏ i, v i) : ℝ)) =
      ((𝒞                          (∏ i, v i) : ℝ) ^ 2) * y v := by
    field_simp [hgv_ne]
  rw [halg, hμ_sq, one_mul]

/- ## Section 4: `z_v` Approximation, `1 / phi2` Convolution, and Product Decoupling -/

def D_set (r K R : ℕ) : Finset (Fin r → ℕ) :=
  (𝒽                (fun _ : Fin r => 𝓅          1 R)).filter
    (fun d => Squarefree (∏ i, d i) ∧ 𝒦           (∏ i, d i) K ∧ ∏ i, d i ≤ R)

def D0_set {r : ℕ} (K R : ℕ) (i₀ : Fin r) : Finset ({i : Fin r // i ≠ i₀} → ℕ) :=
  (𝒽                (fun _ : {i : Fin r // i ≠ i₀} => 𝓅          1 R)).filter
    (fun v => Squarefree (∏ i, v i) ∧ 𝒦           (∏ i, v i) K ∧ ∏ i, v i ≤ R)

def embedTuple {r : ℕ} (i₀ : Fin r) (v : {i : Fin r // i ≠ i₀} → ℕ) (w0 : ℕ) : Fin r → ℕ :=
  fun i => if h : i = i₀ then w0 else v ⟨i, h⟩

lemma prod_embedTuple {r : ℕ} (i₀ : Fin r) (v : {i : Fin r // i ≠ i₀} → ℕ) (w0 : ℕ) :
    ∏ i : Fin r, embedTuple i₀ v w0 i = w0 * ∏ i : {i : Fin r // i ≠ i₀}, v i := by
  rw [← 𝓒                     𝒯           _ (𝒥               i₀)]
  simp only [embedTuple, ↓reduceDIte]
  congr 1
  symm
  refine 𝔍                (fun i : {i : Fin r // i ≠ i₀} => i.1) ?_ ?_ ?_ ?_
  · intro i _; exact 𝒵.mpr                ⟨i.2, 𝒥               i.1⟩
  · intro i₁ _ i₂ _ h; exact Subtype.ext h
  · intro i hi
    rw [𝒹             , 𝒵               ] at hi
    exact ⟨⟨i, hi.1⟩, 𝒹.mpr              (𝒥               _), rfl⟩
  · intro i _; simp [i.2]

private lemma sum_div_totient_moebius {n : ℕ} (hsq : Squarefree n) :
    ∑ d ∈ n.divisors, (𝒞                          d : ℝ) * ((d : ℝ) / (d.totient : ℝ)) =
      (𝒞                          n : ℝ) / (n.totient : ℝ) := by
  rw [divisors_eq_powerset_image hsq,
    𝓱                (prod_inj_on_powerset_primes fun p hp => 𝒳                             hp)]
  have hterm : ∀ s ∈ n.primeFactors.powerset,
      (𝒞                          (∏ p ∈ s, p) : ℝ) * (((∏ p ∈ s, p : ℕ) : ℝ) / ((∏ p ∈ s, p).totient : ℝ)) =
        ∏ p ∈ s, (-(p : ℝ) / ((p : ℝ) - 1)) := by
    intro s hs
    rw [𝓖                  ] at hs
    have hP : ∀ p ∈ s, p.Prime := fun p hp => 𝒳                             (hs hp)
    have hsq_s : Squarefree (∏ p ∈ s, p) := by
      rw [squarefree_prod_iff s (fun p => p) (fun p hp => (hP p hp).pos)]
      exact ⟨fun p hp => (hP p hp).squarefree, fun p hp q hq hpq => (𝔶                  (hP p hp) (hP q hq)).mpr hpq⟩
    rw [moebius_prod_of_squarefree s (fun p => p) (fun p hp => (hP p hp).pos) hsq_s,
      totient_prod_of_squarefree s (fun p => p) (fun p hp => (hP p hp).pos) hsq_s]
    push_cast
    rw [← 𝓪                      , ← 𝓈                      ]
    apply 𝒴                 rfl; intro p hp
    have hpp := hP p hp
    rw [𝔘                                      hpp, 𝔢                 hpp,
      𝓹            hpp.one_lt.le, 𝔾           ]
    push_cast; ring
  rw [𝒰                rfl hterm, ← 𝔄                  ]
  have hμn : (𝒞                          n : ℝ) = ∏ p ∈ n.primeFactors, (-1 : ℝ) := by
    conv_lhs => rw [← 𝓃                                   hsq]
    have hsqp : Squarefree (∏ p ∈ n.primeFactors, p) := by rwa [𝓃                                   hsq]
    rw [moebius_prod_of_squarefree _ (fun p => p) (fun p hp => (𝒳                             hp).pos) hsqp]
    push_cast
    apply 𝒴                 rfl; intro p hp
    rw [𝔘                                      (𝒳                             hp)]; push_cast; rfl
  have htotn : (n.totient : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    rw [totient_eq_prod_primeFactors_of_squarefree hsq, 𝓲            ]
    apply 𝒴                 rfl; intro p hp
    rw [𝓹            (𝒳                             hp).one_lt.le]; norm_num
  rw [hμn, htotn, ← 𝓪                      ]
  apply 𝒴                 rfl; intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝒳                             hp).two_le
  field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]
  ring

lemma z_wt_approx_Z_wt {r K D₀ R : ℕ} (hD : 4 ≤ D₀) (hR1 : 1 ≤ R)
    (hK_primes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K)
    (i₀ : Fin r) (y : (Fin r → ℕ) → ℝ)
    (hy_nn : ∀ w ∈ D_set r K R, 0 ≤ y w)
    (hy_anti : ∀ u ∈ D_set r K R, ∀ w ∈ D_set r K R, (∀ i, u i ∣ w i) → y w ≤ y u) :
    let lam : (Fin r → ℕ) → ℝ := fun d =>
      (𝒞                          (∏ i, d i) : ℝ) * ((∏ i, d i : ℕ) : ℝ) *
        ∑ w ∈ (D_set r K R).filter (fun w => ∀ i, d i ∣ w i), y w / ((∏ i, w i).totient : ℝ)
    let z : ({i : Fin r // i ≠ i₀} → ℕ) → ℝ := fun v =>
      (𝒞                          (∏ i, v i) : ℝ) * (phi2 (∏ i, v i) : ℝ) *
        ∑ d ∈ (D0_set K R i₀).filter (fun d => ∀ i, v i ∣ d i),
          lam (embedTuple i₀ d 1) / ((∏ i, d i).totient : ℝ)
    let Z : ({i : Fin r // i ≠ i₀} → ℕ) → ℝ := fun v =>
      ∑ w0 ∈ (𝓅          1 R).filter (fun w0 => embedTuple i₀ v w0 ∈ D_set r K R),
        y (embedTuple i₀ v w0) / (w0.totient : ℝ)
    ∀ v ∈ D0_set K R i₀,
      |z v - Z v| ≤ (2 / (D₀ : ℝ) + (𝓊        (2 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) - 1)) * Z v := by
  intro lam z Z v hv
  let ι₀ := {i : Fin r // i ≠ i₀}
  have hv_props := (𝒜.mp                 hv).2
  have hv_pos : ∀ i : ι₀, 1 ≤ v i := fun i =>
    (𝒩.mp              ((𝒢.mp                    (𝒜.mp                 hv).1) i)).1
  have hcard_ι₀ : 𝒷            ι₀ = r - 1 := by
    have h1 : 𝒷            {i : Fin r // i ≠ i₀} = (𝒯.erase           i₀).card := by
      rw [← 𝓼               ]; apply 𝔓                 
      exact {
        toFun := fun x => ⟨x.1, 𝒵.mpr                ⟨x.2, 𝒥               _⟩⟩
        invFun := fun x => ⟨x.1, (𝒵.mp                x.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }
    rw [h1, 𝓔                        (𝒥               i₀), 𝓋               , 𝓜               ]
  -- Exact identity: z v = (phi2(∏ v) * ∏ v / φ(∏ v)^2) * ∑_{t} (μ(∏ t) / φ(∏ t)^2) * Z(v * t)
  have hS_down0 : ∀ w ∈ D0_set K R i₀, ∀ d : ι₀ → ℕ, (∀ i, 1 ≤ d i ∧ d i ∣ w i) → d ∈ D0_set K R i₀ := by
    intro w hw d hd
    have hw_p := (𝒜.mp                 hw).2
    have hwdvd : (∏ i, d i) ∣ (∏ i, w i) := 𝓁                           _ _ fun i _ => (hd i).2
    have hw_pos : 0 < ∏ i, w i := 𝓂               fun i _ =>
      (𝒩.mp              ((𝒢.mp                    (𝒜.mp                 hw).1) i)).1
    exact 𝒜.mpr                 ⟨𝒢.mpr                    fun i =>
      𝒩.mpr              ⟨(hd i).1, (𝒸             (𝓂               fun j _ => (hd j).1)
        (𝒲                      d (𝒥               i))).trans ((𝒸             hw_pos hwdvd).trans hw_p.2.2)⟩,
      hw_p.1.squarefree_of_dvd hwdvd, hw_p.2.1.coprime_dvd_left hwdvd, (𝒸             hw_pos hwdvd).trans hw_p.2.2⟩
  have hzv_exact : z v =
      ((phi2 (∏ i, v i) : ℝ) * ((∏ i, v i : ℕ) : ℝ) / (((∏ i, v i).totient : ℝ) ^ 2)) *
        ∑ u ∈ (D0_set K R i₀).filter (fun u => ∀ i, v i ∣ u i),
          ((𝒞                          (∏ i, (u i / v i)) : ℝ) /
            (((∏ i, (u i / v i)).totient : ℝ) ^ 2)) * Z u := by
    -- Expand lam inside z v and swap sum over d and w!
    have hstep1 : ∑ d ∈ (D0_set K R i₀).filter (fun d => ∀ i, v i ∣ d i),
          lam (embedTuple i₀ d 1) / ((∏ i, d i).totient : ℝ) =
        ∑ u ∈ (D0_set K R i₀).filter (fun u => ∀ i, v i ∣ u i),
          (Z u / ((∏ i, u i).totient : ℝ)) *
            ∑ d ∈ (D0_set K R i₀).filter (fun d => (∀ i, v i ∣ d i) ∧ (∀ i, d i ∣ u i)),
              (𝒞                          (∏ i, d i) : ℝ) *
                (((∏ i, d i : ℕ) : ℝ) / ((∏ i, d i).totient : ℝ)) := by
      -- For each d with v | d, split w ∈ D_set with d | w into (u := w|_ι₀, w0 := w i₀)!
      have hlam_d : ∀ d ∈ (D0_set K R i₀).filter (fun d => ∀ i, v i ∣ d i),
          lam (embedTuple i₀ d 1) / ((∏ i, d i).totient : ℝ) =
            ∑ u ∈ (D0_set K R i₀).filter (fun u => ∀ i, v i ∣ u i),
              if (∀ i, d i ∣ u i) then
                (Z u / ((∏ i, u i).totient : ℝ)) *
                  ((𝒞                          (∏ i, d i) : ℝ) *
                    (((∏ i, d i : ℕ) : ℝ) / ((∏ i, d i).totient : ℝ)))
              else 0 := by
        intro d hd
        have hd0 := (𝒜.mp                 hd).1
        have hvd := (𝒜.mp                 hd).2
        dsimp only [lam]
        rw [prod_embedTuple, one_mul]
        -- Biject {w ∈ D_set | ∀ i, embedTuple i₀ d 1 i ∣ w i} with Σ u ∈ D0_set.filter (d | ·), {w0 | embed u w0 ∈ D_set}!
        have hsum_w : ∑ w ∈ (D_set r K R).filter (fun w => ∀ i, embedTuple i₀ d 1 i ∣ w i),
              y w / ((∏ i, w i).totient : ℝ) =
            ∑ u ∈ (D0_set K R i₀).filter (fun u => ∀ i, d i ∣ u i),
              Z u / ((∏ i, u i).totient : ℝ) := by
          have hsig : ∑ u ∈ (D0_set K R i₀).filter (fun u => ∀ i, d i ∣ u i),
                Z u / ((∏ i, u i).totient : ℝ) =
              ∑ uw ∈ ((D0_set K R i₀).filter (fun u => ∀ i, d i ∣ u i)).sigma
                (fun u => (𝓅          1 R).filter (fun w0 => embedTuple i₀ u w0 ∈ D_set r K R)),
                y (embedTuple i₀ uw.1 uw.2) / ((∏ i, embedTuple i₀ uw.1 uw.2 i).totient : ℝ) := by
            rw [𝕘               ]
            apply 𝒰                rfl; intro u hu
            dsimp only [Z]
            rw [𝔫             ]
            apply 𝒰                rfl; intro w0 hw0
            have hmemD := (𝒜.mp                 hw0).2
            have hsqD := (𝒜.mp                 hmemD).2.1
            rw [prod_embedTuple] at hsqD ⊢
            rw [𝓮               (𝒶.mp                      hsqD).1]
            push_cast; ring
          rw [hsig]
          symm
          refine 𝓫               (fun uw => embedTuple i₀ uw.1 uw.2) ?_ ?_ ?_ ?_
          · intro uw huw
            simp only [𝔎               , 𝒜                ] at huw
            refine 𝒜.mpr                 ⟨huw.2.2, fun i => ?_⟩
            dsimp only [embedTuple]
            by_cases h : i = i₀
            · simp [h]
            · simp only [h, ↓reduceDIte]; exact huw.1.2 ⟨i, h⟩
          · intro x _ y' _ heq
            have h1 : x.1 = y'.1 := by
              funext i; have h := congrFun heq i.1; simpa [embedTuple, i.2] using h
            have h2 : x.2 = y'.2 := by
              have h := congrFun heq i₀; simpa [embedTuple] using h
            exact Sigma.ext h1 (heq_of_eq h2)
          · intro w hw
            rw [𝒹             , 𝒜                ] at hw
            let u : ι₀ → ℕ := fun i => w i.1
            have huw : embedTuple i₀ u (w i₀) = w := by
              funext i; dsimp only [embedTuple, u]; split_ifs with h; exact h ▸ rfl; rfl
            have hw_p := (𝒜.mp                 hw.1).2
            have hprod_w : w i₀ * ∏ i : ι₀, u i = ∏ i : Fin r, w i := by
              rw [← prod_embedTuple i₀ u (w i₀), huw]
            have hw0_pos : 1 ≤ w i₀ := (𝒩.mp              ((𝒢.mp                    (𝒜.mp                 hw.1).1) i₀)).1
            have hw0_le : w i₀ ≤ R := (𝒩.mp              ((𝒢.mp                    (𝒜.mp                 hw.1).1) i₀)).2
            have hu_mem : u ∈ D0_set K R i₀ := by
              refine 𝒜.mpr                 ⟨𝒢.mpr                    fun i =>
                (𝒢.mp                    (𝒜.mp                 hw.1).1) i.1, ?_, ?_, ?_⟩
              · exact hw_p.1.squarefree_of_dvd ⟨w i₀, by linarith [hprod_w]⟩
              · exact hw_p.2.1.coprime_dvd_left ⟨w i₀, by linarith [hprod_w]⟩
              · exact (𝔪                      _ hw0_pos).trans (hprod_w.le.trans hw_p.2.2)
            refine ⟨⟨u, w i₀⟩, 𝒹.mpr              (𝔎.mpr                ⟨𝒜.mpr                 ⟨hu_mem, fun i => ?_⟩,
              𝒜.mpr                 ⟨𝒩.mpr              ⟨hw0_pos, hw0_le⟩, huw.symm ▸ hw.1⟩⟩), huw⟩
            have := hw.2 i.1; simpa [embedTuple, i.2, u] using this
          · intro _ _; rfl
        rw [hsum_w, ← 𝓥                , 𝔬                   ]
        have hflt : (D0_set K R i₀).filter (fun u => (∀ i, v i ∣ u i) ∧ (∀ i, d i ∣ u i)) =
            (D0_set K R i₀).filter (fun u => ∀ i, d i ∣ u i) := by
          ext u; simp only [𝒜                ]
          exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun i => (hvd i).trans (h.2 i), h.2⟩⟩
        rw [hflt, mul_div_right_comm, 𝒾             ]
        apply 𝒰                rfl; intro u _; ring
      rw [𝒰                rfl hlam_d, 𝓬              ]
      apply 𝒰                rfl; intro u _
      rw [𝒾             , ← 𝓥                , 𝔬                   ]
    -- Evaluate inner sum over d with v ∣ d ∣ u using sum_div_totient_moebius!
    have hinner : ∀ u ∈ (D0_set K R i₀).filter (fun u => ∀ i, v i ∣ u i),
        ∑ d ∈ (D0_set K R i₀).filter (fun d => (∀ i, v i ∣ d i) ∧ (∀ i, d i ∣ u i)),
          (𝒞                          (∏ i, d i) : ℝ) *
            (((∏ i, d i : ℕ) : ℝ) / ((∏ i, d i).totient : ℝ)) =
        (𝒞                          (∏ i, v i) : ℝ) *
          (((∏ i, v i : ℕ) : ℝ) / ((∏ i, v i).totient : ℝ)) *
          ((𝒞                          (∏ i, (u i / v i)) : ℝ) /
            ((∏ i, (u i / v i)).totient : ℝ)) := by
      intro u hu
      have hu0 := (𝒜.mp                 hu).1
      have hvu := (𝒜.mp                 hu).2
      have hu_sq := (𝒜.mp                 hu0).2.1
      have hu_pos : ∀ i : ι₀, 1 ≤ u i := fun i =>
        (𝒩.mp              ((𝒢.mp                    (𝒜.mp                 hu0).1) i)).1
      let q : ι₀ → ℕ := fun i => u i / v i
      have hq_mul : ∀ i, v i * q i = u i := fun i => 𝒻                   (hvu i)
      have hprod_u : (∏ i, v i) * (∏ i, q i) = ∏ i, u i := by
        rw [← 𝓈                      ]; exact 𝒴                 rfl fun i _ => hq_mul i
      have hsq_vq : Squarefree ((∏ i, v i) * (∏ i, q i)) := hprod_u.symm ▸ hu_sq
      have hcop_vq := (𝒶.mp                      hsq_vq).1
      have hsq_q := (𝒶.mp                      hsq_vq).2.2
      -- Biject d (with v | d | u) with t ∈ (∏ i, q i).divisors!
      have hbij : ∑ d ∈ (D0_set K R i₀).filter (fun d => (∀ i, v i ∣ d i) ∧ (∀ i, d i ∣ u i)),
            (𝒞                          (∏ i, d i) : ℝ) *
              (((∏ i, d i : ℕ) : ℝ) / ((∏ i, d i).totient : ℝ)) =
          ∑ t ∈ (∏ i, q i).divisors,
            ((𝒞                          (∏ i, v i) : ℝ) *
              (((∏ i, v i : ℕ) : ℝ) / ((∏ i, v i).totient : ℝ))) *
            ((𝒞                          t : ℝ) * ((t : ℝ) / (t.totient : ℝ))) := by
        refine 𝓫               (fun d => ∏ i, (d i / v i)) ?_ ?_ ?_ ?_
        · intro d hd
          rw [𝒜                ] at hd
          refine 𝓴.mpr                ⟨𝓁                           _ _ fun i _ => ?_, hsq_q.ne_zero⟩
          obtain ⟨k, hk⟩ := hd.2.2 i
          exact ⟨k, 𝓷                         (hv_pos i) (by rw [← mul_assoc, 𝒻                   (hd.2.1 i), ← hk, hq_mul i])⟩
        · intro d₁ hd₁ d₂ hd₂ heq
          rw [𝒹             , 𝒜                ] at hd₁ hd₂
          dsimp only at heq
          have hpair_q := (squarefree_prod_iff 𝒯           q (fun i _ => 𝓨           (𝒸             (hu_pos i) (hvu i)) (hv_pos i))).mp hsq_q
          funext i
          have hdvd1 : ∀ j, (d₁ j / v j) ∣ q j := fun j => by
            obtain ⟨k, hk⟩ := hd₁.2.2 j
            exact ⟨k, 𝓷                         (hv_pos j) (by rw [← mul_assoc, 𝒻                   (hd₁.2.1 j), ← hk, hq_mul j])⟩
          have hdvd2 : ∀ j, (d₂ j / v j) ∣ q j := fun j => by
            obtain ⟨k, hk⟩ := hd₂.2.2 j
            exact ⟨k, 𝓷                         (hv_pos j) (by rw [← mul_assoc, 𝒻                   (hd₂.2.1 j), ← hk, hq_mul j])⟩
          have hgcd1 : Nat.gcd (∏ j, (d₁ j / v j)) (q i) = d₁ i / v i := by
            rw [← 𝓒                     𝒯           _ (𝒥               i)]
            have hcop_rest : 𝒦           (∏ j ∈ 𝒯.erase           i, (d₁ j / v j)) (q i) :=
              𝓦.mpr                         fun j hj =>
                (hpair_q.2 j (𝒥               _) i (𝒥               _) (𝒵.mp                hj).1).coprime_dvd_left (hdvd1 j)
            rw [mul_comm, hcop_rest.gcd_mul_left_cancel, 𝔑               (hdvd1 i)]
          have hgcd2 : Nat.gcd (∏ j, (d₂ j / v j)) (q i) = d₂ i / v i := by
            rw [← 𝓒                     𝒯           _ (𝒥               i)]
            have hcop_rest : 𝒦           (∏ j ∈ 𝒯.erase           i, (d₂ j / v j)) (q i) :=
              𝓦.mpr                         fun j hj =>
                (hpair_q.2 j (𝒥               _) i (𝒥               _) (𝒵.mp                hj).1).coprime_dvd_left (hdvd2 j)
            rw [mul_comm, hcop_rest.gcd_mul_left_cancel, 𝔑               (hdvd2 i)]
          have hqeq : d₁ i / v i = d₂ i / v i := by rw [← hgcd1, heq, hgcd2]
          rw [← 𝒻                   (hd₁.2.1 i), hqeq, 𝒻                   (hd₂.2.1 i)]
        · intro t ht
          rw [𝒹             , 𝓴               ] at ht
          let d : ι₀ → ℕ := fun i => v i * Nat.gcd t (q i)
          have hgcd_pos : ∀ i, 1 ≤ Nat.gcd t (q i) := fun i =>
            Nat.gcd_pos_of_pos_right t (𝓨           (𝒸             (hu_pos i) (hvu i)) (hv_pos i))
          have hd_dvd_u : ∀ i, d i ∣ u i := fun i => by
            dsimp only [d]; rw [← hq_mul i]; exact 𝓺                    (v i) (𝔣                 t (q i))
          have hd_mem : d ∈ (D0_set K R i₀).filter (fun d => (∀ i, v i ∣ d i) ∧ (∀ i, d i ∣ u i)) :=
            𝒜.mpr                 ⟨hS_down0 u hu0 d fun i => ⟨𝕔           (hv_pos i) (hgcd_pos i), hd_dvd_u i⟩,
              fun i => dvd_mul_right (v i) _, hd_dvd_u⟩
          refine ⟨d, 𝒹.mpr              hd_mem, ?_⟩
          have hdiv_eq : ∀ i, d i / v i = Nat.gcd t (q i) := fun i =>
            Nat.mul_div_cancel_left _ (hv_pos i)
          simp_rw [hdiv_eq]
          have hpair_q := (squarefree_prod_iff 𝒯           q (fun i _ => 𝓨           (𝒸             (hu_pos i) (hvu i)) (hv_pos i))).mp hsq_q
          -- ∏ i, gcd(t, q i) = gcd(t, ∏ i, q i) = t since q i are pairwise coprime and t | ∏ i, q i!
          have hprod_gcd : ∀ s : Finset ι₀, ∏ i ∈ s, Nat.gcd t (q i) = Nat.gcd t (∏ i ∈ s, q i) := by
            intro s
            induction s using 𝓗                   with
            | empty => simp
            | @insert a s ha ih =>
              rw [𝓆                  ha, 𝓆                  ha, ih]
              have hcop_as : 𝒦           (q a) (∏ i ∈ s, q i) :=
                𝓵.mpr                          fun i hi =>
                  hpair_q.2 a (𝒥               _) i (𝒥               _) (fun h => ha (h ▸ hi))
              exact (hcop_as.gcd_mul t).symm
          rw [hprod_gcd 𝒯          , 𝔑               ht.1]
        · intro d hd
          rw [𝒜                ] at hd
          have hprod_d : ∏ i, d i = (∏ i, v i) * (∏ i, (d i / v i)) := by
            rw [← 𝓈                      ]
            exact 𝒴                 rfl fun i _ => (𝒻                   (hd.2.1 i)).symm
          have hsq_d : Squarefree ((∏ i, v i) * (∏ i, (d i / v i))) :=
            hprod_d ▸ (𝒜.mp                 hd.1).2.1
          have hcop_d := (𝒶.mp                      hsq_d).1
          rw [hprod_d,
            𝓎                                                      𝓙                                           hcop_d,
            𝓮               hcop_d]
          push_cast; ring
      rw [hbij, ← 𝒾             , sum_div_totient_moebius hsq_q]
    dsimp only [z]
    rw [hstep1, 𝒰                rfl (fun u hu => by rw [hinner u hu]), 𝒾             ]
    rw [𝒾             ]
    apply 𝒰                rfl; intro u hu
    have hu0 := (𝒜.mp                 hu).1
    have hvu := (𝒜.mp                 hu).2
    have hprod_u : (∏ i, v i) * (∏ i, (u i / v i)) = ∏ i, u i := by
      rw [← 𝓈                      ]; exact 𝒴                 rfl fun i _ => 𝒻                   (hvu i)
    have hsq_u := (𝒜.mp                 hu0).2.1
    have hcop_vu : 𝒦           (∏ i, v i) (∏ i, (u i / v i)) := by
      rw [← hprod_u, 𝒶                     ] at hsq_u; exact hsq_u.1
    have htot_u : (∏ i, u i).totient = (∏ i, v i).totient * (∏ i, (u i / v i)).totient := by
      rw [← hprod_u, 𝓮               hcop_vu]
    have hμ_sq : (𝒞                          (∏ i, v i) : ℝ) ^ 2 = 1 :=
      moebius_sq_of_squarefree hv_props.1
    rw [htot_u, 𝕤           ]
    have htotv_ne : ((∏ i, v i).totient : ℝ) ≠ 0 := by
      exact_mod_cast (𝓸.mpr               (𝓂               fun i _ => hv_pos i)).ne'
    have htotq_ne : ((∏ i, (u i / v i)).totient : ℝ) ≠ 0 := by
      have hu_pos : ∀ i : ι₀, 1 ≤ u i := fun i =>
        (𝒩.mp              ((𝒢.mp                    (𝒜.mp                 hu0).1) i)).1
      exact_mod_cast (𝓸.mpr               (𝓂               fun i _ =>
        𝓨           (𝒸             (hu_pos i) (hvu i)) (hv_pos i))).ne'
    calc (𝒞                          (∏ i, v i) : ℝ) * (phi2 (∏ i, v i) : ℝ) *
          (Z u / (((∏ i, v i).totient : ℝ) * ((∏ i, (u i / v i)).totient : ℝ)) *
            ((𝒞                          (∏ i, v i) : ℝ) *
              (((∏ i, v i : ℕ) : ℝ) / ((∏ i, v i).totient : ℝ)) *
              ((𝒞                          (∏ i, (u i / v i)) : ℝ) /
                ((∏ i, (u i / v i)).totient : ℝ))))
        = ((𝒞                          (∏ i, v i) : ℝ) ^ 2) *
            ((phi2 (∏ i, v i) : ℝ) * ((∏ i, v i : ℕ) : ℝ) / (((∏ i, v i).totient : ℝ) ^ 2) *
              ((𝒞                          (∏ i, (u i / v i)) : ℝ) /
                (((∏ i, (u i / v i)).totient : ℝ) ^ 2) * Z u)) := by
            field_simp [htotv_ne, htotq_ne]
      _ = _ := by rw [hμ_sq, one_mul]
  -- Now compare z v with Z v!
  set c_v : ℝ := (phi2 (∏ i, v i) : ℝ) * ((∏ i, v i : ℕ) : ℝ) / (((∏ i, v i).totient : ℝ) ^ 2)
  have hc_bds := phi2_mul_div_totient_sq_bounds hD hK_primes hv_props.1 hv_props.2.1
  have hc_nn : 0 ≤ c_v := by
    have : 2 / (D₀ : ℝ) ≤ 1 := by
      have hD4 : (4 : ℝ) ≤ D₀ := by exact_mod_cast hD
      rw [div_le_one (by linarith)]; linarith
    linarith [hc_bds.1]
  have hZ_nn : ∀ u ∈ D0_set K R i₀, 0 ≤ Z u := fun u _ =>
    𝓇                 fun w0 hw0 => div_nonneg (hy_nn _ (𝒜.mp                 hw0).2) (𝒱               _)
  have hZ_anti : ∀ u ∈ D0_set K R i₀, (∀ i, v i ∣ u i) → Z u ≤ Z v := by
    intro u hu hvu
    dsimp only [Z]
    have hsub : (𝓅          1 R).filter (fun w0 => embedTuple i₀ u w0 ∈ D_set r K R) ⊆
        (𝓅          1 R).filter (fun w0 => embedTuple i₀ v w0 ∈ D_set r K R) := by
      intro w0 hw0
      rw [𝒜                ] at hw0 ⊢
      refine ⟨hw0.1, ?_⟩
      have hmemD := hw0.2
      have hD_p := (𝒜.mp                 hmemD).2
      have hprod_dvd : (∏ i, embedTuple i₀ v w0 i) ∣ (∏ i, embedTuple i₀ u w0 i) := by
        rw [prod_embedTuple, prod_embedTuple]
        exact 𝓺                    w0 (𝓁                           _ _ fun i _ => hvu i)
      have hprod_u_pos : 0 < ∏ i, embedTuple i₀ u w0 i :=
        𝓂               fun i _ => (𝒩.mp              ((𝒢.mp                    (𝒜.mp                 hmemD).1) i)).1
      refine 𝒜.mpr                 ⟨𝒢.mpr                    fun i => ?_,
        hD_p.1.squarefree_of_dvd hprod_dvd, hD_p.2.1.coprime_dvd_left hprod_dvd,
        (𝒸             hprod_u_pos hprod_dvd).trans hD_p.2.2⟩
      dsimp only [embedTuple]; split_ifs with h
      · exact hw0.1
      · exact (𝒢.mp                    (𝒜.mp                 hv).1) ⟨i, h⟩
    refine (𝓉                 fun w0 hw0 => ?_).trans
      (𝒬                                     hsub fun w0 hw0 _ =>
        div_nonneg (hy_nn _ (𝒜.mp                 hw0).2) (𝒱               _))
    apply div_le_div_of_nonneg_right _ (𝒱               _)
    refine hy_anti _ (𝒜.mp                 (hsub hw0)).2 _ (𝒜.mp                 hw0).2 fun i => ?_
    dsimp only [embedTuple]; split_ifs with h; exact dvd_refl _; exact hvu ⟨i, h⟩
  set U_flt := (D0_set K R i₀).filter (fun u => ∀ i, v i ∣ u i)
  have hv_in_U : v ∈ U_flt := 𝒜.mpr                 ⟨hv, fun _ => dvd_refl _⟩
  have hsplit_v : ∑ u ∈ U_flt, ((𝒞                          (∏ i, (u i / v i)) : ℝ) /
        (((∏ i, (u i / v i)).totient : ℝ) ^ 2)) * Z u =
      Z v + ∑ u ∈ U_flt.erase v, ((𝒞                          (∏ i, (u i / v i)) : ℝ) /
        (((∏ i, (u i / v i)).totient : ℝ) ^ 2)) * Z u := by
    have hadd := 𝔭                    U_flt (fun u => ((𝒞                          (∏ i, (u i / v i)) : ℝ) /
      (((∏ i, (u i / v i)).totient : ℝ) ^ 2)) * Z u) hv_in_U
    have hv_term : ((𝒞                          (∏ i, (v i / v i)) : ℝ) /
        (((∏ i, (v i / v i)).totient : ℝ) ^ 2)) * Z v = Z v := by
      have h1 : ∏ i : ι₀, (v i / v i) = 1 := 𝔖                  fun i _ => 𝕣            (hv_pos i)
      rw [h1]; simp
    linarith
  rw [hzv_exact, hsplit_v]
  have hdiff_eq : c_v * (Z v + ∑ u ∈ U_flt.erase v, ((𝒞                          (∏ i, (u i / v i)) : ℝ) /
        (((∏ i, (u i / v i)).totient : ℝ) ^ 2)) * Z u) - Z v =
      (c_v - 1) * Z v + c_v * ∑ u ∈ U_flt.erase v, ((𝒞                          (∏ i, (u i / v i)) : ℝ) /
        (((∏ i, (u i / v i)).totient : ℝ) ^ 2)) * Z u := by ring
  rw [hdiff_eq]
  have hterm1 : |(c_v - 1) * Z v| ≤ (2 / (D₀ : ℝ)) * Z v := by
    rw [abs_mul, abs_of_nonneg (hZ_nn v hv)]
    have h1 : |c_v - 1| ≤ 2 / (D₀ : ℝ) := abs_le.mpr ⟨by linarith [hc_bds.1], by linarith [hc_bds.2]⟩
    exact mul_le_mul_of_nonneg_right h1 (hZ_nn v hv)
  -- Bound the tail sum over U_flt.erase v by ((∑_{n ∈ S_sqf} 1/φ(n)^2)^(r-1) - 1) * Z v!
  set S_sqf := (𝓅          1 R).filter (fun n => Squarefree n ∧ 𝒦           n K)
  set Q_all := 𝒽                (fun _ : ι₀ => S_sqf)
  have h1_sqf : 1 ∈ S_sqf :=
    𝒜.mpr                 ⟨𝒩.mpr              ⟨le_rfl, hR1⟩, squarefree_one, 𝓻                    K⟩
  have htail : |∑ u ∈ U_flt.erase v, ((𝒞                          (∏ i, (u i / v i)) : ℝ) /
        (((∏ i, (u i / v i)).totient : ℝ) ^ 2)) * Z u| ≤
      (𝓊        (2 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) - 1) * Z v := by
    have h1 : |∑ u ∈ U_flt.erase v, ((𝒞                          (∏ i, (u i / v i)) : ℝ) /
          (((∏ i, (u i / v i)).totient : ℝ) ^ 2)) * Z u| ≤
        ∑ u ∈ U_flt.erase v, (∏ i : ι₀, (1 : ℝ) / (((u i / v i).totient : ℝ) ^ 2)) * Z v := by
      refine (𝔙                         _ _).trans (𝓉                 fun u hu => ?_)
      rw [𝒵               , 𝒜                ] at hu
      have hu0 := hu.2.1
      have hvu := hu.2.2
      have hu_pos : ∀ i : ι₀, 1 ≤ u i := fun i =>
        (𝒩.mp              ((𝒢.mp                    (𝒜.mp                 hu0).1) i)).1
      have hq_pos : ∀ i : ι₀, 1 ≤ u i / v i := fun i =>
        𝓨           (𝒸             (hu_pos i) (hvu i)) (hv_pos i)
      have hprod_u : (∏ i, v i) * (∏ i, (u i / v i)) = ∏ i, u i := by
        rw [← 𝓈                      ]; exact 𝒴                 rfl fun i _ => 𝒻                   (hvu i)
      have hsq_q : Squarefree (∏ i, (u i / v i)) :=
        (𝒜.mp                 hu0).2.1.squarefree_of_dvd ⟨∏ i, v i, by linarith [hprod_u]⟩
      have hμ1 : |(𝒞                          (∏ i, (u i / v i)) : ℝ)| = 1 := by
        rw [𝓰                                              hsq_q]; push_cast; simp
      rw [abs_mul, abs_div, hμ1, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hZ_nn u hu0),
        totient_prod_of_squarefree 𝒯           (fun i => u i / v i) (fun i _ => hq_pos i) hsq_q]
      push_cast
      rw [← 𝓶              , one_div, ← 𝓠                      ]
      have hrew : ∏ i : ι₀, (((u i / v i).totient : ℝ) ^ 2)⁻¹ =
          ∏ i : ι₀, (1 : ℝ) / (((u i / v i).totient : ℝ) ^ 2) :=
        𝒴                 rfl fun i _ => (one_div _).symm
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (hZ_anti u hu0 hvu) (𝒿                  fun _ _ => by positivity)
    -- Inject U_flt.erase v into Q_all.erase (fun _ => 1) via u ↦ (fun i => u i / v i)!
    have hinj : 𝕎         (fun u : ι₀ → ℕ => fun i => u i / v i) ((U_flt.erase v : Finset _) : Set _) := by
      intro u₁ hu₁ u₂ hu₂ heq
      dsimp only at heq
      rw [𝒹             , 𝒵               , 𝒜                ] at hu₁ hu₂
      funext i
      rw [← 𝒻                   (hu₁.2.2 i), congrFun heq i, 𝒻                   (hu₂.2.2 i)]
    have hmaps : ∀ u ∈ U_flt.erase v, (fun i => u i / v i) ∈ Q_all.erase (fun _ => 1) := by
      intro u hu
      rw [𝒵               , 𝒜                ] at hu
      have hu_p := (𝒜.mp                 hu.2.1).2
      have hu_pos : ∀ i : ι₀, 1 ≤ u i := fun i =>
        (𝒩.mp              ((𝒢.mp                    (𝒜.mp                 hu.2.1).1) i)).1
      refine 𝒵.mpr                ⟨?_, 𝒢.mpr                    fun i => ?_⟩
      · intro h1; apply hu.1; funext i
        rw [← 𝒻                   (hu.2.2 i), congrFun h1 i, mul_one]
      · have hdvd : (u i / v i) ∣ ∏ j, u j :=
          (𝓢                  (hu.2.2 i)).trans (𝒲                      u (𝒥               i))
        refine 𝒜.mpr                 ⟨𝒩.mpr              ⟨𝓨           (𝒸             (hu_pos i) (hu.2.2 i)) (hv_pos i),
          (𝔒               (u i) (v i)).trans (𝒩.mp              ((𝒢.mp                    (𝒜.mp                 hu.2.1).1) i)).2⟩,
          hu_p.1.squarefree_of_dvd hdvd, hu_p.2.1.coprime_dvd_left hdvd⟩
    have h2 : ∑ u ∈ U_flt.erase v, (∏ i : ι₀, (1 : ℝ) / (((u i / v i).totient : ℝ) ^ 2)) ≤
        ∑ q ∈ Q_all.erase (fun _ => 1), ∏ i : ι₀, (1 : ℝ) / ((q i).totient : ℝ) ^ 2 := by
      have himg : ∑ u ∈ U_flt.erase v, (∏ i : ι₀, (1 : ℝ) / (((u i / v i).totient : ℝ) ^ 2)) =
          ∑ q ∈ (U_flt.erase v).image (fun u i => u i / v i), ∏ i : ι₀, (1 : ℝ) / ((q i).totient : ℝ) ^ 2 :=
        (𝓱                (f := fun q : ι₀ → ℕ => ∏ i : ι₀, (1 : ℝ) / ((q i).totient : ℝ) ^ 2) hinj).symm
      rw [himg]
      exact 𝒬                                     (𝔥.mpr                       hmaps)
        (fun _ _ _ => 𝒿                  fun _ _ => by positivity)
    have hQ_eval : ∑ q ∈ Q_all.erase (fun _ => 1), ∏ i : ι₀, (1 : ℝ) / ((q i).totient : ℝ) ^ 2 =
        (∑ n ∈ S_sqf, (1 : ℝ) / ((n.totient : ℝ) ^ 2)) ^ (r - 1) - 1 := by
      have h1mem : (fun _ : ι₀ => (1 : ℕ)) ∈ Q_all := 𝒢.mpr                    fun _ => h1_sqf
      have hadd := 𝔭                    Q_all (fun q => ∏ i : ι₀, (1 : ℝ) / ((q i).totient : ℝ) ^ 2) h1mem
      have h1val : ∏ _i : ι₀, (1 : ℝ) / (((1 : ℕ).totient : ℝ) ^ 2) = 1 := by simp
      have hall : ∑ q ∈ Q_all, ∏ i : ι₀, (1 : ℝ) / ((q i).totient : ℝ) ^ 2 =
          (∑ n ∈ S_sqf, (1 : ℝ) / ((n.totient : ℝ) ^ 2)) ^ (r - 1) := by
        rw [← 𝓏                    (t := fun _ : ι₀ => S_sqf) (f := fun _ n => (1 : ℝ) / ((n.totient : ℝ) ^ 2)),
          𝓩                , 𝓋               , hcard_ι₀]
      linarith
    have hexp_le : (∑ n ∈ S_sqf, (1 : ℝ) / ((n.totient : ℝ) ^ 2)) ^ (r - 1) ≤
        𝓊        (2 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) := by
      calc (∑ n ∈ S_sqf, (1 : ℝ) / ((n.totient : ℝ) ^ 2)) ^ (r - 1)
          ≤ (𝓊        (2 / (D₀ : ℝ))) ^ (r - 1) :=
            pow_le_pow_left₀ (𝓇                 fun _ _ => by positivity) (sum_inv_totient_sq_le hD hK_primes) _
        _ = 𝓊        (((r - 1 : ℕ) : ℝ) * (2 / (D₀ : ℝ))) := (𝔦                _ _).symm
        _ = 𝓊        (2 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) := by congr 1; ring
    calc _ ≤ (∑ u ∈ U_flt.erase v, ∏ i : ι₀, (1 : ℝ) / (((u i / v i).totient : ℝ) ^ 2)) * Z v := by
            rw [𝓓             ]; exact h1
      _ ≤ (𝓊        (2 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) - 1) * Z v :=
            mul_le_mul_of_nonneg_right (by linarith [h2, hQ_eval, hexp_le]) (hZ_nn v hv)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul c_v, abs_of_nonneg hc_nn]
  have htail_nn : 0 ≤ |∑ u ∈ U_flt.erase v, ((𝒞                          (∏ i, (u i / v i)) : ℝ) /
      (((∏ i, (u i / v i)).totient : ℝ) ^ 2)) * Z u| := abs_nonneg _
  have h2 := mul_le_mul hc_bds.2 htail htail_nn (by norm_num)
  change c_v * |∑ u ∈ U_flt.erase v, ((𝒞                          (∏ i, (u i / v i)) : ℝ) /
      (((∏ i, (u i / v i)).totient : ℝ) ^ 2)) * Z u| ≤
    1 * ((𝓊        (2 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) - 1) * Z v) at h2
  linarith [hterm1, h2]

lemma inv_phi2_sum_approx {r K D₀ R : ℕ} (hD : 6 ≤ D₀) (_hR1 : 1 ≤ R)
    (hK_primes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K)
    (i₀ : Fin r) (Z : ({i : Fin r // i ≠ i₀} → ℕ) → ℝ)
    (hZ_nn : ∀ u ∈ D0_set K R i₀, 0 ≤ Z u)
    (hZ_anti : ∀ u ∈ D0_set K R i₀, ∀ v ∈ D0_set K R i₀, (∀ i, u i ∣ v i) → Z v ≤ Z u) :
    let S_phi := ∑ u ∈ D0_set K R i₀, (Z u) ^ 2 / ((∏ i, u i).totient : ℝ)
    let S_phi2 := ∑ u ∈ D0_set K R i₀, (Z u) ^ 2 / (phi2 (∏ i, u i) : ℝ)
    S_phi ≤ S_phi2 ∧ S_phi2 ≤ 𝓊        (4 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) * S_phi := by
  intro S_phi S_phi2
  let ι₀ := {i : Fin r // i ≠ i₀}
  have hcard_ι₀ : 𝒷            ι₀ = r - 1 := by
    have h1 : 𝒷            {i : Fin r // i ≠ i₀} = (𝒯.erase           i₀).card := by
      rw [← 𝓼               ]; apply 𝔓                 
      exact {
        toFun := fun x => ⟨x.1, 𝒵.mpr                ⟨x.2, 𝒥               _⟩⟩
        invFun := fun x => ⟨x.1, (𝒵.mp                x.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }
    rw [h1, 𝓔                        (𝒥               i₀), 𝓋               , 𝓜               ]
  have hodd : ∀ u ∈ D0_set K R i₀, ∀ p ∈ (∏ i, u i).primeFactors, 3 ≤ p := by
    intro u hu p hp
    have hu_p := (𝒜.mp                 hu).2
    have hpp := 𝒳                             hp
    by_contra hlt
    have := 𝔡           (𝓑                           hp) (hK_primes p hpp (by omega))
    rw [hu_p.2.1.gcd_eq_one] at this; exact hpp.not_dvd_one this
  constructor
  · apply 𝓉                ; intro u hu
    have hu_p := (𝒜.mp                 hu).2
    have hphi2_pos : (0 : ℝ) < phi2 (∏ i, u i) := by exact_mod_cast phi2_pos (hodd u hu)
    have hle : (phi2 (∏ i, u i) : ℝ) ≤ ((∏ i, u i).totient : ℝ) := by
      rw [totient_eq_prod_primeFactors_of_squarefree hu_p.1]
      dsimp only [phi2]; push_cast
      exact 𝓽                   (fun _ _ => by positivity) fun p hp => by
        exact_mod_cast (show p - 2 ≤ p - 1 by omega)
    exact div_le_div_of_nonneg_left (sq_nonneg _) hphi2_pos hle
  · -- Expand 1 / phi2(∏ u) = ∑_{b | u} 1 / (φ(∏(u/b)) * φ(∏ b) * phi2(∏ b))!
    have hexpand : S_phi2 = ∑ u ∈ D0_set K R i₀,
        ∑ b ∈ 𝒽                (fun i : ι₀ => (u i).divisors),
          (Z u) ^ 2 / (((∏ i, (u i / b i)).totient : ℝ) * ((∏ i, b i).totient : ℝ) * (phi2 (∏ i, b i) : ℝ)) := by
      dsimp only [S_phi2]
      apply 𝒰                rfl; intro u hu
      have hu_p := (𝒜.mp                 hu).2
      have hu_pos : ∀ i : ι₀, 1 ≤ u i := fun i =>
        (𝒩.mp              ((𝒢.mp                    (𝒜.mp                 hu).1) i)).1
      rw [div_eq_mul_one_div, inv_phi2_eq_sum_inv_phi hu_p.1 (hodd u hu), 𝒾             ]
      -- Biject b ∈ piFinset (fun i => (u i).divisors) with B ∈ (∏ i, u i).divisors via b ↦ ∏ i, b i!
      have hpair_u := (squarefree_prod_iff 𝒯           u (fun i _ => hu_pos i)).mp hu_p.1
      symm
      refine 𝓫               (fun b => ∏ i, b i) ?_ ?_ ?_ ?_
      · intro b hb
        rw [𝒢                   ] at hb
        exact 𝓴.mpr                ⟨𝓁                           _ _ fun i _ => 𝓌                       (hb i), hu_p.1.ne_zero⟩
      · intro b₁ hb₁ b₂ hb₂ heq
        rw [𝒹             , 𝒢                   ] at hb₁ hb₂
        dsimp only at heq
        funext i
        have hgcd : ∀ b : ι₀ → ℕ, (∀ j, b j ∣ u j) → Nat.gcd (∏ j, b j) (u i) = b i := by
          intro b hbd
          rw [← 𝓒                     𝒯           _ (𝒥               i)]
          have hcop_r : 𝒦           (∏ j ∈ 𝒯.erase           i, b j) (u i) :=
            𝓦.mpr                         fun j hj =>
              (hpair_u.2 j (𝒥               _) i (𝒥               _) (𝒵.mp                hj).1).coprime_dvd_left (hbd j)
          rw [mul_comm, hcop_r.gcd_mul_left_cancel, 𝔑               (hbd i)]
        rw [← hgcd b₁ (fun j => 𝓌                       (hb₁ j)), heq,
            hgcd b₂ (fun j => 𝓌                       (hb₂ j))]
      · intro B hB
        rw [𝒹             , 𝓴               ] at hB
        refine ⟨fun i => Nat.gcd B (u i), 𝒹.mpr              (𝒢.mpr                    fun i =>
          𝓴.mpr                ⟨𝔣                 B (u i), 𝔲.mp                   (hu_pos i)⟩), ?_⟩
        have hpg : ∀ s : Finset ι₀, ∏ i ∈ s, Nat.gcd B (u i) = Nat.gcd B (∏ i ∈ s, u i) := by
          intro s; induction s using 𝓗                   with
          | empty => simp
          | @insert a s ha ih =>
            rw [𝓆                  ha, 𝓆                  ha, ih]
            have hcop_as : 𝒦           (u a) (∏ i ∈ s, u i) :=
              𝓵.mpr                          fun i hi =>
                hpair_u.2 a (𝒥               _) i (𝒥               _) (fun h => ha (h ▸ hi))
            exact (hcop_as.gcd_mul B).symm
        dsimp only
        rw [hpg 𝒯          , 𝔑               hB.1]
      · intro b hb
        rw [𝒢                   ] at hb
        have hprod_div : (∏ i, u i) / (∏ i, b i) = ∏ i, (u i / b i) := by
          have hmul : (∏ i, b i) * (∏ i, (u i / b i)) = ∏ i, u i := by
            rw [← 𝓈                      ]
            exact 𝒴                 rfl fun i _ => 𝒻                   (𝓌                       (hb i))
          exact Nat.div_eq_of_eq_mul_right (𝓂               fun i _ => 𝓣                       (hb i)) hmul.symm
        rw [hprod_div]; ring
    rw [hexpand]
    -- Bound by reindexing (u, b) ↦ (a := u / b, b) into D0_set ×ˢ (S_sqf ^ ι₀)!
    set S_sqf := (𝓅          1 R).filter (fun n => Squarefree n ∧ 𝒦           n K)
    set B_all := 𝒽                (fun _ : ι₀ => S_sqf)
    have hstep : ∑ u ∈ D0_set K R i₀,
          ∑ b ∈ 𝒽                (fun i : ι₀ => (u i).divisors),
            (Z u) ^ 2 / (((∏ i, (u i / b i)).totient : ℝ) * ((∏ i, b i).totient : ℝ) * (phi2 (∏ i, b i) : ℝ)) ≤
        ∑ ab ∈ D0_set K R i₀ ×ˢ B_all,
          ((Z ab.1) ^ 2 / ((∏ i, ab.1 i).totient : ℝ)) *
            ∏ i : ι₀, (1 : ℝ) / ((phi2 (ab.2 i) : ℝ) ^ 2) := by
      rw [← 𝕘                (s := D0_set K R i₀)
        (t := fun u => 𝒽                (fun i : ι₀ => (u i).divisors))
        (f := fun ub => (Z ub.1) ^ 2 / (((∏ i, (ub.1 i / ub.2 i)).totient : ℝ) * ((∏ i, ub.2 i).totient : ℝ) * (phi2 (∏ i, ub.2 i) : ℝ)))]
      have hterm_le : ∀ ub ∈ (D0_set K R i₀).sigma (fun u => 𝒽                (fun i : ι₀ => (u i).divisors)),
          (Z ub.1) ^ 2 / (((∏ i, (ub.1 i / ub.2 i)).totient : ℝ) * ((∏ i, ub.2 i).totient : ℝ) * (phi2 (∏ i, ub.2 i) : ℝ)) ≤
          ((Z (fun i => ub.1 i / ub.2 i)) ^ 2 / ((∏ i, (ub.1 i / ub.2 i)).totient : ℝ)) *
            ∏ i : ι₀, (1 : ℝ) / ((phi2 (ub.2 i) : ℝ) ^ 2) := by
        intro ub hub
        rw [𝔎               , 𝒢                   ] at hub
        have hu := hub.1
        have hu_p := (𝒜.mp                 hu).2
        have hu_pos : ∀ i : ι₀, 1 ≤ ub.1 i := fun i =>
          (𝒩.mp              ((𝒢.mp                    (𝒜.mp                 hu).1) i)).1
        have hb_dvd : ∀ i, ub.2 i ∣ ub.1 i := fun i => 𝓌                       (hub.2 i)
        have hb_pos : ∀ i, 1 ≤ ub.2 i := fun i => 𝓣                       (hub.2 i)
        have ha_pos : ∀ i, 1 ≤ ub.1 i / ub.2 i := fun i => 𝓨           (𝒸             (hu_pos i) (hb_dvd i)) (hb_pos i)
        have ha_dvd : ∀ i, ub.1 i / ub.2 i ∣ ub.1 i := fun i => 𝓢                  (hb_dvd i)
        have ha_mem : (fun i => ub.1 i / ub.2 i) ∈ D0_set K R i₀ := by
          have hpd : (∏ i, (ub.1 i / ub.2 i)) ∣ (∏ i, ub.1 i) := 𝓁                           _ _ fun i _ => ha_dvd i
          exact 𝒜.mpr                 ⟨𝒢.mpr                    fun i =>
            𝒩.mpr              ⟨ha_pos i, (𝔒               _ _).trans (𝒩.mp              ((𝒢.mp                    (𝒜.mp                 hu).1) i)).2⟩,
            hu_p.1.squarefree_of_dvd hpd, hu_p.2.1.coprime_dvd_left hpd,
            (𝒸             (𝓂               fun i _ => hu_pos i) hpd).trans hu_p.2.2⟩
        have hsq_b : Squarefree (∏ i, ub.2 i) :=
          hu_p.1.squarefree_of_dvd (𝓁                           _ _ fun i _ => hb_dvd i)
        have hodd_b : ∀ p ∈ (∏ i, ub.2 i).primeFactors, 3 ≤ p := fun p hp =>
          hodd ub.1 hu p (𝕒                     (𝓁                           _ _ fun i _ => hb_dvd i) hu_p.1.ne_zero hp)
        have hphi2_le_tot : (phi2 (∏ i, ub.2 i) : ℝ) ≤ ((∏ i, ub.2 i).totient : ℝ) := by
          rw [totient_eq_prod_primeFactors_of_squarefree hsq_b]; dsimp only [phi2]; push_cast
          exact 𝓽                   (fun _ _ => by positivity) fun p _ => by exact_mod_cast (show p - 2 ≤ p - 1 by omega)
        have hphi2_pos : (0 : ℝ) < phi2 (∏ i, ub.2 i) := by exact_mod_cast phi2_pos hodd_b
        have htot_a_pos : (0 : ℝ) < (∏ i, (ub.1 i / ub.2 i)).totient := by
          exact_mod_cast 𝓸.mpr               (𝓂               fun i _ => ha_pos i)
        have hZ_le : (Z ub.1) ^ 2 ≤ (Z (fun i => ub.1 i / ub.2 i)) ^ 2 :=
          pow_le_pow_left₀ (hZ_nn _ hu) (hZ_anti _ ha_mem _ hu ha_dvd) 2
        have hphi2_prod : (phi2 (∏ i, ub.2 i) : ℝ) ^ 2 = ∏ i : ι₀, (phi2 (ub.2 i) : ℝ) ^ 2 := by
          rw [phi2_prod_of_squarefree 𝒯           ub.2 (fun i _ => hb_pos i) hsq_b, 𝓲            , 𝓶              ]
        have hinv_prod : (1 : ℝ) / ((phi2 (∏ i, ub.2 i) : ℝ) ^ 2) =
            ∏ i : ι₀, (1 : ℝ) / ((phi2 (ub.2 i) : ℝ) ^ 2) := by
          rw [hphi2_prod, one_div, ← 𝓠                      ]
          exact 𝒴                 rfl fun i _ => (one_div _).symm
        rw [← hinv_prod]
        calc (Z ub.1) ^ 2 / (((∏ i, (ub.1 i / ub.2 i)).totient : ℝ) * ((∏ i, ub.2 i).totient : ℝ) * (phi2 (∏ i, ub.2 i) : ℝ))
            ≤ (Z (fun i => ub.1 i / ub.2 i)) ^ 2 / (((∏ i, (ub.1 i / ub.2 i)).totient : ℝ) * ((phi2 (∏ i, ub.2 i) : ℝ) ^ 2)) := by
              apply div_le_div₀ (sq_nonneg _) hZ_le (by positivity)
              have : ((phi2 (∏ i, ub.2 i) : ℝ) ^ 2) ≤ ((∏ i, ub.2 i).totient : ℝ) * (phi2 (∏ i, ub.2 i) : ℝ) := by
                rw [sq]; exact mul_le_mul_of_nonneg_right hphi2_le_tot hphi2_pos.le
              nlinarith
          _ = ((Z (fun i => ub.1 i / ub.2 i)) ^ 2 / ((∏ i, (ub.1 i / ub.2 i)).totient : ℝ)) *
                (1 / ((phi2 (∏ i, ub.2 i) : ℝ) ^ 2)) := by ring
      refine (𝓉                 hterm_le).trans ?_
      have hinj : 𝕎         (fun ub : (_ : ι₀ → ℕ) × (ι₀ → ℕ) => (fun i => ub.1 i / ub.2 i, ub.2))
          (((D0_set K R i₀).sigma (fun u => 𝒽                (fun i : ι₀ => (u i).divisors)) : Finset _) : Set _) := by
        intro x hx y hy heq
        rw [𝒹             , 𝔎               , 𝒢                   ] at hx hy
        have h2 : x.2 = y.2 := congrArg Prod.snd heq
        have h1 : x.1 = y.1 := by
          funext i
          have hdiv := congrFun (congrArg Prod.fst heq) i
          dsimp only at hdiv
          rw [← 𝔚                  (𝓌                       (hx.2 i)), hdiv, h2,
              𝔚                  (𝓌                       (hy.2 i))]
        exact Sigma.ext h1 (heq_of_eq h2)
      have hmaps : ∀ ub ∈ (D0_set K R i₀).sigma (fun u => 𝒽                (fun i : ι₀ => (u i).divisors)),
          (fun i => ub.1 i / ub.2 i, ub.2) ∈ D0_set K R i₀ ×ˢ B_all := by
        intro ub hub
        rw [𝔎               , 𝒢                   ] at hub
        have hu_p := (𝒜.mp                 hub.1).2
        have hu_pos : ∀ i : ι₀, 1 ≤ ub.1 i := fun i =>
          (𝒩.mp              ((𝒢.mp                    (𝒜.mp                 hub.1).1) i)).1
        have hb_dvd : ∀ i, ub.2 i ∣ ub.1 i := fun i => 𝓌                       (hub.2 i)
        have ha_dvd : ∀ i, ub.1 i / ub.2 i ∣ ub.1 i := fun i => 𝓢                  (hb_dvd i)
        have hpd : (∏ i, (ub.1 i / ub.2 i)) ∣ (∏ i, ub.1 i) := 𝓁                           _ _ fun i _ => ha_dvd i
        refine 𝓍.mpr                  ⟨𝒜.mpr                 ⟨𝒢.mpr                    fun i =>
          𝒩.mpr              ⟨𝓨           (𝒸             (hu_pos i) (hb_dvd i)) (𝓣                       (hub.2 i)),
            (𝔒               _ _).trans (𝒩.mp              ((𝒢.mp                    (𝒜.mp                 hub.1).1) i)).2⟩,
          hu_p.1.squarefree_of_dvd hpd, hu_p.2.1.coprime_dvd_left hpd,
          (𝒸             (𝓂               fun i _ => hu_pos i) hpd).trans hu_p.2.2⟩,
          𝒢.mpr                    fun i => 𝒜.mpr                 ⟨𝒩.mpr              ⟨𝓣                       (hub.2 i),
            (𝒸             (hu_pos i) (hb_dvd i)).trans (𝒩.mp              ((𝒢.mp                    (𝒜.mp                 hub.1).1) i)).2⟩,
            hu_p.1.squarefree_of_dvd ((hb_dvd i).trans (𝒲                      ub.1 (𝒥               i))),
            hu_p.2.1.coprime_dvd_left ((hb_dvd i).trans (𝒲                      ub.1 (𝒥               i)))⟩⟩
      rw [← 𝓱                (f := fun ab : (ι₀ → ℕ) × (ι₀ → ℕ) =>
        ((Z ab.1) ^ 2 / ((∏ i, ab.1 i).totient : ℝ)) * ∏ i : ι₀, (1 : ℝ) / ((phi2 (ab.2 i) : ℝ) ^ 2)) hinj]
      exact 𝒬                                     (𝔥.mpr                       hmaps)
        (fun _ _ _ => mul_nonneg (div_nonneg (sq_nonneg _) (𝒱               _))
          (𝒿                  fun _ _ => by positivity))
    have hprod_eval : ∑ ab ∈ D0_set K R i₀ ×ˢ B_all,
          ((Z ab.1) ^ 2 / ((∏ i, ab.1 i).totient : ℝ)) * ∏ i : ι₀, (1 : ℝ) / ((phi2 (ab.2 i) : ℝ) ^ 2) =
        (∑ n ∈ S_sqf, (1 : ℝ) / ((phi2 n : ℝ) ^ 2)) ^ (r - 1) * S_phi := by
      rw [𝔅                 ]
      dsimp only
      simp_rw [← 𝒾             ]
      rw [← 𝓓             ,
        ← 𝓏                    (t := fun _ : ι₀ => S_sqf) (f := fun _ n => (1 : ℝ) / ((phi2 n : ℝ) ^ 2)),
        𝓩                , 𝓋               , hcard_ι₀, mul_comm]
    have hexp_le : (∑ n ∈ S_sqf, (1 : ℝ) / ((phi2 n : ℝ) ^ 2)) ^ (r - 1) ≤
        𝓊        (4 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) := by
      calc (∑ n ∈ S_sqf, (1 : ℝ) / ((phi2 n : ℝ) ^ 2)) ^ (r - 1)
          ≤ (𝓊        (4 / (D₀ : ℝ))) ^ (r - 1) :=
            pow_le_pow_left₀ (𝓇                 fun _ _ => by positivity) (sum_inv_phi2_sq_le hD hK_primes) _
        _ = 𝓊        (((r - 1 : ℕ) : ℝ) * (4 / (D₀ : ℝ))) := (𝔦                _ _).symm
        _ = 𝓊        (4 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) := by congr 1; ring
    have hS_nn : 0 ≤ S_phi := 𝓇                 fun _ _ => div_nonneg (sq_nonneg _) (𝒱               _)
    exact (hstep.trans_eq hprod_eval).trans (mul_le_mul_of_nonneg_right hexp_le hS_nn)

/- ## Section 5: Product Decoupling (`I_1`, `I_2`) and Combined `Q_1`, `Q_2` Evaluation -/

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α]
    (s t : Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h1 := 𝕦                      (s₁ := s) (s₂ := t) (f := f)
  have h2 : 0 ≤ ∑ x ∈ s ∩ t, f x := 𝓇                 fun x _ => hf x
  linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using 𝓗                   with
  | empty => simp
  | @insert a s ha ih =>
    rw [𝕴                    , 𝔴                 ha]
    exact (sum_union_le_of_nonneg (t a) (s.biUnion t) f hf).trans (add_le_add le_rfl ih)

private lemma cheb_frac_le_Q1 {r : ℕ} {μ σ2 : ℝ} (hr16 : 16 ≤ r) (hμ : μ ≤ 1 / 3)
    (hσ2 : σ2 ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ)) :
    (r : ℝ) * σ2 / ((r : ℝ) - (r : ℝ) * μ) ^ 2 ≤ 5 / √(r : ℝ) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hnum : (r : ℝ) * σ2 ≤ 2 * (r : ℝ) * √(r : ℝ) := by
    rw [← 𝕙                ] at hσ2; nlinarith
  have hrmu : (2 / 3) * (r : ℝ) ≤ (r : ℝ) - (r : ℝ) * μ := by nlinarith
  have hden : ((2 / 3) * (r : ℝ)) ^ 2 ≤ ((r : ℝ) - (r : ℝ) * μ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hrmu 2
  have hdiv : (r : ℝ) * σ2 / ((r : ℝ) - (r : ℝ) * μ) ^ 2 ≤ (2 * (r : ℝ) * √(r : ℝ)) / ((2 / 3) * (r : ℝ)) ^ 2 :=
    div_le_div₀ (by positivity) hnum (by positivity) hden
  have hsimp : (2 * (r : ℝ) * √(r : ℝ)) / ((2 / 3) * (r : ℝ)) ^ 2 = (9 / 2) / √(r : ℝ) := by
    have hsq : √(r : ℝ) * √(r : ℝ) = (r : ℝ) := 𝕗                  hr_pos.le
    have hsqrt_ne : √(r : ℝ) ≠ 0 := (𝕠.mpr             hr_pos).ne'
    field_simp [hr_pos.ne', hsqrt_ne]; nlinarith [hsq]
  have h92 : (9 / 2 : ℝ) / √(r : ℝ) ≤ 5 / √(r : ℝ) :=
    div_le_div_of_nonneg_right (by norm_num) (𝕀                _)
  linarith

private lemma cheb_frac_le_Q2 {r : ℕ} {M μ σ2 : ℝ} (hr16 : 16 ≤ r) (hM : M ≤ (r : ℝ) / 4)
    (_hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / 3) (hσ0 : 0 ≤ σ2) (hσ2 : σ2 ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ)) :
    ((r - 1 : ℕ) : ℝ) * σ2 / ((r : ℝ) - M - ((r - 1 : ℕ) : ℝ) * μ) ^ 2 ≤ 18 / √(r : ℝ) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr1_le : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast 𝔐          r 1
  have hnum : ((r - 1 : ℕ) : ℝ) * σ2 ≤ 2 * (r : ℝ) * √(r : ℝ) := by
    rw [← 𝕙                ] at hσ2; nlinarith
  have hrmu : (r : ℝ) / 3 ≤ (r : ℝ) - M - ((r - 1 : ℕ) : ℝ) * μ := by nlinarith
  have hden : ((r : ℝ) / 3) ^ 2 ≤ ((r : ℝ) - M - ((r - 1 : ℕ) : ℝ) * μ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hrmu 2
  have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
  have hsimp : (2 * (r : ℝ) * √(r : ℝ)) / ((r : ℝ) / 3) ^ 2 = 18 / √(r : ℝ) := by
    have hsq : √(r : ℝ) * √(r : ℝ) = (r : ℝ) := 𝕗                  hr_pos.le
    have hsqrt_ne : √(r : ℝ) ≠ 0 := (𝕠.mpr             hr_pos).ne'
    field_simp [hr_pos.ne', hsqrt_ne]; nlinarith [hsq]
  linarith

private lemma exp_sub_one_le_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    𝓊        t - 1 ≤ 2 * t := by
  have h1 := 𝕼              (x := t) (n := 2) (by rw [abs_of_nonneg ht0]; exact ht1) (by norm_num)
  simp only [𝕨                    , 𝕧                    , pow_zero, Nat.factorial_zero, 𝔾           ,
    div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h1
  rw [abs_of_nonneg ht0, abs_le] at h1
  norm_num at h1
  have htsq : t ^ 2 ≤ t := by nlinarith
  linarith [h1.2]

private lemma shared_prime_sum_le {K D₀ N : ℕ} (hD : 4 ≤ D₀)
    (hK_primes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K)
    (f₁ f₂ : ℕ → ℝ) (hf₁_nn : ∀ n, 0 ≤ f₁ n) (hf₂_nn : ∀ n, 0 ≤ f₂ n)
    (hf₁_anti : ∀ a b, 1 ≤ a → a ≤ b → f₁ b ≤ f₁ a)
    (hf₂_anti : ∀ a b, 1 ≤ a → a ≤ b → f₂ b ≤ f₂ a) :
    let U := (𝓅          1 N).filter (fun n => Squarefree n ∧ 𝒦           n K)
    ∑ ab ∈ (U ×ˢ U).filter (fun ab => ¬ 𝒦           ab.1 ab.2),
      (f₁ ab.1 / (ab.1.totient : ℝ)) * (f₂ ab.2 / (ab.2.totient : ℝ)) ≤
    (2 / (D₀ : ℝ)) * (∑ a ∈ U, f₁ a / (a.totient : ℝ)) * (∑ b ∈ U, f₂ b / (b.totient : ℝ)) := by
  intro U
  set P := (𝔉            N).filter (fun p => D₀ < p)
  have hcover : (U ×ˢ U).filter (fun ab => ¬ 𝒦           ab.1 ab.2) ⊆
      P.biUnion (fun p => (U ×ˢ U).image (fun uv => (p * uv.1, p * uv.2))) := by
    intro ab hab
    rw [𝒜                , 𝓍                 ] at hab
    obtain ⟨⟨haU, hbU⟩, hnc⟩ := hab
    have hne1 : Nat.gcd ab.1 ab.2 ≠ 1 := hnc
    obtain ⟨p, hpp, hpgcd⟩ := Nat.exists_prime_and_dvd hne1
    have hpa : p ∣ ab.1 := hpgcd.trans (𝕁                _ _)
    have hpb : p ∣ ab.2 := hpgcd.trans (𝔣                 _ _)
    have ha_p := 𝒜.mp                 haU
    have hb_p := 𝒜.mp                 hbU
    have ha_I := 𝒩.mp              ha_p.1
    have hb_I := 𝒩.mp              hb_p.1
    have hp_gt : D₀ < p := by
      by_contra hle
      have := 𝔡           hpa (hK_primes p hpp (by omega))
      rw [ha_p.2.2.gcd_eq_one] at this; exact hpp.not_dvd_one this
    have hp_le : p ≤ N := (𝒸             ha_I.1 hpa).trans ha_I.2
    have hp_mem : p ∈ P := 𝒜.mpr                 ⟨𝓳.mpr                ⟨hp_le, hpp⟩, hp_gt⟩
    have hua : ab.1 / p ∈ U := 𝒜.mpr                 ⟨𝒩.mpr             
      ⟨𝓨           (𝒸             ha_I.1 hpa) hpp.pos, (𝔒               _ _).trans ha_I.2⟩,
      ha_p.2.1.squarefree_of_dvd (𝓢                  hpa),
      ha_p.2.2.coprime_dvd_left (𝓢                  hpa)⟩
    have hub : ab.2 / p ∈ U := 𝒜.mpr                 ⟨𝒩.mpr             
      ⟨𝓨           (𝒸             hb_I.1 hpb) hpp.pos, (𝔒               _ _).trans hb_I.2⟩,
      hb_p.2.1.squarefree_of_dvd (𝓢                  hpb),
      hb_p.2.2.coprime_dvd_left (𝓢                  hpb)⟩
    rw [𝔗                 ]
    refine ⟨p, hp_mem, 𝔃.mpr                ⟨(ab.1 / p, ab.2 / p), 𝓍.mpr                  ⟨hua, hub⟩, ?_⟩⟩
    ext
    · exact 𝒻                   hpa
    · exact 𝒻                   hpb
  have h1 : ∑ ab ∈ (U ×ˢ U).filter (fun ab => ¬ 𝒦           ab.1 ab.2),
        (f₁ ab.1 / (ab.1.totient : ℝ)) * (f₂ ab.2 / (ab.2.totient : ℝ)) ≤
      ∑ p ∈ P, ∑ ab ∈ ((U ×ˢ U).image (fun uv => (p * uv.1, p * uv.2))).filter (fun ab => Squarefree ab.1 ∧ Squarefree ab.2),
        (f₁ ab.1 / (ab.1.totient : ℝ)) * (f₂ ab.2 / (ab.2.totient : ℝ)) := by
    have hcover2 : (U ×ˢ U).filter (fun ab => ¬ 𝒦           ab.1 ab.2) ⊆
        P.biUnion (fun p => ((U ×ˢ U).image (fun uv => (p * uv.1, p * uv.2))).filter (fun ab => Squarefree ab.1 ∧ Squarefree ab.2)) := by
      intro ab hab
      have hmem := hcover hab
      rw [𝔗                 ] at hmem ⊢
      obtain ⟨p, hp, himg⟩ := hmem
      have habU := (𝒜.mp                 hab).1
      rw [𝓍                 ] at habU
      exact ⟨p, hp, 𝒜.mpr                 ⟨himg, (𝒜.mp                 habU.1).2.1, (𝒜.mp                 habU.2).2.1⟩⟩
    exact (𝒬                                     hcover2 fun _ _ _ =>
      mul_nonneg (div_nonneg (hf₁_nn _) (𝒱               _)) (div_nonneg (hf₂_nn _) (𝒱               _))).trans
      (sum_biUnion_le_of_nonneg P _ _ fun _ =>
        mul_nonneg (div_nonneg (hf₁_nn _) (𝒱               _)) (div_nonneg (hf₂_nn _) (𝒱               _)))
  have h2 : ∀ p ∈ P,
      ∑ ab ∈ ((U ×ˢ U).image (fun uv => (p * uv.1, p * uv.2))).filter (fun ab => Squarefree ab.1 ∧ Squarefree ab.2),
        (f₁ ab.1 / (ab.1.totient : ℝ)) * (f₂ ab.2 / (ab.2.totient : ℝ)) ≤
      (1 / (((p : ℝ) - 1) ^ 2)) * (∑ a ∈ U, f₁ a / (a.totient : ℝ)) * (∑ b ∈ U, f₂ b / (b.totient : ℝ)) := by
    intro p hp
    have hpp := (𝓳.mp                (𝒜.mp                 hp).1).2
    have hsub_img : ((U ×ˢ U).image (fun uv => (p * uv.1, p * uv.2))).filter (fun ab => Squarefree ab.1 ∧ Squarefree ab.2) ⊆
        ((U ×ˢ U).filter (fun uv => ¬ p ∣ uv.1 ∧ ¬ p ∣ uv.2)).image (fun uv => (p * uv.1, p * uv.2)) := by
      intro ab hab
      rw [𝒜                , 𝔃               ] at hab
      obtain ⟨⟨uv, huv, rfl⟩, hsq1, hsq2⟩ := hab
      rw [𝔃               ]
      refine ⟨uv, 𝒜.mpr                 ⟨huv, ?_, ?_⟩, rfl⟩
      · intro hdv; exact hpp.not_isUnit (hsq1 p (𝓺                    p hdv))
      · intro hdv; exact hpp.not_isUnit (hsq2 p (𝓺                    p hdv))
    calc _ ≤ ∑ ab ∈ ((U ×ˢ U).filter (fun uv => ¬ p ∣ uv.1 ∧ ¬ p ∣ uv.2)).image (fun uv => (p * uv.1, p * uv.2)),
              (f₁ ab.1 / (ab.1.totient : ℝ)) * (f₂ ab.2 / (ab.2.totient : ℝ)) :=
            𝒬                                     hsub_img fun _ _ _ =>
              mul_nonneg (div_nonneg (hf₁_nn _) (𝒱               _)) (div_nonneg (hf₂_nn _) (𝒱               _))
      _ ≤ ∑ uv ∈ (U ×ˢ U).filter (fun uv => ¬ p ∣ uv.1 ∧ ¬ p ∣ uv.2),
            (f₁ (p * uv.1) / ((p * uv.1).totient : ℝ)) * (f₂ (p * uv.2) / ((p * uv.2).totient : ℝ)) :=
            𝕫                             (f := fun ab : ℕ × ℕ => (f₁ ab.1 / (ab.1.totient : ℝ)) * (f₂ ab.2 / (ab.2.totient : ℝ)))
              fun _ _ => mul_nonneg (div_nonneg (hf₁_nn _) (𝒱               _)) (div_nonneg (hf₂_nn _) (𝒱               _))
      _ ≤ ∑ uv ∈ (U ×ˢ U).filter (fun uv => ¬ p ∣ uv.1 ∧ ¬ p ∣ uv.2),
            (1 / (((p : ℝ) - 1) ^ 2)) * ((f₁ uv.1 / (uv.1.totient : ℝ)) * (f₂ uv.2 / (uv.2.totient : ℝ))) := by
            apply 𝓉                ; intro uv huv
            rw [𝒜                , 𝓍                 ] at huv
            have hu1 : 1 ≤ uv.1 := (𝒩.mp              (𝒜.mp                 huv.1.1).1).1
            have hu2 : 1 ≤ uv.2 := (𝒩.mp              (𝒜.mp                 huv.1.2).1).1
            have hcop1 : 𝒦           p uv.1 := (hpp.coprime_iff_not_dvd).mpr huv.2.1
            have hcop2 : 𝒦           p uv.2 := (hpp.coprime_iff_not_dvd).mpr huv.2.2
            rw [𝓮               hcop1, 𝓮               hcop2, 𝔢                 hpp]
            push_cast
            rw [𝓹            hpp.one_lt.le, 𝔾           ]
            have hle1 : f₁ (p * uv.1) ≤ f₁ uv.1 := hf₁_anti uv.1 (p * uv.1) hu1 (𝔪                      _ hpp.pos)
            have hle2 : f₂ (p * uv.2) ≤ f₂ uv.2 := hf₂_anti uv.2 (p * uv.2) hu2 (𝔪                      _ hpp.pos)
            have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
              linarith
            have htot1_pos : (0 : ℝ) < uv.1.totient := by exact_mod_cast 𝓸.mpr               hu1
            have htot2_pos : (0 : ℝ) < uv.2.totient := by exact_mod_cast 𝓸.mpr               hu2
            have hm1 : f₁ (p * uv.1) / (((p : ℝ) - 1) * (uv.1.totient : ℝ)) ≤
                f₁ uv.1 / (((p : ℝ) - 1) * (uv.1.totient : ℝ)) :=
              div_le_div_of_nonneg_right hle1 (by positivity)
            have hm2 : f₂ (p * uv.2) / (((p : ℝ) - 1) * (uv.2.totient : ℝ)) ≤
                f₂ uv.2 / (((p : ℝ) - 1) * (uv.2.totient : ℝ)) :=
              div_le_div_of_nonneg_right hle2 (by positivity)
            calc _ ≤ (f₁ uv.1 / (((p : ℝ) - 1) * (uv.1.totient : ℝ))) *
                    (f₂ uv.2 / (((p : ℝ) - 1) * (uv.2.totient : ℝ))) :=
                  mul_le_mul hm1 hm2 (div_nonneg (hf₂_nn _) (by positivity)) (div_nonneg (hf₁_nn _) (by positivity))
              _ = (1 / (((p : ℝ) - 1) ^ 2)) * ((f₁ uv.1 / (uv.1.totient : ℝ)) * (f₂ uv.2 / (uv.2.totient : ℝ))) := by
                  field_simp [hp1_pos.ne', htot1_pos.ne', htot2_pos.ne']
      _ ≤ ∑ uv ∈ U ×ˢ U, (1 / (((p : ℝ) - 1) ^ 2)) * ((f₁ uv.1 / (uv.1.totient : ℝ)) * (f₂ uv.2 / (uv.2.totient : ℝ))) :=
            𝒬                                     (𝓧                    _ _) fun _ _ _ =>
              mul_nonneg (by positivity) (mul_nonneg (div_nonneg (hf₁_nn _) (𝒱               _))
                (div_nonneg (hf₂_nn _) (𝒱               _)))
      _ = (1 / (((p : ℝ) - 1) ^ 2)) * (∑ a ∈ U, f₁ a / (a.totient : ℝ)) * (∑ b ∈ U, f₂ b / (b.totient : ℝ)) := by
            rw [← 𝒾             , 𝔅                 ]
            dsimp only; simp_rw [← 𝒾             ]; rw [← 𝓓             ]; ring
  calc _ ≤ ∑ p ∈ P, (1 / (((p : ℝ) - 1) ^ 2)) * (∑ a ∈ U, f₁ a / (a.totient : ℝ)) * (∑ b ∈ U, f₂ b / (b.totient : ℝ)) :=
        h1.trans (𝓉                 h2)
    _ = (∑ p ∈ P, (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) * (∑ a ∈ U, f₁ a / (a.totient : ℝ)) * (∑ b ∈ U, f₂ b / (b.totient : ℝ)) := by
        rw [𝓓             , 𝓓             ]
    _ ≤ (2 / (D₀ : ℝ)) * (∑ a ∈ U, f₁ a / (a.totient : ℝ)) * (∑ b ∈ U, f₂ b / (b.totient : ℝ)) := by
        have hS1 : 0 ≤ ∑ a ∈ U, f₁ a / (a.totient : ℝ) := 𝓇                 fun _ _ => div_nonneg (hf₁_nn _) (𝒱               _)
        have hS2 : 0 ≤ ∑ b ∈ U, f₂ b / (b.totient : ℝ) := 𝓇                 fun _ _ => div_nonneg (hf₂_nn _) (𝒱               _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sum_inv_pred_sq_primes_le D₀ N hD) hS1) hS2

private lemma cop_fail_sum_le {K D₀ N m : ℕ} (hD : 4 ≤ D₀)
    (hK_primes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K)
    (w_fn : ℕ → ℝ) (hw_nn : ∀ n, 0 ≤ w_fn n)
    (hw_anti : ∀ a b, 1 ≤ a → a ≤ b → w_fn b ≤ w_fn a) :
    let U := (𝓅          1 N).filter (fun n => Squarefree n ∧ 𝒦           n K)
    ∑ u ∈ (𝒽                (fun _ : Fin m => U)).filter (fun u => ¬ Squarefree (∏ i : Fin m, u i)),
      ∏ i : Fin m, (w_fn (u i) / ((u i).totient : ℝ)) ≤
    ((m : ℝ) ^ 2 * (2 / (D₀ : ℝ))) * (∑ n ∈ U, w_fn n / (n.totient : ℝ)) ^ m := by
  intro U
  set Ω := 𝒽                (fun _ : Fin m => U)
  set pairs := (𝒯           : Finset (Fin m × Fin m)).filter (fun ij => ij.1 ≠ ij.2)
  have hcover : Ω.filter (fun u => ¬ Squarefree (∏ i : Fin m, u i)) ⊆
      pairs.biUnion (fun ij => Ω.filter (fun u => ¬ 𝒦           (u ij.1) (u ij.2))) := by
    intro u hu
    rw [𝒜                ] at hu
    have hu_pos : ∀ i : Fin m, 1 ≤ u i := fun i =>
      (𝒩.mp              (𝒜.mp                 ((𝒢.mp                    hu.1) i)).1).1
    have hu_sq : ∀ i : Fin m, Squarefree (u i) := fun i =>
      (𝒜.mp                 ((𝒢.mp                    hu.1) i)).2.1
    rw [squarefree_prod_iff 𝒯           u (fun i _ => hu_pos i)] at hu
    have hnot_pair : ¬ ∀ i j : Fin m, i ≠ j → 𝒦           (u i) (u j) := fun hall =>
      hu.2 ⟨fun i _ => hu_sq i, fun i _ j _ hij => hall i j hij⟩
    push Not at hnot_pair
    obtain ⟨i, j, hij, hnc⟩ := hnot_pair
    exact 𝔗.mpr                  ⟨(i, j), 𝒜.mpr                 ⟨𝒥               _, hij⟩,
      𝒜.mpr                 ⟨hu.1, hnc⟩⟩
  have h1 : ∑ u ∈ Ω.filter (fun u => ¬ Squarefree (∏ i : Fin m, u i)),
        ∏ i : Fin m, (w_fn (u i) / ((u i).totient : ℝ)) ≤
      ∑ ij ∈ pairs, ∑ u ∈ Ω.filter (fun u => ¬ 𝒦           (u ij.1) (u ij.2)),
        ∏ i : Fin m, (w_fn (u i) / ((u i).totient : ℝ)) :=
    (𝒬                                     hcover fun _ _ _ =>
      𝒿                  fun _ _ => div_nonneg (hw_nn _) (𝒱               _)).trans
      (sum_biUnion_le_of_nonneg pairs _ _ fun _ =>
        𝒿                  fun _ _ => div_nonneg (hw_nn _) (𝒱               _))
  have hpair_le : ∀ ij ∈ pairs,
      ∑ u ∈ Ω.filter (fun u => ¬ 𝒦           (u ij.1) (u ij.2)),
        ∏ i : Fin m, (w_fn (u i) / ((u i).totient : ℝ)) ≤
      (2 / (D₀ : ℝ)) * (∑ n ∈ U, w_fn n / (n.totient : ℝ)) ^ m := by
    intro ij hij
    have hne : ij.1 ≠ ij.2 := (𝒜.mp                 hij).2
    let rest : Finset (Fin m) := (𝒯.erase           ij.1).erase ij.2
    have hcard_rest : rest.card = m - 2 := by
      have h2 : ij.2 ∈ 𝒯.erase           ij.1 := 𝒵.mpr                ⟨hne.symm, 𝒥               _⟩
      rw [𝓔                        h2, 𝓔                        (𝒥               _), 𝓋               , 𝓜               ]
      omega
    have hm2 : 2 ≤ m := by
      have hlt1 := ij.1.2; have hlt2 := ij.2.2
      by_contra hlt; have hm1 : m ≤ 1 := by omega
      exact hne (Fin.ext (by omega))
    set Bad2 := (U ×ˢ U).filter (fun ab => ¬ 𝒦           ab.1 ab.2)
    set RestDom := 𝒽                (fun _ : ↥rest => U)
    have hbij : ∑ u ∈ Ω.filter (fun u => ¬ 𝒦           (u ij.1) (u ij.2)),
          ∏ i : Fin m, (w_fn (u i) / ((u i).totient : ℝ)) =
        ∑ x ∈ Bad2 ×ˢ RestDom,
          ((w_fn x.1.1 / (x.1.1.totient : ℝ)) * (w_fn x.1.2 / (x.1.2.totient : ℝ))) *
            ∏ k : ↥rest, (w_fn (x.2 k) / ((x.2 k).totient : ℝ)) := by
      refine 𝓫               (fun u => ((u ij.1, u ij.2), fun k : ↥rest => u k.1)) ?_ ?_ ?_ ?_
      · intro u hu
        rw [𝒜                ] at hu
        have huU := 𝒢.mp                    hu.1
        exact 𝓍.mpr                  ⟨𝒜.mpr                 ⟨𝓍.mpr                  ⟨huU ij.1, huU ij.2⟩, hu.2⟩,
          𝒢.mpr                    fun k => huU k.1⟩
      · intro u₁ _ u₂ _ heq
        have hfst := congrArg Prod.fst heq
        have hsnd := congrArg Prod.snd heq
        funext i
        by_cases hi1 : i = ij.1
        · subst hi1; exact congrArg Prod.fst hfst
        · by_cases hi2 : i = ij.2
          · subst hi2; exact congrArg Prod.snd hfst
          · exact congrFun hsnd ⟨i, 𝒵.mpr                ⟨hi2, 𝒵.mpr                ⟨hi1, 𝒥               _⟩⟩⟩
      · intro x hx
        rw [𝒹             , 𝓍                 , 𝒜                , 𝓍                 , 𝒢                   ] at hx
        let u : Fin m → ℕ := fun i =>
          if hi1 : i = ij.1 then x.1.1 else if hi2 : i = ij.2 then x.1.2
          else x.2 ⟨i, 𝒵.mpr                ⟨hi2, 𝒵.mpr                ⟨hi1, 𝒥               _⟩⟩⟩
        refine ⟨u, 𝒹.mpr              (𝒜.mpr                 ⟨𝒢.mpr                    fun i => ?_, ?_⟩), ?_⟩
        · dsimp only [u]; split_ifs; exact hx.1.1.1; exact hx.1.1.2; exact hx.2 _
        · dsimp only [u]; simp only [↓reduceDIte, hne.symm]; exact hx.1.2
        · refine Prod.ext (Prod.ext ?_ ?_) (funext fun k => ?_)
          · dsimp only [u]; simp
          · dsimp only [u]; simp [hne.symm]
          · dsimp only [u]
            have hk2 : k.1 ≠ ij.2 := (𝒵.mp                k.2).1
            have hk1 : k.1 ≠ ij.1 := (𝒵.mp                (𝒵.mp                k.2).2).1
            simp [hk1, hk2]
      · intro u _
        rw [← 𝓒                     𝒯           _ (𝒥               ij.1),
          ← 𝓒                     (𝒯.erase           ij.1) _ (𝒵.mpr                ⟨hne.symm, 𝒥               _⟩),
          ← mul_assoc]
        congr 1
        rw [𝔧                    , 𝔱                  rest (fun k => w_fn (u k) / ((u k).totient : ℝ))]
    rw [hbij, 𝔅                 ]
    dsimp only
    simp_rw [← 𝒾             ]
    rw [← 𝓓             ]
    have hrest_val : ∑ r' ∈ RestDom, ∏ k : ↥rest, (w_fn (r' k) / ((r' k).totient : ℝ)) =
        (∑ n ∈ U, w_fn n / (n.totient : ℝ)) ^ (m - 2) := by
      rw [← 𝓏                    (t := fun _ : ↥rest => U) (f := fun _ n => w_fn n / (n.totient : ℝ)),
        𝓩                , 𝓋               , 𝓼               , hcard_rest]
    rw [hrest_val]
    have hbad2 := shared_prime_sum_le (K := K) (D₀ := D₀) (N := N) hD hK_primes w_fn w_fn hw_nn hw_nn hw_anti hw_anti
    dsimp only at hbad2
    have hpow_m : (∑ n ∈ U, w_fn n / (n.totient : ℝ)) ^ m =
        (∑ n ∈ U, w_fn n / (n.totient : ℝ)) * (∑ n ∈ U, w_fn n / (n.totient : ℝ)) *
          (∑ n ∈ U, w_fn n / (n.totient : ℝ)) ^ (m - 2) := by
      have hm_eq : m = (m - 2) + 2 := by omega
      conv_lhs => rw [hm_eq]
      rw [pow_add, sq]; ring
    rw [hpow_m]
    have hnn_rest : 0 ≤ (∑ n ∈ U, w_fn n / (n.totient : ℝ)) ^ (m - 2) :=
      pow_nonneg (𝓇                 fun _ _ => div_nonneg (hw_nn _) (𝒱               _)) _
    have := mul_le_mul_of_nonneg_right hbad2 hnn_rest
    linarith
  have hcard_pairs : (pairs.card : ℝ) ≤ (m : ℝ) ^ 2 := by
    have hle : pairs.card ≤ (𝒯           : Finset (Fin m × Fin m)).card := 𝕲                     _ _
    have h2 : (𝒯           : Finset (Fin m × Fin m)).card = m ^ 2 := by simp [𝕓                , sq]
    exact_mod_cast hle.trans_eq h2
  calc _ ≤ ∑ _ij ∈ pairs, (2 / (D₀ : ℝ)) * (∑ n ∈ U, w_fn n / (n.totient : ℝ)) ^ m :=
        h1.trans (𝓉                 hpair_le)
    _ = (pairs.card : ℝ) * ((2 / (D₀ : ℝ)) * (∑ n ∈ U, w_fn n / (n.totient : ℝ)) ^ m) := by
        rw [𝔤               , nsmul_eq_mul]
    _ ≤ (m : ℝ) ^ 2 * ((2 / (D₀ : ℝ)) * (∑ n ∈ U, w_fn n / (n.totient : ℝ)) ^ m) :=
        mul_le_mul_of_nonneg_right hcard_pairs
          (mul_nonneg (by positivity) (pow_nonneg (𝓇                 fun _ _ => div_nonneg (hw_nn _) (𝒱               _)) _))
    _ = ((m : ℝ) ^ 2 * (2 / (D₀ : ℝ))) * (∑ n ∈ U, w_fn n / (n.totient : ℝ)) ^ m := by ring

private lemma r_rpow_quarter_le {r : ℕ} (hr16 : 16 ≤ r) :
    (r : ℝ) ^ (1 / 4 : ℝ) ≤ (r : ℝ) / 4 := by
  have hr_r : (16 : ℝ) ≤ r := by exact_mod_cast hr16
  have hr_pos : (0 : ℝ) < r := by linarith
  have hpow4 : ((r : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = (r : ℝ) := by
    rw [← 𝕸                , ← 𝕹             hr_pos.le]; norm_num
  have h4le : ((r : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ ((r : ℝ) / 4) ^ (4 : ℕ) := by
    rw [hpow4]
    have h1 : (16 : ℝ) ^ 3 ≤ (r : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hr_r 3
    have h2 : (r : ℝ) ^ 4 / 256 = (r : ℝ) * ((r : ℝ) ^ 3 / 256) := by ring
    have h3 : ((r : ℝ) / 4) ^ (4 : ℕ) = (r : ℝ) ^ 4 / 256 := by ring
    rw [h3, h2]; nlinarith
  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by linarith) h4le

private lemma selberg_Q1_eval {r K D₀ R : ℕ} (hr16 : 16 ≤ r) (hD : 6 ≤ D₀) (hDr : 4 * r ^ 2 ≤ D₀)
    (hR1 : 1 ≤ R) (hK_primes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K)
    {α_s : ℝ} (hα : 0 < α_s) (hR_eq : R = ⌊𝓊        ((r : ℝ) * α_s)⌋₊)
    {g : ℝ → ℝ} (hg01 : ∀ u, 0 ≤ g u ∧ g u ≤ 1)
    (hg_anti : AntitoneOn g (Set.Ici 0))
    (hg_supp : ∀ u, u < 0 ∨ (r : ℝ) ^ (1 / 4 : ℝ) ≤ u → g u = 0) :
    let M : ℝ := (r : ℝ) ^ (1 / 4 : ℝ)
    let U := (𝓅          1 ⌊𝓊        (M * α_s)⌋₊).filter (fun n => Squarefree n ∧ 𝒦           n K)
    let S2 := ∑ n ∈ U, (g (𝒪        (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ)
    let μ := (∑ n ∈ U, (𝒪        (n : ℝ) / α_s) * (g (𝒪        (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ)) / S2
    let σ2 := (∑ n ∈ U, (𝒪        (n : ℝ) / α_s) ^ 2 * (g (𝒪        (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ)) / S2
    0 < S2 → μ ≤ 1 / 3 → σ2 ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ) →
    let D := D_set r K R
    let y : (Fin r → ℕ) → ℝ := fun d => ∏ i : Fin r, g (𝒪        (d i : ℝ) / α_s)
    let lam : (Fin r → ℕ) → ℝ := fun d =>
      (𝒞                          (∏ i, d i) : ℝ) * ((∏ i, d i : ℕ) : ℝ) *
        ∑ w ∈ D.filter (fun w => ∀ i, d i ∣ w i), y w / ((∏ i, w i).totient : ℝ)
    |(∑ d ∈ D, ∑ e ∈ D,
        if (∀ i j : Fin r, i ≠ j → 𝒦           (d i) (e j)) then
          lam d * lam e / ((∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ)
        else 0) - S2 ^ r| ≤ (20 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 20 / √(r : ℝ)) * S2 ^ r := by
  intro M U S2 μ σ2 hS2 hμ hσ2 D y lam
  have hr_r : (16 : ℝ) ≤ r := by exact_mod_cast hr16
  have hr_pos : (0 : ℝ) < r := by linarith
  have hD0_rpos : (0 : ℝ) < D₀ := by exact_mod_cast (by omega : 0 < D₀)
  have hDr_r : 4 * (r : ℝ) ^ 2 ≤ D₀ := by exact_mod_cast hDr
  have hM_le_r4 : M ≤ (r : ℝ) / 4 := r_rpow_quarter_le hr16
  have hNmax_le_R : ⌊𝓊        (M * α_s)⌋₊ ≤ R := by
    rw [hR_eq]
    exact 𝕡              (𝔩.mpr               (mul_le_mul_of_nonneg_right (by linarith) hα.le))
  have hD_pos : ∀ d ∈ D, ∀ i : Fin r, 1 ≤ d i := fun d hd i =>
    (𝒩.mp              ((𝒢.mp                    (𝒜.mp                 hd).1) i)).1
  have hD_sqf : ∀ d ∈ D, Squarefree (∏ i, d i) := fun d hd => (𝒜.mp                 hd).2.1
  have hD_cop : ∀ d ∈ D, 𝒦           (∏ i, d i) K := fun d hd => (𝒜.mp                 hd).2.2.1
  have hD_le : ∀ d ∈ D, ∏ i, d i ≤ R := fun d hd => (𝒜.mp                 hd).2.2.2
  have hD_down : ∀ v ∈ D, ∀ d : Fin r → ℕ, (∀ i, 1 ≤ d i ∧ d i ∣ v i) → d ∈ D := by
    intro v hv d hd
    have hpd : (∏ i, d i) ∣ (∏ i, v i) := 𝓁                           _ _ fun i _ => (hd i).2
    have hv_p : 0 < ∏ i, v i := 𝓂               fun i _ => 𝓐                  𝓘               (hD_pos v hv i)
    have hd_p : 0 < ∏ i, d i := 𝓂               fun j _ => 𝓐                  𝓘               (hd j).1
    exact 𝒜.mpr                 ⟨𝒢.mpr                    fun i =>
      𝒩.mpr              ⟨(hd i).1, (𝒸             hd_p
        (𝒲                      d (𝒥               i))).trans ((𝒸             hv_p hpd).trans (hD_le v hv))⟩,
      (hD_sqf v hv).squarefree_of_dvd hpd, (hD_cop v hv).coprime_dvd_left hpd,
      (𝒸             hv_p hpd).trans (hD_le v hv)⟩
  have hy_nn : ∀ d ∈ D, 0 ≤ y d := fun d _ => 𝒿                  fun i _ => (hg01 _).1
  have hy_anti : ∀ u ∈ D, ∀ w ∈ D, (∀ i, u i ∣ w i) → y w ≤ y u := by
    intro u hu w hw huw
    apply 𝓽                   (fun i _ => (hg01 _).1)
    intro i _
    have hu1 : 1 ≤ u i := hD_pos u hu i
    have hw_ge : u i ≤ w i := 𝒸             (𝓐                  𝓘               (hD_pos w hw i)) (huw i)
    exact hg_anti (div_nonneg (𝓛               (by exact_mod_cast hu1)) hα.le)
      (div_nonneg (𝓛               (by exact_mod_cast (hD_pos w hw i))) hα.le)
      (div_le_div_of_nonneg_right (𝔨               (by exact_mod_cast hu1) (by exact_mod_cast hw_ge)) hα.le)
  have hg2_nat_anti : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      (g (𝒪        (b : ℝ) / α_s)) ^ 2 ≤ (g (𝒪        (a : ℝ) / α_s)) ^ 2 := fun a b ha hab =>
    pow_le_pow_left₀ (hg01 _).1 (hg_anti (div_nonneg (𝓛               (by exact_mod_cast ha)) hα.le)
      (div_nonneg (𝓛               (by exact_mod_cast (ha.trans hab))) hα.le)
      (div_le_div_of_nonneg_right (𝔨               (by exact_mod_cast ha) (by exact_mod_cast hab)) hα.le)) 2
  have hg_supp_nat : ∀ n : ℕ, 1 ≤ n → g (𝒪        (n : ℝ) / α_s) ≠ 0 → n ≤ ⌊𝓊        (M * α_s)⌋₊ := by
    intro n hn hne
    have hlt : 𝒪        (n : ℝ) / α_s < M := by
      by_contra hge; push Not at hge; exact hne (hg_supp _ (Or.inr hge))
    exact 𝔹            ((𝔀                      (by exact_mod_cast hn)).mp ((div_lt_iff₀ hα).mp hlt).le)
  set I1 : ℝ := ∑ u ∈ D, (y u) ^ 2 / ((∏ i, u i).totient : ℝ)
  have hdiag1 : |(∑ d ∈ D, ∑ e ∈ D,
        if (∀ i j : Fin r, i ≠ j → 𝒦           (d i) (e j)) then
          lam d * lam e / ((∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ)
        else 0) - I1| ≤ (4 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * I1 := by
    have hinv_raw := mobius_inversion_tuple D hD_pos hD_sqf hD_cop hD_down
      (fun n => (n : ℝ)) (fun n => (n.totient : ℝ))
      (fun n hsq _ => by exact_mod_cast 𝔁                  hsq.ne_zero)
      (fun n hsq _ => by exact_mod_cast 𝓸.mpr               (𝔁                  hsq.ne_zero)) y
    dsimp only at hinv_raw
    have hinv : ∀ v ∈ D, (𝒞                          (∏ i, v i) : ℝ) * ((∏ i, v i).totient : ℝ) *
        ∑ d ∈ D.filter (fun d => ∀ i, v i ∣ d i), lam d / ((∏ i, d i : ℕ) : ℝ) = y v :=
      fun v hv => by convert hinv_raw v hv
    have hbd := selberg_diag_bound hR1 D hD_pos hD_sqf hD_cop hD_le hD_down
      (fun n => (n : ℝ)) (fun n => (n.totient : ℝ)) (by simp) (by simp)
      (fun n hsq _ => by exact_mod_cast 𝔁                  hsq.ne_zero)
      (fun n hsq _ => by exact_mod_cast 𝓸.mpr               (𝔁                  hsq.ne_zero))
      (fun a b _ _ => by push_cast; rfl)
      (fun a b hsq _ => by rw [𝓮               (𝒶.mp                      hsq).1]; push_cast; rfl)
      (fun n _ _ => by exact_mod_cast (Nat.sum_totient n).symm)
      lam y 1 zero_le_one hy_nn hy_anti
      (fun v hv => by
        have hv' : (𝒞                          (∏ i, v i) : ℝ) * ((∏ i, v i).totient : ℝ) *
            ∑ d ∈ D.filter (fun d => ∀ i, v i ∣ d i), lam d / ((∏ i, d i : ℕ) : ℝ) = y v := hinv v hv
        convert (by rw [hv', one_mul, abs_of_nonneg (hy_nn v hv)] :
          |(𝒞                          (∏ i, v i) : ℝ) * ((∏ i, v i).totient : ℝ) *
            ∑ d ∈ D.filter (fun d => ∀ i, v i ∣ d i), lam d / ((∏ i, d i : ℕ) : ℝ)| ≤ 1 * y v))
    dsimp only at hbd
    have hdiag_eq : ∑ u ∈ D, ((𝒞                          (∏ i, u i) : ℝ) * ((∏ i, u i).totient : ℝ) *
        ∑ d ∈ D.filter (fun d => ∀ i, u i ∣ d i), lam d / ((∏ i, d i : ℕ) : ℝ)) ^ 2 / ((∏ i, u i).totient : ℝ) = I1 :=
      𝒰                rfl fun u hu => by rw [hinv u hu]
    have hbd' : |(∑ d ∈ D, ∑ e ∈ D,
          if (∀ i j : Fin r, i ≠ j → 𝒦           (d i) (e j)) then
            lam d * lam e / ((∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ)
          else 0) - I1| ≤
        1 ^ 2 * ((∑ n ∈ (𝓅          1 R).filter (fun n => Squarefree n ∧ 𝒦           n K),
          (1 : ℝ) / ((n.totient : ℝ) ^ 2)) ^ (𝒷            (Fin r) * (𝒷            (Fin r) - 1)) - 1) * I1 := by
      rw [← hdiag_eq]; convert hbd
    clear hbd; rename' hbd' => hbd
    have hcard_fin : 𝒷            (Fin r) * (𝒷            (Fin r) - 1) ≤ r ^ 2 := by
      rw [𝓜               ]; nlinarith [𝔐          r 1]
    have hS_sqf_le := sum_inv_totient_sq_le (K := K) (D₀ := D₀) (R := R) (by omega) hK_primes
    have hS_sqf_ge1 : (1 : ℝ) ≤ ∑ n ∈ (𝓅          1 R).filter (fun n => Squarefree n ∧ 𝒦           n K),
        (1 : ℝ) / ((n.totient : ℝ) ^ 2) := by
      have h1m : 1 ∈ (𝓅          1 R).filter (fun n => Squarefree n ∧ 𝒦           n K) :=
        𝒜.mpr                 ⟨𝒩.mpr              ⟨le_rfl, hR1⟩, squarefree_one, 𝓻                    K⟩
      exact (show (1 : ℝ) = (1 : ℝ) / (((1 : ℕ).totient : ℝ) ^ 2) by norm_num).trans_le
        (𝕐                    (f := fun n : ℕ => (1 : ℝ) / ((n.totient : ℝ) ^ 2))
          (fun _ _ => by positivity) h1m)
    have hpow_le : (∑ n ∈ (𝓅          1 R).filter (fun n => Squarefree n ∧ 𝒦           n K),
          (1 : ℝ) / ((n.totient : ℝ) ^ 2)) ^ (𝒷            (Fin r) * (𝒷            (Fin r) - 1)) - 1 ≤
        4 * (r : ℝ) ^ 2 / (D₀ : ℝ) := by
      have h1 : (∑ n ∈ (𝓅          1 R).filter (fun n => Squarefree n ∧ 𝒦           n K),
            (1 : ℝ) / ((n.totient : ℝ) ^ 2)) ^ (𝒷            (Fin r) * (𝒷            (Fin r) - 1)) - 1 ≤
          (𝓊        (2 / (D₀ : ℝ))) ^ (r ^ 2) - 1 := by
        have hp1 := pow_le_pow_right₀ hS_sqf_ge1 hcard_fin
        have hp2 := pow_le_pow_left₀ (by linarith) hS_sqf_le (r ^ 2)
        linarith
      have h2 : (𝓊        (2 / (D₀ : ℝ))) ^ (r ^ 2) = 𝓊        (2 * (r : ℝ) ^ 2 / (D₀ : ℝ)) := by
        rw [← 𝔦               ]; congr 1; push_cast; ring
      have ht1 : 2 * (r : ℝ) ^ 2 / (D₀ : ℝ) ≤ 1 := by rw [div_le_one hD0_rpos]; linarith
      have h3 := exp_sub_one_le_two_mul (t := 2 * (r : ℝ) ^ 2 / (D₀ : ℝ)) (by positivity) ht1
      have h4 : 2 * (2 * (r : ℝ) ^ 2 / (D₀ : ℝ)) = 4 * (r : ℝ) ^ 2 / (D₀ : ℝ) := by ring
      linarith
    have hI1_nn : 0 ≤ I1 := 𝓇                 fun _ _ => div_nonneg (sq_nonneg _) (𝒱               _)
    have hbd2 : 1 ^ 2 * ((∑ n ∈ (𝓅          1 R).filter (fun n => Squarefree n ∧ 𝒦           n K),
        (1 : ℝ) / ((n.totient : ℝ) ^ 2)) ^ (𝒷            (Fin r) * (𝒷            (Fin r) - 1)) - 1) * I1 ≤
        (4 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * I1 := by
      rw [one_pow, one_mul]; exact mul_le_mul_of_nonneg_right hpow_le hI1_nn
    exact hbd.trans hbd2
  set Ω := 𝒽                (fun _ : Fin r => U)
  have hI1_eq_sub : I1 = ∑ u ∈ Ω.filter (fun u => Squarefree (∏ i, u i) ∧ ∏ i, u i ≤ R),
      ∏ i : Fin r, ((g (𝒪        (u i : ℝ) / α_s)) ^ 2 / ((u i).totient : ℝ)) := by
    have hsub : Ω.filter (fun u => Squarefree (∏ i, u i) ∧ ∏ i, u i ≤ R) ⊆ D := by
      intro u hu
      rw [𝒜                ] at hu
      have huU := 𝒢.mp                    hu.1
      refine 𝒜.mpr                 ⟨𝒢.mpr                    fun i =>
        𝒩.mpr              ⟨(𝒩.mp              (𝒜.mp                 (huU i)).1).1,
          (𝒩.mp              (𝒜.mp                 (huU i)).1).2.trans hNmax_le_R⟩,
        hu.2.1, 𝓦.mpr                         fun i _ => (𝒜.mp                 (huU i)).2.2, hu.2.2⟩
    have hzero : ∀ u ∈ D, u ∉ Ω.filter (fun u => Squarefree (∏ i, u i) ∧ ∏ i, u i ≤ R) →
        (y u) ^ 2 / ((∏ i, u i).totient : ℝ) = 0 := by
      intro u hu hnot
      have hnotΩ : u ∉ Ω := fun hΩ => hnot (𝒜.mpr                 ⟨hΩ, hD_sqf u hu, hD_le u hu⟩)
      rw [𝒢                   ] at hnotΩ; push Not at hnotΩ
      obtain ⟨i, hi⟩ := hnotΩ
      have hgi0 : g (𝒪        (u i : ℝ) / α_s) = 0 := by
        by_contra hne
        exact hi (𝒜.mpr                 ⟨𝒩.mpr              ⟨hD_pos u hu i, hg_supp_nat (u i) (hD_pos u hu i) hne⟩,
          (hD_sqf u hu).squarefree_of_dvd (𝒲                      u (𝒥               i)),
          (hD_cop u hu).coprime_dvd_left (𝒲                      u (𝒥               i))⟩)
      have hy0 : y u = 0 := 𝓾                   (𝒥               i) hgi0
      rw [hy0]; simp
    dsimp only [I1]
    rw [← 𝔛                 hsub hzero]
    apply 𝒰                rfl; intro u hu
    have huD := hsub hu
    dsimp only [y]
    rw [totient_prod_of_squarefree 𝒯           u (fun i _ => hD_pos u huD i) (hD_sqf u huD),
      ← 𝓶              , 𝓲            , 𝓪                      ]
  have hΩ_sum : ∑ u ∈ Ω, ∏ i : Fin r, ((g (𝒪        (u i : ℝ) / α_s)) ^ 2 / ((u i).totient : ℝ)) = S2 ^ r := by
    rw [← 𝓏                    (t := fun _ : Fin r => U)
      (f := fun _ n => (g (𝒪        (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ)),
      𝓩                , 𝓋               , 𝓜               ]
  have hI1_le : I1 ≤ S2 ^ r := by
    rw [hI1_eq_sub, ← hΩ_sum]
    exact 𝒬                                     (𝓧                    _ _) fun _ _ _ =>
      𝒿                  fun _ _ => div_nonneg (sq_nonneg _) (𝒱               _)
  have hI1_gap : S2 ^ r - I1 ≤ (2 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 5 / √(r : ℝ)) * S2 ^ r := by
    rw [hI1_eq_sub, ← hΩ_sum]
    have hdiff : ∑ u ∈ Ω, ∏ i : Fin r, ((g (𝒪        (u i : ℝ) / α_s)) ^ 2 / ((u i).totient : ℝ)) -
        ∑ u ∈ Ω.filter (fun u => Squarefree (∏ i, u i) ∧ ∏ i, u i ≤ R),
          ∏ i : Fin r, ((g (𝒪        (u i : ℝ) / α_s)) ^ 2 / ((u i).totient : ℝ)) =
        ∑ u ∈ Ω.filter (fun u => ¬ (Squarefree (∏ i, u i) ∧ ∏ i, u i ≤ R)),
          ∏ i : Fin r, ((g (𝒪        (u i : ℝ) / α_s)) ^ 2 / ((u i).totient : ℝ)) := by
      have := 𝓭                                    Ω (fun u => Squarefree (∏ i, u i) ∧ ∏ i, u i ≤ R)
        (fun u => ∏ i : Fin r, ((g (𝒪        (u i : ℝ) / α_s)) ^ 2 / ((u i).totient : ℝ)))
      linarith
    rw [hdiff]
    have hsub_u : Ω.filter (fun u => ¬ (Squarefree (∏ i, u i) ∧ ∏ i, u i ≤ R)) ⊆
        Ω.filter (fun u => ¬ Squarefree (∏ i, u i)) ∪
          Ω.filter (fun u => (r : ℝ) < ∑ i : Fin r, 𝒪        (u i : ℝ) / α_s) := by
      intro u hu
      rw [𝒜                ] at hu
      rw [𝔂               , 𝒜                , 𝒜                ]
      by_cases hsq : Squarefree (∏ i, u i)
      · right; refine ⟨hu.1, ?_⟩
        have hgtR : R < ∏ i, u i := by by_contra hle; exact hu.2 ⟨hsq, by omega⟩
        rw [hR_eq] at hgtR
        have hexp_lt : 𝓊        ((r : ℝ) * α_s) < ((∏ i, u i : ℕ) : ℝ) :=
          (Nat.floor_lt (𝕟               _)).mp hgtR
        have hpos_i : ∀ i : Fin r, (u i : ℝ) ≠ 0 := fun i => by
          have h1 := (𝒩.mp              (𝒜.mp                 ((𝒢.mp                    hu.1) i)).1).1
          exact_mod_cast (by omega : u i ≠ 0)
        have hu_prod_pos : 0 < ∏ i, u i := 𝓂               fun i _ =>
          𝓐                  𝓘               (𝒩.mp              (𝒜.mp                 ((𝒢.mp                    hu.1) i)).1).1
        have hlog_gt : (r : ℝ) * α_s < ∑ i : Fin r, 𝒪        (u i : ℝ) := by
          rw [← 𝕌             (fun i _ => hpos_i i), ← 𝓲            ]
          exact (𝕺                      (by exact_mod_cast hu_prod_pos)).mpr hexp_lt
        rw [← 𝔫             , lt_div_iff₀ hα]; exact hlog_gt
      · left; exact ⟨hu.1, hsq⟩
    have hμ_eq : (∑ n ∈ U, (g (𝒪        (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ) * (𝒪        (n : ℝ) / α_s)) / S2 = μ := by
      dsimp only [μ]; congr 1; apply 𝒰                rfl; intro n _; ring
    have hσ_eq : (∑ n ∈ U, (g (𝒪        (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ) * (𝒪        (n : ℝ) / α_s) ^ 2) / S2 = σ2 := by
      dsimp only [σ2]; congr 1; apply 𝒰                rfl; intro n _; ring
    have hμ_lt : (r : ℝ) * ((∑ n ∈ U, (g (𝒪        (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ) * (𝒪        (n : ℝ) / α_s)) / S2) < (r : ℝ) := by
      rw [hμ_eq]; nlinarith
    have hcheb := discrete_chebyshev U
      (fun n => (g (𝒪        (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ))
      (fun n => 𝒪        (n : ℝ) / α_s)
      (fun _ _ => div_nonneg (sq_nonneg _) (𝒱               _))
      (fun n hn => div_nonneg (𝓛               (by exact_mod_cast (𝒩.mp              (𝒜.mp                 hn).1).1)) hα.le)
      r (r : ℝ) hS2 hμ_lt
    dsimp only at hcheb
    rw [hμ_eq, hσ_eq] at hcheb
    have hcheb_le : ((r : ℝ) * σ2 / ((r : ℝ) - (r : ℝ) * μ) ^ 2) * S2 ^ r ≤ (5 / √(r : ℝ)) * S2 ^ r :=
      mul_le_mul_of_nonneg_right (cheb_frac_le_Q1 hr16 hμ hσ2) (pow_nonneg hS2.le r)
    have hcop1 := cop_fail_sum_le (K := K) (D₀ := D₀) (N := ⌊𝓊        (M * α_s)⌋₊) (m := r)
      (by omega) hK_primes (fun n => (g (𝒪        (n : ℝ) / α_s)) ^ 2) (fun _ => sq_nonneg _) hg2_nat_anti
    dsimp only at hcop1
    have hun1 := 𝒬                                     hsub_u
      (f := fun u => ∏ i : Fin r, ((g (𝒪        (u i : ℝ) / α_s)) ^ 2 / ((u i).totient : ℝ)))
      fun _ _ _ => 𝒿                  fun _ _ => div_nonneg (sq_nonneg _) (𝒱               _)
    have hun2 := sum_union_le_of_nonneg
      (Ω.filter (fun u => ¬ Squarefree (∏ i, u i)))
      (Ω.filter (fun u => (r : ℝ) < ∑ i : Fin r, 𝒪        (u i : ℝ) / α_s))
      (fun u => ∏ i : Fin r, ((g (𝒪        (u i : ℝ) / α_s)) ^ 2 / ((u i).totient : ℝ)))
      fun _ => 𝒿                  fun _ _ => div_nonneg (sq_nonneg _) (𝒱               _)
    have hunion := hun1.trans hun2
    change ∑ u ∈ Ω.filter (fun u => ¬ Squarefree (∏ i, u i)),
        ∏ i : Fin r, ((g (𝒪        (u i : ℝ) / α_s)) ^ 2 / ((u i).totient : ℝ)) ≤
      ((r : ℝ) ^ 2 * (2 / (D₀ : ℝ))) * S2 ^ r at hcop1
    change ∑ u ∈ Ω.filter (fun u => (r : ℝ) < ∑ i : Fin r, 𝒪        (u i : ℝ) / α_s),
        ∏ i : Fin r, ((g (𝒪        (u i : ℝ) / α_s)) ^ 2 / ((u i).totient : ℝ)) ≤
      ((r : ℝ) * σ2 / ((r : ℝ) - (r : ℝ) * μ) ^ 2) * S2 ^ r at hcheb
    have hsum_r : ((r : ℝ) ^ 2 * (2 / (D₀ : ℝ))) * S2 ^ r + (5 / √(r : ℝ)) * S2 ^ r =
        (2 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 5 / √(r : ℝ)) * S2 ^ r := by ring
    rw [hΩ_sum]
    exact (hunion.trans (add_le_add hcop1 (hcheb.trans hcheb_le))).trans_eq hsum_r
  have hI1_abs : |I1 - S2 ^ r| ≤ (2 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 5 / √(r : ℝ)) * S2 ^ r :=
    abs_le.mpr ⟨by linarith, by linarith [show (0 : ℝ) ≤ (2 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 5 / √(r : ℝ)) * S2 ^ r by positivity]⟩
  have htri := abs_add_le
    ((∑ d ∈ D, ∑ e ∈ D, if (∀ i j : Fin r, i ≠ j → 𝒦           (d i) (e j)) then
        lam d * lam e / ((∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ) else 0) - I1) (I1 - S2 ^ r)
  rw [sub_add_sub_cancel] at htri
  have h4I1 : (4 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * I1 ≤ (4 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * S2 ^ r :=
    mul_le_mul_of_nonneg_left hI1_le (by positivity)
  have h5le : (5 : ℝ) / √(r : ℝ) ≤ 20 / √(r : ℝ) := div_le_div_of_nonneg_right (by norm_num) (𝕀                _)
  have h6le : 6 * (r : ℝ) ^ 2 / (D₀ : ℝ) ≤ 20 * (r : ℝ) ^ 2 / (D₀ : ℝ) :=
    div_le_div_of_nonneg_right (by nlinarith) hD0_rpos.le
  have hS2_pow_nn : 0 ≤ S2 ^ r := pow_nonneg hS2.le r
  have hsum6 : (4 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * S2 ^ r + (2 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 5 / √(r : ℝ)) * S2 ^ r =
      (6 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 5 / √(r : ℝ)) * S2 ^ r := by ring
  have hfinal : (6 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 5 / √(r : ℝ)) * S2 ^ r ≤
      (20 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 20 / √(r : ℝ)) * S2 ^ r :=
    mul_le_mul_of_nonneg_right (by linarith) hS2_pow_nn
  linarith [htri, hdiag1, hI1_abs, h4I1, hsum6, hfinal]

private lemma selberg_Q2_diag_approx {r K D₀ R : ℕ} (hr16 : 16 ≤ r) (hD : 6 ≤ D₀) (hDr : 4 * r ^ 2 ≤ D₀)
    (hR1 : 1 ≤ R) (hK_primes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K) (i₀ : Fin r)
    (y : (Fin r → ℕ) → ℝ)
    (hy_nn : ∀ d ∈ D_set r K R, 0 ≤ y d)
    (hy_anti : ∀ u ∈ D_set r K R, ∀ w ∈ D_set r K R, (∀ i, u i ∣ w i) → y w ≤ y u) :
    let D := D_set r K R
    let lam : (Fin r → ℕ) → ℝ := fun d =>
      (𝒞                          (∏ i, d i) : ℝ) * ((∏ i, d i : ℕ) : ℝ) *
        ∑ w ∈ D.filter (fun w => ∀ i, d i ∣ w i), y w / ((∏ i, w i).totient : ℝ)
    let Z : ({i : Fin r // i ≠ i₀} → ℕ) → ℝ := fun v =>
      ∑ w0 ∈ (𝓅          1 R).filter (fun w0 => embedTuple i₀ v w0 ∈ D),
        y (embedTuple i₀ v w0) / (w0.totient : ℝ)
    let S_Z2 := ∑ u ∈ D0_set K R i₀, (Z u) ^ 2 / ((∏ i, u i).totient : ℝ)
    |(∑ d ∈ D.filter (fun d => d i₀ = 1), ∑ e ∈ D.filter (fun e => e i₀ = 1),
        if (∀ i j : Fin r, i ≠ j → 𝒦           (d i) (e j)) then
          lam d * lam e / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ)
        else 0) - S_Z2| ≤ (108 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * S_Z2 := by
  intro D lam Z S_Z2
  let ι₀ := {i : Fin r // i ≠ i₀}
  set D0 := D0_set K R i₀
  have hr_r : (16 : ℝ) ≤ r := by exact_mod_cast hr16
  have hD0_rpos : (0 : ℝ) < D₀ := by exact_mod_cast (by omega : 0 < D₀)
  have hDr_r : 4 * (r : ℝ) ^ 2 ≤ D₀ := by exact_mod_cast hDr
  have hcard_ι₀ : 𝒷            ι₀ = r - 1 := by
    have h1 : 𝒷            {i : Fin r // i ≠ i₀} = (𝒯.erase           i₀).card := by
      rw [← 𝓼               ]; apply 𝔓                 
      exact {
        toFun := fun x => ⟨x.1, 𝒵.mpr                ⟨x.2, 𝒥               _⟩⟩
        invFun := fun x => ⟨x.1, (𝒵.mp                x.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }
    rw [h1, 𝓔                        (𝒥               i₀), 𝓋               , 𝓜               ]
  have hD_pos : ∀ d ∈ D, ∀ i : Fin r, 1 ≤ d i := fun d hd i =>
    (𝒩.mp              ((𝒢.mp                    (𝒜.mp                 hd).1) i)).1
  have hD_sqf : ∀ d ∈ D, Squarefree (∏ i, d i) := fun d hd => (𝒜.mp                 hd).2.1
  have hD_cop : ∀ d ∈ D, 𝒦           (∏ i, d i) K := fun d hd => (𝒜.mp                 hd).2.2.1
  have hD_le : ∀ d ∈ D, ∏ i, d i ≤ R := fun d hd => (𝒜.mp                 hd).2.2.2
  have hD_down : ∀ v ∈ D, ∀ d : Fin r → ℕ, (∀ i, 1 ≤ d i ∧ d i ∣ v i) → d ∈ D := by
    intro v hv d hd
    have hpd : (∏ i, d i) ∣ (∏ i, v i) := 𝓁                           _ _ fun i _ => (hd i).2
    have hv_p : 0 < ∏ i, v i := 𝓂               fun i _ => 𝓐                  𝓘               (hD_pos v hv i)
    have hd_p : 0 < ∏ i, d i := 𝓂               fun j _ => 𝓐                  𝓘               (hd j).1
    exact 𝒜.mpr                 ⟨𝒢.mpr                    fun i =>
      𝒩.mpr              ⟨(hd i).1, (𝒸             hd_p
        (𝒲                      d (𝒥               i))).trans ((𝒸             hv_p hpd).trans (hD_le v hv))⟩,
      (hD_sqf v hv).squarefree_of_dvd hpd, (hD_cop v hv).coprime_dvd_left hpd,
      (𝒸             hv_p hpd).trans (hD_le v hv)⟩
  have hD0_pos : ∀ v ∈ D0, ∀ i : ι₀, 1 ≤ v i := fun v hv i =>
    (𝒩.mp              ((𝒢.mp                    (𝒜.mp                 hv).1) i)).1
  have hD0_sqf : ∀ v ∈ D0, Squarefree (∏ i, v i) := fun v hv => (𝒜.mp                 hv).2.1
  have hD0_cop : ∀ v ∈ D0, 𝒦           (∏ i, v i) K := fun v hv => (𝒜.mp                 hv).2.2.1
  have hD0_le : ∀ v ∈ D0, ∏ i, v i ≤ R := fun v hv => (𝒜.mp                 hv).2.2.2
  have hD0_down : ∀ v ∈ D0, ∀ d : ι₀ → ℕ, (∀ i, 1 ≤ d i ∧ d i ∣ v i) → d ∈ D0 := by
    intro v hv d hd
    have hpd : (∏ i, d i) ∣ (∏ i, v i) := 𝓁                           _ _ fun i _ => (hd i).2
    have hv_p : 0 < ∏ i, v i := 𝓂               fun i _ => 𝓐                  𝓘               (hD0_pos v hv i)
    have hd_p : 0 < ∏ i, d i := 𝓂               fun j _ => 𝓐                  𝓘               (hd j).1
    exact 𝒜.mpr                 ⟨𝒢.mpr                    fun i =>
      𝒩.mpr              ⟨(hd i).1, (𝒸             hd_p
        (𝒲                      d (𝒥               i))).trans ((𝒸             hv_p hpd).trans (hD0_le v hv))⟩,
      (hD0_sqf v hv).squarefree_of_dvd hpd, (hD0_cop v hv).coprime_dvd_left hpd,
      (𝒸             hv_p hpd).trans (hD0_le v hv)⟩
  let lam0 : (ι₀ → ℕ) → ℝ := fun d => lam (embedTuple i₀ d 1)
  have hQ2_rew : (∑ d ∈ D.filter (fun d => d i₀ = 1), ∑ e ∈ D.filter (fun e => e i₀ = 1),
        if (∀ i j : Fin r, i ≠ j → 𝒦           (d i) (e j)) then
          lam d * lam e / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ)
        else 0) =
      ∑ d ∈ D0, ∑ e ∈ D0,
        if (∀ i j : ι₀, i ≠ j → 𝒦           (d i) (e j)) then
          lam0 d * lam0 e / ((∏ i : ι₀, Nat.lcm (d i) (e i)).totient : ℝ)
        else 0 := by
    have hbij_D0 : ∀ F : (Fin r → ℕ) → ℝ,
        ∑ d ∈ D.filter (fun d => d i₀ = 1), F d = ∑ d ∈ D0, F (embedTuple i₀ d 1) := by
      intro F; symm
      refine 𝓫               (fun d => embedTuple i₀ d 1) ?_ ?_ ?_ ?_
      · intro d hd
        refine 𝒜.mpr                 ⟨𝒜.mpr                 ⟨𝒢.mpr                    fun i => ?_, ?_, ?_, ?_⟩, ?_⟩
        · dsimp only [embedTuple]; split_ifs with h
          · exact 𝒩.mpr              ⟨le_rfl, hR1⟩
          · exact (𝒢.mp                    (𝒜.mp                 hd).1) ⟨i, h⟩
        · rw [prod_embedTuple, one_mul]; exact hD0_sqf d hd
        · rw [prod_embedTuple, one_mul]; exact hD0_cop d hd
        · rw [prod_embedTuple, one_mul]; exact hD0_le d hd
        · simp [embedTuple]
      · intro d₁ _ d₂ _ heq; funext i; have := congrFun heq i.1; simpa [embedTuple, i.2] using this
      · intro d hd
        rw [𝒹             , 𝒜                ] at hd
        let v : ι₀ → ℕ := fun i => d i.1
        have hv_eq : embedTuple i₀ v 1 = d := by
          funext i; dsimp only [embedTuple, v]; split_ifs with h; exact h ▸ hd.2.symm; rfl
        refine ⟨v, 𝒹.mpr              (𝒜.mpr                 ⟨𝒢.mpr                    fun i =>
          (𝒢.mp                    (𝒜.mp                 hd.1).1) i.1, ?_, ?_, ?_⟩), hv_eq⟩
        · have h1 := hD_sqf d hd.1; rw [← hv_eq, prod_embedTuple, one_mul] at h1; exact h1
        · have h1 := hD_cop d hd.1; rw [← hv_eq, prod_embedTuple, one_mul] at h1; exact h1
        · have h1 := hD_le d hd.1; rw [← hv_eq, prod_embedTuple, one_mul] at h1; exact h1
      · intro _ _; rfl
    rw [hbij_D0]; apply 𝒰                rfl; intro d _
    rw [hbij_D0]; apply 𝒰                rfl; intro e _
    have hiff_cop : (∀ i j : Fin r, i ≠ j → 𝒦           (embedTuple i₀ d 1 i) (embedTuple i₀ e 1 j)) ↔
        (∀ i j : ι₀, i ≠ j → 𝒦           (d i) (e j)) := by
      constructor
      · intro h i j hij; simpa [embedTuple, i.2, j.2] using h i.1 j.1 (fun heq => hij (Subtype.ext heq))
      · intro h i j hij
        dsimp only [embedTuple]
        by_cases hi : i = i₀ <;> by_cases hj : j = i₀ <;> simp only [hi, hj, ↓reduceDIte]
        · exact 𝓻                    _
        · exact 𝓻                    _
        · exact Nat.coprime_one_right _
        · exact h ⟨i, hi⟩ ⟨j, hj⟩ (fun heq => hij (congrArg Subtype.val heq))
    have hlcm_eq : (∏ i : Fin r, Nat.lcm (embedTuple i₀ d 1 i) (embedTuple i₀ e 1 i)) =
        ∏ i : ι₀, Nat.lcm (d i) (e i) := by
      have hrew : (fun i : Fin r => Nat.lcm (embedTuple i₀ d 1 i) (embedTuple i₀ e 1 i)) =
          embedTuple i₀ (fun i : ι₀ => Nat.lcm (d i) (e i)) 1 := by
        funext i; dsimp only [embedTuple]; split_ifs <;> simp
      rw [hrew, prod_embedTuple, one_mul]
    simp only [hiff_cop, hlcm_eq, lam0]
  rw [hQ2_rew]
  let z : (ι₀ → ℕ) → ℝ := fun v =>
    (𝒞                          (∏ i, v i) : ℝ) * (phi2 (∏ i, v i) : ℝ) *
      ∑ d ∈ D0.filter (fun d => ∀ i, v i ∣ d i), lam0 d / ((∏ i, d i).totient : ℝ)
  have hZ_nn : ∀ v ∈ D0, 0 ≤ Z v := fun v _ =>
    𝓇                 fun w0 hw0 => div_nonneg (hy_nn _ (𝒜.mp                 hw0).2) (𝒱               _)
  have hZ_anti : ∀ u ∈ D0, ∀ v ∈ D0, (∀ i, u i ∣ v i) → Z v ≤ Z u := by
    intro u hu v hv huv
    dsimp only [Z]
    have hsub : (𝓅          1 R).filter (fun w0 => embedTuple i₀ v w0 ∈ D) ⊆
        (𝓅          1 R).filter (fun w0 => embedTuple i₀ u w0 ∈ D) := by
      intro w0 hw0
      rw [𝒜                ] at hw0 ⊢
      refine ⟨hw0.1, hD_down _ hw0.2 _ fun i => ?_⟩
      dsimp only [embedTuple]; split_ifs with h
      · exact ⟨(𝒩.mp              hw0.1).1, dvd_refl _⟩
      · exact ⟨hD0_pos u hu ⟨i, h⟩, huv ⟨i, h⟩⟩
    refine (𝓉                 fun w0 hw0 => div_le_div_of_nonneg_right
      (hy_anti _ (𝒜.mp                 (hsub hw0)).2 _ (𝒜.mp                 hw0).2 fun i => by
        dsimp only [embedTuple]; split_ifs with h; exact dvd_refl _; exact huv ⟨i, h⟩) (𝒱               _)).trans
      (𝒬                                     hsub fun w0 hw0 _ =>
        div_nonneg (hy_nn _ (𝒜.mp                 hw0).2) (𝒱               _))
  have hz_err : ∀ v ∈ D0, |z v - Z v| ≤ (6 * (r : ℝ) / (D₀ : ℝ)) * Z v := by
    intro v hv
    have hzv := z_wt_approx_Z_wt (by omega) hR1 hK_primes i₀ y hy_nn hy_anti v hv
    dsimp only at hzv
    have hr1_le : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast 𝔐          r 1
    have ht1 : 2 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ) ≤ 1 := by rw [div_le_one hD0_rpos]; nlinarith
    have hexp := exp_sub_one_le_two_mul (t := 2 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) (by positivity) ht1
    have hbound : 2 / (D₀ : ℝ) + (𝓊        (2 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) - 1) ≤ 6 * (r : ℝ) / (D₀ : ℝ) := by
      have h1 : 2 / (D₀ : ℝ) ≤ 2 * (r : ℝ) / (D₀ : ℝ) := div_le_div_of_nonneg_right (by linarith) hD0_rpos.le
      have h2 : 2 * (2 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) ≤ 4 * (r : ℝ) / (D₀ : ℝ) := by
        rw [show 2 * (2 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) = 4 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith) hD0_rpos.le
      have hsum6 : 2 * (r : ℝ) / (D₀ : ℝ) + 4 * (r : ℝ) / (D₀ : ℝ) = 6 * (r : ℝ) / (D₀ : ℝ) := by ring
      linarith
    exact hzv.trans (mul_le_mul_of_nonneg_right hbound (hZ_nn v hv))
  have hz_le2 : ∀ v ∈ D0, |z v| ≤ 2 * Z v := by
    intro v hv
    have h6r : 6 * (r : ℝ) / (D₀ : ℝ) ≤ 1 := by rw [div_le_one hD0_rpos]; nlinarith
    have h1 := (abs_sub_abs_le_abs_sub (z v) (Z v)).trans (hz_err v hv)
    rw [abs_of_nonneg (hZ_nn v hv)] at h1
    nlinarith [hZ_nn v hv]
  set S_z2 := ∑ u ∈ D0, (z u) ^ 2 / (phi2 (∏ i, u i) : ℝ)
  set S_Z2_phi2 := ∑ u ∈ D0, (Z u) ^ 2 / (phi2 (∏ i, u i) : ℝ)
  have hodd_K : ∀ n, Squarefree n → 𝒦           n K → ∀ p ∈ n.primeFactors, 3 ≤ p := by
    intro n _ hcop p hp
    have hpp := 𝒳                             hp
    by_contra hlt
    have := 𝔡           (𝓑                           hp) (hK_primes p hpp (by omega))
    rw [hcop.gcd_eq_one] at this; exact hpp.not_dvd_one this
  have hdiag2 : |(∑ d ∈ D0, ∑ e ∈ D0,
        if (∀ i j : ι₀, i ≠ j → 𝒦           (d i) (e j)) then
          lam0 d * lam0 e / ((∏ i : ι₀, Nat.lcm (d i) (e i)).totient : ℝ)
        else 0) - S_z2| ≤ (32 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * S_Z2_phi2 := by
    have hbd := selberg_diag_bound hR1 D0 hD0_pos hD0_sqf hD0_cop hD0_le hD0_down
      (fun n => (n.totient : ℝ)) (fun n => (phi2 n : ℝ)) (by simp) (by simp [phi2_one])
      (fun n hsq _ => by exact_mod_cast 𝓸.mpr               (𝔁                  hsq.ne_zero))
      (fun n hsq hcop => by exact_mod_cast phi2_pos (hodd_K n hsq hcop))
      (fun a b hsq _ => by rw [𝓮               (𝒶.mp                      hsq).1]; push_cast; rfl)
      (fun a b hsq _ => by
        rw [phi2_mul_of_coprime (𝒶.mp                      hsq).2.1.ne_zero
          (𝒶.mp                      hsq).2.2.ne_zero (𝒶.mp                      hsq).1]; push_cast; rfl)
      (fun n hsq hcop => by exact_mod_cast (sum_divisors_phi2 hsq (hodd_K n hsq hcop)).symm)
      lam0 Z 2 (by norm_num) hZ_nn hZ_anti hz_le2
    dsimp only at hbd
    have hcard_le : 𝒷            ι₀ * (𝒷            ι₀ - 1) ≤ r ^ 2 := by
      rw [hcard_ι₀]; nlinarith [𝔐          r 1, 𝔐          (r - 1) 1]
    have hS_phi2_le := sum_inv_phi2_sq_le (K := K) (D₀ := D₀) (R := R) hD hK_primes
    have hS_phi2_ge1 : (1 : ℝ) ≤ ∑ n ∈ (𝓅          1 R).filter (fun n => Squarefree n ∧ 𝒦           n K),
        (1 : ℝ) / ((phi2 n : ℝ) ^ 2) := by
      have h1m : 1 ∈ (𝓅          1 R).filter (fun n => Squarefree n ∧ 𝒦           n K) :=
        𝒜.mpr                 ⟨𝒩.mpr              ⟨le_rfl, hR1⟩, squarefree_one, 𝓻                    K⟩
      exact (show (1 : ℝ) = (1 : ℝ) / ((phi2 1 : ℝ) ^ 2) by rw [phi2_one]; norm_num).trans_le
        (𝕐                    (f := fun n : ℕ => (1 : ℝ) / ((phi2 n : ℝ) ^ 2))
          (fun _ _ => by positivity) h1m)
    have hpow_le : (∑ n ∈ (𝓅          1 R).filter (fun n => Squarefree n ∧ 𝒦           n K),
          (1 : ℝ) / ((phi2 n : ℝ) ^ 2)) ^ (𝒷            ι₀ * (𝒷            ι₀ - 1)) - 1 ≤
        8 * (r : ℝ) ^ 2 / (D₀ : ℝ) := by
      have h1 : (∑ n ∈ (𝓅          1 R).filter (fun n => Squarefree n ∧ 𝒦           n K),
            (1 : ℝ) / ((phi2 n : ℝ) ^ 2)) ^ (𝒷            ι₀ * (𝒷            ι₀ - 1)) - 1 ≤
          (𝓊        (4 / (D₀ : ℝ))) ^ (r ^ 2) - 1 := by
        have hp1 := pow_le_pow_right₀ hS_phi2_ge1 hcard_le
        have hp2 := pow_le_pow_left₀ (by linarith) hS_phi2_le (r ^ 2)
        linarith
      have h2 : (𝓊        (4 / (D₀ : ℝ))) ^ (r ^ 2) = 𝓊        (4 * (r : ℝ) ^ 2 / (D₀ : ℝ)) := by
        rw [← 𝔦               ]; congr 1; push_cast; ring
      have ht1 : 4 * (r : ℝ) ^ 2 / (D₀ : ℝ) ≤ 1 := by rw [div_le_one hD0_rpos]; exact hDr_r
      have h3 := exp_sub_one_le_two_mul (t := 4 * (r : ℝ) ^ 2 / (D₀ : ℝ)) (by positivity) ht1
      have h4 : 2 * (4 * (r : ℝ) ^ 2 / (D₀ : ℝ)) = 8 * (r : ℝ) ^ 2 / (D₀ : ℝ) := by ring
      linarith
    have hSZ2_nn : 0 ≤ S_Z2_phi2 := 𝓇                 fun _ _ => div_nonneg (sq_nonneg _) (𝒱               _)
    have h4 : (2 : ℝ) ^ 2 * (8 * (r : ℝ) ^ 2 / (D₀ : ℝ)) = 32 * (r : ℝ) ^ 2 / (D₀ : ℝ) := by ring
    exact hbd.trans (by rw [← h4]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hSZ2_nn)
  have hz_to_Z : |S_z2 - S_Z2_phi2| ≤ (18 * (r : ℝ) / (D₀ : ℝ)) * S_Z2_phi2 := by
    dsimp only [S_z2, S_Z2_phi2]
    rw [← 𝓿                     , 𝒾             ]
    refine (𝔙                         _ _).trans (𝓉                 fun u hu => ?_)
    have hden_abs : |(phi2 (∏ i, u i) : ℝ)| = (phi2 (∏ i, u i) : ℝ) := abs_of_nonneg (𝒱               _)
    rw [← sub_div, abs_div, hden_abs,
      show (z u) ^ 2 - (Z u) ^ 2 = (z u - Z u) * (z u + Z u) by ring, abs_mul]
    have hsum_le : |z u + Z u| ≤ 3 * Z u := by
      calc |z u + Z u| ≤ |z u| + |Z u| := abs_add_le _ _
        _ ≤ 2 * Z u + Z u := by rw [abs_of_nonneg (hZ_nn u hu)]; linarith [hz_le2 u hu]
        _ = 3 * Z u := by ring
    have hmul : |z u - Z u| * |z u + Z u| ≤ (18 * (r : ℝ) / (D₀ : ℝ)) * (Z u) ^ 2 := by
      have h1 := mul_le_mul (hz_err u hu) hsum_le (abs_nonneg _) (mul_nonneg (by positivity) (hZ_nn u hu))
      linarith [show (6 * (r : ℝ) / (D₀ : ℝ)) * Z u * (3 * Z u) = (18 * (r : ℝ) / (D₀ : ℝ)) * (Z u) ^ 2 by ring]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hmul (𝒱               _)
  have hphi2_bds := inv_phi2_sum_approx hD hR1 hK_primes i₀ Z hZ_nn hZ_anti
  dsimp only at hphi2_bds
  have hphi2_exp : 𝓊        (4 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) ≤ 1 + 8 * (r : ℝ) / (D₀ : ℝ) := by
    have hr1_le : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast 𝔐          r 1
    have ht1 : 4 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ) ≤ 1 := by rw [div_le_one hD0_rpos]; nlinarith
    have h1 := exp_sub_one_le_two_mul (t := 4 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) (by positivity) ht1
    have h2 : 2 * (4 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) ≤ 8 * (r : ℝ) / (D₀ : ℝ) := by
      rw [show 2 * (4 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) = 8 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith) hD0_rpos.le
    linarith
  have hSZ2_nn : 0 ≤ S_Z2 := 𝓇                 fun _ _ => div_nonneg (sq_nonneg _) (𝒱               _)
  have hSZ2_phi2_le : S_Z2_phi2 ≤ 2 * S_Z2 := by
    have h8r : 8 * (r : ℝ) / (D₀ : ℝ) ≤ 1 := by rw [div_le_one hD0_rpos]; nlinarith
    exact hphi2_bds.2.trans (mul_le_mul_of_nonneg_right (by linarith) hSZ2_nn)
  have h1_bd : |(∑ d ∈ D0, ∑ e ∈ D0, if (∀ i j : ι₀, i ≠ j → 𝒦           (d i) (e j)) then
        lam0 d * lam0 e / ((∏ i : ι₀, Nat.lcm (d i) (e i)).totient : ℝ) else 0) - S_z2| ≤
      (64 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * S_Z2 := by
    have hmul := mul_le_mul_of_nonneg_left hSZ2_phi2_le (show (0 : ℝ) ≤ 32 * (r : ℝ) ^ 2 / (D₀ : ℝ) by positivity)
    have h64 : (32 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * (2 * S_Z2) = (64 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * S_Z2 := by ring
    exact hdiag2.trans (hmul.trans_eq h64)
  have h2_bd : |S_z2 - S_Z2_phi2| ≤ (36 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * S_Z2 := by
    have hr_le : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
    have h36 : (18 * (r : ℝ) / (D₀ : ℝ)) * (2 * S_Z2) ≤ (36 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * S_Z2 := by
      rw [show (18 * (r : ℝ) / (D₀ : ℝ)) * (2 * S_Z2) = (36 * (r : ℝ) / (D₀ : ℝ)) * S_Z2 by ring]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hD0_rpos.le) hSZ2_nn
    exact (hz_to_Z.trans (mul_le_mul_of_nonneg_left hSZ2_phi2_le (by positivity))).trans h36
  have h3_bd : |S_Z2_phi2 - S_Z2| ≤ (8 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * S_Z2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hphi2_bds.1)]
    have hle : S_Z2_phi2 - S_Z2 ≤ (8 * (r : ℝ) / (D₀ : ℝ)) * S_Z2 := by
      have := hphi2_bds.2.trans (mul_le_mul_of_nonneg_right hphi2_exp hSZ2_nn); linarith
    have hr_le : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
    exact hle.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hD0_rpos.le) hSZ2_nn)
  have htri1 := abs_add_le
    ((∑ d ∈ D0, ∑ e ∈ D0, if (∀ i j : ι₀, i ≠ j → 𝒦           (d i) (e j)) then
        lam0 d * lam0 e / ((∏ i : ι₀, Nat.lcm (d i) (e i)).totient : ℝ) else 0) - S_z2) (S_z2 - S_Z2)
  rw [sub_add_sub_cancel] at htri1
  have htri2 := abs_add_le (S_z2 - S_Z2_phi2) (S_Z2_phi2 - S_Z2)
  rw [sub_add_sub_cancel] at htri2
  have hsum108 : (64 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * S_Z2 + (36 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * S_Z2 +
      (8 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * S_Z2 = (108 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * S_Z2 := by ring
  linarith [htri1, htri2, h1_bd, h2_bd, h3_bd, hsum108]

private lemma selberg_Q2_decouple {r K D₀ R : ℕ} (hr16 : 16 ≤ r) (hD : 6 ≤ D₀) (_hDr : 4 * r ^ 2 ≤ D₀)
    (hK_primes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K)
    {α_s : ℝ} (hα : 0 < α_s) (hR_eq : R = ⌊𝓊        ((r : ℝ) * α_s)⌋₊)
    {g : ℝ → ℝ} (hg01 : ∀ u, 0 ≤ g u ∧ g u ≤ 1)
    (hg_anti : AntitoneOn g (Set.Ici 0))
    (hg_supp : ∀ u, u < 0 ∨ (r : ℝ) ^ (1 / 4 : ℝ) ≤ u → g u = 0)
    (i₀ : Fin r) :
    let M : ℝ := (r : ℝ) ^ (1 / 4 : ℝ)
    let U := (𝓅          1 ⌊𝓊        (M * α_s)⌋₊).filter (fun n => Squarefree n ∧ 𝒦           n K)
    let S2 := ∑ n ∈ U, (g (𝒪        (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ)
    let S1 := ∑ n ∈ U, g (𝒪        (n : ℝ) / α_s) / (n.totient : ℝ)
    let μ := (∑ n ∈ U, (𝒪        (n : ℝ) / α_s) * (g (𝒪        (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ)) / S2
    let σ2 := (∑ n ∈ U, (𝒪        (n : ℝ) / α_s) ^ 2 * (g (𝒪        (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ)) / S2
    0 < S2 → 0 < S1 → μ ≤ 1 / 3 → σ2 ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ) →
    let D := D_set r K R
    let y : (Fin r → ℕ) → ℝ := fun d => ∏ i : Fin r, g (𝒪        (d i : ℝ) / α_s)
    let Z : ({i : Fin r // i ≠ i₀} → ℕ) → ℝ := fun v =>
      ∑ w0 ∈ (𝓅          1 R).filter (fun w0 => embedTuple i₀ v w0 ∈ D),
        y (embedTuple i₀ v w0) / (w0.totient : ℝ)
    let S_Z2 := ∑ u ∈ D0_set K R i₀, (Z u) ^ 2 / ((∏ i, u i).totient : ℝ)
    S_Z2 ≤ S2 ^ (r - 1) * S1 ^ 2 ∧
    S2 ^ (r - 1) * S1 ^ 2 - S_Z2 ≤ (6 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 18 / √(r : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) := by
  intro M U S2 S1 μ σ2 hS2 hS1 hμ hσ2 D y Z S_Z2
  let ι₀ := {i : Fin r // i ≠ i₀}
  set D0 := D0_set K R i₀
  have hr_r : (16 : ℝ) ≤ r := by exact_mod_cast hr16
  have hr_pos : (0 : ℝ) < r := by linarith
  have hD_pos : (0 : ℝ) < D₀ := by exact_mod_cast (by omega : 0 < D₀)
  have hM_le_r4 : M ≤ (r : ℝ) / 4 := r_rpow_quarter_le hr16
  have hNmax_le_R : ⌊𝓊        (M * α_s)⌋₊ ≤ R := by
    rw [hR_eq]
    exact 𝕡              (𝔩.mpr               (mul_le_mul_of_nonneg_right (by linarith) hα.le))
  have hcard_ι₀ : 𝒷            ι₀ = r - 1 := by
    have h1 : 𝒷            {i : Fin r // i ≠ i₀} = (𝒯.erase           i₀).card := by
      rw [← 𝓼               ]; apply 𝔓                 
      exact {
        toFun := fun x => ⟨x.1, 𝒵.mpr                ⟨x.2, 𝒥               _⟩⟩
        invFun := fun x => ⟨x.1, (𝒵.mp                x.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }
    rw [h1, 𝓔                        (𝒥               i₀), 𝓋               , 𝓜               ]
  have hD_sqf : ∀ d ∈ D, Squarefree (∏ i, d i) := fun d hd => (𝒜.mp                 hd).2.1
  have hD_cop : ∀ d ∈ D, 𝒦           (∏ i, d i) K := fun d hd => (𝒜.mp                 hd).2.2.1
  have hD_le : ∀ d ∈ D, ∏ i, d i ≤ R := fun d hd => (𝒜.mp                 hd).2.2.2
  have hD0_pos : ∀ v ∈ D0, ∀ i : ι₀, 1 ≤ v i := fun v hv i =>
    (𝒩.mp              ((𝒢.mp                    (𝒜.mp                 hv).1) i)).1
  have hD0_sqf : ∀ v ∈ D0, Squarefree (∏ i, v i) := fun v hv => (𝒜.mp                 hv).2.1
  have hD0_cop : ∀ v ∈ D0, 𝒦           (∏ i, v i) K := fun v hv => (𝒜.mp                 hv).2.2.1
  have hD0_le : ∀ v ∈ D0, ∏ i, v i ≤ R := fun v hv => (𝒜.mp                 hv).2.2.2
  have hg_nat_anti : ∀ a b : ℕ, 1 ≤ a → a ≤ b → g (𝒪        (b : ℝ) / α_s) ≤ g (𝒪        (a : ℝ) / α_s) :=
    fun a b ha hab => hg_anti (div_nonneg (𝓛               (by exact_mod_cast ha)) hα.le)
      (div_nonneg (𝓛               (by exact_mod_cast (ha.trans hab))) hα.le)
      (div_le_div_of_nonneg_right (𝔨               (by exact_mod_cast ha) (by exact_mod_cast hab)) hα.le)
  have hg2_nat_anti : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      (g (𝒪        (b : ℝ) / α_s)) ^ 2 ≤ (g (𝒪        (a : ℝ) / α_s)) ^ 2 :=
    fun a b ha hab => pow_le_pow_left₀ (hg01 _).1 (hg_nat_anti a b ha hab) 2
  have hg_supp_nat : ∀ n : ℕ, 1 ≤ n → g (𝒪        (n : ℝ) / α_s) ≠ 0 → n ≤ ⌊𝓊        (M * α_s)⌋₊ := by
    intro n hn hne
    have hlt : 𝒪        (n : ℝ) / α_s < M := by
      by_contra hge; push Not at hge; exact hne (hg_supp _ (Or.inr hge))
    exact 𝔹            ((𝔀                      (by exact_mod_cast hn)).mp ((div_lt_iff₀ hα).mp hlt).le)
  set Ω0 := 𝒽                (fun _ : ι₀ => U)
  have hSZ2_eq : S_Z2 = ∑ v ∈ Ω0.filter (fun v => Squarefree (∏ i, v i) ∧ ∏ i, v i ≤ R),
      (∏ i : ι₀, ((g (𝒪        (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) *
        (∑ w0 ∈ U.filter (fun w0 => 𝒦           w0 (∏ i, v i) ∧ w0 * ∏ i, v i ≤ R),
          g (𝒪        (w0 : ℝ) / α_s) / (w0.totient : ℝ)) ^ 2 := by
    have hsub : Ω0.filter (fun v => Squarefree (∏ i, v i) ∧ ∏ i, v i ≤ R) ⊆ D0 := by
      intro v hv
      rw [𝒜                ] at hv
      have hvU := 𝒢.mp                    hv.1
      exact 𝒜.mpr                 ⟨𝒢.mpr                    fun i =>
        𝒩.mpr              ⟨(𝒩.mp              (𝒜.mp                 (hvU i)).1).1,
          (𝒩.mp              (𝒜.mp                 (hvU i)).1).2.trans hNmax_le_R⟩,
        hv.2.1, 𝓦.mpr                         fun i _ => (𝒜.mp                 (hvU i)).2.2, hv.2.2⟩
    have hzero : ∀ v ∈ D0, v ∉ Ω0.filter (fun v => Squarefree (∏ i, v i) ∧ ∏ i, v i ≤ R) →
        (Z v) ^ 2 / ((∏ i, v i).totient : ℝ) = 0 := by
      intro v hv hnot
      have hnotΩ : v ∉ Ω0 := fun hΩ => hnot (𝒜.mpr                 ⟨hΩ, hD0_sqf v hv, hD0_le v hv⟩)
      rw [𝒢                   ] at hnotΩ; push Not at hnotΩ
      obtain ⟨i, hi⟩ := hnotΩ
      have hgi0 : g (𝒪        (v i : ℝ) / α_s) = 0 := by
        by_contra hne
        exact hi (𝒜.mpr                 ⟨𝒩.mpr              ⟨hD0_pos v hv i, hg_supp_nat (v i) (hD0_pos v hv i) hne⟩,
          (hD0_sqf v hv).squarefree_of_dvd (𝒲                      v (𝒥               i)),
          (hD0_cop v hv).coprime_dvd_left (𝒲                      v (𝒥               i))⟩)
      have hZv0 : Z v = 0 := 𝕬                  fun w0 _ => by
        have hy0 : y (embedTuple i₀ v w0) = 0 :=
          𝓾                   (𝒥               i.1) (by simpa [embedTuple, i.2] using hgi0)
        rw [hy0, zero_div]
      rw [hZv0]; simp
    dsimp only [S_Z2]
    rw [← 𝔛                 hsub hzero]
    apply 𝒰                rfl; intro v hv
    have hv0 := hsub hv
    have hZ_fac : Z v = (∏ i : ι₀, g (𝒪        (v i : ℝ) / α_s)) *
        ∑ w0 ∈ U.filter (fun w0 => 𝒦           w0 (∏ i, v i) ∧ w0 * ∏ i, v i ≤ R),
          g (𝒪        (w0 : ℝ) / α_s) / (w0.totient : ℝ) := by
      have hsub_w : U.filter (fun w0 => 𝒦           w0 (∏ i, v i) ∧ w0 * ∏ i, v i ≤ R) ⊆
          (𝓅          1 R).filter (fun w0 => embedTuple i₀ v w0 ∈ D) := by
        intro w0 hw0
        rw [𝒜                ] at hw0 ⊢
        have hwU := 𝒜.mp                 hw0.1
        have hwI := 𝒩.mp              hwU.1
        refine ⟨𝒩.mpr              ⟨hwI.1, hwI.2.trans hNmax_le_R⟩,
          𝒜.mpr                 ⟨𝒢.mpr                    fun i => ?_, ?_, ?_, ?_⟩⟩
        · dsimp only [embedTuple]; split_ifs with h
          · exact 𝒩.mpr              ⟨hwI.1, hwI.2.trans hNmax_le_R⟩
          · exact (𝒢.mp                    (𝒜.mp                 hv0).1) ⟨i, h⟩
        · rw [prod_embedTuple]; exact 𝒶.mpr                      ⟨hw0.2.1, hwU.2.1, hD0_sqf v hv0⟩
        · rw [prod_embedTuple]; exact hwU.2.2.mul_left (hD0_cop v hv0)
        · rw [prod_embedTuple]; exact hw0.2.2
      have hzero_w : ∀ w0 ∈ (𝓅          1 R).filter (fun w0 => embedTuple i₀ v w0 ∈ D),
          w0 ∉ U.filter (fun w0 => 𝒦           w0 (∏ i, v i) ∧ w0 * ∏ i, v i ≤ R) →
          y (embedTuple i₀ v w0) / (w0.totient : ℝ) = 0 := by
        intro w0 hw0 hnot
        have hwD := (𝒜.mp                 hw0).2
        have hwI := 𝒩.mp              (𝒜.mp                 hw0).1
        have hsqD := hD_sqf _ hwD; rw [prod_embedTuple, 𝒶                     ] at hsqD
        have hcopD := hD_cop _ hwD; rw [prod_embedTuple, 𝕍                       ] at hcopD
        have hleD := hD_le _ hwD; rw [prod_embedTuple] at hleD
        have hnotU : w0 ∉ U := fun hU => hnot (𝒜.mpr                 ⟨hU, hsqD.1, hleD⟩)
        have hgw0 : g (𝒪        (w0 : ℝ) / α_s) = 0 := by
          by_contra hne
          exact hnotU (𝒜.mpr                 ⟨𝒩.mpr              ⟨hwI.1, hg_supp_nat w0 hwI.1 hne⟩, hsqD.2.1, hcopD.1⟩)
        have hy0 : y (embedTuple i₀ v w0) = 0 :=
          𝓾                   (𝒥               i₀) (by simpa [embedTuple] using hgw0)
        rw [hy0, zero_div]
      dsimp only [Z]
      rw [← 𝔛                 hsub_w hzero_w, 𝒾             ]
      apply 𝒰                rfl; intro w0 _
      dsimp only [y]
      rw [← 𝓒                     𝒯           _ (𝒥               i₀)]
      have hprod_ι₀ : ∏ i ∈ 𝒯.erase           i₀, g (𝒪        ((embedTuple i₀ v w0 i : ℕ) : ℝ) / α_s) =
          ∏ i : ι₀, g (𝒪        (v i : ℝ) / α_s) := by
        symm
        refine 𝔍                (fun i : ι₀ => i.1) ?_ ?_ ?_ ?_
        · intro i _; exact 𝒵.mpr                ⟨i.2, 𝒥               _⟩
        · intro i₁ _ i₂ _ h; exact Subtype.ext h
        · intro i hi; rw [𝒹             , 𝒵               ] at hi
          exact ⟨⟨i, hi.1⟩, 𝒹.mpr              (𝒥               _), rfl⟩
        · intro i _; simp [embedTuple, i.2]
      rw [hprod_ι₀]; simp only [embedTuple, ↓reduceDIte]; ring
    rw [hZ_fac, mul_pow, totient_prod_of_squarefree 𝒯           v (fun i _ => hD0_pos v hv0 i) (hD0_sqf v hv0),
      ← 𝓶              , 𝓲            , mul_div_right_comm, 𝓪                      ]
  have hΩ0_val : ∑ v ∈ Ω0, ∏ i : ι₀, ((g (𝒪        (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ)) = S2 ^ (r - 1) := by
    rw [← 𝓏                    (t := fun _ : ι₀ => U)
      (f := fun _ n => (g (𝒪        (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ)),
      𝓩                , 𝓋               , hcard_ι₀]
  constructor
  · rw [hSZ2_eq]
    have hinner_le : ∀ v ∈ Ω0.filter (fun v => Squarefree (∏ i, v i) ∧ ∏ i, v i ≤ R),
        (∏ i : ι₀, ((g (𝒪        (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) *
          (∑ w0 ∈ U.filter (fun w0 => 𝒦           w0 (∏ i, v i) ∧ w0 * ∏ i, v i ≤ R),
            g (𝒪        (w0 : ℝ) / α_s) / (w0.totient : ℝ)) ^ 2 ≤
        (∏ i : ι₀, ((g (𝒪        (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) * S1 ^ 2 := by
      intro v _
      apply mul_le_mul_of_nonneg_left _ (𝒿                  fun _ _ => div_nonneg (sq_nonneg _) (𝒱               _))
      exact pow_le_pow_left₀ (𝓇                 fun _ _ => div_nonneg (hg01 _).1 (𝒱               _))
        (𝒬                                     (𝓧                    _ _)
          fun _ _ _ => div_nonneg (hg01 _).1 (𝒱               _)) 2
    calc _ ≤ ∑ v ∈ Ω0.filter (fun v => Squarefree (∏ i, v i) ∧ ∏ i, v i ≤ R),
            (∏ i : ι₀, ((g (𝒪        (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) * S1 ^ 2 :=
          𝓉                 hinner_le
      _ ≤ ∑ v ∈ Ω0, (∏ i : ι₀, ((g (𝒪        (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) * S1 ^ 2 :=
          𝒬                                     (𝓧                    _ _) fun _ _ _ =>
            mul_nonneg (𝒿                  fun _ _ => div_nonneg (sq_nonneg _) (𝒱               _)) (sq_nonneg _)
      _ = S2 ^ (r - 1) * S1 ^ 2 := by rw [← 𝓓             , hΩ0_val]
  · set GoodV := Ω0.filter (fun v => Squarefree (∏ i, v i) ∧ ∑ i : ι₀, 𝒪        (v i : ℝ) / α_s ≤ (r : ℝ) - M)
    have hGoodV_sub : GoodV ⊆ Ω0.filter (fun v => Squarefree (∏ i, v i) ∧ ∏ i, v i ≤ R) := by
      intro v hv
      rw [𝒜                ] at hv ⊢
      refine ⟨hv.1, hv.2.1, ?_⟩
      rw [hR_eq]
      apply 𝔹           
      have hpos_i : ∀ i : ι₀, (v i : ℝ) ≠ 0 := fun i => by
        have h1 := (𝒩.mp              (𝒜.mp                 ((𝒢.mp                    hv.1) i)).1).1
        exact_mod_cast (by omega : v i ≠ 0)
      have hv_prod_pos : 0 < ∏ i : ι₀, v i := 𝓂               fun i _ =>
        𝓐                  𝓘               (𝒩.mp              (𝒜.mp                 ((𝒢.mp                    hv.1) i)).1).1
      rw [← 𝔀                      (by exact_mod_cast hv_prod_pos),
        𝓲            , 𝕌             (fun i _ => hpos_i i)]
      have hM_nn : 0 ≤ M := 𝕷                hr_pos.le _
      have h1 : ∑ i : ι₀, 𝒪        (v i : ℝ) / α_s ≤ (r : ℝ) := by linarith [hv.2.2]
      rw [← 𝔫             , div_le_iff₀ hα] at h1
      exact h1
    have hGoodV_w : ∀ v ∈ GoodV, ∀ w0 ∈ U, w0 * ∏ i, v i ≤ R := by
      intro v hv w0 hw0
      rw [𝒜                ] at hv
      rw [hR_eq]
      apply 𝔹           
      have hwI := 𝒩.mp              (𝒜.mp                 hw0).1
      have hw_log : 𝒪        (w0 : ℝ) / α_s ≤ M := by
        rw [div_le_iff₀ hα, 𝔀                      (by exact_mod_cast hwI.1)]
        exact (show (w0 : ℝ) ≤ (⌊𝓊        (M * α_s)⌋₊ : ℝ) by exact_mod_cast hwI.2).trans (Nat.floor_le (𝕟               _))
      have hpos_i : ∀ i : ι₀, (v i : ℝ) ≠ 0 := fun i => by
        have h1 := (𝒩.mp              (𝒜.mp                 ((𝒢.mp                    hv.1) i)).1).1
        exact_mod_cast (by omega : v i ≠ 0)
      have hv_pos : 0 < ∏ i : ι₀, v i := 𝓂               fun i _ =>
        𝓐                  𝓘               (𝒩.mp              (𝒜.mp                 ((𝒢.mp                    hv.1) i)).1).1
      have hw0_pos : 0 < w0 := 𝓐                  𝓘               hwI.1
      rw [← 𝔀                      (by exact_mod_cast 𝕔           hw0_pos hv_pos),
        𝕤           , 𝕻            (by exact_mod_cast hw0_pos.ne') (by exact_mod_cast hv_pos.ne'),
        𝓲            , 𝕌             (fun i _ => hpos_i i)]
      have hsum : 𝒪        (w0 : ℝ) / α_s + ∑ i : ι₀, 𝒪        (v i : ℝ) / α_s ≤ (r : ℝ) := by linarith [hv.2.2]
      rw [← 𝔫             , ← add_div, div_le_iff₀ hα] at hsum
      exact hsum
    let badW : (ι₀ → ℕ) → ℝ := fun v =>
      ∑ w0 ∈ U.filter (fun w0 => ¬ 𝒦           w0 (∏ i, v i)), g (𝒪        (w0 : ℝ) / α_s) / (w0.totient : ℝ)
    have hSZ2_ge : ∑ v ∈ GoodV, (∏ i : ι₀, ((g (𝒪        (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) *
          (S1 ^ 2 - 2 * S1 * badW v) ≤ S_Z2 := by
      rw [hSZ2_eq]
      refine (𝓉                 fun v hv => ?_).trans
        (𝒬                                     hGoodV_sub fun _ _ _ =>
          mul_nonneg (𝒿                  fun _ _ => div_nonneg (sq_nonneg _) (𝒱               _)) (sq_nonneg _))
      apply mul_le_mul_of_nonneg_left _ (𝒿                  fun _ _ => div_nonneg (sq_nonneg _) (𝒱               _))
      have hflt_eq : U.filter (fun w0 => 𝒦           w0 (∏ i, v i) ∧ w0 * ∏ i, v i ≤ R) =
          U.filter (fun w0 => 𝒦           w0 (∏ i, v i)) := by
        ext w0; simp only [𝒜                ]; exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hGoodV_w v hv w0 h.1⟩⟩
      rw [hflt_eq]
      have hadd := 𝓭                                    U (fun w0 => 𝒦           w0 (∏ i, v i))
        (fun w0 => g (𝒪        (w0 : ℝ) / α_s) / (w0.totient : ℝ))
      have heq_sub : ∑ w0 ∈ U.filter (fun w0 => 𝒦           w0 (∏ i, v i)),
          g (𝒪        (w0 : ℝ) / α_s) / (w0.totient : ℝ) = S1 - badW v := by linarith
      rw [heq_sub]; nlinarith [sq_nonneg (badW v)]
    have hbadW_sum : ∑ v ∈ Ω0, (∏ i : ι₀, ((g (𝒪        (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) * badW v ≤
        (((r - 1 : ℕ) : ℝ) * (2 / (D₀ : ℝ))) * S2 ^ (r - 1) * S1 := by
      have h1 : ∀ v ∈ Ω0, badW v ≤
          ∑ i : ι₀, ∑ w0 ∈ U.filter (fun w0 => ¬ 𝒦           w0 (v i)),
            g (𝒪        (w0 : ℝ) / α_s) / (w0.totient : ℝ) := by
        intro v _
        have hsub : U.filter (fun w0 => ¬ 𝒦           w0 (∏ i, v i)) ⊆
            𝒯.biUnion           (fun i : ι₀ => U.filter (fun w0 => ¬ 𝒦           w0 (v i))) := by
          intro w0 hw0
          rw [𝒜                , 𝓵                         ] at hw0
          push Not at hw0
          obtain ⟨hwU, i, _, hnc⟩ := hw0
          exact 𝔗.mpr                  ⟨i, 𝒥               _, 𝒜.mpr                 ⟨hwU, hnc⟩⟩
        exact (𝒬                                     hsub fun _ _ _ => div_nonneg (hg01 _).1 (𝒱               _)).trans
          (sum_biUnion_le_of_nonneg 𝒯           _ _ fun _ => div_nonneg (hg01 _).1 (𝒱               _))
      have hstep1 : ∑ v ∈ Ω0, (∏ i : ι₀, ((g (𝒪        (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) * badW v ≤
          ∑ i : ι₀, ∑ v ∈ Ω0, (∏ j : ι₀, ((g (𝒪        (v j : ℝ) / α_s)) ^ 2 / ((v j).totient : ℝ))) *
            ∑ w0 ∈ U.filter (fun w0 => ¬ 𝒦           w0 (v i)), g (𝒪        (w0 : ℝ) / α_s) / (w0.totient : ℝ) := by
        calc _ ≤ ∑ v ∈ Ω0, (∏ j : ι₀, ((g (𝒪        (v j : ℝ) / α_s)) ^ 2 / ((v j).totient : ℝ))) *
                ∑ i : ι₀, ∑ w0 ∈ U.filter (fun w0 => ¬ 𝒦           w0 (v i)), g (𝒪        (w0 : ℝ) / α_s) / (w0.totient : ℝ) :=
              𝓉                 fun v hv => mul_le_mul_of_nonneg_left (h1 v hv)
                (𝒿                  fun _ _ => div_nonneg (sq_nonneg _) (𝒱               _))
          _ = _ := by simp_rw [𝒾             ]; rw [𝓬              ]
      have hper_i : ∀ i : ι₀,
          ∑ v ∈ Ω0, (∏ j : ι₀, ((g (𝒪        (v j : ℝ) / α_s)) ^ 2 / ((v j).totient : ℝ))) *
            ∑ w0 ∈ U.filter (fun w0 => ¬ 𝒦           w0 (v i)), g (𝒪        (w0 : ℝ) / α_s) / (w0.totient : ℝ) ≤
          (2 / (D₀ : ℝ)) * S2 ^ (r - 1) * S1 := by
        intro i
        set Rest := 𝒽                (fun _ : ↥(𝒯.erase           i) => U)
        have hfact : ∑ v ∈ Ω0, (∏ j : ι₀, ((g (𝒪        (v j : ℝ) / α_s)) ^ 2 / ((v j).totient : ℝ))) *
              ∑ w0 ∈ U.filter (fun w0 => ¬ 𝒦           w0 (v i)), g (𝒪        (w0 : ℝ) / α_s) / (w0.totient : ℝ) =
            (∑ ab ∈ (U ×ˢ U).filter (fun ab => ¬ 𝒦           ab.1 ab.2),
              ((g (𝒪        (ab.1 : ℝ) / α_s)) / (ab.1.totient : ℝ)) *
                ((g (𝒪        (ab.2 : ℝ) / α_s)) ^ 2 / (ab.2.totient : ℝ))) *
            (∑ r' ∈ Rest, ∏ j : ↥(𝒯.erase           i), ((g (𝒪        (r' j : ℝ) / α_s)) ^ 2 / ((r' j).totient : ℝ))) := by
          have hbi : ∑ v ∈ Ω0, (∏ j : ι₀, ((g (𝒪        (v j : ℝ) / α_s)) ^ 2 / ((v j).totient : ℝ))) *
                ∑ w0 ∈ U.filter (fun w0 => ¬ 𝒦           w0 (v i)), g (𝒪        (w0 : ℝ) / α_s) / (w0.totient : ℝ) =
              ∑ x ∈ U ×ˢ Rest,
                (((g (𝒪        (x.1 : ℝ) / α_s)) ^ 2 / (x.1.totient : ℝ)) *
                  ∑ w0 ∈ U.filter (fun w0 => ¬ 𝒦           w0 x.1), g (𝒪        (w0 : ℝ) / α_s) / (w0.totient : ℝ)) *
                (∏ j : ↥(𝒯.erase           i), ((g (𝒪        (x.2 j : ℝ) / α_s)) ^ 2 / ((x.2 j).totient : ℝ))) := by
            refine 𝓫               (fun v => (v i, fun j : ↥(𝒯.erase           i) => v j.1)) ?_ ?_ ?_ ?_
            · intro v hv; have hvU := 𝒢.mp                    hv
              exact 𝓍.mpr                  ⟨hvU i, 𝒢.mpr                    fun j => hvU j.1⟩
            · intro v₁ _ v₂ _ heq; funext j
              by_cases hj : j = i
              · subst hj; exact congrArg Prod.fst heq
              · exact congrFun (congrArg Prod.snd heq) ⟨j, 𝒵.mpr                ⟨hj, 𝒥               _⟩⟩
            · intro x hx
              rw [𝒹             , 𝓍                 , 𝒢                   ] at hx
              let v : ι₀ → ℕ := fun j => if hj : j = i then x.1 else x.2 ⟨j, 𝒵.mpr                ⟨hj, 𝒥               _⟩⟩
              refine ⟨v, 𝒹.mpr              (𝒢.mpr                    fun j => ?_), ?_⟩
              · dsimp only [v]; split_ifs; exact hx.1; exact hx.2 _
              · refine Prod.ext ?_ (funext fun j => ?_)
                · dsimp only [v]; simp
                · dsimp only [v]; simp [(𝒵.mp                j.2).1]
            · intro v _
              rw [← 𝓒                     𝒯           _ (𝒥               i),
                𝔧                    , 𝔱                  (𝒯.erase           i)
                  (fun j => (g (𝒪        (v j : ℝ) / α_s)) ^ 2 / ((v j).totient : ℝ))]
              ring
          rw [hbi, 𝔅                 ]
          trans (∑ a ∈ U, ((g (𝒪        (a : ℝ) / α_s)) ^ 2 / (a.totient : ℝ) *
              ∑ w0 ∈ U.filter (fun w0 => ¬ 𝒦           w0 a), g (𝒪        (w0 : ℝ) / α_s) / (w0.totient : ℝ)) *
            ∑ r' ∈ Rest, ∏ j : ↥(𝒯.erase           i), ((g (𝒪        (r' j : ℝ) / α_s)) ^ 2 / ((r' j).totient : ℝ)))
          · apply 𝒰                rfl; intro a _
            dsimp only
            rw [𝒾             ]
          rw [← 𝓓             ]
          congr 1
          symm
          rw [𝓥                , 𝕩                       ]
          apply 𝒰                rfl; intro a _
          conv_rhs => rw [𝒾             , 𝓥                ]
          apply 𝒰                rfl; intro w0 _; split_ifs <;> ring
        rw [hfact]
        have hRest_val : ∑ r' ∈ Rest, ∏ j : ↥(𝒯.erase           i),
            ((g (𝒪        (r' j : ℝ) / α_s)) ^ 2 / ((r' j).totient : ℝ)) = S2 ^ (r - 2) := by
          rw [← 𝓏                    (t := fun _ : ↥(𝒯.erase           i) => U)
            (f := fun _ n => (g (𝒪        (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ)),
            𝓩                , 𝓋               , 𝓼               , 𝓔                        (𝒥               i),
            𝓋               , hcard_ι₀]
          rfl
        rw [hRest_val]
        have hshared := shared_prime_sum_le (K := K) (D₀ := D₀) (N := ⌊𝓊        (M * α_s)⌋₊)
          (by omega) hK_primes (fun n => g (𝒪        (n : ℝ) / α_s))
          (fun n => (g (𝒪        (n : ℝ) / α_s)) ^ 2)
          (fun _ => (hg01 _).1) (fun _ => sq_nonneg _) hg_nat_anti hg2_nat_anti
        dsimp only at hshared
        have hpow_r1 : S2 ^ (r - 1) = S2 * S2 ^ (r - 2) := by
          have heq : r - 1 = (r - 2) + 1 := by omega
          conv_lhs => rw [heq]
          rw [pow_succ, mul_comm]
        have h1 := mul_le_mul_of_nonneg_right hshared (pow_nonneg hS2.le (r - 2))
        rw [hpow_r1]; linarith
      calc _ ≤ ∑ _i : ι₀, (2 / (D₀ : ℝ)) * S2 ^ (r - 1) * S1 := hstep1.trans (𝓉                 fun i _ => hper_i i)
        _ = (((r - 1 : ℕ) : ℝ) * (2 / (D₀ : ℝ))) * S2 ^ (r - 1) * S1 := by
            rw [𝔤               , 𝓋               , hcard_ι₀, nsmul_eq_mul]; ring
    let e_fin : Fin (r - 1) ≃ ι₀ := (𝕥                        hcard_ι₀).symm
    have hGoodV_comp : ∑ v ∈ Ω0.filter (fun v => ¬ (Squarefree (∏ i, v i) ∧ ∑ i : ι₀, 𝒪        (v i : ℝ) / α_s ≤ (r : ℝ) - M)),
          ∏ i : ι₀, ((g (𝒪        (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ)) ≤
        ((2 * (r : ℝ) ^ 2 / (D₀ : ℝ)) + 18 / √(r : ℝ)) * S2 ^ (r - 1) := by
      set Ωfin := 𝒽                (fun _ : Fin (r - 1) => U)
      have hreidx : ∑ v ∈ Ω0.filter (fun v => ¬ (Squarefree (∏ i, v i) ∧ ∑ i : ι₀, 𝒪        (v i : ℝ) / α_s ≤ (r : ℝ) - M)),
            ∏ i : ι₀, ((g (𝒪        (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ)) =
          ∑ u ∈ Ωfin.filter (fun u => ¬ (Squarefree (∏ j : Fin (r - 1), u j) ∧ ∑ j : Fin (r - 1), 𝒪        (u j : ℝ) / α_s ≤ (r : ℝ) - M)),
            ∏ j : Fin (r - 1), ((g (𝒪        (u j : ℝ) / α_s)) ^ 2 / ((u j).totient : ℝ)) := by
        refine 𝓫               (fun v j => v (e_fin j)) ?_ ?_ ?_ ?_
        · intro v hv
          rw [𝒜                ] at hv ⊢
          refine ⟨𝒢.mpr                    fun j => (𝒢.mp                    hv.1) (e_fin j), ?_⟩
          rw [Equiv.prod_comp e_fin v, Equiv.sum_comp e_fin (fun i => 𝒪        (v i : ℝ) / α_s)]
          exact hv.2
        · intro v₁ _ v₂ _ heq; funext i; simpa using congrFun heq (e_fin.symm i)
        · intro u hu
          rw [𝒹             , 𝒜                ] at hu
          refine ⟨fun i => u (e_fin.symm i), 𝒹.mpr              (𝒜.mpr                
            ⟨𝒢.mpr                    fun i => (𝒢.mp                    hu.1) (e_fin.symm i), ?_⟩), ?_⟩
          · rw [Equiv.prod_comp e_fin.symm u, Equiv.sum_comp e_fin.symm (fun j => 𝒪        (u j : ℝ) / α_s)]
            exact hu.2
          · funext j; simp
        · intro v _; exact (Equiv.prod_comp e_fin (fun i => (g (𝒪        (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))).symm
      rw [hreidx]
      have hsub : Ωfin.filter (fun u => ¬ (Squarefree (∏ j : Fin (r - 1), u j) ∧ ∑ j : Fin (r - 1), 𝒪        (u j : ℝ) / α_s ≤ (r : ℝ) - M)) ⊆
          Ωfin.filter (fun u => ¬ Squarefree (∏ j : Fin (r - 1), u j)) ∪
            Ωfin.filter (fun u => (r : ℝ) - M < ∑ j : Fin (r - 1), 𝒪        (u j : ℝ) / α_s) := by
        intro u hu
        rw [𝒜                ] at hu
        rw [𝔂               , 𝒜                , 𝒜                ]
        by_cases hsq : Squarefree (∏ j : Fin (r - 1), u j)
        · right; exact ⟨hu.1, lt_of_not_ge fun hle => hu.2 ⟨hsq, hle⟩⟩
        · left; exact ⟨hu.1, hsq⟩
      have hcop_r1 := cop_fail_sum_le (K := K) (D₀ := D₀) (N := ⌊𝓊        (M * α_s)⌋₊) (m := r - 1)
        (by omega) hK_primes (fun n => (g (𝒪        (n : ℝ) / α_s)) ^ 2) (fun _ => sq_nonneg _) hg2_nat_anti
      dsimp only at hcop_r1
      have hr1_le : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast 𝔐          r 1
      have hμ_eq : (∑ n ∈ U, (g (𝒪        (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ) * (𝒪        (n : ℝ) / α_s)) / S2 = μ := by
        dsimp only [μ]; congr 1; apply 𝒰                rfl; intro n _; ring
      have hσ_eq : (∑ n ∈ U, (g (𝒪        (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ) * (𝒪        (n : ℝ) / α_s) ^ 2) / S2 = σ2 := by
        dsimp only [σ2]; congr 1; apply 𝒰                rfl; intro n _; ring
      have hμ_nn : 0 ≤ μ := div_nonneg (𝓇                 fun n hn =>
        div_nonneg (mul_nonneg (div_nonneg (𝓛               (by exact_mod_cast (𝒩.mp              (𝒜.mp                 hn).1).1)) hα.le)
          (sq_nonneg _)) (𝒱               _)) hS2.le
      have hμ_lt : ((r - 1 : ℕ) : ℝ) * ((∑ n ∈ U, (g (𝒪        (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ) * (𝒪        (n : ℝ) / α_s)) / S2) < (r : ℝ) - M := by
        rw [hμ_eq]; nlinarith
      have hcheb2 := discrete_chebyshev U
        (fun n => (g (𝒪        (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ))
        (fun n => 𝒪        (n : ℝ) / α_s)
        (fun _ _ => div_nonneg (sq_nonneg _) (𝒱               _))
        (fun n hn => div_nonneg (𝓛               (by exact_mod_cast (𝒩.mp              (𝒜.mp                 hn).1).1)) hα.le)
        (r - 1) ((r : ℝ) - M) hS2 hμ_lt
      dsimp only at hcheb2
      rw [hμ_eq, hσ_eq] at hcheb2
      have hσ_nn : 0 ≤ σ2 := div_nonneg (𝓇                 fun n _ =>
        div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (𝒱               _)) hS2.le
      have hcheb2_le : (((r - 1 : ℕ) : ℝ) * σ2 / ((r : ℝ) - M - ((r - 1 : ℕ) : ℝ) * μ) ^ 2) * S2 ^ (r - 1) ≤
          (18 / √(r : ℝ)) * S2 ^ (r - 1) :=
        mul_le_mul_of_nonneg_right (cheb_frac_le_Q2 hr16 hM_le_r4 hμ_nn hμ hσ_nn hσ2) (pow_nonneg hS2.le _)
      have hun1 := 𝒬                                     hsub
        (f := fun u => ∏ j : Fin (r - 1), ((g (𝒪        (u j : ℝ) / α_s)) ^ 2 / ((u j).totient : ℝ)))
        fun _ _ _ => 𝒿                  fun _ _ => div_nonneg (sq_nonneg _) (𝒱               _)
      have hun2 := sum_union_le_of_nonneg
        (Ωfin.filter (fun u => ¬ Squarefree (∏ j : Fin (r - 1), u j)))
        (Ωfin.filter (fun u => (r : ℝ) - M < ∑ j : Fin (r - 1), 𝒪        (u j : ℝ) / α_s))
        (fun u => ∏ j : Fin (r - 1), ((g (𝒪        (u j : ℝ) / α_s)) ^ 2 / ((u j).totient : ℝ)))
        fun _ => 𝒿                  fun _ _ => div_nonneg (sq_nonneg _) (𝒱               _)
      have hunion := hun1.trans hun2
      have hcop_r : ((r - 1 : ℕ) : ℝ) ^ 2 * (2 / (D₀ : ℝ)) * S2 ^ (r - 1) ≤ (2 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * S2 ^ (r - 1) := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hS2.le (r - 1))
        have hsq : ((r - 1 : ℕ) : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := pow_le_pow_left₀ (𝒱               _) hr1_le 2
        rw [show 2 * (r : ℝ) ^ 2 / (D₀ : ℝ) = (r : ℝ) ^ 2 * (2 / (D₀ : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_right hsq (by positivity)
      exact (hunion.trans (add_le_add (hcop_r1.trans hcop_r) (hcheb2.trans hcheb2_le))).trans_eq (by ring)
    have hsplit_G := 𝓭                                    Ω0
      (fun v => Squarefree (∏ i, v i) ∧ ∑ i : ι₀, 𝒪        (v i : ℝ) / α_s ≤ (r : ℝ) - M)
      (fun v => ∏ i : ι₀, ((g (𝒪        (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ)))
    have hGood_expand : ∑ v ∈ GoodV, (∏ i : ι₀, ((g (𝒪        (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) *
          (S1 ^ 2 - 2 * S1 * badW v) =
        (∑ v ∈ GoodV, ∏ i : ι₀, ((g (𝒪        (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) * S1 ^ 2 -
          2 * S1 * ∑ v ∈ GoodV, (∏ i : ι₀, ((g (𝒪        (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) * badW v := by
      have h1 : ∀ v ∈ GoodV, (∏ i : ι₀, ((g (𝒪        (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) *
            (S1 ^ 2 - 2 * S1 * badW v) =
          (∏ i : ι₀, ((g (𝒪        (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) * S1 ^ 2 -
            2 * S1 * ((∏ i : ι₀, ((g (𝒪        (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) * badW v) := fun v _ => by ring
      rw [𝒰                rfl h1, 𝓿                     , ← 𝓓             , ← 𝒾             ]
    have hbadW_sub : ∑ v ∈ GoodV, (∏ i : ι₀, ((g (𝒪        (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) * badW v ≤
        ∑ v ∈ Ω0, (∏ i : ι₀, ((g (𝒪        (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) * badW v :=
      𝒬                                     (𝓧                    _ _) fun _ _ _ =>
        mul_nonneg (𝒿                  fun _ _ => div_nonneg (sq_nonneg _) (𝒱               _))
          (𝓇                 fun _ _ => div_nonneg (hg01 _).1 (𝒱               _))
    have hr1_le : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) ^ 2 := by
      have : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast 𝔐          r 1
      nlinarith
    have h2S1_bad : 2 * S1 * ∑ v ∈ GoodV, (∏ i : ι₀, ((g (𝒪        (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) * badW v ≤
        (4 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left (hbadW_sub.trans hbadW_sum) (by linarith : 0 ≤ 2 * S1)
      have h2 : 2 * S1 * ((((r - 1 : ℕ) : ℝ) * (2 / (D₀ : ℝ))) * S2 ^ (r - 1) * S1) =
          (4 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) := by ring
      have h3 : 4 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ) ≤ 4 * (r : ℝ) ^ 2 / (D₀ : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hD_pos.le
      have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg (pow_nonneg hS2.le (r - 1)) (sq_nonneg S1))
      linarith
    have hcomp_mul := mul_le_mul_of_nonneg_right hGoodV_comp (sq_nonneg S1)
    have hsplit_mul : (∑ v ∈ GoodV, ∏ i : ι₀, ((g (𝒪        (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) * S1 ^ 2 +
        (∑ v ∈ Ω0.filter (fun v => ¬ (Squarefree (∏ i, v i) ∧ ∑ i : ι₀, 𝒪        (v i : ℝ) / α_s ≤ (r : ℝ) - M)),
          ∏ i : ι₀, ((g (𝒪        (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) * S1 ^ 2 =
        S2 ^ (r - 1) * S1 ^ 2 := by
      rw [← add_mul, hsplit_G, hΩ0_val]
    have hsum6 : (4 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) +
        (2 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 18 / √(r : ℝ)) * S2 ^ (r - 1) * S1 ^ 2 =
        (6 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 18 / √(r : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) := by ring
    linarith [hSZ2_ge, hGood_expand, hsplit_mul, h2S1_bad, hcomp_mul, hsum6]

lemma selberg_Q1_Q2_main {r K D₀ R : ℕ} (hr16 : 16 ≤ r) (hD : 6 ≤ D₀) (hDr : 4 * r ^ 2 ≤ D₀)
    (hR1 : 1 ≤ R) (hK_primes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K)
    {α_s : ℝ} (hα : 0 < α_s) (hR_eq : R = ⌊𝓊        ((r : ℝ) * α_s)⌋₊)
    {g : ℝ → ℝ} (hg01 : ∀ u, 0 ≤ g u ∧ g u ≤ 1)
    (hg_anti : AntitoneOn g (Set.Ici 0))
    (hg_supp : ∀ u, u < 0 ∨ (r : ℝ) ^ (1 / 4 : ℝ) ≤ u → g u = 0) :
    let M : ℝ := (r : ℝ) ^ (1 / 4 : ℝ)
    let U := (𝓅          1 ⌊𝓊        (M * α_s)⌋₊).filter (fun n => Squarefree n ∧ 𝒦           n K)
    let S2 := ∑ n ∈ U, (g (𝒪        (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ)
    let S1 := ∑ n ∈ U, g (𝒪        (n : ℝ) / α_s) / (n.totient : ℝ)
    let μ := (∑ n ∈ U, (𝒪        (n : ℝ) / α_s) * (g (𝒪        (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ)) / S2
    let σ2 := (∑ n ∈ U, (𝒪        (n : ℝ) / α_s) ^ 2 * (g (𝒪        (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ)) / S2
    0 < S2 → 0 < S1 → μ ≤ 1 / 3 → σ2 ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ) →
    let D := D_set r K R
    let y : (Fin r → ℕ) → ℝ := fun d => ∏ i : Fin r, g (𝒪        (d i : ℝ) / α_s)
    let lam : (Fin r → ℕ) → ℝ := fun d =>
      (𝒞                          (∏ i, d i) : ℝ) * ((∏ i, d i : ℕ) : ℝ) *
        ∑ w ∈ D.filter (fun w => ∀ i, d i ∣ w i), y w / ((∏ i, w i).totient : ℝ)
    |(∑ d ∈ D, ∑ e ∈ D,
        if (∀ i j : Fin r, i ≠ j → 𝒦           (d i) (e j)) then
          lam d * lam e / ((∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ)
        else 0) - S2 ^ r| ≤ (20 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 20 / √(r : ℝ)) * S2 ^ r ∧
    ∀ i₀ : Fin r,
      |(∑ d ∈ D.filter (fun d => d i₀ = 1), ∑ e ∈ D.filter (fun e => e i₀ = 1),
          if (∀ i j : Fin r, i ≠ j → 𝒦           (d i) (e j)) then
            lam d * lam e / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ)
          else 0) - S2 ^ (r - 1) * S1 ^ 2| ≤
        (200 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 20 / √(r : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) := by
  intro M U S2 S1 μ σ2 hS2 hS1 hμ hσ2 D y lam
  refine ⟨selberg_Q1_eval hr16 hD hDr hR1 hK_primes hα hR_eq hg01 hg_anti hg_supp hS2 hμ hσ2, fun i₀ => ?_⟩
  have hy_nn : ∀ d ∈ D, 0 ≤ y d := fun d _ => 𝒿                  fun i _ => (hg01 _).1
  have hy_anti : ∀ u ∈ D, ∀ w ∈ D, (∀ i, u i ∣ w i) → y w ≤ y u := by
    intro u hu w hw huw
    apply 𝓽                   (fun i _ => (hg01 _).1)
    intro i _
    have hu1 : 1 ≤ u i := (𝒩.mp              ((𝒢.mp                    (𝒜.mp                 hu).1) i)).1
    have hw1 : 1 ≤ w i := (𝒩.mp              ((𝒢.mp                    (𝒜.mp                 hw).1) i)).1
    have hw_ge : u i ≤ w i := 𝒸             (𝓐                  𝓘               hw1) (huw i)
    exact hg_anti (div_nonneg (𝓛               (by exact_mod_cast hu1)) hα.le)
      (div_nonneg (𝓛               (by exact_mod_cast hw1)) hα.le)
      (div_le_div_of_nonneg_right (𝔨               (by exact_mod_cast hu1) (by exact_mod_cast hw_ge)) hα.le)
  have h1 := selberg_Q2_diag_approx hr16 hD hDr hR1 hK_primes i₀ y hy_nn hy_anti
  have h2 := selberg_Q2_decouple hr16 hD hDr hK_primes hα hR_eq hg01 hg_anti hg_supp i₀ hS2 hS1 hμ hσ2
  dsimp only at h1 h2
  set Target := S2 ^ (r - 1) * S1 ^ 2
  set S_Z2 := ∑ u ∈ D0_set K R i₀,
    (∑ w0 ∈ (𝓅          1 R).filter (fun w0 => embedTuple i₀ u w0 ∈ D),
      y (embedTuple i₀ u w0) / (w0.totient : ℝ)) ^ 2 / ((∏ i, u i).totient : ℝ)
  have hTarget_nn : 0 ≤ Target := mul_nonneg (pow_nonneg hS2.le _) (sq_nonneg S1)
  have hD_pos : (0 : ℝ) < D₀ := by exact_mod_cast (by omega : 0 < D₀)
  have h1_le : (108 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * S_Z2 ≤ (108 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * Target :=
    mul_le_mul_of_nonneg_left h2.1 (by positivity)
  have h2_abs : |S_Z2 - Target| ≤ (6 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 18 / √(r : ℝ)) * Target :=
    abs_le.mpr ⟨by linarith [h2.2], by linarith [h2.1, show (0 : ℝ) ≤ (6 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 18 / √(r : ℝ)) * Target by positivity]⟩
  have htri := abs_add_le
    ((∑ d ∈ D.filter (fun d => d i₀ = 1), ∑ e ∈ D.filter (fun e => e i₀ = 1),
        if (∀ i j : Fin r, i ≠ j → 𝒦           (d i) (e j)) then
          lam d * lam e / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ)
        else 0) - S_Z2) (S_Z2 - Target)
  rw [sub_add_sub_cancel] at htri
  have h18_20 : (18 : ℝ) / √(r : ℝ) ≤ 20 / √(r : ℝ) := div_le_div_of_nonneg_right (by norm_num) (𝕀                _)
  have h114_200 : (114 : ℝ) * (r : ℝ) ^ 2 / (D₀ : ℝ) ≤ 200 * (r : ℝ) ^ 2 / (D₀ : ℝ) :=
    div_le_div_of_nonneg_right (by nlinarith) hD_pos.le
  have hsum_coeff : (108 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * Target +
      (6 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 18 / √(r : ℝ)) * Target =
      (114 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 18 / √(r : ℝ)) * Target := by ring
  have hfinal_coeff : (114 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 18 / √(r : ℝ)) * Target ≤
      (200 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 20 / √(r : ℝ)) * Target :=
    mul_le_mul_of_nonneg_right (by linarith) hTarget_nn
  dsimp only [D, lam] at htri ⊢
  linarith [htri, h1, h1_le, h2_abs, hsum_coeff, hfinal_coeff]

end SelbergPart2

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro r K D₀ R α_s g hr16 hD hDr hR1 hK_primes hα hR_eq hg01 hg_anti hg_supp
    U S2 S1 μ σ2 hS2 hS1 hμ hσ2 D y lam cp
  have hmain := SelbergPart2.selberg_Q1_Q2_main hr16 hD hDr hR1 hK_primes hα hR_eq hg01 hg_anti hg_supp
  dsimp only [SelbergPart2.D_set] at hmain
  convert hmain hS2 hS1 hμ hσ2
