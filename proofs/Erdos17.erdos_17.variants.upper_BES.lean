import FormalConjectures.ErdosProblems.«17»
open ArithmeticFunction renaming moebius → 𝒞,one_apply → 𝔢,moebius_sq_eq_one_of_squarefree → 𝔣,moebius_mul_coe_zeta → 𝔤,moebius_apply_one → 𝔥,isMultiplicative_moebius → 𝔦,ext_iff → 𝔧,coe_mul_zeta_apply → 𝔨,abs_moebius_le_one → 𝔩
open Finset renaming mem_filter → 𝒜,Icc → 𝒢,mem_Icc → 𝒥,sum_congr → 𝒦,Ico → 𝒬,prod_congr → 𝒰,filter_subset → 𝒲,sum_le_sum_of_subset_of_nonneg → 𝒵,mul_sum → 𝒶,range → 𝒷,mem_image → 𝒹,sum_le_sum → 𝒽,mem_univ → 𝒾,mem_union → 𝓁,card_union_of_disjoint → 𝓅,mem_product → 𝓆,mem_Ico → 𝓉,mem_range → 𝓊,mem_powerset → 𝓌,card_le_card → 𝓍,prod_pos → 𝓎,sum_nonneg → 𝓓,sum_const → 𝓔,prod_nonneg → 𝓘,prod_const → 𝓚,sum_image → 𝓠,mem_sigma → 𝓢,prod_inv_distrib → 𝓣,prod_div_distrib → 𝓥,sum_comm → 𝓧,univ → 𝓨,disjoint_left → 𝓪,filter_union → 𝓯,Ico_disjoint_Ico_consecutive → 𝓰,card_fin → 𝓷,card_insert_of_notMem → 𝓸,sum_prod_piFinset → 𝓼,sum_eq_single → 𝔁,prod_le_prod' → 𝔂,card_union_le → 𝔃,prod_one_add → 𝔄,prod_le_prod → 𝔅,sum_product → 𝔉,sum_mul_sum → 𝔊,prod_subset → 𝔍,prod_attach → 𝔎,mem_biUnion → 𝔏,sum_sigma' → 𝔓,sum_insert → 𝔔,sum_filter → 𝔖,prod_union → 𝔗,mem_insert → 𝔘,prod_sum → 𝔛,sum_mul → 𝔞,sum_bij → 𝔟,mem_coe → 𝔡,mem_pi → 𝔫,sum_sub_distrib → 𝕁,sum_ite → 𝕂,sum_fiberwise_of_maps_to → 𝕃,sum_const_zero → 𝕄,sum_bij' → 𝕆,sum_add_distrib → 𝕊,single_le_sum → 𝕌,prod_mul_distrib → 𝕍,prod_insert → 𝕎,prod_eq_zero_iff → 𝕏,prod_eq_one → 𝕐,prod_empty → 𝕒,prod_dvd_prod_of_subset → 𝕓,prod_comm → 𝕔,mem_singleton → 𝕕,mem_inter → 𝕖,mem_insert_self → 𝕗,mem_insert_of_mem → 𝕘,induction → 𝕙,image → 𝕚,eq_univ_of_card → 𝕛,dvd_prod_of_mem → 𝕜,card_univ → 𝕝,card_union_add_card_inter → 𝕞,card_singleton → 𝕟,card_product → 𝕠,card_le_one → 𝕡,card_image_of_injective → 𝕢,card_image_of_injOn → 𝕣,card_eq_zero → 𝕤,card_bij → 𝕥,card_biUnion_le → 𝕦,card_biUnion → 𝕧,abs_sum_le_sum_abs → 𝕨
open Fintype renaming piFinset → 𝓀,mem_piFinset → 𝓈
open Nat renaming mem_primeFactors → 𝒩,cast_nonneg → 𝒯,prod_primeFactors_of_squarefree → 𝒳,prime_of_mem_primeFactors → 𝒴,le_of_dvd → 𝒸,mem_divisors → 𝒻,mul_div_cancel' → 𝓂,dvd_of_mem_divisors → 𝓃,squarefree_mul_iff → 𝓇,primeFactors_mul → 𝓋,squarefree_iff_prime_squarefree → 𝓐,div_dvd_of_dvd → 𝓑,prod_factorization_pow_eq_self → 𝓒,dvd_of_mem_primeFactors → 𝓙,gcd_dvd_right → 𝓜,gcd_dvd_left → 𝓦,lcm_ne_zero → 𝓩,primeFactors_mono → 𝓬,factorization_def → 𝓭,cast_prod → 𝓱,primeFactors_prod_primeFactors → 𝓲,cast_sub → 𝓴,factorial_pos → 𝓵,dvd_factorial → 𝓶,mul_pos → 𝓺,lcm_dvd_mul → 𝓻,mul_div_le → 𝓽,floor → 𝓿,pos_of_mem_divisors → 𝔀,primeFactors_prod → 𝔇,pos_of_dvd_of_pos → 𝔈,div_pos → 𝔐,lt_floor_add_one → 𝔑,div_le_div_right → 𝔒,mul_le_mul_left → 𝔙,pos_of_ne_zero → 𝔚,sub_pos_of_lt → 𝔜,le_self_pow → 𝔬,dvd_gcd_iff → 𝔭,div_add_mod → 𝔮,succ_pos → 𝔰,floor_le → 𝔱,cast_mul → 𝔲,zero_le → 𝔳,odd_iff → 𝔴,dvd_gcd → 𝔵,mod_lt → 𝔷,ceil → 𝔸
open Nat.Coprime renaming disjoint_primeFactors → 𝓫
open Real renaming log → 𝒪,rpow_nonneg → 𝒱,rpow_natCast → 𝒿,rpow_mul → 𝓖,norm_of_nonneg → 𝓗,rpow_le_rpow → 𝓛,rpow_pos_of_pos → 𝓮,rpow_le_rpow_of_exponent_le → 𝓳,rpow_add → 𝓾,log_le_log → 𝔪,log_rpow → 𝔯,tendsto_log_atTop → 𝕪,rpow_one → 𝕫,one_le_rpow → 𝕬,log_nonneg → 𝕭,log_mul → 𝕮,log_le_sub_one_of_pos → 𝕯
open Set renaming InjOn → 𝓹
open ZMod renaming natCast_eq_zero_iff → 𝓏,card → 𝔶,chineseRemainder → 𝕩


-- Problem: Erdős Problem 17 — upper BES
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/17.lean:56 (declaration Erdos17.erdos_17.variants.upper_BES)
-- Credit: @akhtyamovpavel (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Elementary proof of Blecksmith-Erdos-Selfridge (1999):
clusterPrimeCount x = O(x / (log x)^A) for every A > 0.
-/

open Filter Asymptotics Real BigOperators
open scoped Classical

namespace Erdos17BES

/- Block 1: Cluster primes imply prime (K + 1)-tuples -/

def gapM : ℕ → ℕ
  | 0 => 9
  | i + 1 => (gapM i + 3).factorial + gapM i + 2

lemma gapM_ge_nine (i : ℕ) : 9 ≤ gapM i := by
  induction i with
  | zero => decide
  | succ i ih =>
    simp only [gapM]
    omega

lemma gapM_odd (i : ℕ) : Odd (gapM i) := by
  induction i with
  | zero => decide
  | succ i ih =>
    simp only [gapM]
    have hge : 2 ≤ gapM i + 3 := by have := gapM_ge_nine i; omega
    have h2 : 2 ∣ (gapM i + 3).factorial := 𝓶                 (by decide) hge
    rcases h2 with ⟨k, hk⟩
    rcases ih with ⟨m, hm⟩
    exact ⟨k + m + 1, by omega⟩

lemma gapM_strictMono : StrictMono gapM := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  simp only [gapM]
  have hpos := 𝓵                 (gapM i + 3)
  omega

lemma gapM_not_prime (i : ℕ) : ¬ (gapM i).Prime := by
  induction i with
  | zero => decide
  | succ i _ =>
    simp only [gapM]
    have hge := gapM_ge_nine i
    have hdvd : gapM i + 2 ∣ (gapM i + 3).factorial :=
      𝓶                 (by omega) (by omega)
    have hdvd2 : gapM i + 2 ∣ (gapM i + 3).factorial + gapM i + 2 := by
      have : (gapM i + 3).factorial + gapM i + 2 = (gapM i + 3).factorial + (gapM i + 2) := by omega
      rw [this]
      exact dvd_add hdvd dvd_rfl
    have hpos := 𝓵                 (gapM i + 3)
    intro hp
    rcases hp.eq_one_or_self_of_dvd (gapM i + 2) hdvd2 with h1 | hself <;> omega

lemma gapM_composite_interval {i t : ℕ} (h1 : gapM (i + 1) - gapM i ≤ t)
    (h2 : t ≤ gapM (i + 1)) : ¬ t.Prime := by
  have hgap : gapM (i + 1) = (gapM i + 3).factorial + gapM i + 2 := rfl
  have hge := gapM_ge_nine i
  have hpos := 𝓵                 (gapM i + 3)
  set s := t - (gapM i + 3).factorial with hs
  have hs1 : 2 ≤ s := by omega
  have hs2 : s ≤ gapM i + 2 := by omega
  have ht : t = (gapM i + 3).factorial + s := by omega
  have hdvd : s ∣ (gapM i + 3).factorial :=
    𝓶                 (by omega) (by omega)
  have hdvd_t : s ∣ t := by
    rw [ht]
    exact dvd_add hdvd dvd_rfl
  intro hp
  rcases hp.eq_one_or_self_of_dvd s hdvd_t with h1s | hself <;> omega

def shiftSet (i : ℕ) : Finset ℕ :=
  ((𝒷            (gapM i)).filter (fun r => r.Prime ∧ Odd r)).image (fun r => gapM i - r)

lemma shiftSet_pos {i d : ℕ} (hd : d ∈ shiftSet i) : 0 < d ∧ d < gapM i := by
  simp only [shiftSet, 𝒹               , 𝒜                , 𝓊               ] at hd
  rcases hd with ⟨r, ⟨hr, hrp, -⟩, rfl⟩
  have h2 := hrp.two_le
  omega

lemma shiftSet_gt_prev {i d : ℕ} (hd : d ∈ shiftSet (i + 1)) : gapM i < d := by
  simp only [shiftSet, 𝒹               , 𝒜                , 𝓊               ] at hd
  rcases hd with ⟨r, ⟨hr, hrp, -⟩, rfl⟩
  have hlt : r < gapM (i + 1) - gapM i := by
    by_contra! hge
    exact gapM_composite_interval hge (le_of_lt hr) hrp
  have hm : gapM i < gapM (i + 1) := gapM_strictMono (Nat.lt_succ_self i)
  omega

lemma cluster_prime_has_shift {p i : ℕ} (hp : Erdos17.IsClusterPrime p) (hgt : gapM i < p) :
    ∃ d ∈ shiftSet i, (p - d).Prime ∧ d < p := by
  have hge9 := gapM_ge_nine i
  have hp_odd : Odd p := by
    rcases hp.1.eq_two_or_odd with rfl | hodd
    · omega
    · exact 𝔴.mpr           hodd
  have hm_odd := gapM_odd i
  have heven : Even (p - gapM i) := by
    rcases hp_odd with ⟨a, ha⟩
    rcases hm_odd with ⟨b, hb⟩
    exact ⟨a - b, by omega⟩
  have hle : ((p - gapM i : ℕ) : ℤ) ≤ (p : ℤ) - 3 := by omega
  obtain ⟨q₁, q₂, hq1p, hq2p, hq1le, hq2le, heq⟩ := hp.2 heven hle
  have hq_eq : p - gapM i + q₂ = q₁ := by omega
  have hq2_le : q₂ ≤ gapM i := by omega
  have hq2_ne : q₂ ≠ gapM i := by
    intro heq2
    exact gapM_not_prime i (heq2 ▸ hq2p)
  have hq2_lt : q₂ < gapM i := lt_of_le_of_ne hq2_le hq2_ne
  have hq2_odd : Odd q₂ := by
    rcases hq2p.eq_two_or_odd with rfl | hodd
    · have hq1_even : Even q₁ := by
        rw [← hq_eq]
        rcases heven with ⟨k, hk⟩
        exact ⟨k + 1, by omega⟩
      have hq1_ge : 4 ≤ q₁ := by
        rcases heven with ⟨k, hk⟩
        have hpos : 0 < p - gapM i := by omega
        omega
      rcases hq1p.eq_two_or_odd with h2 | hodd1
      · omega
      · rcases hq1_even with ⟨r, hr⟩
        omega
    · exact 𝔴.mpr           hodd
  refine ⟨gapM i - q₂, ?_, ?_, ?_⟩
  · simp only [shiftSet, 𝒹               , 𝒜                , 𝓊               ]
    exact ⟨q₂, ⟨hq2_lt, hq2p, hq2_odd⟩, rfl⟩
  · have hpd : p - (gapM i - q₂) = q₁ := by omega
    rw [hpd]
    exact hq1p
  · omega

def validTuples (K : ℕ) : Finset (Fin K → ℕ) :=
  𝓀                (fun i : Fin K => shiftSet i.val)

def tupleShift {K : ℕ} (d : Fin K → ℕ) : Fin (K + 1) → ℕ :=
  Fin.cases 0 d

lemma tupleShift_zero {K : ℕ} (d : Fin K → ℕ) : tupleShift d 0 = 0 := rfl

lemma validTuples_strictMono {K : ℕ} {d : Fin K → ℕ} (hd : d ∈ validTuples K) :
    StrictMono (tupleShift d) := by
  have hd_mem : ∀ i : Fin K, d i ∈ shiftSet i.val := by
    simpa [validTuples] using hd
  have hmono_d : StrictMono d := by
    intro i j hij
    have hi : d i < gapM i.val := (shiftSet_pos (hd_mem i)).2
    obtain ⟨k, hk⟩ : ∃ k, j.val = k + 1 := ⟨j.val - 1, by omega⟩
    have hle : gapM i.val ≤ gapM k := gapM_strictMono.monotone (by omega)
    have hj_mem : d j ∈ shiftSet (k + 1) := hk ▸ hd_mem j
    have hj : gapM k < d j := shiftSet_gt_prev hj_mem
    omega
  intro a b hab
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => exact absurd hab (lt_irrefl _)
    | succ j => exact (shiftSet_pos (hd_mem j)).1
  | succ i =>
    cases b using Fin.cases with
    | zero => exact absurd hab (Nat.not_lt_zero _)
    | succ j => exact hmono_d (Fin.succ_lt_succ_iff.mp hab)

lemma validTuples_lt_gapM {K : ℕ} {d : Fin K → ℕ} (hd : d ∈ validTuples K) (j : Fin (K + 1)) :
    tupleShift d j < gapM K := by
  have hd_mem : ∀ i : Fin K, d i ∈ shiftSet i.val := by
    simpa [validTuples] using hd
  refine Fin.cases ?_ (fun i => ?_) j
  · have := gapM_ge_nine K
    simp only [tupleShift_zero]
    omega
  · simp only [tupleShift, Fin.cases_succ]
    have hi : d i < gapM i.val := (shiftSet_pos (hd_mem i)).2
    have hlt : gapM i.val < gapM K := gapM_strictMono i.isLt
    omega

lemma clusterPrimeCount_le_tuples (K x : ℕ) :
    (Erdos17.clusterPrimeCount x : ℝ) ≤ (gapM K + 1 : ℝ) +
      ∑ d ∈ validTuples K,
        (((𝒢          0 x).filter (fun p => ∀ j : Fin (K + 1), (p - tupleShift d j).Prime)).card : ℝ) := by
  have hset : {p : ℕ | p ≤ x ∧ Erdos17.IsClusterPrime p} =
      ↑((𝒢          0 x).filter Erdos17.IsClusterPrime) := by
    ext p
    simp [𝒥             ]
  have hcard : Erdos17.clusterPrimeCount x =
      ((𝒢          0 x).filter Erdos17.IsClusterPrime).card := by
    rw [Erdos17.clusterPrimeCount, hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hcard]
  norm_cast
  set S := (𝒢          0 x).filter Erdos17.IsClusterPrime
  have hsub : S ⊆ 𝒢          0 (gapM K) ∪
      (validTuples K).biUnion (fun d =>
        (𝒢          0 x).filter (fun p => ∀ j : Fin (K + 1), (p - tupleShift d j).Prime)) := by
    intro p hp
    simp only [S, 𝒜                , 𝒥             ] at hp
    rcases hp with ⟨⟨_, hpx⟩, hcp⟩
    rw [𝓁               , 𝒥             , 𝔏                 ]
    rcases le_or_gt p (gapM K) with hle | hgt
    · exact Or.inl ⟨𝔳           p, hle⟩
    · refine Or.inr ?_
      have hchoice : ∀ i : Fin K, ∃ d ∈ shiftSet i.val, (p - d).Prime := by
        intro i
        have hi : gapM i.val < p := lt_trans (gapM_strictMono i.isLt) hgt
        obtain ⟨d, hd, hpd, -⟩ := cluster_prime_has_shift hcp hi
        exact ⟨d, hd, hpd⟩
      choose d hd using hchoice
      refine ⟨d, ?_, ?_⟩
      · simpa [validTuples] using fun i => (hd i).1
      · simp only [𝒜                , 𝒥             ]
        refine ⟨⟨𝔳           p, hpx⟩, Fin.cases ?_ (fun i => ?_)⟩
        · simp only [tupleShift, Fin.cases_zero, Nat.sub_zero]
          exact hcp.1
        · exact (hd i).2
  have h1 := 𝓍                   hsub
  have h2 := 𝔃                    (𝒢          0 (gapM K))
    ((validTuples K).biUnion (fun d =>
      (𝒢          0 x).filter (fun p => ∀ j : Fin (K + 1), (p - tupleShift d j).Prime)))
  have h3 : ((validTuples K).biUnion (fun d =>
      (𝒢          0 x).filter (fun p => ∀ j : Fin (K + 1), (p - tupleShift d j).Prime))).card ≤
      ∑ d ∈ validTuples K,
        ((𝒢          0 x).filter (fun p => ∀ j : Fin (K + 1), (p - tupleShift d j).Prime)).card :=
    𝕦                     
  have hIcc : (𝒢          0 (gapM K)).card = gapM K + 1 := by simp
  omega

/- Block 2A: Selberg sieve weights, GoodMod, and divisor identities -/

def GoodMod (P₀ d : ℕ) : Prop :=
  Squarefree d ∧ ∀ p ∈ d.primeFactors, P₀ < p

noncomputable def S_R (P₀ R : ℕ) : Finset ℕ :=
  (𝒢          1 R).filter (GoodMod P₀)

def ω (k1 d : ℕ) : ℕ := k1 ^ d.primeFactors.card

noncomputable def h_val (k1 d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, ((p : ℝ) - k1) / (k1 : ℝ)

noncomputable def G_val (k1 P₀ R : ℕ) : ℝ :=
  ∑ k ∈ S_R P₀ R, (h_val k1 k)⁻¹

lemma goodMod_pos {P₀ d : ℕ} (hd : GoodMod P₀ d) : 0 < d :=
  𝔚                  hd.1.ne_zero

lemma goodMod_one (P₀ : ℕ) : GoodMod P₀ 1 :=
  ⟨squarefree_one, by simp⟩

lemma goodMod_dvd {P₀ d k : ℕ} (hd : GoodMod P₀ d) (hk : k ∣ d) : GoodMod P₀ k :=
  ⟨hd.1.squarefree_of_dvd hk, fun p hp => hd.2 p (𝓬                     hk hd.1.ne_zero hp)⟩

lemma goodMod_mul {P₀ a b : ℕ} (ha : GoodMod P₀ a) (hb : GoodMod P₀ b) (hab : Nat.Coprime a b) :
    GoodMod P₀ (a * b) := by
  refine ⟨𝓇.mpr                      ⟨hab, ha.1, hb.1⟩, fun p hp => ?_⟩
  rw [𝓋                    ha.1.ne_zero hb.1.ne_zero, 𝓁               ] at hp
  rcases hp with hp | hp
  · exact ha.2 p hp
  · exact hb.2 p hp

lemma goodMod_lcm {P₀ a b : ℕ} (ha : GoodMod P₀ a) (hb : GoodMod P₀ b) :
    GoodMod P₀ (Nat.lcm a b) := by
  have hlcm0 : Nat.lcm a b ≠ 0 := 𝓩               ha.1.ne_zero hb.1.ne_zero
  have hsq : Squarefree (Nat.lcm a b) := by
    rw [𝓐                                  ]
    intro p hp ⟨k, hk⟩
    have hdvd : p * p ∣ Nat.lcm a b := ⟨k, hk⟩
    have hlcm_dvd : Nat.lcm a b = a * (b / Nat.gcd a b) := by
      rw [Nat.lcm, Nat.mul_div_assoc _ (𝓜                 a b)]
    have hcop : Nat.Coprime a (b / Nat.gcd a b) := by
      rw [Nat.gcd_comm]
      exact (Nat.coprime_div_gcd_of_squarefree hb.1 ha.1.ne_zero).symm
    have hp_dvd : p * p ∣ a * (b / Nat.gcd a b) := hlcm_dvd ▸ hdvd
    have hsq_b : Squarefree (b / Nat.gcd a b) := hb.1.squarefree_of_dvd (𝓑                  (𝓜                 a b))
    have hsq_lcm : Squarefree (a * (b / Nat.gcd a b)) :=
      𝓇.mpr                      ⟨hcop, ha.1, hsq_b⟩
    exact 𝓐.mp                                   hsq_lcm p hp hp_dvd
  refine ⟨hsq, fun p hp => ?_⟩
  have hdvd : p ∣ a * b := (𝒩.mp                    hp).2.1.trans (𝓻               a b)
  rcases (𝒩.mp                    hp).1.dvd_mul.mp hdvd with hpa | hpb
  · exact ha.2 p (𝒩.mpr                    ⟨(𝒩.mp                    hp).1, hpa, ha.1.ne_zero⟩)
  · exact hb.2 p (𝒩.mpr                    ⟨(𝒩.mp                    hp).1, hpb, hb.1.ne_zero⟩)

lemma ω_one (k1 : ℕ) : ω k1 1 = 1 := by simp [ω]

lemma h_val_one (k1 : ℕ) : h_val k1 1 = 1 := by simp [h_val]

lemma ω_mul_coprime {k1 a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : Nat.Coprime a b) :
    ω k1 (a * b) = ω k1 a * ω k1 b := by
  simp only [ω, 𝓋                    ha hb]
  rw [𝓅                             (𝓫                                 hab), pow_add]

lemma h_val_mul_coprime {k1 a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : Nat.Coprime a b) :
    h_val k1 (a * b) = h_val k1 a * h_val k1 b := by
  simp only [h_val, 𝓋                    ha hb]
  exact 𝔗                 (𝓫                                 hab)

lemma h_val_pos {k1 P₀ d : ℕ} (hk1 : 1 ≤ k1) (hP0 : k1 ≤ P₀) (hd : GoodMod P₀ d) :
    0 < h_val k1 d := by
  refine 𝓎               fun p hp => ?_
  have hp_gt : k1 < p := lt_of_le_of_lt hP0 (hd.2 p hp)
  have h1 : (k1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt
  have hk0 : (0 : ℝ) < (k1 : ℝ) := by exact_mod_cast hk1
  exact div_pos (sub_pos.mpr h1) hk0

lemma G_val_ge_one {k1 P₀ R : ℕ} (hk1 : 1 ≤ k1) (hP0 : k1 ≤ P₀) (hR : 1 ≤ R) :
    1 ≤ G_val k1 P₀ R := by
  have hmem : 1 ∈ S_R P₀ R := by
    simp only [S_R, 𝒜                , 𝒥             ]
    exact ⟨⟨le_rfl, hR⟩, goodMod_one P₀⟩
  have h1 : (1 : ℝ) = (h_val k1 1)⁻¹ := by simp [h_val_one]
  rw [h1]
  refine 𝕌                    (f := fun k => (h_val k1 k)⁻¹) (fun k hk => ?_) hmem
  simp only [S_R, 𝒜                ] at hk
  exact inv_nonneg.mpr (le_of_lt (h_val_pos hk1 hP0 hk.2))

lemma ω_pow_four_le {k1 P₀ d : ℕ} (hP0 : k1 ^ 4 ≤ P₀) (hd : GoodMod P₀ d) :
    (ω k1 d) ^ 4 ≤ d := by
  rw [ω, ← pow_mul, mul_comm, pow_mul]
  calc
    (k1 ^ 4) ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, k1 ^ 4 := by simp
    _ ≤ ∏ p ∈ d.primeFactors, p := by
      refine 𝔂                    fun p hp => ?_
      have := hd.2 p hp
      omega
    _ = d := 𝒳                                   hd.1

lemma ω_real_le_rpow {k1 P₀ d : ℕ} (hP0 : k1 ^ 4 ≤ P₀) (hd : GoodMod P₀ d) :
    (ω k1 d : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 4) := by
  have hle : ((ω k1 d : ℝ) ^ 4) ≤ (d : ℝ) := by exact_mod_cast ω_pow_four_le hP0 hd
  calc
    (ω k1 d : ℝ) = ((ω k1 d : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
      rw [← 𝒿                , ← 𝓖             (𝒯               _)]
      norm_num
    _ ≤ (d : ℝ) ^ ((1 : ℝ) / 4) :=
      𝓛                 (pow_nonneg (𝒯               _) 4) hle (by norm_num)

lemma ω_lcm_le_mul {k1 P₀ a b : ℕ} (hk1 : 1 ≤ k1) (ha : GoodMod P₀ a) (hb : GoodMod P₀ b) :
    ω k1 (Nat.lcm a b) ≤ ω k1 a * ω k1 b := by
  simp only [ω, ← pow_add]
  refine Nat.pow_le_pow_right hk1 ?_
  have hsub : (Nat.lcm a b).primeFactors ⊆ a.primeFactors ∪ b.primeFactors := by
    intro p hp
    have hdvd : p ∣ a * b := (𝒩.mp                    hp).2.1.trans (𝓻               a b)
    rw [← 𝓋                    ha.1.ne_zero hb.1.ne_zero]
    exact 𝒩.mpr                    ⟨(𝒩.mp                    hp).1, hdvd, mul_ne_zero ha.1.ne_zero hb.1.ne_zero⟩
  exact (𝓍                   hsub).trans (𝔃                    _ _)

lemma sum_divisors_eq_sum_powerset {d : ℕ} (hd : Squarefree d) (g : ℕ → ℝ) :
    ∑ k ∈ d.divisors, g k = ∑ t ∈ d.primeFactors.powerset, g (∏ p ∈ t, p) := by
  symm
  refine 𝕆               (fun t _ => ∏ p ∈ t, p) (fun k _ => k.primeFactors)
    (fun t ht => ?_) (fun k hk => ?_) (fun t ht => ?_) (fun k hk => ?_) (fun _ _ => rfl)
  · rw [𝓌                  ] at ht
    rw [𝒻               ]
    refine ⟨?_, hd.ne_zero⟩
    calc
      ∏ p ∈ t, p ∣ ∏ p ∈ d.primeFactors, p := 𝕓                              _ _ _ ht
      _ = d := 𝒳                                   hd
  · rw [𝓌                  ]
    exact 𝓬                     (𝓃                       hk) hd.ne_zero
  · rw [𝓌                  ] at ht
    exact 𝔇                     fun p hp => 𝒴                             (ht hp)
  · exact 𝒳                                   (hd.squarefree_of_dvd (𝓃                       hk))

lemma h_val_prod_primes {k1 : ℕ} {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    h_val k1 (∏ p ∈ t, p) = ∏ p ∈ t, ((p : ℝ) - k1) / (k1 : ℝ) := by
  rw [h_val, 𝔇                     ht]

lemma sum_h_divisors {k1 P₀ d : ℕ} (hk1 : 1 ≤ k1) (hd : GoodMod P₀ d) :
    ∑ k ∈ d.divisors, h_val k1 k = (d : ℝ) / (ω k1 d : ℝ) := by
  rw [sum_divisors_eq_sum_powerset hd.1]
  have h1 : ∀ t ∈ d.primeFactors.powerset,
      h_val k1 (∏ p ∈ t, p) = ∏ p ∈ t, ((p : ℝ) - k1) / (k1 : ℝ) := by
    intro t ht
    rw [𝓌                  ] at ht
    exact h_val_prod_primes fun p hp => 𝒴                             (ht hp)
  rw [𝒦                rfl h1, ← 𝔄                  ]
  have hk0 : (k1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : k1 ≠ 0)
  have h2 : ∏ p ∈ d.primeFactors, (1 + ((p : ℝ) - k1) / (k1 : ℝ)) =
      ∏ p ∈ d.primeFactors, ((p : ℝ) / (k1 : ℝ)) := by
    refine 𝒰                 rfl fun p _ => ?_
    field_simp
    ring
  rw [h2, 𝓥                      , 𝓚                , ω]
  push_cast
  rw [← 𝓱            , 𝒳                                   hd.1]

lemma sum_inv_h_divisors {k1 P₀ d : ℕ} (hk1 : 1 ≤ k1) (hP0 : k1 ≤ P₀) (hd : GoodMod P₀ d) :
    ∑ r ∈ d.divisors, (h_val k1 r)⁻¹ = (d : ℝ) / ((ω k1 d : ℝ) * h_val k1 d) := by
  rw [sum_divisors_eq_sum_powerset hd.1]
  have h1 : ∀ t ∈ d.primeFactors.powerset,
      (h_val k1 (∏ p ∈ t, p))⁻¹ = ∏ p ∈ t, (((p : ℝ) - k1) / (k1 : ℝ))⁻¹ := by
    intro t ht
    rw [𝓌                  ] at ht
    rw [h_val_prod_primes fun p hp => 𝒴                             (ht hp), 𝓣                      ]
  rw [𝒦                rfl h1, ← 𝔄                  ]
  have h2 : ∏ p ∈ d.primeFactors, (1 + (((p : ℝ) - k1) / (k1 : ℝ))⁻¹) =
      ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - k1)) := by
    refine 𝒰                 rfl fun p hp => ?_
    have hp_gt : (k1 : ℝ) < (p : ℝ) := by exact_mod_cast lt_of_le_of_lt hP0 (hd.2 p hp)
    have hk0 : (k1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : k1 ≠ 0)
    have hpk0 : (p : ℝ) - k1 ≠ 0 := sub_ne_zero.mpr hp_gt.ne'
    field_simp
    ring
  rw [h2, 𝓥                      ]
  have hden : ∏ p ∈ d.primeFactors, ((p : ℝ) - k1) = (ω k1 d : ℝ) * h_val k1 d := by
    rw [h_val, 𝓥                      , 𝓚                , ω]
    have hk0 : ((k1 : ℝ) ^ d.primeFactors.card) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (by omega : k1 ≠ 0))
    push_cast
    field_simp
  rw [← 𝓱            , 𝒳                                   hd.1, hden]

/- Block 2B: CRT residue counting for GoodMod d -/

def polyProd {K : ℕ} (c : Fin (K + 1) → ℕ) (n : ℕ) : ℕ :=
  ∏ j : Fin (K + 1), (n - c j)

noncomputable def polyRoots {K : ℕ} (c : Fin (K + 1) → ℕ) (d : ℕ) [NeZero d] : Finset (ZMod d) :=
  𝓨.filter           (fun r => (∏ j : Fin (K + 1), (r - (c j : ZMod d))) = 0)

lemma card_polyRoots_prime {K P₀ p : ℕ} {c : Fin (K + 1) → ℕ}
    (hc : StrictMono c) (hc_le : ∀ j, c j ≤ P₀) (hp : p.Prime) (hp_gt : P₀ < p) [NeZero p] :
    (polyRoots c p).card = K + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hsub : polyRoots c p = 𝕚            (fun j : Fin (K + 1) => (c j : ZMod p)) 𝓨           := by
    ext r
    simp only [polyRoots, 𝒜                , 𝒾              , true_and, 𝒹               ]
    rw [𝕏                      ]
    constructor
    · rintro ⟨j, _, hj⟩
      exact ⟨j, (sub_eq_zero.mp hj).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, 𝒾               j, sub_self _⟩
  rw [hsub, 𝕢                              _ ?_, 𝓷              ]
  have hlt_absurd : ∀ {u v : Fin (K + 1)}, u < v → (c u : ZMod p) = (c v : ZMod p) → False := by
    intro u v hlt huv
    have hclt : c u < c v := hc hlt
    have hcle : c v < p := lt_of_le_of_lt (hc_le v) hp_gt
    have hdvd : p ∣ c v - c u := by
      rw [← 𝓏                       , 𝓴            (le_of_lt hclt), huv, sub_self]
    have := 𝒸             (𝔜                 hclt) hdvd
    omega
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim (hlt_absurd hlt hij)
  · rfl
  · exact False.elim (hlt_absurd hgt hij.symm)

lemma card_polyRoots {K P₀ d : ℕ} {c : Fin (K + 1) → ℕ}
    (hc : StrictMono c) (hc_le : ∀ j, c j ≤ P₀) (hd : GoodMod P₀ d) [NeZero d] :
    (polyRoots c d).card = ω (K + 1) d := by
  induction hd_card : d.primeFactors.card generalizing d with
  | zero =>
    have hd1 : d = 1 := by
      rw [← 𝒳                                   hd.1, 𝕤.mp                   hd_card, 𝕒                ]
    subst hd1
    simp only [ω_one, polyRoots]
    have huniv : 𝓨.filter           (fun r : ZMod 1 => (∏ j : Fin (K + 1), (r - (c j : ZMod 1))) = 0) =
        𝓨           := by
      ext r
      simp [Subsingleton.elim _ (0 : ZMod 1)]
    rw [huniv, 𝕝               , 𝔶        ]
  | succ m ih =>
    have hd_ne1 : d ≠ 1 := by
      intro h1
      subst h1
      simp at hd_card
    let p := d.minFac
    have hp : p.Prime := Nat.minFac_prime hd_ne1
    have hpd : p ∣ d := Nat.minFac_dvd d
    set d' := d / p with hd'
    have hmul : p * d' = d := 𝓂                   hpd
    have hd'_good : GoodMod P₀ d' := goodMod_dvd hd (𝓑                  hpd)
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero d' := ⟨hd'_good.1.ne_zero⟩
    have : NeZero (p * d') := ⟨mul_ne_zero hp.ne_zero hd'_good.1.ne_zero⟩
    have hcop : Nat.Coprime p d' := by
      rw [hp.coprime_iff_not_dvd]
      intro hpd'
      have hpp : p * p ∣ d := by
        rw [← hmul]
        exact mul_dvd_mul_left p hpd'
      exact 𝓐.mp                                   hd.1 p hp hpp
    have hp_mem : p ∈ d.primeFactors := 𝒩.mpr                    ⟨hp, hpd, hd.1.ne_zero⟩
    have hp_gt : P₀ < p := hd.2 p hp_mem
    have hpf : d.primeFactors = insert p d'.primeFactors := by
      rw [← hmul, 𝓋                    hp.ne_zero hd'_good.1.ne_zero, Nat.Prime.primeFactors hp]
      simp
    have hp_not_mem : p ∉ d'.primeFactors := by
      intro hp'
      have hpd' : p ∣ d' := 𝓙                           hp'
      exact hp.coprime_iff_not_dvd.mp hcop hpd'
    have hcard_d' : d'.primeFactors.card = m := by
      rw [hpf, 𝓸                            hp_not_mem] at hd_card
      omega
    have ih_d' := ih hd'_good hcard_d'
    have hroots_p := card_polyRoots_prime hc hc_le hp hp_gt
    let e := 𝕩                     hcop
    have hbij : (polyRoots c (p * d')).card = (polyRoots c p ×ˢ polyRoots c d').card := by
      refine 𝕥               (fun r _ => e r) (fun r hr => ?_) (fun r₁ _ r₂ _ h => e.injective h)
        (fun ab hab => ?_)
      · simp only [polyRoots, 𝒜                , 𝓆                 ] at hr ⊢
        have he0 : e (∏ j : Fin (K + 1), (r - (c j : ZMod (p * d')))) = 0 := by rw [hr.2, map_zero]
        have he_prod : e (∏ j : Fin (K + 1), (r - (c j : ZMod (p * d')))) =
            (∏ j : Fin (K + 1), ((e r).1 - (c j : ZMod p)),
             ∏ j : Fin (K + 1), ((e r).2 - (c j : ZMod d'))) := by
          rw [map_prod]
          have hc_eq : ∀ j : Fin (K + 1), e (c j : ZMod (p * d')) = ((c j : ZMod p), (c j : ZMod d')) := by
            intro j
            ext <;> simp [map_natCast]
          have h1 : (∏ j : Fin (K + 1), e (r - (c j : ZMod (p * d')))).1 =
              ∏ j : Fin (K + 1), ((e r).1 - (c j : ZMod p)) := by
            rw [Prod.fst_prod]
            refine 𝒰                 rfl fun j _ => ?_
            rw [map_sub, hc_eq j, Prod.fst_sub]
          have h2 : (∏ j : Fin (K + 1), e (r - (c j : ZMod (p * d')))).2 =
              ∏ j : Fin (K + 1), ((e r).2 - (c j : ZMod d')) := by
            rw [Prod.snd_prod]
            refine 𝒰                 rfl fun j _ => ?_
            rw [map_sub, hc_eq j, Prod.snd_sub]
          exact Prod.ext h1 h2
        rw [he_prod, Prod.mk_eq_zero] at he0
        exact ⟨⟨𝒾               _, he0.1⟩, ⟨𝒾               _, he0.2⟩⟩
      · simp only [𝓆                 , polyRoots, 𝒜                ] at hab ⊢
        refine ⟨e.symm ab, ⟨𝒾               _, ?_⟩, e.apply_symm_apply ab⟩
        apply e.injective
        rw [map_zero]
        have hc_eq : ∀ j : Fin (K + 1), e (c j : ZMod (p * d')) = ((c j : ZMod p), (c j : ZMod d')) := by
          intro j
          ext <;> simp [map_natCast]
        have h1 : (e (∏ j : Fin (K + 1), (e.symm ab - (c j : ZMod (p * d'))))).1 = 0 := by
          rw [map_prod, Prod.fst_prod]
          trans ∏ j : Fin (K + 1), (ab.1 - (c j : ZMod p))
          · refine 𝒰                 rfl fun j _ => ?_
            rw [map_sub, e.apply_symm_apply ab, hc_eq j, Prod.fst_sub]
          · exact hab.1.2
        have h2 : (e (∏ j : Fin (K + 1), (e.symm ab - (c j : ZMod (p * d'))))).2 = 0 := by
          rw [map_prod, Prod.snd_prod]
          trans ∏ j : Fin (K + 1), (ab.2 - (c j : ZMod d'))
          · refine 𝒰                 rfl fun j _ => ?_
            rw [map_sub, e.apply_symm_apply ab, hc_eq j, Prod.snd_sub]
          · exact hab.2.2
        exact Prod.ext h1 h2
    have hω : ω (K + 1) d = (K + 1) * ω (K + 1) d' := by
      simp only [ω, hpf, 𝓸                            hp_not_mem, pow_succ']
    have hpd_card : (polyRoots c d).card = (polyRoots c (p * d')).card := by
      have helper : ∀ {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂], d₁ = d₂ →
          (polyRoots c d₁).card = (polyRoots c d₂).card := by
        intro d₁ d₂ _ _ heq
        subst heq
        rfl
      exact helper hmul.symm
    rw [hω, hpd_card, hbij, 𝕠                  , hroots_p, ih_d']

lemma zmod_cast_injOn_Ico {a d L : ℕ} (hL : L ≤ d) :
    𝓹         (fun n : ℕ => (n : ZMod d)) ↑(𝒬          a (a + L)) := by
  have hlt_absurd : ∀ {u v : ℕ}, u ∈ 𝒬          a (a + L) → v ∈ 𝒬          a (a + L) →
      (u : ZMod d) = (v : ZMod d) → u < v → False := by
    intro u v hu hv huv hlt
    simp only [𝓉             ] at hu hv
    have hdvd : d ∣ v - u := by
      rw [← 𝓏                       , 𝓴            (le_of_lt hlt), huv, sub_self]
    have := 𝒸             (𝔜                 hlt) hdvd
    omega
  intro x hx y hy hxy
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact False.elim (hlt_absurd hx hy hxy hlt)
  · rfl
  · exact False.elim (hlt_absurd hy hx hxy.symm hgt)

lemma card_Ico_mod_block {a d : ℕ} (hd : 0 < d) (r : ZMod d) :
    ((𝒬          a (a + d)).filter (fun n : ℕ => (n : ZMod d) = r)).card = 1 := by
  have : NeZero d := ⟨hd.ne'⟩
  have himg : (𝒬          a (a + d)).image (fun n : ℕ => (n : ZMod d)) = 𝓨           := by
    apply 𝕛                     
    rw [𝕣                          (zmod_cast_injOn_Ico le_rfl), Nat.card_Ico, add_tsub_cancel_left]
    exact (𝔶         d).symm
  have hr_mem : r ∈ (𝒬          a (a + d)).image (fun n : ℕ => (n : ZMod d)) := by
    rw [himg]; exact 𝒾               r
  rw [𝒹               ] at hr_mem
  rcases hr_mem with ⟨n₀, hn₀, rfl⟩
  have hfilt : (𝒬          a (a + d)).filter (fun n : ℕ => (n : ZMod d) = (n₀ : ZMod d)) = {n₀} := by
    ext n
    simp only [𝒜                , 𝕕                   ]
    constructor
    · rintro ⟨hn, heq⟩
      exact zmod_cast_injOn_Ico le_rfl hn hn₀ heq
    · rintro rfl
      exact ⟨hn₀, rfl⟩
  rw [hfilt, 𝕟                    ]

lemma card_Ico_mod_le_one {a d L : ℕ} (hL : L ≤ d) (r : ZMod d) :
    ((𝒬          a (a + L)).filter (fun n : ℕ => (n : ZMod d) = r)).card ≤ 1 := by
  rw [𝕡                 ]
  intro x hx y hy
  simp only [𝒜                ] at hx hy
  exact zmod_cast_injOn_Ico hL hx.1 hy.1 (hx.2.trans hy.2.symm)

lemma card_Ico_mod_bounds {A d L : ℕ} (hd : 0 < d) (r : ZMod d) :
    L / d ≤ ((𝒬          A (A + L)).filter (fun n : ℕ => (n : ZMod d) = r)).card ∧
      ((𝒬          A (A + L)).filter (fun n : ℕ => (n : ZMod d) = r)).card ≤ L / d + 1 := by
  have hblocks : ∀ q a : ℕ,
      ((𝒬          a (a + q * d)).filter (fun n : ℕ => (n : ZMod d) = r)).card = q := by
    intro q
    induction q with
    | zero => intro a; simp
    | succ q ih =>
      intro a
      have hsplit : 𝒬          a (a + (q + 1) * d) =
          𝒬          a (a + q * d) ∪ 𝒬          (a + q * d) (a + q * d + d) := by
        ext n
        simp only [𝓉             , 𝓁               ]
        have : (q + 1) * d = q * d + d := by ring
        omega
      have hdisj : Disjoint (𝒬          a (a + q * d)) (𝒬          (a + q * d) (a + q * d + d)) :=
        𝓰                                   a (a + q * d) (a + q * d + d)
      rw [hsplit, 𝓯                  ,
        𝓅                             (hdisj.mono (𝒲                    _ _) (𝒲                    _ _)),
        ih a, card_Ico_mod_block hd r]
  set q := L / d
  set rem := L % d
  have hrem_lt : rem < d := 𝔷          L hd
  have hL_eq : L = q * d + rem := (𝔮               L d).symm.trans (by ring)
  have hsplit : 𝒬          A (A + L) =
      𝒬          A (A + q * d) ∪ 𝒬          (A + q * d) (A + q * d + rem) := by
    ext n
    simp only [𝓉             , 𝓁               ]
    omega
  have hdisj : Disjoint (𝒬          A (A + q * d)) (𝒬          (A + q * d) (A + q * d + rem)) :=
    𝓰                                   A (A + q * d) (A + q * d + rem)
  rw [hsplit, 𝓯                  ,
    𝓅                             (hdisj.mono (𝒲                    _ _) (𝒲                    _ _)),
    hblocks q A]
  have htail := card_Ico_mod_le_one (le_of_lt hrem_lt) r (a := A + q * d)
  omega

lemma count_polyProd_dvd {K P₀ A d L : ℕ} {c : Fin (K + 1) → ℕ}
    (hc : StrictMono c) (hc_le : ∀ j, c j ≤ P₀) (hA : P₀ ≤ A) (hd : GoodMod P₀ d) :
    |(((𝒬          A (A + L)).filter (fun n => d ∣ polyProd c n)).card : ℝ) -
      ((ω (K + 1) d : ℝ) / (d : ℝ)) * (L : ℝ)| ≤ (ω (K + 1) d : ℝ) := by
  have hd_pos := goodMod_pos hd
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hfilt : (𝒬          A (A + L)).filter (fun n : ℕ => d ∣ polyProd c n) =
      (polyRoots c d).biUnion (fun r => (𝒬          A (A + L)).filter (fun n : ℕ => (n : ZMod d) = r)) := by
    ext n
    simp only [𝒜                , 𝓉             , 𝔏                 , polyRoots, 𝒾              ,
      true_and]
    constructor
    · rintro ⟨hn, hdvd⟩
      refine ⟨(n : ZMod d), ?_, hn, rfl⟩
      rw [← 𝓏                       ] at hdvd
      have hcast : ((polyProd c n : ℕ) : ZMod d) =
          ∏ j : Fin (K + 1), ((n : ZMod d) - (c j : ZMod d)) := by
        simp only [polyProd, 𝓱            ]
        refine 𝒰                 rfl fun j _ => ?_
        rw [𝓴            ((hc_le j).trans (hA.trans hn.1))]
      exact hcast ▸ hdvd
    · rintro ⟨r, hr, hn, rfl⟩
      refine ⟨hn, ?_⟩
      rw [← 𝓏                       ]
      have hcast : ((polyProd c n : ℕ) : ZMod d) =
          ∏ j : Fin (K + 1), ((n : ZMod d) - (c j : ZMod d)) := by
        simp only [polyProd, 𝓱            ]
        refine 𝒰                 rfl fun j _ => ?_
        rw [𝓴            ((hc_le j).trans (hA.trans hn.1))]
      exact hcast.trans hr
  have hdisj : Set.PairwiseDisjoint (polyRoots c d : Set (ZMod d))
      (fun r => (𝒬          A (A + L)).filter (fun n : ℕ => (n : ZMod d) = r)) := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [𝓪                   ]
    intro n hn₁ hn₂
    simp only [𝒜                ] at hn₁ hn₂
    exact hne (hn₁.2.symm.trans hn₂.2)
  rw [hfilt, 𝕧                   hdisj, Nat.cast_sum]
  have hsum_target : ((ω (K + 1) d : ℝ) / (d : ℝ)) * (L : ℝ) =
      ∑ _r ∈ polyRoots c d, (L : ℝ) / (d : ℝ) := by
    rw [𝓔               , card_polyRoots hc hc_le hd, nsmul_eq_mul]
    ring
  rw [hsum_target, ← 𝕁                     ]
  refine (𝕨                         _ _).trans ?_
  calc
    ∑ r ∈ polyRoots c d, |(((𝒬          A (A + L)).filter (fun n : ℕ => (n : ZMod d) = r)).card : ℝ) -
        (L : ℝ) / (d : ℝ)|
      ≤ ∑ _r ∈ polyRoots c d, (1 : ℝ) := by
        refine 𝒽                 fun r _ => ?_
        obtain ⟨hlb, hub⟩ := card_Ico_mod_bounds hd_pos r (A := A) (L := L)
        have h1 : (L : ℝ) / (d : ℝ) - 1 ≤ (L / d : ℕ) := by
          have hq : (L : ℝ) < ((L / d : ℕ) + 1) * (d : ℝ) := by
            have := 𝔮               L d
            have := 𝔷          L hd_pos
            exact_mod_cast (by nlinarith : L < (L / d + 1) * d)
          have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
          linarith [(div_lt_iff₀ hd_r).mpr hq]
        have h2 : ((L / d : ℕ) : ℝ) ≤ (L : ℝ) / (d : ℝ) := by
          have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
          rw [le_div_iff₀ hd_r]
          exact_mod_cast Nat.div_mul_le_self L d
        have hlb_r : ((L / d : ℕ) : ℝ) ≤
            (((𝒬          A (A + L)).filter (fun n : ℕ => (n : ZMod d) = r)).card : ℝ) := by
          exact_mod_cast hlb
        have hub_r : (((𝒬          A (A + L)).filter (fun n : ℕ => (n : ZMod d) = r)).card : ℝ) ≤
            (L / d : ℕ) + 1 := by
          exact_mod_cast hub
        rw [abs_le]
        constructor <;> linarith
    _ = (ω (K + 1) d : ℝ) := by
        rw [𝓔               , card_polyRoots hc hc_le hd, nsmul_eq_mul, mul_one]

/- Block 2C: Selberg sieve weights, diagonalization, and upper bound -/

noncomputable def lam (k1 P₀ R d : ℕ) : ℝ :=
  (𝒞                          d : ℝ) / G_val k1 P₀ R *
    ((d : ℝ) / ((ω k1 d : ℝ) * h_val k1 d)) *
    ∑ m ∈ (𝒢          1 (R / d)).filter (fun m => GoodMod P₀ m ∧ Nat.Coprime m d), (h_val k1 m)⁻¹

lemma lam_one {k1 P₀ R : ℕ} (hk1 : 1 ≤ k1) (hP0 : k1 ≤ P₀) (hR : 1 ≤ R) :
    lam k1 P₀ R 1 = 1 := by
  have hG : 0 < G_val k1 P₀ R := lt_of_lt_of_le zero_lt_one (G_val_ge_one hk1 hP0 hR)
  have hfilt : (𝒢          1 (R / 1)).filter (fun m => GoodMod P₀ m ∧ Nat.Coprime m 1) = S_R P₀ R := by
    ext m
    simp [S_R]
  rw [lam, hfilt, 𝔥                                   , ω_one, h_val_one]
  simp only [Int.cast_one, Nat.cast_one, mul_one, div_one]
  change (1 : ℝ) / G_val k1 P₀ R * G_val k1 P₀ R = 1
  field_simp

lemma gcd_mul_eq_left_of_dvd_of_coprime {r m d : ℕ} (hrd : r ∣ d) (hm : Nat.Coprime m d) :
    Nat.gcd (r * m) d = r := by
  apply Nat.dvd_antisymm
  · have hcop_md : Nat.Coprime (Nat.gcd (r * m) d) m :=
      (Nat.coprime_comm.mp hm).coprime_dvd_left (𝓜                 _ _)
    have hdvd_rm : Nat.gcd (r * m) d ∣ r * m := 𝓦                _ _
    exact hcop_md.dvd_of_dvd_mul_right hdvd_rm
  · exact 𝔵           (dvd_mul_right r m) hrd

lemma abs_lam_le_one {k1 P₀ R d : ℕ} (hk1 : 1 ≤ k1) (hP0 : k1 ≤ P₀) (hR : 1 ≤ R)
    (hd : d ∈ S_R P₀ R) : |lam k1 P₀ R d| ≤ 1 := by
  have hG : 0 < G_val k1 P₀ R := lt_of_lt_of_le zero_lt_one (G_val_ge_one hk1 hP0 hR)
  simp only [S_R, 𝒜                , 𝒥             ] at hd
  rcases hd with ⟨⟨hd1, hdR⟩, hd_good⟩
  set M_d := (𝒢          1 (R / d)).filter (fun m => GoodMod P₀ m ∧ Nat.Coprime m d)
  have hsum_inv := sum_inv_h_divisors hk1 hP0 hd_good
  have hprod_sum : ((d : ℝ) / ((ω k1 d : ℝ) * h_val k1 d)) * ∑ m ∈ M_d, (h_val k1 m)⁻¹ =
      ∑ rm ∈ d.divisors ×ˢ M_d, (h_val k1 (rm.1 * rm.2))⁻¹ := by
    rw [← hsum_inv, 𝔊                 , 𝔉                 ]
    refine 𝒦                rfl fun r hr => 𝒦                rfl fun m hm => ?_
    have hrd : r ∣ d := 𝓃                       hr
    have hr0 : r ≠ 0 := (𝔀                       hr).ne'
    simp only [M_d, 𝒜                , 𝒥             ] at hm
    have hm0 : m ≠ 0 := by omega
    have hcop : Nat.Coprime r m := (hm.2.2.coprime_dvd_right hrd).symm
    rw [h_val_mul_coprime hr0 hm0 hcop, mul_inv]
  have hle_G : ∑ rm ∈ d.divisors ×ˢ M_d, (h_val k1 (rm.1 * rm.2))⁻¹ ≤ G_val k1 P₀ R := by
    rw [G_val]
    have hinj : 𝓹         (fun rm : ℕ × ℕ => rm.1 * rm.2) ↑(d.divisors ×ˢ M_d) := by
      intro rm₁ hrm₁ rm₂ hrm₂ heq
      simp only [𝔡             , 𝓆                 , 𝒻               , M_d, 𝒜                ,
        𝒥             ] at hrm₁ hrm₂
      have hr1 : rm₁.1 = Nat.gcd (rm₁.1 * rm₁.2) d :=
        (gcd_mul_eq_left_of_dvd_of_coprime hrm₁.1.1 hrm₁.2.2.2).symm
      have hr2 : rm₂.1 = Nat.gcd (rm₂.1 * rm₂.2) d :=
        (gcd_mul_eq_left_of_dvd_of_coprime hrm₂.1.1 hrm₂.2.2.2).symm
      have hfst : rm₁.1 = rm₂.1 := by
        dsimp only at heq
        rw [hr1, hr2, heq]
      have hr1_pos : 0 < rm₁.1 := 𝔈                     hrm₁.1.1 (goodMod_pos hd_good)
      have heq' : rm₁.1 * rm₁.2 = rm₂.1 * rm₂.2 := heq
      have hsnd : rm₁.2 = rm₂.2 := mul_left_cancel₀ hr1_pos.ne' (hfst ▸ heq')
      exact Prod.ext hfst hsnd
    have himg : (d.divisors ×ˢ M_d).image (fun rm : ℕ × ℕ => rm.1 * rm.2) ⊆ S_R P₀ R := by
      intro x hx
      rw [𝒹               ] at hx
      rcases hx with ⟨rm, hrm, rfl⟩
      simp only [𝓆                 , 𝒻               , M_d, 𝒜                , 𝒥             ] at hrm
      rcases hrm with ⟨⟨hrd, _⟩, ⟨⟨hm1, hmR⟩, hm_good, hm_cop⟩⟩
      have hr0 : 0 < rm.1 := 𝔈                     hrd (goodMod_pos hd_good)
      have hrle : rm.1 ≤ d := 𝒸             (by omega) hrd
      have hrm_le : rm.1 * rm.2 ≤ R := (Nat.mul_le_mul hrle hmR).trans (𝓽              R d)
      have hrm_good : GoodMod P₀ (rm.1 * rm.2) :=
        goodMod_mul (goodMod_dvd hd_good hrd) hm_good (hm_cop.coprime_dvd_right hrd).symm
      simp only [S_R, 𝒜                , 𝒥             ]
      exact ⟨⟨𝓺           hr0 hm1, hrm_le⟩, hrm_good⟩
    calc
      ∑ rm ∈ d.divisors ×ˢ M_d, (h_val k1 (rm.1 * rm.2))⁻¹
        = ∑ x ∈ (d.divisors ×ˢ M_d).image (fun rm : ℕ × ℕ => rm.1 * rm.2), (h_val k1 x)⁻¹ :=
            (𝓠                (f := fun x => (h_val k1 x)⁻¹) (g := fun rm : ℕ × ℕ => rm.1 * rm.2)
              hinj).symm
      _ ≤ ∑ x ∈ S_R P₀ R, (h_val k1 x)⁻¹ :=
            𝒵                                     himg fun n hn _ => by
              simp only [S_R, 𝒜                ] at hn
              exact inv_nonneg.mpr (le_of_lt (h_val_pos hk1 hP0 hn.2))
  have hprod_nonneg : 0 ≤ ((d : ℝ) / ((ω k1 d : ℝ) * h_val k1 d)) * ∑ m ∈ M_d, (h_val k1 m)⁻¹ := by
    rw [hprod_sum]
    refine 𝓓                 fun rm hrm => ?_
    simp only [𝓆                 , M_d, 𝒜                ] at hrm
    have hr_good := goodMod_dvd hd_good (𝓃                       hrm.1)
    have hcop := (hrm.2.2.2.coprime_dvd_right (𝓃                       hrm.1)).symm
    exact inv_nonneg.mpr (le_of_lt (h_val_pos hk1 hP0 (goodMod_mul hr_good hrm.2.2.1 hcop)))
  rw [lam, mul_assoc ((𝒞                          d : ℝ) / G_val k1 P₀ R),
    abs_mul, abs_div, abs_of_pos hG, abs_of_nonneg hprod_nonneg]
  have hmu : |(𝒞                          d : ℝ)| ≤ 1 := by
    have : |𝒞                          d| ≤ 1 := 𝔩                                    
    exact_mod_cast this
  calc
    |(𝒞                          d : ℝ)| / G_val k1 P₀ R *
        (((d : ℝ) / ((ω k1 d : ℝ) * h_val k1 d)) * ∑ m ∈ M_d, (h_val k1 m)⁻¹)
      ≤ 1 / G_val k1 P₀ R * G_val k1 P₀ R := by
        refine mul_le_mul (div_le_div_of_nonneg_right hmu hG.le) (hprod_sum ▸ hle_G) hprod_nonneg
          (div_nonneg zero_le_one hG.le)
    _ = 1 := by field_simp

lemma sum_moebius_divisors_eq_ite {n : ℕ} (_hn : 0 < n) :
    ∑ r ∈ n.divisors, (𝒞                          r : ℝ) = if n = 1 then 1 else 0 := by
  have hZ : ∑ r ∈ n.divisors, 𝒞                          r = if n = 1 then 1 else 0 := by
    have hmul := 𝔧.mp                          𝔤                                       n
    rw [𝔨                                    , 𝔢                           ] at hmul
    exact hmul
  have hcast : (∑ r ∈ n.divisors, (𝒞                          r : ℝ)) =
      ((∑ r ∈ n.divisors, 𝒞                          r : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hcast, hZ]
  split_ifs <;> simp

lemma selberg_linear_form {k1 P₀ R k : ℕ} (hk1 : 1 ≤ k1) (hP0 : k1 ≤ P₀) (hR : 1 ≤ R)
    (hk : k ∈ S_R P₀ R) :
    ∑ d ∈ (S_R P₀ R).filter (fun d => k ∣ d), ((ω k1 d : ℝ) / (d : ℝ)) * lam k1 P₀ R d =
      (𝒞                          k : ℝ) / (h_val k1 k * G_val k1 P₀ R) := by
  have hG : 0 < G_val k1 P₀ R := lt_of_lt_of_le zero_lt_one (G_val_ge_one hk1 hP0 hR)
  simp only [S_R, 𝒜                , 𝒥             ] at hk
  rcases hk with ⟨⟨hk1_pos, hkR⟩, hk_good⟩
  have hhk : 0 < h_val k1 k := h_val_pos hk1 hP0 hk_good
  set M_k := (𝒢          1 (R / k)).filter (fun r => GoodMod P₀ r ∧ Nat.Coprime r k)
  have hbij_d : ∑ d ∈ (S_R P₀ R).filter (fun d => k ∣ d), ((ω k1 d : ℝ) / (d : ℝ)) * lam k1 P₀ R d =
      ∑ r ∈ M_k, ((ω k1 (k * r) : ℝ) / (k * r : ℝ)) * lam k1 P₀ R (k * r) := by
    refine 𝔟              (fun d _ => d / k) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [𝒜                , S_R, 𝒥             ] at hd
      rcases hd with ⟨⟨⟨hd1, hdR⟩, hd_good⟩, hkd⟩
      have hr0 : 0 < d / k := 𝔐           (𝒸             hd1 hkd) hk1_pos
      have hr_le : d / k ≤ R / k := 𝔒                    hdR
      have hr_good : GoodMod P₀ (d / k) := goodMod_dvd hd_good (𝓑                  hkd)
      have hcop : Nat.Coprime (d / k) k := by
        have hkm : k * (d / k) = d := 𝓂                   hkd
        have := 𝓇.mp                      (hkm ▸ hd_good.1)
        exact this.1.symm
      simp only [M_k, 𝒜                , 𝒥             ]
      exact ⟨⟨hr0, hr_le⟩, hr_good, hcop⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [𝒜                ] at hd₁ hd₂
      rw [← 𝓂                   hd₁.2, ← 𝓂                   hd₂.2, heq]
    · intro r hr
      simp only [M_k, 𝒜                , 𝒥             ] at hr
      rcases hr with ⟨⟨hr1, hr_le⟩, hr_good, hr_cop⟩
      refine ⟨k * r, ?_, Nat.mul_div_cancel_left r hk1_pos⟩
      simp only [𝒜                , S_R, 𝒥             ]
      refine ⟨⟨⟨𝓺           hk1_pos hr1, ?_⟩, goodMod_mul hk_good hr_good hr_cop.symm⟩, dvd_mul_right k r⟩
      calc
        k * r ≤ k * (R / k) := 𝔙                   k hr_le
        _ ≤ R := 𝓽              R k
    · intro d hd
      simp only [𝒜                ] at hd
      have hdk : k * (d / k) = d := 𝓂                   hd.2
      conv_lhs => rw [← hdk]
      rw [𝔲           ]
  rw [hbij_d]
  have hterm : ∀ r ∈ M_k, ((ω k1 (k * r) : ℝ) / (k * r : ℝ)) * lam k1 P₀ R (k * r) =
      ((𝒞                          k : ℝ) / (h_val k1 k * G_val k1 P₀ R)) *
        ((𝒞                          r : ℝ) * (h_val k1 r)⁻¹ *
          ∑ m ∈ (𝒢          1 ((R / k) / r)).filter (fun m => GoodMod P₀ m ∧ Nat.Coprime m (k * r)),
            (h_val k1 m)⁻¹) := by
    intro r hr
    simp only [M_k, 𝒜                , 𝒥             ] at hr
    rcases hr with ⟨⟨hr1, _⟩, hr_good, hr_cop⟩
    have hkr_good := goodMod_mul hk_good hr_good hr_cop.symm
    have hω_pos : (0 : ℝ) < (ω k1 (k * r) : ℝ) := by
      simp only [ω]; positivity
    have hkr_pos : (0 : ℝ) < ((k * r : ℕ) : ℝ) := by exact_mod_cast 𝓺           hk1_pos hr1
    have hh_pos : 0 < h_val k1 (k * r) := h_val_pos hk1 hP0 hkr_good
    have hmu : 𝒞                          (k * r) =
        𝒞                          k * 𝒞                          r :=
      𝔦.map_mul_of_coprime                                           hr_cop.symm
    have hh_mul : h_val k1 (k * r) = h_val k1 k * h_val k1 r :=
      h_val_mul_coprime hk_good.1.ne_zero hr_good.1.ne_zero hr_cop.symm
    rw [lam]
    conv_rhs => rw [Nat.div_div_eq_div_mul]
    push_cast [hmu, hh_mul]
    have hk_ne : ((k * r : ℕ) : ℝ) ≠ 0 := hkr_pos.ne'
    have hω_ne : (ω k1 (k * r) : ℝ) ≠ 0 := hω_pos.ne'
    have hhk_ne : h_val k1 k ≠ 0 := hhk.ne'
    have hhr_ne : h_val k1 r ≠ 0 := (h_val_pos hk1 hP0 hr_good).ne'
    have hG_ne : G_val k1 P₀ R ≠ 0 := hG.ne'
    field_simp
  rw [𝒦                rfl hterm, ← 𝒶             ]
  have hdouble : ∑ r ∈ M_k, ((𝒞                          r : ℝ) * (h_val k1 r)⁻¹ *
        ∑ m ∈ (𝒢          1 ((R / k) / r)).filter (fun m => GoodMod P₀ m ∧ Nat.Coprime m (k * r)),
          (h_val k1 m)⁻¹) =
      ∑ n ∈ M_k, (h_val k1 n)⁻¹ * ∑ r ∈ n.divisors, (𝒞                          r : ℝ) := by
    have hL : ∑ r ∈ M_k, ((𝒞                          r : ℝ) * (h_val k1 r)⁻¹ *
          ∑ m ∈ (𝒢          1 ((R / k) / r)).filter (fun m => GoodMod P₀ m ∧ Nat.Coprime m (k * r)),
            (h_val k1 m)⁻¹) =
        ∑ r ∈ M_k, ∑ m ∈ (𝒢          1 ((R / k) / r)).filter (fun m => GoodMod P₀ m ∧ Nat.Coprime m (k * r)),
          (𝒞                          r : ℝ) * (h_val k1 (r * m))⁻¹ := by
      refine 𝒦                rfl fun r hr => ?_
      rw [𝒶             ]
      refine 𝒦                rfl fun m hm => ?_
      simp only [M_k, 𝒜                , 𝒥             ] at hr hm
      have hcop_rm : Nat.Coprime r m := hm.2.2.coprime_dvd_right (dvd_mul_left r k) |>.symm
      rw [h_val_mul_coprime hr.2.1.1.ne_zero hm.2.1.1.ne_zero hcop_rm, mul_inv]
      ring
    have hR_sum : ∑ n ∈ M_k, (h_val k1 n)⁻¹ * ∑ r ∈ n.divisors, (𝒞                          r : ℝ) =
        ∑ n ∈ M_k, ∑ r ∈ n.divisors, (𝒞                          r : ℝ) * (h_val k1 n)⁻¹ := by
      refine 𝒦                rfl fun n _ => ?_
      rw [𝒶             ]
      refine 𝒦                rfl fun r _ => mul_comm _ _
    rw [hL, hR_sum, 𝔓                , 𝔓                ]
    refine 𝔟              (fun p _ => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [𝓢               , M_k, 𝒜                , 𝒥             ] at hp ⊢
      rcases hp with ⟨⟨⟨hr1, _⟩, hr_good, hr_cop⟩, ⟨⟨hm1, hm_le⟩, hm_good, hm_cop⟩⟩
      have hcop_rm : Nat.Coprime p.1 p.2 := hm_cop.coprime_dvd_right (dvd_mul_left p.1 k) |>.symm
      have hle : p.1 * p.2 ≤ R / k := (𝔙                   p.1 hm_le).trans (𝓽              (R / k) p.1)
      have hn_good := goodMod_mul hr_good hm_good hcop_rm
      have hcop_nk : Nat.Coprime (p.1 * p.2) k := hr_cop.mul_left (hm_cop.coprime_dvd_right (dvd_mul_right k p.1))
      refine ⟨⟨⟨𝓺           hr1 hm1, hle⟩, hn_good, hcop_nk⟩, ?_⟩
      exact 𝒻.mpr                ⟨dvd_mul_right p.1 p.2, hn_good.1.ne_zero⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases p₁ with ⟨r₁, m₁⟩
      rcases p₂ with ⟨r₂, m₂⟩
      simp only [𝓢               , M_k, 𝒜                , 𝒥             ] at hp₁ hp₂
      have hfst : r₁ * m₁ = r₂ * m₂ := congr_arg Sigma.fst heq
      have hsnd : r₁ = r₂ := by simpa using congr_arg Sigma.snd heq
      have hr1 : r₁ ≠ 0 := by omega
      have hm : m₁ = m₂ := mul_left_cancel₀ hr1 (hsnd ▸ hfst)
      subst hsnd hm
      rfl
    · intro q hq
      rcases q with ⟨n, r⟩
      simp only [𝓢               , M_k, 𝒜                , 𝒥             , 𝒻               ] at hq
      rcases hq with ⟨⟨⟨hn1, hn_le⟩, hn_good, hn_cop⟩, ⟨hrn, _⟩⟩
      have hr_pos : 0 < r := 𝔀                       (𝒻.mpr                ⟨hrn, hn_good.1.ne_zero⟩)
      have hr_le : r ≤ R / k := (𝒸             hn1 hrn).trans hn_le
      have hm_eq : r * (n / r) = n := 𝓂                   hrn
      have hm_pos : 0 < n / r := 𝔐           (𝒸             hn1 hrn) hr_pos
      have hm_le : n / r ≤ (R / k) / r := 𝔒                    hn_le
      have hr_good : GoodMod P₀ r := goodMod_dvd hn_good hrn
      have hm_good : GoodMod P₀ (n / r) := goodMod_dvd hn_good (𝓑                  hrn)
      have hcop_rk : Nat.Coprime r k := hn_cop.coprime_dvd_left hrn
      have hcop_mk : Nat.Coprime (n / r) k := hn_cop.coprime_dvd_left (𝓑                  hrn)
      have hcop_rm : Nat.Coprime r (n / r) := (𝓇.mp                      (hm_eq.symm ▸ hn_good.1)).1
      refine ⟨⟨r, n / r⟩, ?_, ?_⟩
      · simp only [𝓢               , M_k, 𝒜                , 𝒥             ]
        exact ⟨⟨⟨hr_pos, hr_le⟩, hr_good, hcop_rk⟩, ⟨⟨hm_pos, hm_le⟩, hm_good, hcop_mk.mul_right hcop_rm.symm⟩⟩
      · simp only [Sigma.mk.inj_iff]
        exact ⟨hm_eq, HEq.rfl⟩
    · intro p _; rfl
  have hsum1 : ∑ n ∈ M_k, (h_val k1 n)⁻¹ * ∑ r ∈ n.divisors, (𝒞                          r : ℝ) = 1 := by
    have h1_mem : 1 ∈ M_k := by
      simp only [M_k, 𝒜                , 𝒥             ]
      exact ⟨⟨le_rfl, 𝔐           hkR hk1_pos⟩, goodMod_one P₀, Nat.coprime_one_left k⟩
    rw [𝔁                    1]
    · simp [h_val_one]
    · intro n hn hn1
      simp only [M_k, 𝒜                , 𝒥             ] at hn
      rw [sum_moebius_divisors_eq_ite hn.1.1, if_neg hn1, mul_zero]
    · intro h; exact absurd h1_mem h
  rw [hdouble, hsum1, mul_one]

lemma ω_lcm_mul_gcd {k1 P₀ a b : ℕ} (ha : GoodMod P₀ a) (hb : GoodMod P₀ b) :
    ω k1 (Nat.lcm a b) * ω k1 (Nat.gcd a b) = ω k1 a * ω k1 b := by
  simp only [ω, ← pow_add]
  congr 1
  have hlcm_pf : (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
    ext p
    simp only [𝒩                   , 𝓁               ]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      have h1 : p ∣ a * b := hdvd.trans (𝓻               a b)
      rcases hp.dvd_mul.mp h1 with hpa | hpb
      · exact Or.inl ⟨hp, hpa, ha.1.ne_zero⟩
      · exact Or.inr ⟨hp, hpb, hb.1.ne_zero⟩
    · rintro (⟨hp, hpa, _⟩ | ⟨hp, hpb, _⟩)
      · exact ⟨hp, hpa.trans (Nat.dvd_lcm_left a b), 𝓩               ha.1.ne_zero hb.1.ne_zero⟩
      · exact ⟨hp, hpb.trans (Nat.dvd_lcm_right a b), 𝓩               ha.1.ne_zero hb.1.ne_zero⟩
  have hgcd_pf : (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
    ext p
    simp only [𝒩                   , 𝕖               ]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      exact ⟨⟨hp, hdvd.trans (𝓦                a b), ha.1.ne_zero⟩,
             ⟨hp, hdvd.trans (𝓜                 a b), hb.1.ne_zero⟩⟩
    · rintro ⟨⟨hp, hpa, _⟩, ⟨_, hpb, _⟩⟩
      exact ⟨hp, 𝔵           hpa hpb, (Nat.gcd_ne_zero_left ha.1.ne_zero)⟩
  rw [hlcm_pf, hgcd_pf, 𝕞                               ]

lemma selberg_main_identity {k1 P₀ R : ℕ} (hk1 : 1 ≤ k1) (hP0 : k1 ≤ P₀) (hR : 1 ≤ R) :
    ∑ d₁ ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R,
      lam k1 P₀ R d₁ * lam k1 P₀ R d₂ * ((ω k1 (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) =
      (G_val k1 P₀ R)⁻¹ := by
  have hG : 0 < G_val k1 P₀ R := lt_of_lt_of_le zero_lt_one (G_val_ge_one hk1 hP0 hR)
  have hterm : ∀ d₁ ∈ S_R P₀ R, ∀ d₂ ∈ S_R P₀ R,
      lam k1 P₀ R d₁ * lam k1 P₀ R d₂ * ((ω k1 (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) =
      ∑ k ∈ S_R P₀ R, if k ∣ d₁ ∧ k ∣ d₂ then
        h_val k1 k * (((ω k1 d₁ : ℝ) / (d₁ : ℝ)) * lam k1 P₀ R d₁) *
          (((ω k1 d₂ : ℝ) / (d₂ : ℝ)) * lam k1 P₀ R d₂) else 0 := by
    intro d₁ hd₁ d₂ hd₂
    simp only [S_R, 𝒜                , 𝒥             ] at hd₁ hd₂
    rcases hd₁ with ⟨⟨hd1_pos, hd1_le⟩, hd1_good⟩
    rcases hd₂ with ⟨⟨hd2_pos, _⟩, hd2_good⟩
    set g := Nat.gcd d₁ d₂
    have hg_good : GoodMod P₀ g := goodMod_dvd hd1_good (𝓦                d₁ d₂)
    have hmul_lcm : (Nat.lcm d₁ d₂ : ℝ) * (g : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
      exact_mod_cast Nat.lcm_mul_gcd d₁ d₂
    have hω_lcm : (ω k1 (Nat.lcm d₁ d₂) : ℝ) * (ω k1 g : ℝ) = (ω k1 d₁ : ℝ) * (ω k1 d₂ : ℝ) := by
      exact_mod_cast ω_lcm_mul_gcd hd1_good hd2_good
    have hlcm_ne : (Nat.lcm d₁ d₂ : ℝ) ≠ 0 := by
      exact_mod_cast 𝓩               hd1_good.1.ne_zero hd2_good.1.ne_zero
    have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast (goodMod_pos hg_good).ne'
    have hωg_ne : (ω k1 g : ℝ) ≠ 0 := by simp only [ω]; positivity
    have hd1_ne : (d₁ : ℝ) ≠ 0 := by exact_mod_cast hd1_good.1.ne_zero
    have hd2_ne : (d₂ : ℝ) ≠ 0 := by exact_mod_cast hd2_good.1.ne_zero
    have hratio : (ω k1 (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ) =
        ((ω k1 d₁ : ℝ) / (d₁ : ℝ)) * ((ω k1 d₂ : ℝ) / (d₂ : ℝ)) * ∑ k ∈ g.divisors, h_val k1 k := by
      rw [sum_h_divisors hk1 hg_good]
      have hlcm_eq : (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) / (g : ℝ) := by
        field_simp [hg_ne]
        linarith
      have hω_eq : (ω k1 (Nat.lcm d₁ d₂) : ℝ) = (ω k1 d₁ : ℝ) * (ω k1 d₂ : ℝ) / (ω k1 g : ℝ) := by
        field_simp [hωg_ne]
        linarith
      rw [hlcm_eq, hω_eq]
      field_simp
    rw [hratio]
    have hsub : g.divisors ⊆ S_R P₀ R := by
      intro k hk
      simp only [𝒻               ] at hk
      have hkd1 : k ∣ d₁ := hk.1.trans (𝓦                d₁ d₂)
      have hk_good := goodMod_dvd hd1_good hkd1
      have hk_pos := goodMod_pos hk_good
      have hk_le : k ≤ R := (𝒸             hd1_pos hkd1).trans hd1_le
      simp only [S_R, 𝒜                , 𝒥             ]
      exact ⟨⟨hk_pos, hk_le⟩, hk_good⟩
    have hdiv_sum : ∑ k ∈ g.divisors, h_val k1 k =
        ∑ k ∈ S_R P₀ R, if k ∣ d₁ ∧ k ∣ d₂ then h_val k1 k else 0 := by
      rw [← 𝔖                ]
      refine 𝒦                ?_ (fun _ _ => rfl)
      ext k
      simp only [𝒜                , 𝒻               ]
      constructor
      · intro ⟨hkd, _⟩
        exact ⟨hsub (𝒻.mpr                ⟨hkd, hg_good.1.ne_zero⟩), 𝔭.mp               hkd⟩
      · intro ⟨_, hk12⟩
        exact ⟨𝔭.mpr               hk12, hg_good.1.ne_zero⟩
    rw [hdiv_sum, 𝒶             , 𝒶             ]
    refine 𝒦                rfl fun k _ => ?_
    split_ifs <;> ring
  calc
    ∑ d₁ ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R,
        lam k1 P₀ R d₁ * lam k1 P₀ R d₂ * ((ω k1 (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ))
      = ∑ d₁ ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R, ∑ k ∈ S_R P₀ R,
          if k ∣ d₁ ∧ k ∣ d₂ then
            h_val k1 k * (((ω k1 d₁ : ℝ) / (d₁ : ℝ)) * lam k1 P₀ R d₁) *
              (((ω k1 d₂ : ℝ) / (d₂ : ℝ)) * lam k1 P₀ R d₂) else 0 :=
        𝒦                rfl fun d₁ hd1 => 𝒦                rfl fun d₂ hd2 => hterm d₁ hd1 d₂ hd2
    _ = ∑ k ∈ S_R P₀ R, h_val k1 k *
          (∑ d ∈ (S_R P₀ R).filter (fun d => k ∣ d), ((ω k1 d : ℝ) / (d : ℝ)) * lam k1 P₀ R d) ^ 2 := by
        have hswap1 : ∑ d₁ ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R, ∑ k ∈ S_R P₀ R,
              (if k ∣ d₁ ∧ k ∣ d₂ then
                h_val k1 k * (((ω k1 d₁ : ℝ) / (d₁ : ℝ)) * lam k1 P₀ R d₁) *
                  (((ω k1 d₂ : ℝ) / (d₂ : ℝ)) * lam k1 P₀ R d₂) else 0) =
            ∑ k ∈ S_R P₀ R, ∑ d₁ ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R,
              if k ∣ d₁ ∧ k ∣ d₂ then
                h_val k1 k * (((ω k1 d₁ : ℝ) / (d₁ : ℝ)) * lam k1 P₀ R d₁) *
                  (((ω k1 d₂ : ℝ) / (d₂ : ℝ)) * lam k1 P₀ R d₂) else 0 := by
          trans ∑ d₁ ∈ S_R P₀ R, ∑ k ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R,
              if k ∣ d₁ ∧ k ∣ d₂ then
                h_val k1 k * (((ω k1 d₁ : ℝ) / (d₁ : ℝ)) * lam k1 P₀ R d₁) *
                  (((ω k1 d₂ : ℝ) / (d₂ : ℝ)) * lam k1 P₀ R d₂) else 0
          · refine 𝒦                rfl fun d₁ _ => 𝓧              
          · exact 𝓧              
        rw [hswap1]
        refine 𝒦                rfl fun k _ => ?_
        rw [sq, 𝔖                , 𝔞             , 𝒶             ]
        refine 𝒦                rfl fun d₁ _ => ?_
        rw [𝒶             , 𝒶             ]
        refine 𝒦                rfl fun d₂ _ => ?_
        by_cases h1 : k ∣ d₁ <;> by_cases h2 : k ∣ d₂ <;> (simp [h1, h2]; try ring)
    _ = ∑ k ∈ S_R P₀ R, h_val k1 k * ((𝒞                          k : ℝ) / (h_val k1 k * G_val k1 P₀ R)) ^ 2 := by
        refine 𝒦                rfl fun k hk => ?_
        rw [selberg_linear_form hk1 hP0 hR hk]
    _ = ∑ k ∈ S_R P₀ R, (G_val k1 P₀ R)⁻¹ ^ 2 * (h_val k1 k)⁻¹ := by
        refine 𝒦                rfl fun k hk => ?_
        simp only [S_R, 𝒜                ] at hk
        have hhk : h_val k1 k ≠ 0 := (h_val_pos hk1 hP0 hk.2).ne'
        have hmu2 : (𝒞                          k : ℝ) ^ 2 = 1 := by
          have := 𝔣                                                  hk.2.1
          exact_mod_cast this
        rw [div_pow, mul_pow, hmu2]
        field_simp
    _ = (G_val k1 P₀ R)⁻¹ := by
        rw [← 𝒶             , ← G_val, sq]
        field_simp [hG.ne']

lemma selberg_prime_tuple_upper {K P₀ R x : ℕ} {c : Fin (K + 1) → ℕ}
    (hc : StrictMono c) (hc_le : ∀ j, c j ≤ P₀) (hP0 : (K + 1) ^ 4 ≤ P₀) (hR : 1 ≤ R) :
    (((𝒢          0 x).filter (fun n => ∀ j : Fin (K + 1), (n - c j).Prime)).card : ℝ) ≤
      (P₀ + R + 1 : ℝ) + (x : ℝ) / G_val (K + 1) P₀ R +
        ((R : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
  have hk1 : 1 ≤ K + 1 := 𝔰            K
  have hP0_ge : K + 1 ≤ P₀ := le_trans (𝔬               (by decide) _) hP0
  have hG_pos : 0 < G_val (K + 1) P₀ R := lt_of_lt_of_le zero_lt_one (G_val_ge_one hk1 hP0_ge hR)
  rcases le_or_gt x (P₀ + R) with hx_le | hx_gt
  · have hsub : (𝒢          0 x).filter (fun n => ∀ j : Fin (K + 1), (n - c j).Prime) ⊆ 𝒢          0 x :=
      𝒲                    _ _
    have hcard : ((𝒢          0 x).filter (fun n => ∀ j : Fin (K + 1), (n - c j).Prime)).card ≤ P₀ + R + 1 := by
      calc
        ((𝒢          0 x).filter _).card ≤ (𝒢          0 x).card := 𝓍                   hsub
        _ = x + 1 := by simp
        _ ≤ P₀ + R + 1 := by omega
    have h1 : (((𝒢          0 x).filter (fun n => ∀ j : Fin (K + 1), (n - c j).Prime)).card : ℝ) ≤
        (P₀ + R + 1 : ℝ) := by exact_mod_cast hcard
    have h2 : 0 ≤ (x : ℝ) / G_val (K + 1) P₀ R := div_nonneg (𝒯               x) hG_pos.le
    have h3 : 0 ≤ ((R : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := sq_nonneg _
    linarith
  · set A := P₀ + R + 1
    set L := x + 1 - A
    have hsplit : 𝒢          0 x = 𝒢          0 (P₀ + R) ∪ 𝒬          A (A + L) := by
      ext n
      simp only [𝒥             , 𝓁               , 𝓉             ]
      omega
    have hdisj : Disjoint (𝒢          0 (P₀ + R)) (𝒬          A (A + L)) := by
      rw [𝓪                   ]
      intro n hn1 hn2
      simp only [𝒥             , 𝓉             ] at hn1 hn2
      omega
    have hcard_split :
        (((𝒢          0 x).filter (fun n => ∀ j : Fin (K + 1), (n - c j).Prime)).card : ℝ) ≤
        (P₀ + R + 1 : ℝ) +
          (((𝒬          A (A + L)).filter (fun n => ∀ j : Fin (K + 1), (n - c j).Prime)).card : ℝ) := by
      rw [hsplit, 𝓯                  ,
        𝓅                             (hdisj.mono (𝒲                    _ _) (𝒲                    _ _))]
      have hfst : ((𝒢          0 (P₀ + R)).filter (fun n => ∀ j : Fin (K + 1), (n - c j).Prime)).card ≤
          P₀ + R + 1 := by
        calc
          _ ≤ (𝒢          0 (P₀ + R)).card := 𝓍                   (𝒲                    _ _)
          _ = P₀ + R + 1 := by simp
      push_cast
      linarith [show (((𝒢          0 (P₀ + R)).filter _).card : ℝ) ≤ (P₀ + R + 1 : ℝ) from by exact_mod_cast hfst]
    have hquad : (((𝒬          A (A + L)).filter (fun n => ∀ j : Fin (K + 1), (n - c j).Prime)).card : ℝ) ≤
        ∑ n ∈ 𝒬          A (A + L),
          (∑ d ∈ S_R P₀ R, if d ∣ polyProd c n then lam (K + 1) P₀ R d else 0) ^ 2 := by
      calc
        (((𝒬          A (A + L)).filter (fun n => ∀ j : Fin (K + 1), (n - c j).Prime)).card : ℝ)
          = ∑ n ∈ (𝒬          A (A + L)).filter (fun n => ∀ j : Fin (K + 1), (n - c j).Prime), (1 : ℝ) := by
              simp
        _ ≤ ∑ n ∈ (𝒬          A (A + L)).filter (fun n => ∀ j : Fin (K + 1), (n - c j).Prime),
              (∑ d ∈ S_R P₀ R, if d ∣ polyProd c n then lam (K + 1) P₀ R d else 0) ^ 2 := by
            refine 𝒽                 fun n hn => ?_
            simp only [𝒜                , 𝓉             ] at hn
            have honly1 : ∀ d ∈ S_R P₀ R, d ∣ polyProd c n → d = 1 := by
              intro d hd hdvd
              simp only [S_R, 𝒜                , 𝒥             ] at hd
              by_contra hd1
              obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
              have hp_dvd_prod : p ∣ ∏ j : Fin (K + 1), (n - c j) := hpd.trans hdvd
              obtain ⟨j, _, hp_dvd_j⟩ := (hp.prime.dvd_finsetProd_iff _).mp hp_dvd_prod
              have hj_prime : (n - c j).Prime := hn.2 j
              have hp_eq : p = n - c j := ((hj_prime.dvd_iff_eq hp.ne_one).mp hp_dvd_j).symm
              have hp_le_d : p ≤ d := 𝒸             hd.1.1 hpd
              have hnj : R + 1 ≤ n - c j := by
                have := hc_le j
                omega
              omega
            have hsum1 : ∑ d ∈ S_R P₀ R, (if d ∣ polyProd c n then lam (K + 1) P₀ R d else 0) = 1 := by
              have h1_mem : 1 ∈ S_R P₀ R := by
                simp only [S_R, 𝒜                , 𝒥             ]
                exact ⟨⟨le_rfl, hR⟩, goodMod_one P₀⟩
              rw [𝔁                    1]
              · simp [lam_one hk1 hP0_ge hR]
              · intro d hd hd1
                split_ifs with hdvd
                · exact absurd (honly1 d hd hdvd) hd1
                · rfl
              · intro h; exact absurd h1_mem h
            rw [hsum1, one_pow]
        _ ≤ ∑ n ∈ 𝒬          A (A + L),
              (∑ d ∈ S_R P₀ R, if d ∣ polyProd c n then lam (K + 1) P₀ R d else 0) ^ 2 := by
            refine 𝒵                                     (𝒲                    _ _) fun _ _ _ => sq_nonneg _
    have hexpand : ∑ n ∈ 𝒬          A (A + L),
          (∑ d ∈ S_R P₀ R, if d ∣ polyProd c n then lam (K + 1) P₀ R d else 0) ^ 2 =
        ∑ d₁ ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R,
          lam (K + 1) P₀ R d₁ * lam (K + 1) P₀ R d₂ *
            (((𝒬          A (A + L)).filter (fun n => Nat.lcm d₁ d₂ ∣ polyProd c n)).card : ℝ) := by
      have hsq : ∀ n ∈ 𝒬          A (A + L),
          (∑ d ∈ S_R P₀ R, if d ∣ polyProd c n then lam (K + 1) P₀ R d else 0) ^ 2 =
          ∑ d₁ ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R,
            if Nat.lcm d₁ d₂ ∣ polyProd c n then lam (K + 1) P₀ R d₁ * lam (K + 1) P₀ R d₂ else 0 := by
        intro n _
        rw [sq, 𝔞             ]
        refine 𝒦                rfl fun d₁ _ => ?_
        rw [𝒶             ]
        refine 𝒦                rfl fun d₂ _ => ?_
        have hlcm : Nat.lcm d₁ d₂ ∣ polyProd c n ↔ d₁ ∣ polyProd c n ∧ d₂ ∣ polyProd c n :=
          Nat.lcm_dvd_iff
        by_cases h1 : d₁ ∣ polyProd c n <;> by_cases h2 : d₂ ∣ polyProd c n <;> simp [hlcm, h1, h2]
      rw [𝒦                rfl hsq, 𝓧              ]
      refine 𝒦                rfl fun d₁ _ => ?_
      rw [𝓧              ]
      refine 𝒦                rfl fun d₂ _ => ?_
      rw [𝕂             , 𝕄                    , add_zero, 𝓔               , nsmul_eq_mul, mul_comm]
    have hcount_bound : ∑ d₁ ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R,
          lam (K + 1) P₀ R d₁ * lam (K + 1) P₀ R d₂ *
            (((𝒬          A (A + L)).filter (fun n => Nat.lcm d₁ d₂ ∣ polyProd c n)).card : ℝ) ≤
        (L : ℝ) / G_val (K + 1) P₀ R + ((R : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
      set M_main := ∑ d₁ ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R,
        lam (K + 1) P₀ R d₁ * lam (K + 1) P₀ R d₂ *
          (((ω (K + 1) (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) * (L : ℝ))
      have hmain : M_main = (L : ℝ) / G_val (K + 1) P₀ R := by
        have hpull : M_main = (L : ℝ) * ∑ d₁ ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R,
            lam (K + 1) P₀ R d₁ * lam (K + 1) P₀ R d₂ *
              ((ω (K + 1) (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) := by
          rw [𝒶             ]
          refine 𝒦                rfl fun d₁ _ => ?_
          rw [𝒶             ]
          refine 𝒦                rfl fun d₂ _ => by ring
        rw [hpull, selberg_main_identity hk1 hP0_ge hR, div_eq_mul_inv]
      have herr : ∑ d₁ ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R,
            lam (K + 1) P₀ R d₁ * lam (K + 1) P₀ R d₂ *
              ((((𝒬          A (A + L)).filter (fun n => Nat.lcm d₁ d₂ ∣ polyProd c n)).card : ℝ) -
                ((ω (K + 1) (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) * (L : ℝ)) ≤
          ((R : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
        calc
          _ ≤ ∑ d₁ ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R,
                |lam (K + 1) P₀ R d₁| * |lam (K + 1) P₀ R d₂| *
                  |(((𝒬          A (A + L)).filter (fun n => Nat.lcm d₁ d₂ ∣ polyProd c n)).card : ℝ) -
                    ((ω (K + 1) (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) * (L : ℝ)| := by
              refine 𝒽                 fun d₁ _ => 𝒽                 fun d₂ _ => ?_
              refine (le_abs_self _).trans ?_
              rw [abs_mul, abs_mul]
          _ ≤ ∑ d₁ ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R,
                1 * 1 * ((R : ℝ) ^ ((1 : ℝ) / 4) * (R : ℝ) ^ ((1 : ℝ) / 4)) := by
              refine 𝒽                 fun d₁ hd₁ => 𝒽                 fun d₂ hd₂ => ?_
              simp only [S_R, 𝒜                , 𝒥             ] at hd₁ hd₂
              have hl1 := abs_lam_le_one hk1 hP0_ge hR (𝒜.mpr                 ⟨𝒥.mpr              hd₁.1, hd₁.2⟩)
              have hl2 := abs_lam_le_one hk1 hP0_ge hR (𝒜.mpr                 ⟨𝒥.mpr              hd₂.1, hd₂.2⟩)
              have hlcm := goodMod_lcm hd₁.2 hd₂.2
              have hcnt := count_polyProd_dvd hc hc_le (by omega : P₀ ≤ A) hlcm (L := L)
              have hω1 : (ω (K + 1) d₁ : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 4) := by
                refine (ω_real_le_rpow hP0 hd₁.2).trans ?_
                exact 𝓛                 (𝒯               _) (by exact_mod_cast hd₁.1.2) (by norm_num)
              have hω2 : (ω (K + 1) d₂ : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 4) := by
                refine (ω_real_le_rpow hP0 hd₂.2).trans ?_
                exact 𝓛                 (𝒯               _) (by exact_mod_cast hd₂.1.2) (by norm_num)
              have hω_lcm : (ω (K + 1) (Nat.lcm d₁ d₂) : ℝ) ≤
                  (R : ℝ) ^ ((1 : ℝ) / 4) * (R : ℝ) ^ ((1 : ℝ) / 4) := by
                calc
                  (ω (K + 1) (Nat.lcm d₁ d₂) : ℝ) ≤ (ω (K + 1) d₁ : ℝ) * (ω (K + 1) d₂ : ℝ) := by
                    exact_mod_cast ω_lcm_le_mul hk1 hd₁.2 hd₂.2
                  _ ≤ (R : ℝ) ^ ((1 : ℝ) / 4) * (R : ℝ) ^ ((1 : ℝ) / 4) :=
                    mul_le_mul hω1 hω2 (𝒯               _) (𝒱                (𝒯               _) _)
              have hprod_le : |lam (K + 1) P₀ R d₁| * |lam (K + 1) P₀ R d₂| ≤ 1 * 1 :=
                mul_le_mul hl1 hl2 (abs_nonneg _) zero_le_one
              exact mul_le_mul hprod_le (hcnt.trans hω_lcm) (abs_nonneg _) (by positivity)
          _ ≤ ((R : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
              have hcard_SR : ((S_R P₀ R).card : ℝ) ≤ (R : ℝ) := by
                have hsub_SR : S_R P₀ R ⊆ 𝒢          1 R := 𝒲                    _ _
                have hle := 𝓍                   hsub_SR
                simp only [Nat.card_Icc, add_tsub_cancel_right] at hle
                exact_mod_cast hle
              simp only [one_mul, 𝓔               , nsmul_eq_mul]
              have hr_nonneg : 0 ≤ (R : ℝ) ^ ((1 : ℝ) / 4) := 𝒱                (𝒯               R) _
              calc
                ((S_R P₀ R).card : ℝ) * (((S_R P₀ R).card : ℝ) * ((R : ℝ) ^ ((1 : ℝ) / 4) * (R : ℝ) ^ ((1 : ℝ) / 4)))
                  ≤ (R : ℝ) * ((R : ℝ) * ((R : ℝ) ^ ((1 : ℝ) / 4) * (R : ℝ) ^ ((1 : ℝ) / 4))) :=
                    mul_le_mul hcard_SR
                      (mul_le_mul hcard_SR le_rfl (mul_nonneg hr_nonneg hr_nonneg) (𝒯               R))
                      (mul_nonneg (𝒯               _) (mul_nonneg hr_nonneg hr_nonneg)) (𝒯               R)
                _ = ((R : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by ring
      have hsum_split : ∑ d₁ ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R,
            lam (K + 1) P₀ R d₁ * lam (K + 1) P₀ R d₂ *
              (((𝒬          A (A + L)).filter (fun n => Nat.lcm d₁ d₂ ∣ polyProd c n)).card : ℝ) =
          M_main + ∑ d₁ ∈ S_R P₀ R, ∑ d₂ ∈ S_R P₀ R,
            lam (K + 1) P₀ R d₁ * lam (K + 1) P₀ R d₂ *
              ((((𝒬          A (A + L)).filter (fun n => Nat.lcm d₁ d₂ ∣ polyProd c n)).card : ℝ) -
                ((ω (K + 1) (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) * (L : ℝ)) := by
        simp only [M_main, ← 𝕊                     ]
        refine 𝒦                rfl fun d₁ _ => 𝒦                rfl fun d₂ _ => by ring
      rw [hsum_split, hmain]
      exact add_le_add le_rfl herr
    have hLx : (L : ℝ) / G_val (K + 1) P₀ R ≤ (x : ℝ) / G_val (K + 1) P₀ R := by
      refine div_le_div_of_nonneg_right ?_ hG_pos.le
      exact_mod_cast (by omega : L ≤ x)
    linarith

/- Block 3A: Harmonic lower bound, smooth Euler product, coprime factorization, Bernoulli -/

lemma harmonic_ge_log (U : ℕ) :
    𝒪        ((U : ℝ) + 1) ≤ ∑ m ∈ 𝒢          1 U, (1 : ℝ) / m := by
  induction U with
  | zero => simp
  | succ U ih =>
    have hsplit : 𝒢          1 (U + 1) = insert (U + 1) (𝒢          1 U) := by
      ext m
      simp only [𝒥             , 𝔘                ]
      omega
    have hnot : U + 1 ∉ 𝒢          1 U := by simp
    rw [hsplit, 𝔔                 hnot]
    have h1 : (0 : ℝ) < (U : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < ((U + 1 : ℕ) : ℝ) + 1 := by positivity
    have hdiv : ((U + 1 : ℕ) : ℝ) + 1 = ((U : ℝ) + 1) * ((((U + 1 : ℕ) : ℝ) + 1) / ((U : ℝ) + 1)) := by
      field_simp
    have hlog_step : 𝒪        ((((U + 1 : ℕ) : ℝ) + 1) / ((U : ℝ) + 1)) ≤
        1 / ((U + 1 : ℕ) : ℝ) := by
      have hpos_div : 0 < (((U + 1 : ℕ) : ℝ) + 1) / ((U : ℝ) + 1) := div_pos h2 h1
      have hle := 𝕯                          hpos_div
      have heq : ((((U + 1 : ℕ) : ℝ) + 1) / ((U : ℝ) + 1)) - 1 = 1 / ((U + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp
        ring
      exact heq ▸ hle
    rw [hdiv, 𝕮            h1.ne' (div_pos h2 h1).ne']
    linarith

lemma geom_sum_inv_prime_le (U p : ℕ) (hp : 2 ≤ p) :
    ∑ e ∈ 𝒷            (U + 1), ((1 : ℝ) / (p : ℝ)) ^ e ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hr_lt1 : (1 : ℝ) / (p : ℝ) < 1 := (div_lt_one (by positivity)).mpr hp_gt1
  have hr_ne1 : (1 : ℝ) / (p : ℝ) ≠ 1 := hr_lt1.ne
  rw [geom_sum_eq hr_ne1]
  have hnum : ((1 : ℝ) / (p : ℝ)) ^ (U + 1) - 1 ≤ 0 := by
    have hpow_le : ((1 : ℝ) / (p : ℝ)) ^ (U + 1) ≤ 1 := pow_le_one₀ (by positivity) hr_lt1.le
    linarith
  have hden : (1 : ℝ) / (p : ℝ) - 1 < 0 := sub_neg.mpr hr_lt1
  have heq : (((1 : ℝ) / (p : ℝ)) ^ (U + 1) - 1) / ((1 : ℝ) / (p : ℝ) - 1) =
      (1 - ((1 : ℝ) / (p : ℝ)) ^ (U + 1)) / (1 - (1 : ℝ) / (p : ℝ)) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [heq]
  have h1_sub_pos : 0 < 1 - (1 : ℝ) / (p : ℝ) := sub_pos.mpr hr_lt1
  have hle_num : 1 - ((1 : ℝ) / (p : ℝ)) ^ (U + 1) ≤ 1 := by
    have : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ (U + 1) := by positivity
    linarith
  calc
    (1 - ((1 : ℝ) / (p : ℝ)) ^ (U + 1)) / (1 - (1 : ℝ) / (p : ℝ))
      ≤ 1 / (1 - (1 : ℝ) / (p : ℝ)) := div_le_div_of_nonneg_right hle_num h1_sub_pos.le
    _ = (p : ℝ) / ((p : ℝ) - 1) := by
        have hp0 : (p : ℝ) ≠ 0 := by positivity
        have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hp_gt1.ne'
        field_simp

lemma padicValNat_lt_succ_self {p s U : ℕ} (hp : 2 ≤ p) (hs1 : 1 ≤ s) (hsU : s ≤ U) :
    padicValNat p s < U + 1 := by
  have hp_gt1 : 1 < p := by omega
  have hpow_dvd : p ^ padicValNat p s ∣ s := pow_padicValNat_dvd
  have hpow_le : p ^ padicValNat p s ≤ s := 𝒸             hs1 hpow_dvd
  have hlt : padicValNat p s < p ^ padicValNat p s := Nat.lt_pow_self hp_gt1
  omega

lemma smooth_prod_padicValNat {s P₀ : ℕ} (hs : 1 ≤ s) (hs_sm : ∀ p ∈ s.primeFactors, p ≤ P₀) :
    ∏ p ∈ (𝒢          1 P₀).filter Nat.Prime, p ^ padicValNat p s = s := by
  have hsub : s.primeFactors ⊆ (𝒢          1 P₀).filter Nat.Prime := by
    intro p hp
    simp only [𝒜                , 𝒥             ]
    have hp_prime := 𝒴                             hp
    exact ⟨⟨hp_prime.pos, hs_sm p hp⟩, hp_prime⟩
  have hs0 : s ≠ 0 := by omega
  have h1 : ∏ p ∈ (𝒢          1 P₀).filter Nat.Prime, p ^ padicValNat p s =
      ∏ p ∈ s.primeFactors, p ^ padicValNat p s := by
    rw [← 𝔍                  hsub]
    intro p hp hp_not
    simp only [𝒜                ] at hp
    have hnot_dvd : ¬ p ∣ s := by
      intro hdvd
      exact hp_not (𝒩.mpr                    ⟨hp.2, hdvd, hs0⟩)
    rw [padicValNat.eq_zero_of_not_dvd hnot_dvd, pow_zero]
  rw [h1]
  have h2 : ∏ p ∈ s.primeFactors, p ^ padicValNat p s =
      ∏ p ∈ s.primeFactors, p ^ s.factorization p := by
    refine 𝒰                 rfl fun p hp => ?_
    have hp_prime := 𝒴                             hp
    rw [𝓭                     s hp_prime]
  rw [h2]
  exact 𝓒                                  hs0

lemma smooth_inv_sum_le_aux (U : ℕ) (Pr Smooth : Finset ℕ)
    (hPr : ∀ p ∈ Pr, p.Prime)
    (hSmooth : ∀ s ∈ Smooth, 1 ≤ s ∧ s ≤ U ∧
      ∏ p ∈ Pr, p ^ padicValNat p s = s) :
    ∑ s ∈ Smooth, (1 : ℝ) / s ≤ ∏ p ∈ Pr, (p : ℝ) / ((p : ℝ) - 1) := by
  set Box := Pr.pi (fun _ => 𝒷            (U + 1))
  let φ : ℕ → ∀ p ∈ Pr, ℕ := fun s p _ => padicValNat p s
  have hinj : 𝓹         φ ↑Smooth := by
    intro s₁ hs₁ s₂ hs₂ heq
    have h1 := (hSmooth s₁ hs₁).2.2
    have h2 := (hSmooth s₂ hs₂).2.2
    rw [← h1, ← h2]
    refine 𝒰                 rfl fun p hp => ?_
    have hp_eq : φ s₁ p hp = φ s₂ p hp := congr_fun (congr_fun heq p) hp
    dsimp [φ] at hp_eq
    rw [hp_eq]
  have himg : Smooth.image φ ⊆ Box := by
    intro e he
    rw [𝒹               ] at he
    rcases he with ⟨s, hs, rfl⟩
    simp only [Box, 𝔫            , 𝓊               ]
    intro p hp
    have hsm := hSmooth s hs
    exact padicValNat_lt_succ_self (hPr p hp).two_le hsm.1 hsm.2.1
  have hsum_eq : ∑ s ∈ Smooth, (1 : ℝ) / (s : ℝ) =
      ∑ e ∈ Smooth.image φ, ∏ x ∈ Pr.attach, ((1 : ℝ) / (x.1 : ℝ)) ^ e x.1 x.2 := by
    rw [𝓠                (fun s₁ h₁ s₂ h₂ heq => hinj h₁ h₂ heq)]
    refine 𝒦                rfl fun s hs => ?_
    have hprod := (hSmooth s hs).2.2
    have hattach : ∏ x ∈ Pr.attach, ((1 : ℝ) / (x.1 : ℝ)) ^ φ s x.1 x.2 =
        ∏ p ∈ Pr, ((1 : ℝ) / (p : ℝ)) ^ padicValNat p s :=
      𝔎                  Pr (fun p => ((1 : ℝ) / (p : ℝ)) ^ padicValNat p s)
    rw [hattach]
    conv_lhs => rw [← hprod]
    push_cast
    simp only [one_div, 𝓣                      , inv_pow]
  calc
    ∑ s ∈ Smooth, (1 : ℝ) / (s : ℝ)
      = ∑ e ∈ Smooth.image φ, ∏ x ∈ Pr.attach, ((1 : ℝ) / (x.1 : ℝ)) ^ e x.1 x.2 := hsum_eq
    _ ≤ ∑ e ∈ Box, ∏ x ∈ Pr.attach, ((1 : ℝ) / (x.1 : ℝ)) ^ e x.1 x.2 :=
        𝒵                                     himg fun _ _ _ =>
          𝓘                  fun _ _ => by positivity
    _ = ∏ p ∈ Pr, ∑ k ∈ 𝒷            (U + 1), ((1 : ℝ) / (p : ℝ)) ^ k :=
        (𝔛               Pr (fun _ => 𝒷            (U + 1)) (fun p k => ((1 : ℝ) / (p : ℝ)) ^ k)).symm
    _ ≤ ∏ p ∈ Pr, (p : ℝ) / ((p : ℝ) - 1) := by
        refine 𝔅                   (fun _ _ => 𝓓                 fun _ _ => by positivity) fun p hp => ?_
        exact geom_sum_inv_prime_le U p (hPr p hp).two_le

lemma smooth_inv_sum_le (U P₀ : ℕ) :
    ∑ s ∈ (𝒢          1 U).filter (fun s => ∀ p ∈ s.primeFactors, p ≤ P₀), (1 : ℝ) / s ≤
      ∏ p ∈ (𝒢          1 P₀).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1) := by
  refine smooth_inv_sum_le_aux U _ _ (fun p hp => (𝒜.mp                 hp).2) (fun s hs => ?_)
  simp only [𝒜                , 𝒥             ] at hs
  exact ⟨hs.1.1, hs.1.2, smooth_prod_padicValNat hs.1.1 hs.2⟩

lemma coprime_harmonic_ge (P₀ U : ℕ) :
    𝒪        ((U : ℝ) + 1) ≤
      (∏ p ∈ (𝒢          1 P₀).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1)) *
        ∑ n ∈ (𝒢          1 U).filter (fun n => ∀ p ∈ n.primeFactors, P₀ < p), (1 : ℝ) / n := by
  set Smooth := (𝒢          1 U).filter (fun s => ∀ p ∈ s.primeFactors, p ≤ P₀)
  set Cop := (𝒢          1 U).filter (fun n => ∀ p ∈ n.primeFactors, P₀ < p)
  let sPart : ℕ → ℕ := fun m => ∏ p ∈ m.primeFactors.filter (fun p => p ≤ P₀), p ^ m.factorization p
  let nPart : ℕ → ℕ := fun m => ∏ p ∈ m.primeFactors.filter (fun p => P₀ < p), p ^ m.factorization p
  have hm_eq : ∀ {m : ℕ}, 1 ≤ m → sPart m * nPart m = m := by
    intro m hm
    have hm0 : m ≠ 0 := by omega
    have hsplit : m.primeFactors =
        m.primeFactors.filter (fun p => p ≤ P₀) ∪ m.primeFactors.filter (fun p => P₀ < p) := by
      ext p
      simp only [𝓁               , 𝒜                ]
      by_cases hp : p ≤ P₀ <;> simp [hp]
      exact fun _ _ _ => Nat.lt_of_not_ge hp
    have hdisj : Disjoint (m.primeFactors.filter (fun p => p ≤ P₀))
        (m.primeFactors.filter (fun p => P₀ < p)) := by
      rw [𝓪                   ]
      intro p hp1 hp2
      simp only [𝒜                ] at hp1 hp2
      omega
    have hprod : sPart m * nPart m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
      dsimp [sPart, nPart]
      rw [← 𝔗                 hdisj, ← hsplit]
    rw [hprod]
    exact 𝓒                                  hm0
  have hinj : 𝓹         (fun m => (sPart m, nPart m)) ↑(𝒢          1 U) := by
    intro m₁ hm₁ m₂ hm₂ heq
    simp only [𝔡             , 𝒥             ] at hm₁ hm₂
    have h1 := hm_eq hm₁.1
    have h2 := hm_eq hm₂.1
    have hs : sPart m₁ = sPart m₂ := congr_arg Prod.fst heq
    have hn : nPart m₁ = nPart m₂ := congr_arg Prod.snd heq
    rw [← h1, ← h2, hs, hn]
  have himg : (𝒢          1 U).image (fun m => (sPart m, nPart m)) ⊆ Smooth ×ˢ Cop := by
    intro sn hsn
    rw [𝒹               ] at hsn
    rcases hsn with ⟨m, hm, rfl⟩
    simp only [𝒥             ] at hm
    have hmul := hm_eq hm.1
    have hs_pos : 0 < sPart m := 𝓎               fun p hp =>
      pow_pos (𝒴                             (𝒜.mp                 hp).1).pos _
    have hn_pos : 0 < nPart m := 𝓎               fun p hp =>
      pow_pos (𝒴                             (𝒜.mp                 hp).1).pos _
    have hs_le : sPart m ≤ U := le_trans (𝒸             hm.1 ⟨nPart m, hmul.symm⟩) hm.2
    have hn_le : nPart m ≤ U := le_trans (𝒸             hm.1 ⟨sPart m, hmul.symm.trans (mul_comm _ _)⟩) hm.2
    have hs_pf : ∀ p ∈ (sPart m).primeFactors, p ≤ P₀ := by
      intro p hp
      have hp_dvd : p ∣ sPart m := 𝓙                           hp
      have hp_prime : p.Prime := (𝒩.mp                    hp).1
      obtain ⟨q, hq, hpq⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hp_dvd
      have hqp : q.Prime := (𝒩.mp                    (𝒜.mp                 hq).1).1
      have hpeq : p = q := by
        have := hp_prime.dvd_of_dvd_pow hpq
        exact ((hqp.dvd_iff_eq hp_prime.ne_one).mp this).symm
      exact hpeq ▸ (𝒜.mp                 hq).2
    have hn_pf : ∀ p ∈ (nPart m).primeFactors, P₀ < p := by
      intro p hp
      have hp_dvd : p ∣ nPart m := 𝓙                           hp
      have hp_prime : p.Prime := (𝒩.mp                    hp).1
      obtain ⟨q, hq, hpq⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hp_dvd
      have hqp : q.Prime := (𝒩.mp                    (𝒜.mp                 hq).1).1
      have hpeq : p = q := by
        have := hp_prime.dvd_of_dvd_pow hpq
        exact ((hqp.dvd_iff_eq hp_prime.ne_one).mp this).symm
      exact hpeq ▸ (𝒜.mp                 hq).2
    simp only [𝓆                 , Smooth, Cop, 𝒜                , 𝒥             ]
    exact ⟨⟨⟨hs_pos, hs_le⟩, hs_pf⟩, ⟨⟨hn_pos, hn_le⟩, hn_pf⟩⟩
  have hsum_le : ∑ m ∈ 𝒢          1 U, (1 : ℝ) / m ≤
      (∑ s ∈ Smooth, (1 : ℝ) / s) * (∑ n ∈ Cop, (1 : ℝ) / n) := by
    calc
      ∑ m ∈ 𝒢          1 U, (1 : ℝ) / m
        = ∑ m ∈ 𝒢          1 U, (1 : ℝ) / ((sPart m : ℝ) * (nPart m : ℝ)) := by
            refine 𝒦                rfl fun m hm => ?_
            have hmul := hm_eq (𝒥.mp              hm).1
            rw [← 𝔲           , hmul]
      _ = ∑ sn ∈ (𝒢          1 U).image (fun m => (sPart m, nPart m)),
            (1 : ℝ) / ((sn.1 : ℝ) * (sn.2 : ℝ)) :=
            (𝓠                (f := fun sn : ℕ × ℕ => (1 : ℝ) / ((sn.1 : ℝ) * (sn.2 : ℝ)))
              (g := fun m => (sPart m, nPart m)) hinj).symm
      _ ≤ ∑ sn ∈ Smooth ×ˢ Cop, (1 : ℝ) / ((sn.1 : ℝ) * (sn.2 : ℝ)) :=
            𝒵                                     himg fun _ _ _ => by positivity
      _ = (∑ s ∈ Smooth, (1 : ℝ) / s) * (∑ n ∈ Cop, (1 : ℝ) / n) := by
            rw [𝔉                 , 𝔊                 ]
            refine 𝒦                rfl fun s _ => 𝒦                rfl fun n _ => by
              rw [one_div_mul_one_div]
  have hC : 0 ≤ ∑ n ∈ Cop, (1 : ℝ) / n := 𝓓                 fun _ _ => by positivity
  calc
    𝒪        ((U : ℝ) + 1) ≤ ∑ m ∈ 𝒢          1 U, (1 : ℝ) / m := harmonic_ge_log U
    _ ≤ (∑ s ∈ Smooth, (1 : ℝ) / s) * (∑ n ∈ Cop, (1 : ℝ) / n) := hsum_le
    _ ≤ (∏ p ∈ (𝒢          1 P₀).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1)) *
          ∑ n ∈ Cop, (1 : ℝ) / n :=
        mul_le_mul_of_nonneg_right (smooth_inv_sum_le U P₀) hC

lemma bernoulli_prime_pow_le {k1 p : ℕ} (hk1 : 1 ≤ k1) (hp : k1 < p) :
    ((p : ℝ) / ((p : ℝ) - 1)) ^ k1 - 1 ≤ (k1 : ℝ) / ((p : ℝ) - k1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast lt_of_le_of_lt hk1 hp
  have hpk : (k1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_sub1 : 0 < (p : ℝ) - 1 := sub_pos.mpr hp1
  have hp_subk : 0 < (p : ℝ) - k1 := sub_pos.mpr hpk
  have hbern_all : ∀ n : ℕ, 1 - (n : ℝ) * ((1 : ℝ) / (p : ℝ)) ≤ (1 - (1 : ℝ) / (p : ℝ)) ^ n := by
    have hge0 : 0 ≤ 1 - (1 : ℝ) / (p : ℝ) := by
      have : (1 : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hp0).mpr hp1.le
      linarith
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hnonneg_prod : 0 ≤ (n : ℝ) * ((1 : ℝ) / (p : ℝ)) ^ 2 := by positivity
      calc
        1 - ((n + 1 : ℕ) : ℝ) * ((1 : ℝ) / (p : ℝ))
          ≤ (1 - (n : ℝ) * ((1 : ℝ) / (p : ℝ))) * (1 - (1 : ℝ) / (p : ℝ)) := by
              push_cast
              linarith
        _ ≤ (1 - (1 : ℝ) / (p : ℝ)) ^ n * (1 - (1 : ℝ) / (p : ℝ)) :=
              mul_le_mul_of_nonneg_right ih hge0
        _ = (1 - (1 : ℝ) / (p : ℝ)) ^ (n + 1) := (pow_succ _ _).symm
  have hbern : 1 - (k1 : ℝ) / (p : ℝ) ≤ (1 - (1 : ℝ) / (p : ℝ)) ^ k1 := by
    simpa [div_eq_mul_inv] using hbern_all k1
  have hpos_lhs : 0 < 1 - (k1 : ℝ) / (p : ℝ) := by
    have : (k1 : ℝ) / (p : ℝ) < 1 := (div_lt_one hp0).mpr hpk
    linarith
  have hinv : ((1 - (1 : ℝ) / (p : ℝ)) ^ k1)⁻¹ ≤ (1 - (k1 : ℝ) / (p : ℝ))⁻¹ :=
    (inv_le_inv₀ (pow_pos (by
      have : (1 : ℝ) / (p : ℝ) < 1 := (div_lt_one hp0).mpr hp1
      linarith) k1) hpos_lhs).mpr hbern
  have hlhs_eq : ((p : ℝ) / ((p : ℝ) - 1)) ^ k1 = ((1 - (1 : ℝ) / (p : ℝ)) ^ k1)⁻¹ := by
    rw [← inv_pow]
    congr 1
    field_simp
  have hrhs_eq : (1 - (k1 : ℝ) / (p : ℝ))⁻¹ - 1 = (k1 : ℝ) / ((p : ℝ) - k1) := by
    field_simp
    ring
  linarith

/- Block 3B: Lower bound on G_val R and final Blecksmith-Erdos-Selfridge theorem -/

lemma squarefree_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using 𝕙                with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hs p (𝕗                      p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (𝕘                        hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      obtain ⟨q, hqs, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
      have hq : q.Prime := hs' q hqs
      have hpeq : p = q := ((hq.dvd_iff_eq hp.ne_one).mp hpq).symm
      exact hps (hpeq ▸ hqs)
    rw [𝕎                  hps]
    exact 𝓇.mpr                      ⟨hcop, hp.squarefree, ih hs'⟩

lemma prod_padicValNat_of_subset {s : ℕ} (hs : 1 ≤ s) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hsub : s.primeFactors ⊆ S) :
    ∏ p ∈ S, p ^ padicValNat p s = s := by
  have hs0 : s ≠ 0 := by omega
  have h1 : ∏ p ∈ S, p ^ padicValNat p s = ∏ p ∈ s.primeFactors, p ^ padicValNat p s := by
    rw [← 𝔍                  hsub]
    intro p hp hp_not
    have hnot_dvd : ¬ p ∣ s := fun hdvd => hp_not (𝒩.mpr                    ⟨hS p hp, hdvd, hs0⟩)
    rw [padicValNat.eq_zero_of_not_dvd hnot_dvd, pow_zero]
  rw [h1]
  have h2 : ∏ p ∈ s.primeFactors, p ^ padicValNat p s =
      ∏ p ∈ s.primeFactors, p ^ s.factorization p := by
    refine 𝒰                 rfl fun p hp => ?_
    rw [𝓭                     s (𝒩.mp                    hp).1]
  rw [h2]
  exact 𝓒                                  hs0

lemma fiber_sum_le_inv_h (k1 U : ℕ) (hk1 : 1 ≤ k1) (Pk : Finset ℕ) (Tk : Finset (Fin k1 → ℕ))
    (hPk : ∀ p ∈ Pk, p.Prime ∧ k1 < p)
    (hTk : ∀ t ∈ Tk, (∀ i, 1 ≤ t i ∧ t i ≤ U ∧ (t i).primeFactors ⊆ Pk) ∧ ∀ p ∈ Pk, ∃ i, p ∣ t i) :
    ∑ t ∈ Tk, ∏ i : Fin k1, (1 : ℝ) / (t i : ℝ) ≤
      ∏ p ∈ Pk, (k1 : ℝ) / ((p : ℝ) - k1) := by
  set Fset : Finset (Fin k1 → ℕ) :=
    (𝓀                (fun _ : Fin k1 => 𝒷            (U + 1))).filter (fun f => f ≠ 0)
  set Box := Pk.pi (fun _ => Fset)
  let φ : (Fin k1 → ℕ) → ∀ p ∈ Pk, Fin k1 → ℕ := fun t p _ i => padicValNat p (t i)
  have hPk_p : ∀ p ∈ Pk, p.Prime := fun p hp => (hPk p hp).1
  have hinj : 𝓹         φ ↑Tk := by
    intro t₁ ht₁ t₂ ht₂ heq
    ext i
    have ht1_i := (hTk t₁ ht₁).1 i
    have ht2_i := (hTk t₂ ht₂).1 i
    have h1 := prod_padicValNat_of_subset ht1_i.1 hPk_p ht1_i.2.2
    have h2 := prod_padicValNat_of_subset ht2_i.1 hPk_p ht2_i.2.2
    rw [← h1, ← h2]
    refine 𝒰                 rfl fun p hp => ?_
    have hpeq : φ t₁ p hp i = φ t₂ p hp i :=
      congr_fun (congr_fun (congr_fun heq p) hp) i
    dsimp [φ] at hpeq
    rw [hpeq]
  have himg : Tk.image φ ⊆ Box := by
    intro e he
    rw [𝒹               ] at he
    rcases he with ⟨t, ht, rfl⟩
    simp only [Box, 𝔫            , Fset, 𝒜                , 𝓈                   , 𝓊               ]
    intro p hp
    refine ⟨fun i => padicValNat_lt_succ_self (hPk p hp).1.two_le ((hTk t ht).1 i).1 ((hTk t ht).1 i).2.1, ?_⟩
    obtain ⟨i, hi⟩ := (hTk t ht).2 p hp
    have hti0 : t i ≠ 0 := by have := ((hTk t ht).1 i).1; omega
    have hpos : 0 < padicValNat p (t i) := by
      rw [← 𝓭                     (t i) (hPk p hp).1]
      exact (hPk p hp).1.factorization_pos_of_dvd hti0 hi
    intro h0
    have := congr_fun h0 i
    dsimp [φ] at this
    omega
  have hsum_eq : ∑ t ∈ Tk, ∏ i : Fin k1, (1 : ℝ) / (t i : ℝ) =
      ∑ e ∈ Tk.image φ, ∏ x ∈ Pk.attach, ∏ i : Fin k1, ((1 : ℝ) / (x.1 : ℝ)) ^ e x.1 x.2 i := by
    rw [𝓠                (fun t₁ h₁ t₂ h₂ heq => hinj h₁ h₂ heq)]
    refine 𝒦                rfl fun t ht => ?_
    have hattach : ∏ x ∈ Pk.attach, ∏ i : Fin k1, ((1 : ℝ) / (x.1 : ℝ)) ^ φ t x.1 x.2 i =
        ∏ p ∈ Pk, ∏ i : Fin k1, ((1 : ℝ) / (p : ℝ)) ^ padicValNat p (t i) :=
      𝔎                  Pk (fun p => ∏ i : Fin k1, ((1 : ℝ) / (p : ℝ)) ^ padicValNat p (t i))
    rw [hattach, 𝕔               ]
    refine 𝒰                 rfl fun i _ => ?_
    have hti := (hTk t ht).1 i
    have hprod := prod_padicValNat_of_subset hti.1 hPk_p hti.2.2
    conv_lhs => rw [← hprod]
    push_cast
    simp only [one_div, 𝓣                      , inv_pow]
  have hfactor : ∀ p ∈ Pk,
      ∑ f ∈ Fset, ∏ i : Fin k1, ((1 : ℝ) / (p : ℝ)) ^ f i ≤ (k1 : ℝ) / ((p : ℝ) - k1) := by
    intro p hp
    have h0_mem : (0 : Fin k1 → ℕ) ∈ 𝓀                (fun _ : Fin k1 => 𝒷            (U + 1)) := by
      simp [𝓈                   ]
    have hadd1 : (∑ f ∈ Fset, ∏ i : Fin k1, ((1 : ℝ) / (p : ℝ)) ^ f i) + 1 =
        ∑ f ∈ 𝓀                (fun _ : Fin k1 => 𝒷            (U + 1)),
          ∏ i : Fin k1, ((1 : ℝ) / (p : ℝ)) ^ f i := by
      have hsplit : 𝓀                (fun _ : Fin k1 => 𝒷            (U + 1)) = insert 0 Fset := by
        ext f
        simp only [𝔘                , Fset, 𝒜                , 𝓈                   , 𝓊               ]
        by_cases hf : f = 0 <;> simp [hf]
      have h0_not : (0 : Fin k1 → ℕ) ∉ Fset := by simp [Fset]
      rw [hsplit, 𝔔                 h0_not]
      simp [add_comm]
    have hprod_sum : ∑ f ∈ 𝓀                (fun _ : Fin k1 => 𝒷            (U + 1)),
          ∏ i : Fin k1, ((1 : ℝ) / (p : ℝ)) ^ f i =
        (∑ e ∈ 𝒷            (U + 1), ((1 : ℝ) / (p : ℝ)) ^ e) ^ k1 := by
      rw [𝓼                        (𝒷            (U + 1)) (fun _ e => ((1 : ℝ) / (p : ℝ)) ^ e),
        𝓚                , 𝓷              ]
    have hpow_le : (∑ e ∈ 𝒷            (U + 1), ((1 : ℝ) / (p : ℝ)) ^ e) ^ k1 ≤
        ((p : ℝ) / ((p : ℝ) - 1)) ^ k1 := by
      refine pow_le_pow_left₀ (𝓓                 fun _ _ => by positivity) ?_ k1
      exact geom_sum_inv_prime_le U p (hPk p hp).1.two_le
    have hbern := bernoulli_prime_pow_le hk1 (hPk p hp).2
    linarith
  calc
    ∑ t ∈ Tk, ∏ i : Fin k1, (1 : ℝ) / (t i : ℝ)
      = ∑ e ∈ Tk.image φ, ∏ x ∈ Pk.attach, ∏ i : Fin k1, ((1 : ℝ) / (x.1 : ℝ)) ^ e x.1 x.2 i := hsum_eq
    _ ≤ ∑ e ∈ Box, ∏ x ∈ Pk.attach, ∏ i : Fin k1, ((1 : ℝ) / (x.1 : ℝ)) ^ e x.1 x.2 i :=
        𝒵                                     himg fun _ _ _ =>
          𝓘                  fun _ _ => 𝓘                  fun _ _ => by positivity
    _ = ∏ p ∈ Pk, ∑ f ∈ Fset, ∏ i : Fin k1, ((1 : ℝ) / (p : ℝ)) ^ f i :=
        (𝔛               Pk (fun _ => Fset) (fun p f => ∏ i : Fin k1, ((1 : ℝ) / (p : ℝ)) ^ f i)).symm
    _ ≤ ∏ p ∈ Pk, (k1 : ℝ) / ((p : ℝ) - k1) := by
        refine 𝔅                   (fun _ _ => 𝓓                 fun _ _ =>
          𝓘                  fun _ _ => by positivity) hfactor

lemma pow_coprime_sum_le_G {k1 P₀ R : ℕ} (hk1 : 1 ≤ k1) (hP0 : k1 ≤ P₀) (hR : 1 ≤ R) :
    (∑ n ∈ (𝒢          1 (𝓿         ((R : ℝ) ^ ((1 : ℝ) / k1)))).filter
        (fun n => ∀ p ∈ n.primeFactors, P₀ < p), (1 : ℝ) / n) ^ k1 ≤ G_val k1 P₀ R := by
  set U := 𝓿         ((R : ℝ) ^ ((1 : ℝ) / k1))
  set Cop := (𝒢          1 U).filter (fun n => ∀ p ∈ n.primeFactors, P₀ < p)
  set T : Finset (Fin k1 → ℕ) := 𝓀                (fun _ : Fin k1 => Cop)
  let rad : ℕ → ℕ := fun m => ∏ p ∈ m.primeFactors, p
  let radT : (Fin k1 → ℕ) → ℕ := fun t => rad (∏ i : Fin k1, t i)
  have hpow_sum : (∑ n ∈ Cop, (1 : ℝ) / n) ^ k1 = ∑ t ∈ T, ∏ i : Fin k1, (1 : ℝ) / (t i : ℝ) := by
    have hconst : (∑ n ∈ Cop, (1 : ℝ) / n) ^ k1 = ∏ _i : Fin k1, ∑ n ∈ Cop, (1 : ℝ) / n := by
      rw [𝓚                , 𝓷              ]
    rw [hconst, 𝓼                        Cop (fun _ n => (1 : ℝ) / n)]
  have hmaps : ∀ t ∈ T, radT t ∈ S_R P₀ R := by
    intro t ht
    simp only [T, 𝓈                   , Cop, 𝒜                , 𝒥             ] at ht
    have hU_pow : U ^ k1 ≤ R := by
      have hk1_ne : (k1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : k1 ≠ 0)
      have hU_le : (U : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / k1) := 𝔱            (by positivity)
      have hpow : ((U ^ k1 : ℕ) : ℝ) ≤ (R : ℝ) := by
        calc
          ((U ^ k1 : ℕ) : ℝ) = (U : ℝ) ^ k1 := by push_cast; rfl
          _ ≤ ((R : ℝ) ^ ((1 : ℝ) / k1)) ^ k1 := pow_le_pow_left₀ (𝒯               _) hU_le k1
          _ = (R : ℝ) := by
              rw [← 𝒿                , ← 𝓖             (𝒯               _), one_div_mul_cancel hk1_ne,
                𝕫            ]
      exact_mod_cast hpow
    have hprod_pos : 0 < ∏ i : Fin k1, t i := 𝓎               fun i _ => (ht i).1.1
    have hprod_le : ∏ i : Fin k1, t i ≤ U ^ k1 := by
      calc
        ∏ i : Fin k1, t i ≤ ∏ _i : Fin k1, U := 𝔂                    fun i _ => (ht i).1.2
        _ = U ^ k1 := by simp
    have hrad_dvd : radT t ∣ ∏ i : Fin k1, t i := Nat.prod_primeFactors_dvd _
    have hrad_sq : Squarefree (radT t) :=
      squarefree_prod_primes fun p hp => (𝒩.mp                    hp).1
    have hrad_pos : 0 < radT t := 𝔚                  hrad_sq.ne_zero
    have hrad_le : radT t ≤ R := (𝒸             hprod_pos hrad_dvd).trans (hprod_le.trans hU_pow)
    have hrad_pf : ∀ p ∈ (radT t).primeFactors, P₀ < p := by
      intro p hp
      dsimp only [radT, rad] at hp
      rw [𝓲                                 ] at hp
      have hp_prime := (𝒩.mp                    hp).1
      have hp_dvd := (𝒩.mp                    hp).2.1
      obtain ⟨i, _, hi⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hp_dvd
      have hti0 : t i ≠ 0 := by have := (ht i).1.1; omega
      exact (ht i).2 p (𝒩.mpr                    ⟨hp_prime, hi, hti0⟩)
    simp only [S_R, 𝒜                , 𝒥             , GoodMod]
    exact ⟨⟨hrad_pos, hrad_le⟩, hrad_sq, hrad_pf⟩
  rw [hpow_sum, ← 𝕃                               hmaps, G_val]
  refine 𝒽                 fun k hk => ?_
  simp only [S_R, 𝒜                , 𝒥             ] at hk
  have hk_good := hk.2
  have hPk : ∀ p ∈ k.primeFactors, p.Prime ∧ k1 < p := by
    intro p hp
    exact ⟨(𝒩.mp                    hp).1, lt_of_le_of_lt hP0 (hk_good.2 p hp)⟩
  have hTk : ∀ t ∈ T.filter (fun t => radT t = k),
      (∀ i, 1 ≤ t i ∧ t i ≤ U ∧ (t i).primeFactors ⊆ k.primeFactors) ∧
        ∀ p ∈ k.primeFactors, ∃ i, p ∣ t i := by
    intro t ht
    rw [𝒜                ] at ht
    rcases ht with ⟨htT, hrad_eq⟩
    simp only [T, 𝓈                   , Cop, 𝒜                , 𝒥             ] at htT
    have hprod_pf : (∏ i : Fin k1, t i).primeFactors = k.primeFactors := by
      dsimp only [radT, rad] at hrad_eq
      rw [← hrad_eq, 𝓲                                 ]
    refine ⟨fun i => ?_, fun p hp => ?_⟩
    · refine ⟨(htT i).1.1, (htT i).1.2, ?_⟩
      rw [← hprod_pf]
      exact 𝓬                     (𝕜                      _ (𝒾               i))
        (𝓎               fun j _ => (htT j).1.1).ne'
    · rw [← hprod_pf] at hp
      have hp_prime := (𝒩.mp                    hp).1
      have hp_dvd := (𝒩.mp                    hp).2.1
      obtain ⟨i, _, hi⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hp_dvd
      exact ⟨i, hi⟩
  calc
    ∑ t ∈ T.filter (fun t => radT t = k), ∏ i : Fin k1, (1 : ℝ) / (t i : ℝ)
      ≤ ∏ p ∈ k.primeFactors, (k1 : ℝ) / ((p : ℝ) - k1) :=
          fiber_sum_le_inv_h k1 U hk1 k.primeFactors (T.filter (fun t => radT t = k)) hPk hTk
    _ = (h_val k1 k)⁻¹ := by
        have hh_pos : (∏ p ∈ k.primeFactors, ((p : ℝ) - k1) / (k1 : ℝ)) ≠ 0 := by
          rw [← h_val]
          exact (h_val_pos hk1 hP0 hk_good).ne'
        rw [h_val, ← one_div, eq_div_iff hh_pos, ← 𝕍                      ]
        refine 𝕐                  fun p hp => ?_
        have hp_gt := (hPk p hp).2
        have hpk : (p : ℝ) - k1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp_gt.ne')
        have hk0 : (k1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : k1 ≠ 0)
        field_simp

noncomputable def C_smooth (P₀ : ℕ) : ℝ :=
  ∏ p ∈ (𝒢          1 P₀).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1)

lemma C_smooth_pos (P₀ : ℕ) : 0 < C_smooth P₀ := by
  refine 𝓎               fun p hp => ?_
  have hp2 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (𝒜.mp                 hp).2.one_lt
  exact div_pos (by positivity) (sub_pos.mpr hp2)

lemma G_val_lower {k1 P₀ R : ℕ} (hk1 : 1 ≤ k1) (hP0 : k1 ≤ P₀) (hR : 1 ≤ R) :
    (𝒪        (R : ℝ) / ((k1 : ℝ) * C_smooth P₀)) ^ k1 ≤ G_val k1 P₀ R := by
  set U := 𝓿         ((R : ℝ) ^ ((1 : ℝ) / k1))
  have hlogR_nonneg : 0 ≤ 𝒪        (R : ℝ) := 𝕭               (by exact_mod_cast hR)
  have hC_pos : 0 < C_smooth P₀ := C_smooth_pos P₀
  have hk1_pos : (0 : ℝ) < (k1 : ℝ) := by exact_mod_cast hk1
  have hrpow_pos : 0 < (R : ℝ) ^ ((1 : ℝ) / k1) := 𝓮                    (by exact_mod_cast hR) _
  have hrpow_lt : (R : ℝ) ^ ((1 : ℝ) / k1) < (U : ℝ) + 1 := 𝔑                    _
  have hlog_le : 𝒪        (R : ℝ) / (k1 : ℝ) ≤ 𝒪        ((U : ℝ) + 1) := by
    calc
      𝒪        (R : ℝ) / (k1 : ℝ) = (1 / (k1 : ℝ)) * 𝒪        (R : ℝ) := by ring
      _ = 𝒪        ((R : ℝ) ^ ((1 : ℝ) / k1)) := (𝔯             (by exact_mod_cast hR) _).symm
      _ ≤ 𝒪        ((U : ℝ) + 1) := 𝔪               hrpow_pos hrpow_lt.le
  have hcop_har := coprime_harmonic_ge P₀ U
  change 𝒪        ((U : ℝ) + 1) ≤ C_smooth P₀ * ∑ n ∈ (𝒢          1 U).filter
      (fun n => ∀ p ∈ n.primeFactors, P₀ < p), (1 : ℝ) / n at hcop_har
  have hdiv_le : 𝒪        (R : ℝ) / ((k1 : ℝ) * C_smooth P₀) ≤
      ∑ n ∈ (𝒢          1 U).filter (fun n => ∀ p ∈ n.primeFactors, P₀ < p), (1 : ℝ) / n := by
    rw [← div_div, div_le_iff₀ hC_pos]
    calc
      𝒪        (R : ℝ) / (k1 : ℝ) ≤ 𝒪        ((U : ℝ) + 1) := hlog_le
      _ ≤ _ := hcop_har
      _ = (∑ n ∈ (𝒢          1 U).filter (fun n => ∀ p ∈ n.primeFactors, P₀ < p), (1 : ℝ) / n) *
            C_smooth P₀ := mul_comm _ _
  have hpow_le : (𝒪        (R : ℝ) / ((k1 : ℝ) * C_smooth P₀)) ^ k1 ≤
      (∑ n ∈ (𝒢          1 U).filter (fun n => ∀ p ∈ n.primeFactors, P₀ < p), (1 : ℝ) / n) ^ k1 :=
    pow_le_pow_left₀ (div_nonneg hlogR_nonneg (mul_pos hk1_pos hC_pos).le) hdiv_le k1
  exact hpow_le.trans (pow_coprime_sum_le_G hk1 hP0 hR)

lemma erdos_17_upper_BES {A : ℝ} (_hA : 0 < A) :
    (fun x : ℕ => (Erdos17.clusterPrimeCount x : ℝ)) =O[atTop]
      fun x : ℕ => (x : ℝ) / (𝒪        (x : ℝ)) ^ A := by
  set K := max 1 (𝔸        A)
  have hK1 : 1 ≤ K := le_max_left 1 _
  have hAK : A ≤ (K : ℝ) := (Nat.le_ceil A).trans (by exact_mod_cast le_max_right 1 (𝔸        A))
  set P₀ := max (gapM K) ((K + 1) ^ 4)
  have hP0_gap : gapM K ≤ P₀ := le_max_left _ _
  have hP0_pow : (K + 1) ^ 4 ≤ P₀ := le_max_right _ _
  have hk1 : 1 ≤ K + 1 := 𝔰            K
  have hP0_k1 : K + 1 ≤ P₀ := le_trans (𝔬               (by decide) _) hP0_pow
  set c_G : ℝ := (1 / (6 * (K + 1 : ℝ) * C_smooth P₀)) ^ (K + 1)
  have hcG_pos : 0 < c_G := by
    have := C_smooth_pos P₀
    positivity
  set M_tup : ℝ := ((validTuples K).card : ℝ)
  set C_big : ℝ := (gapM K + 1 : ℝ) + M_tup * ((P₀ + 2 : ℝ) + c_G⁻¹ + 1)
  have hC_big_pos : 0 < C_big := by
    have hM0 : 0 ≤ M_tup := 𝒯               _
    have hP00 : 0 ≤ (P₀ : ℝ) := 𝒯               _
    have hgap0 : 0 ≤ (gapM K : ℝ) := 𝒯               _
    positivity
  have hev_log1 : ∀ᶠ x : ℕ in atTop, (1 : ℝ) ≤ 𝒪        (x : ℝ) :=
    (𝕪.comp                      tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hev_littleO : ∀ᶠ x : ℕ in atTop,
      𝒪        (x : ℝ) ^ (K + 1 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 6) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (K + 1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 6)).comp_tendsto
      tendsto_natCast_atTop_atTop
    filter_upwards [ho.bound zero_lt_one, hev_log1, eventually_ge_atTop 1] with x hbound hlog1 hx1
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
    have h1 : 0 ≤ 𝒪        (x : ℝ) ^ (K + 1 : ℝ) := 𝒱                (zero_le_one.trans hlog1) _
    have h2 : 0 ≤ (x : ℝ) ^ ((1 : ℝ) / 6) := 𝒱                hx_pos.le _
    dsimp only [Function.comp_apply] at hbound
    rw [𝓗                   h1, 𝓗                   h2, one_mul] at hbound
    exact hbound
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_big, ?_⟩
  filter_upwards [eventually_ge_atTop 512, hev_log1, hev_littleO] with x hx512 hlog1 hlog_x16
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hx13_ge8 : (8 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 3) := by
    by_contra! hlt
    have h3 : ((x : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 < (8 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hlt (𝒱                hx_pos.le _) (by decide)
    have heq : ((x : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (x : ℝ) := by
      rw [← 𝒿                , ← 𝓖             hx_pos.le]
      norm_num
    have hx512_r : (512 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx512
    linarith [show (8 : ℝ) ^ 3 = 512 by norm_num]
  have hx16_ge2 : (2 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 6) := by
    by_contra! hlt
    have h6 : ((x : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 < (2 : ℝ) ^ 6 :=
      pow_lt_pow_left₀ hlt (𝒱                hx_pos.le _) (by decide)
    have heq : ((x : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 = (x : ℝ) := by
      rw [← 𝒿                , ← 𝓖             hx_pos.le]
      norm_num
    have hx512_r : (512 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx512
    linarith [show (2 : ℝ) ^ 6 = 64 by norm_num]
  set R := 𝓿         ((x : ℝ) ^ ((1 : ℝ) / 3))
  have hR_le : (R : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 3) := 𝔱            (𝒱                hx_pos.le _)
  have hR_ge_half : (1 / 2 : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 3) ≤ (R : ℝ) := by
    have hlt := 𝔑                    ((x : ℝ) ^ ((1 : ℝ) / 3))
    linarith
  have hR_ge8 : 8 ≤ R := Nat.le_floor hx13_ge8
  have hR1 : 1 ≤ R := by omega
  have hR_ge_x16 : (x : ℝ) ^ ((1 : ℝ) / 6) ≤ (R : ℝ) := by
    have hmul13 : (x : ℝ) ^ ((1 : ℝ) / 3) = (x : ℝ) ^ ((1 : ℝ) / 6) * (x : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [← 𝓾             hx_pos]
      norm_num
    calc
      (x : ℝ) ^ ((1 : ℝ) / 6) = 1 * (x : ℝ) ^ ((1 : ℝ) / 6) := (one_mul _).symm
      _ ≤ ((1 / 2 : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 6)) * (x : ℝ) ^ ((1 : ℝ) / 6) :=
          mul_le_mul_of_nonneg_right (by linarith) (𝒱                hx_pos.le _)
      _ = (1 / 2 : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 3) := by rw [hmul13]; ring
      _ ≤ (R : ℝ) := hR_ge_half
  have hlogR : (1 / 6 : ℝ) * 𝒪        (x : ℝ) ≤ 𝒪        (R : ℝ) := by
    calc
      (1 / 6 : ℝ) * 𝒪        (x : ℝ) = 𝒪        ((x : ℝ) ^ ((1 : ℝ) / 6)) :=
          (𝔯             hx_pos _).symm
      _ ≤ 𝒪        (R : ℝ) := 𝔪               (𝓮                    hx_pos _) hR_ge_x16
  have hG_lb : c_G * 𝒪        (x : ℝ) ^ (K + 1) ≤ G_val (K + 1) P₀ R := by
    have h1 : (1 / (6 * (K + 1 : ℝ) * C_smooth P₀)) * 𝒪        (x : ℝ) ≤
        𝒪        (R : ℝ) / (((K + 1 : ℕ) : ℝ) * C_smooth P₀) := by
      have hC := C_smooth_pos P₀
      have hk_r : (0 : ℝ) < (K + 1 : ℝ) := by positivity
      push_cast
      rw [le_div_iff₀ (mul_pos hk_r hC)]
      have heq : (1 / (6 * (K + 1 : ℝ) * C_smooth P₀)) * 𝒪        (x : ℝ) *
          (((K : ℝ) + 1) * C_smooth P₀) = (1 / 6 : ℝ) * 𝒪        (x : ℝ) := by
        field_simp
      rw [heq]
      exact hlogR
    have hpow : (1 / (6 * (K + 1 : ℝ) * C_smooth P₀) * 𝒪        (x : ℝ)) ^ (K + 1) ≤
        (𝒪        (R : ℝ) / (((K + 1 : ℕ) : ℝ) * C_smooth P₀)) ^ (K + 1) :=
      pow_le_pow_left₀ (by have := C_smooth_pos P₀; positivity) h1 (K + 1)
    rw [mul_pow] at hpow
    exact hpow.trans (G_val_lower hk1 hP0_k1 hR1)
  have hG_lb_pos : 0 < c_G * 𝒪        (x : ℝ) ^ (K + 1) :=
    mul_pos hcG_pos (pow_pos (by linarith) _)
  have hx_div_G : (x : ℝ) / G_val (K + 1) P₀ R ≤
      c_G⁻¹ * ((x : ℝ) / 𝒪        (x : ℝ) ^ (K + 1)) := by
    have hdiv := div_le_div_of_nonneg_left hx_pos.le hG_lb_pos hG_lb
    calc
      (x : ℝ) / G_val (K + 1) P₀ R ≤ (x : ℝ) / (c_G * 𝒪        (x : ℝ) ^ (K + 1)) := hdiv
      _ = c_G⁻¹ * ((x : ℝ) / 𝒪        (x : ℝ) ^ (K + 1)) := by ring
  have hlogK_le_x16 : 𝒪        (x : ℝ) ^ (K + 1) ≤ (x : ℝ) ^ ((1 : ℝ) / 6) := by
    have hcast : 𝒪        (x : ℝ) ^ (K + 1) = 𝒪        (x : ℝ) ^ ((K + 1 : ℕ) : ℝ) :=
      (𝒿                 _ _).symm
    push_cast at hcast
    exact hcast ▸ hlog_x16
  have hx56_le : (x : ℝ) ^ ((5 : ℝ) / 6) ≤ (x : ℝ) / 𝒪        (x : ℝ) ^ (K + 1) := by
    have hlogK_pos : 0 < 𝒪        (x : ℝ) ^ (K + 1) := pow_pos (by linarith) _
    rw [le_div_iff₀ hlogK_pos]
    calc
      (x : ℝ) ^ ((5 : ℝ) / 6) * 𝒪        (x : ℝ) ^ (K + 1)
        ≤ (x : ℝ) ^ ((5 : ℝ) / 6) * (x : ℝ) ^ ((1 : ℝ) / 6) :=
            mul_le_mul_of_nonneg_left hlogK_le_x16 (𝒱                hx_pos.le _)
      _ = (x : ℝ) := by
            rw [← 𝓾             hx_pos]
            norm_num
  have hR52_le : ((R : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 ≤ (x : ℝ) ^ ((5 : ℝ) / 6) := by
    have hR_pow : (R : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 4) ≤ (x : ℝ) ^ ((5 : ℝ) / 12) := by
      have h1 : (R : ℝ) ^ ((1 : ℝ) / 4) ≤ ((x : ℝ) ^ ((1 : ℝ) / 3)) ^ ((1 : ℝ) / 4) :=
        𝓛                 (𝒯               _) hR_le (by norm_num)
      calc
        (R : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 4)
          ≤ (x : ℝ) ^ ((1 : ℝ) / 3) * ((x : ℝ) ^ ((1 : ℝ) / 3)) ^ ((1 : ℝ) / 4) :=
            mul_le_mul hR_le h1 (𝒱                (𝒯               _) _) (𝒱                hx_pos.le _)
        _ = (x : ℝ) ^ ((5 : ℝ) / 12) := by
            rw [← 𝓖             hx_pos.le, ← 𝓾             hx_pos]
            norm_num
    calc
      ((R : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 ≤ ((x : ℝ) ^ ((5 : ℝ) / 12)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (𝒯               _) (𝒱                (𝒯               _) _))
          hR_pow 2
      _ = (x : ℝ) ^ ((5 : ℝ) / 6) := by
          rw [← 𝒿                , ← 𝓖             hx_pos.le]
          norm_num
  have hx13_le_x56 : (x : ℝ) ^ ((1 : ℝ) / 3) ≤ (x : ℝ) ^ ((5 : ℝ) / 6) :=
    𝓳                                (by exact_mod_cast (by omega : 1 ≤ x)) (by norm_num)
  have h1_le_xdiv : 1 ≤ (x : ℝ) / 𝒪        (x : ℝ) ^ (K + 1) := by
    have hx56_ge1 : (1 : ℝ) ≤ (x : ℝ) ^ ((5 : ℝ) / 6) :=
      𝕬                (by exact_mod_cast (by omega : 1 ≤ x)) (by norm_num)
    exact hx56_ge1.trans hx56_le
  have htuple_le : ∀ d ∈ validTuples K,
      (((𝒢          0 x).filter (fun p => ∀ j : Fin (K + 1), (p - tupleShift d j).Prime)).card : ℝ) ≤
        ((P₀ + 2 : ℝ) + c_G⁻¹ + 1) * ((x : ℝ) / 𝒪        (x : ℝ) ^ (K + 1)) := by
    intro d hd
    have hc_mono := validTuples_strictMono hd
    have hc_le : ∀ j, tupleShift d j ≤ P₀ := fun j => le_trans (le_of_lt (validTuples_lt_gapM hd j)) hP0_gap
    have hsel := selberg_prime_tuple_upper hc_mono hc_le hP0_pow hR1 (x := x)
    have hP0_bound : (P₀ + R + 1 : ℝ) ≤ (P₀ + 2 : ℝ) * ((x : ℝ) / 𝒪        (x : ℝ) ^ (K + 1)) := by
      have hR_le_div : (R : ℝ) ≤ (x : ℝ) / 𝒪        (x : ℝ) ^ (K + 1) :=
        hR_le.trans (hx13_le_x56.trans hx56_le)
      have hP0_nonneg : 0 ≤ (P₀ : ℝ) + 1 := by positivity
      calc
        (P₀ + R + 1 : ℝ) = ((P₀ : ℝ) + 1) * 1 + (R : ℝ) := by ring
        _ ≤ ((P₀ : ℝ) + 1) * ((x : ℝ) / 𝒪        (x : ℝ) ^ (K + 1)) +
              ((x : ℝ) / 𝒪        (x : ℝ) ^ (K + 1)) :=
            add_le_add (mul_le_mul_of_nonneg_left h1_le_xdiv hP0_nonneg) hR_le_div
        _ = (P₀ + 2 : ℝ) * ((x : ℝ) / 𝒪        (x : ℝ) ^ (K + 1)) := by ring
    have herr_bound : ((R : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 ≤ (x : ℝ) / 𝒪        (x : ℝ) ^ (K + 1) :=
      hR52_le.trans hx56_le
    linarith
  have hsum_tuples : ∑ d ∈ validTuples K,
      (((𝒢          0 x).filter (fun p => ∀ j : Fin (K + 1), (p - tupleShift d j).Prime)).card : ℝ) ≤
      M_tup * ((P₀ + 2 : ℝ) + c_G⁻¹ + 1) * ((x : ℝ) / 𝒪        (x : ℝ) ^ (K + 1)) := by
    calc
      _ ≤ ∑ _d ∈ validTuples K, ((P₀ + 2 : ℝ) + c_G⁻¹ + 1) * ((x : ℝ) / 𝒪        (x : ℝ) ^ (K + 1)) :=
          𝒽                 htuple_le
      _ = M_tup * ((P₀ + 2 : ℝ) + c_G⁻¹ + 1) * ((x : ℝ) / 𝒪        (x : ℝ) ^ (K + 1)) := by
          rw [𝓔               , nsmul_eq_mul]
          ring
  have hcount_le : (Erdos17.clusterPrimeCount x : ℝ) ≤ C_big * ((x : ℝ) / 𝒪        (x : ℝ) ^ (K + 1)) := by
    have h1 := clusterPrimeCount_le_tuples K x
    have hgap : (gapM K + 1 : ℝ) ≤ (gapM K + 1 : ℝ) * ((x : ℝ) / 𝒪        (x : ℝ) ^ (K + 1)) := by
      have : 0 ≤ (gapM K + 1 : ℝ) := by positivity
      simpa using mul_le_mul_of_nonneg_left h1_le_xdiv this
    linarith
  have hlog_pow_le : 𝒪        (x : ℝ) ^ A ≤ 𝒪        (x : ℝ) ^ (K + 1) := by
    have hcast : 𝒪        (x : ℝ) ^ (K + 1) = 𝒪        (x : ℝ) ^ ((K + 1 : ℕ) : ℝ) :=
      (𝒿                 _ _).symm
    rw [hcast]
    refine 𝓳                                hlog1 ?_
    push_cast
    linarith
  have hdiv_A : (x : ℝ) / 𝒪        (x : ℝ) ^ (K + 1) ≤ (x : ℝ) / 𝒪        (x : ℝ) ^ A :=
    div_le_div_of_nonneg_left hx_pos.le (𝓮                    (by linarith) A) hlog_pow_le
  have hnorm_lhs : ‖(Erdos17.clusterPrimeCount x : ℝ)‖ = (Erdos17.clusterPrimeCount x : ℝ) :=
    𝓗                   (𝒯               _)
  have hnorm_rhs : ‖(x : ℝ) / 𝒪        (x : ℝ) ^ A‖ = (x : ℝ) / 𝒪        (x : ℝ) ^ A :=
    𝓗                   (div_nonneg hx_pos.le (𝒱                (zero_le_one.trans hlog1) A))
  rw [hnorm_lhs, hnorm_rhs]
  exact hcount_le.trans (mul_le_mul_of_nonneg_left hdiv_A hC_big_pos.le)

end Erdos17BES

theorem OMA.solution : type_of% @Erdos17.erdos_17.variants.upper_BES :=
  @Erdos17BES.erdos_17_upper_BES
