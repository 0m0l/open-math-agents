import FormalConjectures.ErdosProblems.«1190»
open Filter renaming eventually_gt_atTop → 𝒩,eventually_ge_atTop → 𝓪
open Finset renaming mem_filter → 𝒪,Ioc → 𝒴,range → 𝒹,prod_filter_mul_prod_filter_not → 𝓁,card_le_card → 𝓃,univ → 𝓆,equivFin → 𝓊,prod_le_prod → 𝓌,mem_range → 𝓐,dvd_prod_of_mem → 𝓑,mem_univ → 𝓒,prod_le_prod' → 𝓖,disjoint_left → 𝓗,prod_const → 𝓙,sum_congr → 𝓜,disjoint_filter_filter → 𝓣,Ioc_disjoint_Ioc_of_le → 𝓥,sum_add_distrib → 𝓬,prod_subtype → 𝓮,prod_congr → 𝓲,sum_const → 𝓴,mem_image → 𝓵,prod_pos → 𝓸,mem_Ioc → 𝓻,sum_range_id_mul_two → 𝔖,sum_mul → 𝔗,sum_fin_eq_sum_range → 𝔘,sum_div → 𝔙,subset_univ → 𝔚,prod_ne_zero_iff → 𝔛,prod_mul_distrib → 𝔜,prod_le_prod_of_subset_of_one_le' → 𝔞,prod_filter_of_ne → 𝔟,prod_eq_one → 𝔡,mem_Icc → 𝔢,card_univ → 𝔣,card_image_of_injOn → 𝔤,card_equiv → 𝔥,card_eq_sum_card_fiberwise → 𝔦,card_biUnion → 𝔧,Icc → 𝔨
open Fintype renaming prod_eq_mul_prod_compl → 𝓚,piFinset → 𝔐,card_piFinset → 𝔑,card_fin → 𝔒,card_congr → 𝔓,card → 𝔔
open Function renaming Injective → 𝓭,onFun → 𝔊,comp_def → 𝔍,comp_apply → 𝔎,Surjective → 𝔏
open Int renaming natCast_modEq_iff → 𝓯
open Nat renaming floor → 𝒬,Prime → 𝒰,le_ceil → 𝒳,succ_pos → 𝒶,sqrt → 𝒻,lt_floor_add_one → 𝓂,ceil → 𝓅,floor_le → 𝓈,Coprime → 𝓋,le_floor → 𝓠,primeCounting → 𝓢,pow_factorization_choose_le → 𝓦,lt_of_not_ge → 𝓧,zero_le → 𝓨,lt_succ_iff → 𝓽,cast_nonneg → 𝓾,floor_mono → 𝔁,cast_prod → 𝔂,cast_sum → 𝔄
open Real renaming log → 𝒜,exp → 𝒞,sqrt → 𝒢,lt_log_iff_exp_lt → 𝒥,exp_pos → 𝒦,log_pos → 𝒯,log_nonneg → 𝒱,sqrt_nonneg → 𝒲,sq_sqrt → 𝒵,exp_add → 𝒷,log_le_sub_one_of_pos → 𝒸,norm_of_nonneg → 𝒽,log_mul → 𝒾,tendsto_log_atTop → 𝒿,exp_le_exp → 𝓀,exp_log → 𝓇,sqrt_pos → 𝓉,log_le_log → 𝓍,le_sqrt → 𝓎,isLittleO_log_id_atTop → 𝓏,log_pow → 𝓓,log_le_iff_le_exp → 𝓔,log_exp → 𝓛,one_le_exp → 𝓩,one_le_exp_iff → 𝓰,add_one_le_exp → 𝓱,sqrt_eq_rpow → 𝓷,norm_eq_abs → 𝓹,exp_ne_zero → 𝓺,sqrt_mul → 𝓿,exp_zero → 𝔀,tendsto_sqrt_atTop → 𝔪,sqrt_sq → 𝔫,sqrt_le_sqrt → 𝔬,nat_sqrt_le_real_sqrt → 𝔭,mul_self_sqrt → 𝔮,log_sqrt → 𝔯,log_le_rpow_div → 𝔰,isLittleO_pow_log_id_atTop → 𝔱,exp_sum → 𝔲,exp_neg → 𝔳,exp_nat_mul → 𝔴,exp_mul → 𝔵,exp_lt_exp → 𝔶,exp_half → 𝔷
open Set renaming Pairwise → 𝔃,InjOn → 𝔇
open ZMod renaming cast → 𝓘,intCast_eq_intCast_iff → 𝓫,castHom_apply → 𝓳,intCast_cast → 𝓶,card → 𝔅,castHom_surjective → 𝔩

/-!
# The lower bound for the mass of disjoint residue classes

The prime-block construction and its estimates are adapted from Pawan Sasanka
Ammanamanchi's formalization of the de la Bretèche–Ford–Vandehey lower bound,
in the Apache-2.0 project https://github.com/Shashi456/erdos-formalizations.
The Erdős 202 and 1190 source files are distributed at
https://github.com/plby/lean-proofs/tree/main/src/v4.29.1/ErdosProblems.
The port selects the lower-bound argument, replaces its upper-bound input
by the elementary packing estimate from the checked Erdős 1190 lt_one proof
by LordMike, and identifies the two formulations of the supremum.
-/
-- Shortened version: drops the residue-class, `f`/`PossibleCard` and 1190 supremum alias
-- layers (so the two supremum formulations no longer need identifying), states `Admissible`
-- with the statement's residue condition, merges the lower-bound wrapper chain into
-- `lowerPath_main`, and proves the 202-to-1190 lift directly against `eps`.

namespace Erdos202

open Filter
open Asymptotics
open scoped BigOperators

/- ## §1 Admissibility -/

/-- A finite set of moduli `Q ⊆ {1,...,N}` is admissible for Erdős 202: every
modulus is in `[1, N]`, and there exist residue choices making the
corresponding residue classes pairwise disjoint. -/
def Admissible (N : ℕ) (Q : Finset ℕ) : Prop :=
  (∀ q ∈ Q, 1 ≤ q ∧ q ≤ N) ∧ ∃ a : ℕ → ℤ, ∀ n ∈ Q, ∀ n' ∈ Q, n ≠ n' →
    ¬ ∃ x : ℤ, x ≡ a n [ZMOD n] ∧ x ≡ a n' [ZMOD n']


/- ## §2 The BFV scale -/

/-- `Z(N) = sqrt(log N · log log N)`. The "L-scale" exponent. -/
noncomputable def Zscale (N : ℕ) : ℝ :=
  𝒢         (𝒜        (N : ℝ) * 𝒜        (𝒜        (N : ℝ)))

/-- `L(α, N) = exp(α · Z(N))`. -/
noncomputable def Lscale (α : ℝ) (N : ℕ) : ℝ :=
  𝒞        (α * Zscale N)

/-- `M(N) = sqrt(log N / log log N)`. The "shape" parameter; satisfies
`M(N) · log log N = Z(N)` and `K ≤ 3 M(N)` is the BFV pruning bound on the
number of distinct prime factors. -/
noncomputable def Mscale (N : ℕ) : ℝ :=
  𝒢         (𝒜        (N : ℝ) / 𝒜        (𝒜        (N : ℝ)))

lemma Zscale_nonneg (N : ℕ) : 0 ≤ Zscale N :=
  𝒲                _

lemma Zscale_pos_of_exp_one_lt_nat {N : ℕ} (hN : 𝒞        1 < (N : ℝ)) :
    0 < Zscale N := by
  have hNpos : 0 < (N : ℝ) := (𝒦            1).trans hN
  have hlog_gt_one : 1 < 𝒜        (N : ℝ) :=
    (𝒥                      hNpos).2 hN
  have hlog_pos : 0 < 𝒜        (N : ℝ) := zero_lt_one.trans hlog_gt_one
  have hloglog_pos : 0 < 𝒜        (𝒜        (N : ℝ)) :=
    𝒯            hlog_gt_one
  rw [Zscale, 𝓉            ]
  exact mul_pos hlog_pos hloglog_pos

lemma Zscale_eq_sqrt_log_mul_sqrt_loglog {N : ℕ} (hN : 𝒞        1 < (N : ℝ)) :
    Zscale N =
      𝒢         (𝒜        (N : ℝ)) * 𝒢         (𝒜        (𝒜        (N : ℝ))) := by
  have hNpos : 0 < (N : ℝ) := (𝒦            1).trans hN
  have hlog_gt_one : 1 < 𝒜        (N : ℝ) :=
    (𝒥                      hNpos).2 hN
  have hlog_nonneg : 0 ≤ 𝒜        (N : ℝ) := (zero_lt_one.trans hlog_gt_one).le
  rw [Zscale, 𝓿             hlog_nonneg]

lemma eventually_Zscale_pos : ∀ᶠ N : ℕ in atTop, 0 < Zscale N := by
  filter_upwards [𝒩                          (𝓅        (𝒞        1))] with N hN
  apply Zscale_pos_of_exp_one_lt_nat
  exact lt_of_le_of_lt (𝒳           _) (by exact_mod_cast hN)

lemma Mscale_nonneg (N : ℕ) : 0 ≤ Mscale N :=
  𝒲                _

lemma Mscale_pos_of_exp_one_lt_nat {N : ℕ} (hN : 𝒞        1 < (N : ℝ)) :
    0 < Mscale N := by
  have hNpos : 0 < (N : ℝ) := (𝒦            1).trans hN
  have hlog_gt_one : 1 < 𝒜        (N : ℝ) :=
    (𝒥                      hNpos).2 hN
  have hlog_pos : 0 < 𝒜        (N : ℝ) := zero_lt_one.trans hlog_gt_one
  have hloglog_pos : 0 < 𝒜        (𝒜        (N : ℝ)) :=
    𝒯            hlog_gt_one
  rw [Mscale, 𝓉            ]
  exact div_pos hlog_pos hloglog_pos

lemma Mscale_mul_loglog_eq_Zscale {N : ℕ} (hN : 𝒞        1 < (N : ℝ)) :
    Mscale N * 𝒜        (𝒜        (N : ℝ)) = Zscale N := by
  have hNpos : 0 < (N : ℝ) := (𝒦            1).trans hN
  have hlog_gt_one : 1 < 𝒜        (N : ℝ) :=
    (𝒥                      hNpos).2 hN
  have hlog_nonneg : 0 ≤ 𝒜        (N : ℝ) := (zero_lt_one.trans hlog_gt_one).le
  have hloglog_pos : 0 < 𝒜        (𝒜        (N : ℝ)) :=
    𝒯            hlog_gt_one
  have hloglog_nonneg : 0 ≤ 𝒜        (𝒜        (N : ℝ)) := hloglog_pos.le
  have hleft_nonneg : 0 ≤ Mscale N * 𝒜        (𝒜        (N : ℝ)) :=
    mul_nonneg (Mscale_nonneg N) hloglog_nonneg
  have hsq :
      (Mscale N * 𝒜        (𝒜        (N : ℝ))) ^ 2 = (Zscale N) ^ 2 := by
    rw [Mscale, Zscale, mul_pow, 𝒵           , 𝒵           ]
    · field_simp [hloglog_pos.ne']
    · exact mul_nonneg hlog_nonneg hloglog_nonneg
    · exact div_nonneg hlog_nonneg hloglog_nonneg
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq) with h | h
  · exact h
  · have hright_nonneg : 0 ≤ Zscale N := Zscale_nonneg N
    nlinarith

lemma Mscale_mul_Zscale_eq_log {N : ℕ} (hN : 𝒞        1 < (N : ℝ)) :
    Mscale N * Zscale N = 𝒜        (N : ℝ) := by
  have hNpos : 0 < (N : ℝ) := (𝒦            1).trans hN
  have hlog_gt_one : 1 < 𝒜        (N : ℝ) :=
    (𝒥                      hNpos).2 hN
  have hlog_nonneg : 0 ≤ 𝒜        (N : ℝ) := (zero_lt_one.trans hlog_gt_one).le
  have hloglog_pos : 0 < 𝒜        (𝒜        (N : ℝ)) :=
    𝒯            hlog_gt_one
  have hloglog_nonneg : 0 ≤ 𝒜        (𝒜        (N : ℝ)) := hloglog_pos.le
  have hMll := Mscale_mul_loglog_eq_Zscale hN
  have hMsq : Mscale N ^ 2 =
      𝒜        (N : ℝ) / 𝒜        (𝒜        (N : ℝ)) := by
    rw [Mscale, 𝒵           ]
    exact div_nonneg hlog_nonneg hloglog_nonneg
  calc
    Mscale N * Zscale N
        = Mscale N * (Mscale N * 𝒜        (𝒜        (N : ℝ))) := by rw [hMll]
    _ = Mscale N ^ 2 * 𝒜        (𝒜        (N : ℝ)) := by ring
    _ = 𝒜        (N : ℝ) := by
          rw [hMsq]
          field_simp [hloglog_pos.ne']

lemma tendsto_loglog_div_log_nat_atTop :
    Tendsto (fun N : ℕ => 𝒜        (𝒜        (N : ℝ)) / 𝒜        (N : ℝ))
      atTop (nhds 0) := by
  have hreal :
      Tendsto (fun x : ℝ => 𝒜        (𝒜        x) / 𝒜        x) atTop (nhds 0) := by
    have hsmall : (fun x : ℝ => 𝒜        (𝒜        x)) =o[atTop]
        fun x : ℝ => 𝒜        x :=
      𝓏.comp_tendsto                           𝒿                     
    exact hsmall.tendsto_div_nhds_zero
  exact hreal.comp tendsto_natCast_atTop_atTop

lemma tendsto_loglog_nat_atTop :
    Tendsto (fun N : ℕ => 𝒜        (𝒜        (N : ℝ))) atTop atTop := by
  exact (𝒿.comp                      𝒿                     ).comp
    tendsto_natCast_atTop_atTop

lemma tendsto_sqrt_loglog_nat_atTop :
    Tendsto (fun N : ℕ => 𝒢         (𝒜        (𝒜        (N : ℝ)))) atTop atTop := by
  exact 𝔪.comp                       tendsto_loglog_nat_atTop

lemma eventually_sqrt_loglog_ge (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, A ≤ 𝒢         (𝒜        (𝒜        (N : ℝ))) :=
  tendsto_sqrt_loglog_nat_atTop.eventually_ge_atTop A

lemma eventually_Mscale_ge (A : ℝ) (hA : 0 < A) :
    ∀ᶠ N : ℕ in atTop, A ≤ Mscale N := by
  have hA2 : 0 < A ^ 2 := sq_pos_of_pos hA
  have htarget_pos : (0 : ℝ) < 1 / A ^ 2 := by positivity
  have hratio_small : ∀ᶠ N : ℕ in atTop,
      𝒜        (𝒜        (N : ℝ)) / 𝒜        (N : ℝ) < 1 / A ^ 2 :=
    tendsto_loglog_div_log_nat_atTop.eventually_lt_const htarget_pos
  filter_upwards [hratio_small, 𝒩                          (𝓅        (𝒞        1))]
    with N hsmall hNlarge_nat
  have hNlarge : 𝒞        1 < (N : ℝ) :=
    lt_of_le_of_lt (𝒳           _) (by exact_mod_cast hNlarge_nat)
  have hNpos : 0 < (N : ℝ) := (𝒦            1).trans hNlarge
  have hlog_gt_one : 1 < 𝒜        (N : ℝ) :=
    (𝒥                      hNpos).2 hNlarge
  have hlog_pos : 0 < 𝒜        (N : ℝ) := zero_lt_one.trans hlog_gt_one
  have hloglog_pos : 0 < 𝒜        (𝒜        (N : ℝ)) :=
    𝒯            hlog_gt_one
  have hloglog_lt :
      𝒜        (𝒜        (N : ℝ)) < (1 / A ^ 2) * 𝒜        (N : ℝ) :=
    (div_lt_iff₀ hlog_pos).1 hsmall
  have hmulA :
      A ^ 2 * 𝒜        (𝒜        (N : ℝ)) < 𝒜        (N : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hloglog_lt hA2
    field_simp [hA2.ne'] at hmul
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
  have hquot_ge :
      A ^ 2 ≤ 𝒜        (N : ℝ) / 𝒜        (𝒜        (N : ℝ)) :=
    (le_div_iff₀ hloglog_pos).2 hmulA.le
  rw [Mscale]
  exact (𝓎            hA.le (div_nonneg hlog_pos.le hloglog_pos.le)).2 hquot_ge

lemma Lscale_pos (α : ℝ) (N : ℕ) : 0 < Lscale α N :=
  𝒦            _

lemma Lscale_nonneg (α : ℝ) (N : ℕ) : 0 ≤ Lscale α N :=
  (Lscale_pos α N).le

lemma Lscale_add (α β : ℝ) (N : ℕ) :
    Lscale (α + β) N = Lscale α N * Lscale β N := by
  simp [Lscale, add_mul, 𝒷           ]

lemma Lscale_neg_mul (α : ℝ) (N : ℕ) :
    Lscale (-α) N * Lscale α N = 1 := by
  rw [← Lscale_add]
  simp [Lscale]

/- ## §3 The sharp asymptotic -/

/- ## §4 The non-coprime gcd criterion (foundational lemma) -/

end Erdos202
namespace Erdos202

open Filter Finset

/- ## Dyadic prime intervals -/

/-- The primes in the dyadic interval `(y, 2y]`, represented with natural
floor endpoints.  This is the finite set used by the BFV construction. -/
noncomputable def dyadicPrimeInterval (y : ℝ) : Finset ℕ :=
  (𝒴          (𝒬         y) (𝒬         (2 * y))).filter 𝒰        

lemma mem_dyadicPrimeInterval {y : ℝ} {p : ℕ} :
    p ∈ dyadicPrimeInterval y ↔
      𝒬         y < p ∧ p ≤ 𝒬         (2 * y) ∧ 𝒰         p := by
  simp [dyadicPrimeInterval, and_assoc]

end Erdos202
namespace Erdos202

open Filter Finset

/-- Central-binomial upper bound with the actual number of primes in `(n, 2n]`
kept as a factor.  This is the quantitative version of the Bertrand proof:
Mathlib's `centralBinom_le_of_no_bertrand_prime` is the special case where
that interval has cardinality zero. -/
theorem centralBinom_le_mul_pow_dyadicPrimeInterval_card (n : ℕ)
    (hn : 2 < n) :
    n.centralBinom ≤
      (2 * n) ^ 𝒻        (2 * n) * 4 ^ (2 * n / 3) *
        (2 * n) ^ ((𝒴          n (2 * n)).filter 𝒰        ).card := by
  classical
  have n_pos : 0 < n := (𝓨           _).trans_lt hn
  have n2_pos : 1 ≤ 2 * n := mul_pos (by norm_num : 0 < 2) n_pos
  let S : Finset ℕ := (𝒹            (2 * n + 1)).filter 𝒰        
  let f : ℕ → ℕ := fun p => p ^ n.centralBinom.factorization p
  let A : Finset ℕ := S.filter (fun p => p ≤ 𝒻        (2 * n))
  let B : Finset ℕ := S.filter (fun p => ¬ p ≤ 𝒻        (2 * n))
  let B₁ : Finset ℕ := B.filter (fun p => p ≤ 2 * n / 3)
  let B₂ : Finset ℕ := B.filter (fun p => ¬ p ≤ 2 * n / 3)
  let C : Finset ℕ := B₂.filter (fun p => p ≤ n)
  let D : Finset ℕ := B₂.filter (fun p => ¬ p ≤ n)
  have hfilter :
      (∏ p ∈ S, f p) =
        ∏ p ∈ 𝒹            (2 * n + 1), f p := by
    refine 𝔟                        fun p _hp h => ?_
    contrapose! h
    dsimp [f]
    rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom h, pow_zero]
  have hfull : n.centralBinom = ∏ p ∈ S, f p := by
    calc
      n.centralBinom = ∏ p ∈ 𝒹            (2 * n + 1), f p := by
        simpa [f] using (Nat.prod_pow_factorization_centralBinom n).symm
      _ = ∏ p ∈ S, f p := hfilter.symm
  have hsplitA :
      (∏ p ∈ S, f p) = (∏ p ∈ A, f p) * (∏ p ∈ B, f p) := by
    simpa [A, B] using
      (𝓁                                      S
        (fun p => p ≤ 𝒻        (2 * n)) f).symm
  have hsplitB :
      (∏ p ∈ B, f p) = (∏ p ∈ B₁, f p) * (∏ p ∈ B₂, f p) := by
    simpa [B₁, B₂] using
      (𝓁                                      B
        (fun p => p ≤ 2 * n / 3) f).symm
  have hsplitC :
      (∏ p ∈ B₂, f p) = (∏ p ∈ C, f p) * (∏ p ∈ D, f p) := by
    simpa [C, D] using
      (𝓁                                      B₂
        (fun p => p ≤ n) f).symm
  have hsmall : (∏ p ∈ A, f p) ≤ (2 * n) ^ 𝒻        (2 * n) := by
    refine (𝓖                    fun p hp => (?_ : f p ≤ 2 * n)).trans ?_
    · exact 𝓦                               (mul_pos (by norm_num : 0 < 2) n_pos)
    have hcard : (𝔨          1 (𝒻        (2 * n))).card = 𝒻        (2 * n) := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
    rw [𝓙                ]
    refine pow_right_mono₀ n2_pos ((𝓃                   fun p hp => ?_).trans hcard.le)
    obtain ⟨hpS, hple⟩ := 𝒪.1                 hp
    obtain ⟨_hrange, hpprime⟩ := 𝒪.1                 hpS
    exact 𝔢.mpr              ⟨hpprime.one_lt.le, hple⟩
  have hmid : (∏ p ∈ B₁, f p) ≤ 4 ^ (2 * n / 3) := by
    refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
    have htoP : (∏ p ∈ B₁, f p) ≤ ∏ p ∈ B₁, p := by
      refine 𝓖                    fun p hp => ?_
      obtain ⟨hpB, _hple_mid⟩ := 𝒪.1                 hp
      obtain ⟨hpS, hp_not_small⟩ := 𝒪.1                 hpB
      obtain ⟨_hrange, hpprime⟩ := 𝒪.1                 hpS
      dsimp [f]
      refine (pow_right_mono₀ hpprime.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one
        (Nat.sqrt_lt'.mp (𝓧                hp_not_small))
    refine htoP.trans ?_
    unfold primorial
    refine 𝔞                                        ?_ ?_
    · intro p hp
      obtain ⟨hpB, hple_mid⟩ := 𝒪.1                 hp
      obtain ⟨hpS, _hp_not_small⟩ := 𝒪.1                 hpB
      obtain ⟨_hrange, hpprime⟩ := 𝒪.1                 hpS
      exact 𝒪.2                
        ⟨𝓐.2                (𝓽.2               hple_mid), hpprime⟩
    · intro p hpT _hpnot
      exact (𝒪.1                 hpT).2.one_lt.le
  have hgap : (∏ p ∈ C, f p) = 1 := by
    refine 𝔡                  fun p hp => ?_
    obtain ⟨hpB₂, hple_n⟩ := 𝒪.1                 hp
    obtain ⟨_hpB, hp_not_mid⟩ := 𝒪.1                 hpB₂
    have htwo_lt_three :
        2 * n < 3 * p := by
      have hlt : 2 * n / 3 < p := 𝓧                hp_not_mid
      have h := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 3)).1 hlt
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
    have hfac0 :
        n.centralBinom.factorization p = 0 :=
      Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hple_n htwo_lt_three
    simp [f, hfac0]
  have hDsub : D ⊆ (𝒴          n (2 * n)).filter 𝒰         := by
    intro p hp
    obtain ⟨hpB₂, hp_not_le_n⟩ := 𝒪.1                 hp
    obtain ⟨hpB, _hp_not_mid⟩ := 𝒪.1                 hpB₂
    obtain ⟨hpS, _hp_not_small⟩ := 𝒪.1                 hpB
    obtain ⟨hrange, hpprime⟩ := 𝒪.1                 hpS
    have hle_two : p ≤ 2 * n := by
      exact 𝓽.1               (𝓐.1                hrange)
    have hn_lt : n < p := 𝓧                hp_not_le_n
    exact 𝒪.2                 ⟨𝓻.2              ⟨hn_lt, hle_two⟩, hpprime⟩
  have hinterval :
      (∏ p ∈ D, f p) ≤
        (2 * n) ^ ((𝒴          n (2 * n)).filter 𝒰        ).card := by
    refine (𝓖                    fun p _hp => (?_ : f p ≤ 2 * n)).trans ?_
    · exact 𝓦                               (mul_pos (by norm_num : 0 < 2) n_pos)
    rw [𝓙                ]
    exact pow_right_mono₀ n2_pos (𝓃                   hDsub)
  calc
    n.centralBinom = ∏ p ∈ S, f p := hfull
    _ = (∏ p ∈ A, f p) *
          ((∏ p ∈ B₁, f p) * ((∏ p ∈ C, f p) * (∏ p ∈ D, f p))) := by
            rw [hsplitA, hsplitB, hsplitC]
    _ = (∏ p ∈ A, f p) * ((∏ p ∈ B₁, f p) * (∏ p ∈ D, f p)) := by
            rw [hgap]
            simp
    _ ≤ (2 * n) ^ 𝒻        (2 * n) *
          (4 ^ (2 * n / 3) *
            (2 * n) ^ ((𝒴          n (2 * n)).filter 𝒰        ).card) := by
            gcongr
    _ = (2 * n) ^ 𝒻        (2 * n) * 4 ^ (2 * n / 3) *
          (2 * n) ^ ((𝒴          n (2 * n)).filter 𝒰        ).card := by
            ac_rfl

lemma dyadicPrimeInterval_nat_card_mul_log_lower_of_estimates
    (n : ℕ) (hn4 : 4 ≤ n)
    (hlogn : 𝒜        (n : ℝ) ≤ (𝒜        4 / 24) * (n : ℝ))
    (hsqrtlog :
      𝒢         (2 * (n : ℝ)) * 𝒜        (2 * (n : ℝ)) ≤
        (𝒜        4 / 24) * (n : ℝ)) :
    (𝒜        4 / 4) * (n : ℝ) ≤
      (((𝒴          n (2 * n)).filter 𝒰        ).card : ℝ) *
        𝒜        (2 * (n : ℝ)) := by
  classical
  let K : ℕ := ((𝒴          n (2 * n)).filter 𝒰        ).card
  have hn2 : 2 < n := by omega
  have hn_pos_nat : 0 < n := lt_of_lt_of_le (by norm_num : 0 < 4) hn4
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have h2n_pos_real : 0 < (2 * (n : ℝ)) := by positivity
  have h2n_cast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by norm_num
  have hn_ge_four_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hlog2n_nonneg : 0 ≤ 𝒜        (2 * (n : ℝ)) :=
    𝒱               (by nlinarith)
  have hlog4_pos : 0 < 𝒜        4 := 𝒯            (by norm_num)
  have hcentral :=
    centralBinom_le_mul_pow_dyadicPrimeInterval_card n hn2
  have hfour : 4 ^ n < n * n.centralBinom :=
    Nat.four_pow_lt_mul_centralBinom n hn4
  have hlt_nat :
      4 ^ n <
        n * ((2 * n) ^ 𝒻        (2 * n) * 4 ^ (2 * n / 3) *
          (2 * n) ^ K) := by
    exact hfour.trans_le (Nat.mul_le_mul_left n hcentral)
  have hlt_real :
      (4 : ℝ) ^ n <
        (n : ℝ) *
          (((2 * (n : ℝ)) ^ 𝒻        (2 * n)) *
            ((4 : ℝ) ^ (2 * n / 3)) *
            ((2 * (n : ℝ)) ^ K)) := by
    exact_mod_cast hlt_nat
  have hlog_le := 𝓍               (by positivity : (0 : ℝ) < (4 : ℝ) ^ n) hlt_real.le
  have hlog_expand :
      𝒜       
        ((n : ℝ) *
          (((2 * (n : ℝ)) ^ 𝒻        (2 * n)) *
            ((4 : ℝ) ^ (2 * n / 3)) *
            ((2 * (n : ℝ)) ^ K)))
        =
        𝒜        (n : ℝ) +
          (𝒻        (2 * n) : ℝ) * 𝒜        (2 * (n : ℝ)) +
          ((2 * n / 3 : ℕ) : ℝ) * 𝒜        4 +
          (K : ℝ) * 𝒜        (2 * (n : ℝ)) := by
    rw [𝒾            hn_pos.ne']
    · rw [𝒾           ]
      · rw [𝒾           ]
        · rw [𝓓           , 𝓓           , 𝓓           ]
          ring
        · exact pow_ne_zero _ h2n_pos_real.ne'
        · exact pow_ne_zero _ (by norm_num : (4 : ℝ) ≠ 0)
      · exact mul_ne_zero (pow_ne_zero _ h2n_pos_real.ne')
          (pow_ne_zero _ (by norm_num : (4 : ℝ) ≠ 0))
      · exact pow_ne_zero _ h2n_pos_real.ne'
    · exact mul_ne_zero
        (mul_ne_zero (pow_ne_zero _ h2n_pos_real.ne')
          (pow_ne_zero _ (by norm_num : (4 : ℝ) ≠ 0)))
        (pow_ne_zero _ h2n_pos_real.ne')
  have hlog_main :
      (n : ℝ) * 𝒜        4 ≤
        𝒜        (n : ℝ) +
          (𝒻        (2 * n) : ℝ) * 𝒜        (2 * (n : ℝ)) +
          ((2 * n / 3 : ℕ) : ℝ) * 𝒜        4 +
          (K : ℝ) * 𝒜        (2 * (n : ℝ)) := by
    have hleft : 𝒜        ((4 : ℝ) ^ n) = (n : ℝ) * 𝒜        4 := by
      rw [𝓓           ]
    linarith
  have hsqrt_cast :
      (𝒻        (2 * n) : ℝ) ≤ 𝒢         (2 * (n : ℝ)) := by
    rw [← h2n_cast]
    exact_mod_cast 𝔭                         
  have hsqrt_term :
      (𝒻        (2 * n) : ℝ) * 𝒜        (2 * (n : ℝ)) ≤
        𝒢         (2 * (n : ℝ)) * 𝒜        (2 * (n : ℝ)) := by
    exact mul_le_mul_of_nonneg_right hsqrt_cast hlog2n_nonneg
  have hdiv_term :
      ((2 * n / 3 : ℕ) : ℝ) * 𝒜        4 ≤
        ((2 : ℝ) * (n : ℝ) / 3) * 𝒜        4 := by
    have hdiv : ((2 * n / 3 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) / 3 :=
      Nat.cast_div_le.trans_eq (by norm_num)
    rw [h2n_cast] at hdiv
    exact mul_le_mul_of_nonneg_right hdiv hlog4_pos.le
  have hmain' :
      (n : ℝ) * 𝒜        4 ≤
        𝒜        (n : ℝ) +
          𝒢         (2 * (n : ℝ)) * 𝒜        (2 * (n : ℝ)) +
          ((2 : ℝ) * (n : ℝ) / 3) * 𝒜        4 +
          (K : ℝ) * 𝒜        (2 * (n : ℝ)) := by
    linarith
  have hsmall_sum :
      𝒜        (n : ℝ) +
        𝒢         (2 * (n : ℝ)) * 𝒜        (2 * (n : ℝ)) ≤
        (𝒜        4 / 12) * (n : ℝ) := by
    linarith
  have hresult :
      (𝒜        4 / 4) * (n : ℝ) ≤
        (K : ℝ) * 𝒜        (2 * (n : ℝ)) := by
    nlinarith
  simpa [K] using hresult

lemma eventually_log_nat_le_const_mul_self (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      𝒜        (n : ℝ) ≤ δ * (n : ℝ) := by
  have hsmall :
      (fun n : ℕ => 𝒜        (n : ℝ)) =o[atTop]
        fun n : ℕ => (n : ℝ) :=
    𝓏.comp_tendsto                           tendsto_natCast_atTop_atTop
  filter_upwards [Asymptotics.isLittleO_iff.mp hsmall hδ] with n hn
  have hright_norm : ‖(n : ℝ)‖ = (n : ℝ) := by
    exact 𝒽                   (𝓾               n)
  have hlog_le_norm :
      𝒜        (n : ℝ) ≤ ‖𝒜        (n : ℝ)‖ := by
    simpa [𝓹               ] using le_abs_self (𝒜        (n : ℝ))
  calc
    𝒜        (n : ℝ) ≤ ‖𝒜        (n : ℝ)‖ := hlog_le_norm
    _ ≤ δ * ‖(n : ℝ)‖ := hn
    _ = δ * (n : ℝ) := by rw [hright_norm]

lemma eventually_sqrt_two_mul_log_two_mul_le_const_mul_self
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      𝒢         (2 * (n : ℝ)) * 𝒜        (2 * (n : ℝ)) ≤
        δ * (n : ℝ) := by
  have hδ2 : 0 < δ / 2 := by positivity
  have htwo_atTop :
      Tendsto (fun n : ℕ => (2 : ℝ) * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      tendsto_natCast_atTop_atTop
  have hsmall :
      (fun n : ℕ => 𝒜        (2 * (n : ℝ))) =o[atTop]
        fun n : ℕ => 𝒢         (2 * (n : ℝ)) := by
    have h :=
      (isLittleO_log_rpow_atTop
        (show (0 : ℝ) < (1 / 2 : ℝ) by norm_num)).comp_tendsto
          htwo_atTop
    simpa [𝔍                ,𝓷                , mul_comm, mul_left_comm, mul_assoc] using h
  filter_upwards [Asymptotics.isLittleO_iff.mp hsmall hδ2] with n hn
  set x : ℝ := 2 * (n : ℝ)
  have hx_nonneg : 0 ≤ x := by positivity
  have hsqrt_nonneg : 0 ≤ 𝒢         x := 𝒲                x
  have hsqrt_norm : ‖𝒢         x‖ = 𝒢         x :=
    𝒽                   hsqrt_nonneg
  have hlog_le : 𝒜        x ≤ (δ / 2) * 𝒢         x := by
    have hlog_le_norm : 𝒜        x ≤ ‖𝒜        x‖ := by
      simpa [𝓹               ] using le_abs_self (𝒜        x)
    calc
      𝒜        x ≤ ‖𝒜        x‖ := hlog_le_norm
      _ ≤ (δ / 2) * ‖𝒢         x‖ := by simpa [x] using hn
      _ = (δ / 2) * 𝒢         x := by rw [hsqrt_norm]
  calc
    𝒢         (2 * (n : ℝ)) * 𝒜        (2 * (n : ℝ))
        = 𝒢         x * 𝒜        x := by simp [x]
    _ ≤ 𝒢         x * ((δ / 2) * 𝒢         x) :=
          mul_le_mul_of_nonneg_left hlog_le hsqrt_nonneg
    _ = (δ / 2) * (𝒢         x) ^ 2 := by ring
    _ = (δ / 2) * x := by rw [𝒵            hx_nonneg]
    _ = δ * (n : ℝ) := by simp [x]; ring

theorem dyadicPrimeInterval_nat_card_lower_bound_eventually :
    ∀ᶠ n : ℕ in atTop,
      𝒬         (((𝒜        4 / 4) * (n : ℝ)) /
          𝒜        (2 * (n : ℝ))) ≤
        ((𝒴          n (2 * n)).filter 𝒰        ).card := by
  filter_upwards [
      𝓪                          4,
      eventually_log_nat_le_const_mul_self (𝒜        4 / 24)
        (by positivity),
      eventually_sqrt_two_mul_log_two_mul_le_const_mul_self
        (𝒜        4 / 24) (by positivity)] with n hn4 hlogn hsqrtlog
  have hmul :=
    dyadicPrimeInterval_nat_card_mul_log_lower_of_estimates n hn4 hlogn hsqrtlog
  have hlog_pos : 0 < 𝒜        (2 * (n : ℝ)) := by
    have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    exact 𝒯            (by nlinarith)
  have hdiv :
      ((𝒜        4 / 4) * (n : ℝ)) /
          𝒜        (2 * (n : ℝ)) ≤
        (((𝒴          n (2 * n)).filter 𝒰        ).card : ℝ) := by
    exact (div_le_iff₀ hlog_pos).2 hmul
  exact Nat.floor_le_of_le hdiv

/-- A fixed Chebyshev constant supplied by the elementary central-binomial
argument above.  The value is intentionally conservative; the BFV lower
construction only needs some positive absolute constant. -/
noncomputable def dyadicPrimeIntervalConstant : ℝ :=
  𝒜        4 / 16

lemma dyadicPrimeIntervalConstant_pos : 0 < dyadicPrimeIntervalConstant := by
  unfold dyadicPrimeIntervalConstant
  positivity

/-- Chebyshev-strength lower bound for the number of primes in a dyadic
interval.  This is weaker than the PNT-strength `(1 - ε)` estimate, but it is
enough for the BFV lower construction because a fixed constant per block is
only an `L(o(1), N)` loss. -/
theorem dyadicPrimeInterval_card_lower_bound :
    ∀ᶠ y : ℝ in atTop,
      𝒬         (dyadicPrimeIntervalConstant * y / 𝒜        y) ≤
        (dyadicPrimeInterval y).card := by
  rcases eventually_atTop.1 dyadicPrimeInterval_nat_card_lower_bound_eventually with
    ⟨N0, hN0⟩
  filter_upwards [𝓪                          (max 8 (N0 + 1 : ℕ) : ℝ)] with y hy
  classical
  let n : ℕ := 𝒬         y
  have hy_ge8 : (8 : ℝ) ≤ y := (le_max_left _ _).trans hy
  have hy_ge2 : (2 : ℝ) ≤ y := by linarith
  have hy_pos : 0 < y := by linarith
  have hy_nonneg : 0 ≤ y := hy_pos.le
  have hn_floor_le : (n : ℝ) ≤ y := by
    simpa [n] using 𝓈            hy_nonneg
  have hn_large : N0 ≤ n := by
    have hN0y : ((N0 + 1 : ℕ) : ℝ) ≤ y := by
      exact (le_max_right (8 : ℝ) (N0 + 1 : ℕ)).trans hy
    have hN0_le_floor : (N0 + 1 : ℕ) ≤ n := by
      exact 𝓠            hN0y
    exact (Nat.le_succ N0).trans hN0_le_floor
  have hn_ge4_nat : 4 ≤ n := by
    have h4y : (4 : ℝ) ≤ y := by linarith
    exact 𝓠            h4y
  have hn_pos_nat : 0 < n := lt_of_lt_of_le (by norm_num : 0 < 4) hn_ge4_nat
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hnat_bound :
      𝒬         (((𝒜        4 / 4) * (n : ℝ)) /
          𝒜        (2 * (n : ℝ))) ≤
        ((𝒴          n (2 * n)).filter 𝒰        ).card :=
    hN0 n hn_large
  have hn_lower : y / 2 ≤ (n : ℝ) := by
    have hfloor_gt : y < (n : ℝ) + 1 := by
      simpa [n] using 𝓂                    y
    linarith
  have hlog_y_pos : 0 < 𝒜        y := 𝒯            (by linarith)
  have hlog2n_pos : 0 < 𝒜        (2 * (n : ℝ)) := by
    exact 𝒯            (by nlinarith)
  have hlog2n_le : 𝒜        (2 * (n : ℝ)) ≤ 2 * 𝒜        y := by
    have h2n_pos : 0 < 2 * (n : ℝ) := by positivity
    have h2n_le_y_sq : 2 * (n : ℝ) ≤ y ^ 2 := by
      have h2n_le_2y : 2 * (n : ℝ) ≤ 2 * y := by nlinarith
      have h2y_le_y_sq : 2 * y ≤ y ^ 2 := by
        nlinarith [mul_self_nonneg (y - 1)]
      exact h2n_le_2y.trans h2y_le_y_sq
    calc
      𝒜        (2 * (n : ℝ)) ≤ 𝒜        (y ^ 2) :=
        𝓍               h2n_pos h2n_le_y_sq
      _ = 2 * 𝒜        y := by
        rw [𝓓           ]
        norm_num
  have htarget_le_nat_arg :
      dyadicPrimeIntervalConstant * y / 𝒜        y ≤
        ((𝒜        4 / 4) * (n : ℝ)) /
          𝒜        (2 * (n : ℝ)) := by
    have hnum :
        dyadicPrimeIntervalConstant * y ≤
          ((𝒜        4 / 4) * (n : ℝ)) / 2 := by
      unfold dyadicPrimeIntervalConstant
      nlinarith [𝒯            (by norm_num : (1 : ℝ) < 4), hn_lower]
    have hstep1 :
        dyadicPrimeIntervalConstant * y / 𝒜        y ≤
          (((𝒜        4 / 4) * (n : ℝ)) / 2) / 𝒜        y :=
      div_le_div_of_nonneg_right hnum hlog_y_pos.le
    have hstep2 :
        (((𝒜        4 / 4) * (n : ℝ)) / 2) / 𝒜        y =
          ((𝒜        4 / 4) * (n : ℝ)) / (2 * 𝒜        y) := by
      field_simp [hlog_y_pos.ne']
    have hnum_nonneg : 0 ≤ (𝒜        4 / 4) * (n : ℝ) := by positivity
    have hstep3 :
        ((𝒜        4 / 4) * (n : ℝ)) / (2 * 𝒜        y) ≤
          ((𝒜        4 / 4) * (n : ℝ)) /
            𝒜        (2 * (n : ℝ)) := by
      exact div_le_div_of_nonneg_left hnum_nonneg hlog2n_pos hlog2n_le
    calc
      dyadicPrimeIntervalConstant * y / 𝒜        y
          ≤ (((𝒜        4 / 4) * (n : ℝ)) / 2) / 𝒜        y := hstep1
      _ = ((𝒜        4 / 4) * (n : ℝ)) / (2 * 𝒜        y) := hstep2
      _ ≤ ((𝒜        4 / 4) * (n : ℝ)) /
          𝒜        (2 * (n : ℝ)) := hstep3
  have hfloor_le_nat :
      𝒬         (dyadicPrimeIntervalConstant * y / 𝒜        y) ≤
        ((𝒴          n (2 * n)).filter 𝒰        ).card :=
    (Nat.floor_le_floor htarget_le_nat_arg).trans hnat_bound
  have hsubset :
      ((𝒴          n (2 * n)).filter 𝒰        ) ⊆ dyadicPrimeInterval y := by
    intro p hp
    obtain ⟨hpIoc, hpprime⟩ := 𝒪.1                 hp
    obtain ⟨hnp, hp2n⟩ := 𝓻.1              hpIoc
    have h2floor_le : 2 * n ≤ 𝒬         (2 * y) := by
      have hcast : ((2 * n : ℕ) : ℝ) ≤ 2 * y := by
        norm_num
        nlinarith [hn_floor_le]
      exact 𝓠            hcast
    exact (mem_dyadicPrimeInterval.2
      ⟨by simpa [n] using hnp, hp2n.trans h2floor_le, hpprime⟩)
  exact hfloor_le_nat.trans (𝓃                   hsubset)

end Erdos202
namespace Erdos202

open Filter Finset
open Asymptotics
open scoped BigOperators

/- ## Source-aligned path parameters -/

/-- BFV path depth, approximately `2 * M(N)`. -/
noncomputable def lowerPathR (N : ℕ) : ℕ :=
  𝒬         (2 * Mscale N)

/-- Path block indices `{0, ..., lowerPathR N}`. -/
abbrev lowerPathIndex (N : ℕ) : Type :=
  Fin (lowerPathR N + 1)

/-- Source-aligned logarithmic gap between consecutive prime blocks.

Eventually this is larger than `log 2`, so dyadic intervals are disjoint; it
is also small enough relative to the block logarithms to support the BFV
encoding inequality `|block_{i+1}| <= p_i`. -/
noncomputable def lowerPathLogGap (N : ℕ) : ℝ :=
  (1 / 2 : ℝ) * 𝒜        (𝒜        (N : ℝ)) -
    𝒢         (𝒜        (𝒜        (N : ℝ)))

/-- Product-normalized initial log scale. -/
noncomputable def lowerPathLogBase (N : ℕ) : ℝ :=
  (𝒜        (N : ℝ) - ((lowerPathR N : ℝ) + 1) * 𝒜        2 -
      lowerPathLogGap N * ((lowerPathR N : ℝ) * ((lowerPathR N : ℝ) + 1) / 2)) /
    ((lowerPathR N : ℝ) + 1)

/-- Logarithmic scale of the `i`th source-aligned path block. -/
noncomputable def lowerPathLogScale (N : ℕ) (i : lowerPathIndex N) : ℝ :=
  lowerPathLogBase N + (i.1 : ℝ) * lowerPathLogGap N

/-- Real prime scale of the `i`th source-aligned path block. -/
noncomputable def lowerPathY (N : ℕ) (i : lowerPathIndex N) : ℝ :=
  𝒞        (lowerPathLogScale N i)

lemma lowerPathLogScale_sub (N : ℕ) (i j : lowerPathIndex N) :
    lowerPathLogScale N i - lowerPathLogScale N j =
      ((i.1 : ℝ) - (j.1 : ℝ)) * lowerPathLogGap N := by
  simp [lowerPathLogScale]
  ring

lemma lowerPathIndex_sum_val (N : ℕ) :
    (∑ i : lowerPathIndex N, (i.1 : ℝ)) =
      (lowerPathR N : ℝ) * ((lowerPathR N : ℝ) + 1) / 2 := by
  let r := lowerPathR N
  change (∑ i : Fin (r + 1), (i.1 : ℝ)) = (r : ℝ) * ((r : ℝ) + 1) / 2
  rw [𝔘                          ]
  calc
    (∑ x ∈ 𝒹            (r + 1), if h : x < r + 1 then (x : ℝ) else 0)
        = ∑ x ∈ 𝒹            (r + 1), (x : ℝ) := by
          apply 𝓜                rfl
          intro x hx
          simp [𝓐.mp                hx]
    _ = (r : ℝ) * ((r : ℝ) + 1) / 2 := by
          have hnat : (∑ i ∈ 𝒹            (r + 1), i) * 2 = (r + 1) * r := by
            simpa using 𝔖                           (r + 1)
          have hreal :
              ((∑ i ∈ 𝒹            (r + 1), i : ℕ) : ℝ) * 2 =
                ((r + 1) * r : ℕ) := by
            exact_mod_cast hnat
          rw [← 𝔄           ]
          calc
            ((∑ i ∈ 𝒹            (r + 1), i : ℕ) : ℝ)
                = (((∑ i ∈ 𝒹            (r + 1), i : ℕ) : ℝ) * 2) / 2 := by
                    ring
            _ = (((r + 1) * r : ℕ) : ℝ) / 2 := by rw [hreal]
            _ = (r : ℝ) * ((r : ℝ) + 1) / 2 := by
                    norm_num
                    ring

lemma lowerPathLogScale_sum (N : ℕ) :
    (∑ i : lowerPathIndex N, lowerPathLogScale N i) =
      𝒜        (N : ℝ) - ((lowerPathR N : ℝ) + 1) * 𝒜        2 := by
  have hcard : ((𝓆           : Finset (lowerPathIndex N)).card : ℝ) =
      (lowerPathR N : ℝ) + 1 := by
    simp [lowerPathIndex]
  have hsum := lowerPathIndex_sum_val N
  simp only [lowerPathLogScale, lowerPathLogBase]
  rw [𝓬                     , 𝓴               , nsmul_eq_mul, ← 𝔗             ]
  rw [hsum, hcard]
  have hden : (lowerPathR N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- The source-aligned scales are normalized at the dyadic upper endpoints:
`prod_i (2 * Y_i) = N`. -/
lemma lowerPathY_dyadic_product_eq {N : ℕ} (hNpos : 0 < (N : ℝ)) :
    (∏ i : lowerPathIndex N, (2 : ℝ) * lowerPathY N i) = (N : ℝ) := by
  calc
    (∏ i : lowerPathIndex N, (2 : ℝ) * lowerPathY N i)
        = ∏ i : lowerPathIndex N,
            𝒞        (𝒜        2 + lowerPathLogScale N i) := by
          apply 𝓲                 rfl
          intro i _hi
          rw [lowerPathY, 𝒷           , 𝓇            (by norm_num : (0 : ℝ) < 2)]
    _ = 𝒞        (∑ i : lowerPathIndex N,
            (𝒜        2 + lowerPathLogScale N i)) := by
          rw [← 𝔲           ]
    _ = 𝒞        (𝒜        (N : ℝ)) := by
          congr 1
          rw [𝓬                     , 𝓴               , nsmul_eq_mul,
            lowerPathLogScale_sum]
          have hcard : ((𝓆           : Finset (lowerPathIndex N)).card : ℝ) =
              (lowerPathR N : ℝ) + 1 := by
            simp [lowerPathIndex]
          rw [hcard]
          ring
    _ = (N : ℝ) := 𝓇            hNpos

lemma eventually_lowerPathLogGap_gt_log_two :
    ∀ᶠ N : ℕ in atTop, 𝒜        2 < lowerPathLogGap N := by
  filter_upwards [eventually_sqrt_loglog_ge 4,
      tendsto_loglog_nat_atTop.eventually_ge_atTop 0] with N hsqrt hloglog_nonneg
  set Y := 𝒜        (𝒜        (N : ℝ))
  set s := 𝒢         Y
  have hs_nonneg : 0 ≤ s := 𝒲                Y
  have hY_eq : Y = s ^ 2 := by
    calc
      Y = 𝒢         Y * 𝒢         Y := by
            rw [𝔮                  hloglog_nonneg]
      _ = s ^ 2 := by
            simp [s, sq]
  have hlog_two_le_one : 𝒜        2 ≤ 1 := by
    have h := 𝒸                          (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hmain : 𝒜        2 < (1 / 2 : ℝ) * Y - s := by
    rw [hY_eq]
    nlinarith
  simpa [lowerPathLogGap, Y, s] using hmain

lemma lowerPathY_dyadic_lt_of_lt_index {N : ℕ} {i j : lowerPathIndex N}
    (hgap : 𝒜        2 < lowerPathLogGap N) (hij : i.1 < j.1) :
    2 * lowerPathY N i < lowerPathY N j := by
  have hsucc : i.1 + 1 ≤ j.1 := Nat.succ_le_iff.2 hij
  have hdiff_real : 1 ≤ (j.1 : ℝ) - (i.1 : ℝ) := by
    have hsuccR : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hsucc
    linarith
  have hgap_pos : 0 < lowerPathLogGap N :=
    (𝒯            (by norm_num : (1 : ℝ) < 2)).trans hgap
  have hmain :
      𝒜        2 + lowerPathLogScale N i < lowerPathLogScale N j := by
    have hsub := lowerPathLogScale_sub N j i
    have hmul : 𝒜        2 < ((j.1 : ℝ) - (i.1 : ℝ)) * lowerPathLogGap N := by
      calc
        𝒜        2 < lowerPathLogGap N := hgap
        _ ≤ ((j.1 : ℝ) - (i.1 : ℝ)) * lowerPathLogGap N := by
          nlinarith
    nlinarith
  calc
    2 * lowerPathY N i
        = 𝒞        (𝒜        2 + lowerPathLogScale N i) := by
            rw [lowerPathY, 𝒷           , 𝓇            (by norm_num : (0 : ℝ) < 2)]
    _ < 𝒞        (lowerPathLogScale N j) := 𝔶.2               hmain
    _ = lowerPathY N j := by rw [lowerPathY]

lemma lowerPathLogScale_le_of_index_le {N : ℕ} {i j : lowerPathIndex N}
    (hgap_nonneg : 0 ≤ lowerPathLogGap N) (hij : i.1 ≤ j.1) :
    lowerPathLogScale N i ≤ lowerPathLogScale N j := by
  have hsub := lowerPathLogScale_sub N j i
  have hdiff_nonneg : 0 ≤ ((j.1 : ℝ) - (i.1 : ℝ)) * lowerPathLogGap N := by
    have hidx : 0 ≤ (j.1 : ℝ) - (i.1 : ℝ) := by
      exact sub_nonneg.2 (by exact_mod_cast hij)
    exact mul_nonneg hidx hgap_nonneg
  nlinarith

lemma lowerPathY_le_of_index_le {N : ℕ} {i j : lowerPathIndex N}
    (hgap_nonneg : 0 ≤ lowerPathLogGap N) (hij : i.1 ≤ j.1) :
    lowerPathY N i ≤ lowerPathY N j :=
  𝓀.2               (lowerPathLogScale_le_of_index_le hgap_nonneg hij)

lemma lowerPathY_adjacent_eq_mul_exp_gap {N : ℕ} {i j : lowerPathIndex N}
    (hij : j.1 = i.1 + 1) :
    lowerPathY N j = lowerPathY N i * 𝒞        (lowerPathLogGap N) := by
  have hsub := lowerPathLogScale_sub N j i
  have hscale : lowerPathLogScale N j = lowerPathLogScale N i + lowerPathLogGap N := by
    have hdiff : ((j.1 : ℝ) - (i.1 : ℝ)) = 1 := by
      rw [hij]
      norm_num
    rw [hdiff, one_mul] at hsub
    linarith
  rw [lowerPathY, lowerPathY, hscale, 𝒷           ]

/- ## Startup scale estimates -/

lemma eventually_loglog_cubed_le_log :
    ∀ᶠ N : ℕ in atTop,
      𝒜        (𝒜        (N : ℝ)) ^ 3 ≤ 𝒜        (N : ℝ) := by
  have hsmall_real :
      (fun x : ℝ => 𝒜        x ^ 3) =o[atTop] fun x : ℝ => x :=
    𝔱                              
  have hlog_atTop :
      Tendsto (fun N : ℕ => 𝒜        (N : ℝ)) atTop atTop :=
    𝒿.comp                      tendsto_natCast_atTop_atTop
  have hsmall :
      (fun N : ℕ => 𝒜        (𝒜        (N : ℝ)) ^ 3) =o[atTop]
        fun N : ℕ => 𝒜        (N : ℝ) :=
    hsmall_real.comp_tendsto hlog_atTop
  filter_upwards [isLittleO_iff.mp hsmall zero_lt_one,
      𝒩                          (𝓅        (𝒞        1))] with N hsmallN hNlarge_nat
  have hNlarge : 𝒞        1 < (N : ℝ) :=
    lt_of_le_of_lt (𝒳           _) (by exact_mod_cast hNlarge_nat)
  have hNpos : 0 < (N : ℝ) := (𝒦            1).trans hNlarge
  have hlog_gt_one : 1 < 𝒜        (N : ℝ) :=
    (𝒥                      hNpos).2 hNlarge
  have hlog_pos : 0 < 𝒜        (N : ℝ) := zero_lt_one.trans hlog_gt_one
  have hloglog_pos : 0 < 𝒜        (𝒜        (N : ℝ)) :=
    𝒯            hlog_gt_one
  have hleft_norm :
      ‖𝒜        (𝒜        (N : ℝ)) ^ 3‖ =
        𝒜        (𝒜        (N : ℝ)) ^ 3 := by
    rw [𝒽                  ]
    positivity
  have hright_norm : ‖𝒜        (N : ℝ)‖ = 𝒜        (N : ℝ) := by
    rw [𝒽                   hlog_pos.le]
  simpa [hleft_norm, hright_norm] using hsmallN

lemma eventually_loglog_le_Mscale :
    ∀ᶠ N : ℕ in atTop,
      𝒜        (𝒜        (N : ℝ)) ≤ Mscale N := by
  filter_upwards [eventually_loglog_cubed_le_log,
      𝒩                          (𝓅        (𝒞        1))] with N hcube hNlarge_nat
  have hNlarge : 𝒞        1 < (N : ℝ) :=
    lt_of_le_of_lt (𝒳           _) (by exact_mod_cast hNlarge_nat)
  have hNpos : 0 < (N : ℝ) := (𝒦            1).trans hNlarge
  have hlog_gt_one : 1 < 𝒜        (N : ℝ) :=
    (𝒥                      hNpos).2 hNlarge
  have hlog_pos : 0 < 𝒜        (N : ℝ) := zero_lt_one.trans hlog_gt_one
  have hloglog_pos : 0 < 𝒜        (𝒜        (N : ℝ)) :=
    𝒯            hlog_gt_one
  have hquot_nonneg :
      0 ≤ 𝒜        (N : ℝ) / 𝒜        (𝒜        (N : ℝ)) :=
    div_nonneg hlog_pos.le hloglog_pos.le
  rw [Mscale]
  refine (𝓎            hloglog_pos.le hquot_nonneg).2 ?_
  rw [sq]
  exact (le_div_iff₀ hloglog_pos).2 (by
    simpa [pow_succ, pow_two, mul_assoc] using hcube)

lemma lowerPathLogScale_zero_eq (N : ℕ) :
    lowerPathLogScale N ⟨0, 𝒶            _⟩ =
      𝒜        (N : ℝ) / ((lowerPathR N : ℝ) + 1) -
        𝒜        2 - lowerPathLogGap N * (lowerPathR N : ℝ) / 2 := by
  have hden : (lowerPathR N : ℝ) + 1 ≠ 0 := by positivity
  simp [lowerPathLogScale, lowerPathLogBase]
  field_simp [hden]

lemma lowerPathLogScale_zero_nonneg_of_loglog_le_Mscale {N : ℕ}
    (hNlarge : 𝒞        1 < (N : ℝ))
    (hloglog_ge : 16 ≤ 𝒜        (𝒜        (N : ℝ)))
    (hloglog_le_M : 𝒜        (𝒜        (N : ℝ)) ≤ Mscale N) :
    0 ≤ lowerPathLogScale N ⟨0, 𝒶            _⟩ := by
  set M := Mscale N
  set Y := 𝒜        (𝒜        (N : ℝ))
  set s := 𝒢         Y
  set r : ℝ := (lowerPathR N : ℝ)
  have hNpos : 0 < (N : ℝ) := (𝒦            1).trans hNlarge
  have hlog_gt_one : 1 < 𝒜        (N : ℝ) :=
    (𝒥                      hNpos).2 hNlarge
  have hlog_pos : 0 < 𝒜        (N : ℝ) := zero_lt_one.trans hlog_gt_one
  have hY_pos : 0 < Y := by
    dsimp [Y]
    exact 𝒯            hlog_gt_one
  have hY_nonneg : 0 ≤ Y := hY_pos.le
  have hs_nonneg : 0 ≤ s := by
    dsimp [s]
    exact 𝒲                Y
  have hs_sq : s ^ 2 = Y := by
    dsimp [s]
    exact 𝒵            hY_nonneg
  have hs_ge_four : 4 ≤ s := by
    refine (𝓎            (by norm_num : (0 : ℝ) ≤ 4) hY_nonneg).2 ?_
    norm_num
    exact hloglog_ge
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    exact Mscale_nonneg N
  have hM_pos : 0 < M := by
    dsimp [M]
    exact Mscale_pos_of_exp_one_lt_nat hNlarge
  have hY_le_M : Y ≤ M := by
    simpa [Y, M] using hloglog_le_M
  have hM_ge_one : 1 ≤ M := by
    have : (1 : ℝ) ≤ Y := by linarith
    exact this.trans hY_le_M
  have hr_le : r ≤ 2 * M := by
    dsimp [r, M]
    exact 𝓈            (by positivity : 0 ≤ 2 * Mscale N)
  have hden_pos : 0 < r + 1 := by positivity
  have hden_le : r + 1 ≤ 2 * M + 1 := by linarith
  have htwoM1_pos : 0 < 2 * M + 1 := by positivity
  have hMll : M * Y = Zscale N := by
    dsimp [M, Y]
    exact Mscale_mul_loglog_eq_Zscale hNlarge
  have hMZ : M * Zscale N = 𝒜        (N : ℝ) := by
    dsimp [M]
    exact Mscale_mul_Zscale_eq_log hNlarge
  have hlog_eq : 𝒜        (N : ℝ) = M ^ 2 * Y := by
    rw [← hMZ, ← hMll]
    ring
  have hdiv_ge :
      M ^ 2 * Y / (2 * M + 1) ≤ 𝒜        (N : ℝ) / (r + 1) := by
    rw [hlog_eq]
    exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have hgap_eq : lowerPathLogGap N = Y / 2 - s := by
    rw [lowerPathLogGap]
    dsimp [Y, s]
    ring
  have hgap_nonneg : 0 ≤ lowerPathLogGap N := by
    rw [hgap_eq]
    nlinarith [hs_sq]
  have hgap_le : lowerPathLogGap N ≤ Y / 2 - s := by
    rw [hgap_eq]
  have hgap_r_le :
      lowerPathLogGap N * r / 2 ≤ M * (Y / 2 - s) := by
    rw [hgap_eq]
    have hgap0 : 0 ≤ Y / 2 - s := by
      nlinarith [hs_sq]
    nlinarith
  have hfrac_le_M :
      M * Y / (2 * (2 * M + 1)) ≤ M := by
    have hden2_pos : 0 < 2 * (2 * M + 1) := by positivity
    rw [div_le_iff₀ hden2_pos]
    nlinarith
  have hcore :
      1 ≤ M ^ 2 * Y / (2 * M + 1) - M * (Y / 2 - s) := by
    have hrewrite :
        M ^ 2 * Y / (2 * M + 1) - M * (Y / 2 - s) =
          M * s - M * Y / (2 * (2 * M + 1)) := by
      field_simp [htwoM1_pos.ne']
      ring
    rw [hrewrite]
    calc
      (1 : ℝ) ≤ M := hM_ge_one
      _ ≤ M * s - M * Y / (2 * (2 * M + 1)) := by
            have hMs_ge_twoM : 2 * M ≤ M * s := by nlinarith
            nlinarith
  have hlog_two_le_one : 𝒜        2 ≤ 1 := by
    have h := 𝒸                          (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  rw [lowerPathLogScale_zero_eq]
  calc
    0 ≤
        (M ^ 2 * Y / (2 * M + 1) - M * (Y / 2 - s)) - 𝒜        2 := by
          linarith
    _ ≤ 𝒜        (N : ℝ) / (r + 1) - 𝒜        2 -
        lowerPathLogGap N * r / 2 := by
          nlinarith

lemma lowerPathLogScale_zero_ge_half_M_mul_sqrt_loglog {N : ℕ}
    (hNlarge : 𝒞        1 < (N : ℝ))
    (hloglog_ge : 16 ≤ 𝒜        (𝒜        (N : ℝ)))
    (hloglog_le_M : 𝒜        (𝒜        (N : ℝ)) ≤ Mscale N) :
    Mscale N * 𝒢         (𝒜        (𝒜        (N : ℝ))) / 2 ≤
      lowerPathLogScale N ⟨0, 𝒶            _⟩ := by
  set M := Mscale N
  set Y := 𝒜        (𝒜        (N : ℝ))
  set s := 𝒢         Y
  set r : ℝ := (lowerPathR N : ℝ)
  have hNpos : 0 < (N : ℝ) := (𝒦            1).trans hNlarge
  have hlog_gt_one : 1 < 𝒜        (N : ℝ) :=
    (𝒥                      hNpos).2 hNlarge
  have hY_pos : 0 < Y := by
    dsimp [Y]
    exact 𝒯            hlog_gt_one
  have hY_nonneg : 0 ≤ Y := hY_pos.le
  have hs_nonneg : 0 ≤ s := by
    dsimp [s]
    exact 𝒲                Y
  have hs_sq : s ^ 2 = Y := by
    dsimp [s]
    exact 𝒵            hY_nonneg
  have hs_ge_four : 4 ≤ s := by
    refine (𝓎            (by norm_num : (0 : ℝ) ≤ 4) hY_nonneg).2 ?_
    norm_num
    exact hloglog_ge
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    exact Mscale_nonneg N
  have hM_pos : 0 < M := by
    dsimp [M]
    exact Mscale_pos_of_exp_one_lt_nat hNlarge
  have hY_le_M : Y ≤ M := by
    simpa [Y, M] using hloglog_le_M
  have hr_le : r ≤ 2 * M := by
    dsimp [r, M]
    exact 𝓈            (by positivity : 0 ≤ 2 * Mscale N)
  have hden_pos : 0 < r + 1 := by positivity
  have hden_le : r + 1 ≤ 2 * M + 1 := by linarith
  have htwoM1_pos : 0 < 2 * M + 1 := by positivity
  have hMll : M * Y = Zscale N := by
    dsimp [M, Y]
    exact Mscale_mul_loglog_eq_Zscale hNlarge
  have hMZ : M * Zscale N = 𝒜        (N : ℝ) := by
    dsimp [M]
    exact Mscale_mul_Zscale_eq_log hNlarge
  have hlog_eq : 𝒜        (N : ℝ) = M ^ 2 * Y := by
    rw [← hMZ, ← hMll]
    ring
  have hdiv_ge :
      M ^ 2 * Y / (2 * M + 1) ≤ 𝒜        (N : ℝ) / (r + 1) := by
    rw [hlog_eq]
    exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have hgap_eq : lowerPathLogGap N = Y / 2 - s := by
    rw [lowerPathLogGap]
    dsimp [Y, s]
    ring
  have hgap_r_le :
      lowerPathLogGap N * r / 2 ≤ M * (Y / 2 - s) := by
    rw [hgap_eq]
    have hgap0 : 0 ≤ Y / 2 - s := by
      nlinarith [hs_sq]
    nlinarith
  have hcore :
      M * s / 2 + 𝒜        2 ≤
        M ^ 2 * Y / (2 * M + 1) - M * (Y / 2 - s) := by
    have hrewrite :
        M ^ 2 * Y / (2 * M + 1) - M * (Y / 2 - s) =
          M * s - M * Y / (2 * (2 * M + 1)) := by
      field_simp [htwoM1_pos.ne']
      ring
    rw [hrewrite]
    have hfrac_le_M :
        M * Y / (2 * (2 * M + 1)) ≤ M := by
      have hden2_pos : 0 < 2 * (2 * M + 1) := by positivity
      rw [div_le_iff₀ hden2_pos]
      nlinarith
    have hlog_two_le_one : 𝒜        2 ≤ 1 := by
      have h := 𝒸                          (by norm_num : (0 : ℝ) < 2)
      norm_num at h
      exact h
    have hM_ge_one : 1 ≤ M := by
      have hY_ge_one : (1 : ℝ) ≤ Y := by linarith
      exact hY_ge_one.trans hY_le_M
    have hMs_big : M + M * s / 2 + 1 ≤ M * s := by
      nlinarith
    nlinarith
  rw [lowerPathLogScale_zero_eq]
  dsimp [M, Y, s, r] at hcore hdiv_ge hgap_r_le ⊢
  nlinarith

lemma Mscale_mul_sqrt_loglog_eq_exp_half_loglog {N : ℕ}
    (hNlarge : 𝒞        1 < (N : ℝ)) :
    Mscale N * 𝒢         (𝒜        (𝒜        (N : ℝ))) =
      𝒞        (𝒜        (𝒜        (N : ℝ)) / 2) := by
  set Y := 𝒜        (𝒜        (N : ℝ))
  set s := 𝒢         Y
  have hNpos : 0 < (N : ℝ) := (𝒦            1).trans hNlarge
  have hlog_gt_one : 1 < 𝒜        (N : ℝ) :=
    (𝒥                      hNpos).2 hNlarge
  have hlog_pos : 0 < 𝒜        (N : ℝ) := zero_lt_one.trans hlog_gt_one
  have hY_pos : 0 < Y := by
    dsimp [Y]
    exact 𝒯            hlog_gt_one
  have hY_nonneg : 0 ≤ Y := hY_pos.le
  have hleft_nonneg :
      0 ≤ Mscale N * 𝒢         (𝒜        (𝒜        (N : ℝ))) := by
    exact mul_nonneg (Mscale_nonneg N) (𝒲                _)
  have hright_nonneg : 0 ≤ 𝒞        (Y / 2) := (𝒦            _).le
  have hsq_left :
      (Mscale N * 𝒢         (𝒜        (𝒜        (N : ℝ)))) ^ 2 =
        𝒜        (N : ℝ) := by
    have hMll := Mscale_mul_loglog_eq_Zscale hNlarge
    have hMZ := Mscale_mul_Zscale_eq_log hNlarge
    have hsqrt_sq :
        𝒢         (𝒜        (𝒜        (N : ℝ))) ^ 2 =
          𝒜        (𝒜        (N : ℝ)) :=
      𝒵            (by simpa [Y] using hY_nonneg)
    calc
      (Mscale N * 𝒢         (𝒜        (𝒜        (N : ℝ)))) ^ 2
          = Mscale N ^ 2 * 𝒜        (𝒜        (N : ℝ)) := by
              rw [mul_pow, hsqrt_sq]
      _ = Mscale N * (Mscale N * 𝒜        (𝒜        (N : ℝ))) := by ring
      _ = Mscale N * Zscale N := by rw [hMll]
      _ = 𝒜        (N : ℝ) := hMZ
  have hsq_right :
      (𝒞        (Y / 2)) ^ 2 = 𝒜        (N : ℝ) := by
    calc
      (𝒞        (Y / 2)) ^ 2 = 𝒞        Y := by
        rw [sq, ← 𝒷           ]
        ring_nf
      _ = 𝒜        (N : ℝ) := by
        dsimp [Y]
        rw [𝓇            hlog_pos]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (hsq_left.trans hsq_right.symm) |>.elim
    (fun h => h)
    (fun h => by nlinarith)

lemma eventually_lowerPath_adjacent_ratio_le_logscale_zero (C : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      C * 𝒞        (lowerPathLogGap N) ≤
        lowerPathLogScale N ⟨0, 𝒶            _⟩ := by
  let A : ℝ := max (2 * |C|) 1
  filter_upwards [𝒩                          (𝓅        (𝒞        1)),
      tendsto_sqrt_loglog_nat_atTop.eventually_ge_atTop (𝒜        A),
      tendsto_loglog_nat_atTop.eventually_ge_atTop 16,
      eventually_loglog_le_Mscale] with N hNlarge_nat hs hloglog hloglog_le_M
  have hNlarge : 𝒞        1 < (N : ℝ) :=
    lt_of_le_of_lt (𝒳           _) (by exact_mod_cast hNlarge_nat)
  set Y := 𝒜        (𝒜        (N : ℝ))
  set s := 𝒢         Y
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC_le_A_half : C ≤ A / 2 := by
    have h : 2 * C ≤ 2 * |C| := by nlinarith [le_abs_self C]
    have hA : 2 * |C| ≤ A := le_max_left _ _
    linarith
  have hA_le_exp_s : A ≤ 𝒞        s := by
    exact (𝓔                      hA_pos).1 (by simpa [s, Y] using hs)
  have hCexp_neg_le_half : C * 𝒞        (-s) ≤ 1 / 2 := by
    have hC_le_exp_half : C ≤ 𝒞        s / 2 := hC_le_A_half.trans (by linarith)
    have hexp_pos : 0 < 𝒞        s := 𝒦            _
    have hmul := mul_le_mul_of_nonneg_right hC_le_exp_half (𝒦            (-s)).le
    have hcancel : 𝒞        s / 2 * 𝒞        (-s) = (1 : ℝ) / 2 := by
      rw [div_mul_eq_mul_div, ← 𝒷           ]
      simp
    linarith
  have hMs_eq := Mscale_mul_sqrt_loglog_eq_exp_half_loglog hNlarge
  have hscale_lower :=
    lowerPathLogScale_zero_ge_half_M_mul_sqrt_loglog hNlarge hloglog hloglog_le_M
  have hgap_eq :
      lowerPathLogGap N = Y / 2 - s := by
    rw [lowerPathLogGap]
    dsimp [Y, s]
    ring
  have htarget :
      C * 𝒞        (lowerPathLogGap N) ≤
        Mscale N * 𝒢         (𝒜        (𝒜        (N : ℝ))) / 2 := by
    rw [hgap_eq]
    calc
      C * 𝒞        (Y / 2 - s)
          = C * 𝒞        (-s) * 𝒞        (Y / 2) := by
              rw [show Y / 2 - s = -s + Y / 2 by ring, 𝒷           ]
              ring
      _ ≤ (1 / 2) * 𝒞        (Y / 2) := by
              exact mul_le_mul_of_nonneg_right hCexp_neg_le_half (𝒦            _).le
      _ = Mscale N * 𝒢         (𝒜        (𝒜        (N : ℝ))) / 2 := by
              rw [hMs_eq]
              simp [Y]
              ring
  exact htarget.trans hscale_lower

lemma eventually_lowerPathY_zero_ge_one :
    ∀ᶠ N : ℕ in atTop, 1 ≤ lowerPathY N ⟨0, 𝒶            _⟩ := by
  filter_upwards [𝒩                          (𝓅        (𝒞        1)),
      tendsto_loglog_nat_atTop.eventually_ge_atTop 16,
      eventually_loglog_le_Mscale] with N hNlarge_nat hloglog hloglog_le_M
  rw [lowerPathY, 𝓰                  ]
  exact lowerPathLogScale_zero_nonneg_of_loglog_le_Mscale
    (lt_of_le_of_lt (𝒳           _) (by exact_mod_cast hNlarge_nat))
    hloglog hloglog_le_M

lemma eventually_lowerPathLogScale_zero_ge (A : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      A ≤ lowerPathLogScale N ⟨0, 𝒶            _⟩ := by
  by_cases hA : A ≤ 0
  · filter_upwards [eventually_lowerPathY_zero_ge_one] with N hY
    rw [lowerPathY, 𝓰                  ] at hY
    exact hA.trans hY
  · have hApos : 0 < A := lt_of_not_ge hA
    filter_upwards [eventually_lowerPath_adjacent_ratio_le_logscale_zero A,
        eventually_lowerPathLogGap_gt_log_two] with N hscale hgap
    have hgap_nonneg : 0 ≤ lowerPathLogGap N := by
      exact (𝒱               (by norm_num : (1 : ℝ) ≤ 2)).trans hgap.le
    have hexp_ge_one : 1 ≤ 𝒞        (lowerPathLogGap N) := by
      rw [← 𝔀            ]
      exact 𝓀.2               hgap_nonneg
    calc
      A ≤ A * 𝒞        (lowerPathLogGap N) := by
            exact le_mul_of_one_le_right hApos.le hexp_ge_one
      _ ≤ lowerPathLogScale N ⟨0, 𝒶            _⟩ := hscale

lemma eventually_lowerPathY_zero_ge (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, A ≤ lowerPathY N ⟨0, 𝒶            _⟩ := by
  by_cases hA : 0 < A
  · filter_upwards [eventually_lowerPathLogScale_zero_ge (𝒜        A)] with N hscale
    rw [lowerPathY]
    exact (𝓔                      hA).1 hscale
  · exact Filter.Eventually.of_forall fun N =>
      (le_of_not_gt hA).trans (𝒦            _).le

lemma eventually_lowerPathLogScale_le_Zscale :
    ∀ᶠ N : ℕ in atTop,
      ∀ i : lowerPathIndex N, lowerPathLogScale N i ≤ Zscale N := by
  filter_upwards [𝒩                          (𝓅        (𝒞        1)),
      tendsto_loglog_nat_atTop.eventually_ge_atTop 4] with N hNlarge_nat hloglog_ge i
  have hNlarge : 𝒞        1 < (N : ℝ) :=
    lt_of_le_of_lt (𝒳           _) (by exact_mod_cast hNlarge_nat)
  set M := Mscale N
  set Y := 𝒜        (𝒜        (N : ℝ))
  set r : ℝ := (lowerPathR N : ℝ)
  have hNpos : 0 < (N : ℝ) := (𝒦            1).trans hNlarge
  have hlog_gt_one : 1 < 𝒜        (N : ℝ) :=
    (𝒥                      hNpos).2 hNlarge
  have hY_pos : 0 < Y := by
    dsimp [Y]
    exact 𝒯            hlog_gt_one
  have hY_nonneg : 0 ≤ Y := hY_pos.le
  have hY_ge : 4 ≤ Y := by
    simpa [Y] using hloglog_ge
  have hM_pos : 0 < M := by
    dsimp [M]
    exact Mscale_pos_of_exp_one_lt_nat hNlarge
  have hM_nonneg : 0 ≤ M := hM_pos.le
  have hZ_pos : 0 < Zscale N := by
    rw [← Mscale_mul_loglog_eq_Zscale hNlarge]
    simpa [M, Y] using mul_pos hM_pos hY_pos
  have hMZ : M * Zscale N = 𝒜        (N : ℝ) := by
    dsimp [M]
    exact Mscale_mul_Zscale_eq_log hNlarge
  have hMY : M * Y = Zscale N := by
    dsimp [M, Y]
    exact Mscale_mul_loglog_eq_Zscale hNlarge
  have hr_le : r ≤ 2 * M := by
    dsimp [r, M]
    exact 𝓈            (by positivity : 0 ≤ 2 * Mscale N)
  have hr_plus_gt : 2 * M < r + 1 := by
    have hlt := 𝓂                    (2 * Mscale N)
    dsimp [r, M]
    exact_mod_cast hlt
  have hr_nonneg : 0 ≤ r := by
    dsimp [r]
    positivity
  have hden_pos : 0 < r + 1 := by positivity
  have hgap_nonneg : 0 ≤ lowerPathLogGap N := by
    have htmp : 0 ≤ (1 / 2 : ℝ) * Y - 𝒢         Y := by
      have hsqrt_sq := 𝒵            hY_nonneg
      nlinarith [𝒲                Y, hY_ge]
    simpa [lowerPathLogGap, Y] using htmp
  have hgap_le : lowerPathLogGap N ≤ Y / 2 := by
    have htmp : (1 / 2 : ℝ) * Y - 𝒢         Y ≤ Y / 2 := by
      nlinarith [𝒲                Y]
    simpa [lowerPathLogGap, Y] using htmp
  have hdiv_le : 𝒜        (N : ℝ) / (r + 1) ≤ Zscale N / 2 := by
    rw [← hMZ]
    rw [div_le_iff₀ hden_pos]
    nlinarith
  have hgap_r_le : lowerPathLogGap N * r / 2 ≤ Zscale N / 2 := by
    nlinarith
  have hidx_le : (i.1 : ℝ) ≤ r := by
    dsimp [r]
    exact_mod_cast Nat.le_of_lt_succ i.2
  have hscale_eq :
      lowerPathLogScale N i =
        𝒜        (N : ℝ) / (r + 1) - 𝒜        2 -
          lowerPathLogGap N * r / 2 +
          (i.1 : ℝ) * lowerPathLogGap N := by
    rw [lowerPathLogScale, lowerPathLogBase]
    dsimp [r]
    field_simp [show r + 1 ≠ 0 by positivity]
  have htail :
      -lowerPathLogGap N * r / 2 + (i.1 : ℝ) * lowerPathLogGap N
        ≤ lowerPathLogGap N * r / 2 := by
    nlinarith
  have hlog_two_nonneg : 0 ≤ 𝒜        2 :=
    𝒱               (by norm_num : (1 : ℝ) ≤ 2)
  rw [hscale_eq]
  nlinarith

lemma lowerPathLogScale_zero_le_two_M_mul_sqrt_loglog {N : ℕ}
    (hNlarge : 𝒞        1 < (N : ℝ))
    (hloglog_ge : 16 ≤ 𝒜        (𝒜        (N : ℝ)))
    (hloglog_le_M : 𝒜        (𝒜        (N : ℝ)) ≤ Mscale N) :
    lowerPathLogScale N ⟨0, 𝒶            _⟩ ≤
      2 * Mscale N * 𝒢         (𝒜        (𝒜        (N : ℝ))) := by
  set M := Mscale N
  set Y := 𝒜        (𝒜        (N : ℝ))
  set s := 𝒢         Y
  set r : ℝ := (lowerPathR N : ℝ)
  have hNpos : 0 < (N : ℝ) := (𝒦            1).trans hNlarge
  have hlog_gt_one : 1 < 𝒜        (N : ℝ) :=
    (𝒥                      hNpos).2 hNlarge
  have hY_pos : 0 < Y := by
    dsimp [Y]
    exact 𝒯            hlog_gt_one
  have hY_nonneg : 0 ≤ Y := hY_pos.le
  have hs_nonneg : 0 ≤ s := by
    dsimp [s]
    exact 𝒲                Y
  have hs_sq : s ^ 2 = Y := by
    dsimp [s]
    exact 𝒵            hY_nonneg
  have hY_ge : 16 ≤ Y := by
    simpa [Y] using hloglog_ge
  have hs_pos : 0 < s := by
    dsimp [s]
    exact 𝓉.2             hY_pos
  have hs_ge_four : 4 ≤ s := by
    refine (𝓎            (by norm_num : (0 : ℝ) ≤ 4) hY_nonneg).2 ?_
    norm_num
    exact hY_ge
  have hM_pos : 0 < M := by
    dsimp [M]
    exact Mscale_pos_of_exp_one_lt_nat hNlarge
  have hM_nonneg : 0 ≤ M := hM_pos.le
  have hY_le_M : Y ≤ M := by
    simpa [Y, M] using hloglog_le_M
  have hs_le_M : s ≤ M := by
    have hM_ge_one : 1 ≤ M := by nlinarith
    have hs_sq_le_M_sq : s ^ 2 ≤ M ^ 2 := by
      rw [hs_sq]
      nlinarith
    exact (sq_le_sq₀ hs_nonneg hM_nonneg).1 hs_sq_le_M_sq
  have hMZ : M * Zscale N = 𝒜        (N : ℝ) := by
    dsimp [M]
    exact Mscale_mul_Zscale_eq_log hNlarge
  have hMY : M * Y = Zscale N := by
    dsimp [M, Y]
    exact Mscale_mul_loglog_eq_Zscale hNlarge
  have hlog_eq : 𝒜        (N : ℝ) = M ^ 2 * Y := by
    rw [← hMZ, ← hMY]
    ring
  have hr_plus_gt : 2 * M < r + 1 := by
    have hlt := 𝓂                    (2 * Mscale N)
    dsimp [r, M] at hlt ⊢
    exact_mod_cast hlt
  have hr_lower : 2 * M - 1 ≤ r := by linarith
  have hden_pos : 0 < r + 1 := by positivity
  have hgap_eq : lowerPathLogGap N = Y / 2 - s := by
    rw [lowerPathLogGap]
    dsimp [Y, s]
    ring
  have hgap_nonneg : 0 ≤ lowerPathLogGap N := by
    rw [hgap_eq]
    nlinarith [hs_sq, hs_ge_four]
  have hscale_eq :
      lowerPathLogScale N ⟨0, 𝒶            _⟩ =
        𝒜        (N : ℝ) / (r + 1) - 𝒜        2 -
          lowerPathLogGap N * r / 2 := by
    exact lowerPathLogScale_zero_eq N
  have hdiv_le : 𝒜        (N : ℝ) / (r + 1) ≤ M * Y / 2 := by
    rw [hlog_eq]
    rw [div_le_iff₀ hden_pos]
    nlinarith
  have hsub_le :
      -(Y / 2 - s) * r / 2 ≤ -(Y / 2 - s) * (2 * M - 1) / 2 := by
    have hgap0 : 0 ≤ Y / 2 - s := by
      simpa [hgap_eq] using hgap_nonneg
    nlinarith
  rw [hscale_eq, hgap_eq]
  have hlog_two_nonneg : 0 ≤ 𝒜        2 :=
    𝒱               (by norm_num : (1 : ℝ) ≤ 2)
  calc
    𝒜        (N : ℝ) / (r + 1) - 𝒜        2 - (Y / 2 - s) * r / 2
        ≤ M * Y / 2 - (Y / 2 - s) * (2 * M - 1) / 2 := by
          nlinarith
    _ = M * s + Y / 4 - s / 2 := by ring
    _ ≤ 2 * M * s := by
          nlinarith

lemma eventually_lowerPathLogScale_zero_le_mul_Zscale
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      lowerPathLogScale N ⟨0, 𝒶            _⟩ ≤ δ * Zscale N := by
  filter_upwards [𝒩                          (𝓅        (𝒞        1)),
      tendsto_sqrt_loglog_nat_atTop.eventually_ge_atTop (2 / δ),
      tendsto_loglog_nat_atTop.eventually_ge_atTop 16,
      eventually_loglog_le_Mscale] with N hNlarge_nat hs hloglog hloglog_le_M
  have hNlarge : 𝒞        1 < (N : ℝ) :=
    lt_of_le_of_lt (𝒳           _) (by exact_mod_cast hNlarge_nat)
  set M := Mscale N
  set Y := 𝒜        (𝒜        (N : ℝ))
  set s := 𝒢         Y
  have hY_pos : 0 < Y := by
    dsimp [Y]
    have hNpos : 0 < (N : ℝ) := (𝒦            1).trans hNlarge
    exact 𝒯            ((𝒥                      hNpos).2 hNlarge)
  have hM_pos : 0 < M := by
    dsimp [M]
    exact Mscale_pos_of_exp_one_lt_nat hNlarge
  have hs_pos : 0 < s := by
    dsimp [s]
    exact 𝓉.2             hY_pos
  have hMY : M * Y = Zscale N := by
    dsimp [M, Y]
    exact Mscale_mul_loglog_eq_Zscale hNlarge
  have hs_sq : s ^ 2 = Y := by
    dsimp [s]
    exact 𝒵            hY_pos.le
  have hroot :=
    lowerPathLogScale_zero_le_two_M_mul_sqrt_loglog hNlarge hloglog hloglog_le_M
  have htwo_le : 2 ≤ δ * s := by
    have hs' : 2 / δ ≤ s := by simpa [s, Y] using hs
    have htmp : 2 ≤ s * δ := (div_le_iff₀ hδ).1 hs'
    nlinarith
  have hmain : 2 * M * s ≤ δ * (M * Y) := by
    have htwo_mul_s : 2 * s ≤ δ * Y := by
      calc
        2 * s ≤ (δ * s) * s := mul_le_mul_of_nonneg_right htwo_le hs_pos.le
        _ = δ * Y := by rw [← hs_sq]; ring
    have hmul := mul_le_mul_of_nonneg_left htwo_mul_s hM_pos.le
    nlinarith
  calc
    lowerPathLogScale N ⟨0, 𝒶            _⟩
        ≤ 2 * M * s := hroot
    _ ≤ δ * (M * Y) := hmain
    _ = δ * Zscale N := by rw [hMY]

lemma eventually_Zscale_ge_const_path (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, A ≤ Zscale N := by
  let B : ℝ := max A 1
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right A 1)
  have hBnonneg : 0 ≤ B := hBpos.le
  filter_upwards [eventually_Mscale_ge 1 zero_lt_one,
      eventually_sqrt_loglog_ge (𝒢         B),
      𝒩                          (𝓅        (𝒞        1))] with N hM hsqrt hNlarge_nat
  have hNlarge : 𝒞        1 < (N : ℝ) :=
    lt_of_le_of_lt (𝒳           _) (by exact_mod_cast hNlarge_nat)
  have hNpos : 0 < (N : ℝ) := (𝒦            1).trans hNlarge
  have hlog_gt_one : 1 < 𝒜        (N : ℝ) :=
    (𝒥                      hNpos).2 hNlarge
  have hloglog_pos : 0 < 𝒜        (𝒜        (N : ℝ)) :=
    𝒯            hlog_gt_one
  have hloglog_nonneg : 0 ≤ 𝒜        (𝒜        (N : ℝ)) := hloglog_pos.le
  have hsq :
      (𝒢         B) ^ 2 ≤
        (𝒢         (𝒜        (𝒜        (N : ℝ)))) ^ 2 :=
    pow_le_pow_left₀ (𝒲                B) hsqrt 2
  have hloglog_ge_B : B ≤ 𝒜        (𝒜        (N : ℝ)) := by
    simpa [𝒵            hBnonneg, 𝒵            hloglog_nonneg] using hsq
  have hZ := Mscale_mul_loglog_eq_Zscale hNlarge
  have hB_le_Z : B ≤ Zscale N := by
    rw [← hZ]
    nlinarith [hM, hloglog_ge_B, hBpos.le]
  exact (le_max_left A 1).trans hB_le_Z

lemma eventually_log_loglog_le_mul_loglog
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      𝒜        (𝒜        (𝒜        (N : ℝ))) ≤
        δ * 𝒜        (𝒜        (N : ℝ)) := by
  have hsmall :
      (fun N : ℕ => 𝒜        (𝒜        (𝒜        (N : ℝ)))) =o[atTop]
        fun N : ℕ => 𝒜        (𝒜        (N : ℝ)) :=
    𝓏.comp_tendsto                           tendsto_loglog_nat_atTop
  filter_upwards [isLittleO_iff.mp hsmall hδ,
      tendsto_loglog_nat_atTop.eventually_ge_atTop 1] with N hsmallN hYge_one
  have hYpos : 0 < 𝒜        (𝒜        (N : ℝ)) := zero_lt_one.trans_le hYge_one
  have hlogY_nonneg : 0 ≤ 𝒜        (𝒜        (𝒜        (N : ℝ))) :=
    𝒱               hYge_one
  have hleft_norm :
      ‖𝒜        (𝒜        (𝒜        (N : ℝ)))‖ =
        𝒜        (𝒜        (𝒜        (N : ℝ))) := by
    rw [𝒽                   hlogY_nonneg]
  have hright_norm :
      ‖𝒜        (𝒜        (N : ℝ))‖ =
        𝒜        (𝒜        (N : ℝ)) := by
    rw [𝒽                   hYpos.le]
  simpa [hleft_norm, hright_norm] using hsmallN

lemma eventually_log_const_mul_sqrt_loglog_le_mul_loglog
    (A δ : ℝ) (hA : 0 < A) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      𝒜        (A * 𝒢         (𝒜        (𝒜        (N : ℝ)))) ≤
        δ * 𝒜        (𝒜        (N : ℝ)) := by
  let C : ℝ := max (2 * 𝒜        A / δ) 1
  have hδ2 : 0 < δ / 2 := by positivity
  filter_upwards [tendsto_loglog_nat_atTop.eventually_ge_atTop C,
      eventually_log_loglog_le_mul_loglog (δ / 2) hδ2] with N hYgeC hlogY
  set Y := 𝒜        (𝒜        (N : ℝ))
  have hC_ge_main : 2 * 𝒜        A / δ ≤ C := le_max_left _ _
  have hY_ge_main : 2 * 𝒜        A / δ ≤ Y := hC_ge_main.trans hYgeC
  have hY_ge_one : 1 ≤ Y := (le_max_right _ _).trans hYgeC
  have hY_pos : 0 < Y := zero_lt_one.trans_le hY_ge_one
  have hsqrt_pos : 0 < 𝒢         Y := 𝓉.2             hY_pos
  have hconst : 𝒜        A ≤ (δ / 2) * Y := by
    have hmul := mul_le_mul_of_nonneg_right hY_ge_main hδ2.le
    field_simp [hδ.ne'] at hmul
    linarith
  have hlogsqrt : 𝒜        (𝒢         Y) = 𝒜        Y / 2 :=
    𝔯             hY_pos.le
  calc
    𝒜        (A * 𝒢         Y)
        = 𝒜        A + 𝒜        (𝒢         Y) := by
            rw [𝒾            hA.ne' hsqrt_pos.ne']
    _ = 𝒜        A + 𝒜        Y / 2 := by rw [hlogsqrt]
    _ ≤ (δ / 2) * Y + (δ / 2) * Y / 2 := by
            have hhalf : 𝒜        Y / 2 ≤ ((δ / 2) * Y) / 2 := by
              exact div_le_div_of_nonneg_right hlogY (by norm_num)
            nlinarith
    _ ≤ δ * Y := by nlinarith

lemma Zscale_eq_exp_half_loglog_mul_sqrt_loglog {N : ℕ}
    (hNlarge : 𝒞        1 < (N : ℝ)) :
    Zscale N =
      𝒞        (𝒜        (𝒜        (N : ℝ)) / 2) *
        𝒢         (𝒜        (𝒜        (N : ℝ))) := by
  set Y := 𝒜        (𝒜        (N : ℝ))
  have hNpos : 0 < (N : ℝ) := (𝒦            1).trans hNlarge
  have hlog_gt_one : 1 < 𝒜        (N : ℝ) :=
    (𝒥                      hNpos).2 hNlarge
  have hlog_pos : 0 < 𝒜        (N : ℝ) := zero_lt_one.trans hlog_gt_one
  have hlog_eq : 𝒜        (N : ℝ) = 𝒞        Y := by
    dsimp [Y]
    rw [𝓇            hlog_pos]
  have hsqrt_log :
      𝒢         (𝒜        (N : ℝ)) = 𝒞        (Y / 2) := by
    rw [hlog_eq, ← 𝔷            ]
  rw [Zscale_eq_sqrt_log_mul_sqrt_loglog hNlarge, hsqrt_log]

end Erdos202
namespace Erdos202

open Filter Finset
open scoped BigOperators

/- ## Path choices and moduli -/

/-- Root block index for the source-aligned path construction. -/
def lowerPathZeroIndex (N : ℕ) : lowerPathIndex N :=
  ⟨0, 𝒶            _⟩

/-- Non-root path blocks.  The lower family fixes a small common root factor and
varies over these tail blocks. -/
abbrev lowerPathTailIndex (N : ℕ) : Type :=
  {i : lowerPathIndex N // i ≠ lowerPathZeroIndex N}

/-- The `k`th varying path block, i.e. block number `k+1`. -/
noncomputable def lowerPathTailBlock (N : ℕ) (k : Fin (lowerPathR N)) :
    lowerPathTailIndex N :=
  ⟨k.succ, by
    intro h
    have hval := congrArg Fin.val h
    simp [lowerPathZeroIndex, Fin.val_succ] at hval⟩

lemma lowerPathTailBlock_surjective (N : ℕ) :
    𝔏                   (lowerPathTailBlock N) := by
  intro i
  have hi0 : i.1 ≠ 0 := by
    intro h
    exact i.2 (by simpa [lowerPathZeroIndex] using h)
  refine ⟨i.1.pred hi0, ?_⟩
  apply Subtype.ext
  exact Fin.succ_pred i.1 hi0

lemma lowerPathTailBlock_injective (N : ℕ) :
    𝓭                  (lowerPathTailBlock N) := by
  intro i j hij
  apply Fin.ext
  have hval := congrArg (fun x : lowerPathTailIndex N => x.1.1) hij
  simpa [lowerPathTailBlock] using hval

noncomputable def lowerPathTailBlockEquiv (N : ℕ) :
    Fin (lowerPathR N) ≃ lowerPathTailIndex N :=
  Equiv.ofBijective (lowerPathTailBlock N)
    ⟨lowerPathTailBlock_injective N, lowerPathTailBlock_surjective N⟩

lemma lowerPathTailIndex_card (N : ℕ) :
    𝔔            (lowerPathTailIndex N) = lowerPathR N := by
  exact (𝔓                  (lowerPathTailBlockEquiv N).symm).trans
    (𝔒                (lowerPathR N))

/-- The `i`th dyadic prime block for the source-aligned path construction. -/
noncomputable def lowerPathPrimeInterval (N : ℕ) (i : lowerPathIndex N) :
    Finset ℕ :=
  dyadicPrimeInterval (lowerPathY N i)

/-- Small shared root factor at the first path scale.

Using `floor Y_0 + 1` keeps this file total.  The later BFV proof only needs a
common factor coprime to every tail prime; primality of the root is not needed
for the CRT construction. -/
noncomputable def lowerPathP0 (N : ℕ) : ℕ :=
  𝒬         (lowerPathY N (lowerPathZeroIndex N)) + 1

lemma lowerPathP0_pos (N : ℕ) : 0 < lowerPathP0 N := by
  simp [lowerPathP0]

/-- A choice of one prime from every non-root path block. -/
abbrev LowerPathPrimeChoice (N : ℕ) : Type :=
  (i : lowerPathTailIndex N) → {p : ℕ // p ∈ lowerPathPrimeInterval N i.1}

lemma lowerPathTailBlock_ext {N : ℕ} {P P' : LowerPathPrimeChoice N}
    (h : ∀ k : Fin (lowerPathR N),
      P (lowerPathTailBlock N k) = P' (lowerPathTailBlock N k)) :
    P = P' := by
  funext i
  rcases lowerPathTailBlock_surjective N i with ⟨k, rfl⟩
  exact h k

/-- All source-aligned path choices. -/
noncomputable def lowerPathChoices (N : ℕ) :
    Finset (LowerPathPrimeChoice N) :=
  𝔐                fun i : lowerPathTailIndex N =>
    (lowerPathPrimeInterval N i.1).attach

lemma lowerPathChoices_card (N : ℕ) :
    (lowerPathChoices N).card =
      ∏ i : lowerPathTailIndex N, (lowerPathPrimeInterval N i.1).card := by
  simp [lowerPathChoices, 𝔑                    ]

noncomputable def lowerPathPrimeFloorProduct (η : ℝ) (N : ℕ) : ℕ :=
  ∏ i : lowerPathTailIndex N,
    𝒬         (((1 - η) * lowerPathY N i.1) /
      𝒜        (lowerPathY N i.1))

/-- The `η` value whose coefficient `1 - η` is the Chebyshev dyadic-prime
constant proved in `BFV/Chebyshev.lean`. -/
noncomputable def lowerPathChebEta : ℝ :=
  1 - dyadicPrimeIntervalConstant

lemma lowerPath_one_sub_chebEta :
    1 - lowerPathChebEta = dyadicPrimeIntervalConstant := by
  simp [lowerPathChebEta]

lemma dyadicPrimeIntervalConstant_lt_one :
    dyadicPrimeIntervalConstant < 1 := by
  have hlog4_le : 𝒜        4 ≤ 3 := by
    have h := 𝒸                          (by norm_num : (0 : ℝ) < 4)
    norm_num at h
    exact h
  unfold dyadicPrimeIntervalConstant
  nlinarith

noncomputable def lowerPathDenominatorConstant : ℝ :=
  4 / dyadicPrimeIntervalConstant

lemma lowerPathDenominatorConstant_pos : 0 < lowerPathDenominatorConstant := by
  unfold lowerPathDenominatorConstant
  exact div_pos (by norm_num) dyadicPrimeIntervalConstant_pos

noncomputable def lowerPathRealPrimeProduct (N : ℕ) : ℝ :=
  ∏ i : lowerPathTailIndex N,
    (((dyadicPrimeIntervalConstant * lowerPathY N i.1) /
      𝒜        (lowerPathY N i.1)) / 2)

noncomputable def lowerPathRealDenominator (N : ℕ) : ℝ :=
  (2 * lowerPathY N (lowerPathZeroIndex N)) *
    ∏ i : lowerPathTailIndex N,
      lowerPathDenominatorConstant * 𝒜        (lowerPathY N i.1)

lemma lowerPath_half_le_floor_of_two_le {x : ℝ} (hx : 2 ≤ x) :
    x / 2 ≤ (𝒬         x : ℝ) := by
  have hx_floor : x < (𝒬         x : ℝ) + 1 :=
    𝓂                    x
  have hx_half_le_sub : x / 2 ≤ x - 1 := by linarith
  linarith

lemma lowerPath_two_le_cheb_mul_div_log_of_ge {y : ℝ}
    (hy : (4 / dyadicPrimeIntervalConstant) ^ 2 ≤ y) :
    2 ≤ (dyadicPrimeIntervalConstant * y) / 𝒜        y := by
  have hc : 0 < dyadicPrimeIntervalConstant := dyadicPrimeIntervalConstant_pos
  have hc_lt_one : dyadicPrimeIntervalConstant < 1 :=
    dyadicPrimeIntervalConstant_lt_one
  have hfour_le : (4 : ℝ) ≤ 4 / dyadicPrimeIntervalConstant := by
    rw [le_div_iff₀ hc]
    nlinarith
  have hbase_nonneg : 0 ≤ 4 / dyadicPrimeIntervalConstant := by positivity
  have hy_ge16 : (16 : ℝ) ≤ y := by
    have hsq :=
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hfour_le 2
    norm_num at hsq
    exact hsq.trans hy
  have hy_nonneg : 0 ≤ y := by linarith
  have hy_gt_one : 1 < y := by linarith
  have hlog_pos : 0 < 𝒜        y := 𝒯            hy_gt_one
  have hlog_le : 𝒜        y ≤ 2 * 𝒢         y := by
    have h :=
      𝔰                    (x := y) (ε := (1 / 2 : ℝ)) hy_nonneg (by norm_num)
    rw [← 𝓷                ] at h
    calc
      𝒜        y ≤ 𝒢         y / (1 / 2 : ℝ) := h
      _ = 2 * 𝒢         y := by ring
  have hsqrt_ge : 4 / dyadicPrimeIntervalConstant ≤ 𝒢         y := by
    exact (𝓎            hbase_nonneg hy_nonneg).2 hy
  have hfour_le_csqrt : 4 ≤ dyadicPrimeIntervalConstant * 𝒢         y := by
    have hmul := mul_le_mul_of_nonneg_left hsqrt_ge hc.le
    field_simp [hc.ne'] at hmul
    exact hmul
  have hfour_sqrt_le_cy :
      4 * 𝒢         y ≤ dyadicPrimeIntervalConstant * y := by
    calc
      4 * 𝒢         y ≤
          (dyadicPrimeIntervalConstant * 𝒢         y) * 𝒢         y := by
            exact mul_le_mul_of_nonneg_right hfour_le_csqrt (𝒲                y)
      _ = dyadicPrimeIntervalConstant * y := by
            rw [mul_assoc, ← sq, 𝒵            hy_nonneg]
  have htwo_log_le : 2 * 𝒜        y ≤ dyadicPrimeIntervalConstant * y := by
    calc
      2 * 𝒜        y ≤ 4 * 𝒢         y := by nlinarith
      _ ≤ dyadicPrimeIntervalConstant * y := hfour_sqrt_le_cy
  exact (le_div_iff₀ hlog_pos).2 htwo_log_le

theorem lowerPathPrimeFloorProduct_floor_loss_eventually :
    ∀ᶠ N : ℕ in atTop,
      lowerPathRealPrimeProduct N ≤
        (lowerPathPrimeFloorProduct lowerPathChebEta N : ℝ) := by
  filter_upwards [eventually_lowerPathLogGap_gt_log_two,
      eventually_lowerPathY_zero_ge
        ((4 / dyadicPrimeIntervalConstant) ^ 2)] with N hgap hY0
  have hgap_nonneg : 0 ≤ lowerPathLogGap N := by
    exact (𝒱               (by norm_num : (1 : ℝ) ≤ 2)).trans hgap.le
  unfold lowerPathPrimeFloorProduct
  unfold lowerPathRealPrimeProduct
  rw [𝔂            ]
  exact 𝓌                  
    (fun i _hi => by
      have hzero_le_i :
          lowerPathY N (lowerPathZeroIndex N) ≤ lowerPathY N i.1 :=
        lowerPathY_le_of_index_le hgap_nonneg (by simp [lowerPathZeroIndex])
      have hY0' :
          (4 / dyadicPrimeIntervalConstant) ^ 2 ≤
            lowerPathY N (lowerPathZeroIndex N) := by
        simpa [lowerPathZeroIndex] using hY0
      have hfactor :
          2 ≤ (dyadicPrimeIntervalConstant * lowerPathY N i.1) /
              𝒜        (lowerPathY N i.1) :=
        lowerPath_two_le_cheb_mul_div_log_of_ge (hY0'.trans hzero_le_i)
      positivity)
    (fun i _hi => by
      have hzero_le_i :
          lowerPathY N (lowerPathZeroIndex N) ≤ lowerPathY N i.1 :=
        lowerPathY_le_of_index_le hgap_nonneg (by simp [lowerPathZeroIndex])
      have hY0' :
          (4 / dyadicPrimeIntervalConstant) ^ 2 ≤
            lowerPathY N (lowerPathZeroIndex N) := by
        simpa [lowerPathZeroIndex] using hY0
      have hfactor :
          2 ≤ (dyadicPrimeIntervalConstant * lowerPathY N i.1) /
              𝒜        (lowerPathY N i.1) :=
        lowerPath_two_le_cheb_mul_div_log_of_ge (hY0'.trans hzero_le_i)
      rw [show ((1 - lowerPathChebEta) * lowerPathY N i.1) /
            𝒜        (lowerPathY N i.1) =
          (dyadicPrimeIntervalConstant * lowerPathY N i.1) /
            𝒜        (lowerPathY N i.1) by
              rw [lowerPath_one_sub_chebEta]]
      exact lowerPath_half_le_floor_of_two_le hfactor)

lemma lowerPathY_dyadic_tail_product_eq {N : ℕ} (hNpos : 0 < (N : ℝ)) :
    (2 * lowerPathY N (lowerPathZeroIndex N)) *
        (∏ i : lowerPathTailIndex N, (2 : ℝ) * lowerPathY N i.1)
      = (N : ℝ) := by
  let g : lowerPathIndex N → ℝ := fun i => (2 : ℝ) * lowerPathY N i
  have hsplit := 𝓚                              (lowerPathZeroIndex N) g
  have htail_prod :
      (∏ i ∈ ({lowerPathZeroIndex N} : Finset (lowerPathIndex N))ᶜ, g i) =
        ∏ i : lowerPathTailIndex N, g i.1 := by
    exact 𝓮                  
      (({lowerPathZeroIndex N} : Finset (lowerPathIndex N))ᶜ)
      (by intro x; simp)
      g
  calc
    (2 * lowerPathY N (lowerPathZeroIndex N)) *
        (∏ i : lowerPathTailIndex N, (2 : ℝ) * lowerPathY N i.1)
        = ∏ i : lowerPathIndex N, (2 : ℝ) * lowerPathY N i := by
          simpa [g, htail_prod] using hsplit.symm
    _ = (N : ℝ) := lowerPathY_dyadic_product_eq hNpos

lemma lowerPathRealPrimeProduct_mul_denominator_eq {N : ℕ}
    (hNpos : 0 < (N : ℝ))
    (hlog : ∀ i : lowerPathTailIndex N,
      𝒜        (lowerPathY N i.1) ≠ 0) :
    lowerPathRealPrimeProduct N * lowerPathRealDenominator N = (N : ℝ) := by
  have htail :
      lowerPathRealPrimeProduct N *
          (∏ i : lowerPathTailIndex N,
            lowerPathDenominatorConstant * 𝒜        (lowerPathY N i.1))
        =
          ∏ i : lowerPathTailIndex N, (2 : ℝ) * lowerPathY N i.1 := by
    unfold lowerPathRealPrimeProduct
    rw [← 𝔜                      ]
    apply 𝓲                 rfl
    intro i _hi
    have hlogi := hlog i
    dsimp [lowerPathDenominatorConstant]
    field_simp [hlogi, dyadicPrimeIntervalConstant_pos.ne']
    ring
  calc
      lowerPathRealPrimeProduct N *
        lowerPathRealDenominator N
        = (2 * lowerPathY N (lowerPathZeroIndex N)) *
            (lowerPathRealPrimeProduct N *
              ∏ i : lowerPathTailIndex N,
                lowerPathDenominatorConstant * 𝒜        (lowerPathY N i.1)) := by
          unfold lowerPathRealDenominator
          ring
    _ = (2 * lowerPathY N (lowerPathZeroIndex N)) *
          ∏ i : lowerPathTailIndex N, (2 : ℝ) * lowerPathY N i.1 := by rw [htail]
    _ = (N : ℝ) := lowerPathY_dyadic_tail_product_eq hNpos

lemma lowerPathRealDenominator_pos {N : ℕ}
    (hlog_pos : ∀ i : lowerPathTailIndex N,
      0 < 𝒜        (lowerPathY N i.1)) :
    0 < lowerPathRealDenominator N := by
  unfold lowerPathRealDenominator
  exact mul_pos
    (mul_pos (by norm_num) (𝒦            _))
    (𝓸               (fun i _hi =>
      mul_pos lowerPathDenominatorConstant_pos (hlog_pos i)))

theorem lowerPathRealDenominator_le_simple_eventually :
    ∀ᶠ N : ℕ in atTop,
      lowerPathRealDenominator N ≤
        (2 * lowerPathY N (lowerPathZeroIndex N)) *
          (lowerPathDenominatorConstant * Zscale N) ^ lowerPathR N := by
  filter_upwards [eventually_lowerPathLogGap_gt_log_two,
      eventually_lowerPathY_zero_ge 64,
      eventually_lowerPathLogScale_le_Zscale,
      eventually_Zscale_pos] with N hgap hY0 hscale_le hZpos
  have hgap_nonneg : 0 ≤ lowerPathLogGap N := by
    exact (𝒱               (by norm_num : (1 : ℝ) ≤ 2)).trans hgap.le
  have hlog_nonneg : ∀ i : lowerPathTailIndex N,
      0 ≤ 𝒜        (lowerPathY N i.1) := by
    intro i
    have hzero_le_i :
        lowerPathY N (lowerPathZeroIndex N) ≤ lowerPathY N i.1 :=
      lowerPathY_le_of_index_le hgap_nonneg (by simp [lowerPathZeroIndex])
    have hY0' : (64 : ℝ) ≤ lowerPathY N (lowerPathZeroIndex N) := by
      simpa [lowerPathZeroIndex] using hY0
    exact (𝒯            (by linarith [hY0'.trans hzero_le_i])).le
  have hprod :
      (∏ i : lowerPathTailIndex N,
          lowerPathDenominatorConstant * 𝒜        (lowerPathY N i.1))
        ≤ (lowerPathDenominatorConstant * Zscale N) ^ lowerPathR N := by
    calc
      (∏ i : lowerPathTailIndex N,
          lowerPathDenominatorConstant * 𝒜        (lowerPathY N i.1))
          ≤ ∏ _i : lowerPathTailIndex N,
              lowerPathDenominatorConstant * Zscale N := by
            exact 𝓌                  
              (fun i _hi => mul_nonneg lowerPathDenominatorConstant_pos.le
                (hlog_nonneg i))
              (fun i _hi => by
                have hlog_eq :
                    𝒜        (lowerPathY N i.1) = lowerPathLogScale N i.1 := by
                  rw [lowerPathY, 𝓛           ]
                rw [hlog_eq]
                exact mul_le_mul_of_nonneg_left (hscale_le i.1)
                  lowerPathDenominatorConstant_pos.le)
      _ = (lowerPathDenominatorConstant * Zscale N) ^ lowerPathR N := by
            rw [𝓙                ]
            have hcard :
                (𝓆           : Finset (lowerPathTailIndex N)).card = lowerPathR N := by
              exact lowerPathTailIndex_card N
            rw [hcard]
  unfold lowerPathRealDenominator
  exact mul_le_mul_of_nonneg_left hprod (by positivity)

theorem lowerPathPrimeInterval_card_lower_bound_eventually :
    ∀ᶠ N : ℕ in atTop,
      ∀ i : lowerPathTailIndex N,
        𝒬         (((1 - lowerPathChebEta) * lowerPathY N i.1) /
            𝒜        (lowerPathY N i.1)) ≤
          (lowerPathPrimeInterval N i.1).card := by
  rcases eventually_atTop.1
      dyadicPrimeInterval_card_lower_bound with
    ⟨Y, hY⟩
  filter_upwards [eventually_lowerPathLogGap_gt_log_two,
      eventually_lowerPathY_zero_ge Y] with N hgap hY0 i
  have hgap_nonneg : 0 ≤ lowerPathLogGap N := by
    exact (𝒱               (by norm_num : (1 : ℝ) ≤ 2)).trans hgap.le
  have hzero_le_i :
      lowerPathY N (lowerPathZeroIndex N) ≤ lowerPathY N i.1 :=
    lowerPathY_le_of_index_le hgap_nonneg (by simp [lowerPathZeroIndex])
  have hY0' : Y ≤ lowerPathY N (lowerPathZeroIndex N) := by
    simpa [lowerPathZeroIndex] using hY0
  simpa [lowerPathPrimeInterval, lowerPath_one_sub_chebEta] using
    hY (lowerPathY N i.1) (hY0'.trans hzero_le_i)

theorem lowerPathChoices_card_ge_prime_floor_product_eventually :
    ∀ᶠ N : ℕ in atTop,
      lowerPathPrimeFloorProduct lowerPathChebEta N ≤
        (lowerPathChoices N).card := by
  filter_upwards [lowerPathPrimeInterval_card_lower_bound_eventually] with N hblock
  rw [lowerPathChoices_card]
  unfold lowerPathPrimeFloorProduct
  exact 𝓌                  
    (fun i _hi => 𝓨           _)
    (fun i _hi => hblock i)

/-- The modulus attached to a source-aligned path choice. -/
noncomputable def lowerPathModulus (N : ℕ) (P : LowerPathPrimeChoice N) : ℕ :=
  lowerPathP0 N * ∏ i : lowerPathTailIndex N, (P i).1

/-- The finite source-aligned lower family of moduli. -/
noncomputable def lowerPathQ (N : ℕ) : Finset ℕ :=
  (lowerPathChoices N).image (lowerPathModulus N)

lemma lowerPathModulus_pos (N : ℕ) (P : LowerPathPrimeChoice N) :
    0 < lowerPathModulus N P := by
  unfold lowerPathModulus
  exact mul_pos (lowerPathP0_pos N) (𝓸               (fun i _hi => by
    have hp : 𝒰         (P i).1 := (mem_dyadicPrimeInterval.1 (P i).2).2.2
    exact hp.pos))

lemma lowerPathRootFactor_le_two_mul_lowerPathY {N : ℕ}
    (hY0 : 1 ≤ lowerPathY N (lowerPathZeroIndex N)) :
    (lowerPathP0 N : ℝ) ≤ 2 * lowerPathY N (lowerPathZeroIndex N) := by
  have hY0_nonneg : 0 ≤ lowerPathY N (lowerPathZeroIndex N) := (𝒦            _).le
  have hfloor :
      ((𝒬         (lowerPathY N (lowerPathZeroIndex N)) : ℕ) : ℝ) ≤
        lowerPathY N (lowerPathZeroIndex N) :=
    𝓈            hY0_nonneg
  rw [lowerPathP0]
  norm_num
  linarith

/-- If the small root scale is at least `1`, every source-aligned path modulus
lies in `[1, N]`. -/
lemma lowerPathModulus_le_N_of_root_scale {N : ℕ} (hNpos : 0 < (N : ℝ))
    (hY0 : 1 ≤ lowerPathY N (lowerPathZeroIndex N)) (P : LowerPathPrimeChoice N) :
    lowerPathModulus N P ≤ N := by
  classical
  have hroot := lowerPathRootFactor_le_two_mul_lowerPathY (N := N) hY0
  have htail :
      ((∏ i : lowerPathTailIndex N, (P i).1 : ℕ) : ℝ) ≤
        ∏ i : lowerPathTailIndex N, (2 : ℝ) * lowerPathY N i.1 := by
    rw [𝔂            ]
    exact 𝓌                  
      (fun i _hi => by positivity)
      (fun i _hi => by
        have hmem : (P i).1 ∈ lowerPathPrimeInterval N i.1 := (P i).2
        have hle_nat : (P i).1 ≤ 𝒬         (2 * lowerPathY N i.1) :=
          (mem_dyadicPrimeInterval.1 hmem).2.1
        have hnonneg : 0 ≤ 2 * lowerPathY N i.1 := by
          exact mul_nonneg (by norm_num) (𝒦            _).le
        exact le_trans (by exact_mod_cast hle_nat)
          (𝓈            hnonneg))
  have hprod_split :
      (2 : ℝ) * lowerPathY N (lowerPathZeroIndex N) *
          (∏ i : lowerPathTailIndex N, (2 : ℝ) * lowerPathY N i.1)
        =
      ∏ i : lowerPathIndex N, (2 : ℝ) * lowerPathY N i := by
    let f : lowerPathIndex N → ℝ := fun i => (2 : ℝ) * lowerPathY N i
    have hsplit := 𝓚                              (lowerPathZeroIndex N) f
    have htail_prod :
        (∏ i ∈ ({lowerPathZeroIndex N} : Finset (lowerPathIndex N))ᶜ, f i) =
          ∏ i : lowerPathTailIndex N, f i.1 := by
      exact 𝓮                  
        (({lowerPathZeroIndex N} : Finset (lowerPathIndex N))ᶜ)
        (by intro x; simp)
        f
    simpa [f, htail_prod] using hsplit.symm
  have hreal :
      (lowerPathModulus N P : ℝ) ≤ (N : ℝ) := by
    rw [lowerPathModulus, Nat.cast_mul]
    calc
      (lowerPathP0 N : ℝ) * ((∏ i : lowerPathTailIndex N, (P i).1 : ℕ) : ℝ)
          ≤ (2 * lowerPathY N (lowerPathZeroIndex N)) *
              (∏ i : lowerPathTailIndex N, (2 : ℝ) * lowerPathY N i.1) := by
            exact mul_le_mul hroot htail (by positivity) (by positivity)
      _ = ∏ i : lowerPathIndex N, (2 : ℝ) * lowerPathY N i := hprod_split
      _ = (N : ℝ) := lowerPathY_dyadic_product_eq hNpos
  exact_mod_cast hreal

lemma lowerPathQ_moduli_in_range_of_root_scale {N : ℕ} (hNpos : 0 < (N : ℝ))
    (hY0 : 1 ≤ lowerPathY N (lowerPathZeroIndex N)) :
    ∀ q ∈ lowerPathQ N, 1 ≤ q ∧ q ≤ N := by
  intro q hq
  rcases 𝓵.1                hq with ⟨P, _hP, rfl⟩
  exact ⟨lowerPathModulus_pos N P, lowerPathModulus_le_N_of_root_scale hNpos hY0 P⟩

/- ## Eventual separation and root coprimality -/

/-- The source-aligned path prime blocks are eventually pairwise disjoint. -/
theorem lowerPathPrimeIntervals_pairwise_disjoint :
    ∀ᶠ N : ℕ in atTop,
      ∀ i j : lowerPathIndex N, i ≠ j →
        Disjoint (lowerPathPrimeInterval N i) (lowerPathPrimeInterval N j) := by
  filter_upwards [eventually_lowerPathLogGap_gt_log_two] with N hgap
  intro i j hij
  have hijval : i.1 ≠ j.1 := by
    intro h
    exact hij (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hijval with hlt | hgt
  · have hsep : 2 * lowerPathY N i < lowerPathY N j :=
      lowerPathY_dyadic_lt_of_lt_index hgap hlt
    have hfloor : 𝒬         (2 * lowerPathY N i) ≤ 𝒬         (lowerPathY N j) :=
      𝔁              hsep.le
    have hIoc :
        Disjoint
          (𝒴          (𝒬         (lowerPathY N i))
            (𝒬         (2 * lowerPathY N i)))
          (𝒴          (𝒬         (lowerPathY N j))
            (𝒬         (2 * lowerPathY N j))) :=
      𝓥                             hfloor
    simpa [lowerPathPrimeInterval, dyadicPrimeInterval] using
      (𝓣                             (p := 𝒰        ) (q := 𝒰        ) hIoc)
  · have hsep : 2 * lowerPathY N j < lowerPathY N i :=
      lowerPathY_dyadic_lt_of_lt_index hgap hgt
    have hfloor : 𝒬         (2 * lowerPathY N j) ≤ 𝒬         (lowerPathY N i) :=
      𝔁              hsep.le
    have hIoc :
        Disjoint
          (𝒴          (𝒬         (lowerPathY N j))
            (𝒬         (2 * lowerPathY N j)))
          (𝒴          (𝒬         (lowerPathY N i))
            (𝒬         (2 * lowerPathY N i))) :=
      𝓥                             hfloor
    simpa [lowerPathPrimeInterval, dyadicPrimeInterval, disjoint_comm] using
      (𝓣                             (p := 𝒰        ) (q := 𝒰        ) hIoc)

lemma lowerPathDyadicPrimeInterval_card_le_primeCounting (y : ℝ) :
    (dyadicPrimeInterval y).card ≤ 𝓢                 (𝒬         (2 * y)) := by
  classical
  have hsub :
      dyadicPrimeInterval y ⊆
        (𝒹            (𝒬         (2 * y) + 1)).filter 𝒰         := by
    intro p hp
    rw [𝒪                , 𝓐               ]
    have hp' := mem_dyadicPrimeInterval.1 hp
    exact ⟨Nat.lt_succ_of_le hp'.2.1, hp'.2.2⟩
  have hcard := 𝓃                   hsub
  simpa [𝓢                , Nat.primeCounting',
    Nat.count_eq_card_filter_range] using hcard

lemma lowerPathPrimeInterval_adjacent_card_le_floor_prev_eventually :
    ∀ᶠ N : ℕ in atTop,
      ∀ i j : lowerPathIndex N, j.1 = i.1 + 1 →
        (lowerPathPrimeInterval N j).card ≤ 𝒬         (lowerPathY N i) := by
  classical
  let B : ℝ := (𝒜        4 + 1) * 2
  have hBpos : 0 < B := by
    dsimp [B]
    have hlog4pos : 0 < 𝒜        4 := 𝒯            (by norm_num : (1 : ℝ) < 4)
    positivity
  rcases eventually_atTop.1
      (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one) with
    ⟨X, hcheb⟩
  filter_upwards [eventually_lowerPathLogGap_gt_log_two,
      eventually_lowerPath_adjacent_ratio_le_logscale_zero B,
      eventually_lowerPath_adjacent_ratio_le_logscale_zero (𝒜        (max X 1))] with
    N hgap_gt hratioB hratioX
  intro i j hij
  have hgap_nonneg : 0 ≤ lowerPathLogGap N := by
    have hlog_two_nonneg : 0 ≤ 𝒜        2 :=
      𝒱               (by norm_num : (1 : ℝ) ≤ 2)
    exact hlog_two_nonneg.trans hgap_gt.le
  have hexpgap_ge_one : 1 ≤ 𝒞        (lowerPathLogGap N) := by
    rw [← 𝔀            ]
    exact 𝓀.2               hgap_nonneg
  have hzero_le_j_scale :
      lowerPathLogScale N (lowerPathZeroIndex N) ≤ lowerPathLogScale N j :=
    lowerPathLogScale_le_of_index_le hgap_nonneg (by simp [lowerPathZeroIndex])
  have hzero_le_j :
      lowerPathY N (lowerPathZeroIndex N) ≤ lowerPathY N j :=
    lowerPathY_le_of_index_le hgap_nonneg (by simp [lowerPathZeroIndex])
  have hYj_eq :
      lowerPathY N j = lowerPathY N i * 𝒞        (lowerPathLogGap N) :=
    lowerPathY_adjacent_eq_mul_exp_gap hij
  have hlog_max_nonneg : 0 ≤ 𝒜        (max X 1) :=
    𝒱               (le_max_right X 1)
  have hlogmax_le_scale0 :
      𝒜        (max X 1) ≤ lowerPathLogScale N (lowerPathZeroIndex N) := by
    calc
      𝒜        (max X 1)
          ≤ 𝒜        (max X 1) * 𝒞        (lowerPathLogGap N) := by
            exact le_mul_of_one_le_right hlog_max_nonneg hexpgap_ge_one
      _ ≤ lowerPathLogScale N (lowerPathZeroIndex N) := hratioX
  have hmax_pos : 0 < max X 1 :=
    lt_of_lt_of_le zero_lt_one (le_max_right X 1)
  have hmax_le_Y0 : max X 1 ≤ lowerPathY N (lowerPathZeroIndex N) := by
    rw [lowerPathY]
    exact (𝓔                      hmax_pos).1 hlogmax_le_scale0
  have hX_le_arg : X ≤ 2 * lowerPathY N j := by
    have hX_le_j : X ≤ lowerPathY N j :=
      (le_max_left X 1).trans (hmax_le_Y0.trans hzero_le_j)
    have hj_nonneg : 0 ≤ lowerPathY N j := (𝒦            _).le
    nlinarith
  have hcheb_arg := hcheb (2 * lowerPathY N j) hX_le_arg
  have hcard_pc :
      ((lowerPathPrimeInterval N j).card : ℝ) ≤
        (𝓢                 (𝒬         (2 * lowerPathY N j)) : ℝ) := by
    exact_mod_cast lowerPathDyadicPrimeInterval_card_le_primeCounting (lowerPathY N j)
  have hlog_arg_eq :
      𝒜        (2 * lowerPathY N j) =
        𝒜        2 + lowerPathLogScale N j := by
    rw [lowerPathY, 𝒾            (by norm_num : (2 : ℝ) ≠ 0) (𝓺                _),
      𝓛           ]
  have hlog_arg_ge_Bexp :
      B * 𝒞        (lowerPathLogGap N) ≤ 𝒜        (2 * lowerPathY N j) := by
    calc
      B * 𝒞        (lowerPathLogGap N)
          ≤ lowerPathLogScale N (lowerPathZeroIndex N) := hratioB
      _ ≤ lowerPathLogScale N j := hzero_le_j_scale
      _ ≤ 𝒜        (2 * lowerPathY N j) := by
            rw [hlog_arg_eq]
            have hlog_two_nonneg : 0 ≤ 𝒜        2 :=
              𝒱               (by norm_num : (1 : ℝ) ≤ 2)
            linarith
  have hlog_arg_pos : 0 < 𝒜        (2 * lowerPathY N j) :=
    (mul_pos hBpos (𝒦            _)).trans_le hlog_arg_ge_Bexp
  have hnum_eq :
      (𝒜        4 + 1) * (2 * lowerPathY N j) =
        (B * 𝒞        (lowerPathLogGap N)) * lowerPathY N i := by
    rw [hYj_eq]
    dsimp [B]
    ring
  have hquot_le :
      (𝒜        4 + 1) * (2 * lowerPathY N j) / 𝒜        (2 * lowerPathY N j)
        ≤ lowerPathY N i := by
    rw [div_le_iff₀ hlog_arg_pos]
    have hi_nonneg : 0 ≤ lowerPathY N i := (𝒦            _).le
    calc
      (𝒜        4 + 1) * (2 * lowerPathY N j)
          = (B * 𝒞        (lowerPathLogGap N)) * lowerPathY N i := hnum_eq
      _ ≤ 𝒜        (2 * lowerPathY N j) * lowerPathY N i := by
            exact mul_le_mul_of_nonneg_right hlog_arg_ge_Bexp hi_nonneg
      _ = lowerPathY N i * 𝒜        (2 * lowerPathY N j) := by ring
  have hcard_real : ((lowerPathPrimeInterval N j).card : ℝ) ≤ lowerPathY N i := by
    exact hcard_pc.trans (hcheb_arg.trans hquot_le)
  exact 𝓠            hcard_real

/-- Unique factorization plus disjoint source-aligned prime blocks makes the
path modulus map injective. -/
theorem lowerPathModulus_injective_eventually :
    ∀ᶠ N : ℕ in atTop,
      𝔇         (lowerPathModulus N)
        (↑(lowerPathChoices N) : Set (LowerPathPrimeChoice N)) := by
  filter_upwards [lowerPathPrimeIntervals_pairwise_disjoint] with N hdisj
  intro P _hP P' _hP' heq
  have htail_eq :
      (∏ i : lowerPathTailIndex N, (P i).1) =
        ∏ i : lowerPathTailIndex N, (P' i).1 := by
    have hp0 : lowerPathP0 N ≠ 0 := (lowerPathP0_pos N).ne'
    exact mul_left_cancel₀ hp0 (by simpa [lowerPathModulus] using heq)
  funext i
  apply Subtype.ext
  let p : ℕ := (P i).1
  have hpPrime : 𝒰         p := (mem_dyadicPrimeInterval.1 (P i).2).2.2
  have hp_dvd_left : p ∣ ∏ k : lowerPathTailIndex N, (P k).1 := by
    unfold p
    exact 𝓑                     
      (fun k : lowerPathTailIndex N => (P k).1) (𝓒               i)
  have hp_dvd_prod : p ∣ ∏ k : lowerPathTailIndex N, (P' k).1 := by
    rwa [htail_eq] at hp_dvd_left
  rcases (hpPrime.prime.dvd_finset_prod_iff (S := 𝓆          )
      (fun k : lowerPathTailIndex N => (P' k).1)).1 hp_dvd_prod with
    ⟨j, _hj, hp_dvd_pj⟩
  have hpjPrime : 𝒰         (P' j).1 := (mem_dyadicPrimeInterval.1 (P' j).2).2.2
  have hp_eq_pj : p = (P' j).1 :=
    (Nat.prime_dvd_prime_iff_eq hpPrime hpjPrime).1 hp_dvd_pj
  have hji : j = i := by
    by_contra hne
    have hne' : i.1 ≠ j.1 := by
      intro h
      exact hne (Subtype.ext h.symm)
    have hp_mem_i : p ∈ lowerPathPrimeInterval N i.1 := (P i).2
    have hp_mem_j : p ∈ lowerPathPrimeInterval N j.1 := by
      simp [p, hp_eq_pj, (P' j).2]
    exact 𝓗.1                    (hdisj i.1 j.1 hne') hp_mem_i hp_mem_j
  subst hji
  simpa [p] using hp_eq_pj

lemma lowerPathQ_card_eq_lowerPathChoices_card_of_injective {N : ℕ}
    (hinj : 𝔇         (lowerPathModulus N)
      (↑(lowerPathChoices N) : Set (LowerPathPrimeChoice N))) :
    (lowerPathQ N).card = (lowerPathChoices N).card := by
  simpa [lowerPathQ] using 𝔤                          (s := lowerPathChoices N)
    (f := lowerPathModulus N) hinj

theorem lowerPathQ_card_ge_prime_floor_product_eventually :
    ∀ᶠ N : ℕ in atTop,
      lowerPathPrimeFloorProduct lowerPathChebEta N ≤ (lowerPathQ N).card := by
  filter_upwards [lowerPathModulus_injective_eventually,
      lowerPathChoices_card_ge_prime_floor_product_eventually] with
    N hinj hchoices
  rwa [lowerPathQ_card_eq_lowerPathChoices_card_of_injective hinj]

lemma lowerPath_root_coprime_tail_prime {N : ℕ}
    (hgap : 𝒜        2 < lowerPathLogGap N)
    (hY0 : 1 ≤ lowerPathY N (lowerPathZeroIndex N))
    (i : lowerPathTailIndex N) (p : ℕ)
    (hp : p ∈ lowerPathPrimeInterval N i.1) :
    𝓋           (lowerPathP0 N) p := by
  have hroot_le :
      (lowerPathP0 N : ℝ) ≤ 2 * lowerPathY N (lowerPathZeroIndex N) :=
    lowerPathRootFactor_le_two_mul_lowerPathY hY0
  have hi_pos : 0 < i.1.1 := by
    by_contra hnot
    have hzero : i.1.1 = 0 := Nat.eq_zero_of_not_pos hnot
    exact i.2 (Fin.ext hzero)
  have hsep :
      2 * lowerPathY N (lowerPathZeroIndex N) < lowerPathY N i.1 :=
    lowerPathY_dyadic_lt_of_lt_index hgap (by
      simpa [lowerPathZeroIndex] using hi_pos)
  have hp_floor : 𝒬         (lowerPathY N i.1) < p := by
    exact (mem_dyadicPrimeInterval.1 hp).1
  have hy_lt_p : lowerPathY N i.1 < (p : ℝ) := by
    have hy_floor : lowerPathY N i.1 < (𝒬         (lowerPathY N i.1) : ℝ) + 1 :=
      𝓂                    (lowerPathY N i.1)
    have hfloor_succ_le : 𝒬         (lowerPathY N i.1) + 1 ≤ p :=
      Nat.succ_le_of_lt hp_floor
    exact hy_floor.trans_le (by exact_mod_cast hfloor_succ_le)
  have hp0_lt_p_real : (lowerPathP0 N : ℝ) < (p : ℝ) :=
    hroot_le.trans_lt (hsep.trans hy_lt_p)
  have hp0_lt_p : lowerPathP0 N < p := by
    exact_mod_cast hp0_lt_p_real
  have hpprime : 𝒰         p := (mem_dyadicPrimeInterval.1 hp).2.2
  exact (Nat.coprime_of_lt_prime (lowerPathP0_pos N).ne' hp0_lt_p hpprime).symm

theorem lowerPath_root_coprime_tail_prime_eventually :
    ∀ᶠ N : ℕ in atTop,
      ∀ i : lowerPathTailIndex N, ∀ p : ℕ,
        p ∈ lowerPathPrimeInterval N i.1 →
          𝓋           (lowerPathP0 N) p := by
  filter_upwards [eventually_lowerPathLogGap_gt_log_two,
      eventually_lowerPathY_zero_ge_one] with N hgap hY0 i p hp
  exact lowerPath_root_coprime_tail_prime hgap hY0 i p hp

/- ## CRT modulus skeleton -/

/-- The common root or one selected tail prime, used as a CRT modulus. -/
abbrev lowerPathCRTIndex (N : ℕ) : Type :=
  Option (Fin (lowerPathR N))

/-- CRT modulus attached to a root/tail coordinate. -/
noncomputable def lowerPathCRTModulus (N : ℕ) (P : LowerPathPrimeChoice N) :
    lowerPathCRTIndex N → ℕ
  | none => lowerPathP0 N
  | some k => (P (lowerPathTailBlock N k)).1

lemma lowerPathCRTModulus_ne_zero (N : ℕ) (P : LowerPathPrimeChoice N)
    (i : lowerPathCRTIndex N) :
    lowerPathCRTModulus N P i ≠ 0 := by
  cases i with
  | none => exact (lowerPathP0_pos N).ne'
  | some k =>
      have hp : 𝒰         (P (lowerPathTailBlock N k)).1 :=
        (mem_dyadicPrimeInterval.1 (P (lowerPathTailBlock N k)).2).2.2
      exact hp.ne_zero

lemma lowerPathCRTModulus_dvd_lowerPathModulus (N : ℕ) (P : LowerPathPrimeChoice N)
    (i : lowerPathCRTIndex N) :
    lowerPathCRTModulus N P i ∣ lowerPathModulus N P := by
  cases i with
  | none =>
      rw [lowerPathCRTModulus, lowerPathModulus]
      exact dvd_mul_right _ _
  | some k =>
      rw [lowerPathCRTModulus, lowerPathModulus]
      exact dvd_mul_of_dvd_right
        (𝓑                      (fun i : lowerPathTailIndex N => (P i).1)
          (𝓒               (lowerPathTailBlock N k)))
        (lowerPathP0 N)

lemma lowerPathCRTModuli_pairwise_coprime {N : ℕ}
    (P : LowerPathPrimeChoice N)
    (hroot : ∀ i : lowerPathTailIndex N, 𝓋           (lowerPathP0 N) (P i).1)
    (hdisj : ∀ i j : lowerPathIndex N, i ≠ j →
      Disjoint (lowerPathPrimeInterval N i) (lowerPathPrimeInterval N j)) :
    𝔃            (↑(𝓆           : Finset (lowerPathCRTIndex N)) :
      Set (lowerPathCRTIndex N))
      (fun i j => 𝓋           (lowerPathCRTModulus N P i)
        (lowerPathCRTModulus N P j)) := by
  intro i _hi j _hj hij
  cases i with
  | none =>
      cases j with
      | none => exact False.elim (hij rfl)
      | some k =>
          exact hroot (lowerPathTailBlock N k)
  | some k =>
      cases j with
      | none =>
          exact (hroot (lowerPathTailBlock N k)).symm
      | some l =>
          have hkl : k ≠ l := by
            intro h
            exact hij (by simp [h])
          have hblock_ne :
              (lowerPathTailBlock N k).1 ≠ (lowerPathTailBlock N l).1 := by
            intro hblock
            apply hkl
            apply Fin.ext
            have hval := congrArg Fin.val hblock
            simp [lowerPathTailBlock, Fin.val_succ] at hval
            omega
          have hp : 𝒰         (P (lowerPathTailBlock N k)).1 :=
            (mem_dyadicPrimeInterval.1 (P (lowerPathTailBlock N k)).2).2.2
          have hq : 𝒰         (P (lowerPathTailBlock N l)).1 :=
            (mem_dyadicPrimeInterval.1 (P (lowerPathTailBlock N l)).2).2.2
          have hpq_ne : (P (lowerPathTailBlock N k)).1 ≠
              (P (lowerPathTailBlock N l)).1 := by
            intro hpq
            have hmem_l :
                (P (lowerPathTailBlock N k)).1 ∈
                  lowerPathPrimeInterval N (lowerPathTailBlock N l).1 := by
              simp [hpq, (P (lowerPathTailBlock N l)).2]
            exact 𝓗.1                   
              (hdisj (lowerPathTailBlock N k).1 (lowerPathTailBlock N l).1 hblock_ne)
              (P (lowerPathTailBlock N k)).2 hmem_l
          exact (Nat.coprime_primes hp hq).2 hpq_ne

/- ## CRT targets and residues -/

/-- Finite CRT in the integer `Int.ModEq` form used for path residue
assignments.  This local copy keeps the path scaffold independent of the old
`LowerConstruction.lean` file. -/
theorem lowerPath_int_modEq_crt_finset_exists {ι : Type*}
    (s : Finset ι) (m : ι → ℕ) (b : ι → ℤ)
    (hm : ∀ i ∈ s, m i ≠ 0)
    (hcop : 𝔃            (↑s : Set ι)
      (fun i j => 𝓋           (m i) (m j))) :
    ∃ a : ℤ, ∀ i ∈ s, a ≡ b i [ZMOD (m i : ℤ)] := by
  classical
  set aN : ι → ℕ := fun i => ((b i) % (m i : ℤ)).toNat with haN
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset aN m s hm hcop
  refine ⟨(k : ℤ), ?_⟩
  intro i hi
  have hm_ne : m i ≠ 0 := hm i hi
  have hm_int_ne : (m i : ℤ) ≠ 0 := by exact_mod_cast hm_ne
  have hmod_nonneg : 0 ≤ (b i) % (m i : ℤ) := Int.emod_nonneg _ hm_int_ne
  have h_aN_eq : (aN i : ℤ) = (b i) % (m i : ℤ) := by
    simp [haN, Int.toNat_of_nonneg hmod_nonneg]
  have hk_nat : k ≡ aN i [MOD m i] := hk i hi
  have hk_int : (k : ℤ) ≡ (aN i : ℤ) [ZMOD ((m i : ℕ) : ℤ)] :=
    𝓯.mpr                     hk_nat
  have h_aN_modEq_b : (aN i : ℤ) ≡ b i [ZMOD (m i : ℤ)] := by
    rw [h_aN_eq]
    exact (Int.emod_emod_of_dvd (b i) dvd_rfl :
      (b i) % (m i : ℤ) % (m i : ℤ) = b i % (m i : ℤ))
  exact hk_int.trans h_aN_modEq_b

/-- Encode an element of a finite set into a natural residue below `m`,
assuming the set has at most `m` elements. -/
noncomputable def lowerPathFinsetCode (s : Finset ℕ) (m : ℕ) (h : s.card ≤ m)
    (x : {n : ℕ // n ∈ s}) : ℕ :=
  (Fin.castLE h ((𝓊               s) x)).1

lemma lowerPathFinsetCode_lt (s : Finset ℕ) (m : ℕ) (h : s.card ≤ m)
    (x : {n : ℕ // n ∈ s}) :
    lowerPathFinsetCode s m h x < m :=
  (Fin.castLE h ((𝓊               s) x)).2

lemma lowerPathFinsetCode_injective (s : Finset ℕ) (m : ℕ) (h : s.card ≤ m) :
    𝓭                  (lowerPathFinsetCode s m h) := by
  intro x y hxy
  have hfin :
      Fin.castLE h ((𝓊               s) x) =
        Fin.castLE h ((𝓊               s) y) :=
    Fin.ext hxy
  exact (𝓊               s).injective (Fin.castLE_injective h hfin)

lemma lowerPath_nat_eq_of_int_modEq_of_lt {m a b : ℕ}
    (ha : a < m) (hb : b < m)
    (h : (a : ℤ) ≡ (b : ℤ) [ZMOD (m : ℤ)]) :
    a = b := by
  exact Nat.ModEq.eq_of_lt_of_lt (𝓯.mp                     h) ha hb

/-- Capacity hypotheses needed by the source-aligned path CRT tree.  These are
the finite targets eventually supplied by prime-counting upper bounds and the
path scale separation. -/
structure LowerPathEncodingCapacity (N : ℕ) : Prop where
  root :
    ∀ hR : 0 < lowerPathR N,
      (lowerPathPrimeInterval N (lowerPathTailBlock N ⟨0, hR⟩).1).card ≤
        lowerPathP0 N
  next :
    ∀ k : Fin (lowerPathR N), ∀ hnext : k.1 + 1 < lowerPathR N,
      ∀ p : ℕ, p ∈ lowerPathPrimeInterval N (lowerPathTailBlock N k).1 →
        (lowerPathPrimeInterval N (lowerPathTailBlock N ⟨k.1 + 1, hnext⟩).1).card ≤
          p
  root_coprime :
    ∀ i : lowerPathTailIndex N, ∀ p : ℕ,
      p ∈ lowerPathPrimeInterval N i.1 →
        𝓋           (lowerPathP0 N) p

lemma lowerPathEncodingCapacity_of_adjacent_card_le {N : ℕ}
    (hadj : ∀ i j : lowerPathIndex N, j.1 = i.1 + 1 →
      (lowerPathPrimeInterval N j).card ≤ 𝒬         (lowerPathY N i))
    (hrootcop : ∀ i : lowerPathTailIndex N, ∀ p : ℕ,
      p ∈ lowerPathPrimeInterval N i.1 →
        𝓋           (lowerPathP0 N) p) :
    LowerPathEncodingCapacity N := by
  constructor
  · intro hR
    have hidx :
        ((lowerPathTailBlock N ⟨0, hR⟩).1).1 =
          (lowerPathZeroIndex N).1 + 1 := by
      simp [lowerPathTailBlock, lowerPathZeroIndex]
    have hcard := hadj (lowerPathZeroIndex N) (lowerPathTailBlock N ⟨0, hR⟩).1 hidx
    exact hcard.trans (by simp [lowerPathP0])
  · intro k hnext p hp
    have hidx :
        ((lowerPathTailBlock N ⟨k.1 + 1, hnext⟩).1).1 =
          ((lowerPathTailBlock N k).1).1 + 1 := by
      simp [lowerPathTailBlock, Fin.val_succ]
    have hcard := hadj (lowerPathTailBlock N k).1
      (lowerPathTailBlock N ⟨k.1 + 1, hnext⟩).1 hidx
    have hp_floor :
        𝒬         (lowerPathY N (lowerPathTailBlock N k).1) < p :=
      (mem_dyadicPrimeInterval.1 hp).1
    exact hcard.trans (Nat.le_of_lt hp_floor)
  · exact hrootcop

noncomputable def lowerPathRootCode (N : ℕ) (hcap : LowerPathEncodingCapacity N)
    (P : LowerPathPrimeChoice N) : ℕ :=
  if hR : 0 < lowerPathR N then
    lowerPathFinsetCode
      (lowerPathPrimeInterval N (lowerPathTailBlock N ⟨0, hR⟩).1)
      (lowerPathP0 N) (hcap.root hR) (P (lowerPathTailBlock N ⟨0, hR⟩))
  else
    0

noncomputable def lowerPathStepCode (N : ℕ) (hcap : LowerPathEncodingCapacity N)
    (P : LowerPathPrimeChoice N) (k : Fin (lowerPathR N)) : ℕ :=
  if hnext : k.1 + 1 < lowerPathR N then
    lowerPathFinsetCode
      (lowerPathPrimeInterval N (lowerPathTailBlock N ⟨k.1 + 1, hnext⟩).1)
      (P (lowerPathTailBlock N k)).1
      (hcap.next k hnext (P (lowerPathTailBlock N k)).1
        (P (lowerPathTailBlock N k)).2)
      (P (lowerPathTailBlock N ⟨k.1 + 1, hnext⟩))
  else
    0

noncomputable def lowerPathCRTTarget (N : ℕ) (hcap : LowerPathEncodingCapacity N)
    (P : LowerPathPrimeChoice N) : lowerPathCRTIndex N → ℤ
  | none => lowerPathRootCode N hcap P
  | some k => lowerPathStepCode N hcap P k

noncomputable def lowerPathResidueForChoice {N : ℕ}
    (hcap : LowerPathEncodingCapacity N)
    (hdisj : ∀ i j : lowerPathIndex N, i ≠ j →
      Disjoint (lowerPathPrimeInterval N i) (lowerPathPrimeInterval N j))
    (P : LowerPathPrimeChoice N) : ℤ :=
  Classical.choose (lowerPath_int_modEq_crt_finset_exists
    (s := (𝓆           : Finset (lowerPathCRTIndex N)))
    (m := lowerPathCRTModulus N P)
    (b := lowerPathCRTTarget N hcap P)
    (by intro i _hi; exact lowerPathCRTModulus_ne_zero N P i)
    (lowerPathCRTModuli_pairwise_coprime P
      (fun i => hcap.root_coprime i (P i).1 (P i).2) hdisj))

lemma lowerPathResidueForChoice_spec {N : ℕ}
    (hcap : LowerPathEncodingCapacity N)
    (hdisj : ∀ i j : lowerPathIndex N, i ≠ j →
      Disjoint (lowerPathPrimeInterval N i) (lowerPathPrimeInterval N j))
    (P : LowerPathPrimeChoice N) (i : lowerPathCRTIndex N) :
    lowerPathResidueForChoice hcap hdisj P ≡
      lowerPathCRTTarget N hcap P i [ZMOD (lowerPathCRTModulus N P i : ℤ)] :=
  Classical.choose_spec (lowerPath_int_modEq_crt_finset_exists
    (s := (𝓆           : Finset (lowerPathCRTIndex N)))
    (m := lowerPathCRTModulus N P)
    (b := lowerPathCRTTarget N hcap P)
    (by intro i _hi; exact lowerPathCRTModulus_ne_zero N P i)
    (lowerPathCRTModuli_pairwise_coprime P
      (fun i => hcap.root_coprime i (P i).1 (P i).2) hdisj)) i (𝓒               i)

/-- A canonical preimage choice for a modulus in `lowerPathQ`. -/
lemma lowerPathChoiceOfQ_exists (N : ℕ) (q : {q : ℕ // q ∈ lowerPathQ N}) :
    ∃ P ∈ lowerPathChoices N, lowerPathModulus N P = q.1 := by
  have hq : q.1 ∈ lowerPathQ N := q.2
  change q.1 ∈ (lowerPathChoices N).image (lowerPathModulus N) at hq
  exact 𝓵.1                hq

noncomputable def lowerPathChoiceOfQ (N : ℕ) (q : {q : ℕ // q ∈ lowerPathQ N}) :
    LowerPathPrimeChoice N :=
  Classical.choose (lowerPathChoiceOfQ_exists N q)

lemma lowerPathChoiceOfQ_modulus (N : ℕ) (q : {q : ℕ // q ∈ lowerPathQ N}) :
    lowerPathModulus N (lowerPathChoiceOfQ N q) = q.1 :=
  (Classical.choose_spec (lowerPathChoiceOfQ_exists N q)).2

noncomputable def lowerPathResidueAssignment {N : ℕ}
    (hcap : LowerPathEncodingCapacity N)
    (hdisj : ∀ i j : lowerPathIndex N, i ≠ j →
      Disjoint (lowerPathPrimeInterval N i) (lowerPathPrimeInterval N j)) :
    ℕ → ℤ :=
  fun q => if h : q ∈ lowerPathQ N then
    lowerPathResidueForChoice hcap hdisj (lowerPathChoiceOfQ N ⟨q, h⟩) else 0

lemma lowerPathResidueAssignment_modEq_target {N : ℕ}
    (hcap : LowerPathEncodingCapacity N)
    (hdisj : ∀ i j : lowerPathIndex N, i ≠ j →
      Disjoint (lowerPathPrimeInterval N i) (lowerPathPrimeInterval N j))
    (q : {q : ℕ // q ∈ lowerPathQ N}) (i : lowerPathCRTIndex N) {n : ℤ}
    (hn : n ≡ lowerPathResidueAssignment hcap hdisj q.1 [ZMOD q.1]) :
    n ≡ lowerPathCRTTarget N hcap (lowerPathChoiceOfQ N q) i
      [ZMOD (lowerPathCRTModulus N (lowerPathChoiceOfQ N q) i : ℤ)] := by
  have hnq :
      n ≡ lowerPathResidueForChoice hcap hdisj (lowerPathChoiceOfQ N q)
        [ZMOD (q.1 : ℤ)] := by
    simpa [lowerPathResidueAssignment, q.2] using hn
  have hn_lower :
      n ≡ lowerPathResidueForChoice hcap hdisj (lowerPathChoiceOfQ N q)
        [ZMOD (lowerPathModulus N (lowerPathChoiceOfQ N q) : ℤ)] := by
    simpa [lowerPathChoiceOfQ_modulus N q] using hnq
  have hdivNat :
      lowerPathCRTModulus N (lowerPathChoiceOfQ N q) i ∣
        lowerPathModulus N (lowerPathChoiceOfQ N q) :=
    lowerPathCRTModulus_dvd_lowerPathModulus N (lowerPathChoiceOfQ N q) i
  have hdivInt :
      (lowerPathCRTModulus N (lowerPathChoiceOfQ N q) i : ℤ) ∣
        (lowerPathModulus N (lowerPathChoiceOfQ N q) : ℤ) := by
    exact_mod_cast hdivNat
  exact (Int.ModEq.of_dvd hdivInt hn_lower).trans
    (lowerPathResidueForChoice_spec hcap hdisj (lowerPathChoiceOfQ N q) i)

lemma lowerPathRootCode_eq_of_modEq {N : ℕ} (hcap : LowerPathEncodingCapacity N)
    (P P' : LowerPathPrimeChoice N) (hR : 0 < lowerPathR N)
    (hmod : (lowerPathRootCode N hcap P : ℤ) ≡
      (lowerPathRootCode N hcap P' : ℤ) [ZMOD (lowerPathP0 N : ℤ)]) :
    P (lowerPathTailBlock N ⟨0, hR⟩) = P' (lowerPathTailBlock N ⟨0, hR⟩) := by
  let s := lowerPathPrimeInterval N (lowerPathTailBlock N ⟨0, hR⟩).1
  let m := lowerPathP0 N
  let hcard := hcap.root hR
  have hltP :
      lowerPathRootCode N hcap P < lowerPathP0 N := by
    simpa [lowerPathRootCode, hR, s, m, hcard] using
      lowerPathFinsetCode_lt s m hcard (P (lowerPathTailBlock N ⟨0, hR⟩))
  have hltP' :
      lowerPathRootCode N hcap P' < lowerPathP0 N := by
    simpa [lowerPathRootCode, hR, s, m, hcard] using
      lowerPathFinsetCode_lt s m hcard (P' (lowerPathTailBlock N ⟨0, hR⟩))
  have hcode_eq : lowerPathRootCode N hcap P = lowerPathRootCode N hcap P' :=
    lowerPath_nat_eq_of_int_modEq_of_lt hltP hltP' hmod
  have hcode_eq' :
      lowerPathFinsetCode s m hcard (P (lowerPathTailBlock N ⟨0, hR⟩)) =
        lowerPathFinsetCode s m hcard (P' (lowerPathTailBlock N ⟨0, hR⟩)) := by
    simpa [lowerPathRootCode, hR, s, m, hcard] using hcode_eq
  exact lowerPathFinsetCode_injective s m hcard hcode_eq'

lemma lowerPathStepCode_eq_of_modEq {N : ℕ} (hcap : LowerPathEncodingCapacity N)
    (P P' : LowerPathPrimeChoice N) (k : Fin (lowerPathR N))
    (hnext : k.1 + 1 < lowerPathR N)
    (hprev : P (lowerPathTailBlock N k) = P' (lowerPathTailBlock N k))
    (hmod : (lowerPathStepCode N hcap P k : ℤ) ≡
      (lowerPathStepCode N hcap P' k : ℤ)
        [ZMOD ((P (lowerPathTailBlock N k)).1 : ℤ)]) :
    P (lowerPathTailBlock N ⟨k.1 + 1, hnext⟩) =
      P' (lowerPathTailBlock N ⟨k.1 + 1, hnext⟩) := by
  let s := lowerPathPrimeInterval N (lowerPathTailBlock N ⟨k.1 + 1, hnext⟩).1
  let m := (P (lowerPathTailBlock N k)).1
  let hcard :=
    hcap.next k hnext (P (lowerPathTailBlock N k)).1 (P (lowerPathTailBlock N k)).2
  have hltP :
      lowerPathStepCode N hcap P k < (P (lowerPathTailBlock N k)).1 := by
    simpa [lowerPathStepCode, hnext, s, m, hcard] using
      lowerPathFinsetCode_lt s m hcard
        (P (lowerPathTailBlock N ⟨k.1 + 1, hnext⟩))
  have hltP' :
      lowerPathStepCode N hcap P' k < (P (lowerPathTailBlock N k)).1 := by
    have hcard' :=
      hcap.next k hnext (P' (lowerPathTailBlock N k)).1 (P' (lowerPathTailBlock N k)).2
    have hlt' :
        lowerPathStepCode N hcap P' k < (P' (lowerPathTailBlock N k)).1 := by
      simpa [lowerPathStepCode, hnext] using
        lowerPathFinsetCode_lt s (P' (lowerPathTailBlock N k)).1 hcard'
          (P' (lowerPathTailBlock N ⟨k.1 + 1, hnext⟩))
    simpa [hprev] using hlt'
  have hcode_eq : lowerPathStepCode N hcap P k = lowerPathStepCode N hcap P' k :=
    lowerPath_nat_eq_of_int_modEq_of_lt hltP hltP' hmod
  have hcode_eq' :
      lowerPathFinsetCode s m hcard
          (P (lowerPathTailBlock N ⟨k.1 + 1, hnext⟩)) =
        lowerPathFinsetCode s m hcard
          (P' (lowerPathTailBlock N ⟨k.1 + 1, hnext⟩)) := by
    simpa [lowerPathStepCode, hnext, s, m, hcard, hprev] using hcode_eq
  exact lowerPathFinsetCode_injective s m hcard hcode_eq'

lemma lowerPathResidueAssignment_pairwise_disjoint_of_capacity {N : ℕ}
    (hcap : LowerPathEncodingCapacity N)
    (hdisj : ∀ i j : lowerPathIndex N, i ≠ j →
      Disjoint (lowerPathPrimeInterval N i) (lowerPathPrimeInterval N j)) :
    ∀ n ∈ lowerPathQ N, ∀ n' ∈ lowerPathQ N, n ≠ n' → ¬ ∃ x : ℤ,
      x ≡ lowerPathResidueAssignment hcap hdisj n [ZMOD n] ∧
        x ≡ lowerPathResidueAssignment hcap hdisj n' [ZMOD n'] := by
  rintro q0 hq r0 hr hqr ⟨z, hzq, hzr⟩
  let q : {q : ℕ // q ∈ lowerPathQ N} := ⟨q0, hq⟩
  let r : {q : ℕ // q ∈ lowerPathQ N} := ⟨r0, hr⟩
  let P := lowerPathChoiceOfQ N q
  let P' := lowerPathChoiceOfQ N r
  have hP_eq : P = P' := by
    by_cases hR : 0 < lowerPathR N
    · have hq0 := lowerPathResidueAssignment_modEq_target hcap hdisj q none hzq
      have hr0 := lowerPathResidueAssignment_modEq_target hcap hdisj r none hzr
      have hroot_mod :
          (lowerPathCRTTarget N hcap P none) ≡
            (lowerPathCRTTarget N hcap P' none)
              [ZMOD (lowerPathP0 N : ℤ)] := by
        simpa [P, P', lowerPathCRTModulus] using hq0.symm.trans hr0
      have hzero :
          P (lowerPathTailBlock N ⟨0, hR⟩) =
            P' (lowerPathTailBlock N ⟨0, hR⟩) := by
        exact lowerPathRootCode_eq_of_modEq hcap P P' hR
          (by simpa [lowerPathCRTTarget] using hroot_mod)
      have hall :
          ∀ n : ℕ, ∀ hn : n < lowerPathR N,
            P (lowerPathTailBlock N ⟨n, hn⟩) =
              P' (lowerPathTailBlock N ⟨n, hn⟩) := by
        intro n
        induction n with
        | zero =>
            intro hn
            simpa using hzero
        | succ n ih =>
            intro hn
            have hprev_lt : n < lowerPathR N := Nat.lt_of_succ_lt hn
            have hprev := ih hprev_lt
            let k : Fin (lowerPathR N) := ⟨n, hprev_lt⟩
            have hqk := lowerPathResidueAssignment_modEq_target hcap hdisj q (some k) hzq
            have hrk := lowerPathResidueAssignment_modEq_target hcap hdisj r (some k) hzr
            have hstep_mod :
                (lowerPathCRTTarget N hcap P (some k)) ≡
                  (lowerPathCRTTarget N hcap P' (some k))
                    [ZMOD ((P (lowerPathTailBlock N k)).1 : ℤ)] := by
              have hrk' :
                  z ≡ lowerPathCRTTarget N hcap P' (some k)
                    [ZMOD ((P (lowerPathTailBlock N k)).1 : ℤ)] := by
                have hprev_val :
                    (lowerPathChoiceOfQ N r (lowerPathTailBlock N k)).1 =
                      (lowerPathChoiceOfQ N q (lowerPathTailBlock N k)).1 := by
                  dsimp [P, P'] at hprev
                  exact congrArg Subtype.val hprev.symm
                simpa [P, P', lowerPathCRTModulus, hprev_val] using hrk
              simpa [P, P', lowerPathCRTModulus] using hqk.symm.trans hrk'
            exact lowerPathStepCode_eq_of_modEq hcap P P' k hn hprev
              (by simpa [lowerPathCRTTarget] using hstep_mod)
      exact lowerPathTailBlock_ext (fun k => hall k.1 k.2)
    · apply lowerPathTailBlock_ext
      intro k
      have hk : k.1 < lowerPathR N := k.2
      exact False.elim (hR (lt_of_le_of_lt (𝓨           k.1) hk))
  have hqval : q.1 = r.1 := by
    calc
      q.1 = lowerPathModulus N P := (lowerPathChoiceOfQ_modulus N q).symm
      _ = lowerPathModulus N P' := by rw [hP_eq]
      _ = r.1 := lowerPathChoiceOfQ_modulus N r
  exact hqr hqval

/-- Finite admissibility package for the source-aligned path family.  The
remaining work before this can replace the old lower construction is to prove
the hypotheses eventually from the path scale algebra and prime-counting
estimates. -/
theorem lowerPathQ_admissible_of_capacity {N : ℕ}
    (hNpos : 0 < (N : ℝ))
    (hY0 : 1 ≤ lowerPathY N (lowerPathZeroIndex N))
    (hcap : LowerPathEncodingCapacity N)
    (hdisj : ∀ i j : lowerPathIndex N, i ≠ j →
      Disjoint (lowerPathPrimeInterval N i) (lowerPathPrimeInterval N j)) :
    Admissible N (lowerPathQ N) := by
  constructor
  · exact lowerPathQ_moduli_in_range_of_root_scale hNpos hY0
  · exact ⟨lowerPathResidueAssignment hcap hdisj,
      lowerPathResidueAssignment_pairwise_disjoint_of_capacity hcap hdisj⟩

theorem lowerPathQ_admissible_eventually_of_capacity :
    ∀ᶠ N : ℕ in atTop,
      LowerPathEncodingCapacity N → Admissible N (lowerPathQ N) := by
  filter_upwards [𝒩                          0,
      eventually_lowerPathY_zero_ge_one,
      lowerPathPrimeIntervals_pairwise_disjoint] with N hNpos_nat hY0 hdisj hcap
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hNpos_nat
  exact lowerPathQ_admissible_of_capacity hNpos hY0 hcap hdisj

theorem lowerPathEncodingCapacity_eventually :
    ∀ᶠ N : ℕ in atTop, LowerPathEncodingCapacity N := by
  filter_upwards [lowerPathPrimeInterval_adjacent_card_le_floor_prev_eventually,
      lowerPath_root_coprime_tail_prime_eventually] with N hadj hrootcop
  exact lowerPathEncodingCapacity_of_adjacent_card_le hadj hrootcop

theorem lowerPathQ_admissible_eventually :
    ∀ᶠ N : ℕ in atTop, Admissible N (lowerPathQ N) := by
  filter_upwards [lowerPathQ_admissible_eventually_of_capacity,
      lowerPathEncodingCapacity_eventually] with N hadm hcap
  exact hadm hcap

lemma eventually_log_const_mul_Zscale_le
    (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      𝒜        (C * Zscale N) ≤
        ((1 + δ) / 2) * 𝒜        (𝒜        (N : ℝ)) := by
  have hδ2 : 0 < δ / 2 := by positivity
  filter_upwards [𝒩                          (𝓅        (𝒞        1)),
      eventually_log_const_mul_sqrt_loglog_le_mul_loglog C (δ / 2) hC hδ2,
      tendsto_loglog_nat_atTop.eventually_ge_atTop 1] with
    N hNlarge_nat hlog_extra hYge_one
  have hNlarge : 𝒞        1 < (N : ℝ) :=
    lt_of_le_of_lt (𝒳           _) (by exact_mod_cast hNlarge_nat)
  set Y := 𝒜        (𝒜        (N : ℝ))
  have hY_pos : 0 < Y := zero_lt_one.trans_le (by simpa [Y] using hYge_one)
  have hsqrt_pos : 0 < 𝒢         Y := 𝓉.2             hY_pos
  have hZeq := Zscale_eq_exp_half_loglog_mul_sqrt_loglog hNlarge
  calc
    𝒜        (C * Zscale N)
        = 𝒜        (𝒞        (Y / 2) * (C * 𝒢         Y)) := by
            congr 1
            rw [hZeq]
            ring
    _ = Y / 2 + 𝒜        (C * 𝒢         Y) := by
            rw [𝒾            (𝓺                _)
              (mul_pos hC hsqrt_pos).ne', 𝓛           ]
    _ ≤ Y / 2 + (δ / 2) * Y := by
            have hlog_extraY :
                𝒜        (C * 𝒢         Y) ≤ (δ / 2) * Y := by
              simpa [Y] using hlog_extra
            nlinarith
    _ = ((1 + δ) / 2) * Y := by ring

lemma eventually_lowerPathR_mul_log_constZ_le_mul_Zscale
    (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      (lowerPathR N : ℝ) * 𝒜        (C * Zscale N) ≤
        (1 + δ) * Zscale N := by
  filter_upwards [𝒩                          (𝓅        (𝒞        1)),
      eventually_log_const_mul_Zscale_le C δ hC hδ,
      eventually_Zscale_ge_const_path (1 / C)] with N hNlarge_nat hlog_le hZge
  have hNlarge : 𝒞        1 < (N : ℝ) :=
    lt_of_le_of_lt (𝒳           _) (by exact_mod_cast hNlarge_nat)
  set M := Mscale N
  set Y := 𝒜        (𝒜        (N : ℝ))
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    exact Mscale_nonneg N
  have hY_nonneg : 0 ≤ Y := by
    have hNpos : 0 < (N : ℝ) := (𝒦            1).trans hNlarge
    have hlog_gt_one : 1 < 𝒜        (N : ℝ) :=
      (𝒥                      hNpos).2 hNlarge
    exact (𝒯            hlog_gt_one).le
  have hMY : M * Y = Zscale N := by
    dsimp [M, Y]
    exact Mscale_mul_loglog_eq_Zscale hNlarge
  have hr_le : (lowerPathR N : ℝ) ≤ 2 * M := by
    dsimp [lowerPathR, M]
    exact 𝓈            (by positivity : 0 ≤ 2 * Mscale N)
  have hbase_ge_one : 1 ≤ C * Zscale N := by
    have hmul := mul_le_mul_of_nonneg_left hZge hC.le
    have hone : (1 : ℝ) = C * (1 / C) := by
      field_simp [hC.ne']
    nlinarith
  have hlog_nonneg : 0 ≤ 𝒜        (C * Zscale N) :=
    𝒱               hbase_ge_one
  calc
    (lowerPathR N : ℝ) * 𝒜        (C * Zscale N)
        ≤ (2 * M) * 𝒜        (C * Zscale N) := by
            exact mul_le_mul_of_nonneg_right hr_le hlog_nonneg
    _ ≤ (2 * M) * (((1 + δ) / 2) * Y) := by
            exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = (1 + δ) * (M * Y) := by ring
    _ = (1 + δ) * Zscale N := by rw [hMY]

theorem lowerPath_simple_denominator_bound_eventually :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (2 * lowerPathY N (lowerPathZeroIndex N)) *
          (lowerPathDenominatorConstant * Zscale N) ^ lowerPathR N ≤
            Lscale (1 + ε) N := by
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  filter_upwards [𝒩                          (𝓅        (𝒞        1)),
      eventually_Zscale_ge_const_path (3 * 𝒜        2 / ε),
      eventually_lowerPathLogScale_zero_le_mul_Zscale (ε / 3) hε3,
      eventually_lowerPathR_mul_log_constZ_le_mul_Zscale
        lowerPathDenominatorConstant (ε / 3)
        lowerPathDenominatorConstant_pos hε3,
      eventually_Zscale_pos] with N hNlarge_nat hZconst hroot hmain hZpos
  have hNlarge : 𝒞        1 < (N : ℝ) :=
    lt_of_le_of_lt (𝒳           _) (by exact_mod_cast hNlarge_nat)
  have hbase_pos : 0 < lowerPathDenominatorConstant * Zscale N :=
    mul_pos lowerPathDenominatorConstant_pos hZpos
  have hpow :
      (lowerPathDenominatorConstant * Zscale N) ^ lowerPathR N =
        𝒞        ((lowerPathR N : ℝ) *
          𝒜        (lowerPathDenominatorConstant * Zscale N)) := by
    calc
      (lowerPathDenominatorConstant * Zscale N) ^ lowerPathR N
          = (𝒞        (𝒜       
              (lowerPathDenominatorConstant * Zscale N))) ^ lowerPathR N := by
              rw [𝓇            hbase_pos]
      _ = 𝒞        ((lowerPathR N : ℝ) *
          𝒜        (lowerPathDenominatorConstant * Zscale N)) := by
              rw [← 𝔴               ]
  have hprod_eq :
      (2 * lowerPathY N (lowerPathZeroIndex N)) *
          (lowerPathDenominatorConstant * Zscale N) ^ lowerPathR N =
        𝒞       
          (𝒜        2 + lowerPathLogScale N (lowerPathZeroIndex N) +
            (lowerPathR N : ℝ) *
              𝒜        (lowerPathDenominatorConstant * Zscale N)) := by
    rw [lowerPathY, hpow]
    calc
      (2 * 𝒞        (lowerPathLogScale N (lowerPathZeroIndex N))) *
          𝒞        ((lowerPathR N : ℝ) *
            𝒜        (lowerPathDenominatorConstant * Zscale N))
          = 𝒞        (𝒜        2 + lowerPathLogScale N (lowerPathZeroIndex N)) *
              𝒞        ((lowerPathR N : ℝ) *
                𝒜        (lowerPathDenominatorConstant * Zscale N)) := by
              rw [𝒷           , 𝓇            (by norm_num : (0 : ℝ) < 2)]
      _ = 𝒞       
          (𝒜        2 + lowerPathLogScale N (lowerPathZeroIndex N) +
            (lowerPathR N : ℝ) *
              𝒜        (lowerPathDenominatorConstant * Zscale N)) := by
              rw [← 𝒷           ]
  have hconst : 𝒜        2 ≤ (ε / 3) * Zscale N := by
    have hmul := mul_le_mul_of_nonneg_left hZconst hε.le
    have hthree :
        3 * 𝒜        2 ≤ ε * Zscale N := by
      calc
        3 * 𝒜        2 = ε * (3 * 𝒜        2 / ε) := by
            field_simp [hε.ne']
        _ ≤ ε * Zscale N := hmul
    nlinarith
  have hexponent :
      𝒜        2 + lowerPathLogScale N (lowerPathZeroIndex N) +
          (lowerPathR N : ℝ) *
            𝒜        (lowerPathDenominatorConstant * Zscale N) ≤
        (1 + ε) * Zscale N := by
    have hroot_zero :
        lowerPathLogScale N (lowerPathZeroIndex N) ≤ (ε / 3) * Zscale N := by
      simpa [lowerPathZeroIndex] using hroot
    calc
      𝒜        2 + lowerPathLogScale N (lowerPathZeroIndex N) +
          (lowerPathR N : ℝ) *
            𝒜        (lowerPathDenominatorConstant * Zscale N)
          ≤ (ε / 3) * Zscale N + (ε / 3) * Zscale N +
              (1 + ε / 3) * Zscale N := by
              nlinarith [hconst, hroot_zero, hmain]
      _ = (1 + ε) * Zscale N := by ring
  rw [hprod_eq, Lscale]
  exact 𝓀.2               hexponent

theorem lowerPath_main (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    Admissible N (lowerPathQ N) ∧ (N : ℝ) * Lscale (-(1 + ε)) N ≤ (lowerPathQ N).card := by
  filter_upwards [lowerPathQ_admissible_eventually,
      lowerPathQ_card_ge_prime_floor_product_eventually,
      lowerPathPrimeFloorProduct_floor_loss_eventually,
      lowerPathRealDenominator_le_simple_eventually,
      lowerPath_simple_denominator_bound_eventually ε hε, eventually_gt_atTop 0,
      eventually_lowerPathLogGap_gt_log_two, eventually_lowerPathY_zero_ge 64] with
    N hadm hQ hfl hd1 hd2 hN hgap hY0
  refine ⟨hadm, ?_⟩
  have hlog : ∀ i : lowerPathTailIndex N, 0 < 𝒜        (lowerPathY N i.1) := fun i => by
    have := lowerPathY_le_of_index_le (i := lowerPathZeroIndex N) (j := i.1)
      ((𝒱               one_le_two).trans hgap.le) (𝓨           _)
    exact 𝒯            (by unfold lowerPathZeroIndex at this; linarith)
  have hid := lowerPathRealPrimeProduct_mul_denominator_eq (N := N) (by positivity)
    (fun i => (hlog i).ne')
  have hD := lowerPathRealDenominator_pos hlog
  have hP := (mul_pos_iff_of_pos_right hD).1 (hid ▸ (by exact_mod_cast hN : (0 : ℝ) < N))
  have h1 := Lscale_neg_mul (1 + ε) N
  have h2 : (lowerPathPrimeFloorProduct lowerPathChebEta N : ℝ) ≤ (lowerPathQ N).card := by
    exact_mod_cast hQ
  have h3 : lowerPathRealPrimeProduct N * (Lscale (-(1 + ε)) N * Lscale (1 + ε) N) =
    lowerPathRealPrimeProduct N := by rw [h1, mul_one]
  rw [← hid]
  linarith [mul_nonneg (mul_nonneg hP.le (Lscale_nonneg (-(1 + ε)) N))
    (sub_nonneg.2 (hd1.trans hd2))]


end Erdos202

namespace Erdos1190

open Filter Finset Erdos202

noncomputable def lift1190N (m : ℕ) : ℕ :=
  ⌈(m : ℝ) * Lscale 2 m⌉₊

lemma lift1190N_ge (m : ℕ) : (m : ℝ) ≤ lift1190N m :=
  (le_mul_of_one_le_right (𝓾               m)
    (𝓩               (mul_nonneg zero_le_two (Zscale_nonneg m)))).trans (𝒳           _)

lemma Zscale_lift1190N_le (c : ℝ) (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, Zscale (lift1190N m) ≤ (1 + c) * Zscale m := by
  filter_upwards [eventually_Mscale_ge (4 / c) (by positivity),
      (𝒿.comp                      tendsto_natCast_atTop_atTop).eventually_ge_atTop
        (4 * 𝒜        2 / c),
      tendsto_loglog_nat_atTop.eventually_ge_atTop 1,
      eventually_gt_atTop ⌈𝒞        1⌉₊] with m hM hlog hll hm
  have he : 𝒞        1 < m := (𝒳           _).trans_lt (by exact_mod_cast hm)
  have hm0 : (0 : ℝ) < m := (𝒦            1).trans he
  have hl1 : 1 < 𝒜        m := (𝒥                      hm0).2 he
  have hMZ := Mscale_mul_Zscale_eq_log he
  have hZ := Zscale_nonneg m
  have hL : 1 ≤ Lscale 2 m := 𝓩               (by positivity)
  have hN1 : (m : ℝ) * Lscale 2 m ≤ lift1190N m := 𝒳           _
  have hN2 : (lift1190N m : ℝ) < m * Lscale 2 m + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmN := lift1190N_ge m
  have hmL : 1 ≤ (m : ℝ) * Lscale 2 m := one_le_mul_of_one_le_of_one_le
    (by linarith [𝓱                   (1 : ℝ)]) hL
  have hlogN : 𝒜        (lift1190N m) ≤ (1 + c) * 𝒜        m := by
    have h1 : 𝒜        (lift1190N m) ≤ 𝒜        (2 * (m * Lscale 2 m)) :=
      𝓍               (by linarith) (by linarith)
    rw [𝒾            two_ne_zero (by positivity), 𝒾            hm0.ne' (Lscale_pos 2 m).ne',
      Lscale, 𝓛           ] at h1
    have h2 := (div_le_iff₀ hc).1 hM
    have h3 := (div_le_iff₀ hc).1 hlog
    simp only [𝔎                  ] at h3
    have h4 : 4 * Zscale m ≤ c * 𝒜        m := by
      rw [← hMZ]; linarith [mul_le_mul_of_nonneg_right h2 hZ]
    linarith
  have hlN : 1 < 𝒜        (lift1190N m) := hl1.trans_le (𝓍               hm0 hmN)
  have hllN : 𝒜        (𝒜        (lift1190N m)) ≤ (1 + c) * 𝒜        (𝒜        m) := by
    have h1 := 𝓍               (by linarith) hlogN
    rw [𝒾            (by linarith) (by linarith)] at h1
    linarith [𝒸                          (show 0 < 1 + c by linarith),
      mul_le_mul_of_nonneg_left hll hc.le]
  rw [Zscale, Zscale, ← 𝔫            (by positivity : 0 ≤ 1 + c),
    ← 𝓿             (by positivity)]
  apply 𝔬                
  linarith [mul_le_mul hlogN hllN (𝒯            hlN).le (by positivity)]

end Erdos1190


namespace OMA

open Finset

/-- Every fibre of the reduction map `ZMod L → ZMod n` has `L / n` elements. -/
lemma card_fiber (L n : ℕ) [NeZero L] (h : n ∣ L) (c : ZMod n) :
    (univ.filter (fun x : ZMod L => (𝓘         x : ZMod n) = c)).card * n = L := by
  classical
  haveI : NeZero n := ⟨fun h0 => NeZero.ne L (by subst h0; simpa using h)⟩
  have key : ∀ b : ZMod n,
      (univ.filter (fun x : ZMod L => (𝓘         x : ZMod n) = b)).card
        = (univ.filter (fun x : ZMod L => (𝓘         x : ZMod n) = 0)).card := by
    intro b
    obtain ⟨x0, hx0⟩ := 𝔩                       h b
    symm
    refine 𝔥                 (Equiv.addRight x0) ?_
    intro x
    simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight]
    rw [← 𝓳                  (h := h), ← 𝓳                  (h := h), map_add, hx0]
    constructor
    · intro hx; rw [hx, zero_add]
    · intro hx; exact add_eq_right.mp hx
  have h1 := 𝔦                                
    (f := fun x : ZMod L => (𝓘         x : ZMod n)) (s := univ) (t := univ) (by simp)
  rw [𝓜                rfl (fun b _ => key b)] at h1
  rw [key c]
  simpa [𝔅        , mul_comm] using h1.symm

end OMA

private theorem OMA.mass_le (m : ℕ) (hm : 1 ≤ m) (S : Finset ℕ) (a : ℕ → ℤ)
    (hS : ∀ n ∈ S, m < n) (hdisj : ∀ n ∈ S, ∀ u ∈ S, n ≠ u →
      ¬ ∃ x : ℤ, x ≡ a n [ZMOD n] ∧ x ≡ a u [ZMOD u]) : (∑ n ∈ S, (n:ℝ)⁻¹) ≤ 1 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  set L : ℕ := ∏ n ∈ S, n with hL
  have hpos : ∀ n ∈ S, 2 ≤ n := fun n hn => by have := hS n hn; omega
  have hL0 : L ≠ 0 := 𝔛.mpr                       (fun n hn => by have := hpos n hn; omega)
  haveI : NeZero L := ⟨hL0⟩
  have hdvd : ∀ n ∈ S, n ∣ L := fun n hn => 𝓑                      _ hn
  let C : ℕ → Finset (ZMod L) := fun n =>
    𝓆.filter           (fun x : ZMod L => (𝓘         x : ZMod n) = (a n : ZMod n))
  have hcard : ∀ n ∈ S, (C n).card * n = L := fun n hn => OMA.card_fiber L n (hdvd n hn) _
  have hpd : (S : Set ℕ).PairwiseDisjoint C := by
    intro n hn n' hn' hnn
    rw [𝔊             , 𝓗                   ]
    intro x hx hx'
    simp only [C, 𝒪                , 𝓒              , true_and] at hx hx'
    refine hdisj n hn n' hn' hnn ⟨(𝓘         x : ℤ), ?_, ?_⟩
    · rw [← 𝓫                          , 𝓶                ]; exact hx
    · rw [← 𝓫                          , 𝓶                ]; exact hx'
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hL0
  have hsum : (∑ n ∈ S, (n : ℝ)⁻¹) = ((S.biUnion C).card : ℝ) / L := by
    rw [𝔧                   hpd, 𝔄           , 𝔙             ]
    refine 𝓜                rfl (fun n hn => ?_)
    have hn0 : (n : ℝ) ≠ 0 := by have := hpos n hn; positivity
    have := hcard n hn
    have h2 : ((C n).card : ℝ) * n = L := by exact_mod_cast this
    rw [eq_div_iff hLR.ne', ← h2]; field_simp
  rw [hsum,div_le_one hLR]
  have hc := 𝓃                   (𝔚                  (S.biUnion C))
  rw [𝔣               ,𝔅        ] at hc
  exact_mod_cast hc


open Erdos1190 Erdos202 Filter Finset in
theorem OMA.solution : type_of% @Erdos1190.erdos_1190.variants.lower_bound := by
  intro ε hε
  obtain ⟨δ, hδ0, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ 8 * δ ≤ 1 ∧ 8 * δ ≤ ε :=
    ⟨min ε 1 / 8, by positivity, by linarith [min_le_right ε 1], by linarith [min_le_left ε 1]⟩
  have hlift : Tendsto lift1190N atTop atTop :=
    tendsto_atTop_mono (fun m => by exact_mod_cast lift1190N_ge m) tendsto_id
  filter_upwards [hlift.eventually (lowerPath_main δ hδ0), Zscale_lift1190N_le δ hδ0,
    eventually_Zscale_ge_const_path (1 / δ), eventually_gt_atTop 0] with
    m ⟨⟨hrange, a, ha⟩, hcard⟩ hZN hZ hm
  set N := lift1190N m
  set Q := lowerPathQ N
  set S := Q.filter (m < ·)
  have hS : (∑ n ∈ S, (n : ℝ)⁻¹) ≤ eps m := by
    refine le_csSup ⟨1, ?_⟩ ⟨S, a, fun n hn => (mem_filter.1 hn).2,
      fun n hn n' hn' => ha n (mem_filter.1 hn).1 n' (mem_filter.1 hn').1, rfl⟩
    rintro s ⟨S, a, h1, h2, rfl⟩
    exact OMA.mass_le m hm S a h1 h2
  have hc : (Q.card : ℝ) - m ≤ S.card := by
    have h1 := card_filter_add_card_filter_not (s := Q) (m < ·)
    have h0 : Q.filter (¬ m < ·) ⊆ Icc 1 m := fun n hn => by
      have := mem_filter.1 hn
      exact mem_Icc.2 ⟨(hrange n this.1).1, not_lt.1 this.2⟩
    have h2 : (Q.filter (¬ m < ·)).card ≤ m := (card_le_card h0).trans (by simp)
    have h3 : (Q.card : ℝ) = S.card + (Q.filter (¬ m < ·)).card := by exact_mod_cast h1.symm
    have h4 : ((Q.filter (¬ m < ·)).card : ℝ) ≤ m := by exact_mod_cast h2
    linarith
  have hN : (m : ℝ) * 𝒞        (2 * Zscale m) ≤ N := 𝒳           _
  have hZ0 := Zscale_nonneg m
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hNpos : (0 : ℝ) < N := by
    linarith [one_le_mul_of_one_le_of_one_le hm1 (𝓩               (by positivity : 0 ≤ 2 * Zscale m))]
  have hsum := card_nsmul_le_sum S (fun n : ℕ => (n : ℝ)⁻¹) (N : ℝ)⁻¹ fun n hn =>
    inv_anti₀ (by exact_mod_cast (hrange n (mem_filter.1 hn).1).1)
      (by exact_mod_cast (hrange n (mem_filter.1 hn).1).2)
  rw [nsmul_eq_mul] at hsum
  have e0 := mul_le_mul_of_nonneg_left hZN (by positivity : 0 ≤ 1 + δ)
  have e0' := mul_nonneg (mul_nonneg hδ0.le (by linarith : 0 ≤ 1 - δ)) hZ0
  have e1 : 𝒞        (-(1 + 3 * δ) * Zscale m) ≤ Lscale (-(1 + δ)) N :=
    𝓀.2               (by linarith)
  have e2 : Lscale (-(1 + δ)) N ≤ Q.card * (N : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hNpos]; linarith
  have e3 : 𝒞        (-(2 * Zscale m)) * 𝒞        (2 * Zscale m) = 1 := by
    rw [← 𝒷           ]; simp
  have e4 : m * (N : ℝ)⁻¹ ≤ 𝒞        (-(2 * Zscale m)) := by
    rw [← div_eq_mul_inv, div_le_iff₀ hNpos]
    have := mul_le_mul_of_nonneg_left hN (𝒦            (-(2 * Zscale m))).le
    rw [mul_left_comm, e3, mul_one] at this
    linarith
  have e6 := 𝓱                   (5 * δ * Zscale m)
  have e7 : 1 ≤ δ * Zscale m := by rwa [div_le_iff₀ hδ0, mul_comm] at hZ
  have e10 := mul_le_mul_of_nonneg_right hδε hZ0
  have e11 := mul_le_mul_of_nonneg_right hδ1 hZ0
  have e8 : 𝒞        (Zscale m * (-1 - ε)) ≤
      𝒞        (-(1 + 3 * δ) * Zscale m) * 𝒞        (-(5 * δ * Zscale m)) := by
    rw [← 𝒷           ]; exact 𝓀.2               (by linarith)
  have e9 : 𝒞        (-(2 * Zscale m)) ≤
      𝒞        (-(1 + 3 * δ) * Zscale m) * 𝒞        (-(5 * δ * Zscale m)) := by
    rw [← 𝒷           ]; exact 𝓀.2               (by linarith)
  have hv : 𝒞        (-(5 * δ * Zscale m)) < 1 / 2 := by
    rw [𝔳           , inv_lt_comm₀ (𝒦            _) (by norm_num)]; norm_num; linarith
  rw [scaleL, ← 𝔵           ]
  change 𝒞        (Zscale m * (-1 - ε)) < _
  have hu := 𝒦            (-(1 + 3 * δ) * Zscale m)
  linarith [mul_le_mul_of_nonneg_right hc (inv_nonneg.2 hNpos.le), mul_lt_mul_of_pos_left hv hu]
