import OMAReductions.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib
open Finset renaming mem_filter → 𝒜,mem_univ → 𝒢,dvd_prod_of_mem → 𝒥,univ → 𝒩,mem_insert_of_mem → 𝒯,sum_congr → 𝒰,mem_Icc → 𝒲,abs_sum_le_sum_abs → 𝒴,mem_product → 𝒵,sum_le_sum → 𝒷,Ioc → 𝒸,Icc → 𝒹,mul_sum → 𝒽,sum_sub_distrib → 𝒾,prod_pos → 𝒿,sum_const → 𝓀,prod_insert → 𝓂,mem_coe → 𝓈,mem_sdiff → 𝓉,mem_insert_self → 𝓋,mem_Ioc → 𝓌,sum_le_sum_of_subset_of_nonneg → 𝓍,prod_mul_distrib → 𝓐,sum_filter → 𝓓,mem_image → 𝓘,card_univ → 𝓙,prod_le_prod' → 𝓚,sum_comm → 𝓜,card_le_card_of_injOn → 𝓠,induction_on → 𝓢,card_eq_zero → 𝓣,sum_eq_zero → 𝓥,prod_congr → 𝓨,card_bij → 𝓬,card_filter_le → 𝓭,sum_mul → 𝓰,subset_univ → 𝓲,card_insert_of_notMem → 𝓶,card_sdiff_of_subset → 𝓷,filter_eq_empty_iff → 𝓸,filter_true_of_mem → 𝓺,disjoint_left → 𝓾,mem_powerset → 𝔁,card_product → 𝔂,card_biUnion → 𝔃,mem_biUnion → 𝔄,sum_nonneg → 𝔉,mem_insert → 𝔊,sum_image → 𝔐,mem_range → 𝔑,card_pos → 𝔓,sum_product' → 𝔥,sum_mul_sq_le_sq_mul_sq → 𝔦,sum_fiberwise_of_maps_to → 𝔧,range → 𝔨,prod_pair → 𝔩,prod_one_add → 𝔪,prod_nonneg → 𝔫,prod_le_prod → 𝔬,prod_dvd_prod_of_subset → 𝔭,prod_div_distrib → 𝔮,prod_const → 𝔯,not_nonempty_iff_eq_empty → 𝔰,card_range → 𝔱,card_le_one → 𝔲,card_image_of_injective → 𝔳,card_empty → 𝔴
open Function renaming Injective → 𝓎,onFun → 𝔏
open Int renaming cast_natCast → 𝓃,natCast_dvd_natCast → 𝓔,natCast_dvd → 𝓯,cast_mul → 𝓴,cast_add → 𝓵,cast_sub → 𝓿,toNat_of_nonneg → 𝔎
open Nat renaming Coprime → 𝒞,prime_of_mem_primeFactors → 𝒦,lt_of_lt_of_le → 𝒪,dvd_of_mem_primeFactors → 𝒬,zero_lt_one → 𝒱,primesLE → 𝒳,lcm_dvd_mul → 𝒶,le_of_dvd → 𝒻,mul_pos → 𝓁,coprime_prod_right_iff → 𝓆,mem_primeFactors → 𝓇,mul_le_mul_left → 𝓊,coprime_prod_left_iff → 𝓏,prod_factorization_pow_eq_self → 𝓑,dvd_gcd → 𝓒,squarefree_mul_iff → 𝓗,mem_primesLE → 𝓛,mul_le_mul → 𝓦,pos_of_ne_zero → 𝓧,support_factorization → 𝓩,Prime → 𝓫,cast_nonneg → 𝓮,lcm_pos → 𝓱,totient_mul → 𝓹,exists_prime_and_dvd → 𝓼,primeFactors_mul → 𝔅,mul_le_mul_right → 𝔇,mul_div_cancel' → 𝔍,div_dvd_of_dvd → 𝔒,gcd_dvd_right → 𝔗,dvd_lcm_right → 𝔘,gcd_dvd_left → 𝔙,dvd_lcm_left → 𝔚,div_add_mod → 𝔛,totient_le → 𝔜,cast_zero → 𝔟,cast_sum → 𝔡
open Real renaming exp → 𝓖,sq_sqrt → 𝔞,sqrt_sq → 𝔾,sqrt_le_sqrt → 𝕀,rpow_one → 𝕁,rpow_le_rpow_of_exponent_le → 𝕂,mul_self_sqrt → 𝕃,exp_sum → 𝕄,add_one_le_exp → 𝕆
open Set renaming InjOn → 𝓽
open ZMod renaming chineseRemainder → 𝓅,isUnit_iff_coprime → 𝓪,intCast_eq_intCast_iff_dvd_sub → 𝓳,natCast_eq_zero_iff → 𝓻,natCast_zmod_val → 𝔀,card → 𝔔,val_natCast → 𝔖,val_lt → 𝔵,val → 𝔶,natCast_self → 𝔷,intCast_zmod_eq_zero_iff_dvd → 𝔸,card_units_eq_totient → 𝔹


-- Step Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3: hypothesis H3 of reduction Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H4.R1
-- Credit: @carterleffen

/-!
# CRT Expansion, Pointwise Weight Bound, and Cauchy-Schwarz Bombieri-Vinogradov Error Bound

Proves `OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3`: for any tuple of admissible shifts `h : Fin r → ℕ`, squarefree `W`-trick modulus
`W ∣ K` coprime to `B`, and Selberg weights `lam` supported on tuples `D` with `∏ d_i ≤ R` and
`|lam d| ≤ Λ`, the squared Selberg sieve weight `w p n` supported on `T = [-y, y]` satisfies:

1. `0 ≤ w p n ≤ (R * Λ)^2` and `w p n = 0` outside `T`,
2. `|∑_{n ∈ T} w p n - (G_W / W) * (2 y + 1) * Q1| ≤ W * (∑_{d ∈ D} |lam d|)^2`,
3. `|∑_{p ∈ P} ∑_i w p (q - h_i p) - (G_W / φ(W)) * |P| * ∑_{i₀} Q2(i₀)| ≤ r * W * Λ^2 * √((2 x / φ(W)) * exp(18 r^2 ∑_{D₀ < s ≤ R^2} 1/s) * E_BV)`
   for every prime `q ∈ (x, y]`.
-/

namespace SelbergPart3

open scoped BigOperators Classical

/- ## Section 1: Interval AP Counting and Basic Squarefree/CRT Lemmas -/

private lemma interval_ap_count {a b : ℤ} (hab : a ≤ b) {m : ℕ} (hm : 1 ≤ m) (c : ZMod m) :
    |(((𝒹          a b).filter (fun n : ℤ => (n : ZMod m) = c)).card : ℝ) -
      ((b - a + 1 : ℤ) : ℝ) / (m : ℝ)| ≤ 1 := by
  have : NeZero m := ⟨by omega⟩
  have hm_pos : 0 < m := by omega
  let r₀ : ℕ := (c - (a : ZMod m)).val
  have hr₀_lt : r₀ < m := 𝔵           _
  let L : ℕ := (b - a + 1).toNat
  have hL_eq : (L : ℤ) = b - a + 1 := 𝔎                   (by omega)
  let q : ℕ := L / m
  let rem : ℕ := L % m
  have hL_div : L = q * m + rem := by
    dsimp only [q, rem]; rw [mul_comm]; exact (𝔛               L m).symm
  have hrem_lt : rem < m := Nat.mod_lt L hm_pos
  let K : ℕ := if r₀ < rem then q + 1 else q
  have hcard : ((𝒹          a b).filter (fun n : ℤ => (n : ZMod m) = c)).card = K := by
    rw [← 𝔱                 K]
    symm
    refine 𝓬               (fun k _ => a + ((k * m + r₀ : ℕ) : ℤ)) ?_ ?_ ?_
    · intro k hk
      rw [𝔑               ] at hk
      have hkm_lt : k * m + r₀ < L := by
        dsimp only [K] at hk
        split_ifs at hk with hlt
        · have hk_le : k ≤ q := by omega
          rcases eq_or_lt_of_le hk_le with rfl | hkl
          · omega
          · have : (k + 1) * m ≤ q * m := 𝔇                    m hkl
            nlinarith
        · have : (k + 1) * m ≤ q * m := 𝔇                    m hk
          nlinarith
      refine 𝒜.mpr                 ⟨𝒲.mpr              ⟨by omega, by omega⟩, ?_⟩
      push_cast
      have hm0 : ((m : ℕ) : ZMod m) = 0 := 𝔷                 m
      rw [hm0, mul_zero, zero_add]
      have hr₀_cast : ((r₀ : ℕ) : ZMod m) = c - (a : ZMod m) := 𝔀                     _
      rw [hr₀_cast, add_sub_cancel]
    · intro k₁ _ k₂ _ heq
      have h1 : (k₁ * m + r₀ : ℤ) = (k₂ * m + r₀ : ℤ) := by omega
      have h2 : k₁ * m = k₂ * m := by omega
      exact Nat.eq_of_mul_eq_mul_right hm_pos h2
    · intro n hn
      rw [𝒜                , 𝒲             ] at hn
      let t : ℕ := (n - a).toNat
      have ht_eq : (t : ℤ) = n - a := 𝔎                   (by omega)
      have ht_lt : t < L := by omega
      have ht_mod : (t : ZMod m) = (r₀ : ZMod m) := by
        have h1 : ((t : ℤ) : ZMod m) = (n : ZMod m) - (a : ZMod m) := by
          rw [ht_eq]; push_cast; rfl
        have hr₀_cast : ((r₀ : ℕ) : ZMod m) = c - (a : ZMod m) := 𝔀                     _
        rw [hr₀_cast, ← hn.2]; simpa using h1
      have hmod_eq : t % m = r₀ := by
        have h1 := congrArg 𝔶        ht_mod
        rw [𝔖               , 𝔖               , Nat.mod_eq_of_lt hr₀_lt] at h1
        exact h1
      let k : ℕ := t / m
      have ht_rep : k * m + r₀ = t := by
        dsimp only [k]; rw [mul_comm, ← hmod_eq]; exact 𝔛               t m
      have hk_mem : k ∈ 𝔨            K := by
        rw [𝔑               ]; dsimp only [K]
        have hk_le : k ≤ q := Nat.div_le_div_right ht_lt.le
        split_ifs with hlt
        · omega
        · by_contra hge
          have hkq : k = q := by omega
          rw [hkq] at ht_rep
          omega
      refine ⟨k, hk_mem, ?_⟩
      omega
  rw [hcard, ← hL_eq]
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hL_real : ((L : ℤ) : ℝ) / (m : ℝ) = (q : ℝ) + (rem : ℝ) / (m : ℝ) := by
    have h1 : ((L : ℤ) : ℝ) = (q : ℝ) * (m : ℝ) + (rem : ℝ) := by exact_mod_cast hL_div
    rw [h1, add_div, mul_div_cancel_right₀ _ hm_rpos.ne']
  rw [hL_real]
  have hrem_nn : (0 : ℝ) ≤ (rem : ℝ) / (m : ℝ) := by positivity
  have hrem_le : (rem : ℝ) / (m : ℝ) ≤ 1 := by
    rw [div_le_one hm_rpos]; exact_mod_cast hrem_lt.le
  dsimp only [K]
  split_ifs
  · push_cast; rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

private lemma eq_of_squarefree_primeFactors_eq {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (heq : a.primeFactors = b.primeFactors) : a = b := by
  have ha_prod : ∏ p ∈ a.primeFactors, p = a := by
    have h1 := 𝓑                                  ha.ne_zero
    rw [Finsupp.prod, 𝓩                        ] at h1
    conv_rhs => rw [← h1]
    apply 𝓨                 rfl; intro p hp
    have hpp := 𝒦                             hp
    have hle1 : a.factorization p ≤ 1 := by
      by_contra hgt
      have h2 : p ^ 2 ∣ a := (hpp.pow_dvd_iff_le_factorization ha.ne_zero).mpr (by omega)
      exact hpp.not_isUnit (ha p (by rwa [sq] at h2))
    have hge1 : 1 ≤ a.factorization p := by
      have := (hpp.dvd_iff_one_le_factorization ha.ne_zero).mp (𝒬                           hp)
      exact this
    have : a.factorization p = 1 := by omega
    rw [this, pow_one]
  have hb_prod : ∏ p ∈ b.primeFactors, p = b := by
    have h1 := 𝓑                                  hb.ne_zero
    rw [Finsupp.prod, 𝓩                        ] at h1
    conv_rhs => rw [← h1]
    apply 𝓨                 rfl; intro p hp
    have hpp := 𝒦                             hp
    have hle1 : b.factorization p ≤ 1 := by
      by_contra hgt
      have h2 : p ^ 2 ∣ b := (hpp.pow_dvd_iff_le_factorization hb.ne_zero).mpr (by omega)
      exact hpp.not_isUnit (hb p (by rwa [sq] at h2))
    have hge1 : 1 ≤ b.factorization p :=
      (hpp.dvd_iff_one_le_factorization hb.ne_zero).mp (𝒬                           hp)
    have : b.factorization p = 1 := by omega
    rw [this, pow_one]
  rw [← ha_prod, ← hb_prod, heq]

private lemma crt_system_int {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (m : ι → ℕ) (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 𝒞           (m i) (m j))
    (a : ι → ℤ) :
    ∃ c : ZMod (∏ i ∈ s, m i), ∀ n : ℤ,
      (n : ZMod (∏ i ∈ s, m i)) = c ↔ ∀ i ∈ s, (m i : ℤ) ∣ n - a i := by
  induction s using 𝓢                   with
  | empty =>
    refine ⟨0, fun n => ?_⟩
    simp; exact Subsingleton.elim _ _
  | @insert i s hi ih =>
    have hcop_s : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → 𝒞           (m j) (m k) := fun j hj k hk hjk =>
      hcop j (𝒯                        hj) k (𝒯                        hk) hjk
    obtain ⟨c_s, hc_s⟩ := ih hcop_s
    have hcop_iM : 𝒞           (m i) (∏ j ∈ s, m j) :=
      𝓆.mpr                          fun j hj =>
        hcop i (𝓋                      i s) j (𝒯                        hj) (fun heq => hi (heq ▸ hj))
    let e := 𝓅                     hcop_iM
    rw [𝓂                  hi]
    refine ⟨e.symm ((a i : ZMod (m i)), c_s), fun n => ?_⟩
    have he_int : e (n : ZMod (m i * ∏ j ∈ s, m j)) = ((n : ZMod (m i)), (n : ZMod (∏ j ∈ s, m j))) :=
      map_intCast e n
    constructor
    · intro h
      have h2 := congrArg e h
      rw [he_int, e.apply_symm_apply] at h2
      have h_fst : (n : ZMod (m i)) = (a i : ZMod (m i)) := congrArg Prod.fst h2
      have h_snd : (n : ZMod (∏ j ∈ s, m j)) = c_s := congrArg Prod.snd h2
      intro j hj
      rcases 𝔊.mp                 hj with rfl | hjs
      · exact (𝓳                                   (a j) n (m j)).mp h_fst.symm
      · exact (hc_s n).mp h_snd j hjs
    · intro h
      apply e.injective
      rw [he_int, e.apply_symm_apply]
      ext
      · exact ((𝓳                                   (a i) n (m i)).mpr (h i (𝓋                      i s))).symm
      · exact (hc_s n).mpr fun j hj => h j (𝒯                        hj)

private lemma crt_unit_system_nat {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (m : ι → ℕ) (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 𝒞           (m i) (m j))
    (u : ∀ i, (ZMod (m i))ˣ) :
    ∃ U : (ZMod (∏ i ∈ s, m i))ˣ, ∀ p : ℕ,
      (p : ZMod (∏ i ∈ s, m i)) = (U : ZMod (∏ i ∈ s, m i)) ↔
        ∀ i ∈ s, (p : ZMod (m i)) = ((u i : (ZMod (m i))ˣ) : ZMod (m i)) := by
  induction s using 𝓢                   with
  | empty =>
    refine ⟨1, fun p => ?_⟩
    simp; exact Subsingleton.elim _ _
  | @insert i s hi ih =>
    have hcop_s : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → 𝒞           (m j) (m k) := fun j hj k hk hjk =>
      hcop j (𝒯                        hj) k (𝒯                        hk) hjk
    obtain ⟨U_s, hU_s⟩ := ih hcop_s
    have hcop_iM : 𝒞           (m i) (∏ j ∈ s, m j) :=
      𝓆.mpr                          fun j hj =>
        hcop i (𝓋                      i s) j (𝒯                        hj) (fun heq => hi (heq ▸ hj))
    let e := 𝓅                     hcop_iM
    let u_prod : (ZMod (m i) × ZMod (∏ j ∈ s, m j))ˣ :=
      ⟨((u i : ZMod (m i)), (U_s : ZMod (∏ j ∈ s, m j))),
       ((↑(u i)⁻¹ : ZMod (m i)), (↑U_s⁻¹ : ZMod (∏ j ∈ s, m j))),
       by ext <;> simp, by ext <;> simp⟩
    let U : (ZMod (m i * ∏ j ∈ s, m j))ˣ := Units.map e.symm.toMonoidHom u_prod
    rw [𝓂                  hi]
    refine ⟨U, fun p => ?_⟩
    have he_nat : e (p : ZMod (m i * ∏ j ∈ s, m j)) = ((p : ZMod (m i)), (p : ZMod (∏ j ∈ s, m j))) :=
      map_natCast e p
    have hU_val : e (U : ZMod (m i * ∏ j ∈ s, m j)) = ((u i : ZMod (m i)), (U_s : ZMod (∏ j ∈ s, m j))) := by
      change e (e.symm ((u i : ZMod (m i)), (U_s : ZMod (∏ j ∈ s, m j)))) = _
      exact e.apply_symm_apply _
    constructor
    · intro h
      have h2 := congrArg e h
      rw [he_nat, hU_val] at h2
      intro j hj
      rcases 𝔊.mp                 hj with rfl | hjs
      · exact congrArg Prod.fst h2
      · exact (hU_s p).mp (congrArg Prod.snd h2) j hjs
    · intro h
      apply e.injective
      rw [he_nat, hU_val]
      ext
      · exact h i (𝓋                      i s)
      · exact (hU_s p).mpr fun j hj => h j (𝒯                        hj)

/- ## Section 2: `W`-Coprimality Filter Cardinalities for `S_1` and `S_2` -/

private lemma card_G1_prime {r s p : ℕ} [NeZero s] (hs : s.Prime) (hsp : ¬ s ∣ p) (h : Fin r → ℕ) :
    ((𝒩           : Finset (ZMod s)).filter
        (fun a => ∀ i : Fin r, IsUnit (a + (h i : ZMod s) * (p : ZMod s)))).card =
      s - (𝒩.image           (fun i : Fin r => (h i : ZMod s))).card := by
  have : Fact s.Prime := ⟨hs⟩
  have hp0 : (p : ZMod s) ≠ 0 := by
    intro h0; exact hsp ((𝓻                        p s).mp h0)
  let forb : Finset (ZMod s) := 𝒩.image           (fun i : Fin r => -((h i : ZMod s) * (p : ZMod s)))
  have hforb_card : forb.card = (𝒩.image           (fun i : Fin r => (h i : ZMod s))).card := by
    have hrew : forb = (𝒩.image           (fun i : Fin r => (h i : ZMod s))).image (fun x => -(x * (p : ZMod s))) := by
      ext y; simp [forb]
    rw [hrew, 𝔳                             ]
    intro x₁ x₂ heq
    have h1 : x₁ * (p : ZMod s) = x₂ * (p : ZMod s) := neg_inj.mp heq
    exact mul_right_cancel₀ hp0 h1
  have hflt : (𝒩           : Finset (ZMod s)).filter
      (fun a => ∀ i : Fin r, IsUnit (a + (h i : ZMod s) * (p : ZMod s))) =
      (𝒩           : Finset (ZMod s)) \ forb := by
    ext a
    simp only [𝒜                , 𝒢              , true_and, 𝓉               , 𝓘               , forb,
      isUnit_iff_ne_zero, not_exists]
    constructor
    · intro h i heq
      have := h i
      rw [← heq, neg_add_cancel] at this
      exact this rfl
    · intro h i h0
      exact h i (eq_neg_of_add_eq_zero_left h0).symm
  rw [hflt, 𝓷                           (𝓲                  _), 𝓙               , 𝔔         s, hforb_card]

private lemma card_G2_prime {r s q : ℕ} [NeZero s] (hs : s.Prime) (hsq : ¬ s ∣ q) (h : Fin r → ℕ) (i₀ : Fin r) :
    ((𝒩           : Finset ((ZMod s)ˣ)).filter
        (fun u : (ZMod s)ˣ => ∀ i : Fin r, IsUnit ((q : ZMod s) + ((h i : ZMod s) - (h i₀ : ZMod s)) * (u : ZMod s)))).card =
      s - (𝒩.image           (fun i : Fin r => (h i : ZMod s))).card := by
  have : Fact s.Prime := ⟨hs⟩
  have hq0 : (q : ZMod s) ≠ 0 := by
    intro h0; exact hsq ((𝓻                        q s).mp h0)
  let forb : Finset (ZMod s) := 𝒩.image           (fun i : Fin r => (h i : ZMod s))
  have hbij : ((𝒩           : Finset ((ZMod s)ˣ)).filter
        (fun u : (ZMod s)ˣ => ∀ i : Fin r, IsUnit ((q : ZMod s) + ((h i : ZMod s) - (h i₀ : ZMod s)) * (u : ZMod s)))).card =
      ((𝒩           : Finset (ZMod s)) \ forb).card := by
    refine 𝓬               (fun u _ => (h i₀ : ZMod s) - (q : ZMod s) * ((u : ZMod s)⁻¹)) ?_ ?_ ?_
    · intro u hu
      rw [𝒜                ] at hu
      rw [𝓉               , 𝓘               ]
      refine ⟨𝒢               _, ?_⟩
      rintro ⟨i, _, heq⟩
      have hui : (u : ZMod s) ≠ 0 := u.isUnit.ne_zero
      have hunit := hu.2 i
      rw [isUnit_iff_ne_zero] at hunit
      have hzero : (q : ZMod s) + ((h i : ZMod s) - (h i₀ : ZMod s)) * (u : ZMod s) = 0 := by
        rw [heq]
        calc (q : ZMod s) + ((h i₀ : ZMod s) - (q : ZMod s) * (u : ZMod s)⁻¹ - (h i₀ : ZMod s)) * (u : ZMod s)
            = (q : ZMod s) - (q : ZMod s) * ((u : ZMod s)⁻¹ * (u : ZMod s)) := by ring
          _ = (q : ZMod s) - (q : ZMod s) * 1 := by rw [inv_mul_cancel₀ hui]
          _ = 0 := by ring
      exact hunit hzero
    · intro u₁ _ u₂ _ heq
      have h1 : (q : ZMod s) * (u₁ : ZMod s)⁻¹ = (q : ZMod s) * (u₂ : ZMod s)⁻¹ := sub_right_inj.mp heq
      have h2 : (u₁ : ZMod s)⁻¹ = (u₂ : ZMod s)⁻¹ := mul_left_cancel₀ hq0 h1
      exact Units.ext (inv_inj.mp h2)
    · intro x hx
      rw [𝓉               , 𝓘               ] at hx
      have hx_ne : x ≠ (h i₀ : ZMod s) := fun heq => hx.2 ⟨i₀, 𝒢               _, heq.symm⟩
      have hdiff_ne : (h i₀ : ZMod s) - x ≠ 0 := sub_ne_zero.mpr hx_ne.symm
      let uval : ZMod s := (q : ZMod s) * ((h i₀ : ZMod s) - x)⁻¹
      have huval_ne : uval ≠ 0 := mul_ne_zero hq0 (inv_ne_zero hdiff_ne)
      let u : (ZMod s)ˣ := Units.mk0 uval huval_ne
      have hu_inv : (u : ZMod s)⁻¹ = ((h i₀ : ZMod s) - x) * (q : ZMod s)⁻¹ := by
        change ((q : ZMod s) * ((h i₀ : ZMod s) - x)⁻¹)⁻¹ = _
        rw [mul_inv, inv_inv, mul_comm]
      have hpsi : (h i₀ : ZMod s) - (q : ZMod s) * (u : ZMod s)⁻¹ = x := by
        rw [hu_inv]
        calc (h i₀ : ZMod s) - (q : ZMod s) * (((h i₀ : ZMod s) - x) * (q : ZMod s)⁻¹)
            = (h i₀ : ZMod s) - ((h i₀ : ZMod s) - x) * ((q : ZMod s) * (q : ZMod s)⁻¹) := by ring
          _ = (h i₀ : ZMod s) - ((h i₀ : ZMod s) - x) * 1 := by rw [mul_inv_cancel₀ hq0]
          _ = x := by ring
      refine ⟨u, 𝒜.mpr                 ⟨𝒢               _, fun i => ?_⟩, hpsi⟩
      rw [isUnit_iff_ne_zero]
      intro h0
      have hu0 : (u : ZMod s) ≠ 0 := u.ne_zero
      have hmul := congrArg (· * (u : ZMod s)⁻¹) h0
      simp only [zero_mul, add_mul, mul_assoc, mul_inv_cancel₀ hu0, mul_one] at hmul
      have hxi : (h i : ZMod s) = x := by
        rw [← hpsi]
        have h1 : (h i : ZMod s) - (h i₀ : ZMod s) = -(q : ZMod s) * (u : ZMod s)⁻¹ := by
          have : (q : ZMod s) * (u : ZMod s)⁻¹ + ((h i : ZMod s) - (h i₀ : ZMod s)) = 0 := hmul
          calc (h i : ZMod s) - (h i₀ : ZMod s) = -((q : ZMod s) * (u : ZMod s)⁻¹) := eq_neg_of_add_eq_zero_right this
            _ = -(q : ZMod s) * (u : ZMod s)⁻¹ := by ring
        calc (h i : ZMod s) = (h i₀ : ZMod s) + ((h i : ZMod s) - (h i₀ : ZMod s)) := by ring
          _ = (h i₀ : ZMod s) - (q : ZMod s) * (u : ZMod s)⁻¹ := by rw [h1]; ring
      exact hx.2 ⟨i, 𝒢               _, hxi⟩
  rw [hbij, 𝓷                           (𝓲                  _), 𝓙               , 𝔔         s]

private lemma card_G1_mul {r a b p : ℕ} [NeZero a] [NeZero b] (hcop : 𝒞           a b) (h : Fin r → ℕ) :
    ((𝒩           : Finset (ZMod (a * b))).filter
        (fun x => ∀ i : Fin r, IsUnit (x + (h i : ZMod (a * b)) * (p : ZMod (a * b))))).card =
      ((𝒩           : Finset (ZMod a)).filter
        (fun x => ∀ i : Fin r, IsUnit (x + (h i : ZMod a) * (p : ZMod a)))).card *
      ((𝒩           : Finset (ZMod b)).filter
        (fun x => ∀ i : Fin r, IsUnit (x + (h i : ZMod b) * (p : ZMod b)))).card := by
  let e := 𝓅                     hcop
  rw [← 𝔂                  ]
  refine 𝓬               (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    rw [𝒜                ] at hx
    rw [𝒵                 , 𝒜                , 𝒜                ]
    refine ⟨⟨𝒢               _, fun i => ?_⟩, ⟨𝒢               _, fun i => ?_⟩⟩
    · have hu : IsUnit (e (x + (h i : ZMod (a * b)) * (p : ZMod (a * b)))) := (hx.2 i).map e.toMonoidHom
      have hev : e (x + (h i : ZMod (a * b)) * (p : ZMod (a * b))) =
          ((e x).1 + (h i : ZMod a) * (p : ZMod a), (e x).2 + (h i : ZMod b) * (p : ZMod b)) := by
        rw [map_add, map_mul, map_natCast, map_natCast]; rfl
      rw [hev] at hu
      exact (Prod.isUnit_iff.mp hu).1
    · have hu : IsUnit (e (x + (h i : ZMod (a * b)) * (p : ZMod (a * b)))) := (hx.2 i).map e.toMonoidHom
      have hev : e (x + (h i : ZMod (a * b)) * (p : ZMod (a * b))) =
          ((e x).1 + (h i : ZMod a) * (p : ZMod a), (e x).2 + (h i : ZMod b) * (p : ZMod b)) := by
        rw [map_add, map_mul, map_natCast, map_natCast]; rfl
      rw [hev] at hu
      exact (Prod.isUnit_iff.mp hu).2
  · intro x₁ _ x₂ _ heq; exact e.injective heq
  · intro y hy
    rw [𝒵                 , 𝒜                , 𝒜                ] at hy
    refine ⟨e.symm y, 𝒜.mpr                 ⟨𝒢               _, fun i => ?_⟩, e.apply_symm_apply y⟩
    have hprod : IsUnit (y.1 + (h i : ZMod a) * (p : ZMod a), y.2 + (h i : ZMod b) * (p : ZMod b)) :=
      Prod.isUnit_iff.mpr ⟨hy.1.2 i, hy.2.2 i⟩
    have hu : IsUnit (e.symm (y.1 + (h i : ZMod a) * (p : ZMod a), y.2 + (h i : ZMod b) * (p : ZMod b))) :=
      hprod.map e.symm.toMonoidHom
    have hev : e.symm (y.1 + (h i : ZMod a) * (p : ZMod a), y.2 + (h i : ZMod b) * (p : ZMod b)) =
        e.symm y + (h i : ZMod (a * b)) * (p : ZMod (a * b)) := by
      apply e.injective
      rw [e.apply_symm_apply, map_add, map_mul, map_natCast, map_natCast, e.apply_symm_apply]; rfl
    rwa [hev] at hu

private lemma card_G2_mul {r a b q : ℕ} [NeZero a] [NeZero b] (hcop : 𝒞           a b)
    (h : Fin r → ℕ) (i₀ : Fin r) :
    ((𝒩           : Finset ((ZMod (a * b))ˣ)).filter
        (fun u : (ZMod (a * b))ˣ => ∀ i : Fin r, IsUnit ((q : ZMod (a * b)) + ((h i : ZMod (a * b)) - (h i₀ : ZMod (a * b))) * (u : ZMod (a * b))))).card =
      ((𝒩           : Finset ((ZMod a)ˣ)).filter
        (fun u : (ZMod a)ˣ => ∀ i : Fin r, IsUnit ((q : ZMod a) + ((h i : ZMod a) - (h i₀ : ZMod a)) * (u : ZMod a)))).card *
      ((𝒩           : Finset ((ZMod b)ˣ)).filter
        (fun u : (ZMod b)ˣ => ∀ i : Fin r, IsUnit ((q : ZMod b) + ((h i : ZMod b) - (h i₀ : ZMod b)) * (u : ZMod b)))).card := by
  let e := 𝓅                     hcop
  let eU : (ZMod (a * b))ˣ ≃ (ZMod a)ˣ × (ZMod b)ˣ :=
    (Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits
  rw [← 𝔂                  ]
  refine 𝓬               (fun u _ => eU u) ?_ ?_ ?_
  · intro u hu
    rw [𝒜                ] at hu
    rw [𝒵                 , 𝒜                , 𝒜                ]
    have hval : e (u : ZMod (a * b)) = (((eU u).1 : ZMod a), ((eU u).2 : ZMod b)) := rfl
    refine ⟨⟨𝒢               _, fun i => ?_⟩, ⟨𝒢               _, fun i => ?_⟩⟩
    · have hu' : IsUnit (e ((q : ZMod (a * b)) + ((h i : ZMod (a * b)) - (h i₀ : ZMod (a * b))) * (u : ZMod (a * b)))) :=
        (hu.2 i).map e.toMonoidHom
      have hev : e ((q : ZMod (a * b)) + ((h i : ZMod (a * b)) - (h i₀ : ZMod (a * b))) * (u : ZMod (a * b))) =
          ((q : ZMod a) + ((h i : ZMod a) - (h i₀ : ZMod a)) * ((eU u).1 : ZMod a),
           (q : ZMod b) + ((h i : ZMod b) - (h i₀ : ZMod b)) * ((eU u).2 : ZMod b)) := by
        rw [map_add, map_mul, map_sub, map_natCast, map_natCast, map_natCast, hval]; rfl
      rw [hev] at hu'
      exact (Prod.isUnit_iff.mp hu').1
    · have hu' : IsUnit (e ((q : ZMod (a * b)) + ((h i : ZMod (a * b)) - (h i₀ : ZMod (a * b))) * (u : ZMod (a * b)))) :=
        (hu.2 i).map e.toMonoidHom
      have hev : e ((q : ZMod (a * b)) + ((h i : ZMod (a * b)) - (h i₀ : ZMod (a * b))) * (u : ZMod (a * b))) =
          ((q : ZMod a) + ((h i : ZMod a) - (h i₀ : ZMod a)) * ((eU u).1 : ZMod a),
           (q : ZMod b) + ((h i : ZMod b) - (h i₀ : ZMod b)) * ((eU u).2 : ZMod b)) := by
        rw [map_add, map_mul, map_sub, map_natCast, map_natCast, map_natCast, hval]; rfl
      rw [hev] at hu'
      exact (Prod.isUnit_iff.mp hu').2
  · intro u₁ _ u₂ _ heq; exact eU.injective heq
  · intro v hv
    rw [𝒵                 , 𝒜                , 𝒜                ] at hv
    refine ⟨eU.symm v, 𝒜.mpr                 ⟨𝒢               _, fun i => ?_⟩, eU.apply_symm_apply v⟩
    have hval : e ((eU.symm v : (ZMod (a * b))ˣ) : ZMod (a * b)) = ((v.1 : ZMod a), (v.2 : ZMod b)) := by
      have h1 : eU (eU.symm v) = v := eU.apply_symm_apply v
      change (((eU (eU.symm v)).1 : ZMod a), ((eU (eU.symm v)).2 : ZMod b)) = _
      rw [h1]
    have hprod : IsUnit ((q : ZMod a) + ((h i : ZMod a) - (h i₀ : ZMod a)) * (v.1 : ZMod a),
        (q : ZMod b) + ((h i : ZMod b) - (h i₀ : ZMod b)) * (v.2 : ZMod b)) :=
      Prod.isUnit_iff.mpr ⟨hv.1.2 i, hv.2.2 i⟩
    have hu : IsUnit (e.symm ((q : ZMod a) + ((h i : ZMod a) - (h i₀ : ZMod a)) * (v.1 : ZMod a),
        (q : ZMod b) + ((h i : ZMod b) - (h i₀ : ZMod b)) * (v.2 : ZMod b))) :=
      hprod.map e.symm.toMonoidHom
    have hev : e.symm ((q : ZMod a) + ((h i : ZMod a) - (h i₀ : ZMod a)) * (v.1 : ZMod a),
        (q : ZMod b) + ((h i : ZMod b) - (h i₀ : ZMod b)) * (v.2 : ZMod b)) =
        (q : ZMod (a * b)) + ((h i : ZMod (a * b)) - (h i₀ : ZMod (a * b))) * ((eU.symm v : (ZMod (a * b))ˣ) : ZMod (a * b)) := by
      apply e.injective
      rw [e.apply_symm_apply, map_add, map_mul, map_sub, map_natCast, map_natCast, map_natCast, hval]; rfl
    rwa [hev] at hu

private lemma card_G1_eq_of_eq {r m n p : ℕ} [NeZero m] [NeZero n] (hmn : m = n) (h : Fin r → ℕ) :
    ((𝒩           : Finset (ZMod m)).filter
        (fun a => ∀ i : Fin r, IsUnit (a + (h i : ZMod m) * (p : ZMod m)))).card =
    ((𝒩           : Finset (ZMod n)).filter
        (fun a => ∀ i : Fin r, IsUnit (a + (h i : ZMod n) * (p : ZMod n)))).card := by
  subst hmn; rfl

private lemma card_G2_eq_of_eq {r m n q : ℕ} [NeZero m] [NeZero n] (hmn : m = n) (h : Fin r → ℕ) (i₀ : Fin r) :
    ((𝒩           : Finset ((ZMod m)ˣ)).filter
        (fun u : (ZMod m)ˣ => ∀ i : Fin r, IsUnit ((q : ZMod m) + ((h i : ZMod m) - (h i₀ : ZMod m)) * (u : ZMod m)))).card =
    ((𝒩           : Finset ((ZMod n)ˣ)).filter
        (fun u : (ZMod n)ˣ => ∀ i : Fin r, IsUnit ((q : ZMod n) + ((h i : ZMod n) - (h i₀ : ZMod n)) * (u : ZMod n)))).card := by
  subst hmn; rfl

private lemma card_G1_squarefree {r W p : ℕ} [NeZero W] (hW_sqf : Squarefree W)
    (hWp : ∀ s ∈ W.primeFactors, ¬ s ∣ p) (h : Fin r → ℕ) :
    ((𝒩           : Finset (ZMod W)).filter
        (fun a => ∀ i : Fin r, IsUnit (a + (h i : ZMod W) * (p : ZMod W)))).card =
      ∏ s ∈ W.primeFactors, (s - (𝒩.image           (fun i : Fin r => (h i : ZMod s))).card) := by
  induction hcard : W.primeFactors.card generalizing W with
  | zero =>
    have hW1 : W = 1 :=
      eq_of_squarefree_primeFactors_eq hW_sqf squarefree_one (by simp [𝓣.mp                   hcard])
    subst hW1
    rw [𝓺                         (fun _ _ _ => isUnit_of_subsingleton _)]
    simp
  | succ k ih =>
    have hne : W.primeFactors.Nonempty := 𝔓.mp               (by omega)
    obtain ⟨s, hs⟩ := hne
    have hsp : s.Prime := 𝒦                             hs
    have hsdvd : s ∣ W := 𝒬                           hs
    let W' : ℕ := W / s
    have hW_eq : W = s * W' := (𝔍                   hsdvd).symm
    have hW'_sqf : Squarefree W' := hW_sqf.squarefree_of_dvd (𝔒                  hsdvd)
    have hcop : 𝒞           s W' := by
      rw [hW_eq, 𝓗                     ] at hW_sqf
      exact hW_sqf.1
    have hpf_eq : W.primeFactors = insert s W'.primeFactors := by
      rw [hW_eq, 𝔅                    hsp.ne_zero hW'_sqf.ne_zero, hsp.primeFactors]
      simp
    have hs_not : s ∉ W'.primeFactors := fun hmem =>
      hsp.not_dvd_one (hcop.gcd_eq_one ▸ 𝓒           dvd_rfl (𝒬                           hmem))
    have hcard' : W'.primeFactors.card = k := by
      rw [hpf_eq, 𝓶                            hs_not] at hcard; omega
    have hW'p : ∀ t ∈ W'.primeFactors, ¬ t ∣ p := fun t ht =>
      hWp t (hpf_eq ▸ 𝒯                        ht)
    have : NeZero s := ⟨hsp.ne_zero⟩
    have : NeZero W' := ⟨hW'_sqf.ne_zero⟩
    rw [hpf_eq, 𝓂                  hs_not]
    have hmul := card_G1_mul hcop h (p := p)
    have h1 := card_G1_prime hsp (hWp s hs) h
    have h2 := ih hW'_sqf hW'p hcard'
    rw [card_G1_eq_of_eq hW_eq h, hmul, h1, h2]

private lemma card_G2_squarefree {r W q : ℕ} [NeZero W] (hW_sqf : Squarefree W)
    (hWq : ∀ s ∈ W.primeFactors, ¬ s ∣ q) (h : Fin r → ℕ) (i₀ : Fin r) :
    ((𝒩           : Finset ((ZMod W)ˣ)).filter
        (fun u : (ZMod W)ˣ => ∀ i : Fin r, IsUnit ((q : ZMod W) + ((h i : ZMod W) - (h i₀ : ZMod W)) * (u : ZMod W)))).card =
      ∏ s ∈ W.primeFactors, (s - (𝒩.image           (fun i : Fin r => (h i : ZMod s))).card) := by
  induction hcard : W.primeFactors.card generalizing W with
  | zero =>
    have hW1 : W = 1 :=
      eq_of_squarefree_primeFactors_eq hW_sqf squarefree_one (by simp [𝓣.mp                   hcard])
    subst hW1
    rw [𝓺                         (fun _ _ _ => isUnit_of_subsingleton _)]
    simp
  | succ k ih =>
    have hne : W.primeFactors.Nonempty := 𝔓.mp               (by omega)
    obtain ⟨s, hs⟩ := hne
    have hsp : s.Prime := 𝒦                             hs
    have hsdvd : s ∣ W := 𝒬                           hs
    let W' : ℕ := W / s
    have hW_eq : W = s * W' := (𝔍                   hsdvd).symm
    have hW'_sqf : Squarefree W' := hW_sqf.squarefree_of_dvd (𝔒                  hsdvd)
    have hcop : 𝒞           s W' := by
      rw [hW_eq, 𝓗                     ] at hW_sqf
      exact hW_sqf.1
    have hpf_eq : W.primeFactors = insert s W'.primeFactors := by
      rw [hW_eq, 𝔅                    hsp.ne_zero hW'_sqf.ne_zero, hsp.primeFactors]
      simp
    have hs_not : s ∉ W'.primeFactors := fun hmem =>
      hsp.not_dvd_one (hcop.gcd_eq_one ▸ 𝓒           dvd_rfl (𝒬                           hmem))
    have hcard' : W'.primeFactors.card = k := by
      rw [hpf_eq, 𝓶                            hs_not] at hcard; omega
    have hW'q : ∀ t ∈ W'.primeFactors, ¬ t ∣ q := fun t ht =>
      hWq t (hpf_eq ▸ 𝒯                        ht)
    have : NeZero s := ⟨hsp.ne_zero⟩
    have : NeZero W' := ⟨hW'_sqf.ne_zero⟩
    rw [hpf_eq, 𝓂                  hs_not]
    have hmul := card_G2_mul hcop h i₀ (q := q)
    have h1 := card_G2_prime hsp (hWq s hs) h i₀
    have h2 := ih hW'_sqf hW'q hcard'
    rw [card_G2_eq_of_eq hW_eq h i₀, hmul, h1, h2]

/- ## Section 3: Sieve Weight Definition and Pointwise Upper Bound -/

private noncomputable def sieveWeight {r : ℕ} (h : Fin r → ℕ) (T : Finset ℤ) (W : ℕ)
    (D : Finset (Fin r → ℕ)) (lam : (Fin r → ℕ) → ℝ) (p : ℕ) (n : ℤ) : ℝ :=
  if n ∈ T ∧ ∀ i : Fin r, IsUnit (((n + (h i : ℤ) * (p : ℤ)) : ℤ) : ZMod W) then
    (∑ d ∈ D.filter (fun d => ∀ i : Fin r, (d i : ℤ) ∣ n + (h i : ℤ) * (p : ℤ)), lam d) ^ 2
  else 0

private lemma no_cross_prime_dvd {r K D₀ R p : ℕ}
    (hD_primes : ∀ s : ℕ, s.Prime → s ≤ D₀ → s ∣ K)
    (h2r2 : 2 * r ^ 2 ≤ D₀) (hp : p.Prime) (hRp : R < p)
    (h : Fin r → ℕ) (hh_inj : 𝓎                  h) (hh_le : ∀ i, h i ≤ 2 * r ^ 2)
    {d e : Fin r → ℕ} (_hd_sqf : Squarefree (∏ i, d i)) (hd_cop : 𝒞           (∏ i, d i) K)
    (hd_le : ∏ i, d i ≤ R) (hd_pos : ∀ i, 1 ≤ d i)
    {n : ℤ} {i j : Fin r} (hij : i ≠ j)
    (hdi : (d i : ℤ) ∣ n + (h i : ℤ) * (p : ℤ)) (hej : (e j : ℤ) ∣ n + (h j : ℤ) * (p : ℤ)) :
    𝒞           (d i) (e j) := by
  by_contra hnc
  obtain ⟨s, hsp, hsgcd⟩ := 𝓼                        hnc
  have hsd : s ∣ d i := hsgcd.trans (𝔙                _ _)
  have hse : s ∣ e j := hsgcd.trans (𝔗                 _ _)
  have hs_gt : D₀ < s := by
    by_contra hle
    have hs_prod : s ∣ ∏ k, d k := hsd.trans (𝒥                      d (𝒢               i))
    have := 𝓒           hs_prod (hD_primes s hsp (by omega))
    rw [hd_cop.gcd_eq_one] at this; exact hsp.not_dvd_one this
  have hs_leR : s ≤ R := by
    have hpos : 0 < ∏ k, d k := 𝒿               fun k _ => 𝒪                  𝒱               (hd_pos k)
    exact (𝒻             hpos (hsd.trans (𝒥                      d (𝒢               i)))).trans hd_le
  have hsd_z : (s : ℤ) ∣ n + (h i : ℤ) * (p : ℤ) := (𝓔.mpr                       hsd).trans hdi
  have hse_z : (s : ℤ) ∣ n + (h j : ℤ) * (p : ℤ) := (𝓔.mpr                       hse).trans hej
  have hsub : (s : ℤ) ∣ ((h i : ℤ) - (h j : ℤ)) * (p : ℤ) := by
    have h1 := dvd_sub hsd_z hse_z
    simpa [sub_mul] using h1
  have hsp_int : Prime (s : ℤ) := Nat.prime_iff_prime_int.mp hsp
  rcases hsp_int.dvd_or_dvd hsub with hdiff | hsp_z
  · have hnat : s ∣ ((h i : ℤ) - (h j : ℤ)).natAbs := 𝓯.mp               hdiff
    have hne : ((h i : ℤ) - (h j : ℤ)).natAbs ≠ 0 := by
      intro h0; exact hij (hh_inj (by omega))
    have hle : ((h i : ℤ) - (h j : ℤ)).natAbs ≤ 2 * r ^ 2 := by
      have hi := hh_le i; have hj := hh_le j; omega
    have hs_le_abs : s ≤ ((h i : ℤ) - (h j : ℤ)).natAbs := 𝒻             (𝓧                  hne) hnat
    omega
  · have hsp_nat : s ∣ p := 𝓔.mp                       hsp_z
    have hs_eq_p : s = p := (hp.eq_one_or_self_of_dvd s hsp_nat).resolve_left hsp.ne_one
    omega

private lemma pointwise_w_bound {r K D₀ R W p : ℕ}
    (hD_primes : ∀ s : ℕ, s.Prime → s ≤ D₀ → s ∣ K)
    (h2r2 : 2 * r ^ 2 ≤ D₀) (hp : p.Prime) (hRp : R < p)
    (h : Fin r → ℕ) (hh_inj : 𝓎                  h) (hh_le : ∀ i, h i ≤ 2 * r ^ 2)
    (T : Finset ℤ) (D : Finset (Fin r → ℕ))
    (hD_props : ∀ d ∈ D, (∀ i, 1 ≤ d i) ∧ Squarefree (∏ i, d i) ∧ 𝒞           (∏ i, d i) K ∧ ∏ i, d i ≤ R)
    (lam : (Fin r → ℕ) → ℝ) (Λ : ℝ) (hΛ_nn : 0 ≤ Λ) (hΛ : ∀ d ∈ D, |lam d| ≤ Λ) :
    (∀ n, 0 ≤ sieveWeight h T W D lam p n) ∧
    (∀ n, n ∉ T → sieveWeight h T W D lam p n = 0) ∧
    (∀ n, sieveWeight h T W D lam p n ≤ ((R : ℝ) * Λ) ^ 2) := by
  refine ⟨fun n => ?_, fun n hn => ?_, fun n => ?_⟩
  · dsimp only [sieveWeight]; split_ifs; exact sq_nonneg _; exact le_rfl
  · dsimp only [sieveWeight]; rw [if_neg]; exact fun h1 => hn h1.1
  · dsimp only [sieveWeight]
    split_ifs with hcond
    · set F := D.filter (fun d => ∀ i : Fin r, (d i : ℤ) ∣ n + (h i : ℤ) * (p : ℤ))
      have hcard_F : F.card ≤ R := by
        have hinj : 𝓽         (fun d : Fin r → ℕ => ∏ i, d i) (F : Set (Fin r → ℕ)) := by
          intro d₁ hd₁ d₂ hd₂ heq
          rw [𝓈             , 𝒜                ] at hd₁ hd₂
          have hp₁ := hD_props d₁ hd₁.1
          have hp₂ := hD_props d₂ hd₂.1
          funext i
          have hsq1 : Squarefree (d₁ i) := hp₁.2.1.squarefree_of_dvd (𝒥                      d₁ (𝒢               i))
          have hsq2 : Squarefree (d₂ i) := hp₂.2.1.squarefree_of_dvd (𝒥                      d₂ (𝒢               i))
          apply eq_of_squarefree_primeFactors_eq hsq1 hsq2
          ext s
          simp only [𝓇                   ]
          constructor
          · rintro ⟨hsp, hsd1, _⟩
            dsimp only at heq
            have hs_prod : s ∣ ∏ j, d₂ j := heq ▸ hsd1.trans (𝒥                      d₁ (𝒢               i))
            obtain ⟨j, _, hsd2⟩ := (Prime.dvd_finsetProd_iff hsp.prime d₂).mp hs_prod
            have hij : i = j := by
              by_contra hne
              have hcop := no_cross_prime_dvd hD_primes h2r2 hp hRp h hh_inj hh_le
                hp₁.2.1 hp₁.2.2.1 hp₁.2.2.2 hp₁.1 hne (hd₁.2 i) (hd₂.2 j)
              exact hsp.not_dvd_one (hcop.gcd_eq_one ▸ 𝓒           hsd1 hsd2)
            subst hij
            exact ⟨hsp, hsd2, (by have := hp₂.1 i; omega)⟩
          · rintro ⟨hsp, hsd2, _⟩
            dsimp only at heq
            have hs_prod : s ∣ ∏ j, d₁ j := heq.symm ▸ hsd2.trans (𝒥                      d₂ (𝒢               i))
            obtain ⟨j, _, hsd1⟩ := (Prime.dvd_finsetProd_iff hsp.prime d₁).mp hs_prod
            have hij : i = j := by
              by_contra hne
              have hcop := no_cross_prime_dvd hD_primes h2r2 hp hRp h hh_inj hh_le
                hp₂.2.1 hp₂.2.2.1 hp₂.2.2.2 hp₂.1 hne (hd₂.2 i) (hd₁.2 j)
              exact hsp.not_dvd_one (hcop.gcd_eq_one ▸ 𝓒           hsd2 hsd1)
            subst hij
            exact ⟨hsp, hsd1, (by have := hp₁.1 i; omega)⟩
        have hmaps : Set.MapsTo (fun d : Fin r → ℕ => ∏ i, d i) (F : Set (Fin r → ℕ)) ((𝒹          1 R : Finset ℕ) : Set ℕ) := by
          intro d hd
          rw [𝓈             , 𝒜                ] at hd
          have hpd := hD_props d hd.1
          exact 𝓈.mpr              (𝒲.mpr             
            ⟨𝒿               fun i _ => 𝒪                  𝒱               (hpd.1 i), hpd.2.2.2⟩)
        have hle := 𝓠                            (fun d : Fin r → ℕ => ∏ i, d i) hmaps hinj
        simpa [Nat.card_Icc] using hle
      have habs : |∑ d ∈ F, lam d| ≤ (R : ℝ) * Λ := by
        calc |∑ d ∈ F, lam d| ≤ ∑ d ∈ F, |lam d| := 𝒴                         _ _
          _ ≤ ∑ _d ∈ F, Λ := 𝒷                 fun d hd => hΛ d (𝒜.mp                 hd).1
          _ = (F.card : ℝ) * Λ := by rw [𝓀               , nsmul_eq_mul]
          _ ≤ (R : ℝ) * Λ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_F) hΛ_nn
      calc (∑ d ∈ F, lam d) ^ 2 = |∑ d ∈ F, lam d| ^ 2 := (sq_abs _).symm
        _ ≤ ((R : ℝ) * Λ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    · exact sq_nonneg _

/- ## Section 4: `S_1` Expansion via CRT and Interval AP Counting -/

private lemma int_natCast_lcm_dvd_iff (a b : ℕ) (z : ℤ) :
    ((Nat.lcm a b : ℕ) : ℤ) ∣ z ↔ (a : ℤ) ∣ z ∧ (b : ℤ) ∣ z := by
  rw [𝓯              , 𝓯              , 𝓯              ]
  exact ⟨fun h => ⟨(𝔚                a b).trans h, (𝔘                 a b).trans h⟩,
    fun ⟨ha, hb⟩ => Nat.lcm_dvd ha hb⟩

private lemma lcm_pairwise_coprime {r : ℕ} {d e : Fin r → ℕ}
    (hd_sqf : Squarefree (∏ i, d i)) (he_sqf : Squarefree (∏ i, e i))
    (hcross : ∀ i j : Fin r, i ≠ j → 𝒞           (d i) (e j)) :
    ∀ i j : Fin r, i ≠ j → 𝒞           (Nat.lcm (d i) (e i)) (Nat.lcm (d j) (e j)) := by
  have hsq_cop : ∀ (f : Fin r → ℕ), Squarefree (∏ i, f i) → ∀ i j : Fin r, i ≠ j → 𝒞           (f i) (f j) := by
    intro f hf i j hij
    have hprod_dvd : f i * f j ∣ ∏ k, f k := by
      have h1 : f i * f j = ∏ k ∈ ({i, j} : Finset (Fin r)), f k := by
        rw [𝔩                hij]
      rw [h1]
      exact 𝔭                              _ _ f (𝓲                  _)
    exact (𝓗.mp                      (hf.squarefree_of_dvd hprod_dvd)).1
  intro i j hij
  have hdd := hsq_cop d hd_sqf i j hij
  have hee := hsq_cop e he_sqf i j hij
  have hde := hcross i j hij
  have hed := (hcross j i hij.symm).symm
  have hmul_cop : 𝒞           (d i * e i) (d j * e j) :=
    (hdd.mul_right hde).mul_left (hed.mul_right hee)
  exact (hmul_cop.coprime_dvd_left (𝒶               _ _)).coprime_dvd_right (𝒶               _ _)

private lemma S1_expansion_bound {r K D₀ R W p y_floor : ℕ}
    (hW_sqf : Squarefree W) (hW_dvd_K : W ∣ K)
    (hD_primes : ∀ s : ℕ, s.Prime → s ≤ D₀ → s ∣ K)
    (h2r2 : 2 * r ^ 2 ≤ D₀) (hp : p.Prime) (hRp : R < p)
    (hWp : ∀ s ∈ W.primeFactors, ¬ s ∣ p)
    (h : Fin r → ℕ) (hh_inj : 𝓎                  h) (hh_le : ∀ i, h i ≤ 2 * r ^ 2)
    (D : Finset (Fin r → ℕ))
    (hD_props : ∀ d ∈ D, (∀ i, 1 ≤ d i) ∧ Squarefree (∏ i, d i) ∧ 𝒞           (∏ i, d i) K ∧ ∏ i, d i ≤ R)
    (lam : (Fin r → ℕ) → ℝ) :
    let T := 𝒹          (-(y_floor : ℤ)) (y_floor : ℤ)
    let G_W := ∏ s ∈ W.primeFactors, (s - (𝒩.image           (fun i : Fin r => (h i : ZMod s))).card)
    let Q1 := ∑ d ∈ D, ∑ e ∈ D,
      if (∀ i j : Fin r, i ≠ j → 𝒞           (d i) (e j)) then
        lam d * lam e / ((∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ)
      else 0
    |(∑ n ∈ T, sieveWeight h T W D lam p n) - ((G_W : ℝ) / (W : ℝ)) * (2 * (y_floor : ℝ) + 1) * Q1| ≤
      (W : ℝ) * (∑ d ∈ D, |lam d|) ^ 2 := by
  intro T G_W Q1
  have : NeZero W := ⟨hW_sqf.ne_zero⟩
  have hW_pos : 1 ≤ W := 𝓧                  hW_sqf.ne_zero
  -- Step 1: Swap order of summation in ∑ n ∈ T, sieveWeight h T W D lam p n!
  let cnt : (Fin r → ℕ) → (Fin r → ℕ) → ℕ := fun d e =>
    (T.filter (fun n => (∀ i : Fin r, IsUnit (((n + (h i : ℤ) * (p : ℤ)) : ℤ) : ZMod W)) ∧
      (∀ i : Fin r, ((Nat.lcm (d i) (e i) : ℕ) : ℤ) ∣ n + (h i : ℤ) * (p : ℤ)))).card
  have hexpand : ∑ n ∈ T, sieveWeight h T W D lam p n =
      ∑ d ∈ D, ∑ e ∈ D, lam d * lam e * (cnt d e : ℝ) := by
    have hstep1 : ∑ n ∈ T, sieveWeight h T W D lam p n =
        ∑ n ∈ T, ∑ d ∈ D, ∑ e ∈ D,
          if (∀ i : Fin r, IsUnit (((n + (h i : ℤ) * (p : ℤ)) : ℤ) : ZMod W)) ∧
              (∀ i : Fin r, ((Nat.lcm (d i) (e i) : ℕ) : ℤ) ∣ n + (h i : ℤ) * (p : ℤ)) then
            lam d * lam e
          else 0 := by
      apply 𝒰                rfl; intro n hn
      dsimp only [sieveWeight]
      by_cases hU : ∀ i : Fin r, IsUnit (((n + (h i : ℤ) * (p : ℤ)) : ℤ) : ZMod W)
      · rw [if_pos ⟨hn, hU⟩, sq, 𝓓                , 𝓰             ]
        apply 𝒰                rfl; intro d _
        rw [𝒽             ]
        apply 𝒰                rfl; intro e _
        by_cases hd : ∀ i, (d i : ℤ) ∣ n + (h i : ℤ) * (p : ℤ) <;>
        by_cases he : ∀ i, (e i : ℤ) ∣ n + (h i : ℤ) * (p : ℤ)
        · have hlcm : ∀ i, ((Nat.lcm (d i) (e i) : ℕ) : ℤ) ∣ n + (h i : ℤ) * (p : ℤ) :=
            fun i => (int_natCast_lcm_dvd_iff (d i) (e i) _).mpr ⟨hd i, he i⟩
          rw [if_pos hd, if_pos he, if_pos ⟨hU, hlcm⟩]
        · have hnlcm : ¬ ∀ i, ((Nat.lcm (d i) (e i) : ℕ) : ℤ) ∣ n + (h i : ℤ) * (p : ℤ) :=
            fun hl => he fun i => ((int_natCast_lcm_dvd_iff (d i) (e i) _).mp (hl i)).2
          rw [if_pos hd, if_neg he, mul_zero, if_neg (fun hc => hnlcm hc.2)]
        · have hnlcm : ¬ ∀ i, ((Nat.lcm (d i) (e i) : ℕ) : ℤ) ∣ n + (h i : ℤ) * (p : ℤ) :=
            fun hl => hd fun i => ((int_natCast_lcm_dvd_iff (d i) (e i) _).mp (hl i)).1
          rw [if_neg hd, zero_mul, if_neg (fun hc => hnlcm hc.2)]
        · have hnlcm : ¬ ∀ i, ((Nat.lcm (d i) (e i) : ℕ) : ℤ) ∣ n + (h i : ℤ) * (p : ℤ) :=
            fun hl => hd fun i => ((int_natCast_lcm_dvd_iff (d i) (e i) _).mp (hl i)).1
          rw [if_neg hd, zero_mul, if_neg (fun hc => hnlcm hc.2)]
      · rw [if_neg (fun hc => hU hc.2)]
        symm
        apply 𝓥                 ; intro d _
        apply 𝓥                 ; intro e _
        rw [if_neg (fun hc => hU hc.1)]
    rw [hstep1, 𝓜              ]
    apply 𝒰                rfl; intro d _
    rw [𝓜              ]
    apply 𝒰                rfl; intro e _
    rw [← 𝓓                , 𝓀               , nsmul_eq_mul, mul_comm]
  -- Step 2: Estimate cnt d e for each d, e ∈ D!
  have hcnt_est : ∀ d ∈ D, ∀ e ∈ D,
      |(cnt d e : ℝ) -
        if (∀ i j : Fin r, i ≠ j → 𝒞           (d i) (e j)) then
          ((G_W : ℝ) / (W : ℝ)) * (2 * (y_floor : ℝ) + 1) / ((∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ)
        else 0| ≤ (W : ℝ) := by
    intro d hd e he
    have hpd := hD_props d hd
    have hpe := hD_props e he
    by_cases hcross : ∀ i j : Fin r, i ≠ j → 𝒞           (d i) (e j)
    · rw [if_pos hcross]
      let m : Fin r → ℕ := fun i => Nat.lcm (d i) (e i)
      let Q : ℕ := ∏ i : Fin r, m i
      have hm_cop : ∀ i ∈ (𝒩           : Finset (Fin r)), ∀ j ∈ (𝒩           : Finset (Fin r)),
          i ≠ j → 𝒞           (m i) (m j) := fun i _ j _ hij =>
        lcm_pairwise_coprime hpd.2.1 hpe.2.1 hcross i j hij
      have hQ_pos : 1 ≤ Q := 𝒿               fun i _ =>
        𝓱           (𝒪                  𝒱               (hpd.1 i)) (𝒪                  𝒱               (hpe.1 i))
      have hcop_WQ : 𝒞           W Q := by
        rw [𝓆                         ]
        intro i _
        have hdi_cop : 𝒞           W (d i) :=
          ((hpd.2.2.1.coprime_dvd_left (𝒥                      d (𝒢               i))).coprime_dvd_right hW_dvd_K).symm
        have hei_cop : 𝒞           W (e i) :=
          ((hpe.2.2.1.coprime_dvd_left (𝒥                      e (𝒢               i))).coprime_dvd_right hW_dvd_K).symm
        exact (hdi_cop.mul_right hei_cop).coprime_dvd_right (𝒶               _ _)
      obtain ⟨c_Q, hc_Q⟩ := crt_system_int 𝒩           m hm_cop (fun i => -((h i : ℤ) * (p : ℤ)))
      let G1 : Finset (ZMod W) := (𝒩           : Finset (ZMod W)).filter
        (fun a => ∀ i : Fin r, IsUnit (a + (h i : ZMod W) * (p : ZMod W)))
      have hG1_card : G1.card = G_W := card_G1_squarefree hW_sqf hWp h
      let eWQ := 𝓅                     hcop_WQ
      have hcnt_sum : cnt d e = ∑ a ∈ G1, (T.filter (fun n : ℤ => (n : ZMod (W * Q)) = eWQ.symm (a, c_Q))).card := by
        dsimp only [cnt]
        rw [← 𝔃                  ]
        · congr 1; ext n
          simp only [𝒜                , 𝔄                 , G1, 𝒢              , true_and]
          constructor
          · rintro ⟨hnT, hU, hdvd⟩
            refine ⟨(n : ZMod W), ?_, hnT, ?_⟩
            · intro i; simpa [𝓵           , 𝓴           , 𝓃               ] using hU i
            · apply eWQ.injective
              have he_int : eWQ (n : ZMod (W * Q)) = ((n : ZMod W), (n : ZMod Q)) :=
                map_intCast eWQ n
              rw [he_int, eWQ.apply_symm_apply]
              ext
              · rfl
              · exact (hc_Q n).mpr fun i _ => by simpa [sub_neg_eq_add] using hdvd i
          · rintro ⟨a, haU, hnT, hmod⟩
            have he_int : eWQ (n : ZMod (W * Q)) = ((n : ZMod W), (n : ZMod Q)) :=
              map_intCast eWQ n
            have h2 := congrArg eWQ hmod
            rw [he_int, eWQ.apply_symm_apply] at h2
            have hnW : (n : ZMod W) = a := congrArg Prod.fst h2
            have hnQ : (n : ZMod Q) = c_Q := congrArg Prod.snd h2
            refine ⟨hnT, fun i => ?_, fun i => ?_⟩
            · simpa [𝓵           , 𝓴           , 𝓃               , hnW] using haU i
            · simpa [sub_neg_eq_add] using (hc_Q n).mp hnQ i (𝒢               i)
        · intro a₁ _ a₂ _ hne
          dsimp only [𝔏             ]
          rw [𝓾                   ]
          intro n hn1 hn2
          rw [𝒜                ] at hn1 hn2
          have := eWQ.symm.injective (hn1.2.symm.trans hn2.2)
          exact hne (congrArg Prod.fst this)
      rw [hcnt_sum, 𝔡           ]
      have hmain_eq : ((G_W : ℝ) / (W : ℝ)) * (2 * (y_floor : ℝ) + 1) / (Q : ℝ) =
          ∑ _a ∈ G1, (((y_floor : ℤ) - -(y_floor : ℤ) + 1 : ℤ) : ℝ) / ((W * Q : ℕ) : ℝ) := by
        rw [𝓀               , hG1_card, nsmul_eq_mul]
        push_cast; ring
      rw [hmain_eq, ← 𝒾                     ]
      have hle_sum : |∑ a ∈ G1, (((T.filter (fun n : ℤ => (n : ZMod (W * Q)) = eWQ.symm (a, c_Q))).card : ℝ) -
            (((y_floor : ℤ) - -(y_floor : ℤ) + 1 : ℤ) : ℝ) / ((W * Q : ℕ) : ℝ))| ≤ (G1.card : ℝ) := by
        calc _ ≤ ∑ a ∈ G1, |((T.filter (fun n : ℤ => (n : ZMod (W * Q)) = eWQ.symm (a, c_Q))).card : ℝ) -
                (((y_floor : ℤ) - -(y_floor : ℤ) + 1 : ℤ) : ℝ) / ((W * Q : ℕ) : ℝ)| :=
              𝒴                         _ _
          _ ≤ ∑ _a ∈ G1, (1 : ℝ) :=
              𝒷                 fun a _ =>
                interval_ap_count (a := -(y_floor : ℤ)) (b := (y_floor : ℤ)) (by omega) (𝓁           hW_pos hQ_pos) _
          _ = (G1.card : ℝ) := by simp
      have hG1_le_W : (G1.card : ℝ) ≤ (W : ℝ) := by
        have h1 : G1.card ≤ (𝒩           : Finset (ZMod W)).card := 𝓭                     _ _
        rw [𝓙               , 𝔔         W] at h1
        exact_mod_cast h1
      exact hle_sum.trans hG1_le_W
    · rw [if_neg hcross, sub_zero]
      have hcnt0 : cnt d e = 0 := by
        rw [𝓣                  , 𝓸                         ]
        intro n _ ⟨_, hdvd⟩
        push Not at hcross
        obtain ⟨i, j, hij, hnc⟩ := hcross
        have hdi : (d i : ℤ) ∣ n + (h i : ℤ) * (p : ℤ) := ((int_natCast_lcm_dvd_iff _ _ _).mp (hdvd i)).1
        have hej : (e j : ℤ) ∣ n + (h j : ℤ) * (p : ℤ) := ((int_natCast_lcm_dvd_iff _ _ _).mp (hdvd j)).2
        exact hnc (no_cross_prime_dvd hD_primes h2r2 hp hRp h hh_inj hh_le
          hpd.2.1 hpd.2.2.1 hpd.2.2.2 hpd.1 hij hdi hej)
      rw [hcnt0, 𝔟            , abs_zero]
      positivity
  -- Step 3: Combine via triangle inequality!
  rw [hexpand]
  have hQ1_rew : ((G_W : ℝ) / (W : ℝ)) * (2 * (y_floor : ℝ) + 1) * Q1 =
      ∑ d ∈ D, ∑ e ∈ D, lam d * lam e *
        if (∀ i j : Fin r, i ≠ j → 𝒞           (d i) (e j)) then
          ((G_W : ℝ) / (W : ℝ)) * (2 * (y_floor : ℝ) + 1) / ((∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ)
        else 0 := by
    dsimp only [Q1]
    rw [𝒽             ]; apply 𝒰                rfl; intro d _
    rw [𝒽             ]; apply 𝒰                rfl; intro e _
    split_ifs <;> ring
  rw [hQ1_rew, ← 𝒾                     ]
  calc |∑ d ∈ D, ((∑ e ∈ D, lam d * lam e * (cnt d e : ℝ)) -
          ∑ e ∈ D, lam d * lam e *
            if (∀ i j : Fin r, i ≠ j → 𝒞           (d i) (e j)) then
              ((G_W : ℝ) / (W : ℝ)) * (2 * (y_floor : ℝ) + 1) / ((∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ)
            else 0)|
      ≤ ∑ d ∈ D, |(∑ e ∈ D, lam d * lam e * (cnt d e : ℝ)) -
          ∑ e ∈ D, lam d * lam e *
            if (∀ i j : Fin r, i ≠ j → 𝒞           (d i) (e j)) then
              ((G_W : ℝ) / (W : ℝ)) * (2 * (y_floor : ℝ) + 1) / ((∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ)
            else 0| := 𝒴                         _ _
    _ ≤ ∑ d ∈ D, ∑ e ∈ D, |lam d * lam e| * (W : ℝ) := by
        apply 𝒷                ; intro d hd
        rw [← 𝒾                     ]
        refine (𝒴                         _ _).trans (𝒷                 fun e he => ?_)
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (hcnt_est d hd e he) (abs_nonneg _)
    _ = (W : ℝ) * (∑ d ∈ D, |lam d|) ^ 2 := by
        simp_rw [abs_mul, mul_assoc, ← 𝒽             ]
        rw [← 𝓰             , sq]
        have : ∑ e ∈ D, |lam e| * (W : ℝ) = (∑ e ∈ D, |lam e|) * (W : ℝ) := (𝓰              _ _ _).symm
        rw [this]; ring

/- ## Section 5: Fiber Count, Euler Product, `S_2` Expansion + Cauchy-Schwarz BV, and Main Theorem -/

private lemma int_isUnit_zmod_of_coprime {m : ℕ} (hm : 1 ≤ m) {z : ℤ} (hcop : 𝒞           z.natAbs m) :
    IsUnit (z : ZMod m) := by
  have : NeZero m := ⟨by omega⟩
  have hu : IsUnit ((z.natAbs : ℕ) : ZMod m) := (𝓪                       z.natAbs m).mpr hcop
  rcases Int.natAbs_eq z with hpos | hneg
  · have hcast : (z : ZMod m) = ((z.natAbs : ℕ) : ZMod m) := by
      conv_lhs => rw [hpos]
      exact 𝓃                z.natAbs
    rwa [hcast]
  · have hcast : (z : ZMod m) = -((z.natAbs : ℕ) : ZMod m) := by
      conv_lhs => rw [hneg]
      rw [Int.cast_neg, 𝓃               ]
    rw [hcast]
    exact hu.neg

private lemma fiber_card_le {r : ℕ} (D : Finset (Fin r → ℕ))
    (hD_sqf : ∀ d ∈ D, Squarefree (∏ i, d i))
    (Q : ℕ) (hQ_sqf : Squarefree Q) :
    ((D ×ˢ D).filter (fun de =>
        (∀ i j : Fin r, i ≠ j → 𝒞           (de.1 i) (de.2 j)) ∧
        (∏ i : Fin r, Nat.lcm (de.1 i) (de.2 i)) = Q)).card ≤
      (3 * r) ^ Q.primeFactors.card := by
  classical
  set F := (D ×ˢ D).filter (fun de =>
    (∀ i j : Fin r, i ≠ j → 𝒞           (de.1 i) (de.2 j)) ∧
    (∏ i : Fin r, Nat.lcm (de.1 i) (de.2 i)) = Q)
  -- For any de ∈ F and prime s ∈ Q.primeFactors, there exists a unique i : Fin r with s ∣ lcm (de.1 i) (de.2 i)!
  have hex_i : ∀ de ∈ F, ∀ s ∈ Q.primeFactors, ∃ i : Fin r, s ∣ Nat.lcm (de.1 i) (de.2 i) := by
    intro de hde s hs
    rw [𝒜                ] at hde
    have hsp := 𝒦                             hs
    have hsdvd : s ∣ ∏ i : Fin r, Nat.lcm (de.1 i) (de.2 i) := hde.2.2.symm ▸ 𝒬                           hs
    obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff hsp.prime (fun j => Nat.lcm (de.1 j) (de.2 j))).mp hsdvd
    exact ⟨i, hi⟩
  have huniq_i : ∀ de ∈ F, ∀ s ∈ Q.primeFactors, ∀ i j : Fin r,
      s ∣ Nat.lcm (de.1 i) (de.2 i) → s ∣ Nat.lcm (de.1 j) (de.2 j) → i = j := by
    intro de hde s hs i j hi hj
    rw [𝒜                , 𝒵                 ] at hde
    by_contra hne
    have hcop := lcm_pairwise_coprime (hD_sqf de.1 hde.1.1) (hD_sqf de.2 hde.1.2) hde.2.1 i j hne
    exact (𝒦                             hs).not_dvd_one (hcop.gcd_eq_one ▸ 𝓒           hi hj)
  -- Handle r = 0 separately so Fin r is Nonempty
  by_cases hr0 : r = 0
  · subst hr0
    by_cases hF : F.Nonempty
    · obtain ⟨de, hde⟩ := hF
      have hQ1 : Q = 1 := by simpa using (𝒜.mp                 hde).2.2.symm
      subst hQ1
      have hcard1 : F.card ≤ 1 := by
        refine 𝔲.mpr                  fun a _ b _ => ?_
        ext i <;> exact Fin.elim0 i
      simpa using hcard1
    · rw [𝔰.mp                                hF, 𝔴                ]; exact Nat.zero_le _
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  let enc' : (Fin r → ℕ) × (Fin r → ℕ) → (↥Q.primeFactors → Fin 3 × Fin r) := fun de s =>
    if hmem : de ∈ F then
      let i := Classical.choose (hex_i de hmem s.1 s.2)
      let st : Fin 3 :=
        if s.1 ∣ de.1 i then
          if s.1 ∣ de.2 i then 2 else 0
        else 1
      (st, i)
    else (0, ⟨0, by omega⟩)
  have hinj : 𝓽         enc' (F : Set ((Fin r → ℕ) × (Fin r → ℕ))) := by
    intro a ha b hb heq
    rw [𝓈             ] at ha hb
    have ha_p := 𝒜.mp                 ha
    have hb_p := 𝒜.mp                 hb
    have ha_pr := 𝒵.mp                  ha_p.1
    have hb_pr := 𝒵.mp                  hb_p.1
    have hkey : ∀ (de : (Fin r → ℕ) × (Fin r → ℕ)) (hde : de ∈ F) (i : Fin r) (s : ℕ),
        (s ∈ (de.1 i).primeFactors ↔ ∃ hs : s ∈ Q.primeFactors,
          (enc' de ⟨s, hs⟩).2 = i ∧ ((enc' de ⟨s, hs⟩).1 = 0 ∨ (enc' de ⟨s, hs⟩).1 = 2)) ∧
        (s ∈ (de.2 i).primeFactors ↔ ∃ hs : s ∈ Q.primeFactors,
          (enc' de ⟨s, hs⟩).2 = i ∧ ((enc' de ⟨s, hs⟩).1 = 1 ∨ (enc' de ⟨s, hs⟩).1 = 2)) := by
      intro de hde i s
      have hde_f := 𝒜.mp                 hde
      have hde_pr := 𝒵.mp                  hde_f.1
      have hsq1 : Squarefree (de.1 i) := (hD_sqf de.1 hde_pr.1).squarefree_of_dvd (𝒥                      de.1 (𝒢               i))
      have hsq2 : Squarefree (de.2 i) := (hD_sqf de.2 hde_pr.2).squarefree_of_dvd (𝒥                      de.2 (𝒢               i))
      constructor
      · constructor
        · intro hs1
          have hsp := 𝒦                             hs1
          have hsd1 := 𝒬                           hs1
          have hslcm : s ∣ Nat.lcm (de.1 i) (de.2 i) := hsd1.trans (𝔚                _ _)
          have hsQ : s ∈ Q.primeFactors := 𝓇.mpr                    ⟨hsp,
            hde_f.2.2 ▸ hslcm.trans (𝒥                      (fun j => Nat.lcm (de.1 j) (de.2 j)) (𝒢               i)),
            hQ_sqf.ne_zero⟩
          refine ⟨hsQ, ?_, ?_⟩
          · dsimp only [enc']; rw [dif_pos hde]
            exact huniq_i de hde s hsQ _ i (Classical.choose_spec (hex_i de hde s hsQ)) hslcm
          · dsimp only [enc']; rw [dif_pos hde]
            have hi_eq : Classical.choose (hex_i de hde s hsQ) = i :=
              huniq_i de hde s hsQ _ i (Classical.choose_spec (hex_i de hde s hsQ)) hslcm
            rw [hi_eq, if_pos hsd1]; split_ifs <;> simp
        · rintro ⟨hsQ, hi_eq, hst⟩
          dsimp only [enc'] at hi_eq hst
          rw [dif_pos hde] at hi_eq hst
          dsimp only at hi_eq hst
          rw [hi_eq] at hst
          have hsd1 : s ∣ de.1 i := by
            by_contra hnd
            rw [if_neg hnd] at hst
            rcases hst with h | h <;> exact absurd h (by decide)
          exact 𝓇.mpr                    ⟨𝒦                             hsQ, hsd1, hsq1.ne_zero⟩
      · constructor
        · intro hs2
          have hsp := 𝒦                             hs2
          have hsd2 := 𝒬                           hs2
          have hslcm : s ∣ Nat.lcm (de.1 i) (de.2 i) := hsd2.trans (𝔘                 _ _)
          have hsQ : s ∈ Q.primeFactors := 𝓇.mpr                    ⟨hsp,
            hde_f.2.2 ▸ hslcm.trans (𝒥                      (fun j => Nat.lcm (de.1 j) (de.2 j)) (𝒢               i)),
            hQ_sqf.ne_zero⟩
          refine ⟨hsQ, ?_, ?_⟩
          · dsimp only [enc']; rw [dif_pos hde]
            exact huniq_i de hde s hsQ _ i (Classical.choose_spec (hex_i de hde s hsQ)) hslcm
          · dsimp only [enc']; rw [dif_pos hde]
            have hi_eq : Classical.choose (hex_i de hde s hsQ) = i :=
              huniq_i de hde s hsQ _ i (Classical.choose_spec (hex_i de hde s hsQ)) hslcm
            rw [hi_eq]; by_cases h1 : s ∣ de.1 i
            · rw [if_pos h1, if_pos hsd2]; right; rfl
            · rw [if_neg h1]; left; rfl
        · rintro ⟨hsQ, hi_eq, hst⟩
          dsimp only [enc'] at hi_eq hst
          rw [dif_pos hde] at hi_eq hst
          dsimp only at hi_eq hst
          have hslcm : s ∣ Nat.lcm (de.1 i) (de.2 i) := by
            have := Classical.choose_spec (hex_i de hde s hsQ)
            rwa [hi_eq] at this
          rw [hi_eq] at hst
          have hsd2 : s ∣ de.2 i := by
            by_cases h1 : s ∣ de.1 i
            · rw [if_pos h1] at hst
              by_contra h2
              rw [if_neg h2] at hst
              rcases hst with h | h <;> exact absurd h (by decide)
            · have hsp := 𝒦                             hsQ
              have hmul : s ∣ de.1 i * de.2 i := hslcm.trans (𝒶               _ _)
              exact (hsp.dvd_mul.mp hmul).resolve_left h1
          exact 𝓇.mpr                    ⟨𝒦                             hsQ, hsd2, hsq2.ne_zero⟩
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · apply eq_of_squarefree_primeFactors_eq
        ((hD_sqf a.1 ha_pr.1).squarefree_of_dvd (𝒥                      a.1 (𝒢               i)))
        ((hD_sqf b.1 hb_pr.1).squarefree_of_dvd (𝒥                      b.1 (𝒢               i)))
      ext s
      rw [(hkey a ha i s).1, (hkey b hb i s).1, heq]
    · apply eq_of_squarefree_primeFactors_eq
        ((hD_sqf a.2 ha_pr.2).squarefree_of_dvd (𝒥                      a.2 (𝒢               i)))
        ((hD_sqf b.2 hb_pr.2).squarefree_of_dvd (𝒥                      b.2 (𝒢               i)))
      ext s
      rw [(hkey a ha i s).2, (hkey b hb i s).2, heq]
  have hle := 𝓠                            enc' (fun _ _ => 𝓈.mpr              (𝒢               _)) hinj
  simpa [Fintype.card_pi, Fintype.card_prod, Fintype.card_fin] using hle

private lemma totient_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).totient = ∏ p ∈ s, (p - 1) := by
  induction s using 𝓢                   with
  | empty => simp
  | @insert p s hps ih =>
    have hpp : p.Prime := hs p (𝓋                      p s)
    have hcop : 𝒞           p (∏ q ∈ s, q) := by
      rw [𝓆                         ]
      intro q hqs
      exact (Nat.coprime_primes hpp (hs q (𝒯                        hqs))).mpr (fun heq => hps (heq ▸ hqs))
    rw [𝓂                  hps, 𝓂                  hps, 𝓹               hcop, Nat.totient_prime hpp,
      ih (fun q hq => hs q (𝒯                        hq))]

private lemma euler_prod_omega_le {K D₀ R r : ℕ}
    (hD_primes : ∀ s : ℕ, s.Prime → s ≤ D₀ → s ∣ K) :
    let Q_set := (𝒹          1 (R ^ 2)).filter (fun Q => Squarefree Q ∧ 𝒞           Q K)
    ∑ Q ∈ Q_set, ((9 * (r : ℝ) ^ 2) ^ Q.primeFactors.card) / (Q.totient : ℝ) ≤
      𝓖        (18 * (r : ℝ) ^ 2 * ∑ p ∈ 𝒳            (R ^ 2) \ 𝒳            D₀, (1 : ℝ) / (p : ℝ)) := by
  intro Q_set
  set P := 𝒳            (R ^ 2) \ 𝒳            D₀
  have hsub_pf : ∀ Q ∈ Q_set, Q.primeFactors ⊆ P := by
    intro Q hQ p hp
    rw [𝒜                , 𝒲             ] at hQ
    have hpp := 𝒦                             hp
    have hpdvd := 𝒬                           hp
    have hp_le : p ≤ R ^ 2 := (𝒻             (by omega) hpdvd).trans hQ.1.2
    have hp_gt : D₀ < p := by
      by_contra hle
      have := 𝓒           hpdvd (hD_primes p hpp (by omega))
      rw [hQ.2.2.gcd_eq_one] at this; exact hpp.not_dvd_one this
    rw [𝓉               , 𝓛               , 𝓛               ]
    exact ⟨⟨hp_le, hpp⟩, fun h => by omega⟩
  have hterm_eq : ∀ Q ∈ Q_set,
      ((9 * (r : ℝ) ^ 2) ^ Q.primeFactors.card) / (Q.totient : ℝ) =
        ∏ p ∈ Q.primeFactors, (9 * (r : ℝ) ^ 2 / ((p : ℝ) - 1)) := by
    intro Q hQ
    have hsq : Squarefree Q := (𝒜.mp                 hQ).2.1
    have hQ_eq : Q = ∏ p ∈ Q.primeFactors, p := by
      have h1 := 𝓑                                  hsq.ne_zero
      rw [Finsupp.prod, 𝓩                        ] at h1
      conv_lhs => rw [← h1]
      apply 𝓨                 rfl; intro p hp
      have hpp := 𝒦                             hp
      have hle1 : Q.factorization p ≤ 1 := by
        by_contra hgt
        have h2 : p ^ 2 ∣ Q := (hpp.pow_dvd_iff_le_factorization hsq.ne_zero).mpr (by omega)
        exact hpp.not_isUnit (hsq p (by rwa [sq] at h2))
      have hge1 : 1 ≤ Q.factorization p := (hpp.dvd_iff_one_le_factorization hsq.ne_zero).mp (𝒬                           hp)
      rw [show Q.factorization p = 1 by omega, pow_one]
    have htot : (Q.totient : ℝ) = ∏ p ∈ Q.primeFactors, ((p : ℝ) - 1) := by
      conv_lhs => rw [hQ_eq, totient_prod_primes Q.primeFactors (fun p hp => 𝒦                             hp)]
      rw [Nat.cast_prod]
      apply 𝓨                 rfl; intro p hp
      have hpp := 𝒦                             hp
      rw [Nat.cast_sub hpp.one_lt.le, Nat.cast_one]
    rw [htot, 𝔮                      , 𝔯                ]
  have hsum_le_powerset : ∑ Q ∈ Q_set, ((9 * (r : ℝ) ^ 2) ^ Q.primeFactors.card) / (Q.totient : ℝ) ≤
      ∑ S ∈ P.powerset, ∏ p ∈ S, (9 * (r : ℝ) ^ 2 / ((p : ℝ) - 1)) := by
    rw [𝒰                rfl hterm_eq]
    have hinj : 𝓽         Nat.primeFactors (Q_set : Set ℕ) := by
      intro a ha b hb heq
      rw [𝓈             , 𝒜                ] at ha hb
      exact eq_of_squarefree_primeFactors_eq ha.2.1 hb.2.1 heq
    rw [← 𝔐                (f := fun S : Finset ℕ => ∏ p ∈ S, (9 * (r : ℝ) ^ 2 / ((p : ℝ) - 1))) hinj]
    refine 𝓍                                     ?_ ?_
    · intro S hS
      rw [𝓘               ] at hS
      obtain ⟨Q, hQ, rfl⟩ := hS
      exact 𝔁.mpr                   (hsub_pf Q hQ)
    · intro S hS _
      apply 𝔫                 ; intro p hp
      have hpP := (𝔁.mp                   hS) hp
      have hpp : p.Prime := (𝓛.mp                (𝓉.mp                hpP).1).2
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
        linarith
      positivity
  have hprod_eq : ∑ S ∈ P.powerset, ∏ p ∈ S, (9 * (r : ℝ) ^ 2 / ((p : ℝ) - 1)) =
      ∏ p ∈ P, (1 + 9 * (r : ℝ) ^ 2 / ((p : ℝ) - 1)) := by
    rw [𝔪                  ]
  calc _ ≤ ∏ p ∈ P, (1 + 9 * (r : ℝ) ^ 2 / ((p : ℝ) - 1)) := hsum_le_powerset.trans_eq hprod_eq
    _ ≤ ∏ p ∈ P, 𝓖        (18 * (r : ℝ) ^ 2 * ((1 : ℝ) / (p : ℝ))) := by
        apply 𝔬                  
        · intro p hp
          have hpp : p.Prime := (𝓛.mp                (𝓉.mp                hp).1).2
          have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
            have : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
            linarith
          positivity
        · intro p hp
          have hpp : p.Prime := (𝓛.mp                (𝓉.mp                hp).1).2
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
          have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          have hp_pos : (0 : ℝ) < p := by linarith
          have hfrac : 9 * (r : ℝ) ^ 2 / ((p : ℝ) - 1) ≤ 18 * (r : ℝ) ^ 2 * ((1 : ℝ) / (p : ℝ)) := by
            rw [mul_one_div, div_le_div_iff₀ hp1 hp_pos]
            nlinarith [sq_nonneg (r : ℝ)]
          calc 1 + 9 * (r : ℝ) ^ 2 / ((p : ℝ) - 1)
              ≤ 1 + 18 * (r : ℝ) ^ 2 * ((1 : ℝ) / (p : ℝ)) := by linarith
            _ ≤ 𝓖        (18 * (r : ℝ) ^ 2 * ((1 : ℝ) / (p : ℝ))) := by
                linarith [𝕆                   (18 * (r : ℝ) ^ 2 * ((1 : ℝ) / (p : ℝ)))]
    _ = 𝓖        (18 * (r : ℝ) ^ 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
        rw [← 𝕄           , ← 𝒽             ]

private lemma prime_ap_trivial_bound {x m : ℕ} (hx4 : 4 ≤ x) (hm1 : 1 ≤ m) (hmx : m ≤ x)
    (a : (ZMod m)ˣ) :
    let P := (𝒸          (x / 2) x).filter 𝓫        
    |(((𝒸          (x / 2) x).filter (fun p : ℕ => p.Prime ∧ (p : ZMod m) = (a : ZMod m))).card : ℝ) -
      (P.card : ℝ) / (m.totient : ℝ)| ≤ 2 * (x : ℝ) / (m.totient : ℝ) := by
  intro P
  have htot_pos : (0 : ℝ) < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have htot_le_m : (m.totient : ℝ) ≤ (m : ℝ) := by exact_mod_cast 𝔜              m
  have hm_le_x : (m : ℝ) ≤ (x : ℝ) := by exact_mod_cast hmx
  have h1_le_frac : (1 : ℝ) ≤ (x : ℝ) / (m.totient : ℝ) := by
    rw [one_le_div htot_pos]; linarith
  have hA_le : (((𝒸          (x / 2) x).filter (fun p : ℕ => p.Prime ∧ (p : ZMod m) = (a : ZMod m))).card : ℝ) ≤
      2 * (x : ℝ) / (m.totient : ℝ) := by
    let lo : ℤ := ((x / 2 + 1 : ℕ) : ℤ)
    let hi : ℤ := (x : ℤ)
    have hlo_hi : lo ≤ hi := by dsimp only [lo, hi]; omega
    have hcard_le : ((𝒸          (x / 2) x).filter (fun p : ℕ => p.Prime ∧ (p : ZMod m) = (a : ZMod m))).card ≤
        ((𝒹          lo hi).filter (fun n : ℤ => (n : ZMod m) = (a : ZMod m))).card := by
      refine 𝓠                            (fun p : ℕ => (p : ℤ)) ?_ ?_
      · intro p hp
        rw [𝓈             , 𝒜                , 𝓌             ] at hp
        refine 𝓈.mpr              (𝒜.mpr                 ⟨𝒲.mpr              ⟨by dsimp only [lo]; omega, by dsimp only [hi]; omega⟩, ?_⟩)
        simpa using hp.2.2
      · intro p₁ _ p₂ _ heq; exact Int.ofNat.inj heq
    have hap := interval_ap_count hlo_hi hm1 (a : ZMod m)
    have hlen : ((hi - lo + 1 : ℤ) : ℝ) ≤ (x : ℝ) := by
      have : hi - lo + 1 ≤ (x : ℤ) := by dsimp only [lo, hi]; omega
      exact_mod_cast this
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hdiv1 : ((hi - lo + 1 : ℤ) : ℝ) / (m : ℝ) ≤ (x : ℝ) / (m : ℝ) :=
      div_le_div_of_nonneg_right hlen hm_pos.le
    have hdiv2 : (x : ℝ) / (m : ℝ) ≤ (x : ℝ) / (m.totient : ℝ) :=
      div_le_div_of_nonneg_left (𝓮               x) htot_pos htot_le_m
    have hcast : (((𝒸          (x / 2) x).filter (fun p : ℕ => p.Prime ∧ (p : ZMod m) = (a : ZMod m))).card : ℝ) ≤
        (((𝒹          lo hi).filter (fun n : ℤ => (n : ZMod m) = (a : ZMod m))).card : ℝ) := by
      exact_mod_cast hcard_le
    have hupper := (abs_le.mp hap).2
    linarith [show 2 * (x : ℝ) / (m.totient : ℝ) = (x : ℝ) / (m.totient : ℝ) + (x : ℝ) / (m.totient : ℝ) by ring]
  have hB_le : (P.card : ℝ) / (m.totient : ℝ) ≤ 2 * (x : ℝ) / (m.totient : ℝ) := by
    have hP_le : (P.card : ℝ) ≤ (x : ℝ) := by
      have h1 : P.card ≤ (𝒸          (x / 2) x).card := 𝓭                     _ _
      rw [Nat.card_Ioc] at h1
      have h2 : x - x / 2 ≤ x := Nat.sub_le _ _
      exact_mod_cast h1.trans h2
    have h1 : (P.card : ℝ) / (m.totient : ℝ) ≤ (x : ℝ) / (m.totient : ℝ) :=
      div_le_div_of_nonneg_right hP_le htot_pos.le
    have h2 : (0 : ℝ) ≤ (x : ℝ) / (m.totient : ℝ) := by positivity
    linarith [show 2 * (x : ℝ) / (m.totient : ℝ) = (x : ℝ) / (m.totient : ℝ) + (x : ℝ) / (m.totient : ℝ) by ring]
  rw [abs_le]
  have hA_nn : (0 : ℝ) ≤ (((𝒸          (x / 2) x).filter (fun p : ℕ => p.Prime ∧ (p : ZMod m) = (a : ZMod m))).card : ℝ) :=
    𝓮               _
  have hB_nn : (0 : ℝ) ≤ (P.card : ℝ) / (m.totient : ℝ) := by positivity
  constructor <;> linarith

private lemma S2_single_i0_bound {r K D₀ R W B x y_floor q : ℕ}
    (hW_sqf : Squarefree W) (hW_dvd_K : W ∣ K) (hB_dvd_K : B ∣ K) (hWB_cop : 𝒞           W B)
    (hD_primes : ∀ s : ℕ, s.Prime → s ≤ D₀ → s ∣ K)
    (h2r2 : 2 * r ^ 2 ≤ D₀) (hR1 : 1 ≤ R) (hRx : R < x / 2) (hDx : D₀ < x / 2)
    (hW_le_D0 : ∀ s ∈ W.primeFactors, s ≤ D₀)
    (hy_ge : 2 * r ^ 2 * x ≤ y_floor)
    (hWR2 : W * R ^ 2 ≤ ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊)
    (hq_mem : q ∈ (𝒸          x y_floor).filter 𝓫        )
    (h : Fin r → ℕ) (hh_inj : 𝓎                  h) (hh_le : ∀ i, h i ≤ 2 * r ^ 2)
    (D : Finset (Fin r → ℕ))
    (hD_props : ∀ d ∈ D, (∀ i, 1 ≤ d i) ∧ Squarefree (∏ i, d i) ∧ 𝒞           (∏ i, d i) K ∧ ∏ i, d i ≤ R)
    (lam : (Fin r → ℕ) → ℝ) (Λ : ℝ) (hΛ_nn : 0 ≤ Λ) (hΛ : ∀ d ∈ D, |lam d| ≤ Λ)
    (M : ℕ → ℝ)
    (hBV : ∀ m ∈ 𝒹          1 ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊, 𝒞           m B → ∀ a : (ZMod m)ˣ,
      |(((𝒸          (x / 2) x).filter (fun p : ℕ => p.Prime ∧ (p : ZMod m) = (a : ZMod m))).card : ℝ) -
        (((𝒸          (x / 2) x).filter 𝓫        ).card : ℝ) / (m.totient : ℝ)| ≤ M m)
    (i₀ : Fin r) :
    let P := (𝒸          (x / 2) x).filter 𝓫        
    let T := 𝒹          (-(y_floor : ℤ)) (y_floor : ℤ)
    let G_W := ∏ s ∈ W.primeFactors, (s - (𝒩.image           (fun i : Fin r => (h i : ZMod s))).card)
    let Q2 := ∑ d ∈ D.filter (fun d => d i₀ = 1), ∑ e ∈ D.filter (fun e => e i₀ = 1),
      if (∀ i j : Fin r, i ≠ j → 𝒞           (d i) (e j)) then
        lam d * lam e / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ)
      else 0
    let E_BV := ∑ m ∈ (𝒹          1 ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊).filter (fun m => 𝒞           m B), M m
    |(∑ p ∈ P, sieveWeight h T W D lam p ((q : ℤ) - (h i₀ : ℤ) * (p : ℤ))) -
      ((G_W : ℝ) / (W.totient : ℝ)) * (P.card : ℝ) * Q2| ≤
      (W : ℝ) * Λ ^ 2 *
        √((2 * (x : ℝ) / (W.totient : ℝ)) *
          𝓖        (18 * (r : ℝ) ^ 2 * ∑ s ∈ 𝒳            (R ^ 2) \ 𝒳            D₀, (1 : ℝ) / (s : ℝ)) * E_BV) := by
  intro P T G_W Q2 E_BV
  have : NeZero W := ⟨hW_sqf.ne_zero⟩
  have hW_pos : 1 ≤ W := 𝓧                  hW_sqf.ne_zero
  have hx4 : 4 ≤ x := by omega
  have hq_Ioc := 𝓌.mp              (𝒜.mp                 hq_mem).1
  have hq_prime : q.Prime := (𝒜.mp                 hq_mem).2
  have hWq : ∀ s ∈ W.primeFactors, ¬ s ∣ q := by
    intro s hs hsdvd
    have hsp := 𝒦                             hs
    have hs_le := hW_le_D0 s hs
    have := (hq_prime.eq_one_or_self_of_dvd s hsdvd).resolve_left hsp.ne_one
    omega
  -- Step 1: For p ∈ P, q - h i₀ * p ∈ T AND d i₀ ∣ q ↔ d i₀ = 1!
  have hmemT : ∀ p ∈ P, (q : ℤ) - (h i₀ : ℤ) * (p : ℤ) ∈ T := by
    intro p hp
    have hp_le : p ≤ x := (𝓌.mp              (𝒜.mp                 hp).1).2
    have hprod_le : h i₀ * p ≤ y_floor :=
      (𝓦              (hh_le i₀) hp_le).trans hy_ge
    refine 𝒲.mpr              ⟨by omega, by omega⟩
  have hdvd_i0 : ∀ d ∈ D, ((d i₀ : ℤ) ∣ (q : ℤ)) ↔ d i₀ = 1 := by
    intro d hd
    have hpd := hD_props d hd
    constructor
    · intro hdvd
      have hnat : d i₀ ∣ q := 𝓔.mp                       hdvd
      have hd_le : d i₀ ≤ R := (𝒻             (𝒿               fun k _ => 𝒪                  𝒱               (hpd.1 k))
        (𝒥                      d (𝒢               i₀))).trans hpd.2.2.2
      rcases hq_prime.eq_one_or_self_of_dvd (d i₀) hnat with h1 | hq
      · exact h1
      · omega
    · intro h1; rw [h1]; exact one_dvd _
  -- Step 2: Swap summation order!
  let D1 := D.filter (fun d => d i₀ = 1)
  let cnt2 : (Fin r → ℕ) → (Fin r → ℕ) → ℕ := fun d e =>
    (P.filter (fun p : ℕ => (∀ i : Fin r, IsUnit ((((q : ℤ) + ((h i : ℤ) - (h i₀ : ℤ)) * (p : ℤ)) : ℤ) : ZMod W)) ∧
      (∀ i : Fin r, ((Nat.lcm (d i) (e i) : ℕ) : ℤ) ∣ (q : ℤ) + ((h i : ℤ) - (h i₀ : ℤ)) * (p : ℤ)))).card
  have hexpand : ∑ p ∈ P, sieveWeight h T W D lam p ((q : ℤ) - (h i₀ : ℤ) * (p : ℤ)) =
      ∑ d ∈ D1, ∑ e ∈ D1, lam d * lam e * (cnt2 d e : ℝ) := by
    have harg : ∀ (p : ℕ) (i : Fin r),
        (q : ℤ) - (h i₀ : ℤ) * (p : ℤ) + (h i : ℤ) * (p : ℤ) =
          (q : ℤ) + ((h i : ℤ) - (h i₀ : ℤ)) * (p : ℤ) := fun p i => by ring
    have hstep1 : ∑ p ∈ P, sieveWeight h T W D lam p ((q : ℤ) - (h i₀ : ℤ) * (p : ℤ)) =
        ∑ p ∈ P, ∑ d ∈ D1, ∑ e ∈ D1,
          if (∀ i : Fin r, IsUnit ((((q : ℤ) + ((h i : ℤ) - (h i₀ : ℤ)) * (p : ℤ)) : ℤ) : ZMod W)) ∧
              (∀ i : Fin r, ((Nat.lcm (d i) (e i) : ℕ) : ℤ) ∣ (q : ℤ) + ((h i : ℤ) - (h i₀ : ℤ)) * (p : ℤ)) then
            lam d * lam e
          else 0 := by
      apply 𝒰                rfl; intro p hp
      dsimp only [sieveWeight]
      simp_rw [harg p]
      by_cases hU : ∀ i : Fin r, IsUnit ((((q : ℤ) + ((h i : ℤ) - (h i₀ : ℤ)) * (p : ℤ)) : ℤ) : ZMod W)
      · rw [if_pos ⟨hmemT p hp, hU⟩]
        have hflt_eq : D.filter (fun d => ∀ i : Fin r, (d i : ℤ) ∣ (q : ℤ) + ((h i : ℤ) - (h i₀ : ℤ)) * (p : ℤ)) =
            D1.filter (fun d => ∀ i : Fin r, (d i : ℤ) ∣ (q : ℤ) + ((h i : ℤ) - (h i₀ : ℤ)) * (p : ℤ)) := by
          ext d; simp only [𝒜                , D1]
          constructor
          · intro ⟨hdD, hdvd⟩
            refine ⟨⟨hdD, (hdvd_i0 d hdD).mp ?_⟩, hdvd⟩
            simpa using hdvd i₀
          · intro ⟨⟨hdD, _⟩, hdvd⟩; exact ⟨hdD, hdvd⟩
        rw [hflt_eq, sq, 𝓓                , 𝓰             ]
        apply 𝒰                rfl; intro d _
        rw [𝒽             ]
        apply 𝒰                rfl; intro e _
        by_cases hd : ∀ i, (d i : ℤ) ∣ (q : ℤ) + ((h i : ℤ) - (h i₀ : ℤ)) * (p : ℤ) <;>
        by_cases he : ∀ i, (e i : ℤ) ∣ (q : ℤ) + ((h i : ℤ) - (h i₀ : ℤ)) * (p : ℤ)
        · have hlcm : ∀ i, ((Nat.lcm (d i) (e i) : ℕ) : ℤ) ∣ (q : ℤ) + ((h i : ℤ) - (h i₀ : ℤ)) * (p : ℤ) :=
            fun i => (int_natCast_lcm_dvd_iff _ _ _).mpr ⟨hd i, he i⟩
          rw [if_pos hd, if_pos he, if_pos ⟨hU, hlcm⟩]
        · have hnlcm : ¬ ∀ i, ((Nat.lcm (d i) (e i) : ℕ) : ℤ) ∣ (q : ℤ) + ((h i : ℤ) - (h i₀ : ℤ)) * (p : ℤ) :=
            fun hl => he fun i => ((int_natCast_lcm_dvd_iff _ _ _).mp (hl i)).2
          rw [if_pos hd, if_neg he, mul_zero, if_neg (fun hc => hnlcm hc.2)]
        · have hnlcm : ¬ ∀ i, ((Nat.lcm (d i) (e i) : ℕ) : ℤ) ∣ (q : ℤ) + ((h i : ℤ) - (h i₀ : ℤ)) * (p : ℤ) :=
            fun hl => hd fun i => ((int_natCast_lcm_dvd_iff _ _ _).mp (hl i)).1
          rw [if_neg hd, zero_mul, if_neg (fun hc => hnlcm hc.2)]
        · have hnlcm : ¬ ∀ i, ((Nat.lcm (d i) (e i) : ℕ) : ℤ) ∣ (q : ℤ) + ((h i : ℤ) - (h i₀ : ℤ)) * (p : ℤ) :=
            fun hl => hd fun i => ((int_natCast_lcm_dvd_iff _ _ _).mp (hl i)).1
          rw [if_neg hd, zero_mul, if_neg (fun hc => hnlcm hc.2)]
      · rw [if_neg (fun hc => hU hc.2)]
        symm
        apply 𝓥                 ; intro d _
        apply 𝓥                 ; intro e _
        rw [if_neg (fun hc => hU hc.1)]
    rw [hstep1, 𝓜              ]
    apply 𝒰                rfl; intro d _
    rw [𝓜              ]
    apply 𝒰                rfl; intro e _
    rw [← 𝓓                , 𝓀               , nsmul_eq_mul, mul_comm]
  -- Step 3: Define E(m) = min (M m) (2 * x / φ(m)) and bound |cnt2 d e - main|!
  let E : ℕ → ℝ := fun m => min (M m) (2 * (x : ℝ) / (m.totient : ℝ))
  have hM_nn : ∀ m ∈ 𝒹          1 ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊, 𝒞           m B → 0 ≤ M m := by
    intro m hm hcop
    exact (abs_nonneg _).trans (hBV m hm hcop 1)
  have hE_nn : ∀ m ∈ 𝒹          1 ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊, 𝒞           m B → 0 ≤ E m := by
    intro m hm hcop
    exact le_min (hM_nn m hm hcop) (by positivity)
  have hfloor_le_x : ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊ ≤ x := by
    have h1 : (x : ℝ) ^ (1 / 3 : ℝ) ≤ (x : ℝ) := by
      have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
      calc (x : ℝ) ^ (1 / 3 : ℝ) ≤ (x : ℝ) ^ (1 : ℝ) := 𝕂                                hx1 (by norm_num)
        _ = (x : ℝ) := 𝕁             _
    exact Nat.floor_le_of_le h1
  have hcnt2_est : ∀ d ∈ D1, ∀ e ∈ D1,
      |(cnt2 d e : ℝ) -
        if (∀ i j : Fin r, i ≠ j → 𝒞           (d i) (e j)) then
          ((G_W : ℝ) / (W.totient : ℝ)) * (P.card : ℝ) / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ)
        else 0| ≤
      if (∀ i j : Fin r, i ≠ j → 𝒞           (d i) (e j)) then
        (W : ℝ) * E (W * ∏ i, Nat.lcm (d i) (e i))
      else 0 := by
    intro d hd e he
    have hdD := (𝒜.mp                 hd).1
    have heD := (𝒜.mp                 he).1
    have hdi0 : d i₀ = 1 := (𝒜.mp                 hd).2
    have hei0 : e i₀ = 1 := (𝒜.mp                 he).2
    have hpd := hD_props d hdD
    have hpe := hD_props e heD
    by_cases hcross : ∀ i j : Fin r, i ≠ j → 𝒞           (d i) (e j)
    · rw [if_pos hcross, if_pos hcross]
      let m : Fin r → ℕ := fun i => Nat.lcm (d i) (e i)
      let Q : ℕ := ∏ i : Fin r, m i
      have hm_pos : ∀ i : Fin r, 1 ≤ m i := fun i =>
        𝓱           (𝒪                  𝒱               (hpd.1 i)) (𝒪                  𝒱               (hpe.1 i))
      have hm_cop : ∀ i ∈ (𝒩           : Finset (Fin r)), ∀ j ∈ (𝒩           : Finset (Fin r)),
          i ≠ j → 𝒞           (m i) (m j) := fun i _ j _ hij =>
        lcm_pairwise_coprime hpd.2.1 hpe.2.1 hcross i j hij
      have hQ_pos : 1 ≤ Q := 𝒿               fun i _ => 𝒪                  𝒱               (hm_pos i)
      have hQ_le_R2 : Q ≤ R ^ 2 := by
        calc Q ≤ ∏ i : Fin r, (d i * e i) := 𝓚                    fun i _ => 𝒻             (𝓁           (by have := hpd.1 i; omega) (by have := hpe.1 i; omega)) (𝒶               _ _)
          _ = (∏ i, d i) * (∏ i, e i) := 𝓐                      
          _ ≤ R * R := 𝓦              hpd.2.2.2 hpe.2.2.2
          _ = R ^ 2 := (sq R).symm
      have hQ_cop_K : 𝒞           Q K := by
        rw [𝓏                        ]
        intro i _
        have hdi_cop : 𝒞           (d i) K := hpd.2.2.1.coprime_dvd_left (𝒥                      d (𝒢               i))
        have hei_cop : 𝒞           (e i) K := hpe.2.2.1.coprime_dvd_left (𝒥                      e (𝒢               i))
        exact (hdi_cop.mul_left hei_cop).coprime_dvd_left (𝒶               _ _)
      have hcop_WQ : 𝒞           W Q := (hQ_cop_K.coprime_dvd_right hW_dvd_K).symm
      have hcop_WQB : 𝒞           (W * Q) B := hWB_cop.mul_left (hQ_cop_K.coprime_dvd_right hB_dvd_K)
      have hWQ_mem : W * Q ∈ 𝒹          1 ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊ :=
        𝒲.mpr              ⟨𝓁           hW_pos hQ_pos, (𝓊                   W hQ_le_R2).trans hWR2⟩
      -- Construct unit u_i ∈ (ZMod (m i))ˣ for each i!
      have hex_ui : ∀ i : Fin r, ∃ u : (ZMod (m i))ˣ, ∀ p : ℕ,
          ((m i : ℤ) ∣ (q : ℤ) + ((h i : ℤ) - (h i₀ : ℤ)) * (p : ℤ)) ↔ (p : ZMod (m i)) = (u : ZMod (m i)) := by
        intro i
        by_cases hi : i = i₀
        · rw [hi]
          have hm1 : m i₀ = 1 := by dsimp only [m]; rw [hdi0, hei0]; simp
          rw [hm1]
          refine ⟨1, fun p => ?_⟩
          simp; exact Subsingleton.elim _ _
        · have : NeZero (m i) := ⟨by have := hm_pos i; omega⟩
          have hm_cop_K : 𝒞           (m i) K :=
            hQ_cop_K.coprime_dvd_left (𝒥                      m (𝒢               i))
          have hq_cop_mi : 𝒞           q (m i) := by
            rw [hq_prime.coprime_iff_not_dvd]
            intro hq_dvd
            have hmul : q ∣ d i * e i := hq_dvd.trans (𝒶               _ _)
            rcases hq_prime.dvd_mul.mp hmul with hqd | hqe
            · have hd_le : d i ≤ R := (𝒻             (𝒿               fun k _ => 𝒪                  𝒱               (hpd.1 k))
                (𝒥                      d (𝒢               i))).trans hpd.2.2.2
              have : q ≤ d i := 𝒻             (𝒪                  𝒱               (hpd.1 i)) hqd
              omega
            · have he_le : e i ≤ R := (𝒻             (𝒿               fun k _ => 𝒪                  𝒱               (hpe.1 k))
                (𝒥                      e (𝒢               i))).trans hpe.2.2.2
              have : q ≤ e i := 𝒻             (𝒪                  𝒱               (hpe.1 i)) hqe
              omega
          have hdiff_cop_mi : 𝒞           ((h i : ℤ) - (h i₀ : ℤ)).natAbs (m i) := by
            by_contra hnc
            obtain ⟨s, hsp, hsgcd⟩ := 𝓼                        hnc
            have hs_abs : s ∣ ((h i : ℤ) - (h i₀ : ℤ)).natAbs := hsgcd.trans (𝔙                _ _)
            have hs_mi : s ∣ m i := hsgcd.trans (𝔗                 _ _)
            have hs_gt : D₀ < s := by
              by_contra hle
              have := 𝓒           hs_mi (hD_primes s hsp (by omega))
              rw [hm_cop_K.gcd_eq_one] at this; exact hsp.not_dvd_one this
            have habs_ne : ((h i : ℤ) - (h i₀ : ℤ)).natAbs ≠ 0 := by
              intro h0; exact hi (hh_inj (by omega))
            have habs_le : ((h i : ℤ) - (h i₀ : ℤ)).natAbs ≤ 2 * r ^ 2 := by
              have h1 := hh_le i; have h2 := hh_le i₀; omega
            have hs_le : s ≤ ((h i : ℤ) - (h i₀ : ℤ)).natAbs := 𝒻             (𝓧                  habs_ne) hs_abs
            omega
          have hu_q : IsUnit (q : ZMod (m i)) := (𝓪                       q (m i)).mpr hq_cop_mi
          have hu_diff : IsUnit (((h i : ℤ) - (h i₀ : ℤ) : ℤ) : ZMod (m i)) :=
            int_isUnit_zmod_of_coprime (hm_pos i) hdiff_cop_mi
          let uq : (ZMod (m i))ˣ := hu_q.unit
          let ud : (ZMod (m i))ˣ := hu_diff.unit
          let u : (ZMod (m i))ˣ := (-1 : (ZMod (m i))ˣ) * uq * ud⁻¹
          refine ⟨u, fun p => ?_⟩
          have hu_val : (u : ZMod (m i)) = -((q : ZMod (m i)) * (↑ud⁻¹ : ZMod (m i))) := by
            change ((-1 : ZMod (m i)) * (uq : ZMod (m i))) * (↑ud⁻¹ : ZMod (m i)) = _
            have h1 : (uq : ZMod (m i)) = (q : ZMod (m i)) := hu_q.unit_spec
            rw [h1]; ring
          have hud_val : (ud : ZMod (m i)) = (((h i : ℤ) - (h i₀ : ℤ) : ℤ) : ZMod (m i)) := hu_diff.unit_spec
          have hdvd_iff : ((m i : ℤ) ∣ (q : ℤ) + ((h i : ℤ) - (h i₀ : ℤ)) * (p : ℤ)) ↔
              (((q : ℤ) + ((h i : ℤ) - (h i₀ : ℤ)) * (p : ℤ) : ℤ) : ZMod (m i)) = 0 :=
            (𝔸                                 _ _).symm
          rw [hdvd_iff]
          push_cast
          constructor
          · intro h0
            have h1 : (ud : ZMod (m i)) * (p : ZMod (m i)) = -(q : ZMod (m i)) := by
              rw [hud_val]; push_cast
              exact eq_neg_of_add_eq_zero_right h0
            have h2 := congrArg (fun z : ZMod (m i) => (↑ud⁻¹ : ZMod (m i)) * z) h1
            rw [← mul_assoc, Units.inv_mul, one_mul] at h2
            rw [h2, hu_val]; ring
          · intro hp_eq
            rw [hp_eq, hu_val, ← 𝓃                (h i), ← 𝓃                (h i₀), ← 𝓿           , ← hud_val]
            calc (q : ZMod (m i)) + (ud : ZMod (m i)) * -((q : ZMod (m i)) * (↑ud⁻¹ : ZMod (m i)))
                = (q : ZMod (m i)) - (q : ZMod (m i)) * ((ud : ZMod (m i)) * (↑ud⁻¹ : ZMod (m i))) := by ring
              _ = (q : ZMod (m i)) - (q : ZMod (m i)) * 1 := by rw [Units.mul_inv]
              _ = 0 := by ring
      let ui : ∀ i : Fin r, (ZMod (m i))ˣ := fun i => Classical.choose (hex_ui i)
      have hui_spec : ∀ (i : Fin r) (p : ℕ),
          ((m i : ℤ) ∣ (q : ℤ) + ((h i : ℤ) - (h i₀ : ℤ)) * (p : ℤ)) ↔ (p : ZMod (m i)) = (ui i : ZMod (m i)) :=
        fun i => Classical.choose_spec (hex_ui i)
      obtain ⟨u_Q, hu_Q⟩ := crt_unit_system_nat 𝒩           m hm_cop ui
      let G2 : Finset ((ZMod W)ˣ) := (𝒩           : Finset ((ZMod W)ˣ)).filter
        (fun u : (ZMod W)ˣ => ∀ i : Fin r, IsUnit ((q : ZMod W) + ((h i : ZMod W) - (h i₀ : ZMod W)) * (u : ZMod W)))
      have hG2_card : G2.card = G_W := card_G2_squarefree hW_sqf hWq h i₀
      let eWQ := 𝓅                     hcop_WQ
      let combU : (ZMod W)ˣ → (ZMod (W * Q))ˣ := fun uW =>
        Units.map eWQ.symm.toMonoidHom
          ⟨((uW : ZMod W), (u_Q : ZMod Q)), ((↑uW⁻¹ : ZMod W), (↑u_Q⁻¹ : ZMod Q)),
           by ext <;> simp, by ext <;> simp⟩
      have hcomb_val : ∀ uW : (ZMod W)ˣ, eWQ ((combU uW : (ZMod (W * Q))ˣ) : ZMod (W * Q)) = ((uW : ZMod W), (u_Q : ZMod Q)) := by
        intro uW
        change eWQ (eWQ.symm ((uW : ZMod W), (u_Q : ZMod Q))) = _
        exact eWQ.apply_symm_apply _
      have hcnt2_sum : cnt2 d e =
          ∑ uW ∈ G2, ((𝒸          (x / 2) x).filter (fun p : ℕ => p.Prime ∧ (p : ZMod (W * Q)) = (combU uW : ZMod (W * Q)))).card := by
        dsimp only [cnt2]
        rw [← 𝔃                  ]
        · congr 1; ext p
          simp only [𝒜                , 𝔄                 , P, G2, 𝒢              , true_and]
          constructor
          · rintro ⟨⟨hpIoc, hpp⟩, hU, hdvd⟩
            have hp_cop_W : 𝒞           p W := by
              rw [hpp.coprime_iff_not_dvd]
              intro hpW
              have hp_le_D0 : p ≤ D₀ := hW_le_D0 p (𝓇.mpr                    ⟨hpp, hpW, hW_sqf.ne_zero⟩)
              have := (𝓌.mp              hpIoc).1
              omega
            have hp_unit : IsUnit (p : ZMod W) := (𝓪                       p W).mpr hp_cop_W
            let uW : (ZMod W)ˣ := hp_unit.unit
            have huW_val : (uW : ZMod W) = (p : ZMod W) := hp_unit.unit_spec
            refine ⟨uW, ?_, hpIoc, hpp, ?_⟩
            · intro i
              have h1 := hU i
              rw [huW_val]
              simpa [𝓵           , 𝓿           , 𝓴           , 𝓃               ] using h1
            · apply eWQ.injective
              have he_nat : eWQ (p : ZMod (W * Q)) = ((p : ZMod W), (p : ZMod Q)) :=
                map_natCast eWQ p
              rw [he_nat, hcomb_val]
              ext
              · exact huW_val.symm
              · exact (hu_Q p).mpr fun i _ => (hui_spec i p).mp (hdvd i)
          · rintro ⟨uW, huW_good, hpIoc, hpp, hmod⟩
            have he_nat : eWQ (p : ZMod (W * Q)) = ((p : ZMod W), (p : ZMod Q)) :=
              map_natCast eWQ p
            have h2 := congrArg eWQ hmod
            rw [he_nat, hcomb_val] at h2
            have hpW : (p : ZMod W) = (uW : ZMod W) := congrArg Prod.fst h2
            have hpQ : (p : ZMod Q) = (u_Q : ZMod Q) := congrArg Prod.snd h2
            refine ⟨⟨hpIoc, hpp⟩, fun i => ?_, fun i => ?_⟩
            · have h1 := huW_good i
              simpa [𝓵           , 𝓿           , 𝓴           , 𝓃               , hpW] using h1
            · exact (hui_spec i p).mpr ((hu_Q p).mp hpQ i (𝒢               i))
        · intro u₁ _ u₂ _ hne
          dsimp only [𝔏             ]
          rw [𝓾                   ]
          intro p hp1 hp2
          rw [𝒜                ] at hp1 hp2
          have h1 := congrArg eWQ (hp1.2.2.symm.trans hp2.2.2)
          rw [hcomb_val, hcomb_val] at h1
          exact hne (Units.ext (congrArg Prod.fst h1))
      rw [hcnt2_sum, 𝔡           ]
      have hmain_eq : ((G_W : ℝ) / (W.totient : ℝ)) * (P.card : ℝ) / (Q.totient : ℝ) =
          ∑ _uW ∈ G2, (P.card : ℝ) / ((W * Q).totient : ℝ) := by
        rw [𝓀               , hG2_card, nsmul_eq_mul, 𝓹               hcop_WQ]
        push_cast; ring
      rw [hmain_eq, ← 𝒾                     ]
      have hWQ_le_x : W * Q ≤ x := ((𝒲.mp              hWQ_mem).2).trans hfloor_le_x
      have hterm_E : ∀ uW ∈ G2,
          |(((𝒸          (x / 2) x).filter (fun p : ℕ => p.Prime ∧ (p : ZMod (W * Q)) = (combU uW : ZMod (W * Q)))).card : ℝ) -
            (P.card : ℝ) / ((W * Q).totient : ℝ)| ≤ E (W * Q) := by
        intro uW _
        exact le_min (hBV (W * Q) hWQ_mem hcop_WQB (combU uW))
          (prime_ap_trivial_bound hx4 (𝓁           hW_pos hQ_pos) hWQ_le_x (combU uW))
      have hG2_le_W : (G2.card : ℝ) ≤ (W : ℝ) := by
        have h1 : G2.card ≤ (𝒩           : Finset ((ZMod W)ˣ)).card := 𝓭                     _ _
        rw [𝓙               , 𝔹                         ] at h1
        exact_mod_cast h1.trans (𝔜              W)
      calc _ ≤ ∑ uW ∈ G2, |(((𝒸          (x / 2) x).filter (fun p : ℕ => p.Prime ∧ (p : ZMod (W * Q)) = (combU uW : ZMod (W * Q)))).card : ℝ) -
              (P.card : ℝ) / ((W * Q).totient : ℝ)| := 𝒴                         _ _
        _ ≤ ∑ _uW ∈ G2, E (W * Q) := 𝒷                 hterm_E
        _ = (G2.card : ℝ) * E (W * Q) := by rw [𝓀               , nsmul_eq_mul]
        _ ≤ (W : ℝ) * E (W * Q) := mul_le_mul_of_nonneg_right hG2_le_W (hE_nn (W * Q) hWQ_mem hcop_WQB)
    · rw [if_neg hcross, if_neg hcross, sub_zero]
      have hcnt0 : cnt2 d e = 0 := by
        rw [𝓣                  , 𝓸                         ]
        intro p hp ⟨_, hdvd⟩
        have hpp : p.Prime := (𝒜.mp                 hp).2
        have hRp : R < p := lt_trans hRx (𝓌.mp              (𝒜.mp                 hp).1).1
        push Not at hcross
        obtain ⟨i, j, hij, hnc⟩ := hcross
        have hdi : (d i : ℤ) ∣ ((q : ℤ) - (h i₀ : ℤ) * (p : ℤ)) + (h i : ℤ) * (p : ℤ) := by
          have h1 := ((int_natCast_lcm_dvd_iff _ _ _).mp (hdvd i)).1
          have hrew : (q : ℤ) + ((h i : ℤ) - (h i₀ : ℤ)) * (p : ℤ) =
              ((q : ℤ) - (h i₀ : ℤ) * (p : ℤ)) + (h i : ℤ) * (p : ℤ) := by ring
          rwa [hrew] at h1
        have hej : (e j : ℤ) ∣ ((q : ℤ) - (h i₀ : ℤ) * (p : ℤ)) + (h j : ℤ) * (p : ℤ) := by
          have h1 := ((int_natCast_lcm_dvd_iff _ _ _).mp (hdvd j)).2
          have hrew : (q : ℤ) + ((h j : ℤ) - (h i₀ : ℤ)) * (p : ℤ) =
              ((q : ℤ) - (h i₀ : ℤ) * (p : ℤ)) + (h j : ℤ) * (p : ℤ) := by ring
          rwa [hrew] at h1
        exact hnc (no_cross_prime_dvd hD_primes h2r2 hpp hRp h hh_inj hh_le
          hpd.2.1 hpd.2.2.1 hpd.2.2.2 hpd.1 hij hdi hej)
      rw [hcnt0, 𝔟            , abs_zero]
  -- Step 4: Group remainder by Q ∈ Q_set, apply fiber_card_le, and apply Cauchy-Schwarz!
  rw [hexpand]
  have hQ2_rew : ((G_W : ℝ) / (W.totient : ℝ)) * (P.card : ℝ) * Q2 =
      ∑ d ∈ D1, ∑ e ∈ D1, lam d * lam e *
        if (∀ i j : Fin r, i ≠ j → 𝒞           (d i) (e j)) then
          ((G_W : ℝ) / (W.totient : ℝ)) * (P.card : ℝ) / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ)
        else 0 := by
    dsimp only [Q2, D1]
    rw [𝒽             ]; apply 𝒰                rfl; intro d _
    rw [𝒽             ]; apply 𝒰                rfl; intro e _
    split_ifs <;> ring
  rw [hQ2_rew, ← 𝒾                     ]
  set Valid := (D ×ˢ D).filter (fun de => ∀ i j : Fin r, i ≠ j → 𝒞           (de.1 i) (de.2 j))
  set Q_set := (𝒹          1 (R ^ 2)).filter (fun Q => Squarefree Q ∧ 𝒞           Q K)
  have hrem1 : |∑ d ∈ D1, ((∑ e ∈ D1, lam d * lam e * (cnt2 d e : ℝ)) -
        ∑ e ∈ D1, lam d * lam e *
          if (∀ i j : Fin r, i ≠ j → 𝒞           (d i) (e j)) then
            ((G_W : ℝ) / (W.totient : ℝ)) * (P.card : ℝ) / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ)
          else 0)| ≤
      (W : ℝ) * Λ ^ 2 * ∑ de ∈ Valid, E (W * ∏ i : Fin r, Nat.lcm (de.1 i) (de.2 i)) := by
    have hstep1 : |∑ d ∈ D1, ((∑ e ∈ D1, lam d * lam e * (cnt2 d e : ℝ)) -
          ∑ e ∈ D1, lam d * lam e *
            if (∀ i j : Fin r, i ≠ j → 𝒞           (d i) (e j)) then
              ((G_W : ℝ) / (W.totient : ℝ)) * (P.card : ℝ) / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ)
            else 0)| ≤
        ∑ d ∈ D1, ∑ e ∈ D1,
          if (∀ i j : Fin r, i ≠ j → 𝒞           (d i) (e j)) then
            (W : ℝ) * Λ ^ 2 * E (W * ∏ i : Fin r, Nat.lcm (d i) (e i))
          else 0 := by
      refine (𝒴                         _ _).trans (𝒷                 fun d hd => ?_)
      rw [← 𝒾                     ]
      refine (𝒴                         _ _).trans (𝒷                 fun e he => ?_)
      rw [← mul_sub, abs_mul]
      have hlam_bd : |lam d * lam e| ≤ Λ ^ 2 := by
        rw [abs_mul, sq]
        exact mul_le_mul (hΛ d (𝒜.mp                 hd).1) (hΛ e (𝒜.mp                 he).1) (abs_nonneg _) hΛ_nn
      have h1 := mul_le_mul_of_nonneg_left (hcnt2_est d hd e he) (abs_nonneg (lam d * lam e))
      split_ifs with hcross
      · rw [if_pos hcross, if_pos hcross] at h1
        have hpd := hD_props d (𝒜.mp                 hd).1
        have hpe := hD_props e (𝒜.mp                 he).1
        have hQ_pos : 1 ≤ ∏ i : Fin r, Nat.lcm (d i) (e i) := 𝒿               fun i _ =>
          𝓱           (𝒪                  𝒱               (hpd.1 i)) (𝒪                  𝒱               (hpe.1 i))
        have hQ_le : ∏ i : Fin r, Nat.lcm (d i) (e i) ≤ R ^ 2 := by
          calc _ ≤ ∏ i : Fin r, (d i * e i) := 𝓚                    fun i _ =>
                𝒻             (𝓁           (by have := hpd.1 i; omega) (by have := hpe.1 i; omega)) (𝒶               _ _)
            _ = (∏ i, d i) * (∏ i, e i) := 𝓐                      
            _ ≤ R * R := 𝓦              hpd.2.2.2 hpe.2.2.2
            _ = R ^ 2 := (sq R).symm
        have hQ_cop : 𝒞           (∏ i : Fin r, Nat.lcm (d i) (e i)) K := 𝓏.mpr                         fun i _ =>
          ((hpd.2.2.1.coprime_dvd_left (𝒥                      d (𝒢               i))).mul_left
            (hpe.2.2.1.coprime_dvd_left (𝒥                      e (𝒢               i)))).coprime_dvd_left (𝒶               _ _)
        have hEnn : 0 ≤ E (W * ∏ i : Fin r, Nat.lcm (d i) (e i)) :=
          hE_nn _ (𝒲.mpr              ⟨𝓁           hW_pos hQ_pos, (𝓊                   W hQ_le).trans hWR2⟩)
            (hWB_cop.mul_left (hQ_cop.coprime_dvd_right hB_dvd_K))
        have h2 := mul_le_mul_of_nonneg_right hlam_bd (mul_nonneg (𝓮               W) hEnn)
        linarith [show Λ ^ 2 * ((W : ℝ) * E (W * ∏ i : Fin r, Nat.lcm (d i) (e i))) =
          (W : ℝ) * Λ ^ 2 * E (W * ∏ i : Fin r, Nat.lcm (d i) (e i)) by ring]
      · rw [if_neg hcross, if_neg hcross] at h1
        simpa using h1
    refine hstep1.trans ?_
    rw [← 𝔥                  , ← 𝓓                , 𝒽             ]
    refine 𝓍                                     ?_ ?_
    · intro de hde
      rw [𝒜                , 𝒵                 ] at hde ⊢
      exact ⟨⟨(𝒜.mp                 hde.1.1).1, (𝒜.mp                 hde.1.2).1⟩, hde.2⟩
    · intro de hde _
      rw [𝒜                , 𝒵                 ] at hde
      have hpd := hD_props de.1 hde.1.1
      have hpe := hD_props de.2 hde.1.2
      have hQ_pos : 1 ≤ ∏ i : Fin r, Nat.lcm (de.1 i) (de.2 i) := 𝒿               fun i _ =>
        𝓱           (𝒪                  𝒱               (hpd.1 i)) (𝒪                  𝒱               (hpe.1 i))
      have hQ_le : ∏ i : Fin r, Nat.lcm (de.1 i) (de.2 i) ≤ R ^ 2 := by
        calc _ ≤ ∏ i : Fin r, (de.1 i * de.2 i) := 𝓚                    fun i _ =>
              𝒻             (𝓁           (by have := hpd.1 i; omega) (by have := hpe.1 i; omega)) (𝒶               _ _)
          _ = (∏ i, de.1 i) * (∏ i, de.2 i) := 𝓐                      
          _ ≤ R * R := 𝓦              hpd.2.2.2 hpe.2.2.2
          _ = R ^ 2 := (sq R).symm
      have hQ_cop : 𝒞           (∏ i : Fin r, Nat.lcm (de.1 i) (de.2 i)) K := 𝓏.mpr                         fun i _ =>
        ((hpd.2.2.1.coprime_dvd_left (𝒥                      de.1 (𝒢               i))).mul_left
          (hpe.2.2.1.coprime_dvd_left (𝒥                      de.2 (𝒢               i)))).coprime_dvd_left (𝒶               _ _)
      have hEnn : 0 ≤ E (W * ∏ i : Fin r, Nat.lcm (de.1 i) (de.2 i)) :=
        hE_nn _ (𝒲.mpr              ⟨𝓁           hW_pos hQ_pos, (𝓊                   W hQ_le).trans hWR2⟩)
          (hWB_cop.mul_left (hQ_cop.coprime_dvd_right hB_dvd_K))
      exact mul_nonneg (mul_nonneg (𝓮               W) (sq_nonneg Λ)) hEnn
  -- Group ∑ de ∈ Valid by Q = ∏ i, lcm (de.1 i) (de.2 i) ∈ Q_set!
  have hmaps_Q : ∀ de ∈ Valid, (∏ i : Fin r, Nat.lcm (de.1 i) (de.2 i)) ∈ Q_set := by
    intro de hde
    rw [𝒜                , 𝒵                 ] at hde
    have hpd := hD_props de.1 hde.1.1
    have hpe := hD_props de.2 hde.1.2
    have hQ_pos : 1 ≤ ∏ i : Fin r, Nat.lcm (de.1 i) (de.2 i) := 𝒿               fun i _ =>
      𝓱           (𝒪                  𝒱               (hpd.1 i)) (𝒪                  𝒱               (hpe.1 i))
    have hQ_le : ∏ i : Fin r, Nat.lcm (de.1 i) (de.2 i) ≤ R ^ 2 := by
      calc _ ≤ ∏ i : Fin r, (de.1 i * de.2 i) := 𝓚                    fun i _ =>
            𝒻             (𝓁           (by have := hpd.1 i; omega) (by have := hpe.1 i; omega)) (𝒶               _ _)
        _ = (∏ i, de.1 i) * (∏ i, de.2 i) := 𝓐                      
        _ ≤ R * R := 𝓦              hpd.2.2.2 hpe.2.2.2
        _ = R ^ 2 := (sq R).symm
    have hQ_cop : 𝒞           (∏ i : Fin r, Nat.lcm (de.1 i) (de.2 i)) K := 𝓏.mpr                         fun i _ =>
      ((hpd.2.2.1.coprime_dvd_left (𝒥                      de.1 (𝒢               i))).mul_left
        (hpe.2.2.1.coprime_dvd_left (𝒥                      de.2 (𝒢               i)))).coprime_dvd_left (𝒶               _ _)
    -- Show Squarefree (∏ i, lcm (de.1 i) (de.2 i))!
    have hQ_sqf : Squarefree (∏ i : Fin r, Nat.lcm (de.1 i) (de.2 i)) := by
      have hm_sq : ∀ i : Fin r, Squarefree (Nat.lcm (de.1 i) (de.2 i)) := by
        intro i
        have hsq1 : Squarefree (de.1 i) := hpd.2.1.squarefree_of_dvd (𝒥                      de.1 (𝒢               i))
        have hsq2 : Squarefree (de.2 i) := hpe.2.1.squarefree_of_dvd (𝒥                      de.2 (𝒢               i))
        rw [Nat.squarefree_iff_prime_squarefree]
        intro s hsp hsq_dvd
        have hnd1 : ¬ s * s ∣ de.1 i := fun h => hsp.not_isUnit (hsq1 s h)
        have hnd2 : ¬ s * s ∣ de.2 i := fun h => hsp.not_isUnit (hsq2 s h)
        have hfac_lcm : (Nat.lcm (de.1 i) (de.2 i)).factorization s =
            max ((de.1 i).factorization s) ((de.2 i).factorization s) := by
          have h1 : de.1 i ≠ 0 := by have := hpd.1 i; omega
          have h2 : de.2 i ≠ 0 := by have := hpe.1 i; omega
          exact Nat.factorization_lcm h1 h2 ▸ rfl
        have hge2 : 2 ≤ (Nat.lcm (de.1 i) (de.2 i)).factorization s :=
          (hsp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero (by have := hpd.1 i; omega) (by have := hpe.1 i; omega))).mp
            (by rwa [sq])
        have hle1_1 : (de.1 i).factorization s ≤ 1 := by
          by_contra hgt; exact hnd1 (by rw [← sq]; exact (hsp.pow_dvd_iff_le_factorization (by have := hpd.1 i; omega)).mpr (by omega))
        have hle1_2 : (de.2 i).factorization s ≤ 1 := by
          by_contra hgt; exact hnd2 (by rw [← sq]; exact (hsp.pow_dvd_iff_le_factorization (by have := hpe.1 i; omega)).mpr (by omega))
        omega
      have hm_cop := lcm_pairwise_coprime hpd.2.1 hpe.2.1 hde.2
      have hprod_sq : ∀ (s : Finset (Fin r)), Squarefree (∏ i ∈ s, Nat.lcm (de.1 i) (de.2 i)) := by
        intro s
        induction s using 𝓢                   with
        | empty => simp
        | @insert i s hi ih =>
          rw [𝓂                  hi, 𝓗                     ]
          exact ⟨𝓆.mpr                          fun j hj => hm_cop i j (fun heq => hi (heq ▸ hj)), hm_sq i, ih⟩
      exact hprod_sq 𝒩          
    exact 𝒜.mpr                 ⟨𝒲.mpr              ⟨hQ_pos, hQ_le⟩, hQ_sqf, hQ_cop⟩
  have hgroup : ∑ de ∈ Valid, E (W * ∏ i : Fin r, Nat.lcm (de.1 i) (de.2 i)) ≤
      ∑ Q ∈ Q_set, ((3 * (r : ℝ)) ^ Q.primeFactors.card) * E (W * Q) := by
    rw [← 𝔧                               hmaps_Q]
    apply 𝒷                ; intro Q hQ
    have hQf := 𝒜.mp                 hQ
    have hQI := 𝒲.mp              hQf.1
    have hQ_cop_B : 𝒞           (W * Q) B := hWB_cop.mul_left (hQf.2.2.coprime_dvd_right hB_dvd_K)
    have hWQ_m : W * Q ∈ 𝒹          1 ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊ :=
      𝒲.mpr              ⟨𝓁           hW_pos hQI.1, (𝓊                   W hQI.2).trans hWR2⟩
    have hconst : ∑ de ∈ Valid.filter (fun de => (∏ i : Fin r, Nat.lcm (de.1 i) (de.2 i)) = Q),
          E (W * ∏ i : Fin r, Nat.lcm (de.1 i) (de.2 i)) =
        ((Valid.filter (fun de => (∏ i : Fin r, Nat.lcm (de.1 i) (de.2 i)) = Q)).card : ℝ) * E (W * Q) := by
      rw [𝒰                rfl fun de hde => by rw [(𝒜.mp                 hde).2], 𝓀               , nsmul_eq_mul]
    rw [hconst]
    have hflt_eq : Valid.filter (fun de => (∏ i : Fin r, Nat.lcm (de.1 i) (de.2 i)) = Q) =
        (D ×ˢ D).filter (fun de => (∀ i j : Fin r, i ≠ j → 𝒞           (de.1 i) (de.2 j)) ∧
          (∏ i : Fin r, Nat.lcm (de.1 i) (de.2 i)) = Q) := by
      ext de; simp [Valid, 𝒜                , and_assoc]
    have hfib : ((Valid.filter (fun de => (∏ i : Fin r, Nat.lcm (de.1 i) (de.2 i)) = Q)).card : ℝ) ≤
        (3 * (r : ℝ)) ^ Q.primeFactors.card := by
      rw [hflt_eq]
      have h1 := fiber_card_le D (fun d hd => (hD_props d hd).2.1) Q hQf.2.1
      exact_mod_cast h1
    exact mul_le_mul_of_nonneg_right hfib (hE_nn (W * Q) hWQ_m hQ_cop_B)
  -- Cauchy-Schwarz on ∑ Q ∈ Q_set, (3*r)^ω(Q) * E(W*Q)!
  have hQ_Enn : ∀ Q ∈ Q_set, 0 ≤ E (W * Q) := by
    intro Q hQ
    have hQf := 𝒜.mp                 hQ
    have hQI := 𝒲.mp              hQf.1
    exact hE_nn (W * Q) (𝒲.mpr              ⟨𝓁           hW_pos hQI.1, (𝓊                   W hQI.2).trans hWR2⟩)
      (hWB_cop.mul_left (hQf.2.2.coprime_dvd_right hB_dvd_K))
  have hCS : ∑ Q ∈ Q_set, ((3 * (r : ℝ)) ^ Q.primeFactors.card) * E (W * Q) ≤
      √((2 * (x : ℝ) / (W.totient : ℝ)) *
        𝓖        (18 * (r : ℝ) ^ 2 * ∑ s ∈ 𝒳            (R ^ 2) \ 𝒳            D₀, (1 : ℝ) / (s : ℝ)) * E_BV) := by
    have hsum_nn : 0 ≤ ∑ Q ∈ Q_set, ((3 * (r : ℝ)) ^ Q.primeFactors.card) * E (W * Q) :=
      𝔉                 fun Q hQ => mul_nonneg (by positivity) (hQ_Enn Q hQ)
    rw [← 𝔾            hsum_nn]
    apply 𝕀                
    have hrew_sq : ∑ Q ∈ Q_set, ((3 * (r : ℝ)) ^ Q.primeFactors.card) * E (W * Q) =
        ∑ Q ∈ Q_set, (((3 * (r : ℝ)) ^ Q.primeFactors.card) * √(E (W * Q))) * √(E (W * Q)) := by
      apply 𝒰                rfl; intro Q hQ
      rw [mul_assoc, 𝕃                  (hQ_Enn Q hQ)]
    rw [hrew_sq]
    have hcs_ineq := 𝔦                              Q_set
      (fun Q => ((3 * (r : ℝ)) ^ Q.primeFactors.card) * √(E (W * Q)))
      (fun Q => √(E (W * Q)))
    have hfac1 : ∑ Q ∈ Q_set, (((3 * (r : ℝ)) ^ Q.primeFactors.card) * √(E (W * Q))) ^ 2 ≤
        (2 * (x : ℝ) / (W.totient : ℝ)) *
          𝓖        (18 * (r : ℝ) ^ 2 * ∑ s ∈ 𝒳            (R ^ 2) \ 𝒳            D₀, (1 : ℝ) / (s : ℝ)) := by
      have hterm : ∀ Q ∈ Q_set, (((3 * (r : ℝ)) ^ Q.primeFactors.card) * √(E (W * Q))) ^ 2 ≤
          (2 * (x : ℝ) / (W.totient : ℝ)) * (((9 * (r : ℝ) ^ 2) ^ Q.primeFactors.card) / (Q.totient : ℝ)) := by
        intro Q hQ
        have hQf := 𝒜.mp                 hQ
        have hcop_WQ : 𝒞           W Q := (hQf.2.2.coprime_dvd_right hW_dvd_K).symm
        rw [mul_pow, 𝔞            (hQ_Enn Q hQ), ← pow_mul, mul_comm Q.primeFactors.card 2, pow_mul,
          show (3 * (r : ℝ)) ^ 2 = 9 * (r : ℝ) ^ 2 by ring]
        have hE_le : E (W * Q) ≤ 2 * (x : ℝ) / ((W * Q).totient : ℝ) := min_le_right _ _
        have htot_eq : 2 * (x : ℝ) / ((W * Q).totient : ℝ) = (2 * (x : ℝ) / (W.totient : ℝ)) / (Q.totient : ℝ) := by
          rw [𝓹               hcop_WQ]; push_cast; ring
        have h1 := mul_le_mul_of_nonneg_left (hE_le.trans_eq htot_eq)
          (pow_nonneg (show (0 : ℝ) ≤ 9 * (r : ℝ) ^ 2 by positivity) Q.primeFactors.card)
        linarith [show ((9 * (r : ℝ) ^ 2) ^ Q.primeFactors.card) * ((2 * (x : ℝ) / (W.totient : ℝ)) / (Q.totient : ℝ)) =
          (2 * (x : ℝ) / (W.totient : ℝ)) * (((9 * (r : ℝ) ^ 2) ^ Q.primeFactors.card) / (Q.totient : ℝ)) by ring]
      calc _ ≤ ∑ Q ∈ Q_set, (2 * (x : ℝ) / (W.totient : ℝ)) * (((9 * (r : ℝ) ^ 2) ^ Q.primeFactors.card) / (Q.totient : ℝ)) :=
            𝒷                 hterm
        _ = (2 * (x : ℝ) / (W.totient : ℝ)) * ∑ Q ∈ Q_set, ((9 * (r : ℝ) ^ 2) ^ Q.primeFactors.card) / (Q.totient : ℝ) :=
            (𝒽              _ _ _).symm
        _ ≤ (2 * (x : ℝ) / (W.totient : ℝ)) *
              𝓖        (18 * (r : ℝ) ^ 2 * ∑ s ∈ 𝒳            (R ^ 2) \ 𝒳            D₀, (1 : ℝ) / (s : ℝ)) :=
            mul_le_mul_of_nonneg_left (euler_prod_omega_le hD_primes) (by positivity)
    have hfac2 : ∑ Q ∈ Q_set, (√(E (W * Q))) ^ 2 ≤ E_BV := by
      have hterm : ∀ Q ∈ Q_set, (√(E (W * Q))) ^ 2 ≤ M (W * Q) := fun Q hQ => by
        rw [𝔞            (hQ_Enn Q hQ)]; exact min_le_left _ _
      refine (𝒷                 hterm).trans ?_
      have hinj : 𝓽         (fun Q : ℕ => W * Q) (Q_set : Set ℕ) := fun a _ b _ heq =>
        Nat.eq_of_mul_eq_mul_left hW_pos heq
      rw [← 𝔐                (f := M) hinj]
      refine 𝓍                                     ?_ ?_
      · intro m hm
        rw [𝓘               ] at hm
        obtain ⟨Q, hQ, rfl⟩ := hm
        have hQf := 𝒜.mp                 hQ
        have hQI := 𝒲.mp              hQf.1
        exact 𝒜.mpr                 ⟨𝒲.mpr              ⟨𝓁           hW_pos hQI.1, (𝓊                   W hQI.2).trans hWR2⟩,
          hWB_cop.mul_left (hQf.2.2.coprime_dvd_right hB_dvd_K)⟩
      · intro m hm _; exact hM_nn m (𝒜.mp                 hm).1 (𝒜.mp                 hm).2
    have hfac2_nn : 0 ≤ ∑ Q ∈ Q_set, (√(E (W * Q))) ^ 2 := 𝔉                 fun _ _ => sq_nonneg _
    exact hcs_ineq.trans (mul_le_mul hfac1 hfac2 hfac2_nn (by positivity))
  exact hrem1.trans (mul_le_mul_of_nonneg_left (hgroup.trans hCS) (by positivity))

lemma selberg_crt_bv_main {r K D₀ R W B x y_floor : ℕ}
    (hW_sqf : Squarefree W) (hW_dvd_K : W ∣ K) (hB_dvd_K : B ∣ K) (hWB_cop : 𝒞           W B)
    (hD_primes : ∀ s : ℕ, s.Prime → s ≤ D₀ → s ∣ K)
    (h2r2 : 2 * r ^ 2 ≤ D₀) (hR1 : 1 ≤ R) (hRx : R < x / 2) (hDx : D₀ < x / 2)
    (hW_le_D0 : ∀ s ∈ W.primeFactors, s ≤ D₀)
    (hy_ge : 2 * r ^ 2 * x ≤ y_floor)
    (hWR2 : W * R ^ 2 ≤ ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊)
    (h : Fin r → ℕ) (hh_inj : 𝓎                  h) (hh_le : ∀ i, h i ≤ 2 * r ^ 2)
    (D : Finset (Fin r → ℕ))
    (hD_props : ∀ d ∈ D, (∀ i, 1 ≤ d i) ∧ Squarefree (∏ i, d i) ∧ 𝒞           (∏ i, d i) K ∧ ∏ i, d i ≤ R)
    (lam : (Fin r → ℕ) → ℝ) (Λ : ℝ) (hΛ_nn : 0 ≤ Λ) (hΛ : ∀ d ∈ D, |lam d| ≤ Λ)
    (M : ℕ → ℝ)
    (hBV : ∀ m ∈ 𝒹          1 ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊, 𝒞           m B → ∀ a : (ZMod m)ˣ,
      |(((𝒸          (x / 2) x).filter (fun p : ℕ => p.Prime ∧ (p : ZMod m) = (a : ZMod m))).card : ℝ) -
        (((𝒸          (x / 2) x).filter 𝓫        ).card : ℝ) / (m.totient : ℝ)| ≤ M m) :
    let P := (𝒸          (x / 2) x).filter 𝓫        
    let V := (𝒸          x y_floor).filter 𝓫        
    let T := 𝒹          (-(y_floor : ℤ)) (y_floor : ℤ)
    let G_W := ∏ s ∈ W.primeFactors, (s - (𝒩.image           (fun i : Fin r => (h i : ZMod s))).card)
    let Q1 := ∑ d ∈ D, ∑ e ∈ D,
      if (∀ i j : Fin r, i ≠ j → 𝒞           (d i) (e j)) then
        lam d * lam e / ((∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ)
      else 0
    let Q2 : Fin r → ℝ := fun i₀ =>
      ∑ d ∈ D.filter (fun d => d i₀ = 1), ∑ e ∈ D.filter (fun e => e i₀ = 1),
        if (∀ i j : Fin r, i ≠ j → 𝒞           (d i) (e j)) then
          lam d * lam e / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ)
        else 0
    let E_BV := ∑ m ∈ (𝒹          1 ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊).filter (fun m => 𝒞           m B), M m
    ∃ w : ℕ → ℤ → ℝ,
      (∀ p ∈ P, (∀ n, 0 ≤ w p n) ∧ (∀ n, n ∉ T → w p n = 0) ∧ (∀ n, w p n ≤ ((R : ℝ) * Λ) ^ 2) ∧
        |(∑ n ∈ T, w p n) - ((G_W : ℝ) / (W : ℝ)) * (2 * (y_floor : ℝ) + 1) * Q1| ≤
          (W : ℝ) * (∑ d ∈ D, |lam d|) ^ 2) ∧
      (∀ q ∈ V,
        |(∑ p ∈ P, ∑ i : Fin r, w p ((q : ℤ) - (h i : ℤ) * (p : ℤ))) -
          ((G_W : ℝ) / (W.totient : ℝ)) * (P.card : ℝ) * (∑ i₀ : Fin r, Q2 i₀)| ≤
          (r : ℝ) * (W : ℝ) * Λ ^ 2 *
            √((2 * (x : ℝ) / (W.totient : ℝ)) *
              𝓖        (18 * (r : ℝ) ^ 2 * ∑ s ∈ 𝒳            (R ^ 2) \ 𝒳            D₀, (1 : ℝ) / (s : ℝ)) * E_BV)) := by
  intro P V T G_W Q1 Q2 E_BV
  refine ⟨sieveWeight h T W D lam, ?_, ?_⟩
  · intro p hp
    have hpp : p.Prime := (𝒜.mp                 hp).2
    have hRp : R < p := lt_trans hRx (𝓌.mp              (𝒜.mp                 hp).1).1
    have hWp : ∀ s ∈ W.primeFactors, ¬ s ∣ p := by
      intro s hs hsdvd
      have hsp := 𝒦                             hs
      have hs_le := hW_le_D0 s hs
      have hp_gt : D₀ < p := lt_trans hDx (𝓌.mp              (𝒜.mp                 hp).1).1
      have := (hpp.eq_one_or_self_of_dvd s hsdvd).resolve_left hsp.ne_one
      omega
    have hpt := pointwise_w_bound (W := W) hD_primes h2r2 hpp hRp h hh_inj hh_le T D hD_props lam Λ hΛ_nn hΛ
    have hS1 := S1_expansion_bound hW_sqf hW_dvd_K hD_primes h2r2 hpp hRp hWp h hh_inj hh_le D hD_props lam (y_floor := y_floor)
    exact ⟨hpt.1, hpt.2.1, hpt.2.2, hS1⟩
  · intro q hq
    rw [𝓜              , 𝒽             , ← 𝒾                     ]
    refine (𝒴                         _ _).trans ?_
    calc _ ≤ ∑ _i₀ : Fin r, (W : ℝ) * Λ ^ 2 *
            √((2 * (x : ℝ) / (W.totient : ℝ)) *
              𝓖        (18 * (r : ℝ) ^ 2 * ∑ s ∈ 𝒳            (R ^ 2) \ 𝒳            D₀, (1 : ℝ) / (s : ℝ)) * E_BV) :=
          𝒷                 fun i₀ _ =>
            S2_single_i0_bound hW_sqf hW_dvd_K hB_dvd_K hWB_cop hD_primes h2r2 hR1 hRx hDx hW_le_D0 hy_ge hWR2 hq
              h hh_inj hh_le D hD_props lam Λ hΛ_nn hΛ M hBV i₀
      _ = (r : ℝ) * (W : ℝ) * Λ ^ 2 *
            √((2 * (x : ℝ) / (W.totient : ℝ)) *
              𝓖        (18 * (r : ℝ) ^ 2 * ∑ s ∈ 𝒳            (R ^ 2) \ 𝒳            D₀, (1 : ℝ) / (s : ℝ)) * E_BV) := by
          rw [𝓀               , 𝓙               , Fintype.card_fin, nsmul_eq_mul]; ring

end SelbergPart3


theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro r K D₀ R W B x y h D lam Λ M M₃ P hW_sqf hW_dvd_K hB_dvd_K hWB_cop hD_primes
    h2r2 hR1 hRx hDx hW_le_D0 hy_ge hWR2 hh_inj hh_le hD_props hΛ_nn hΛ hBV
    T G_W cp Q1 Q2 E_BV
  have hmain := SelbergPart3.selberg_crt_bv_main hW_sqf hW_dvd_K hB_dvd_K hWB_cop hD_primes
    h2r2 hR1 hRx hDx hW_le_D0 hy_ge hWR2 h hh_inj hh_le D hD_props lam Λ hΛ_nn hΛ M hBV
  convert hmain
