import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R1
import Mathlib
open Finset renaming mem_filter → 𝒜,Icc → 𝒞,mem_Icc → 𝒡,sum_congr → 𝒣,range → 𝒦,sum_le_sum_of_subset_of_nonneg → 𝒨,mem_powerset → 𝒪,mem_range → 𝒯,mem_coe → 𝒲,mem_product → 𝒳,sum_le_sum → 𝒴,mem_insert_of_mem → 𝒵,mem_union_left → 𝒼,mul_sum → 𝒽,mem_insert_self → 𝓀,card_le_card → 𝓈,mem_image → 𝓊,Ioc → 𝓋,sum_mul_sum → 𝓌,sum_nonneg → 𝓍,card_union_le → 𝓎,prod_div_distrib → 𝓐,mem_union_right → 𝓒,card_le_card_of_injOn → 𝓓,prod_congr → 𝓔,prod_one_add → 𝓚,induction_on → 𝓛,prod_insert → 𝓜,mem_biUnion → 𝓠,mem_Ioc → 𝓦,mem_insert → 𝓧,sum_image → 𝓪,prod_dvd_prod_of_subset → 𝓫,card_union_of_disjoint → 𝓬,sum_product' → 𝓮,prod_le_prod → 𝓯,sum_bij → 𝓰,prod_nonneg → 𝓲,sum_insert → 𝓴,prod_const → 𝓵,sum_comm' → 𝓹,mem_union → 𝓺,mem_sdiff → 𝓻,prod_le_pow_card → 𝓽,prod_inv_distrib → 𝓾,sum_add_distrib → 𝔀,card_biUnion_le → 𝔁,prod_pow → 𝔃,prod_pos → 𝔄,sum_mul → 𝔌,disjoint_left → 𝔍,card_le_card_of_surjOn → 𝔘,exists_subset_card_eq → 𝔚,sum_div → 𝔜,dvd_prod_of_mem → 𝔣,card_singleton → 𝔤,mem_singleton → 𝔦,filter_subset → 𝔧,card_image_le → 𝔨,prod_attach → 𝔯,sum_filter → 𝔳,prod_sdiff → 𝔴,sum_const → 𝔵,sum_comm → 𝔷,prod_sum → 𝔸,mem_pi → 𝕂,sum_singleton → 𝕖,sum_range_succ → 𝕗,sum_le_card_nsmul → 𝕘,sum_ite_eq → 𝕙,sum_ite → 𝕚,sum_fiberwise_of_maps_to → 𝕛,sum_eq_zero → 𝕜,sum_const_zero → 𝕝,singleton_subset_iff → 𝕞,sdiff_nonempty_of_card_lt_card → 𝕟,prod_union_inter → 𝕠,prod_union → 𝕡,prod_le_prod' → 𝕢,prod_eq_zero → 𝕣,prod_const_one → 𝕤,pow_card_le_prod → 𝕥,notMem_empty → 𝕦,mul_prod_erase → 𝕧,mem_erase → 𝕨,le_card_sdiff → 𝕩,lcm_ne_zero_iff → 𝕪,lcm_dvd → 𝕫,erase_subset → 𝕬,dvd_lcm → 𝕭,card_product → 𝕮,card_powerset → 𝕯,card_pair → 𝕰,card_image_of_injOn → 𝕱,card_empty → 𝕲,card_biUnion → 𝕳,add_sum_erase → 𝕴,Icc_subset_Icc_right → 𝕵
open Finset.Subset renaming trans → 𝓿
open Monoid renaming exponent → 𝒢,exponent_ne_zero_of_finite → 𝕔,exponent_dvd_iff_forall_pow_eq_one → 𝕕
open Nat renaming mem_primeFactors_of_ne_zero → 𝒝,sqrt → 𝒤,mul_div_cancel' → 𝒥,Coprime → 𝒧,pos_of_ne_zero → 𝒩,mem_divisors → 𝒬,mul_le_mul_right → 𝒭,pow_le_pow_right → 𝒰,prod_primeFactors_of_squarefree → 𝒱,pow_le_pow_left → 𝒶,coprime_of_squarefree_mul → 𝒷,le_of_dvd → 𝒸,cast_pow → 𝒹,div_dvd_of_dvd → 𝒺,card → 𝒻,primeFactors_mul → 𝒿,pos_of_dvd_of_pos → 𝓂,le_div_iff_mul_le → 𝓃,prod_primeFactors_pow_factorization → 𝓄,cast_le → 𝓅,Prime → 𝓆,mul_le_mul_left → 𝓉,cast_nonneg → 𝓏,centralBinom → 𝓑,cast_prod → 𝓖,div_lt_iff_lt_mul → 𝓗,squarefree_iff_factorization_le_one → 𝓘,coprime_prod_right_iff → 𝓙,exists_prime_and_dvd → 𝓡,div_add_mod → 𝓢,div_mul_cancel → 𝓣,coprime_primes → 𝓥,mul_div_cancel_left → 𝓨,modEq_zero_iff_dvd → 𝓩,mod_eq_of_lt → 𝓭,div_mul_le_self → 𝓱,ceil → 𝓳,prod_primeFactors_dvd → 𝓶,mul_pos → 𝓷,lt_succ_sqrt' → 𝓸,mul_mod_left → 𝔂,mod_lt → 𝔅,cast_pos → 𝔆,cast_one → 𝔇,cast_mul → 𝔈,totient_pos → 𝔊,ordProj_dvd → 𝔋,factorization_lt → 𝔏,chineseRemainder → 𝔐,modEq_and_modEq_iff_modEq_mul → 𝔔,sqrt_pos → 𝔕,succ_le_of_lt → 𝔖,lt_succ_of_lt → 𝔗,pow_factorization_choose_le → 𝔙,gcd_dvd_left → 𝔛,gcd_mul_of_coprime_of_dvd → 𝔝,lcm_ne_zero → 𝔞,div_le_self → 𝔟,prime_dvd_prime_iff_eq → 𝔡,eq_of_factorization_eq → 𝔢,sqrt_le' → 𝔩,dvd_of_mod_eq_zero → 𝔬,primeFactors_mono → 𝔭,factorization_mul → 𝔮,lcm_dvd → 𝔰,dvd_gcd → 𝔱,div_le_div_right → 𝔲,mul_div_cancel → 𝔶,dvd_lcm_right → 𝔹,zero_lt_succ → 𝔾,sqrt_le_self → 𝔿,max_eq_right → 𝕀,dvd_lcm_left → 𝕁,max_eq_left → 𝕃,one_le_pow → 𝕄,mul_le_mul → 𝕅,mul_div_le → 𝕆,cast_sub → 𝕊,card_Icc → 𝕌,pow_pos → 𝕍,le_ceil → 𝕎,div_pos → 𝕏
open Real renaming log → 𝒠,log_pow → 𝒾,log_le_sub_one_of_pos → 𝓁,log_le_log → 𝓇,log_nonneg → 𝔉,rpow_pos_of_pos → 𝔎,log_two_gt_d9 → 𝔒,rpow_natCast → 𝔓,rpow_natCast_mul → 𝔫,log_pos → 𝕇,log_mul → 𝕈,log_div → 𝕉,rpow_one → 𝕻,rpow_mul → 𝕼,rpow_le_rpow_iff → 𝕽,rpow_add → 𝕾,log_le_log_iff → 𝕿
open Set renaming InjOn → 𝔑
open ZMod renaming natCast_eq_zero_iff → 𝓼,val_natCast_of_lt → 𝔥,natCast_zmod_val → 𝔪,val → 𝕐,val_zero → 𝕷,val_lt → 𝕸,val_coe_unit_coprime → 𝕹,natCast_eq_natCast_iff → 𝕺


/-!
Elementary step proof of depth-2 hypothesis `Erdos1057.erdos_1057.variants.agp_infinite.R1.H2.R1.H1`:

1. Elementary Chebyshev lower bound `π(T) ≥ (1 / 3) * T / log T` via `Nat.four_pow_le_two_mul_self_mul_centralBinom`
   and `Nat.pow_factorization_choose_le`, and LCM upper bound `lcm(1..Y) ≤ 8 ^ Y` via `primorial_le_four_pow`.
2. Purely finite 2-dimensional Selberg upper sieve on shifted prime pairs `(r, m * r + 1)` with elementary
   lower bound on `G_m(z)` and squarefree divisor-sum bound on `∑ (m / φ(m))^2 / m`, producing at least
   `6 * Y + K + 100` primes `q ∈ (T^(1 - δ/2), T]` with `(q - 1) ∣ lcm(1..Y)`.
3. Fermat's Little Theorem exponent bound `Monoid.exponent (ZMod L)ˣ ∣ W ≤ 8 ^ Y`, prime-factor avoidance
   for the `K`-element exceptional set `E X`, and exponential dominance `|D| = 2 ^ (6 * Y + 99)` closing `H1`.
-/

namespace Erdos1057H1


-- ============================================================================
-- Section 0: Elementary Finset, Divisibility, and Harmonic Helpers
-- ============================================================================

private lemma prod_dvd_of_pairwise_coprime {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℕ) (n : ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 𝒧 (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ n) :
    (∏ i ∈ s, f i) ∣ n := by
  induction s using 𝓛 with
  | empty => simp
  | insert a s ha ih =>
      rw [𝓜 ha]
      have h1 : f a ∣ n := hdvd a (𝓀 a s)
      have h2 : (∏ i ∈ s, f i) ∣ n :=
        ih (fun i hi j hj hij =>
              hcop i (𝒵 hi) j (𝒵 hj) hij)
           (fun i hi => hdvd i (𝒵 hi))
      have h3 : 𝒧 (f a) (∏ i ∈ s, f i) :=
        𝓙.mpr fun i hi =>
          hcop a (𝓀 a s) i (𝒵 hi)
            (fun h => ha (h ▸ hi))
      exact h3.mul_dvd_of_dvd_of_dvd h1 h2

private lemma primeFactors_one_eq : (1 : ℕ).primeFactors = ∅ := by
  ext p
  simp [𝒝]

private lemma prod_primes_pos {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    0 < ∏ q ∈ S, q := by
  revert hS
  refine 𝓛 S ?_ ?_
  · intro _
    simp
  · intro a s ha ih hS
    rw [𝓜 ha]
    have ha_pos : 0 < a := (hS a (𝓀 a s)).pos
    have hs_pos : 0 < ∏ q ∈ s, q := ih (fun q hq => hS q (𝒵 hq))
    exact 𝓷 ha_pos hs_pos

private lemma primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    (∏ q ∈ S, q).primeFactors = S := by
  revert hS
  refine 𝓛 S ?_ ?_
  · intro _
    simp
  · intro a s ha ih hS
    have ha_prime : a.Prime := hS a (𝓀 a s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (𝒵 hq)
    have hs_pos : 0 < ∏ q ∈ s, q := prod_primes_pos hs_prime
    rw [𝓜 ha, 𝒿 ha_prime.ne_zero hs_pos.ne',
      ha_prime.primeFactors, ih hs_prime]
    ext x
    simp

private lemma disjoint_primeFactors_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : 𝒧 a b) : Disjoint a.primeFactors b.primeFactors := by
  rw [𝔍]
  intro p hpa hpb
  have h1 := (𝒝 ha).mp hpa
  have h2 := (𝒝 hb).mp hpb
  have hdvd : p ∣ Nat.gcd a b := 𝔱 h1.2 h2.2
  rw [hcop.gcd_eq_one] at hdvd
  exact h1.1.not_dvd_one hdvd

private lemma factorization_eq_zero_of_not_mem {n p : ℕ} (hn : n ≠ 0)
    (h : p ∉ n.primeFactors) : n.factorization p = 0 := by
  by_cases hpp : p.Prime
  · exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
      h ((𝒝 hn).mpr ⟨hpp, hd⟩)
  · exact Nat.factorization_eq_zero_of_not_prime n hpp

private lemma squarefree_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using 𝓛 with
  | empty => simp [squarefree_one]
  | insert p s hp ih =>
      rw [𝓜 hp]
      have hpp : p.Prime := hs p (𝓀 p s)
      have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (𝒵 hq)
      have hcop : 𝒧 p (∏ q ∈ s, q) :=
        𝓙.mpr fun q hq =>
          (𝓥 hpp (hs' q hq)).mpr (fun h => hp (h ▸ hq))
      exact (Nat.squarefree_mul hcop).mpr ⟨hpp.squarefree, ih hs'⟩

private lemma primeFactors_lcm_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  have hlcm0 : Nat.lcm a b ≠ 0 := 𝔞 ha hb
  ext p
  simp only [𝓺, 𝒝 hlcm0, 𝒝 ha, 𝒝 hb]
  constructor
  · rintro ⟨hp, hd⟩
    have hdab : p ∣ a * b := hd.trans (𝔰 (dvd_mul_right a b) (dvd_mul_left b a))
    rcases hp.dvd_mul.mp hdab with hda | hdb
    · exact Or.inl ⟨hp, hda⟩
    · exact Or.inr ⟨hp, hdb⟩
  · rintro (⟨hp, hda⟩ | ⟨hp, hdb⟩)
    · exact ⟨hp, hda.trans (𝕁 a b)⟩
    · exact ⟨hp, hdb.trans (𝔹 a b)⟩

private lemma squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  rw [𝓘 (𝔞 ha.ne_zero hb.ne_zero)]
  intro p
  rw [Nat.factorization_lcm ha.ne_zero hb.ne_zero, Finsupp.sup_apply]
  exact sup_le ((𝓘 ha.ne_zero).mp ha p)
    ((𝓘 hb.ne_zero).mp hb p)

private lemma harmonic_ge_log (K : ℕ) :
    𝒠 ((K : ℝ) + 1) ≤ ∑ n ∈ 𝒞 (1 : ℕ) K, ((n : ℝ))⁻¹ := by
  induction K with
  | zero => simp
  | succ k ih =>
      have hIcc : 𝒞 (1 : ℕ) (k + 1) = insert (k + 1) (𝒞 (1 : ℕ) k) := by
        ext x; simp only [𝒡, 𝓧]; omega
      rw [hIcc, 𝓴 (by simp)]
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hstep : 𝒠 (((k + 1 : ℕ) : ℝ) + 1) - 𝒠 ((k : ℝ) + 1) ≤
          (((k + 1 : ℕ) : ℝ))⁻¹ := by
        have hcast : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
        have hcast1 : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
        rw [hcast, hcast1, ← 𝕉 hk2.ne' hk1.ne']
        have hle := 𝓁 (div_pos hk2 hk1)
        have heq : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = ((k : ℝ) + 1)⁻¹ := by
          rw [div_sub_one hk1.ne', inv_eq_one_div]; ring
        linarith
      linarith

private lemma harmonic_le_one_add_log (M : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ 𝒞 (1 : ℕ) M, ((n : ℝ))⁻¹ ≤ 1 + 𝒠 (M : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
  induction k with
  | zero => simp
  | succ m ih =>
      have hIcc : 𝒞 (1 : ℕ) (m + 1 + 1) =
          insert (m + 2) (𝒞 (1 : ℕ) (m + 1)) := by
        ext x; simp only [𝒡, 𝓧]; omega
      rw [hIcc, 𝓴 (by simp)]
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hstep : (((m + 2 : ℕ) : ℝ))⁻¹ ≤ 𝒠 (((m + 1 + 1 : ℕ) : ℝ)) - 𝒠 (((m + 1 : ℕ) : ℝ)) := by
        have hcast2 : (((m + 1 + 1 : ℕ) : ℝ)) = (m : ℝ) + 2 := by push_cast; ring
        have hcast1 : (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by push_cast; ring
        rw [hcast2, hcast1]
        have hle := 𝓁 (div_pos hm1 hm2)
        rw [𝕉 hm1.ne' hm2.ne'] at hle
        have heq : ((m : ℝ) + 1) / ((m : ℝ) + 2) - 1 = -(((m : ℝ) + 2)⁻¹) := by
          rw [div_sub_one hm2.ne', inv_eq_one_div]; ring
        linarith only [hle, heq]
      exact (add_le_add hstep (ih (by omega))).trans_eq (by ring)

private lemma sum_inv_sq_Ioc_aux (S U : ℕ) (hS : 1 ≤ S) :
    ∑ r ∈ 𝓋 (S : ℕ) U, (1 : ℝ) / ((r : ℝ) ^ 2) ≤
      1 / (S : ℝ) - 1 / ((max S U : ℕ) : ℝ) := by
  induction U with
  | zero => simp [𝕃 (Nat.zero_le S)]
  | succ u ih =>
      by_cases hSu : S ≤ u
      · have hIoc : 𝓋 (S : ℕ) (u + 1) = insert (u + 1) (𝓋 (S : ℕ) u) := by
          ext x; simp only [𝓦, 𝓧]; omega
        rw [hIoc, 𝓴 (by simp)]
        rw [𝕀 hSu] at ih
        rw [𝕀 (by omega : S ≤ u + 1)]
        have hu : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
        have hu1 : (0 : ℝ) < ((u + 1 : ℕ) : ℝ) := by positivity
        have hstep : (1 : ℝ) / (((u + 1 : ℕ) : ℝ) ^ 2) ≤
            1 / (u : ℝ) - 1 / ((u + 1 : ℕ) : ℝ) := by
          have hsub : 1 / (u : ℝ) - 1 / ((u + 1 : ℕ) : ℝ) =
              1 / ((u : ℝ) * ((u + 1 : ℕ) : ℝ)) := by
            rw [div_sub_div _ _ hu.ne' hu1.ne']
            have hnum : 1 * ((u + 1 : ℕ) : ℝ) - (u : ℝ) * 1 = 1 := by push_cast; ring
            rw [hnum]
          rw [hsub]
          apply one_div_le_one_div_of_le (mul_pos hu hu1)
          have hle : (u : ℝ) ≤ ((u + 1 : ℕ) : ℝ) := by push_cast; linarith
          nlinarith
        linarith
      · have hIoc : 𝓋 (S : ℕ) (u + 1) = ∅ := by
          ext x; simp only [𝓦, 𝕦, iff_false]; omega
        simp [hIoc, 𝕃 (by omega : u + 1 ≤ S)]

private lemma sum_inv_sq_Ioc_le (S U : ℕ) (hS : 1 ≤ S) :
    ∑ r ∈ 𝓋 (S : ℕ) U, (1 : ℝ) / ((r : ℝ) ^ 2) ≤ 1 / (S : ℝ) := by
  have h1 := sum_inv_sq_Ioc_aux S U hS
  have hpos : (0 : ℝ) ≤ 1 / ((max S U : ℕ) : ℝ) := by positivity
  linarith

private lemma sum_inv_sq_Icc_le_two (N : ℕ) :
    ∑ n ∈ 𝒞 (1 : ℕ) N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 2 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hIcc : 𝒞 (1 : ℕ) N = insert 1 (𝓋 (1 : ℕ) N) := by
      ext x; simp only [𝒡, 𝓧, 𝓦]; omega
    rw [hIcc, 𝓴 (by simp)]
    have htail := sum_inv_sq_Ioc_le 1 N le_rfl
    norm_num at htail ⊢
    linarith

private lemma one_sub_mul_geom_sum (r : ℝ) (N : ℕ) :
    (1 - r) * ∑ e ∈ 𝒦 (N + 1), r ^ e = 1 - r ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ k ih => rw [𝕗, mul_add, ih]; ring

private lemma geom_sum_inv_le {p : ℕ} (hp : 2 ≤ p) (N : ℕ) :
    ∑ e ∈ 𝒦 (N + 1), ((p : ℝ)⁻¹) ^ e ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have h1r : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / (p : ℝ) := by
    rw [inv_eq_one_div, one_sub_div hp_pos.ne']
  have hmul : (1 - (p : ℝ)⁻¹) * ∑ e ∈ 𝒦 (N + 1), ((p : ℝ)⁻¹) ^ e ≤ 1 := by
    rw [one_sub_mul_geom_sum]
    have hpow : (0 : ℝ) ≤ ((p : ℝ)⁻¹) ^ (N + 1) := by positivity
    linarith
  rw [le_div_iff₀ hp1_pos]
  rw [h1r, div_eq_mul_inv] at hmul
  have hmul' : ((p : ℝ) - 1) * ∑ e ∈ 𝒦 (N + 1), ((p : ℝ)⁻¹) ^ e ≤ (p : ℝ) := by
    have := mul_le_mul_of_nonneg_right hmul hp_pos.le
    have hlhs : ((p : ℝ) - 1) * (p : ℝ)⁻¹ *
        (∑ e ∈ 𝒦 (N + 1), ((p : ℝ)⁻¹) ^ e) * (p : ℝ) =
        ((p : ℝ) - 1) * ∑ e ∈ 𝒦 (N + 1), ((p : ℝ)⁻¹) ^ e := by
      have : (p : ℝ)⁻¹ * (p : ℝ) = 1 := inv_mul_cancel₀ hp_pos.ne'
      calc
        ((p : ℝ) - 1) * (p : ℝ)⁻¹ * (∑ e ∈ 𝒦 (N + 1), ((p : ℝ)⁻¹) ^ e) * (p : ℝ)
            = ((p : ℝ) - 1) * ((p : ℝ)⁻¹ * (p : ℝ)) *
                ∑ e ∈ 𝒦 (N + 1), ((p : ℝ)⁻¹) ^ e := by ring
        _ = ((p : ℝ) - 1) * ∑ e ∈ 𝒦 (N + 1), ((p : ℝ)⁻¹) ^ e := by rw [this, mul_one]
    linarith
  rw [mul_comm]
  exact hmul'

-- ============================================================================
-- Section 1: Chebyshev Lower Bound on pi(T)
-- ============================================================================

private lemma chebyshev_four_pow_le (m : ℕ) (hm : 1 ≤ m) :
    4 ^ m ≤ (2 * m) * (2 * m) ^ ((𝒞 (1 : ℕ) (2 * m)).filter 𝓆).card := by
  have h1 : 4 ^ m ≤ 2 * m * 𝓑 m :=
    Nat.four_pow_le_two_mul_self_mul_centralBinom m hm
  have hcb0 : 𝓑 m ≠ 0 := Nat.centralBinom_ne_zero m
  have h2m_pos : 0 < 2 * m := by omega
  have hcb_le : 𝓑 m ≤ (2 * m) ^ (𝓑 m).primeFactors.card := by
    conv_lhs => rw [𝓄 hcb0]
    exact 𝓽 _ _ (2 * m) (fun _ _ => 𝔙 h2m_pos)
  have hsub : (𝓑 m).primeFactors ⊆ (𝒞 (1 : ℕ) (2 * m)).filter 𝓆 := by
    intro p hp
    rw [𝒝 hcb0] at hp
    have h1le : 1 ≤ (𝓑 m).factorization p :=
      (hp.1.dvd_iff_one_le_factorization hcb0).mp hp.2
    have hple : p ≤ 2 * m := calc
      p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (𝓑 m).factorization p := 𝒰 hp.1.pos h1le
      _ ≤ 2 * m := 𝔙 h2m_pos
    exact 𝒜.mpr ⟨𝒡.mpr ⟨hp.1.pos, hple⟩, hp.1⟩
  have hpow := 𝒰 h2m_pos (𝓈 hsub)
  exact h1.trans (𝓉 (2 * m) (hcb_le.trans hpow))

private lemma prime_count_lower_bound (T : ℕ) (hT : 100 ≤ T) :
    (1 / 3 : ℝ) * (T : ℝ) / 𝒠 (T : ℝ) ≤
      (((𝒞 (1 : ℕ) T).filter 𝓆).card : ℝ) := by
  set m := T / 2
  have hm1 : 1 ≤ m := by omega
  have h2m_le : 2 * m ≤ T := 𝕆 T 2
  have hT_sub : T - 1 ≤ 2 * m := by omega
  have hcard_le : ((𝒞 (1 : ℕ) (2 * m)).filter 𝓆).card ≤
      ((𝒞 (1 : ℕ) T).filter 𝓆).card := by
    apply 𝓈
    intro p hp
    simp only [𝒜, 𝒡] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans h2m_le⟩, hp.2⟩
  have hchebR : ((4 : ℝ) ^ m) ≤
      ((2 * m : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ) ^ ((𝒞 (1 : ℕ) (2 * m)).filter 𝓆).card := by
    exact_mod_cast chebyshev_four_pow_le m hm1
  have h2mpos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * m by omega)
  have hlogT_pos : 0 < 𝒠 (T : ℝ) := 𝕇 (by exact_mod_cast (show 1 < T by omega))
  have hlog_ineq : 𝒠 ((4 : ℝ) ^ m) ≤ 𝒠 (((2 * m : ℕ) : ℝ) *
        ((2 * m : ℕ) : ℝ) ^ ((𝒞 (1 : ℕ) (2 * m)).filter 𝓆).card) := 𝓇 (by positivity) hchebR
  rw [𝒾, 𝕈 h2mpos.ne' (pow_ne_zero _ h2mpos.ne'), 𝒾] at hlog_ineq
  have hlog2m_le : 𝒠 ((2 * m : ℕ) : ℝ) ≤ 𝒠 (T : ℝ) := 𝓇 h2mpos (by exact_mod_cast h2m_le)
  have hlog2m_nonneg : 0 ≤ 𝒠 ((2 * m : ℕ) : ℝ) := 𝔉 (by exact_mod_cast (show 1 ≤ 2 * m by omega))
  have hcardR : (((𝒞 (1 : ℕ) (2 * m)).filter 𝓆).card : ℝ) ≤
      (((𝒞 (1 : ℕ) T).filter 𝓆).card : ℝ) := by exact_mod_cast hcard_le
  have hlog4 : 𝒠 (4 : ℝ) = 2 * 𝒠 2 := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, 𝒾]; norm_num
  have hlog2_gt : (0.693 : ℝ) < 𝒠 2 := by linarith [𝔒]
  have hlog10_le : 𝒠 (10 : ℝ) ≤ 4 := by
    have h1 : 𝒠 (10 : ℝ) ≤ 𝒠 ((2 : ℝ) ^ (4 : ℕ)) := 𝓇 (by norm_num) (by norm_num)
    rw [𝒾] at h1
    push_cast at h1
    have h2 := 𝓁 (by norm_num : (0 : ℝ) < 2)
    linarith
  have hTR : (100 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < (T : ℝ) := by linarith
  have hlogT_le : 𝒠 (T : ℝ) ≤ (13 / 100 : ℝ) * (T : ℝ) := by
    have hT10 : (T : ℝ) = ((T : ℝ) / 10) * 10 := by ring
    rw [hT10, 𝕈 (by positivity) (by norm_num)]
    have h1 := 𝓁 (show (0 : ℝ) < (T : ℝ) / 10 by positivity)
    linarith
  have hmR : ((T : ℝ) - 1) / 2 ≤ (m : ℝ) := by
    have hcast : ((T - 1 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast hT_sub
    rw [𝕊 (by omega : 1 ≤ T), 𝔈] at hcast
    norm_num at hcast
    linarith
  have hmain : (m : ℝ) * 𝒠 4 ≤
      ((((𝒞 (1 : ℕ) T).filter 𝓆).card : ℝ) + 1) * 𝒠 (T : ℝ) := by
    calc
      (m : ℝ) * 𝒠 4
          ≤ ((((𝒞 (1 : ℕ) (2 * m)).filter 𝓆).card : ℝ) + 1) * 𝒠 ((2 * m : ℕ) : ℝ) := by rw [add_one_mul]; linarith
      _ ≤ ((((𝒞 (1 : ℕ) T).filter 𝓆).card : ℝ) + 1) * 𝒠 (T : ℝ) :=
        mul_le_mul (by linarith) hlog2m_le hlog2m_nonneg (by positivity)
  rw [div_le_iff₀ hlogT_pos]
  rw [hlog4, add_one_mul] at hmain
  have hm_lb : (0.68 : ℝ) * (T : ℝ) ≤ (m : ℝ) * (2 * 𝒠 2) := by nlinarith
  linarith

-- ============================================================================
-- Section 2: LCM Upper Bound W = (Icc 1 Y).lcm id <= 8 ^ Y
-- ============================================================================

private lemma lcm_Icc_pos (Y : ℕ) : 0 < (𝒞 (1 : ℕ) Y).lcm id := by
  apply 𝒩
  rw [𝕪]
  intro x hx
  simp only [𝒡, id_eq] at hx ⊢
  omega

private lemma lcm_Icc_le_four_pow_mul (Y : ℕ) (hY : 1 ≤ Y) :
    (𝒞 (1 : ℕ) Y).lcm id ≤ 4 ^ Y * Y ^ (𝒤 Y) := by
  set P := (𝒞 (1 : ℕ) (𝒤 Y)).filter 𝓆
  set R := primorial Y * ∏ p ∈ P, p ^ (Nat.log p Y)
  have hR_pos : 0 < R := 𝓷 (primorial_pos Y) (𝔄 fun _ hp => 𝕍 (𝒜.mp hp).2.pos)
  have hdvd : (𝒞 (1 : ℕ) Y).lcm id ∣ R := by
    apply 𝕫
    intro n hn
    simp only [𝒡, id_eq] at hn ⊢
    have hn0 : n ≠ 0 := by omega
    rw [𝓄 hn0]
    apply prod_dvd_of_pairwise_coprime
    · intro p hp q hq hpq
      have hpp := (𝒝 hn0).mp hp
      have hqq := (𝒝 hn0).mp hq
      exact ((𝓥 hpp.1 hqq.1).mpr hpq).pow _ _
    · intro p hp
      have hpp := (𝒝 hn0).mp hp
      have hpow_le : p ^ n.factorization p ≤ Y :=
        (𝒸 (by omega) (𝔋 n p)).trans hn.2
      by_cases hps : p ≤ 𝒤 Y
      · have hpP : p ∈ P := 𝒜.mpr ⟨𝒡.mpr ⟨hpp.1.pos, hps⟩, hpp.1⟩
        have h1 : p ^ n.factorization p ∣ p ^ Nat.log p Y :=
          pow_dvd_pow p (Nat.le_log_of_pow_le hpp.1.one_lt hpow_le)
        exact (h1.trans (𝔣 (fun q => q ^ Nat.log q Y) hpP)).trans
          (dvd_mul_left _ _)
      · have hsq_gt : Y < p * p := Nat.sqrt_lt.mp (by omega)
        have hfac_le1 : n.factorization p ≤ 1 := by
          by_contra hgt
          have hpsq : p ^ 2 ≤ p ^ n.factorization p := 𝒰 hpp.1.pos (by omega)
          have : p * p ≤ Y := by simpa [pow_two] using hpsq.trans hpow_le
          omega
        have hpleY : p ≤ Y := (𝒸 (by omega) hpp.2).trans hn.2
        have h1 : p ^ n.factorization p ∣ p := by simpa using pow_dvd_pow p hfac_le1
        exact (h1.trans (hpp.1.dvd_primorial_iff.mpr hpleY)).trans (dvd_mul_right _ _)
  have hprod_le : ∏ p ∈ P, p ^ Nat.log p Y ≤ Y ^ P.card := 𝓽 _ _ Y (fun p _ => Nat.pow_log_le_self p (by omega))
  have hP_card : P.card ≤ 𝒤 Y := by
    calc
      P.card ≤ (𝒞 (1 : ℕ) (𝒤 Y)).card := 𝓈 (𝔧 _ _)
      _ = 𝒤 Y := by simp
  exact (𝒸 hR_pos hdvd).trans
    (𝕅 (primorial_le_four_pow Y) (hprod_le.trans (𝒰 hY hP_card)))

private lemma lcm_Icc_le_eight_pow {Y : ℕ} (hY : 1 ≤ Y)
    (hlog : (𝒤 Y : ℝ) * 𝒠 (Y : ℝ) ≤ (Y : ℝ) * 𝒠 2) :
    (𝒞 (1 : ℕ) Y).lcm id ≤ 8 ^ Y := by
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have h2pow : Y ^ (𝒤 Y) ≤ 2 ^ Y := by
    have hlog_eq : 𝒠 ((Y : ℝ) ^ (𝒤 Y)) ≤ 𝒠 ((2 : ℝ) ^ Y) := by
      rw [𝒾, 𝒾]; exact hlog
    exact_mod_cast (𝕿 (pow_pos hYpos _) (by positivity)).mp hlog_eq
  calc
    (𝒞 (1 : ℕ) Y).lcm id ≤ 4 ^ Y * Y ^ (𝒤 Y) := lcm_Icc_le_four_pow_mul Y hY
    _ ≤ 4 ^ Y * 2 ^ Y := 𝓉 _ h2pow
    _ = 8 ^ Y := by rw [← mul_pow]; rfl

-- ============================================================================
-- Section 3: Higher-Prime-Power Tail Bound
-- ============================================================================

private lemma card_Icc_dvd_sub_one_le (T d : ℕ) (hd : 1 ≤ d) :
    ((𝒞 (2 : ℕ) T).filter (fun q => d ∣ (q - 1))).card ≤ T / d := by
  have hcard : ((𝒞 (2 : ℕ) T).filter (fun q => d ∣ (q - 1))).card ≤
      (𝒞 (1 : ℕ) (T / d)).card := by
    apply 𝓓 (fun q => (q - 1) / d)
    · intro q hq
      simp only [𝒲, 𝒜, 𝒡] at hq ⊢
      obtain ⟨⟨hq2, hqT⟩, k, hk⟩ := hq
      have hk1 : 1 ≤ k := by
        rcases eq_or_ne k 0 with rfl | _
        · simp at hk; omega
        · omega
      have hdiv_eq : (q - 1) / d = k := by rw [hk, 𝓨 k hd]
      exact ⟨hdiv_eq ▸ hk1, 𝔲 (by omega)⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      change (q₁ - 1) / d = (q₂ - 1) / d at heq
      simp only [𝒲, 𝒜, 𝒡] at hq₁ hq₂
      have hsub : q₁ - 1 = q₂ - 1 := by
        rw [← 𝒥 hq₁.2, ← 𝒥 hq₂.2, heq]
      omega
  simpa using hcard

private lemma higher_prime_power_tail_bound (T Y : ℕ) (hY : 1 ≤ Y)
    [DecidablePred (fun q => ∃ r, r.Prime ∧ r ≤ Y ∧ Y < r ^ ((q - 1).factorization r))] :
    (((𝒞 (2 : ℕ) T).filter
      (fun q => ∃ r, r.Prime ∧ r ≤ Y ∧ Y < r ^ ((q - 1).factorization r))).card : ℝ) ≤
      (T : ℝ) / (𝒤 Y : ℝ) + ((𝒤 Y * (T / Y) : ℕ) : ℝ) := by
  set BadPP := (𝒞 (2 : ℕ) T).filter
    (fun q => ∃ r, r.Prime ∧ r ≤ Y ∧ Y < r ^ ((q - 1).factorization r))
  set Uhi := (𝓋 (𝒤 Y) (𝒤 T)).biUnion
    (fun r => (𝒞 (2 : ℕ) T).filter (fun q => r ^ 2 ∣ (q - 1)))
  set Ulo := (𝒞 (2 : ℕ) (𝒤 Y)).biUnion
    (fun r => (𝒞 (2 : ℕ) T).filter (fun q => r ^ (Nat.log r Y + 1) ∣ (q - 1)))
  have hsub : BadPP ⊆ Uhi ∪ Ulo := by
    intro q hq
    simp only [BadPP, 𝒜, 𝒡] at hq
    obtain ⟨⟨hq2, hqT⟩, r, hrp, hrY, hpow_gt⟩ := hq
    rw [𝓺]
    by_cases hrs : 𝒤 Y < r
    · left
      rw [𝓠]
      have hfac2 : 2 ≤ (q - 1).factorization r := by
        by_contra hlt
        have : r ^ ((q - 1).factorization r) ≤ r ^ 1 := 𝒰 hrp.pos (by omega)
        rw [pow_one] at this; omega
      have hr2_dvd : r ^ 2 ∣ (q - 1) :=
        (pow_dvd_pow r hfac2).trans (𝔋 (q - 1) r)
      have hr2_le : r ^ 2 ≤ T := (𝒸 (by omega) hr2_dvd).trans (by omega)
      refine ⟨r, 𝓦.mpr ⟨hrs, Nat.le_sqrt'.mpr hr2_le⟩,
        𝒜.mpr ⟨𝒡.mpr ⟨hq2, hqT⟩, hr2_dvd⟩⟩
    · right
      rw [𝓠]
      have hlog_lt : Nat.log r Y < (q - 1).factorization r :=
        Nat.log_lt_of_lt_pow (by omega) hpow_gt
      have hpow_dvd : r ^ (Nat.log r Y + 1) ∣ (q - 1) :=
        (pow_dvd_pow r hlog_lt).trans (𝔋 (q - 1) r)
      refine ⟨r, 𝒡.mpr ⟨hrp.two_le, by omega⟩,
        𝒜.mpr ⟨𝒡.mpr ⟨hq2, hqT⟩, hpow_dvd⟩⟩
  have hcard_union : BadPP.card ≤ Uhi.card + Ulo.card :=
    (𝓈 hsub).trans (𝓎 Uhi Ulo)
  have hhi_card : (Uhi.card : ℝ) ≤ (T : ℝ) / (𝒤 Y : ℝ) := by
    have h1 : Uhi.card ≤ ∑ r ∈ 𝓋 (𝒤 Y) (𝒤 T), (T / r ^ 2) := by
      refine 𝔁.trans (𝒴 fun r hr => ?_)
      have hr1 : 1 ≤ r := by have := (𝓦.mp hr).1; omega
      exact card_Icc_dvd_sub_one_le T (r ^ 2) (𝕄 2 r hr1)
    have h1R : (Uhi.card : ℝ) ≤
        ∑ r ∈ 𝓋 (𝒤 Y) (𝒤 T), ((T / r ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
    have h2R : ∑ r ∈ 𝓋 (𝒤 Y) (𝒤 T), ((T / r ^ 2 : ℕ) : ℝ) ≤
        ∑ r ∈ 𝓋 (𝒤 Y) (𝒤 T), (T : ℝ) * ((1 : ℝ) / ((r : ℝ) ^ 2)) := by
      apply 𝒴
      intro r hr
      have hr_pos : (0 : ℝ) < (r : ℝ) ^ 2 := by
        have : 0 < r := by have := (𝓦.mp hr).1; omega
        positivity
      rw [← mul_div_assoc, mul_one, le_div_iff₀ hr_pos]
      exact_mod_cast 𝓱 T (r ^ 2)
    have hsum := sum_inv_sq_Ioc_le (𝒤 Y) (𝒤 T) (𝔕.mpr hY)
    calc
      (Uhi.card : ℝ) ≤ ∑ r ∈ 𝓋 (𝒤 Y) (𝒤 T),
          (T : ℝ) * ((1 : ℝ) / ((r : ℝ) ^ 2)) := h1R.trans h2R
      _ = (T : ℝ) * ∑ r ∈ 𝓋 (𝒤 Y) (𝒤 T), (1 : ℝ) / ((r : ℝ) ^ 2) := by
        rw [← 𝒽]
      _ ≤ (T : ℝ) * (1 / (𝒤 Y : ℝ)) := mul_le_mul_of_nonneg_left hsum (𝓏 T)
      _ = (T : ℝ) / (𝒤 Y : ℝ) := by rw [← mul_div_assoc, mul_one]
  have hlo_card : Ulo.card ≤ 𝒤 Y * (T / Y) := by
    calc
      Ulo.card ≤ ∑ r ∈ 𝒞 (2 : ℕ) (𝒤 Y),
          ((𝒞 (2 : ℕ) T).filter (fun q => r ^ (Nat.log r Y + 1) ∣ (q - 1))).card := 𝔁
      _ ≤ ∑ _r ∈ 𝒞 (2 : ℕ) (𝒤 Y), (T / Y) := by
        apply 𝒴
        intro r hr
        have hr2 : 2 ≤ r := (𝒡.mp hr).1
        have hgt : Y < r ^ (Nat.log r Y + 1) := Nat.lt_pow_succ_log_self (by omega) Y
        have hdiv_le : T / r ^ (Nat.log r Y + 1) ≤ T / Y := by
          rw [𝓃 hY]
          calc
            T / r ^ (Nat.log r Y + 1) * Y ≤ T / r ^ (Nat.log r Y + 1) * r ^ (Nat.log r Y + 1) := 𝓉 _ (le_of_lt hgt)
            _ ≤ T := 𝓱 T _
        exact (card_Icc_dvd_sub_one_le T _ (by omega)).trans hdiv_le
      _ = (𝒞 (2 : ℕ) (𝒤 Y)).card * (T / Y) := by simp
      _ ≤ 𝒤 Y * (T / Y) := 𝒭 _ (by simp only [𝕌]; omega)
  have hloR : (Ulo.card : ℝ) ≤ ((𝒤 Y * (T / Y) : ℕ) : ℝ) := by exact_mod_cast hlo_card
  have hcast : (BadPP.card : ℝ) ≤ (Uhi.card : ℝ) + (Ulo.card : ℝ) := by exact_mod_cast hcard_union
  linarith

-- ============================================================================
-- Section 4: 2D Selberg Upper Sieve (100% Finite Finset Algebra)
-- ============================================================================

private def sieveD (m z : ℕ) : Finset ℕ :=
  (𝒞 (1 : ℕ) z).filter (fun d => Squarefree d ∧ 𝒧 d (2 * m))

private def sieveOmega (d : ℕ) : ℕ := 2 ^ d.primeFactors.card

private noncomputable def sieveF (d : ℕ) : ℝ := (d : ℝ) / (sieveOmega d : ℝ)

private noncomputable def sieveG (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, (((p : ℝ) - 2) / 2)

private noncomputable def sieveMu (d : ℕ) : ℝ := (-1 : ℝ) ^ d.primeFactors.card

private noncomputable def sieveBigG (m z : ℕ) : ℝ :=
  ∑ d ∈ sieveD m z, (sieveG d)⁻¹

private noncomputable def sieveLam (m z d : ℕ) : ℝ :=
  sieveMu d * sieveF d / sieveBigG m z *
    ∑ e ∈ (sieveD m z).filter (fun e => d ∣ e), (sieveG e)⁻¹

private lemma one_mem_sieveD (m z : ℕ) (hz : 1 ≤ z) : 1 ∈ sieveD m z := by
  simp [sieveD, hz, squarefree_one]

private lemma dvd_mem_sieveD {m z d e : ℕ} (he : e ∈ sieveD m z) (hde : d ∣ e) :
    d ∈ sieveD m z := by
  simp only [sieveD, 𝒜, 𝒡] at he ⊢
  have he_pos : 0 < e := by omega
  exact ⟨⟨𝓂 hde he_pos, (𝒸 he_pos hde).trans he.1.2⟩,
    he.2.1.squarefree_of_dvd hde, he.2.2.coprime_dvd_left hde⟩

private lemma odd_prime_ge_three {p m : ℕ} (hp : p.Prime) (hcop : 𝒧 p (2 * m)) :
    3 ≤ p := by
  have h2 : 2 ≤ p := hp.two_le
  by_contra hlt
  have hp2 : p = 2 := by omega
  subst hp2
  have h2dvd : 2 ∣ Nat.gcd 2 (2 * m) := 𝔱 dvd_rfl (dvd_mul_right 2 m)
  rw [hcop.gcd_eq_one] at h2dvd
  omega

private lemma sieveG_pos {d m : ℕ} (hcop : 𝒧 d (2 * m)) : 0 < sieveG d := by
  unfold sieveG
  apply 𝔄
  intro p hp
  rcases eq_or_ne d 0 with rfl | hd0
  · simp at hp
  · have hpp := (𝒝 hd0).mp hp
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast odd_prime_ge_three hpp.1 (hcop.coprime_dvd_left hpp.2)
    linarith

private lemma sieveG_one : sieveG 1 = 1 := by simp [sieveG, primeFactors_one_eq]

private lemma sieveF_one : sieveF 1 = 1 := by simp [sieveF, sieveOmega, primeFactors_one_eq]

private lemma sieveBigG_pos {m z : ℕ} (hz : 1 ≤ z) : 0 < sieveBigG m z := by
  have h1 : (1 : ℝ) ≤ sieveBigG m z := by
    calc
      (1 : ℝ) = ∑ d ∈ ({1} : Finset ℕ), (sieveG d)⁻¹ := by simp [sieveG_one]
      _ ≤ ∑ d ∈ sieveD m z, (sieveG d)⁻¹ := by
        apply 𝒨
          (𝕞.mpr (one_mem_sieveD m z hz))
        intro d hd _
        exact inv_nonneg.mpr (sieveG_pos (𝒜.mp hd).2.2).le
  linarith

private lemma sieveF_pos {d : ℕ} (hd : d ≠ 0) : 0 < sieveF d := by
  unfold sieveF sieveOmega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast 𝒩 hd
  positivity

private lemma sieveF_eq_prod {d : ℕ} (hd : Squarefree d) :
    sieveF d = ∏ p ∈ d.primeFactors, ((p : ℝ) / 2) := by
  unfold sieveF sieveOmega
  rw [𝓐, 𝓵]
  have hprod : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by
    rw [← 𝓖, 𝒱 hd]
  rw [hprod]
  push_cast
  rfl

private lemma sieveF_lcm_mul_gcd {d₁ d₂ : ℕ} (h₁ : Squarefree d₁) (h₂ : Squarefree d₂) :
    sieveF (Nat.lcm d₁ d₂) * sieveF (Nat.gcd d₁ d₂) = sieveF d₁ * sieveF d₂ := by
  have hgcd_sf : Squarefree (Nat.gcd d₁ d₂) := h₁.squarefree_of_dvd (𝔛 d₁ d₂)
  rw [sieveF_eq_prod (squarefree_lcm h₁ h₂), sieveF_eq_prod hgcd_sf,
    sieveF_eq_prod h₁, sieveF_eq_prod h₂,
    primeFactors_lcm_eq h₁.ne_zero h₂.ne_zero, Nat.primeFactors_gcd h₁.ne_zero h₂.ne_zero, 𝕠]

private lemma sieveG_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : 𝒧 a b) : sieveG (a * b) = sieveG a * sieveG b := by
  unfold sieveG
  rw [𝒿 ha hb, 𝕡 (disjoint_primeFactors_of_coprime ha hb hcop)]

private lemma powerset_bij_divisors {d : ℕ} (hd : Squarefree d) (F : ℕ → ℝ) :
    ∑ t ∈ d.primeFactors.powerset, F (∏ p ∈ t, p) = ∑ a ∈ d.divisors, F a := by
  refine 𝓰 (fun t _ => ∏ p ∈ t, p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    rw [𝒪] at ht
    rw [𝒬]
    refine ⟨?_, hd.ne_zero⟩
    calc
      ∏ p ∈ t, p ∣ ∏ p ∈ d.primeFactors, p := 𝓫 _ _ _ ht
      _ = d := 𝒱 hd
  · intro t₁ ht₁ t₂ ht₂ heq
    rw [𝒪] at ht₁ ht₂
    have hp₁ : ∀ p ∈ t₁, p.Prime := fun p hp =>
      ((𝒝 hd.ne_zero).mp (ht₁ hp)).1
    have hp₂ : ∀ p ∈ t₂, p.Prime := fun p hp =>
      ((𝒝 hd.ne_zero).mp (ht₂ hp)).1
    rw [← primeFactors_prod_primes hp₁, ← primeFactors_prod_primes hp₂, heq]
  · intro a ha
    rw [𝒬] at ha
    exact ⟨a.primeFactors, 𝒪.mpr (𝔭 ha.1 ha.2), 𝒱 (hd.squarefree_of_dvd ha.1)⟩

private lemma sieveF_eq_sum_sieveG {d : ℕ} (hd : Squarefree d) :
    sieveF d = ∑ a ∈ d.divisors, sieveG a := by
  rw [sieveF_eq_prod hd]
  have h1 : ∏ p ∈ d.primeFactors, ((p : ℝ) / 2) =
      ∏ p ∈ d.primeFactors, (1 + ((p : ℝ) - 2) / 2) := 𝓔 rfl fun _ _ => by ring
  rw [h1, 𝓚, ← powerset_bij_divisors hd sieveG]
  apply 𝒣 rfl
  intro t ht
  rw [𝒪] at ht
  have hpt : ∀ p ∈ t, p.Prime := fun p hp =>
    ((𝒝 hd.ne_zero).mp (ht hp)).1
  unfold sieveG
  rw [primeFactors_prod_primes hpt]

private lemma sum_sieveMu_divisors {k : ℕ} (hk : Squarefree k) :
    ∑ t ∈ k.divisors, sieveMu t = if k = 1 then 1 else 0 := by
  rw [← powerset_bij_divisors hk sieveMu]
  have h1 : ∑ s ∈ k.primeFactors.powerset, sieveMu (∏ p ∈ s, p) =
      ∑ s ∈ k.primeFactors.powerset, ∏ _p ∈ s, (-1 : ℝ) := by
    apply 𝒣 rfl
    intro s hs
    rw [𝒪] at hs
    have hps : ∀ p ∈ s, p.Prime := fun p hp =>
      ((𝒝 hk.ne_zero).mp (hs hp)).1
    unfold sieveMu
    rw [primeFactors_prod_primes hps, 𝓵]
  rw [h1, ← 𝓚]
  have h0 : ∏ _p ∈ k.primeFactors, (1 + (-1 : ℝ)) = ∏ _p ∈ k.primeFactors, (0 : ℝ) := 𝓔 rfl fun _ _ => by ring
  rw [h0]
  by_cases hk1 : k = 1
  · subst hk1; simp [primeFactors_one_eq]
  · rw [if_neg hk1]
    obtain ⟨p, hp, hpk⟩ := 𝓡 hk1
    exact 𝕣 ((𝒝 hk.ne_zero).mpr ⟨hp, hpk⟩) rfl

private lemma sieveLam_one {m z : ℕ} (hz : 1 ≤ z) : sieveLam m z 1 = 1 := by
  unfold sieveLam sieveMu
  rw [primeFactors_one_eq, 𝕲, pow_zero, sieveF_one, one_mul]
  have hfilt : (sieveD m z).filter (fun e => 1 ∣ e) = sieveD m z := by ext e; simp
  rw [hfilt]
  change 1 / sieveBigG m z * sieveBigG m z = 1
  exact div_mul_cancel₀ 1 (sieveBigG_pos hz).ne'

private lemma sieveF_div_sieveG {d m : ℕ} (hd : Squarefree d) (hcop : 𝒧 d (2 * m)) :
    sieveF d / sieveG d = ∑ b ∈ d.divisors, (sieveG b)⁻¹ := by
  rw [sieveF_eq_sum_sieveG hd, 𝔜]
  refine 𝓰 (fun a _ => d / a) ?_ ?_ ?_ ?_
  · intro a ha
    rw [𝒬] at ha ⊢
    exact ⟨𝒺 ha.1, ha.2⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    rw [𝒬] at ha₁ ha₂
    have hd_pos : 0 < d := 𝒩 ha₁.2
    have hda_pos : 0 < d / a₁ := 𝕏 (𝒸 hd_pos ha₁.1)
      (𝓂 ha₁.1 hd_pos)
    have hmul : a₁ * (d / a₁) = a₂ * (d / a₁) := by
      rw [𝒥 ha₁.1, heq, 𝒥 ha₂.1]
    exact Nat.eq_of_mul_eq_mul_right hda_pos hmul
  · intro b hb
    rw [𝒬] at hb
    have hdb_pos : 0 < d / b := 𝕏 (𝒸 (𝒩 hb.2) hb.1)
      (𝓂 hb.1 (𝒩 hb.2))
    refine ⟨d / b, 𝒬.mpr ⟨𝒺 hb.1, hb.2⟩, ?_⟩
    have hmul : b * (d / b) = d := 𝒥 hb.1
    calc
      d / (d / b) = (b * (d / b)) / (d / b) := by rw [hmul]
      _ = b := 𝔶 b hdb_pos
  · intro a ha
    rw [𝒬] at ha
    have hmul : a * (d / a) = d := 𝒥 ha.1
    have hcop_ab : 𝒧 a (d / a) := 𝒷 (hmul.symm ▸ hd)
    have ha0 : a ≠ 0 := ne_zero_of_dvd_ne_zero ha.2 ha.1
    have hb0 : d / a ≠ 0 := ne_zero_of_dvd_ne_zero ha.2 (𝒺 ha.1)
    have hG_mul : sieveG d = sieveG a * sieveG (d / a) := by
      conv_lhs => rw [← hmul]
      exact sieveG_mul_of_coprime ha0 hb0 hcop_ab
    have hGa_ne : sieveG a ≠ 0 := (sieveG_pos (hcop.coprime_dvd_left ha.1)).ne'
    have hGb_ne : sieveG (d / a) ≠ 0 := (sieveG_pos (hcop.coprime_dvd_left (𝒺 ha.1))).ne'
    rw [hG_mul, div_eq_iff (mul_ne_zero hGa_ne hGb_ne)]
    calc
      sieveG a = sieveG a * ((sieveG (d / a))⁻¹ * sieveG (d / a)) := by
        rw [inv_mul_cancel₀ hGb_ne, mul_one]
      _ = (sieveG (d / a))⁻¹ * (sieveG a * sieveG (d / a)) := by ring

private lemma abs_sieveLam_le_one {m z d : ℕ} (hz : 1 ≤ z) (hd : d ∈ sieveD m z) :
    |sieveLam m z d| ≤ 1 := by
  have hd_mem := 𝒜.mp hd
  have hd_sf : Squarefree d := hd_mem.2.1
  have hd_cop : 𝒧 d (2 * m) := hd_mem.2.2
  have hBigG_pos : 0 < sieveBigG m z := sieveBigG_pos hz
  have hmu_abs : |sieveMu d| = 1 := by
    unfold sieveMu; rw [abs_pow, abs_neg, abs_one, one_pow]
  have hsum_nonneg : 0 ≤ ∑ e ∈ (sieveD m z).filter (fun e => d ∣ e), (sieveG e)⁻¹ := 𝓍 fun e he =>
      inv_nonneg.mpr (sieveG_pos (𝒜.mp (𝒜.mp he).1).2.2).le
  have habs : |sieveLam m z d| =
      (sieveF d / sieveG d *
        ∑ e ∈ (sieveD m z).filter (fun e => d ∣ e), (sieveG (e / d))⁻¹) / sieveBigG m z := by
    unfold sieveLam
    rw [abs_mul, abs_div, abs_mul, hmu_abs, one_mul,
      abs_of_pos (sieveF_pos hd_sf.ne_zero), abs_of_pos hBigG_pos, abs_of_nonneg hsum_nonneg]
    have hfac : ∑ e ∈ (sieveD m z).filter (fun e => d ∣ e), (sieveG e)⁻¹ =
        (sieveG d)⁻¹ * ∑ e ∈ (sieveD m z).filter (fun e => d ∣ e), (sieveG (e / d))⁻¹ := by
      rw [𝒽]
      apply 𝒣 rfl
      intro e he
      have heD := (𝒜.mp he).1
      have hde := (𝒜.mp he).2
      have he_sf : Squarefree e := (𝒜.mp heD).2.1
      have hmul : d * (e / d) = e := 𝒥 hde
      have hcop_dk : 𝒧 d (e / d) := 𝒷 (hmul.symm ▸ he_sf)
      have hk0 : e / d ≠ 0 := ne_zero_of_dvd_ne_zero he_sf.ne_zero (𝒺 hde)
      conv_lhs => rw [← hmul]
      rw [sieveG_mul_of_coprime hd_sf.ne_zero hk0 hcop_dk, mul_inv]
    rw [hfac]; ring
  rw [habs, div_le_one hBigG_pos, sieveF_div_sieveG hd_sf hd_cop, 𝓌]
  set E := (sieveD m z).filter (fun e => d ∣ e)
  rw [← 𝓮]
  have hmaps : ∀ p ∈ d.divisors ×ˢ E, p.1 * (p.2 / d) ∈ sieveD m z := by
    intro p hp
    rw [𝒳] at hp
    have hb_dvd : p.1 ∣ d := (𝒬.mp hp.1).1
    have heD : p.2 ∈ sieveD m z := (𝒜.mp hp.2).1
    have hde : d ∣ p.2 := (𝒜.mp hp.2).2
    have hdvd_e : p.1 * (p.2 / d) ∣ p.2 := by
      conv_rhs => rw [← 𝒥 hde]
      exact mul_dvd_mul_right hb_dvd (p.2 / d)
    exact dvd_mem_sieveD heD hdvd_e
  have hinj : 𝔑 (fun p : ℕ × ℕ => p.1 * (p.2 / d)) ↑(d.divisors ×ˢ E) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [𝒲, 𝒳] at hp₁ hp₂
    have hb₁ : p₁.1 ∣ d := (𝒬.mp hp₁.1).1
    have hb₂ : p₂.1 ∣ d := (𝒬.mp hp₂.1).1
    have he₁_sf : Squarefree p₁.2 := (𝒜.mp (𝒜.mp hp₁.2).1).2.1
    have he₂_sf : Squarefree p₂.2 := (𝒜.mp (𝒜.mp hp₂.2).1).2.1
    have hde₁ : d ∣ p₁.2 := (𝒜.mp hp₁.2).2
    have hde₂ : d ∣ p₂.2 := (𝒜.mp hp₂.2).2
    have hcop₁ : 𝒧 d (p₁.2 / d) := 𝒷 ((𝒥 hde₁).symm ▸ he₁_sf)
    have hcop₂ : 𝒧 d (p₂.2 / d) := 𝒷 ((𝒥 hde₂).symm ▸ he₂_sf)
    have hgcd₁ : Nat.gcd (p₁.1 * (p₁.2 / d)) d = p₁.1 := by
      rw [mul_comm, 𝔝 hcop₁.symm hb₁]
    have hgcd₂ : Nat.gcd (p₂.1 * (p₂.2 / d)) d = p₂.1 := by
      rw [mul_comm, 𝔝 hcop₂.symm hb₂]
    change p₁.1 * (p₁.2 / d) = p₂.1 * (p₂.2 / d) at heq
    have hfst : p₁.1 = p₂.1 := by rw [← hgcd₁, ← hgcd₂, heq]
    have hb₁_pos : 0 < p₁.1 := 𝓂 hb₁ (𝒩 hd_sf.ne_zero)
    have hk_eq : p₁.2 / d = p₂.2 / d := by
      rw [hfst] at heq; exact Nat.eq_of_mul_eq_mul_left (hfst ▸ hb₁_pos) heq
    exact Prod.ext hfst (by rw [← 𝒥 hde₁, ← 𝒥 hde₂, hk_eq])
  have hval : ∑ p ∈ d.divisors ×ˢ E, (sieveG p.1)⁻¹ * (sieveG (p.2 / d))⁻¹ =
      ∑ p ∈ d.divisors ×ˢ E, (sieveG (p.1 * (p.2 / d)))⁻¹ := by
    apply 𝒣 rfl
    intro p hp
    rw [𝒳] at hp
    have hb_dvd : p.1 ∣ d := (𝒬.mp hp.1).1
    have heD : p.2 ∈ sieveD m z := (𝒜.mp hp.2).1
    have hde : d ∣ p.2 := (𝒜.mp hp.2).2
    have he_sf : Squarefree p.2 := (𝒜.mp heD).2.1
    have hcop_bk : 𝒧 p.1 (p.2 / d) :=
      (𝒷 ((𝒥 hde).symm ▸ he_sf)).coprime_dvd_left hb_dvd
    have hb0 : p.1 ≠ 0 := ne_zero_of_dvd_ne_zero hd_sf.ne_zero hb_dvd
    have hk0 : p.2 / d ≠ 0 := ne_zero_of_dvd_ne_zero he_sf.ne_zero (𝒺 hde)
    rw [sieveG_mul_of_coprime hb0 hk0 hcop_bk, mul_inv]
  rw [hval, ← 𝓪 (f := fun n => (sieveG n)⁻¹) hinj]
  apply 𝒨
  · intro n hn
    obtain ⟨p, hp, rfl⟩ := 𝓊.mp hn
    exact hmaps p hp
  · intro n hn _
    exact inv_nonneg.mpr (sieveG_pos (𝒜.mp hn).2.2).le

private lemma selberg_y_eval {m z a : ℕ} (hz : 1 ≤ z) (ha : a ∈ sieveD m z) :
    ∑ d ∈ (sieveD m z).filter (fun d => a ∣ d), sieveLam m z d / sieveF d =
      sieveMu a * (sieveG a)⁻¹ / sieveBigG m z := by
  have hBigG_ne : sieveBigG m z ≠ 0 := (sieveBigG_pos hz).ne'
  have h1 : ∑ d ∈ (sieveD m z).filter (fun d => a ∣ d), sieveLam m z d / sieveF d =
      (sieveBigG m z)⁻¹ *
        ∑ d ∈ (sieveD m z).filter (fun d => a ∣ d),
          ∑ e ∈ (sieveD m z).filter (fun e => d ∣ e), sieveMu d * (sieveG e)⁻¹ := by
    rw [𝒽]
    apply 𝒣 rfl
    intro d hd
    have hd_sf : Squarefree d := (𝒜.mp (𝒜.mp hd).1).2.1
    have hFd_ne : sieveF d ≠ 0 := (sieveF_pos hd_sf.ne_zero).ne'
    unfold sieveLam
    rw [𝒽, 𝔜, 𝒽]
    apply 𝒣 rfl
    intro e _
    rw [div_eq_iff hFd_ne, div_eq_mul_inv]
    ring
  rw [h1]
  have hswap :
      (∑ d ∈ (sieveD m z).filter (fun d => a ∣ d),
        ∑ e ∈ (sieveD m z).filter (fun e => d ∣ e), sieveMu d * (sieveG e)⁻¹) =
      ∑ e ∈ (sieveD m z).filter (fun e => a ∣ e),
        ∑ d ∈ (sieveD m z).filter (fun d => a ∣ d ∧ d ∣ e), sieveMu d * (sieveG e)⁻¹ := by
    apply 𝓹
    intro d e; simp only [𝒜]
    exact ⟨fun ⟨⟨hdD, had⟩, heD, hde⟩ => ⟨⟨hdD, had, hde⟩, heD, had.trans hde⟩,
      fun ⟨⟨hdD, had, hde⟩, heD, _⟩ => ⟨⟨hdD, had⟩, heD, hde⟩⟩
  rw [hswap]
  have hinner : ∀ e ∈ (sieveD m z).filter (fun e => a ∣ e),
      ∑ d ∈ (sieveD m z).filter (fun d => a ∣ d ∧ d ∣ e), sieveMu d * (sieveG e)⁻¹ =
        if a = e then sieveMu e * (sieveG e)⁻¹ else 0 := by
    intro e he
    have heD : e ∈ sieveD m z := (𝒜.mp he).1
    have hae : a ∣ e := (𝒜.mp he).2
    have he_sf : Squarefree e := (𝒜.mp heD).2.1
    have ha_sf : Squarefree a := (𝒜.mp ha).2.1
    rw [← 𝔌]
    set k := e / a
    have hmul : a * k = e := 𝒥 hae
    have hk_sf : Squarefree k := he_sf.squarefree_of_dvd (𝒺 hae)
    have hsum_mu : ∑ d ∈ (sieveD m z).filter (fun d => a ∣ d ∧ d ∣ e), sieveMu d =
        sieveMu a * ∑ t ∈ k.divisors, sieveMu t := by
      rw [𝒽]
      refine 𝓰 (fun d _ => d / a) ?_ ?_ ?_ ?_
      · intro d hd
        simp only [𝒜] at hd
        rw [𝒬]
        refine ⟨?_, hk_sf.ne_zero⟩
        have hd_dvd : a * (d / a) ∣ a * k := by rw [𝒥 hd.2.1, hmul]; exact hd.2.2
        exact (mul_dvd_mul_iff_left ha_sf.ne_zero).mp hd_dvd
      · intro d₁ hd₁ d₂ hd₂ heq
        simp only [𝒜] at hd₁ hd₂
        rw [← 𝒥 hd₁.2.1, ← 𝒥 hd₂.2.1, heq]
      · intro t ht
        rw [𝒬] at ht
        have hat_dvd : a * t ∣ e := by rw [← hmul]; exact mul_dvd_mul_left a ht.1
        exact ⟨a * t, 𝒜.mpr ⟨dvd_mem_sieveD heD hat_dvd, dvd_mul_right a t, hat_dvd⟩, 𝓨 t (𝒩 ha_sf.ne_zero)⟩
      · intro d hd
        simp only [𝒜] at hd
        have hda : a * (d / a) = d := 𝒥 hd.2.1
        have hd_sf : Squarefree d := (𝒜.mp hd.1).2.1
        have hcop_at : 𝒧 a (d / a) := 𝒷 (hda.symm ▸ hd_sf)
        have ht0 : d / a ≠ 0 := ne_zero_of_dvd_ne_zero hd_sf.ne_zero (𝒺 hd.2.1)
        unfold sieveMu
        conv_lhs => rw [← hda]
        rw [𝒿 ha_sf.ne_zero ht0, 𝓬 (disjoint_primeFactors_of_coprime ha_sf.ne_zero ht0 hcop_at),
          pow_add]
    rw [hsum_mu, sum_sieveMu_divisors hk_sf]
    by_cases hae_eq : a = e
    · subst hae_eq
      have hk1 : a / a = 1 := Nat.div_self (𝒩 ha_sf.ne_zero)
      simp [k, hk1]
    · have hk1 : k ≠ 1 := fun h => hae_eq (by rw [← hmul, h, mul_one])
      simp [hae_eq, hk1]
  rw [𝒣 rfl hinner, 𝕙]
  rw [if_pos (𝒜.mpr ⟨ha, dvd_rfl⟩), div_eq_mul_inv]
  ring

private lemma selberg_quadratic_form {m z : ℕ} (hz : 1 ≤ z) :
    ∑ d₁ ∈ sieveD m z, ∑ d₂ ∈ sieveD m z,
      sieveLam m z d₁ * sieveLam m z d₂ / sieveF (Nat.lcm d₁ d₂) = (sieveBigG m z)⁻¹ := by
  have h1 :
      ∑ d₁ ∈ sieveD m z, ∑ d₂ ∈ sieveD m z,
        sieveLam m z d₁ * sieveLam m z d₂ / sieveF (Nat.lcm d₁ d₂) =
      ∑ d₁ ∈ sieveD m z, ∑ d₂ ∈ sieveD m z,
        ∑ a ∈ (sieveD m z).filter (fun a => a ∣ d₁ ∧ a ∣ d₂),
          sieveG a * ((sieveLam m z d₁ / sieveF d₁) * (sieveLam m z d₂ / sieveF d₂)) := by
    apply 𝒣 rfl
    intro d₁ hd₁
    apply 𝒣 rfl
    intro d₂ hd₂
    have h₁ : Squarefree d₁ := (𝒜.mp hd₁).2.1
    have h₂ : Squarefree d₂ := (𝒜.mp hd₂).2.1
    have hgcd_sf : Squarefree (Nat.gcd d₁ d₂) := h₁.squarefree_of_dvd (𝔛 d₁ d₂)
    have hdiv_eq : (Nat.gcd d₁ d₂).divisors =
        (sieveD m z).filter (fun a => a ∣ d₁ ∧ a ∣ d₂) := by
      ext a; simp only [𝒬, 𝒜, Nat.dvd_gcd_iff]
      exact ⟨fun ⟨⟨ha1, ha2⟩, _⟩ => ⟨dvd_mem_sieveD hd₁ ha1, ha1, ha2⟩,
        fun ⟨_, ha1, ha2⟩ => ⟨⟨ha1, ha2⟩, hgcd_sf.ne_zero⟩⟩
    rw [← 𝔌, ← hdiv_eq, ← sieveF_eq_sum_sieveG hgcd_sf]
    have hFlcm_ne : sieveF (Nat.lcm d₁ d₂) ≠ 0 :=
      (sieveF_pos (𝔞 h₁.ne_zero h₂.ne_zero)).ne'
    have hF1_ne : sieveF d₁ ≠ 0 := (sieveF_pos h₁.ne_zero).ne'
    have hF2_ne : sieveF d₂ ≠ 0 := (sieveF_pos h₂.ne_zero).ne'
    have hinv : sieveF (Nat.gcd d₁ d₂) / (sieveF d₁ * sieveF d₂) =
        (sieveF (Nat.lcm d₁ d₂))⁻¹ := by
      rw [div_eq_iff (mul_ne_zero hF1_ne hF2_ne), ← sieveF_lcm_mul_gcd h₁ h₂,
        inv_mul_cancel_left₀ hFlcm_ne]
    calc
      sieveLam m z d₁ * sieveLam m z d₂ / sieveF (Nat.lcm d₁ d₂)
          = (sieveLam m z d₁ * sieveLam m z d₂) *
              (sieveF (Nat.gcd d₁ d₂) / (sieveF d₁ * sieveF d₂)) := by
            rw [div_eq_mul_inv, ← hinv]
      _ = sieveF (Nat.gcd d₁ d₂) *
            ((sieveLam m z d₁ / sieveF d₁) * (sieveLam m z d₂ / sieveF d₂)) := by
            rw [div_mul_div_comm]; ring
  rw [h1]
  have hstep1 :
      (∑ d₁ ∈ sieveD m z, ∑ d₂ ∈ sieveD m z,
        ∑ a ∈ (sieveD m z).filter (fun a => a ∣ d₁ ∧ a ∣ d₂),
          sieveG a * ((sieveLam m z d₁ / sieveF d₁) * (sieveLam m z d₂ / sieveF d₂))) =
      ∑ d₁ ∈ sieveD m z, ∑ a ∈ (sieveD m z).filter (fun a => a ∣ d₁),
        ∑ d₂ ∈ (sieveD m z).filter (fun d₂ => a ∣ d₂),
          sieveG a * ((sieveLam m z d₁ / sieveF d₁) * (sieveLam m z d₂ / sieveF d₂)) := by
    apply 𝒣 rfl
    intro d₁ _
    apply 𝓹
    intro d₂ a; simp only [𝒜]; tauto
  have hstep2 :
      (∑ d₁ ∈ sieveD m z, ∑ a ∈ (sieveD m z).filter (fun a => a ∣ d₁),
        ∑ d₂ ∈ (sieveD m z).filter (fun d₂ => a ∣ d₂),
          sieveG a * ((sieveLam m z d₁ / sieveF d₁) * (sieveLam m z d₂ / sieveF d₂))) =
      ∑ a ∈ sieveD m z, ∑ d₁ ∈ (sieveD m z).filter (fun d₁ => a ∣ d₁),
        ∑ d₂ ∈ (sieveD m z).filter (fun d₂ => a ∣ d₂),
          sieveG a * ((sieveLam m z d₁ / sieveF d₁) * (sieveLam m z d₂ / sieveF d₂)) := by
    apply 𝓹
    intro d₁ a; simp only [𝒜]; tauto
  rw [hstep1, hstep2]
  have h3 :
      ∑ a ∈ sieveD m z,
        ∑ d₁ ∈ (sieveD m z).filter (fun d₁ => a ∣ d₁),
          ∑ d₂ ∈ (sieveD m z).filter (fun d₂ => a ∣ d₂),
            sieveG a * ((sieveLam m z d₁ / sieveF d₁) * (sieveLam m z d₂ / sieveF d₂)) =
      ∑ a ∈ sieveD m z, (sieveG a)⁻¹ * ((sieveBigG m z)⁻¹) ^ 2 := by
    apply 𝒣 rfl
    intro a ha
    have hfac :
        (∑ d₁ ∈ (sieveD m z).filter (fun d₁ => a ∣ d₁),
          ∑ d₂ ∈ (sieveD m z).filter (fun d₂ => a ∣ d₂),
            sieveG a * ((sieveLam m z d₁ / sieveF d₁) * (sieveLam m z d₂ / sieveF d₂))) =
        sieveG a * (∑ d ∈ (sieveD m z).filter (fun d => a ∣ d), sieveLam m z d / sieveF d) ^ 2 := by
      rw [sq, 𝓌, 𝒽]
      exact 𝒣 rfl fun _ _ => (𝒽 _ _ _).symm
    rw [hfac, selberg_y_eval hz ha]
    have hmu2 : (sieveMu a) ^ 2 = 1 := by
      unfold sieveMu; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hGa_ne : sieveG a ≠ 0 := (sieveG_pos (𝒜.mp ha).2.2).ne'
    have hcalc : sieveG a * (sieveMu a * (sieveG a)⁻¹ / sieveBigG m z) ^ 2 =
        (sieveMu a) ^ 2 * (sieveG a * (sieveG a)⁻¹) * (sieveG a)⁻¹ * ((sieveBigG m z)⁻¹) ^ 2 := by
      ring
    rw [hcalc, hmu2, mul_inv_cancel₀ hGa_ne]; ring
  rw [h3, ← 𝔌]
  change sieveBigG m z * ((sieveBigG m z)⁻¹) ^ 2 = (sieveBigG m z)⁻¹
  rw [sq, ← mul_assoc, mul_inv_cancel₀ (sieveBigG_pos hz).ne', one_mul]

-- ---- Section 4B: Exact Residue Count mod d ----

private def resSet (m d : ℕ) : Finset ℕ :=
  (𝒦 d).filter (fun x => d ∣ x * (m * x + 1))

private lemma dvd_poly_mod_iff (m d x : ℕ) :
    d ∣ x * (m * x + 1) ↔ d ∣ (x % d) * (m * (x % d) + 1) := by
  have hmod : x % d ≡ x [MOD d] := Nat.mod_modEq x d
  have hpoly : (x % d) * (m * (x % d) + 1) ≡ x * (m * x + 1) [MOD d] :=
    hmod.mul ((hmod.mul_left m).add_right 1)
  exact ⟨fun h => 𝓩.mp (hpoly.trans (𝓩.mpr h)),
    fun h => 𝓩.mp (hpoly.symm.trans (𝓩.mpr h))⟩

private lemma card_resSet_prime {m p : ℕ} (hp : p.Prime) (hcop : 𝒧 p (2 * m)) :
    (resSet m p).card = 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hpm : 𝒧 p m := hcop.coprime_dvd_right (dvd_mul_left m 2)
  have hm0 : (m : ZMod p) ≠ 0 := by
    intro h
    rw [𝓼] at h
    have hd : p ∣ Nat.gcd p m := 𝔱 dvd_rfl h
    rw [hpm.gcd_eq_one] at hd
    exact hp.not_dvd_one hd
  set x₀ : ℕ := (-(m : ZMod p)⁻¹).val
  have hx₀_lt : x₀ < p := 𝕸 _
  have hx₀_cast : (x₀ : ZMod p) = -(m : ZMod p)⁻¹ := 𝔪 _
  have hx₀_ne : x₀ ≠ 0 := by
    intro h
    have h0 : (-(m : ZMod p)⁻¹ : ZMod p) = 0 := by rw [← hx₀_cast, h, Nat.cast_zero]
    rw [neg_eq_zero, inv_eq_zero] at h0
    exact hm0 h0
  have hset : resSet m p = {0, x₀} := by
    ext x
    simp only [resSet, 𝒜, 𝒯, 𝓧, 𝔦]
    constructor
    · rintro ⟨hxlt, hdvd⟩
      rw [← 𝓼] at hdvd
      push_cast at hdvd
      rcases mul_eq_zero.mp hdvd with hxz | hmxz
      · left
        have hval := congrArg 𝕐 hxz
        rw [𝔥 hxlt, 𝕷] at hval
        exact hval
      · right
        have h1 : (m : ZMod p) * (x : ZMod p) = -1 := calc
          (m : ZMod p) * (x : ZMod p) = (m : ZMod p) * (x : ZMod p) + 1 - 1 := by ring
          _ = 0 - 1 := by rw [hmxz]
          _ = -1 := by ring
        have hxeq : (x : ZMod p) = -(m : ZMod p)⁻¹ := calc
          (x : ZMod p) = (m : ZMod p)⁻¹ * ((m : ZMod p) * (x : ZMod p)) := by
            rw [inv_mul_cancel_left₀ hm0]
          _ = (m : ZMod p)⁻¹ * (-1) := by rw [h1]
          _ = -(m : ZMod p)⁻¹ := by ring
        have hval := congrArg 𝕐 hxeq
        rw [𝔥 hxlt] at hval
        exact hval
    · rintro (rfl | rfl)
      · exact ⟨hp.pos, by simp⟩
      · refine ⟨hx₀_lt, ?_⟩
        rw [← 𝓼]
        push_cast
        rw [hx₀_cast]
        have h1 : (m : ZMod p) * -(m : ZMod p)⁻¹ + 1 = 0 := by
          rw [mul_neg, mul_inv_cancel₀ hm0, neg_add_cancel]
        rw [h1, mul_zero]
  rw [hset, 𝕰 hx₀_ne.symm]

private lemma card_resSet_mul {m a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : 𝒧 a b) :
    (resSet m (a * b)).card = (resSet m a).card * (resSet m b).card := by
  have ha_pos : 0 < a := 𝒩 ha
  have hb_pos : 0 < b := 𝒩 hb
  rw [← 𝕮]
  apply le_antisymm
  · apply 𝓓 (fun x => (x % a, x % b))
    · intro x hx
      simp only [resSet, 𝒲, 𝒳, 𝒜, 𝒯] at hx ⊢
      exact ⟨⟨𝔅 x ha_pos, (dvd_poly_mod_iff m a x).mp ((dvd_mul_right a b).trans hx.2)⟩,
        ⟨𝔅 x hb_pos, (dvd_poly_mod_iff m b x).mp ((dvd_mul_left b a).trans hx.2)⟩⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [resSet, 𝒲, 𝒜, 𝒯] at hx₁ hx₂
      have hab_eq : x₁ ≡ x₂ [MOD a * b] :=
        (𝔔 hcop).mp ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      change x₁ % (a * b) = x₂ % (a * b) at hab_eq
      rwa [𝓭 hx₁.1, 𝓭 hx₂.1] at hab_eq
  · apply 𝔘 (fun x => (x % a, x % b))
    intro p hp
    simp only [resSet, 𝒲, 𝒳, 𝒜, 𝒯] at hp
    set x := (𝔐 hcop p.1 p.2).1
    have hxa : x % a = p.1 := by
      have h : x % a = p.1 % a := (𝔐 hcop p.1 p.2).2.1
      rwa [𝓭 hp.1.1] at h
    have hxb : x % b = p.2 := by
      have h : x % b = p.2 % b := (𝔐 hcop p.1 p.2).2.2
      rwa [𝓭 hp.2.1] at h
    have hdab : a * b ∣ x * (m * x + 1) :=
      hcop.mul_dvd_of_dvd_of_dvd
        ((dvd_poly_mod_iff m a x).mpr (hxa ▸ hp.1.2))
        ((dvd_poly_mod_iff m b x).mpr (hxb ▸ hp.2.2))
    refine ⟨x, ?_, Prod.ext hxa hxb⟩
    simp only [resSet, 𝒲, 𝒜, 𝒯]
    exact ⟨Nat.chineseRemainder_lt_mul hcop p.1 p.2 ha hb, hdab⟩

private lemma card_resSet_eq_omega {m d : ℕ} (hd : Squarefree d) (hcop : 𝒧 d (2 * m)) :
    (resSet m d).card = sieveOmega d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
      by_cases hd1 : d = 1
      · subst hd1
        have hset : resSet m 1 = {0} := by ext x; simp [resSet]
        rw [hset, 𝔤]; simp [sieveOmega, primeFactors_one_eq]
      · obtain ⟨p, hp, hpd⟩ := 𝓡 hd1
        set k := d / p
        have hmul : p * k = d := 𝒥 hpd
        have hk_sf : Squarefree k := hd.squarefree_of_dvd (𝒺 hpd)
        have hcop_pk : 𝒧 p k := 𝒷 (hmul.symm ▸ hd)
        have hk_lt : k < d := calc
          k = 1 * k := (one_mul k).symm
          _ < p * k := Nat.mul_lt_mul_of_pos_right hp.one_lt (𝒩 hk_sf.ne_zero)
          _ = d := hmul
        rw [← hmul, card_resSet_mul hp.ne_zero hk_sf.ne_zero hcop_pk,
          card_resSet_prime hp (hcop.coprime_dvd_left hpd),
          ih k hk_lt hk_sf (hcop.coprime_dvd_left (𝒺 hpd))]
        unfold sieveOmega
        have hp_pf : p.primeFactors = {p} := by
          simpa using Nat.primeFactors_prime_pow (by decide : 1 ≠ 0) hp
        rw [𝒿 hp.ne_zero hk_sf.ne_zero, 𝓬 (disjoint_primeFactors_of_coprime hp.ne_zero hk_sf.ne_zero hcop_pk),
          hp_pf, 𝔤, pow_add, pow_one]

private lemma card_block_res_eq {m d k : ℕ} (hd : 0 < d) :
    ((𝒞 (k * d + 1) ((k + 1) * d)).filter (fun r => d ∣ r * (m * r + 1))).card =
      (resSet m d).card := by
  apply le_antisymm
  · apply 𝓓 (fun r => r % d)
    · intro r hr
      simp only [resSet, 𝒲, 𝒜, 𝒯] at hr ⊢
      exact ⟨𝔅 r hd, (dvd_poly_mod_iff m d r).mp hr.2⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      change r₁ % d = r₂ % d at heq
      simp only [𝒲, 𝒜, 𝒡] at hr₁ hr₂
      have hr₁_eq : r₁ = (r₁ / d) * d + r₁ % d := by rw [mul_comm]; exact (𝓢 r₁ d).symm
      have hr₂_eq : r₂ = (r₂ / d) * d + r₂ % d := by rw [mul_comm]; exact (𝓢 r₂ d).symm
      by_cases hmod0 : r₁ % d = 0
      · obtain ⟨c₁, hc₁⟩ := 𝔬 hmod0
        obtain ⟨c₂, hc₂⟩ := 𝔬 (heq.symm.trans hmod0)
        have hc₁_eq : c₁ = k + 1 := by
          have : k < c₁ := by nlinarith
          have : c₁ ≤ k + 1 := by nlinarith
          omega
        have hc₂_eq : c₂ = k + 1 := by
          have : k < c₂ := by nlinarith
          have : c₂ ≤ k + 1 := by nlinarith
          omega
        rw [hc₁, hc₂, hc₁_eq, hc₂_eq]
      · have hq₁ : r₁ / d = k := by
          have hlt : r₁ < (k + 1) * d := by
            by_contra hge
            have heq_end : r₁ = (k + 1) * d := by omega
            exact hmod0 (by rw [heq_end, 𝔂])
          have h1 : k ≤ r₁ / d := (𝓃 hd).mpr (by omega)
          have h2 : r₁ / d < k + 1 := (𝓗 hd).mpr hlt
          omega
        have hq₂ : r₂ / d = k := by
          have hlt : r₂ < (k + 1) * d := by
            by_contra hge
            have heq_end : r₂ = (k + 1) * d := by omega
            exact hmod0 (heq.trans (by rw [heq_end, 𝔂]))
          have h1 : k ≤ r₂ / d := (𝓃 hd).mpr (by omega)
          have h2 : r₂ / d < k + 1 := (𝓗 hd).mpr hlt
          omega
        rw [hr₁_eq, hr₂_eq, hq₁, hq₂, heq]
  · apply 𝔘 (fun r => r % d)
    intro x hx
    simp only [resSet, 𝒲, 𝒜, 𝒯] at hx
    by_cases hx0 : x = 0
    · subst hx0
      refine ⟨(k + 1) * d, ?_, 𝔂 (k + 1) d⟩
      simp only [𝒲, 𝒜, 𝒡]
      exact ⟨⟨by nlinarith, le_rfl⟩,
        (dvd_poly_mod_iff m d ((k + 1) * d)).mpr (by rw [𝔂]; exact hx.2)⟩
    · have hmod : (k * d + x) % d = x := by
        rw [mul_comm k d, Nat.mul_add_mod, 𝓭 hx.1]
      refine ⟨k * d + x, ?_, hmod⟩
      simp only [𝒲, 𝒜, 𝒡]
      exact ⟨⟨by omega, by nlinarith⟩, (dvd_poly_mod_iff m d (k * d + x)).mpr (hmod.symm ▸ hx.2)⟩

private lemma card_Icc_res_approx {m d Z : ℕ} (hd : Squarefree d)
    (hcop : 𝒧 d (2 * m)) :
    |(((𝒞 (1 : ℕ) Z).filter (fun r => d ∣ r * (m * r + 1))).card : ℝ) -
        (Z : ℝ) / sieveF d| ≤ (sieveOmega d : ℝ) := by
  have hd_pos : 0 < d := 𝒩 hd.ne_zero
  set q := Z / d
  set rem := Z % d
  have hZ_eq : Z = q * d + rem := by rw [mul_comm]; exact (𝓢 Z d).symm
  have hrem_lt : rem < d := 𝔅 Z hd_pos
  set full := (𝒦 q).biUnion (fun k =>
    (𝒞 (k * d + 1) ((k + 1) * d)).filter (fun r => d ∣ r * (m * r + 1)))
  set tail := (𝒞 (q * d + 1) Z).filter (fun r => d ∣ r * (m * r + 1))
  set all := (𝒞 (1 : ℕ) Z).filter (fun r => d ∣ r * (m * r + 1))
  have hdisj_full : (𝒦 q : Set ℕ).PairwiseDisjoint (fun k =>
      (𝒞 (k * d + 1) ((k + 1) * d)).filter (fun r => d ∣ r * (m * r + 1))) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [𝔍]
    intro r hr₁ hr₂
    simp only [𝒜, 𝒡] at hr₁ hr₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k₁ + 1) * d ≤ k₂ * d := 𝒭 d hlt; omega
    · have : (k₂ + 1) * d ≤ k₁ * d := 𝒭 d hgt; omega
  have hfull_card : full.card = q * sieveOmega d := by
    rw [𝕳 hdisj_full]
    have hcongr : ∑ k ∈ 𝒦 q,
        ((𝒞 (k * d + 1) ((k + 1) * d)).filter (fun r => d ∣ r * (m * r + 1))).card =
        ∑ _k ∈ 𝒦 q, sieveOmega d := 𝒣 rfl fun _ _ => by rw [card_block_res_eq hd_pos, card_resSet_eq_omega hd hcop]
    rw [hcongr]; simp
  have htail_le : tail.card ≤ sieveOmega d := by
    rw [← card_resSet_eq_omega hd hcop]
    apply 𝓓 (fun r => r % d)
    · intro r hr
      simp only [tail, resSet, 𝒲, 𝒜, 𝒯] at hr ⊢
      exact ⟨𝔅 r hd_pos, (dvd_poly_mod_iff m d r).mp hr.2⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      change r₁ % d = r₂ % d at heq
      simp only [tail, 𝒲, 𝒜, 𝒡] at hr₁ hr₂
      have hq₁ : r₁ / d = q := by
        have h1 : q ≤ r₁ / d := (𝓃 hd_pos).mpr (by omega)
        have h2 : r₁ / d < q + 1 := (𝓗 hd_pos).mpr (by nlinarith)
        omega
      have hq₂ : r₂ / d = q := by
        have h1 : q ≤ r₂ / d := (𝓃 hd_pos).mpr (by omega)
        have h2 : r₂ / d < q + 1 := (𝓗 hd_pos).mpr (by nlinarith)
        omega
      have h1 : d * q + r₁ % d = r₁ := by rw [← hq₁]; exact 𝓢 r₁ d
      have h2 : d * q + r₂ % d = r₂ := by rw [← hq₂]; exact 𝓢 r₂ d
      omega
  have hall_eq : all = full ∪ tail := by
    ext r
    simp only [all, full, tail, 𝓺, 𝓠, 𝒯, 𝒜, 𝒡]
    constructor
    · rintro ⟨⟨hr1, hrZ⟩, hdvd⟩
      by_cases hle : r ≤ q * d
      · left
        set k := (r - 1) / d
        have hklt : k < q := (𝓗 hd_pos).mpr (by omega)
        have hklo : k * d + 1 ≤ r := by
          have := 𝓱 (r - 1) d
          change k * d ≤ r - 1 at this
          omega
        have hkhi : r ≤ (k + 1) * d := by
          have hdm : d * k + (r - 1) % d = r - 1 := 𝓢 (r - 1) d
          have hmlt : (r - 1) % d < d := 𝔅 (r - 1) hd_pos
          have hlt : r - 1 < (k + 1) * d := by nlinarith
          omega
        exact ⟨k, hklt, ⟨hklo, hkhi⟩, hdvd⟩
      · right; exact ⟨⟨by omega, hrZ⟩, hdvd⟩
    · rintro (⟨k, hkq, ⟨hlo, hhi⟩, hdvd⟩ | ⟨⟨hlo, hhi⟩, hdvd⟩)
      · have hkd : (k + 1) * d ≤ q * d := 𝒭 d hkq
        exact ⟨⟨by omega, by omega⟩, hdvd⟩
      · exact ⟨⟨by omega, hhi⟩, hdvd⟩
  have hdisj_ft : Disjoint full tail := by
    rw [𝔍]
    intro r hrf hrt
    simp only [full, tail, 𝓠, 𝒯, 𝒜, 𝒡] at hrf hrt
    obtain ⟨k, hkq, ⟨_, hhi⟩, _⟩ := hrf
    have hkd : (k + 1) * d ≤ q * d := 𝒭 d hkq
    omega
  have hall_card : all.card = q * sieveOmega d + tail.card := by
    rw [hall_eq, 𝓬 hdisj_ft, hfull_card]
  have hcard_lo : (q : ℝ) * (sieveOmega d : ℝ) ≤ (all.card : ℝ) := by
    exact_mod_cast (show q * sieveOmega d ≤ all.card by omega)
  have hcard_hi : (all.card : ℝ) ≤ ((q : ℝ) + 1) * (sieveOmega d : ℝ) := by
    exact_mod_cast (show all.card ≤ (q + 1) * sieveOmega d by nlinarith)
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hω_pos : (0 : ℝ) < (sieveOmega d : ℝ) := by unfold sieveOmega; positivity
  have hdiv_eq : (Z : ℝ) / sieveF d = (Z : ℝ) * (sieveOmega d : ℝ) / (d : ℝ) := by
    unfold sieveF
    rw [div_eq_mul_inv, inv_div, ← mul_div_assoc]
  have hZ_lo : (q : ℝ) * (sieveOmega d : ℝ) ≤ (Z : ℝ) / sieveF d := by
    rw [hdiv_eq, le_div_iff₀ hd_posR]
    have : (q : ℝ) * (d : ℝ) ≤ (Z : ℝ) := by exact_mod_cast (show q * d ≤ Z by omega)
    nlinarith
  have hZ_hi : (Z : ℝ) / sieveF d ≤ ((q : ℝ) + 1) * (sieveOmega d : ℝ) := by
    rw [hdiv_eq, div_le_iff₀ hd_posR]
    have : (Z : ℝ) ≤ ((q : ℝ) + 1) * (d : ℝ) := by exact_mod_cast (show Z ≤ (q + 1) * d by nlinarith)
    nlinarith
  rw [abs_sub_le_iff]
  constructor <;> linarith

-- ---- Section 4C: Selberg Upper Sieve Bound ----

private lemma sieveOmega_le_self {d : ℕ} (hd : 1 ≤ d) : sieveOmega d ≤ d := by
  unfold sieveOmega
  have h1 : 2 ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, 2 := by simp
  rw [h1]
  have h2 : ∏ _p ∈ d.primeFactors, 2 ≤ ∏ p ∈ d.primeFactors, p := 𝕢 fun p hp => ((𝒝 (by omega)).mp hp).1.two_le
  exact h2.trans (𝒸 hd (𝓶 d))

private lemma sieveOmega_lcm_le {d₁ d₂ : ℕ} (h₁ : d₁ ≠ 0) (h₂ : d₂ ≠ 0) :
    sieveOmega (Nat.lcm d₁ d₂) ≤ sieveOmega d₁ * sieveOmega d₂ := by
  unfold sieveOmega
  rw [primeFactors_lcm_eq h₁ h₂, ← pow_add]
  exact 𝒰 (by decide : 0 < 2) (𝓎 _ _)

private lemma selberg_prime_pair_bound (m Z z : ℕ) (hm : 1 ≤ m) (hz : 1 ≤ z) :
    (((𝒞 (1 : ℕ) Z).filter (fun r => r.Prime ∧ (m * r + 1).Prime)).card : ℝ) ≤
      (z : ℝ) + (Z : ℝ) / sieveBigG m z + (z : ℝ) ^ 4 := by
  set P := (𝒞 (1 : ℕ) Z).filter (fun r => r.Prime ∧ (m * r + 1).Prime)
  set P_hi := P.filter (fun r => z < r)
  have hP_split : P.card ≤ z + P_hi.card := by
    have hsub : P ⊆ 𝒞 (1 : ℕ) z ∪ P_hi := by
      intro r hr
      rw [𝓺]
      by_cases hrz : r ≤ z
      · exact Or.inl (𝒡.mpr ⟨(𝒡.mp (𝒜.mp hr).1).1, hrz⟩)
      · exact Or.inr (𝒜.mpr ⟨hr, by omega⟩)
    calc
      P.card ≤ (𝒞 (1 : ℕ) z ∪ P_hi).card := 𝓈 hsub
      _ ≤ (𝒞 (1 : ℕ) z).card + P_hi.card := 𝓎 _ _
      _ = z + P_hi.card := by simp
  have hhi_le : (P_hi.card : ℝ) ≤
      ∑ r ∈ 𝒞 (1 : ℕ) Z,
        (∑ d ∈ (sieveD m z).filter (fun d => d ∣ r * (m * r + 1)), sieveLam m z d) ^ 2 := by
    have h1 : (P_hi.card : ℝ) = ∑ r ∈ P_hi,
        (∑ d ∈ (sieveD m z).filter (fun d => d ∣ r * (m * r + 1)), sieveLam m z d) ^ 2 := by
      have hconst : ∑ _r ∈ P_hi, (1 : ℝ) = (P_hi.card : ℝ) := by simp
      rw [← hconst]
      apply 𝒣 rfl
      intro r hr
      simp only [P_hi, P, 𝒜, 𝒡] at hr
      obtain ⟨⟨_, hrp, hmrp⟩, hrz⟩ := hr
      have hfilt : (sieveD m z).filter (fun d => d ∣ r * (m * r + 1)) = {1} := by
        ext d; simp only [𝒜, 𝔦]
        constructor
        · rintro ⟨hdD, hdvd⟩
          by_contra hd1
          have hd_sf := (𝒜.mp hdD).2.1
          have hd_le := (𝒡.mp (𝒜.mp hdD).1).2
          obtain ⟨p, hpp, hpd⟩ := 𝓡 hd1
          have hple : p ≤ z := (𝒸 (𝒩 hd_sf.ne_zero) hpd).trans hd_le
          rcases hpp.dvd_mul.mp (hpd.trans hdvd) with hpr | hpmr
          · have hpeq : p = r := (𝔡 hpp hrp).mp hpr; omega
          · have hpeq : p = m * r + 1 := (𝔡 hpp hmrp).mp hpmr
            have : r ≤ m * r := Nat.le_mul_of_pos_left r hm; omega
        · rintro rfl; exact ⟨one_mem_sieveD m z hz, one_dvd _⟩
      rw [hfilt, 𝕖, sieveLam_one hz, one_pow]
    rw [h1]
    exact 𝒨
      (fun r hr => (𝒜.mp (𝒜.mp hr).1).1)
      (fun _ _ _ => sq_nonneg _)
  have hexpand :
      ∑ r ∈ 𝒞 (1 : ℕ) Z,
        (∑ d ∈ (sieveD m z).filter (fun d => d ∣ r * (m * r + 1)), sieveLam m z d) ^ 2 =
      ∑ d₁ ∈ sieveD m z, ∑ d₂ ∈ sieveD m z,
        sieveLam m z d₁ * sieveLam m z d₂ *
          (((𝒞 (1 : ℕ) Z).filter (fun r => Nat.lcm d₁ d₂ ∣ r * (m * r + 1))).card : ℝ) := by
    have hstep1 :
        ∑ r ∈ 𝒞 (1 : ℕ) Z,
          (∑ d ∈ (sieveD m z).filter (fun d => d ∣ r * (m * r + 1)), sieveLam m z d) ^ 2 =
        ∑ r ∈ 𝒞 (1 : ℕ) Z,
          ∑ d₁ ∈ sieveD m z, ∑ d₂ ∈ sieveD m z,
            if Nat.lcm d₁ d₂ ∣ r * (m * r + 1) then sieveLam m z d₁ * sieveLam m z d₂ else 0 := by
      apply 𝒣 rfl
      intro r _
      rw [sq, 𝓌, 𝔳]
      apply 𝒣 rfl
      intro d₁ _
      rw [𝔳]
      by_cases h1 : d₁ ∣ r * (m * r + 1)
      · rw [if_pos h1]
        apply 𝒣 rfl
        intro d₂ _
        by_cases h2 : d₂ ∣ r * (m * r + 1)
        · rw [if_pos h2, if_pos (𝔰 h1 h2)]
        · rw [if_neg h2, if_neg (fun h => h2 ((𝔹 d₁ d₂).trans h))]
      · rw [if_neg h1]
        symm
        exact 𝕜 fun d₂ _ =>
          if_neg (fun h => h1 ((𝕁 d₁ d₂).trans h))
    rw [hstep1, 𝔷]
    apply 𝒣 rfl
    intro d₁ _
    rw [𝔷]
    apply 𝒣 rfl
    intro d₂ _
    rw [𝕚, 𝕝, add_zero, 𝔵, nsmul_eq_mul, mul_comm]
  have hmain_err :
      ∑ d₁ ∈ sieveD m z, ∑ d₂ ∈ sieveD m z,
        sieveLam m z d₁ * sieveLam m z d₂ *
          (((𝒞 (1 : ℕ) Z).filter (fun r => Nat.lcm d₁ d₂ ∣ r * (m * r + 1))).card : ℝ) ≤
      (Z : ℝ) / sieveBigG m z + (∑ d ∈ sieveD m z, (sieveOmega d : ℝ)) ^ 2 := by
    have hsplit :
        ∑ d₁ ∈ sieveD m z, ∑ d₂ ∈ sieveD m z,
          sieveLam m z d₁ * sieveLam m z d₂ *
            (((𝒞 (1 : ℕ) Z).filter (fun r => Nat.lcm d₁ d₂ ∣ r * (m * r + 1))).card : ℝ) =
        (Z : ℝ) * (∑ d₁ ∈ sieveD m z, ∑ d₂ ∈ sieveD m z,
          sieveLam m z d₁ * sieveLam m z d₂ / sieveF (Nat.lcm d₁ d₂)) +
        ∑ d₁ ∈ sieveD m z, ∑ d₂ ∈ sieveD m z,
          sieveLam m z d₁ * sieveLam m z d₂ *
            ((((𝒞 (1 : ℕ) Z).filter (fun r => Nat.lcm d₁ d₂ ∣ r * (m * r + 1))).card : ℝ) -
              (Z : ℝ) / sieveF (Nat.lcm d₁ d₂)) := by
      rw [𝒽, ← 𝔀]
      apply 𝒣 rfl
      intro d₁ _
      rw [𝒽, ← 𝔀]
      exact 𝒣 rfl fun _ _ => by ring
    rw [hsplit, selberg_quadratic_form hz, ← div_eq_mul_inv]
    apply add_le_add_right
    calc
      _ ≤ ∑ d₁ ∈ sieveD m z, ∑ d₂ ∈ sieveD m z,
            |sieveLam m z d₁ * sieveLam m z d₂ *
              ((((𝒞 (1 : ℕ) Z).filter (fun r => Nat.lcm d₁ d₂ ∣ r * (m * r + 1))).card : ℝ) -
                (Z : ℝ) / sieveF (Nat.lcm d₁ d₂))| := 𝒴 fun _ _ => 𝒴 fun _ _ => le_abs_self _
      _ ≤ ∑ d₁ ∈ sieveD m z, ∑ d₂ ∈ sieveD m z, (sieveOmega d₁ : ℝ) * (sieveOmega d₂ : ℝ) := by
        apply 𝒴
        intro d₁ hd₁
        apply 𝒴
        intro d₂ hd₂
        have h₁ := (𝒜.mp hd₁).2
        have h₂ := (𝒜.mp hd₂).2
        have hlcm_cop : 𝒧 (Nat.lcm d₁ d₂) (2 * m) :=
          (h₁.2.mul_left h₂.2).coprime_dvd_left (𝔰 (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁))
        have happ := card_Icc_res_approx (Z := Z) (squarefree_lcm h₁.1 h₂.1) hlcm_cop
        have hl₁ := abs_sieveLam_le_one hz hd₁
        have hl₂ := abs_sieveLam_le_one hz hd₂
        have hω_le : (sieveOmega (Nat.lcm d₁ d₂) : ℝ) ≤
            (sieveOmega d₁ : ℝ) * (sieveOmega d₂ : ℝ) := by
          exact_mod_cast sieveOmega_lcm_le h₁.1.ne_zero h₂.1.ne_zero
        rw [abs_mul, abs_mul]
        have hprod1 : |sieveLam m z d₁| * |sieveLam m z d₂| ≤ 1 := by
          nlinarith [abs_nonneg (sieveLam m z d₁), abs_nonneg (sieveLam m z d₂)]
        calc
          _ ≤ 1 * (sieveOmega (Nat.lcm d₁ d₂) : ℝ) :=
            mul_le_mul hprod1 happ (abs_nonneg _) zero_le_one
          _ ≤ (sieveOmega d₁ : ℝ) * (sieveOmega d₂ : ℝ) := by linarith
      _ = (∑ d ∈ sieveD m z, (sieveOmega d : ℝ)) ^ 2 := by rw [sq, 𝓌]
  have hsum_ω : ∑ d ∈ sieveD m z, (sieveOmega d : ℝ) ≤ (z : ℝ) ^ 2 := by
    calc
      ∑ d ∈ sieveD m z, (sieveOmega d : ℝ)
          ≤ ∑ d ∈ 𝒞 (1 : ℕ) z, (sieveOmega d : ℝ) := 𝒨 (𝔧 _ _) (fun _ _ _ => by positivity)
      _ ≤ ∑ _d ∈ 𝒞 (1 : ℕ) z, (z : ℝ) := 𝒴 fun d hd => by
          have hd_mem := 𝒡.mp hd
          exact_mod_cast (sieveOmega_le_self hd_mem.1).trans hd_mem.2
      _ = (z : ℝ) ^ 2 := by simp [sq]
  have hsum_ω_sq : (∑ d ∈ sieveD m z, (sieveOmega d : ℝ)) ^ 2 ≤ (z : ℝ) ^ 4 := by
    have hsq := pow_le_pow_left₀ (𝓍 fun _ _ => by positivity) hsum_ω 2
    calc
      (∑ d ∈ sieveD m z, (sieveOmega d : ℝ)) ^ 2 ≤ ((z : ℝ) ^ 2) ^ 2 := hsq
      _ = (z : ℝ) ^ 4 := by ring
  have hcast : (P.card : ℝ) ≤ (z : ℝ) + (P_hi.card : ℝ) := by exact_mod_cast hP_split
  linarith [hhi_le.trans (hexpand.le.trans hmain_err)]

-- ---- Section 4D: Elementary Lower Bound on sieveBigG m z ----

private lemma sieveBigG_ge_sq_coprime_harmonic (m z : ℕ) :
    (∑ a ∈ (𝒞 (1 : ℕ) (𝒤 z)).filter (fun a => 𝒧 a (2 * m)),
      ((a : ℝ))⁻¹) ^ 2 ≤ sieveBigG m z := by
  classical
  set S := (𝒞 (1 : ℕ) (𝒤 z)).filter (fun a => 𝒧 a (2 * m))
  let rad : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
  have hrad_pf : ∀ n : ℕ, (rad n).primeFactors = n.primeFactors :=
    fun n => primeFactors_prod_primes (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  rw [sq, 𝓌, ← 𝓮]
  have hmul_inv : ∑ ab ∈ S ×ˢ S, ((ab.1 : ℝ))⁻¹ * ((ab.2 : ℝ))⁻¹ =
      ∑ ab ∈ S ×ˢ S, (((ab.1 * ab.2 : ℕ) : ℝ))⁻¹ := 𝒣 rfl fun ab _ => by rw [𝔈, mul_inv]
  rw [hmul_inv]
  have hmaps : ∀ ab ∈ S ×ˢ S, rad (ab.1 * ab.2) ∈ sieveD m z := by
    intro ab hab
    rw [𝒳] at hab
    have h1 := 𝒜.mp hab.1
    have h2 := 𝒜.mp hab.2
    have h1I := 𝒡.mp h1.1
    have h2I := 𝒡.mp h2.1
    have hab_pos : 0 < ab.1 * ab.2 := 𝓷 h1I.1 h2I.1
    have hrad_dvd : rad (ab.1 * ab.2) ∣ ab.1 * ab.2 := 𝓶 _
    have hrad_le : rad (ab.1 * ab.2) ≤ z := calc
      rad (ab.1 * ab.2) ≤ ab.1 * ab.2 := 𝒸 hab_pos hrad_dvd
      _ ≤ 𝒤 z * 𝒤 z := 𝕅 h1I.2 h2I.2
      _ ≤ z := Nat.sqrt_le z
    have hrad_sf : Squarefree (rad (ab.1 * ab.2)) :=
      squarefree_prod_primes _ fun p hp => ((𝒝 hab_pos.ne').mp hp).1
    exact 𝒜.mpr ⟨𝒡.mpr ⟨𝓂 hrad_dvd hab_pos, hrad_le⟩,
      hrad_sf, (h1.2.mul_left h2.2).coprime_dvd_left hrad_dvd⟩
  rw [← 𝕛 hmaps]
  unfold sieveBigG
  apply 𝒴
  intro d hd
  have hd_sf : Squarefree d := (𝒜.mp hd).2.1
  have hd_cop : 𝒧 d (2 * m) := (𝒜.mp hd).2.2
  set F := (S ×ˢ S).filter (fun ab => rad (ab.1 * ab.2) = d)
  set Tp : Finset (ℕ × ℕ) := (𝒦 (z + 1) ×ˢ 𝒦 (z + 1)).erase (0, 0)
  let φ : (ℕ × ℕ) → (∀ p ∈ d.primeFactors, ℕ × ℕ) :=
    fun ab p _ => (ab.1.factorization p, ab.2.factorization p)
  have hφ_mem : ∀ ab ∈ F, φ ab ∈ d.primeFactors.pi (fun _ => Tp) := by
    intro ab hab
    rw [𝕂]
    intro p hp
    have habS := 𝒳.mp (𝒜.mp hab).1
    have hrad_eq : rad (ab.1 * ab.2) = d := (𝒜.mp hab).2
    have h1I := 𝒡.mp (𝒜.mp habS.1).1
    have h2I := 𝒡.mp (𝒜.mp habS.2).1
    have ha0 : ab.1 ≠ 0 := by omega
    have hb0 : ab.2 ≠ 0 := by omega
    have hp_ab : p ∈ (ab.1 * ab.2).primeFactors := by
      have hpf : (rad (ab.1 * ab.2)).primeFactors = (ab.1 * ab.2).primeFactors :=
        hrad_pf _
      rwa [← hpf, hrad_eq]
    have hpp := (𝒝 (mul_ne_zero ha0 hb0)).mp hp_ab
    have h1le : 1 ≤ (ab.1 * ab.2).factorization p :=
      (hpp.1.dvd_iff_one_le_factorization (mul_ne_zero ha0 hb0)).mp hpp.2
    rw [𝔮 ha0 hb0, Finsupp.add_apply] at h1le
    have hne0 : (ab.1.factorization p, ab.2.factorization p) ≠ (0, 0) := by
      intro h0
      have := congrArg Prod.fst h0
      have := congrArg Prod.snd h0
      omega
    exact 𝕨.mpr ⟨hne0, 𝒳.mpr
      ⟨𝒯.mpr (𝔗 ((𝔏 p ha0).trans_le (h1I.2.trans (𝔿 z)))),
       𝒯.mpr (𝔗 ((𝔏 p hb0).trans_le (h2I.2.trans (𝔿 z))))⟩⟩
  have hφ_inj : 𝔑 φ ↑F := by
    intro ab₁ hab₁ ab₂ hab₂ heq
    have h1S := 𝒳.mp (𝒜.mp hab₁).1
    have h2S := 𝒳.mp (𝒜.mp hab₂).1
    have hr1 : rad (ab₁.1 * ab₁.2) = d := (𝒜.mp hab₁).2
    have hr2 : rad (ab₂.1 * ab₂.2) = d := (𝒜.mp hab₂).2
    have h1a0 : ab₁.1 ≠ 0 := by have := (𝒡.mp (𝒜.mp h1S.1).1).1; omega
    have h1b0 : ab₁.2 ≠ 0 := by have := (𝒡.mp (𝒜.mp h1S.2).1).1; omega
    have h2a0 : ab₂.1 ≠ 0 := by have := (𝒡.mp (𝒜.mp h2S.1).1).1; omega
    have h2b0 : ab₂.2 ≠ 0 := by have := (𝒡.mp (𝒜.mp h2S.2).1).1; omega
    have hpf1 : (ab₁.1 * ab₁.2).primeFactors = d.primeFactors := by
      rw [← hr1]; exact (hrad_pf _).symm
    have hpf2 : (ab₂.1 * ab₂.2).primeFactors = d.primeFactors := by
      rw [← hr2]; exact (hrad_pf _).symm
    have heq1 : ab₁.1 = ab₂.1 := by
      apply 𝔢 h1a0 h2a0
      intro p
      by_cases hp : p ∈ d.primeFactors
      · exact congrArg Prod.fst (congrFun (congrFun heq p) hp)
      · rw [factorization_eq_zero_of_not_mem h1a0
              (fun h => hp (hpf1 ▸ (𝒿 h1a0 h1b0 ▸ 𝒼 _ h))),
            factorization_eq_zero_of_not_mem h2a0
              (fun h => hp (hpf2 ▸ (𝒿 h2a0 h2b0 ▸ 𝒼 _ h)))]
    have heq2 : ab₁.2 = ab₂.2 := by
      apply 𝔢 h1b0 h2b0
      intro p
      by_cases hp : p ∈ d.primeFactors
      · exact congrArg Prod.snd (congrFun (congrFun heq p) hp)
      · rw [factorization_eq_zero_of_not_mem h1b0
              (fun h => hp (hpf1 ▸ (𝒿 h1a0 h1b0 ▸ 𝓒 _ h))),
            factorization_eq_zero_of_not_mem h2b0
              (fun h => hp (hpf2 ▸ (𝒿 h2a0 h2b0 ▸ 𝓒 _ h)))]
    exact Prod.ext heq1 heq2
  have hval : ∑ ab ∈ F, (((ab.1 * ab.2 : ℕ) : ℝ))⁻¹ =
      ∑ ab ∈ F, ∏ x ∈ d.primeFactors.attach,
        ((x.1 : ℝ)⁻¹) ^ ((φ ab x.1 x.2).1 + (φ ab x.1 x.2).2) := by
    apply 𝒣 rfl
    intro ab hab
    have habS := 𝒳.mp (𝒜.mp hab).1
    have hrad_eq : rad (ab.1 * ab.2) = d := (𝒜.mp hab).2
    have ha0 : ab.1 ≠ 0 := by have := (𝒡.mp (𝒜.mp habS.1).1).1; omega
    have hb0 : ab.2 ≠ 0 := by have := (𝒡.mp (𝒜.mp habS.2).1).1; omega
    have hpf : (ab.1 * ab.2).primeFactors = d.primeFactors := by
      rw [← hrad_eq]; exact (hrad_pf _).symm
    calc
      (((ab.1 * ab.2 : ℕ) : ℝ))⁻¹
          = (((∏ p ∈ (ab.1 * ab.2).primeFactors, p ^ (ab.1 * ab.2).factorization p : ℕ) : ℝ))⁻¹ := by
            rw [← 𝓄 (mul_ne_zero ha0 hb0)]
      _ = (∏ p ∈ d.primeFactors, ((p : ℝ) ^ (ab.1 * ab.2).factorization p))⁻¹ := by
            rw [hpf, 𝓖]; simp only [𝒹]
      _ = ∏ p ∈ d.primeFactors, ((p : ℝ)⁻¹) ^ (ab.1.factorization p + ab.2.factorization p) := by
            rw [← 𝓾]
            exact 𝓔 rfl fun p _ => by
              rw [𝔮 ha0 hb0, Finsupp.add_apply, inv_pow]
      _ = ∏ x ∈ d.primeFactors.attach,
            ((x.1 : ℝ)⁻¹) ^ ((φ ab x.1 x.2).1 + (φ ab x.1 x.2).2) :=
            (𝔯 d.primeFactors
              (fun p => ((p : ℝ)⁻¹) ^ (ab.1.factorization p + ab.2.factorization p))).symm
  rw [hval, ← 𝓪 (f := fun g =>
      ∏ x ∈ d.primeFactors.attach, ((x.1 : ℝ)⁻¹) ^ ((g x.1 x.2).1 + (g x.1 x.2).2)) hφ_inj]
  have hsub_pi : F.image φ ⊆ d.primeFactors.pi (fun _ => Tp) := by
    intro g hg
    obtain ⟨ab, hab, rfl⟩ := 𝓊.mp hg
    exact hφ_mem ab hab
  calc
    ∑ g ∈ F.image φ, ∏ x ∈ d.primeFactors.attach, ((x.1 : ℝ)⁻¹) ^ ((g x.1 x.2).1 + (g x.1 x.2).2)
        ≤ ∑ g ∈ d.primeFactors.pi (fun _ => Tp),
            ∏ x ∈ d.primeFactors.attach, ((x.1 : ℝ)⁻¹) ^ ((g x.1 x.2).1 + (g x.1 x.2).2) := 𝒨 hsub_pi
            (fun _ _ _ => 𝓲 fun _ _ => by positivity)
    _ = ∏ p ∈ d.primeFactors, ∑ ef ∈ Tp, ((p : ℝ)⁻¹) ^ (ef.1 + ef.2) :=
          (𝔸 d.primeFactors (fun _ => Tp)
            (fun p ef => ((p : ℝ)⁻¹) ^ (ef.1 + ef.2))).symm
    _ ≤ ∏ p ∈ d.primeFactors, (((p : ℝ) - 2) / 2)⁻¹ := by
          apply 𝓯
          · intro _ _; exact 𝓍 fun _ _ => by positivity
          · intro p hp
            have hpp := (𝒝 hd_sf.ne_zero).mp hp
            have hpR : (3 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast odd_prime_ge_three hpp.1 (hd_cop.coprime_dvd_left hpp.2)
            have h00 : ((0 : ℕ), (0 : ℕ)) ∈ 𝒦 (z + 1) ×ˢ 𝒦 (z + 1) :=
              𝒳.mpr ⟨𝒯.mpr (𝔾 z),
                𝒯.mpr (𝔾 z)⟩
            have herase : ∑ ef ∈ Tp, ((p : ℝ)⁻¹) ^ (ef.1 + ef.2) =
                (∑ e ∈ 𝒦 (z + 1), ((p : ℝ)⁻¹) ^ e) ^ 2 - 1 := by
              have hadd := 𝕴
                (𝒦 (z + 1) ×ˢ 𝒦 (z + 1))
                (fun ef : ℕ × ℕ => ((p : ℝ)⁻¹) ^ (ef.1 + ef.2)) h00
              have hprod_sq :
                  ∑ ef ∈ 𝒦 (z + 1) ×ˢ 𝒦 (z + 1),
                    ((p : ℝ)⁻¹) ^ (ef.1 + ef.2) =
                  (∑ e ∈ 𝒦 (z + 1), ((p : ℝ)⁻¹) ^ e) ^ 2 := by
                rw [sq, 𝓌, ← 𝓮]
                exact 𝒣 rfl fun _ _ => pow_add _ _ _
              rw [hprod_sq] at hadd
              simp only [Nat.add_zero, pow_zero] at hadd
              linarith
            rw [herase]
            have hsq := pow_le_pow_left₀ (𝓍 fun _ _ => by positivity)
              (geom_sum_inv_le hpp.1.two_le z) 2
            have halg : ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 - 1 ≤ (((p : ℝ) - 2) / 2)⁻¹ := by
              rw [inv_div]
              have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
              have h2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
              rw [sub_le_iff_le_add, div_pow, div_le_iff₀ (pow_pos h1 2)]
              have hadd : 2 / ((p : ℝ) - 2) + 1 = (p : ℝ) / ((p : ℝ) - 2) := by
                rw [div_add_one h2.ne']; ring
              rw [hadd, ← mul_div_right_comm, le_div_iff₀ h2]
              have hdiff : (p : ℝ) * ((p : ℝ) - 1) ^ 2 - (p : ℝ) ^ 2 * ((p : ℝ) - 2) = (p : ℝ) := by
                ring
              linarith
            linarith
    _ = (sieveG d)⁻¹ := by unfold sieveG; rw [𝓾]

private lemma prod_primeFactors_div_sub_one (n : ℕ) (hn : 1 ≤ n) :
    ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) = (n : ℝ) / (n.totient : ℝ) := by
  have htotR : (n.totient : ℝ) * (∏ p ∈ n.primeFactors, (p : ℝ)) =
      (n : ℝ) * (∏ p ∈ n.primeFactors, ((p : ℝ) - 1)) := by
    have hcast : ((n.totient * ∏ p ∈ n.primeFactors, p : ℕ) : ℝ) =
        ((n * ∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.totient_mul_prod_primeFactors n
    rw [𝔈, 𝔈, 𝓖, 𝓖] at hcast
    have hsub : ∏ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℝ) =
        ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := 𝓔 rfl fun p hp => by
        rw [𝕊 ((𝒝 (by omega)).mp hp).1.pos, 𝔇]
    rwa [hsub] at hcast
  have htot_pos : (0 : ℝ) < (n.totient : ℝ) := by exact_mod_cast 𝔊.mpr hn
  have hden_pos : 0 < ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := 𝔄 fun p hp => by
      have : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast ((𝒝 (by omega)).mp hp).1.two_le
      linarith
  rw [𝓐, div_eq_div_iff hden_pos.ne' htot_pos.ne', mul_comm]
  exact htotR

private lemma harmonic_le_coprime_harmonic_mul_totient (m K : ℕ) (hm : 1 ≤ m) :
    ∑ n ∈ 𝒞 (1 : ℕ) K, ((n : ℝ))⁻¹ ≤
      (∑ a ∈ (𝒞 (1 : ℕ) K).filter (fun a => 𝒧 a (2 * m)), ((a : ℝ))⁻¹) *
        (2 * (m : ℝ) / (m.totient : ℝ)) := by
  classical
  set P := (2 * m).primeFactors
  set S := (𝒞 (1 : ℕ) K).filter (fun a => 𝒧 a (2 * m))
  let partB : ℕ → ℕ := fun n => ∏ p ∈ P, p ^ n.factorization p
  let ψ : ℕ → ℕ × (∀ p ∈ P, ℕ) := fun n => (n / partB n, fun p _ => n.factorization p)
  have hpartB_dvd : ∀ n ∈ 𝒞 (1 : ℕ) K, partB n ∣ n := by
    intro n _
    refine prod_dvd_of_pairwise_coprime P (fun p => p ^ n.factorization p) n ?_
      (fun p _ => 𝔋 n p)
    intro p hp q hq hpq
    have hpp := ((𝒝 (by omega)).mp hp).1
    have hqq := ((𝒝 (by omega)).mp hq).1
    exact ((𝓥 hpp hqq).mpr hpq).pow _ _
  have hψ_mem : ∀ n ∈ 𝒞 (1 : ℕ) K,
      ψ n ∈ S ×ˢ P.pi (fun _ => 𝒦 (K + 1)) := by
    intro n hn
    have hnI := 𝒡.mp hn
    have hn0 : n ≠ 0 := by omega
    have hmul : (n / partB n) * partB n = n := 𝓣 (hpartB_dvd n hn)
    have ha_pos : 1 ≤ n / partB n := by
      rcases eq_or_ne (n / partB n) 0 with h0 | hne
      · rw [h0, zero_mul] at hmul; omega
      · exact 𝒩 hne
    have ha_cop : 𝒧 (n / partB n) (2 * m) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hpp, hpgcd⟩ := 𝓡 hne
      have hpP : p ∈ P :=
        (𝒝 (by omega)).mpr ⟨hpp, hpgcd.trans (Nat.gcd_dvd_right _ _)⟩
      have hsucc_dvd : p ^ (n.factorization p + 1) ∣ n := by
        rw [pow_succ']
        conv_rhs => rw [← hmul]
        exact mul_dvd_mul (hpgcd.trans (𝔛 _ _))
          (𝔣 (fun q => q ^ n.factorization q) hpP)
      have hfac := Finsupp.le_def.mp
        ((Nat.factorization_le_iff_dvd (pow_ne_zero _ hpp.ne_zero) hn0).mpr hsucc_dvd) p
      rw [Nat.factorization_pow_self hpp] at hfac
      omega
    refine 𝒳.mpr ⟨𝒜.mpr
      ⟨𝒡.mpr ⟨ha_pos, (𝔟 n _).trans hnI.2⟩, ha_cop⟩, ?_⟩
    rw [𝕂]
    exact fun p _ => 𝒯.mpr (𝔗 ((𝔏 p hn0).trans_le hnI.2))
  have hψ_inj : 𝔑 ψ ↑(𝒞 (1 : ℕ) K) := by
    intro n₁ hn₁ n₂ hn₂ heq
    have hB_eq : partB n₁ = partB n₂ := 𝓔 rfl fun p hp => by
        have hexp : n₁.factorization p = n₂.factorization p :=
          congrArg (fun pair => pair.2 p hp) heq
        rw [hexp]
    have hquot : n₁ / partB n₁ = n₂ / partB n₂ := congrArg Prod.fst heq
    rw [← 𝓣 (hpartB_dvd n₁ hn₁), ← 𝓣 (hpartB_dvd n₂ hn₂),
      hquot, hB_eq]
  have hval : ∑ n ∈ 𝒞 (1 : ℕ) K, ((n : ℝ))⁻¹ =
      ∑ n ∈ 𝒞 (1 : ℕ) K,
        (((ψ n).1 : ℝ))⁻¹ * ∏ x ∈ P.attach, ((x.1 : ℝ)⁻¹) ^ ((ψ n).2 x.1 x.2) := by
    apply 𝒣 rfl
    intro n hn
    have hB_inv : ((partB n : ℕ) : ℝ)⁻¹ =
        ∏ x ∈ P.attach, ((x.1 : ℝ)⁻¹) ^ (n.factorization x.1) := by
      calc
        ((partB n : ℕ) : ℝ)⁻¹ = (∏ p ∈ P, ((p : ℝ) ^ n.factorization p))⁻¹ := by
          unfold partB; rw [𝓖]; simp only [𝒹]
        _ = ∏ p ∈ P, ((p : ℝ)⁻¹) ^ n.factorization p := by
          rw [← 𝓾]
          exact 𝓔 rfl fun _ _ => (inv_pow _ _).symm
        _ = ∏ x ∈ P.attach, ((x.1 : ℝ)⁻¹) ^ (n.factorization x.1) :=
          (𝔯 P (fun p => ((p : ℝ)⁻¹) ^ n.factorization p)).symm
    calc
      ((n : ℝ))⁻¹ = (((n / partB n * partB n : ℕ) : ℝ))⁻¹ := by
        rw [𝓣 (hpartB_dvd n hn)]
      _ = (((n / partB n : ℕ) : ℝ))⁻¹ * ((partB n : ℕ) : ℝ)⁻¹ := by rw [𝔈, mul_inv]
      _ = (((ψ n).1 : ℝ))⁻¹ * ∏ x ∈ P.attach, ((x.1 : ℝ)⁻¹) ^ ((ψ n).2 x.1 x.2) := by rw [hB_inv]
  rw [hval, ← 𝓪 (f := fun y : ℕ × (∀ p ∈ P, ℕ) =>
      ((y.1 : ℝ))⁻¹ * ∏ x ∈ P.attach, ((x.1 : ℝ)⁻¹) ^ (y.2 x.1 x.2)) hψ_inj]
  have hsub : (𝒞 (1 : ℕ) K).image ψ ⊆ S ×ˢ P.pi (fun _ => 𝒦 (K + 1)) := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := 𝓊.mp hy
    exact hψ_mem n hn
  have htot2m : ∏ p ∈ P, ((p : ℝ) / ((p : ℝ) - 1)) ≤ 2 * (m : ℝ) / (m.totient : ℝ) := by
    rw [prod_primeFactors_div_sub_one (2 * m) (by omega)]
    have htot_pos : (0 : ℝ) < (m.totient : ℝ) := by exact_mod_cast 𝔊.mpr hm
    rcases Nat.even_or_odd m with hev | hodd
    · rw [Nat.totient_two_mul_of_even hev]
      push_cast
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (m.totient : ℝ))]
      have hmul : (2 : ℝ) * (m : ℝ) / (m.totient : ℝ) * (2 * (m.totient : ℝ)) = 4 * (m : ℝ) := by
        rw [div_eq_mul_inv]
        calc
          2 * (m : ℝ) * (m.totient : ℝ)⁻¹ * (2 * (m.totient : ℝ))
              = 4 * (m : ℝ) * ((m.totient : ℝ)⁻¹ * (m.totient : ℝ)) := by ring
          _ = 4 * (m : ℝ) := by rw [inv_mul_cancel₀ htot_pos.ne', mul_one]
      rw [hmul]
      linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
    · rw [Nat.totient_two_mul_of_odd hodd]; push_cast; rfl
  calc
    ∑ y ∈ (𝒞 (1 : ℕ) K).image ψ,
        ((y.1 : ℝ))⁻¹ * ∏ x ∈ P.attach, ((x.1 : ℝ)⁻¹) ^ (y.2 x.1 x.2)
        ≤ ∑ y ∈ S ×ˢ P.pi (fun _ => 𝒦 (K + 1)),
            ((y.1 : ℝ))⁻¹ * ∏ x ∈ P.attach, ((x.1 : ℝ)⁻¹) ^ (y.2 x.1 x.2) := 𝒨 hsub
            (fun _ _ _ => mul_nonneg (by positivity) (𝓲 fun _ _ => by positivity))
    _ = (∑ a ∈ S, ((a : ℝ))⁻¹) *
          (∑ f ∈ P.pi (fun _ => 𝒦 (K + 1)),
            ∏ x ∈ P.attach, ((x.1 : ℝ)⁻¹) ^ (f x.1 x.2)) := by
          let values := P.pi (fun _ => 𝒦 (K + 1))
          let weight (f : (p : ℕ) → p ∈ P → ℕ) :=
            ∏ x ∈ P.attach, ((x.1 : ℝ)⁻¹) ^ (f x.1 x.2)
          exact (𝓮 S values (fun a f => (a : ℝ)⁻¹ * weight f)).trans
            (𝓌 S values (fun a => (a : ℝ)⁻¹) weight).symm
    _ = (∑ a ∈ S, ((a : ℝ))⁻¹) *
          (∏ p ∈ P, ∑ e ∈ 𝒦 (K + 1), ((p : ℝ)⁻¹) ^ e) := by
            rw [𝔸 P (fun _ => 𝒦 (K + 1)) (fun p e => ((p : ℝ)⁻¹) ^ e)]
    _ ≤ (∑ a ∈ S, ((a : ℝ))⁻¹) * (∏ p ∈ P, ((p : ℝ) / ((p : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left
            (𝓯 (fun _ _ => 𝓍 fun _ _ => by positivity)
              fun p hp => geom_sum_inv_le ((𝒝 (by omega)).mp hp).1.two_le K)
            (𝓍 fun _ _ => by positivity)
    _ ≤ (∑ a ∈ S, ((a : ℝ))⁻¹) * (2 * (m : ℝ) / (m.totient : ℝ)) :=
          mul_le_mul_of_nonneg_left htot2m (𝓍 fun _ _ => by positivity)

private lemma sieveBigG_lower_bound (m Z : ℕ) (hm : 1 ≤ m) (hZ : 2 ≤ Z) :
    ((m.totient : ℝ) / (m : ℝ)) ^ 2 * (𝒠 (Z : ℝ)) ^ 2 / 1024 ≤
      sieveBigG m (𝒤 (𝒤 (𝒤 Z))) := by
  set z1 := 𝒤 Z
  set z2 := 𝒤 z1
  set z := 𝒤 z2
  set K := 𝒤 z
  have h1 : z + 1 ≤ (K + 1) ^ 2 := 𝔖 (𝓸 z)
  have h2 : z2 + 1 ≤ (K + 1) ^ 4 := by
    calc
      z2 + 1 ≤ (z + 1) ^ 2 := 𝔖 (𝓸 z2)
      _ ≤ ((K + 1) ^ 2) ^ 2 := 𝒶 h1 2
      _ = (K + 1) ^ 4 := by ring
  have h3 : z1 + 1 ≤ (K + 1) ^ 8 := by
    calc
      z1 + 1 ≤ (z2 + 1) ^ 2 := 𝔖 (𝓸 z1)
      _ ≤ ((K + 1) ^ 4) ^ 2 := 𝒶 h2 2
      _ = (K + 1) ^ 8 := by ring
  have h4 : Z ≤ (K + 1) ^ 16 := by
    calc
      Z ≤ (z1 + 1) ^ 2 := le_of_lt (𝓸 Z)
      _ ≤ ((K + 1) ^ 8) ^ 2 := 𝒶 h3 2
      _ = (K + 1) ^ 16 := by ring
  have hlog_Z : 𝒠 (Z : ℝ) ≤ 16 * 𝒠 ((K : ℝ) + 1) := by
    have hZR : (Z : ℝ) ≤ ((K : ℝ) + 1) ^ (16 : ℕ) := by exact_mod_cast h4
    have hle := 𝓇 (by exact_mod_cast (show 0 < Z by omega)) hZR
    rw [𝒾] at hle
    simpa using hle
  set Hc := ∑ a ∈ (𝒞 (1 : ℕ) K).filter (fun a => 𝒧 a (2 * m)), ((a : ℝ))⁻¹
  have hHc_bound : 𝒠 (Z : ℝ) / 16 ≤ Hc * (2 * (m : ℝ) / (m.totient : ℝ)) := by
    linarith [harmonic_ge_log K, harmonic_le_coprime_harmonic_mul_totient m K hm]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have htot_pos : (0 : ℝ) < (m.totient : ℝ) := by exact_mod_cast 𝔊.mpr hm
  have hlog_nonneg : 0 ≤ 𝒠 (Z : ℝ) := 𝔉 (by exact_mod_cast (show 1 ≤ Z by omega))
  have hHc_lb : (m.totient : ℝ) / (m : ℝ) * 𝒠 (Z : ℝ) / 32 ≤ Hc := by
    have hpos : 0 < 2 * (m : ℝ) / (m.totient : ℝ) := by positivity
    have hdiv := (div_le_iff₀ hpos).mpr hHc_bound
    have heq : 𝒠 (Z : ℝ) / 16 / (2 * (m : ℝ) / (m.totient : ℝ)) =
        (m.totient : ℝ) / (m : ℝ) * 𝒠 (Z : ℝ) / 32 := by
      rw [div_eq_mul_inv, inv_div, ← div_div]
      ring
    linarith
  have hsq : ((m.totient : ℝ) / (m : ℝ)) ^ 2 * (𝒠 (Z : ℝ)) ^ 2 / 1024 ≤ Hc ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hHc_lb 2
    linarith [show ((m.totient : ℝ) / (m : ℝ) * 𝒠 (Z : ℝ) / 32) ^ 2 =
        ((m.totient : ℝ) / (m : ℝ)) ^ 2 * (𝒠 (Z : ℝ)) ^ 2 / 1024 by ring]
  exact hsq.trans (sieveBigG_ge_sq_coprime_harmonic m z)

-- ---- Section 4E: Divisor Sum Bound over m <= M ----

private lemma sq_div_totient_le (m : ℕ) (hm : 1 ≤ m) :
    ((m : ℝ) / (m.totient : ℝ)) ^ 2 ≤
      ∑ d ∈ m.divisors.filter Squarefree, (6 : ℝ) ^ d.primeFactors.card / (d : ℝ) := by
  rw [← prod_primeFactors_div_sub_one m hm, ← 𝔃]
  have hstep : ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 ≤
      ∏ p ∈ m.primeFactors, (1 + 6 / (p : ℝ)) := by
    apply 𝓯 (fun _ _ => sq_nonneg _)
    intro p hp
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast ((𝒝 (by omega)).mp hp).1.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    rw [div_pow, div_le_iff₀ (pow_pos hp1_pos 2), one_add_div hp_pos.ne',
      ← mul_div_right_comm, le_div_iff₀ hp_pos]
    have hdiff : ((p : ℝ) + 6) * ((p : ℝ) - 1) ^ 2 - (p : ℝ) ^ 2 * (p : ℝ) =
        (4 * (p : ℝ) - 3) * ((p : ℝ) - 2) := by ring
    nlinarith
  have heq : ∏ p ∈ m.primeFactors, (1 + 6 / (p : ℝ)) =
      ∑ d ∈ m.divisors.filter Squarefree, (6 : ℝ) ^ d.primeFactors.card / (d : ℝ) := by
    rw [𝓚]
    refine 𝓰 (fun t _ => ∏ p ∈ t, p) ?_ ?_ ?_ ?_
    · intro t ht
      rw [𝒪] at ht
      have hpt : ∀ p ∈ t, p.Prime := fun p hp =>
        ((𝒝 (by omega)).mp (ht hp)).1
      exact 𝒜.mpr
        ⟨𝒬.mpr ⟨(𝓫 _ _ _ ht).trans
          (𝓶 m), by omega⟩, squarefree_prod_primes t hpt⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [𝒪] at ht₁ ht₂
      have hp₁ : ∀ p ∈ t₁, p.Prime := fun p hp =>
        ((𝒝 (by omega)).mp (ht₁ hp)).1
      have hp₂ : ∀ p ∈ t₂, p.Prime := fun p hp =>
        ((𝒝 (by omega)).mp (ht₂ hp)).1
      rw [← primeFactors_prod_primes hp₁, ← primeFactors_prod_primes hp₂, heq]
    · intro d hd
      have hd_mem := 𝒜.mp hd
      exact ⟨d.primeFactors,
        𝒪.mpr (𝔭 (𝒬.mp hd_mem.1).1 (by omega)), 𝒱 hd_mem.2⟩
    · intro t ht
      rw [𝒪] at ht
      have hpt : ∀ p ∈ t, p.Prime := fun p hp =>
        ((𝒝 (by omega)).mp (ht hp)).1
      rw [primeFactors_prod_primes hpt, 𝓐, 𝓵, 𝓖]
  exact hstep.trans (le_of_eq heq)

private lemma sum_six_pow_div_sq_le (M : ℕ) :
    ∑ d ∈ (𝒞 (1 : ℕ) M).filter Squarefree,
      (6 : ℝ) ^ d.primeFactors.card / ((d : ℝ) ^ 2) ≤ 64 := by
  set P := (𝒞 (1 : ℕ) M).filter 𝓆
  have h1 : ∑ d ∈ (𝒞 (1 : ℕ) M).filter Squarefree,
      (6 : ℝ) ^ d.primeFactors.card / ((d : ℝ) ^ 2) ≤
      ∏ p ∈ P, (1 + 6 / ((p : ℝ) ^ 2)) := by
    rw [𝓚]
    have hval : ∑ d ∈ (𝒞 (1 : ℕ) M).filter Squarefree,
        (6 : ℝ) ^ d.primeFactors.card / ((d : ℝ) ^ 2) =
        ∑ d ∈ (𝒞 (1 : ℕ) M).filter Squarefree,
          ∏ p ∈ d.primeFactors, (6 / ((p : ℝ) ^ 2)) := 𝒣 rfl fun d hd => by
        rw [𝓐, 𝓵, 𝔃,
          ← 𝓖, 𝒱 (𝒜.mp hd).2]
    rw [hval]
    have hinj : 𝔑 (fun d : ℕ => d.primeFactors)
        ↑((𝒞 (1 : ℕ) M).filter Squarefree) := by
      intro d₁ hd₁ d₂ hd₂ heq
      dsimp only at heq
      rw [← 𝒱 (𝒜.mp hd₁).2,
        ← 𝒱 (𝒜.mp hd₂).2, heq]
    have hsum_img :
        ∑ d ∈ (𝒞 (1 : ℕ) M).filter Squarefree, ∏ p ∈ d.primeFactors, (6 / ((p : ℝ) ^ 2)) =
        ∑ t ∈ ((𝒞 (1 : ℕ) M).filter Squarefree).image (fun d : ℕ => d.primeFactors),
          ∏ p ∈ t, (6 / ((p : ℝ) ^ 2)) :=
      (𝓪 (f := fun t : Finset ℕ => ∏ p ∈ t, (6 / ((p : ℝ) ^ 2))) hinj).symm
    rw [hsum_img]
    apply 𝒨
    · intro t ht
      obtain ⟨d, hd, rfl⟩ := 𝓊.mp ht
      rw [𝒪]
      intro p hp
      have hdI := 𝒡.mp (𝒜.mp hd).1
      have hpp := (𝒝 (by omega)).mp hp
      exact 𝒜.mpr
        ⟨𝒡.mpr ⟨hpp.1.pos, (𝒸 hdI.1 hpp.2).trans hdI.2⟩, hpp.1⟩
    · intro _ _ _; exact 𝓲 fun _ _ => by positivity
  have h2 : ∏ p ∈ P, (1 + 6 / ((p : ℝ) ^ 2)) ≤ (∏ p ∈ P, (1 + 1 / ((p : ℝ) ^ 2))) ^ 6 := by
    rw [← 𝔃]
    apply 𝓯 (fun _ _ => by positivity)
    intro p _
    set x : ℝ := 1 / ((p : ℝ) ^ 2)
    have hx : 0 ≤ x := by dsimp only [x]; positivity
    have hdiff : (1 + x) ^ 6 - (1 + 6 * x) =
        x ^ 2 * (15 + 20 * x + 15 * x ^ 2 + 6 * x ^ 3 + x ^ 4) := by ring
    have hge : 0 ≤ (1 + x) ^ 6 - (1 + 6 * x) := by rw [hdiff]; positivity
    have h6x : 6 / ((p : ℝ) ^ 2) = 6 * x := by dsimp only [x]; ring
    linarith
  have h3 : ∏ p ∈ P, (1 + 1 / ((p : ℝ) ^ 2)) ≤ 2 := by
    rw [𝓚]
    set U := ∏ p ∈ P, p
    have hval : ∑ t ∈ P.powerset, ∏ p ∈ t, (1 / ((p : ℝ) ^ 2)) =
        ∑ t ∈ P.powerset, (1 : ℝ) / (((∏ p ∈ t, p : ℕ) : ℝ) ^ 2) := 𝒣 rfl fun _ _ => by
        rw [𝓐, 𝕤, 𝔃, 𝓖]
    rw [hval]
    have hinj : 𝔑 (fun t : Finset ℕ => ∏ p ∈ t, p) ↑P.powerset := by
      intro t₁ ht₁ t₂ ht₂ heq
      rw [𝒲, 𝒪] at ht₁ ht₂
      dsimp only at heq
      rw [← primeFactors_prod_primes (fun p hp => (𝒜.mp (ht₁ hp)).2),
        ← primeFactors_prod_primes (fun p hp => (𝒜.mp (ht₂ hp)).2), heq]
    rw [← 𝓪 (f := fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) hinj]
    have hsub : P.powerset.image (fun t => ∏ p ∈ t, p) ⊆ 𝒞 (1 : ℕ) U := by
      intro n hn
      obtain ⟨t, ht, rfl⟩ := 𝓊.mp hn
      have hUpos : 0 < U := 𝔄 fun _ hp => (𝒜.mp hp).2.pos
      have hdvd : (∏ p ∈ t, p) ∣ U := 𝓫 _ _ _ (𝒪.mp ht)
      exact 𝒡.mpr ⟨𝓂 hdvd hUpos, 𝒸 hUpos hdvd⟩
    exact (𝒨 hsub (fun _ _ _ => by positivity)).trans
      (sum_inv_sq_Icc_le_two U)
  have h4 : (∏ p ∈ P, (1 + 1 / ((p : ℝ) ^ 2))) ^ 6 ≤ 64 := by
    calc
      (∏ p ∈ P, (1 + 1 / ((p : ℝ) ^ 2))) ^ 6 ≤ (2 : ℝ) ^ 6 :=
        pow_le_pow_left₀ (𝓲 fun _ _ => by positivity) h3 6
      _ = 64 := by norm_num
  exact h1.trans (h2.trans h4)

private lemma sum_sq_div_totient_div_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ 𝒞 (1 : ℕ) M, ((m : ℝ) / (m.totient : ℝ)) ^ 2 / (m : ℝ) ≤
      64 * (1 + 𝒠 (M : ℝ)) := by
  have h1 :
      ∑ m ∈ 𝒞 (1 : ℕ) M, ((m : ℝ) / (m.totient : ℝ)) ^ 2 / (m : ℝ) ≤
      ∑ m ∈ 𝒞 (1 : ℕ) M,
        ∑ d ∈ m.divisors.filter Squarefree,
          (6 : ℝ) ^ d.primeFactors.card / ((d : ℝ) * (m : ℝ)) := by
    apply 𝒴
    intro m hm
    have hdiv := div_le_div_of_nonneg_right (sq_div_totient_le m (𝒡.mp hm).1)
      (𝓏 m)
    rw [𝔜] at hdiv
    exact hdiv.trans (le_of_eq (𝒣 rfl fun _ _ => div_div _ _ _))
  have hswap :
      (∑ m ∈ 𝒞 (1 : ℕ) M,
        ∑ d ∈ m.divisors.filter Squarefree,
          (6 : ℝ) ^ d.primeFactors.card / ((d : ℝ) * (m : ℝ))) =
      ∑ d ∈ (𝒞 (1 : ℕ) M).filter Squarefree,
        ∑ m ∈ (𝒞 (1 : ℕ) M).filter (fun m => d ∣ m),
          (6 : ℝ) ^ d.primeFactors.card / ((d : ℝ) * (m : ℝ)) := by
    apply 𝓹
    intro m d; simp only [𝒜, 𝒡, 𝒬]
    exact ⟨fun ⟨⟨hm1, hmM⟩, ⟨hdm, _⟩, hdsf⟩ =>
        ⟨⟨⟨hm1, hmM⟩, hdm⟩, ⟨𝓂 hdm hm1, (𝒸 hm1 hdm).trans hmM⟩, hdsf⟩,
      fun ⟨⟨⟨hm1, hmM⟩, hdm⟩, _, hdsf⟩ => ⟨⟨hm1, hmM⟩, ⟨hdm, by omega⟩, hdsf⟩⟩
  have hinner : ∀ d ∈ (𝒞 (1 : ℕ) M).filter Squarefree,
      ∑ m ∈ (𝒞 (1 : ℕ) M).filter (fun m => d ∣ m),
        (6 : ℝ) ^ d.primeFactors.card / ((d : ℝ) * (m : ℝ)) ≤
      (6 : ℝ) ^ d.primeFactors.card / ((d : ℝ) ^ 2) * (1 + 𝒠 (M : ℝ)) := by
    intro d hd
    have hdI := 𝒡.mp (𝒜.mp hd).1
    have hbij :
        ∑ m ∈ (𝒞 (1 : ℕ) M).filter (fun m => d ∣ m),
          (6 : ℝ) ^ d.primeFactors.card / ((d : ℝ) * (m : ℝ)) =
        (6 : ℝ) ^ d.primeFactors.card / ((d : ℝ) ^ 2) *
          ∑ k ∈ 𝒞 (1 : ℕ) (M / d), ((k : ℝ))⁻¹ := by
      rw [𝒽]
      refine 𝓰 (fun m _ => m / d) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [𝒜, 𝒡] at hm ⊢
        obtain ⟨⟨hm1, hmM⟩, ⟨k, rfl⟩⟩ := hm
        have hk1 : 1 ≤ k := 𝒩 (fun h0 => by simp [h0] at hm1)
        exact ⟨by rwa [𝓨 k hdI.1], 𝔲 hmM⟩
      · intro m₁ hm₁ m₂ hm₂ heq
        simp only [𝒜] at hm₁ hm₂
        rw [← 𝒥 hm₁.2, ← 𝒥 hm₂.2, heq]
      · intro k hk
        simp only [𝒡] at hk
        exact ⟨d * k, 𝒜.mpr ⟨𝒡.mpr ⟨𝓷 hdI.1 hk.1,
          (𝓉 d hk.2).trans (𝕆 M d)⟩, dvd_mul_right d k⟩, 𝓨 k hdI.1⟩
      · intro m hm
        have hm_eq : (m : ℝ) = (d : ℝ) * ((m / d : ℕ) : ℝ) := by
          exact_mod_cast (𝒥 (𝒜.mp hm).2).symm
        rw [hm_eq, ← mul_assoc, ← sq, ← div_div, div_eq_mul_inv]
    rw [hbij]
    have hharm : ∑ k ∈ 𝒞 (1 : ℕ) (M / d), ((k : ℝ))⁻¹ ≤ 1 + 𝒠 (M : ℝ) :=
      (𝒨 (𝕵 (𝔟 M d))
        (fun _ _ _ => by positivity)).trans (harmonic_le_one_add_log M hM)
    exact mul_le_mul_of_nonneg_left hharm (by positivity)
  have h2 := 𝒴 hinner
  rw [← 𝔌] at h2
  have hlog_nn : 0 ≤ 1 + 𝒠 (M : ℝ) := by
    linarith [𝔉 (by exact_mod_cast hM : (1 : ℝ) ≤ (M : ℝ))]
  exact h1.trans (hswap.le.trans (h2.trans (mul_le_mul_of_nonneg_right (sum_six_pow_div_sq_le M) hlog_nn)))

-- ============================================================================
-- Section 5: Final Assembly
-- ============================================================================

set_option maxHeartbeats 800000 in
theorem exists_smooth_shifted_primes :
    ∀ (T₀ Y₀ K₀ : ℕ), ∃ (T Y W : ℕ) (Q : Finset ℕ),
      T₀ ≤ T ∧ Y₀ ≤ Y ∧ 100 ≤ Y ∧ T ≤ Y ^ 2 ∧
      (Y : ℝ) ≤ (T : ℝ) ^ ((999999 : ℝ) / 1000000) ∧
      0 < W ∧ W ≤ 8 ^ Y ∧
      (∀ q ∈ Q, q.Prime ∧ (T : ℝ) ^ ((1999999 : ℝ) / 2000000) < (q : ℝ) ∧ q ≤ T ∧ (q - 1) ∣ W) ∧
      6 * Y + K₀ + 100 ≤ Q.card := by
  classical
  intro T₀ Y₀ K₀
  set B : ℕ := max (max T₀ (max Y₀ K₀)) 10000000000
  have hB_T0 : T₀ ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
  have hB_Y0 : Y₀ ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hB_K0 : K₀ ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have hB_10 : 10000000000 ≤ B := le_max_right _ _
  have hB1 : 1 ≤ B := by omega
  have hBR : (10000000000 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_10
  have hBpos : (0 : ℝ) < (B : ℝ) := by linarith
  set T : ℕ := B ^ 4000000
  set Y : ℕ := B ^ 3999996
  set W : ℕ := (𝒞 (1 : ℕ) Y).lcm id
  set Q : Finset ℕ := ((𝒞 (1 : ℕ) T).filter 𝓆).filter
    (fun q => B ^ 3999998 < q ∧ (q - 1) ∣ W)
  have hT_ge_B : B ≤ T := by
    calc B = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ 4000000 := 𝒰 hB1 (by omega : 1 ≤ 4000000)
  have hY_ge_B : B ≤ Y := by
    calc B = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ 3999996 := 𝒰 hB1 (by omega : 1 ≤ 3999996)
  have hT100 : 100 ≤ T := by omega
  have hY100 : 100 ≤ Y := by omega
  have hY1 : 1 ≤ Y := by omega
  have hT_le_Y2 : T ≤ Y ^ 2 := by
    have hY2 : Y ^ 2 = B ^ 7999992 := by
      dsimp only [Y]; rw [← pow_mul, show 3999996 * 2 = 7999992 by norm_num]
    rw [hY2]
    exact 𝒰 hB1 (by omega : 4000000 ≤ 7999992)
  have hrpow_Y : (T : ℝ) ^ ((999999 : ℝ) / 1000000) = (Y : ℝ) := by
    dsimp only [T, Y]
    rw [𝒹, ← 𝔫 (𝓏 B)]
    rw [show ((4000000 : ℕ) : ℝ) * ((999999 : ℝ) / 1000000) = ((3999996 : ℕ) : ℝ) by norm_num, 𝔓, ← 𝒹]
  have hrpow_lo : (T : ℝ) ^ ((1999999 : ℝ) / 2000000) = ((B ^ 3999998 : ℕ) : ℝ) := by
    dsimp only [T]
    rw [𝒹, ← 𝔫 (𝓏 B)]
    rw [show ((4000000 : ℕ) : ℝ) * ((1999999 : ℝ) / 2000000) = ((3999998 : ℕ) : ℝ) by norm_num, 𝔓, ← 𝒹]
  have hsqrtY : 𝒤 Y = B ^ 1999998 := by
    have hsq : Y = B ^ 1999998 * B ^ 1999998 := by
      dsimp only [Y]; rw [← pow_add, show 1999998 + 1999998 = 3999996 by norm_num]
    rw [hsq, Nat.sqrt_eq]
  have hlogB_le : 𝒠 (B : ℝ) ≤ (B : ℝ) := by linarith [𝓁 hBpos]
  have hlogB_ge1 : (1 : ℝ) ≤ 𝒠 (B : ℝ) := by
    have h16 : (2 : ℝ) ^ (4 : ℕ) ≤ (B : ℝ) := by
      have : (2 : ℝ) ^ (4 : ℕ) = 16 := by norm_num
      linarith
    have h1 := 𝓇 (by positivity) h16
    rw [𝒾] at h1
    push_cast at h1
    linarith [𝔒]
  have hlogB_pos : 0 < 𝒠 (B : ℝ) := by linarith
  have hlogT_eq : 𝒠 (T : ℝ) = 4000000 * 𝒠 (B : ℝ) := by
    dsimp only [T]; rw [𝒹, 𝒾]; norm_num
  have hlogT_pos : 0 < 𝒠 (T : ℝ) := by rw [hlogT_eq]; positivity
  have hW_pos : 0 < W := lcm_Icc_pos Y
  have hW_le : W ≤ 8 ^ Y := by
    apply lcm_Icc_le_eight_pow hY1
    rw [hsqrtY]
    have hlogY_eq : 𝒠 (Y : ℝ) = 3999996 * 𝒠 (B : ℝ) := by
      dsimp only [Y]; rw [𝒹, 𝒾]; norm_num
    rw [hlogY_eq]
    have hpow_ge : (B : ℝ) ^ (2 : ℕ) ≤ (B : ℝ) ^ (1999998 : ℕ) :=
      pow_le_pow_right₀ (by exact_mod_cast hB1) (by omega)
    have hlog2_ge : (1 / 2 : ℝ) ≤ 𝒠 2 := by linarith [𝔒]
    have h1 : 3999996 * 𝒠 (B : ℝ) ≤ (B : ℝ) ^ (1999998 : ℕ) * 𝒠 2 := by
      have hBsq : 3999996 * (B : ℝ) ≤ (1 / 2 : ℝ) * (B : ℝ) ^ (2 : ℕ) := by nlinarith
      calc
        3999996 * 𝒠 (B : ℝ) ≤ 3999996 * (B : ℝ) := by linarith
        _ ≤ (1 / 2 : ℝ) * (B : ℝ) ^ (2 : ℕ) := hBsq
        _ ≤ (1 / 2 : ℝ) * (B : ℝ) ^ (1999998 : ℕ) := by nlinarith
        _ ≤ 𝒠 2 * (B : ℝ) ^ (1999998 : ℕ) :=
          mul_le_mul_of_nonneg_right hlog2_ge (by positivity)
        _ = (B : ℝ) ^ (1999998 : ℕ) * 𝒠 2 := mul_comm _ _
    have hY_mul : (Y : ℝ) = ((B ^ 1999998 : ℕ) : ℝ) * ((B ^ 1999998 : ℕ) : ℝ) := by
      dsimp only [Y]; push_cast; rw [← pow_add, show 1999998 + 1999998 = 3999996 by norm_num]
    rw [hY_mul]; push_cast at h1 ⊢
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  refine ⟨T, Y, W, Q, hB_T0.trans hT_ge_B, hB_Y0.trans hY_ge_B, hY100, hT_le_Y2,
    le_of_eq hrpow_Y.symm, hW_pos, hW_le, ?_, ?_⟩
  · intro q hq
    simp only [Q, 𝒜, 𝒡] at hq
    refine ⟨hq.1.2, ?_, hq.1.1.2, hq.2.2⟩
    rw [hrpow_lo]; exact_mod_cast hq.2.1
  · set P_all := (𝒞 (1 : ℕ) T).filter 𝓆
    set BadSmall := 𝒞 (1 : ℕ) (B ^ 3999998)
    set BadPP := (𝒞 (2 : ℕ) T).filter
      (fun q => ∃ r, r.Prime ∧ r ≤ Y ∧ Y < r ^ ((q - 1).factorization r))
    set M := B ^ 4
    set BadLarge := (𝒞 (1 : ℕ) M).biUnion (fun m =>
      ((𝒞 (1 : ℕ) (T / m)).filter (fun r => r.Prime ∧ (m * r + 1).Prime)).image
        (fun r => m * r + 1))
    have hT_eq_MY : T = M * Y := by
      dsimp only [T, M, Y]; rw [← pow_add, show 4 + 3999996 = 4000000 by norm_num]
    have hcover : P_all ⊆ Q ∪ BadSmall ∪ BadPP ∪ BadLarge := by
      intro q hq
      have hqI := 𝒡.mp (𝒜.mp hq).1
      have hqp : q.Prime := (𝒜.mp hq).2
      have hq2 : 2 ≤ q := hqp.two_le
      by_cases hq_sm : q ≤ B ^ 3999998
      · exact 𝒼 _ (𝒼 _ (𝓒 _
          (𝒡.mpr ⟨hqI.1, hq_sm⟩)))
      · by_cases hqW : (q - 1) ∣ W
        · exact 𝒼 _ (𝒼 _ (𝒼 _
            (𝒜.mpr ⟨hq, by omega, hqW⟩)))
        · have hq1_ne : q - 1 ≠ 0 := by omega
          have hex : ∃ r ∈ (q - 1).primeFactors, Y < r ^ ((q - 1).factorization r) := by
            by_contra hall
            push_neg at hall
            apply hqW
            rw [𝓄 hq1_ne]
            apply prod_dvd_of_pairwise_coprime
            · intro p hp r hr hpr
              have hpp := ((𝒝 hq1_ne).mp hp).1
              have hrr := ((𝒝 hq1_ne).mp hr).1
              exact ((𝓥 hpp hrr).mpr hpr).pow _ _
            · intro r hr
              have hrr := ((𝒝 hq1_ne).mp hr).1
              exact 𝕭 (𝒡.mpr ⟨𝕍 hrr.pos, hall r hr⟩)
          obtain ⟨r, hr_pf, hr_gt⟩ := hex
          have hrr := (𝒝 hq1_ne).mp hr_pf
          by_cases hrY : r ≤ Y
          · exact 𝒼 _ (𝓒 _
              (𝒜.mpr ⟨𝒡.mpr ⟨hq2, hqI.2⟩, r, hrr.1, hrY, hr_gt⟩))
          · apply 𝓒
            rw [𝓠]
            set m := (q - 1) / r
            have hmr : m * r = q - 1 := 𝓣 hrr.2
            have hm1 : 1 ≤ m := 𝒩 (fun h0 => by rw [h0, zero_mul] at hmr; omega)
            have hm_le : m ≤ M := by
              have hlt : m * Y < M * Y := calc
                m * Y < m * r := Nat.mul_lt_mul_of_pos_left (by omega) hm1
                _ = q - 1 := hmr
                _ < T := by omega
                _ = M * Y := hT_eq_MY
              exact le_of_lt (Nat.lt_of_mul_lt_mul_right hlt)
            have hr_le : r ≤ T / m := (𝓃 hm1).mpr (by rw [mul_comm, hmr]; omega)
            have hq_eq : m * r + 1 = q := by omega
            refine ⟨m, 𝒡.mpr ⟨hm1, hm_le⟩, 𝓊.mpr ⟨r, ?_, hq_eq⟩⟩
            exact 𝒜.mpr
              ⟨𝒡.mpr ⟨hrr.1.pos, hr_le⟩, hrr.1, hq_eq.symm ▸ hqp⟩
    have hcard_cover : P_all.card ≤ Q.card + BadSmall.card + BadPP.card + BadLarge.card := by
      have h1 := 𝓈 hcover
      have h2 := 𝓎 (Q ∪ BadSmall ∪ BadPP) BadLarge
      have h3 := 𝓎 (Q ∪ BadSmall) BadPP
      have h4 := 𝓎 Q BadSmall
      omega
    have hPall_lb : (1 / 3 : ℝ) * (T : ℝ) / 𝒠 (T : ℝ) ≤ (P_all.card : ℝ) :=
      prime_count_lower_bound T hT100
    have hBadSmall_ub : (BadSmall.card : ℝ) ≤ (B : ℝ) ^ (3999998 : ℕ) := by
      have : BadSmall.card = B ^ 3999998 := by simp [BadSmall]
      rw [this]; push_cast; rfl
    have hBadPP_ub : (BadPP.card : ℝ) ≤ 2 * (B : ℝ) ^ (2000002 : ℕ) := by
      have hpp := higher_prime_power_tail_bound T Y hY1
      have hdivY : T / Y = B ^ 4 := by rw [hT_eq_MY, 𝔶 M hY1]
      rw [hsqrtY, hdivY] at hpp
      have h1 : (T : ℝ) / ((B ^ 1999998 : ℕ) : ℝ) = (B : ℝ) ^ (2000002 : ℕ) := by
        dsimp only [T]; push_cast
        rw [div_eq_iff (pow_ne_zero _ hBpos.ne'), ← pow_add,
          show 2000002 + 1999998 = 4000000 by norm_num]
      have h2 : ((B ^ 1999998 * B ^ 4 : ℕ) : ℝ) = (B : ℝ) ^ (2000002 : ℕ) := by
        push_cast; rw [← pow_add, show 1999998 + 4 = 2000002 by norm_num]
      rw [h1, h2] at hpp
      linarith
    have hBadLarge_ub : (BadLarge.card : ℝ) ≤
        (1 / 10 : ℝ) * (T : ℝ) / 𝒠 (T : ℝ) + 2 * (B : ℝ) ^ (2000004 : ℕ) := by
      have hbi : (BadLarge.card : ℝ) ≤
          ∑ m ∈ 𝒞 (1 : ℕ) M,
            (((𝒞 (1 : ℕ) (T / m)).filter (fun r => r.Prime ∧ (m * r + 1).Prime)).card : ℝ) := by
        have hnat : BadLarge.card ≤ ∑ m ∈ 𝒞 (1 : ℕ) M,
            ((𝒞 (1 : ℕ) (T / m)).filter (fun r => r.Prime ∧ (m * r + 1).Prime)).card :=
          𝔁.trans (𝒴 fun _ _ => 𝔨)
        exact_mod_cast hnat
      have hterm : ∀ m ∈ 𝒞 (1 : ℕ) M,
          (((𝒞 (1 : ℕ) (T / m)).filter (fun r => r.Prime ∧ (m * r + 1).Prime)).card : ℝ) ≤
            1024 * (T : ℝ) / ((3999996 * 𝒠 (B : ℝ)) ^ 2) *
              (((m : ℝ) / (m.totient : ℝ)) ^ 2 / (m : ℝ)) + 2 * (B : ℝ) ^ (2000000 : ℕ) := by
        intro m hm
        have hmI := 𝒡.mp hm
        set Z := T / m
        set z := 𝒤 (𝒤 (𝒤 Z))
        have hYZ : Y ≤ Z := (𝓃 hmI.1).mpr
          (by rw [mul_comm, hT_eq_MY]; exact 𝒭 Y hmI.2)
        have hZ2 : 2 ≤ Z := by omega
        have hz1 : 1 ≤ z := 𝔕.mpr (𝔕.mpr (𝔕.mpr (by omega)))
        have hsieve := selberg_prime_pair_bound m Z z hmI.1 hz1
        have hGlb := sieveBigG_lower_bound m Z hmI.1 hZ2
        have hGpos : 0 < sieveBigG m z := sieveBigG_pos hz1
        have hz8_le : z ^ 8 ≤ T := by
          have ha : z ^ 2 ≤ 𝒤 (𝒤 Z) := 𝔩 _
          have h1 : z ^ 4 ≤ 𝒤 Z := calc
            z ^ 4 = (z ^ 2) ^ 2 := by ring
            _ ≤ (𝒤 (𝒤 Z)) ^ 2 := 𝒶 ha 2
            _ ≤ 𝒤 Z := 𝔩 _
          have h2 : z ^ 8 ≤ Z := calc
            z ^ 8 = (z ^ 4) ^ 2 := by ring
            _ ≤ (𝒤 Z) ^ 2 := 𝒶 h1 2
            _ ≤ Z := 𝔩 _
          exact h2.trans (𝔟 T m)
        have hz_le : z ≤ B ^ 500000 := by
          have hT8 : T = (B ^ 500000) ^ 8 := by
            dsimp only [T]; rw [← pow_mul, show 500000 * 8 = 4000000 by norm_num]
          rw [hT8] at hz8_le
          by_contra hgt
          have := Nat.pow_lt_pow_left (show B ^ 500000 < z by omega) (by decide : 8 ≠ 0)
          omega
        have hzR_le : (z : ℝ) ≤ (B : ℝ) ^ (500000 : ℕ) := by exact_mod_cast hz_le
        have hz_err : (z : ℝ) + (z : ℝ) ^ 4 ≤ 2 * (B : ℝ) ^ (2000000 : ℕ) := by
          have hz4 : (z : ℝ) ^ 4 ≤ (B : ℝ) ^ (2000000 : ℕ) := calc
            (z : ℝ) ^ 4 ≤ ((B : ℝ) ^ (500000 : ℕ)) ^ 4 :=
              pow_le_pow_left₀ (𝓏 z) hzR_le 4
            _ = (B : ℝ) ^ (2000000 : ℕ) := by
              rw [← pow_mul, show 500000 * 4 = 2000000 by norm_num]
          have hz1_le : (z : ℝ) ≤ (B : ℝ) ^ (2000000 : ℕ) :=
            hzR_le.trans (pow_le_pow_right₀ (by exact_mod_cast hB1) (by omega))
          linarith
        have hlogZ_ge : 3999996 * 𝒠 (B : ℝ) ≤ 𝒠 (Z : ℝ) := by
          have hlogY : 𝒠 (Y : ℝ) = 3999996 * 𝒠 (B : ℝ) := by
            dsimp only [Y]; rw [𝒹, 𝒾]; norm_num
          rw [← hlogY]
          exact 𝓇 (by exact_mod_cast hY1) (by exact_mod_cast hYZ)
        have hZ_le_Tm : (Z : ℝ) ≤ (T : ℝ) / (m : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast hmI.1)]
          exact_mod_cast 𝓱 T m
        have hmain_m : (Z : ℝ) / sieveBigG m z ≤
            1024 * (T : ℝ) / ((3999996 * 𝒠 (B : ℝ)) ^ 2) *
              (((m : ℝ) / (m.totient : ℝ)) ^ 2 / (m : ℝ)) := by
          have htot_pos : (0 : ℝ) < (m.totient : ℝ) := by exact_mod_cast 𝔊.mpr hmI.1
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmI.1
          have hlog_lb_pos : 0 < 3999996 * 𝒠 (B : ℝ) := by positivity
          have hGlb' : ((m.totient : ℝ) / (m : ℝ)) ^ 2 * (3999996 * 𝒠 (B : ℝ)) ^ 2 / 1024 ≤
              sieveBigG m z := by
            have hsq := pow_le_pow_left₀ hlog_lb_pos.le hlogZ_ge 2
            have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg ((m.totient : ℝ) / (m : ℝ)))
            exact (div_le_div_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 1024)).trans hGlb
          set D := ((m.totient : ℝ) / (m : ℝ)) ^ 2 * (3999996 * 𝒠 (B : ℝ)) ^ 2 / 1024
          have hD_pos : 0 < D := by dsimp only [D]; positivity
          have hZ_div : (Z : ℝ) / sieveBigG m z ≤ (T : ℝ) / (m : ℝ) / D := by
            rw [div_le_iff₀ hGpos]
            have h1 : (Z : ℝ) ≤ (T : ℝ) / (m : ℝ) / D * D := by
              rw [div_mul_cancel₀ _ hD_pos.ne']; exact hZ_le_Tm
            exact h1.trans (mul_le_mul_of_nonneg_left hGlb' (by positivity))
          have hD_eq : (T : ℝ) / (m : ℝ) / D =
              1024 * (T : ℝ) / ((3999996 * 𝒠 (B : ℝ)) ^ 2) *
                (((m : ℝ) / (m.totient : ℝ)) ^ 2 / (m : ℝ)) := by
            rw [div_eq_iff hD_pos.ne']
            dsimp only [D]
            have h1 : ((m : ℝ) / (m.totient : ℝ)) ^ 2 * ((m.totient : ℝ) / (m : ℝ)) ^ 2 = 1 := by
              rw [← mul_pow]
              have : (m : ℝ) / (m.totient : ℝ) * ((m.totient : ℝ) / (m : ℝ)) = 1 := by
                rw [div_mul_div_comm, mul_comm (m : ℝ), div_self (mul_ne_zero htot_pos.ne' hm_pos.ne')]
              rw [this, one_pow]
            have h2 : ((3999996 * 𝒠 (B : ℝ)) ^ 2)⁻¹ * (3999996 * 𝒠 (B : ℝ)) ^ 2 = 1 :=
              inv_mul_cancel₀ (pow_ne_zero 2 hlog_lb_pos.ne')
            calc
              (T : ℝ) / (m : ℝ)
                  = (T : ℝ) / (m : ℝ) * 1 * 1 := by ring
              _ = (T : ℝ) / (m : ℝ) *
                    (((m : ℝ) / (m.totient : ℝ)) ^ 2 * ((m.totient : ℝ) / (m : ℝ)) ^ 2) *
                    (((3999996 * 𝒠 (B : ℝ)) ^ 2)⁻¹ * (3999996 * 𝒠 (B : ℝ)) ^ 2) := by
                  rw [h1, h2]
              _ = 1024 * (T : ℝ) / (3999996 * 𝒠 (B : ℝ)) ^ 2 *
                    (((m : ℝ) / (m.totient : ℝ)) ^ 2 / (m : ℝ)) *
                    (((m.totient : ℝ) / (m : ℝ)) ^ 2 * (3999996 * 𝒠 (B : ℝ)) ^ 2 / 1024) := by
                  rw [div_eq_mul_inv (1024 * (T : ℝ))]; ring
          linarith
        linarith
      have hsum_le := hbi.trans (𝒴 hterm)
      rw [𝔀, ← 𝒽] at hsum_le
      have herr_sum : ∑ _m ∈ 𝒞 (1 : ℕ) M, (2 * (B : ℝ) ^ (2000000 : ℕ)) =
          2 * (B : ℝ) ^ (2000004 : ℕ) := by
        simp only [𝔵, 𝕌, Nat.add_sub_cancel, nsmul_eq_mul]
        dsimp only [M]; push_cast
        calc
          (B : ℝ) ^ (4 : ℕ) * (2 * (B : ℝ) ^ (2000000 : ℕ))
              = 2 * ((B : ℝ) ^ (4 : ℕ) * (B : ℝ) ^ (2000000 : ℕ)) := by ring
          _ = 2 * (B : ℝ) ^ (2000004 : ℕ) := by
              rw [← pow_add, show 4 + 2000000 = 2000004 by norm_num]
      rw [herr_sum] at hsum_le
      have hlogM : 1 + 𝒠 (M : ℝ) ≤ 5 * 𝒠 (B : ℝ) := by
        dsimp only [M]; rw [𝒹, 𝒾]; push_cast; linarith
      have hmain_bound :
          1024 * (T : ℝ) / ((3999996 * 𝒠 (B : ℝ)) ^ 2) *
            (∑ m ∈ 𝒞 (1 : ℕ) M, ((m : ℝ) / (m.totient : ℝ)) ^ 2 / (m : ℝ)) ≤
          (1 / 10 : ℝ) * (T : ℝ) / 𝒠 (T : ℝ) := by
        have hstep1 := mul_le_mul_of_nonneg_left
          ((sum_sq_div_totient_div_le M (𝕄 4 B hB1)).trans
            (mul_le_mul_of_nonneg_left hlogM (by norm_num)))
          (show 0 ≤ 1024 * (T : ℝ) / ((3999996 * 𝒠 (B : ℝ)) ^ 2) by positivity)
        have hstep2 : 1024 * (T : ℝ) / ((3999996 * 𝒠 (B : ℝ)) ^ 2) *
            (64 * (5 * 𝒠 (B : ℝ))) =
            ((1024 * 64 * 5 * 4000000 : ℝ) / (3999996 : ℝ) ^ 2) *
              ((T : ℝ) / (4000000 * 𝒠 (B : ℝ))) := by
          have hden1 : (3999996 * 𝒠 (B : ℝ)) ^ 2 ≠ 0 :=
            (show (0 : ℝ) < (3999996 * 𝒠 (B : ℝ)) ^ 2 by positivity).ne'
          have hden2 : (3999996 : ℝ) ^ 2 * (4000000 * 𝒠 (B : ℝ)) ≠ 0 :=
            (show (0 : ℝ) < (3999996 : ℝ) ^ 2 * (4000000 * 𝒠 (B : ℝ)) by positivity).ne'
          rw [div_mul_eq_mul_div, div_mul_div_comm, div_eq_div_iff hden1 hden2]
          ring
        have hstep3 : ((1024 * 64 * 5 * 4000000 : ℝ) / (3999996 : ℝ) ^ 2) *
            ((T : ℝ) / (4000000 * 𝒠 (B : ℝ))) ≤
            (1 / 10 : ℝ) * ((T : ℝ) / (4000000 * 𝒠 (B : ℝ))) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        have hstep4 : (1 / 10 : ℝ) * ((T : ℝ) / (4000000 * 𝒠 (B : ℝ))) =
            (1 / 10 : ℝ) * (T : ℝ) / 𝒠 (T : ℝ) := by
          rw [hlogT_eq, mul_div_assoc]
        exact hstep1.trans (hstep2.le.trans (hstep3.trans hstep4.le))
      exact hsum_le.trans (add_le_add_left hmain_bound _)
    have hpow_2000002 : (B : ℝ) ^ (2000002 : ℕ) ≤ (B : ℝ) ^ (3999998 : ℕ) :=
      pow_le_pow_right₀ (by exact_mod_cast hB1) (by omega)
    have hpow_2000004 : (B : ℝ) ^ (2000004 : ℕ) ≤ (B : ℝ) ^ (3999998 : ℕ) :=
      pow_le_pow_right₀ (by exact_mod_cast hB1) (by omega)
    have hfive_le : 5 * (B : ℝ) ^ (3999998 : ℕ) ≤ (1 / 10 : ℝ) * (T : ℝ) / 𝒠 (T : ℝ) := by
      rw [le_div_iff₀ hlogT_pos, hlogT_eq]
      have hT_pow : (T : ℝ) = (B : ℝ) ^ (3999998 : ℕ) * (B : ℝ) ^ (2 : ℕ) := by
        dsimp only [T]; push_cast; rw [← pow_add, show 3999998 + 2 = 4000000 by norm_num]
      rw [hT_pow]
      have h1 : 5 * (B : ℝ) ^ (3999998 : ℕ) * (4000000 * 𝒠 (B : ℝ)) ≤
          (B : ℝ) ^ (3999998 : ℕ) * (20000000 * (B : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left
          (show 20000000 * 𝒠 (B : ℝ) ≤ 20000000 * (B : ℝ) by linarith)
          (show (0 : ℝ) ≤ (B : ℝ) ^ (3999998 : ℕ) by positivity)
        have heq : 5 * (B : ℝ) ^ (3999998 : ℕ) * (4000000 * 𝒠 (B : ℝ)) =
            (B : ℝ) ^ (3999998 : ℕ) * (20000000 * 𝒠 (B : ℝ)) := by ring
        rwa [heq]
      have h2 : 20000000 * (B : ℝ) ≤ (1 / 10 : ℝ) * (B : ℝ) ^ (2 : ℕ) := by nlinarith
      have h3 : (B : ℝ) ^ (3999998 : ℕ) * (20000000 * (B : ℝ)) ≤
          (B : ℝ) ^ (3999998 : ℕ) * ((1 / 10 : ℝ) * (B : ℝ) ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have hrhs : (B : ℝ) ^ (3999998 : ℕ) * ((1 / 10 : ℝ) * (B : ℝ) ^ (2 : ℕ)) =
          (1 / 10 : ℝ) * ((B : ℝ) ^ (3999998 : ℕ) * (B : ℝ) ^ (2 : ℕ)) := by ring
      linarith
    have hQ_lb : 5 * (B : ℝ) ^ (3999998 : ℕ) ≤ (Q.card : ℝ) := by
      have hcoverR : (P_all.card : ℝ) ≤
          (Q.card : ℝ) + (BadSmall.card : ℝ) + (BadPP.card : ℝ) + (BadLarge.card : ℝ) := by
        exact_mod_cast hcard_cover
      rw [mul_div_assoc] at hPall_lb hBadLarge_ub hfive_le
      have hBpow_nn : (0 : ℝ) ≤ (B : ℝ) ^ (3999998 : ℕ) := by positivity
      linarith
    have htarget_le : ((6 * Y + K₀ + 100 : ℕ) : ℝ) ≤ 5 * (B : ℝ) ^ (3999998 : ℕ) := by
      have hK_le : K₀ ≤ Y := hB_K0.trans hY_ge_B
      have hsum_nat : 6 * Y + K₀ + 100 ≤ 8 * Y := by omega
      have h8_le : 8 * Y ≤ 5 * B ^ 3999998 := by
        have hB2_eq : B ^ 3999998 = Y * B ^ 2 := by
          dsimp only [Y]; rw [← pow_add, show 3999996 + 2 = 3999998 by norm_num]
        rw [hB2_eq]
        have hB2_ge : 8 ≤ 5 * B ^ 2 := by nlinarith
        calc
          8 * Y ≤ (5 * B ^ 2) * Y := 𝒭 _ hB2_ge
          _ = 5 * (Y * B ^ 2) := by ring
      exact_mod_cast hsum_nat.trans h8_le
    exact_mod_cast htarget_le.trans hQ_lb



private lemma lt_two_pow_self : ∀ n : ℕ, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := lt_two_pow_self n
      rw [pow_succ]
      omega

private lemma pow_five_le_eight_pow_add_three : ∀ k : ℕ, (k + 3) ^ 5 ≤ 8 ^ (k + 3)
  | 0 => by decide
  | k + 1 => by
      have ih := pow_five_le_eight_pow_add_three k
      set m : ℕ := k + 3
      have hm : 3 ≤ m := by omega
      have h1 : 1 ≤ m ^ 5 :=
        le_trans (by decide : 1 ≤ 3 ^ 5) (𝒶 hm 5)
      have h2 : 5 * m ≤ m ^ 5 := by
        calc
          5 * m ≤ m ^ 4 * m := 𝒭 m
              (le_trans (by decide : 5 ≤ 3 ^ 4) (𝒶 hm 4))
          _ = m ^ 5 := by ring
      have h3 : 10 * m ^ 2 ≤ m ^ 5 := by
        calc
          10 * m ^ 2 ≤ m ^ 3 * m ^ 2 := 𝒭 (m ^ 2)
              (le_trans (by decide : 10 ≤ 3 ^ 3) (𝒶 hm 3))
          _ = m ^ 5 := by ring
      have h4 : 10 * m ^ 3 ≤ 2 * m ^ 5 := by
        have hm2 : 9 ≤ m ^ 2 :=
          le_trans (by decide : 9 ≤ 3 ^ 2) (𝒶 hm 2)
        calc
          10 * m ^ 3 ≤ (2 * m ^ 2) * m ^ 3 := 𝒭 (m ^ 3) (by omega)
          _ = 2 * m ^ 5 := by ring
      have h5 : 5 * m ^ 4 ≤ 2 * m ^ 5 := by
        calc
          5 * m ^ 4 ≤ (2 * m) * m ^ 4 := 𝒭 (m ^ 4) (by omega)
          _ = 2 * m ^ 5 := by ring
      have hexp : (m + 1) ^ 5 = m ^ 5 + 5 * m ^ 4 + 10 * m ^ 3 + 10 * m ^ 2 + 5 * m + 1 := by
        ring
      have hstep : (m + 1) ^ 5 ≤ 8 * m ^ 5 := by omega
      have hmeq : k + 1 + 3 = m + 1 := by omega
      rw [hmeq]
      calc
        (m + 1) ^ 5 ≤ 8 * m ^ 5 := hstep
        _ ≤ 8 * 8 ^ m := 𝓉 8 ih
        _ = 8 ^ (m + 1) := (pow_succ' 8 m).symm

private lemma pow_five_le_eight_pow (n : ℕ) : n ^ 5 ≤ 8 ^ n := by
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | k + 3 => exact pow_five_le_eight_pow_add_three k

private lemma modEq_prod_primes {a b : ℕ} {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) (hmod : ∀ q ∈ S, a ≡ b [MOD q]) :
    a ≡ b [MOD ∏ q ∈ S, q] := by
  revert hS hmod
  refine 𝓛 S ?_ ?_
  · intro _ _
    simp [Nat.ModEq, Nat.mod_one]
  · intro p s hp ih hS hmod
    have hp_prime : p.Prime := hS p (𝓀 p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (𝒵 hq)
    have hcop : 𝒧 p (∏ q ∈ s, q) := by
      rw [𝓙]
      intro q hq
      have hne : p ≠ q := fun heq => hp (heq ▸ hq)
      exact (𝓥 hp_prime (hs_prime q hq)).mpr hne
    rw [𝓜 hp]
    exact (𝔔 hcop).mp
      ⟨hmod p (𝓀 p s),
        ih hs_prime (fun q hq => hmod q (𝒵 hq))⟩

private lemma exponent_zmod_units_dvd {Q₀ : Finset ℕ} {W : ℕ}
    (hQ₀ : ∀ q ∈ Q₀, q.Prime ∧ (q - 1) ∣ W) :
    0 < 𝒢 (ZMod (∏ q ∈ Q₀, q))ˣ ∧
      𝒢 (ZMod (∏ q ∈ Q₀, q))ˣ ∣ W := by
  set L : ℕ := ∏ q ∈ Q₀, q
  have hQ₀_prime : ∀ q ∈ Q₀, q.Prime := fun q hq => (hQ₀ q hq).1
  have hL_pos : 0 < L := prod_primes_pos hQ₀_prime
  haveI : NeZero L := ⟨hL_pos.ne'⟩
  refine ⟨𝒩 𝕔, ?_⟩
  rw [𝕕]
  intro u
  apply Units.ext
  change ((u ^ W : (ZMod L)ˣ) : ZMod L) = ((1 : (ZMod L)ˣ) : ZMod L)
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  set a : ℕ := (u : ZMod L).val
  have ha_cast : (a : ZMod L) = (u : ZMod L) := 𝔪 (u : ZMod L)
  rw [← ha_cast, ← 𝒹, ← 𝔇, 𝕺]
  refine modEq_prod_primes hQ₀_prime ?_
  intro q hq
  have hcopL : 𝒧 a (∏ r ∈ Q₀, r) := 𝕹 u
  have hcopq : 𝒧 a q := (𝓙.mp hcopL) q hq
  have hflt : a ^ (q - 1) ≡ 1 [MOD q] :=
    Nat.ModEq.pow_card_sub_one_eq_one (hQ₀ q hq).1 hcopq
  obtain ⟨k, hk⟩ := (hQ₀ q hq).2
  rw [hk, pow_mul]
  have hpow := Nat.ModEq.pow k hflt
  rw [one_pow] at hpow
  exact hpow

private lemma card_zmod_units_bounds {L : ℕ} (hL : 0 < L) :
    0 < 𝒻 (ZMod L)ˣ ∧
      𝒢 (ZMod L)ˣ ≤ 𝒻 (ZMod L)ˣ ∧
      𝒻 (ZMod L)ˣ ≤ L := by
  haveI : NeZero L := ⟨hL.ne'⟩
  have hphi_pos : 0 < 𝒻 (ZMod L)ˣ := Nat.card_pos_iff.mpr ⟨⟨1⟩, inferInstance⟩
  refine ⟨hphi_pos, 𝒸 hphi_pos (Group.exponent_dvd_nat_card (G := (ZMod L)ˣ)), ?_⟩
  exact (Nat.card_le_card_of_injective (Units.val : (ZMod L)ˣ → ZMod L)
    Units.val_injective).trans_eq (Nat.card_zmod L)

theorem H1_of_smooth_shifted_primes
    (hsmooth : ∀ (T₀ Y₀ K₀ : ℕ), ∃ (T Y W : ℕ) (Q : Finset ℕ),
      T₀ ≤ T ∧ Y₀ ≤ Y ∧ 100 ≤ Y ∧ T ≤ Y ^ 2 ∧
      (Y : ℝ) ≤ (T : ℝ) ^ ((999999 : ℝ) / 1000000) ∧
      0 < W ∧ W ≤ 8 ^ Y ∧
      (∀ q ∈ Q, q.Prime ∧ (T : ℝ) ^ ((1999999 : ℝ) / 2000000) < (q : ℝ) ∧ q ≤ T ∧ (q - 1) ∣ W) ∧
      6 * Y + K₀ + 100 ≤ Q.card) :
    OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R1.H1 := by
  intro M X₀ K c ε hc hε E hE
  let T₀ : ℕ := 𝓳 ((7 / ε) ^ (2000000 : ℕ)) + 100
  let Y₀ : ℕ := max (max (K + 100) (M + X₀ + 10)) (𝓳 (10000 / c) + 100)
  obtain ⟨T, Y, W, Q, hT₀_le, hY₀_le, hY100, hT_le_Y2, hY_rpow, hW_pos, hW_le, hQ, hQ_card⟩ :=
    hsmooth T₀ Y₀ K
  have hK_le_Y : K + 100 ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hY₀_le
  have hMX₀_le_Y : M + X₀ + 10 ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hY₀_le
  have hceil_c_le_Y : 𝓳 (10000 / c) + 100 ≤ Y := le_trans (le_max_right _ _) hY₀_le
  have h10000_le_cY : (10000 : ℝ) ≤ c * (Y : ℝ) := by
    have h1 : 10000 / c ≤ (𝓳 (10000 / c) : ℝ) := 𝕎 _
    have h2 : (𝓳 (10000 / c) : ℝ) ≤ (Y : ℝ) :=
      𝓅.mpr (show 𝓳 (10000 / c) ≤ Y by omega)
    have h3 : 10000 / c ≤ (Y : ℝ) := le_trans h1 h2
    have h4 : (10000 : ℝ) ≤ (Y : ℝ) * c := (div_le_iff₀ hc).mp h3
    rwa [mul_comm] at h4
  have hY_pos : 0 < Y := by omega
  have hY_pos_real : (0 : ℝ) < (Y : ℝ) := 𝔆.mpr hY_pos
  have hY_ge_one_real : (1 : ℝ) ≤ (Y : ℝ) := by
    rw [← 𝔇]
    exact 𝓅.mpr (show 1 ≤ Y by omega)
  have hT_pos : (0 : ℝ) < (T : ℝ) := 𝔆.mpr (by omega)
  let m : ℕ := 6 * Y + K + 100
  have hm_le_7Y : m ≤ 7 * Y := by omega
  have hQ_card_m : m ≤ Q.card := hQ_card
  obtain ⟨Q₀, hQ₀_sub, hQ₀_card⟩ := 𝔚 hQ_card_m
  have hQ₀_prop : ∀ q ∈ Q₀,
      q.Prime ∧ (T : ℝ) ^ ((1999999 : ℝ) / 2000000) < (q : ℝ) ∧ q ≤ T ∧ (q - 1) ∣ W :=
    fun q hq => hQ q (hQ₀_sub hq)
  have hQ₀_prime : ∀ q ∈ Q₀, q.Prime := fun q hq => (hQ₀_prop q hq).1
  let L : ℕ := ∏ q ∈ Q₀, q
  let X : ℕ := L ^ 3 + 1
  have hL_pos : 0 < L := prod_primes_pos hQ₀_prime
  have hL_pos_real : (0 : ℝ) < (L : ℝ) := 𝔆.mpr hL_pos
  have hL_pf : L.primeFactors = Q₀ := primeFactors_prod_primes hQ₀_prime
  have h2pow_le_L : 2 ^ m ≤ L := by
    calc
      2 ^ m = 2 ^ Q₀.card := by rw [hQ₀_card]
      _ ≤ ∏ q ∈ Q₀, q := 𝕥 Q₀ (fun q => q) 2 (fun q hq => (hQ₀_prime q hq).two_le)
      _ = L := rfl
  have hY_lt_L : Y < L := by
    calc
      Y < 2 ^ Y := lt_two_pow_self Y
      _ ≤ 2 ^ m := 𝒰 (by decide : 0 < 2) (by omega)
      _ ≤ L := h2pow_le_L
  have hM_lt_L : M < L := by omega
  have hL_le_L3 : L ≤ L ^ 3 := by
    have hL2_ge_one : 1 ≤ L ^ 2 := by
      rw [pow_two]
      exact 𝓷 hL_pos hL_pos
    calc
      L = L * 1 := by ring
      _ ≤ L * L ^ 2 := 𝓉 L hL2_ge_one
      _ = L ^ 3 := by ring
  have hX₀_le_X : X₀ ≤ X := by omega
  have h1_le_X : 1 ≤ X := by omega
  have hL_ge_2 : 2 ≤ L := by omega
  have h8pow_le_L : 8 ^ Y ≤ L := by
    have h8eq : (8 : ℕ) = 2 ^ 3 := by decide
    calc
      8 ^ Y = (2 ^ 3) ^ Y := by rw [h8eq]
      _ = 2 ^ (3 * Y) := by rw [← pow_mul]
      _ ≤ 2 ^ m := 𝒰 (by decide : 0 < 2) (by omega)
      _ ≤ L := h2pow_le_L
  have hY5_le_X : Y ^ 5 ≤ X := by
    have h1 : Y ^ 5 ≤ 8 ^ Y := pow_five_le_eight_pow Y
    omega
  -- Prime reciprocal sum bound
  have hrecip : (∑ q ∈ L.primeFactors, (1 : ℝ) / (q : ℝ)) ≤ ε := by
    rw [hL_pf]
    let A : ℝ := (T : ℝ) ^ ((999999 : ℝ) / 1000000)
    let B : ℝ := (T : ℝ) ^ ((1 : ℝ) / 2000000)
    let C : ℝ := (T : ℝ) ^ ((1999999 : ℝ) / 2000000)
    have hA_pos : 0 < A := 𝔎 hT_pos _
    have hB_pos : 0 < B := 𝔎 hT_pos _
    have hC_pos : 0 < C := 𝔎 hT_pos _
    have hC_eq : C = A * B := by
      dsimp only [A, B, C]
      rw [← 𝕾 hT_pos]
      congr 1
      norm_num
    have h7ε_le_B : 7 / ε ≤ B := by
      have h7ε_nonneg : 0 ≤ 7 / ε := div_nonneg (by norm_num) hε.le
      rw [← 𝕽 h7ε_nonneg hB_pos.le (by norm_num : (0 : ℝ) < (2000000 : ℝ))]
      have h2m_cast : (2000000 : ℝ) = ((2000000 : ℕ) : ℝ) := by norm_num
      have hLHS : (7 / ε) ^ (2000000 : ℝ) = (7 / ε) ^ (2000000 : ℕ) := by
        rw [h2m_cast, 𝔓]
      have hRHS : B ^ (2000000 : ℝ) = (T : ℝ) := by
        dsimp only [B]
        rw [← 𝕼 hT_pos.le]
        have hexp : ((1 : ℝ) / 2000000) * (2000000 : ℝ) = 1 := by norm_num
        rw [hexp, 𝕻]
      rw [hLHS, hRHS]
      have hceil : (7 / ε) ^ (2000000 : ℕ) ≤ (𝓳 ((7 / ε) ^ (2000000 : ℕ)) : ℝ) := 𝕎 _
      have hceil_le_T : (𝓳 ((7 / ε) ^ (2000000 : ℕ)) : ℝ) ≤ (T : ℝ) :=
        𝓅.mpr (show 𝓳 ((7 / ε) ^ (2000000 : ℕ)) ≤ T by omega)
      exact le_trans hceil hceil_le_T
    have h7_div_B : 7 / B ≤ ε := by
      have h1 : (7 : ℝ) ≤ B * ε := (div_le_iff₀ hε).mp h7ε_le_B
      rw [mul_comm] at h1
      exact (div_le_iff₀ hB_pos).mpr h1
    have hsum_le : ∑ q ∈ Q₀, (1 : ℝ) / (q : ℝ) ≤ (Q₀.card : ℝ) * (1 / C) := by
      have h := 𝕘 Q₀ (fun q => (1 : ℝ) / (q : ℝ)) (1 / C)
        (fun q hq => one_div_le_one_div_of_le hC_pos (hQ₀_prop q hq).2.1.le)
      rwa [nsmul_eq_mul] at h
    have hm_le_7A : (m : ℝ) ≤ 7 * A := by
      have hm_real : (m : ℝ) ≤ 7 * (Y : ℝ) := by exact_mod_cast hm_le_7Y
      have hYA : (Y : ℝ) ≤ A := hY_rpow
      linarith
    have hcard_mul : (Q₀.card : ℝ) * (1 / C) ≤ 7 / B := by
      rw [hQ₀_card, mul_one_div, hC_eq, div_le_div_iff₀ (mul_pos hA_pos hB_pos) hB_pos]
      calc
        (m : ℝ) * B ≤ (7 * A) * B := mul_le_mul_of_nonneg_right hm_le_7A hB_pos.le
        _ = 7 * (A * B) := by ring
    exact le_trans hsum_le (le_trans hcard_mul h7_div_B)
  -- Construct divisor set D avoiding E X
  let Bad : Finset ℕ := (E X).image Nat.minFac
  have hBad_card : Bad.card ≤ K := le_trans 𝔨 (hE X).1
  let Q₁ : Finset ℕ := Q₀ \ Bad
  have hQ₁_card : 6 * Y + 99 ≤ Q₁.card := by
    have h1 : Q₀.card - Bad.card ≤ Q₁.card := 𝕩 Bad Q₀
    omega
  obtain ⟨Q', hQ'_sub, hQ'_card⟩ := 𝔚 hQ₁_card
  have hQ'_sub_Q₀ : Q' ⊆ Q₀ := fun q hq => (𝓻.mp (hQ'_sub hq)).1
  let D : Finset ℕ := Q'.powerset.image (fun S => ∏ q ∈ S, q)
  have hD_inj : 𝔑 (fun S : Finset ℕ => ∏ q ∈ S, q) (Q'.powerset : Set (Finset ℕ)) := by
    intro S₁ hS₁ S₂ hS₂ heq
    have hS₁_sub : S₁ ⊆ Q₀ := 𝓿 (𝒪.mp (𝒲.mp hS₁)) hQ'_sub_Q₀
    have hS₂_sub : S₂ ⊆ Q₀ := 𝓿 (𝒪.mp (𝒲.mp hS₂)) hQ'_sub_Q₀
    have hp₁ := primeFactors_prod_primes (fun q hq => hQ₀_prime q (hS₁_sub hq))
    have hp₂ := primeFactors_prod_primes (fun q hq => hQ₀_prime q (hS₂_sub hq))
    rw [← hp₁, ← hp₂]
    exact congrArg Nat.primeFactors heq
  have hD_card : D.card = 2 ^ (6 * Y + 99) := by
    dsimp only [D]
    rw [𝕱 hD_inj, 𝕯, hQ'_card]
  have hD_props : ∀ d ∈ D, 0 < d ∧ d ∣ L ∧ d < L ∧ d ^ 3 ≤ X ∧ ∀ b ∈ E X, ¬ b ∣ d := by
    intro d hd
    dsimp only [D] at hd
    obtain ⟨S, hS_mem, rfl⟩ := 𝓊.mp hd
    have hS_sub_Q' : S ⊆ Q' := 𝒪.mp hS_mem
    have hS_sub_Q₀ : S ⊆ Q₀ := 𝓿 hS_sub_Q' hQ'_sub_Q₀
    have hS_prime : ∀ q ∈ S, q.Prime := fun q hq => hQ₀_prime q (hS_sub_Q₀ hq)
    have hd_pos : 0 < ∏ q ∈ S, q := prod_primes_pos hS_prime
    have hd_dvd : (∏ q ∈ S, q) ∣ L := by
      refine ⟨∏ q ∈ Q₀ \ S, q, ?_⟩
      rw [mul_comm]
      exact (𝔴 hS_sub_Q₀).symm
    have hd_lt : (∏ q ∈ S, q) < L := by
      have hS_card_lt : S.card < Q₀.card := by
        have hle : S.card ≤ Q'.card := 𝓈 hS_sub_Q'
        omega
      obtain ⟨p, hp⟩ := 𝕟 hS_card_lt
      have hp_Q₀ : p ∈ Q₀ := (𝓻.mp hp).1
      have hp_two : 2 ≤ p := (hQ₀_prime p hp_Q₀).two_le
      have hrem_ge_two : 2 ≤ ∏ q ∈ Q₀ \ S, q := by
        have hmul : p * ∏ q ∈ (Q₀ \ S).erase p, q = ∏ q ∈ Q₀ \ S, q := 𝕧 (Q₀ \ S) (fun q => q) hp
        have herase_pos : 0 < ∏ q ∈ (Q₀ \ S).erase p, q :=
          prod_primes_pos (fun q hq =>
            hQ₀_prime q (𝓻.mp (𝕬 p (Q₀ \ S) hq)).1)
        have h1 : p * 1 ≤ p * ∏ q ∈ (Q₀ \ S).erase p, q := 𝓉 p herase_pos
        omega
      have hprod_eq : (∏ q ∈ Q₀ \ S, q) * (∏ q ∈ S, q) = L := 𝔴 hS_sub_Q₀
      have h2d : 2 * (∏ q ∈ S, q) ≤ (∏ q ∈ Q₀ \ S, q) * (∏ q ∈ S, q) := 𝒭 (∏ q ∈ S, q) hrem_ge_two
      omega
    have hd_cube : (∏ q ∈ S, q) ^ 3 ≤ X := by
      have h1 : (∏ q ∈ S, q) ^ 3 ≤ L ^ 3 := 𝒶 hd_lt.le 3
      omega
    have hd_avoid : ∀ b ∈ E X, ¬ b ∣ ∏ q ∈ S, q := by
      intro b hb hbd
      have hb_gt : 1 < b := (hE X).2 b hb
      have hmf_prime : b.minFac.Prime := Nat.minFac_prime (by omega)
      have hmf_dvd : b.minFac ∣ ∏ q ∈ S, q := dvd_trans (Nat.minFac_dvd b) hbd
      have hmf_mem_pf : b.minFac ∈ (∏ q ∈ S, q).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hmf_prime, hmf_dvd, hd_pos.ne'⟩
      rw [primeFactors_prod_primes hS_prime] at hmf_mem_pf
      have hmf_not_bad : b.minFac ∉ Bad :=
        (𝓻.mp (hQ'_sub (hS_sub_Q' hmf_mem_pf))).2
      exact hmf_not_bad (𝓊.mpr ⟨b, hb, rfl⟩)
    exact ⟨hd_pos, hd_dvd, hd_lt, hd_cube, hd_avoid⟩
  -- Carmichael exponent and unit-group cardinality bounds
  have hexp_prop : 0 < 𝒢 (ZMod L)ˣ ∧ 𝒢 (ZMod L)ˣ ∣ W :=
    exponent_zmod_units_dvd (fun q hq => ⟨(hQ₀_prop q hq).1, (hQ₀_prop q hq).2.2.2⟩)
  have hlam_pos : 0 < 𝒢 (ZMod L)ˣ := hexp_prop.1
  have hlam_pos_real : (0 : ℝ) < (𝒢 (ZMod L)ˣ : ℝ) := 𝔆.mpr hlam_pos
  have hlam_le_W : 𝒢 (ZMod L)ˣ ≤ W := 𝒸 hW_pos hexp_prop.2
  have hlam_le_2pow : 𝒢 (ZMod L)ˣ ≤ 2 ^ (3 * Y) := by
    have h8eq : (8 : ℕ) = 2 ^ 3 := by decide
    calc
      𝒢 (ZMod L)ˣ ≤ W := hlam_le_W
      _ ≤ 8 ^ Y := hW_le
      _ = (2 ^ 3) ^ Y := by rw [h8eq]
      _ = 2 ^ (3 * Y) := by rw [← pow_mul]
  have hcard_prop := card_zmod_units_bounds hL_pos
  have hlam_le_phi : 𝒢 (ZMod L)ˣ ≤ 𝒻 (ZMod L)ˣ := hcard_prop.2.1
  have hphi_le_L : 𝒻 (ZMod L)ˣ ≤ L := hcard_prop.2.2
  -- Logarithm bounds
  have hL_le_Ypow : L ≤ Y ^ (2 * m) := by
    calc
      L = ∏ q ∈ Q₀, q := rfl
      _ ≤ (Y ^ 2) ^ Q₀.card := 𝓽 Q₀ (fun q => q) (Y ^ 2)
          (fun q hq => le_trans (hQ₀_prop q hq).2.2.1 hT_le_Y2)
      _ = (Y ^ 2) ^ m := by rw [hQ₀_card]
      _ = Y ^ (2 * m) := by rw [← pow_mul]
  have hlogL_le : 𝒠 (L : ℝ) ≤ 14 * (Y : ℝ) ^ 2 := by
    have hL_cast : (L : ℝ) ≤ (Y : ℝ) ^ (2 * m) := by
      calc
        (L : ℝ) ≤ ((Y ^ (2 * m) : ℕ) : ℝ) := 𝓅.mpr hL_le_Ypow
        _ = (Y : ℝ) ^ (2 * m) := 𝒹 Y (2 * m)
    have h1 : 𝒠 (L : ℝ) ≤ 𝒠 ((Y : ℝ) ^ (2 * m)) := 𝓇 hL_pos_real hL_cast
    rw [𝒾] at h1
    have hlogY : 𝒠 (Y : ℝ) ≤ (Y : ℝ) := by
      have := 𝓁 hY_pos_real
      linarith
    have h2m_le : ((2 * m : ℕ) : ℝ) ≤ 14 * (Y : ℝ) := by
      calc
        ((2 * m : ℕ) : ℝ) ≤ ((14 * Y : ℕ) : ℝ) := 𝓅.mpr (by omega)
        _ = 14 * (Y : ℝ) := by push_cast; ring
    have h2 : ((2 * m : ℕ) : ℝ) * 𝒠 (Y : ℝ) ≤ ((2 * m : ℕ) : ℝ) * (Y : ℝ) :=
      mul_le_mul_of_nonneg_left hlogY (𝓏 _)
    have h3 : ((2 * m : ℕ) : ℝ) * (Y : ℝ) ≤ (14 * (Y : ℝ)) * (Y : ℝ) :=
      mul_le_mul_of_nonneg_right h2m_le hY_pos_real.le
    calc
      𝒠 (L : ℝ) ≤ ((2 * m : ℕ) : ℝ) * 𝒠 (Y : ℝ) := h1
      _ ≤ ((2 * m : ℕ) : ℝ) * (Y : ℝ) := h2
      _ ≤ (14 * (Y : ℝ)) * (Y : ℝ) := h3
      _ = 14 * (Y : ℝ) ^ 2 := by ring
  have hX2_le_L4 : X + 2 ≤ L ^ 4 := by
    have h3 : 3 ≤ L ^ 3 :=
      le_trans (by decide : 3 ≤ 2 ^ 3) (𝒶 hL_ge_2 3)
    calc
      X + 2 = L ^ 3 + 3 := by omega
      _ ≤ L ^ 3 + L ^ 3 := by omega
      _ = 2 * L ^ 3 := by ring
      _ ≤ L * L ^ 3 := 𝒭 (L ^ 3) hL_ge_2
      _ = L ^ 4 := by ring
  have hlogX2_pos : 0 < 𝒠 ((X + 2 : ℕ) : ℝ) := by
    apply 𝕇
    rw [← 𝔇]
    exact Nat.cast_lt.mpr (show 1 < X + 2 by omega)
  have hlogX2_le : 𝒠 ((X + 2 : ℕ) : ℝ) ≤ 56 * (Y : ℝ) ^ 2 := by
    have hX2_pos : (0 : ℝ) < ((X + 2 : ℕ) : ℝ) := 𝔆.mpr (by omega)
    have hX2_cast : ((X + 2 : ℕ) : ℝ) ≤ (L : ℝ) ^ 4 := by
      calc
        ((X + 2 : ℕ) : ℝ) ≤ ((L ^ 4 : ℕ) : ℝ) := 𝓅.mpr hX2_le_L4
        _ = (L : ℝ) ^ 4 := 𝒹 L 4
    have h1 : 𝒠 ((X + 2 : ℕ) : ℝ) ≤ 𝒠 ((L : ℝ) ^ 4) := 𝓇 hX2_pos hX2_cast
    have h4 : ((4 : ℕ) : ℝ) = (4 : ℝ) := by norm_num
    rw [𝒾, h4] at h1
    linarith
  have hratio_ge_one :
      (1 : ℝ) ≤ (𝒻 (ZMod L)ˣ : ℝ) / (𝒢 (ZMod L)ˣ : ℝ) := by
    rw [one_le_div hlam_pos_real]
    exact 𝓅.mpr hlam_le_phi
  have hratio_le_L :
      (𝒻 (ZMod L)ˣ : ℝ) / (𝒢 (ZMod L)ˣ : ℝ) ≤ (L : ℝ) := by
    have hlam_ge_one : (1 : ℝ) ≤ (𝒢 (ZMod L)ˣ : ℝ) := by
      rw [← 𝔇]
      exact 𝓅.mpr (show 1 ≤ 𝒢 (ZMod L)ˣ by omega)
    have hphi_cast : (𝒻 (ZMod L)ˣ : ℝ) ≤ (L : ℝ) := 𝓅.mpr hphi_le_L
    rw [div_le_iff₀ hlam_pos_real]
    calc
      (𝒻 (ZMod L)ˣ : ℝ) ≤ (L : ℝ) := hphi_cast
      _ = (L : ℝ) * 1 := by ring
      _ ≤ (L : ℝ) * (𝒢 (ZMod L)ˣ : ℝ) :=
        mul_le_mul_of_nonneg_left hlam_ge_one hL_pos_real.le
  have hlog_ratio_nonneg :
      0 ≤ 𝒠 ((𝒻 (ZMod L)ˣ : ℝ) / (𝒢 (ZMod L)ˣ : ℝ)) := 𝔉 hratio_ge_one
  have hlog_ratio_le :
      1 + 𝒠 ((𝒻 (ZMod L)ˣ : ℝ) / (𝒢 (ZMod L)ˣ : ℝ)) ≤
        15 * (Y : ℝ) ^ 2 := by
    have hratio_pos :
        0 < (𝒻 (ZMod L)ˣ : ℝ) / (𝒢 (ZMod L)ˣ : ℝ) :=
      lt_of_lt_of_le zero_lt_one hratio_ge_one
    have h1 :
        𝒠 ((𝒻 (ZMod L)ˣ : ℝ) / (𝒢 (ZMod L)ˣ : ℝ)) ≤ 𝒠 (L : ℝ) := 𝓇 hratio_pos hratio_le_L
    have h1_le_Y2 : (1 : ℝ) ≤ (Y : ℝ) ^ 2 := by
      have hnat : 1 ≤ Y ^ 2 := by
        rw [pow_two]
        exact 𝓷 hY_pos hY_pos
      calc
        (1 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
        _ ≤ ((Y ^ 2 : ℕ) : ℝ) := 𝓅.mpr hnat
        _ = (Y : ℝ) ^ 2 := 𝒹 Y 2
    linarith
  -- Final inequality split into two halves
  have hmain :
      (X : ℝ) * ((𝒢 (ZMod L)ˣ : ℝ) *
        (1 + 𝒠 ((𝒻 (ZMod L)ˣ : ℝ) / (𝒢 (ZMod L)ˣ : ℝ)))) +
        (D.card : ℝ) * (L.primeFactors.card : ℝ) ≤
        c * (D.card : ℝ) * (X : ℝ) / 𝒠 ((X + 2 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hlogX2_pos]
    have hX_nonneg : (0 : ℝ) ≤ (X : ℝ) := 𝓏 X
    have hD_nonneg : (0 : ℝ) ≤ (D.card : ℝ) := 𝓏 D.card
    have hhalf1 :
        (X : ℝ) * ((𝒢 (ZMod L)ˣ : ℝ) *
          (1 + 𝒠 ((𝒻 (ZMod L)ˣ : ℝ) / (𝒢 (ZMod L)ˣ : ℝ)))) * 𝒠 ((X + 2 : ℕ) : ℝ) ≤
          (c / 2) * (D.card : ℝ) * (X : ℝ) := by
      have hlam_cast : (𝒢 (ZMod L)ˣ : ℝ) ≤ (2 : ℝ) ^ (3 * Y) := by
        calc
          (𝒢 (ZMod L)ˣ : ℝ) ≤ ((2 ^ (3 * Y) : ℕ) : ℝ) := 𝓅.mpr hlam_le_2pow
          _ = (2 : ℝ) ^ (3 * Y) := by push_cast; rfl
      have hY5_le_2pow : (Y : ℝ) ^ 5 ≤ (2 : ℝ) ^ (3 * Y + 99) := by
        have hnat : Y ^ 5 ≤ 2 ^ (3 * Y + 99) := by
          have h8eq : (8 : ℕ) = 2 ^ 3 := by decide
          calc
            Y ^ 5 ≤ 8 ^ Y := pow_five_le_eight_pow Y
            _ = (2 ^ 3) ^ Y := by rw [h8eq]
            _ = 2 ^ (3 * Y) := by rw [← pow_mul]
            _ ≤ 2 ^ (3 * Y + 99) := 𝒰 (by decide : 0 < 2) (by omega)
        calc
          (Y : ℝ) ^ 5 = ((Y ^ 5 : ℕ) : ℝ) := (𝒹 Y 5).symm
          _ ≤ ((2 ^ (3 * Y + 99) : ℕ) : ℝ) := 𝓅.mpr hnat
          _ = (2 : ℝ) ^ (3 * Y + 99) := by push_cast; rfl
      have h1680 : 1680 * (Y : ℝ) ^ 4 ≤ c * (2 : ℝ) ^ (3 * Y + 99) := by
        refine le_of_mul_le_mul_right ?_ hY_pos_real
        have hY5_nonneg : (0 : ℝ) ≤ (Y : ℝ) ^ 5 := pow_nonneg hY_pos_real.le 5
        calc
          1680 * (Y : ℝ) ^ 4 * (Y : ℝ) = 1680 * (Y : ℝ) ^ 5 := by ring
          _ ≤ 10000 * (Y : ℝ) ^ 5 := by linarith
          _ ≤ (c * (Y : ℝ)) * (2 : ℝ) ^ (3 * Y + 99) :=
            mul_le_mul h10000_le_cY hY5_le_2pow hY5_nonneg (mul_nonneg hc.le hY_pos_real.le)
          _ = c * (2 : ℝ) ^ (3 * Y + 99) * (Y : ℝ) := by ring
      have h840 : 840 * (Y : ℝ) ^ 4 ≤ (c / 2) * (2 : ℝ) ^ (3 * Y + 99) := by
        have hdiv : (1680 * (Y : ℝ) ^ 4) / 2 ≤ (c * (2 : ℝ) ^ (3 * Y + 99)) / 2 :=
          div_le_div_of_nonneg_right h1680 (by norm_num)
        have hL : (1680 * (Y : ℝ) ^ 4) / 2 = 840 * (Y : ℝ) ^ 4 := by ring
        have hR : (c * (2 : ℝ) ^ (3 * Y + 99)) / 2 = (c / 2) * (2 : ℝ) ^ (3 * Y + 99) := by ring
        rw [← hL, ← hR]
        exact hdiv
      have hD_split : (D.card : ℝ) = (2 : ℝ) ^ (3 * Y) * (2 : ℝ) ^ (3 * Y + 99) := by
        have hnat : D.card = 2 ^ (3 * Y) * 2 ^ (3 * Y + 99) := by
          rw [hD_card, ← pow_add]
          congr 1
          omega
        calc
          (D.card : ℝ) = ((2 ^ (3 * Y) * 2 ^ (3 * Y + 99) : ℕ) : ℝ) := by rw [hnat]
          _ = (2 : ℝ) ^ (3 * Y) * (2 : ℝ) ^ (3 * Y + 99) := by push_cast; rfl
      have hinner :
          (𝒢 (ZMod L)ˣ : ℝ) *
            (1 + 𝒠 ((𝒻 (ZMod L)ˣ : ℝ) / (𝒢 (ZMod L)ˣ : ℝ))) * 𝒠 ((X + 2 : ℕ) : ℝ) ≤
            (c / 2) * (D.card : ℝ) := by
        have h2pow_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (3 * Y) := pow_nonneg (by norm_num) _
        have h15Y2_nonneg : (0 : ℝ) ≤ 15 * (Y : ℝ) ^ 2 :=
          mul_nonneg (by norm_num) (pow_nonneg hY_pos_real.le 2)
        have hprod1 :
            (𝒢 (ZMod L)ˣ : ℝ) *
              (1 + 𝒠 ((𝒻 (ZMod L)ˣ : ℝ) / (𝒢 (ZMod L)ˣ : ℝ))) ≤
              (2 : ℝ) ^ (3 * Y) * (15 * (Y : ℝ) ^ 2) :=
          mul_le_mul hlam_cast hlog_ratio_le (by linarith) h2pow_nonneg
        have hprod2 :
            (𝒢 (ZMod L)ˣ : ℝ) *
              (1 + 𝒠 ((𝒻 (ZMod L)ˣ : ℝ) / (𝒢 (ZMod L)ˣ : ℝ))) * 𝒠 ((X + 2 : ℕ) : ℝ) ≤
              (2 : ℝ) ^ (3 * Y) * (15 * (Y : ℝ) ^ 2) * (56 * (Y : ℝ) ^ 2) :=
          mul_le_mul hprod1 hlogX2_le hlogX2_pos.le (mul_nonneg h2pow_nonneg h15Y2_nonneg)
        calc
          (𝒢 (ZMod L)ˣ : ℝ) *
              (1 + 𝒠 ((𝒻 (ZMod L)ˣ : ℝ) / (𝒢 (ZMod L)ˣ : ℝ))) * 𝒠 ((X + 2 : ℕ) : ℝ)
            ≤ (2 : ℝ) ^ (3 * Y) * (15 * (Y : ℝ) ^ 2) * (56 * (Y : ℝ) ^ 2) := hprod2
          _ = (2 : ℝ) ^ (3 * Y) * (840 * (Y : ℝ) ^ 4) := by ring
          _ ≤ (2 : ℝ) ^ (3 * Y) * ((c / 2) * (2 : ℝ) ^ (3 * Y + 99)) :=
            mul_le_mul_of_nonneg_left h840 h2pow_nonneg
          _ = (c / 2) * ((2 : ℝ) ^ (3 * Y) * (2 : ℝ) ^ (3 * Y + 99)) := by ring
          _ = (c / 2) * (D.card : ℝ) := by rw [hD_split]
      calc
        (X : ℝ) * ((𝒢 (ZMod L)ˣ : ℝ) *
            (1 + 𝒠 ((𝒻 (ZMod L)ˣ : ℝ) / (𝒢 (ZMod L)ˣ : ℝ)))) * 𝒠 ((X + 2 : ℕ) : ℝ)
          = (X : ℝ) * ((𝒢 (ZMod L)ˣ : ℝ) *
              (1 + 𝒠 ((𝒻 (ZMod L)ˣ : ℝ) / (𝒢 (ZMod L)ˣ : ℝ))) * 𝒠 ((X + 2 : ℕ) : ℝ)) := by ring
        _ ≤ (X : ℝ) * ((c / 2) * (D.card : ℝ)) := mul_le_mul_of_nonneg_left hinner hX_nonneg
        _ = (c / 2) * (D.card : ℝ) * (X : ℝ) := by ring
    have hhalf2 :
        (D.card : ℝ) * (L.primeFactors.card : ℝ) * 𝒠 ((X + 2 : ℕ) : ℝ) ≤
          (c / 2) * (D.card : ℝ) * (X : ℝ) := by
      have hpf_le : (L.primeFactors.card : ℝ) ≤ 7 * (Y : ℝ) := by
        rw [hL_pf, hQ₀_card]
        exact_mod_cast hm_le_7Y
      have hY5_le_X_real : (Y : ℝ) ^ 5 ≤ (X : ℝ) := by
        calc
          (Y : ℝ) ^ 5 = ((Y ^ 5 : ℕ) : ℝ) := (𝒹 Y 5).symm
          _ ≤ (X : ℝ) := 𝓅.mpr hY5_le_X
      have h784 : 784 * (Y : ℝ) ^ 3 ≤ c * (X : ℝ) := by
        refine le_of_mul_le_mul_right ?_ hY_pos_real
        have hY4_le_Y5 : (Y : ℝ) ^ 4 ≤ (Y : ℝ) ^ 5 := by
          calc
            (Y : ℝ) ^ 4 = (Y : ℝ) ^ 4 * 1 := by ring
            _ ≤ (Y : ℝ) ^ 4 * (Y : ℝ) :=
              mul_le_mul_of_nonneg_left hY_ge_one_real (pow_nonneg hY_pos_real.le 4)
            _ = (Y : ℝ) ^ 5 := by ring
        have hY5_nonneg : (0 : ℝ) ≤ (Y : ℝ) ^ 5 := pow_nonneg hY_pos_real.le 5
        calc
          784 * (Y : ℝ) ^ 3 * (Y : ℝ) = 784 * (Y : ℝ) ^ 4 := by ring
          _ ≤ 10000 * (Y : ℝ) ^ 5 := by linarith
          _ ≤ (c * (Y : ℝ)) * (X : ℝ) :=
            mul_le_mul h10000_le_cY hY5_le_X_real hY5_nonneg (mul_nonneg hc.le hY_pos_real.le)
          _ = c * (X : ℝ) * (Y : ℝ) := by ring
      have h392 : 392 * (Y : ℝ) ^ 3 ≤ (c / 2) * (X : ℝ) := by
        have hdiv : (784 * (Y : ℝ) ^ 3) / 2 ≤ (c * (X : ℝ)) / 2 :=
          div_le_div_of_nonneg_right h784 (by norm_num)
        have hL : (784 * (Y : ℝ) ^ 3) / 2 = 392 * (Y : ℝ) ^ 3 := by ring
        have hR : (c * (X : ℝ)) / 2 = (c / 2) * (X : ℝ) := by ring
        rw [← hL, ← hR]
        exact hdiv
      have hinner :
          (L.primeFactors.card : ℝ) * 𝒠 ((X + 2 : ℕ) : ℝ) ≤ (c / 2) * (X : ℝ) := by
        calc
          (L.primeFactors.card : ℝ) * 𝒠 ((X + 2 : ℕ) : ℝ)
            ≤ (7 * (Y : ℝ)) * (56 * (Y : ℝ) ^ 2) :=
              mul_le_mul hpf_le hlogX2_le hlogX2_pos.le (mul_nonneg (by norm_num) hY_pos_real.le)
          _ = 392 * (Y : ℝ) ^ 3 := by ring
          _ ≤ (c / 2) * (X : ℝ) := h392
      calc
        (D.card : ℝ) * (L.primeFactors.card : ℝ) * 𝒠 ((X + 2 : ℕ) : ℝ)
          = (D.card : ℝ) * ((L.primeFactors.card : ℝ) * 𝒠 ((X + 2 : ℕ) : ℝ)) := by ring
        _ ≤ (D.card : ℝ) * ((c / 2) * (X : ℝ)) := mul_le_mul_of_nonneg_left hinner hD_nonneg
        _ = (c / 2) * (D.card : ℝ) * (X : ℝ) := by ring
    calc
      ((X : ℝ) * ((𝒢 (ZMod L)ˣ : ℝ) *
          (1 + 𝒠 ((𝒻 (ZMod L)ˣ : ℝ) / (𝒢 (ZMod L)ˣ : ℝ)))) +
          (D.card : ℝ) * (L.primeFactors.card : ℝ)) * 𝒠 ((X + 2 : ℕ) : ℝ)
        = (X : ℝ) * ((𝒢 (ZMod L)ˣ : ℝ) *
            (1 + 𝒠 ((𝒻 (ZMod L)ˣ : ℝ) / (𝒢 (ZMod L)ˣ : ℝ)))) * 𝒠 ((X + 2 : ℕ) : ℝ) +
          (D.card : ℝ) * (L.primeFactors.card : ℝ) * 𝒠 ((X + 2 : ℕ) : ℝ) := by ring
      _ ≤ (c / 2) * (D.card : ℝ) * (X : ℝ) + (c / 2) * (D.card : ℝ) * (X : ℝ) :=
        add_le_add hhalf1 hhalf2
      _ = c * (D.card : ℝ) * (X : ℝ) := by ring
  exact ⟨X, L, D, hX₀_le_X, h1_le_X, hM_lt_L, hrecip, hD_props, hmain⟩


end Erdos1057H1

theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R1.H1 :=
  Erdos1057H1.H1_of_smooth_shifted_primes Erdos1057H1.exists_smooth_shifted_primes
