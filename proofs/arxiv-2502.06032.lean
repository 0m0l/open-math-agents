import OMAStatements.S_arxiv_2502_06032
open Complex renaming I → 𝔱,exp → 𝔾,exp_ne_zero → 𝕿,exp_nat_mul → 𝖀,exp_eq_one_iff → 𝖁,I_ne_zero → 𝖂
open Finite renaming of_surjective → 𝕀
open Finset renaming mem_filter → 𝒜,Icc → 𝒝,mem_Icc → 𝒞,card_le_card → 𝒠,mem_image → 𝒡,mem_singleton → 𝒢,mem_add → 𝒣,mem_insert → 𝒤,disjoint_left → 𝒥,mem_inter → 𝒩,card_pos → 𝒪,max'_mem → 𝒬,sum_le_sum → 𝒯,min'_mem → 𝒰,mem_univ → 𝒱,card_union_of_disjoint → 𝒲,card_image_of_injective → 𝒴,mem_biUnion → 𝒵,card_biUnion → 𝒶,sum_const → 𝒸,univ → 𝒹,min'_le → 𝒺,mem_union → 𝒼,mem_union_right → 𝒾,le_max' → 𝒿,mem_union_left → 𝓀,union_subset → 𝓁,inter_subset_left → 𝓂,sum_congr → 𝓃,mem_sdiff → 𝓄,card_sdiff_of_subset → 𝓅,add_sum_erase → 𝓇,sum_add_distrib → 𝓈,card_singleton → 𝓉,prod_ne_zero_iff → 𝓋,eq_of_subset_of_card_le → 𝓌,range → 𝓎,mem_range → 𝓏,sum_le_sum_of_subset → 𝓑,filter_subset_filter → 𝓒,card_image_of_injOn → 𝓔,not_nonempty_iff_eq_empty → 𝓖,card_union_le → 𝓜,mem_image_of_mem → 𝓣,card_pair → 𝓦,card_le_one → 𝓨,eq_singleton_iff_unique_mem → 𝓩,card_image_le → 𝓬,card_union_add_card_inter → 𝓭,card_erase_of_mem → 𝓮,sum_eq_zero → 𝓵,filter_eq_self → 𝓷,sum_eq_single → 𝓺,single_le_sum → 𝓻,filter_subset → 𝓼,inter_subset_right → 𝓿,mem_erase → 𝔄,card_bij → 𝔆,mem_singleton_self → 𝔏,prod_union → 𝔑,card_range → 𝔒,sum_sdiff → 𝔘,mem_of_mem_erase → 𝔙,sdiff_subset → 𝔡,notMem_empty → 𝔢,prod_insert → 𝔤,prod_congr → 𝔦,prod_bij → 𝔬,card_insert_of_notMem → 𝔮,mem_insert_of_mem → 𝔳,mem_insert_self → 𝔷,induction_on → 𝕂,card_lt_card → 𝕃,prod_attach → 𝕄,card_eq_two → 𝕅,card_eq_one → 𝕆,card_empty → 𝕊,sum_image → 𝕌,sum_boole → 𝕍,mem_sigma → 𝕎,sum_pair → 𝕐,sum_comm → 𝕑,sum_mul → 𝕔,sum_bij → 𝕕,mem_Ioo → 𝕖,univ_eq_empty → 𝖄,union_add → 𝖅,sum_insert → 𝖆,sum_attach → 𝖇,subset_univ → 𝖈,prod_image → 𝖉,prod_eq_zero → 𝖊,prod_eq_one → 𝖋,prod_empty → 𝖌,prod_cons → 𝖍,pair_comm → 𝖎,one_lt_card → 𝖏,mem_powerset → 𝖐,mem_map → 𝖑,mem_cons_self → 𝖒,mem_cons_of_mem → 𝖓,mem_attach → 𝖔,filter_cons → 𝖕,eq_empty_iff_forall_notMem → 𝖖,disjoint_union_left → 𝖗,disjoint_singleton_right → 𝖘,disjoint_iff_inter_eq_empty → 𝖙,disjoint_empty_right → 𝖚,cons_induction → 𝖛,card_univ → 𝖜,card_map → 𝖝,card_eq_zero → 𝖞,card_eq_three → 𝖟,card_eq_sum_card_fiberwise → Ā,card_cons → ā,card_attach → Ă,add_subset_add_right → ă,add_subset_add → Ą,Ioo → ą
open Finset.HasAntidiagonal renaming mem_antidiagonal → 𝒧,antidiagonal → 𝒭
open Finset.Subset renaming antisymm → 𝔫,rfl → 𝕟
open Fintype renaming ofFinite → 𝔃,card_of_subtype → 𝔲,ofIsEmpty → 𝕽,card_eq_zero → 𝕾
open Function renaming Surjective → 𝓽,Injective → 𝔟,mem_support → 𝔶,surjective_id → 𝕻,comp_apply → 𝕼
open Int renaming toNat_of_nonneg → 𝔉,natCast_pos → 𝕚
open List renaming ofFn → 𝔸,mem_ofFn → 𝕝,ofFn_succ → č,mem_map → Ď,mem_cons_self → ď,mem_cons_of_mem → Đ,map_ofFn → đ,map_cons → Ē
open MvPolynomial renaming X → 𝒦,aeval → 𝓊,mem_support_iff → 𝓛,induction_on → 𝓸,constantCoeff → 𝔅,coeff_monomial → 𝔥,coeff_sum → 𝔭,rename → 𝔯,ringKrullDim_of_isNoetherianRing → 𝕢,monomial → 𝕣,eval → 𝕤,coeff → 𝕥,algebraMap_eq → 𝕦,aeval_X → 𝕧,aeval_C → 𝕨,X_ne_zero → 𝕩
open Nat renaming mul_le_mul_left → 𝒳,mul_le_mul_right → 𝒷,le_div_iff_mul_le → 𝒻,pos_of_ne_zero → 𝒽,sub_add_cancel → 𝓆,mod_lt → 𝓐,mod_eq_of_lt → 𝓓,card → 𝓘,gcd_dvd_right → 𝓙,add_sub_of_le → 𝓚,card_eq_fintype_card → 𝓡,zero_le → 𝓢,mul_div_cancel' → 𝓥,gcd_dvd_left → 𝓪,add_mod → 𝓯,div_le_div_right → 𝓰,lt_mul_div_succ → 𝓱,le_mul_of_pos_right → 𝓲,gcd_pos_of_pos_left → 𝓳,dvd_iff_mod_eq_zero → 𝓴,Coprime → 𝓶,mul_lt_mul_of_pos_left → 𝓾,cast_add → 𝔀,le_of_dvd → 𝔁,mul_le_mul → 𝔂,div_mul_le_self → 𝔇,div_le_div_left → 𝔈,cast_sub → 𝔊,mul_lt_mul_of_pos_right → 𝔋,coprime_div_gcd_div_gcd → 𝔌,le_of_mul_le_mul_right → 𝔓,eq_of_mul_eq_mul_right → 𝔔,eq_of_mul_eq_mul_left → 𝔕,mul_pos → 𝔖,mul_sub_left_distrib → 𝔚,mul_div_cancel_left → 𝔛,div_add_mod → 𝔜,div_lt_of_lt_mul → 𝔣,sub_le → 𝔧,lt_of_lt_of_le → 𝔨,cast_mul → 𝔩,card_Icc → 𝔪,add_mul_mod_self_right → 𝔴,find_spec → 𝔺,strong_induction_on → 𝔿,dvd_of_mod_eq_zero → 𝕁,mod_mod → 𝕇,cast_le → 𝕈,sub_le_of_le_add → 𝕉,mod_eq_sub_mod → 𝕏,add_mod_right → 𝕓,cast_ne_zero → 𝕗,gcd_mul_lcm → 𝕘,gcd_eq_left → 𝕙,mul_div_le → 𝕜,find_min → 𝕞,lcm_dvd → 𝕠,cast_id → 𝕡,find → 𝕺
open Polynomial renaming X → 𝓫,natDegree_mul → 𝕭,natDegree → 𝕮,map_sub → 𝕯,map_prod → 𝕰,map_pow → 𝕱,map_one → 𝕲,map_mul → 𝕳,map_X → 𝕴,map → 𝕵,coeff_one → 𝕶,coeff_coe → 𝕷
open Set renaming range → 𝓍,InjOn → 𝔍,Finite → 𝔐,mem_ofPred_eq → 𝔗,mem_singleton_iff → 𝔝,mem_union → 𝔹,mem_singleton → 𝕒,univ → 𝕹
open Set.Finite renaming mem_toFinset → 𝔎,subset → 𝕫,pi → 𝕬
open ZMod renaming natCast_self → 𝓗,natCast_eq_zero_iff → 𝓠,val_natCast → 𝓧,natCast_zmod_val → 𝓹,val_lt → 𝔞,val → 𝔰,card → 𝕪,natCast_mod → Ĉ,isUnit_iff_coprime → ĉ,inv_mul_of_unit → Ċ,intCast_zmod_eq_zero_iff_dvd → ċ


/-!
# Proof of Gatzweiler--Krattenthaler Conjecture 1 (arXiv:2502.06032)

Whenever the quotient of two q-binomial coefficients [n, k]_q / [n, l]_q is a polynomial P(q),
all coefficients of P(q) are non-negative.

## Proof outline
1. **Cancellation and divisibility (`M1`)**: Using symmetry [n, k]_q = [n, n - k]_q and degree
   comparison, reduce to 1 <= l < k <= n / 2, where P(q) * prod_{x in B} (1 - q^x) =
   prod_{x in A} (1 - q^x) for A = [n - k + 1, n - l] and B = [l + 1, k]. Comparing complex
   root multiplicities at exp(2 pi i / d) yields |B cap dZ| <= |A cap dZ| for every d > 0.
2. **Kneser addition theorem (`M2`)**: Self-contained proof of Kneser's theorem in finite
   abelian groups, iterated sumset bounds, and coset pigeonhole.
3. **Semigroup Hall condition (`M3A`--`M3C`)**: For every nonempty subset I of B, at least
   |I| elements of A belong to the additive semigroup generated by I. Proved via small-set
   bounds (|I| <= 3), counting modulo min I and max I using Kneser's theorem, the ranges
   l <= k / 3 and l >= k / 3 + 1, and a kernel-decided finite certificate for the remaining
   small parameter regime together with the 6 exceptional triples.
4. **Weighted-homogeneous regular sequence and Hilbert series (`M4A`--`M4C`)**: Construct a
   weighted-homogeneous system of parameters f_1, ..., f_r in Q[x_1, ..., x_r] via subspace
   avoidance and Krull dimension bounds, prove it is a regular sequence via Rees/Ext depth
   and Matsumura Theorem 17.2 locally at the irrelevant ideal, lift regularity globally by
   weighted homogeneity, and identify P(q) with the graded Hilbert series of the quotient ring.
-/

namespace OMA.P_arxiv_2502_06032

namespace M1

open Polynomial
open OMA.S_arxiv_2502_06032 (qBinom)


lemma qBinom_eq_zero_of_lt {n k : ℕ} (h : n < k) : qBinom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [qBinom, ih (by omega : n < k), ih (by omega : n < k + 1), mul_zero, add_zero]

lemma qBinom_self (n : ℕ) : qBinom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [qBinom, ih, qBinom_eq_zero_of_lt (Nat.lt_succ_self n), mul_zero, add_zero]

lemma qBinom_coeff_nonneg (n k i : ℕ) : 0 ≤ (qBinom n k).coeff i := by
  induction n generalizing k i with
  | zero =>
    cases k with
    | zero =>
      simp only [qBinom, coeff_one]
      split_ifs <;> norm_num
    | succ k => simp [qBinom]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [qBinom, coeff_one]
      split_ifs <;> norm_num
    | succ k =>
      simp only [qBinom, coeff_add, coeff_X_pow_mul']
      split_ifs
      · exact add_nonneg (ih k i) (ih (k + 1) _)
      · linarith [ih k i]

lemma one_sub_X_pow_ne_zero {m : ℕ} (hm : 0 < m) : (1 - X ^ m : ℚ[X]) ≠ 0 := by
  intro h
  have h1 : (1 - X ^ m : ℚ[X]).coeff m = 0 := by rw [h]; simp
  simp [coeff_one, coeff_X_pow, hm.ne'] at h1

lemma qBinom_prod_eq (n k : ℕ) (hk : k ≤ n) :
    qBinom n k * ∏ i ∈ 𝒝 1 k, (1 - X ^ i : ℚ[X]) =
      ∏ i ∈ 𝒝 (n - k + 1) n, (1 - X ^ i : ℚ[X]) := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; simp [qBinom]
  | succ n ih =>
    cases k with
    | zero => simp [qBinom]
    | succ k =>
      by_cases hkn : k = n
      · subst hkn
        simp [qBinom_self]
      · have hkn' : k < n := by omega
        have h1 := ih k (by omega)
        have h2 := ih (k + 1) (by omega)
        have hprod_k : ∏ i ∈ 𝒝 1 (k + 1), (1 - X ^ i : ℚ[X]) =
            (1 - X ^ (k + 1)) * ∏ i ∈ 𝒝 1 k, (1 - X ^ i) := by
          rw [show 𝒝 1 (k + 1) = insert (k + 1) (𝒝 1 k) by
            ext x; simp only [𝒞, 𝒤]; omega]
          rw [𝔤 (by simp)]
        have hprod_n1 : ∏ i ∈ 𝒝 (n - (k + 1) + 1) n, (1 - X ^ i : ℚ[X]) =
            (1 - X ^ (n - k)) * ∏ i ∈ 𝒝 (n - k + 1) n, (1 - X ^ i) := by
          have heq : 𝒝 (n - (k + 1) + 1) n =
              insert (n - k) (𝒝 (n - k + 1) n) := by
            ext x; simp only [𝒞, 𝒤]; omega
          rw [heq, 𝔤 (by simp)]
        have hprod_n2 : ∏ i ∈ 𝒝 (n + 1 - (k + 1) + 1) (n + 1), (1 - X ^ i : ℚ[X]) =
            (1 - X ^ (n + 1)) * ∏ i ∈ 𝒝 (n - k + 1) n, (1 - X ^ i) := by
          have heq : 𝒝 (n + 1 - (k + 1) + 1) (n + 1) =
              insert (n + 1) (𝒝 (n - k + 1) n) := by
            ext x; simp only [𝒞, 𝒤]; omega
          rw [heq, 𝔤 (by simp)]
        rw [qBinom, add_mul, hprod_k, hprod_n2]
        calc
          qBinom n k * ((1 - X ^ (k + 1)) * ∏ i ∈ 𝒝 1 k, (1 - X ^ i)) +
              X ^ (k + 1) * qBinom n (k + 1) *
                ((1 - X ^ (k + 1)) * ∏ i ∈ 𝒝 1 k, (1 - X ^ i))
            = (1 - X ^ (k + 1)) * (qBinom n k * ∏ i ∈ 𝒝 1 k, (1 - X ^ i)) +
              X ^ (k + 1) * (qBinom n (k + 1) * ∏ i ∈ 𝒝 1 (k + 1), (1 - X ^ i)) := by
              rw [hprod_k]; ring
          _ = (1 - X ^ (k + 1)) * ∏ i ∈ 𝒝 (n - k + 1) n, (1 - X ^ i) +
              X ^ (k + 1) * ((1 - X ^ (n - k)) * ∏ i ∈ 𝒝 (n - k + 1) n, (1 - X ^ i)) := by
              rw [h1, h2, hprod_n1]
          _ = (1 - X ^ (k + 1) + X ^ (k + 1) * (1 - X ^ (n - k))) *
                ∏ i ∈ 𝒝 (n - k + 1) n, (1 - X ^ i) := by ring
          _ = (1 - X ^ (n + 1)) * ∏ i ∈ 𝒝 (n - k + 1) n, (1 - X ^ i) := by
              congr 1
              have hpow : X ^ (k + 1) * X ^ (n - k) = (X : ℚ[X]) ^ (n + 1) := by
                rw [← pow_add]; congr 1; omega
              calc
                (1 - X ^ (k + 1) + X ^ (k + 1) * (1 - X ^ (n - k)) : ℚ[X])
                  = 1 - X ^ (k + 1) * X ^ (n - k) := by ring
                _ = 1 - X ^ (n + 1) := by rw [hpow]

lemma qBinom_ne_zero (n k : ℕ) (hk : k ≤ n) : qBinom n k ≠ 0 := by
  intro h
  have hp := qBinom_prod_eq n k hk
  rw [h, zero_mul] at hp
  have hne : ∏ i ∈ 𝒝 (n - k + 1) n, (1 - X ^ i : ℚ[X]) ≠ 0 :=
    𝓋.mpr fun i hi =>
      one_sub_X_pow_ne_zero (by simp only [𝒞] at hi; omega)
  exact hne hp.symm

lemma qBinom_symm (n k : ℕ) (hk : k ≤ n) : qBinom n (n - k) = qBinom n k := by
  have h1 := qBinom_prod_eq n k hk
  have h2 := qBinom_prod_eq n (n - k) (𝔧 n k)
  have hden1 : ∏ i ∈ 𝒝 1 k, (1 - X ^ i : ℚ[X]) ≠ 0 :=
    𝓋.mpr fun i hi =>
      one_sub_X_pow_ne_zero (by simp only [𝒞] at hi; omega)
  have hden2 : ∏ i ∈ 𝒝 1 (n - k), (1 - X ^ i : ℚ[X]) ≠ 0 :=
    𝓋.mpr fun i hi =>
      one_sub_X_pow_ne_zero (by simp only [𝒞] at hi; omega)
  have hmul : qBinom n (n - k) * (∏ i ∈ 𝒝 1 (n - k), (1 - X ^ i)) *
      (∏ i ∈ 𝒝 1 k, (1 - X ^ i)) =
      qBinom n k * (∏ i ∈ 𝒝 1 k, (1 - X ^ i)) *
      (∏ i ∈ 𝒝 1 (n - k), (1 - X ^ i)) := by
    rw [h1, h2]
    have hs1 : 𝒝 1 k ∪ 𝒝 (k + 1) n = 𝒝 1 n := by
      ext x; simp only [𝒼, 𝒞]; omega
    have hd1 : Disjoint (𝒝 1 k) (𝒝 (k + 1) n) := by
      rw [𝒥]; intro x hx hy
      simp only [𝒞] at hx hy; omega
    have hs2 : 𝒝 1 (n - k) ∪ 𝒝 (n - k + 1) n = 𝒝 1 n := by
      ext x; simp only [𝒼, 𝒞]; omega
    have hd2 : Disjoint (𝒝 1 (n - k)) (𝒝 (n - k + 1) n) := by
      rw [𝒥]; intro x hx hy
      simp only [𝒞] at hx hy; omega
    have heq : n - (n - k) + 1 = k + 1 := by omega
    rw [heq, mul_comm (∏ i ∈ 𝒝 (k + 1) n, _), ← 𝔑 hd1, hs1]
    rw [mul_comm (∏ i ∈ 𝒝 (n - k + 1) n, _), ← 𝔑 hd2, hs2]
  have hmul' : qBinom n (n - k) * ((∏ i ∈ 𝒝 1 (n - k), (1 - X ^ i)) *
      (∏ i ∈ 𝒝 1 k, (1 - X ^ i))) =
      qBinom n k * ((∏ i ∈ 𝒝 1 (n - k), (1 - X ^ i)) *
      (∏ i ∈ 𝒝 1 k, (1 - X ^ i))) := by
    linear_combination hmul
  exact mul_right_cancel₀ (mul_ne_zero hden2 hden1) hmul'

lemma natDegree_one_sub_X_pow {m : ℕ} (hm : 0 < m) : (1 - X ^ m : ℚ[X]).natDegree = m := by
  rw [sub_eq_add_neg, add_comm, ← neg_one_mul]
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · simp [hm]

lemma natDegree_qBinom (n k : ℕ) (hk : k ≤ n) : (qBinom n k).natDegree = k * (n - k) := by
  have h := qBinom_prod_eq n k hk
  have h1 : (qBinom n k * ∏ i ∈ 𝒝 1 k, (1 - X ^ i : ℚ[X])).natDegree =
      (qBinom n k).natDegree + ∑ i ∈ 𝒝 1 k, i := by
    rw [natDegree_mul (qBinom_ne_zero n k hk)
      (𝓋.mpr fun i hi =>
        one_sub_X_pow_ne_zero (by simp only [𝒞] at hi; omega))]
    congr 1
    rw [natDegree_prod _ _ fun i hi =>
      one_sub_X_pow_ne_zero (by simp only [𝒞] at hi; omega)]
    exact 𝓃 rfl fun i hi =>
      natDegree_one_sub_X_pow (by simp only [𝒞] at hi; omega)
  have h2 : (∏ i ∈ 𝒝 (n - k + 1) n, (1 - X ^ i : ℚ[X])).natDegree =
      ∑ i ∈ 𝒝 (n - k + 1) n, i := by
    rw [natDegree_prod _ _ fun i hi =>
      one_sub_X_pow_ne_zero (by simp only [𝒞] at hi; omega)]
    exact 𝓃 rfl fun i hi =>
      natDegree_one_sub_X_pow (by simp only [𝒞] at hi; omega)
  have hdeg : (qBinom n k).natDegree + ∑ i ∈ 𝒝 1 k, i =
      ∑ i ∈ 𝒝 (n - k + 1) n, i := by
    rw [← h1, h, h2]
  have hshift : ∑ i ∈ 𝒝 (n - k + 1) n, i =
      ∑ i ∈ 𝒝 1 k, (i + (n - k)) := by
    refine 𝕕 (fun i _ => i - (n - k)) ?_ ?_ ?_ ?_
    · intro i hi; simp only [𝒞] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; simp only [𝒞] at hi₁ hi₂; omega
    · intro b hb; refine ⟨b + (n - k), ?_, by omega⟩
      simp only [𝒞] at hb ⊢; omega
    · intro i hi; simp only [𝒞] at hi; omega
  rw [hshift, 𝓈, 𝒸, 𝔪,
    show k + 1 - 1 = k by omega, smul_eq_mul] at hdeg
  omega

lemma qBinom_cancel_eq {n k l : ℕ} (hl : 1 ≤ l) (hlk : l < k) (hk : 2 * k ≤ n)
    {P : ℚ[X]} (hP : qBinom n l * P = qBinom n k) :
    P * ∏ i ∈ 𝒝 (l + 1) k, (1 - X ^ i : ℚ[X]) =
      ∏ i ∈ 𝒝 (n - k + 1) (n - l), (1 - X ^ i : ℚ[X]) := by
  have hk' := qBinom_prod_eq n k (by omega)
  have hl' := qBinom_prod_eq n l (by omega)
  have hB : ∏ i ∈ 𝒝 1 k, (1 - X ^ i : ℚ[X]) =
      (∏ i ∈ 𝒝 1 l, (1 - X ^ i)) * ∏ i ∈ 𝒝 (l + 1) k, (1 - X ^ i) := by
    rw [← 𝔑]
    · congr 1; ext x; simp only [𝒞, 𝒼]; omega
    · rw [𝒥]; intro x hx hy; simp only [𝒞] at hx hy; omega
  have hA : ∏ i ∈ 𝒝 (n - k + 1) n, (1 - X ^ i : ℚ[X]) =
      (∏ i ∈ 𝒝 (n - k + 1) (n - l), (1 - X ^ i)) *
        ∏ i ∈ 𝒝 (n - l + 1) n, (1 - X ^ i) := by
    rw [← 𝔑]
    · congr 1; ext x; simp only [𝒞, 𝒼]; omega
    · rw [𝒥]; intro x hx hy; simp only [𝒞] at hx hy; omega
  have hne : ∏ i ∈ 𝒝 (n - l + 1) n, (1 - X ^ i : ℚ[X]) ≠ 0 :=
    𝓋.mpr fun i hi =>
      one_sub_X_pow_ne_zero (by simp only [𝒞] at hi; omega)
  apply mul_right_cancel₀ hne
  calc
    P * (∏ i ∈ 𝒝 (l + 1) k, (1 - X ^ i)) *
        ∏ i ∈ 𝒝 (n - l + 1) n, (1 - X ^ i)
      = P * (∏ i ∈ 𝒝 (l + 1) k, (1 - X ^ i)) *
        (qBinom n l * ∏ i ∈ 𝒝 1 l, (1 - X ^ i)) := by rw [hl']
    _ = (qBinom n l * P) * ((∏ i ∈ 𝒝 1 l, (1 - X ^ i)) *
        ∏ i ∈ 𝒝 (l + 1) k, (1 - X ^ i)) := by ring
    _ = qBinom n k * ∏ i ∈ 𝒝 1 k, (1 - X ^ i) := by rw [hP, ← hB]
    _ = ∏ i ∈ 𝒝 (n - k + 1) n, (1 - X ^ i) := hk'
    _ = (∏ i ∈ 𝒝 (n - k + 1) (n - l), (1 - X ^ i)) *
        ∏ i ∈ 𝒝 (n - l + 1) n, (1 - X ^ i) := hA

-- Divisibility condition via complex root multiplicity at exp(2 * pi * I / d)
lemma rootMultiplicity_one_sub_X_pow_complex {d x : ℕ} (hd : 0 < d) (hx : 0 < x) :
    let ζ : ℂ := 𝔾 (2 * Real.pi * 𝔱 / (d : ℂ))
    (1 - X ^ x : ℂ[X]).rootMultiplicity ζ = if d ∣ x then 1 else 0 := by
  intro ζ
  have hne : (1 - X ^ x : ℂ[X]) ≠ 0 := by
    intro h
    have h1 : (1 - X ^ x : ℂ[X]).coeff x = 0 := by rw [h]; simp
    simp [coeff_one, coeff_X_pow, hx.ne'] at h1
  have hζpow : ζ ^ x = 1 ↔ d ∣ x := by
    have h1 : ζ ^ x = 𝔾 (2 * Real.pi * 𝔱 * ((x : ℂ) / (d : ℂ))) := by
      simp only [ζ, ← 𝖀]
      congr 1; ring
    rw [h1, 𝖁]
    constructor
    · rintro ⟨m, hm⟩
      have hpi : (2 * Real.pi * 𝔱 : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, 𝖂]
      have hdiv : (x : ℂ) / (d : ℂ) = (m : ℂ) := by
        apply mul_left_cancel₀ hpi
        linear_combination hm
      have hmul : (x : ℂ) = (d : ℂ) * (m : ℂ) := by
        have hd0 : (d : ℂ) ≠ 0 := 𝕗.mpr hd.ne'
        field_simp at hdiv
        exact hdiv
      have hmulZ : (x : ℤ) = (d : ℤ) * m := by exact_mod_cast hmul
      have hm0 : 0 ≤ m := by
        have : (0 : ℤ) < (x : ℤ) := 𝕚.mpr               hx
        have : (0 : ℤ) < (d : ℤ) := 𝕚.mpr hd
        nlinarith
      refine ⟨m.toNat, ?_⟩
      have hmn : (m.toNat : ℤ) = m := 𝔉 hm0
      have : (x : ℤ) = (d : ℤ) * (m.toNat : ℤ) := by rw [hmn]; exact hmulZ
      exact_mod_cast this
    · rintro ⟨k, rfl⟩
      refine ⟨(k : ℤ), ?_⟩
      have hd0 : (d : ℂ) ≠ 0 := 𝕗.mpr hd.ne'
      push_cast
      field_simp
  split_ifs with hdx
  · have hroot : (1 - X ^ x : ℂ[X]).IsRoot ζ := by
      simp [IsRoot, hζpow.mpr hdx]
    have hge1 : 1 ≤ (1 - X ^ x : ℂ[X]).rootMultiplicity ζ :=
      (le_rootMultiplicity_iff hne).mpr (by rw [pow_one]; exact dvd_iff_isRoot.mpr hroot)
    have hle1 : (1 - X ^ x : ℂ[X]).rootMultiplicity ζ ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hdvd2 : (X - C ζ) ^ 2 ∣ (1 - X ^ x : ℂ[X]) :=
        (le_rootMultiplicity_iff hne).mp hgt
      rcases hdvd2 with ⟨q, hq⟩
      have hder := congrArg derivative hq
      rw [derivative_sub, derivative_one, derivative_X_pow, derivative_mul, derivative_pow,
        derivative_sub, derivative_X, derivative_C] at hder
      have hev := congrArg (eval ζ) hder
      simp at hev
      rcases hev with hx0 | ⟨hζ0, _⟩
      · exact hx.ne' hx0
      · exact 𝕿 _ hζ0
    omega
  · apply rootMultiplicity_eq_zero
    simp only [IsRoot, eval_sub, eval_one, eval_pow, eval_X, sub_eq_zero]
    exact fun h => hdx (hζpow.mp h.symm)

lemma div_cond_of_prod_eq {A B : Finset ℕ} (hA : ∀ x ∈ A, 0 < x) (hB : ∀ x ∈ B, 0 < x)
    {P : ℚ[X]} (hP : P * ∏ x ∈ B, (1 - X ^ x : ℚ[X]) = ∏ x ∈ A, (1 - X ^ x : ℚ[X])) :
    ∀ d : ℕ, 0 < d → (B.filter (d ∣ ·)).card ≤ (A.filter (d ∣ ·)).card := by
  intro d hd
  set ζ : ℂ := 𝔾 (2 * Real.pi * 𝔱 / (d : ℂ))
  have hmap : P.map (algebraMap ℚ ℂ) * ∏ x ∈ B, (1 - X ^ x : ℂ[X]) =
      ∏ x ∈ A, (1 - X ^ x : ℂ[X]) := by
    have h := congrArg (𝕵 (algebraMap ℚ ℂ)) hP
    simpa [𝕳, 𝕰, 𝕯, 𝕲, 𝕱, 𝕴] using h
  have hAne : ∏ x ∈ A, (1 - X ^ x : ℂ[X]) ≠ 0 :=
    𝓋.mpr fun x hx => by
      intro h0
      have h1 : (1 - X ^ x : ℂ[X]).coeff x = 0 := by rw [h0]; simp
      simp [coeff_one, coeff_X_pow, (hA x hx).ne'] at h1
  have hBne : ∏ x ∈ B, (1 - X ^ x : ℂ[X]) ≠ 0 :=
    𝓋.mpr fun x hx => by
      intro h0
      have h1 : (1 - X ^ x : ℂ[X]).coeff x = 0 := by rw [h0]; simp
      simp [coeff_one, coeff_X_pow, (hB x hx).ne'] at h1
  have hPne : P.map (algebraMap ℚ ℂ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmap; exact hAne hmap.symm
  have hrm_prod : ∀ (S : Finset ℕ), (∀ x ∈ S, 0 < x) →
      (∏ x ∈ S, (1 - X ^ x : ℂ[X])).rootMultiplicity ζ = (S.filter (d ∣ ·)).card := by
    intro S hS
    induction S using 𝖛 with
    | empty => simp
    | cons a s ha ih =>
      have ha0 : 0 < a := hS a (𝖒 a s)
      have hs0 : ∀ x ∈ s, 0 < x := fun x hx => hS x (𝖓 hx)
      have hane : (1 - X ^ a : ℂ[X]) ≠ 0 := by
        intro h0
        have h1 : (1 - X ^ a : ℂ[X]).coeff a = 0 := by rw [h0]; simp
        simp [coeff_one, coeff_X_pow, ha0.ne'] at h1
      have hsne : ∏ x ∈ s, (1 - X ^ x : ℂ[X]) ≠ 0 :=
        𝓋.mpr fun x hx => by
          intro h0
          have h1 : (1 - X ^ x : ℂ[X]).coeff x = 0 := by rw [h0]; simp
          simp [coeff_one, coeff_X_pow, (hs0 x hx).ne'] at h1
      rw [𝖍, rootMultiplicity_mul (mul_ne_zero hane hsne), ih hs0,
        rootMultiplicity_one_sub_X_pow_complex hd ha0, 𝖕]
      split_ifs with hda
      · rw [ā]; omega
      · omega
  have hrm : (P.map (algebraMap ℚ ℂ)).rootMultiplicity ζ +
      (B.filter (d ∣ ·)).card = (A.filter (d ∣ ·)).card := by
    rw [← hrm_prod B hB, ← hrm_prod A hA, ← rootMultiplicity_mul (mul_ne_zero hPne hBne), hmap]
  omega

end M1

namespace M2

open scoped Pointwise Classical

section Kneser

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def shift (g : G) (S : Finset G) : Finset G := S.image (g + ·)

omit [Fintype G] in
@[simp] lemma mem_shift {g x : G} {S : Finset G} : x ∈ shift g S ↔ x - g ∈ S := by
  simp only [shift, 𝒡]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro h; exact ⟨x - g, h, by abel⟩

omit [Fintype G] in
@[simp] lemma shift_zero (S : Finset G) : shift 0 S = S := by
  ext x; simp

omit [Fintype G] in
lemma shift_add (g h : G) (S : Finset G) : shift (g + h) S = shift g (shift h S) := by
  ext x; simp [sub_sub]

omit [Fintype G] in
lemma card_shift (g : G) (S : Finset G) : (shift g S).card = S.card := 𝒴 S (add_right_injective g)

omit [Fintype G] in
lemma shift_union (g : G) (S T : Finset G) : shift g (S ∪ T) = shift g S ∪ shift g T := by
  ext x; simp

omit [Fintype G] in
lemma shift_add_right (g : G) (A B : Finset G) : shift g (A + B) = A + shift g B := by
  ext x
  simp only [mem_shift, 𝒣]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    refine ⟨a, ha, g + b, by simpa using hb, ?_⟩
    calc a + (g + b) = g + (a + b) := by abel
      _ = g + (x - g) := by rw [h]
      _ = x := by abel
  · rintro ⟨a, ha, y, hy, rfl⟩
    exact ⟨a, ha, y - g, hy, by abel⟩

omit [Fintype G] in
lemma add_singleton_zero (S : Finset G) : S + ({0} : Finset G) = S := by
  ext x; simp [𝒣]

noncomputable def stab (S : Finset G) : AddSubgroup G where
  carrier := { g : G | shift g S = S }
  add_mem' {a b} ha hb := by
    change shift (a + b) S = S
    rw [shift_add, hb, ha]
  zero_mem' := shift_zero S
  neg_mem' {a} ha := by
    change shift (-a) S = S
    calc shift (-a) S = shift (-a) (shift a S) := by rw [ha]
      _ = shift (-a + a) S := (shift_add (-a) a S).symm
      _ = S := by simp

omit [Fintype G] in
lemma mem_stab_iff {S : Finset G} {g : G} : g ∈ stab S ↔ shift g S = S := Iff.rfl

noncomputable def subgroupFinset (H : AddSubgroup G) : Finset G :=
  𝒹.filter (· ∈ H)

omit [DecidableEq G] in
lemma mem_subgroupFinset {H : AddSubgroup G} {g : G} : g ∈ subgroupFinset H ↔ g ∈ H := by
  simp [subgroupFinset]

omit [DecidableEq G] in
lemma zero_mem_subgroupFinset (H : AddSubgroup G) : (0 : G) ∈ subgroupFinset H := by
  simp [subgroupFinset]

omit [DecidableEq G] in
lemma card_subgroupFinset_pos (H : AddSubgroup G) : 0 < (subgroupFinset H).card :=
  𝒪.mpr ⟨0, zero_mem_subgroupFinset H⟩

omit [DecidableEq G] in
lemma subgroupFinset_bot : subgroupFinset (⊥ : AddSubgroup G) = {0} := by
  ext x; simp [mem_subgroupFinset]

lemma card_subgroupFinset_gt_one {H : AddSubgroup G} (hH : H ≠ ⊥) :
    1 < (subgroupFinset H).card := by
  have hne : ∃ g ∈ H, g ≠ 0 := by
    by_contra hall; push Not at hall
    apply hH; ext g; simp only [AddSubgroup.mem_bot]
    exact ⟨hall g, fun h => h ▸ H.zero_mem⟩
  rcases hne with ⟨g, hg, hg0⟩
  have hsub : ({0, g} : Finset G) ⊆ subgroupFinset H := by
    intro x hx; simp only [𝒤, 𝒢] at hx
    rcases hx with rfl | rfl
    · exact zero_mem_subgroupFinset H
    · exact mem_subgroupFinset.mpr hg
  have := 𝒠 hsub
  rw [𝓦 hg0.symm] at this
  omega

lemma add_stab_eq (S : Finset G) : S + subgroupFinset (stab S) = S := by
  ext x
  simp only [𝒣, mem_subgroupFinset, mem_stab_iff]
  constructor
  · rintro ⟨s, hs, g, hg, rfl⟩
    rw [← hg, mem_shift]
    simpa using hs
  · intro hx
    exact ⟨x, hx, 0, shift_zero S, add_zero x⟩

lemma add_subgroup_mono {S : Finset G} {H₁ H₂ : AddSubgroup G} (h : H₁ ≤ H₂) :
    S + subgroupFinset H₁ ⊆ S + subgroupFinset H₂ := by
  intro x hx
  rcases 𝒣.mp hx with ⟨s, hs, g, hg, rfl⟩
  exact 𝒣.mpr ⟨s, hs, g, mem_subgroupFinset.mpr (h (mem_subgroupFinset.mp hg)), rfl⟩

lemma subset_add_subgroup (S : Finset G) (H : AddSubgroup G) : S ⊆ S + subgroupFinset H := by
  intro x hx
  exact 𝒣.mpr ⟨x, hx, 0, zero_mem_subgroupFinset H, add_zero x⟩

lemma add_subgroup_eq_of_le_stab {S : Finset G} {H : AddSubgroup G} (h : H ≤ stab S) :
    S + subgroupFinset H = S := 𝔫 ((add_subgroup_mono h).trans_eq (add_stab_eq S))
    (subset_add_subgroup S H)

lemma card_quotient_image_mul (S : Finset G) (H : AddSubgroup G) :
    (S + subgroupFinset H).card =
      (S.image (QuotientAddGroup.mk' H)).card * (subgroupFinset H).card := by
  have hfib : ∀ q ∈ S.image (QuotientAddGroup.mk' H),
      ((S + subgroupFinset H).filter (fun x => QuotientAddGroup.mk' H x = q)).card =
        (subgroupFinset H).card := by
    intro q hq
    rcases 𝒡.mp hq with ⟨s, hs, rfl⟩
    have heq : (S + subgroupFinset H).filter (fun x => QuotientAddGroup.mk' H x =
        QuotientAddGroup.mk' H s) = shift s (subgroupFinset H) := by
      ext x
      simp only [𝒜, 𝒣, mem_shift, mem_subgroupFinset]
      constructor
      · rintro ⟨_, hqx⟩
        have h1 : -x + s ∈ H := QuotientAddGroup.eq.mp hqx
        simpa [sub_eq_add_neg, add_comm] using H.neg_mem h1
      · intro hxs
        refine ⟨⟨s, hs, x - s, hxs, by abel⟩, ?_⟩
        apply QuotientAddGroup.eq.mpr
        simpa [sub_eq_add_neg, add_comm] using H.neg_mem hxs
    rw [heq, card_shift]
  have hmaps : ∀ x ∈ S + subgroupFinset H,
      QuotientAddGroup.mk' H x ∈ S.image (QuotientAddGroup.mk' H) := by
    intro x hx
    rcases 𝒣.mp hx with ⟨s, hs, h, hh, rfl⟩
    refine 𝒡.mpr ⟨s, hs, ?_⟩
    apply QuotientAddGroup.eq.mpr
    simpa using mem_subgroupFinset.mp hh
  rw [Ā hmaps, 𝓃 rfl hfib, 𝒸, smul_eq_mul]

lemma card_dvd_of_le_stab {S : Finset G} {H : AddSubgroup G} (h : H ≤ stab S) :
    (subgroupFinset H).card ∣ S.card := by
  rw [← add_subgroup_eq_of_le_stab h, card_quotient_image_mul]
  exact dvd_mul_left _ _

omit [Fintype G] in
lemma stab_shift (g : G) (S : Finset G) : stab (shift g S) = stab S := by
  ext x
  simp only [mem_stab_iff]
  constructor
  · intro hx
    calc shift x S = shift (-g) (shift (g + x) S) := by rw [← shift_add]; simp
      _ = shift (-g) (shift x (shift g S)) := by rw [add_comm g x, shift_add]
      _ = shift (-g) (shift g S) := by rw [hx]
      _ = S := by rw [← shift_add]; simp
  · intro hx
    rw [← shift_add, add_comm, shift_add, hx]

omit [Fintype G] in
lemma stab_add_right_le (A B : Finset G) : stab B ≤ stab (A + B) := by
  intro g hg
  rw [mem_stab_iff] at hg ⊢
  rw [shift_add_right, hg]

-- Step helper for DeVos's Kneser proof: properties of (X, Y) inside cosets u+H, v+H
private lemma kneser_devos_step
    {A B₁ C : Finset G} {x y u v : G} {X Y : Finset G}
    (hC_sub : C ⊆ A + B₁)
    (hC_disj : Disjoint C (shift (x + y) (subgroupFinset (stab C))))
    (hxy_nsub : ¬ shift (x + y) (subgroupFinset (stab C)) ⊆ A + B₁)
    (hXA : X ⊆ A) (hYB : Y ⊆ B₁) (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hXu : X ⊆ shift u (subgroupFinset (stab C)))
    (hYv : Y ⊆ shift v (subgroupFinset (stab C)))
    (huv : u + v = x + y) :
    let H := stab C
    let Hi := stab (X + Y)
    Hi < H ∧
    stab (C ∪ (X + Y)) = Hi ∧
    Disjoint C (X + Y) ∧
    X + Y ⊆ A + B₁ ∧
    (subgroupFinset Hi).card < (subgroupFinset H).card ∧
    (subgroupFinset Hi).card ∣ (subgroupFinset H).card ∧
    (subgroupFinset Hi).card ∣ (X + subgroupFinset Hi).card ∧
    (subgroupFinset Hi).card ∣ (Y + subgroupFinset Hi).card := by
  set H := stab C
  set Hi := stab (X + Y)
  have hXY_coset : X + Y ⊆ shift (x + y) (subgroupFinset H) := by
    intro z hz
    rcases 𝒣.mp hz with ⟨a1, ha1, b1, hb1, rfl⟩
    have h1 : a1 - u ∈ H := mem_subgroupFinset.mp (mem_shift.mp (hXu ha1))
    have h2 : b1 - v ∈ H := mem_subgroupFinset.mp (mem_shift.mp (hYv hb1))
    rw [mem_shift, mem_subgroupFinset]
    have heq : a1 + b1 - (x + y) = (a1 - u) + (b1 - v) := by rw [← huv]; abel
    rw [heq]; exact H.add_mem h1 h2
  have hXY_sub : X + Y ⊆ A + B₁ := Ą                     hXA hYB
  have hXY_disj : Disjoint C (X + Y) := Disjoint.mono_right hXY_coset hC_disj
  have hHi_le : Hi ≤ H := by
    intro g hg
    rcases hXne.add hYne with ⟨w, hw⟩
    have hgw : g + w ∈ X + Y := by
      rw [← mem_stab_iff.mp hg, mem_shift]; simpa using hw
    have h1 : w - (x + y) ∈ H := mem_subgroupFinset.mp (mem_shift.mp (hXY_coset hw))
    have h2 : g + w - (x + y) ∈ H := mem_subgroupFinset.mp (mem_shift.mp (hXY_coset hgw))
    have heq : g = (g + w - (x + y)) - (w - (x + y)) := by abel
    rw [heq]; exact H.sub_mem h2 h1
  have hHi_lt : Hi < H := by
    refine lt_of_le_of_ne hHi_le ?_
    intro heq
    apply hxy_nsub
    rcases hXne.add hYne with ⟨w, hw⟩
    have h1 : w - (x + y) ∈ H := mem_subgroupFinset.mp (mem_shift.mp (hXY_coset hw))
    intro z hz
    have h2 : z - (x + y) ∈ H := mem_subgroupFinset.mp (mem_shift.mp hz)
    have hdiff : z - w ∈ Hi := by
      rw [heq]
      have : z - w = (z - (x + y)) - (w - (x + y)) := by abel
      rw [this]; exact H.sub_mem h2 h1
    have hzXY : z ∈ X + Y := by
      rw [← mem_stab_iff.mp hdiff, mem_shift]; simpa using hw
    exact hXY_sub hzXY
  set Ci := C ∪ (X + Y)
  have hstabCi : stab Ci = Hi := by
    apply le_antisymm
    · intro g hg
      rw [mem_stab_iff] at hg ⊢
      have hgH : g ∈ H := by
        by_contra hng
        rcases hXne.add hYne with ⟨w, hw⟩
        have hgwCi : g + w ∈ Ci := by
          rw [← hg, mem_shift]
          have hsub_eq : g + w - g = w := by abel
          rw [hsub_eq]
          exact 𝒾 C hw
        have hgwC : g + w ∈ C := by
          rcases 𝒼.mp hgwCi with h1 | h2
          · exact h1
          · exfalso; apply hng
            have h1 := mem_subgroupFinset.mp (mem_shift.mp (hXY_coset hw))
            have h2 := mem_subgroupFinset.mp (mem_shift.mp (hXY_coset h2))
            have : g = (g + w - (x + y)) - (w - (x + y)) := by abel
            rw [this]; exact H.sub_mem h2 h1
        apply hxy_nsub
        intro z hz
        have h1 := mem_subgroupFinset.mp (mem_shift.mp (hXY_coset hw))
        have h2 := mem_subgroupFinset.mp (mem_shift.mp hz)
        have hdiff : z - w ∈ H := by
          have : z - w = (z - (x + y)) - (w - (x + y)) := by abel
          rw [this]; exact H.sub_mem h2 h1
        have hgzC : g + z ∈ C := by
          rw [← mem_stab_iff.mp hdiff, mem_shift]
          have : g + z - (z - w) = g + w := by abel
          rw [this]; exact hgwC
        have hzCi : z ∈ Ci := by
          have hneg : shift (-g) Ci = Ci := (stab Ci).neg_mem hg
          rw [← hneg, mem_shift]
          have : z - (-g) = g + z := by abel
          rw [this]; exact 𝓀 _ hgzC
        exact 𝓁 hC_sub hXY_sub hzCi
      ext z
      have hgC : shift g C = C := hgH
      have hngC : shift (-g) C = C := H.neg_mem hgH
      simp only [mem_shift]
      constructor
      · intro hz
        have hzCi : z ∈ Ci := by
          rw [← hg, mem_shift]; exact 𝒾 C hz
        rcases 𝒼.mp hzCi with hzC | hzXY
        · exfalso
          have : z - g ∈ C := by rw [← hngC, mem_shift]; simpa [sub_eq_add_neg] using hzC
          exact 𝒥.mp hXY_disj this hz
        · exact hzXY
      · intro hz
        have hneg_z : z - g ∈ Ci := by
          have hng : shift (-g) Ci = Ci := (stab Ci).neg_mem hg
          rw [← hng, mem_shift]
          have : z - g - (-g) = z := by abel
          rw [this]; exact 𝒾 C hz
        rcases 𝒼.mp hneg_z with h1 | h2
        · exfalso
          have : z ∈ C := by rw [← hgC, mem_shift]; exact h1
          exact 𝒥.mp hXY_disj this hz
        · exact h2
    · intro g hg
      rw [mem_stab_iff] at hg ⊢
      have hgC : shift g C = C := hHi_le hg
      rw [shift_union, hgC, hg]
  have hHi_card_lt : (subgroupFinset Hi).card < (subgroupFinset H).card := by
    apply 𝕃
    refine ⟨fun z hz => mem_subgroupFinset.mpr (hHi_le (mem_subgroupFinset.mp hz)), ?_⟩
    intro hsub
    apply hHi_lt.ne
    exact le_antisymm hHi_le fun z hz => mem_subgroupFinset.mp (hsub (mem_subgroupFinset.mpr hz))
  have hdvd1 : (subgroupFinset Hi).card ∣ (subgroupFinset H).card := by
    have hHiH : Hi ≤ stab (subgroupFinset H) := by
      intro g hg
      rw [mem_stab_iff]
      ext z; simp only [mem_shift, mem_subgroupFinset]
      exact ⟨fun h => by simpa using H.add_mem h (hHi_le hg),
             fun h => H.sub_mem h (hHi_le hg)⟩
    exact card_dvd_of_le_stab hHiH
  have hdvd2 : (subgroupFinset Hi).card ∣ (X + subgroupFinset Hi).card := by
    rw [card_quotient_image_mul]; exact dvd_mul_left _ _
  have hdvd3 : (subgroupFinset Hi).card ∣ (Y + subgroupFinset Hi).card := by
    rw [card_quotient_image_mul]; exact dvd_mul_left _ _
  exact ⟨hHi_lt, hstabCi, hXY_disj, hXY_sub, hHi_card_lt, hdvd1, hdvd2, hdvd3⟩

-- Quotient reduction step for Kneser's theorem
private lemma kneser_quotient_step {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty)
    (hK : stab (A + B) ≠ ⊥)
    (ih : ∀ [Fintype (G ⧸ stab (A + B))] (A' B' : Finset (G ⧸ stab (A + B))),
      A'.Nonempty → B'.Nonempty →
      (A' + B').card + A'.card < (A + B).card + A.card →
      (A' + subgroupFinset (stab (A' + B'))).card +
        (B' + subgroupFinset (stab (A' + B'))).card ≤
      (A' + B').card + (subgroupFinset (stab (A' + B'))).card) :
    (A + subgroupFinset (stab (A + B))).card + (B + subgroupFinset (stab (A + B))).card ≤
      (A + B).card + (subgroupFinset (stab (A + B))).card := by
  set K := stab (A + B)
  have hfinK : Finite (G ⧸ K) := 𝕀 (QuotientAddGroup.mk' K) (QuotientAddGroup.mk'_surjective K)
  let : Fintype (G ⧸ K) := 𝔃 (G ⧸ K)
  have hKcard : 1 < (subgroupFinset K).card := card_subgroupFinset_gt_one hK
  let φ := QuotientAddGroup.mk' K
  let A' := A.image φ
  let B' := B.image φ
  have hA' : A'.Nonempty := hA.image φ
  have hB' : B'.Nonempty := hB.image φ
  have hAB' : A' + B' = (A + B).image φ := by
    ext q
    constructor
    · intro hq
      rcases 𝒣.mp hq with ⟨qa, hqa, qb, hqb, rfl⟩
      rcases 𝒡.mp hqa with ⟨a, ha, rfl⟩
      rcases 𝒡.mp hqb with ⟨b, hb, rfl⟩
      exact 𝒡.mpr ⟨a + b, 𝒣.mpr ⟨a, ha, b, hb, rfl⟩, map_add φ a b⟩
    · intro hq
      rcases 𝒡.mp hq with ⟨w, hw, rfl⟩
      rcases 𝒣.mp hw with ⟨a, ha, b, hb, rfl⟩
      exact 𝒣.mpr ⟨φ a, 𝓣 φ ha,
        φ b, 𝓣 φ hb, (map_add φ a b).symm⟩
  have hxiff : ∀ x : G, φ x ∈ (A + B).image φ ↔ x ∈ A + B := by
    intro x
    constructor
    · intro hx
      rcases 𝒡.mp hx with ⟨y, hy, hyx⟩
      have hdiff : x - y ∈ K := by
        have h1 : -y + x ∈ K := QuotientAddGroup.eq.mp hyx
        simpa [sub_eq_add_neg, add_comm] using h1
      have hmem : y + (x - y) ∈ A + B := by
        rw [← add_stab_eq (A + B)]
        exact 𝒣.mpr ⟨y, hy, x - y, mem_subgroupFinset.mpr hdiff, rfl⟩
      simpa using hmem
    · intro hx; exact 𝓣 φ hx
  have hstab' : stab (A' + B') = ⊥ := by
    ext q
    simp only [mem_stab_iff, AddSubgroup.mem_bot]
    refine QuotientAddGroup.induction_on q fun g => ?_
    constructor
    · intro hq
      have hgK : g ∈ K := by
        rw [mem_stab_iff]
        ext x
        rw [mem_shift]
        have h1 : φ x ∈ A' + B' ↔ φ (x - g) ∈ A' + B' := by
          nth_rw 1 [← hq]
          rw [mem_shift, show (↑g : G ⧸ K) = φ g from rfl, ← map_sub]
        rw [hAB'] at h1
        rw [← hxiff x, ← hxiff (x - g)]
        exact h1.symm
      exact (QuotientAddGroup.eq_zero_iff g).mpr hgK
    · intro hq; rw [hq]; exact shift_zero _
  have hcardAB : (A + B).card = (A' + B').card * (subgroupFinset K).card := by
    rw [hAB', ← card_quotient_image_mul, add_stab_eq]
  have hcardA : (A + subgroupFinset K).card = A'.card * (subgroupFinset K).card :=
    card_quotient_image_mul A K
  have hcardB : (B + subgroupFinset K).card = B'.card * (subgroupFinset K).card :=
    card_quotient_image_mul B K
  have hABpos : 0 < (A' + B').card := (hA'.add hB').card_pos
  have hlt : (A' + B').card + A'.card < (A + B).card + A.card := by
    have hA'le : A'.card ≤ A.card := 𝓬
    have hABlt : (A' + B').card < (A + B).card := by rw [hcardAB]; nlinarith
    omega
  have hIH := ih A' B' hA' hB' hlt
  rw [hstab', subgroupFinset_bot, add_singleton_zero, add_singleton_zero, 𝓉] at hIH
  rw [hcardA, hcardB, hcardAB]
  have : (A'.card + B'.card) * (subgroupFinset K).card ≤
      ((A' + B').card + 1) * (subgroupFinset K).card := 𝒷 _ hIH
  linarith

-- Contradiction step when minimal convergent C has nontrivial stabilizer H
private lemma kneser_conv_contradiction {A B₁ C : Finset G}
    (hK₁ : stab (A + B₁) = ⊥)
    (hA_inter : (A ∩ B₁).Nonempty)
    (hC_sub : C ⊆ A + B₁)
    (hC_conv : (A ∩ B₁).card + ((A ∪ B₁) + subgroupFinset (stab C)).card ≤
      C.card + (subgroupFinset (stab C)).card)
    (hmin : ∀ C' : Finset G, C' ⊆ A + B₁ →
      (A ∩ B₁).card + ((A ∪ B₁) + subgroupFinset (stab C')).card ≤
        C'.card + (subgroupFinset (stab C')).card →
      (subgroupFinset (stab C)).card ≤ (subgroupFinset (stab C')).card)
    (hH : stab C ≠ ⊥)
    (ih : ∀ (X Y : Finset G), X.Nonempty → Y.Nonempty →
      (X + Y).card + X.card < (A + B₁).card + A.card →
      (X + subgroupFinset (stab (X + Y))).card + (Y + subgroupFinset (stab (X + Y))).card ≤
        (X + Y).card + (subgroupFinset (stab (X + Y))).card) : False := by
  set H := stab C
  have hHgt1 : 1 < (subgroupFinset H).card := card_subgroupFinset_gt_one hH
  have hAB_lt : (A + B₁).card + 1 < (A ∩ B₁).card + (A ∪ B₁).card := by
    by_contra hge; push Not at hge
    have := hmin (A + B₁) 𝕟 (by
      rw [hK₁, subgroupFinset_bot, add_singleton_zero, 𝓉]; exact hge)
    rw [hK₁, subgroupFinset_bot, 𝓉] at this; omega
  have hC_nonempty : C.Nonempty := by
    by_contra hCe
    rw [𝓖] at hCe
    rcases hA_inter with ⟨a, ha_mem⟩
    have ha : a ∈ A ∪ B₁ := 𝓀 _ (𝒩.mp ha_mem).1
    have h1 : (A ∩ B₁).card + ((A ∪ B₁) + subgroupFinset H).card ≤
        (subgroupFinset H).card := by
      have := hC_conv
      rw [hCe, 𝕊, zero_add] at this
      exact this
    have h2 : (subgroupFinset H).card ≤
        ((A ∪ B₁) + subgroupFinset H).card := by
      have hsub : shift a (subgroupFinset H) ⊆
          (A ∪ B₁) + subgroupFinset H := fun z hz =>
        𝒣.mpr ⟨a, ha, z - a, mem_shift.mp hz, by abel⟩
      rw [← card_shift a]; exact 𝒠 hsub
    have h3 : 0 < (A ∩ B₁).card := 𝒪.mpr               ⟨a, ha_mem⟩
    omega
  have hex_xy : ∃ x ∈ A, ∃ y ∈ B₁, ¬ shift (x + y) (subgroupFinset H) ⊆ A + B₁ := by
    by_contra hall; push Not at hall
    have hle : H ≤ stab (A + B₁) := by
      intro g hg
      rw [mem_stab_iff]
      apply 𝓌 _ (by rw [card_shift])
      intro z hz
      rcases 𝒣.mp (mem_shift.mp hz) with ⟨x, hx, y, hy, hxy⟩
      apply hall x hx y hy
      rw [mem_shift, mem_subgroupFinset]
      have : z - (x + y) = g := by
        calc z - (x + y) = z - (z - g) := by rw [← hxy]
          _ = g := by abel
      rw [this]; exact hg
    rw [hK₁] at hle; exact hH (le_antisymm hle bot_le)
  rcases hex_xy with ⟨x, hxA, y, hyB, hxy_nsub⟩
  have hC_disj : Disjoint C (shift (x + y) (subgroupFinset H)) := by
    rw [𝒥]
    intro z hzC hzH
    apply hxy_nsub
    intro w hw
    have hdiff : w - z ∈ H := by
      have : w - z = (w - (x + y)) - (z - (x + y)) := by abel
      rw [this]
      exact H.sub_mem (mem_subgroupFinset.mp (mem_shift.mp hw))
        (mem_subgroupFinset.mp (mem_shift.mp hzH))
    have hwC : w ∈ C := by rw [← mem_stab_iff.mp hdiff, mem_shift]; simpa using hzC
    exact hC_sub hwC
  set A1 := A ∩ shift x (subgroupFinset H)
  set A2 := A ∩ shift y (subgroupFinset H)
  set B1' := B₁ ∩ shift y (subgroupFinset H)
  set B2' := B₁ ∩ shift x (subgroupFinset H)
  have hA1_ne : A1.Nonempty := ⟨x, 𝒩.mpr ⟨hxA, by simp [zero_mem_subgroupFinset]⟩⟩
  have hB1'_ne : B1'.Nonempty := ⟨y, 𝒩.mpr                ⟨hyB, by simp [zero_mem_subgroupFinset]⟩⟩
  obtain ⟨hH1_lt, hstab1, hdisj1, hsub1, hH1_clt, hdvdH1, hdvdA1, hdvdB1⟩ :=
    kneser_devos_step hC_sub hC_disj hxy_nsub 𝓂 𝓂
      hA1_ne hB1'_ne 𝓿 𝓿 rfl
  set H1 := stab (A1 + B1')
  have hIH1 : (A1 + subgroupFinset H1).card + (B1' + subgroupFinset H1).card ≤
      (A1 + B1').card + (subgroupFinset H1).card := by
    have h1 : C.card + (A1 + B1').card ≤ (A + B₁).card := by
      rw [← 𝒲 hdisj1]
      exact 𝒠 (𝓁 hC_sub hsub1)
    have h2 : A1.card ≤ A.card := 𝒠 𝓂
    have h3 : 0 < C.card := hC_nonempty.card_pos
    exact ih A1 B1' hA1_ne hB1'_ne (by omega)
  have hkey1 : ((A ∪ B₁) + subgroupFinset H).card + (A1 + subgroupFinset H1).card +
      (B1' + subgroupFinset H1).card <
      ((A ∪ B₁) + subgroupFinset H1).card + (subgroupFinset H).card := by
    have hnot : (C ∪ (A1 + B1')).card + (subgroupFinset H1).card <
        (A ∩ B₁).card + ((A ∪ B₁) + subgroupFinset H1).card := by
      by_contra hge; push Not at hge
      have hle := hmin (C ∪ (A1 + B1')) (𝓁 hC_sub hsub1) (by rwa [hstab1])
      rw [hstab1] at hle
      change (subgroupFinset H).card ≤ (subgroupFinset H1).card at hle
      change (subgroupFinset H1).card < (subgroupFinset H).card at hH1_clt
      omega
    have hcu : (C ∪ (A1 + B1')).card = C.card + (A1 + B1').card := 𝒲 hdisj1
    rw [hcu] at hnot
    change (A ∩ B₁).card + ((A ∪ B₁) + subgroupFinset H).card ≤
      C.card + (subgroupFinset H).card at hC_conv
    omega
  have hdiff_ge : ∀ (u : G) (hu : u ∈ A ∪ B₁) (W : Finset G),
      (shift u (subgroupFinset H)) ∩ ((A ∪ B₁) + subgroupFinset H1) ⊆ W →
      W ⊆ shift u (subgroupFinset H) →
      (subgroupFinset H).card - W.card + ((A ∪ B₁) + subgroupFinset H1).card ≤
        ((A ∪ B₁) + subgroupFinset H).card := by
    intro u hu W hW1 hW2
    have hsub_u : shift u (subgroupFinset H) ⊆ (A ∪ B₁) + subgroupFinset H := fun z hz =>
      𝒣.mpr ⟨u, hu, z - u, mem_shift.mp hz, by abel⟩
    have hdisj : Disjoint ((A ∪ B₁) + subgroupFinset H1) (shift u (subgroupFinset H) \ W) := by
      rw [𝒥]; intro z hz1 hz2
      rcases 𝓄.mp hz2 with ⟨hzu, hznW⟩
      exact hznW (hW1 (𝒩.mpr ⟨hzu, hz1⟩))
    have hcard : ((A ∪ B₁ + subgroupFinset H1) ∪ (shift u (subgroupFinset H) \ W)).card ≤
        (A ∪ B₁ + subgroupFinset H).card := 𝒠 (𝓁 (add_subgroup_mono hH1_lt.le)
        (𝔡.trans hsub_u))
    rw [𝒲 hdisj, 𝓅 hW2, card_shift] at hcard
    omega
  have hinter_coset : ∀ (u : G),
      (shift u (subgroupFinset H)) ∩ ((A ∪ B₁) + subgroupFinset H1) ⊆
        ((A ∪ B₁) ∩ shift u (subgroupFinset H)) + subgroupFinset H1 := by
    intro u z hz
    rcases 𝒩.mp hz with ⟨hzu, hzadd⟩
    rcases 𝒣.mp hzadd with ⟨w, hw, h1, hh1, rfl⟩
    have hw_c : w ∈ shift u (subgroupFinset H) := by
      rw [mem_shift, mem_subgroupFinset]
      have : w - u = (w + h1 - u) - h1 := by abel
      rw [this]
      exact H.sub_mem (mem_subgroupFinset.mp (mem_shift.mp hzu))
        (hH1_lt.le (mem_subgroupFinset.mp hh1))
    exact 𝒣.mpr ⟨w, 𝒩.mpr ⟨hw, hw_c⟩, h1, hh1, rfl⟩
  have hB2'_ne : B2'.Nonempty := by
    by_contra hBe; rw [𝓖] at hBe
    have hEq : (A ∪ B₁) ∩ shift x (subgroupFinset H) = A1 := by
      ext z; simp only [𝒩, 𝒼, A1]
      refine ⟨fun ⟨hz, hzx⟩ => hz.elim (fun h => ⟨h, hzx⟩) fun h => ?_,
              fun ⟨h, hzx⟩ => ⟨Or.inl h, hzx⟩⟩
      have : z ∈ B2' := 𝒩.mpr ⟨h, hzx⟩
      rw [hBe] at this; exact absurd this (𝔢 z)
    have hsubA1 : A1 + subgroupFinset H1 ⊆ shift x (subgroupFinset H) := fun z hz => by
      rcases 𝒣.mp hz with ⟨w, hw, h1, hh1, rfl⟩
      rw [mem_shift, mem_subgroupFinset]
      have : w + h1 - x = (w - x) + h1 := by abel
      rw [this]
      exact H.add_mem (mem_subgroupFinset.mp (mem_shift.mp (𝒩.mp hw).2))
        (hH1_lt.le (mem_subgroupFinset.mp hh1))
    have hdg := hdiff_ge x (𝓀 _ hxA) (A1 + subgroupFinset H1)
      (by rw [← hEq]; exact hinter_coset x) hsubA1
    have hB1_pos : 0 < (B1' + subgroupFinset H1).card :=
      (hB1'_ne.add ⟨0, zero_mem_subgroupFinset H1⟩).card_pos
    omega
  have hA2_ne : A2.Nonempty := by
    by_contra hAe; rw [𝓖] at hAe
    have hEq : (A ∪ B₁) ∩ shift y (subgroupFinset H) = B1' := by
      ext z; simp only [𝒩, 𝒼, B1']
      refine ⟨fun ⟨hz, hzy⟩ => hz.elim (fun h => ?_) fun h => ⟨h, hzy⟩,
              fun ⟨h, hzy⟩ => ⟨Or.inr h, hzy⟩⟩
      have : z ∈ A2 := 𝒩.mpr ⟨h, hzy⟩
      rw [hAe] at this; exact absurd this (𝔢 z)
    have hsubB1 : B1' + subgroupFinset H1 ⊆ shift y (subgroupFinset H) := fun z hz => by
      rcases 𝒣.mp hz with ⟨w, hw, h1, hh1, rfl⟩
      rw [mem_shift, mem_subgroupFinset]
      have : w + h1 - y = (w - y) + h1 := by abel
      rw [this]
      exact H.add_mem (mem_subgroupFinset.mp (mem_shift.mp (𝒩.mp hw).2))
        (hH1_lt.le (mem_subgroupFinset.mp hh1))
    have hdg := hdiff_ge y (𝒾 _ hyB) (B1' + subgroupFinset H1)
      (by rw [← hEq]; exact hinter_coset y) hsubB1
    have hA1_pos : 0 < (A1 + subgroupFinset H1).card :=
      (hA1_ne.add ⟨0, zero_mem_subgroupFinset H1⟩).card_pos
    omega
  have hcoset_ne : shift x (subgroupFinset H) ≠ shift y (subgroupFinset H) := by
    intro hEq
    have hAB_eq : (A ∪ B₁) ∩ shift x (subgroupFinset H) = A1 ∪ B1' := by
      ext z; simp only [𝒩, 𝒼, A1, B1', hEq]
      exact ⟨fun ⟨h, hc⟩ => h.elim (fun ha => Or.inl ⟨ha, hc⟩) (fun hb => Or.inr ⟨hb, hc⟩),
             fun h => h.elim (fun ⟨ha, hc⟩ => ⟨Or.inl ha, hc⟩) (fun ⟨hb, hc⟩ => ⟨Or.inr hb, hc⟩)⟩
    have hsub_u : (A1 ∪ B1') + subgroupFinset H1 ⊆ shift x (subgroupFinset H) := fun z hz => by
      rcases 𝒣.mp hz with ⟨w, hw, h1, hh1, rfl⟩
      have hw_c : w ∈ shift x (subgroupFinset H) :=
        (𝒼.mp hw).elim (fun h => (𝒩.mp h).2)
          (fun h => hEq ▸ (𝒩.mp h).2)
      rw [mem_shift, mem_subgroupFinset]
      have : w + h1 - x = (w - x) + h1 := by abel
      rw [this]
      exact H.add_mem (mem_subgroupFinset.mp (mem_shift.mp hw_c))
        (hH1_lt.le (mem_subgroupFinset.mp hh1))
    have hdg := hdiff_ge x (𝓀 _ hxA) ((A1 ∪ B1') + subgroupFinset H1)
      (by rw [← hAB_eq]; exact hinter_coset x) hsub_u
    have hcard_u : ((A1 ∪ B1') + subgroupFinset H1).card ≤
        (A1 + subgroupFinset H1).card + (B1' + subgroupFinset H1).card := by
      rw [𝖅]; exact 𝓜 _ _
    omega
  have hcoset_disj : Disjoint (shift x (subgroupFinset H)) (shift y (subgroupFinset H)) := by
    rw [𝒥]; intro z hzx hzy; apply hcoset_ne
    have hxyH : x - y ∈ H := by
      have : x - y = (z - y) - (z - x) := by abel
      rw [this]
      exact H.sub_mem (mem_subgroupFinset.mp (mem_shift.mp hzy))
        (mem_subgroupFinset.mp (mem_shift.mp hzx))
    ext w; simp only [mem_shift, mem_subgroupFinset]
    exact ⟨fun h => by
      have : w - y = (w - x) + (x - y) := by abel
      rw [this]; exact H.add_mem h hxyH,
      fun h => by
      have : w - x = (w - y) - (x - y) := by abel
      rw [this]; exact H.sub_mem h hxyH⟩
  obtain ⟨hH2_lt, hstab2, hdisj2, hsub2, hH2_clt, hdvdH2, hdvdA2, hdvdB2⟩ :=
    kneser_devos_step hC_sub hC_disj hxy_nsub 𝓂 𝓂
      hA2_ne hB2'_ne 𝓿 𝓿 (add_comm y x)
  set H2 := stab (A2 + B2')
  have hIH2 : (A2 + subgroupFinset H2).card + (B2' + subgroupFinset H2).card ≤
      (A2 + B2').card + (subgroupFinset H2).card := by
    have h1 : C.card + (A2 + B2').card ≤ (A + B₁).card := by
      rw [← 𝒲 hdisj2]
      exact 𝒠 (𝓁 hC_sub hsub2)
    have h2 : A2.card ≤ A.card := 𝒠 𝓂
    have h3 : 0 < C.card := hC_nonempty.card_pos
    exact ih A2 B2' hA2_ne hB2'_ne (by omega)
  have hkey2 : ((A ∪ B₁) + subgroupFinset H).card + (A2 + subgroupFinset H2).card +
      (B2' + subgroupFinset H2).card <
      ((A ∪ B₁) + subgroupFinset H2).card + (subgroupFinset H).card := by
    have hnot : (C ∪ (A2 + B2')).card + (subgroupFinset H2).card <
        (A ∩ B₁).card + ((A ∪ B₁) + subgroupFinset H2).card := by
      by_contra hge; push Not at hge
      have hle := hmin (C ∪ (A2 + B2')) (𝓁 hC_sub hsub2) (by rwa [hstab2])
      rw [hstab2] at hle
      change (subgroupFinset H).card ≤ (subgroupFinset H2).card at hle
      change (subgroupFinset H2).card < (subgroupFinset H).card at hH2_clt
      omega
    have hcu : (C ∪ (A2 + B2')).card = C.card + (A2 + B2').card := 𝒲 hdisj2
    rw [hcu] at hnot
    change (A ∩ B₁).card + ((A ∪ B₁) + subgroupFinset H).card ≤
      C.card + (subgroupFinset H).card at hC_conv
    omega
  have heq2 : ∀ (X Y : Finset G) (Hi : AddSubgroup G),
      Hi < H →
      ((A ∪ B₁) + subgroupFinset H).card + (X + subgroupFinset Hi).card +
        (Y + subgroupFinset Hi).card <
        ((A ∪ B₁) + subgroupFinset Hi).card + (subgroupFinset H).card →
      (subgroupFinset Hi).card ∣ (subgroupFinset H).card →
      (subgroupFinset Hi).card ∣ (X + subgroupFinset Hi).card →
      (subgroupFinset Hi).card ∣ (Y + subgroupFinset Hi).card →
      X.card + Y.card + (subgroupFinset Hi).card ≤ (subgroupFinset H).card := by
    intro X Y Hi hlt hkey hdH hdX hdY
    have hmon : ((A ∪ B₁) + subgroupFinset Hi).card ≤ ((A ∪ B₁) + subgroupFinset H).card := 𝒠 (add_subgroup_mono hlt.le)
    rcases hdH with ⟨qH, hqH⟩; rcases hdX with ⟨qX, hqX⟩; rcases hdY with ⟨qY, hqY⟩
    have hpos := card_subgroupFinset_pos Hi
    have hqlt : qX + qY < qH := by nlinarith
    have h1 := 𝒠 (subset_add_subgroup X Hi)
    have h2 := 𝒠 (subset_add_subgroup Y Hi)
    nlinarith
  have heq2_1 := heq2 A1 B1' H1 hH1_lt hkey1 hdvdH1 hdvdA1 hdvdB1
  have heq2_2 := heq2 A2 B2' H2 hH2_lt hkey2 hdvdH2 hdvdA2 hdvdB2
  set S := shift x (subgroupFinset H) \ (A1 ∪ B2')
  set T := shift y (subgroupFinset H) \ (A2 ∪ B1')
  have hST_disj : Disjoint S T := Disjoint.mono 𝔡 𝔡 hcoset_disj
  have hS_disj_U : Disjoint S (A ∪ B₁) := by
    rw [𝒥]; intro z hzS hzU
    rcases 𝓄.mp hzS with ⟨hzx, hzn⟩
    exact hzn ((𝒼.mp hzU).elim
      (fun h => 𝓀 _ (𝒩.mpr ⟨h, hzx⟩))
      (fun h => 𝒾 _ (𝒩.mpr ⟨h, hzx⟩)))
  have hT_disj_U : Disjoint T (A ∪ B₁) := by
    rw [𝒥]; intro z hzT hzU
    rcases 𝓄.mp hzT with ⟨hzy, hzn⟩
    exact hzn ((𝒼.mp hzU).elim
      (fun h => 𝓀 _ (𝒩.mpr ⟨h, hzy⟩))
      (fun h => 𝒾 _ (𝒩.mpr ⟨h, hzy⟩)))
  have hUH_ge : S.card + T.card + (A ∪ B₁).card ≤ ((A ∪ B₁) + subgroupFinset H).card := by
    have hsub : (S ∪ T) ∪ (A ∪ B₁) ⊆ (A ∪ B₁) + subgroupFinset H := 𝓁 (𝓁
        (fun z hz => 𝒣.mpr ⟨x, 𝓀 _ hxA, z - x,
          mem_shift.mp (𝓄.mp hz).1, by abel⟩)
        (fun z hz => 𝒣.mpr ⟨y, 𝒾 _ hyB, z - y,
          mem_shift.mp (𝓄.mp hz).1, by abel⟩))
        (subset_add_subgroup _ _)
    have hcard := 𝒠 hsub
    rw [𝒲 (𝖗.mpr ⟨hS_disj_U, hT_disj_U⟩), 𝒲 hST_disj] at hcard
    exact hcard
  have hC_1 : C.card + (A1 + B1').card ≤ (A + B₁).card := by
    rw [← 𝒲 hdisj1]
    exact 𝒠 (𝓁 hC_sub hsub1)
  have hC_2 : C.card + (A2 + B2').card ≤ (A + B₁).card := by
    rw [← 𝒲 hdisj2]
    exact 𝒠 (𝓁 hC_sub hsub2)
  have hA1_le := 𝒠 (subset_add_subgroup A1 H1)
  have hB1_le := 𝒠 (subset_add_subgroup B1' H1)
  have hA2_le := 𝒠 (subset_add_subgroup A2 H2)
  have hB2_le := 𝒠 (subset_add_subgroup B2' H2)
  have hH_le_x : (subgroupFinset H).card ≤ S.card + A1.card + B2'.card := by
    have hcov : shift x (subgroupFinset H) ⊆ S ∪ (A1 ∪ B2') := fun z hz =>
      if h : z ∈ A1 ∪ B2' then 𝒾 _ h
      else 𝓀 _ (𝓄.mpr ⟨hz, h⟩)
    have := 𝒠 hcov; rw [card_shift] at this
    have := 𝓜 S (A1 ∪ B2'); have := 𝓜 A1 B2'; omega
  have hH_le_y : (subgroupFinset H).card ≤ T.card + A2.card + B1'.card := by
    have hcov : shift y (subgroupFinset H) ⊆ T ∪ (A2 ∪ B1') := fun z hz =>
      if h : z ∈ A2 ∪ B1' then 𝒾 _ h
      else 𝓀 _ (𝓄.mpr ⟨hz, h⟩)
    have := 𝒠 hcov; rw [card_shift] at this
    have := 𝓜 T (A2 ∪ B1'); have := 𝓜 A2 B1'; omega
  omega

-- Main Kneser induction
lemma kneser_aux : ∀ (N : ℕ) {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G), A.Nonempty → B.Nonempty → (A + B).card + A.card ≤ N →
    (A + subgroupFinset (stab (A + B))).card + (B + subgroupFinset (stab (A + B))).card ≤
      (A + B).card + (subgroupFinset (stab (A + B))).card := by
  intro N
  induction N using 𝔿 with
  | h N ih =>
    intro G _ _ _ A B hA hB hN
    set K := stab (A + B)
    by_cases hK : K ≠ ⊥
    · exact kneser_quotient_step hA hB hK fun A' B' hA' hB' hlt =>
        ih _ (lt_of_lt_of_le hlt hN) A' B' hA' hB' le_rfl
    push Not at hK
    rw [hK, subgroupFinset_bot, add_singleton_zero,
      add_singleton_zero, 𝓉]
    by_cases hA1 : A.card ≤ 1
    · rcases 𝕆.mp (le_antisymm hA1 hA.card_pos) with ⟨a, rfl⟩
      rw [show ({a} : Finset G) + B = shift a B by
        ext x; simp only [𝒣, 𝒢, mem_shift]
        exact ⟨fun ⟨_, h1, z, hz, h2⟩ => by
          have : x - a = z := by subst h1; rw [← h2]; abel
          rwa [this],
          fun hx => ⟨a, rfl, x - a, hx, by abel⟩⟩,
        card_shift, 𝓉]
      omega
    push Not at hA1
    rcases 𝖏.mp hA1 with ⟨a, ha, a', ha', haa'⟩
    have hnotstab : a' - a ∉ stab B := fun hmem => by
      have : a' - a ∈ K := stab_add_right_le A B hmem
      rw [hK, AddSubgroup.mem_bot, sub_eq_zero] at this
      exact haa' this.symm
    have hnb : ∃ b ∈ B, (a' - a) + b ∉ B := by
      by_contra hall; push Not at hall
      apply hnotstab
      rw [mem_stab_iff]
      apply 𝓌 _ (by rw [card_shift])
      intro z hz
      have h1 : z - (a' - a) ∈ B := mem_shift.mp hz
      have h2 := hall (z - (a' - a)) h1
      have : (a' - a) + (z - (a' - a)) = z := by abel
      rwa [this] at h2
    rcases hnb with ⟨b, hb, hnotB⟩
    set B₁ : Finset G := shift (a - b) B
    have hB₁_card : B₁.card = B.card := card_shift _ _
    have hAB₁_eq : A + B₁ = shift (a - b) (A + B) := (shift_add_right (a - b) A B).symm
    have hAB₁_card : (A + B₁).card = (A + B).card := by rw [hAB₁_eq, card_shift]
    have hK₁ : stab (A + B₁) = ⊥ := by rw [hAB₁_eq, stab_shift]; exact hK
    have ha_mem : a ∈ A ∩ B₁ := by
      refine 𝒩.mpr ⟨ha, mem_shift.mpr ?_⟩
      have : a - (a - b) = b := by abel
      rw [this]; exact hb
    have ha'_nmem : a' ∉ A ∩ B₁ := by
      intro hmem
      have h1 := mem_shift.mp (𝒩.mp hmem).2
      have : a' - (a - b) = (a' - a) + b := by abel
      rw [this] at h1; exact hnotB h1
    suffices hmain : A.card + B₁.card ≤ (A + B₁).card + 1 by omega
    let IsConv (C : Finset G) : Prop :=
      C ⊆ A + B₁ ∧
      (A ∩ B₁).card + ((A ∪ B₁) + subgroupFinset (stab C)).card ≤
        C.card + (subgroupFinset (stab C)).card
    have hC₀ : IsConv ((A ∩ B₁) + (A ∪ B₁)) := by
      have hsub : (A ∩ B₁) + (A ∪ B₁) ⊆ A + B₁ := by
        intro z hz
        rcases 𝒣.mp hz with ⟨u, hu, v, hv, rfl⟩
        rcases 𝒩.mp hu with ⟨huA, huB⟩
        rcases 𝒼.mp hv with hvA | hvB
        · exact 𝒣.mpr ⟨v, hvA, u, huB, add_comm v u⟩
        · exact 𝒣.mpr ⟨u, huA, v, hvB, rfl⟩
      have hltA : (A ∩ B₁).card < A.card := 𝕃 ⟨𝓂, fun h => ha'_nmem (h ha')⟩
      have hltN : ((A ∩ B₁) + (A ∪ B₁)).card + (A ∩ B₁).card < N := by
        have := 𝒠 hsub; omega
      have hIH := ih _ hltN (A ∩ B₁) (A ∪ B₁) ⟨a, ha_mem⟩
        ⟨a, 𝓀 _ ha⟩ le_rfl
      have h1 : (A ∩ B₁).card ≤ ((A ∩ B₁) + subgroupFinset (stab ((A ∩ B₁) + (A ∪ B₁)))).card := 𝒠 (subset_add_subgroup _ _)
      exact ⟨hsub, by omega⟩
    have hexConv : ∃ n : ℕ, ∃ C : Finset G, IsConv C ∧ (subgroupFinset (stab C)).card = n :=
      ⟨_, _, hC₀, rfl⟩
    obtain ⟨C, hC, hCm⟩ := 𝔺 hexConv
    have hmin : ∀ C' : Finset G, C' ⊆ A + B₁ →
        (A ∩ B₁).card + ((A ∪ B₁) + subgroupFinset (stab C')).card ≤
          C'.card + (subgroupFinset (stab C')).card →
        (subgroupFinset (stab C)).card ≤ (subgroupFinset (stab C')).card :=
      fun C' h1 h2 => by rw [hCm]; exact Nat.find_min' hexConv ⟨C', ⟨h1, h2⟩, rfl⟩
    by_cases hH : stab C = ⊥
    · have hConvC := hC.2
      rw [hH, subgroupFinset_bot, add_singleton_zero, 𝓉] at hConvC
      have hC_le : C.card ≤ (A + B₁).card := 𝒠 hC.1
      have hIU : (A ∪ B₁).card + (A ∩ B₁).card = A.card + B₁.card := 𝓭 A B₁
      omega
    · exact absurd (kneser_conv_contradiction hK₁ ⟨a, ha_mem⟩ hC.1 hC.2 hmin hH
        fun X Y hX hY hlt => ih _ (by omega) X Y hX hY le_rfl) id

theorem kneser {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty) :
    (A + subgroupFinset (stab (A + B))).card + (B + subgroupFinset (stab (A + B))).card ≤
      (A + B).card + (subgroupFinset (stab (A + B))).card :=
  kneser_aux ((A + B).card + A.card) A B hA hB le_rfl

-- Iterated sumset τT in finite abelian group (Lemma 3.1)
noncomputable def iterSum {G : Type*} [AddCommGroup G] [DecidableEq G] (T : Finset G) :
    ℕ → Finset G
  | 0 => {0}
  | n + 1 => iterSum T n + T

lemma iterSum_nonempty {G : Type*} [AddCommGroup G] [DecidableEq G] {T : Finset G}
    (hT : T.Nonempty) : ∀ n, (iterSum T n).Nonempty
  | 0 => ⟨0, 𝔏 0⟩
  | n + 1 => (iterSum_nonempty hT n).add hT

lemma iterSum_subset_succ {G : Type*} [AddCommGroup G] [DecidableEq G] {T : Finset G}
    (h0 : (0 : G) ∈ T) (n : ℕ) : iterSum T n ⊆ iterSum T (n + 1) := by
  intro x hx
  exact 𝒣.mpr ⟨x, hx, 0, h0, add_zero x⟩

lemma subset_iterSum {G : Type*} [AddCommGroup G] [DecidableEq G] {T : Finset G}
    (h0 : (0 : G) ∈ T) {n : ℕ} (hn : 1 ≤ n) : T ⊆ iterSum T n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro x hx
      exact 𝒣.mpr ⟨0, 𝔏 0, x, hx, zero_add x⟩
    | succ k =>
      exact (ih (by omega)).trans (iterSum_subset_succ h0 (k + 1))

lemma iterSum_add {G : Type*} [AddCommGroup G] [DecidableEq G] (T : Finset G) (a b : ℕ) :
    iterSum T (a + b) = iterSum T a + iterSum T b := by
  induction b with
  | zero => simp [iterSum, add_singleton_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, iterSum, ih, iterSum, add_assoc]

-- Lemma 3.1: iterated Kneser
lemma iter_kneser {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (T : Finset G) (h0 : (0 : G) ∈ T) (τ : ℕ) (hτ : 2 ≤ τ) :
    let H := stab (iterSum T τ)
    let γ := (T.image (QuotientAddGroup.mk' H)).card
    T + subgroupFinset H ⊆ iterSum T τ ∧
    (τ * γ - τ + 1) * (subgroupFinset H).card ≤ (iterSum T τ).card := by
  set H := stab (iterSum T τ)
  have hfinH : Finite (G ⧸ H) := 𝕀 (QuotientAddGroup.mk' H) (QuotientAddGroup.mk'_surjective H)
  let : Fintype (G ⧸ H) := 𝔃 (G ⧸ H)
  let φ := QuotientAddGroup.mk' H
  let Tbar := T.image φ
  have h0bar : (0 : G ⧸ H) ∈ Tbar := 𝒡.mpr ⟨0, h0, map_zero φ⟩
  have hsub : T + subgroupFinset H ⊆ iterSum T τ := by
    have h1 : T ⊆ iterSum T τ := subset_iterSum h0 (by omega)
    rw [← add_stab_eq (iterSum T τ)]
    exact ă h1
  have himg_iter : ∀ j : ℕ, iterSum Tbar j = (iterSum T j).image φ := by
    intro j
    induction j with
    | zero => simp [iterSum]
    | succ j ih =>
      rw [iterSum, iterSum, ih]
      ext q
      constructor
      · intro hq
        rcases 𝒣.mp hq with ⟨qa, hqa, qb, hqb, rfl⟩
        rcases 𝒡.mp hqa with ⟨a, ha, rfl⟩
        rcases 𝒡.mp hqb with ⟨b, hb, rfl⟩
        exact 𝒡.mpr ⟨a + b, 𝒣.mpr ⟨a, ha, b, hb, rfl⟩, map_add φ a b⟩
      · intro hq
        rcases 𝒡.mp hq with ⟨w, hw, rfl⟩
        rcases 𝒣.mp hw with ⟨a, ha, b, hb, rfl⟩
        exact 𝒣.mpr ⟨φ a, 𝓣 φ ha,
          φ b, 𝓣 φ hb, (map_add φ a b).symm⟩
  have hstab_tau : stab (iterSum Tbar τ) = ⊥ := by
    ext q
    simp only [mem_stab_iff, AddSubgroup.mem_bot]
    refine QuotientAddGroup.induction_on q fun g => ?_
    have hxiff : ∀ x : G, φ x ∈ (iterSum T τ).image φ ↔ x ∈ iterSum T τ := by
      intro x
      constructor
      · intro hx
        rcases 𝒡.mp hx with ⟨y, hy, hyx⟩
        have hdiff : x - y ∈ H := by
          have h1 : -y + x ∈ H := QuotientAddGroup.eq.mp hyx
          simpa [sub_eq_add_neg, add_comm] using h1
        have hmem : y + (x - y) ∈ iterSum T τ := by
          rw [← add_stab_eq (iterSum T τ)]
          exact 𝒣.mpr ⟨y, hy, x - y, mem_subgroupFinset.mpr hdiff, rfl⟩
        simpa using hmem
      · intro hx; exact 𝓣 φ hx
    constructor
    · intro hq
      have hgH : g ∈ H := by
        rw [mem_stab_iff]; ext x; rw [mem_shift]
        have h1 : φ x ∈ iterSum Tbar τ ↔ φ (x - g) ∈ iterSum Tbar τ := by
          nth_rw 1 [← hq]; rw [mem_shift, show (↑g : G ⧸ H) = φ g from rfl, ← map_sub]
        rw [himg_iter τ] at h1
        rw [← hxiff x, ← hxiff (x - g)]
        exact h1.symm
      exact (QuotientAddGroup.eq_zero_iff g).mpr hgH
    · intro hq; rw [hq]; exact shift_zero _
  have hstab_le : ∀ j, j ≤ τ → stab (iterSum Tbar j) = ⊥ := by
    intro j hj
    apply le_antisymm _ bot_le
    rw [← hstab_tau]
    have hsplit : iterSum Tbar τ = iterSum Tbar (τ - j) + iterSum Tbar j := by
      rw [← iterSum_add, 𝓆 hj]
    rw [hsplit]
    exact stab_add_right_le _ _
  have hcard_bar : ∀ j, 1 ≤ j → j ≤ τ → j * Tbar.card - j + 1 ≤ (iterSum Tbar j).card := by
    intro j hj1 hj2
    induction j with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        have h1 : iterSum Tbar 1 = Tbar := by
          ext q; simp [iterSum, 𝒣]
        have hTpos : 1 ≤ Tbar.card := 𝒪.mpr ⟨0, h0bar⟩
        rw [h1]; omega
      | succ k =>
        have hprev := ih (by omega) (by omega)
        have hkn := kneser (iterSum Tbar (k + 1)) Tbar
          (iterSum_nonempty ⟨0, h0bar⟩ (k + 1)) ⟨0, h0bar⟩
        have hst : stab (iterSum Tbar (k + 1) + Tbar) = ⊥ := hstab_le (k + 2) hj2
        rw [hst, subgroupFinset_bot, add_singleton_zero, add_singleton_zero, 𝓉] at hkn
        change (iterSum Tbar (k + 1)).card + Tbar.card ≤ (iterSum Tbar (k + 1 + 1)).card + 1 at hkn
        have hTpos : 1 ≤ Tbar.card := 𝒪.mpr ⟨0, h0bar⟩
        have hmul : (k + 1) * Tbar.card ≥ k + 1 := 𝓲 _ hTpos
        have hmul2 : (k + 1 + 1) * Tbar.card = (k + 1) * Tbar.card + Tbar.card := by ring
        omega
  have hbar := hcard_bar τ (by omega) le_rfl
  have hcard_eq : (iterSum T τ).card = (iterSum Tbar τ).card * (subgroupFinset H).card := by
    rw [himg_iter τ, ← card_quotient_image_mul, add_stab_eq]
  rw [hcard_eq]
  exact ⟨hsub, 𝒷 _ hbar⟩

-- Lemma 3.2: Pigeonhole inside cosets
lemma coset_pigeonhole {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) (u v : G) (X Y : Finset G)
    (hX : X ⊆ shift u (subgroupFinset H)) (hY : Y ⊆ shift v (subgroupFinset H))
    (hcard : (subgroupFinset H).card < X.card + Y.card) :
    X + Y = shift (u + v) (subgroupFinset H) := by
  apply 𝔫
  · intro z hz
    rcases 𝒣.mp hz with ⟨a, ha, b, hb, rfl⟩
    rw [mem_shift, mem_subgroupFinset]
    have : a + b - (u + v) = (a - u) + (b - v) := by abel
    rw [this]
    exact H.add_mem (mem_subgroupFinset.mp (mem_shift.mp (hX ha)))
      (mem_subgroupFinset.mp (mem_shift.mp (hY hb)))
  · intro z hz
    let Z := X.image (fun x => z - x)
    have hZsub : Z ⊆ shift v (subgroupFinset H) := by
      intro w hw
      rcases 𝒡.mp hw with ⟨x, hx, rfl⟩
      rw [mem_shift, mem_subgroupFinset]
      have : z - x - v = (z - (u + v)) - (x - u) := by abel
      rw [this]
      exact H.sub_mem (mem_subgroupFinset.mp (mem_shift.mp hz))
        (mem_subgroupFinset.mp (mem_shift.mp (hX hx)))
    have hZcard : Z.card = X.card := 𝒴 X fun _ _ h => sub_right_injective h
    have hne : (Z ∩ Y).Nonempty := by
      by_contra hempty
      rw [𝓖] at hempty
      have hdisj : Disjoint Z Y := 𝖙.mpr hempty
      have hun := 𝒠 (𝓁 hZsub hY)
      rw [𝒲 hdisj, hZcard, card_shift] at hun
      omega
    rcases hne with ⟨y, hy⟩
    rcases 𝒩.mp hy with ⟨hyZ, hyY⟩
    rcases 𝒡.mp hyZ with ⟨x, hx, hxy⟩
    exact 𝒣.mpr ⟨x, hx, y, hyY, by rw [← hxy]; abel⟩

end Kneser

end M2

namespace M3A

open scoped Classical Pointwise

/-! ### Semigroup & Divisibility Helpers -/

def inSemigroup (S : Finset ℕ) (n : ℕ) : Prop :=
  ∃ c : ℕ →₀ ℕ, (∀ x ∈ c.support, x ∈ S) ∧ c.sum (fun x k => k * x) = n

lemma inSemigroup_zero (S : Finset ℕ) : inSemigroup S 0 :=
  ⟨0, by simp, by simp⟩

lemma inSemigroup_mem {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) : inSemigroup S x := by
  by_cases hx0 : x = 0
  · subst hx0; exact inSemigroup_zero S
  · refine ⟨Finsupp.single x 1, ?_, ?_⟩
    · intro y hy
      have : y = x := 𝒢.mp (Finsupp.support_single_subset hy)
      exact this ▸ hx
    · simp

lemma inSemigroup_add {S : Finset ℕ} {m n : ℕ}
    (hm : inSemigroup S m) (hn : inSemigroup S n) : inSemigroup S (m + n) := by
  rcases hm with ⟨cm, hcm, hsm⟩
  rcases hn with ⟨cn, hcn, hsn⟩
  refine ⟨cm + cn, ?_, ?_⟩
  · intro x hx
    rcases 𝒼.mp (Finsupp.support_add hx) with h | h
    · exact hcm x h
    · exact hcn x h
  · rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), hsm, hsn]

lemma inSemigroup_mul {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) (k : ℕ) : inSemigroup S (k * x) := by
  induction k with
  | zero => simpa using inSemigroup_zero S
  | succ k ih =>
    rw [Nat.succ_mul]
    exact inSemigroup_add ih (inSemigroup_mem hx)

lemma inSemigroup_mono {S T : Finset ℕ} (hsub : S ⊆ T) {n : ℕ} (h : inSemigroup S n) :
    inSemigroup T n := by
  rcases h with ⟨c, hc, hs⟩
  exact ⟨c, fun x hx => hsub (hc x hx), hs⟩

lemma inSemigroup_pair {S : Finset ℕ} {u v x : ℕ} (hu : u ∈ S) (hv : v ∈ S)
    (a b : ℕ) (h : a * u + b * v = x) : inSemigroup S x :=
  h ▸ inSemigroup_add (inSemigroup_mul hu a) (inSemigroup_mul hv b)

lemma inSemigroup_scale (g : ℕ) {S : Finset ℕ} {n : ℕ} (h : inSemigroup S n) :
    inSemigroup (S.image (g * ·)) (g * n) := by
  rcases h with ⟨c, hc, hs⟩
  suffices ∀ (s : Finset ℕ), (∀ x ∈ s, x ∈ S) →
      inSemigroup (S.image (g * ·)) (g * ∑ x ∈ s, c x * x) by
    rw [← hs, Finsupp.sum]
    exact this c.support hc
  intro s hs'
  induction s using 𝕂 with
  | empty => simpa using inSemigroup_zero _
  | insert y t hyt ih =>
    rw [𝖆 hyt, mul_add]
    refine inSemigroup_add ?_ (ih fun x hx => hs' x (𝔳 hx))
    have hy : g * y ∈ S.image (g * ·) :=
      𝒡.mpr ⟨y, hs' y (𝔷 y t), rfl⟩
    have hEq : g * (c y * y) = c y * (g * y) := by ring
    rw [hEq]
    exact inSemigroup_mul hy (c y)

def DivCondI (A I : Finset ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → (I.filter (d ∣ ·)).card ≤ (A.filter (d ∣ ·)).card

/-! ### Section 2.4: At most three generators (Lemmas 2.2, 2.3, 2.4) -/

private lemma exists_coprime_linear_comb {u v : ℕ} (hv : 0 < v) (hcop : 𝓶 u v) (z : ℕ) :
    ∃ (α : ℕ) (β : ℤ), α < v ∧ (z : ℤ) = (α : ℤ) * (u : ℤ) + β * (v : ℤ) := by
  have : NeZero v := ⟨hv.ne'⟩
  let uinv : ZMod v := (u : ZMod v)⁻¹
  let α : ℕ := ((z : ZMod v) * uinv).val
  have hα : α < v := 𝔞 _
  have hmod : ((α * u : ℕ) : ZMod v) = (z : ZMod v) := by
    rw [𝔩, 𝓹, mul_assoc, Ċ (u : ZMod v) (ĉ u v |>.mpr hcop), mul_one]
  have hdvd : (v : ℤ) ∣ ((z : ℤ) - (α : ℤ) * (u : ℤ)) := by
    rw [← ċ]
    push_cast
    rw [sub_eq_zero]
    simpa [𝔩] using hmod.symm
  rcases hdvd with ⟨β, hβ⟩
  refine ⟨α, β, hα, ?_⟩
  linarith

lemma lem_twogen_i {u v z : ℕ} (_hu : 0 < u) (hv : 0 < v) (hcop : 𝓶 u v)
    (hz : u * v < z + u + v) : inSemigroup {u, v} z := by
  rcases exists_coprime_linear_comb hv hcop z with ⟨α, β, hα, hEq⟩
  have hβ_nonneg : 0 ≤ β := by
    have hα_le : (α : ℤ) ≤ (v : ℤ) - 1 := by omega
    have hz_gt : (u : ℤ) * (v : ℤ) < (z : ℤ) + (u : ℤ) + (v : ℤ) := by exact_mod_cast hz
    have hbv : -(v : ℤ) < β * (v : ℤ) := by nlinarith
    nlinarith
  have hzEq : α * u + β.toNat * v = z := by
    have hβ_cast : (β.toNat : ℤ) = β := 𝔉 hβ_nonneg
    zify; rw [hβ_cast]; linarith
  exact inSemigroup_pair (by simp) (by simp) α β.toNat hzEq

lemma lem_twogen_ii {u v N z : ℕ} (hu : 0 < u) (hv : 0 < v) (hcop : 𝓶 u v)
    (hNpos : 0 < N) (hNdvd : u * v ∣ N) (hz : z ≤ N) :
    inSemigroup {u, v} z ∨ inSemigroup {u, v} (N - z) := by
  rcases exists_coprime_linear_comb hv hcop z with ⟨α, β, hα, hEq⟩
  by_cases hβ : 0 ≤ β
  · left
    have hzEq : α * u + β.toNat * v = z := by
      have hβ_cast : (β.toNat : ℤ) = β := 𝔉 hβ
      zify; rw [hβ_cast]; linarith
    exact inSemigroup_pair (by simp) (by simp) α β.toNat hzEq
  · right
    have hβ_neg : β ≤ -1 := by omega
    have huv_le_N : u * v ≤ N := 𝔁             hNpos hNdvd
    have hz_lt_uv : z < u * v := by
      have hα_le : (α : ℤ) ≤ (v : ℤ) - 1 := by omega
      have : (z : ℤ) < (u : ℤ) * (v : ℤ) := by nlinarith
      exact_mod_cast this
    have huv_sub : inSemigroup {u, v} (u * v - z) := by
      have hEq2 : (v - α) * u + (-β).toNat * v = u * v - z := by
        have hnb : ((-β).toNat : ℤ) = -β := 𝔉 (by omega)
        zify [show α ≤ v by omega, show z ≤ u * v by omega]
        rw [hnb]; nlinarith
      exact inSemigroup_pair (by simp) (by simp) (v - α) (-β).toNat hEq2
    rcases hNdvd with ⟨q, hq⟩
    have hq1 : 1 ≤ q := by
      rcases q with _ | q
      · simp at hq; omega
      · omega
    have hrem : inSemigroup {u, v} (N - u * v) := by
      have hEq3 : ((q - 1) * v) * u = N - u * v := by
        have : (q - 1) * (u * v) = u * v * q - u * v := by
          zify [hq1, show u * v ≤ u * v * q by nlinarith]; ring
        rw [hq]
        linarith [show (q - 1) * v * u = (q - 1) * (u * v) by ring]
      exact hEq3 ▸ inSemigroup_mul (by simp) ((q - 1) * v)
    have hsplit : N - z = (u * v - z) + (N - u * v) := by omega
    rw [hsplit]
    exact inSemigroup_add huv_sub hrem

private lemma lem_extra_pos {u v G W N D : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hG : 2 ≤ G) (_hW : 0 < W) (hN : 0 < N) (hD : 0 < D)
    (hcop_uv : 𝓶 u v) (hcop_GW : 𝓶 G W)
    (hNdvd : u * v ∣ N) (hWD : W * D = N + 1) :
    ∃ x : ℕ, G * N < x ∧ x < G * (N + 1) ∧ inSemigroup {G * u, G * v, W} x := by
  have hGpos : 0 < G := by omega
  let ρ := W % G
  have hρ_lt : ρ < G := 𝓐          W hGpos
  have hρ_pos : 0 < ρ := by
    by_contra h0
    have hmod0 : W % G = 0 := by omega
    have hdvd : G ∣ W := 𝕁                      hmod0
    have hgcd : Nat.gcd G W = G := 𝕙               hdvd
    have : G = 1 := hgcd.symm.trans hcop_GW
    omega
  let z := W / G
  have hW_eq : W = G * z + ρ := (𝔜 W G).symm
  have hz_le : z ≤ N := by
    have hW_le : W ≤ N + 1 := by
      calc W = W * 1 := (mul_one W).symm
        _ ≤ W * D := 𝒳 W hD
        _ = N + 1 := hWD
    have : G * z < W := by omega
    have : 2 * z ≤ G * z := 𝒷                    z hG
    omega
  have hGN1 : G * (N + 1) = G * N + G := by ring
  rcases lem_twogen_ii hu hv hcop_uv hN hNdvd hz_le with h1 | h2
  · refine ⟨(G * D - 1) * W + G * z, ?_, ?_, ?_⟩
    · have hGD : 1 ≤ G * D := 𝔖 hGpos hD
      have hEq : (G * D - 1) * W + G * z = G * N + G - ρ := by
        zify [hGD, show ρ ≤ G * N + G by omega]
        have hWDz : (W : ℤ) * D = N + 1 := by exact_mod_cast hWD
        have hWz : (W : ℤ) = G * z + ρ := by exact_mod_cast hW_eq
        nlinarith
      omega
    · have hGD : 1 ≤ G * D := 𝔖 hGpos hD
      have hEq : (G * D - 1) * W + G * z = G * N + G - ρ := by
        zify [hGD, show ρ ≤ G * N + G by omega]
        have hWDz : (W : ℤ) * D = N + 1 := by exact_mod_cast hWD
        have hWz : (W : ℤ) = G * z + ρ := by exact_mod_cast hW_eq
        nlinarith
      omega
    · have hGz : inSemigroup {G * u, G * v, W} (G * z) := by
        have hs := inSemigroup_scale G h1
        refine inSemigroup_mono ?_ hs
        intro x hx; simp only [𝒡, 𝒤, 𝒢] at hx ⊢
        rcases hx with ⟨y, rfl | rfl, rfl⟩
        · left; rfl
        · right; left; rfl
      exact inSemigroup_add (inSemigroup_mul (by simp) (G * D - 1)) hGz
  · refine ⟨W + G * (N - z), ?_, ?_, ?_⟩
    · have hEq : W + G * (N - z) = G * N + ρ := by
        zify [hz_le]
        have hWz : (W : ℤ) = G * z + ρ := by exact_mod_cast hW_eq
        nlinarith
      omega
    · have hEq : W + G * (N - z) = G * N + ρ := by
        zify [hz_le]
        have hWz : (W : ℤ) = G * z + ρ := by exact_mod_cast hW_eq
        nlinarith
      omega
    · have hGnz : inSemigroup {G * u, G * v, W} (G * (N - z)) := by
        have hs := inSemigroup_scale G h2
        refine inSemigroup_mono ?_ hs
        intro x hx; simp only [𝒡, 𝒤, 𝒢] at hx ⊢
        rcases hx with ⟨y, rfl | rfl, rfl⟩
        · left; rfl
        · right; left; rfl
      exact inSemigroup_add (inSemigroup_mem (by simp)) hGnz

private lemma lem_extra_neg {u v G W N D : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hG : 2 ≤ G) (hW : 0 < W) (hN : 0 < N) (hD : 0 < D)
    (hcop_uv : 𝓶 u v) (hcop_GW : 𝓶 G W)
    (hNdvd : u * v ∣ N) (hWD : W * D + 1 = N) :
    ∃ x : ℕ, G * (N - 1) < x ∧ x < G * N ∧ inSemigroup {G * u, G * v, W} x := by
  have hGpos : 0 < G := by omega
  let ρ := W % G
  have hρ_lt : ρ < G := 𝓐          W hGpos
  have hρ_pos : 0 < ρ := by
    by_contra h0
    have hmod0 : W % G = 0 := by omega
    have hdvd : G ∣ W := 𝕁                      hmod0
    have hgcd : Nat.gcd G W = G := 𝕙               hdvd
    have : G = 1 := hgcd.symm.trans hcop_GW
    omega
  let z := W / G + 1
  have hW_div : W = G * (W / G) + ρ := (𝔜 W G).symm
  have hz_le : z ≤ N := by
    have hW_le : W ≤ N - 1 := by
      have : W * 1 ≤ W * D := 𝒳 W hD
      omega
    have : G * (W / G) < W := by omega
    have : 2 * (W / G) ≤ G * (W / G) := 𝒷                    (W / G) hG
    omega
  rcases lem_twogen_ii hu hv hcop_uv hN hNdvd hz_le with h1 | h2
  · refine ⟨(G * D - 1) * W + G * z, ?_, ?_, ?_⟩
    · have hGD : 1 ≤ G * D := 𝔖 hGpos hD
      have hEq : (G * D - 1) * W + G * z = G * N - ρ := by
        zify [hGD, show ρ ≤ G * N by nlinarith]
        have hWDz : (W : ℤ) * D + 1 = N := by exact_mod_cast hWD
        have hWz : (W : ℤ) = G * (W / G : ℕ) + ρ := by exact_mod_cast hW_div
        have hzz : (z : ℤ) = (W / G : ℕ) + 1 := by exact_mod_cast rfl
        nlinarith
      have hGN : G * (N - 1) + G = G * N := by
        zify [hN]; ring
      omega
    · have hGD : 1 ≤ G * D := 𝔖 hGpos hD
      have hEq : (G * D - 1) * W + G * z = G * N - ρ := by
        zify [hGD, show ρ ≤ G * N by nlinarith]
        have hWDz : (W : ℤ) * D + 1 = N := by exact_mod_cast hWD
        have hWz : (W : ℤ) = G * (W / G : ℕ) + ρ := by exact_mod_cast hW_div
        have hzz : (z : ℤ) = (W / G : ℕ) + 1 := by exact_mod_cast rfl
        nlinarith
      have hGN : G * (N - 1) + G = G * N := by zify [hN]; ring
      omega
    · have hGz : inSemigroup {G * u, G * v, W} (G * z) := by
        have hs := inSemigroup_scale G h1
        refine inSemigroup_mono ?_ hs
        intro x hx; simp only [𝒡, 𝒤, 𝒢] at hx ⊢
        rcases hx with ⟨y, rfl | rfl, rfl⟩
        · left; rfl
        · right; left; rfl
      exact inSemigroup_add (inSemigroup_mul (by simp) (G * D - 1)) hGz
  · refine ⟨W + G * (N - z), ?_, ?_, ?_⟩
    · have hEq : W + G * (N - z) = G * (N - 1) + ρ := by
        zify [hz_le, hN]
        have hWz : (W : ℤ) = G * (W / G : ℕ) + ρ := by exact_mod_cast hW_div
        have hzz : (z : ℤ) = (W / G : ℕ) + 1 := by exact_mod_cast rfl
        nlinarith
      omega
    · have hEq : W + G * (N - z) = G * (N - 1) + ρ := by
        zify [hz_le, hN]
        have hWz : (W : ℤ) = G * (W / G : ℕ) + ρ := by exact_mod_cast hW_div
        have hzz : (z : ℤ) = (W / G : ℕ) + 1 := by exact_mod_cast rfl
        nlinarith
      have hGN : G * (N - 1) + G = G * N := by zify [hN]; ring
      omega
    · have hGnz : inSemigroup {G * u, G * v, W} (G * (N - z)) := by
        have hs := inSemigroup_scale G h2
        refine inSemigroup_mono ?_ hs
        intro x hx; simp only [𝒡, 𝒤, 𝒢] at hx ⊢
        rcases hx with ⟨y, rfl | rfl, rfl⟩
        · left; rfl
        · right; left; rfl
      exact inSemigroup_add (inSemigroup_mem (by simp)) hGnz

private lemma all_gcd_multiples_rep {u v L U M : ℕ}
    (hu : 0 < u) (hv : 0 < v)
    (hMu : u ∣ M) (hMv : v ∣ M)
    (hLgt : M < L + u + v) (hMpos : 0 < M) :
    ∀ x ∈ 𝒝 L U, Nat.gcd u v ∣ x → inSemigroup {u, v} x := by
  intro x hx hgx
  set g := Nat.gcd u v
  have hgpos : 0 < g := 𝓳 v hu
  have hgu : g ∣ u := 𝓪 u v
  have hgv : g ∣ v := 𝓙 u v
  set u0 := u / g
  set v0 := v / g
  have huEq : g * u0 = u := 𝓥 hgu
  have hvEq : g * v0 = v := 𝓥 hgv
  have hu0 : 0 < u0 := 𝒽 fun h0 => by rw [h0, mul_zero] at huEq; omega
  have hv0 : 0 < v0 := 𝒽                  fun h0 => by rw [h0, mul_zero] at hvEq; omega
  have hcop : 𝓶           u0 v0 := 𝔌                           hgpos
  have hlcm_dvd : Nat.lcm u v ∣ M := 𝕠           hMu hMv
  have hlcm_le : Nat.lcm u v ≤ M := 𝔁 hMpos hlcm_dvd
  have hlcm_eq : Nat.lcm u v = g * (u0 * v0) := by
    have h1 : g * Nat.lcm u v = u * v := 𝕘 u v
    have h2 : g * (g * (u0 * v0)) = u * v := by
      calc g * (g * (u0 * v0)) = (g * u0) * (g * v0) := by ring
        _ = u * v := by rw [huEq, hvEq]
    exact 𝔕 hgpos (h1.trans h2.symm)
  have hxL : L ≤ x := (𝒞.mp              hx).1
  rcases hgx with ⟨x0, rfl⟩
  have hx0_gt : u0 * v0 < x0 + u0 + v0 := by
    have h1 : g * (u0 * v0) < g * x0 + g * u0 + g * v0 := by
      rw [← hlcm_eq, huEq, hvEq]; omega
    have h2 : g * (u0 * v0) < g * (x0 + u0 + v0) := by linarith
    exact lt_of_mul_lt_mul_left h2 (𝓢 g)
  have hrep0 : inSemigroup {u0, v0} x0 := lem_twogen_i hu0 hv0 hcop hx0_gt
  have hs := inSemigroup_scale g hrep0
  refine inSemigroup_mono ?_ hs
  intro y hy
  simp only [𝒡, 𝒤, 𝒢] at hy ⊢
  rcases hy with ⟨z, rfl | rfl, rfl⟩
  · left; exact huEq
  · right; exact hvEq

private lemma lem_three_card2 {u v L U : ℕ} (huv : u ≠ v) (hu : 0 < u) (hv : 0 < v) (hL : 0 < L)
    (hdiv : DivCondI (𝒝 L U) {u, v}) :
    2 ≤ ((𝒝 L U).filter (inSemigroup {u, v})).card := by
  set A := 𝒝 L U
  set R := A.filter (inSemigroup {u, v})
  have hmult_mem : ∀ x ∈ ({u, v} : Finset ℕ), ∃ m ∈ R, x ∣ m := by
    intro x hx
    have hxpos : 0 < x := by
      simp only [𝒤, 𝒢] at hx
      rcases hx with rfl | rfl <;> assumption
    have h1 : 1 ≤ (({u, v} : Finset ℕ).filter (x ∣ ·)).card :=
      𝒪.mpr ⟨x, 𝒜.mpr ⟨hx, dvd_refl x⟩⟩
    have h2 : 1 ≤ (A.filter (x ∣ ·)).card := h1.trans (hdiv x hxpos)
    rcases 𝒪.mp h2 with ⟨m, hm⟩
    rcases 𝒜.mp hm with ⟨hmA, ⟨q, rfl⟩⟩
    exact ⟨x * q, 𝒜.mpr ⟨hmA, by rw [mul_comm]; exact inSemigroup_mul hx q⟩, dvd_mul_right x q⟩
  by_contra hlt
  have hRle : R.card ≤ 1 := by omega
  rcases hmult_mem u (by simp) with ⟨mu, hmuR, humu⟩
  rcases hmult_mem v (by simp) with ⟨mv, hmvR, hvmv⟩
  have hmu_eq : mu = mv := 𝓨.mp hRle mu hmuR mv hmvR
  subst hmu_eq
  set M := mu
  have hMA : M ∈ A := (𝒜.mp hmuR).1
  have hML : L ≤ M := (𝒞.mp hMA).1
  have hMU : M ≤ U := (𝒞.mp hMA).2
  have hMpos : 0 < M := by omega
  set s := min u v
  have hs_mem : s ∈ ({u, v} : Finset ℕ) := by
    unfold s; rcases min_cases u v with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> simp
  have hs_dvd : s ∣ M := by
    unfold s; rcases min_cases u v with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption
  have hMlt : M < L + s := by
    by_contra hge
    have hMs_in : M - s ∈ A := 𝒞.mpr ⟨by omega, by omega⟩
    have hMs_rep : inSemigroup {u, v} (M - s) := by
      rcases hs_dvd with ⟨q, hq⟩
      have hq1 : 1 ≤ q := by
        rcases q with _ | q
        · rw [mul_zero] at hq; omega
        · omega
      have hEq : (q - 1) * s = M - s := by
        rw [hq]; zify [hq1, show s ≤ s * q by nlinarith]; ring
      exact hEq ▸ inSemigroup_mul hs_mem (q - 1)
    have hMs_R : M - s ∈ R := 𝒜.mpr                 ⟨hMs_in, hMs_rep⟩
    have hne : M - s ≠ M := by have hspos : 0 < s := lt_min hu hv; omega
    exact hne (𝓨.mp hRle (M - s) hMs_R M hmuR)
  have hMlt2 : M < L + u + v := by have : s ≤ u := min_le_left u v; omega
  set g := Nat.gcd u v
  have hsub : A.filter (g ∣ ·) ⊆ R := fun x hx => by
    rcases 𝒜.mp hx with ⟨hxA, hgx⟩
    exact 𝒜.mpr ⟨hxA, all_gcd_multiples_rep hu hv humu hvmv hMlt2 hMpos x hxA hgx⟩
  have hgI : 2 ≤ (({u, v} : Finset ℕ).filter (g ∣ ·)).card := by
    have heq : ({u, v} : Finset ℕ).filter (g ∣ ·) = {u, v} := by
      rw [𝓷]
      intro x hx; simp only [𝒤, 𝒢] at hx
      rcases hx with hx | hx
      · rw [hx]; exact 𝓪 u v
      · rw [hx]; exact 𝓙 u v
    rw [heq, 𝓦 huv]
  have hgA : 2 ≤ (A.filter (g ∣ ·)).card := hgI.trans (hdiv g (𝓳 v hu))
  have := 𝒠 hsub
  omega

private lemma lem_three_card3_not_dvd {u v w L U M M' x1 y1 : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (huM : u ∣ M) (hvM : v ∣ M) (hwM' : w ∣ M') (hM'ne : M' ≠ M)
    (hxA : x1 ∈ 𝒝 L U) (hyA : y1 ∈ 𝒝 L U)
    (hxpos : 0 < x1) (hy_eq : y1 = x1 + Nat.gcd u v)
    (hM_mem : M = x1 ∨ M = y1) (hM'_mem : M' = x1 ∨ M' = y1)
    (hgw_contra : ¬ Nat.gcd u v ∣ w)
    (hRxy : (𝒝 L U).filter (inSemigroup {u, v, w}) = {x1, y1}) : False := by
  set A := 𝒝 L U
  set R := A.filter (inSemigroup {u, v, w})
  set g := Nat.gcd u v
  have hgpos : 0 < g := 𝓳 v hu
  set h := Nat.gcd g w
  have hhpos : 0 < h := 𝓳 w hgpos
  set G := g / h
  set W := w / h
  set u1 := u / g
  set v1 := v / g
  have hG_eq : h * G = g := 𝓥 (𝓪 g w)
  have hW_eq : h * W = w := 𝓥 (𝓙 g w)
  have hu1_eq : g * u1 = u := 𝓥 (𝓪 u v)
  have hv1_eq : g * v1 = v := 𝓥 (𝓙 u v)
  have hGpos : 0 < G := 𝒽 fun h0 => by rw [h0, mul_zero] at hG_eq; omega
  have hGge2 : 2 ≤ G := by
    by_contra hlt2
    have hG1 : G = 1 := by omega
    have hhg : h = g := by rw [← hG_eq, hG1, mul_one]
    exact hgw_contra (hhg ▸ 𝓙 g w)
  have hWpos : 0 < W := 𝒽                  fun h0 => by rw [h0, mul_zero] at hW_eq; omega
  have hu1pos : 0 < u1 := 𝒽                  fun h0 => by rw [h0, mul_zero] at hu1_eq; omega
  have hv1pos : 0 < v1 := 𝒽                  fun h0 => by rw [h0, mul_zero] at hv1_eq; omega
  have hcop_uv : 𝓶           u1 v1 := 𝔌                           hgpos
  have hcop_GW : 𝓶           G W := 𝔌                           hhpos
  have hgM : g ∣ M := dvd_trans (𝓪 u v) huM
  set N := M / g
  have hNg : g * N = M := 𝓥 hgM
  have hMpos : 0 < M := by rcases hM_mem with rfl | rfl <;> omega
  have hNpos : 0 < N := 𝒽                  fun h0 => by rw [h0, mul_zero] at hNg; omega
  have hNdvd : u1 * v1 ∣ N := by
    have hlcm_dvd : Nat.lcm u v ∣ M := 𝕠           huM hvM
    have hlcm_eq : Nat.lcm u v = g * (u1 * v1) := by
      have h1 : g * Nat.lcm u v = u * v := 𝕘 u v
      have h2 : g * (g * (u1 * v1)) = u * v := by
        calc g * (g * (u1 * v1)) = (g * u1) * (g * v1) := by ring
          _ = u * v := by rw [hu1_eq, hv1_eq]
      exact 𝔕 hgpos (h1.trans h2.symm)
    rw [hlcm_eq, ← hNg] at hlcm_dvd
    exact (mul_dvd_mul_iff_left hgpos.ne').mp hlcm_dvd
  have hscale_in : ∀ z : ℕ, inSemigroup {G * u1, G * v1, W} z → inSemigroup {u, v, w} (h * z) := by
    intro z hz
    refine inSemigroup_mono ?_ (inSemigroup_scale h hz)
    intro t ht
    simp only [𝒡, 𝒤, 𝒢] at ht
    rcases ht with ⟨a, rfl | rfl | rfl, rfl⟩
    · have : h * (G * u1) = u := by rw [← mul_assoc, hG_eq, hu1_eq]
      rw [this]; simp
    · have : h * (G * v1) = v := by rw [← mul_assoc, hG_eq, hv1_eq]
      rw [this]; simp
    · rw [hW_eq]; simp
  rcases hM_mem with hMx | hMy
  · have hM'y : M' = y1 := by rcases hM'_mem with h1 | h2; exact absurd (h1.trans hMx.symm) hM'ne; exact h2
    have hWD_dvd : W ∣ G * (N + 1) := by
      have h1 : h * W ∣ h * (G * (N + 1)) := by
        rw [hW_eq, ← mul_assoc, hG_eq, mul_add, mul_one, hNg, hMx, ← hy_eq, ← hM'y]
        exact hwM'
      exact (mul_dvd_mul_iff_left hhpos.ne').mp h1
    rcases hcop_GW.symm.dvd_of_dvd_mul_left hWD_dvd with ⟨D, hD_eq⟩
    have hDpos : 0 < D := 𝒽 fun h0 => by rw [h0, mul_zero] at hD_eq; omega
    rcases lem_extra_pos hu1pos hv1pos hGge2 hWpos hNpos hDpos hcop_uv hcop_GW hNdvd hD_eq.symm with
      ⟨z, hz_gt, hz_lt, hz_rep⟩
    have hhz_gt : x1 < h * z := by
      have : h * (G * N) = x1 := by rw [← mul_assoc, hG_eq, hNg, hMx]
      rw [← this]; exact 𝓾 hz_gt hhpos
    have hhz_lt : h * z < y1 := by
      have : h * (G * (N + 1)) = y1 := by rw [← mul_assoc, hG_eq, mul_add, mul_one, hNg, hMx, ← hy_eq]
      rw [← this]; exact 𝓾 hz_lt hhpos
    have hhz_A : h * z ∈ A := 𝒞.mpr              ⟨by have := (𝒞.mp              hxA).1; omega,
      by have := (𝒞.mp hyA).2; omega⟩
    have hhz_R : h * z ∈ R := 𝒜.mpr ⟨hhz_A, hscale_in z hz_rep⟩
    rw [hRxy] at hhz_R; simp only [𝒤, 𝒢] at hhz_R; omega
  · have hM'x : M' = x1 := by rcases hM'_mem with h1 | h2; exact h1; exact absurd (h2.trans hMy.symm) hM'ne
    have hgx1 : g * (N - 1) = x1 := by
      have h1 : g * (N - 1) + g = g * N := by rw [𝔚, mul_one, 𝓆 (𝓲 g hNpos)]
      omega
    have hWD_dvd : W ∣ G * (N - 1) := by
      have h1 : h * W ∣ h * (G * (N - 1)) := by
        rw [hW_eq, ← mul_assoc, hG_eq, hgx1, ← hM'x]; exact hwM'
      exact (mul_dvd_mul_iff_left hhpos.ne').mp h1
    rcases hcop_GW.symm.dvd_of_dvd_mul_left hWD_dvd with ⟨D, hD_eq⟩
    have hNge2 : 2 ≤ N := by
      by_contra hlt2
      have hN1 : N - 1 = 0 := by omega
      rw [hN1, mul_zero] at hgx1; omega
    have hDpos : 0 < D := 𝒽                  fun h0 => by rw [h0, mul_zero] at hD_eq; omega
    have hWD_eq : W * D + 1 = N := by omega
    rcases lem_extra_neg hu1pos hv1pos hGge2 hWpos hNpos hDpos hcop_uv hcop_GW hNdvd hWD_eq with
      ⟨z, hz_gt, hz_lt, hz_rep⟩
    have hhz_gt : x1 < h * z := by
      have : h * (G * (N - 1)) = x1 := by rw [← mul_assoc, hG_eq, hgx1]
      rw [← this]; exact 𝓾 hz_gt hhpos
    have hhz_lt : h * z < y1 := by
      have : h * (G * N) = y1 := by rw [← mul_assoc, hG_eq, hNg, hMy]
      rw [← this]; exact 𝓾 hz_lt hhpos
    have hhz_A : h * z ∈ A := 𝒞.mpr              ⟨by have := (𝒞.mp              hxA).1; omega,
      by have := (𝒞.mp hyA).2; omega⟩
    have hhz_R : h * z ∈ R := 𝒜.mpr ⟨hhz_A, hscale_in z hz_rep⟩
    rw [hRxy] at hhz_R; simp only [𝒤, 𝒢] at hhz_R; omega

lemma lem_three {I : Finset ℕ} {L U : ℕ} (hL : 0 < L)
    (hIpos : ∀ x ∈ I, 0 < x) (hIcard : I.card ≤ 3)
    (hdiv : DivCondI (𝒝 L U) I) :
    I.card ≤ ((𝒝 L U).filter (inSemigroup I)).card := by
  set A := 𝒝 L U
  set R := A.filter (inSemigroup I)
  have hmult_mem : ∀ x ∈ I, ∃ m ∈ R, x ∣ m := by
    intro x hx
    have h1 : 1 ≤ (I.filter (x ∣ ·)).card :=
      𝒪.mpr ⟨x, 𝒜.mpr ⟨hx, dvd_refl x⟩⟩
    have h2 : 1 ≤ (A.filter (x ∣ ·)).card := h1.trans (hdiv x (hIpos x hx))
    rcases 𝒪.mp h2 with ⟨m, hm⟩
    rcases 𝒜.mp hm with ⟨hmA, ⟨q, rfl⟩⟩
    exact ⟨x * q, 𝒜.mpr ⟨hmA, by rw [mul_comm]; exact inSemigroup_mul hx q⟩, dvd_mul_right x q⟩
  by_cases hI0 : I.card = 0
  · omega
  by_cases hI1 : I.card = 1
  · rcases 𝕆.mp hI1 with ⟨u, rfl⟩
    rcases hmult_mem u (𝔏 u) with ⟨m, hmR, _⟩
    exact 𝒪.mpr ⟨m, hmR⟩
  by_cases hI2 : I.card = 2
  · rcases 𝕅.mp hI2 with ⟨u, v, huv, rfl⟩
    rw [𝓦 huv]
    exact lem_three_card2 huv (hIpos u (by simp)) (hIpos v (by simp)) hL hdiv
  · have hI3 : I.card = 3 := by omega
    rcases 𝖟.mp hI3 with ⟨u0, v0, w0, huv0, huw0, hvw0, rfl⟩
    by_contra hlt
    have hRle : R.card ≤ 2 := by omega
    rcases hmult_mem u0 (by simp) with ⟨mu, hmuR, humu⟩
    rcases hmult_mem v0 (by simp) with ⟨mv, hmvR, hvmv⟩
    rcases hmult_mem w0 (by simp) with ⟨mw, hmwR, hwmw⟩
    have hex_pair : ∃ u v w M : ℕ, ({u0, v0, w0} : Finset ℕ) = {u, v, w} ∧
        u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ M ∈ R ∧ u ∣ M ∧ v ∣ M := by
      by_cases h1 : mu = mv
      · exact ⟨u0, v0, w0, mu, rfl, huv0, huw0, hvw0, hmuR, humu, h1 ▸ hvmv⟩
      by_cases h2 : mu = mw
      · exact ⟨u0, w0, v0, mu, by ext; simp; tauto, huw0, huv0, hvw0.symm, hmuR, humu, h2 ▸ hwmw⟩
      by_cases h3 : mv = mw
      · exact ⟨v0, w0, u0, mv, by ext; simp; tauto, hvw0, huv0.symm, huw0.symm, hmvR, hvmv, h3 ▸ hwmw⟩
      exfalso
      have hsub : ({mu, mv, mw} : Finset ℕ) ⊆ R := by
        intro x hx; simp only [𝒤, 𝒢] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard3 : ({mu, mv, mw} : Finset ℕ).card = 3 := by
        rw [𝔮, 𝓦 h3]
        simp [h1, h2]
      have := 𝒠 hsub; omega
    rcases hex_pair with ⟨u, v, w, M, hIeq, huv, huw, hvw, hMR, huM, hvM⟩
    have hu : 0 < u := hIpos u (hIeq ▸ by simp)
    have hv : 0 < v := hIpos v (hIeq ▸ by simp)
    have hw : 0 < w := hIpos w (hIeq ▸ by simp)
    have hMA : M ∈ A := (𝒜.mp hMR).1
    have hML : L ≤ M := (𝒞.mp hMA).1
    have hMU : M ≤ U := (𝒞.mp hMA).2
    have hMpos : 0 < M := by omega
    have hpair_sub : ∀ a b : ℕ, a ∈ ({u0, v0, w0} : Finset ℕ) → b ∈ ({u0, v0, w0} : Finset ℕ) →
        a ≠ b → a ∣ M → b ∣ M → A.filter (Nat.gcd a b ∣ ·) ⊆ R := by
      intro a b haI hbI hab haM hbM
      have ha : 0 < a := hIpos a haI
      have hb : 0 < b := hIpos b hbI
      set s := min a b
      have hsI : s ∈ ({u0, v0, w0} : Finset ℕ) := by
        unfold s; rcases min_cases a b with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption
      have hsM : s ∣ M := by
        unfold s; rcases min_cases a b with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption
      have hMlt : M < L + 2 * s := by
        by_contra hge
        have hspos : 0 < s := lt_min ha hb
        rcases hsM with ⟨q, hq⟩
        have hq2 : 2 ≤ q := by nlinarith
        have h1_in : M - s ∈ R := by
          refine 𝒜.mpr ⟨𝒞.mpr ⟨by omega, by omega⟩, ?_⟩
          have hEq : (q - 1) * s = M - s := by rw [hq]; zify [show 1 ≤ q by omega, show s ≤ s * q by nlinarith]; ring
          exact hEq ▸ inSemigroup_mul hsI (q - 1)
        have h2_in : M - 2 * s ∈ R := by
          refine 𝒜.mpr ⟨𝒞.mpr ⟨by omega, by omega⟩, ?_⟩
          have hEq : (q - 2) * s = M - 2 * s := by rw [hq]; zify [hq2, show 2 * s ≤ s * q by nlinarith]; ring
          exact hEq ▸ inSemigroup_mul hsI (q - 2)
        have hsub3 : ({M - 2 * s, M - s, M} : Finset ℕ) ⊆ R := by
          intro x hx; simp only [𝒤, 𝒢] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hcard3 : ({M - 2 * s, M - s, M} : Finset ℕ).card = 3 := by
          rw [𝔮, 𝓦 (by omega)]
          simp only [𝒤, 𝒢]; omega
        have := 𝒠 hsub3; omega
      have hMlt2 : M < L + a + b := by
        have h1 : s ≤ a := min_le_left a b
        have h2 : s ≤ b := min_le_right a b
        omega
      intro x hx
      rcases 𝒜.mp hx with ⟨hxA, hgx⟩
      refine 𝒜.mpr ⟨hxA, inSemigroup_mono ?_
        (all_gcd_multiples_rep ha hb haM hbM hMlt2 hMpos x hxA hgx)⟩
      intro y hy; simp only [𝒤, 𝒢] at hy
      rcases hy with rfl | rfl <;> assumption
    set g := Nat.gcd u v
    have hgpos : 0 < g := 𝓳 v hu
    have hAg_sub : A.filter (g ∣ ·) ⊆ R :=
      hpair_sub u v (hIeq ▸ by simp) (hIeq ▸ by simp) huv huM hvM
    have hg_ge2 : 2 ≤ (A.filter (g ∣ ·)).card := by
      have hsub2 : ({u, v} : Finset ℕ) ⊆ ({u0, v0, w0} : Finset ℕ).filter (g ∣ ·) := by
        intro z hz; simp only [𝒤, 𝒢] at hz
        rw [𝒜]
        rcases hz with hz | hz
        · rw [hz]; exact ⟨hIeq ▸ by simp, 𝓪 u v⟩
        · rw [hz]; exact ⟨hIeq ▸ by simp, 𝓙 u v⟩
      calc 2 = ({u, v} : Finset ℕ).card := (𝓦                huv).symm
        _ ≤ (({u0, v0, w0} : Finset ℕ).filter (g ∣ ·)).card := 𝒠                   hsub2
        _ ≤ (A.filter (g ∣ ·)).card := hdiv g hgpos
    have hReq : A.filter (g ∣ ·) = R := 𝓌 hAg_sub (by omega)
    have hRcard2 : R.card = 2 := by have := 𝒠 hAg_sub; omega
    rcases 𝕅.mp hRcard2 with ⟨x0, y0, hxy_ne, hRxy0⟩
    obtain ⟨x1, y1, hxy, hRxy⟩ : ∃ x1 y1, x1 < y1 ∧ R = {x1, y1} := by
      rcases lt_or_gt_of_ne hxy_ne with h | h
      · exact ⟨x0, y0, h, hRxy0⟩
      · exact ⟨y0, x0, h, by rw [hRxy0, 𝖎]⟩
    have hxR : x1 ∈ R := by rw [hRxy]; simp
    have hyR : y1 ∈ R := by rw [hRxy]; simp
    have hxA : x1 ∈ A := (𝒜.mp                 hxR).1
    have hyA : y1 ∈ A := (𝒜.mp                 hyR).1
    have hgx : g ∣ x1 := (𝒜.mp (hReq ▸ hxR)).2
    have hgy : g ∣ y1 := (𝒜.mp (hReq ▸ hyR)).2
    have hy_eq : y1 = x1 + g := by
      have hle : x1 + g ≤ y1 := by
        rcases hgx with ⟨qx, rfl⟩; rcases hgy with ⟨qy, rfl⟩
        have : qx + 1 ≤ qy := by nlinarith
        nlinarith
      by_contra hne
      have hlt' : x1 + g < y1 := by omega
      have hxg_A : x1 + g ∈ A := 𝒞.mpr              ⟨by have := (𝒞.mp              hxA).1; omega,
        by have := (𝒞.mp hyA).2; omega⟩
      have hxg_R : x1 + g ∈ R := hReq ▸ 𝒜.mpr ⟨hxg_A, dvd_add hgx (dvd_refl g)⟩
      rw [hRxy] at hxg_R; simp only [𝒤, 𝒢] at hxg_R; omega
    have hgw_contra : ¬ g ∣ w := by
      intro hgw
      have hsub3 : ({u0, v0, w0} : Finset ℕ) ⊆ ({u0, v0, w0} : Finset ℕ).filter (g ∣ ·) := by
        intro z hz; rw [𝒜]; refine ⟨hz, ?_⟩
        rw [hIeq] at hz; simp only [𝒤, 𝒢] at hz
        rcases hz with hz | hz | hz
        · rw [hz]; exact 𝓪 u v
        · rw [hz]; exact 𝓙 u v
        · rw [hz]; exact hgw
      have h3 : 3 ≤ (({u0, v0, w0} : Finset ℕ).filter (g ∣ ·)).card := by
        rw [← hI3]; exact 𝒠 hsub3
      have h3A : 3 ≤ (A.filter (g ∣ ·)).card := h3.trans (hdiv g hgpos)
      rw [hReq, hRcard2] at h3A; omega
    by_cases hwM : w ∣ M
    · set g' := Nat.gcd u w
      have hg'pos : 0 < g' := Nat.gcd_pos_of_pos_right u hw
      have hsub' : A.filter (g' ∣ ·) ⊆ R :=
        hpair_sub u w (hIeq ▸ by simp) (hIeq ▸ by simp) huw huM hwM
      have hg'_ge2 : 2 ≤ (A.filter (g' ∣ ·)).card := by
        have hsub2 : ({u, w} : Finset ℕ) ⊆ ({u0, v0, w0} : Finset ℕ).filter (g' ∣ ·) := by
          intro z hz; simp only [𝒤, 𝒢] at hz
          rw [𝒜]
          rcases hz with hz | hz
          · rw [hz]; exact ⟨hIeq ▸ by simp, 𝓪 u w⟩
          · rw [hz]; exact ⟨hIeq ▸ by simp, 𝓙 u w⟩
        calc 2 = ({u, w} : Finset ℕ).card := (𝓦                huw).symm
          _ ≤ (({u0, v0, w0} : Finset ℕ).filter (g' ∣ ·)).card := 𝒠                   hsub2
          _ ≤ (A.filter (g' ∣ ·)).card := hdiv g' hg'pos
      have hEq' : A.filter (g' ∣ ·) = R := 𝓌 hsub' (by omega)
      have hg'x : g' ∣ x1 := (𝒜.mp (hEq' ▸ hxR)).2
      have hg'y : g' ∣ y1 := (𝒜.mp (hEq' ▸ hyR)).2
      have hg'g : g' ∣ g := by
        have : g' ∣ y1 - x1 := Nat.dvd_sub hg'y hg'x
        rwa [hy_eq, Nat.add_sub_cancel_left] at this
      have hg'eq : g' = g := by
        have hle : g' ≤ g := 𝔁 hgpos hg'g
        by_contra hne
        have hlt' : g' < g := by omega
        have hxg'_A : x1 + g' ∈ A := 𝒞.mpr              ⟨by have := (𝒞.mp              hxA).1; omega,
          by have := (𝒞.mp hyA).2; omega⟩
        have hxg'_R : x1 + g' ∈ R := hEq' ▸ 𝒜.mpr ⟨hxg'_A, dvd_add hg'x (dvd_refl g')⟩
        rw [hRxy] at hxg'_R; simp only [𝒤, 𝒢] at hxg'_R; omega
      exact hgw_contra (hg'eq ▸ 𝓙 u w)
    · rcases hmult_mem w (hIeq ▸ by simp) with ⟨M', hM'R, hwM'⟩
      have hM'ne : M' ≠ M := fun heq => hwM (heq ▸ hwM')
      have hM_mem : M = x1 ∨ M = y1 := by rw [hRxy] at hMR; simpa using hMR
      have hM'_mem : M' = x1 ∨ M' = y1 := by rw [hRxy] at hM'R; simpa using hM'R
      have hxpos : 0 < x1 := by have := (𝒞.mp              hxA).1; omega
      have hRxy' : (𝒝          L U).filter (inSemigroup {u, v, w}) = {x1, y1} := by
        rw [← hIeq]; exact hRxy
      exact lem_three_card3_not_dvd hu hv hw huM hvM hwM' hM'ne hxA hyA hxpos hy_eq
        hM_mem hM'_mem hgw_contra hRxy'

/-! ### ZMod subgroup-coset-divisibility bridge and interval residue counts -/

lemma card_Icc_mod_bounds (L U d c : ℕ) (hd : 0 < d) (hc : c < d) (hLU : L ≤ U) :
    let r := U - L + 1
    r / d ≤ ((𝒝 L U).filter fun x => x % d = c).card ∧
      ((𝒝 L U).filter fun x => x % d = c).card ≤ (r + d - 1) / d := by
  intro r
  have hr : U + 1 = L + r := by omega
  -- Map each x ∈ Icc L U with x % d = c to its quotient x / d; count via bijection with a sub-interval
  -- Lower bound: pick q0 = (L + d - 1 - c) / d? Even cleaner: induction on r or explicit injection!
  -- Actually for any k : ℕ, L + k * d + ((c + d - L % d) % d) ∈ Icc L U for k < r / d!
  let δ := (c + d - L % d) % d
  have hδ_lt : δ < d := 𝓐 _ hd
  have hL_mod : (L + δ) % d = c := by
    have h1 : L % d < d := 𝓐 L hd
    have h2 : (L + δ) % d = (L % d + (c + d - L % d)) % d := by
      rw [𝓯, 𝕇, 𝓯 (L % d)]
      simp
    rw [h2]
    have h3 : L % d + (c + d - L % d) = c + d := by omega
    rw [h3, 𝕓, 𝓓 hc]
  constructor
  · have hsub : (𝓎 (r / d)).image (fun k => L + δ + k * d) ⊆
        (𝒝 L U).filter (fun x => x % d = c) := by
      intro x hx
      rcases 𝒡.mp hx with ⟨k, hk, rfl⟩
      rw [𝓏] at hk
      rw [𝒜, 𝒞]
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · have hkd : (k + 1) * d ≤ r / d * d := 𝒷                    d hk
        have hdiv : r / d * d ≤ r := 𝔇                   r d
        have : k * d + d ≤ r := by linarith
        omega
      · rw [𝔴, hL_mod]
    calc r / d = (𝓎 (r / d)).card := (𝔒 _).symm
      _ = ((𝓎 (r / d)).image (fun k => L + δ + k * d)).card :=
          (𝒴 _ fun k₁ k₂ h => by
            have : k₁ * d = k₂ * d := by omega
            exact 𝔔 hd this).symm
      _ ≤ ((𝒝 L U).filter (fun x => x % d = c)).card := 𝒠 hsub
  · have hsub : (𝒝 L U).filter (fun x => x % d = c) ⊆
        (𝓎 ((r + d - 1) / d)).image (fun k => L + δ + k * d) := by
      intro x hx
      rcases 𝒜.mp hx with ⟨hxI, hxc⟩
      rcases 𝒞.mp hxI with ⟨hLx, hxU⟩
      have hge : L + δ ≤ x := by
        by_contra hlt
        have h1 : x - L < δ := by omega
        have hL1 : L % d < d := 𝓐          L hd
        have h3 : (x - L) % d = δ := by
          have h4 : (L % d + (x - L)) % d = c := by
            rw [𝓯, 𝕇, ← 𝓯, 𝓚 hLx, hxc]
          have h5 : (L % d + (x - L) + (d - L % d)) % d = (c + (d - L % d)) % d := by
            rw [𝓯 (L % d + (x - L)), h4, 𝓯 c]
            simp [𝓓 hc]
          have h6 : L % d + (x - L) + (d - L % d) = (x - L) + d := by omega
          have h7 : c + (d - L % d) = c + d - L % d := by omega
          rw [h6, 𝕓, h7] at h5
          exact h5
        rw [𝓓 (by omega)] at h3
        omega
      have hdvd : d ∣ x - (L + δ) := by
        have h1 : (L + δ) % d = x % d := hL_mod.trans hxc.symm
        have h2 : (x - (L + δ) + (L + δ)) % d = (L + δ) % d := by
          rw [𝓆 hge, h1]
        rw [𝓴]
        have h3 : ((x - (L + δ)) % d + (L + δ) % d) % d = (L + δ) % d := by
          rwa [𝓯] at h2
        have hm1 : (x - (L + δ)) % d < d := 𝓐 _ hd
        have hm2 : (L + δ) % d < d := 𝓐 _ hd
        by_cases hsum : (x - (L + δ)) % d + (L + δ) % d < d
        · rw [𝓓 hsum] at h3; omega
        · have hsubm : ((x - (L + δ)) % d + (L + δ) % d) % d =
              (x - (L + δ)) % d + (L + δ) % d - d := by
            rw [𝕏 (by omega), 𝓓 (by omega)]
          omega
      rcases hdvd with ⟨k, hk⟩
      have hxEq : L + δ + k * d = x := by rw [mul_comm, ← hk]; omega
      refine 𝒡.mpr ⟨k, 𝓏.mpr ?_, hxEq⟩
      have hkd : k * d < r := by omega
      have hle : k + 1 ≤ (r + d - 1) / d := by
        rw [𝒻 hd]
        have : (k + 1) * d = k * d + d := by ring
        omega
      omega
    calc ((𝒝 L U).filter (fun x => x % d = c)).card
        ≤ ((𝓎 ((r + d - 1) / d)).image (fun k => L + δ + k * d)).card := 𝒠 hsub
      _ ≤ (𝓎 ((r + d - 1) / d)).card := 𝓬
      _ = (r + d - 1) / d := 𝔒 _

lemma zmod_subgroup_div {a : ℕ} [NeZero a] (H : AddSubgroup (ZMod a)) :
    let Hf := 𝒹.filter (· ∈ H)
    let h := Hf.card
    h ∣ a ∧ 0 < h ∧
    let d := a / h
    0 < d ∧ d * h = a ∧
    ∀ x : ℕ, ((x : ZMod a) ∈ H ↔ d ∣ x) := by
  intro Hf h
  have ha_pos : 0 < a := NeZero.pos a
  have hh_eq : h = 𝓘 H := by
    rw [𝓡, 𝔲 Hf (fun _ => by simp [Hf])]
  have hdvd : h ∣ a := by
    have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
    rw [𝓡, 𝕪 a, ← hh_eq] at hlag
    exact ⟨𝓘 (ZMod a ⧸ H), by linarith⟩
  have hh_pos : 0 < h := 𝒪.mpr               ⟨0, 𝒜.mpr                 ⟨𝒱               _, H.zero_mem⟩⟩
  let d := a / h
  have hdh : d * h = a := Nat.div_mul_cancel hdvd
  have hd_pos : 0 < d := 𝒽 fun h0 => by rw [h0, zero_mul] at hdh; omega
  refine ⟨hdvd, hh_pos, hd_pos, hdh, ?_⟩
  let D : Finset (ZMod a) := 𝒹.filter           fun z : ZMod a => d ∣ z.val
  have hHf_sub : Hf ⊆ D := by
    intro z hz
    have hzH : z ∈ H := (𝒜.mp hz).2
    have hord : h • z = 0 := by
      have h1 : (𝓘 H) • (⟨z, hzH⟩ : H) = 0 :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard _)
      have h2 : ((𝓘 H) • (⟨z, hzH⟩ : H)).1 = (0 : H).1 := congrArg Subtype.val h1
      change (𝓘 H) • z = 0 at h2
      rwa [← hh_eq] at h2
    have hcast : ((h * z.val : ℕ) : ZMod a) = 0 := by
      rw [𝔩, 𝓹, ← nsmul_eq_mul]; exact hord
    have ha_dvd : a ∣ h * z.val := (𝓠 (h * z.val) a).mp hcast
    have ha_dvd' : h * d ∣ h * z.val := by rwa [mul_comm, hdh]
    exact 𝒜.mpr ⟨𝒱 _, (mul_dvd_mul_iff_left hh_pos.ne').mp ha_dvd'⟩
  have hD_card : D.card = h := by
    rw [← 𝔒 h]
    symm
    refine 𝔆 (s := 𝓎 h) (t := D) (fun i _ => ((i * d : ℕ) : ZMod a)) ?_ ?_ ?_
    · intro i hi
      rw [𝓏] at hi
      have hlt : i * d < a := by rw [← hdh, mul_comm d h]; exact 𝔋 hi hd_pos
      refine 𝒜.mpr ⟨𝒱 _, ?_⟩
      rw [𝓧, 𝓓 hlt]
      exact dvd_mul_left d i
    · intro i₁ hi₁ i₂ hi₂ hEq
      rw [𝓏] at hi₁ hi₂
      have hlt1 : i₁ * d < a := by rw [← hdh, mul_comm d h]; exact 𝔋 hi₁ hd_pos
      have hlt2 : i₂ * d < a := by rw [← hdh, mul_comm d h]; exact 𝔋                           hi₂ hd_pos
      have hval := congrArg 𝔰 hEq
      rw [𝓧, 𝓧, 𝓓 hlt1, 𝓓 hlt2] at hval
      exact 𝔔 hd_pos hval
    · intro z hz
      have hdz : d ∣ z.val := (𝒜.mp hz).2
      rcases hdz with ⟨i, hi⟩
      have hilt : i < h := by
        have hza : z.val < a := 𝔞 z
        rw [hi, ← hdh] at hza
        exact lt_of_mul_lt_mul_left hza (𝓢 d)
      refine ⟨i, 𝓏.mpr hilt, ?_⟩
      rw [mul_comm i d, ← hi, 𝓹]
  have hHf_eq : Hf = D := 𝓌 hHf_sub (le_of_eq hD_card)
  intro x
  have h1 : (x : ZMod a) ∈ H ↔ (x : ZMod a) ∈ D := by
    rw [← hHf_eq]; simp [Hf]
  rw [h1]
  simp only [D, 𝒜, 𝒱, true_and, 𝓧]
  have hda : d ∣ a := ⟨h, hdh.symm⟩
  exact Nat.dvd_mod_iff hda

end M3A

namespace M3B


open M2 M3A
open scoped Classical Pointwise

/-! ### Helper lemmas for Section 3 & Section 4 -/

private lemma iterSum_two {G : Type*} [AddCommGroup G] [DecidableEq G] (T : Finset G) :
    iterSum T 2 = T + T := by
  ext x; simp [iterSum, 𝒣]

lemma min_add_card_mul_le_max {S : Finset ℕ} {a b : ℕ} (ha : 0 < a)
    (hS : S.Nonempty) (hb : ∀ x ∈ S, x ≤ b)
    (hcong : ∀ x ∈ S, ∀ y ∈ S, x % a = y % a) :
    S.min' hS + (S.card - 1) * a ≤ b := by
  set m := S.min' hS
  have hmS : m ∈ S := 𝒰 S hS
  have hle : ∀ x ∈ S, m ≤ x := fun x hx => 𝒺 S x hx
  have hsub : S ⊆ (𝓎 ((b - m) / a + 1)).image (fun k => m + k * a) := by
    intro x hx
    have hmx : m ≤ x := hle x hx
    have hxb : x ≤ b := hb x hx
    have hmod : x % a = m % a := hcong x hx m hmS
    have hdvd : a ∣ x - m := by
      have h1 : ((x - m) + m) % a = m % a := by rw [𝓆 hmx, hmod]
      rw [𝓴]
      have h2 : ((x - m) % a + m % a) % a = m % a := by rwa [𝓯          ] at h1
      have hlt1 : (x - m) % a < a := 𝓐          _ ha
      have hlt2 : m % a < a := 𝓐          _ ha
      by_cases hs : (x - m) % a + m % a < a
      · rw [𝓓 hs] at h2; omega
      · have : ((x - m) % a + m % a) % a = (x - m) % a + m % a - a := by
          rw [𝕏 (by omega), 𝓓 (by omega)]
        omega
    rcases hdvd with ⟨k, hk⟩
    have hxEq : m + k * a = x := by rw [mul_comm, ← hk]; omega
    refine 𝒡.mpr ⟨k, 𝓏.mpr ?_, hxEq⟩
    have hka : k * a ≤ b - m := by omega
    have : k ≤ (b - m) / a := (𝒻                     ha).mpr hka
    omega
  have hcard : S.card ≤ (b - m) / a + 1 := by
    calc S.card ≤ ((𝓎 ((b - m) / a + 1)).image (fun k => m + k * a)).card := 𝒠 hsub
      _ ≤ (𝓎 ((b - m) / a + 1)).card := 𝓬
      _ = (b - m) / a + 1 := 𝔒 _
  have hmul : (S.card - 1) * a ≤ (b - m) / a * a := 𝒷 a (𝕉 hcard)
  have hdiv : (b - m) / a * a ≤ b - m := 𝔇 (b - m) a
  have hmb : m ≤ b := hb m hmS
  omega

lemma rep_of_cong_le {I : Finset ℕ} {a s x : ℕ}
    (haI : a ∈ I) (hs : inSemigroup I s) (hsx : s ≤ x)
    (hmod : (x : ZMod a) = (s : ZMod a)) : inSemigroup I x := by
  by_cases ha0 : a = 0
  · subst ha0
    have : (x : ℤ) = (s : ℤ) := by simpa using hmod
    have : x = s := by omega
    exact this ▸ hs
  · have ha : 0 < a := 𝒽                  ha0
    have hdvd : a ∣ x - s := by
      have h1 : ((x - s : ℕ) : ZMod a) = 0 := by
        rw [𝔊 hsx, hmod, sub_self]
      exact (𝓠 (x - s) a).mp h1
    rcases hdvd with ⟨q, hq⟩
    have hxEq : x = s + q * a := by rw [mul_comm, ← hq, 𝓚 hsx]
    rw [hxEq]
    exact inSemigroup_add hs (inSemigroup_mul haI q)

-- Fact (F1)
private lemma fact_F1 {I : Finset ℕ} {L U a b : ℕ}
    (haI : a ∈ I) (hb : ∀ y ∈ I, y ≤ b) (hLb : b < L)
    {x : ℕ} (hx : x ∈ 𝒝 L U)
    (hT : (x : ZMod a) ∈ I.image (fun y : ℕ => (y : ZMod a))) :
    x ∈ (𝒝 L U).filter (inSemigroup I) := by
  rcases 𝒡.mp hT with ⟨y, hyI, hyx⟩
  have hxL : L ≤ x := (𝒞.mp hx).1
  have hyb : y ≤ b := hb y hyI
  exact 𝒜.mpr ⟨hx, rep_of_cong_le haI (inSemigroup_mem hyI) (by omega) hyx.symm⟩

-- Fact (F2)
lemma fact_F2 {I : Finset ℕ} {L U a b : ℕ}
    (ha : 0 < a) (haI : a ∈ I) (hb : ∀ y ∈ I, y ≤ b) (hLU : L ≤ U) (hU2b : 2 * b ≤ U)
    (har : a ≤ U - L + 1)
    {z : ZMod a} (hz : z ∈ I.image (fun y : ℕ => (y : ZMod a)) + I.image (fun y : ℕ => (y : ZMod a))) :
    ∃ x ∈ (𝒝 L U).filter (inSemigroup I), (x : ZMod a) = z := by
  rcases 𝒣.mp hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
  rcases 𝒡.mp hz₁ with ⟨y₁, hy₁, rfl⟩
  rcases 𝒡.mp hz₂ with ⟨y₂, hy₂, rfl⟩
  set s := y₁ + y₂
  have hsU : s ≤ U := by have := hb y₁ hy₁; have := hb y₂ hy₂; omega
  set rem := (U - s) % a
  have hrem : rem < a := 𝓐          _ ha
  set x := U - rem
  have hxL : L ≤ x := by omega
  have hxU : x ≤ U := 𝔧          U rem
  have hxA : x ∈ 𝒝          L U := 𝒞.mpr              ⟨hxL, hxU⟩
  have hdiv : U - s = ((U - s) / a) * a + rem := by rw [mul_comm]; exact (𝔜 (U - s) a).symm
  have hxEq : x = s + ((U - s) / a) * a := by
    have : rem ≤ U - s := Nat.mod_le (U - s) a
    omega
  have hxRep : inSemigroup I x := by
    rw [hxEq]
    exact inSemigroup_add (inSemigroup_add (inSemigroup_mem hy₁) (inSemigroup_mem hy₂))
      (inSemigroup_mul haI ((U - s) / a))
  refine ⟨x, 𝒜.mpr ⟨hxA, hxRep⟩, ?_⟩
  rw [hxEq, 𝔀, 𝔩, 𝓗, mul_zero, add_zero, 𝔀]

lemma mk'_eq_zero_iff {G : Type*} [AddCommGroup G] (H : AddSubgroup G) (x : G) :
    QuotientAddGroup.mk' H x = 0 ↔ x ∈ H :=
  QuotientAddGroup.eq_zero_iff x

lemma zmod_injOn_Icc {b L U : ℕ} (hspan : U - L < b) :
    𝔍 (fun x : ℕ => (x : ZMod b)) (𝒝 L U) := by
  intro x₁ hx₁ x₂ hx₂ hEq
  dsimp only at hEq
  rcases 𝒞.mp hx₁ with ⟨hL1, hU1⟩
  rcases 𝒞.mp hx₂ with ⟨hL2, hU2⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hdvd : b ∣ x₂ - x₁ := (𝓠 (x₂ - x₁) b).mp
      (by rw [𝔊 hlt.le, hEq.symm, sub_self])
    have := 𝔁 (by omega) hdvd; omega
  · have hdvd : b ∣ x₁ - x₂ := (𝓠 (x₁ - x₂) b).mp
      (by rw [𝔊 hlt.le, hEq, sub_self])
    have := 𝔁 (by omega) hdvd; omega

lemma zmod_subgroup_div' {a : ℕ} [NeZero a] (H : AddSubgroup (ZMod a)) :
    (subgroupFinset H).card ∣ a ∧ 0 < (subgroupFinset H).card ∧
    0 < a / (subgroupFinset H).card ∧
    (a / (subgroupFinset H).card) * (subgroupFinset H).card = a ∧
    ∀ x : ℕ, ((x : ZMod a) ∈ H ↔ (a / (subgroupFinset H).card) ∣ x) :=
  zmod_subgroup_div H

-- Helper: coset membership in ZMod a = mod d congruence
lemma zmod_coset_mod_iff {a : ℕ} [NeZero a] (H : AddSubgroup (ZMod a))
    (u : ZMod a) (x : ℕ) :
    (QuotientAddGroup.mk' H (x : ZMod a) = QuotientAddGroup.mk' H u) ↔
      x % (a / (subgroupFinset H).card) = u.val % (a / (subgroupFinset H).card) := by
  set h := (subgroupFinset H).card
  set d := a / h
  obtain ⟨hdvd, hh_pos, hd_pos, hdh, hiff⟩ := zmod_subgroup_div' H
  have hda : d ∣ a := ⟨h, hdh.symm⟩
  have hq : QuotientAddGroup.mk' H (x : ZMod a) = QuotientAddGroup.mk' H u ↔ (x : ZMod a) - u ∈ H := by
    rw [← sub_eq_zero, ← map_sub]; exact mk'_eq_zero_iff H _
  rw [hq]
  have hval : (x : ZMod a) - u = ((x + (a - u.val) : ℕ) : ZMod a) := by
    have hu_lt : u.val < a := 𝔞 u
    rw [𝔀, 𝔊 hu_lt.le, 𝓗, 𝓹]
    ring
  rw [hval, hiff]
  change d ∣ x + (a - u.val) ↔ x % d = u.val % d
  have hu_lt : u.val < a := 𝔞 u
  constructor
  · intro hd_sum
    have h1 : (x + (a - u.val)) % d = 0 := 𝓴.mp hd_sum
    have h2 : (x + a) % d = (x + (a - u.val) + u.val) % d := by
      congr 1; omega
    rw [𝓯 (x + (a - u.val)), h1, zero_add, 𝕇] at h2
    have h3 : (x + a) % d = x % d := by
      rcases hda with ⟨k, hk⟩; rw [hk, mul_comm, 𝔴]
    exact h3.symm.trans h2
  · intro hmod
    rw [𝓴]
    have h1 : (x + (a - u.val)) % d = (x % d + (a - u.val) % d) % d := 𝓯 _ _ _
    rw [h1, hmod, ← 𝓯]
    have h2 : u.val + (a - u.val) = a := by omega
    rw [h2]
    exact 𝓴.mp hda

-- Helper: fiber size of a residue class in ZMod a inside Icc L U
lemma card_Icc_zmod_bounds {a : ℕ} [NeZero a] (L U : ℕ) (hLU : L ≤ U) (j : ZMod a) :
    let r := U - L + 1
    r / a ≤ ((𝒝 L U).filter fun x : ℕ => (x : ZMod a) = j).card ∧
      ((𝒝 L U).filter fun x : ℕ => (x : ZMod a) = j).card ≤ (r + a - 1) / a := by
  have ha : 0 < a := NeZero.pos a
  have hfilt : (𝒝 L U).filter (fun x : ℕ => (x : ZMod a) = j) =
      (𝒝 L U).filter (fun x : ℕ => x % a = j.val) := by
    ext x
    simp only [𝒜]
    constructor
    · rintro ⟨hx, hEq⟩
      refine ⟨hx, ?_⟩
      have := congrArg 𝔰 hEq
      rwa [𝓧] at this
    · rintro ⟨hx, hmod⟩
      refine ⟨hx, ?_⟩
      rw [← 𝓹 j, ← hmod, Ĉ]
  rw [hfilt]
  exact card_Icc_mod_bounds L U a j.val ha (𝔞 j) hLU

/-! ### Section 3: Lemma 3.3 (lem_long), Lemma 3.4 (lem_short), Proposition 3.5 (prop_least) -/

lemma lem_long {I : Finset ℕ} {L U : ℕ} (hIne : I.Nonempty)
    (ha_pos : 0 < I.min' hIne) (hLU : L ≤ U)
    (hLb : I.max' hIne < L) (hU2b : 2 * I.max' hIne ≤ U)
    (hr_ba : I.max' hIne - I.min' hIne + 1 ≤ U - L + 1)
    (hdiv : DivCondI (𝒝 L U) I)
    (hlong : 2 * I.min' hIne ≤ U - L + 1) :
    I.card ≤ ((𝒝 L U).filter (inSemigroup I)).card := by
  set a := I.min' hIne
  set b := I.max' hIne
  set A := 𝒝 L U
  set R := A.filter (inSemigroup I)
  set r := U - L + 1
  have : NeZero a := ⟨ha_pos.ne'⟩
  have haI : a ∈ I := 𝒰 I hIne
  have hab : a ≤ b := 𝒺 I b (𝒬 I hIne)
  have hI_sub : I ⊆ 𝒝 a b := fun y hy =>
    𝒞.mpr ⟨𝒺 I y hy, 𝒿 I y hy⟩
  let T : Finset (ZMod a) := I.image (fun y : ℕ => (y : ZMod a))
  have h0T : (0 : ZMod a) ∈ T := 𝒡.mpr ⟨a, haI, 𝓗 a⟩
  set H := stab (iterSum T 2)
  set Hf := subgroupFinset H
  set h := Hf.card
  obtain ⟨hdvd, hh_pos, hd_pos, hdh, hiffH⟩ := zmod_subgroup_div' H
  set d := a / h
  let φ := QuotientAddGroup.mk' H
  let Tbar : Finset (ZMod a ⧸ H) := T.image φ
  let Sbar : Finset (ZMod a ⧸ H) := (iterSum T 2).image φ
  set γ := Tbar.card
  have hkn := iter_kneser T h0T 2 le_rfl
  have hTH_sub : T + Hf ⊆ iterSum T 2 := hkn.1
  have hγpos : 1 ≤ γ := 𝒪.mpr ⟨φ 0, 𝒡.mpr ⟨0, h0T, rfl⟩⟩
  have hkn_card : (2 * γ - 1) * h ≤ (iterSum T 2).card := by
    have h1 : (2 * γ - 2 + 1) * h ≤ (iterSum T 2).card := hkn.2
    have h2 : 2 * γ - 2 + 1 = 2 * γ - 1 := by omega
    rwa [h2] at h1
  have hTbar_sub : Tbar ⊆ Sbar := by
    intro q hq
    rcases 𝒡.mp hq with ⟨t, ht, rfl⟩
    exact 𝒡.mpr ⟨t, hTH_sub (𝒣.mpr ⟨t, ht, 0, mem_subgroupFinset.mpr H.zero_mem, add_zero t⟩), rfl⟩
  have hSbar_card_eq : (iterSum T 2).card = Sbar.card * h := by
    have h1 := card_quotient_image_mul (iterSum T 2) H
    rw [add_stab_eq] at h1
    exact h1
  have hSbar_ge : 2 * γ - 1 ≤ Sbar.card := by
    rw [hSbar_card_eq] at hkn_card
    exact 𝔓 hkn_card hh_pos
  have hSbar_coset : ∀ z : ZMod a, φ z ∈ Sbar → z ∈ iterSum T 2 := by
    intro z hz
    rcases 𝒡.mp hz with ⟨w, hw, hEq⟩
    have hzw : z - w ∈ H := by
      have : φ (z - w) = 0 := by rw [map_sub, hEq, sub_self]
      exact (mk'_eq_zero_iff H (z - w)).mp this
    have hshift : shift (z - w) (iterSum T 2) = iterSum T 2 := hzw
    rw [← hshift, mem_shift]
    have : z - (z - w) = w := by abel
    rw [this]; exact hw
  set s := r / a
  have hs2 : 2 ≤ s := (𝒻 ha_pos).mpr (by omega)
  let mj (j : ZMod a) : ℕ := (I.filter fun y : ℕ => (y : ZMod a) = j).card
  have hmj_le : ∀ j ∈ T, mj j ≤ s + 1 := by
    intro j _
    have h1 : mj j ≤ ((𝒝 a b).filter fun y : ℕ => (y : ZMod a) = j).card := 𝒠 (𝓒 _ hI_sub)
    have h2 := (card_Icc_zmod_bounds a b hab j).2
    have h3 : (b - a + 1 + a - 1) / a ≤ (r + a - 1) / a := 𝓰 (by omega)
    have h4 : (r + a - 1) / a ≤ s + 1 := by
      have : r + a - 1 < a * (s + 2) := by
        have hlt : r < a * (s + 1) := 𝓱 r ha_pos
        have : a * (s + 2) = a * (s + 1) + a := by ring
        omega
      have : (r + a - 1) / a < s + 2 := 𝔣                    (by linarith)
      omega
    omega
  have hmj_sum : ∑ j ∈ T, mj j = I.card := by
    have hpart : I = T.biUnion (fun j => I.filter fun y : ℕ => (y : ZMod a) = j) := by
      ext y; simp only [𝒵, 𝒜, T, 𝒡]
      constructor
      · intro hy; exact ⟨(y : ZMod a), ⟨y, hy, rfl⟩, hy, rfl⟩
      · rintro ⟨_, _, hy, _⟩; exact hy
    rw [hpart, 𝒶]
    intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [𝒥]
    intro y hy₁ hy₂
    exact hne ((𝒜.mp hy₁).2.symm.trans (𝒜.mp hy₂).2)
  let δ (j : ZMod a) : ℕ := s + 1 - mj j
  set Δ := ∑ j ∈ T, δ j
  have hI_card_eq : I.card + Δ = (s + 1) * T.card := by
    have hsum : ∑ j ∈ T, (mj j + δ j) = ∑ _j ∈ T, (s + 1) := 𝓃 rfl fun j hj => 𝓚 (hmj_le j hj)
    rw [𝓈, hmj_sum, 𝒸, smul_eq_mul, mul_comm] at hsum
    exact hsum
  have hT_le_gh : T.card ≤ γ * h := by
    have hsub : T ⊆ T + Hf := fun t ht =>
      𝒣.mpr ⟨t, ht, 0, mem_subgroupFinset.mpr H.zero_mem, add_zero t⟩
    have hcard_TH : (T + Hf).card = γ * h := card_quotient_image_mul T H
    rw [← hcard_TH]
    exact 𝒠 hsub
  set η := γ * h - T.card
  by_contra hlt
  have hRlt : R.card < I.card := by omega
  -- Lower bound |R| ≥ s * c + (|2T| - c)
  have hR_fiber_T : ∀ j ∈ T, s ≤ (R.filter fun x : ℕ => (x : ZMod a) = j).card := by
    intro j hj
    have hsub : A.filter (fun x : ℕ => (x : ZMod a) = j) ⊆ R.filter (fun x : ℕ => (x : ZMod a) = j) := by
      intro x hx
      rcases 𝒜.mp hx with ⟨hxA, hxj⟩
      exact 𝒜.mpr ⟨fact_F1 haI (fun y hy => 𝒿 I y hy) hLb hxA (hxj.symm ▸ hj), hxj⟩
    exact (card_Icc_zmod_bounds L U hLU j).1.trans (𝒠 hsub)
  have hR_fiber_2T : ∀ j ∈ iterSum T 2, 1 ≤ (R.filter fun x : ℕ => (x : ZMod a) = j).card := by
    intro j hj
    rw [iterSum_two] at hj
    rcases fact_F2 ha_pos haI (fun y hy => 𝒿 I y hy) hLU hU2b (by omega) hj with ⟨x, hxR, hxj⟩
    exact 𝒪.mpr ⟨x, 𝒜.mpr ⟨hxR, hxj⟩⟩
  have hR_lb : s * T.card + ((iterSum T 2).card - T.card) ≤ R.card := by
    have hTsub2 : T ⊆ iterSum T 2 := fun t ht =>
      hTH_sub (𝒣.mpr ⟨t, ht, 0, mem_subgroupFinset.mpr H.zero_mem, add_zero t⟩)
    have hdisj : (iterSum T 2 : Set (ZMod a)).PairwiseDisjoint (fun j => R.filter fun x : ℕ => (x : ZMod a) = j) := by
      intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [𝒥]
      intro x h1 h2; exact hne ((𝒜.mp h1).2.symm.trans (𝒜.mp h2).2)
    have hbiU_sub : (iterSum T 2).biUnion (fun j => R.filter fun x : ℕ => (x : ZMod a) = j) ⊆ R := by
      intro x hx; rcases 𝒵.mp hx with ⟨_, _, hx'⟩; exact (𝒜.mp hx').1
    have hsum_le : ∑ j ∈ iterSum T 2, (R.filter fun x : ℕ => (x : ZMod a) = j).card ≤ R.card := by
      rw [← 𝒶 hdisj]; exact 𝒠 hbiU_sub
    rw [← 𝔘 hTsub2] at hsum_le
    have h1 : s * T.card ≤ ∑ j ∈ T, (R.filter fun x : ℕ => (x : ZMod a) = j).card := by
      calc s * T.card = ∑ _j ∈ T, s := by rw [𝒸, smul_eq_mul, mul_comm]
        _ ≤ _ := 𝒯 hR_fiber_T
    have h2 : (iterSum T 2 \ T).card ≤ ∑ j ∈ iterSum T 2 \ T, (R.filter fun x : ℕ => (x : ZMod a) = j).card := by
      calc (iterSum T 2 \ T).card = ∑ _j ∈ iterSum T 2 \ T, 1 := by simp
        _ ≤ _ := 𝒯 fun j hj => hR_fiber_2T j (𝓄.mp hj).1
    rw [𝓅 hTsub2] at h2
    omega
  have hdef : 2 * η + Δ < h := by
    have hTle2 : T.card ≤ (iterSum T 2).card := 𝒠 fun t ht =>
      hTH_sub (𝒣.mpr ⟨t, ht, 0, mem_subgroupFinset.mpr H.zero_mem, add_zero t⟩)
    have hγpos : 1 ≤ γ := 𝒪.mpr ⟨φ 0, 𝒡.mpr ⟨0, h0T, rfl⟩⟩
    have hmul1 : (2 * γ - 1) * h + h = 2 * (γ * h) := by
      zify [show 1 ≤ 2 * γ by omega]; ring
    have hmul2 : (s + 1) * T.card = s * T.card + T.card := by ring
    omega
  -- Step 1: every x ∈ A with (x : ZMod a) ∈ H is in R
  have hstep1 : ∀ x ∈ A, (x : ZMod a) ∈ H → x ∈ R := by
    intro x hxA hxH
    let T0 := T.filter (· ∈ H)
    have hT0_sub : T0 ⊆ Hf := fun t ht => mem_subgroupFinset.mpr (𝒜.mp ht).2
    have hT0_le_h : T0.card ≤ h := 𝒠 hT0_sub
    set η0 := h - T0.card
    have hη0_le : η0 ≤ η := by
      have hdisj : Disjoint T0 (Hf \ T0) := disjoint_sdiff_self_right
      have hsub : Hf \ T0 ⊆ (T + Hf) \ T := by
        intro z hz
        rcases 𝓄.mp hz with ⟨hzH, hznT0⟩
        refine 𝓄.mpr ⟨𝒣.mpr ⟨0, h0T, z, hzH, zero_add z⟩, ?_⟩
        intro hzT
        exact hznT0 (𝒜.mpr ⟨hzT, mem_subgroupFinset.mp hzH⟩)
      have hcard_TH : (T + Hf).card = γ * h := card_quotient_image_mul T H
      have hTsubTH : T ⊆ T + Hf := fun t ht =>
        𝒣.mpr ⟨t, ht, 0, mem_subgroupFinset.mpr H.zero_mem, add_zero t⟩
      have h1 := 𝒠 hsub
      rw [𝓅 hT0_sub, 𝓅 hTsubTH, hcard_TH] at h1
      exact h1
    set Δ0 := ∑ j ∈ T0, δ j
    have hΔ0_le : Δ0 ≤ Δ := 𝓑 (𝓼 _ T)
    set z := (x : ZMod a)
    let Pz := T0.filter fun u => z - u ∈ T0
    have hPz_ge : h - 2 * η0 ≤ Pz.card := by
      let img := T0.image (fun u => z - u)
      have himg_sub : img ⊆ Hf := by
        intro w hw; rcases 𝒡.mp hw with ⟨u, hu, rfl⟩
        exact mem_subgroupFinset.mpr (H.sub_mem hxH (𝒜.mp hu).2)
      have himg_card : img.card = T0.card := 𝒴 T0 fun _ _ hEq => sub_right_injective hEq
      have hPz_eq : Pz.card = (T0 ∩ img).card := by
        refine 𝔆 (fun u _ => z - u) ?_ ?_ ?_
        · intro u hu
          rcases 𝒜.mp hu with ⟨huT0, hzuT0⟩
          exact 𝒩.mpr ⟨hzuT0, 𝒡.mpr ⟨u, huT0, rfl⟩⟩
        · intro u₁ _ u₂ _ hEq; exact sub_right_injective hEq
        · intro w hw
          rcases 𝒩.mp hw with ⟨hwT0, hwimg⟩
          rcases 𝒡.mp hwimg with ⟨u, huT0, huw⟩
          exact ⟨u, 𝒜.mpr ⟨huT0, huw.symm ▸ hwT0⟩, huw⟩
      have hun := 𝒠 (𝓁 hT0_sub himg_sub)
      have huc := 𝓭 T0 img
      omega
    have hsum_Pz : ∑ u ∈ Pz, (δ u + δ (z - u)) ≤ 2 * Δ0 := by
      rw [𝓈]
      have h1 : ∑ u ∈ Pz, δ u ≤ Δ0 := 𝓑 (𝓼 _ T0)
      have h2 : ∑ u ∈ Pz, δ (z - u) ≤ Δ0 := by
        have hinj : 𝔍 (fun u => z - u) Pz := fun _ _ _ _ hEq => sub_right_injective hEq
        rw [← 𝕌 (f := δ) hinj]
        refine 𝓑 ?_
        intro w hw; rcases 𝒡.mp hw with ⟨u, hu, rfl⟩
        exact (𝒜.mp hu).2
      omega
    have hex_pair : ∃ u ∈ Pz, δ u + δ (z - u) ≤ 1 := by
      by_contra hall; push Not at hall
      have h2ge : 2 * Pz.card ≤ ∑ u ∈ Pz, (δ u + δ (z - u)) := by
        calc 2 * Pz.card = ∑ _u ∈ Pz, 2 := by rw [𝒸, smul_eq_mul, mul_comm]
          _ ≤ _ := 𝒯 fun u hu => hall u hu
      omega
    rcases hex_pair with ⟨u, huPz, hδ_le⟩
    have huT0 : u ∈ T0 := (𝒜.mp huPz).1
    have hvT0 : z - u ∈ T0 := (𝒜.mp huPz).2
    have huT : u ∈ T := (𝒜.mp huT0).1
    have hvT : z - u ∈ T := (𝒜.mp hvT0).1
    let Su := I.filter fun y : ℕ => (y : ZMod a) = u
    let Sv := I.filter fun y : ℕ => (y : ZMod a) = z - u
    have hSu_ne : Su.Nonempty := by
      rcases 𝒡.mp huT with ⟨y, hyI, hyu⟩
      exact ⟨y, 𝒜.mpr ⟨hyI, hyu⟩⟩
    have hSv_ne : Sv.Nonempty := by
      rcases 𝒡.mp hvT with ⟨y, hyI, hyv⟩
      exact ⟨y, 𝒜.mpr ⟨hyI, hyv⟩⟩
    set gu := Su.min' hSu_ne
    set gv := Sv.min' hSv_ne
    have hgu_bd : gu + (mj u - 1) * a ≤ b :=
      min_add_card_mul_le_max ha_pos hSu_ne (fun y hy => 𝒿 I y (𝒜.mp hy).1)
        (fun y₁ hy₁ y₂ hy₂ => by
          have h1 := congrArg 𝔰 ((𝒜.mp hy₁).2.trans (𝒜.mp hy₂).2.symm)
          simpa [𝓧] using h1)
    have hgv_bd : gv + (mj (z - u) - 1) * a ≤ b :=
      min_add_card_mul_le_max ha_pos hSv_ne (fun y hy => 𝒿 I y (𝒜.mp hy).1)
        (fun y₁ hy₁ y₂ hy₂ => by
          have h1 := congrArg 𝔰 ((𝒜.mp hy₁).2.trans (𝒜.mp hy₂).2.symm)
          simpa [𝓧] using h1)
    have hmu_pos : 1 ≤ mj u := 𝒪.mpr hSu_ne
    have hmv_pos : 1 ≤ mj (z - u) := 𝒪.mpr hSv_ne
    have hmu_le := hmj_le u huT
    have hmv_le := hmj_le (z - u) hvT
    have hδu : mj u + δ u = s + 1 := 𝓚 hmu_le
    have hδv : mj (z - u) + δ (z - u) = s + 1 := 𝓚 hmv_le
    have hsum_le_L : gu + gv ≤ L := by
      have h1 : (mj u - 1) + (mj (z - u) - 1) ≥ 2 * s - 1 := by omega
      have h2 : (2 * s - 1) * a ≤ (mj u - 1) * a + (mj (z - u) - 1) * a := by
        rw [← add_mul]; exact 𝒷 a h1
      have h3 : (s + 1) * a ≤ (2 * s - 1) * a := 𝒷 a (by omega)
      have h4 : r < a * (s + 1) := 𝓱 r ha_pos
      have h5 : (s + 1) * a = a * (s + 1) := mul_comm _ _
      omega
    have hxL : L ≤ x := (𝒞.mp hxA).1
    have hgu_I : gu ∈ I := (𝒜.mp (𝒰 Su hSu_ne)).1
    have hgv_I : gv ∈ I := (𝒜.mp (𝒰 Sv hSv_ne)).1
    have hcong : (x : ZMod a) = ((gu + gv : ℕ) : ZMod a) := by
      have hgu_z : (gu : ZMod a) = u := (𝒜.mp (𝒰 Su hSu_ne)).2
      have hgv_z : (gv : ZMod a) = z - u := (𝒜.mp (𝒰 Sv hSv_ne)).2
      rw [𝔀, hgu_z, hgv_z]; abel
    exact 𝒜.mpr ⟨hxA, rep_of_cong_le haI
      (inSemigroup_add (inSemigroup_mem hgu_I) (inSemigroup_mem hgv_I)) (by omega) hcong⟩
  -- Step 2: coset-by-coset comparison
  let Rq (q : ZMod a ⧸ H) : Finset ℕ := R.filter fun x : ℕ => φ (x : ZMod a) = q
  let Iq (q : ZMod a ⧸ H) : Finset ℕ := I.filter fun y : ℕ => φ (y : ZMod a) = q
  have hI_sum : ∑ q ∈ Tbar, (Iq q).card = I.card := by
    have hpart : I = Tbar.biUnion Iq := by
      ext y; simp only [𝒵, Iq, 𝒜, Tbar, T, 𝒡]
      constructor
      · intro hy; exact ⟨φ (y : ZMod a), ⟨(y : ZMod a), ⟨y, hy, rfl⟩, rfl⟩, hy, rfl⟩
      · rintro ⟨_, _, hy, _⟩; exact hy
    rw [hpart, 𝒶]
    intro q₁ _ q₂ _ hne; change Disjoint _ _; rw [𝒥]
    intro y h1 h2; exact hne ((𝒜.mp h1).2.symm.trans (𝒜.mp h2).2)
  have hR_sum : ∑ q ∈ Sbar, (Rq q).card ≤ R.card := by
    have hdisj : (Sbar : Set (ZMod a ⧸ H)).PairwiseDisjoint Rq := by
      intro q₁ _ q₂ _ hne; change Disjoint _ _; rw [𝒥]
      intro x h1 h2; exact hne ((𝒜.mp h1).2.symm.trans (𝒜.mp h2).2)
    rw [← 𝒶 hdisj]
    exact 𝒠 fun x hx => by
      rcases 𝒵.mp hx with ⟨_, _, hx'⟩; exact (𝒜.mp hx').1
  have h0_Tbar : (0 : ZMod a ⧸ H) ∈ Tbar := 𝒡.mpr ⟨0, h0T, map_zero φ⟩
  have hcoset0 : (Iq 0).card ≤ (Rq 0).card := by
    have hI0 : Iq 0 = I.filter (d ∣ ·) := by
      ext y; simp only [Iq, 𝒜]
      rw [mk'_eq_zero_iff H, hiffH]
    have hR0 : Rq 0 = A.filter (d ∣ ·) := by
      ext x; simp only [Rq, 𝒜]
      rw [mk'_eq_zero_iff H, hiffH]
      constructor
      · rintro ⟨hxR, hdx⟩; exact ⟨(𝒜.mp hxR).1, hdx⟩
      · rintro ⟨hxA, hdx⟩; exact ⟨hstep1 x hxA ((hiffH x).mpr hdx), hdx⟩
    rw [hI0, hR0]
    exact hdiv d hd_pos
  have hcoset_occ : ∀ q ∈ Tbar, (Iq q).card ≤ (Rq q).card + h := by
    intro q hq
    let C : Finset (ZMod a) := 𝒹.filter fun z : ZMod a => φ z = q
    have hC_card : C.card = h := by
      rcases 𝒡.mp hq with ⟨t, _, rfl⟩
      have hCeq : C = shift t Hf := by
        ext z; simp only [C, 𝒜, 𝒱, true_and, mem_shift, Hf, mem_subgroupFinset]
        rw [show (φ z = φ t) ↔ z - t ∈ H by
          rw [← sub_eq_zero, ← map_sub]; exact mk'_eq_zero_iff H _]
      rw [hCeq, card_shift]
    have hC_sub_2T : C ⊆ iterSum T 2 := fun z hz => hSbar_coset z ((𝒜.mp hz).2 ▸ hTbar_sub hq)
    let CT := C ∩ T
    have hIq_le : (Iq q).card ≤ (s + 1) * CT.card := by
      have hpart : Iq q = CT.biUnion (fun j => I.filter fun y : ℕ => (y : ZMod a) = j) := by
        ext y; simp only [Iq, 𝒵, 𝒜, CT, 𝒩, C, 𝒱, true_and]
        constructor
        · rintro ⟨hyI, hφy⟩
          exact ⟨(y : ZMod a), ⟨hφy, 𝒡.mpr ⟨y, hyI, rfl⟩⟩, hyI, rfl⟩
        · rintro ⟨j, ⟨hj, _⟩, hyI, hyj⟩; exact ⟨hyI, hyj ▸ hj⟩
      rw [hpart, 𝒶]
      · calc ∑ j ∈ CT, mj j ≤ ∑ _j ∈ CT, (s + 1) := 𝒯 fun j hj => hmj_le j (𝒩.mp hj).2
          _ = (s + 1) * CT.card := by rw [𝒸, smul_eq_mul, mul_comm]
      · intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [𝒥]
        intro y h1 h2; exact hne ((𝒜.mp h1).2.symm.trans (𝒜.mp h2).2)
    have hRq_ge : s * CT.card + (h - CT.card) ≤ (Rq q).card := by
      have hdisj : (C : Set (ZMod a)).PairwiseDisjoint (fun j => R.filter fun x : ℕ => (x : ZMod a) = j) := by
        intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [𝒥]
        intro x h1 h2; exact hne ((𝒜.mp h1).2.symm.trans (𝒜.mp h2).2)
      have hbiU_sub : C.biUnion (fun j => R.filter fun x : ℕ => (x : ZMod a) = j) ⊆ Rq q := by
        intro x hx; rcases 𝒵.mp hx with ⟨j, hjC, hx'⟩
        rcases 𝒜.mp hx' with ⟨hxR, hxj⟩
        exact 𝒜.mpr ⟨hxR, hxj ▸ (𝒜.mp hjC).2⟩
      have hsum_le : ∑ j ∈ C, (R.filter fun x : ℕ => (x : ZMod a) = j).card ≤ (Rq q).card := by
        rw [← 𝒶 hdisj]; exact 𝒠 hbiU_sub
      have hCT_sub : CT ⊆ C := 𝓂
      rw [← 𝔘 hCT_sub] at hsum_le
      have h1 : s * CT.card ≤ ∑ j ∈ CT, (R.filter fun x : ℕ => (x : ZMod a) = j).card := by
        calc s * CT.card = ∑ _j ∈ CT, s := by rw [𝒸, smul_eq_mul, mul_comm]
          _ ≤ _ := 𝒯 fun j hj => hR_fiber_T j (𝒩.mp hj).2
      have h2 : (C \ CT).card ≤ ∑ j ∈ C \ CT, (R.filter fun x : ℕ => (x : ZMod a) = j).card := by
        calc (C \ CT).card = ∑ _j ∈ C \ CT, 1 := by simp
          _ ≤ _ := 𝒯 fun j hj => hR_fiber_2T j (hC_sub_2T (𝓄.mp hj).1)
      rw [𝓅 hCT_sub, hC_card] at h2
      omega
    have hCT_le_h : CT.card ≤ h := hC_card ▸ 𝒠 𝓂
    have hmul : (s + 1) * CT.card = s * CT.card + CT.card := by ring
    omega
  have hcoset_unocc : ∀ q ∈ Sbar \ Tbar, h ≤ (Rq q).card := by
    intro q hq
    have hqS : q ∈ Sbar := (𝓄.mp hq).1
    let C : Finset (ZMod a) := 𝒹.filter fun z : ZMod a => φ z = q
    have hC_card : C.card = h := by
      rcases 𝒡.mp hqS with ⟨t, _, rfl⟩
      have hCeq : C = shift t Hf := by
        ext z; simp only [C, 𝒜, 𝒱, true_and, mem_shift, Hf, mem_subgroupFinset]
        rw [show (φ z = φ t) ↔ z - t ∈ H by
          rw [← sub_eq_zero, ← map_sub]; exact mk'_eq_zero_iff H _]
      rw [hCeq, card_shift]
    have hdisj : (C : Set (ZMod a)).PairwiseDisjoint (fun j => R.filter fun x : ℕ => (x : ZMod a) = j) := by
      intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [𝒥]
      intro x h1 h2; exact hne ((𝒜.mp h1).2.symm.trans (𝒜.mp h2).2)
    have hbiU_sub : C.biUnion (fun j => R.filter fun x : ℕ => (x : ZMod a) = j) ⊆ Rq q := by
      intro x hx; rcases 𝒵.mp hx with ⟨j, hjC, hx'⟩
      rcases 𝒜.mp hx' with ⟨hxR, hxj⟩
      exact 𝒜.mpr ⟨hxR, hxj ▸ (𝒜.mp hjC).2⟩
    calc h = C.card := hC_card.symm
      _ = ∑ _j ∈ C, 1 := by simp
      _ ≤ ∑ j ∈ C, (R.filter fun x : ℕ => (x : ZMod a) = j).card := 𝒯                 fun j hj => hR_fiber_2T j (hSbar_coset j ((𝒜.mp                 hj).2 ▸ hqS))
      _ = (C.biUnion (fun j => R.filter fun x : ℕ => (x : ZMod a) = j)).card := (𝒶                   hdisj).symm
      _ ≤ (Rq q).card := 𝒠 hbiU_sub
  -- Combine sums
  rw [← 𝔘 hTbar_sub] at hR_sum
  have h1 : (γ - 1) * h ≤ ∑ q ∈ Sbar \ Tbar, (Rq q).card := by
    calc (γ - 1) * h ≤ (Sbar \ Tbar).card * h := by
          rw [𝓅 hTbar_sub]
          exact 𝒷 h (by omega)
      _ = ∑ _q ∈ Sbar \ Tbar, h := by rw [𝒸, smul_eq_mul]
      _ ≤ ∑ q ∈ Sbar \ Tbar, (Rq q).card := 𝒯 hcoset_unocc
  have h2 : I.card ≤ ∑ q ∈ Tbar, (Rq q).card + (γ - 1) * h := by
    rw [← hI_sum, ← 𝓇 Tbar (fun q => (Iq q).card) h0_Tbar,
      ← 𝓇 Tbar (fun q => (Rq q).card) h0_Tbar]
    have hrest : ∑ q ∈ Tbar.erase 0, (Iq q).card ≤ ∑ q ∈ Tbar.erase 0, ((Rq q).card + h) := 𝒯 fun q hq => hcoset_occ q (𝔙 hq)
    rw [𝓈, 𝒸, smul_eq_mul, 𝓮 h0_Tbar] at hrest
    have hTbar_eq : Tbar.card = γ := rfl
    rw [hTbar_eq] at hrest
    omega
  omega

end M3B

namespace M3B2


open M2 M3A M3B
open scoped Classical Pointwise

private lemma iterSum_two' {G : Type*} [AddCommGroup G] [DecidableEq G] (T : Finset G) :
    iterSum T 2 = T + T := by
  ext x; simp [iterSum, 𝒣]

lemma lem_short {I : Finset ℕ} {L U : ℕ} (hIne : I.Nonempty)
    (ha_pos : 0 < I.min' hIne) (hLU : L ≤ U)
    (_hLb : I.max' hIne < L) (hU2b : 2 * I.max' hIne ≤ U)
    (hr_ba : I.max' hIne - I.min' hIne + 1 ≤ U - L + 1)
    (hdiv : DivCondI (𝒝 L U) I)
    (hshort1 : I.min' hIne ≤ U - L + 1)
    (hshort2 : U - L + 1 < 2 * I.min' hIne) :
    I.card ≤ ((𝒝 L U).filter (inSemigroup I)).card := by
  set a := I.min' hIne
  set b := I.max' hIne
  set A := 𝒝 L U
  set R := A.filter (inSemigroup I)
  set r := U - L + 1
  have : NeZero a := ⟨ha_pos.ne'⟩
  have haI : a ∈ I := 𝒰 I hIne
  have hab : a ≤ b := 𝒺 I b (𝒬 I hIne)
  have hI_sub : I ⊆ 𝒝 a b := fun y hy =>
    𝒞.mpr ⟨𝒺 I y hy, 𝒿 I y hy⟩
  let T : Finset (ZMod a) := I.image (fun y : ℕ => (y : ZMod a))
  have h0T : (0 : ZMod a) ∈ T := 𝒡.mpr ⟨a, haI, 𝓗 a⟩
  set H := stab (iterSum T 2)
  set Hf := subgroupFinset H
  set h := Hf.card
  obtain ⟨hdvd, hh_pos, hd_pos, hdh, hiffH⟩ := zmod_subgroup_div' H
  set d := a / h
  let φ := QuotientAddGroup.mk' H
  let Tbar : Finset (ZMod a ⧸ H) := T.image φ
  let Sbar : Finset (ZMod a ⧸ H) := (iterSum T 2).image φ
  set γ := Tbar.card
  have hkn := iter_kneser T h0T 2 le_rfl
  have hTH_sub : T + Hf ⊆ iterSum T 2 := hkn.1
  have hγpos : 1 ≤ γ := 𝒪.mpr ⟨φ 0, 𝒡.mpr ⟨0, h0T, rfl⟩⟩
  have hkn_card : (2 * γ - 1) * h ≤ (iterSum T 2).card := by
    have h1 : (2 * γ - 2 + 1) * h ≤ (iterSum T 2).card := hkn.2
    have h2 : 2 * γ - 2 + 1 = 2 * γ - 1 := by omega
    rwa [h2] at h1
  have hTbar_sub : Tbar ⊆ Sbar := by
    intro q hq
    rcases 𝒡.mp hq with ⟨t, ht, rfl⟩
    exact 𝒡.mpr ⟨t, hTH_sub (𝒣.mpr ⟨t, ht, 0, mem_subgroupFinset.mpr H.zero_mem, add_zero t⟩), rfl⟩
  have hSbar_card_eq : (iterSum T 2).card = Sbar.card * h := by
    have h1 := card_quotient_image_mul (iterSum T 2) H
    rw [add_stab_eq] at h1; exact h1
  have hSbar_ge : 2 * γ - 1 ≤ Sbar.card := by
    rw [hSbar_card_eq] at hkn_card
    exact 𝔓 hkn_card hh_pos
  have hSbar_coset : ∀ z : ZMod a, φ z ∈ Sbar → z ∈ iterSum T 2 := by
    intro z hz
    rcases 𝒡.mp hz with ⟨w, hw, hEq⟩
    have hzw : z - w ∈ H := (mk'_eq_zero_iff H (z - w)).mp (by rw [map_sub, hEq, sub_self])
    have hshift : shift (z - w) (iterSum T 2) = iterSum T 2 := hzw
    rw [← hshift, mem_shift]; convert hw using 1; abel
  let mj (j : ZMod a) : ℕ := (I.filter fun y : ℕ => (y : ZMod a) = j).card
  have hmj_pos : ∀ j ∈ T, 1 ≤ mj j := by
    intro j hj; rcases 𝒡.mp hj with ⟨y, hyI, hyj⟩
    exact 𝒪.mpr ⟨y, 𝒜.mpr ⟨hyI, hyj⟩⟩
  have hmj_le2 : ∀ j ∈ T, mj j ≤ 2 := by
    intro j _
    have h1 : mj j ≤ ((𝒝 a b).filter fun y : ℕ => (y : ZMod a) = j).card := 𝒠 (𝓒 _ hI_sub)
    have h2 := (card_Icc_zmod_bounds a b hab j).2
    have h3 : (b - a + 1 + a - 1) / a ≤ (3 * a - 2) / a := 𝓰 (by omega)
    have h4 : (3 * a - 2) / a < 3 := 𝔣 (by omega)
    omega
  let P : Finset (ZMod a) := T.filter fun j => mj j = 2
  have hI_card : I.card = T.card + P.card := by
    have hpart : I = T.biUnion (fun j => I.filter fun y : ℕ => (y : ZMod a) = j) := by
      ext y; simp only [𝒵, 𝒜, T, 𝒡]
      constructor
      · intro hy; exact ⟨(y : ZMod a), ⟨y, hy, rfl⟩, hy, rfl⟩
      · rintro ⟨_, _, hy, _⟩; exact hy
    rw [hpart, 𝒶]
    · have hsum : ∑ j ∈ T, mj j = ∑ j ∈ T, (1 + if mj j = 2 then 1 else 0) := 𝓃 rfl fun j hj => by
          have := hmj_pos j hj; have := hmj_le2 j hj
          split_ifs <;> omega
      rw [hsum, 𝓈, 𝒸, smul_eq_mul, mul_one, 𝕍, 𝕡]
    · intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [𝒥]
      intro y h1 h2; exact hne ((𝒜.mp h1).2.symm.trans (𝒜.mp h2).2)
  have hex_small_in_P : ∀ j ∈ P, ∃ g ∈ I, (g : ZMod a) = j ∧ g + a ≤ b := by
    intro j hj
    rcases 𝒜.mp hj with ⟨hjT, hmj2⟩
    let Sj := I.filter fun y : ℕ => (y : ZMod a) = j
    have hSj_ne : Sj.Nonempty := 𝒪.mp (by rw [show Sj.card = mj j from rfl, hmj2]; omega)
    refine ⟨Sj.min' hSj_ne, (𝒜.mp (𝒰 Sj hSj_ne)).1,
      (𝒜.mp (𝒰 Sj hSj_ne)).2, ?_⟩
    have hbd := min_add_card_mul_le_max (b := b) ha_pos hSj_ne
      (fun y hy => 𝒿 I y (𝒜.mp hy).1)
      (fun y₁ hy₁ y₂ hy₂ => by
        have h1 := congrArg 𝔰 ((𝒜.mp hy₁).2.trans (𝒜.mp hy₂).2.symm)
        simpa [𝓧] using h1)
    rw [show Sj.card = mj j from rfl, hmj2] at hbd
    simpa using hbd
  have h2P_rep : ∀ x ∈ A, (x : ZMod a) ∈ P + P → x ∈ R := by
    intro x hxA hx2P
    rcases 𝒣.mp hx2P with ⟨j₁, hj₁, j₂, hj₂, hEq⟩
    rcases hex_small_in_P j₁ hj₁ with ⟨g₁, hg₁I, hg₁j, hg₁b⟩
    rcases hex_small_in_P j₂ hj₂ with ⟨g₂, hg₂I, hg₂j, hg₂b⟩
    have hsum_le : g₁ + g₂ ≤ L := by omega
    have hxL : L ≤ x := (𝒞.mp              hxA).1
    refine 𝒜.mpr ⟨hxA, rep_of_cong_le haI
      (inSemigroup_add (inSemigroup_mem hg₁I) (inSemigroup_mem hg₂I)) (by omega) ?_⟩
    rw [𝔀, hg₁j, hg₂j, hEq]
  have hR_fiber_2T : ∀ j ∈ iterSum T 2, 1 ≤ (R.filter fun x : ℕ => (x : ZMod a) = j).card := by
    intro j hj
    rw [iterSum_two'] at hj
    rcases fact_F2 ha_pos haI (fun y hy => 𝒿 I y hy) hLU hU2b hshort1 hj with ⟨x, hxR, hxj⟩
    exact 𝒪.mpr ⟨x, 𝒜.mpr ⟨hxR, hxj⟩⟩
  have hR_ge_2T : (iterSum T 2).card ≤ R.card := by
    have hdisj : (iterSum T 2 : Set (ZMod a)).PairwiseDisjoint (fun j => R.filter fun x : ℕ => (x : ZMod a) = j) := by
      intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [𝒥]
      intro x h1 h2; exact hne ((𝒜.mp h1).2.symm.trans (𝒜.mp h2).2)
    calc (iterSum T 2).card = ∑ _j ∈ iterSum T 2, 1 := by simp
      _ ≤ ∑ j ∈ iterSum T 2, (R.filter fun x : ℕ => (x : ZMod a) = j).card := 𝒯                 hR_fiber_2T
      _ = ((iterSum T 2).biUnion (fun j => R.filter fun x : ℕ => (x : ZMod a) = j)).card := (𝒶                   hdisj).symm
      _ ≤ R.card := 𝒠 fun x hx => by
          rcases 𝒵.mp hx with ⟨_, _, hx'⟩; exact (𝒜.mp hx').1
  by_contra hlt
  have hRlt : R.card < I.card := by omega
  have hT_le_gh : T.card ≤ γ * h := by
    have hsub : T ⊆ T + Hf := fun t ht =>
      𝒣.mpr ⟨t, ht, 0, mem_subgroupFinset.mpr H.zero_mem, add_zero t⟩
    have hcard_TH : (T + Hf).card = γ * h := card_quotient_image_mul T H
    rw [← hcard_TH]
    exact 𝒠 hsub
  have hP_le_gh : P.card ≤ γ * h := (𝒠 (𝓼 _ T)).trans hT_le_gh
  set ω := γ * h - P.card
  have hω_lt : ω < h := by
    have hmul : (2 * γ - 1) * h + h = 2 * (γ * h) := by zify [show 1 ≤ 2 * γ by omega]; ring
    omega
  -- Case γ = 1 vs γ ≥ 2
  by_cases hγ1 : γ = 1
  · have hT_sub_Hf : T ⊆ Hf := by
      have h0bar : φ 0 ∈ Tbar := 𝒡.mpr ⟨0, h0T, rfl⟩
      have hTbar_eq : Tbar = {φ 0} := 𝓩.mpr ⟨h0bar, fun q hq =>
        𝓨.mp (by omega) q hq (φ 0) h0bar⟩
      intro t ht
      have hqt : φ t = φ 0 := 𝒢.mp (hTbar_eq ▸ 𝒡.mpr ⟨t, ht, rfl⟩)
      rw [map_zero] at hqt
      exact mem_subgroupFinset.mpr ((mk'_eq_zero_iff H t).mp hqt)
    have hP_sub_Hf : P ⊆ Hf := (𝓼 _ T).trans hT_sub_Hf
    have hPT_card : h < P.card + T.card := by rw [hγ1] at hkn_card; omega
    have hPT_eq : P + T = Hf := by
      have h := coset_pigeonhole H 0 0 P T (by simpa using hP_sub_Hf) (by simpa using hT_sub_Hf) hPT_card
      simpa using h
    have hAd_sub_R : A.filter (d ∣ ·) ⊆ R := by
      intro x hx
      rcases 𝒜.mp hx with ⟨hxA, hdx⟩
      have hxHf : (x : ZMod a) ∈ P + T := hPT_eq.symm ▸ mem_subgroupFinset.mpr ((hiffH x).mpr hdx)
      rcases 𝒣.mp hxHf with ⟨j₁, hj₁, j₂, hj₂, hEq⟩
      rcases hex_small_in_P j₁ hj₁ with ⟨g₁, hg₁I, hg₁j, hg₁b⟩
      rcases 𝒡.mp hj₂ with ⟨g₂, hg₂I, hg₂j⟩
      set s := g₁ + g₂
      have hs_le : s ≤ 2 * b - a := by have := 𝒿 I g₂ hg₂I; omega
      have hs_cong : (x : ZMod a) = (s : ZMod a) := by rw [𝔀           , hg₁j, hg₂j, hEq]
      have hs_le_x : s ≤ x := by
        by_contra hgt
        have hdvd_a : a ∣ s - x := by
          have : ((s - x : ℕ) : ZMod a) = 0 := by rw [𝔊 (by omega), ← hs_cong, sub_self]
          exact (𝓠 (s - x) a).mp this
        have ha_le : a ≤ s - x := 𝔁 (by omega) hdvd_a
        have hxL : L ≤ x := (𝒞.mp hxA).1
        omega
      exact 𝒜.mpr ⟨hxA, rep_of_cong_le haI
        (inSemigroup_add (inSemigroup_mem hg₁I) (inSemigroup_mem hg₂I)) hs_le_x hs_cong⟩
    have hId_eq : I.filter (d ∣ ·) = I := by
      rw [𝓷]
      intro y hy; exact (hiffH y).mp (mem_subgroupFinset.mp (hT_sub_Hf (𝒡.mpr ⟨y, hy, rfl⟩)))
    have h1 : I.card ≤ (A.filter (d ∣ ·)).card := by rw [← hId_eq]; exact hdiv d hd_pos
    have h2 := 𝒠 hAd_sub_R
    omega
  · have hγ2 : 2 ≤ γ := by omega
    let Cq (q : ZMod a ⧸ H) : Finset (ZMod a) := 𝒹.filter           fun z : ZMod a => φ z = q
    let Pq (q : ZMod a ⧸ H) : Finset (ZMod a) := P.filter fun z : ZMod a => φ z = q
    let Rq (q : ZMod a ⧸ H) : Finset ℕ := R.filter fun x : ℕ => φ (x : ZMod a) = q
    let Iq (q : ZMod a ⧸ H) : Finset ℕ := I.filter fun y : ℕ => φ (y : ZMod a) = q
    have hCq_card : ∀ q : ZMod a ⧸ H, (Cq q).card = h := by
      intro q
      rcases QuotientAddGroup.mk'_surjective H q with ⟨u, rfl⟩
      have hEq : Cq (φ u) = shift u Hf := by
        ext z; simp only [Cq, 𝒜, 𝒱, true_and, mem_shift, Hf, mem_subgroupFinset]
        rw [show (φ z = φ u) ↔ z - u ∈ H by rw [← sub_eq_zero, ← map_sub]; exact mk'_eq_zero_iff H _]
      rw [hEq, card_shift]
    have hPq_le_h : ∀ q, (Pq q).card ≤ h := fun q =>
      hCq_card q ▸ 𝒠 fun z hz => 𝒜.mpr ⟨𝒱 _, (𝒜.mp hz).2⟩
    have hω_sum : ∑ q ∈ Tbar, (h - (Pq q).card) = ω := by
      have hP_sum : ∑ q ∈ Tbar, (Pq q).card = P.card := by
        have hpart : P = Tbar.biUnion Pq := by
          ext z; simp only [𝒵, Pq, 𝒜, Tbar, 𝒡]
          constructor
          · intro hz; exact ⟨φ z, ⟨z, (𝒜.mp hz).1, rfl⟩, hz, rfl⟩
          · rintro ⟨_, _, hz, _⟩; exact hz
        rw [hpart, 𝒶]
        intro q₁ _ q₂ _ hne; change Disjoint _ _; rw [𝒥]
        intro z h1 h2; exact hne ((𝒜.mp h1).2.symm.trans (𝒜.mp h2).2)
      have hsum : ∑ q ∈ Tbar, ((Pq q).card + (h - (Pq q).card)) = ∑ _q ∈ Tbar, h := 𝓃 rfl fun q _ => 𝓚 (hPq_le_h q)
      rw [𝓈, hP_sum, 𝒸, smul_eq_mul] at hsum
      have hTbar_eq : Tbar.card = γ := rfl
      rw [hTbar_eq] at hsum
      omega
    have hPq_pos : ∀ q ∈ Tbar, 1 ≤ (Pq q).card := by
      intro q hq; by_contra h0
      have hle : h - (Pq q).card ≤ ω :=
        hω_sum ▸ 𝓻 (f := fun w => h - (Pq w).card) (fun _ _ => 𝓢 _) hq
      have := hPq_le_h q
      omega
    have hcoset_sum_2P : ∀ q₁ q₂ : ZMod a ⧸ H, h < (Pq q₁).card + (Pq q₂).card →
        Cq (q₁ + q₂) ⊆ P + P := by
      intro q₁ q₂ hgt
      rcases QuotientAddGroup.mk'_surjective H q₁ with ⟨u₁, rfl⟩
      rcases QuotientAddGroup.mk'_surjective H q₂ with ⟨u₂, rfl⟩
      have hsub1 : Pq (φ u₁) ⊆ shift u₁ Hf := fun z hz => by
        rw [mem_shift, mem_subgroupFinset]
        have hEq := (𝒜.mp hz).2
        exact (mk'_eq_zero_iff H _).mp (by rw [map_sub, hEq, sub_self])
      have hsub2 : Pq (φ u₂) ⊆ shift u₂ Hf := fun z hz => by
        rw [mem_shift, mem_subgroupFinset]
        have hEq := (𝒜.mp hz).2
        exact (mk'_eq_zero_iff H _).mp (by rw [map_sub, hEq, sub_self])
      have hpig := coset_pigeonhole H u₁ u₂ (Pq (φ u₁)) (Pq (φ u₂)) hsub1 hsub2 hgt
      intro z hz
      have hzs : z ∈ shift (u₁ + u₂) Hf := by
        rw [mem_shift, mem_subgroupFinset]
        have hEq := (𝒜.mp hz).2
        exact (mk'_eq_zero_iff H _).mp (by rw [map_sub, map_add, hEq, sub_self])
      rw [← hpig] at hzs
      rcases 𝒣.mp hzs with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
      exact 𝒣.mpr ⟨z₁, (𝒜.mp hz₁).1, z₂, (𝒜.mp hz₂).1, rfl⟩
    have hdiff_2P : ∀ q₁ ∈ Tbar, ∀ q₂ ∈ Tbar, q₁ ≠ q₂ → Cq (q₁ + q₂) ⊆ P + P := by
      intro q₁ hq₁ q₂ hq₂ hne
      apply hcoset_sum_2P
      have hsub2 : ({q₁, q₂} : Finset _) ⊆ Tbar := by
        intro q hq; simp only [𝒤, 𝒢] at hq
        rcases hq with rfl | rfl <;> assumption
      have hle : (h - (Pq q₁).card) + (h - (Pq q₂).card) ≤ ω := by
        rw [← hω_sum]
        calc (h - (Pq q₁).card) + (h - (Pq q₂).card) = ∑ q ∈ ({q₁, q₂} : Finset _), (h - (Pq q).card) := by
              rw [𝕐 hne]
          _ ≤ ∑ q ∈ Tbar, (h - (Pq q).card) := 𝓑 hsub2
      have := hPq_le_h q₁; have := hPq_le_h q₂
      omega
    have h0_Tbar : (0 : ZMod a ⧸ H) ∈ Tbar := 𝒡.mpr ⟨0, h0T, map_zero φ⟩
    have hIq_le_Rq_add1 : ∀ q : ZMod a ⧸ H, Cq q ⊆ P + P → (Iq q).card ≤ (Rq q).card + 1 := by
      intro q hsub
      rcases QuotientAddGroup.mk'_surjective H q with ⟨u, rfl⟩
      have hRq_eq : Rq (φ u) = A.filter (fun x : ℕ => x % d = u.val % d) := by
        ext x; simp only [Rq, 𝒜]
        rw [zmod_coset_mod_iff H u x]
        constructor
        · rintro ⟨hxR, hmod⟩; exact ⟨(𝒜.mp hxR).1, hmod⟩
        · rintro ⟨hxA, hmod⟩
          have hxCq : (x : ZMod a) ∈ Cq (φ u) :=
            𝒜.mpr ⟨𝒱 _, (zmod_coset_mod_iff H u x).mpr hmod⟩
          exact ⟨h2P_rep x hxA (hsub hxCq), hmod⟩
      have hIq_sub : Iq (φ u) ⊆ (𝒝 a b).filter (fun y : ℕ => y % d = u.val % d) := by
        intro y hy; rcases 𝒜.mp hy with ⟨hyI, hφy⟩
        exact 𝒜.mpr ⟨hI_sub hyI, (zmod_coset_mod_iff H u y).mp hφy⟩
      have hRlb : r / d ≤ (A.filter (fun x : ℕ => x % d = u.val % d)).card :=
        (card_Icc_mod_bounds L U d (u.val % d) hd_pos (𝓐 _ hd_pos) hLU).1
      have hIub : ((𝒝 a b).filter (fun y : ℕ => y % d = u.val % d)).card ≤ (b - a + 1 + d - 1) / d :=
        (card_Icc_mod_bounds a b d (u.val % d) hd_pos (𝓐 _ hd_pos) hab).2
      have hdiv_le : (b - a + 1 + d - 1) / d ≤ r / d + 1 := by
        have h1 : (b - a + 1 + d - 1) / d ≤ (r + d - 1) / d := 𝓰 (by omega)
        have h2 : (r + d - 1) / d < r / d + 2 := by
          apply 𝔣
          have hlt := 𝓱 r hd_pos
          have : d * (r / d + 2) = d * (r / d + 1) + d := by ring
          omega
        omega
      have hIcard := 𝒠 hIq_sub
      rw [hRq_eq]
      calc (Iq (φ u)).card ≤ ((𝒝 a b).filter (fun y : ℕ => y % d = u.val % d)).card := hIcard
        _ ≤ (b - a + 1 + d - 1) / d := hIub
        _ ≤ r / d + 1 := hdiv_le
        _ ≤ (A.filter (fun x : ℕ => x % d = u.val % d)).card + 1 := Nat.add_le_add_right hRlb 1
    have hI_sum : ∑ q ∈ Tbar, (Iq q).card = I.card := by
      have hpart : I = Tbar.biUnion Iq := by
        ext y; simp only [𝒵, Iq, 𝒜, Tbar, T, 𝒡]
        constructor
        · intro hy; exact ⟨φ (y : ZMod a), ⟨(y : ZMod a), ⟨y, hy, rfl⟩, rfl⟩, hy, rfl⟩
        · rintro ⟨_, _, hy, _⟩; exact hy
      rw [hpart, 𝒶]
      intro q₁ _ q₂ _ hne; change Disjoint _ _; rw [𝒥]
      intro y h1 h2; exact hne ((𝒜.mp h1).2.symm.trans (𝒜.mp h2).2)
    have hR_sum : ∑ q ∈ Sbar, (Rq q).card ≤ R.card := by
      have hdisj : (Sbar : Set (ZMod a ⧸ H)).PairwiseDisjoint Rq := by
        intro q₁ _ q₂ _ hne; change Disjoint _ _; rw [𝒥]
        intro x h1 h2; exact hne ((𝒜.mp h1).2.symm.trans (𝒜.mp h2).2)
      rw [← 𝒶 hdisj]
      exact 𝒠 fun x hx => by
        rcases 𝒵.mp hx with ⟨_, _, hx'⟩; exact (𝒜.mp hx').1
    rw [← 𝔘 hTbar_sub] at hR_sum
    have hocc_ne0 : ∀ q ∈ Tbar.erase 0, (Iq q).card ≤ (Rq q).card + 1 := by
      intro q hq
      have hqT : q ∈ Tbar := 𝔙 hq
      have hq0 : q ≠ 0 := (𝔄.mp hq).1
      have hsub := hdiff_2P 0 h0_Tbar q hqT hq0.symm
      rw [zero_add] at hsub
      exact hIq_le_Rq_add1 q hsub
    by_cases hH2P : Cq 0 ⊆ P + P
    · have hcoset0 : (Iq 0).card ≤ (Rq 0).card := by
        have hI0 : Iq 0 = I.filter (d ∣ ·) := by
          ext y; simp only [Iq, 𝒜]
          rw [mk'_eq_zero_iff H, hiffH]
        have hR0 : Rq 0 = A.filter (d ∣ ·) := by
          ext x; simp only [Rq, 𝒜]
          rw [mk'_eq_zero_iff H, hiffH]
          constructor
          · rintro ⟨hxR, hdx⟩; exact ⟨(𝒜.mp hxR).1, hdx⟩
          · rintro ⟨hxA, hdx⟩
            have hxCq : (x : ZMod a) ∈ Cq 0 :=
              𝒜.mpr ⟨𝒱 _, (mk'_eq_zero_iff H _).mpr ((hiffH x).mpr hdx)⟩
            exact ⟨h2P_rep x hxA (hH2P hxCq), hdx⟩
        rw [hI0, hR0]; exact hdiv d hd_pos
      have hunocc : γ - 1 ≤ ∑ q ∈ Sbar \ Tbar, (Rq q).card := by
        calc γ - 1 ≤ (Sbar \ Tbar).card := by rw [𝓅 hTbar_sub]; omega
          _ = ∑ _q ∈ Sbar \ Tbar, 1 := by simp
          _ ≤ ∑ q ∈ Sbar \ Tbar, (Rq q).card := 𝒯 fun q hq => by
              have hqS : q ∈ Sbar := (𝓄.mp                hq).1
              rcases 𝒡.mp hqS with ⟨z, hz2T, rfl⟩
              rcases 𝒪.mp (hR_fiber_2T z hz2T) with ⟨x, hx⟩
              rcases 𝒜.mp hx with ⟨hxR, hxz⟩
              exact 𝒪.mpr ⟨x, 𝒜.mpr ⟨hxR, hxz ▸ rfl⟩⟩
      have h2 : I.card ≤ ∑ q ∈ Tbar, (Rq q).card + (γ - 1) := by
        rw [← hI_sum, ← 𝓇 Tbar (fun q => (Iq q).card) h0_Tbar,
          ← 𝓇 Tbar (fun q => (Rq q).card) h0_Tbar]
        have hrest : ∑ q ∈ Tbar.erase 0, (Iq q).card ≤ ∑ q ∈ Tbar.erase 0, ((Rq q).card + 1) := 𝒯 hocc_ne0
        rw [𝓈, 𝒸, smul_eq_mul, mul_one, 𝓮 h0_Tbar] at hrest
        omega
      omega
    · have hp0_le : 2 * (Pq 0).card ≤ h := by
        by_contra hgt
        apply hH2P
        have := hcoset_sum_2P 0 0 (by omega)
        rwa [zero_add] at this
      have hp0_pos := hPq_pos 0 h0_Tbar
      have hh2 : 2 ≤ h := by omega
      have hSbar_ne0_2P : ∀ q ∈ Sbar, q ≠ 0 → Cq q ⊆ P + P := by
        intro q hqS hq0
        rcases 𝒡.mp hqS with ⟨z, hz2T, rfl⟩
        rw [iterSum_two'] at hz2T
        rcases 𝒣.mp hz2T with ⟨t₁, ht₁, t₂, ht₂, rfl⟩
        rw [map_add] at hq0 ⊢
        have hq₁ : φ t₁ ∈ Tbar := 𝒡.mpr ⟨t₁, ht₁, rfl⟩
        have hq₂ : φ t₂ ∈ Tbar := 𝒡.mpr ⟨t₂, ht₂, rfl⟩
        by_cases heq : φ t₁ = φ t₂
        · rw [heq] at hq0 ⊢
          have hne0 : φ t₂ ≠ 0 := fun h0 => hq0 (by rw [h0, add_zero])
          apply hcoset_sum_2P
          have hsub2 : ({(0 : ZMod a ⧸ H), φ t₂} : Finset _) ⊆ Tbar := by
            intro w hw; simp only [𝒤, 𝒢] at hw
            rcases hw with rfl | rfl <;> assumption
          have hle : (h - (Pq 0).card) + (h - (Pq (φ t₂)).card) ≤ ω := by
            rw [← hω_sum]
            calc (h - (Pq 0).card) + (h - (Pq (φ t₂)).card)
                = ∑ w ∈ ({(0 : ZMod a ⧸ H), φ t₂} : Finset _), (h - (Pq w).card) := by
                    rw [𝕐 hne0.symm]
              _ ≤ ∑ w ∈ Tbar, (h - (Pq w).card) := 𝓑 hsub2
          have := hPq_le_h (φ t₂)
          omega
        · exact hdiff_2P (φ t₁) hq₁ (φ t₂) hq₂ heq
      have hR0_ge : h ≤ (Rq 0).card := by
        have hdisj : (Cq 0 : Set (ZMod a)).PairwiseDisjoint (fun j => R.filter fun x : ℕ => (x : ZMod a) = j) := by
          intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [𝒥]
          intro x h1 h2; exact hne ((𝒜.mp h1).2.symm.trans (𝒜.mp h2).2)
        have hbiU_sub : (Cq 0).biUnion (fun j => R.filter fun x : ℕ => (x : ZMod a) = j) ⊆ Rq 0 := by
          intro x hx; rcases 𝒵.mp hx with ⟨j, hjC, hx'⟩
          rcases 𝒜.mp hx' with ⟨hxR, hxj⟩
          exact 𝒜.mpr ⟨hxR, hxj ▸ (𝒜.mp hjC).2⟩
        calc h = (Cq 0).card := (hCq_card 0).symm
          _ = ∑ _j ∈ Cq 0, 1 := by simp
          _ ≤ ∑ j ∈ Cq 0, (R.filter fun x : ℕ => (x : ZMod a) = j).card := 𝒯                 fun j hj => hR_fiber_2T j (hSbar_coset j ((𝒜.mp                 hj).2 ▸ hTbar_sub h0_Tbar))
          _ = ((Cq 0).biUnion (fun j => R.filter fun x : ℕ => (x : ZMod a) = j)).card := (𝒶                   hdisj).symm
          _ ≤ (Rq 0).card := 𝒠 hbiU_sub
      have hI0_le : (Iq 0).card ≤ h + h / 2 := by
        have hpart : Iq 0 = (Cq 0 ∩ T).biUnion (fun j => I.filter fun y : ℕ => (y : ZMod a) = j) := by
          ext y; simp only [Iq, 𝒵, 𝒜, 𝒩, Cq, 𝒱, true_and]
          constructor
          · rintro ⟨hyI, hφy⟩; exact ⟨(y : ZMod a), ⟨hφy, 𝒡.mpr ⟨y, hyI, rfl⟩⟩, hyI, rfl⟩
          · rintro ⟨j, ⟨hj, _⟩, hyI, hyj⟩; exact ⟨hyI, hyj ▸ hj⟩
        rw [hpart, 𝒶]
        · have hsum : ∑ j ∈ Cq 0 ∩ T, mj j = ∑ j ∈ Cq 0 ∩ T, (1 + if mj j = 2 then 1 else 0) := 𝓃 rfl fun j hj => by
              have := hmj_pos j (𝒩.mp hj).2
              have := hmj_le2 j (𝒩.mp hj).2
              split_ifs <;> omega
          rw [hsum, 𝓈, 𝒸, smul_eq_mul, mul_one, 𝕍, 𝕡]
          have h1 : (Cq 0 ∩ T).card ≤ h := hCq_card 0 ▸ 𝒠 𝓂
          have h2 : ((Cq 0 ∩ T).filter fun j => mj j = 2) = Pq 0 := by
            ext z; simp only [𝒜, 𝒩, Cq, 𝒱, true_and, Pq, P]
            tauto
          rw [h2]; omega
        · intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [𝒥]
          intro y h1 h2; exact hne ((𝒜.mp h1).2.symm.trans (𝒜.mp h2).2)
      have hunocc : (γ - 1) * h ≤ ∑ q ∈ Sbar \ Tbar, (Rq q).card := by
        calc (γ - 1) * h ≤ (Sbar \ Tbar).card * h := by
              rw [𝓅 hTbar_sub]; exact 𝒷 h (by omega)
          _ = ∑ _q ∈ Sbar \ Tbar, h := by rw [𝒸, smul_eq_mul]
          _ ≤ ∑ q ∈ Sbar \ Tbar, (Rq q).card := 𝒯 fun q hq => by
              have hqS : q ∈ Sbar := (𝓄.mp                hq).1
              have hq0 : q ≠ 0 := fun h0 => (𝓄.mp hq).2 (h0 ▸ h0_Tbar)
              have hsub2P := hSbar_ne0_2P q hqS hq0
              rcases QuotientAddGroup.mk'_surjective H q with ⟨u, rfl⟩
              have hRq_eq : Rq (φ u) = A.filter (fun x : ℕ => x % d = u.val % d) := by
                ext x; simp only [Rq, 𝒜]
                rw [zmod_coset_mod_iff H u x]
                constructor
                · rintro ⟨hxR, hmod⟩; exact ⟨(𝒜.mp hxR).1, hmod⟩
                · rintro ⟨hxA, hmod⟩
                  have hxCq : (x : ZMod a) ∈ Cq (φ u) :=
                    𝒜.mpr ⟨𝒱 _, (zmod_coset_mod_iff H u x).mpr hmod⟩
                  exact ⟨h2P_rep x hxA (hsub2P hxCq), hmod⟩
              rw [hRq_eq]
              have hlb := (card_Icc_mod_bounds L U d (u.val % d) hd_pos (𝓐 _ hd_pos) hLU).1
              have hhd : h ≤ r / d := by
                rw [𝒻 hd_pos, mul_comm, hdh]; exact hshort1
              exact hhd.trans hlb
      have h2 : I.card ≤ ∑ q ∈ Tbar, (Rq q).card + h / 2 + (γ - 1) := by
        rw [← hI_sum, ← 𝓇 Tbar (fun q => (Iq q).card) h0_Tbar,
          ← 𝓇 Tbar (fun q => (Rq q).card) h0_Tbar]
        have hrest : ∑ q ∈ Tbar.erase 0, (Iq q).card ≤ ∑ q ∈ Tbar.erase 0, ((Rq q).card + 1) := 𝒯 hocc_ne0
        rw [𝓈, 𝒸, smul_eq_mul, mul_one, 𝓮 h0_Tbar] at hrest
        omega
      have hkey : h / 2 + (γ - 1) ≤ (γ - 1) * h := by
        have h1 : (γ - 1) * h = (γ - 1) + (γ - 1) * (h - 1) := by
          zify [show 1 ≤ γ by omega, show 1 ≤ h by omega]; ring
        have h2' : h - 1 ≤ (γ - 1) * (h - 1) := Nat.le_mul_of_pos_left (h - 1) (by omega)
        omega
      omega

-- Proposition 3.5
lemma prop_least {I : Finset ℕ} {L U : ℕ} (hIne : I.Nonempty)
    (ha_pos : 0 < I.min' hIne) (hLU : L ≤ U)
    (hLb : I.max' hIne < L) (hU2b : 2 * I.max' hIne ≤ U)
    (hr_ba : I.max' hIne - I.min' hIne + 1 ≤ U - L + 1)
    (hdiv : DivCondI (𝒝 L U) I)
    (har : I.min' hIne ≤ U - L + 1) :
    I.card ≤ ((𝒝 L U).filter (inSemigroup I)).card := by
  by_cases h2a : 2 * I.min' hIne ≤ U - L + 1
  · exact lem_long hIne ha_pos hLU hLb hU2b hr_ba hdiv h2a
  · exact lem_short hIne ha_pos hLU hLb hU2b hr_ba hdiv har (by omega)

/-! ### Section 4: Counting modulo the largest generator -/

-- Lemma 4.1
lemma lem_cover {n k l t θ : ℕ} (hl1 : 1 ≤ l) (hlk : l < k) (hk2 : 2 * k ≤ n)
    (hr2 : 2 ≤ k - l)
    (hdiv : DivCondI (𝒝 (n - k + 1) (n - l)) (𝒝 (l + 1) k))
    (ht2 : 2 ≤ t) (htk : t * k = n - k + 1 + θ) (hθ : θ ≤ k - l - 1) :
    l + 1 ≤ t + θ / t + 1 - θ % t ∧
    t * (l - t) ≤ k - l - 1 ∧
    (t + 1) * l ≤ t * t + k - 1 := by
  set L := n - k + 1
  set U := n - l
  set r := k - l
  have htpos : 0 < t := by omega
  set i := θ / t + 1
  have hi_le : i ≤ r - 1 := by
    have h1 : θ / t ≤ (r - 1) / 2 := (𝓰 hθ).trans (𝔈 ht2 (by omega))
    omega
  have hki_mem : k - i ∈ 𝒝 (l + 1) k := 𝒞.mpr ⟨by omega, 𝔧 k i⟩
  have hki_pos : 0 < k - i := by omega
  have h1 : 1 ≤ ((𝒝          (l + 1) k).filter (k - i ∣ ·)).card :=
    𝒪.mpr ⟨k - i, 𝒜.mpr ⟨hki_mem, dvd_refl _⟩⟩
  have h2 : 1 ≤ ((𝒝 L U).filter (k - i ∣ ·)).card := h1.trans (hdiv (k - i) hki_pos)
  rcases 𝒪.mp h2 with ⟨M, hM⟩
  rcases 𝒜.mp hM with ⟨hMA, ⟨q, hq⟩⟩
  rcases 𝒞.mp hMA with ⟨hLM, hMU⟩
  have hti_gt : θ < t * i := 𝓱 θ htpos
  have htk_lt : t * (k - i) < L := by
    have : t * (k - i) + t * i = t * k := by rw [← mul_add, 𝓆 (by omega)]
    omega
  have hq_ge : t + 1 ≤ q := by
    by_contra hlt
    have hle : q ≤ t := by omega
    have : (k - i) * q ≤ (k - i) * t := 𝒳                   _ hle
    have : t * (k - i) = (k - i) * t := mul_comm _ _
    omega
  have hU_ge : (t + 1) * (k - i) ≤ U := by
    calc (t + 1) * (k - i) = (k - i) * (t + 1) := mul_comm _ _
      _ ≤ (k - i) * q := 𝒳 _ hq_ge
      _ = M := hq.symm
      _ ≤ U := hMU
  have hU_eq : U + θ = t * k + k - l - 1 := by omega
  have hθ_eq : θ = t * (θ / t) + θ % t := (𝔜               θ t).symm
  have h_exact : l + 1 ≤ t + θ / t + 1 - θ % t := by
    have hmul : (t + 1) * (k - i) + (t + 1) * i = (t + 1) * k := by
      rw [← mul_add, 𝓆 (by omega)]
    have h1 : (t + 1) * k = t * k + k := by ring
    have h2 : (t + 1) * i = t * (θ / t) + t + θ / t + 1 := by ring
    have h3 : θ % t < t := 𝓐          θ htpos
    have h4 : (t + 1) * i ≤ U + (t + 1) * i := Nat.le_add_left _ _
    have h5 : (t + 1) * k ≤ U + (t + 1) * i := by omega
    have h6 : l + 1 + θ ≤ (t + 1) * i := by omega
    omega
  have h_mid : t * (l - t) ≤ r - 1 := by
    have hsub_le : t + θ / t + 1 - θ % t ≤ t + θ / t + 1 := 𝔧 _ _
    have hl_le : l ≤ t + θ / t := by omega
    have hlt_sub : l - t ≤ θ / t := 𝕉                    (by rw [add_comm]; exact hl_le)
    have hdiv_le : t * (θ / t) ≤ θ := 𝕜              θ t
    have : t * (l - t) ≤ t * (θ / t) := 𝒳 t hlt_sub
    omega
  have h_last : (t + 1) * l ≤ t * t + k - 1 := by
    by_cases hlt_t : l ≤ t
    · have h1 : t * l ≤ t * t := 𝒳 t hlt_t
      have h2 : (t + 1) * l = t * l + l := by ring
      omega
    · have h1 : t * (l - t) + t * t = t * l := by rw [← mul_add, 𝓆                  (by omega)]
      have h2 : (t + 1) * l = t * l + l := by ring
      omega
  exact ⟨h_exact, h_mid, h_last⟩

-- Lemma 4.2
lemma lem_taurep {I : Finset ℕ} {L U : ℕ} (hIne : I.Nonempty)
    (ha_pos : 0 < I.min' hIne) (hLU : L ≤ U) (_hLb : I.max' hIne < L)
    (hr_lt_b : U - L + 1 < I.max' hIne) :
    let b := I.max' hIne
    let τ := U / b
    let Ibar : Finset (ZMod b) := I.image (fun y : ℕ => (y : ZMod b))
    let Abar : Finset (ZMod b) := (𝒝 L U).image (fun x : ℕ => (x : ZMod b))
    (∀ x ∈ 𝒝 L U, (x : ZMod b) ∈ iterSum Ibar τ → inSemigroup I x) ∧
    (Abar ∩ iterSum Ibar τ).card ≤ ((𝒝 L U).filter (inSemigroup I)).card ∧
    (iterSum Ibar τ).card ≤ ((𝒝 L U).filter (inSemigroup I)).card + (b - (U - L + 1)) := by
  intro b τ Ibar Abar
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos (𝒺 I b (𝒬 I hIne))
  have : NeZero b := ⟨hb_pos.ne'⟩
  have hbI : b ∈ I := 𝒬 I hIne
  have hrep_elem : ∀ z ∈ Ibar, ∃ s : ℕ, inSemigroup I s ∧ (s : ZMod b) = z ∧ s ≤ b - 1 := by
    intro z hz
    by_cases hz0 : z = 0
    · exact ⟨0, inSemigroup_zero I, by simp [hz0], 𝓢 _⟩
    · rcases 𝒡.mp hz with ⟨y, hyI, rfl⟩
      have hyb : y ≤ b := 𝒿              I y hyI
      have hyne : y ≠ b := fun h => hz0 (h ▸ 𝓗 b)
      exact ⟨y, inSemigroup_mem hyI, rfl, by omega⟩
  have hrep_iter : ∀ j : ℕ, ∀ z ∈ iterSum Ibar j,
      ∃ s : ℕ, inSemigroup I s ∧ (s : ZMod b) = z ∧ s ≤ j * (b - 1) := by
    intro j
    induction j with
    | zero =>
      intro z hz
      have hz0 : z = 0 := 𝒢.mp hz
      exact ⟨0, inSemigroup_zero I, by simp [hz0], by simp⟩
    | succ j ih =>
      intro z hz
      rcases 𝒣.mp hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
      rcases ih z₁ hz₁ with ⟨s₁, hs₁, h1z, h1b⟩
      rcases hrep_elem z₂ hz₂ with ⟨s₂, hs₂, h2z, h2b⟩
      refine ⟨s₁ + s₂, inSemigroup_add hs₁ hs₂, by rw [𝔀, h1z, h2z], ?_⟩
      have : (j + 1) * (b - 1) = j * (b - 1) + (b - 1) := by ring
      omega
  have hmain : ∀ x ∈ 𝒝          L U, (x : ZMod b) ∈ iterSum Ibar τ → inSemigroup I x := by
    intro x hxA hxτ
    rcases hrep_iter τ (x : ZMod b) hxτ with ⟨s, hsRep, hsMod, hsLe⟩
    have hsU : s ≤ U := by
      have h1 : τ * (b - 1) ≤ τ * b := 𝒳 τ (𝔧 b 1)
      have h2 : τ * b ≤ U := 𝔇 U b
      omega
    have hs_le_x : s ≤ x := by
      by_contra hgt
      have hdvd : b ∣ s - x := by
        have : ((s - x : ℕ) : ZMod b) = 0 := by rw [𝔊 (by omega), hsMod, sub_self]
        exact (𝓠 (s - x) b).mp this
      have hble : b ≤ s - x := 𝔁 (by omega) hdvd
      have hxL : L ≤ x := (𝒞.mp hxA).1
      omega
    exact rep_of_cong_le hbI hsRep hs_le_x hsMod.symm
  have hinj_A : 𝔍 (fun x : ℕ => (x : ZMod b)) (𝒝 L U) :=
    zmod_injOn_Icc (by omega)
  have hcard_Abar : Abar.card = U - L + 1 := by
    rw [𝓔 hinj_A, 𝔪]; omega
  have h1 : (Abar ∩ iterSum Ibar τ).card ≤ ((𝒝 L U).filter (inSemigroup I)).card := by
    have hsub : Abar ∩ iterSum Ibar τ ⊆ ((𝒝 L U).filter (inSemigroup I)).image (fun x : ℕ => (x : ZMod b)) := by
      intro z hz
      rcases 𝒩.mp hz with ⟨hzA, hzτ⟩
      rcases 𝒡.mp hzA with ⟨x, hxA, rfl⟩
      exact 𝒡.mpr ⟨x, 𝒜.mpr ⟨hxA, hmain x hxA hzτ⟩, rfl⟩
    calc (Abar ∩ iterSum Ibar τ).card
        ≤ (((𝒝 L U).filter (inSemigroup I)).image (fun x : ℕ => (x : ZMod b))).card := 𝒠 hsub
      _ ≤ ((𝒝 L U).filter (inSemigroup I)).card := 𝓬
  have h2 : (iterSum Ibar τ).card ≤ ((𝒝 L U).filter (inSemigroup I)).card + (b - (U - L + 1)) := by
    have hun : (Abar ∪ iterSum Ibar τ).card ≤ b := by
      calc (Abar ∪ iterSum Ibar τ).card ≤ (𝒹 : Finset (ZMod b)).card := 𝒠 (𝖈 _)
        _ = b := by rw [𝖜, 𝕪 b]
    have huc := 𝓭 Abar (iterSum Ibar τ)
    omega
  exact ⟨hmain, h1, h2⟩

-- Lemma 4.3 (cor_smallell) & Lemma 4.4 (lem_nontrivialstab)
lemma lem_ge_b_case {I : Finset ℕ} {L U : ℕ} (hIne : I.Nonempty)
    (ha_pos : 0 < I.min' hIne) (hLU : L ≤ U) (hLb : I.max' hIne < L)
    (hr_ge_b : I.max' hIne ≤ U - L + 1) :
    I.card ≤ ((𝒝 L U).filter (inSemigroup I)).card := by
  set b := I.max' hIne
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos (𝒺 I b (𝒬 I hIne))
  have : NeZero b := ⟨hb_pos.ne'⟩
  have hbI : b ∈ I := 𝒬 I hIne
  have hI_sub : (I : Set ℕ) ⊆ (𝒝 1 b : Finset ℕ) := fun y hy =>
    𝒞.mpr ⟨by have := 𝒺 I y hy; omega, 𝒿 I y hy⟩
  have hinj : 𝔍         (fun y : ℕ => (y : ZMod b)) I :=
    (zmod_injOn_Icc (b := b) (L := 1) (U := b) (by omega)).mono hI_sub
  have hex : ∀ y ∈ I, ∃ x ∈ (𝒝 L U).filter (inSemigroup I), (x : ZMod b) = (y : ZMod b) := by
    intro y hyI
    have hcard := (card_Icc_zmod_bounds (a := b) L U hLU (y : ZMod b)).1
    have hpos : 0 < ((𝒝 L U).filter fun x : ℕ => (x : ZMod b) = (y : ZMod b)).card := by
      have : 1 ≤ (U - L + 1) / b := (𝒻 hb_pos).mpr (by omega)
      omega
    rcases 𝒪.mp hpos with ⟨x, hx⟩
    rcases 𝒜.mp hx with ⟨hxA, hxy⟩
    have hxL : L ≤ x := (𝒞.mp hxA).1
    have hyb : y ≤ b := 𝒿 I y hyI
    exact ⟨x, 𝒜.mpr ⟨hxA, rep_of_cong_le hbI (inSemigroup_mem hyI) (by omega) hxy⟩, hxy⟩
  have hsub : I.image (fun y : ℕ => (y : ZMod b)) ⊆
      ((𝒝 L U).filter (inSemigroup I)).image (fun x : ℕ => (x : ZMod b)) := by
    intro z hz; rcases 𝒡.mp hz with ⟨y, hyI, rfl⟩
    rcases hex y hyI with ⟨x, hxR, hxy⟩
    exact 𝒡.mpr ⟨x, hxR, hxy⟩
  calc I.card = (I.image (fun y : ℕ => (y : ZMod b))).card := (𝓔 hinj).symm
    _ ≤ (((𝒝 L U).filter (inSemigroup I)).image (fun x : ℕ => (x : ZMod b))).card := 𝒠 hsub
    _ ≤ ((𝒝 L U).filter (inSemigroup I)).card := 𝓬

private lemma quad_y3 {γ y : ℕ} (hγ : 2 ≤ γ) (hy : 3 ≤ y) :
    γ * y ≤ (2 * γ - 1) * (y - 1) := by
  have h1 : (0 : ℤ) ≤ ((γ : ℤ) - 1) * ((y : ℤ) - 2) - 1 := by nlinarith
  zify [show 1 ≤ 2 * γ by omega, show 1 ≤ y by omega]
  nlinarith

lemma lem_nontrivialstab {I : Finset ℕ} {L U l : ℕ} (hIne : I.Nonempty)
    (hI_lo : ∀ y ∈ I, l + 1 ≤ y) (hLU : L ≤ U) (hLb : I.max' hIne < L)
    (hU2b : 2 * I.max' hIne ≤ U)
    (hr_lt_b : U - L + 1 < I.max' hIne)
    (he_le_l : I.max' hIne - (U - L + 1) ≤ l)
    (hl_half : 2 * l < I.max' hIne)
    (hdiv : DivCondI (𝒝 L U) I)
    (hstab_ne : stab (iterSum (I.image (fun y : ℕ => (y : ZMod (I.max' hIne)))) (U / I.max' hIne)) ≠ ⊥) :
    I.card ≤ ((𝒝 L U).filter (inSemigroup I)).card := by
  set b := I.max' hIne
  set A := 𝒝 L U
  set R := A.filter (inSemigroup I)
  set r := U - L + 1
  set τ := U / b
  have hb_pos : 0 < b := by have := hI_lo b (𝒬 I hIne); omega
  have ha_pos : 0 < I.min' hIne := by have := hI_lo (I.min' hIne) (𝒰 I hIne); omega
  have : NeZero b := ⟨hb_pos.ne'⟩
  have hτ2 : 2 ≤ τ := (𝒻 hb_pos).mpr (by omega)
  let Ibar : Finset (ZMod b) := I.image (fun y : ℕ => (y : ZMod b))
  have h0I : (0 : ZMod b) ∈ Ibar := 𝒡.mpr ⟨b, 𝒬 I hIne, 𝓗 b⟩
  have hinj_I : 𝔍 (fun y : ℕ => (y : ZMod b)) I :=
    (zmod_injOn_Icc (b := b) (L := 1) (U := b) (by omega)).mono fun y hy =>
      𝒞.mpr ⟨by have := hI_lo y hy; omega, 𝒿 I y hy⟩
  have hIbar_card : Ibar.card = I.card := 𝓔                          hinj_I
  set K := stab (iterSum Ibar τ)
  set Kf := subgroupFinset K
  set κ := Kf.card
  obtain ⟨hdvd, hκ_pos, hd_pos, hdk, hiffK⟩ := zmod_subgroup_div' K
  set d := b / κ
  let φ := QuotientAddGroup.mk' K
  let Iquot : Finset (ZMod b ⧸ K) := Ibar.image φ
  let Squot : Finset (ZMod b ⧸ K) := (iterSum Ibar τ).image φ
  set γ := Iquot.card
  have hkn := iter_kneser Ibar h0I τ hτ2
  have hIK_sub : Ibar + Kf ⊆ iterSum Ibar τ := hkn.1
  have hkn_card : (τ * γ - τ + 1) * κ ≤ (iterSum Ibar τ).card := hkn.2
  have hSquot_card_eq : (iterSum Ibar τ).card = Squot.card * κ := by
    have h1 := card_quotient_image_mul (iterSum Ibar τ) K
    rw [add_stab_eq] at h1; exact h1
  have hSquot_ge : τ * γ - τ + 1 ≤ Squot.card := by
    rw [hSquot_card_eq] at hkn_card
    exact 𝔓 hkn_card hκ_pos
  have hIquot_sub : Iquot ⊆ Squot := by
    intro q hq; rcases 𝒡.mp hq with ⟨t, ht, rfl⟩
    exact 𝒡.mpr ⟨t, hIK_sub (𝒣.mpr ⟨t, ht, 0, mem_subgroupFinset.mpr K.zero_mem, add_zero t⟩), rfl⟩
  have hSquot_coset : ∀ z : ZMod b, φ z ∈ Squot → z ∈ iterSum Ibar τ := by
    intro z hz; rcases 𝒡.mp hz with ⟨w, hw, hEq⟩
    have hzw : z - w ∈ K := (mk'_eq_zero_iff K (z - w)).mp (by rw [map_sub, hEq, sub_self])
    have hshift : shift (z - w) (iterSum Ibar τ) = iterSum Ibar τ := hzw
    rw [← hshift, mem_shift]; convert hw using 1; abel
  have htaurep := (lem_taurep hIne ha_pos hLU hLb hr_lt_b).1
  have h0_Iquot : (0 : ZMod b ⧸ K) ∈ Iquot := 𝒡.mpr ⟨0, h0I, map_zero φ⟩
  have hγpos : 1 ≤ γ := 𝒪.mpr ⟨0, h0_Iquot⟩
  by_cases hγ1 : γ = 1
  · have hIbar_sub_K : Ibar ⊆ Kf := by
      have hEq : Iquot = {0} := 𝓩.mpr ⟨h0_Iquot, fun q hq =>
        𝓨.mp (by omega) q hq 0 h0_Iquot⟩
      intro t ht
      have hqt : φ t = 0 := 𝒢.mp (hEq ▸ 𝒡.mpr ⟨t, ht, rfl⟩)
      exact mem_subgroupFinset.mpr ((mk'_eq_zero_iff K t).mp hqt)
    have hAd_sub : A.filter (d ∣ ·) ⊆ R := by
      intro x hx; rcases 𝒜.mp hx with ⟨hxA, hdx⟩
      have hxK : (x : ZMod b) ∈ iterSum Ibar τ :=
        hSquot_coset (x : ZMod b) (by rw [(mk'_eq_zero_iff K _).mpr ((hiffK x).mpr hdx)]; exact hIquot_sub h0_Iquot)
      exact 𝒜.mpr ⟨hxA, htaurep x hxA hxK⟩
    have hId_eq : I.filter (d ∣ ·) = I := by
      rw [𝓷]
      intro y hy; exact (hiffK y).mp (mem_subgroupFinset.mp (hIbar_sub_K (𝒡.mpr ⟨y, hy, rfl⟩)))
    calc I.card = (I.filter (d ∣ ·)).card := by rw [hId_eq]
      _ ≤ (A.filter (d ∣ ·)).card := hdiv d hd_pos
      _ ≤ R.card := 𝒠 hAd_sub
  · have hγ2 : 2 ≤ γ := by omega
    set y := κ - l / d
    have hld_lt : 2 * (l / d) < κ := by
      have h1 : d * (l / d) ≤ l := 𝕜 l d
      have h2 : d * (2 * (l / d)) < d * κ := by linarith
      exact lt_of_mul_lt_mul_left h2 (𝓢 d)
    have hκ2 : 2 ≤ κ := by
      by_contra hlt2
      have hκ1 : κ = 1 := by omega
      apply hstab_ne
      apply le_antisymm _ bot_le
      intro z hz
      exact 𝓨.mp (le_of_eq hκ1) z (mem_subgroupFinset.mpr hz) 0 (mem_subgroupFinset.mpr K.zero_mem)
    have hy_ge2 : 2 ≤ y := by omega
    let Rq (q : ZMod b ⧸ K) : Finset ℕ := R.filter fun x : ℕ => φ (x : ZMod b) = q
    let Iq (q : ZMod b ⧸ K) : Finset ℕ := I.filter fun x : ℕ => φ (x : ZMod b) = q
    have hIq_le_y : ∀ q : ZMod b ⧸ K, (Iq q).card ≤ y := by
      intro q
      rcases QuotientAddGroup.mk'_surjective K q with ⟨u, rfl⟩
      have hIq_sub : Iq (φ u) ⊆ (𝒝 (l + 1) b).filter (fun x : ℕ => x % d = u.val % d) := by
        intro x hx; rcases 𝒜.mp hx with ⟨hxI, hφx⟩
        exact 𝒜.mpr ⟨𝒞.mpr ⟨hI_lo x hxI, 𝒿 I x hxI⟩,
          (zmod_coset_mod_iff K u x).mp hφx⟩
      have htot : ((𝒝 1 b).filter (fun x : ℕ => x % d = u.val % d)).card = κ := by
        have hbd := card_Icc_mod_bounds 1 b d (u.val % d) hd_pos (𝓐 _ hd_pos) hb_pos
        dsimp only at hbd
        have h1 : (b - 1 + 1) / d = κ := by rw [𝓆 hb_pos, ← hdk, 𝔛 κ hd_pos]
        have h2 : (b - 1 + 1 + d - 1) / d = κ := by
          rw [𝓆 hb_pos, ← hdk]
          have : d * κ + d - 1 = d * κ + (d - 1) := by omega
          rw [this, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (by omega), add_zero]
        omega
      have hlo_ge : l / d ≤ ((𝒝 1 l).filter (fun x : ℕ => x % d = u.val % d)).card := by
        by_cases hl0 : l = 0
        · subst hl0; simp
        · have hbd := (card_Icc_mod_bounds 1 l d (u.val % d) hd_pos (𝓐 _ hd_pos) (by omega)).1
          rwa [𝓆 (show 1 ≤ l by omega)] at hbd
      have hdisj : Disjoint ((𝒝 1 l).filter (fun x : ℕ => x % d = u.val % d))
          ((𝒝 (l + 1) b).filter (fun x : ℕ => x % d = u.val % d)) := by
        rw [𝒥]; intro x h1 h2
        have := (𝒞.mp (𝒜.mp h1).1).2
        have := (𝒞.mp (𝒜.mp h2).1).1; omega
      have hun_sub : (𝒝 1 l).filter (fun x : ℕ => x % d = u.val % d) ∪
          (𝒝 (l + 1) b).filter (fun x : ℕ => x % d = u.val % d) ⊆
          (𝒝 1 b).filter (fun x : ℕ => x % d = u.val % d) := by
        intro x hx; rcases 𝒼.mp hx with h1 | h2
        · rcases 𝒜.mp h1 with ⟨hxI, hm⟩
          exact 𝒜.mpr ⟨𝒞.mpr ⟨(𝒞.mp hxI).1, by have := (𝒞.mp hxI).2; omega⟩, hm⟩
        · rcases 𝒜.mp h2 with ⟨hxI, hm⟩
          exact 𝒜.mpr ⟨𝒞.mpr ⟨by have := (𝒞.mp hxI).1; omega, (𝒞.mp hxI).2⟩, hm⟩
      have hun_card := 𝒠 hun_sub
      rw [𝒲 hdisj, htot] at hun_card
      have hIcard := 𝒠 hIq_sub
      change (Iq (φ u)).card ≤ y
      omega
    have hRq_ge : ∀ q ∈ Squot, (if d ∣ l then y else y - 1) ≤ (Rq q).card := by
      intro q hqS
      rcases QuotientAddGroup.mk'_surjective K q with ⟨u, rfl⟩
      have hRq_eq : Rq (φ u) = A.filter (fun x : ℕ => x % d = u.val % d) := by
        ext x; simp only [Rq, 𝒜]
        rw [zmod_coset_mod_iff K u x]
        constructor
        · rintro ⟨hxR, hm⟩; exact ⟨(𝒜.mp hxR).1, hm⟩
        · rintro ⟨hxA, hm⟩
          have hφx : φ (x : ZMod b) = φ u := (zmod_coset_mod_iff K u x).mpr hm
          exact ⟨𝒜.mpr ⟨hxA, htaurep x hxA (hSquot_coset _ (hφx ▸ hqS))⟩, hm⟩
      rw [hRq_eq]
      have hlb : r / d ≤ (A.filter (fun x : ℕ => x % d = u.val % d)).card :=
        (card_Icc_mod_bounds L U d (u.val % d) hd_pos (𝓐 _ hd_pos) hLU).1
      have hr_ge : b - l ≤ r := by omega
      have hdiv_ge : (b - l) / d ≤ r / d := 𝓰                    hr_ge
      split_ifs with hdl
      · rcases hdl with ⟨q', hq'⟩
        have h1 : (b - l) / d = κ - q' := by
          have : b - l = d * (κ - q') := by rw [𝔚, hdk, ← hq']
          rw [this, 𝔛 _ hd_pos]
        have h2 : l / d = q' := by rw [hq', 𝔛                       _ hd_pos]
        omega
      · have h1 : d * (y - 1) ≤ b - l := by
          have hlt : l < d * (l / d + 1) := 𝓱 l hd_pos
          have hy_add : y - 1 + (l / d + 1) = κ := by omega
          have hmul : d * (y - 1) + d * (l / d + 1) = b := by
            rw [← mul_add, hy_add, hdk]
          omega
        have h2 : y - 1 ≤ (b - l) / d := (𝒻 hd_pos).mpr (by rwa [mul_comm])
        omega
    have hI_sum : ∑ q ∈ Iquot, (Iq q).card = I.card := by
      have hpart : I = Iquot.biUnion Iq := by
        ext x; simp only [𝒵, Iq, 𝒜, Iquot, Ibar, 𝒡]
        constructor
        · intro hx; exact ⟨φ (x : ZMod b), ⟨(x : ZMod b), ⟨x, hx, rfl⟩, rfl⟩, hx, rfl⟩
        · rintro ⟨_, _, hx, _⟩; exact hx
      rw [hpart, 𝒶]
      intro q₁ _ q₂ _ hne; change Disjoint _ _; rw [𝒥]
      intro x h1 h2; exact hne ((𝒜.mp h1).2.symm.trans (𝒜.mp h2).2)
    have hI_le_gy : I.card ≤ γ * y := by
      rw [← hI_sum]
      calc ∑ q ∈ Iquot, (Iq q).card ≤ ∑ _q ∈ Iquot, y := 𝒯 fun q _ => hIq_le_y q
        _ = γ * y := by rw [𝒸, smul_eq_mul]
    have hR_sum : ∑ q ∈ Squot, (Rq q).card ≤ R.card := by
      have hdisj : (Squot : Set (ZMod b ⧸ K)).PairwiseDisjoint Rq := by
        intro q₁ _ q₂ _ hne; change Disjoint _ _; rw [𝒥]
        intro x h1 h2; exact hne ((𝒜.mp h1).2.symm.trans (𝒜.mp h2).2)
      rw [← 𝒶 hdisj]
      exact 𝒠 fun x hx => by
        rcases 𝒵.mp hx with ⟨_, _, hx'⟩; exact (𝒜.mp hx').1
    by_cases hdl : d ∣ l
    · have h1 : γ * y ≤ ∑ q ∈ Iquot, (Rq q).card := by
        calc γ * y = ∑ _q ∈ Iquot, y := by rw [𝒸, smul_eq_mul]
          _ ≤ ∑ q ∈ Iquot, (Rq q).card := 𝒯 fun q hq => by
              have := hRq_ge q (hIquot_sub hq); rwa [if_pos hdl] at this
      have h2 : ∑ q ∈ Iquot, (Rq q).card ≤ ∑ q ∈ Squot, (Rq q).card := 𝓑 hIquot_sub
      omega
    · have hS_ge2 : 2 * γ - 1 ≤ Squot.card := by
        have h1 : (2 - 1) * (γ - 1) ≤ (τ - 1) * (γ - 1) := 𝒷 (γ - 1) (by omega)
        have h2 : τ * γ - τ + 1 = γ + (τ - 1) * (γ - 1) := by
          zify [show 1 ≤ τ by omega, show 1 ≤ γ by omega, show τ ≤ τ * γ by nlinarith]; ring
        omega
      by_cases hy3 : 3 ≤ y
      · have h1 : (2 * γ - 1) * (y - 1) ≤ ∑ q ∈ Squot, (Rq q).card := by
          calc (2 * γ - 1) * (y - 1) ≤ Squot.card * (y - 1) := 𝒷 _ hS_ge2
            _ = ∑ _q ∈ Squot, (y - 1) := by rw [𝒸, smul_eq_mul]
            _ ≤ ∑ q ∈ Squot, (Rq q).card := 𝒯 fun q hq => by
                have := hRq_ge q hq; rwa [if_neg hdl] at this
        have h2 : γ * y ≤ (2 * γ - 1) * (y - 1) := quad_y3 hγ2 hy3
        omega
      · have hy2 : y = 2 := by omega
        by_cases hIlt : I.card ≤ 2 * γ - 1
        · have h1 : 2 * γ - 1 ≤ ∑ q ∈ Squot, (Rq q).card := by
            calc 2 * γ - 1 ≤ Squot.card := hS_ge2
              _ = ∑ _q ∈ Squot, 1 := by simp
              _ ≤ ∑ q ∈ Squot, (Rq q).card := 𝒯 fun q hq => by
                  have := hRq_ge q hq; rw [if_neg hdl, hy2] at this; exact this
          omega
        · have hIeq : I.card = 2 * γ := by rw [hy2] at hI_le_gy; omega
          have hI0_eq2 : (Iq 0).card = 2 := by
            by_contra hne
            have hle1 : (Iq 0).card ≤ 1 := by have := hIq_le_y 0; omega
            have hsum_lt : ∑ q ∈ Iquot, (Iq q).card ≤ 1 + (γ - 1) * 2 := by
              rw [← 𝓇 Iquot (fun q => (Iq q).card) h0_Iquot]
              have hrest : ∑ q ∈ Iquot.erase 0, (Iq q).card ≤ (γ - 1) * 2 := by
                calc ∑ q ∈ Iquot.erase 0, (Iq q).card ≤ ∑ _q ∈ Iquot.erase 0, 2 := 𝒯 fun q _ => hy2 ▸ hIq_le_y q
                  _ = (γ - 1) * 2 := by
                      rw [𝒸, smul_eq_mul, 𝓮 h0_Iquot]
              omega
            omega
          have hR0_ge2 : 2 ≤ (Rq 0).card := by
            have hI0 : Iq 0 = I.filter (d ∣ ·) := by
              ext x; simp only [Iq, 𝒜]
              rw [mk'_eq_zero_iff K, hiffK]
            have hR0 : Rq 0 = A.filter (d ∣ ·) := by
              ext x; simp only [Rq, 𝒜]
              rw [mk'_eq_zero_iff K, hiffK]
              constructor
              · rintro ⟨hxR, hdx⟩; exact ⟨(𝒜.mp hxR).1, hdx⟩
              · rintro ⟨hxA, hdx⟩
                exact ⟨𝒜.mpr ⟨hxA, htaurep x hxA (hSquot_coset _ (by
                  rw [(mk'_eq_zero_iff K _).mpr ((hiffK x).mpr hdx)]; exact hIquot_sub h0_Iquot))⟩, hdx⟩
            rw [← hI0_eq2, hI0, hR0]; exact hdiv d hd_pos
          have h0_Squot : (0 : ZMod b ⧸ K) ∈ Squot := hIquot_sub h0_Iquot
          rw [← 𝓇 Squot (fun q => (Rq q).card) h0_Squot] at hR_sum
          have hrest : 2 * γ - 2 ≤ ∑ q ∈ Squot.erase 0, (Rq q).card := by
            calc 2 * γ - 2 ≤ (Squot.erase 0).card := by rw [𝓮 h0_Squot]; omega
              _ = ∑ _q ∈ Squot.erase 0, 1 := by simp
              _ ≤ ∑ q ∈ Squot.erase 0, (Rq q).card := 𝒯 fun q hq => by
                  have := hRq_ge q (𝔙 hq); rw [if_neg hdl, hy2] at this; exact this
          omega

lemma cor_smallell {n k l t : ℕ} (hl1 : 1 ≤ l) (hlk : l < k) (hk2 : 2 * k ≤ n)
    (hdiv : DivCondI (𝒝 (n - k + 1) (n - l)) (𝒝 (l + 1) k))
    (ht2 : 2 ≤ t) (htk_le : t * k ≤ n - l) (hl_small : l ≤ 2 * (t - 1)) :
    ∀ I : Finset ℕ, I.Nonempty → I ⊆ 𝒝 (l + 1) k →
      I.card ≤ ((𝒝 (n - k + 1) (n - l)).filter (inSemigroup I)).card := by
  intro I hIne hIB
  set L := n - k + 1
  set U := n - l
  set r := k - l
  have hLU : L ≤ U := by omega
  have hU_L : U - L + 1 = r := by omega
  have hdivI : DivCondI (𝒝          L U) I := fun d hd =>
    (𝒠 (𝓒 _ hIB)).trans (hdiv d hd)
  have hIpos : ∀ x ∈ I, 0 < x := fun x hx => by have := (𝒞.mp (hIB hx)).1; omega
  by_cases hm3 : I.card ≤ 3
  · exact lem_three (by omega) hIpos hm3 hdivI
  have hm4 : 4 ≤ I.card := by omega
  set a := I.min' hIne
  set b := I.max' hIne
  have ha_pos : 0 < a := hIpos a (𝒰 I hIne)
  have hb_le_k : b ≤ k := (𝒞.mp (hIB (𝒬 I hIne))).2
  have hLb : b < L := by omega
  by_cases hrb : b ≤ U - L + 1
  · exact lem_ge_b_case hIne ha_pos hLU hLb hrb
  have hr_lt_b : U - L + 1 < b := by omega
  have hb_pos : 0 < b := hIpos b (𝒬               I hIne)
  have : NeZero b := ⟨hb_pos.ne'⟩
  set τ := U / b
  have hτ_ge_t : t ≤ τ := (𝒻 hb_pos).mpr (by
    calc t * b ≤ t * k := 𝒳 t hb_le_k
      _ ≤ U := htk_le)
  have hτ2 : 2 ≤ τ := by omega
  let Ibar : Finset (ZMod b) := I.image (fun y : ℕ => (y : ZMod b))
  have h0I : (0 : ZMod b) ∈ Ibar := 𝒡.mpr                ⟨b, 𝒬               I hIne, 𝓗                 b⟩
  have hinj_I : 𝔍 (fun y : ℕ => (y : ZMod b)) I :=
    (zmod_injOn_Icc (b := b) (L := 1) (U := b) (by omega)).mono fun y hy =>
      𝒞.mpr ⟨hIpos y hy, 𝒿 I y hy⟩
  have hIbar_card : Ibar.card = I.card := 𝓔 hinj_I
  set K := stab (iterSum Ibar τ)
  set Kf := subgroupFinset K
  set κ := Kf.card
  obtain ⟨hdvd, hκ_pos, hd_pos, hdk, hiffK⟩ := zmod_subgroup_div' K
  set d := b / κ
  let φ := QuotientAddGroup.mk' K
  let Iquot : Finset (ZMod b ⧸ K) := Ibar.image φ
  set γ := Iquot.card
  have hkn := iter_kneser Ibar h0I τ hτ2
  have h0_Iquot : (0 : ZMod b ⧸ K) ∈ Iquot := 𝒡.mpr ⟨0, h0I, map_zero φ⟩
  have hγpos : 1 ≤ γ := 𝒪.mpr ⟨0, h0_Iquot⟩
  have htaurep := lem_taurep hIne ha_pos hLU hLb hr_lt_b
  by_cases hγ1 : γ = 1
  · have hIbar_sub_K : Ibar ⊆ Kf := by
      have hEq : Iquot = {0} := 𝓩.mpr ⟨h0_Iquot, fun q hq =>
        𝓨.mp (by omega) q hq 0 h0_Iquot⟩
      intro z hz
      have hqz : φ z = 0 := 𝒢.mp (hEq ▸ 𝒡.mpr ⟨z, hz, rfl⟩)
      exact mem_subgroupFinset.mpr ((mk'_eq_zero_iff K z).mp hqz)
    have hAd_sub : (𝒝 L U).filter (d ∣ ·) ⊆ (𝒝 L U).filter (inSemigroup I) := by
      intro x hx; rcases 𝒜.mp hx with ⟨hxA, hdx⟩
      have hxK : (x : ZMod b) ∈ iterSum Ibar τ :=
        hkn.1 (𝒣.mpr ⟨0, h0I, (x : ZMod b), mem_subgroupFinset.mpr ((hiffK x).mpr hdx), zero_add _⟩)
      exact 𝒜.mpr ⟨hxA, htaurep.1 x hxA hxK⟩
    have hId_eq : I.filter (d ∣ ·) = I := by
      rw [𝓷]
      intro y hy; exact (hiffK y).mp (mem_subgroupFinset.mp (hIbar_sub_K (𝒡.mpr ⟨y, hy, rfl⟩)))
    calc I.card = (I.filter (d ∣ ·)).card := by rw [hId_eq]
      _ ≤ ((𝒝 L U).filter (d ∣ ·)).card := hdivI d hd_pos
      _ ≤ ((𝒝 L U).filter (inSemigroup I)).card := 𝒠 hAd_sub
  · have hγ2 : 2 ≤ γ := by omega
    have hI_le_gk : I.card ≤ γ * κ := by
      rw [← hIbar_card]
      have hsub : Ibar ⊆ Ibar + Kf := fun z hz =>
        𝒣.mpr ⟨z, hz, 0, mem_subgroupFinset.mpr K.zero_mem, add_zero z⟩
      rw [← card_quotient_image_mul Ibar K]
      exact 𝒠 hsub
    have hgk_ge : 2 * ((γ - 1) * κ) ≥ I.card := by
      have h1 : γ * κ ≤ 2 * ((γ - 1) * κ) := by
        have : γ ≤ 2 * (γ - 1) := by omega
        calc γ * κ ≤ (2 * (γ - 1)) * κ := 𝒷 κ this
          _ = 2 * ((γ - 1) * κ) := by ring
      omega
    have hgm1k_ge2 : 2 ≤ (γ - 1) * κ := by omega
    have hkn_lb : I.card + 2 * (τ - 1) ≤ (iterSum Ibar τ).card := by
      have h1 : (τ * γ - τ + 1) * κ ≤ (iterSum Ibar τ).card := hkn.2
      have h2 : (τ * γ - τ + 1) * κ = γ * κ + (τ - 1) * ((γ - 1) * κ) := by
        zify [show 1 ≤ τ by omega, show 1 ≤ γ by omega, show τ ≤ τ * γ by nlinarith]; ring
      have h3 : (τ - 1) * 2 ≤ (τ - 1) * ((γ - 1) * κ) := 𝒳                   _ hgm1k_ge2
      omega
    have h4 : (iterSum Ibar τ).card ≤ ((𝒝 L U).filter (inSemigroup I)).card + (b - (U - L + 1)) := htaurep.2.2
    have he_le : b - (U - L + 1) ≤ 2 * (τ - 1) := by omega
    omega

end M3B2

namespace M3C


open M2 M3A M3B M3B2
open scoped Classical Pointwise

/-! ### Section 5: The range l ≤ k / 3 (Proposition 5.1) -/

private lemma card_add_ge_nat {X Y : Finset ℕ} (hX : X.Nonempty) (hY : Y.Nonempty) :
    X.card + Y.card - 1 ≤ (X + Y).card := by
  set y0 := Y.min' hY
  set x1 := X.max' hX
  have hy0 : y0 ∈ Y := 𝒰 Y hY
  have hx1 : x1 ∈ X := 𝒬 X hX
  let S1 := X.image (· + y0)
  let S2 := Y.image (x1 + ·)
  have hS1_sub : S1 ⊆ X + Y := fun z hz => by
    rcases 𝒡.mp hz with ⟨x, hx, rfl⟩
    exact 𝒣.mpr ⟨x, hx, y0, hy0, rfl⟩
  have hS2_sub : S2 ⊆ X + Y := fun z hz => by
    rcases 𝒡.mp hz with ⟨y, hy, rfl⟩
    exact 𝒣.mpr ⟨x1, hx1, y, hy, rfl⟩
  have hS1_card : S1.card = X.card := 𝒴 X (fun _ _ h => by omega)
  have hS2_card : S2.card = Y.card := 𝒴 Y (fun _ _ h => by omega)
  have hinter : S1 ∩ S2 ⊆ {x1 + y0} := by
    intro z hz
    rcases 𝒩.mp hz with ⟨h1, h2⟩
    rcases 𝒡.mp h1 with ⟨x, hx, rfl⟩
    rcases 𝒡.mp h2 with ⟨y, hy, hEq⟩
    have hxle : x ≤ x1 := 𝒿 X x hx
    have hyle : y0 ≤ y := 𝒺 Y y hy
    rw [𝒢]; omega
  have huc := 𝓭 S1 S2
  have hun := 𝒠 (𝓁 hS1_sub hS2_sub)
  have hi := 𝒠 hinter
  rw [𝓉] at hi
  omega

private def iterSumNat (X : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | n + 1 => iterSumNat X n + X

private lemma card_iterSum_nat_ge {X : Finset ℕ} (hX : X.Nonempty) :
    ∀ j : ℕ, 1 ≤ j → j * (X.card - 1) + 1 ≤ (iterSumNat X j).card := by
  intro j hj
  induction j with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have h1 : iterSumNat X 1 = X := by ext z; simp [iterSumNat, 𝒣]
      have hpos : 1 ≤ X.card := 𝒪.mpr               hX
      rw [h1]; omega
    | succ k =>
      have hprev := ih (by omega)
      have hne : (iterSumNat X (k + 1)).Nonempty := 𝒪.mp (by omega)
      have hstep := card_add_ge_nat hne hX
      change (iterSumNat X (k + 1)).card + X.card - 1 ≤ (iterSumNat X (k + 1 + 1)).card at hstep
      have hpos : 1 ≤ X.card := 𝒪.mpr hX
      have hmul : (k + 1 + 1) * (X.card - 1) = (k + 1) * (X.card - 1) + (X.card - 1) := by ring
      omega

private lemma iterSum_nat_mem_props {X : Finset ℕ} {lo hi : ℕ}
    (hX : ∀ x ∈ X, lo ≤ x ∧ x ≤ hi) :
    ∀ j : ℕ, ∀ s ∈ iterSumNat X j, j * lo ≤ s ∧ s ≤ j * hi ∧ inSemigroup X s := by
  intro j
  induction j with
  | zero =>
    intro s hs
    have hs0 : s = 0 := 𝒢.mp hs
    subst hs0; exact ⟨by simp, by simp, inSemigroup_zero X⟩
  | succ j ih =>
    intro s hs
    rcases 𝒣.mp hs with ⟨s₁, hs₁, x, hx, rfl⟩
    obtain ⟨hlo1, hhi1, hrep1⟩ := ih s₁ hs₁
    obtain ⟨hlo2, hhi2⟩ := hX x hx
    refine ⟨?_, ?_, inSemigroup_add hrep1 (inSemigroup_mem hx)⟩
    · have : (j + 1) * lo = j * lo + lo := by ring
      omega
    · have : (j + 1) * hi = j * hi + hi := by ring
      omega

private lemma exists_unique_mult_k {n k l : ℕ} (hl1 : 1 ≤ l) (hlk : l < k) (hk2 : 2 * k ≤ n)
    (hdiv : DivCondI (𝒝 (n - k + 1) (n - l)) (𝒝 (l + 1) k)) :
    ∃ t : ℕ, 2 ≤ t ∧ n - k + 1 ≤ t * k ∧ t * k ≤ n - l := by
  have hk_mem : k ∈ 𝒝 (l + 1) k := 𝒞.mpr ⟨by omega, le_rfl⟩
  have h1 : 1 ≤ ((𝒝          (l + 1) k).filter (k ∣ ·)).card :=
    𝒪.mpr ⟨k, 𝒜.mpr ⟨hk_mem, dvd_refl k⟩⟩
  have h2 : 1 ≤ ((𝒝 (n - k + 1) (n - l)).filter (k ∣ ·)).card :=
    h1.trans (hdiv k (by omega))
  rcases 𝒪.mp h2 with ⟨M, hM⟩
  rcases 𝒜.mp hM with ⟨hMA, ⟨t, hEq⟩⟩
  rcases 𝒞.mp hMA with ⟨hLM, hMU⟩
  have ht2 : 2 ≤ t := by
    by_contra hlt
    have hle : t ≤ 1 := by omega
    have : k * t ≤ k * 1 := 𝒳                   k hle
    omega
  exact ⟨t, ht2, by linarith, by linarith⟩

private lemma lower_bound_t3_algebra {t k l : ℕ} (ht3 : 3 ≤ t) (hlk : l ≤ k)
    (hcov : (t + 1) * l ≤ t * t + k - 1) (hk_big : 2 * t * t + t - 1 ≤ k)
    (hbad : (t + 3) * (k - l + 1) ≤ t * k + (k - l) - 1) : False := by
  have h2t : 2 ≤ 2 * t * t + t := by nlinarith
  have hk1 : 1 ≤ k := by omega
  have h4 : 2 * k + t + 4 ≤ (t + 2) * l := by
    zify [hlk, show 1 ≤ t * k + (k - l) by nlinarith] at hbad ⊢
    nlinarith
  have h5 : (t + 1) * (2 * k + t + 4) ≤ (t + 2) * ((t + 1) * l) := by
    have : (t + 2) * ((t + 1) * l) = (t + 1) * ((t + 2) * l) := by ring
    rw [this]; exact 𝒳 (t + 1) h4
  have h6 : (t + 2) * ((t + 1) * l) ≤ (t + 2) * (t * t + k - 1) := 𝒳                   (t + 2) hcov
  zify [show 1 ≤ t * t + k by nlinarith, show 1 ≤ 2 * t * t + t by nlinarith] at h5 h6 hk_big
  nlinarith

private lemma card_div345 {m : ℕ} (hm : 4 ≤ m)
    (h : m ≤ 3 + (m - 2) / 3 + (m - 2) / 4 + (m - 2) / 5) : False := by
  omega

lemma prop_lower {n k l : ℕ} (hl1 : 1 ≤ l) (hlk : l < k) (hk2 : 2 * k ≤ n)
    (hdiv : DivCondI (𝒝 (n - k + 1) (n - l)) (𝒝 (l + 1) k))
    (hlower : 3 * l ≤ k) :
    ∀ I : Finset ℕ, I.Nonempty → I ⊆ 𝒝 (l + 1) k →
      I.card ≤ ((𝒝 (n - k + 1) (n - l)).filter (inSemigroup I)).card := by
  intro I hIne hIB
  set L := n - k + 1
  set U := n - l
  set r := k - l
  set A := 𝒝 L U
  set R := A.filter (inSemigroup I)
  have hU_L : U - L + 1 = r := by omega
  have hdivI : DivCondI A I := fun d hd =>
    (𝒠 (𝓒 _ hIB)).trans (hdiv d hd)
  have hIpos : ∀ x ∈ I, 0 < x := fun x hx => by have := (𝒞.mp (hIB hx)).1; omega
  have hI_lo : ∀ x ∈ I, l + 1 ≤ x := fun x hx => (𝒞.mp (hIB hx)).1
  have hI_hi : ∀ x ∈ I, x ≤ k := fun x hx => (𝒞.mp (hIB hx)).2
  by_cases hm3 : I.card ≤ 3
  · exact lem_three (by omega) hIpos hm3 hdivI
  have hm4 : 4 ≤ I.card := by omega
  set a := I.min' hIne
  set b := I.max' hIne
  have ha_pos : 0 < a := hIpos a (𝒰 I hIne)
  have hb_le_k : b ≤ k := hI_hi b (𝒬 I hIne)
  obtain ⟨t, ht2, hL_tk, htk_U⟩ := exists_unique_mult_k hl1 hlk hk2 hdiv
  have hU2k : 2 * k ≤ U := (𝒷 k ht2).trans htk_U
  have hLb : b < L := by omega
  have hU2b : 2 * b ≤ U := by omega
  have hr_ba : b - a + 1 ≤ U - L + 1 := by
    have := hI_lo a (𝒰 I hIne); omega
  by_cases har : a ≤ U - L + 1
  · exact prop_least hIne ha_pos (by omega) hLb hU2b hr_ba hdivI har
  have ha_gt_r : r < a := by omega
  by_contra hlt
  have hRlt : R.card < I.card := by omega
  -- Every x ∈ I has a multiple j_x * x ∈ A
  have hex_mult : ∀ x ∈ I, ∃ j : ℕ, j * x ∈ A := by
    intro x hx
    have h1 : 1 ≤ (I.filter (x ∣ ·)).card := 𝒪.mpr ⟨x, 𝒜.mpr ⟨hx, dvd_refl x⟩⟩
    have h2 : 1 ≤ (A.filter (x ∣ ·)).card := h1.trans (hdivI x (hIpos x hx))
    rcases 𝒪.mp h2 with ⟨M, hM⟩
    rcases 𝒜.mp hM with ⟨hMA, ⟨j, rfl⟩⟩
    exact ⟨j, by rwa [mul_comm]⟩
  choose jx hjx_A using hex_mult
  by_cases ht_eq2 : t = 2
  · subst ht_eq2
    have hjx_in : ∀ x (hx : x ∈ I), jx x hx = 2 ∨ jx x hx = 3 := by
      intro x hx
      have hA := 𝒞.mp (hjx_A x hx)
      have hx_ge : r + 1 ≤ x := by have := 𝒺 I x hx; omega
      have hx_le : x ≤ k := hI_hi x hx
      have hj_ge2 : 2 ≤ jx x hx := by
        by_contra hlt2
        have : jx x hx ≤ 1 := by omega
        have : jx x hx * x ≤ 1 * x := 𝒷                    x this
        omega
      have hj_le3 : jx x hx ≤ 3 := by
        by_contra hgt3
        have : 4 ≤ jx x hx := by omega
        have : 4 * (r + 1) ≤ jx x hx * x := 𝔂              this hx_ge
        omega
      omega
    have hinj : ∀ x (hx : x ∈ I) y (hy : y ∈ I), jx x hx * x = jx y hy * y → x = y := by
      intro x hx y hy hEq
      have hx_ge : r + 1 ≤ x := by have := 𝒺 I x hx; omega
      have hy_ge : r + 1 ≤ y := by have := 𝒺              I y hy; omega
      have hx_le : x ≤ k := hI_hi x hx
      have hy_le : y ≤ k := hI_hi y hy
      rcases hjx_in x hx with h1 | h1 <;> rcases hjx_in y hy with h2 | h2
      · rw [h1, h2] at hEq; omega
      · rw [h1, h2] at hEq; omega
      · rw [h1, h2] at hEq; omega
      · rw [h1, h2] at hEq; omega
    have hcard_le : I.card ≤ R.card := by
      rw [← Ă (s := I)]
      have hsub : I.attach.image (fun x => jx x.1 x.2 * x.1) ⊆ R := by
        intro z hz; rcases 𝒡.mp hz with ⟨⟨x, hx⟩, _, rfl⟩
        exact 𝒜.mpr ⟨hjx_A x hx, inSemigroup_mul hx (jx x hx)⟩
      calc I.attach.card = (I.attach.image (fun x => jx x.1 x.2 * x.1)).card :=
            (𝒴 _ fun ⟨x, hx⟩ ⟨y, hy⟩ h => Subtype.ext (hinj x hx y hy h)).symm
        _ ≤ R.card := 𝒠 hsub
    omega
  · have ht3 : 3 ≤ t := by omega
    have hb_pos : 0 < b := hIpos b (𝒬               I hIne)
    have : NeZero b := ⟨hb_pos.ne'⟩
    have hr_lt_b : U - L + 1 < b := by
      have : a ≤ b := 𝒺 I b (𝒬 I hIne); omega
    have he_le_l : b - (U - L + 1) ≤ l := by omega
    have hl_half : 2 * l < b := by
      have : a ≤ b := 𝒺              I b (𝒬               I hIne); omega
    set τ := U / b
    have hτ_ge_t : t ≤ τ := (𝒻 hb_pos).mpr (by
      calc t * b ≤ t * k := 𝒳 t hb_le_k
        _ ≤ U := htk_U)
    have hτ2 : 2 ≤ τ := by omega
    let Ibar : Finset (ZMod b) := I.image (fun y : ℕ => (y : ZMod b))
    have h0I : (0 : ZMod b) ∈ Ibar := 𝒡.mpr                ⟨b, 𝒬               I hIne, 𝓗                 b⟩
    have hinj_I : 𝔍 (fun y : ℕ => (y : ZMod b)) I :=
      (zmod_injOn_Icc (b := b) (L := 1) (U := b) (by omega)).mono fun y hy =>
        𝒞.mpr ⟨hIpos y hy, 𝒿 I y hy⟩
    have hIbar_card : Ibar.card = I.card := 𝓔 hinj_I
    set K := stab (iterSum Ibar τ)
    have hK_bot : K = ⊥ := by
      by_contra hne
      exact hlt (lem_nontrivialstab hIne hI_lo (by omega) hLb hU2b hr_lt_b he_le_l hl_half hdivI hne)
    have hκ1 : (subgroupFinset K).card = 1 := by
      rw [hK_bot, subgroupFinset_bot, 𝓉]
    have hIquot_card : (Ibar.image (QuotientAddGroup.mk' K)).card = I.card := by
      rw [𝒴 Ibar (fun z₁ z₂ hEq => by
        have hsub : z₁ - z₂ ∈ K := (mk'_eq_zero_iff K _).mp (by rw [map_sub, hEq, sub_self])
        rw [hK_bot] at hsub
        exact sub_eq_zero.mp hsub), hIbar_card]
    have hkn_card : τ * (I.card - 1) + 1 ≤ (iterSum Ibar τ).card := by
      have hkn := (iter_kneser Ibar h0I τ hτ2).2
      rw [hIquot_card, hκ1, mul_one] at hkn
      have hle : τ ≤ τ * I.card := 𝓲 τ (by omega)
      have : τ * I.card - τ + 1 = τ * (I.card - 1) + 1 := by
        zify [show 1 ≤ I.card by omega, hle]; ring
      omega
    have htaurep : (iterSum Ibar τ).card ≤ R.card + (b - (U - L + 1)) :=
      (lem_taurep hIne ha_pos (by omega) hLb hr_lt_b).2.2
    have hl_ge : 3 * t - 2 ≤ l := by
      have h1 : (τ - 1) * (I.card - 1) + 1 ≤ b - (U - L + 1) := by
        have : τ * (I.card - 1) + 1 = I.card + (τ - 1) * (I.card - 1) := by
          zify [show 1 ≤ τ by omega, show 1 ≤ I.card by omega]; ring
        omega
      have h2 : (t - 1) * 3 ≤ (τ - 1) * (I.card - 1) := 𝔂              (by omega) (by omega)
      omega
    have hr2 : 2 ≤ k - l := by omega
    have hcov := (lem_cover hl1 hlk hk2 hr2 hdiv ht2 (by omega : t * k = n - k + 1 + (t * k - (n - k + 1))) (by omega)).2.2
    have hk_big : 2 * t * t + t - 1 ≤ k := by
      have : (t + 1) * (3 * t - 2) ≤ (t + 1) * l := 𝒳 (t + 1) hl_ge
      have h1 : (t + 1) * (3 * t - 2) = 3 * t * t + t - 2 := by
        zify [show 2 ≤ 3 * t by omega, show 2 ≤ 3 * t * t + t by omega]; ring
      have hsq : 3 * t * t = 2 * t * t + t * t := by ring
      omega
    have hjx_range : ∀ x (hx : x ∈ I), t ≤ jx x hx ∧ jx x hx ≤ t + 2 := by
      intro x hx
      have hA := 𝒞.mp (hjx_A x hx)
      have hx_ge : r + 1 ≤ x := by have := 𝒺 I x hx; omega
      have hx_le : x ≤ k := hI_hi x hx
      refine ⟨?_, ?_⟩
      · by_contra hlt_t
        have h1 : jx x hx ≤ t - 1 := by omega
        have h2 : jx x hx * x ≤ (t - 1) * k := 𝔂              h1 hx_le
        have h3 : (t - 1) * k + k = t * k := by
          calc (t - 1) * k + k = (t - 1) * k + 1 * k := by rw [one_mul]
            _ = (t - 1 + 1) * k := (add_mul _ _ _).symm
            _ = t * k := by rw [𝓆 (by omega)]
        omega
      · by_contra hgt_t2
        have h1 : t + 3 ≤ jx x hx := by omega
        have h2 : (t + 3) * (r + 1) ≤ U := (𝔂              h1 hx_ge).trans hA.2
        change (t + 3) * (k - l + 1) ≤ U at h2
        have h3 : (t + 3) * (k - l + 1) ≤ t * k + (k - l) - 1 := by omega
        exact lower_bound_t3_algebra ht3 hlk.le hcov hk_big h3
    -- Partition I into I_t, I_{t+1}, I_{t+2}
    let Ij (j : ℕ) : Finset ℕ := I.filter fun x => j * x ∈ A
    have hIj_card : ∀ j : ℕ, 1 ≤ j → (Ij j).card ≤ 1 + (I.card - 2) / j := by
      intro j hj
      by_cases hne : (Ij j).Nonempty
      · have hsub : iterSumNat (Ij j) j ⊆ R := by
          intro s hs
          set lo := (Ij j).min' hne
          set hi := (Ij j).max' hne
          have hloA := (𝒜.mp (𝒰 _ hne)).2
          have hhiA := (𝒜.mp (𝒬 _ hne)).2
          obtain ⟨h1, h2, hrep⟩ := iterSum_nat_mem_props (lo := lo) (hi := hi)
            (fun x hx => ⟨𝒺 _ x hx, 𝒿 _ x hx⟩) j s hs
          refine 𝒜.mpr ⟨𝒞.mpr ⟨?_, ?_⟩, inSemigroup_mono (𝓼 _ I) hrep⟩
          · exact (𝒞.mp hloA).1.trans h1
          · exact h2.trans (𝒞.mp hhiA).2
        have hlb := card_iterSum_nat_ge hne j hj
        have hub := 𝒠 hsub
        have hmul : j * ((Ij j).card - 1) ≤ I.card - 2 := by omega
        have hdiv_le : (Ij j).card - 1 ≤ (I.card - 2) / j :=
          (𝒻 hj).mpr (by rwa [mul_comm])
        omega
      · rw [𝓖.mp hne, 𝕊]; exact 𝓢 _
    have hI_cov : I ⊆ Ij t ∪ (Ij (t + 1) ∪ Ij (t + 2)) := by
      intro x hx
      obtain ⟨h1, h2⟩ := hjx_range x hx
      have hA := hjx_A x hx
      have hcases : jx x hx = t ∨ jx x hx = t + 1 ∨ jx x hx = t + 2 := by omega
      rcases hcases with h | h | h
      · exact 𝓀 _ (𝒜.mpr ⟨hx, h ▸ hA⟩)
      · exact 𝒾 _ (𝓀 _ (𝒜.mpr ⟨hx, h ▸ hA⟩))
      · exact 𝒾 _ (𝒾 _ (𝒜.mpr ⟨hx, h ▸ hA⟩))
    have hsum_le : I.card ≤ (Ij t).card + (Ij (t + 1)).card + (Ij (t + 2)).card := by
      calc I.card ≤ (Ij t ∪ (Ij (t + 1) ∪ Ij (t + 2))).card := 𝒠 hI_cov
        _ ≤ (Ij t).card + (Ij (t + 1) ∪ Ij (t + 2)).card := 𝓜 _ _
        _ ≤ (Ij t).card + ((Ij (t + 1)).card + (Ij (t + 2)).card) := Nat.add_le_add_left (𝓜 _ _) _
        _ = (Ij t).card + (Ij (t + 1)).card + (Ij (t + 2)).card := by ring
    have h1 := hIj_card t (by omega)
    have h2 := hIj_card (t + 1) (by omega)
    have h3 := hIj_card (t + 2) (by omega)
    have hd1 : (I.card - 2) / t ≤ (I.card - 2) / 3 := 𝔈 ht3 (by omega)
    have hd2 : (I.card - 2) / (t + 1) ≤ (I.card - 2) / 4 := 𝔈 (by omega) (by omega)
    have hd3 : (I.card - 2) / (t + 2) ≤ (I.card - 2) / 5 := 𝔈 (by omega) (by omega)
    exact card_div345 hm4 (by omega)

/-! ### Section 6 & Appendix A: The range l ≥ k / 3 + 1 (Proposition 6.1) -/

private lemma card_Icc_dvd (L U d : ℕ) (hL : 0 < L) (hd : 0 < d) (hLU : L ≤ U) :
    ((𝒝 L U).filter (d ∣ ·)).card = U / d - (L - 1) / d := by
  have hbij : (𝒝 L U).filter (d ∣ ·) =
      (𝒝 ((L - 1) / d + 1) (U / d)).image (d * ·) := by
    ext x
    simp only [𝒜, 𝒞, 𝒡]
    constructor
    · rintro ⟨⟨hLx, hxU⟩, ⟨q, rfl⟩⟩
      refine ⟨q, ⟨?_, ?_⟩, rfl⟩
      · have hlt : (L - 1) / d * d ≤ L - 1 := 𝔇 (L - 1) d
        have hgt : (L - 1) / d * d < q * d := by rw [mul_comm q d]; omega
        have : (L - 1) / d < q := lt_of_mul_lt_mul_right hgt (𝓢           d)
        omega
      · exact (𝒻 hd).mpr (by rw [mul_comm]; exact hxU)
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d q⟩
      · have h1 : L - 1 < d * ((L - 1) / d + 1) := 𝓱 (L - 1) hd
        have h2 : d * ((L - 1) / d + 1) ≤ d * q := 𝒳 d hq1
        omega
      · have := (𝒻 hd).mp hq2; rw [mul_comm d q]; exact this
  rw [hbij, 𝒴 _ (fun _ _ h => 𝔕 hd h), 𝔪]
  have hle : (L - 1) / d ≤ U / d := 𝓰 (by omega)
  omega

-- Appendix A certificate verified by kernel decide (< 700 tuples)
private lemma appA_certificate :
    ∀ μ ∈ 𝒝 1 6, ∀ σ ∈ 𝒝 0 2,
      ∀ t ∈ 𝒝 2 ((μ + 2) / 2), ∀ θ ∈ 𝒝 0 (2 * μ + σ - 2),
        μ + 2 ≤ t + θ / t + 1 - θ % t →
        let k := 3 * μ + σ
        let l := μ + 1
        let n := (t + 1) * k - θ - 1
        (n, k, l) ∈ ({(15, 6, 3), (18, 7, 3), (19, 8, 3), (22, 9, 4), (29, 12, 5), (41, 12, 5)} :
          Finset (ℕ × ℕ × ℕ)) ∨
        ∃ d ∈ 𝒝 2 9, (n - l) / d - (n - k) / d < k / d - l / d := by
  decide

private lemma survivor_29_12_5 {I : Finset ℕ} (hIsub : I ⊆ ({8, 9, 10, 11, 12} : Finset ℕ))
    (hIcard : 4 ≤ I.card) :
    I.card ≤ ((𝒝 18 24).filter (inSemigroup I)).card := by
  have hmem_add2 : ∀ u v : ℕ, u ∈ I → v ∈ I → u + v ∈ 𝒝 18 24 →
      u + v ∈ (𝒝 18 24).filter (inSemigroup I) := fun u v hu hv hA =>
    𝒜.mpr ⟨hA, inSemigroup_add (inSemigroup_mem hu) (inSemigroup_mem hv)⟩
  have hcases : I = {8, 9, 10, 11} ∨ I = {8, 9, 10, 12} ∨ I = {8, 9, 11, 12} ∨
      I = {8, 10, 11, 12} ∨ I = {9, 10, 11, 12} ∨ I = {8, 9, 10, 11, 12} := by
    have hpow : I ∈ (({8, 9, 10, 11, 12} : Finset ℕ).powerset.filter fun S => 4 ≤ S.card) :=
      𝒜.mpr ⟨𝖐.mpr hIsub, hIcard⟩
    have hlist : (({8, 9, 10, 11, 12} : Finset ℕ).powerset.filter fun S => 4 ≤ S.card) =
        {{8, 9, 10, 11}, {8, 9, 10, 12}, {8, 9, 11, 12}, {8, 10, 11, 12}, {9, 10, 11, 12}, {8, 9, 10, 11, 12}} := by
      decide
    rw [hlist] at hpow
    simpa only [𝒤, 𝒢] using hpow
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · have hsub : ({18, 19, 20, 22} : Finset ℕ) ⊆ (𝒝 18 24).filter (inSemigroup {8, 9, 10, 11}) := by
      intro x hx; simp only [𝒤, 𝒢] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hmem_add2 8 10 (by simp) (by simp) (by decide)
      · exact hmem_add2 8 11 (by simp) (by simp) (by decide)
      · exact hmem_add2 9 11 (by simp) (by simp) (by decide)
      · exact hmem_add2 11 11 (by simp) (by simp) (by decide)
    exact (by decide : ({8, 9, 10, 11} : Finset ℕ).card ≤ ({18, 19, 20, 22} : Finset ℕ).card).trans (𝒠 hsub)
  · have hsub : ({18, 20, 21, 24} : Finset ℕ) ⊆ (𝒝 18 24).filter (inSemigroup {8, 9, 10, 12}) := by
      intro x hx; simp only [𝒤, 𝒢] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hmem_add2 8 10 (by simp) (by simp) (by decide)
      · exact hmem_add2 8 12 (by simp) (by simp) (by decide)
      · exact hmem_add2 9 12 (by simp) (by simp) (by decide)
      · exact hmem_add2 12 12 (by simp) (by simp) (by decide)
    exact (by decide : ({8, 9, 10, 12} : Finset ℕ).card ≤ ({18, 20, 21, 24} : Finset ℕ).card).trans (𝒠 hsub)
  · have hsub : ({18, 19, 22, 24} : Finset ℕ) ⊆ (𝒝 18 24).filter (inSemigroup {8, 9, 11, 12}) := by
      intro x hx; simp only [𝒤, 𝒢] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hmem_add2 9 9 (by simp) (by simp) (by decide)
      · exact hmem_add2 8 11 (by simp) (by simp) (by decide)
      · exact hmem_add2 11 11 (by simp) (by simp) (by decide)
      · exact hmem_add2 12 12 (by simp) (by simp) (by decide)
    exact (by decide : ({8, 9, 11, 12} : Finset ℕ).card ≤ ({18, 19, 22, 24} : Finset ℕ).card).trans (𝒠 hsub)
  · have hsub : ({18, 19, 20, 24} : Finset ℕ) ⊆ (𝒝 18 24).filter (inSemigroup {8, 10, 11, 12}) := by
      intro x hx; simp only [𝒤, 𝒢] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hmem_add2 8 10 (by simp) (by simp) (by decide)
      · exact hmem_add2 8 11 (by simp) (by simp) (by decide)
      · exact hmem_add2 8 12 (by simp) (by simp) (by decide)
      · exact hmem_add2 12 12 (by simp) (by simp) (by decide)
    exact (by decide : ({8, 10, 11, 12} : Finset ℕ).card ≤ ({18, 19, 20, 24} : Finset ℕ).card).trans (𝒠 hsub)
  · have hsub : ({18, 20, 22, 24} : Finset ℕ) ⊆ (𝒝 18 24).filter (inSemigroup {9, 10, 11, 12}) := by
      intro x hx; simp only [𝒤, 𝒢] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hmem_add2 9 9 (by simp) (by simp) (by decide)
      · exact hmem_add2 9 11 (by simp) (by simp) (by decide)
      · exact hmem_add2 10 12 (by simp) (by simp) (by decide)
      · exact hmem_add2 12 12 (by simp) (by simp) (by decide)
    exact (by decide : ({9, 10, 11, 12} : Finset ℕ).card ≤ ({18, 20, 22, 24} : Finset ℕ).card).trans (𝒠 hsub)
  · have hsub : ({18, 19, 20, 21, 22} : Finset ℕ) ⊆ (𝒝 18 24).filter (inSemigroup {8, 9, 10, 11, 12}) := by
      intro x hx; simp only [𝒤, 𝒢] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact hmem_add2 8 10 (by simp) (by simp) (by decide)
      · exact hmem_add2 8 11 (by simp) (by simp) (by decide)
      · exact hmem_add2 8 12 (by simp) (by simp) (by decide)
      · exact hmem_add2 9 12 (by simp) (by simp) (by decide)
      · exact hmem_add2 10 12 (by simp) (by simp) (by decide)
    exact (by decide : ({8, 9, 10, 11, 12} : Finset ℕ).card ≤ ({18, 19, 20, 21, 22} : Finset ℕ).card).trans (𝒠 hsub)

private lemma survivor_41_12_5 {I : Finset ℕ} (hIne : I.Nonempty) (hIB : I ⊆ 𝒝 6 12)
    (hdivI : DivCondI (𝒝 30 36) I) :
    I.card ≤ ((𝒝 30 36).filter (inSemigroup I)).card := by
  have hIpos : ∀ x ∈ I, 0 < x := fun x hx => by have := (𝒞.mp (hIB hx)).1; omega
  have hI_lo : ∀ x ∈ I, 6 ≤ x := fun x hx => (𝒞.mp (hIB hx)).1
  by_cases hm3 : I.card ≤ 3
  · exact lem_three (by omega) hIpos hm3 hdivI
  have hm4 : 4 ≤ I.card := by omega
  set b := I.max' hIne
  have ha_pos : 0 < I.min' hIne := hIpos _ (𝒰               I hIne)
  have hb_le : b ≤ 12 := (𝒞.mp (hIB (𝒬 I hIne))).2
  have hb_pos : 0 < b := hIpos b (𝒬 I hIne)
  by_cases hrb : b ≤ 36 - 30 + 1
  · exact lem_ge_b_case hIne ha_pos (by omega) (by omega) hrb
  have hr_lt_b : 36 - 30 + 1 < b := by omega
  have : NeZero b := ⟨hb_pos.ne'⟩
  set τ := 36 / b
  have hτ3 : 3 ≤ τ := by
    have : 3 * b ≤ 36 := by omega
    exact (𝒻 hb_pos).mpr this
  let Ibar : Finset (ZMod b) := I.image (fun y : ℕ => (y : ZMod b))
  have h0I : (0 : ZMod b) ∈ Ibar := 𝒡.mpr ⟨b, 𝒬 I hIne, 𝓗 b⟩
  have hinj_I : 𝔍 (fun y : ℕ => (y : ZMod b)) I :=
    (zmod_injOn_Icc (b := b) (L := 1) (U := b) (by omega)).mono fun y hy =>
      𝒞.mpr ⟨hIpos y hy, 𝒿 I y hy⟩
  have hIbar_card : Ibar.card = I.card := 𝓔 hinj_I
  set K := stab (iterSum Ibar τ)
  set Kf := subgroupFinset K
  set κ := Kf.card
  obtain ⟨_, hκ_pos, hd_pos, _, hiffK⟩ := zmod_subgroup_div' K
  set d := b / κ
  let φ := QuotientAddGroup.mk' K
  let Iquot : Finset (ZMod b ⧸ K) := Ibar.image φ
  set γ := Iquot.card
  have hkn := iter_kneser Ibar h0I τ (by omega)
  have h0_Iquot : (0 : ZMod b ⧸ K) ∈ Iquot := 𝒡.mpr ⟨0, h0I, map_zero φ⟩
  have hγpos : 1 ≤ γ := 𝒪.mpr ⟨0, h0_Iquot⟩
  have htaurep := lem_taurep hIne ha_pos (by omega) (by omega) hr_lt_b
  by_cases hγ1 : γ = 1
  · have hIbar_sub_K : Ibar ⊆ Kf := by
      have hEq : Iquot = {0} := 𝓩.mpr ⟨h0_Iquot, fun q hq =>
        𝓨.mp (by omega) q hq 0 h0_Iquot⟩
      intro z hz
      exact mem_subgroupFinset.mpr ((mk'_eq_zero_iff K z).mp
        (𝒢.mp (hEq ▸ 𝒡.mpr ⟨z, hz, rfl⟩)))
    have hAd_sub : (𝒝 30 36).filter (d ∣ ·) ⊆ (𝒝 30 36).filter (inSemigroup I) := by
      intro x hx; rcases 𝒜.mp hx with ⟨hxA, hdx⟩
      have hxK : (x : ZMod b) ∈ iterSum Ibar τ :=
        hkn.1 (𝒣.mpr ⟨0, h0I, (x : ZMod b), mem_subgroupFinset.mpr ((hiffK x).mpr hdx), zero_add _⟩)
      exact 𝒜.mpr ⟨hxA, htaurep.1 x hxA hxK⟩
    have hId_eq : I.filter (d ∣ ·) = I := by
      rw [𝓷]
      intro y hy; exact (hiffK y).mp (mem_subgroupFinset.mp (hIbar_sub_K (𝒡.mpr ⟨y, hy, rfl⟩)))
    calc I.card = (I.filter (d ∣ ·)).card := by rw [hId_eq]
      _ ≤ ((𝒝 30 36).filter (d ∣ ·)).card := hdivI d hd_pos
      _ ≤ ((𝒝 30 36).filter (inSemigroup I)).card := 𝒠 hAd_sub
  · have hγ2 : 2 ≤ γ := by omega
    have hI_le_gk : I.card ≤ γ * κ := by
      rw [← hIbar_card]
      have hsub : Ibar ⊆ Ibar + Kf := fun z hz =>
        𝒣.mpr ⟨z, hz, 0, mem_subgroupFinset.mpr K.zero_mem, add_zero z⟩
      rw [← card_quotient_image_mul Ibar K]
      exact 𝒠 hsub
    have hgk_ge : 2 * ((γ - 1) * κ) ≥ I.card := by
      have : γ ≤ 2 * (γ - 1) := by omega
      have : γ * κ ≤ (2 * (γ - 1)) * κ := 𝒷                    κ this
      linarith
    by_cases hbig : b - 7 ≤ (τ - 1) * ((I.card + 1) / 2)
    · have h1 : (τ * γ - τ + 1) * κ ≤ (iterSum Ibar τ).card := hkn.2
      have h2 : (τ * γ - τ + 1) * κ = γ * κ + (τ - 1) * ((γ - 1) * κ) := by
        zify [show 1 ≤ τ by omega, show 1 ≤ γ by omega, show τ ≤ τ * γ by nlinarith]; ring
      have h3 : (I.card + 1) / 2 ≤ (γ - 1) * κ := by omega
      have h4 : (τ - 1) * ((I.card + 1) / 2) ≤ (τ - 1) * ((γ - 1) * κ) := 𝒳                   _ h3
      have h5 : (iterSum Ibar τ).card ≤ ((𝒝          30 36).filter (inSemigroup I)).card + (b - (36 - 30 + 1)) := htaurep.2.2
      omega
    · have hb12 : b = 12 := by
        have : 2 ≤ (I.card + 1) / 2 := by omega
        have : 2 * 2 ≤ (τ - 1) * ((I.card + 1) / 2) := 𝔂              (by omega) this
        omega
      by_cases hKne : K ≠ ⊥
      · exact lem_nontrivialstab (l := 5) hIne hI_lo (by omega) (by omega) (by omega) hr_lt_b (by omega) (by omega) hdivI hKne
      · push Not at hKne
        have hκ1 : κ = 1 := by simp [κ, Kf, hKne, subgroupFinset_bot]
        have hγ_eq : γ = I.card := by
          rw [show γ = (Ibar.image φ).card from rfl, 𝒴 Ibar (fun z₁ z₂ hEq => by
              have hsub : z₁ - z₂ ∈ K := (mk'_eq_zero_iff K _).mp (by rw [map_sub, hEq, sub_self])
              rw [hKne] at hsub; exact sub_eq_zero.mp hsub), hIbar_card]
        have h1 : (τ * γ - τ + 1) * κ ≤ (iterSum Ibar τ).card := hkn.2
        rw [hγ_eq, hκ1, mul_one] at h1
        have h2 : τ * I.card - τ + 1 = I.card + (τ - 1) * (I.card - 1) := by
          zify [show 1 ≤ τ by omega, show 1 ≤ I.card by omega, show τ ≤ τ * I.card by nlinarith]; ring
        have h3 : 2 * 3 ≤ (τ - 1) * (I.card - 1) := 𝔂              (by omega) (by omega)
        have h4 : (iterSum Ibar τ).card ≤ ((𝒝          30 36).filter (inSemigroup I)).card + (b - (36 - 30 + 1)) := htaurep.2.2
        omega

private lemma quad_bound_2 {t l : ℕ} (ht2 : 2 ≤ t) (htl : 2 * t ≤ l + 1) (hl3 : 3 ≤ l) :
    2 * l - 4 ≤ t * (l - t) := by
  by_cases hl4 : l ≤ 4
  · have ht_eq2 : t = 2 := by omega
    subst ht_eq2; omega
  · have htl2 : t ≤ l - 2 := by omega
    have hmul : 0 ≤ ((t : ℤ) - 2) * ((l : ℤ) - 2 - t) := by nlinarith
    zify [show t ≤ l by omega, show 4 ≤ 2 * l by omega]
    nlinarith

private lemma quad_bound_3 {t μ : ℕ} (ht3 : 3 ≤ t) (htμ : t ≤ μ - 2) :
    3 * (μ - 2) ≤ t * (μ + 1 - t) := by
  have hμ2 : 2 ≤ μ := by omega
  zify [show t ≤ μ + 1 by omega, hμ2] at ht3 htμ ⊢
  nlinarith

lemma prop_upper {n k l : ℕ} (hl1 : 1 ≤ l) (hlk : l < k) (hk2 : 2 * k ≤ n)
    (hdiv : DivCondI (𝒝 (n - k + 1) (n - l)) (𝒝 (l + 1) k))
    (hupper : k / 3 + 1 ≤ l) :
    ∀ I : Finset ℕ, I.Nonempty → I ⊆ 𝒝 (l + 1) k →
      I.card ≤ ((𝒝 (n - k + 1) (n - l)).filter (inSemigroup I)).card := by
  set L := n - k + 1
  set U := n - l
  set r := k - l
  by_cases hr1 : r ≤ 1
  · intro I hIne hIB
    have hcard : I.card ≤ 1 := by
      calc I.card ≤ (𝒝 (l + 1) k).card := 𝒠 hIB
        _ = r := by rw [𝔪]; omega
        _ ≤ 1 := hr1
    exact lem_three (by omega) (fun x hx => by have := (𝒞.mp (hIB hx)).1; omega)
      (by omega) (fun d hd => (𝒠 (𝓒 _ hIB)).trans (hdiv d hd))
  have hr2 : 2 ≤ r := by omega
  obtain ⟨t, ht2, hL_tk, htk_U⟩ := exists_unique_mult_k hl1 hlk hk2 hdiv
  by_cases hsmall : l ≤ 2 * (t - 1)
  · exact cor_smallell hl1 hlk hk2 hdiv ht2 htk_U hsmall
  have htrange : 2 * t ≤ l + 1 := by omega
  have hl3 : 3 ≤ l := by omega
  set θ := t * k - L
  have hθ_le : θ ≤ r - 1 := by omega
  have hcov := lem_cover hl1 hlk hk2 hr2 hdiv ht2 (by omega : t * k = L + θ) hθ_le
  -- Step 1: l ≥ k / 3 + 2 is impossible
  have hstep1 : l = k / 3 + 1 := by
    by_contra hne
    have hl_ge2 : k / 3 + 2 ≤ l := by omega
    have htl : 2 * l - 4 ≤ t * (l - t) := quad_bound_2 ht2 htrange hl3
    omega
  -- Step 2: l = k / 3 + 1
  set μ := k / 3
  set σ := k % 3
  have hk_eq : k = 3 * μ + σ := by omega
  have hσ_le : σ ≤ 2 := by omega
  have hl_eq : l = μ + 1 := by omega
  have hr_eq : r = 2 * μ + σ - 1 := by omega
  have hμ1 : 1 ≤ μ := by omega
  by_cases hμ7 : 7 ≤ μ
  · -- Prove t = 2
    have ht_eq2 : t = 2 := by
      by_contra hne
      have ht3 : 3 ≤ t := by omega
      have ht_le : t ≤ μ - 2 := by omega
      have hconc : 3 * (μ - 2) ≤ t * (μ + 1 - t) := quad_bound_3 ht3 ht_le
      have hcov2 : t * (μ + 1 - t) ≤ 2 * μ + σ - 2 := by rw [← hl_eq]; omega
      omega
    subst ht_eq2
    -- Exact cover inequality forces one of 4 rows; in each, d = U / 5 + 1 violates hdiv
    have hcov1 : μ + 2 ≤ 3 + θ / 2 - θ % 2 := by
      have := hcov.1; omega
    have hrows : (σ = 0 ∧ θ = 2 * μ - 2) ∨ (σ = 1 ∧ θ = 2 * μ - 2) ∨
        (σ = 2 ∧ θ = 2 * μ - 2) ∨ (σ = 2 ∧ θ = 2 * μ) := by omega
    set d := U / 5 + 1
    have hd_pos : 0 < d := by omega
    have hU_eq : U = 2 * k - θ + r - 1 := by omega
    have hL_eq : L = 2 * k - θ := by omega
    have hbounds : μ + 2 ≤ d ∧ 2 * d ≤ k ∧ 3 * d < L ∧ U < 5 * d := by
      rcases hrows with ⟨hσ, hθ⟩ | ⟨hσ, hθ⟩ | ⟨hσ, hθ⟩ | ⟨hσ, hθ⟩ <;> omega
    have hB_ge2 : 2 ≤ ((𝒝 (l + 1) k).filter (d ∣ ·)).card := by
      have hsub : ({d, 2 * d} : Finset ℕ) ⊆ (𝒝 (l + 1) k).filter (d ∣ ·) := by
        intro x hx; simp only [𝒤, 𝒢] at hx
        rcases hx with rfl | rfl
        · exact 𝒜.mpr ⟨𝒞.mpr ⟨by omega, by omega⟩, dvd_refl d⟩
        · exact 𝒜.mpr ⟨𝒞.mpr ⟨by omega, by omega⟩, dvd_mul_left d 2⟩
      calc 2 = ({d, 2 * d} : Finset ℕ).card := (𝓦                (by omega)).symm
        _ ≤ _ := 𝒠 hsub
    have hA_le1 : ((𝒝 L U).filter (d ∣ ·)).card ≤ 1 := by
      have hsub : (𝒝 L U).filter (d ∣ ·) ⊆ {4 * d} := by
        intro x hx; rcases 𝒜.mp hx with ⟨hxA, ⟨q, rfl⟩⟩
        rcases 𝒞.mp hxA with ⟨hLx, hxU⟩
        rw [𝒢]
        have hq4 : q = 4 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : q ≤ 3 := by omega
            have : d * q ≤ d * 3 := 𝒳                   d this
            omega
          · have : 5 ≤ q := by omega
            have : d * 5 ≤ d * q := 𝒳                   d this
            omega
        rw [hq4]; ring
      exact (𝒠 hsub).trans (by simp)
    have := hdiv d hd_pos
    omega
  · -- Step 3: 1 ≤ μ ≤ 6 via Appendix A finite certificate
    have hμ6 : μ ≤ 6 := by omega
    have hn_eq : n = (t + 1) * k - θ - 1 := by
      have : (t + 1) * k = t * k + k := by ring
      omega
    have hcert := appA_certificate μ (𝒞.mpr ⟨hμ1, hμ6⟩)
      σ (𝒞.mpr ⟨𝓢 σ, hσ_le⟩)
      t (𝒞.mpr ⟨ht2, by omega⟩)
      θ (𝒞.mpr ⟨𝓢 θ, by omega⟩) (by have := hcov.1; omega)
    rcases hcert with hsurv | ⟨d, hd_mem, hd_bad⟩
    · simp only [← hk_eq, ← hl_eq, ← hn_eq, 𝒤, 𝒢, Prod.mk.injEq] at hsurv
      intro I hIne hIB
      have hdivI : DivCondI (𝒝 (n - k + 1) (n - l)) I := fun d hd =>
        (𝒠 (𝓒 _ hIB)).trans (hdiv d hd)
      have hIpos : ∀ x ∈ I, 0 < x := fun x hx => by have := (𝒞.mp (hIB hx)).1; omega
      by_cases hm3 : I.card ≤ 3
      · exact lem_three (by omega) hIpos hm3 hdivI
      have hm4 : 4 ≤ I.card := by omega
      rcases hsurv with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have : I.card ≤ 3 := (𝒠 hIB).trans (by decide); omega
      · have ha_le : I.min' hIne ≤ 4 := by
          by_contra hgt
          have hsub : I ⊆ 𝒝 5 7 := fun x hx =>
            𝒞.mpr ⟨by have := 𝒺 I x hx; omega, (𝒞.mp (hIB hx)).2⟩
          have := (𝒠 hsub).trans (by decide : (𝒝 5 7).card ≤ 3); omega
        exact prop_least hIne (hIpos _ (𝒰 I hIne)) (by omega)
          (by have := (𝒞.mp (hIB (𝒬 I hIne))).2; omega)
          (by have := (𝒞.mp (hIB (𝒬 I hIne))).2; omega)
          (by have := (𝒞.mp (hIB (𝒰 I hIne))).1; have := (𝒞.mp (hIB (𝒬 I hIne))).2; omega)
          hdivI (by omega)
      · have ha_le : I.min' hIne ≤ 5 := by
          by_contra hgt
          have hsub : I ⊆ 𝒝 6 8 := fun x hx =>
            𝒞.mpr ⟨by have := 𝒺 I x hx; omega, (𝒞.mp (hIB hx)).2⟩
          have := (𝒠 hsub).trans (by decide : (𝒝 6 8).card ≤ 3); omega
        exact prop_least hIne (hIpos _ (𝒰 I hIne)) (by omega)
          (by have := (𝒞.mp (hIB (𝒬 I hIne))).2; omega)
          (by have := (𝒞.mp (hIB (𝒬 I hIne))).2; omega)
          (by have := (𝒞.mp (hIB (𝒰 I hIne))).1; have := (𝒞.mp (hIB (𝒬 I hIne))).2; omega)
          hdivI (by omega)
      · by_cases ha_le : I.min' hIne ≤ 5
        · exact prop_least hIne (hIpos _ (𝒰 I hIne)) (by omega)
            (by have := (𝒞.mp (hIB (𝒬 I hIne))).2; omega)
            (by have := (𝒞.mp (hIB (𝒬 I hIne))).2; omega)
            (by have := (𝒞.mp (hIB (𝒰 I hIne))).1; have := (𝒞.mp (hIB (𝒬 I hIne))).2; omega)
            hdivI (by omega)
        · have hsub : I ⊆ ({6, 7, 8, 9} : Finset ℕ) := fun x hx => by
            have := 𝒺 I x hx; have := (𝒞.mp (hIB hx)).2
            simp only [𝒤, 𝒢]; omega
          have hcard69 : ({6, 7, 8, 9} : Finset ℕ).card = 4 := by decide
          have hIeq : I = {6, 7, 8, 9} := 𝓌                              hsub (by omega)
          subst hIeq
          have hmem2 : ∀ u v : ℕ, u ∈ ({6, 7, 8, 9} : Finset ℕ) → v ∈ ({6, 7, 8, 9} : Finset ℕ) →
              u + v ∈ 𝒝 14 18 → u + v ∈ (𝒝 14 18).filter (inSemigroup {6, 7, 8, 9}) :=
            fun u v hu hv hA => 𝒜.mpr ⟨hA, inSemigroup_add (inSemigroup_mem hu) (inSemigroup_mem hv)⟩
          have hsubR : ({14, 15, 16, 18} : Finset ℕ) ⊆ (𝒝 14 18).filter (inSemigroup {6, 7, 8, 9}) := by
            intro x hx; simp only [𝒤, 𝒢] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact hmem2 7 7 (by simp) (by simp) (by decide)
            · exact hmem2 6 9 (by simp) (by simp) (by decide)
            · exact hmem2 8 8 (by simp) (by simp) (by decide)
            · exact hmem2 9 9 (by simp) (by simp) (by decide)
          exact (by decide : ({6, 7, 8, 9} : Finset ℕ).card ≤ ({14, 15, 16, 18} : Finset ℕ).card).trans (𝒠 hsubR)
      · by_cases ha_le : I.min' hIne ≤ 7
        · exact prop_least hIne (hIpos _ (𝒰 I hIne)) (by omega)
            (by have := (𝒞.mp (hIB (𝒬 I hIne))).2; omega)
            (by have := (𝒞.mp (hIB (𝒬 I hIne))).2; omega)
            (by have := (𝒞.mp (hIB (𝒰 I hIne))).1; have := (𝒞.mp (hIB (𝒬 I hIne))).2; omega)
            hdivI (by omega)
        · have hsub : I ⊆ ({8, 9, 10, 11, 12} : Finset ℕ) := fun x hx => by
            have := 𝒺 I x hx; have := (𝒞.mp (hIB hx)).2
            simp only [𝒤, 𝒢]; omega
          exact survivor_29_12_5 hsub hm4
      · exact survivor_41_12_5 hIne hIB hdivI
    · exfalso
      have hd_pos : 0 < d := by have := (𝒞.mp hd_mem).1; omega
      have hA_card := card_Icc_dvd (n - k + 1) (n - l) d (by omega) hd_pos (by omega)
      have hB_card := card_Icc_dvd (l + 1) k d (by omega) hd_pos (by omega)
      have hdiv_d := hdiv d hd_pos
      rw [hA_card, hB_card] at hdiv_d
      simp only [← hk_eq, ← hl_eq, ← hn_eq] at hd_bad
      have h1 : n - k + 1 - 1 = n - k := by omega
      have h2 : l + 1 - 1 = l := by omega
      rw [h1, h2] at hdiv_d
      omega

-- Theorem 1.2 (thm:semigroup)
theorem thm_semigroup {n k l : ℕ} (hl1 : 1 ≤ l) (hlk : l < k) (hk2 : 2 * k ≤ n)
    (hdiv : DivCondI (𝒝 (n - k + 1) (n - l)) (𝒝 (l + 1) k)) :
    ∀ I : Finset ℕ, I.Nonempty → I ⊆ 𝒝 (l + 1) k →
      I.card ≤ ((𝒝 (n - k + 1) (n - l)).filter (inSemigroup I)).card := by
  by_cases hlo : 3 * l ≤ k
  · exact prop_lower hl1 hlk hk2 hdiv hlo
  · exact prop_upper hl1 hlk hk2 hdiv (by omega)

end M3C

namespace M4A

open MvPolynomial Ideal
open scoped Classical

section SubspaceAvoidance

lemma exists_notMem_biUnion_submodule {K V : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] {ι : Type*} (s : Finset ι) (W : ι → Submodule K V)
    (hW : ∀ i ∈ s, W i ≠ ⊤) : ∃ v : V, ∀ i ∈ s, v ∉ W i := by
  induction s using 𝕂 with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨u, hu⟩ := ih fun i hi => hW i (𝔳 hi)
    by_cases hua : u ∉ W a
    · exact ⟨u, fun i hi => (𝒤.mp hi).elim (fun h => h ▸ hua) (hu i)⟩
    push Not at hua
    have hne : ∃ w : V, w ∉ W a := by
      by_contra hall; push Not at hall
      exact hW a (𝔷 a s) (eq_top_iff.mpr fun x _ => hall x)
    obtain ⟨w, hw⟩ := hne
    have hbad : ∀ i ∈ s, ({ c : K | c • u + w ∈ W i }).Subsingleton := by
      intro i hi c₁ hc₁ c₂ hc₂
      have hsub : (c₁ - c₂) • u ∈ W i := by
        have := (W i).sub_mem hc₁ hc₂
        simpa [sub_smul] using this
      by_contra hne_c
      have hunit : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne_c
      have hu_mem : u ∈ W i := by
        have := (W i).smul_mem (c₁ - c₂)⁻¹ hsub
        simpa [hunit] using this
      exact hu i hi hu_mem
    have hfin : (⋃ i ∈ s, { c : K | c • u + w ∈ W i }).Finite :=
      s.finite_toSet.biUnion fun i hi => (hbad i hi).finite
    have hfin' : ({(0 : K)} ∪ ⋃ i ∈ s, { c : K | c • u + w ∈ W i }).Finite :=
      (Set.finite_singleton 0).union hfin
    obtain ⟨c, hc⟩ := hfin'.exists_notMem
    simp only [𝔹, 𝔝, Set.mem_iUnion, 𝔗,
      not_or, not_exists] at hc
    refine ⟨c • u + w, fun i hi => ?_⟩
    rcases 𝒤.mp hi with hia | his
    · subst hia
      intro hmem
      have : w ∈ W i := by
        have := (W i).sub_mem hmem ((W i).smul_mem c hua)
        simpa using this
      exact hw this
    · exact hc.2 i his

end SubspaceAvoidance

section WeightedHomog

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def IsWHomogIdeal (w : σ → ℕ) (I : Ideal (MvPolynomial σ ℚ)) : Prop :=
  ∀ p ∈ I, ∀ d : ℕ, weightedHomogeneousComponent w d p ∈ I

omit [Fintype σ] [DecidableEq σ] in
private lemma whomog_monomial_mul (w : σ → ℕ) (d : ℕ) (e : σ →₀ ℕ) (c : ℚ)
    (x : MvPolynomial σ ℚ) :
    weightedHomogeneousComponent w d (monomial e c * x) =
      if Finsupp.weight w e ≤ d then
        monomial e c * weightedHomogeneousComponent w (d - Finsupp.weight w e) x
      else 0 := by
  split_ifs with hle
  · ext m
    rw [coeff_weightedHomogeneousComponent, coeff_monomial_mul', coeff_monomial_mul']
    by_cases he_le : e ≤ m
    · rw [if_pos he_le, if_pos he_le, coeff_weightedHomogeneousComponent]
      have hwt : Finsupp.weight w m = Finsupp.weight w e + Finsupp.weight w (m - e) := by
        rw [← map_add, add_tsub_cancel_of_le he_le]
      split_ifs with h1 h2 h3
      · rfl
      · omega
      · omega
      · simp
    · rw [if_neg he_le, if_neg he_le]; simp
  · ext m
    rw [coeff_weightedHomogeneousComponent, coeff_zero]
    split_ifs with hwt
    · rw [coeff_monomial_mul']
      split_ifs with he_le
      · exfalso
        have : Finsupp.weight w e ≤ Finsupp.weight w m := by
          rw [← add_tsub_cancel_of_le he_le, map_add]; omega
        omega
      · rfl
    · rfl

omit [Fintype σ] [DecidableEq σ] in
lemma isWHomogIdeal_span {w : σ → ℕ} {S : Set (MvPolynomial σ ℚ)}
    (hS : ∀ f ∈ S, ∃ d : ℕ, IsWeightedHomogeneous w f d) :
    IsWHomogIdeal w (Ideal.span S) := by
  intro p hp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · intro f hf d
    rcases hS f hf with ⟨df, hdf⟩
    by_cases h : d = df
    · subst h; rw [hdf.weightedHomogeneousComponent_same]; exact Ideal.subset_span hf
    · rw [hdf.weightedHomogeneousComponent_ne d h]; exact Ideal.zero_mem _
  · intro d; simp
  · intro x y _ _ hx hy d; rw [map_add]; exact Ideal.add_mem _ (hx d) (hy d)
  · intro a x _ hx d
    rw [smul_eq_mul, a.as_sum, 𝕔, map_sum]
    refine Ideal.sum_mem _ fun e _ => ?_
    rw [whomog_monomial_mul]
    split_ifs
    · exact Ideal.mul_mem_left _ _ (hx _)
    · exact Ideal.zero_mem _

omit [Fintype σ] in
lemma whomog_comp_mul (w : σ → ℕ) (n : ℕ) (f g : MvPolynomial σ ℚ) :
    weightedHomogeneousComponent w n (f * g) =
      ∑ i ∈ 𝓎 (n + 1),
        weightedHomogeneousComponent w i f * weightedHomogeneousComponent w (n - i) g := by
  ext m
  rw [coeff_weightedHomogeneousComponent, coeff_sum]
  simp only [coeff_mul]
  split_ifs with hwt
  · rw [𝕑]
    refine 𝓃 rfl fun x hx => ?_
    have hadd : x.1 + x.2 = m := 𝒧.mp hx
    have hwsum : Finsupp.weight w x.1 + Finsupp.weight w x.2 = n := by
      rw [← map_add, hadd, hwt]
    rw [𝓺 (Finsupp.weight w x.1)]
    · rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent,
        if_pos rfl, if_pos (by omega)]
    · intro i _ hi
      rw [coeff_weightedHomogeneousComponent, if_neg (Ne.symm hi), zero_mul]
    · intro hnm; exfalso; apply hnm; rw [𝓏]; omega
  · symm
    refine 𝓵 fun i hi => 𝓵 fun x hx => ?_
    have hi_lt : i < n + 1 := 𝓏.mp hi
    have hadd : x.1 + x.2 = m := 𝒧.mp hx
    rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
    split_ifs with h1 h2
    · exfalso; apply hwt; rw [← hadd, map_add, h1, h2]; omega
    · simp
    · simp
    · simp

omit [Fintype σ] in
lemma isWHomogIdeal_minimalPrime {w : σ → ℕ} {I q : Ideal (MvPolynomial σ ℚ)}
    (hI : IsWHomogIdeal w I) (hq : q ∈ I.minimalPrimes) : IsWHomogIdeal w q := by
  have hqP : q.IsPrime := hq.1.1
  have hIq : I ≤ q := hq.1.2
  let qstar : Ideal (MvPolynomial σ ℚ) := {
    carrier := { p | ∀ d : ℕ, weightedHomogeneousComponent w d p ∈ q }
    add_mem' := fun ha hb d => by rw [map_add]; exact q.add_mem (ha d) (hb d)
    zero_mem' := fun d => by simp
    smul_mem' := fun a x hx d => by
      change weightedHomogeneousComponent w d (a * x) ∈ q
      rw [a.as_sum, 𝕔, map_sum]
      refine Ideal.sum_mem _ fun e _ => ?_
      rw [whomog_monomial_mul]
      split_ifs
      · exact q.mul_mem_left _ (hx _)
      · exact q.zero_mem
  }
  have hqstar_le : qstar ≤ q := by
    intro p hp
    rw [← finsum_weightedHomogeneousComponent w p]
    rw [finsum_eq_sum_of_support_subset _ (s := p.support.image (Finsupp.weight w))]
    · exact Ideal.sum_mem _ fun d _ => hp d
    · intro d hd
      simp only [𝔶, ne_eq] at hd
      by_contra hnm; apply hd
      ext e; rw [coeff_weightedHomogeneousComponent, coeff_zero]
      split_ifs with hwe
      · by_contra hne
        exact hnm (𝒡.mpr ⟨e, 𝓛.mpr hne, hwe⟩)
      · rfl
  have hI_le : I ≤ qstar := fun p hp d => hIq (hI p hp d)
  have hqstar_prime : qstar.IsPrime := by
    refine ⟨fun htop => hqP.ne_top (eq_top_iff.mpr (htop ▸ hqstar_le)), ?_⟩
    intro f g hfg
    by_contra hnot; push Not at hnot; rcases hnot with ⟨hf, hg⟩
    have hf' : ∃ d, weightedHomogeneousComponent w d f ∉ q := by
      by_contra hall; push Not at hall; exact hf hall
    have hg' : ∃ d, weightedHomogeneousComponent w d g ∉ q := by
      by_contra hall; push Not at hall; exact hg hall
    let df := 𝕺 hf'; let dg := 𝕺 hg'
    have hdf : weightedHomogeneousComponent w df f ∉ q := 𝔺 hf'
    have hdg : weightedHomogeneousComponent w dg g ∉ q := 𝔺 hg'
    have hdf_min : ∀ i < df, weightedHomogeneousComponent w i f ∈ q :=
      fun i hi => by_contra fun h => 𝕞 hf' hi h
    have hdg_min : ∀ j < dg, weightedHomogeneousComponent w j g ∈ q :=
      fun j hj => by_contra fun h => 𝕞 hg' hj h
    have hmem_sum : ∑ i ∈ 𝓎 (df + dg + 1),
        weightedHomogeneousComponent w i f * weightedHomogeneousComponent w (df + dg - i) g ∈ q := by
      rw [← whomog_comp_mul]; exact hfg (df + dg)
    have hother : ∑ i ∈ (𝓎 (df + dg + 1)).erase df,
        weightedHomogeneousComponent w i f * weightedHomogeneousComponent w (df + dg - i) g ∈ q := by
      refine Ideal.sum_mem _ fun i hi => ?_
      have hne : i ≠ df := (𝔄.mp hi).1
      have hlt_r : i < df + dg + 1 := 𝓏.mp (𝔄.mp hi).2
      have hlt : i < df ∨ df + dg - i < dg := by omega
      rcases hlt with h1 | h2
      · exact q.mul_mem_right _ (hdf_min i h1)
      · exact q.mul_mem_left _ (hdg_min _ h2)
    have hprod_mem : weightedHomogeneousComponent w df f *
        weightedHomogeneousComponent w dg g ∈ q := by
      have hsplit := 𝓇 (𝓎 (df + dg + 1))
        (fun i => weightedHomogeneousComponent w i f * weightedHomogeneousComponent w (df + dg - i) g)
        (𝓏.mpr (Nat.lt_succ_of_le (Nat.le_add_right df dg)))
      rw [show df + dg - df = dg by omega] at hsplit
      have hsub := q.sub_mem hmem_sum hother
      rw [← hsplit, add_sub_cancel_right] at hsub
      exact hsub
    exact (hqP.mem_or_mem hprod_mem).elim hdf hdg
  have hEq : q = qstar := le_antisymm (hq.2 ⟨hqstar_prime, hI_le⟩ hqstar_le) hqstar_le
  intro p hp d
  have hp' : p ∈ qstar := hEq ▸ hp
  exact hp' d

end WeightedHomog

section HomogeneousParameters

def inSemigroup (S : Finset ℕ) (n : ℕ) : Prop :=
  ∃ c : ℕ →₀ ℕ, (∀ x ∈ c.support, x ∈ S) ∧ c.sum (fun x k => k * x) = n

noncomputable def projI {r : ℕ} (I : Finset (Fin r)) :
    MvPolynomial (Fin r) ℚ →ₐ[ℚ] MvPolynomial {j : Fin r // j ∈ I} ℚ := 𝓊 fun j => if hj : j ∈ I then 𝒦 ⟨j, hj⟩ else 0

lemma projI_isWeightedHomogeneous {r : ℕ} (b : Fin r → ℕ) (I : Finset (Fin r))
    {f : MvPolynomial (Fin r) ℚ} {d : ℕ} (hf : IsWeightedHomogeneous b f d) :
    IsWeightedHomogeneous (fun j : {j : Fin r // j ∈ I} => b j.1) (projI I f) d := by
  rw [f.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun e he => ?_
  have hwt : Finsupp.weight b e = d := hf (𝓛.mp he)
  simp only [projI, aeval_monomial, algebraMap_eq]
  rw [Finsupp.prod]
  by_cases hsupp : ∀ j ∈ e.support, j ∈ I
  · have hprod : ∏ j ∈ e.support,
        (if hj : j ∈ I then (X ⟨j, hj⟩ : MvPolynomial {j // j ∈ I} ℚ) else 0) ^ e j =
        monomial (Finsupp.subtypeDomain (· ∈ I) e) 1 := by
      have h1 : ∏ j ∈ e.support,
          (if hj : j ∈ I then (X ⟨j, hj⟩ : MvPolynomial {j // j ∈ I} ℚ) else 0) ^ e j =
          ∏ j ∈ e.support.attach,
            (X ⟨j.1, hsupp j.1 j.2⟩ : MvPolynomial {j // j ∈ I} ℚ) ^ e j.1 := by
        rw [← 𝕄]
        exact 𝔦 rfl fun j _ => by rw [dif_pos (hsupp j.1 j.2)]
      rw [h1, monomial_eq, map_one, one_mul, Finsupp.prod]
      refine 𝔬 (fun j _ => ⟨j.1, hsupp j.1 j.2⟩) ?_ ?_ ?_ ?_
      · intro j _; simp
      · intro j₁ _ j₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
      · intro k hk
        have hk' : k.1 ∈ e.support := by simpa [Finsupp.mem_support_iff] using hk
        exact ⟨⟨k.1, hk'⟩, 𝖔 _ _, rfl⟩
      · intro j _; rfl
    rw [hprod, C_mul_monomial, mul_one]
    apply isWeightedHomogeneous_monomial
    rw [← hwt]
    simp only [Finsupp.weight_apply, Finsupp.sum]
    refine 𝕕 (fun k _ => k.1) ?_ ?_ ?_ ?_
    · intro k hk; simpa [Finsupp.mem_support_iff] using hk
    · intro k₁ _ k₂ _ h; exact Subtype.ext h
    · intro j hj
      exact ⟨⟨j, hsupp j hj⟩, by simpa [Finsupp.mem_support_iff] using hj, rfl⟩
    · intro k _; rfl
  · push Not at hsupp
    rcases hsupp with ⟨j, hj, hjI⟩
    have h0 : (if h : j ∈ I then (X ⟨j, h⟩ : MvPolynomial {j // j ∈ I} ℚ) else 0) ^ e j = 0 := by
      rw [dif_neg hjI, zero_pow (Finsupp.mem_support_iff.mp hj)]
    rw [𝖊 hj h0, mul_zero]
    exact isWeightedHomogeneous_zero _ _ _

lemma exists_monomial_in_semigroup {r : ℕ} (b : Fin r → ℕ) (I : Finset (Fin r)) (d : ℕ)
    (hd : inSemigroup (I.image b) d) :
    ∃ e : Fin r →₀ ℕ, (∀ j ∈ e.support, j ∈ I) ∧ Finsupp.weight b e = d := by
  rcases hd with ⟨c, hcI, hcsum⟩
  have hex : ∀ x : ℕ, x ∈ c.support → ∃ j ∈ I, b j = x := fun x hx =>
    𝒡.mp (hcI x hx)
  choose jfun hjI hjb using hex
  let e : Fin r →₀ ℕ := ∑ x ∈ c.support.attach, Finsupp.single (jfun x.1 x.2) (c x.1)
  refine ⟨e, ?_, ?_⟩
  · intro j hj
    have hsub := Finsupp.support_finsetSum (s := c.support.attach)
      (f := fun x => Finsupp.single (jfun x.1 x.2) (c x.1))
    rcases 𝒵.mp (hsub hj) with ⟨x, _, hxj⟩
    have hEq : j = jfun x.1 x.2 := 𝒢.mp (Finsupp.support_single_subset hxj)
    exact hEq ▸ hjI x.1 x.2
  · simp only [e, map_sum, Finsupp.weight_apply, smul_eq_mul]
    have hsum : ∀ x : { x // x ∈ c.support },
        (Finsupp.single (jfun x.1 x.2) (c x.1)).sum (fun i k => k * b i) =
          c x.1 * b (jfun x.1 x.2) := fun x => Finsupp.sum_single_index (zero_mul _)
    calc ∑ x ∈ c.support.attach,
          (Finsupp.single (jfun x.1 x.2) (c x.1)).sum (fun i k => k * b i)
        = ∑ x ∈ c.support.attach, c x.1 * b (jfun x.1 x.2) := 𝓃 rfl fun x _ => hsum x
      _ = ∑ x ∈ c.support.attach, c x.1 * x.1 := 𝓃 rfl fun x _ => by rw [hjb x.1 x.2]
      _ = ∑ x ∈ c.support, c x * x := 𝖇 c.support fun x => c x * x
      _ = d := hcsum

lemma whomog_le_irrelevant {σ : Type*} (w : σ → ℕ)
    (hw : ∀ j, 0 < w j) {q : Ideal (MvPolynomial σ ℚ)} (hq : IsWHomogIdeal w q)
    (hne : q ≠ ⊤) : q ≤ Ideal.span (𝓍 (𝒦 : σ → MvPolynomial σ ℚ)) := by
  intro p hp
  have h0 : weightedHomogeneousComponent w 0 p = 0 := by
    have hmem : weightedHomogeneousComponent w 0 p ∈ q := hq p hp 0
    have hdeg0 : weightedHomogeneousComponent w 0 p = C (coeff 0 p) := by
      ext e
      rw [coeff_weightedHomogeneousComponent, coeff_C]
      by_cases he : e = 0
      · subst he; simp
      · have hne0 : (0 : σ →₀ ℕ) ≠ e := fun h => he h.symm
        rcases Finsupp.support_nonempty_iff.mpr he with ⟨j, hj⟩
        have hpos : 0 < Finsupp.weight w e := by
          rw [Finsupp.weight_apply, Finsupp.sum]
          have h1' : 0 < e j * w j := 𝔖 (𝒽 (Finsupp.mem_support_iff.mp hj)) (hw j)
          exact lt_of_lt_of_le h1' (𝓻 (f := fun a => e a * w a)
            (fun _ _ => 𝓢 _) hj)
        rw [if_neg hpos.ne', if_neg hne0]
    rw [hdeg0] at hmem ⊢
    by_cases hc : coeff 0 p = 0
    · simp [hc]
    · exfalso
      apply hne
      rw [eq_top_iff_one]
      have := q.mul_mem_left (C (coeff 0 p)⁻¹) hmem
      rwa [← map_mul, inv_mul_cancel₀ hc, map_one] at this
  have hc0 : coeff 0 p = 0 := by
    have := congrArg (coeff 0) h0
    simpa [coeff_weightedHomogeneousComponent] using this
  rw [p.as_sum]
  refine Ideal.sum_mem _ fun e he => ?_
  have he0 : e ≠ 0 := fun h => 𝓛.mp he (h ▸ hc0)
  rcases Finsupp.support_nonempty_iff.mpr he0 with ⟨j, hj⟩
  have hej : 0 < e j := 𝒽 (Finsupp.mem_support_iff.mp hj)
  have hfac : monomial e (coeff e p) =
      monomial (e - Finsupp.single j 1) (coeff e p) * X j := by
    rw [X, monomial_mul, mul_one]
    have heeq : e = (e - Finsupp.single j 1) + Finsupp.single j 1 := by
      ext k
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hkj : j = k
      · subst hkj; rw [if_pos rfl]; omega
      · rw [if_neg hkj]; omega
    exact congrArg (fun d => monomial d (coeff e p)) heeq
  rw [hfac]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

lemma irrelevant_isPrime {σ : Type*} [Fintype σ] [DecidableEq σ] :
    (Ideal.span (𝓍 (𝒦 : σ → MvPolynomial σ ℚ))).IsPrime := by
  have hker : RingHom.ker (𝕤 (0 : σ → ℚ)) =
      Ideal.span (𝓍 (𝒦 : σ → MvPolynomial σ ℚ)) := by
    apply le_antisymm
    · intro p hp
      have hc0 : coeff 0 p = 0 := by
        have h1 : eval (0 : σ → ℚ) p = 0 := hp
        rw [eval_zero] at h1
        rwa [← constantCoeff_eq]
      rw [p.as_sum]
      refine Ideal.sum_mem _ fun e he => ?_
      have he0 : e ≠ 0 := fun h => 𝓛.mp he (h ▸ hc0)
      rcases Finsupp.support_nonempty_iff.mpr he0 with ⟨j, hj⟩
      have hej : 0 < e j := 𝒽 (Finsupp.mem_support_iff.mp hj)
      have hfac : monomial e (coeff e p) =
          monomial (e - Finsupp.single j 1) (coeff e p) * X j := by
        rw [X, monomial_mul, mul_one]
        have heeq : e = (e - Finsupp.single j 1) + Finsupp.single j 1 := by
          ext k
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hkj : j = k
          · subst hkj; rw [if_pos rfl]; omega
          · rw [if_neg hkj]; omega
        exact congrArg (fun d => monomial d (coeff e p)) heeq
      rw [hfac]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      change eval (0 : σ → ℚ) (X j) = 0
      simp
  rw [← hker]
  exact RingHom.ker_isPrime _

-- Inductive step for building homogeneous parameters
private lemma build_homog_param_step {r m : ℕ} (hm : m < r) (a b : Fin r → ℕ)
    (fprev : Fin m → MvPolynomial (Fin r) ℚ)
    (hfprev_h : ∀ i : Fin m, IsWeightedHomogeneous b (fprev i) (a ⟨i.1, by omega⟩))
    (hfprev_inv : ∀ (I : Finset (Fin r)), I.Nonempty →
      ∀ (q : Ideal (MvPolynomial {j // j ∈ I} ℚ)), q.IsPrime →
        IsWHomogIdeal (fun j : {j // j ∈ I} => b j.1) q →
        Ideal.span (𝓍 fun i => projI I (fprev i)) ≤ q →
        (∀ j : {j // j ∈ I}, 𝒦 j ∉ q) →
        ∃ s : LTSeries (PrimeSpectrum (MvPolynomial {j // j ∈ I} ℚ)),
          s.last.asIdeal = q ∧
          ((𝒹 : Finset (Fin m)).filter fun i =>
            inSemigroup (I.image b) (a ⟨i.1, by omega⟩)).card ≤ s.length) :
    ∃ fnew : Fin (m + 1) → MvPolynomial (Fin r) ℚ,
      (∀ i : Fin (m + 1), IsWeightedHomogeneous b (fnew i) (a ⟨i.1, by omega⟩)) ∧
      ∀ (I : Finset (Fin r)), I.Nonempty →
        ∀ (q : Ideal (MvPolynomial {j // j ∈ I} ℚ)), q.IsPrime →
          IsWHomogIdeal (fun j : {j // j ∈ I} => b j.1) q →
          Ideal.span (𝓍 fun i => projI I (fnew i)) ≤ q →
          (∀ j : {j // j ∈ I}, 𝒦 j ∉ q) →
          ∃ s : LTSeries (PrimeSpectrum (MvPolynomial {j // j ∈ I} ℚ)),
            s.last.asIdeal = q ∧
            ((𝒹 : Finset (Fin (m + 1))).filter fun i =>
              inSemigroup (I.image b) (a ⟨i.1, by omega⟩)).card ≤ s.length := by
  set am := a ⟨m, hm⟩
  let V := weightedHomogeneousSubmodule ℚ b am
  let Jof (I : Finset (Fin r)) : Ideal (MvPolynomial {j // j ∈ I} ℚ) :=
    Ideal.span (𝓍 fun i : Fin m => projI I (fprev i))
  have hfin : ∀ I : Finset (Fin r), (Jof I).minimalPrimes.Finite :=
    fun I => Ideal.finite_minimalPrimes_of_isNoetherianRing _ (Jof I)
  let goodI : Finset (Finset (Fin r)) :=
    𝒹.filter fun I => I.Nonempty ∧ inSemigroup (I.image b) am
  let badPair : Finset (Σ I : Finset (Fin r), Ideal (MvPolynomial {j // j ∈ I} ℚ)) :=
    goodI.sigma fun I => (hfin I).toFinset.filter fun q =>
      ∀ j : {j // j ∈ I}, 𝒦 j ∉ q
  let W : (Σ I : Finset (Fin r), Ideal (MvPolynomial {j // j ∈ I} ℚ)) → Submodule ℚ V :=
    fun p =>
      { carrier := { v : V | projI p.1 v.1 ∈ p.2 }
        add_mem' := fun {v₁ v₂} h1 h2 => by
          change projI p.1 (v₁.1 + v₂.1) ∈ p.2
          rw [map_add]; exact p.2.add_mem h1 h2
        zero_mem' := by change projI p.1 0 ∈ p.2; simp
        smul_mem' := fun c v hv => by
          change projI p.1 (c • v.1) ∈ p.2
          rw [map_smul, Algebra.smul_def]; exact p.2.mul_mem_left _ hv }
  have hWne : ∀ p ∈ badPair, W p ≠ ⊤ := by
    intro p hp htop
    rcases 𝕎.mp hp with ⟨hpI, hpq⟩
    have hgood := (𝒜.mp hpI).2
    have hqmin : p.2 ∈ (Jof p.1).minimalPrimes :=
      (hfin p.1).mem_toFinset.mp (𝒜.mp hpq).1
    have hqX : ∀ j : {j // j ∈ p.1}, 𝒦 j ∉ p.2 :=
      (𝒜.mp hpq).2
    have hqP : p.2.IsPrime := hqmin.1.1
    obtain ⟨e, heI, hewt⟩ := exists_monomial_in_semigroup b p.1 am hgood.2
    let mon : V := ⟨monomial e 1,
      (mem_weightedHomogeneousSubmodule ℚ b am _).mpr (isWeightedHomogeneous_monomial b e 1 hewt)⟩
    have hmem : projI p.1 mon.1 ∈ p.2 := by
      have : mon ∈ W p := by rw [htop]; trivial
      exact this
    have hproj : projI p.1 (monomial e (1 : ℚ)) =
        ∏ j ∈ e.support.attach,
          (X ⟨j.1, heI j.1 j.2⟩ : MvPolynomial {j // j ∈ p.1} ℚ) ^ e j.1 := by
      simp only [projI, aeval_monomial, map_one, one_mul, Finsupp.prod]
      rw [← 𝕄]
      exact 𝔦 rfl fun j _ => by rw [dif_pos (heI j.1 j.2)]
    rw [show mon.1 = monomial e 1 from rfl, hproj] at hmem
    have hnot : (∏ j ∈ e.support.attach,
        (X ⟨j.1, heI j.1 j.2⟩ : MvPolynomial {j // j ∈ p.1} ℚ) ^ e j.1) ∉ p.2 := by
      intro hprod
      rcases hqP.prod_mem_iff.mp hprod with ⟨j, _, hjmem⟩
      exact hqX ⟨j.1, heI j.1 j.2⟩ (hqP.mem_of_pow_mem _ hjmem)
    exact hnot hmem
  obtain ⟨fm, hfm_avoid⟩ := exists_notMem_biUnion_submodule badPair W hWne
  let fnew : Fin (m + 1) → MvPolynomial (Fin r) ℚ := fun i =>
    if hi : i.1 < m then fprev ⟨i.1, hi⟩ else fm.1
  refine ⟨fnew, ?_, ?_⟩
  · intro i
    by_cases hi : i.1 < m
    · simp only [fnew, dif_pos hi]; exact hfprev_h ⟨i.1, hi⟩
    · have him : i.1 = m := by omega
      simp only [fnew, dif_neg hi]
      have h1 : IsWeightedHomogeneous b fm.1 am :=
        (mem_weightedHomogeneousSubmodule ℚ b am fm.1).mp fm.2
      have hidx : (⟨i.1, by omega⟩ : Fin r) = ⟨m, hm⟩ := Fin.ext him
      rw [hidx]; exact h1
  · intro I hI q hqP hqH hJq hqX
    have hJprev : Jof I ≤ q := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      apply hJq; apply Ideal.subset_span
      refine ⟨⟨i.1, by omega⟩, ?_⟩
      simp [fnew, i.2]
    have hcount_eq :
        ((𝒹 : Finset (Fin (m + 1))).filter fun i =>
          inSemigroup (I.image b) (a ⟨i.1, by omega⟩)).card =
        ((𝒹 : Finset (Fin m)).filter fun i =>
          inSemigroup (I.image b) (a ⟨i.1, by omega⟩)).card +
          if inSemigroup (I.image b) am then 1 else 0 := by
      let P : Fin (m + 1) → Prop := fun i => inSemigroup (I.image b) (a ⟨i.1, by omega⟩)
      have heq : (𝒹 : Finset (Fin (m + 1))).filter P =
          ((𝒹 : Finset (Fin m)).filter fun i => P i.castSucc).map Fin.castSuccEmb ∪
            if P (Fin.last m) then {Fin.last m} else ∅ := by
        ext i
        simp only [𝒜, 𝒱, true_and, 𝒼, 𝖑, Fin.castSuccEmb_apply]
        split_ifs with hPm
        · simp only [𝒢]
          constructor
          · intro hPi
            by_cases him : i.1 < m
            · exact Or.inl ⟨⟨i.1, him⟩, hPi, Fin.ext rfl⟩
            · exact Or.inr (Fin.ext (by simp; omega))
          · rintro (⟨j, hj, rfl⟩ | rfl)
            · exact hj
            · exact hPm
        · simp only [𝔢, or_false]
          constructor
          · intro hPi
            have him : i.1 < m := by
              by_contra hge
              have : i = Fin.last m := Fin.ext (by simp; omega)
              exact hPm (this ▸ hPi)
            exact ⟨⟨i.1, him⟩, hPi, Fin.ext rfl⟩
          · rintro ⟨j, hj, rfl⟩; exact hj
      have hPm_iff : P (Fin.last m) ↔ inSemigroup (I.image b) am := Iff.rfl
      rw [show (𝒹.filter fun i : Fin (m + 1) =>
            inSemigroup (I.image b) (a ⟨i.1, by omega⟩)) =
          𝒹.filter P from rfl, heq, 𝒲, 𝖝]
      · simp only [hPm_iff]
        split_ifs <;> simp [P]
      · split_ifs
        · rw [𝖘]; simp
        · exact 𝖚 _
    rw [hcount_eq]
    by_cases ham : inSemigroup (I.image b) am
    · rw [if_pos ham]
      obtain ⟨q0, hq0_min, hq0_le⟩ := Ideal.exists_minimalPrimes_le (J := q) hJprev
      have hJof_hom : IsWHomogIdeal (fun j : {j // j ∈ I} => b j.1) (Jof I) := by
        apply isWHomogIdeal_span
        rintro _ ⟨i, rfl⟩
        exact ⟨a ⟨i.1, by omega⟩, projI_isWeightedHomogeneous b I (hfprev_h i)⟩
      have hq0_hom : IsWHomogIdeal (fun j : {j // j ∈ I} => b j.1) q0 :=
        isWHomogIdeal_minimalPrime hJof_hom hq0_min
      have hq0_X : ∀ j : {j // j ∈ I}, 𝒦 j ∉ q0 :=
        fun j hj => hqX j (hq0_le hj)
      have hbp : (⟨I, q0⟩ : Σ I : Finset (Fin r), Ideal (MvPolynomial {j // j ∈ I} ℚ)) ∈
          badPair :=
        𝕎.mpr ⟨𝒜.mpr ⟨𝒱 _, hI, ham⟩,
          𝒜.mpr ⟨(hfin I).mem_toFinset.mpr hq0_min, hq0_X⟩⟩
      have hfm_not : projI I fm.1 ∉ q0 := hfm_avoid ⟨I, q0⟩ hbp
      have hfm_in : projI I fm.1 ∈ q := by
        apply hJq; apply Ideal.subset_span
        refine ⟨Fin.last m, ?_⟩
        simp [fnew]
      have hlt : q0 < q := lt_of_le_of_ne hq0_le fun heq => hfm_not (heq ▸ hfm_in)
      obtain ⟨s0, hs0_last, hs0_len⟩ :=
        hfprev_inv I hI q0 hq0_min.1.1 hq0_hom hq0_min.1.2 hq0_X
      let s1 : LTSeries (PrimeSpectrum (MvPolynomial {j // j ∈ I} ℚ)) :=
        s0.snoc ⟨q, hqP⟩ (by change s0.last.asIdeal < q; rw [hs0_last]; exact hlt)
      refine ⟨s1, by simp [s1], ?_⟩
      simp only [s1, RelSeries.snoc_length]
      omega
    · rw [if_neg ham, add_zero]
      exact hfprev_inv I hI q hqP hqH hJprev hqX

private lemma inclI_whomog_comm {r : ℕ} (b : Fin r → ℕ) (I : Finset (Fin r))
    (d : ℕ) (g : MvPolynomial {j // j ∈ I} ℚ) :
    (𝓊 (fun j : {j // j ∈ I} => (𝒦 j.1 : MvPolynomial (Fin r) ℚ)))
      (weightedHomogeneousComponent (fun j : {j // j ∈ I} => b j.1) d g) =
    weightedHomogeneousComponent b d
      ((𝓊 (fun j : {j // j ∈ I} => (𝒦 j.1 : MvPolynomial (Fin r) ℚ))) g) := by
  let incl : MvPolynomial {j // j ∈ I} ℚ →ₐ[ℚ] MvPolynomial (Fin r) ℚ := 𝓊 fun j => 𝒦 j.1
  change incl (weightedHomogeneousComponent (fun j : {j // j ∈ I} => b j.1) d g) =
    weightedHomogeneousComponent b d (incl g)
  rw [g.as_sum, map_sum, map_sum, map_sum, map_sum]
  refine 𝓃 rfl fun e _ => ?_
  have hinc_mon : incl (monomial e (coeff e g)) =
      monomial (Finsupp.mapDomain Subtype.val e) (coeff e g) := by
    rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, monomial_eq]
    congr 1
    rw [Finsupp.prod, map_prod, Finsupp.prod,
      Finsupp.mapDomain_support_of_injective Subtype.val_injective, 𝖉 (fun _ _ _ _ h => Subtype.ext h)]
    refine 𝔦 rfl fun k _ => ?_
    rw [map_pow, aeval_X, Finsupp.mapDomain_apply Subtype.val_injective]
  have hwt_eq : Finsupp.weight b (Finsupp.mapDomain Subtype.val e) =
      Finsupp.weight (fun j : {j // j ∈ I} => b j.1) e := by
    simp only [Finsupp.weight_apply, Finsupp.sum,
      Finsupp.mapDomain_support_of_injective Subtype.val_injective]
    rw [𝕌 (fun _ _ _ _ h => Subtype.ext h)]
    refine 𝓃 rfl fun k _ => ?_
    rw [Finsupp.mapDomain_apply Subtype.val_injective]
  by_cases hwe : Finsupp.weight (fun j : {j // j ∈ I} => b j.1) e = d
  · rw [(isWeightedHomogeneous_monomial _ e (coeff e g) hwe).weightedHomogeneousComponent_same,
      hinc_mon,
      (isWeightedHomogeneous_monomial b _ (coeff e g) (hwt_eq.trans hwe)).weightedHomogeneousComponent_same]
  · rw [(isWeightedHomogeneous_monomial _ e (coeff e g) rfl).weightedHomogeneousComponent_ne d (Ne.symm hwe),
      map_zero, hinc_mon,
      (isWeightedHomogeneous_monomial b _ (coeff e g) hwt_eq).weightedHomogeneousComponent_ne d (Ne.symm hwe)]

private lemma incl_projI_sub_mem {r : ℕ} (p0 : Ideal (MvPolynomial (Fin r) ℚ))
    (I : Finset (Fin r)) (hI : ∀ j, j ∉ I → 𝒦 j ∈ p0)
    (g : MvPolynomial (Fin r) ℚ) :
    (𝓊 (fun j : {j // j ∈ I} => (𝒦 j.1 : MvPolynomial (Fin r) ℚ)))
      (projI I g) - g ∈ p0 := by
  let incl : MvPolynomial {j // j ∈ I} ℚ →ₐ[ℚ] MvPolynomial (Fin r) ℚ := 𝓊 fun j => 𝒦 j.1
  change incl (projI I g) - g ∈ p0
  refine 𝓸 (motive := fun g => incl (projI I g) - g ∈ p0) g ?_ ?_ ?_
  · intro c; simp [projI, incl]
  · intro g₁ g₂ h1 h2
    have : incl (projI I (g₁ + g₂)) - (g₁ + g₂) =
        (incl (projI I g₁) - g₁) + (incl (projI I g₂) - g₂) := by
      simp only [map_add]; ring
    rw [this]; exact p0.add_mem h1 h2
  · intro g₁ j h1
    have hX : incl (projI I (X j)) - X j ∈ p0 := by
      simp only [projI, incl, aeval_X]
      by_cases hj : j ∈ I
      · rw [dif_pos hj, aeval_X, sub_self]; exact p0.zero_mem
      · rw [dif_neg hj, map_zero, zero_sub]; exact p0.neg_mem (hI j hj)
    have : incl (projI I (g₁ * X j)) - g₁ * X j =
        incl (projI I g₁) * (incl (projI I (X j)) - X j) +
        (incl (projI I g₁) - g₁) * X j := by
      simp only [map_mul]; ring
    rw [this]
    exact p0.add_mem (p0.mul_mem_left _ hX) (p0.mul_mem_right _ h1)

private lemma build_homog_param {r : ℕ} (a b : Fin r → ℕ) :
    ∀ m (hm : m ≤ r), ∃ f : Fin m → MvPolynomial (Fin r) ℚ,
      (∀ i : Fin m, IsWeightedHomogeneous b (f i) (a ⟨i.1, 𝔨 i.2 hm⟩)) ∧
      ∀ (I : Finset (Fin r)), I.Nonempty →
        ∀ (q : Ideal (MvPolynomial {j // j ∈ I} ℚ)), q.IsPrime →
          IsWHomogIdeal (fun j : {j // j ∈ I} => b j.1) q →
          Ideal.span (𝓍 fun i => projI I (f i)) ≤ q →
          (∀ j : {j // j ∈ I}, 𝒦 j ∉ q) →
          ∃ s : LTSeries (PrimeSpectrum (MvPolynomial {j // j ∈ I} ℚ)),
            s.last.asIdeal = q ∧
            ((𝒹 : Finset (Fin m)).filter fun i =>
              inSemigroup (I.image b) (a ⟨i.1, 𝔨 i.2 hm⟩)).card ≤ s.length := by
  intro m hm
  induction m with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun I _ q hqP _ _ _ => ?_⟩
    exact ⟨RelSeries.singleton _ ⟨q, hqP⟩, rfl, by simp⟩
  | succ m ih =>
    obtain ⟨fprev, hfprev_h, hfprev_inv⟩ := ih (by omega)
    exact build_homog_param_step (by omega) a b fprev hfprev_h hfprev_inv

private lemma ltSeries_length_le_card_mvPolynomial {σ : Type*} [Finite σ]
    (s : LTSeries (PrimeSpectrum (MvPolynomial σ ℚ))) :
    s.length ≤ 𝓘 σ := by
  have hdim_ge : (s.length : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ ℚ) :=
    le_iSup (fun t : LTSeries (PrimeSpectrum (MvPolynomial σ ℚ)) => (t.length : WithBot ℕ∞)) s
  have hdim_eq : ringKrullDim (MvPolynomial σ ℚ) = (𝓘 σ : WithBot ℕ∞) := by
    rw [𝕢, ringKrullDim_eq_zero_of_field, zero_add]
  rw [hdim_eq] at hdim_ge
  exact 𝕈.mp (WithBot.coe_le_coe.mp hdim_ge)

lemma exists_homog_param_system {r : ℕ} (a b : Fin r → ℕ)
    (hb : ∀ j, 0 < b j)
    (hhall : ∀ I : Finset (Fin r), I.Nonempty →
      I.card ≤ (𝒹.filter fun i : Fin r => inSemigroup (I.image b) (a i)).card) :
    ∃ f : Fin r → MvPolynomial (Fin r) ℚ,
      (∀ i, IsWeightedHomogeneous b (f i) (a i)) ∧
      ∀ p : Ideal (MvPolynomial (Fin r) ℚ), p.IsPrime →
        Ideal.span (𝓍 f) ≤ p →
        ∀ j : Fin r, 𝒦 j ∈ p := by
  obtain ⟨f, hf_hom, hf_inv⟩ := build_homog_param a b r le_rfl
  refine ⟨f, fun i => by simpa using hf_hom i, ?_⟩
  intro p hpP hfp
  obtain ⟨p0, hp0_min, hp0_le⟩ := Ideal.exists_minimalPrimes_le (J := p) hfp
  suffices hall : ∀ j : Fin r, 𝒦 j ∈ p0 by exact fun j => hp0_le (hall j)
  have hp0P : p0.IsPrime := hp0_min.1.1
  have hspan_hom : IsWHomogIdeal b (Ideal.span (𝓍 f)) :=
    isWHomogIdeal_span fun _ ⟨i, hi⟩ => ⟨a i, hi ▸ hf_hom i⟩
  have hp0_hom : IsWHomogIdeal b p0 := isWHomogIdeal_minimalPrime hspan_hom hp0_min
  obtain ⟨I, hImem⟩ : ∃ I : Finset (Fin r), ∀ j : Fin r, j ∈ I ↔ 𝒦 j ∉ p0 :=
    ⟨𝒹.filter fun j => 𝒦 j ∉ p0, fun j => by simp⟩
  by_contra hnot; push Not at hnot
  have hI : I.Nonempty := by
    rcases hnot with ⟨j, hj⟩
    exact ⟨j, (hImem j).mpr hj⟩
  let incl : MvPolynomial {j // j ∈ I} ℚ →ₐ[ℚ] MvPolynomial (Fin r) ℚ := 𝓊 fun j => 𝒦 j.1
  let q : Ideal (MvPolynomial {j // j ∈ I} ℚ) := Ideal.comap incl.toRingHom p0
  have hqP : q.IsPrime := by have : p0.IsPrime := hp0P; exact Ideal.comap_isPrime incl.toRingHom p0
  have hJq : Ideal.span (𝓍         fun i => projI I (f i)) ≤ q := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change incl (projI I (f i)) ∈ p0
    have hfi : f i ∈ p0 := hp0_min.1.2 (Ideal.subset_span ⟨i, rfl⟩)
    have hsub := incl_projI_sub_mem p0 I (fun j hj => by
      by_contra hnm; exact hj ((hImem j).mpr hnm)) (f i)
    have : incl (projI I (f i)) = (incl (projI I (f i)) - f i) + f i := by ring
    rw [this]; exact p0.add_mem hsub hfi
  have hqX : ∀ j : {j // j ∈ I}, 𝒦              j ∉ q := fun j hj =>
    (hImem j.1).mp j.2 (by
      change incl (𝒦 j) ∈ p0 at hj
      simpa [incl] using hj)
  have hqH : IsWHomogIdeal (fun j : {j // j ∈ I} => b j.1) q := fun g hg d => by
    change incl (weightedHomogeneousComponent (fun j : {j // j ∈ I} => b j.1) d g) ∈ p0
    have hcomm := inclI_whomog_comm b I d g
    change incl (weightedHomogeneousComponent (fun j : {j // j ∈ I} => b j.1) d g) =
      weightedHomogeneousComponent b d (incl g) at hcomm
    rw [hcomm]
    exact hp0_hom (incl g) hg d
  obtain ⟨s0, hs0_last, hs0_len⟩ := hf_inv I hI q hqP hqH hJq hqX
  have hhallI := hhall I hI
  let mI : Ideal (MvPolynomial {j // j ∈ I} ℚ) :=
    Ideal.span (𝓍 (𝒦 : {j // j ∈ I} → MvPolynomial {j // j ∈ I} ℚ))
  have hmIP : mI.IsPrime := irrelevant_isPrime
  have hq_le_mI : q ≤ mI :=
    whomog_le_irrelevant (fun j : {j // j ∈ I} => b j.1) (fun j => hb j.1) hqH hqP.ne_top
  rcases hI with ⟨j0, hj0⟩
  have hq_lt_mI : q < mI := lt_of_le_of_ne hq_le_mI fun heq =>
    hqX ⟨j0, hj0⟩ (heq.symm ▸ Ideal.subset_span ⟨⟨j0, hj0⟩, rfl⟩)
  let s1 : LTSeries (PrimeSpectrum (MvPolynomial {j // j ∈ I} ℚ)) :=
    s0.snoc ⟨mI, hmIP⟩ (by change s0.last.asIdeal < mI; rw [hs0_last]; exact hq_lt_mI)
  have hcard_eq :
      ((𝒹 : Finset (Fin r)).filter fun i =>
        inSemigroup (I.image b) (a ⟨i.1, 𝔨 i.2 le_rfl⟩)).card =
      (𝒹.filter fun i : Fin r => inSemigroup (I.image b) (a i)).card := by
    congr 1
  have hs0_len' : I.card ≤ s0.length := hhallI.trans (hcard_eq ▸ hs0_len)
  have hlen_le : s1.length ≤ I.card := by
    have h1 := ltSeries_length_le_card_mvPolynomial s1
    have h2 : 𝓘 {j // j ∈ I} = I.card := by
      rw [𝓡, 𝔲 I (fun _ => Iff.rfl)]
    exact h1.trans_eq h2
  have hs1_len : s1.length = s0.length + 1 := RelSeries.snoc_length s0 _ _
  omega

end HomogeneousParameters

end M4A

namespace M4B

open MvPolynomial Ideal RingTheory.Sequence IsLocalRing CategoryTheory
open scoped Classical Pointwise

-- Helper: transport Subsingleton (Ext N Y i) along an isomorphism Y ≃ₗ[R] Z
private lemma subsingleton_ext_of_linearEquiv {R : Type} [CommRing R]
    (N : ModuleCat R) {Y Z : Type} [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (e : Y ≃ₗ[R] Z) (i : ℕ)
    (h : Subsingleton (Abelian.Ext N (ModuleCat.of R Y) i)) :
    Subsingleton (Abelian.Ext N (ModuleCat.of R Z) i) := by
  refine ⟨fun a b => ?_⟩
  let iso := e.toModuleIso
  have h1 : a.comp (Abelian.Ext.mk₀ iso.inv) (add_zero i) =
      b.comp (Abelian.Ext.mk₀ iso.inv) (add_zero i) := Subsingleton.elim _ _
  have h2 := congrArg (fun x => x.comp (Abelian.Ext.mk₀ iso.hom) (add_zero i)) h1
  simp only [Abelian.Ext.comp_assoc_of_third_deg_zero,
    Abelian.Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Abelian.Ext.comp_mk₀_id] at h2
  exact h2

-- Substep 3.2: Matsumura Theorem 17.2
lemma length_le_ringKrullDim_quotient_of_isAssociatedPrime
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (rs : List R) :
    ∀ {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
      {p : Ideal R}, IsAssociatedPrime p M →
      (∀ r ∈ rs, r ∈ maximalIdeal R) →
      RingTheory.Sequence.IsRegular M rs →
      (rs.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
  induction rs with
  | nil =>
    intro M _ _ _ p hp _ _
    have hpP : p.IsPrime := hp.1
    have hntr : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp.1.ne_top
    change (0 : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum (R ⧸ p))
    exact Order.krullDim_nonneg
  | cons x rs ih =>
    intro M _ _ _ p hp hmem hreg
    have hpP : p.IsPrime := hp.1
    have hx_mem : x ∈ maximalIdeal R := hmem x ď
    have hrs_mem : ∀ r ∈ rs, r ∈ maximalIdeal R :=
      fun r hr => hmem r (Đ x hr)
    rw [isRegular_cons_iff] at hreg
    rcases hreg with ⟨hx_reg, hrs_reg⟩
    have hp' := (isAssociatedPrime_iff (R := R) (M := M) (I := p)).mp hp
    rcases hp'.2 with ⟨y, hy_eq⟩
    have hy_ne : y ≠ 0 := by
      intro h0; subst h0
      apply hp.1.ne_top
      rw [hy_eq, eq_top_iff]
      intro a _; simp [Submodule.mem_colon]
    have hx_nmem : x ∉ p := by
      intro hxp
      rw [hy_eq] at hxp
      have hxy : x • y = 0 := by simpa [Submodule.mem_colon] using hxp
      exact hy_ne (hx_reg.right_eq_zero_of_smul hxy)
    let N : Submodule R M :=
      { carrier := { m : M | ∀ a ∈ p, a • m = 0 }
        add_mem' := fun {m₁ m₂} h1 h2 a ha => by rw [smul_add, h1 a ha, h2 a ha, add_zero]
        zero_mem' := fun a _ => smul_zero a
        smul_mem' := fun c m hm a ha => by rw [smul_comm, hm a ha, smul_zero] }
    have hyN : y ∈ N := fun a ha => by
      rw [hy_eq] at ha; simpa [Submodule.mem_colon] using ha
    have hN_ne : N ≠ ⊥ := fun hbot => hy_ne (by
      have : y ∈ (⊥ : Submodule R M) := hbot ▸ hyN
      simpa using this)
    have hN_fg : N.FG := IsNoetherian.noetherian N
    have hN_nontriv : Nontrivial (QuotSMulTop x N) := by
      apply Submodule.Quotient.nontrivial_iff.mpr
      intro htop
      apply hN_ne
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {x}) N hN_fg
      · intro m hm
        have hm' : (⟨m, hm⟩ : N) ∈ x • (⊤ : Submodule R N) := by rw [htop]; trivial
        rcases (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hm' with ⟨⟨n, hn⟩, _, hEq⟩
        have hEq' : x • n = m := congrArg Subtype.val hEq
        rw [← hEq', Submodule.ideal_span_singleton_smul]
        exact Submodule.smul_mem_pointwise_smul n x N hn
      · rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
        exact hx_mem
    let f : QuotSMulTop x N →ₗ[R] QuotSMulTop x M :=
      Submodule.mapQ (x • (⊤ : Submodule R N)) (x • (⊤ : Submodule R M)) N.subtype (by
        intro z hz
        rcases (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz with ⟨w, _, rfl⟩
        exact Submodule.smul_mem_pointwise_smul w.1 x ⊤ trivial)
    have hf_inj : 𝔟 f := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro z hz
      induction z using Submodule.Quotient.induction_on with
      | _ n =>
        have hmem : n.1 ∈ x • (⊤ : Submodule R M) := by
          have : f (Submodule.Quotient.mk n) = 0 := LinearMap.mem_ker.mp hz
          exact (Submodule.Quotient.mk_eq_zero _).mp this
        rcases (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem with ⟨m, _, hm⟩
        have hmN : m ∈ N := fun a ha => by
          apply hx_reg.right_eq_zero_of_smul
          rw [smul_comm, hm]
          exact n.2 a ha
        rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
        exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨⟨m, hmN⟩, trivial, Subtype.ext hm⟩
    obtain ⟨q, hq_ass⟩ := associatedPrimes.nonempty R (QuotSMulTop x N)
    have hq_assM : IsAssociatedPrime q (QuotSMulTop x M) := hq_ass.map_of_injective f hf_inj
    have hqP : q.IsPrime := hq_ass.1
    have hp_le_q : p ≤ q := by
      have hann := hq_ass.annihilator_le
      intro a ha
      apply hann
      rw [Submodule.mem_annihilator]
      intro z _
      induction z using Submodule.Quotient.induction_on with
      | _ n =>
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        have : a • n = 0 := Subtype.ext (n.2 a ha)
        rw [this]; exact Submodule.zero_mem _
    have hx_mem_q : x ∈ q := by
      have hann := hq_ass.annihilator_le
      apply hann
      rw [Submodule.mem_annihilator]
      intro z _
      induction z using Submodule.Quotient.induction_on with
      | _ n =>
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem_pointwise_smul n x ⊤ trivial
    have hIH := ih hq_assM hrs_mem hrs_reg
    let xbar : R ⧸ p := Ideal.Quotient.mk p x
    have hxbar_ne : xbar ≠ 0 := fun h0 => hx_nmem ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
    have hxbar_nzd : xbar ∈ nonZeroDivisors (R ⧸ p) := mem_nonZeroDivisors_of_ne_zero hxbar_ne
    have hdim1 : ringKrullDim ((R ⧸ p) ⧸ Ideal.span {xbar}) + 1 ≤ ringKrullDim (R ⧸ p) :=
      ringKrullDim_quotient_succ_le_of_nonZeroDivisor hxbar_nzd
    let φ1 : R ⧸ p →+* R ⧸ q := Ideal.quotientMap q (RingHom.id R) (by simpa using hp_le_q)
    have hφ1_surj : 𝓽 φ1 := Ideal.quotientMap_surjective 𝕻
    have hker : Ideal.span {xbar} ≤ RingHom.ker φ1 := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx_mem_q
    let φ2 : (R ⧸ p) ⧸ Ideal.span {xbar} →+* R ⧸ q :=
      Ideal.Quotient.lift _ φ1 (fun _ ha => hker ha)
    have hφ2_surj : 𝓽 φ2 := fun z => by
      rcases hφ1_surj z with ⟨w, rfl⟩
      exact ⟨Ideal.Quotient.mk _ w, rfl⟩
    have hdim2 : ringKrullDim (R ⧸ q) ≤ ringKrullDim ((R ⧸ p) ⧸ Ideal.span {xbar}) :=
      ringKrullDim_le_of_surjective φ2 hφ2_surj
    have hlen : ((x :: rs).length : WithBot ℕ∞) = (rs.length : WithBot ℕ∞) + 1 := by
      simp [𝔀]
    rw [hlen]
    exact (add_le_add (hIH.trans hdim2) le_rfl).trans hdim1

-- Substep 3.3 helper: f_k is regular on R ⧸ span {f_0, ..., f_{k-1}}
private lemma isSMulRegular_step_of_only_maximalPrime
    {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {r k : ℕ} (hk : k < r) (f : Fin r → R)
    (hf_mem : ∀ i, f i ∈ maximalIdeal R)
    (hf_rad : ∀ p : Ideal R, p.IsPrime → Ideal.span (𝓍 f) ≤ p → p = maximalIdeal R)
    (Ik : Ideal R) (hIk_eq : Ik = Ideal.span { x : R | ∃ i : Fin r, i.1 < k ∧ f i = x })
    (hys : ∃ ys : List R, ys.length = r - k ∧ (∀ y ∈ ys, y ∈ maximalIdeal R) ∧
      RingTheory.Sequence.IsRegular (R ⧸ Ik) ys) :
    IsSMulRegular (R ⧸ Ik) (f ⟨k, hk⟩) := by
  rcases hys with ⟨ys, hys_len, hys_mem, hys_reg⟩
  by_contra hnot
  have hmem_compl : f ⟨k, hk⟩ ∈ { x : R | IsSMulRegular (R ⧸ Ik) x }ᶜ := hnot
  rw [← biUnion_associatedPrimes_eq_compl_regular R (R ⧸ Ik)] at hmem_compl
  rcases Set.mem_iUnion₂.mp hmem_compl with ⟨p, hp_ass, hfk_p⟩
  have hpP : p.IsPrime := hp_ass.1
  have hdim_ge : ((r - k : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
    rw [← hys_len]
    exact length_le_ringKrullDim_quotient_of_isAssociatedPrime ys hp_ass hys_mem hys_reg
  have hI_le_p : Ik ≤ p := by
    refine le_trans ?_ hp_ass.annihilator_le
    intro a ha
    rw [Submodule.mem_annihilator]
    intro z _
    induction z using Submodule.Quotient.induction_on with
    | _ b =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Ik.mul_mem_right b ha
  let S : Finset (R ⧸ p) :=
    (𝒹.filter fun i : Fin r => k < i.1).image (fun i => Ideal.Quotient.mk p (f i))
  have hS_card : S.card ≤ r - k - 1 := by
    calc S.card ≤ (𝒹.filter fun i : Fin r => k < i.1).card := 𝓬
      _ = r - k - 1 := by
        have heq : (𝒹.filter fun i : Fin r => k < i.1).card =
            (ą k r).card := by
          refine 𝔆 (fun i _ => i.1) ?_ ?_ ?_
          · intro i hi; simp only [𝒜, 𝕖] at hi ⊢; exact ⟨hi.2, i.2⟩
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro m hm; simp only [𝕖] at hm
            exact ⟨⟨m, hm.2⟩, 𝒜.mpr ⟨𝒱 _, hm.1⟩, rfl⟩
        rw [heq, Nat.card_Ioo]
  have hloc : IsLocalRing (R ⧸ p) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  have hS_max : (S : Set (R ⧸ p)) ⊆ maximalIdeal (R ⧸ p) := by
    intro z hz
    rcases 𝒡.mp hz with ⟨i, _, rfl⟩
    change Ideal.Quotient.mk p (f i) ∈ maximalIdeal (R ⧸ p)
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    rcases isUnit_iff_exists_inv.mp hu with ⟨v, hv⟩
    rcases Ideal.Quotient.mk_surjective v with ⟨u, rfl⟩
    have h1 : 1 - f i * u ∈ p := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, hv, sub_self]
    have hp_le_m : p ≤ maximalIdeal R := le_maximalIdeal hp_ass.1.ne_top
    have h1m : (1 : R) ∈ maximalIdeal R := by
      have := (maximalIdeal R).add_mem (hp_le_m h1) ((maximalIdeal R).mul_mem_right u (hf_mem i))
      simp at this
    exact (maximalIdeal.isMaximal R).ne_top (by
      rw [eq_top_iff]; intro a _; simpa using (maximalIdeal R).mul_mem_left a h1m)
  have hdim_quot : ringKrullDim ((R ⧸ p) ⧸ Ideal.span (S : Set (R ⧸ p))) ≤ 0 := by
    apply iSup_le
    intro l
    have hlen0 : l.length = 0 := by
      by_contra hne
      have hlt : l.head < l.last := l.strictMono (Fin.pos_of_ne_zero fun h =>
        hne (congrArg Fin.val h))
      let π : R →+* (R ⧸ p) ⧸ Ideal.span (S : Set (R ⧸ p)) :=
        (Ideal.Quotient.mk (Ideal.span (S : Set (R ⧸ p)))).comp (Ideal.Quotient.mk p)
      have hπ_surj : 𝓽 π :=
        Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
      have hall_f : ∀ (Q : PrimeSpectrum ((R ⧸ p) ⧸ Ideal.span (S : Set (R ⧸ p)))),
          Ideal.comap π Q.asIdeal = maximalIdeal R := by
        intro Q
        apply hf_rad _ (Ideal.comap_isPrime π Q.asIdeal)
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        change π (f i) ∈ Q.asIdeal
        by_cases hik : i.1 < k
        · have hmem : f i ∈ Ik := by
            rw [hIk_eq]; exact Ideal.subset_span ⟨i, hik, rfl⟩
          have h0 : Ideal.Quotient.mk p (f i) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (hI_le_p hmem)
          simp [π, h0]
        · by_cases heq : i.1 = k
          · have hfi : f i = f ⟨k, hk⟩ := congrArg f (Fin.ext heq)
            have h0 : Ideal.Quotient.mk p (f i) = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr (hfi ▸ hfk_p)
            simp [π, h0]
          · have hgt : k < i.1 := by omega
            have hmemS : Ideal.Quotient.mk p (f i) ∈ S :=
              𝒡.mpr ⟨i, 𝒜.mpr ⟨𝒱 _, hgt⟩, rfl⟩
            have h0 : π (f i) = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hmemS)
            simp [h0]
      have hEq_comap : Ideal.comap π l.head.asIdeal = Ideal.comap π l.last.asIdeal := by
        rw [hall_f l.head, hall_f l.last]
      have hEq : l.head.asIdeal = l.last.asIdeal := by
        ext z; rcases hπ_surj z with ⟨a, rfl⟩; exact SetLike.ext_iff.mp hEq_comap a
      exact hlt.ne (PrimeSpectrum.ext hEq)
    rw [hlen0]; simp
  have hkrull : ringKrullDim (R ⧸ p) ≤
      ringKrullDim ((R ⧸ p) ⧸ Ideal.span (S : Set (R ⧸ p))) + (S.card : WithBot ℕ∞) :=
    ringKrullDim_le_ringKrullDim_quotient_add_card S
      (by rwa [IsLocalRing.ringJacobson_eq_maximalIdeal])
  have hdim_le : ringKrullDim (R ⧸ p) ≤ ((r - k - 1 : ℕ) : WithBot ℕ∞) := by
    calc ringKrullDim (R ⧸ p)
        ≤ ringKrullDim ((R ⧸ p) ⧸ Ideal.span (S : Set (R ⧸ p))) + (S.card : WithBot ℕ∞) := hkrull
      _ ≤ 0 + ((r - k - 1 : ℕ) : WithBot ℕ∞) :=
          add_le_add hdim_quot (WithBot.coe_le_coe.mpr (𝕈.mpr hS_card))
      _ = ((r - k - 1 : ℕ) : WithBot ℕ∞) := zero_add _
  have hbad : r - k ≤ r - k - 1 := 𝕈.mp (WithBot.coe_le_coe.mp (hdim_ge.trans hdim_le))
  omega

-- Substep 3.3 main: every prefix f_k is regular on R ⧸ span {f_0, ..., f_{k-1}}
lemma isRegular_prefix_of_only_maximalPrime
    {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {r : ℕ}
    (hdepth : ∃ xs : List R, xs.length = r ∧ (∀ x ∈ xs, x ∈ maximalIdeal R) ∧
      RingTheory.Sequence.IsRegular R xs)
    (f : Fin r → R)
    (hf_mem : ∀ i, f i ∈ maximalIdeal R)
    (hf_rad : ∀ p : Ideal R, p.IsPrime → Ideal.span (𝓍 f) ≤ p → p = maximalIdeal R) :
    ∀ k (hk : k < r),
      IsSMulRegular (R ⧸ Ideal.span { x : R | ∃ i : Fin r, i.1 < k ∧ f i = x }) (f ⟨k, hk⟩) := by
  let N := ModuleCat.of R (R ⧸ maximalIdeal R)
  have hN_supp : Module.support R N = PrimeSpectrum.zeroLocus (maximalIdeal R) := by
    rw [Module.support_eq_zeroLocus, annihilator_quotient]
  have hsmul_lt_R : maximalIdeal R • (⊤ : Submodule R (ModuleCat.of R R)) < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro htop
    have h1 : (1 : R) ∈ maximalIdeal R • (⊤ : Submodule R R) := by rw [htop]; trivial
    rw [smul_eq_mul, Ideal.mul_top] at h1
    exact (maximalIdeal.isMaximal R).ne_top (by
      rw [eq_top_iff]; intro a _; simpa using (maximalIdeal R).mul_mem_left a h1)
  rcases hdepth with ⟨xs, hxs_len, hxs_mem, hxs_reg⟩
  have hext0 : ∀ i < r, Subsingleton (Abelian.Ext N (ModuleCat.of R R) i) := fun i hi =>
    ModuleCat.subsingleton_ext_of_exists_isRegular (maximalIdeal R) N hN_supp.subset
      (ModuleCat.of R R) hsmul_lt_R xs hxs_mem hxs_reg i (hxs_len.symm ▸ hi)
  let Iof (k : ℕ) : Ideal R := Ideal.span { x : R | ∃ i : Fin r, i.1 < k ∧ f i = x }
  have hind : ∀ k (hk : k ≤ r),
      (∀ i < r - k, Subsingleton (Abelian.Ext N (ModuleCat.of R (R ⧸ Iof k)) i)) ∧
      (∀ j (hj : j < k), IsSMulRegular (R ⧸ Iof j) (f ⟨j, lt_of_lt_of_le hj hk⟩)) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun i hi => ?_, fun j hj => by omega⟩
      have hbot : Iof 0 = ⊥ := by
        simp [Iof]
      let e : R ≃ₗ[R] R ⧸ Iof 0 :=
        ((Submodule.quotEquivOfEq (Iof 0) ⊥ hbot).trans (Submodule.quotEquivOfEqBot ⊥ rfl)).symm
      exact subsingleton_ext_of_linearEquiv N e i (hext0 i (by omega))
    | succ k ih =>
      obtain ⟨hext_k, hreg_prev⟩ := ih (by omega)
      have hk_lt : k < r := by omega
      have hI_le : Iof k ≤ maximalIdeal R := by
        rw [Ideal.span_le]
        rintro _ ⟨i, _, rfl⟩
        exact hf_mem i
      have hsmul_lt_Mk : maximalIdeal R • (⊤ : Submodule R (ModuleCat.of R (R ⧸ Iof k))) < ⊤ := by
        apply lt_top_iff_ne_top.mpr
        intro htop
        have h1 : (Ideal.Quotient.mk (Iof k) 1 : R ⧸ Iof k) ∈
            maximalIdeal R • (⊤ : Submodule R (R ⧸ Iof k)) := by rw [htop]; trivial
        have hcomap : (1 : R) ∈ (maximalIdeal R • (⊤ : Submodule R (R ⧸ Iof k))).comap
            (Submodule.mkQ (Iof k)) := h1
        rw [Submodule.comap_smul_top_of_surjective (maximalIdeal R) _
          (Submodule.mkQ_surjective _), Submodule.ker_mkQ] at hcomap
        have hle : maximalIdeal R • (⊤ : Submodule R R) ⊔ Iof k ≤ maximalIdeal R :=
          sup_le (by rw [smul_eq_mul, Ideal.mul_top]) hI_le
        exact (maximalIdeal.isMaximal R).ne_top (by
          rw [eq_top_iff]; intro a _; simpa using (maximalIdeal R).mul_mem_left a (hle hcomap))
      have hys := ModuleCat.exists_isRegular_of_exists_subsingleton_ext (maximalIdeal R) (r - k)
        (ModuleCat.of R (R ⧸ Iof k)) hsmul_lt_Mk N hN_supp hext_k
      have hfk_reg : IsSMulRegular (R ⧸ Iof k) (f ⟨k, hk_lt⟩) :=
        isSMulRegular_step_of_only_maximalPrime hk_lt f hf_mem hf_rad (Iof k) rfl hys
      refine ⟨fun i hi => ?_, fun j hj => ?_⟩
      · have hzero1 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (hext_k i (by omega))
        have hzero2 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (hext_k (i + 1) (by omega))
        have hsub_q : Subsingleton (Abelian.Ext N
            (ModuleCat.of R (QuotSMulTop (f ⟨k, hk_lt⟩) (R ⧸ Iof k))) i) :=
          AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
            ((Abelian.Ext.covariant_sequence_exact₃' N
              (hfk_reg.smulShortComplex_shortExact (M := ModuleCat.of R (R ⧸ Iof k)))) i (i + 1) rfl)
            (hzero1.eq_zero_of_src _) (hzero2.eq_zero_of_tgt _)
        have hsup : Iof k ⊔ Ideal.span {f ⟨k, hk_lt⟩} = Iof (k + 1) := by
          simp only [Iof, ← Ideal.span_union]
          congr 1; ext x
          simp only [𝔹, 𝔝]
          constructor
          · rintro (⟨i, hi, rfl⟩ | rfl)
            · exact ⟨i, by omega, rfl⟩
            · exact ⟨⟨k, hk_lt⟩, by simp, rfl⟩
          · rintro ⟨i, hi, rfl⟩
            by_cases hik : i.1 < k
            · exact Or.inl ⟨i, hik, rfl⟩
            · exact Or.inr (congrArg f (Fin.ext (show i.1 = k by omega)))
        have hmap : (f ⟨k, hk_lt⟩ • (⊤ : Submodule R (R ⧸ Iof k))) =
            Submodule.map (Submodule.mkQ (Iof k)) (Iof (k + 1)) := by
          rw [← hsup, Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq]
          ext x
          induction x using Submodule.Quotient.induction_on with
          | _ a =>
            simp only [Submodule.mem_map, Submodule.mkQ_apply, Ideal.mem_span_singleton]
            constructor
            · intro hx
              rcases (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx with ⟨z, _, hz⟩
              induction z using Submodule.Quotient.induction_on with
              | _ b =>
                refine ⟨f ⟨k, hk_lt⟩ * b, ⟨b, rfl⟩, ?_⟩
                change Ideal.Quotient.mk (Iof k) (f ⟨k, hk_lt⟩ * b) = Ideal.Quotient.mk (Iof k) a
                exact hz
            · rintro ⟨_, ⟨b, rfl⟩, hEq⟩
              rw [← hEq]
              exact Submodule.smul_mem_pointwise_smul (Submodule.Quotient.mk b) (f ⟨k, hk_lt⟩) ⊤ trivial
        let e1 : QuotSMulTop (f ⟨k, hk_lt⟩) (R ⧸ Iof k) ≃ₗ[R] R ⧸ Iof (k + 1) :=
          (Submodule.quotEquivOfEq _ _ hmap).trans
            (Submodule.quotientQuotientEquivQuotient (Iof k) (Iof (k + 1))
              (by rw [← hsup]; exact le_sup_left))
        exact subsingleton_ext_of_linearEquiv N e1 i hsub_q
      · by_cases hjk : j < k
        · exact hreg_prev j hjk
        · have heq : j = k := by omega
          subst heq
          exact hfk_reg
  exact (hind r le_rfl).2

end M4B

namespace M4C

open MvPolynomial Ideal RingTheory.Sequence IsLocalRing
open scoped Classical Pointwise Polynomial

/-! ### Piece 1: Regularity of X_0, ..., X_{r-1} in MvPolynomial (Fin r) ℚ and Localization -/

private lemma isWeaklyRegular_of_addEquiv {A B : Type*}
    [CommRing A] [CommRing B]
    (φ : A →+* B) (rs : List A) :
    ∀ {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
      (e : M ≃+ N), (∀ (a : A) (m : M), e (a • m) = φ a • e m) →
      RingTheory.Sequence.IsWeaklyRegular N (rs.map φ) →
      RingTheory.Sequence.IsWeaklyRegular M rs := by
  induction rs with
  | nil =>
    intro M N _ _ _ _ _ _ _
    simp
  | cons x rs ih =>
    intro M N _ _ _ _ e hsmul hreg
    simp only [Ē, isWeaklyRegular_cons_iff] at hreg ⊢
    rcases hreg with ⟨hx_reg, hrs_reg⟩
    refine ⟨?_, ?_⟩
    · intro m₁ m₂ h
      apply e.injective
      apply hx_reg
      change φ x • e m₁ = φ x • e m₂
      rw [← hsmul, ← hsmul]
      exact congrArg e h
    · have hmap_mem : ∀ m : M, m ∈ (x • (⊤ : Submodule A M)) →
          e m ∈ (φ x • (⊤ : Submodule B N)) := by
        intro m hm
        rcases (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hm with ⟨w, _, rfl⟩
        rw [hsmul]
        exact Submodule.smul_mem_pointwise_smul (e w) (φ x) ⊤ trivial
      have hinv_mem : ∀ n : N, n ∈ (φ x • (⊤ : Submodule B N)) →
          e.symm n ∈ (x • (⊤ : Submodule A M)) := by
        intro n hn
        rcases (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hn with ⟨w, _, rfl⟩
        have h1 : e.symm (φ x • w) = x • e.symm w := by
          apply e.injective; rw [e.apply_symm_apply, hsmul, e.apply_symm_apply]
        rw [h1]
        exact Submodule.smul_mem_pointwise_smul (e.symm w) x ⊤ trivial
      let f : QuotSMulTop x M →+ QuotSMulTop (φ x) N :=
        QuotientAddGroup.lift (x • (⊤ : Submodule A M)).toAddSubgroup
          ((QuotientAddGroup.mk' (φ x • (⊤ : Submodule B N)).toAddSubgroup).comp e.toAddMonoidHom)
          (fun m hm => (QuotientAddGroup.eq_zero_iff _).mpr (hmap_mem m hm))
      let g : QuotSMulTop (φ x) N →+ QuotSMulTop x M :=
        QuotientAddGroup.lift (φ x • (⊤ : Submodule B N)).toAddSubgroup
          ((QuotientAddGroup.mk' (x • (⊤ : Submodule A M)).toAddSubgroup).comp e.symm.toAddMonoidHom)
          (fun n hn => (QuotientAddGroup.eq_zero_iff _).mpr (hinv_mem n hn))
      let e' : QuotSMulTop x M ≃+ QuotSMulTop (φ x) N :=
        { toFun := f
          invFun := g
          left_inv := fun z => by
            induction z using Submodule.Quotient.induction_on with
            | _ m =>
              change Submodule.Quotient.mk (e.symm (e m)) = Submodule.Quotient.mk m
              simp
          right_inv := fun z => by
            induction z using Submodule.Quotient.induction_on with
            | _ n =>
              change Submodule.Quotient.mk (e (e.symm n)) = Submodule.Quotient.mk n
              simp
          map_add' := f.map_add }
      apply ih e' _ hrs_reg
      intro a z
      induction z using Submodule.Quotient.induction_on with
      | _ m =>
        change (Submodule.Quotient.mk (e (a • m)) : QuotSMulTop (φ x) N) =
          φ a • (Submodule.Quotient.mk (e m) : QuotSMulTop (φ x) N)
        rw [hsmul]
        rfl

private lemma ker_evalZero_eq_span_X0 (r : ℕ) :
    RingHom.ker (𝓊 (R := ℚ)
      (Fin.cases (0 : MvPolynomial (Fin r) ℚ) 𝒦)).toRingHom =
    Ideal.span {𝒦 (0 : Fin (r + 1))} := by
  let ev : MvPolynomial (Fin (r + 1)) ℚ →ₐ[ℚ] MvPolynomial (Fin r) ℚ := 𝓊 (Fin.cases (0 : MvPolynomial (Fin r) ℚ) 𝒦)
  apply le_antisymm
  · intro p hp
    have hsub : ∀ q : MvPolynomial (Fin (r + 1)) ℚ,
        q - 𝔯 Fin.succ (ev q) ∈ Ideal.span {𝒦 (0 : Fin (r + 1))} := by
      intro q
      induction q using 𝓸 with
      | C c =>
        simp only [ev, 𝕨, 𝕦, rename_C, sub_self]
        exact Submodule.zero_mem _
      | add p₁ p₂ h₁ h₂ =>
        have : p₁ + p₂ - rename Fin.succ (ev (p₁ + p₂)) =
            (p₁ - rename Fin.succ (ev p₁)) + (p₂ - rename Fin.succ (ev p₂)) := by
          simp only [map_add]; ring
        rw [this]; exact Ideal.add_mem _ h₁ h₂
      | mul_X p₁ i h₁ =>
        refine Fin.cases ?_ ?_ i
        · simp only [ev, map_mul, 𝕧, Fin.cases_zero, mul_zero, map_zero, sub_zero]
          exact Ideal.mul_mem_left _ p₁ (Ideal.subset_span (𝕒 _))
        · intro j
          have hev_j : rename Fin.succ (ev (p₁ * X j.succ)) =
              rename Fin.succ (ev p₁) * X j.succ := by
            simp [ev, map_mul, rename_X]
          have : p₁ * X j.succ - rename Fin.succ (ev (p₁ * X j.succ)) =
              (p₁ - rename Fin.succ (ev p₁)) * X j.succ := by
            rw [hev_j]; ring
          rw [this]; exact Ideal.mul_mem_right _ _ h₁
    have hp0 : ev p = 0 := hp
    simpa [hp0] using hsub p
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simp

lemma isWeaklyRegular_mvPolynomial_X :
    ∀ r : ℕ, RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin r) ℚ)
      (𝔸 (𝒦 : Fin r → MvPolynomial (Fin r) ℚ)) := by
  intro r
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [č, isWeaklyRegular_cons_iff]
    refine ⟨?_, ?_⟩
    · intro p q h
      exact mul_left_cancel₀ (𝕩 (0 : Fin (r + 1))) h
    · let ev : MvPolynomial (Fin (r + 1)) ℚ →+* MvPolynomial (Fin r) ℚ :=
        (𝓊 (R := ℚ)
          (Fin.cases (0 : MvPolynomial (Fin r) ℚ) 𝒦)).toRingHom
      have hev_surj : 𝓽 ev := fun q => by
        refine ⟨𝔯 Fin.succ q, ?_⟩
        induction q using 𝓸 with
        | C c => simp [ev]
        | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
        | mul_X p₁ j h₁ =>
          rw [map_mul, rename_X, map_mul, h₁]
          simp [ev]
      have hker : RingHom.ker ev =
          (𝒦 (0 : Fin (r + 1)) : MvPolynomial (Fin (r + 1)) ℚ) •
            (⊤ : Submodule (MvPolynomial (Fin (r + 1)) ℚ) (MvPolynomial (Fin (r + 1)) ℚ)) := by
        rw [ker_evalZero_eq_span_X0]
        ext p
        rw [Ideal.mem_span_singleton]
        constructor
        · rintro ⟨q, rfl⟩
          exact Submodule.smul_mem_pointwise_smul q _ ⊤ trivial
        · intro hp
          rcases (Submodule.mem_smul_pointwise_iff_exists p (𝒦 (0 : Fin (r + 1)))
            (⊤ : Submodule (MvPolynomial (Fin (r + 1)) ℚ) (MvPolynomial (Fin (r + 1)) ℚ))).mp hp with ⟨q, _, rfl⟩
          exact ⟨q, rfl⟩
      let e1 : QuotSMulTop (𝒦 (0 : Fin (r + 1))) (MvPolynomial (Fin (r + 1)) ℚ) ≃+*
          MvPolynomial (Fin r) ℚ :=
        (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hev_surj)
      have hmap_list : (𝔸 (fun i : Fin r => 𝒦 i.succ :
          Fin r → MvPolynomial (Fin (r + 1)) ℚ)).map ev = 𝔸 (𝒦 : Fin r → MvPolynomial (Fin r) ℚ) := by
        rw [đ]
        congr 1; ext i; simp [ev]
      apply isWeaklyRegular_of_addEquiv ev _ e1.toAddEquiv _ (hmap_list.symm ▸ ih)
      intro a z
      induction z using Submodule.Quotient.induction_on with
      | _ b =>
        change e1 (Ideal.Quotient.mk _ (a * b)) = ev a * e1 (Ideal.Quotient.mk _ b)
        rw [map_mul, map_mul]
        congr 1

private lemma ker_constantCoeff_eq_irrelevant (r : ℕ) :
    RingHom.ker (𝔅 : MvPolynomial (Fin r) ℚ →+* ℚ) =
      Ideal.span (𝓍 (𝒦 : Fin r → MvPolynomial (Fin r) ℚ)) := by
  apply le_antisymm
  · intro p hp
    have hsub : ∀ q : MvPolynomial (Fin r) ℚ,
        q - C (constantCoeff q) ∈ Ideal.span (𝓍 (𝒦 : Fin r → MvPolynomial (Fin r) ℚ)) := by
      intro q
      induction q using 𝓸 with
      | C c => simp
      | add p₁ p₂ h₁ h₂ =>
        have : p₁ + p₂ - C (constantCoeff (p₁ + p₂)) =
            (p₁ - C (constantCoeff p₁)) + (p₂ - C (constantCoeff p₂)) := by
          simp only [map_add]; ring
        rw [this]; exact Ideal.add_mem _ h₁ h₂
      | mul_X p₁ j _ =>
        simp only [map_mul, constantCoeff_X, mul_zero, map_zero, sub_zero]
        exact Ideal.mul_mem_left _ p₁ (Ideal.subset_span ⟨j, rfl⟩)
    have hp0 : constantCoeff p = 0 := hp
    simpa [hp0] using hsub p
  · rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; simp [RingHom.mem_ker]

lemma exists_regular_seq_localization_at_irrelevant (r : ℕ)
    (m : Ideal (MvPolynomial (Fin r) ℚ))
    (hm_eq : m = Ideal.span (𝓍 (𝒦 : Fin r → MvPolynomial (Fin r) ℚ)))
    [m.IsPrime] :
    ∃ xs : List (Localization.AtPrime m),
      xs.length = r ∧
      (∀ x ∈ xs, x ∈ maximalIdeal (Localization.AtPrime m)) ∧
      RingTheory.Sequence.IsRegular (Localization.AtPrime m) xs := by
  let S := MvPolynomial (Fin r) ℚ
  let xs : List (Localization.AtPrime m) :=
    (𝔸 (𝒦 : Fin r → S)).map (algebraMap S (Localization.AtPrime m))
  refine ⟨xs, by simp [xs], ?_, ?_⟩
  · intro x hx
    rcases Ď.mp hx with ⟨y, hy, rfl⟩
    rcases 𝕝.mp hy with ⟨i, rfl⟩
    have hXm : 𝒦 i ∈ m := by rw [hm_eq]; exact Ideal.subset_span ⟨i, rfl⟩
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m (Localization.AtPrime m)]
    exact Ideal.mem_map_of_mem _ hXm
  · exact (isWeaklyRegular_mvPolynomial_X r).isRegular_of_isLocalization_of_mem
      (Localization.AtPrime m) m (fun y hy => by
        rcases 𝕝.mp hy with ⟨i, rfl⟩
        rw [hm_eq]; exact Ideal.subset_span ⟨i, rfl⟩)

/-! ### Piece 2 & 3: Local-to-global for weighted-homogeneous ideals -/

def IsWHomogIdeal {σ : Type*} (w : σ → ℕ) (I : Ideal (MvPolynomial σ ℚ)) : Prop :=
  ∀ p ∈ I, ∀ d : ℕ, weightedHomogeneousComponent w d p ∈ I

private lemma whomog_comp_mul {σ : Type*} (w : σ → ℕ) (f g : MvPolynomial σ ℚ) (d : ℕ) :
    weightedHomogeneousComponent w d (f * g) =
      ∑ x ∈ 𝒭 d,
        weightedHomogeneousComponent w x.1 f * weightedHomogeneousComponent w x.2 g := by
  classical
  ext e
  rw [coeff_weightedHomogeneousComponent]
  simp only [coeff_sum, coeff_mul]
  by_cases he : Finsupp.weight w e = d
  · rw [if_pos he]
    have hswap :
        ∑ x ∈ 𝒭 d,
          ∑ a ∈ 𝒭 e,
            coeff a.1 (weightedHomogeneousComponent w x.1 f) *
              coeff a.2 (weightedHomogeneousComponent w x.2 g) =
        ∑ a ∈ 𝒭 e,
          ∑ x ∈ 𝒭 d,
            coeff a.1 (weightedHomogeneousComponent w x.1 f) *
              coeff a.2 (weightedHomogeneousComponent w x.2 g) := 𝕑
    rw [hswap]
    refine 𝓃 rfl fun a ha => ?_
    rw [𝒧] at ha
    have hsum_w : Finsupp.weight w a.1 + Finsupp.weight w a.2 = d := by
      rw [← map_add, ha, he]
    rw [𝓺 (Finsupp.weight w a.1, Finsupp.weight w a.2)]
    · simp [coeff_weightedHomogeneousComponent]
    · intro x hx hne
      rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
      split_ifs with h1 h2
      · exfalso; exact hne (Prod.ext h1.symm h2.symm)
      · ring
      · ring
      · ring
    · intro hnot
      exfalso; exact hnot (𝒧.mpr hsum_w)
  · rw [if_neg he]
    symm
    refine 𝓵 fun x hx => 𝓵 fun a ha => ?_
    rw [𝒧] at hx ha
    rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
    split_ifs with h1 h2
    · exfalso; apply he; rw [← ha, map_add, h1, h2, hx]
    · ring
    · ring
    · ring

private lemma whomog_comp_zero_eq_C {r : ℕ} (b : Fin r → ℕ) (hb : ∀ j, 0 < b j)
    (s : MvPolynomial (Fin r) ℚ) :
    weightedHomogeneousComponent b 0 s = C (constantCoeff s) := by
  ext e
  rw [coeff_weightedHomogeneousComponent, coeff_C]
  by_cases he : e = 0
  · subst he; simp [constantCoeff_eq]
  · have hpos : 0 < Finsupp.weight b e := by
      have hne : e.support.Nonempty := Finsupp.support_nonempty_iff.mpr he
      rcases hne with ⟨j, hj⟩
      have h1 : 0 < e j * b j := 𝔖 (𝒽 (Finsupp.mem_support_iff.mp hj)) (hb j)
      have h2 : e j * b j ≤ ∑ k ∈ e.support, e k * b k := 𝓻 (f := fun k => e k * b k) (fun k _ => 𝓢 _) hj
      rw [Finsupp.weight_apply, Finsupp.sum]
      simp only [smul_eq_mul]
      omega
    rw [if_neg (Nat.ne_of_gt hpos), if_neg (Ne.symm he)]

lemma local_to_global_isSMulRegular {r : ℕ} (b : Fin r → ℕ) (hb : ∀ j, 0 < b j)
    (I : Ideal (MvPolynomial (Fin r) ℚ)) (hI : IsWHomogIdeal b I)
    (g0 : MvPolynomial (Fin r) ℚ)
    (m : Ideal (MvPolynomial (Fin r) ℚ))
    (hm_eq : m = Ideal.span (𝓍 (𝒦 : Fin r → MvPolynomial (Fin r) ℚ)))
    [hmP : m.IsPrime]
    (hreg : IsSMulRegular
      (Localization.AtPrime m ⧸ Ideal.map (algebraMap (MvPolynomial (Fin r) ℚ) (Localization.AtPrime m)) I)
      (algebraMap (MvPolynomial (Fin r) ℚ) (Localization.AtPrime m) g0)) :
    IsSMulRegular (MvPolynomial (Fin r) ℚ ⧸ I) g0 := by
  let S := MvPolynomial (Fin r) ℚ
  let R := Localization.AtPrime m
  let ι : S →+* R := algebraMap S R
  intro z₁ z₂ hz
  induction z₁ using Submodule.Quotient.induction_on with
  | _ p₁ =>
    induction z₂ using Submodule.Quotient.induction_on with
    | _ p₂ =>
      have hdiff : g0 * (p₁ - p₂) ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change Ideal.Quotient.mk I (g0 * (p₁ - p₂)) = 0
        rw [map_mul, map_sub, mul_sub, sub_eq_zero]
        exact hz
      suffices hmem : p₁ - p₂ ∈ I by
        exact (Ideal.Quotient.eq).mpr hmem
      set h := p₁ - p₂
      have hloc_zero : (ι g0) • Ideal.Quotient.mk (Ideal.map ι I) (ι h) = 0 := by
        change Ideal.Quotient.mk (Ideal.map ι I) (ι g0 * ι h) = 0
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem ι hdiff
      have hloc_h : Ideal.Quotient.mk (Ideal.map ι I) (ι h) = 0 :=
        hreg.right_eq_zero_of_smul hloc_zero
      have hmem_map : ι h ∈ Ideal.map ι I := Ideal.Quotient.eq_zero_iff_mem.mp hloc_h
      rcases (IsLocalization.mem_map_algebraMap_iff m.primeCompl R).mp hmem_map with ⟨⟨⟨y, hyI⟩, ⟨s, hs⟩⟩, hsy⟩
      -- s * h - y is killed by some t ∉ m, hence (t * s) * h = t * y ∈ I
      have hts_eq : ι (s * h - y) = 0 := by
        have hsy' : ι h * ι s = ι y := hsy
        rw [map_sub, map_mul, mul_comm (ι s) (ι h), hsy', sub_self]
      rcases (IsLocalization.map_eq_zero_iff m.primeCompl R _).mp hts_eq with ⟨⟨t, ht⟩, hts0⟩
      have hts_nmem : t * s ∉ m := m.primeCompl.mul_mem ht hs
      have hmul_I : (t * s) * h ∈ I := by
        have hEq : (t * s) * h = t * y := by
          have h0 : t * (s * h - y) = 0 := hts0
          rw [mul_sub, sub_eq_zero, ← mul_assoc] at h0
          exact h0
        rw [hEq]
        exact I.mul_mem_left t hyI
      set u := t * s
      have hu_cc : constantCoeff u ≠ 0 := by
        intro h0
        apply hts_nmem
        rw [hm_eq, ← ker_constantCoeff_eq_irrelevant r]
        exact h0
      have hcomp_I : ∀ d : ℕ, weightedHomogeneousComponent b d h ∈ I := by
        intro d
        induction d using 𝔿 with
        | h d ih =>
          have hcomp_mul : weightedHomogeneousComponent b d (u * h) ∈ I := hI (u * h) hmul_I d
          rw [whomog_comp_mul] at hcomp_mul
          have h0d : (0, d) ∈ 𝒭 d := 𝒧.mpr (zero_add d)
          rw [← 𝓇 _ _ h0d] at hcomp_mul
          have hrest : ∑ x ∈ (𝒭 d).erase (0, d),
              weightedHomogeneousComponent b x.1 u * weightedHomogeneousComponent b x.2 h ∈ I := by
            refine I.sum_mem fun x hx => ?_
            have hx_ne : x ≠ (0, d) := (𝔄.mp hx).1
            have hx_sum : x.1 + x.2 = d := 𝒧.mp (𝔄.mp hx).2
            have hx2_lt : x.2 < d := by
              by_contra hge
              have hx1 : x.1 = 0 := by omega
              have hx2 : x.2 = d := by omega
              exact hx_ne (Prod.ext hx1 hx2)
            exact I.mul_mem_left _ (ih x.2 hx2_lt)
          have hlead : weightedHomogeneousComponent b 0 u * weightedHomogeneousComponent b d h ∈ I := by
            have := I.sub_mem hcomp_mul hrest
            simpa using this
          rw [whomog_comp_zero_eq_C b hb u] at hlead
          have hinv := I.mul_mem_left (C (constantCoeff u)⁻¹) hlead
          have hsimp : C (constantCoeff u)⁻¹ * (C (constantCoeff u) * weightedHomogeneousComponent b d h) =
              weightedHomogeneousComponent b d h := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hu_cc, map_one, one_mul]
          rwa [hsimp] at hinv
      rw [← sum_weightedHomogeneousComponent b h]
      rw [finsum_eq_sum_of_support_subset _ (s := h.support.image (Finsupp.weight b))]
      · exact I.sum_mem fun d _ => hcomp_I d
      · intro d hd
        simp only [𝔶, ne_eq] at hd
        by_contra hnm; apply hd
        ext e; rw [coeff_weightedHomogeneousComponent, coeff_zero]
        split_ifs with hwe
        · by_contra hne
          exact hnm (𝒡.mpr ⟨e, 𝓛.mpr hne, hwe⟩)
        · rfl

/-! ### Piece 4: Graded Hilbert Series in PowerSeries ℚ -/

private lemma whomog_comp_mul_homog {r : ℕ} (b : Fin r → ℕ)
    {f : MvPolynomial (Fin r) ℚ} {a : ℕ} (hf : IsWeightedHomogeneous b f a)
    (v : MvPolynomial (Fin r) ℚ) (d : ℕ) :
    weightedHomogeneousComponent b d (f * v) =
      if a ≤ d then f * weightedHomogeneousComponent b (d - a) v else 0 := by
  rw [whomog_comp_mul]
  split_ifs with had
  · rw [𝓺 (a, d - a)]
    · rw [hf.weightedHomogeneousComponent_same]
    · intro x hx hne
      have hx_sum : x.1 + x.2 = d := 𝒧.mp hx
      have hx1_ne : x.1 ≠ a := fun h1 => hne (Prod.ext h1 (by omega))
      rw [hf.weightedHomogeneousComponent_ne x.1 hx1_ne, zero_mul]
    · intro hnot
      exfalso; exact hnot (𝒧.mpr (𝓚 had))
  · refine 𝓵 fun x hx => ?_
    have hx_sum : x.1 + x.2 = d := 𝒧.mp hx
    have hx1_ne : x.1 ≠ a := by omega
    rw [hf.weightedHomogeneousComponent_ne x.1 hx1_ne, zero_mul]

private lemma finrank_piece_step {r : ℕ} (b : Fin r → ℕ) (hb : ∀ j, 0 < b j)
    (I J : Ideal (MvPolynomial (Fin r) ℚ)) (hI : IsWHomogIdeal b I)
    (f : MvPolynomial (Fin r) ℚ) (a : ℕ) (hf : IsWeightedHomogeneous b f a)
    (hJ : J = I ⊔ Ideal.span {f})
    (hreg : IsSMulRegular (MvPolynomial (Fin r) ℚ ⧸ I) f) (d : ℕ) :
    let PI (n : ℕ) := Submodule.map ((Submodule.mkQ I).restrictScalars ℚ) (weightedHomogeneousSubmodule ℚ b n)
    let PJ (n : ℕ) := Submodule.map ((Submodule.mkQ J).restrictScalars ℚ) (weightedHomogeneousSubmodule ℚ b n)
    Module.finrank ℚ (PJ d) + (if a ≤ d then Module.finrank ℚ (PI (d - a)) else 0) =
      Module.finrank ℚ (PI d) := by
  subst hJ
  intro PI PJ
  have hfin_w : ∀ n, Module.Finite ℚ (weightedHomogeneousSubmodule ℚ b n) := fun n =>
    Module.Finite.iff_fg.mpr (weightedHomogeneousSubmodule_fg ℚ b (fun j => (hb j).ne') n)
  have hfin_PI : ∀ n, Module.Finite ℚ (PI n) := fun n => Module.Finite.map _ _
  have hfin_PJ : Module.Finite ℚ (PJ d) := Module.Finite.map _ _
  let qmap : (MvPolynomial (Fin r) ℚ ⧸ I) →ₗ[ℚ] (MvPolynomial (Fin r) ℚ ⧸ (I ⊔ Ideal.span {f})) :=
    (Submodule.factor (le_sup_left : I ≤ I ⊔ Ideal.span {f})).restrictScalars ℚ
  let φ : PI d →ₗ[ℚ] PJ d :=
    { toFun := fun x => ⟨qmap x.1, by
        rcases x.2 with ⟨g, hg, hgx⟩
        refine ⟨g, hg, ?_⟩
        rw [← hgx]; rfl⟩
      map_add' := fun x y => Subtype.ext (qmap.map_add x.1 y.1)
      map_smul' := fun c x => Subtype.ext (qmap.map_smul c x.1) }
  have hφ_surj : 𝓽 φ := by
    rintro ⟨y, ⟨g, hg, rfl⟩⟩
    exact ⟨⟨(Submodule.mkQ I) g, ⟨g, hg, rfl⟩⟩, Subtype.ext rfl⟩
  have hrange_φ : Module.finrank ℚ (LinearMap.range φ) = Module.finrank ℚ (PJ d) := by
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top]
  have hrank_null := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange_φ] at hrank_null
  split_ifs with had
  · let μ : PI (d - a) →ₗ[ℚ] PI d :=
      { toFun := fun x => ⟨f • x.1, by
          rcases x.2 with ⟨g, hg, hgx⟩
          refine ⟨f * g, ?_, ?_⟩
          · change f * g ∈ weightedHomogeneousSubmodule ℚ b d
            rw [mem_weightedHomogeneousSubmodule]
            have hg' : IsWeightedHomogeneous b g (d - a) :=
              (mem_weightedHomogeneousSubmodule ℚ b (d - a) g).mp hg
            have hmul := hf.mul hg'
            rwa [𝓚 had] at hmul
          · rw [← hgx]; rfl⟩
        map_add' := fun x y => Subtype.ext (smul_add f x.1 y.1)
        map_smul' := fun c x => Subtype.ext (by
          change f • (c • x.1) = c • (f • x.1)
          exact smul_comm f c x.1) }
    have hμ_inj : 𝔟 μ := fun x y h => by
      apply Subtype.ext
      exact hreg (congrArg Subtype.val h)
    have hker_eq : LinearMap.ker φ = LinearMap.range μ := by
      ext ⟨x, hx⟩
      rcases hx with ⟨g, hg, hgx⟩
      simp only [LinearMap.mem_ker, LinearMap.mem_range]
      constructor
      · intro h0
        have hq0 : Ideal.Quotient.mk (I ⊔ Ideal.span {f}) g = 0 := by
          have h1 : qmap x = 0 := congrArg Subtype.val h0
          rw [← hgx] at h1
          exact h1
        have hgJ : g ∈ I ⊔ Ideal.span {f} := Ideal.Quotient.eq_zero_iff_mem.mp hq0
        rcases Submodule.mem_sup.mp hgJ with ⟨u, huI, w, hw, huw⟩
        rcases Ideal.mem_span_singleton.mp hw with ⟨v, rfl⟩
        have hgd : weightedHomogeneousComponent b d g = g :=
          ((mem_weightedHomogeneousSubmodule ℚ b d g).mp hg).weightedHomogeneousComponent_same
        have hcomp : g = weightedHomogeneousComponent b d u +
            f * weightedHomogeneousComponent b (d - a) v := by
          rw [← hgd, ← huw, map_add, whomog_comp_mul_homog b hf v d, if_pos had]
        refine ⟨⟨(Submodule.mkQ I) (weightedHomogeneousComponent b (d - a) v),
          ⟨_, weightedHomogeneousComponent_mem _ _ _, rfl⟩⟩, Subtype.ext ?_⟩
        change f • Ideal.Quotient.mk I (weightedHomogeneousComponent b (d - a) v) = x
        rw [← hgx]
        change Ideal.Quotient.mk I (f * weightedHomogeneousComponent b (d - a) v) = Ideal.Quotient.mk I g
        rw [hcomp, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (hI u huI d), zero_add]
      · rintro ⟨⟨y, ⟨v, hv, hyv⟩⟩, hEq⟩
        apply Subtype.ext
        have hxEq : x = f • y := (congrArg Subtype.val hEq).symm
        change qmap x = 0
        rw [hxEq, ← hyv]
        change Ideal.Quotient.mk (I ⊔ Ideal.span {f}) (f * v) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact (le_sup_right : Ideal.span {f} ≤ I ⊔ Ideal.span {f})
          (Ideal.mul_mem_right v _ (Ideal.subset_span (𝕒 f)))
    have hker_dim : Module.finrank ℚ (LinearMap.ker φ) = Module.finrank ℚ (PI (d - a)) := by
      rw [hker_eq]
      exact LinearMap.finrank_range_of_inj hμ_inj
    rw [hker_dim] at hrank_null
    exact hrank_null
  · have hker_bot : LinearMap.ker φ = ⊥ := by
      rw [eq_bot_iff]
      rintro ⟨x, hx⟩ h0
      rcases hx with ⟨g, hg, hgx⟩
      rw [Submodule.mem_bot]
      apply Subtype.ext
      have hq0 : Ideal.Quotient.mk (I ⊔ Ideal.span {f}) g = 0 := by
        have h1 : qmap x = 0 := congrArg Subtype.val h0
        rw [← hgx] at h1
        exact h1
      have hgJ : g ∈ I ⊔ Ideal.span {f} := Ideal.Quotient.eq_zero_iff_mem.mp hq0
      rcases Submodule.mem_sup.mp hgJ with ⟨u, huI, w, hw, huw⟩
      rcases Ideal.mem_span_singleton.mp hw with ⟨v, rfl⟩
      have hgd : weightedHomogeneousComponent b d g = g :=
        ((mem_weightedHomogeneousSubmodule ℚ b d g).mp hg).weightedHomogeneousComponent_same
      have hcomp : g = weightedHomogeneousComponent b d u := by
        rw [← hgd, ← huw, map_add, whomog_comp_mul_homog b hf v d, if_neg had, add_zero]
      change x = 0
      rw [← hgx]
      change Ideal.Quotient.mk I g = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, hcomp]
      exact hI u huI d
    rw [hker_bot, finrank_bot, add_zero] at hrank_null
    simpa using hrank_null

private lemma finite_weight_eq {r : ℕ} (b : Fin r → ℕ) (hb : ∀ j, 0 < b j) (d : ℕ) :
    𝔐 {e : Fin r →₀ ℕ | Finsupp.weight b e = d} := by
  refine 𝕫 (s := (DFunLike.coe ⁻¹' Set.pi 𝕹 fun _ : Fin r => Set.Iic d)) ?_ ?_
  · have hbij : 𝔐 (Set.pi 𝕹 fun _ : Fin r => Set.Iic d) := 𝕬 fun _ => Set.finite_Iic d
    exact hbij.preimage (fun e₁ _ e₂ _ h => Finsupp.ext (congrFun h))
  · intro e he j _
    change e j ≤ d
    have he' : Finsupp.weight b e = d := he
    have h1 : e j * b j ≤ Finsupp.weight b e := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      by_cases hj : j ∈ e.support
      · exact 𝓻 (f := fun k => e k * b k) (fun k _ => 𝓢 _) hj
      · have h0 : e j = 0 := Finsupp.notMem_support_iff.mp hj
        simp [h0]
    have h2 : e j ≤ e j * b j := 𝓲 (e j) (hb j)
    omega

private lemma finrank_weightedHomogeneousSubmodule {r : ℕ} (b : Fin r → ℕ) (hb : ∀ j, 0 < b j) (d : ℕ) :
    Module.finrank ℚ (weightedHomogeneousSubmodule ℚ b d) = 𝓘 {e : Fin r →₀ ℕ | Finsupp.weight b e = d} := by
  let s : Set (Fin r →₀ ℕ) := {e : Fin r →₀ ℕ | Finsupp.weight b e = d}
  have : Finite s := (finite_weight_eq b hb d).to_subtype
  let _ : Fintype s := 𝔃 s
  let e : weightedHomogeneousSubmodule ℚ b d ≃ₗ[ℚ] (s → ℚ) :=
    { toFun := fun p x => 𝕥 x.1 p.1
      invFun := fun f => ⟨∑ x : s, 𝕣 x.1 (f x), by
        rw [mem_weightedHomogeneousSubmodule]
        refine IsWeightedHomogeneous.sum _ _ _ fun x _ => ?_
        exact isWeightedHomogeneous_monomial b x.1 (f x) x.2⟩
      left_inv := fun p => by
        apply Subtype.ext
        ext m
        rw [𝔭]
        simp only [𝔥]
        by_cases hm : Finsupp.weight b m = d
        · rw [𝓺 ⟨m, hm⟩]
          · simp
          · intro x _ hne
            have : x.1 ≠ m := fun h => hne (Subtype.ext h)
            simp [this]
          · intro hnot; exact absurd (𝒱 _) hnot
        · rw [𝓵]
          · symm
            by_contra hne
            exact hm (((mem_weightedHomogeneousSubmodule _ _ _ _).mp p.2) hne)
          · intro x _
            have : x.1 ≠ m := fun h => hm (h ▸ x.2)
            simp [this]
      right_inv := fun f => by
        ext x
        dsimp only
        rw [𝔭]
        simp only [𝔥]
        rw [𝓺 x]
        · simp
        · intro y _ hne
          have : y.1 ≠ x.1 := fun h => hne (Subtype.ext h)
          simp [this]
        · intro hnot; exact absurd (𝒱 _) hnot
      map_add' := fun p q => by ext x; simp
      map_smul' := fun c p => by ext x; simp }
  rw [LinearEquiv.finrank_eq e, Module.finrank_fintype_fun_eq_card, 𝓡]

private lemma powerSeries_div_mul_one_sub_X_pow (c : ℕ) (hc : 0 < c) :
    PowerSeries.mk (fun d : ℕ => if c ∣ d then (1 : ℚ) else 0) *
      (1 - PowerSeries.X ^ c) = 1 := by
  ext d
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  have hmul : PowerSeries.coeff d
      (PowerSeries.mk (fun n : ℕ => if c ∣ n then (1 : ℚ) else 0) * PowerSeries.X ^ c) =
      if c ≤ d then (if c ∣ d - c then (1 : ℚ) else 0) else 0 := by
    rw [mul_comm, PowerSeries.coeff_X_pow_mul']
    by_cases hcd : c ≤ d
    · rw [if_pos hcd, if_pos hcd, PowerSeries.coeff_mk]
    · rw [if_neg hcd, if_neg hcd]
  rw [hmul]
  by_cases hd0 : d = 0
  · subst hd0
    have hnot : ¬ c ≤ 0 := by omega
    simp [hnot]
  · rw [if_neg hd0]
    by_cases hcd : c ≤ d
    · rw [if_pos hcd]
      have hiff : c ∣ d ↔ c ∣ d - c := by
        constructor
        · rintro ⟨q, hq⟩
          refine ⟨q - 1, ?_⟩
          have : 1 ≤ q := by
            rcases q with _ | q
            · omega
            · omega
          rw [𝔚, mul_one, hq]
        · rintro ⟨q, hq⟩
          refine ⟨q + 1, ?_⟩
          rw [mul_add, mul_one, ← hq, 𝓆 hcd]
      by_cases hdvd : c ∣ d
      · rw [if_pos hdvd, if_pos (hiff.mp hdvd), sub_self]
      · rw [if_neg hdvd, if_neg (mt hiff.mpr hdvd), sub_self]
    · rw [if_neg hcd]
      have hndvd : ¬ c ∣ d := fun ⟨q, hq⟩ => by
        rcases q with _ | q
        · omega
        · have : c ≤ c * (q + 1) := 𝓲 c (Nat.succ_pos q)
          omega
      rw [if_neg hndvd, sub_zero]

private lemma powerSeries_weight_count_mul_prod :
    ∀ (r : ℕ) (b : Fin r → ℕ), (∀ j, 0 < b j) →
      PowerSeries.mk (fun d : ℕ => (𝓘 {e : Fin r →₀ ℕ | Finsupp.weight b e = d} : ℚ)) *
        ∏ j : Fin r, (1 - PowerSeries.X ^ b j) = 1 := by
  intro r
  induction r with
  | zero =>
    intro b _
    rw [𝖄, 𝖌, mul_one]
    ext d
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hd : d = 0
    · subst hd
      have hcard : 𝓘 {e : Fin 0 →₀ ℕ | Finsupp.weight b e = 0} = 1 := by
        let _ : Unique {e : Fin 0 →₀ ℕ | Finsupp.weight b e = 0} :=
          { default := ⟨0, by simp⟩
            uniq := fun ⟨e, _⟩ => Subtype.ext (Finsupp.ext fun i => Fin.elim0 i) }
        exact Nat.card_unique
      rw [hcard]; simp
    · have hempty : IsEmpty {e : Fin 0 →₀ ℕ | Finsupp.weight b e = d} :=
        ⟨fun ⟨e, he⟩ => by
          have h0 : e = 0 := Finsupp.ext fun i => Fin.elim0 i
          have he' : Finsupp.weight b e = d := he
          rw [h0, map_zero] at he'
          exact hd he'.symm⟩
      have hcard0 : 𝓘 {e : Fin 0 →₀ ℕ | Finsupp.weight b e = d} = 0 := by
        let _ : Fintype {e : Fin 0 →₀ ℕ | Finsupp.weight b e = d} := 𝕽
        rw [𝓡, 𝕾]
      rw [if_neg hd, hcard0]; simp
  | succ r ih =>
    intro b hb
    let b' : Fin r → ℕ := fun j => b j.succ
    have hb' : ∀ j, 0 < b' j := fun j => hb j.succ
    have hsplit : PowerSeries.mk (fun d : ℕ =>
        (𝓘 {e : Fin (r + 1) →₀ ℕ | Finsupp.weight b e = d} : ℚ)) =
      PowerSeries.mk (fun d : ℕ => if b 0 ∣ d then (1 : ℚ) else 0) *
        PowerSeries.mk (fun d : ℕ =>
          (𝓘 {e : Fin r →₀ ℕ | Finsupp.weight b' e = d} : ℚ)) := by
      ext d
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
      simp only [PowerSeries.coeff_mk]
      let S := {e : Fin (r + 1) →₀ ℕ | Finsupp.weight b e = d}
      have hfinS : Finite S := (finite_weight_eq b hb d).to_subtype
      let _ : Fintype S := 𝔃 S
      have hcardS : (𝓘 S : ℚ) = ∑ x ∈ 𝒭 d,
          (if b 0 ∣ x.1 then (1 : ℚ) else 0) *
            (𝓘 {e : Fin r →₀ ℕ | Finsupp.weight b' e = x.2} : ℚ) := by
        -- Partition S by x.1 = e 0 * b 0
        have hpart : S.ncard = ∑ x ∈ 𝒭 d,
            (if b 0 ∣ x.1 then 𝓘 {e : Fin r →₀ ℕ | Finsupp.weight b' e = x.2} else 0) := by
          let _ : ∀ x : ℕ × ℕ, Fintype {e : Fin r →₀ ℕ | Finsupp.weight b' e = x.2} := fun x =>
            @𝔃 _ (finite_weight_eq b' hb' x.2).to_subtype
          rw [Set.ncard_eq_toFinset_card S (finite_weight_eq b hb d)]
          let fiber (x : ℕ × ℕ) : Finset (Fin (r + 1) →₀ ℕ) :=
            (finite_weight_eq b hb d).toFinset.filter fun e => e 0 * b 0 = x.1
          have hdisj : (𝒭 d : Set (ℕ × ℕ)).PairwiseDisjoint fiber := by
            intro x hx y hy hxy
            change Disjoint (fiber x) (fiber y)
            rw [𝒥]
            intro e he1 he2
            simp only [fiber, 𝒜] at he1 he2
            have hx1 : x.1 = y.1 := he1.2.symm.trans he2.2
            have hx_s : x.1 + x.2 = d := 𝒧.mp hx
            have hy_s : y.1 + y.2 = d := 𝒧.mp hy
            exact hxy (Prod.ext hx1 (by omega))
          have hbiU : (finite_weight_eq b hb d).toFinset = (𝒭 d).biUnion fiber := by
            ext e
            simp only [𝒵, fiber, 𝒜, 𝔎, 𝒧]
            constructor
            · intro he
              have hle : e 0 * b 0 ≤ d := by
                have h1 : e 0 * b 0 ≤ Finsupp.weight b e := by
                  rw [Finsupp.weight_apply, Finsupp.sum]
                  by_cases h0 : (0 : Fin (r + 1)) ∈ e.support
                  · exact 𝓻 (f := fun k => e k * b k) (fun k _ => 𝓢 _) h0
                  · simp [Finsupp.notMem_support_iff.mp h0]
                have he' : Finsupp.weight b e = d := he
                omega
              exact ⟨(e 0 * b 0, d - e 0 * b 0), 𝓚 hle, he, rfl⟩
            · rintro ⟨x, _, he, _⟩; exact he
          rw [hbiU, 𝒶 hdisj]
          refine 𝓃 rfl fun x hx => ?_
          have hx_sum : x.1 + x.2 = d := 𝒧.mp hx
          split_ifs with hdvd
          · rcases hdvd with ⟨q, hq⟩
            rw [𝓡]
            symm
            refine 𝔆 (s := 𝒹) (t := fiber x)
              (fun e' _ => Finsupp.equivFunOnFinite.symm (Fin.cases q (fun j => e'.1 j))) ?_ ?_ ?_
            · intro e' _
              simp only [fiber, 𝒜, 𝔎, 𝔗]
              have h0val : (Finsupp.equivFunOnFinite.symm (Fin.cases q (fun j => e'.1 j))) 0 = q := by
                simp
              have hw : Finsupp.weight b (Finsupp.equivFunOnFinite.symm (Fin.cases q (fun j => e'.1 j))) =
                  q * b 0 + Finsupp.weight b' e'.1 := by
                rw [Finsupp.weight_apply, Finsupp.weight_apply,
                  Finsupp.sum_fintype _ _ (fun _ => by simp),
                  Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_succ]
                simp [b']
              refine ⟨?_, ?_⟩
              · rw [hw, mul_comm q (b 0), ← hq, e'.2, hx_sum]
              · rw [h0val, mul_comm, ← hq]
            · intro e₁ _ e₂ _ hEq
              apply Subtype.ext; ext j
              have := congrArg (fun f : Fin (r + 1) →₀ ℕ => f j.succ) hEq
              simpa using this
            · intro e he
              simp only [fiber, 𝒜, 𝔎, 𝔗] at he
              have he0 : e 0 = q := by
                have hmul : e 0 * b 0 = q * b 0 := by rw [he.2, hq, mul_comm]
                exact 𝔔 (hb 0) hmul
              let e' : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => e j.succ)
              have hw' : Finsupp.weight b' e' = x.2 := by
                have hw : Finsupp.weight b e = e 0 * b 0 + Finsupp.weight b' e' := by
                  rw [Finsupp.weight_apply, Finsupp.weight_apply,
                    Finsupp.sum_fintype _ _ (fun _ => by simp),
                    Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_succ]
                  simp [b', e']
                omega
              refine ⟨⟨e', hw'⟩, 𝒱 _, ?_⟩
              ext i
              refine Fin.cases ?_ ?_ i
              · simp [he0]
              · intro j; simp [e']
          · rw [𝖞, 𝖖]
            intro e he
            simp only [fiber, 𝒜] at he
            exact hdvd ⟨e 0, by rw [← he.2, mul_comm]⟩
        have hnc : 𝓘        S = S.ncard := (Set.ncard_def S).symm
        rw [hnc, hpart, Nat.cast_sum]
        refine 𝓃 rfl fun x _ => ?_
        split_ifs <;> simp
      exact hcardS
    rw [hsplit, Fin.prod_univ_succ]
    calc (PowerSeries.mk (fun d : ℕ => if b 0 ∣ d then (1 : ℚ) else 0) *
            PowerSeries.mk (fun d : ℕ => (𝓘 {e : Fin r →₀ ℕ | Finsupp.weight b' e = d} : ℚ))) *
            ((1 - PowerSeries.X ^ b 0) * ∏ i : Fin r, (1 - PowerSeries.X ^ b' i))
        = (PowerSeries.mk (fun d : ℕ => if b 0 ∣ d then (1 : ℚ) else 0) * (1 - PowerSeries.X ^ b 0)) *
          (PowerSeries.mk (fun d : ℕ => (𝓘 {e : Fin r →₀ ℕ | Finsupp.weight b' e = d} : ℚ)) *
            ∏ i : Fin r, (1 - PowerSeries.X ^ b' i)) := by ring
      _ = 1 * 1 := by rw [powerSeries_div_mul_one_sub_X_pow (b 0) (hb 0), ih b' hb']
      _ = 1 := one_mul 1

lemma gly_positivity_of_regular_seq {r : ℕ} (a b : Fin r → ℕ)
    (hb : ∀ j, 0 < b j)
    (f : Fin r → MvPolynomial (Fin r) ℚ)
    (hf_hom : ∀ i, IsWeightedHomogeneous b (f i) (a i))
    (hf_reg : ∀ k (hk : k < r),
      IsSMulRegular
        (MvPolynomial (Fin r) ℚ ⧸ Ideal.span { x : MvPolynomial (Fin r) ℚ | ∃ i : Fin r, i.1 < k ∧ f i = x })
        (f ⟨k, hk⟩))
    (P : ℚ[X])
    (hP : P * ∏ j : Fin r, (1 - 𝓫 ^ b j) = ∏ i : Fin r, (1 - 𝓫 ^ a i)) :
    ∀ d : ℕ, 0 ≤ P.coeff d := by
  let S := MvPolynomial (Fin r) ℚ
  let Iof (k : ℕ) : Ideal S := Ideal.span { x : S | ∃ i : Fin r, i.1 < k ∧ f i = x }
  let piece (k d : ℕ) : Submodule ℚ (S ⧸ Iof k) :=
    Submodule.map ((Submodule.mkQ (Iof k)).restrictScalars ℚ) (weightedHomogeneousSubmodule ℚ b d)
  let H (k : ℕ) : PowerSeries ℚ := PowerSeries.mk fun d => (Module.finrank ℚ (piece k d) : ℚ)
  have hI_hom : ∀ k, IsWHomogIdeal b (Iof k) := by
    intro k p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨i, hik, rfl⟩ d
      by_cases hda : d = a i
      · rw [hda, (hf_hom i).weightedHomogeneousComponent_same]
        exact Ideal.subset_span ⟨i, hik, rfl⟩
      · rw [(hf_hom i).weightedHomogeneousComponent_ne d hda]
        exact Submodule.zero_mem _
    · intro d; simp
    · intro x y _ _ hx hy d; rw [map_add]; exact Ideal.add_mem _ (hx d) (hy d)
    · intro c x _ hx d
      rw [smul_eq_mul, whomog_comp_mul]
      exact (Iof k).sum_mem fun y _ => Ideal.mul_mem_left _ _ (hx y.2)
  have hstep : ∀ k (hk : k < r), H (k + 1) = (1 - PowerSeries.X ^ a ⟨k, hk⟩) * H k := by
    intro k hk
    have hsup : Iof k ⊔ Ideal.span {f ⟨k, hk⟩} = Iof (k + 1) := by
      simp only [Iof, ← Ideal.span_union]
      congr 1; ext x
      simp only [𝔹, 𝔝]
      constructor
      · rintro (⟨i, hi, rfl⟩ | rfl)
        · exact ⟨i, by omega, rfl⟩
        · exact ⟨⟨k, hk⟩, by simp, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        by_cases hik : i.1 < k
        · exact Or.inl ⟨i, hik, rfl⟩
        · exact Or.inr (congrArg f (Fin.ext (show i.1 = k by omega)))
    ext d
    rw [PowerSeries.coeff_mk, sub_mul, one_mul, map_sub, PowerSeries.coeff_mk,
      PowerSeries.coeff_X_pow_mul']
    have hdim := finrank_piece_step b hb (Iof k) (Iof (k + 1)) (hI_hom k) (f ⟨k, hk⟩) (a ⟨k, hk⟩)
      (hf_hom ⟨k, hk⟩) hsup.symm (hf_reg k hk) d
    split_ifs with had
    · rw [PowerSeries.coeff_mk]
      have hcast : (Module.finrank ℚ (piece (k + 1) d) : ℚ) +
          (Module.finrank ℚ (piece k (d - a ⟨k, hk⟩)) : ℚ) =
          (Module.finrank ℚ (piece k d) : ℚ) := by
        exact_mod_cast (by simpa [had] using hdim)
      linarith
    · have hcast : (Module.finrank ℚ (piece (k + 1) d) : ℚ) = (Module.finrank ℚ (piece k d) : ℚ) := by
        exact_mod_cast (by simpa [had] using hdim)
      linarith
  have hind : ∀ k (hk : k ≤ r),
      H k = (∏ i : Fin k, (1 - PowerSeries.X ^ a ⟨i.1, lt_of_lt_of_le i.2 hk⟩)) * H 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hstep k (by omega), ih (by omega), Fin.prod_univ_castSucc]
      simp only [Fin.val_last, Fin.val_castSucc]
      ring
  have hHr : H r = (∏ i : Fin r, (1 - PowerSeries.X ^ a i)) * H 0 := by
    have := hind r le_rfl
    simpa using this
  have hH0 : H 0 = PowerSeries.mk (fun d => (𝓘 {e : Fin r →₀ ℕ | Finsupp.weight b e = d} : ℚ)) := by
    ext d
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have hbot : Iof 0 = ⊥ := by simp [Iof]
    have hinj : 𝔟                  ((Submodule.mkQ (Iof 0)).restrictScalars ℚ) := by
      intro x y h
      have h0 : x - y ∈ Iof 0 := (Submodule.Quotient.eq _).mp h
      rw [hbot] at h0
      exact sub_eq_zero.mp h0
    have hdim : Module.finrank ℚ (piece 0 d) = Module.finrank ℚ (weightedHomogeneousSubmodule ℚ b d) := by
      let e := LinearEquiv.ofInjective (((Submodule.mkQ (Iof 0)).restrictScalars ℚ).comp
        (weightedHomogeneousSubmodule ℚ b d).subtype) (hinj.comp Subtype.val_injective)
      have hrange : LinearMap.range (((Submodule.mkQ (Iof 0)).restrictScalars ℚ).comp
          (weightedHomogeneousSubmodule ℚ b d).subtype) = piece 0 d := by
        ext x
        simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
          Subtype.exists, piece, Submodule.mem_map]
        exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
      rw [← hrange, ← LinearEquiv.finrank_eq e]
    rw [hdim, finrank_weightedHomogeneousSubmodule b hb d]
  have hprod_ps : (P : PowerSeries ℚ) * ∏ j : Fin r, (1 - PowerSeries.X ^ b j) =
      ∏ i : Fin r, (1 - PowerSeries.X ^ a i) := by
    have hmap := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) hP
    simpa [map_mul, map_prod, map_sub, map_one, map_pow] using hmap
  have hHr_mul : H r * ∏ j : Fin r, (1 - PowerSeries.X ^ b j) =
      (P : PowerSeries ℚ) * ∏ j : Fin r, (1 - PowerSeries.X ^ b j) := by
    rw [hHr, mul_assoc, hH0, powerSeries_weight_count_mul_prod r b hb, mul_one, hprod_ps]
  have hden_unit : IsUnit (∏ j : Fin r, (1 - (PowerSeries.X : PowerSeries ℚ) ^ b j)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have h1 : PowerSeries.constantCoeff (∏ j : Fin r, (1 - (PowerSeries.X : PowerSeries ℚ) ^ b j)) = 1 := by
      rw [map_prod]
      refine 𝖋 fun j _ => ?_
      rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (hb j).ne', sub_zero]
    rw [h1]
    exact isUnit_one
  have hEq : H r = (P : PowerSeries ℚ) := hden_unit.mul_left_inj.mp hHr_mul
  intro d
  have hcd := congrArg (PowerSeries.coeff d) hEq
  rw [PowerSeries.coeff_mk, 𝕷] at hcd
  rw [← hcd]
  exact Nat.cast_nonneg _


lemma gly_positivity {r : ℕ} (a b : Fin r → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hhall : ∀ I : Finset (Fin r), I.Nonempty →
      I.card ≤ (𝒹.filter fun i : Fin r => M4A.inSemigroup (I.image b) (a i)).card)
    (P : ℚ[X])
    (hP : P * ∏ j : Fin r, (1 - 𝓫 ^ b j) = ∏ i : Fin r, (1 - 𝓫 ^ a i)) :
    ∀ d : ℕ, 0 ≤ P.coeff d := by
  let S := MvPolynomial (Fin r) ℚ
  obtain ⟨f, hf_hom, hf_zero⟩ := M4A.exists_homog_param_system a b hb hhall
  let m : Ideal S := Ideal.span (𝓍 (𝒦 : Fin r → S))
  have hmP : m.IsPrime := M4A.irrelevant_isPrime
  let R := Localization.AtPrime m
  let ι : S →+* R := algebraMap S R
  have hf_mem_m : ∀ i, f i ∈ m := by
    intro i
    have h0 : weightedHomogeneousComponent b 0 (f i) = 0 :=
      (hf_hom i).weightedHomogeneousComponent_ne 0 (ha i).ne
    have hcc : constantCoeff (f i) = 0 := by
      have h1 := whomog_comp_zero_eq_C b hb (f i)
      rw [h0] at h1
      have h2 := congrArg 𝔅 h1.symm
      simpa using h2
    have hker : f i ∈ RingHom.ker (𝔅 : S →+* ℚ) := hcc
    rwa [ker_constantCoeff_eq_irrelevant r] at hker
  have hf_mem : ∀ i, ι (f i) ∈ maximalIdeal R := by
    intro i
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m R]
    exact Ideal.mem_map_of_mem ι (hf_mem_m i)
  have hf_rad : ∀ Q : Ideal R, Q.IsPrime → Ideal.span (𝓍 (ι ∘ f)) ≤ Q → Q = maximalIdeal R := by
    intro Q hQP hspanQ
    let p : Ideal S := Ideal.comap ι Q
    have hpP : p.IsPrime := Ideal.comap_isPrime ι Q
    have hfp : Ideal.span (𝓍 f) ≤ p := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hspanQ (Ideal.subset_span ⟨i, rfl⟩)
    have hm_le_p : m ≤ p := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hf_zero p hpP hfp j
    have hp_le_m : p ≤ m := by
      intro s hs
      by_contra hsm
      have hu : IsUnit (ι s) := IsLocalization.map_units (M := m.primeCompl) R ⟨s, hsm⟩
      have h1 : (1 : R) ∈ Q := by
        rcases isUnit_iff_exists_inv.mp hu with ⟨v, hv⟩
        simpa [hv] using Q.mul_mem_right v hs
      exact hQP.ne_top (by rw [Ideal.eq_top_iff_one]; exact h1)
    have hpm : p = m := le_antisymm hp_le_m hm_le_p
    rw [← IsLocalization.map_under m.primeCompl R Q]
    change Ideal.map ι p = maximalIdeal R
    rw [hpm, IsLocalization.AtPrime.map_eq_maximalIdeal m R]
  have hdepth := exists_regular_seq_localization_at_irrelevant r m rfl
  have hreg_loc := M4B.isRegular_prefix_of_only_maximalPrime hdepth (ι ∘ f) hf_mem hf_rad
  have hreg_glob : ∀ k (hk : k < r),
      IsSMulRegular
        (S ⧸ Ideal.span { x : S | ∃ i : Fin r, i.1 < k ∧ f i = x }) (f ⟨k, hk⟩) := by
    intro k hk
    let Ik : Ideal S := Ideal.span { x : S | ∃ i : Fin r, i.1 < k ∧ f i = x }
    have hIk_hom : IsWHomogIdeal b Ik := by
      intro p hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨i, hik, rfl⟩ d
        by_cases hda : d = a i
        · rw [hda, (hf_hom i).weightedHomogeneousComponent_same]
          exact Ideal.subset_span ⟨i, hik, rfl⟩
        · rw [(hf_hom i).weightedHomogeneousComponent_ne d hda]
          exact Submodule.zero_mem _
      · intro d; simp
      · intro x y _ _ hx hy d; rw [map_add]; exact Ideal.add_mem _ (hx d) (hy d)
      · intro c x _ hx d
        rw [smul_eq_mul, whomog_comp_mul]
        exact Ik.sum_mem fun y _ => Ideal.mul_mem_left _ _ (hx y.2)
    have hmap_eq : Ideal.map ι Ik = Ideal.span { x : R | ∃ i : Fin r, i.1 < k ∧ (ι ∘ f) i = x } := by
      rw [Ideal.map_span]
      congr 1; ext y
      simp only [Set.mem_image, 𝔗, 𝕼]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨f i, ⟨i, hi, rfl⟩, rfl⟩
    have hloc_k := hreg_loc k hk
    rw [← hmap_eq] at hloc_k
    exact local_to_global_isSMulRegular b hb Ik hIk_hom (f ⟨k, hk⟩) m rfl hloc_k
  exact gly_positivity_of_regular_seq a b hb f hf_hom hreg_glob P hP

end M4C

open scoped Classical in
private lemma main_core :
    ∀ n k l : ℕ, k ≤ n → l ≤ n →
      ∀ P : Polynomial ℚ, OMA.S_arxiv_2502_06032.qBinom n l * P = OMA.S_arxiv_2502_06032.qBinom n k →
        ∀ i : ℕ, 0 ≤ P.coeff i := by
  intro n k l hk hl P hP
  set k' := min k (n - k)
  set l' := min l (n - l)
  have hk'_le : 2 * k' ≤ n := by omega
  have hl'_le : 2 * l' ≤ n := by omega
  have hk'_eq : OMA.S_arxiv_2502_06032.qBinom n k' = OMA.S_arxiv_2502_06032.qBinom n k := by
    by_cases h : k ≤ n - k
    · simp [k', min_eq_left h]
    · simp only [k', min_eq_right (show n - k ≤ k by omega)]
      exact M1.qBinom_symm n k hk
  have hl'_eq : OMA.S_arxiv_2502_06032.qBinom n l' = OMA.S_arxiv_2502_06032.qBinom n l := by
    by_cases h : l ≤ n - l
    · simp [l', min_eq_left h]
    · simp only [l', min_eq_right (show n - l ≤ l by omega)]
      exact M1.qBinom_symm n l hl
  have hP' : OMA.S_arxiv_2502_06032.qBinom n l' * P = OMA.S_arxiv_2502_06032.qBinom n k' := by
    rw [hl'_eq, hk'_eq]; exact hP
  by_cases hlt : k' < l'
  · exfalso
    have hqk_ne : OMA.S_arxiv_2502_06032.qBinom n k' ≠ 0 := M1.qBinom_ne_zero n k' (by omega)
    have hql_ne : OMA.S_arxiv_2502_06032.qBinom n l' ≠ 0 := M1.qBinom_ne_zero n l' (by omega)
    have hP_ne : P ≠ 0 := fun h0 => hqk_ne (by rw [← hP', h0, mul_zero])
    have hdeg := congrArg 𝕮 hP'
    rw [𝕭 hql_ne hP_ne, M1.natDegree_qBinom n l' (by omega),
      M1.natDegree_qBinom n k' (by omega)] at hdeg
    have hstrict : k' * (n - k') < l' * (n - l') := by
      zify [show k' ≤ n by omega, show l' ≤ n by omega]
      nlinarith
    omega
  · by_cases heq : k' = l'
    · rw [heq] at hP'
      have hql_ne : OMA.S_arxiv_2502_06032.qBinom n l' ≠ 0 := M1.qBinom_ne_zero n l' (by omega)
      have hP1 : P = 1 := mul_left_cancel₀ hql_ne (by simpa using hP')
      intro i
      rw [hP1, 𝕶]
      split_ifs <;> norm_num
    · by_cases hl0 : l' = 0
      · rw [hl0] at hP'
        have hP_eq : P = OMA.S_arxiv_2502_06032.qBinom n k' := by
          simpa [OMA.S_arxiv_2502_06032.qBinom] using hP'
        intro i
        rw [hP_eq]
        exact M1.qBinom_coeff_nonneg n k' i
      · have hl1 : 1 ≤ l' := by omega
        have hlk : l' < k' := by omega
        have hcancel := M1.qBinom_cancel_eq hl1 hlk hk'_le hP'
        have hdiv : M3A.DivCondI (𝒝          (n - k' + 1) (n - l')) (𝒝          (l' + 1) k') :=
          M1.div_cond_of_prod_eq
            (fun x hx => by have := (𝒞.mp hx).1; omega)
            (fun x hx => by have := (𝒞.mp hx).1; omega)
            hcancel
        have hsemi := M3C.thm_semigroup hl1 hlk hk'_le hdiv
        set r := k' - l'
        let a : Fin r → ℕ := fun i => (n - k' + 1) + i.1
        let b : Fin r → ℕ := fun j => (l' + 1) + j.1
        have ha_pos : ∀ i, 0 < a i := fun i => by simp only [a]; omega
        have hb_pos : ∀ j, 0 < b j := fun j => by simp only [b]; omega
        have hprodB : (∏ j : Fin r, (1 - 𝓫            ^ b j : Polynomial ℚ)) =
            ∏ x ∈ 𝒝          (l' + 1) k', (1 - 𝓫            ^ x : Polynomial ℚ) := by
          refine 𝔬 (fun j _ => b j) ?_ ?_ ?_ ?_
          · intro j _; simp only [𝒞, b]; omega
          · intro j₁ _ j₂ _ h; apply Fin.ext; simp only [b] at h; omega
          · intro x hx; simp only [𝒞] at hx
            exact ⟨⟨x - (l' + 1), by omega⟩, 𝒱 _, by simp only [b]; omega⟩
          · intro j _; rfl
        have hprodA : (∏ i : Fin r, (1 - 𝓫            ^ a i : Polynomial ℚ)) =
            ∏ x ∈ 𝒝 (n - k' + 1) (n - l'), (1 - 𝓫 ^ x : Polynomial ℚ) := by
          refine 𝔬 (fun i _ => a i) ?_ ?_ ?_ ?_
          · intro i _; simp only [𝒞, a]; omega
          · intro i₁ _ i₂ _ h; apply Fin.ext; simp only [a] at h; omega
          · intro x hx; simp only [𝒞] at hx
            exact ⟨⟨x - (n - k' + 1), by omega⟩, 𝒱 _, by simp only [a]; omega⟩
          · intro i _; rfl
        have hP_fin : P * (∏ j : Fin r, (1 - 𝓫            ^ b j : Polynomial ℚ)) =
            ∏ i : Fin r, (1 - 𝓫 ^ a i : Polynomial ℚ) := by
          rw [hprodB, hprodA]; exact hcancel
        have hhall : ∀ I : Finset (Fin r), I.Nonempty →
            I.card ≤ (𝒹.filter fun i : Fin r => M4A.inSemigroup (I.image b) (a i)).card := by
          intro I hI
          let J : Finset ℕ := I.image b
          have hJ_ne : J.Nonempty := hI.image b
          have hJ_sub : J ⊆ 𝒝 (l' + 1) k' := by
            intro x hx
            rcases 𝒡.mp hx with ⟨j, _, rfl⟩
            simp only [𝒞, b]; omega
          have hJ_card : J.card = I.card := 𝒴 I fun j₁ j₂ h => Fin.ext (by simp only [b] at h; omega)
          have hcard_le := hsemi J hJ_ne hJ_sub
          have hbij : ((𝒝 (n - k' + 1) (n - l')).filter (M3A.inSemigroup J)).card =
              (𝒹.filter fun i : Fin r => M4A.inSemigroup J (a i)).card := by
            refine 𝔆 (fun x hx => ⟨x - (n - k' + 1), by
              have := 𝒞.mp (𝒜.mp hx).1; omega⟩) ?_ ?_ ?_
            · intro x hx
              rcases 𝒜.mp hx with ⟨hxIcc, hxS⟩
              have hx1 := (𝒞.mp hxIcc).1
              have hax : a ⟨x - (n - k' + 1), by have := (𝒞.mp hxIcc).2; omega⟩ = x := by
                simp only [a]; omega
              refine 𝒜.mpr ⟨𝒱 _, ?_⟩
              rw [hax]
              exact hxS
            · intro x₁ hx₁ x₂ hx₂ h
              have h1 := (𝒞.mp (𝒜.mp hx₁).1).1
              have h2 := (𝒞.mp (𝒜.mp hx₂).1).1
              have hval := congrArg Fin.val h
              dsimp at hval
              omega
            · intro i hi
              have hiS : M3A.inSemigroup J (a i) := (𝒜.mp hi).2
              refine ⟨a i, 𝒜.mpr ⟨𝒞.mpr ⟨by simp only [a]; omega,
                by simp only [a]; omega⟩, hiS⟩, ?_⟩
              apply Fin.ext; simp only [a]; omega
          rw [hJ_card, hbij] at hcard_le
          exact hcard_le
        exact M4C.gly_positivity a b ha_pos hb_pos hhall P hP_fin

end OMA.P_arxiv_2502_06032

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_06032.main :=
  OMA.P_arxiv_2502_06032.main_core
