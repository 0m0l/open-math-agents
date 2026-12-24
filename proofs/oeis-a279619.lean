import OMAStatements.S_oeis_a279619
open Finset renaming mem_range → 𝒩,range → 𝒬,sum_congr → 𝒳,sum_eq_single → 𝓆,mul_sum → 𝓉,sum_eq_zero → 𝓔,univ → 𝓖,mem_coe → 𝓗,sum_range_succ → 𝓭,mem_filter → 𝓲,sum_subset → 𝓸,sum_nbij → 𝔀,mem_Ico → 𝔃,mem_product → 𝔄,sum_mul → 𝔜,mem_Icc → 𝔞,sum_singleton → 𝔡,mem_singleton → 𝔢,range_mono → 𝔨,mem_insert → 𝔩,sum_comm → 𝔲,mem_univ → 𝔳,Ico → 𝔴,sum_sub_distrib → 𝔾,sum_add_distrib → 𝕀,sum_range_sub → 𝕄,sum_le_sum → 𝕎,sum_filter → 𝕏,card_univ → 𝕓,dvd_sum → 𝕘,sum_sdiff → 𝕼,sum_product' → 𝕽,sum_pair → 𝕾,sum_neg_distrib → 𝕿,sum_mul_sum → 𝖀,sum_map → 𝖁,sum_ite_eq → 𝖂,sum_insert → 𝖃,sum_filter_of_ne → 𝖄,sum_const → 𝖅,sum → 𝖆,mem_sdiff → 𝖇,mem_map → 𝖈,card_erase_of_mem → 𝖉,add_sum_erase → 𝖊,Icc → 𝖋
open Finset.Nat renaming sum_antidiagonal_eq_sum_range_succ → 𝒲,antidiagonal_zero → 𝔪
open Fintype renaming card → 𝒵,card_congr → 𝓶,card_pos → 𝕍,ofEquiv → 𝕒,card_unique → 𝕶,card_sigma → 𝕷,card_prod → 𝕸,card_option → 𝕹,card_eq_zero_iff → 𝕺,card_bool → 𝕻
open Int renaming cast_natCast → 𝓿,cast_sum → 𝔉,cast_mul → 𝔊,cast_one → 𝔯,cast_neg → 𝔰,cast_list_prod → 𝕖,cast_ofNat → 𝕛,cast_pow → 𝕠
open List renaming map_congr_left → 𝕌,map_map → 𝕝,prod_cons → 𝖎,mem_map_of_mem → 𝖏,map_cons → 𝖐,getLast_mem → 𝖑,dvd_prod → 𝖒
open Nat renaming choose_mul_factorial_mul_factorial → 𝒥,choose_eq_zero_of_lt → 𝒦,factorial_succ → 𝒯,mod_eq_of_lt → 𝒴,lt_succ_iff → 𝒷,prime_dvd_prime_iff_eq → 𝒻,eq_of_mul_eq_mul_right → 𝒾,mul_add_mod → 𝓁,digits → 𝓈,le_of_dvd → 𝓋,strong_induction_on → 𝓏,cast_zero → 𝓑,cast_mul → 𝓓,cast_ofNat → 𝓙,mul_div_cancel_left → 𝓛,add_sub_cancel → 𝓫,choose_self → 𝓱,div_eq_of_lt → 𝓵,choose_succ_right_eq → 𝓷,mul_add_div → 𝔂,cast_sum → 𝔇,cast_sub → 𝔈,Prime → 𝔍,prime_two → 𝔔,card_eq_fintype_card → 𝔖,div_add_mod → 𝔛,factorial → 𝔧,pos_of_ne_zero → 𝔫,cast_pow → 𝔮,exists_eq_succ_of_ne_zero → 𝔵,eq_zero_of_dvd_of_lt → 𝕃,mul_mod → 𝕆,not_even_iff_odd → 𝕊,add_sub_cancel' → 𝕐,mod_lt → 𝕔,prime_three → 𝕙,choose_symm → 𝕚,zero_div → 𝕞,sub_self → 𝕟
open Polynomial renaming derivative → 𝒜,C → 𝒞,X → 𝒢,derivative_mul → 𝒪,derivative_pow → 𝒱,derivative_add → 𝒸,coeff_C_mul → 𝒹,derivative_C_mul → 𝒽,eval_mul → 𝒿,coeff_X_pow → 𝓂,eval_pow → 𝓃,C_eq_natCast → 𝓅,derivative_X → 𝓇,derivative_sub → 𝓊,eval_one → 𝓌,eq_C_of_natDegree_eq_zero → 𝓍,eval_X → 𝓎,derivative_one → 𝓐,eval_ofNat → 𝓒,eval_sub → 𝓘,finset_sum_coeff → 𝓚,coeff_coe → 𝓠,natDegree_pow → 𝓡,natDegree_mul → 𝓢,eval_add → 𝓣,eval → 𝓥,eval_C → 𝓦,derivative_ofNat → 𝓧,coeff_derivative → 𝓨,coeff_X_pow_mul' → 𝓩,irreducible_of_degree_eq_one → 𝓪,eval_zero → 𝓬,eval_finset_sum → 𝓮,derivative_comp → 𝓯,coeff_ofNat_mul → 𝓰,isUnit_C → 𝓳,coeff_zero_eq_eval_zero → 𝓴,coeff_one → 𝓻,mul_comp → 𝓽,coeff_X_pow_self → 𝓾,dvd_iff_isRoot → 𝔁,natDegree_eq_of_le_of_coeff_ne_zero → 𝔅,derivative_C → 𝔎,coeff_X_mul → 𝔏,natDegree_le_iff_coeff_eq_zero → 𝔐,ofNat_comp → 𝔒,coeff_eq_zero_of_natDegree_lt → 𝔓,coeff_sub → 𝔗,coeff_add → 𝔘,sub_comp → 𝔙,one_comp → 𝔚,coeff_X → 𝔟,X_comp → 𝔣,coe_X → 𝔤,natDegree_le_of_dvd → 𝔥,coeff_X_add_one_pow → 𝔦,natDegree_C_mul → 𝔬,finsetSum_coeff → 𝔭,natDegree_zero → 𝔱,coeff_zero → 𝔶,eval_comp → 𝔷,pow_comp → 𝔸,C_comp → 𝕂,zero_comp → 𝕡,sum_comp → 𝕢,natDegree_eq_zero_of_isUnit → 𝕣,natDegree_derivative_lt → 𝕤,leadingCoeff_ne_zero → 𝕥,irreducible_X → 𝕦,derivative_sum → 𝕧,degree_eq_natDegree → 𝕨,degree_X_sub_C → 𝕩,degree_X_add_C → 𝕪,comp_assoc → 𝕫,comp → 𝕬,coeff_mul → 𝕭,coeff_X_pow_mul → 𝕮,coeff_X_one → 𝕯,coeff_X_mul_zero → 𝕰,coe_zero → 𝕱,coe_pow → 𝕲,coe_injective → 𝕳,add_comp → 𝕴
open Polynomial.coeToPowerSeries renaming ringHom_apply → 𝒶,ringHom → 𝔹
open ZMod renaming natCast_eq_zero_iff → 𝒰,natCast_eq_natCast_iff → 𝓜,intCast_zmod_eq_zero_iff_dvd → 𝓹,val_add → 𝓺,natCast_zmod_val → 𝓼,val_zero → 𝔑,card → 𝕁,natCast_self → 𝕕,val_natCast → 𝕗,val_mul → 𝕜,val_one → 𝖌,card_units → 𝖍


namespace OMA.A279619Proof

section Parts1to5

open OMA.S_oeis_a279619
open scoped Polynomial PowerSeries

/-!
## Section 1: Explicit binomial sum b(n) = A183204(n), 4-divisibility, and Zeilberger recurrence
-/

private def F (n k : ℕ) : ℕ :=
  (n.choose k) ^ 2 * (2 * k).choose n * (n + k).choose k

private def b (n : ℕ) : ℕ :=
  ∑ k ∈ 𝒬            (n + 1), F n k

private lemma b_zero : b 0 = 1 := by decide
private lemma b_one : b 1 = 4 := by decide

private lemma choose_mul_choose_two_mul' {n k : ℕ} (hkn : k ≤ n) :
    n.choose k * (2 * k).choose n = (2 * k).choose k * k.choose (n - k) := by
  by_cases h2 : n ≤ 2 * k
  · have h3 : n - k ≤ k := by omega
    have hsub : 2 * k - k = k := by omega
    have hsub2 : k - (n - k) = 2 * k - n := by omega
    have hfact :
        n.choose k * (2 * k).choose n * (k.factorial * (n - k).factorial * (2 * k - n).factorial * n.factorial) =
        (2 * k).choose k * k.choose (n - k) * (k.factorial * (n - k).factorial * (2 * k - n).factorial * n.factorial) := by
      have e1 := 𝒥                                      hkn
      have e2 := 𝒥                                      h2
      have e3 := 𝒥                                      (by omega : k ≤ 2 * k)
      have e4 := 𝒥                                      h3
      rw [hsub] at e3
      rw [hsub2] at e4
      calc
        n.choose k * (2 * k).choose n * (k.factorial * (n - k).factorial * (2 * k - n).factorial * n.factorial)
            = (n.choose k * k.factorial * (n - k).factorial) * ((2 * k).choose n * n.factorial * (2 * k - n).factorial) := by ring
        _ = n.factorial * (2 * k).factorial := by rw [e1, e2]
        _ = ((2 * k).choose k * k.factorial * k.factorial) * n.factorial := by rw [e3]; ring
        _ = (2 * k).choose k * (k.choose (n - k) * (n - k).factorial * (2 * k - n).factorial) * k.factorial * n.factorial := by
              rw [e4]
        _ = (2 * k).choose k * k.choose (n - k) * (k.factorial * (n - k).factorial * (2 * k - n).factorial * n.factorial) := by ring
    have hpos : 0 < k.factorial * (n - k).factorial * (2 * k - n).factorial * n.factorial := by positivity
    exact 𝒾                          hpos hfact
  · rw [𝒦                        (by omega : 2 * k < n),
        𝒦                        (by omega : k < n - k)]
    ring

private lemma choose_mul_choose_add {n k : ℕ} (hkn : k ≤ n) :
    n.choose k * (n + k).choose k = (2 * k).choose k * (n + k).choose (2 * k) := by
  have h1 : 2 * k ≤ n + k := by omega
  have h2 : k ≤ n + k := by omega
  have hsub1 : n + k - k = n := by omega
  have hsub2 : n + k - 2 * k = n - k := by omega
  have hsub3 : 2 * k - k = k := by omega
  have e1 := 𝒥                                      hkn
  have e2 := 𝒥                                      h2
  have e3 := 𝒥                                      h1
  have e4 := 𝒥                                      (by omega : k ≤ 2 * k)
  rw [hsub1] at e2
  rw [hsub2] at e3
  rw [hsub3] at e4
  have hfact :
      n.choose k * (n + k).choose k * (k.factorial * k.factorial * (n - k).factorial * n.factorial * (2 * k).factorial) =
      (2 * k).choose k * (n + k).choose (2 * k) * (k.factorial * k.factorial * (n - k).factorial * n.factorial * (2 * k).factorial) := by
    calc
      n.choose k * (n + k).choose k * (k.factorial * k.factorial * (n - k).factorial * n.factorial * (2 * k).factorial)
          = (n.choose k * k.factorial * (n - k).factorial) * ((n + k).choose k * k.factorial * n.factorial) * (2 * k).factorial := by ring
      _ = n.factorial * (n + k).factorial * (2 * k).factorial := by rw [e1, e2]
      _ = ((2 * k).choose k * k.factorial * k.factorial) * ((n + k).choose (2 * k) * (2 * k).factorial * (n - k).factorial) * n.factorial := by
            rw [e3, e4]; ring
      _ = (2 * k).choose k * (n + k).choose (2 * k) * (k.factorial * k.factorial * (n - k).factorial * n.factorial * (2 * k).factorial) := by ring
  have hpos : 0 < k.factorial * k.factorial * (n - k).factorial * n.factorial * (2 * k).factorial := by positivity
  exact 𝒾                          hpos hfact

private lemma F_eq_central_sq {n k : ℕ} (hkn : k ≤ n) :
    F n k = ((2 * k).choose k) ^ 2 * (n + k).choose (2 * k) * k.choose (n - k) := by
  unfold F
  calc
    n.choose k ^ 2 * (2 * k).choose n * (n + k).choose k
        = (n.choose k * (n + k).choose k) * (n.choose k * (2 * k).choose n) := by ring
    _ = ((2 * k).choose k * (n + k).choose (2 * k)) * ((2 * k).choose k * k.choose (n - k)) := by
          rw [choose_mul_choose_add hkn, choose_mul_choose_two_mul' hkn]
    _ = ((2 * k).choose k) ^ 2 * (n + k).choose (2 * k) * k.choose (n - k) := by ring

private lemma two_dvd_central_choose {k : ℕ} (hk : 1 ≤ k) : 2 ∣ (2 * k).choose k := by
  obtain ⟨m, rfl⟩ := 𝔵                             (by omega : k ≠ 0)
  have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  rw [h1, Nat.choose_succ_succ]
  have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    rw [← 𝕚               (by omega : m ≤ 2 * m + 1)]
    congr 1; omega
  rw [hsym]
  exact ⟨(2 * m + 1).choose m, by ring⟩

private lemma four_dvd_b {n : ℕ} (hn : 1 ≤ n) : 4 ∣ b n := by
  unfold b
  apply 𝕘             
  intro k hk
  have hkn : k ≤ n := 𝒷.mp               (𝒩.mp                hk)
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simp [F, 𝒦                        (by omega : 0 < n)]
  · rw [F_eq_central_sq hkn]
    obtain ⟨t, ht⟩ := two_dvd_central_choose hpos
    rw [ht]
    exact ⟨t ^ 2 * (n + k).choose (2 * k) * k.choose (n - k), by ring⟩

private def P3 (n k : ℚ) : ℚ :=
  15 * k ^ 2 * n + 7 * k ^ 2 - 26 * k * n ^ 2 - 39 * k * n - 13 * k +
    7 * n ^ 3 + 18 * n ^ 2 + 15 * n + 4

private def G (n k : ℕ) : ℚ :=
  (k : ℚ) ^ 2 * P3 (n : ℚ) (k : ℚ) / (((n : ℚ) + k) * ((n : ℚ) + k + 1)) * (F (n + 1) k : ℚ)

private lemma G_zero (n : ℕ) : G n 0 = 0 := by
  simp [G]

private lemma G_top (n : ℕ) : G n (n + 2) = 0 := by
  simp [G, F, 𝒦                        (by omega : n + 1 < n + 2)]

private lemma choose_succ_left_rat {a b : ℕ} (hab : b ≤ a) :
    ((a + 1).choose b : ℚ) * ((a + 1 - b : ℕ) : ℚ) = (a.choose b : ℚ) * ((a + 1 : ℕ) : ℚ) := by
  have h : (a + 1).choose b * (a + 1 - b) = a.choose b * (a + 1) := by
    have h1 := 𝒥                                      (by omega : b ≤ a + 1)
    have h2 := 𝒥                                      hab
    have hsub : a + 1 - b = (a - b) + 1 := by omega
    have hfact :
        (a + 1).choose b * (a + 1 - b) * (b.factorial * (a - b).factorial) =
        a.choose b * (a + 1) * (b.factorial * (a - b).factorial) := by
      calc
        (a + 1).choose b * (a + 1 - b) * (b.factorial * (a - b).factorial)
            = (a + 1).choose b * b.factorial * ((a + 1 - b) * (a - b).factorial) := by ring
        _ = (a + 1).choose b * b.factorial * (a + 1 - b).factorial := by
              rw [hsub, 𝒯                 ]
        _ = (a + 1).factorial := h1
        _ = (a + 1) * a.factorial := 𝒯                  a
        _ = (a + 1) * (a.choose b * b.factorial * (a - b).factorial) := by rw [← h2]
        _ = a.choose b * (a + 1) * (b.factorial * (a - b).factorial) := by ring
    exact 𝒾                          (by positivity) hfact
  exact_mod_cast h

private lemma choose_succ_right_rat {a b : ℕ} (hab : b + 1 ≤ a) :
    (a.choose (b + 1) : ℚ) * ((b + 1 : ℕ) : ℚ) = (a.choose b : ℚ) * ((a - b : ℕ) : ℚ) := by
  have h := 𝓷                        a b
  exact_mod_cast h

private lemma F_shift_n {n k : ℕ} (h1 : k ≤ n) (h2 : n ≤ 2 * k) :
    (F (n + 1) k : ℚ) * ((n + 1 - k : ℕ) : ℚ) ^ 2 =
      (F n k : ℚ) * ((n + k + 1 : ℕ) : ℚ) * ((2 * k - n : ℕ) : ℚ) := by
  unfold F
  by_cases h2' : n + 1 ≤ 2 * k
  · have e1 := choose_succ_left_rat h1
    have e2 := choose_succ_right_rat h2'
    have e3 := choose_succ_left_rat (by omega : k ≤ n + k)
    have hsub3 : n + k + 1 - k = n + 1 := by omega
    rw [hsub3] at e3
    have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast
    apply mul_right_cancel₀ hn1
    calc
      ((n + 1).choose k : ℚ) ^ 2 * ((2 * k).choose (n + 1) : ℚ) * ((n + 1 + k).choose k : ℚ) *
          ((n + 1 - k : ℕ) : ℚ) ^ 2 * ((n + 1 : ℕ) : ℚ)
          = ((n + 1).choose k * ((n + 1 - k : ℕ) : ℚ)) ^ 2 *
            (((2 * k).choose (n + 1) : ℚ) * ((n + 1 : ℕ) : ℚ)) * ((n + 1 + k).choose k : ℚ) := by ring
      _ = (n.choose k * ((n + 1 : ℕ) : ℚ)) ^ 2 *
            (((2 * k).choose n : ℚ) * ((2 * k - n : ℕ) : ℚ)) * ((n + 1 + k).choose k : ℚ) := by
            rw [e1, e2]
      _ = (n.choose k : ℚ) ^ 2 * ((2 * k).choose n : ℚ) * ((2 * k - n : ℕ) : ℚ) *
            (((n + k + 1).choose k : ℚ) * ((n + 1 : ℕ) : ℚ)) * ((n + 1 : ℕ) : ℚ) := by
            have : n + 1 + k = n + k + 1 := by omega
            rw [this]; ring
      _ = (n.choose k : ℚ) ^ 2 * ((2 * k).choose n : ℚ) * ((2 * k - n : ℕ) : ℚ) *
            (((n + k).choose k : ℚ) * ((n + k + 1 : ℕ) : ℚ)) * ((n + 1 : ℕ) : ℚ) := by rw [e3]
      _ = (n.choose k : ℚ) ^ 2 * ((2 * k).choose n : ℚ) * ((n + k).choose k : ℚ) *
            ((n : ℚ) + (k : ℚ) + 1) * ((2 * k - n : ℕ) : ℚ) * ((n + 1 : ℕ) : ℚ) := by push_cast; ring
  · have h2k : 2 * k = n := by omega
    rw [𝒦                        (by omega : 2 * k < n + 1)]
    simp [h2k]

private lemma F_shift_k_np1 {n k : ℕ} (h1 : k ≤ n) (h2 : n + 1 ≤ 2 * k) :
    (F (n + 1) (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) ^ 3 * ((2 * k + 1 - n : ℕ) : ℚ) *
        ((2 * k - n : ℕ) : ℚ) =
      (F (n + 1) k : ℚ) * ((n + k + 2 : ℕ) : ℚ) * ((2 * k + 2 : ℕ) : ℚ) *
        ((2 * k + 1 : ℕ) : ℚ) * ((n + 1 - k : ℕ) : ℚ) ^ 2 := by
  have hnat :
      F (n + 1) (k + 1) * (k + 1) ^ 3 * (2 * k + 1 - n) * (2 * k - n) =
      F (n + 1) k * (n + k + 2) * (2 * k + 2) * (2 * k + 1) * (n + 1 - k) ^ 2 := by
    unfold F
    have f1 := 𝒥                                      (by omega : k + 1 ≤ n + 1)
    have f2 := 𝒥                                      (by omega : k ≤ n + 1)
    have f3 := 𝒥                                      (by omega : n + 1 ≤ 2 * (k + 1))
    have f4 := 𝒥                                      h2
    have f5 := 𝒥                                      (by omega : k + 1 ≤ n + 1 + (k + 1))
    have f6 := 𝒥                                      (by omega : k ≤ n + 1 + k)
    have s1 : n + 1 - (k + 1) = n - k := by omega
    have s2 : n + 1 - k = (n - k) + 1 := by omega
    have s3 : 2 * (k + 1) - (n + 1) = 2 * k + 1 - n := by omega
    have s5 : n + 1 + (k + 1) - (k + 1) = n + 1 := by omega
    have s6 : n + 1 + k - k = n + 1 := by omega
    rw [s1] at f1; rw [s3] at f3; rw [s5] at f5; rw [s6] at f6
    set D := (k.factorial) ^ 3 * ((n - k).factorial) ^ 2 * (n + 1).factorial ^ 2 * (2 * k - (n + 1)).factorial
    have hD : 0 < D := by positivity
    apply 𝒾                          hD
    have hkf : (k + 1).factorial = (k + 1) * k.factorial := 𝒯                  k
    have hnkf : (n + 1 - k).factorial = (n + 1 - k) * (n - k).factorial := by
      rw [s2, 𝒯                 ]
    have h2kf2 : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [this, 𝒯                 , 𝒯                 ]; ring
    have h2kn1 : (2 * k + 1 - n).factorial = (2 * k + 1 - n) * (2 * k - n) * (2 * k - (n + 1)).factorial := by
      have ha : 2 * k + 1 - n = (2 * k - n) + 1 := by omega
      have hb : 2 * k - n = (2 * k - (n + 1)) + 1 := by omega
      rw [ha, 𝒯                 , hb, 𝒯                 ]; ring
    have haddf : (n + 1 + (k + 1)).factorial = (n + k + 2) * (n + 1 + k).factorial := by
      have : n + 1 + (k + 1) = (n + 1 + k) + 1 := by omega
      rw [this, 𝒯                 ]; ring
    calc
      (n + 1).choose (k + 1) ^ 2 * (2 * (k + 1)).choose (n + 1) * (n + 1 + (k + 1)).choose (k + 1) *
          (k + 1) ^ 3 * (2 * k + 1 - n) * (2 * k - n) * D
          = ((n + 1).choose (k + 1) * ((k + 1) * k.factorial) * (n - k).factorial) ^ 2 *
            ((2 * (k + 1)).choose (n + 1) * (n + 1).factorial *
              ((2 * k + 1 - n) * (2 * k - n) * (2 * k - (n + 1)).factorial)) *
            ((n + 1 + (k + 1)).choose (k + 1) * ((k + 1) * k.factorial) * (n + 1).factorial) := by
              simp only [D]; ring
      _ = ((n + 1).choose (k + 1) * (k + 1).factorial * (n - k).factorial) ^ 2 *
            ((2 * (k + 1)).choose (n + 1) * (n + 1).factorial * (2 * k + 1 - n).factorial) *
            ((n + 1 + (k + 1)).choose (k + 1) * (k + 1).factorial * (n + 1).factorial) := by
              rw [← hkf, ← h2kn1]
      _ = (n + 1).factorial ^ 2 * (2 * (k + 1)).factorial * (n + 1 + (k + 1)).factorial := by
            rw [f1, f3, f5]
      _ = (n + 1).factorial ^ 2 * ((2 * k + 2) * (2 * k + 1) * (2 * k).factorial) *
            ((n + k + 2) * (n + 1 + k).factorial) := by rw [h2kf2, haddf]
      _ = ((n + 1).choose k * k.factorial * ((n + 1 - k) * (n - k).factorial)) ^ 2 *
            ((2 * k + 2) * (2 * k + 1) * ((2 * k).choose (n + 1) * (n + 1).factorial * (2 * k - (n + 1)).factorial)) *
            ((n + k + 2) * ((n + 1 + k).choose k * k.factorial * (n + 1).factorial)) := by
              rw [← hnkf, f2, f4, f6]
      _ = (n + 1).choose k ^ 2 * (2 * k).choose (n + 1) * (n + 1 + k).choose k *
            (n + k + 2) * (2 * k + 2) * (2 * k + 1) * (n + 1 - k) ^ 2 * D := by
              simp only [D]; ring
  exact_mod_cast hnat

private lemma F_diag_succ (m : ℕ) :
    (F (2 * m + 2) (m + 1) : ℚ) * ((m + 1 : ℕ) : ℚ) ^ 3 =
      (F (2 * m) m : ℚ) * 6 * ((2 * m + 1 : ℕ) : ℚ) * ((3 * m + 2 : ℕ) : ℚ) * ((3 * m + 1 : ℕ) : ℚ) := by
  have hnat :
      F (2 * m + 2) (m + 1) * (m + 1) ^ 3 =
      F (2 * m) m * 6 * (2 * m + 1) * (3 * m + 2) * (3 * m + 1) := by
    unfold F
    have f1 := 𝒥                                      (by omega : m + 1 ≤ 2 * m + 2)
    have f2 := 𝒥                                      (by omega : m ≤ 2 * m)
    have f3 : (2 * (m + 1)).choose (2 * m + 2) = 1 := by
      have : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [this, 𝓱              ]
    have f4 : (2 * m).choose (2 * m) = 1 := 𝓱               _
    have f5 := 𝒥                                      (by omega : m + 1 ≤ 2 * m + 2 + (m + 1))
    have f6 := 𝒥                                      (by omega : m ≤ 2 * m + m)
    have s1 : 2 * m + 2 - (m + 1) = m + 1 := by omega
    have s2 : 2 * m - m = m := by omega
    have s5 : 2 * m + 2 + (m + 1) - (m + 1) = 2 * m + 2 := by omega
    have s6 : 2 * m + m - m = 2 * m := by omega
    rw [s1] at f1; rw [s2] at f2; rw [s5] at f5; rw [s6] at f6
    rw [f3, f4]
    set D := m.factorial ^ 5 * (2 * m + 2).factorial * (m + 1) ^ 2 * (2 * m).factorial
    have hD : 0 < D := by positivity
    apply 𝒾                          hD
    have hmf : (m + 1).factorial = (m + 1) * m.factorial := 𝒯                  m
    have h2mf : (2 * m + 2).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
      rw [𝒯                 , 𝒯                 ]; ring
    have h3mf : (2 * m + 2 + (m + 1)).factorial = (3 * m + 3) * (3 * m + 2) * (3 * m + 1) * (2 * m + m).factorial := by
      have ha : 2 * m + 2 + (m + 1) = (3 * m + 2) + 1 := by omega
      have hb : 3 * m + 2 = (3 * m + 1) + 1 := by omega
      have hc : 3 * m + 1 = (2 * m + m) + 1 := by omega
      rw [ha, 𝒯                 , hb, 𝒯                 , hc, 𝒯                 ]; ring
    calc
      (2 * m + 2).choose (m + 1) ^ 2 * 1 * (2 * m + 2 + (m + 1)).choose (m + 1) * (m + 1) ^ 3 * D
          = ((2 * m + 2).choose (m + 1) * ((m + 1) * m.factorial) * ((m + 1) * m.factorial)) ^ 2 *
            ((2 * m + 2 + (m + 1)).choose (m + 1) * ((m + 1) * m.factorial) * (2 * m + 2).factorial) *
            (2 * m).factorial := by simp only [D]; ring
      _ = ((2 * m + 2).choose (m + 1) * (m + 1).factorial * (m + 1).factorial) ^ 2 *
            ((2 * m + 2 + (m + 1)).choose (m + 1) * (m + 1).factorial * (2 * m + 2).factorial) *
            (2 * m).factorial := by rw [← hmf]
      _ = (2 * m + 2).factorial ^ 2 * (2 * m + 2 + (m + 1)).factorial * (2 * m).factorial := by
            rw [f1, f5]
      _ = (2 * m + 2).factorial * ((2 * m + 2) * (2 * m + 1) * (2 * m).factorial) *
            ((3 * m + 3) * (3 * m + 2) * (3 * m + 1) * (2 * m + m).factorial) * (2 * m).factorial := by
              rw [pow_two, h2mf, h3mf]
      _ = (2 * m + 2).factorial * (6 * (2 * m + 1) * (3 * m + 2) * (3 * m + 1) * (m + 1) ^ 2) *
            ((2 * m).factorial ^ 2 * (2 * m + m).factorial) := by ring
      _ = (2 * m + 2).factorial * (6 * (2 * m + 1) * (3 * m + 2) * (3 * m + 1) * (m + 1) ^ 2) *
            (((2 * m).choose m * m.factorial * m.factorial) ^ 2 *
              ((2 * m + m).choose m * m.factorial * (2 * m).factorial)) := by rw [f2, f6]
      _ = (2 * m).choose m ^ 2 * 1 * (2 * m + m).choose m *
            6 * (2 * m + 1) * (3 * m + 2) * (3 * m + 1) * D := by simp only [D]; ring
  exact_mod_cast hnat

private lemma F_step_k_eq_half_even (m : ℕ) :
    (F (2 * m + 1) (m + 1) : ℚ) * ((m + 1 : ℕ) : ℚ) ^ 3 =
      (F (2 * m) m : ℚ) * ((3 * m + 2 : ℕ) : ℚ) * ((3 * m + 1 : ℕ) : ℚ) *
        ((2 * m + 2 : ℕ) : ℚ) * ((2 * m + 1 : ℕ) : ℚ) := by
  have hnat :
      F (2 * m + 1) (m + 1) * (m + 1) ^ 3 =
      F (2 * m) m * (3 * m + 2) * (3 * m + 1) * (2 * m + 2) * (2 * m + 1) := by
    unfold F
    have f1 := 𝒥                                      (by omega : m + 1 ≤ 2 * m + 1)
    have f2 := 𝒥                                      (by omega : m ≤ 2 * m)
    have f3 := 𝒥                                      (by omega : 2 * m + 1 ≤ 2 * (m + 1))
    have f4 : (2 * m).choose (2 * m) = 1 := 𝓱               _
    have f5 := 𝒥                                      (by omega : m + 1 ≤ 2 * m + 1 + (m + 1))
    have f6 := 𝒥                                      (by omega : m ≤ 2 * m + m)
    have s1 : 2 * m + 1 - (m + 1) = m := by omega
    have s2 : 2 * m - m = m := by omega
    have s3 : 2 * (m + 1) - (2 * m + 1) = 1 := by omega
    have s5 : 2 * m + 1 + (m + 1) - (m + 1) = 2 * m + 1 := by omega
    have s6 : 2 * m + m - m = 2 * m := by omega
    rw [s1] at f1; rw [s2] at f2; rw [s3] at f3; rw [s5] at f5; rw [s6] at f6
    rw [f4]
    set D := m.factorial ^ 5 * (2 * m + 1).factorial ^ 2
    have hD : 0 < D := by positivity
    apply 𝒾                          hD
    have hmf : (m + 1).factorial = (m + 1) * m.factorial := 𝒯                  m
    have h2mf1 : (2 * m + 1).factorial = (2 * m + 1) * (2 * m).factorial := 𝒯                  _
    have h2mf2 : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
      have : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [this, 𝒯                 , h2mf1]; ring
    have h3mf : (2 * m + 1 + (m + 1)).factorial = (3 * m + 2) * (3 * m + 1) * (2 * m + m).factorial := by
      have ha : 2 * m + 1 + (m + 1) = (3 * m + 1) + 1 := by omega
      have hb : 3 * m + 1 = (2 * m + m) + 1 := by omega
      rw [ha, 𝒯                 , hb, 𝒯                 ]; ring
    calc
      (2 * m + 1).choose (m + 1) ^ 2 * (2 * (m + 1)).choose (2 * m + 1) *
          (2 * m + 1 + (m + 1)).choose (m + 1) * (m + 1) ^ 3 * D
          = ((2 * m + 1).choose (m + 1) * ((m + 1) * m.factorial) * m.factorial) ^ 2 *
            ((2 * (m + 1)).choose (2 * m + 1) * (2 * m + 1).factorial * 𝔧             1) *
            ((2 * m + 1 + (m + 1)).choose (m + 1) * ((m + 1) * m.factorial) * (2 * m + 1).factorial) := by
              simp only [D, Nat.factorial_one]; ring
      _ = ((2 * m + 1).choose (m + 1) * (m + 1).factorial * m.factorial) ^ 2 *
            ((2 * (m + 1)).choose (2 * m + 1) * (2 * m + 1).factorial * 𝔧             1) *
            ((2 * m + 1 + (m + 1)).choose (m + 1) * (m + 1).factorial * (2 * m + 1).factorial) := by
              rw [← hmf]
      _ = (2 * m + 1).factorial ^ 2 * (2 * (m + 1)).factorial * (2 * m + 1 + (m + 1)).factorial := by
            rw [f1, f3, f5]
      _ = ((2 * m + 1) * (2 * m).factorial) ^ 2 * ((2 * m + 2) * (2 * m + 1) * (2 * m).factorial) *
            ((3 * m + 2) * (3 * m + 1) * (2 * m + m).factorial) := by
              rw [h2mf1, h2mf2, h3mf]
      _ = (3 * m + 2) * (3 * m + 1) * (2 * m + 2) * (2 * m + 1) * (2 * m + 1) ^ 2 * (2 * m).factorial *
            ((2 * m).factorial ^ 2 * (2 * m + m).factorial) := by ring
      _ = (3 * m + 2) * (3 * m + 1) * (2 * m + 2) * (2 * m + 1) * (2 * m + 1) ^ 2 * (2 * m).factorial *
            (((2 * m).choose m * m.factorial * m.factorial) ^ 2 *
              ((2 * m + m).choose m * m.factorial * (2 * m).factorial)) := by rw [f2, f6]
      _ = (2 * m).choose m ^ 2 * 1 * (2 * m + m).choose m *
            (3 * m + 2) * (3 * m + 1) * (2 * m + 2) * (2 * m + 1) *
            (m.factorial ^ 5 * ((2 * m + 1) * (2 * m).factorial) ^ 2) := by ring
      _ = (2 * m).choose m ^ 2 * 1 * (2 * m + m).choose m *
            (3 * m + 2) * (3 * m + 1) * (2 * m + 2) * (2 * m + 1) * D := by rw [← h2mf1]
  exact_mod_cast hnat

private lemma zeilberger_ptwise {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n + 1) :
    ((n : ℚ) + 1) ^ 3 * (F (n + 1) k : ℚ) -
      (2 * (n : ℚ) + 1) * (13 * (n : ℚ) ^ 2 + 13 * (n : ℚ) + 4) * (F n k : ℚ) -
      3 * (n : ℚ) * (3 * (n : ℚ) - 1) * (3 * (n : ℚ) + 1) * (F (n - 1) k : ℚ) =
    G n (k + 1) - G n k := by
  by_cases hlow : 2 * k + 1 < n
  · have hF1 : F (n + 1) k = 0 := by
      simp [F, 𝒦                        (by omega : 2 * k < n + 1)]
    have hF2 : F n k = 0 := by
      simp [F, 𝒦                        (by omega : 2 * k < n)]
    have hF3 : F (n - 1) k = 0 := by
      simp [F, 𝒦                        (by omega : 2 * k < n - 1)]
    have hF4 : F (n + 1) (k + 1) = 0 := by
      simp [F, 𝒦                        (by omega : 2 * (k + 1) < n + 1)]
    simp [G, hF1, hF2, hF3, hF4]
  · by_cases hodd : 2 * k + 1 = n
    · have hn_eq : n = 2 * k + 1 := by omega
      have hsub : n - 1 = 2 * k := by omega
      have hnp1 : n + 1 = 2 * k + 2 := by omega
      have hF1 : F (n + 1) k = 0 := by
        simp [F, 𝒦                        (by omega : 2 * k < n + 1)]
      have hF2 : F n k = 0 := by
        simp [F, 𝒦                        (by omega : 2 * k < n)]
      have hrat := F_diag_succ k
      have hF_np1 : F (n + 1) (k + 1) = F (2 * k + 2) (k + 1) := by rw [hnp1]
      have hF_nm1 : F (n - 1) k = F (2 * k) k := by rw [hsub]
      have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hF4 : (F (n + 1) (k + 1) : ℚ) =
          (F (n - 1) k : ℚ) * 6 * (2 * (k : ℚ) + 1) * (3 * (k : ℚ) + 2) * (3 * (k : ℚ) + 1) /
            ((k : ℚ) + 1) ^ 3 := by
        have h' : (F (n + 1) (k + 1) : ℚ) * ((k : ℚ) + 1) ^ 3 =
            (F (n - 1) k : ℚ) * 6 * (2 * (k : ℚ) + 1) * (3 * (k : ℚ) + 2) * (3 * (k : ℚ) + 1) := by
          rw [hF_np1, hF_nm1]; push_cast at hrat ⊢; linarith
        rw [eq_div_iff (pow_ne_zero 3 (by positivity : (k : ℚ) + 1 ≠ 0))]
        exact h'
      simp only [G, P3, hF1, hF2, 𝓑            , mul_zero, sub_zero, zero_sub, hF4]
      have hnQ : (n : ℚ) = 2 * (k : ℚ) + 1 := by exact_mod_cast hn_eq
      rw [hnQ]
      push_cast
      have d1 : (2 * (k : ℚ) + 1 + ((k : ℚ) + 1)) ≠ 0 := by positivity
      have d2 : (2 * (k : ℚ) + 1 + ((k : ℚ) + 1) + 1) ≠ 0 := by positivity
      have d3 : ((k : ℚ) + 1) ≠ 0 := by positivity
      field_simp
      ring
    · by_cases heven : 2 * k = n
      · have hn_eq : n = 2 * k := by omega
        have hk_pos : 1 ≤ k := by omega
        have hnp1 : n + 1 = 2 * k + 1 := by omega
        have hF1 : F (n + 1) k = 0 := by
          simp [F, 𝒦                        (by omega : 2 * k < n + 1)]
        have hstep := F_step_k_eq_half_even k
        have hF_np1 : F (n + 1) (k + 1) = F (2 * k + 1) (k + 1) := by rw [hnp1]
        have hF_nk : F n k = F (2 * k) k := by rw [hn_eq]
        have hF4 : (F (n + 1) (k + 1) : ℚ) =
            (F n k : ℚ) * (3 * (k : ℚ) + 2) * (3 * (k : ℚ) + 1) * (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1) /
              ((k : ℚ) + 1) ^ 3 := by
          have h' : (F (n + 1) (k + 1) : ℚ) * ((k : ℚ) + 1) ^ 3 =
              (F n k : ℚ) * (3 * (k : ℚ) + 2) * (3 * (k : ℚ) + 1) * (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1) := by
            rw [hF_np1, hF_nk]; push_cast at hstep ⊢; linarith
          rw [eq_div_iff (pow_ne_zero 3 (by positivity : (k : ℚ) + 1 ≠ 0))]
          exact h'
        have hsh := F_shift_n (n := n - 1) (k := k) (by omega) (by omega)
        have hs1 : n - 1 + 1 = n := by omega
        have hs2 : n - k = k := by omega
        have hs3 : n - 1 + k + 1 = 3 * k := by omega
        have hs4 : 2 * k - (n - 1) = 1 := by omega
        rw [hs1, hs2, hs3, hs4] at hsh
        have hF3 : (F (n - 1) k : ℚ) = (F n k : ℚ) * (k : ℚ) / 3 := by
          have hkQ : (k : ℚ) ≠ 0 := by positivity
          have h' : (F (n - 1) k : ℚ) * (3 * (k : ℚ)) = (F n k : ℚ) * (k : ℚ) ^ 2 := by
            push_cast at hsh ⊢; linarith
          field_simp
          apply mul_right_cancel₀ hkQ
          linear_combination h'
        simp only [G, P3, hF1, 𝓑            , mul_zero, sub_zero, zero_sub, hF4, hF3]
        have hnQ : (n : ℚ) = 2 * (k : ℚ) := by exact_mod_cast hn_eq
        rw [hnQ]
        push_cast
        have d1 : (2 * (k : ℚ) + ((k : ℚ) + 1)) ≠ 0 := by positivity
        have d2 : (2 * (k : ℚ) + ((k : ℚ) + 1) + 1) ≠ 0 := by positivity
        have d3 : ((k : ℚ) + 1) ≠ 0 := by positivity
        field_simp
        ring
      · by_cases htop : k = n + 1
        · subst htop
          have hF2 : F n (n + 1) = 0 := by
            simp [F, 𝒦                        (by omega : n < n + 1)]
          have hF3 : F (n - 1) (n + 1) = 0 := by
            simp [F, 𝒦                        (by omega : n - 1 < n + 1)]
          have hF4 : F (n + 1) (n + 2) = 0 := by
            simp [F, 𝒦                        (by omega : n + 1 < n + 2)]
          simp only [G, P3, hF2, hF3, hF4, 𝓑            , mul_zero, sub_zero, zero_sub]
          push_cast
          have d1 : ((n : ℚ) + ((n : ℚ) + 1)) ≠ 0 := by positivity
          have d2 : ((n : ℚ) + ((n : ℚ) + 1) + 1) ≠ 0 := by positivity
          field_simp
          ring
        · by_cases hkn : k = n
          · subst k
            have hF3 : F (n - 1) n = 0 := by
              simp [F, 𝒦                        (by omega : n - 1 < n)]
            have hsh1 := F_shift_n (n := n) (k := n) (le_refl n) (by omega)
            have hs1 : n + 1 - n = 1 := by omega
            have hs2 : 2 * n - n = n := by omega
            rw [hs1, hs2] at hsh1
            have hF1 : (F (n + 1) n : ℚ) = (F n n : ℚ) * (2 * (n : ℚ) + 1) * (n : ℚ) := by
              push_cast at hsh1 ⊢; linarith
            have hsh2 := F_shift_k_np1 (n := n) (k := n) (le_refl n) (by omega)
            have hs3 : 2 * n + 1 - n = n + 1 := by omega
            have hs4 : 2 * n - n = n := by omega
            have hs5 : n + 1 - n = 1 := by omega
            rw [hs3, hs4, hs5] at hsh2
            have hnQ : (n : ℚ) ≠ 0 := by positivity
            have hn1Q : ((n : ℚ) + 1) ≠ 0 := by positivity
            have hF4 : (F (n + 1) (n + 1) : ℚ) =
                (F (n + 1) n : ℚ) * (2 * (n : ℚ) + 2) * (2 * (n : ℚ) + 2) * (2 * (n : ℚ) + 1) /
                  (((n : ℚ) + 1) ^ 4 * (n : ℚ)) := by
              have h' : (F (n + 1) (n + 1) : ℚ) * (((n : ℚ) + 1) ^ 4 * (n : ℚ)) =
                  (F (n + 1) n : ℚ) * (2 * (n : ℚ) + 2) * (2 * (n : ℚ) + 2) * (2 * (n : ℚ) + 1) := by
                push_cast at hsh2 ⊢; linarith
              rw [eq_div_iff (by positivity)]
              exact h'
            simp only [G, P3, hF3, 𝓑            , mul_zero, sub_zero, hF4, hF1]
            push_cast
            have d1 : ((n : ℚ) + (n : ℚ)) ≠ 0 := by positivity
            have d2 : ((n : ℚ) + (n : ℚ) + 1) ≠ 0 := by positivity
            have d3 : ((n : ℚ) + ((n : ℚ) + 1)) ≠ 0 := by positivity
            have d4 : ((n : ℚ) + ((n : ℚ) + 1) + 1) ≠ 0 := by positivity
            field_simp
            ring
          · -- Interior case: n + 1 ≤ 2 * k and k ≤ n - 1
            have h2k_gt : n + 1 ≤ 2 * k := by omega
            have hkn1 : k ≤ n - 1 := by omega
            have hsh_np1 := F_shift_n (n := n) (k := k) (by omega) (by omega)
            have hsh_n := F_shift_n (n := n - 1) (k := k) hkn1 (by omega)
            have hsh_k := F_shift_k_np1 (n := n) (k := k) (by omega) h2k_gt
            have hs_nm1 : n - 1 + 1 = n := by omega
            rw [hs_nm1] at hsh_n
            have hc1 : ((n + 1 - k : ℕ) : ℚ) = (n : ℚ) + 1 - (k : ℚ) := by
              rw [𝔈            (by omega)]; push_cast; ring
            have hc2 : ((2 * k - n : ℕ) : ℚ) = 2 * (k : ℚ) - (n : ℚ) := by
              rw [𝔈            (by omega)]; push_cast; ring
            have hc3 : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := by
              rw [𝔈            (by omega)]
            have hc4 : ((2 * k - (n - 1) : ℕ) : ℚ) = 2 * (k : ℚ) - (n : ℚ) + 1 := by
              have : 2 * k - (n - 1) = (2 * k - n) + 1 := by omega
              rw [this, Nat.cast_add, Nat.cast_one, hc2]
            have hc5 : ((2 * k + 1 - n : ℕ) : ℚ) = 2 * (k : ℚ) + 1 - (n : ℚ) := by
              rw [𝔈            (by omega)]; push_cast; ring
            have hc6 : ((n - 1 + k + 1 : ℕ) : ℚ) = (n : ℚ) + (k : ℚ) := by
              have : n - 1 + k + 1 = n + k := by omega
              rw [this]; push_cast; ring
            have hnk_ne : (n : ℚ) - (k : ℚ) ≠ 0 := by
              have : (k : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : k < n)
              linarith
            have hnk1_ne : (n : ℚ) + 1 - (k : ℚ) ≠ 0 := by
              have : (k : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : k < n)
              linarith
            have h2kn_ne : 2 * (k : ℚ) - (n : ℚ) ≠ 0 := by
              have : (n : ℚ) < 2 * (k : ℚ) := by exact_mod_cast (by omega : n < 2 * k)
              linarith
            have h2kn1_ne : 2 * (k : ℚ) + 1 - (n : ℚ) ≠ 0 := by
              have : (n : ℚ) < 2 * (k : ℚ) := by exact_mod_cast (by omega : n < 2 * k)
              linarith
            have hFn : (F n k : ℚ) =
                (F (n - 1) k : ℚ) * ((n : ℚ) + (k : ℚ)) * (2 * (k : ℚ) - (n : ℚ) + 1) /
                  ((n : ℚ) - (k : ℚ)) ^ 2 := by
              rw [hc3, hc6, hc4] at hsh_n
              rw [eq_div_iff (pow_ne_zero 2 hnk_ne)]
              exact hsh_n
            have hFnp1 : (F (n + 1) k : ℚ) =
                (F n k : ℚ) * ((n : ℚ) + (k : ℚ) + 1) * (2 * (k : ℚ) - (n : ℚ)) /
                  ((n : ℚ) + 1 - (k : ℚ)) ^ 2 := by
              rw [hc1, hc2] at hsh_np1
              push_cast at hsh_np1
              rw [eq_div_iff (pow_ne_zero 2 hnk1_ne)]
              exact hsh_np1
            have hFnp1_kp1 : (F (n + 1) (k + 1) : ℚ) =
                (F (n + 1) k : ℚ) * ((n : ℚ) + (k : ℚ) + 2) * (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1) *
                  ((n : ℚ) + 1 - (k : ℚ)) ^ 2 /
                  (((k : ℚ) + 1) ^ 3 * (2 * (k : ℚ) + 1 - (n : ℚ)) * (2 * (k : ℚ) - (n : ℚ))) := by
              rw [hc5, hc2, hc1] at hsh_k
              push_cast at hsh_k
              have hd : ((k : ℚ) + 1) ^ 3 * (2 * (k : ℚ) + 1 - (n : ℚ)) * (2 * (k : ℚ) - (n : ℚ)) ≠ 0 := by
                exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 (by positivity)) h2kn1_ne) h2kn_ne
              rw [eq_div_iff hd]
              linarith
            have d5 : ((k : ℚ) + 1) ≠ 0 := by positivity
            have hFnp1_kp1' : (F (n + 1) (k + 1) : ℚ) =
                (F (n - 1) k : ℚ) * ((n : ℚ) + (k : ℚ)) * ((n : ℚ) + (k : ℚ) + 1) *
                  ((n : ℚ) + (k : ℚ) + 2) * (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1) /
                  (((n : ℚ) - (k : ℚ)) ^ 2 * ((k : ℚ) + 1) ^ 3) := by
              rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hnk_ne) (pow_ne_zero 3 d5))]
              apply mul_right_cancel₀ (mul_ne_zero h2kn1_ne h2kn_ne)
              have e1 : (F n k : ℚ) * ((n : ℚ) - (k : ℚ)) ^ 2 =
                  (F (n - 1) k : ℚ) * ((n : ℚ) + (k : ℚ)) * (2 * (k : ℚ) - (n : ℚ) + 1) := by
                rw [hFn, div_mul_cancel₀ _ (pow_ne_zero 2 hnk_ne)]
              have e2 : (F (n + 1) k : ℚ) * ((n : ℚ) + 1 - (k : ℚ)) ^ 2 =
                  (F n k : ℚ) * ((n : ℚ) + (k : ℚ) + 1) * (2 * (k : ℚ) - (n : ℚ)) := by
                rw [hFnp1, div_mul_cancel₀ _ (pow_ne_zero 2 hnk1_ne)]
              have e3 : (F (n + 1) (k + 1) : ℚ) *
                  (((k : ℚ) + 1) ^ 3 * (2 * (k : ℚ) + 1 - (n : ℚ)) * (2 * (k : ℚ) - (n : ℚ))) =
                  (F (n + 1) k : ℚ) * ((n : ℚ) + (k : ℚ) + 2) * (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1) *
                    ((n : ℚ) + 1 - (k : ℚ)) ^ 2 := by
                rw [hFnp1_kp1, div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 d5) h2kn1_ne) h2kn_ne)]
              linear_combination ((n : ℚ) - (k : ℚ)) ^ 2 * e3 +
                ((n : ℚ) - (k : ℚ)) ^ 2 * ((n : ℚ) + (k : ℚ) + 2) * (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1) * e2 +
                ((n : ℚ) + (k : ℚ) + 1) * ((n : ℚ) + (k : ℚ) + 2) * (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1) *
                  (2 * (k : ℚ) - (n : ℚ)) * e1
            simp only [G, P3, hFnp1_kp1', hFnp1, hFn]
            push_cast
            have d1 : ((n : ℚ) + (k : ℚ)) ≠ 0 := by positivity
            have d2 : ((n : ℚ) + (k : ℚ) + 1) ≠ 0 := by positivity
            have d3 : ((n : ℚ) + ((k : ℚ) + 1)) ≠ 0 := by positivity
            have d4 : ((n : ℚ) + ((k : ℚ) + 1) + 1) ≠ 0 := by positivity
            field_simp [hnk_ne, hnk1_ne, d1, d2, d3, d4, d5]
            ring

private lemma b_rec {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℚ) + 1) ^ 3 * (b (n + 1) : ℚ) =
      (2 * (n : ℚ) + 1) * (13 * (n : ℚ) ^ 2 + 13 * (n : ℚ) + 4) * (b n : ℚ) +
      3 * (n : ℚ) * (3 * (n : ℚ) - 1) * (3 * (n : ℚ) + 1) * (b (n - 1) : ℚ) := by
  have hsum_eq :
      ∑ k ∈ 𝒬            (n + 2),
        (((n : ℚ) + 1) ^ 3 * (F (n + 1) k : ℚ) -
          (2 * (n : ℚ) + 1) * (13 * (n : ℚ) ^ 2 + 13 * (n : ℚ) + 4) * (F n k : ℚ) -
          3 * (n : ℚ) * (3 * (n : ℚ) - 1) * (3 * (n : ℚ) + 1) * (F (n - 1) k : ℚ)) =
      ∑ k ∈ 𝒬            (n + 2), (G n (k + 1) - G n k) := by
    apply 𝒳                rfl
    intro k hk
    exact zeilberger_ptwise hn (𝒷.mp               (𝒩.mp                hk))
  have htel : ∑ k ∈ 𝒬            (n + 2), (G n (k + 1) - G n k) = 0 := by
    rw [𝕄                    (G n) (n + 2), G_top, G_zero, sub_self]
  rw [htel] at hsum_eq
  have hb1 : ∑ k ∈ 𝒬            (n + 2), (F (n + 1) k : ℚ) = (b (n + 1) : ℚ) := by
    simp [b]
  have hb2 : ∑ k ∈ 𝒬            (n + 2), (F n k : ℚ) = (b n : ℚ) := by
    rw [𝓭                    ]
    have h0 : F n (n + 1) = 0 := by simp [F, 𝒦                        (by omega : n < n + 1)]
    simp [b, h0]
  have hb3 : ∑ k ∈ 𝒬            (n + 2), (F (n - 1) k : ℚ) = (b (n - 1) : ℚ) := by
    have hr : n + 2 = (n - 1 + 1) + 2 := by omega
    rw [hr, 𝓭                    , 𝓭                    ]
    have h0 : F (n - 1) (n - 1 + 1) = 0 := by
      simp [F, 𝒦                        (by omega : n - 1 < n - 1 + 1)]
    have h1 : F (n - 1) (n - 1 + 1 + 1) = 0 := by
      simp [F, 𝒦                        (by omega : n - 1 < n - 1 + 1 + 1)]
    simp [b, h0, h1]
  simp only [𝔾                     , ← 𝓉             , hb1, hb2, hb3] at hsum_eq
  linarith

/-!
## Section 2: Power series Y(X)^2 = B(X), integrality of a(n), and p = 2
-/

private lemma a_zero : a 0 = 1 := rfl
private lemma a_one : a 1 = 2 := rfl
private lemma a_two : a 2 = 22 := by norm_num [a]

private lemma a_rec (n : ℕ) :
    ((n : ℚ) + 2) ^ 2 * a (n + 2) =
      (26 * ((n : ℚ) + 1) ^ 2 + 13 * ((n : ℚ) + 1) + 2) * a (n + 1) +
        3 * (3 * ((n : ℚ) + 1) - 1) * (3 * ((n : ℚ) + 1) - 2) * a n := by
  have h : a (n + 2) =
      ((26 * ((n : ℚ) + 1) ^ 2 + 13 * ((n : ℚ) + 1) + 2) * a (n + 1) +
        3 * (3 * ((n : ℚ) + 1) - 1) * (3 * ((n : ℚ) + 1) - 2) * a n) / ((n : ℚ) + 2) ^ 2 := rfl
  rw [h]
  have hd : ((n : ℚ) + 2) ^ 2 ≠ 0 := by positivity
  field_simp

private noncomputable def Yq : ℚ⟦X⟧ := PowerSeries.mk a

private noncomputable def d1 {R : Type*} [CommRing R] (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.derivative R f

private noncomputable def d2 {R : Type*} [CommRing R] (f : R⟦X⟧) : R⟦X⟧ := d1 (d1 f)
private noncomputable def d3 {R : Type*} [CommRing R] (f : R⟦X⟧) : R⟦X⟧ := d1 (d2 f)

private lemma d1_ofNat_mul {R : Type*} [CommRing R] (n : ℕ) [n.AtLeastTwo] (f : R⟦X⟧) :
    d1 ((OfNat.ofNat n : R⟦X⟧) * f) = (OfNat.ofNat n : R⟦X⟧) * d1 f := by
  have hC : (OfNat.ofNat n : R⟦X⟧) = PowerSeries.C (OfNat.ofNat n : R) := (map_ofNat _ n).symm
  rw [hC]; unfold d1
  rw [Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]

private lemma d1_X_pow {R : Type*} [CommRing R] (n : ℕ) :
    d1 ((PowerSeries.X : R⟦X⟧) ^ n) = (n : R⟦X⟧) * (PowerSeries.X : R⟦X⟧) ^ (n - 1) := by
  unfold d1
  rw [PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one]

private lemma d1_X {R : Type*} [CommRing R] : d1 (PowerSeries.X : R⟦X⟧) = 1 :=
  PowerSeries.derivative_X

private lemma d1_one {R : Type*} [CommRing R] : d1 (1 : R⟦X⟧) = 0 :=
  PowerSeries.derivative_one

private lemma d1_mul {R : Type*} [CommRing R] (f g : R⟦X⟧) :
    d1 (f * g) = f * d1 g + g * d1 f := by
  unfold d1
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

private lemma d1_add {R : Type*} [CommRing R] (f g : R⟦X⟧) :
    d1 (f + g) = d1 f + d1 g := map_add _ f g

private lemma d1_sub {R : Type*} [CommRing R] (f g : R⟦X⟧) :
    d1 (f - g) = d1 f - d1 g := map_sub _ f g

private lemma coeff_d1 {R : Type*} [CommRing R] (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (d1 f) = PowerSeries.coeff (n + 1) f * ((n : R) + 1) := by
  simpa [d1] using PowerSeries.coeff_derivative f n

private lemma coeff_d2 {R : Type*} [CommRing R] (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (d2 f) =
      PowerSeries.coeff (n + 2) f * ((n : R) + 2) * ((n : R) + 1) := by
  rw [d2, coeff_d1, coeff_d1]
  push_cast
  ring

private lemma coeff_d3 {R : Type*} [CommRing R] (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (d3 f) =
      PowerSeries.coeff (n + 3) f * ((n : R) + 3) * ((n : R) + 2) * ((n : R) + 1) := by
  rw [d3, coeff_d1, coeff_d2]
  push_cast
  ring

private lemma coeff_X_mul_succ {R : Type*} [CommRing R] (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_succ_X_mul]

private lemma coeff_X_pow_mul_add {R : Type*} [CommRing R] (f : R⟦X⟧) (k n : ℕ) :
    PowerSeries.coeff (n + k) (PowerSeries.X ^ k * f) = PowerSeries.coeff n f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, PowerSeries.coeff_succ_X_mul, ih]

private lemma coeff_X_pow_mul_lt {R : Type*} [CommRing R] (f : R⟦X⟧) {k n : ℕ} (h : n < k) :
    PowerSeries.coeff n (PowerSeries.X ^ k * f) = 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  simp [Nat.not_le.mpr h]

private noncomputable def A_ps (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.X * (1 + PowerSeries.X) * (1 - 27 * PowerSeries.X)

private noncomputable def D_ps (R : Type*) [CommRing R] : R⟦X⟧ :=
  1 - 39 * PowerSeries.X - 54 * PowerSeries.X ^ 2

private noncomputable def E_ps (R : Type*) [CommRing R] : R⟦X⟧ :=
  2 + 6 * PowerSeries.X

private lemma A_ps_expand (R : Type*) [CommRing R] :
    A_ps R = PowerSeries.X - 26 * PowerSeries.X ^ 2 - 27 * PowerSeries.X ^ 3 := by
  unfold A_ps; ring

private lemma L2_Yq :
    A_ps ℚ * d2 Yq + D_ps ℚ * d1 Yq - E_ps ℚ * Yq = 0 := by
  ext n
  rw [map_zero, A_ps_expand, D_ps, E_ps]
  have hexp :
      (PowerSeries.X - 26 * PowerSeries.X ^ 2 - 27 * PowerSeries.X ^ 3) * d2 Yq +
        (1 - 39 * PowerSeries.X - 54 * PowerSeries.X ^ 2) * d1 Yq -
        (2 + 6 * PowerSeries.X) * Yq =
      PowerSeries.X * d2 Yq - 26 * (PowerSeries.X ^ 2 * d2 Yq) - 27 * (PowerSeries.X ^ 3 * d2 Yq) +
        d1 Yq - 39 * (PowerSeries.X * d1 Yq) - 54 * (PowerSeries.X ^ 2 * d1 Yq) -
        2 * Yq - 6 * (PowerSeries.X * Yq) := by ring
  rw [hexp]
  have h26 : ∀ f : ℚ⟦X⟧, (26 : ℚ⟦X⟧) * f = PowerSeries.C (26 : ℚ) * f := fun _ => by rw [map_ofNat]
  have h27 : ∀ f : ℚ⟦X⟧, (27 : ℚ⟦X⟧) * f = PowerSeries.C (27 : ℚ) * f := fun _ => by rw [map_ofNat]
  have h39 : ∀ f : ℚ⟦X⟧, (39 : ℚ⟦X⟧) * f = PowerSeries.C (39 : ℚ) * f := fun _ => by rw [map_ofNat]
  have h54 : ∀ f : ℚ⟦X⟧, (54 : ℚ⟦X⟧) * f = PowerSeries.C (54 : ℚ) * f := fun _ => by rw [map_ofNat]
  have h2 : ∀ f : ℚ⟦X⟧, (2 : ℚ⟦X⟧) * f = PowerSeries.C (2 : ℚ) * f := fun _ => by rw [map_ofNat]
  have h6 : ∀ f : ℚ⟦X⟧, (6 : ℚ⟦X⟧) * f = PowerSeries.C (6 : ℚ) * f := fun _ => by rw [map_ofNat]
  rw [h26, h27, h39, h54, h2, h6]
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul]
  rcases n with _ | _ | n
  · simp only [PowerSeries.coeff_zero_X_mul, coeff_X_pow_mul_lt _ (by omega : 0 < 2),
      coeff_X_pow_mul_lt _ (by omega : 0 < 3), coeff_d1, Yq, PowerSeries.coeff_mk]
    norm_num [a_zero, a_one]
  · simp only [PowerSeries.coeff_succ_X_mul, coeff_X_pow_mul_lt _ (by omega : 1 < 2),
      coeff_X_pow_mul_lt _ (by omega : 1 < 3), coeff_d1, coeff_d2, Yq, PowerSeries.coeff_mk]
    norm_num [a_zero, a_one, a_two]
  · have h3 : n + 2 < 3 ↔ n = 0 := by omega
    simp only [PowerSeries.coeff_succ_X_mul, coeff_X_pow_mul_add _ 2 n]
    rcases n with _ | n
    · simp only [coeff_X_pow_mul_lt _ (by omega : 2 < 3), coeff_d1, coeff_d2, Yq, PowerSeries.coeff_mk]
      have hrec := a_rec 1
      norm_num [a_zero, a_one, a_two] at hrec ⊢
      linarith
    · have ha3 : n + 1 + 2 = n + 3 := by omega
      rw [ha3, coeff_X_pow_mul_add _ 3 n]
      simp only [coeff_d1, coeff_d2, Yq, PowerSeries.coeff_mk]
      have hrec := a_rec (n + 2)
      push_cast at hrec ⊢
      linarith

private lemma d1_A_ps (R : Type*) [CommRing R] :
    d1 (A_ps R) = 1 - 52 * PowerSeries.X - 81 * PowerSeries.X ^ 2 := by
  rw [A_ps_expand, d1_sub, d1_sub, d1_ofNat_mul, d1_ofNat_mul, d1_X, d1_X_pow 2, d1_X_pow 3]
  push_cast; ring

private lemma d1_D_ps (R : Type*) [CommRing R] :
    d1 (D_ps R) = -39 - 108 * PowerSeries.X := by
  unfold D_ps
  rw [d1_sub, d1_sub, d1_one, d1_ofNat_mul, d1_ofNat_mul, d1_X, d1_X_pow 2]
  push_cast; ring

private lemma d1_E_ps (R : Type*) [CommRing R] :
    d1 (E_ps R) = 6 := by
  unfold E_ps
  rw [d1_add, d1_ofNat_mul, d1_X]
  have h2 : d1 (2 : R⟦X⟧) = 0 := by
    rw [← map_ofNat (PowerSeries.C (R := R)) 2]; exact PowerSeries.derivative_C
  rw [h2]; ring

private lemma L3_sq_Yq :
    let W := Yq * Yq
    A_ps ℚ * PowerSeries.X * d3 W +
      3 * PowerSeries.X * D_ps ℚ * d2 W +
      (1 - 86 * PowerSeries.X - 186 * PowerSeries.X ^ 2) * d1 W -
      4 * (1 + 6 * PowerSeries.X) * W = 0 := by
  intro W
  set L := A_ps ℚ * d2 Yq + D_ps ℚ * d1 Yq - E_ps ℚ * Yq
  have hL : L = 0 := L2_Yq
  have hdL : d1 L = 0 := by rw [hL]; simp [d1]
  have hd1W : d1 W = 2 * Yq * d1 Yq := by
    change d1 (Yq * Yq) = 2 * Yq * d1 Yq
    rw [d1_mul]; ring
  have hd2W : d2 W = 2 * Yq * d2 Yq + 2 * (d1 Yq) ^ 2 := by
    rw [d2, hd1W, mul_assoc, d1_ofNat_mul, d1_mul, ← d2]; ring
  have hd3W : d3 W = 2 * Yq * d3 Yq + 6 * d1 Yq * d2 Yq := by
    rw [d3, hd2W, d1_add, mul_assoc, d1_ofNat_mul, d1_ofNat_mul, d1_mul, ← d3, sq, d1_mul, ← d2]
    ring
  have hdL_exp :
      d1 L = A_ps ℚ * d3 Yq + (d1 (A_ps ℚ) + D_ps ℚ) * d2 Yq +
        (d1 (D_ps ℚ) - E_ps ℚ) * d1 Yq - d1 (E_ps ℚ) * Yq := by
    change d1 (A_ps ℚ * d2 Yq + D_ps ℚ * d1 Yq - E_ps ℚ * Yq) = _
    rw [d1_sub, d1_add, d1_mul, d1_mul, d1_mul, ← d3, ← d2]; ring
  have hclausen :
      A_ps ℚ * PowerSeries.X * d3 W +
        3 * PowerSeries.X * D_ps ℚ * d2 W +
        (1 - 86 * PowerSeries.X - 186 * PowerSeries.X ^ 2) * d1 W -
        4 * (1 + 6 * PowerSeries.X) * W =
      2 * PowerSeries.X * Yq * d1 L + (6 * PowerSeries.X * d1 Yq + 2 * Yq) * L := by
    rw [hd1W, hd2W, hd3W, hdL_exp, d1_A_ps, d1_D_ps, d1_E_ps]
    dsimp only [L, W]
    rw [A_ps_expand, D_ps, E_ps]
    ring
  rw [hclausen, hdL, hL]
  ring

private lemma coeff_Yq_sq_rec (n : ℕ) (hn : 1 ≤ n) :
    let c := fun k => PowerSeries.coeff k (Yq * Yq)
    ((n : ℚ) + 1) ^ 3 * c (n + 1) =
      (2 * (n : ℚ) + 1) * (13 * (n : ℚ) ^ 2 + 13 * (n : ℚ) + 4) * c n +
      3 * (n : ℚ) * (3 * (n : ℚ) - 1) * (3 * (n : ℚ) + 1) * c (n - 1) := by
  intro c
  have hL3 := congr_arg (PowerSeries.coeff n) L3_sq_Yq
  rw [map_zero] at hL3
  set W := Yq * Yq
  have hexp :
      A_ps ℚ * PowerSeries.X * d3 W +
        3 * PowerSeries.X * D_ps ℚ * d2 W +
        (1 - 86 * PowerSeries.X - 186 * PowerSeries.X ^ 2) * d1 W -
        4 * (1 + 6 * PowerSeries.X) * W =
      PowerSeries.X ^ 2 * d3 W - 26 * (PowerSeries.X ^ 3 * d3 W) - 27 * (PowerSeries.X ^ 4 * d3 W) +
        3 * (PowerSeries.X * d2 W) - 117 * (PowerSeries.X ^ 2 * d2 W) - 162 * (PowerSeries.X ^ 3 * d2 W) +
        d1 W - 86 * (PowerSeries.X * d1 W) - 186 * (PowerSeries.X ^ 2 * d1 W) -
        4 * W - 24 * (PowerSeries.X * W) := by
    rw [A_ps_expand, D_ps]; ring
  rw [hexp] at hL3
  rw [show (26 : ℚ⟦X⟧) * _ = PowerSeries.C 26 * _ by rw [map_ofNat],
      show (27 : ℚ⟦X⟧) * _ = PowerSeries.C 27 * _ by rw [map_ofNat],
      show (3 : ℚ⟦X⟧) * _ = PowerSeries.C 3 * _ by rw [map_ofNat],
      show (117 : ℚ⟦X⟧) * _ = PowerSeries.C 117 * _ by rw [map_ofNat],
      show (162 : ℚ⟦X⟧) * _ = PowerSeries.C 162 * _ by rw [map_ofNat],
      show (86 : ℚ⟦X⟧) * _ = PowerSeries.C 86 * _ by rw [map_ofNat],
      show (186 : ℚ⟦X⟧) * _ = PowerSeries.C 186 * _ by rw [map_ofNat],
      show (4 : ℚ⟦X⟧) * _ = PowerSeries.C 4 * _ by rw [map_ofNat],
      show (24 : ℚ⟦X⟧) * _ = PowerSeries.C 24 * _ by rw [map_ofNat]] at hL3
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul] at hL3
  obtain ⟨m, rfl⟩ := 𝔵                             (by omega : n ≠ 0)
  rcases m with _ | _ | _ | m
  · -- n = 1
    simp only [PowerSeries.coeff_succ_X_mul,
      coeff_X_pow_mul_lt _ (by omega : 1 < 2),
      coeff_X_pow_mul_lt _ (by omega : 1 < 3),
      coeff_X_pow_mul_lt _ (by omega : 1 < 4),
      coeff_d1, coeff_d2] at hL3
    norm_num at hL3 ⊢
    change 8 * PowerSeries.coeff 2 W = 90 * PowerSeries.coeff 1 W + 24 * PowerSeries.coeff 0 W
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    linarith
  · -- n = 2
    simp only [PowerSeries.coeff_succ_X_mul,
      coeff_X_pow_mul_add _ 2 0,
      coeff_X_pow_mul_lt _ (by omega : 2 < 3),
      coeff_X_pow_mul_lt _ (by omega : 2 < 4),
      coeff_d1, coeff_d2, coeff_d3] at hL3
    norm_num at hL3 ⊢
    change 27 * PowerSeries.coeff 3 W = 410 * PowerSeries.coeff 2 W + 210 * PowerSeries.coeff 1 W
    linarith
  · -- n = 3
    simp only [PowerSeries.coeff_succ_X_mul,
      coeff_X_pow_mul_add _ 2 1,
      coeff_X_pow_mul_add _ 3 0,
      coeff_X_pow_mul_lt _ (by omega : 3 < 4),
      coeff_d1, coeff_d2, coeff_d3] at hL3
    norm_num at hL3 ⊢
    change 64 * PowerSeries.coeff 4 W = 1120 * PowerSeries.coeff 3 W + 720 * PowerSeries.coeff 2 W
    linarith
  · -- n = m + 4
    have h4 : m + 4 = (m + 2) + 2 := by omega
    have h3 : m + 4 = (m + 1) + 3 := by omega
    have h4' : m + 4 = m + 4 := rfl
    rw [show PowerSeries.coeff (m + 1 + 1 + 1 + 1) (PowerSeries.X ^ 2 * d3 W) =
          PowerSeries.coeff (m + 2) (d3 W) from coeff_X_pow_mul_add _ 2 (m + 2),
        show PowerSeries.coeff (m + 1 + 1 + 1 + 1) (PowerSeries.X ^ 3 * d3 W) =
          PowerSeries.coeff (m + 1) (d3 W) from coeff_X_pow_mul_add _ 3 (m + 1),
        show PowerSeries.coeff (m + 1 + 1 + 1 + 1) (PowerSeries.X ^ 4 * d3 W) =
          PowerSeries.coeff m (d3 W) from coeff_X_pow_mul_add _ 4 m,
        show PowerSeries.coeff (m + 1 + 1 + 1 + 1) (PowerSeries.X * d2 W) =
          PowerSeries.coeff (m + 3) (d2 W) from PowerSeries.coeff_succ_X_mul _ _,
        show PowerSeries.coeff (m + 1 + 1 + 1 + 1) (PowerSeries.X ^ 2 * d2 W) =
          PowerSeries.coeff (m + 2) (d2 W) from coeff_X_pow_mul_add _ 2 (m + 2),
        show PowerSeries.coeff (m + 1 + 1 + 1 + 1) (PowerSeries.X ^ 3 * d2 W) =
          PowerSeries.coeff (m + 1) (d2 W) from coeff_X_pow_mul_add _ 3 (m + 1),
        show PowerSeries.coeff (m + 1 + 1 + 1 + 1) (PowerSeries.X * d1 W) =
          PowerSeries.coeff (m + 3) (d1 W) from PowerSeries.coeff_succ_X_mul _ _,
        show PowerSeries.coeff (m + 1 + 1 + 1 + 1) (PowerSeries.X ^ 2 * d1 W) =
          PowerSeries.coeff (m + 2) (d1 W) from coeff_X_pow_mul_add _ 2 (m + 2),
        show PowerSeries.coeff (m + 1 + 1 + 1 + 1) (PowerSeries.X * W) =
          PowerSeries.coeff (m + 3) W from PowerSeries.coeff_succ_X_mul _ _] at hL3
    simp only [coeff_d1, coeff_d2, coeff_d3] at hL3
    have hs1 : m + 2 + 3 = m + 5 := by omega
    have hs2 : m + 1 + 3 = m + 4 := by omega
    have hs3 : m + 3 + 2 = m + 5 := by omega
    have hs4 : m + 2 + 2 = m + 4 := by omega
    have hs5 : m + 1 + 2 = m + 3 := by omega
    have hs6 : m + 1 + 1 + 1 + 1 + 1 = m + 5 := by omega
    have hs7 : m + 3 + 1 = m + 4 := by omega
    have hs8 : m + 2 + 1 = m + 3 := by omega
    have hs9 : m + 1 + 1 + 1 + 1 - 1 = m + 3 := by omega
    have hs10 : m + 1 + 1 + 1 + 1 = m + 4 := by omega
    simp only [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10] at hL3 ⊢
    change (((m + 4 : ℕ) : ℚ) + 1) ^ 3 * PowerSeries.coeff (m + 5) W =
      (2 * ((m + 4 : ℕ) : ℚ) + 1) * (13 * ((m + 4 : ℕ) : ℚ) ^ 2 + 13 * ((m + 4 : ℕ) : ℚ) + 4) *
        PowerSeries.coeff (m + 4) W +
      3 * ((m + 4 : ℕ) : ℚ) * (3 * ((m + 4 : ℕ) : ℚ) - 1) * (3 * ((m + 4 : ℕ) : ℚ) + 1) *
        PowerSeries.coeff (m + 3) W
    push_cast at hL3 ⊢
    linarith

private lemma coeff_Yq_sq (n : ℕ) : PowerSeries.coeff n (Yq * Yq) = (b n : ℚ) := by
  induction n using 𝓏                       with
  | h n ih =>
    rcases n with _ | _ | n
    · rw [PowerSeries.coeff_mul, 𝔪                           , 𝔡                   ]
      simp [Yq, a_zero, b_zero]
    · rw [PowerSeries.coeff_mul,
        𝒲                                             (fun i j => PowerSeries.coeff i Yq * PowerSeries.coeff j Yq)]
      simp [𝓭                    , Yq, a_zero, a_one, b_one]
      norm_num
    · have hrec1 := coeff_Yq_sq_rec (n + 1) (by omega)
      have hrec2 := b_rec (n := n + 1) (by omega)
      simp only [𝓫                 ] at hrec1 hrec2
      rw [ih (n + 1) (by omega), ih n (by omega)] at hrec1
      have hpos : (((n + 1 : ℕ) : ℚ) + 1) ^ 3 ≠ 0 := by positivity
      exact mul_left_cancel₀ hpos (hrec1.trans hrec2.symm)

private lemma a_eq_sum_conv (n : ℕ) :
    ∑ k ∈ 𝒬            (n + 1), a k * a (n - k) = (b n : ℚ) := by
  have h := coeff_Yq_sq n
  rw [PowerSeries.coeff_mul, 𝒲                                             (fun i j => PowerSeries.coeff i Yq * PowerSeries.coeff j Yq)] at h
  simpa [Yq] using h

private lemma exists_aZ_and_even :
    ∀ n : ℕ, ∃ z : ℤ, (z : ℚ) = a n ∧ (1 ≤ n → 2 ∣ z) := by
  intro n
  induction n using 𝓏                       with
  | h n ih =>
    rcases n with _ | n
    · exact ⟨1, by simp [a_zero], fun h => by omega⟩
    · let f : ℕ → ℤ := fun k => if hk : k < n + 1 then (ih k hk).choose else 0
      have hf_eq : ∀ k (hk : k < n + 1), (f k : ℚ) = a k := fun k hk => by
        simp only [f, dif_pos hk]; exact (ih k hk).choose_spec.1
      have hf_even : ∀ k (hk : k < n + 1), 1 ≤ k → 2 ∣ f k := fun k hk h1 => by
        simp only [f, dif_pos hk]; exact (ih k hk).choose_spec.2 h1
      set S : ℤ := ∑ k ∈ 𝔴          1 (n + 1), f k * f (n + 1 - k)
      have h4S : (4 : ℤ) ∣ S := by
        apply 𝕘             
        intro k hk
        have hk1 : 1 ≤ k := (𝔃.mp              hk).1
        have hkn : k < n + 1 := (𝔃.mp              hk).2
        obtain ⟨u, hu⟩ := hf_even k hkn hk1
        obtain ⟨v, hv⟩ := hf_even (n + 1 - k) (by omega) (by omega)
        rw [hu, hv]
        exact ⟨u * v, by ring⟩
      have h4b : (4 : ℤ) ∣ (b (n + 1) : ℤ) := by
        exact_mod_cast four_dvd_b (by omega : 1 ≤ n + 1)
      have h4diff : (4 : ℤ) ∣ ((b (n + 1) : ℤ) - S) := dvd_sub h4b h4S
      obtain ⟨q, hq⟩ := h4diff
      refine ⟨2 * q, ?_, fun _ => ⟨q, rfl⟩⟩
      have hconv := a_eq_sum_conv (n + 1)
      have hsplit :
          ∑ k ∈ 𝒬            (n + 2), a k * a (n + 1 - k) =
            2 * a (n + 1) + ∑ k ∈ 𝔴          1 (n + 1), a k * a (n + 1 - k) := by
        rw [𝓭                    , 𝕟           , a_zero, mul_one]
        rw [show 𝒬            (n + 1) = insert 0 (𝔴          1 (n + 1)) by
          ext x; simp only [𝒩               , 𝔩                , 𝔃             ]; omega]
        rw [𝖃                 (by simp), Nat.sub_zero, a_zero, one_mul]
        ring
      have hS_rat : (S : ℚ) = ∑ k ∈ 𝔴          1 (n + 1), a k * a (n + 1 - k) := by
        simp only [S, 𝔉           , 𝔊           ]
        apply 𝒳                rfl
        intro k hk
        have hkn : k < n + 1 := (𝔃.mp              hk).2
        have hk1 : 1 ≤ k := (𝔃.mp              hk).1
        rw [hf_eq k hkn, hf_eq (n + 1 - k) (by omega)]
      have hq_rat : ((b (n + 1) : ℚ)) - (S : ℚ) = 4 * (q : ℚ) := by
        exact_mod_cast hq
      push_cast
      linarith

private noncomputable def aZ (n : ℕ) : ℤ := (exists_aZ_and_even n).choose

private lemma aZ_cast (n : ℕ) : (aZ n : ℚ) = a n := (exists_aZ_and_even n).choose_spec.1

private lemma two_dvd_aZ {n : ℕ} (hn : 1 ≤ n) : 2 ∣ aZ n :=
  (exists_aZ_and_even n).choose_spec.2 hn

private lemma aZ_zero : aZ 0 = 1 := by
  have h : (aZ 0 : ℚ) = (1 : ℚ) := by rw [aZ_cast, a_zero]
  exact_mod_cast h

private lemma aZ_one : aZ 1 = 2 := by
  have h : (aZ 1 : ℚ) = (2 : ℚ) := by rw [aZ_cast, a_one]
  exact_mod_cast h

private lemma aZ_conv (n : ℕ) :
    ∑ k ∈ 𝒬            (n + 1), aZ k * aZ (n - k) = (b n : ℤ) := by
  have h : ((∑ k ∈ 𝒬            (n + 1), aZ k * aZ (n - k) : ℤ) : ℚ) = ((b n : ℤ) : ℚ) := by
    simp only [𝔉           , 𝔊           , aZ_cast, 𝓿               ]
    exact a_eq_sum_conv n
  exact_mod_cast h

private lemma aZ_rec (n : ℕ) :
    ((n : ℤ) + 2) ^ 2 * aZ (n + 2) =
      (26 * ((n : ℤ) + 1) ^ 2 + 13 * ((n : ℤ) + 1) + 2) * aZ (n + 1) +
        3 * (3 * ((n : ℤ) + 1) - 1) * (3 * ((n : ℤ) + 1) - 2) * aZ n := by
  have h := a_rec n
  rw [← aZ_cast, ← aZ_cast, ← aZ_cast] at h
  exact_mod_cast h

private lemma main_p_eq_two {n : ℕ} (hn : 1 ≤ n) :
    ∃ z : ℤ, a n - ((𝓈          2 n).map a).prod = (2 : ℚ) * (z : ℚ) := by
  have hne : 𝓈          2 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hlast_ne : (𝓈          2 n).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 2 (by omega)
  have hlast_mem : (𝓈          2 n).getLast hne ∈ 𝓈          2 n := 𝖑                hne
  have hlast_lt : (𝓈          2 n).getLast hne < 2 := Nat.digits_lt_base (by omega) hlast_mem
  have hlast_eq : (𝓈          2 n).getLast hne = 1 := by omega
  have h1_mem : 1 ∈ 𝓈          2 n := hlast_eq ▸ hlast_mem
  have hprod_dvd : (2 : ℤ) ∣ ((𝓈          2 n).map aZ).prod := by
    have h2_mem : (2 : ℤ) ∈ (𝓈          2 n).map aZ := by
      rw [← aZ_one]
      exact 𝖏                   h1_mem
    exact 𝖒             h2_mem
  have hdvd : (2 : ℤ) ∣ (aZ n - ((𝓈          2 n).map aZ).prod) :=
    dvd_sub (two_dvd_aZ hn) hprod_dvd
  obtain ⟨z, hz⟩ := hdvd
  refine ⟨z, ?_⟩
  have hmap : ((𝓈          2 n).map a).prod = (((𝓈          2 n).map aZ).prod : ℚ) := by
    rw [𝕖                 , 𝕝           ]
    congr 1
    apply 𝕌                  
    intro d _
    exact (aZ_cast d).symm
  rw [← aZ_cast, hmap]
  exact_mod_cast hz

/-!
## Section 3: Lucas congruence for b(n) mod p, polynomial Qp, and Bp = Qp * frobP Bp
-/

private lemma F_mod_p_mul {p : ℕ} [Fact p.Prime] (m j r s : ℕ) (hr : r < p) (hs : s < p) :
    (F (p * m + r) (p * j + s) : ZMod p) = (F m j : ZMod p) * (F r s : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hluc : ∀ u v : ℕ, (u.choose v : ZMod p) =
      ((u % p).choose (v % p) : ZMod p) * ((u / p).choose (v / p) : ZMod p) := by
    intro u v
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := u) (k := v)
    simpa [𝓓           ] using (𝓜                           _ _ p).mpr h
  have hdiv_r : (p * m + r) / p = m := by
    rw [𝔂               hp.pos, 𝓵                hr, add_zero]
  have hmod_r : (p * m + r) % p = r := by
    rw [𝓁              , 𝒴                hr]
  have hdiv_s : (p * j + s) / p = j := by
    rw [𝔂               hp.pos, 𝓵                hs, add_zero]
  have hmod_s : (p * j + s) % p = s := by
    rw [𝓁              , 𝒴                hs]
  have hc1 : ((p * m + r).choose (p * j + s) : ZMod p) =
      (r.choose s : ZMod p) * (m.choose j : ZMod p) := by
    rw [hluc, hmod_r, hmod_s, hdiv_r, hdiv_s]
  by_cases hrs : r < s
  · have hzero : r.choose s = 0 := 𝒦                        hrs
    simp only [F, 𝓓           , 𝔮           , hc1, hzero, 𝓑            , zero_mul, mul_zero,
      zero_pow two_ne_zero]
  · push Not at hrs
    by_cases h2s : p ≤ 2 * s
    · have h2s_lt : 2 * s - p < s := by omega
      have h2s_mod : (2 * (p * j + s)) % p = 2 * s - p := by
        have hEq : 2 * (p * j + s) = p * (2 * j + 1) + (2 * s - p) := by
          calc 2 * (p * j + s) = p * (2 * j) + 2 * s := by ring
            _ = p * (2 * j) + (p + (2 * s - p)) := by omega
            _ = p * (2 * j + 1) + (2 * s - p) := by ring
        rw [hEq, 𝓁              , 𝒴                (by omega)]
      have hzeroL : ((2 * (p * j + s)).choose (p * m + r) : ZMod p) = 0 := by
        rw [hluc, h2s_mod, hmod_r, 𝒦                        (by omega : 2 * s - p < r)]
        simp
      have hzeroR : ((r + s).choose s : ZMod p) = 0 := by
        have hsum_ge : p ≤ r + s := by omega
        have hsum_mod : (r + s) % p = r + s - p := by
          have hEq : r + s = p * 1 + (r + s - p) := by omega
          conv_lhs => rw [hEq]
          rw [𝓁              , 𝒴                (by omega)]
        rw [hluc, hsum_mod, 𝒴                hs,
          𝒦                        (by omega : r + s - p < s)]
        simp
      simp only [F, 𝓓           , 𝔮           , hzeroL, hzeroR, mul_zero, zero_mul]
    · by_cases hsum : p ≤ r + s
      · have hsum_mod : (r + s) % p = r + s - p := by
          have hEq : r + s = p * 1 + (r + s - p) := by omega
          conv_lhs => rw [hEq]
          rw [𝓁              , 𝒴                (by omega)]
        have hsum_modL : (p * m + r + (p * j + s)) % p = r + s - p := by
          have hEq : p * m + r + (p * j + s) = p * (m + j + 1) + (r + s - p) := by
            calc p * m + r + (p * j + s) = p * (m + j) + (r + s) := by ring
              _ = p * (m + j) + (p + (r + s - p)) := by omega
              _ = p * (m + j + 1) + (r + s - p) := by ring
          rw [hEq, 𝓁              , 𝒴                (by omega)]
        have hzeroL : ((p * m + r + (p * j + s)).choose (p * j + s) : ZMod p) = 0 := by
          rw [hluc, hsum_modL, hmod_s, 𝒦                        (by omega : r + s - p < s)]
          simp
        have hzeroR : ((r + s).choose s : ZMod p) = 0 := by
          rw [hluc, hsum_mod, 𝒴                hs, 𝒦                        (by omega : r + s - p < s)]
          simp
        simp only [F, 𝓓           , 𝔮           , hzeroL, hzeroR, mul_zero]
      · -- No carries in 2*s or r+s!
        have h2s_mod : (2 * (p * j + s)) % p = 2 * s := by
          have : 2 * (p * j + s) = p * (2 * j) + 2 * s := by ring
          rw [this, 𝓁              , 𝒴                (by omega)]
        have h2s_div : (2 * (p * j + s)) / p = 2 * j := by
          have : 2 * (p * j + s) = p * (2 * j) + 2 * s := by ring
          rw [this, 𝔂               hp.pos, 𝓵                (by omega), add_zero]
        have hsum_mod : (p * m + r + (p * j + s)) % p = r + s := by
          have : p * m + r + (p * j + s) = p * (m + j) + (r + s) := by ring
          rw [this, 𝓁              , 𝒴                (by omega)]
        have hsum_div : (p * m + r + (p * j + s)) / p = m + j := by
          have : p * m + r + (p * j + s) = p * (m + j) + (r + s) := by ring
          rw [this, 𝔂               hp.pos, 𝓵                (by omega), add_zero]
        have hc2 : ((2 * (p * j + s)).choose (p * m + r) : ZMod p) =
            ((2 * s).choose r : ZMod p) * ((2 * j).choose m : ZMod p) := by
          rw [hluc, h2s_mod, hmod_r, h2s_div, hdiv_r]
        have hc3 : ((p * m + r + (p * j + s)).choose (p * j + s) : ZMod p) =
            ((r + s).choose s : ZMod p) * ((m + j).choose j : ZMod p) := by
          rw [hluc, hsum_mod, hmod_s, hsum_div, hdiv_s]
        simp only [F, 𝓓           , 𝔮           , hc1, hc2, hc3]
        ring

private lemma b_lucas {p : ℕ} [Fact p.Prime] (m r : ℕ) (hr : r < p) :
    (b (p * m + r) : ZMod p) = (b m : ZMod p) * (b r : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hb_ext : ∀ n N : ℕ, n < N →
      (b n : ZMod p) = ∑ k ∈ 𝒬            N, (F n k : ZMod p) := by
    intro n N hN
    unfold b
    rw [𝔇           ]
    apply 𝓸                 (𝔨                 (by omega : n + 1 ≤ N))
    intro k _ hk
    have hgt : n < k := by
      simp only [𝒩               ] at hk; omega
    simp [F, 𝒦                        hgt]
  rw [hb_ext (p * m + r) (p * (m + 1)) (by nlinarith),
      hb_ext r p hr]
  unfold b
  rw [𝔇           , 𝖀                 ]
  rw [← 𝕽                  ]
  let e : ℕ × ℕ → ℕ := fun x => p * x.1 + x.2
  have hinj : ∀ a ∈ 𝒬            (m + 1) ×ˢ 𝒬            p,
      ∀ c ∈ 𝒬            (m + 1) ×ˢ 𝒬            p, e a = e c → a = c := by
    intro ⟨j1, s1⟩ h1 ⟨j2, s2⟩ h2 heq
    simp only [𝔄                 , 𝒩               ] at h1 h2
    have hq : j1 = j2 := by
      have := congr_arg (· / p) heq
      simpa [e, 𝔂               hp.pos, 𝓵                h1.2, 𝓵                h2.2] using this
    have hr' : s1 = s2 := by
      have := congr_arg (· % p) heq
      simpa [e, 𝓁              , 𝒴                h1.2, 𝒴                h2.2] using this
    exact Prod.ext hq hr'
  have hbij : 𝖆          (𝒬            (p * (m + 1))) (fun k => (F (p * m + r) k : ZMod p)) =
      ∑ x ∈ 𝒬            (m + 1) ×ˢ 𝒬            p, (F (p * m + r) (e x) : ZMod p) := by
    symm
    apply 𝔀               e
    · intro ⟨j, s⟩ hx
      simp only [𝔄                 , 𝒩               , e] at hx ⊢
      nlinarith
    · exact hinj
    · intro k hk
      simp only [𝓗             , 𝒩               ] at hk
      refine ⟨(k / p, k % p), ?_, ?_⟩
      · simp only [𝓗             , 𝔄                 , 𝒩               ]
        exact ⟨Nat.div_lt_of_lt_mul (by linarith), 𝕔          k hp.pos⟩
      · simp [e, 𝔛              ]
    · intro _ _; rfl
  rw [hbij]
  apply 𝒳                rfl
  intro ⟨j, s⟩ hx
  simp only [𝔄                 , 𝒩               ] at hx
  exact F_mod_p_mul m j r s hr hx.2

private lemma b_mod_p_eq_zero_of_gt {p r : ℕ} [Fact p.Prime] (hr1 : 2 * (p / 3) < r) (hr2 : r < p) :
    (b r : ZMod p) = 0 := by
  have hp : p.Prime := Fact.out
  unfold b
  rw [𝔇           ]
  apply 𝓔                 
  intro k hk
  have hkr : k ≤ r := 𝒷.mp               (𝒩.mp                hk)
  by_cases h2k : 2 * k < r
  · simp [F, 𝒦                        h2k]
  · have hsum : p ≤ r + k := by omega
    have hsum_mod : (r + k) % p = r + k - p := by
      have hEq : r + k = p * 1 + (r + k - p) := by omega
      conv_lhs => rw [hEq]
      rw [𝓁              , 𝒴                (by omega)]
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := r + k) (k := k)
    have hzero : ((r + k).choose k : ZMod p) = 0 := by
      have h' : ((r + k).choose k : ZMod p) =
          (((r + k) % p).choose (k % p) : ZMod p) * (((r + k) / p).choose (k / p) : ZMod p) := by
        simpa [𝓓           ] using (𝓜                           _ _ p).mpr hluc
      rw [h', hsum_mod, 𝒴                (by omega : k < p),
        𝒦                        (by omega : r + k - p < k)]
      simp
    simp [F, hzero]

private lemma choose_ne_zero_mod_p {p n k : ℕ} [Fact p.Prime] (hkn : k ≤ n) (hnp : n < p) :
    (n.choose k : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  intro h
  have hdvd : p ∣ n.choose k := (𝒰                        _ _).mp h
  have hfact := 𝒥                                      hkn
  have hdvd_f : p ∣ n.factorial := by
    rw [← hfact]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
  have hle : p ≤ n := hp.dvd_factorial.mp hdvd_f
  omega

private lemma b_top_ne_zero {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p) :
    (b (2 * (p / 3)) : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hmod3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have hnd : ¬ 3 ∣ p := fun h => by
      have := (𝒻                          𝕙               hp).mp h
      omega
    omega
  set m := p / 3
  rcases hmod3 with h1 | h2
  · -- p = 3*m + 1, r = 2*m: only k = m survives!
    have hp_eq : p = 3 * m + 1 := by omega
    have hsum : (b (2 * m) : ZMod p) = (F (2 * m) m : ZMod p) := by
      unfold b
      rw [𝔇           ]
      rw [𝓆                    m]
      · intro k hk hkm
        have hkr : k ≤ 2 * m := 𝒷.mp               (𝒩.mp                hk)
        by_cases hlt : k < m
        · simp [F, 𝒦                        (by omega : 2 * k < 2 * m)]
        · have hgt : m < k := by omega
          have hsum_ge : p ≤ 2 * m + k := by omega
          have hsum_mod : (2 * m + k) % p = 2 * m + k - p := by
            have hEq : 2 * m + k = p * 1 + (2 * m + k - p) := by omega
            conv_lhs => rw [hEq]
            rw [𝓁              , 𝒴                (by omega)]
          have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := 2 * m + k) (k := k)
          have hzero : ((2 * m + k).choose k : ZMod p) = 0 := by
            have h' : ((2 * m + k).choose k : ZMod p) =
                (((2 * m + k) % p).choose (k % p) : ZMod p) * (((2 * m + k) / p).choose (k / p) : ZMod p) := by
              simpa [𝓓           ] using (𝓜                           _ _ p).mpr hluc
            rw [h', hsum_mod, 𝒴                (by omega : k < p),
              𝒦                        (by omega : 2 * m + k - p < k)]
            simp
          simp [F, hzero]
      · intro hm; simp at hm; omega
    rw [hsum]
    unfold F
    rw [𝓱              , mul_one]
    push_cast
    exact mul_ne_zero (pow_ne_zero 2 (choose_ne_zero_mod_p (by omega) (by omega)))
      (choose_ne_zero_mod_p (by omega) (by omega))
  · -- p = 3*m + 2, r = 2*m: k = m and k = m + 1 survive!
    have hp_eq : p = 3 * m + 2 := by omega
    have hm3 : 3 ≤ m := by omega
    have hsum : (b (2 * m) : ZMod p) = (F (2 * m) m : ZMod p) + (F (2 * m) (m + 1) : ZMod p) := by
      unfold b
      rw [𝔇           ]
      have hsub : ({m, m + 1} : Finset ℕ) ⊆ 𝒬            (2 * m + 1) := by
        intro x hx; simp only [𝔩                , 𝔢                   , 𝒩               ] at hx ⊢; omega
      rw [← 𝓸                 hsub]
      · rw [𝕾               (by omega)]
      · intro k hk hnot
        have hkr : k ≤ 2 * m := 𝒷.mp               (𝒩.mp                hk)
        simp only [𝔩                , 𝔢                   , not_or] at hnot
        by_cases hlt : k < m
        · simp [F, 𝒦                        (by omega : 2 * k < 2 * m)]
        · have hgt : m + 2 ≤ k := by omega
          have hsum_ge : p ≤ 2 * m + k := by omega
          have hsum_mod : (2 * m + k) % p = 2 * m + k - p := by
            have hEq : 2 * m + k = p * 1 + (2 * m + k - p) := by omega
            conv_lhs => rw [hEq]
            rw [𝓁              , 𝒴                (by omega)]
          have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := 2 * m + k) (k := k)
          have hzero : ((2 * m + k).choose k : ZMod p) = 0 := by
            have h' : ((2 * m + k).choose k : ZMod p) =
                (((2 * m + k) % p).choose (k % p) : ZMod p) * (((2 * m + k) / p).choose (k / p) : ZMod p) := by
              simpa [𝓓           ] using (𝓜                           _ _ p).mpr hluc
            rw [h', hsum_mod, 𝒴                (by omega : k < p),
              𝒦                        (by omega : 2 * m + k - p < k)]
            simp
          simp [F, hzero]
    rw [hsum]
    -- Ratio: F(2m, m+1) * (m+1)^3 * 2 = F(2m, m) * (3m+1) * (2m+2) * (2m+1) * m^2
    -- In ZMod p (where 3m+2 = 0): 3m+1 = -1, 2m+2 = -m, 2m+1 = -m-1
    -- Actually even simpler: directly prove the exact Nat identity!
    have hnat : F (2 * m) (m + 1) * (m + 1) ^ 3 * 2 =
        F (2 * m) m * (3 * m + 1) * (2 * m + 2) * (2 * m + 1) * m ^ 2 := by
      unfold F
      have f1 := 𝒥                                      (by omega : m + 1 ≤ 2 * m)
      have f2 := 𝒥                                      (by omega : m ≤ 2 * m)
      have f3 := 𝒥                                      (by omega : 2 * m ≤ 2 * (m + 1))
      have f4 : (2 * m).choose (2 * m) = 1 := 𝓱               _
      have f5 := 𝒥                                      (by omega : m + 1 ≤ 2 * m + (m + 1))
      have f6 := 𝒥                                      (by omega : m ≤ 2 * m + m)
      have s1 : 2 * m - (m + 1) = m - 1 := by omega
      have s2 : 2 * m - m = m := by omega
      have s3 : 2 * (m + 1) - 2 * m = 2 := by omega
      have s5 : 2 * m + (m + 1) - (m + 1) = 2 * m := by omega
      have s6 : 2 * m + m - m = 2 * m := by omega
      rw [s1] at f1; rw [s2] at f2; rw [s3] at f3; rw [s5] at f5; rw [s6] at f6
      rw [f4]
      set D := (m - 1).factorial ^ 2 * m.factorial ^ 3 * (2 * m).factorial ^ 2
      have hD : 0 < D := by positivity
      apply 𝒾                          hD
      have hmf1 : m.factorial = m * (m - 1).factorial := by
        have : m = (m - 1) + 1 := by omega
        conv_lhs => rw [this, 𝒯                 ]
        rw [← this]
      have hmf2 : (m + 1).factorial = (m + 1) * m.factorial := 𝒯                  m
      have h2mf : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
        have : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [this, 𝒯                 , 𝒯                 ]; ring
      have h3mf : (2 * m + (m + 1)).factorial = (3 * m + 1) * (2 * m + m).factorial := by
        have : 2 * m + (m + 1) = (2 * m + m) + 1 := by omega
        rw [this, 𝒯                 ]; ring
      calc
        (2 * m).choose (m + 1) ^ 2 * (2 * (m + 1)).choose (2 * m) * (2 * m + (m + 1)).choose (m + 1) *
            (m + 1) ^ 3 * 2 * D
            = ((2 * m).choose (m + 1) * ((m + 1) * m.factorial) * (m - 1).factorial) ^ 2 *
              ((2 * (m + 1)).choose (2 * m) * (2 * m).factorial * 𝔧             2) *
              ((2 * m + (m + 1)).choose (m + 1) * ((m + 1) * m.factorial) * (2 * m).factorial) := by
                simp only [D, Nat.factorial_two]; ring
        _ = ((2 * m).choose (m + 1) * (m + 1).factorial * (m - 1).factorial) ^ 2 *
              ((2 * (m + 1)).choose (2 * m) * (2 * m).factorial * 𝔧             2) *
              ((2 * m + (m + 1)).choose (m + 1) * (m + 1).factorial * (2 * m).factorial) := by
                rw [← hmf2]
        _ = (2 * m).factorial ^ 2 * (2 * (m + 1)).factorial * (2 * m + (m + 1)).factorial := by
              rw [f1, f3, f5]
        _ = (2 * m).factorial ^ 2 * ((2 * m + 2) * (2 * m + 1) * (2 * m).factorial) *
              ((3 * m + 1) * (2 * m + m).factorial) := by rw [h2mf, h3mf]
        _ = (3 * m + 1) * (2 * m + 2) * (2 * m + 1) * (2 * m).factorial *
              ((2 * m).factorial ^ 2 * (2 * m + m).factorial) := by ring
        _ = (3 * m + 1) * (2 * m + 2) * (2 * m + 1) * (2 * m).factorial *
              (((2 * m).choose m * m.factorial * m.factorial) ^ 2 *
                ((2 * m + m).choose m * m.factorial * (2 * m).factorial)) := by rw [f2, f6]
        _ = (2 * m).choose m ^ 2 * 1 * (2 * m + m).choose m *
              (3 * m + 1) * (2 * m + 2) * (2 * m + 1) *
              ((m * (m - 1).factorial) ^ 2 * m.factorial ^ 3 * (2 * m).factorial ^ 2) := by
                rw [← hmf1]; ring
        _ = (2 * m).choose m ^ 2 * 1 * (2 * m + m).choose m *
              (3 * m + 1) * (2 * m + 2) * (2 * m + 1) * m ^ 2 * D := by simp only [D]; ring
    have hF0 : (F (2 * m) m : ZMod p) ≠ 0 := by
      unfold F
      rw [𝓱              , mul_one]
      push_cast
      exact mul_ne_zero (pow_ne_zero 2 (choose_ne_zero_mod_p (by omega) (by omega)))
        (choose_ne_zero_mod_p (by omega) (by omega))
    have hmod : (F (2 * m) (m + 1) : ZMod p) * ((m : ZMod p) + 1) ^ 3 * 2 =
        (F (2 * m) m : ZMod p) * (3 * (m : ZMod p) + 1) * (2 * (m : ZMod p) + 2) *
          (2 * (m : ZMod p) + 1) * (m : ZMod p) ^ 2 := by
      have hcast := congr_arg (fun k : ℕ => (k : ZMod p)) hnat
      push_cast at hcast
      exact hcast
    have h3m2 : (3 * (m : ZMod p) + 2 : ZMod p) = 0 := by
      have : ((3 * m + 2 : ℕ) : ZMod p) = 0 := by rw [← hp_eq]; exact 𝕕                 p
      push_cast at this; exact this
    have hm1_ne : ((m : ZMod p) + 1) ≠ 0 := by
      intro hz
      have hdvd : p ∣ (m + 1) := (𝒰                        (m + 1) p).mp (by push_cast; exact hz)
      have := 𝓋             (by omega) hdvd
      omega
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro hz
      have hdvd : p ∣ 2 := (𝒰                        2 p).mp (by norm_cast)
      have := 𝓋             (by omega) hdvd
      omega
    intro hsum0
    have hF1 : (F (2 * m) (m + 1) : ZMod p) = -(F (2 * m) m : ZMod p) := eq_neg_of_add_eq_zero_right hsum0
    rw [hF1] at hmod
    have hpoly : (F (2 * m) m : ZMod p) *
        (-(((m : ZMod p) + 1) ^ 3 * 2) -
          (3 * (m : ZMod p) + 1) * (2 * (m : ZMod p) + 2) * (2 * (m : ZMod p) + 1) * (m : ZMod p) ^ 2) = 0 := by
      linear_combination hmod
    have hfac := (mul_eq_zero.mp hpoly).resolve_left hF0
    -- Multiply by 3^4 = 81 and substitute 3*m = -2!
    have h3m : (3 : ZMod p) * (m : ZMod p) = -2 := eq_neg_of_add_eq_zero_left h3m2
    have hcalc : (81 : ZMod p) *
        (-(((m : ZMod p) + 1) ^ 3 * 2) -
          (3 * (m : ZMod p) + 1) * (2 * (m : ZMod p) + 2) * (2 * (m : ZMod p) + 1) * (m : ZMod p) ^ 2) =
        -14 := by
      have h1 : (81 : ZMod p) * (-(((m : ZMod p) + 1) ^ 3 * 2) -
          (3 * (m : ZMod p) + 1) * (2 * (m : ZMod p) + 2) * (2 * (m : ZMod p) + 1) * (m : ZMod p) ^ 2) =
        -6 * (3 * (m : ZMod p) + 3) ^ 3 -
          (3 * (m : ZMod p) + 1) * (2 * (3 * (m : ZMod p)) + 6) * (2 * (3 * (m : ZMod p)) + 3) * (3 * (m : ZMod p)) ^ 2 := by ring
      rw [h1, h3m]
      ring
    rw [hfac, mul_zero] at hcalc
    have h14 : ((14 : ℕ) : ZMod p) = 0 := by
      have : (14 : ZMod p) = 0 := by linear_combination hcalc
      exact_mod_cast this
    have hdvd14 : p ∣ 14 := (𝒰                        14 p).mp h14
    have h14f : p ∣ 2 ∨ p ∣ 7 := hp.dvd_mul.mp (show p ∣ 2 * 7 from hdvd14)
    rcases h14f with h2' | h7'
    · have := 𝓋             (by omega) h2'; omega
    · have := 𝓋             (by omega) h7'; omega

private noncomputable def Qp (p : ℕ) : (ZMod p)[X] :=
  ∑ r ∈ 𝒬            p, 𝒞            (b r : ZMod p) * 𝒢            ^ r

private lemma Qp_coeff (p r : ℕ) :
    (Qp p).coeff r = if r < p then (b r : ZMod p) else 0 := by
  unfold Qp
  simp only [𝓚                          , 𝒹                     , 𝓂                     , mul_ite,
    mul_one, mul_zero, 𝖂                , 𝒩               ]

private lemma Qp_eval_zero (p : ℕ) [Fact p.Prime] : (Qp p).eval 0 = 1 := by
  have hp : p.Prime := Fact.out
  rw [← 𝓴                                 , Qp_coeff, if_pos hp.pos, b_zero]
  simp

private lemma Qp_natDegree {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p) :
    (Qp p).natDegree = 2 * (p / 3) := by
  apply 𝔅                                             
  · rw [𝔐                                        ]
    intro r hr
    rw [Qp_coeff]
    split_ifs with hlt
    · exact b_mod_p_eq_zero_of_gt hr hlt
    · rfl
  · rw [Qp_coeff, if_pos (by omega)]
    exact b_top_ne_zero hp11

private noncomputable def Yp (p : ℕ) : (ZMod p)⟦X⟧ :=
  PowerSeries.mk (fun n => (aZ n : ZMod p))

private noncomputable def Bp (p : ℕ) : (ZMod p)⟦X⟧ :=
  PowerSeries.mk (fun n => (b n : ZMod p))

private lemma Bp_eq_Yp_sq (p : ℕ) : Bp p = Yp p * Yp p := by
  ext n
  rw [Bp, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    𝒲                                             (fun i j => PowerSeries.coeff i (Yp p) * PowerSeries.coeff j (Yp p))]
  simp only [Yp, PowerSeries.coeff_mk]
  have h := congr_arg (fun z : ℤ => (z : ZMod p)) (aZ_conv n)
  simpa [𝔉           , 𝔊           ] using h.symm

private noncomputable def frobP (p : ℕ) (f : (ZMod p)⟦X⟧) : (ZMod p)⟦X⟧ :=
  PowerSeries.mk (fun n => if p ∣ n then PowerSeries.coeff (n / p) f else 0)

private lemma frobP_mul {p : ℕ} [Fact p.Prime] (f g : (ZMod p)⟦X⟧) :
    frobP p (f * g) = frobP p f * frobP p g := by
  have hp : p.Prime := Fact.out
  ext n
  rw [frobP, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  by_cases hd : p ∣ n
  · obtain ⟨m, rfl⟩ := hd
    rw [if_pos (dvd_mul_right p m), 𝓛                       m hp.pos, PowerSeries.coeff_mul]
    symm
    rw [𝒲                                             (fun i j => PowerSeries.coeff i (frobP p f) * PowerSeries.coeff j (frobP p g)),
      𝒲                                             (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g)]
    have hzero : ∀ k ∈ 𝒬            (p * m + 1), ¬ p ∣ k →
        PowerSeries.coeff k (frobP p f) * PowerSeries.coeff (p * m - k) (frobP p g) = 0 := by
      intro k _ hnd
      simp [frobP, hnd]
    rw [← 𝖄                       (p := fun k => p ∣ k)]
    · symm
      apply 𝔀               (fun j => p * j)
      · intro j hj
        simp only [𝓲                , 𝒩               ] at hj ⊢
        exact ⟨by nlinarith, dvd_mul_right p j⟩
      · intro j1 _ j2 _ heq
        exact Nat.eq_of_mul_eq_mul_left hp.pos heq
      · intro k hk
        simp only [𝓗             , 𝓲                , 𝒩               ] at hk
        obtain ⟨j, rfl⟩ := hk.2
        refine ⟨j, ?_, rfl⟩
        simp only [𝓗             , 𝒩               ]
        nlinarith [hp.pos]
      · intro j hj
        simp only [𝒩               ] at hj
        have hsub : p * m - p * j = p * (m - j) := (Nat.mul_sub_left_distrib p m j).symm
        rw [hsub]
        simp [frobP, 𝓛                       _ hp.pos]
    · intro k hk hne
      by_contra hnd
      exact hne (hzero k hk hnd)
  · rw [if_neg hd]
    symm
    rw [PowerSeries.coeff_mul,
      𝒲                                             (fun i j => PowerSeries.coeff i (frobP p f) * PowerSeries.coeff j (frobP p g))]
    apply 𝓔                 
    intro k hk
    have hkn : k ≤ n := 𝒷.mp               (𝒩.mp                hk)
    by_cases hi : p ∣ k
    · have hj : ¬ p ∣ (n - k) := fun hj => hd (by
        have heq : n = k + (n - k) := (Nat.add_sub_of_le hkn).symm
        rw [heq]; exact dvd_add hi hj)
      simp [frobP, hj]
    · simp [frobP, hi]

private lemma d1_frobP {p : ℕ} [Fact p.Prime] (f : (ZMod p)⟦X⟧) :
    d1 (frobP p f) = 0 := by
  ext n
  rw [map_zero, coeff_d1, frobP, PowerSeries.coeff_mk]
  split_ifs with hd
  · have h0 : ((n : ZMod p) + 1) = 0 := by
      have : ((n + 1 : ℕ) : ZMod p) = 0 := (𝒰                        (n + 1) p).mpr hd
      push_cast at this; exact this
    rw [h0, mul_zero]
  · simp

private lemma Bp_eq_Qp_mul_frobP {p : ℕ} [Fact p.Prime] :
    Bp p = (Qp p : (ZMod p)⟦X⟧) * frobP p (Bp p) := by
  have hp : p.Prime := Fact.out
  ext n
  conv_lhs => rw [Bp, PowerSeries.coeff_mk]
  rw [PowerSeries.coeff_mul,
    𝒲                                             (fun i j => PowerSeries.coeff i (Qp p : (ZMod p)⟦X⟧) * PowerSeries.coeff j (frobP p (Bp p)))]
  set r := n % p
  set m := n / p
  have hdivmod : p * m + r = n := 𝔛               n p
  have hr : r < p := 𝕔          n hp.pos
  rw [𝓆                    r]
  · have hsub : n - r = p * m := by omega
    rw [𝓠                   , Qp_coeff, if_pos hr, hsub, frobP, PowerSeries.coeff_mk,
      if_pos (dvd_mul_right p m), 𝓛                       m hp.pos, Bp, PowerSeries.coeff_mk]
    rw [← hdivmod, b_lucas m r hr, mul_comm]
  · intro k hk hkr
    rw [𝓠                   , Qp_coeff]
    split_ifs with hkp
    · rw [frobP, PowerSeries.coeff_mk]
      have hnd : ¬ p ∣ (n - k) := by
        intro hd
        have hkn : k ≤ n := 𝒷.mp               (𝒩.mp                hk)
        have hmod : n % p = k % p := by
          obtain ⟨q, hq⟩ := hd
          have : n = p * q + k := by omega
          rw [this, 𝓁              ]
        rw [𝒴                hkp] at hmod
        exact hkr hmod.symm
      rw [if_neg hnd, mul_zero]
    · simp
  · intro hnot
    simp only [𝒩               ] at hnot
    omega

/-!
## Section 4: Quadratic ODE on Qp, multiplicity analysis, and Lucas congruence for a(n)
-/

private lemma L2_Yp (p : ℕ) :
    A_ps (ZMod p) * d2 (Yp p) + D_ps (ZMod p) * d1 (Yp p) - E_ps (ZMod p) * Yp p = 0 := by
  ext n
  rw [map_zero, A_ps_expand, D_ps, E_ps]
  have hexp :
      (PowerSeries.X - 26 * PowerSeries.X ^ 2 - 27 * PowerSeries.X ^ 3) * d2 (Yp p) +
        (1 - 39 * PowerSeries.X - 54 * PowerSeries.X ^ 2) * d1 (Yp p) -
        (2 + 6 * PowerSeries.X) * Yp p =
      PowerSeries.X * d2 (Yp p) - 26 * (PowerSeries.X ^ 2 * d2 (Yp p)) -
        27 * (PowerSeries.X ^ 3 * d2 (Yp p)) +
        d1 (Yp p) - 39 * (PowerSeries.X * d1 (Yp p)) - 54 * (PowerSeries.X ^ 2 * d1 (Yp p)) -
        2 * Yp p - 6 * (PowerSeries.X * Yp p) := by ring
  rw [hexp]
  rw [show (26 : (ZMod p)⟦X⟧) * _ = PowerSeries.C 26 * _ by rw [map_ofNat],
      show (27 : (ZMod p)⟦X⟧) * _ = PowerSeries.C 27 * _ by rw [map_ofNat],
      show (39 : (ZMod p)⟦X⟧) * _ = PowerSeries.C 39 * _ by rw [map_ofNat],
      show (54 : (ZMod p)⟦X⟧) * _ = PowerSeries.C 54 * _ by rw [map_ofNat],
      show (2 : (ZMod p)⟦X⟧) * _ = PowerSeries.C 2 * _ by rw [map_ofNat],
      show (6 : (ZMod p)⟦X⟧) * _ = PowerSeries.C 6 * _ by rw [map_ofNat]]
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul]
  rcases n with _ | _ | n
  · simp only [PowerSeries.coeff_zero_X_mul, coeff_X_pow_mul_lt _ (by omega : 0 < 2),
      coeff_X_pow_mul_lt _ (by omega : 0 < 3), coeff_d1, Yp, PowerSeries.coeff_mk, aZ_zero, zero_add, aZ_one]
    push_cast
    ring
  · simp only [PowerSeries.coeff_succ_X_mul, coeff_X_pow_mul_lt _ (by omega : 1 < 2),
      coeff_X_pow_mul_lt _ (by omega : 1 < 3), coeff_d1, coeff_d2, Yp, PowerSeries.coeff_mk]
    have ha2 : aZ 2 = 22 := by
      have : (aZ 2 : ℚ) = (22 : ℚ) := by rw [aZ_cast, a_two]
      exact_mod_cast this
    rw [aZ_zero, aZ_one, ha2]
    push_cast
    ring
  · simp only [PowerSeries.coeff_succ_X_mul, coeff_X_pow_mul_add _ 2 n]
    rcases n with _ | n
    · simp only [coeff_X_pow_mul_lt _ (by omega : 2 < 3), coeff_d1, coeff_d2, Yp, PowerSeries.coeff_mk]
      have hrec := congr_arg (fun z : ℤ => (z : ZMod p)) (aZ_rec 1)
      have ha2 : aZ 2 = 22 := by
        have : (aZ 2 : ℚ) = (22 : ℚ) := by rw [aZ_cast, a_two]
        exact_mod_cast this
      rw [aZ_one, ha2] at hrec ⊢
      push_cast at hrec ⊢
      linear_combination hrec
    · rw [show n + 1 + 2 = n + 3 by omega, coeff_X_pow_mul_add _ 3 n]
      simp only [coeff_d1, coeff_d2, Yp, PowerSeries.coeff_mk]
      have hrec := congr_arg (fun z : ℤ => (z : ZMod p)) (aZ_rec (n + 2))
      push_cast at hrec ⊢
      linear_combination hrec

private noncomputable def A_poly (p : ℕ) : (ZMod p)[X] :=
  𝒢            * (1 + 𝒢           ) * (1 - 27 * 𝒢           )

private noncomputable def D_poly (p : ℕ) : (ZMod p)[X] :=
  1 - 39 * 𝒢            - 54 * 𝒢            ^ 2

private noncomputable def E_poly (p : ℕ) : (ZMod p)[X] :=
  2 + 6 * 𝒢           

private lemma poly_coe_ofNat {R : Type*} [CommRing R] (n : ℕ) [n.AtLeastTwo] :
    (((OfNat.ofNat n : R[X]) : R⟦X⟧)) = (OfNat.ofNat n : R⟦X⟧) := by
  change 𝔹                                   (OfNat.ofNat n) = OfNat.ofNat n
  exact map_ofNat _ n

private lemma Qp_quad_ode {p : ℕ} [Fact p.Prime] :
    let Q := Qp p
    let Q1 := 𝒜                     Q
    let Q2 := 𝒜                     Q1
    A_poly p * (2 * Q * Q2 - Q1 ^ 2) + 2 * D_poly p * Q * Q1 - 4 * E_poly p * Q ^ 2 = 0 := by
  intro Q Q1 Q2
  have hBp_ode :
      A_ps (ZMod p) * (2 * Bp p * d2 (Bp p) - (d1 (Bp p)) ^ 2) +
        2 * D_ps (ZMod p) * Bp p * d1 (Bp p) - 4 * E_ps (ZMod p) * (Bp p) ^ 2 = 0 := by
    have hB : Bp p = Yp p * Yp p := Bp_eq_Yp_sq p
    have hd1B : d1 (Bp p) = 2 * Yp p * d1 (Yp p) := by
      rw [hB, d1_mul]; ring
    have hd2B : d2 (Bp p) = 2 * Yp p * d2 (Yp p) + 2 * (d1 (Yp p)) ^ 2 := by
      rw [d2, hd1B, mul_assoc, d1_ofNat_mul, d1_mul, ← d2]; ring
    have hid :
        A_ps (ZMod p) * (2 * Bp p * d2 (Bp p) - (d1 (Bp p)) ^ 2) +
          2 * D_ps (ZMod p) * Bp p * d1 (Bp p) - 4 * E_ps (ZMod p) * (Bp p) ^ 2 =
        4 * (Yp p) ^ 3 * (A_ps (ZMod p) * d2 (Yp p) + D_ps (ZMod p) * d1 (Yp p) - E_ps (ZMod p) * Yp p) := by
      rw [hd1B, hd2B, hB]; ring
    rw [hid, L2_Yp, mul_zero]
  set Ff := frobP p (Bp p)
  have hB : Bp p = (Q : (ZMod p)⟦X⟧) * Ff := Bp_eq_Qp_mul_frobP
  have hdFf : d1 Ff = 0 := d1_frobP (Bp p)
  have hd1B : d1 (Bp p) = d1 (Q : (ZMod p)⟦X⟧) * Ff := by
    rw [hB, d1_mul, hdFf]; ring
  have hd2B : d2 (Bp p) = d2 (Q : (ZMod p)⟦X⟧) * Ff := by
    rw [d2, hd1B, d1_mul, hdFf, ← d2]; ring
  rw [hd1B, hd2B, hB] at hBp_ode
  have hfac : Ff ^ 2 * (A_ps (ZMod p) * (2 * (Q : (ZMod p)⟦X⟧) * d2 (Q : (ZMod p)⟦X⟧) -
        (d1 (Q : (ZMod p)⟦X⟧)) ^ 2) +
      2 * D_ps (ZMod p) * (Q : (ZMod p)⟦X⟧) * d1 (Q : (ZMod p)⟦X⟧) -
      4 * E_ps (ZMod p) * (Q : (ZMod p)⟦X⟧) ^ 2) = 0 := by
    linear_combination hBp_ode
  have hFf_ne : Ff ≠ 0 := by
    intro h0
    have hc := congr_arg (PowerSeries.coeff 0) h0
    simp [Ff, frobP, Bp, b_zero] at hc
  have hps : A_ps (ZMod p) * (2 * (Q : (ZMod p)⟦X⟧) * d2 (Q : (ZMod p)⟦X⟧) -
        (d1 (Q : (ZMod p)⟦X⟧)) ^ 2) +
      2 * D_ps (ZMod p) * (Q : (ZMod p)⟦X⟧) * d1 (Q : (ZMod p)⟦X⟧) -
      4 * E_ps (ZMod p) * (Q : (ZMod p)⟦X⟧) ^ 2 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hFf_ne)
  apply 𝕳                       
  have hA : ((A_poly p : (ZMod p)[X]) : (ZMod p)⟦X⟧) = A_ps (ZMod p) := by
    rw [← 𝒶                                        ]
    simp only [A_poly, A_ps, map_mul, map_add, map_sub, map_one, map_ofNat,
      𝒶                                        , 𝔤               ]
  have hD : ((D_poly p : (ZMod p)[X]) : (ZMod p)⟦X⟧) = D_ps (ZMod p) := by
    rw [← 𝒶                                        ]
    simp only [D_poly, D_ps, map_sub, map_mul, map_pow, map_one, map_ofNat,
      𝒶                                        , 𝔤               ]
  have hE : ((E_poly p : (ZMod p)[X]) : (ZMod p)⟦X⟧) = E_ps (ZMod p) := by
    rw [← 𝒶                                        ]
    simp only [E_poly, E_ps, map_add, map_mul, map_ofNat,
      𝒶                                        , 𝔤               ]
  have hQ1 : ((Q1 : (ZMod p)[X]) : (ZMod p)⟦X⟧) = d1 (Q : (ZMod p)⟦X⟧) := by
    exact (PowerSeries.derivative_coe Q).symm
  have hQ2 : ((Q2 : (ZMod p)[X]) : (ZMod p)⟦X⟧) = d2 (Q : (ZMod p)⟦X⟧) := by
    rw [d2, ← hQ1]
    exact (PowerSeries.derivative_coe Q1).symm
  rw [← 𝒶                                        ]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat,
    𝒶                                        , 𝕱                  , hA, hD, hE, hQ1, hQ2]
  exact hps

private lemma poly_extract_factor {K : Type*} [Field K] {f : K[X]} (hf : Irreducible f) :
    ∀ Q : K[X], Q ≠ 0 → ∃ m : ℕ, ∃ g : K[X], Q = f ^ m * g ∧ ¬ f ∣ g := by
  intro Q
  induction hdeg : Q.natDegree using 𝓏                       generalizing Q with
  | h d ih =>
    intro hQ
    by_cases hdvd : f ∣ Q
    · obtain ⟨Q', rfl⟩ := hdvd
      have hQ' : Q' ≠ 0 := right_ne_zero_of_mul hQ
      have hf_pos : 0 < f.natDegree := by
        by_contra h0
        have hdeg0 : f.natDegree = 0 := by omega
        have hf_eq : f = 𝒞            (f.coeff 0) := 𝓍                                    hdeg0
        have hc0 : f.coeff 0 ≠ 0 := by
          intro hc; rw [hc, map_zero] at hf_eq; exact hf.ne_zero hf_eq
        exact hf.not_isUnit (hf_eq ▸ 𝓳.mpr                   (isUnit_iff_ne_zero.mpr hc0))
      have hlt : Q'.natDegree < d := by
        rw [← hdeg, 𝓢                        hf.ne_zero hQ']; omega
      obtain ⟨m, g, hQ'eq, hnd⟩ := ih Q'.natDegree hlt Q' rfl hQ'
      exact ⟨m + 1, g, by rw [hQ'eq, pow_succ']; ring, hnd⟩
    · exact ⟨0, Q, by simp, hdvd⟩

private lemma poly_sq_of_even_mult {K : Type*} [Field K] :
    ∀ Q : K[X], Q ≠ 0 →
      (∀ f : K[X], Irreducible f → ∀ m : ℕ, ∀ g : K[X], Q = f ^ m * g → ¬ f ∣ g → Even m) →
      ∃ c : K, ∃ R : K[X], Q = 𝒞            c * R ^ 2 := by
  intro Q
  induction hdeg : Q.natDegree using 𝓏                       generalizing Q with
  | h d ih =>
    intro hQ heven
    by_cases hd0 : Q.natDegree = 0
    · refine ⟨Q.coeff 0, 1, ?_⟩
      simpa using 𝓍                                    hd0
    · have hnotu : ¬ IsUnit Q := by
        intro hu
        exact hd0 (𝕣                                      hu)
      obtain ⟨f, hf_irr, hf_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnotu hQ
      obtain ⟨m, g, hQeq, hnd⟩ := poly_extract_factor hf_irr Q hQ
      have hm_even : Even m := heven f hf_irr m g hQeq hnd
      have hm_pos : 0 < m := by
        by_contra hm0
        have : m = 0 := by omega
        rw [this, pow_zero, one_mul] at hQeq
        exact hnd (hQeq ▸ hf_dvd)
      obtain ⟨k, rfl⟩ := hm_even
      have hg_ne : g ≠ 0 := by
        intro hg0; rw [hg0, mul_zero] at hQeq; exact hQ hQeq
      have hf_pos : 0 < f.natDegree := by
        by_contra h0
        have hdeg0 : f.natDegree = 0 := by omega
        have hf_eq : f = 𝒞            (f.coeff 0) := 𝓍                                    hdeg0
        have hc0 : f.coeff 0 ≠ 0 := by
          intro hc; rw [hc, map_zero] at hf_eq; exact hf_irr.ne_zero hf_eq
        exact hf_irr.not_isUnit (hf_eq ▸ 𝓳.mpr                   (isUnit_iff_ne_zero.mpr hc0))
      have hlt : g.natDegree < d := by
        rw [← hdeg, hQeq, 𝓢                        (pow_ne_zero _ hf_irr.ne_zero) hg_ne,
          𝓡                       ]
        nlinarith
      have hg_even : ∀ h : K[X], Irreducible h → ∀ r : ℕ, ∀ g' : K[X],
          g = h ^ r * g' → ¬ h ∣ g' → Even r := by
        intro h hh r g' hgeq hnd'
        by_cases hfh : h ∣ f
        · -- Then h is associate to f, so h ∣ g would imply f ∣ g; hence r = 0!
          rcases r with _ | r
          · exact ⟨0, rfl⟩
          · exfalso
            -- f ∣ h since f is irreducible and h ∣ f and ¬ IsUnit h
            have hf_dvd_h : f ∣ h := by
              obtain ⟨q, hq⟩ := hfh
              have hqu : IsUnit q := (hf_irr.isUnit_or_isUnit hq).resolve_left hh.not_isUnit
              obtain ⟨u, rfl⟩ := hqu
              exact ⟨↑u⁻¹, by rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩
            exact hnd (dvd_trans hf_dvd_h (hgeq ▸ dvd_mul_of_dvd_left (dvd_pow_self h (by omega)) g'))
        · have hnd_f : ¬ h ∣ f := hfh
          have hnd_fp : ¬ h ∣ f ^ (k + k) := fun hd =>
            hnd_f (hh.prime.dvd_of_dvd_pow hd)
          have hnd_fg' : ¬ h ∣ f ^ (k + k) * g' := fun hd =>
            (hh.prime.dvd_or_dvd hd).elim hnd_fp hnd'
          exact heven h hh r (f ^ (k + k) * g') (by rw [hQeq, hgeq]; ring) hnd_fg'
      obtain ⟨c, R, hR⟩ := ih g.natDegree hlt g rfl hg_ne hg_even
      refine ⟨c, f ^ k * R, ?_⟩
      rw [hQeq, hR]
      ring

private lemma deriv_ne_zero_of_natDegree_lt_p {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hf_pos : 0 < f.natDegree) (hf_lt : f.natDegree < p) :
    𝒜                     f ≠ 0 := by
  intro h0
  have hc := congr_arg (fun q : (ZMod p)[X] => q.coeff (f.natDegree - 1)) h0
  rw [𝓨                          , 𝔶                    ,
    Nat.sub_add_cancel hf_pos] at hc
  have hlc : f.coeff f.natDegree ≠ 0 := 𝕥.mpr                               (by
    intro hf0; rw [hf0, 𝔱                        ] at hf_pos; omega)
  have hdeg_ne : ((f.natDegree : ℕ) : ZMod p) ≠ 0 := by
    intro hd
    have hdvd := (𝒰                        f.natDegree p).mp hd
    have := 𝓋             hf_pos hdvd
    omega
  have hcast : ((f.natDegree - 1 : ℕ) : ZMod p) + 1 = ((f.natDegree : ℕ) : ZMod p) := by
    have h1 : f.natDegree - 1 + 1 = f.natDegree := by omega
    have h2 := congr_arg (fun k : ℕ => (k : ZMod p)) h1
    push_cast at h2
    exact h2
  rw [hcast] at hc
  exact mul_ne_zero hlc hdeg_ne hc

private lemma not_dvd_deriv_of_irred {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hf : Irreducible f) (hf_lt : f.natDegree < p) :
    ¬ f ∣ 𝒜                     f := by
  have hf_pos : 0 < f.natDegree := by
    by_contra h0
    have hdeg0 : f.natDegree = 0 := by omega
    have hf_eq : f = 𝒞            (f.coeff 0) := 𝓍                                    hdeg0
    have hc0 : f.coeff 0 ≠ 0 := by
      intro hc; rw [hc, map_zero] at hf_eq; exact hf.ne_zero hf_eq
    exact hf.not_isUnit (hf_eq ▸ 𝓳.mpr                   (isUnit_iff_ne_zero.mpr hc0))
  have hd_ne : 𝒜                     f ≠ 0 := deriv_ne_zero_of_natDegree_lt_p hf_pos hf_lt
  intro hdvd
  have hle := 𝔥                              hdvd hd_ne
  have hlt := 𝕤                                  (by omega : f.natDegree ≠ 0)
  omega

private lemma deriv2_pow_mul {R : Type*} [CommRing R] (f H : R[X]) (k : ℕ) :
    𝒜                     (𝒜                     (f ^ (k + 2) * H)) =
      f ^ k * (𝒞            (((k + 2 : ℕ) : R) * ((k + 1 : ℕ) : R)) *
        (𝒜                     f) ^ 2 * H +
        f * (𝒞            ((k + 2 : ℕ) : R) * 𝒜                     (𝒜                     f) * H +
          2 * 𝒞            ((k + 2 : ℕ) : R) * 𝒜                     f * 𝒜                     H +
          f * 𝒜                     (𝒜                     H))) := by
  have hd1 : 𝒜                     (f ^ (k + 2) * H) =
      f ^ (k + 1) * (𝒞            ((k + 2 : ℕ) : R) * 𝒜                     f * H +
        f * 𝒜                     H) := by
    rw [𝒪                        , 𝒱                        ]
    simp only [show k + 2 - 1 = k + 1 by omega, map_natCast]
    push_cast; ring
  rw [hd1, 𝒪                        , 𝒱                        , 𝒸                        ,
    𝒪                        , 𝒪                        , 𝒪                        ,
    𝔎                      ]
  simp only [show k + 1 - 1 = k by omega, zero_mul, zero_add, map_mul, map_natCast]
  push_cast; ring

private lemma Qp_is_square_of_eval_neg_one_ne_zero {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p)
    (hneg1 : (Qp p).eval (-1) ≠ 0) :
    ∃ P : (ZMod p)[X], Qp p = P ^ 2 ∧ P.eval 0 = 1 ∧ P.natDegree < p := by
  have hp : p.Prime := Fact.out
  set Q := Qp p
  have hQ0 : Q.eval 0 = 1 := Qp_eval_zero p
  have hQ_ne : Q ≠ 0 := by intro h; rw [h, 𝓬                   ] at hQ0; exact zero_ne_one hQ0
  have hQdeg : Q.natDegree = 2 * (p / 3) := Qp_natDegree hp11
  have hQdeg_lt : Q.natDegree < p := by omega
  have hode := Qp_quad_ode (p := p)
  -- First show u := 1 - 27*X is irreducible and cannot divide Q with multiplicity ≥ 2
  set u : (ZMod p)[X] := 1 - 27 * 𝒢           
  have h27_ne : (27 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 27 := (𝒰                        27 p).mp (by norm_cast)
    have hle := 𝓋             (by omega) hdvd
    have h27f : p = 3 := by
      have : p ∣ 3 ^ 3 := hdvd
      have := hp.dvd_of_dvd_pow this
      exact (𝒻                          hp 𝕙              ).mp this
    omega
  have hu_deg : u.natDegree = 1 := by
    apply 𝔅                                             
    · rw [𝔐                                        ]
      intro n hn
      simp only [u, 𝔗                   , 𝓻                   , 𝓰                         ,
        𝔟                 , if_neg (by omega : n ≠ 0), if_neg (by omega : 1 ≠ n), mul_zero, sub_zero]
    · simp only [u, 𝔗                   , 𝓻                   , 𝓰                         ,
        𝕯                     , mul_one, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, zero_sub,
        neg_ne_zero]
      exact h27_ne
  have hu_irr : Irreducible u := 𝓪                                       (by
    rw [𝕨                              (by intro h; rw [h, 𝔱                        ] at hu_deg; omega), hu_deg]; rfl)
  obtain ⟨m0, Q1, hQ_split, hu_nd_Q1⟩ := poly_extract_factor hu_irr Q hQ_ne
  have hQ1_ne : Q1 ≠ 0 := by
    intro h; rw [h, mul_zero] at hQ_split; exact hQ_ne hQ_split
  have hm0_le_one : m0 ≤ 1 := by
    by_contra hge2
    push Not at hge2
    obtain ⟨k, rfl⟩ : ∃ k, m0 = k + 2 := ⟨m0 - 2, by omega⟩
    have hm0_lt_p : k + 2 < p := by
      have hle : (k + 2) * u.natDegree ≤ Q.natDegree := by
        rw [hQ_split, 𝓢                        (pow_ne_zero _ hu_irr.ne_zero) hQ1_ne,
          𝓡                       ]
        omega
      rw [hu_deg, mul_one] at hle; omega
    -- Substitute Q = u^(k+2) * Q1 into hode
    have hdu : 𝒜                     u = 𝒞            (-27 : ZMod p) := by
      simp [u, map_neg, map_ofNat]
    have hdQ : 𝒜                     Q =
        u ^ (k + 1) * (𝒞            (-27 * ((k + 2 : ℕ) : ZMod p)) * Q1 + u * 𝒜                     Q1) := by
      rw [hQ_split, 𝒪                        , 𝒱                        , hdu]
      simp only [show k + 2 - 1 = k + 1 by omega, map_mul, map_neg, map_ofNat, map_natCast]
      ring
    have hd2Q : 𝒜                     (𝒜                     Q) =
        u ^ k * (𝒞            (729 * ((k + 2 : ℕ) : ZMod p) * ((k + 1 : ℕ) : ZMod p)) * Q1 +
          u * (𝒞            (-54 * ((k + 2 : ℕ) : ZMod p)) * 𝒜                     Q1 +
            u * 𝒜                     (𝒜                     Q1))) := by
      rw [hdQ, 𝒪                        , 𝒱                        , 𝒸                        ,
        𝒪                        , 𝒪                        , 𝔎                      , hdu]
      simp only [zero_mul, zero_add, map_mul, map_neg, map_ofNat, map_natCast]
      push_cast
      ring
    set A0 : (ZMod p)[X] := 𝒢            * (1 + 𝒢           )
    have hA_eq : A_poly p = A0 * u := rfl
    have hpow_fac :
        u ^ (2 * k + 3) * (
          A0 * (𝒞            (729 * ((k + 2 : ℕ) : ZMod p) * ((k : ℕ) : ZMod p)) * Q1 ^ 2) +
          2 * D_poly p * (𝒞            (-27 * ((k + 2 : ℕ) : ZMod p)) * Q1 ^ 2) +
          u * (A0 * (2 * Q1 * (𝒞            (-54 * ((k + 2 : ℕ) : ZMod p)) * 𝒜                     Q1 +
              u * 𝒜                     (𝒜                     Q1)) -
            2 * 𝒞            (-27 * ((k + 2 : ℕ) : ZMod p)) * Q1 * 𝒜                     Q1 -
            u * (𝒜                     Q1) ^ 2) +
          2 * D_poly p * Q1 * 𝒜                     Q1 -
          4 * E_poly p * Q1 ^ 2)) = 0 := by
      have hid :
          u ^ (2 * k + 3) * (
            A0 * (𝒞            (729 * ((k + 2 : ℕ) : ZMod p) * ((k : ℕ) : ZMod p)) * Q1 ^ 2) +
            2 * D_poly p * (𝒞            (-27 * ((k + 2 : ℕ) : ZMod p)) * Q1 ^ 2) +
            u * (A0 * (2 * Q1 * (𝒞            (-54 * ((k + 2 : ℕ) : ZMod p)) * 𝒜                     Q1 +
                u * 𝒜                     (𝒜                     Q1)) -
              2 * 𝒞            (-27 * ((k + 2 : ℕ) : ZMod p)) * Q1 * 𝒜                     Q1 -
              u * (𝒜                     Q1) ^ 2) +
            2 * D_poly p * Q1 * 𝒜                     Q1 -
            4 * E_poly p * Q1 ^ 2)) =
          A_poly p * (2 * Q * 𝒜                     (𝒜                     Q) -
            (𝒜                     Q) ^ 2) +
          2 * D_poly p * Q * 𝒜                     Q - 4 * E_poly p * Q ^ 2 := by
        rw [hA_eq, hd2Q, hdQ, hQ_split]
        simp only [map_mul, map_neg, map_ofNat, map_natCast]
        push_cast
        ring
      rw [hid]
      exact hode
    have hrem0 := (mul_eq_zero.mp hpow_fac).resolve_left (pow_ne_zero _ hu_irr.ne_zero)
    -- Evaluate at x0 = (27 : ZMod p)⁻¹!
    set x0 : ZMod p := (27 : ZMod p)⁻¹
    have hu_x0 : u.eval x0 = 0 := by
      simp [u, x0, mul_inv_cancel₀ h27_ne]
    have hQ1_x0 : Q1.eval x0 ≠ 0 := by
      intro hz
      have hdvd_x0 : 𝒢            - 𝒞            x0 ∣ Q1 := 𝔁.mpr                         hz
      have hu_eq : u = 𝒞            (-27 : ZMod p) * (𝒢            - 𝒞            x0) := by
        rw [mul_sub, ← map_mul, show (-27 : ZMod p) * x0 = -1 by simp [x0, mul_inv_cancel₀ h27_ne]]
        simp only [u, map_neg, map_ofNat, map_one]; ring
      exact hu_nd_Q1 (hu_eq ▸ dvd_trans (dvd_of_mul_left_eq (𝒞            (-27 : ZMod p)⁻¹) (by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (neg_ne_zero.mpr h27_ne), map_one, one_mul])) hdvd_x0)
    have hev := congr_arg (𝓥               x0) hrem0
    simp only [𝓣                  , 𝒿                  , 𝓃                  , 𝓦                ,
      𝓒                    , 𝓬                   , hu_x0, zero_mul, add_zero] at hev
    have hA0_x0 : A0.eval x0 * 729 = 28 := by
      simp only [A0, 𝒿                  , 𝓣                  , 𝓌                  , 𝓎                , x0]
      field_simp [h27_ne]
      ring
    have hD_x0 : 2 * (D_poly p).eval x0 * (-27) = 28 := by
      simp only [D_poly, 𝓘                  , 𝒿                  , 𝓃                  ,
        𝓌                  , 𝓒                    , 𝓎                , x0]
      field_simp [h27_ne]
      ring
    have h28 : (28 : ZMod p) * ((k + 2 : ℕ) : ZMod p) * ((k + 1 : ℕ) : ZMod p) * (Q1.eval x0) ^ 2 = 0 := by
      calc
        (28 : ZMod p) * ((k + 2 : ℕ) : ZMod p) * ((k + 1 : ℕ) : ZMod p) * (Q1.eval x0) ^ 2
            = (A0.eval x0 * 729) * (((k + 2 : ℕ) : ZMod p) * ((k : ℕ) : ZMod p)) * (Q1.eval x0) ^ 2 +
              (2 * (D_poly p).eval x0 * (-27)) * ((k + 2 : ℕ) : ZMod p) * (Q1.eval x0) ^ 2 := by
                rw [hA0_x0, hD_x0]; push_cast; ring
        _ = 0 := by linear_combination hev
    have h28_ne : (28 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 28 := (𝒰                        28 p).mp (by norm_cast)
      have h28f : p ∣ 4 ∨ p ∣ 7 := hp.dvd_mul.mp (show p ∣ 4 * 7 from hdvd)
      rcases h28f with h4 | h7
      · have := 𝓋             (by omega) h4; omega
      · have := 𝓋             (by omega) h7; omega
    have hk2_ne : ((k + 2 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd := (𝒰                        (k + 2) p).mp h0
      have := 𝓋             (by omega) hdvd; omega
    have hk1_ne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd := (𝒰                        (k + 1) p).mp h0
      have := 𝓋             (by omega) hdvd; omega
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h28_ne hk2_ne) hk1_ne) (pow_ne_zero 2 hQ1_x0) h28
  -- Now show every irreducible factor of Q1 has even multiplicity (in fact = 2)!
  have hQ1_even : ∀ f : (ZMod p)[X], Irreducible f → ∀ m : ℕ, ∀ g : (ZMod p)[X],
      Q1 = f ^ m * g → ¬ f ∣ g → Even m := by
    intro f hf m g hQ1_eq hnd_g
    rcases m with _ | m
    · exact ⟨0, rfl⟩
    · -- f ∣ Q1, so f ∣ Q, and ¬ f ∣ u (else u ∣ Q1 since both irreducible)
      have hf_nd_u : ¬ f ∣ u := by
        intro hfu
        obtain ⟨q, hq⟩ := hfu
        have hqu : IsUnit q := (hu_irr.isUnit_or_isUnit hq).resolve_left hf.not_isUnit
        obtain ⟨w, rfl⟩ := hqu
        have hu_dvd_f : u ∣ f := ⟨↑w⁻¹, by rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩
        exact hu_nd_Q1 (dvd_trans hu_dvd_f (hQ1_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self f (by omega)) g))
      have hf_dvd_Q : f ∣ Q := hQ_split ▸ dvd_mul_of_dvd_right (hQ1_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self f (by omega)) g) _
      have hf_nd_X : ¬ f ∣ 𝒢            := by
        intro hfx
        have hX_irr : Irreducible (𝒢            : (ZMod p)[X]) := 𝕦                       
        obtain ⟨q, hq⟩ := hfx
        have hqu : IsUnit q := (hX_irr.isUnit_or_isUnit hq).resolve_left hf.not_isUnit
        obtain ⟨w, rfl⟩ := hqu
        have hX_dvd_Q : 𝒢            ∣ Q := dvd_trans ⟨↑w⁻¹, by rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩ hf_dvd_Q
        have h0 : Q.eval 0 = 0 := 𝔁.mp                         (by simpa using hX_dvd_Q)
        rw [hQ0] at h0; exact one_ne_zero h0
      have hf_nd_Xp1 : ¬ f ∣ (1 + 𝒢           ) := by
        intro hfx
        have hXp1_irr : Irreducible ((1 : (ZMod p)[X]) + 𝒢           ) := by
          apply 𝓪                                      
          have : ((1 : (ZMod p)[X]) + 𝒢           ) = 𝒢            + 𝒞            1 := by simp [add_comm]
          rw [this, 𝕪                        ]
        obtain ⟨q, hq⟩ := hfx
        have hqu : IsUnit q := (hXp1_irr.isUnit_or_isUnit hq).resolve_left hf.not_isUnit
        obtain ⟨w, rfl⟩ := hqu
        have hXp1_dvd_Q : (1 + 𝒢           ) ∣ Q := dvd_trans ⟨↑w⁻¹, by rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩ hf_dvd_Q
        have h0 : Q.eval (-1) = 0 := by
          obtain ⟨r, hr⟩ := hXp1_dvd_Q
          rw [hr, 𝒿                  , 𝓣                  , 𝓌                  , 𝓎                ]
          simp
        exact hneg1 h0
      have hf_nd_A : ¬ f ∣ A_poly p := by
        intro hfA
        rcases hf.prime.dvd_or_dvd hfA with hf1 | hfu
        · rcases hf.prime.dvd_or_dvd hf1 with hfx | hfx1
          · exact hf_nd_X hfx
          · exact hf_nd_Xp1 hfx1
        · exact hf_nd_u hfu
      -- Also ¬ f ∣ u^m0 * g
      set G0 := u ^ m0 * g
      have hQ_fg : Q = f ^ (m + 1) * G0 := by rw [hQ_split, hQ1_eq]; ring
      have hf_nd_G0 : ¬ f ∣ G0 := by
        intro hd
        rcases hf.prime.dvd_or_dvd hd with hfu | hfg
        · exact hf_nd_u (hf.prime.dvd_of_dvd_pow hfu)
        · exact hnd_g hfg
      have hf_pos : 0 < f.natDegree := by
        by_contra h0
        have hdeg0 : f.natDegree = 0 := by omega
        have hf_eq : f = 𝒞            (f.coeff 0) := 𝓍                                    hdeg0
        have hc0 : f.coeff 0 ≠ 0 := by
          intro hc; rw [hc, map_zero] at hf_eq; exact hf.ne_zero hf_eq
        exact hf.not_isUnit (hf_eq ▸ 𝓳.mpr                   (isUnit_iff_ne_zero.mpr hc0))
      have hG0_ne : G0 ≠ 0 := by intro h; rw [h, mul_zero] at hQ_fg; exact hQ_ne hQ_fg
      have hm1_lt_p : m + 1 < p := by
        have hle : (m + 1) * f.natDegree ≤ Q.natDegree := by
          rw [hQ_fg, 𝓢                        (pow_ne_zero _ hf.ne_zero) hG0_ne,
            𝓡                       ]; omega
        nlinarith
      have hf_lt_p : f.natDegree < p := by
        have hle := 𝔥                              hf_dvd_Q hQ_ne
        omega
      have hf_nd_df : ¬ f ∣ 𝒜                     f := not_dvd_deriv_of_irred hf hf_lt_p
      rcases m with _ | k
      · -- m + 1 = 1: contradiction!
        have hdQ : 𝒜                     Q = 𝒜                     f * G0 + f * 𝒜                     G0 := by
          rw [hQ_fg, pow_one, 𝒪                        ]
        have hf_dvd_term : f ∣ A_poly p * (𝒜                     f * G0) ^ 2 := by
          have h1 : A_poly p * (𝒜                     f * G0) ^ 2 =
              f * (A_poly p * (2 * G0 * 𝒜                     (𝒜                     Q) -
                2 * 𝒜                     f * G0 * 𝒜                     G0 -
                f * (𝒜                     G0) ^ 2) +
              2 * D_poly p * G0 * 𝒜                     Q - 4 * E_poly p * f * G0 ^ 2) -
              (A_poly p * (2 * Q * 𝒜                     (𝒜                     Q) -
                (𝒜                     Q) ^ 2) +
              2 * D_poly p * Q * 𝒜                     Q - 4 * E_poly p * Q ^ 2) := by
            rw [hdQ, hQ_fg, pow_one]; ring
          rw [h1, hode, sub_zero]
          exact dvd_mul_right f _
        rcases hf.prime.dvd_or_dvd hf_dvd_term with hfA | hfdg
        · exact absurd hfA hf_nd_A
        · rcases hf.prime.dvd_or_dvd (hf.prime.dvd_of_dvd_pow hfdg) with hfdf | hfg
          · exact absurd hfdf hf_nd_df
          · exact absurd hfg hf_nd_G0
      · -- m + 1 = k + 2: show k = 0, so m + 1 = 2 (even)!
        have hdQ : 𝒜                     Q =
            f ^ (k + 1) * (𝒞            ((k + 2 : ℕ) : ZMod p) * 𝒜                     f * G0 +
              f * 𝒜                     G0) := by
          rw [hQ_fg, 𝒪                        , 𝒱                        ]
          simp only [show k + 1 + 1 - 1 = k + 1 by omega, map_natCast]
          push_cast; ring
        have hd2Q : 𝒜                     (𝒜                     Q) =
            f ^ k * (𝒞            (((k + 2 : ℕ) : ZMod p) * ((k + 1 : ℕ) : ZMod p)) *
              (𝒜                     f) ^ 2 * G0 +
              f * (𝒞            ((k + 2 : ℕ) : ZMod p) * 𝒜                     (𝒜                     f) * G0 +
                2 * 𝒞            ((k + 2 : ℕ) : ZMod p) * 𝒜                     f * 𝒜                     G0 +
                f * 𝒜                     (𝒜                     G0))) := by
          rw [hQ_fg]
          exact deriv2_pow_mul f G0 k
        have hfac :
            f ^ (2 * k + 2) * (
              A_poly p * 𝒞            (((k + 2 : ℕ) : ZMod p) * ((k : ℕ) : ZMod p)) *
                (𝒜                     f) ^ 2 * G0 ^ 2 +
              f * (A_poly p * (2 * G0 * (𝒞            ((k + 2 : ℕ) : ZMod p) *
                    𝒜                     (𝒜                     f) * G0 +
                  2 * 𝒞            ((k + 2 : ℕ) : ZMod p) * 𝒜                     f * 𝒜                     G0 +
                  f * 𝒜                     (𝒜                     G0)) -
                2 * 𝒞            ((k + 2 : ℕ) : ZMod p) * 𝒜                     f * G0 * 𝒜                     G0 -
                f * (𝒜                     G0) ^ 2) +
              2 * D_poly p * G0 * (𝒞            ((k + 2 : ℕ) : ZMod p) * 𝒜                     f * G0 +
                f * 𝒜                     G0) -
              4 * E_poly p * f * G0 ^ 2)) = 0 := by
          have hid :
              f ^ (2 * k + 2) * (
                A_poly p * 𝒞            (((k + 2 : ℕ) : ZMod p) * ((k : ℕ) : ZMod p)) *
                  (𝒜                     f) ^ 2 * G0 ^ 2 +
                f * (A_poly p * (2 * G0 * (𝒞            ((k + 2 : ℕ) : ZMod p) *
                      𝒜                     (𝒜                     f) * G0 +
                    2 * 𝒞            ((k + 2 : ℕ) : ZMod p) * 𝒜                     f * 𝒜                     G0 +
                    f * 𝒜                     (𝒜                     G0)) -
                  2 * 𝒞            ((k + 2 : ℕ) : ZMod p) * 𝒜                     f * G0 * 𝒜                     G0 -
                  f * (𝒜                     G0) ^ 2) +
                2 * D_poly p * G0 * (𝒞            ((k + 2 : ℕ) : ZMod p) * 𝒜                     f * G0 +
                  f * 𝒜                     G0) -
                4 * E_poly p * f * G0 ^ 2)) =
              A_poly p * (2 * Q * 𝒜                     (𝒜                     Q) -
                (𝒜                     Q) ^ 2) +
              2 * D_poly p * Q * 𝒜                     Q - 4 * E_poly p * Q ^ 2 := by
            rw [hd2Q, hdQ, hQ_fg]
            simp only [map_mul, map_natCast]
            push_cast; ring
          rw [hid]; exact hode
        have hrem0 := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ hf.ne_zero)
        have hf_dvd_lead : f ∣ A_poly p * 𝒞            (((k + 2 : ℕ) : ZMod p) * ((k : ℕ) : ZMod p)) *
            (𝒜                     f) ^ 2 * G0 ^ 2 := by
          have h1 := eq_neg_of_add_eq_zero_left hrem0
          rw [h1]
          exact dvd_neg.mpr (dvd_mul_right f _)
        have hC_dvd : f ∣ 𝒞            (((k + 2 : ℕ) : ZMod p) * ((k : ℕ) : ZMod p)) := by
          rcases hf.prime.dvd_or_dvd hf_dvd_lead with h1 | h2
          · rcases hf.prime.dvd_or_dvd h1 with h11 | h12
            · rcases hf.prime.dvd_or_dvd h11 with hA | hC
              · exact absurd hA hf_nd_A
              · exact hC
            · exact absurd (hf.prime.dvd_of_dvd_pow h12) hf_nd_df
          · exact absurd (hf.prime.dvd_of_dvd_pow h2) hf_nd_G0
        have hC0 : ((k + 2 : ℕ) : ZMod p) * ((k : ℕ) : ZMod p) = 0 := by
          by_contra hne
          have hu_c : IsUnit (𝒞            (((k + 2 : ℕ) : ZMod p) * ((k : ℕ) : ZMod p))) :=
            𝓳.mpr                   (isUnit_iff_ne_zero.mpr hne)
          exact hf.not_isUnit (isUnit_of_dvd_unit hC_dvd hu_c)
        have hk2_ne : ((k + 2 : ℕ) : ZMod p) ≠ 0 := by
          intro h0
          have hdvd := (𝒰                        (k + 2) p).mp h0
          have := 𝓋             (by omega) hdvd; omega
        have hk0_mod : ((k : ℕ) : ZMod p) = 0 := (mul_eq_zero.mp hC0).resolve_left hk2_ne
        have hk0 : k = 0 := by
          have hdvd := (𝒰                        k p).mp hk0_mod
          by_contra hne
          have := 𝓋             (𝔫                  hne) hdvd; omega
        rw [hk0]
        exact ⟨1, rfl⟩
  -- Factor Q1 = C c * R^2, then parity of deg Q forces m0 = 0!
  obtain ⟨c, R, hQ1_sq⟩ := poly_sq_of_even_mult Q1 hQ1_ne hQ1_even
  have hc_ne : c ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_mul] at hQ1_sq; exact hQ1_ne hQ1_sq
  have hR_ne : R ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero, mul_zero] at hQ1_sq; exact hQ1_ne hQ1_sq
  have hQ1_deg : Q1.natDegree = 2 * R.natDegree := by
    rw [hQ1_sq, 𝔬                          hc_ne, 𝓡                       ]
  have hQ_deg2 : Q.natDegree = m0 + 2 * R.natDegree := by
    rw [hQ_split, 𝓢                        (pow_ne_zero _ hu_irr.ne_zero) hQ1_ne,
      𝓡                       , hu_deg, mul_one, hQ1_deg]
  have hm0_zero : m0 = 0 := by omega
  rw [hm0_zero, pow_zero, one_mul, hQ1_sq] at hQ_split
  have hR0_ne : R.eval 0 ≠ 0 := by
    intro h0
    have := congr_arg (𝓥               0) hQ_split
    rw [hQ0, 𝒿                  , 𝓃                  , h0, zero_pow two_ne_zero, mul_zero] at this
    exact one_ne_zero this
  have hc_eq : c = ((R.eval 0)⁻¹) ^ 2 := by
    have := congr_arg (𝓥               0) hQ_split
    rw [hQ0, 𝒿                  , 𝓦                , 𝓃                  ] at this
    field_simp [hR0_ne]
    linear_combination this.symm
  refine ⟨𝒞            ((R.eval 0)⁻¹) * R, ?_, ?_, ?_⟩
  · rw [hQ_split, hc_eq]
    simp only [mul_pow, ← map_pow]
  · simp [inv_mul_cancel₀ hR0_ne]
  · rw [𝔬                          (inv_ne_zero hR0_ne)]
    omega

private lemma Qp_seven_is_square :
    ∃ P : (ZMod 7)[X], Qp 7 = P ^ 2 ∧ P.eval 0 = 1 ∧ P.natDegree < 7 := by
  refine ⟨1 + 2 * 𝒢            + 𝒢            ^ 2, ?_, ?_, ?_⟩
  · ext n
    rw [Qp_coeff]
    have hsq : (1 + 2 * 𝒢            + 𝒢            ^ 2 : (ZMod 7)[X]) ^ 2 =
        1 + 4 * 𝒢            + 6 * 𝒢            ^ 2 + 4 * 𝒢            ^ 3 + 𝒢            ^ 4 := by ring
    rw [hsq]
    by_cases hlt : n < 7
    · have hb : (b 0 : ZMod 7) = 1 ∧ (b 1 : ZMod 7) = 4 ∧ (b 2 : ZMod 7) = 6 ∧
          (b 3 : ZMod 7) = 4 ∧ (b 4 : ZMod 7) = 1 ∧ (b 5 : ZMod 7) = 0 ∧ (b 6 : ZMod 7) = 0 := by
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
      interval_cases n <;>
        simp [𝔘                   , 𝓻                   , 𝓰                         ,
          𝔟                 , 𝓂                     , hb]
    · rw [if_neg hlt]
      simp only [𝔘                   , 𝓻                   , 𝓰                         ,
        𝔟                 , 𝓂                     ]
      repeat (split_ifs <;> try omega)
      all_goals ring
  · simp
  · compute_degree!

private lemma lucas_of_Qp_is_square {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    (hsq : ∃ P : (ZMod p)[X], Qp p = P ^ 2 ∧ P.eval 0 = 1 ∧ P.natDegree < p) :
    ∀ n : ℕ, 1 ≤ n → ∃ z : ℤ, a n - ((𝓈          p n).map a).prod = (p : ℚ) * (z : ℚ) := by
  have hp : p.Prime := Fact.out
  obtain ⟨P, hP_sq, hP0, hP_deg⟩ := hsq
  have hYp_sq : (Yp p) ^ 2 = ((P : (ZMod p)⟦X⟧) * frobP p (Yp p)) ^ 2 := by
    calc
      (Yp p) ^ 2 = Bp p := by rw [sq, Bp_eq_Yp_sq]
      _ = (Qp p : (ZMod p)⟦X⟧) * frobP p (Bp p) := Bp_eq_Qp_mul_frobP
      _ = ((P : (ZMod p)⟦X⟧) ^ 2) * frobP p (Yp p * Yp p) := by
            rw [hP_sq, 𝕲                 , Bp_eq_Yp_sq]
      _ = ((P : (ZMod p)⟦X⟧) * frobP p (Yp p)) ^ 2 := by
            rw [frobP_mul]; ring
  have hYp_eq : Yp p = (P : (ZMod p)⟦X⟧) * frobP p (Yp p) := by
    have hdiff : (Yp p - (P : (ZMod p)⟦X⟧) * frobP p (Yp p)) *
        (Yp p + (P : (ZMod p)⟦X⟧) * frobP p (Yp p)) = 0 := by
      linear_combination hYp_sq
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · exact sub_eq_zero.mp h1
    · exfalso
      have hc := congr_arg (PowerSeries.coeff 0) h2
      rw [map_add, map_zero, PowerSeries.coeff_mul, 𝔪                           ,
        𝔡                   ] at hc
      dsimp only at hc
      rw [𝓠                   , 𝓴                                 , hP0] at hc
      simp only [Yp, frobP, PowerSeries.coeff_mk, dvd_zero, ↓reduceIte, 𝕞           , aZ_zero,
        𝔯           , one_mul] at hc
      have h2_zero : ((2 : ℕ) : ZMod p) = 0 := by
        have : (2 : ZMod p) = 0 := by linear_combination hc
        exact_mod_cast this
      have hdvd2 : p ∣ 2 := (𝒰                        2 p).mp h2_zero
      have := (𝒻                          hp 𝔔            ).mp hdvd2
      exact hp_odd this
  have hP_coeff : ∀ r : ℕ, r < p → P.coeff r = (aZ r : ZMod p) := by
    intro r hr
    have hc := congr_arg (PowerSeries.coeff r) hYp_eq
    conv at hc => lhs; rw [Yp, PowerSeries.coeff_mk]
    rw [PowerSeries.coeff_mul,
      𝒲                                             (fun i j => PowerSeries.coeff i (P : (ZMod p)⟦X⟧) * PowerSeries.coeff j (frobP p (Yp p)))] at hc
    rw [𝓆                    r] at hc
    · simp only [𝕟           , frobP, PowerSeries.coeff_mk, dvd_zero, ↓reduceIte, 𝕞           ,
        Yp, aZ_zero, 𝔯           , mul_one, 𝓠                   ] at hc
      exact hc.symm
    · intro k hk hkr
      have hkr_le : k ≤ r := 𝒷.mp               (𝒩.mp                hk)
      have hnd : ¬ p ∣ (r - k) := by
        intro hd
        have hpos : 0 < r - k := by omega
        have := 𝓋             hpos hd
        omega
      simp [frobP, hnd]
    · intro hnot; simp at hnot
  have ha_lucas : ∀ m r : ℕ, r < p →
      (aZ (p * m + r) : ZMod p) = (aZ m : ZMod p) * (aZ r : ZMod p) := by
    intro m r hr
    have hc := congr_arg (PowerSeries.coeff (p * m + r)) hYp_eq
    conv at hc => lhs; rw [Yp, PowerSeries.coeff_mk]
    rw [PowerSeries.coeff_mul,
      𝒲                                             (fun i j => PowerSeries.coeff i (P : (ZMod p)⟦X⟧) * PowerSeries.coeff j (frobP p (Yp p)))] at hc
    rw [𝓆                    r] at hc
    · have hsub : p * m + r - r = p * m := by omega
      rw [𝓠                   , hP_coeff r hr, hsub, frobP, PowerSeries.coeff_mk,
        if_pos (dvd_mul_right p m), 𝓛                       m hp.pos, Yp, PowerSeries.coeff_mk] at hc
      rw [hc, mul_comm]
    · intro k hk hkr
      rw [𝓠                   ]
      by_cases hkp : k < p
      · have hnd : ¬ p ∣ (p * m + r - k) := by
          intro hd
          have hkn : k ≤ p * m + r := 𝒷.mp               (𝒩.mp                hk)
          have hmod : (p * m + r) % p = k % p := by
            obtain ⟨q, hq⟩ := hd
            have : p * m + r = p * q + k := by omega
            rw [this, 𝓁              ]
          rw [𝓁              , 𝒴                hr, 𝒴                hkp] at hmod
          exact hkr hmod.symm
        simp [frobP, hnd]
      · rw [𝔓                                        (by omega : P.natDegree < k), zero_mul]
    · intro hnot
      simp only [𝒩               ] at hnot
      omega
  have hmod_digits : ∀ n : ℕ, (aZ n : ZMod p) = (((𝓈          p n).map aZ).prod : ZMod p) := by
    intro n
    induction n using 𝓏                       with
    | h n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [aZ_zero]
      · rw [Nat.digits_def' hp.one_lt (𝔫                  hn0), 𝖐            , 𝖎             ,
          𝔊           ]
        have hlt : n / p < n := Nat.div_lt_self (𝔫                  hn0) hp.one_lt
        rw [← ih (n / p) hlt]
        have hdm : p * (n / p) + n % p = n := 𝔛               n p
        conv_lhs => rw [← hdm]
        rw [ha_lucas (n / p) (n % p) (𝕔          n hp.pos), mul_comm]
  intro n _
  have hsub0 : ((aZ n - ((𝓈          p n).map aZ).prod : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_sub, hmod_digits n, sub_self]
  have hdvd : (p : ℤ) ∣ (aZ n - ((𝓈          p n).map aZ).prod) :=
    (𝓹                                 _ p).mp hsub0
  obtain ⟨z, hz⟩ := hdvd
  refine ⟨z, ?_⟩
  have hmap : ((𝓈          p n).map a).prod = (((𝓈          p n).map aZ).prod : ℚ) := by
    rw [𝕖                 , 𝕝           ]
    congr 1
    apply 𝕌                  
    intro d _
    exact (aZ_cast d).symm
  rw [← aZ_cast, hmap]
  exact_mod_cast hz


/-!
## Section 5: Evaluation Qp(-1) = sum C(2k,k)^3 = S_p^2
-/

private lemma central_choose_mod_p_zero {p k : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    (hk1 : (p - 1) / 2 < k) (hk2 : k < p) :
    ((2 * k).choose k : ZMod p) = 0 := by
  have hp : p.Prime := Fact.out
  have h2k_ge : p ≤ 2 * k := by omega
  have h2k_lt : 2 * k < 2 * p := by omega
  have hmod : (2 * k) % p = 2 * k - p := by
    have hEq : 2 * k = p * 1 + (2 * k - p) := by omega
    conv_lhs => rw [hEq]
    rw [𝓁              , 𝒴                (by omega)]
  have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := 2 * k) (k := k)
  have h' : ((2 * k).choose k : ZMod p) =
      (((2 * k) % p).choose (k % p) : ZMod p) * (((2 * k) / p).choose (k / p) : ZMod p) := by
    simpa [𝓓           ] using (𝓜                           _ _ p).mpr hluc
  rw [h', hmod, 𝒴                hk2, 𝒦                        (by omega : 2 * k - p < k)]
  simp

private lemma alt_choose_identity (k : ℕ) :
    ∑ j ∈ 𝒬            (k + 1), (-1 : ℤ) ^ j * (k.choose j : ℤ) * ((2 * k + j).choose (2 * k) : ℤ) =
      (-1 : ℤ) ^ k * ((2 * k).choose k : ℤ) := by
  have hpoly :
      ((𝒢            + 1 : ℤ[X]) ^ (2 * k)) * (1 + (-(𝒢            + 1))) ^ k =
        (-𝒢            : ℤ[X]) ^ k * (𝒢            + 1) ^ (2 * k) := by
    have h1 : (1 : ℤ[X]) + (-(𝒢            + 1)) = -𝒢            := by ring
    rw [h1, mul_comm]
  have hc := congr_arg (fun q : ℤ[X] => q.coeff (2 * k)) hpoly
  have hlhs :
      (((𝒢            + 1 : ℤ[X]) ^ (2 * k)) * (1 + (-(𝒢            + 1))) ^ k).coeff (2 * k) =
        ∑ j ∈ 𝒬            (k + 1), (-1 : ℤ) ^ j * (k.choose j : ℤ) * ((2 * k + j).choose (2 * k) : ℤ) := by
    have hpow : (1 + (-(𝒢            + 1)) : ℤ[X]) ^ k =
        ∑ j ∈ 𝒬            (k + 1), (-(𝒢            + 1)) ^ j * 1 ^ (k - j) * (k.choose j : ℤ[X]) := by
      rw [add_comm]; exact add_pow _ _ _
    rw [hpow, 𝓉             , 𝔭                         ]
    apply 𝒳                rfl
    intro j _
    have hterm :
        (𝒢            + 1 : ℤ[X]) ^ (2 * k) *
          ((-(𝒢            + 1)) ^ j * 1 ^ (k - j) * (k.choose j : ℤ[X])) =
        𝒞            ((-1 : ℤ) ^ j * (k.choose j : ℤ)) * (𝒢            + 1) ^ (2 * k + j) := by
      rw [neg_pow, one_pow, mul_one, pow_add, map_mul, map_pow, map_neg, map_one, map_natCast]
      ring
    rw [hterm, 𝒹                     , 𝔦                             ]
  have hrhs :
      ((-𝒢            : ℤ[X]) ^ k * (𝒢            + 1) ^ (2 * k)).coeff (2 * k) =
        (-1 : ℤ) ^ k * ((2 * k).choose k : ℤ) := by
    have hterm :
        (-𝒢            : ℤ[X]) ^ k * (𝒢            + 1) ^ (2 * k) =
          𝒞            ((-1 : ℤ) ^ k) * (𝒢            ^ k * (𝒢            + 1) ^ (2 * k)) := by
      rw [neg_pow, map_pow, map_neg, map_one]; ring
    rw [hterm, 𝒹                     , show 2 * k = k + k by omega, 𝕮                         ,
      𝔦                             ]
  rw [hlhs, hrhs] at hc
  exact hc

private lemma Qp_eval_neg_one {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) :
    (Qp p).eval (-1) = ∑ k ∈ 𝒬            ((p - 1) / 2 + 1), ((2 * k).choose k : ZMod p) ^ 3 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h1 : (Qp p).eval (-1) = ∑ n ∈ 𝒬            p, (-1 : ZMod p) ^ n * (b n : ZMod p) := by
    unfold Qp
    rw [𝓮                         ]
    apply 𝒳                rfl
    intro n _
    simp [mul_comm]
  rw [h1]
  have h2 :
      ∑ n ∈ 𝒬            p, (-1 : ZMod p) ^ n * (b n : ZMod p) =
        ∑ n ∈ 𝒬            p, ∑ k ∈ 𝒬            p, (-1 : ZMod p) ^ n * (F n k : ZMod p) := by
    apply 𝒳                rfl
    intro n hn
    have hnp : n < p := 𝒩.mp                hn
    unfold b
    rw [𝔇           , 𝓉             ]
    apply 𝓸                 (𝔨                 (by omega : n + 1 ≤ p))
    intro k _ hk
    have hgt : n < k := by simp only [𝒩               ] at hk; omega
    simp [F, 𝒦                        hgt]
  rw [h2, 𝔲              ]
  have hsub : 𝒬            ((p - 1) / 2 + 1) ⊆ 𝒬            p := 𝔨                 (by omega)
  rw [← 𝓸                 hsub]
  · apply 𝒳                rfl
    intro k hk
    have hkm : k ≤ (p - 1) / 2 := 𝒷.mp               (𝒩.mp                hk)
    have h2kp : 2 * k < p := by omega
    have hinner' :
        ∑ n ∈ 𝒬            p, (-1 : ZMod p) ^ n * (F n k : ZMod p) =
          ∑ j ∈ 𝒬            (k + 1), (-1 : ZMod p) ^ (k + j) * (F (k + j) k : ZMod p) := by
      have hsub_n : 𝖋          k (2 * k) ⊆ 𝒬            p := by
        intro n hn; simp only [𝔞             , 𝒩               ] at hn ⊢; omega
      rw [← 𝓸                 hsub_n]
      · symm
        apply 𝔀               (fun j => k + j)
        · intro j hj; simp only [𝒩               , 𝔞             ] at hj ⊢; omega
        · intro j1 _ j2 _ heq; dsimp only at heq; omega
        · intro n hn; simp only [𝓗             , 𝔞             ] at hn
          exact ⟨n - k, by simp only [𝓗             , 𝒩               ]; omega, by dsimp only; omega⟩
        · intro _ _; rfl
      · intro n _ hnot
        simp only [𝔞             , not_and_or, not_le] at hnot
        rcases hnot with hlt | hgt
        · simp [F, 𝒦                        hlt]
        · simp [F, 𝒦                        hgt]
    rw [hinner']
    have hfact :
        ∑ j ∈ 𝒬            (k + 1), (-1 : ZMod p) ^ (k + j) * (F (k + j) k : ZMod p) =
          (-1 : ZMod p) ^ k * ((2 * k).choose k : ZMod p) ^ 2 *
            ∑ j ∈ 𝒬            (k + 1),
              (-1 : ZMod p) ^ j * (k.choose j : ZMod p) * ((2 * k + j).choose (2 * k) : ZMod p) := by
      rw [𝓉             ]
      apply 𝒳                rfl
      intro j _
      rw [F_eq_central_sq (by omega : k ≤ k + j)]
      have h1' : k + j + k = 2 * k + j := by omega
      have h2' : k + j - k = j := by omega
      rw [h1', h2', pow_add]
      push_cast
      ring
    rw [hfact]
    have halt := congr_arg (fun z : ℤ => (z : ZMod p)) (alt_choose_identity k)
    simp only [𝔉           , 𝔊           , 𝕠           , 𝔰           , 𝔯           ,
      𝓿               ] at halt
    rw [halt]
    have hneg1 : (-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    calc
      (-1 : ZMod p) ^ k * ((2 * k).choose k : ZMod p) ^ 2 *
          ((-1 : ZMod p) ^ k * ((2 * k).choose k : ZMod p))
          = ((-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k) * ((2 * k).choose k : ZMod p) ^ 3 := by ring
      _ = ((2 * k).choose k : ZMod p) ^ 3 := by rw [hneg1, one_mul]
  · intro k hk hnot
    have hkp : k < p := 𝒩.mp                hk
    have hk_gt : (p - 1) / 2 < k := by simp only [𝒩               ] at hnot; omega
    apply 𝓔                 
    intro n _
    by_cases hkn : k ≤ n
    · rw [F_eq_central_sq hkn]
      push_cast
      rw [central_choose_mod_p_zero hp_odd hk_gt hkp]
      ring
    · simp [F, 𝒦                        (by omega : n < k)]

-- Legendre square polynomial identity in ℚ[X]
private noncomputable def Qleg (m : ℕ) : ℚ[X] :=
  ∑ k ∈ 𝒬            (m + 1),
    𝒞            ((m.choose k : ℚ) ^ 2) * (𝒢            - 1) ^ (m - k) * (𝒢            + 1) ^ k

private lemma Qleg_eq_trinom (m : ℕ) :
    Qleg m = ∑ j ∈ 𝒬            (m / 2 + 1),
      𝒞            ((m.choose (2 * j) * (2 * j).choose j : ℕ) : ℚ) *
        (𝒢            ^ 2 - 1) ^ j * (2 * 𝒢           ) ^ (m - 2 * j) := by
  -- Compare coeff m in (ℚ[X])[Y] of ((Y + C(t-1))*(Y + C(t+1)))^m = ((Y^2 + C(t^2-1)) + C(2t)*Y)^m
  let t : ℚ[X] := 𝒢           
  let Y : (ℚ[X])[X] := 𝒢           
  have heq :
      (Y + 𝒞            (t - 1)) ^ m * (Y + 𝒞            (t + 1)) ^ m =
        ((Y ^ 2 + 𝒞            (t ^ 2 - 1)) + 𝒞            (2 * t) * Y) ^ m := by
    rw [← mul_pow]
    congr 1
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat]
    ring
  have hc := congr_arg (fun q : (ℚ[X])[X] => q.coeff m) heq
  have hbin : ∀ (a : ℚ[X]) (i : ℕ),
      ((Y + 𝒞            a) ^ m).coeff i = 𝒞            (m.choose i : ℚ) * a ^ (m - i) := by
    intro a i
    rw [add_pow, 𝓚                          ]
    by_cases him : i ≤ m
    · rw [𝓆                    i]
      · have h1 : Y ^ i * 𝒞            a ^ (m - i) * (m.choose i : (ℚ[X])[X]) =
            𝒞            (𝒞            (m.choose i : ℚ) * a ^ (m - i)) * Y ^ i := by
          rw [map_mul, map_pow, 𝓅                      ]; simp [𝓅                      ]; ring
        rw [h1, 𝒹                     , 𝓾                          , mul_one]
      · intro k _ hki
        have h1 : Y ^ k * 𝒞            a ^ (m - k) * (m.choose k : (ℚ[X])[X]) =
            𝒞            (𝒞            (m.choose k : ℚ) * a ^ (m - k)) * Y ^ k := by
          rw [map_mul, map_pow, 𝓅                      ]; simp [𝓅                      ]; ring
        rw [h1, 𝒹                     , 𝓂                     , if_neg (Ne.symm hki), mul_zero]
      · intro hnot; simp only [𝒩               ] at hnot; omega
    · rw [𝒦                        (by omega : m < i), 𝓑            , map_zero, zero_mul]
      apply 𝓔                 
      intro k hk
      have hkm : k ≤ m := 𝒷.mp               (𝒩.mp                hk)
      have h1 : Y ^ k * 𝒞            a ^ (m - k) * (m.choose k : (ℚ[X])[X]) =
          𝒞            (𝒞            (m.choose k : ℚ) * a ^ (m - k)) * Y ^ k := by
        rw [map_mul, map_pow, 𝓅                      ]; simp [𝓅                      ]; ring
      rw [h1, 𝒹                     , 𝓂                     , if_neg (by omega), mul_zero]
  have hlhs :
      ((Y + 𝒞            (t - 1)) ^ m * (Y + 𝒞            (t + 1)) ^ m).coeff m = Qleg m := by
    rw [𝕭                   , 𝒲                                             (fun i j => ((Y + 𝒞            (t - 1)) ^ m).coeff i * ((Y + 𝒞            (t + 1)) ^ m).coeff j)]
    unfold Qleg
    apply 𝒳                rfl
    intro k hk
    have hkm : k ≤ m := 𝒷.mp               (𝒩.mp                hk)
    rw [hbin (t - 1) k, hbin (t + 1) (m - k), 𝕚               hkm, Nat.sub_sub_self hkm]
    simp only [t, map_pow]; ring
  have hrhs :
      (((Y ^ 2 + 𝒞            (t ^ 2 - 1)) + 𝒞            (2 * t) * Y) ^ m).coeff m =
        ∑ j ∈ 𝒬            (m / 2 + 1),
          𝒞            ((m.choose (2 * j) * (2 * j).choose j : ℕ) : ℚ) *
            (t ^ 2 - 1) ^ j * (2 * t) ^ (m - 2 * j) := by
    rw [add_pow, 𝓚                          ]
    have hinner : ∀ s ∈ 𝒬            (m + 1),
        ((Y ^ 2 + 𝒞            (t ^ 2 - 1)) ^ s * (𝒞            (2 * t) * Y) ^ (m - s) *
          (m.choose s : (ℚ[X])[X])).coeff m =
        if Even s then
          𝒞            ((m.choose s * s.choose (s / 2) : ℕ) : ℚ) *
            (t ^ 2 - 1) ^ (s / 2) * (2 * t) ^ (m - s)
        else 0 := by
      intro s hs
      have hsm : s ≤ m := 𝒷.mp               (𝒩.mp                hs)
      rw [add_pow, 𝔜             , 𝔜             , 𝓚                          ]
      have hterm : ∀ i ∈ 𝒬            (s + 1),
          ((Y ^ 2) ^ i * 𝒞            (t ^ 2 - 1) ^ (s - i) * (s.choose i : (ℚ[X])[X]) *
            (𝒞            (2 * t) * Y) ^ (m - s) * (m.choose s : (ℚ[X])[X])).coeff m =
          if 2 * i + (m - s) = m then
            𝒞            ((m.choose s * s.choose i : ℕ) : ℚ) *
              (t ^ 2 - 1) ^ (s - i) * (2 * t) ^ (m - s)
          else 0 := by
        intro i _
        have h1 :
            (Y ^ 2) ^ i * 𝒞            (t ^ 2 - 1) ^ (s - i) * (s.choose i : (ℚ[X])[X]) *
              (𝒞            (2 * t) * Y) ^ (m - s) * (m.choose s : (ℚ[X])[X]) =
            𝒞            (𝒞            ((m.choose s * s.choose i : ℕ) : ℚ) *
                (t ^ 2 - 1) ^ (s - i) * (2 * t) ^ (m - s)) * Y ^ (2 * i + (m - s)) := by
          rw [← pow_mul, mul_pow, pow_add]
          simp only [map_mul, map_pow, map_natCast, 𝓓           ]
          ring
        rw [h1, 𝒹                     , 𝓂                     ]
        split_ifs with h1' h2'
        · rw [mul_one]
        · omega
        · omega
        · rw [mul_zero]
      rw [𝒳                rfl hterm]
      split_ifs with hev
      · obtain ⟨j, rfl⟩ := hev
        have hj_eq : (j + j) / 2 = j := by omega
        have hj_sub : j + j - j = j := by omega
        rw [𝓆                    j]
        · rw [if_pos (by omega), hj_eq, hj_sub]
        · intro i _ hij
          rw [if_neg (by omega)]
        · intro hnot; simp only [𝒩               ] at hnot; omega
      · apply 𝓔                 
        intro i _
        rw [if_neg]
        intro heq_i
        exact hev ⟨i, by omega⟩
    rw [𝒳                rfl hinner]
    rw [← 𝕏                ]
    symm
    apply 𝔀               (fun j => 2 * j)
    · intro j hj
      simp only [𝓲                , 𝒩               ] at hj ⊢
      exact ⟨by omega, even_two_mul j⟩
    · intro j1 _ j2 _ heq; dsimp only at heq; omega
    · intro s hs
      simp only [𝓗             , 𝓲                , 𝒩               ] at hs
      obtain ⟨j, rfl⟩ := hs.2
      exact ⟨j, by simp only [𝓗             , 𝒩               ]; omega, by dsimp only; omega⟩
    · intro j _
      simp [𝓛                       j (by omega : 0 < 2)]
  rw [hlhs, hrhs] at hc
  exact hc

private lemma Qleg_ode (m : ℕ) :
    (𝒢            ^ 2 - 1) * 𝒜                     (𝒜                     (Qleg m)) +
      2 * 𝒢            * 𝒜                     (Qleg m) -
      𝒞            ((m * (m + 1) : ℕ) : ℚ) * Qleg m = 0 := by
  let g : ℕ → ℕ → ℚ[X] := fun a b => (𝒢            - 1) ^ a * (𝒢            + 1) ^ b
  have hg_ode : ∀ a b : ℕ, a + b = m →
      (𝒢            ^ 2 - 1) * 𝒜                     (𝒜                     (g a b)) +
        2 * 𝒢            * 𝒜                     (g a b) -
        𝒞            ((m * (m + 1) : ℕ) : ℚ) * g a b =
      𝒞            ((a : ℚ) ^ 2) * (g (a - 1) (b + 1) - g a b) +
        𝒞            ((b : ℚ) ^ 2) * (g (a + 1) (b - 1) - g a b) := by
    intro a b hab
    subst hab
    have hd1 : 𝒜                     (g a b) =
        𝒞            (a : ℚ) * g (a - 1) b + 𝒞            (b : ℚ) * g a (b - 1) := by
      simp only [g, 𝒪                        , 𝒱                        ,
        𝓊                        , 𝒸                        , 𝓇                      ,
        𝓐                        , sub_zero, add_zero, mul_one, 𝓅                      ]
      ring
    have hX2g1 : (𝒢            ^ 2 - 1) * 𝒜                     (g a b) =
        𝒞            (a : ℚ) * g a (b + 1) + 𝒞            (b : ℚ) * g (a + 1) b := by
      rw [hd1, mul_add]
      have h1 : (𝒢            ^ 2 - 1) * (𝒞            (a : ℚ) * g (a - 1) b) =
          𝒞            (a : ℚ) * g a (b + 1) := by
        rcases a with _ | a
        · simp
        · simp only [g, 𝓫                 , pow_succ]
          ring
      have h2 : (𝒢            ^ 2 - 1) * (𝒞            (b : ℚ) * g a (b - 1)) =
          𝒞            (b : ℚ) * g (a + 1) b := by
        rcases b with _ | b
        · simp
        · simp only [g, 𝓫                 , pow_succ]
          ring
      rw [h1, h2]
    have hlhs :
        (𝒢            ^ 2 - 1) * 𝒜                     (𝒜                     (g a b)) +
          2 * 𝒢            * 𝒜                     (g a b) =
        𝒜                     ((𝒢            ^ 2 - 1) * 𝒜                     (g a b)) := by
      conv_rhs => rw [𝒪                        , 𝓊                        , 𝒱                        ,
        𝓇                      , 𝓐                        ]
      simp [map_ofNat]; ring
    rw [hlhs, hX2g1, 𝒸                        , 𝒽                          , 𝒽                          ]
    have hdA : 𝒜                     (g a (b + 1)) =
        𝒞            (a : ℚ) * g (a - 1) (b + 1) + 𝒞            ((b + 1 : ℕ) : ℚ) * g a b := by
      simp only [g, 𝒪                        , 𝒱                        ,
        𝓊                        , 𝒸                        , 𝓇                      ,
        𝓐                        , sub_zero, add_zero, mul_one, 𝓫                 ,
        𝓅                      ]
      ring
    have hdB : 𝒜                     (g (a + 1) b) =
        𝒞            ((a + 1 : ℕ) : ℚ) * g a b + 𝒞            (b : ℚ) * g (a + 1) (b - 1) := by
      simp only [g, 𝒪                        , 𝒱                        ,
        𝓊                        , 𝒸                        , 𝓇                      ,
        𝓐                        , sub_zero, add_zero, mul_one, 𝓫                 ,
        𝓅                      ]
      ring
    rw [hdA, hdB]
    simp only [map_pow, map_natCast]
    push_cast
    ring
  -- Sum over k ∈ range (m + 1) and telescope!
  have hsum :
      (𝒢            ^ 2 - 1) * 𝒜                     (𝒜                     (Qleg m)) +
        2 * 𝒢            * 𝒜                     (Qleg m) -
        𝒞            ((m * (m + 1) : ℕ) : ℚ) * Qleg m =
      ∑ k ∈ 𝒬            (m + 1),
        𝒞            ((m.choose k : ℚ) ^ 2) *
          (𝒞            (((m - k : ℕ) : ℚ) ^ 2) * (g (m - k - 1) (k + 1) - g (m - k) k) +
            𝒞            ((k : ℚ) ^ 2) * (g (m - k + 1) (k - 1) - g (m - k) k)) := by
    unfold Qleg
    simp only [𝕧                        , 𝒽                          ,
      𝓉             , ← 𝕀                     , ← 𝔾                     ]
    apply 𝒳                rfl
    intro k hk
    have hkm : k ≤ m := 𝒷.mp               (𝒩.mp                hk)
    have h1 := hg_ode (m - k) k (by omega)
    have h2 :
        (𝒢            ^ 2 - 1) * (𝒞            ((m.choose k : ℚ) ^ 2) *
            𝒜                     (𝒜                     (g (m - k) k))) +
          2 * 𝒢            * (𝒞            ((m.choose k : ℚ) ^ 2) *
            𝒜                     (g (m - k) k)) -
          𝒞            ((m * (m + 1) : ℕ) : ℚ) * (𝒞            ((m.choose k : ℚ) ^ 2) * g (m - k) k) =
        𝒞            ((m.choose k : ℚ) ^ 2) *
          ((𝒢            ^ 2 - 1) * 𝒜                     (𝒜                     (g (m - k) k)) +
            2 * 𝒢            * 𝒜                     (g (m - k) k) -
            𝒞            ((m * (m + 1) : ℕ) : ℚ) * g (m - k) k) := by ring
    change _ = _
    have hmul_assoc : 𝒞            ((m.choose k : ℚ) ^ 2) * (𝒢            - 1) ^ (m - k) * (𝒢            + 1) ^ k =
        𝒞            ((m.choose k : ℚ) ^ 2) * g (m - k) k := by simp [g, mul_assoc]
    simp only [hmul_assoc, 𝒽                          ]
    rw [h2, h1]
  rw [hsum]
  let H : ℕ → ℚ[X] := fun k =>
    𝒞            ((m.choose k : ℚ) ^ 2 * (k : ℚ) ^ 2) * (g (m - k) k - g (m + 1 - k) (k - 1))
  have htel :
      ∀ k ∈ 𝒬            (m + 1),
        𝒞            ((m.choose k : ℚ) ^ 2) *
          (𝒞            (((m - k : ℕ) : ℚ) ^ 2) * (g (m - k - 1) (k + 1) - g (m - k) k) +
            𝒞            ((k : ℚ) ^ 2) * (g (m - k + 1) (k - 1) - g (m - k) k)) =
        H (k + 1) - H k := by
    intro k hk
    have hkm : k ≤ m := 𝒷.mp               (𝒩.mp                hk)
    have hch : (m.choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) = (m.choose k : ℚ) * ((m - k : ℕ) : ℚ) := by
      exact_mod_cast 𝓷                        m k
    have hch2 : (m.choose (k + 1) : ℚ) ^ 2 * ((k + 1 : ℕ) : ℚ) ^ 2 =
        (m.choose k : ℚ) ^ 2 * ((m - k : ℕ) : ℚ) ^ 2 := by
      linear_combination (m.choose (k + 1) * ((k + 1 : ℕ) : ℚ) + m.choose k * ((m - k : ℕ) : ℚ)) * hch
    simp only [H, 𝓫                 ]
    have hs1 : m - (k + 1) = m - k - 1 := by omega
    have hs2 : m + 1 - (k + 1) = m - k := by omega
    have hs3 : m + 1 - k = m - k + 1 := by omega
    rw [hs1, hs2, hs3, hch2]
    simp only [map_mul]
    ring
  rw [𝒳                rfl htel, 𝕄                    H (m + 1)]
  have hH0 : H 0 = 0 := by simp [H]
  have hHm : H (m + 1) = 0 := by
    simp [H, 𝒦                        (by omega : m < m + 1)]
  rw [hH0, hHm, sub_self]

private noncomputable def L3_leg (m : ℕ) (F : ℚ[X]) : ℚ[X] :=
  let lam : ℚ[X] := 𝒞            ((m * (m + 1) : ℕ) : ℚ)
  let F1 := 𝒜                     F
  let F2 := 𝒜                     F1
  let F3 := 𝒜                     F2
  (𝒢            ^ 2 - 1) ^ 2 * F3 +
    6 * 𝒢            * (𝒢            ^ 2 - 1) * F2 +
    (6 * 𝒢            ^ 2 - 2 - 4 * lam * (𝒢            ^ 2 - 1)) * F1 -
    4 * lam * 𝒢            * F

private lemma L3_leg_sub (m : ℕ) (F G : ℚ[X]) :
    L3_leg m (F - G) = L3_leg m F - L3_leg m G := by
  simp only [L3_leg, 𝓊                        ]
  ring

private lemma L3_leg_sq_Qleg (m : ℕ) : L3_leg m ((Qleg m) ^ 2) = 0 := by
  set Q := Qleg m
  set Q1 := 𝒜                     Q
  set Q2 := 𝒜                     Q1
  set Q3 := 𝒜                     Q2
  set lam : ℚ[X] := 𝒞            ((m * (m + 1) : ℕ) : ℚ)
  set L := (𝒢            ^ 2 - 1) * Q2 + 2 * 𝒢            * Q1 - lam * Q
  have hL : L = 0 := Qleg_ode m
  have hdL : 𝒜                     L = 0 := by rw [hL]; simp
  have hdlam : 𝒜                     lam = 0 := 𝔎                      
  have hdL_exp :
      𝒜                     L =
        (𝒢            ^ 2 - 1) * Q3 + 4 * 𝒢            * Q2 + (2 - lam) * Q1 := by
    change 𝒜                     ((𝒢            ^ 2 - 1) * Q2 + 2 * 𝒢            * Q1 - lam * Q) = _
    simp only [𝓊                        , 𝒸                        , 𝒪                        ,
      𝒱                        , 𝓇                      , 𝓐                        ,
      𝓧                          , hdlam, 𝓙             , map_ofNat]
    change ((2 * 𝒢            ^ 1 * 1 - 0) * Q2 + (𝒢            ^ 2 - 1) * Q3) +
      ((0 * 𝒢            + 2 * 1) * Q1 + 2 * 𝒢            * Q2) -
      (0 * Q + lam * Q1) = _
    ring
  have hd1W : 𝒜                     (Q ^ 2) = 2 * Q * Q1 := by
    rw [𝒱                        ]
    simp only [𝓙             , map_ofNat]
    change 2 * Q ^ 1 * Q1 = _
    ring
  have hd2W : 𝒜                     (𝒜                     (Q ^ 2)) = 2 * Q * Q2 + 2 * Q1 ^ 2 := by
    rw [hd1W, 𝒪                        , 𝒪                        , 𝓧                          ]
    change (0 * Q + 2 * Q1) * Q1 + 2 * Q * Q2 = _
    ring
  have hd3W : 𝒜                     (𝒜                     (𝒜                     (Q ^ 2))) =
      2 * Q * Q3 + 6 * Q1 * Q2 := by
    rw [hd2W, 𝒸                        , 𝒪                        , 𝒪                        ,
      𝒪                        , 𝒱                        , 𝓧                          ]
    simp only [𝓙             , map_ofNat]
    change ((0 * Q + 2 * Q1) * Q2 + 2 * Q * Q3) + (0 * Q1 ^ 2 + 2 * (2 * Q1 ^ 1 * Q2)) = _
    ring
  have hid :
      L3_leg m (Q ^ 2) =
        (𝒢            ^ 2 - 1) * (2 * Q * 𝒜                     L + 6 * Q1 * L) +
          4 * 𝒢            * Q * L := by
    simp only [L3_leg]
    rw [hd3W, hd2W, hd1W, hdL_exp]
    dsimp only [L]
    ring
  rw [hid, hdL, hL]
  ring

private noncomputable def Gleg (m : ℕ) : ℚ[X] :=
  ∑ k ∈ 𝒬            (m + 1),
    𝒞            ((4 : ℚ) ^ m * (m.choose k : ℚ) * ((m + k).choose k : ℚ) * ((2 * k).choose k : ℚ)) *
      𝒢            ^ k

private lemma Gleg_coeff (m k : ℕ) :
    (Gleg m).coeff k =
      (4 : ℚ) ^ m * (m.choose k : ℚ) * ((m + k).choose k : ℚ) * ((2 * k).choose k : ℚ) := by
  unfold Gleg
  rw [𝔭                         ]
  by_cases hkm : k ≤ m
  · rw [𝓆                    k]
    · rw [𝒹                     , 𝓾                          , mul_one]
    · intro i _ hik
      rw [𝒹                     , 𝓂                     , if_neg (Ne.symm hik), mul_zero]
    · intro hnot; simp only [𝒩               ] at hnot; omega
  · rw [𝒦                        (by omega : m < k)]
    simp only [𝓑            , mul_zero, zero_mul]
    apply 𝓔                 
    intro i hi
    have him : i ≤ m := 𝒷.mp               (𝒩.mp                hi)
    rw [𝒹                     , 𝓂                     , if_neg (by omega : k ≠ i), mul_zero]

private lemma choose_succ_succ_mul (a b : ℕ) :
    (a + 1).choose (b + 1) * (b + 1) = a.choose b * (a + 1) := by
  by_cases h : b ≤ a
  · have e1 := 𝒥                                      (Nat.succ_le_succ h)
    have e2 := 𝒥                                      h
    have hsub : a + 1 - (b + 1) = a - b := by omega
    rw [hsub] at e1
    apply 𝒾                          (by positivity : 0 < b.factorial * (a - b).factorial)
    calc (a + 1).choose (b + 1) * (b + 1) * (b.factorial * (a - b).factorial)
        = (a + 1).choose (b + 1) * ((b + 1) * b.factorial) * (a - b).factorial := by ring
      _ = (a + 1).choose (b + 1) * (b + 1).factorial * (a - b).factorial := by rw [← 𝒯                 ]
      _ = (a + 1).factorial := e1
      _ = (a + 1) * a.factorial := 𝒯                  a
      _ = (a + 1) * (a.choose b * b.factorial * (a - b).factorial) := by rw [← e2]
      _ = a.choose b * (a + 1) * (b.factorial * (a - b).factorial) := by ring
  · rw [𝒦                        (by omega), 𝒦                        (by omega)]
    simp

private lemma Gleg_coeff_rec (m k : ℕ) :
    ((k : ℚ) + 1) ^ 3 * (Gleg m).coeff (k + 1) =
      2 * (2 * (k : ℚ) + 1) * ((m : ℚ) - (k : ℚ)) * ((m : ℚ) + (k : ℚ) + 1) * (Gleg m).coeff k := by
  rw [Gleg_coeff, Gleg_coeff]
  by_cases hkm : k + 1 ≤ m
  · have h1 : (m.choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) = (m.choose k : ℚ) * ((m - k : ℕ) : ℚ) := by
      exact_mod_cast 𝓷                        m k
    have h2 : ((m + (k + 1)).choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) =
        ((m + k).choose k : ℚ) * ((m + k + 1 : ℕ) : ℚ) := by
      exact_mod_cast choose_succ_succ_mul (m + k) k
    have h3 : ((2 * (k + 1)).choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) =
        ((2 * k).choose k : ℚ) * 2 * ((2 * k + 1 : ℕ) : ℚ) := by
      have hnat : (2 * (k + 1)).choose (k + 1) * (k + 1) = (2 * k).choose k * 2 * (2 * k + 1) := by
        have e1 := 𝒥                                      (by omega : k + 1 ≤ 2 * (k + 1))
        have e2 := 𝒥                                      (by omega : k ≤ 2 * k)
        have s1 : 2 * (k + 1) - (k + 1) = k + 1 := by omega
        have s2 : 2 * k - k = k := by omega
        rw [s1] at e1; rw [s2] at e2
        apply 𝒾                          (by positivity : 0 < k.factorial ^ 2 * (k + 1))
        have hkf : (k + 1).factorial = (k + 1) * k.factorial := 𝒯                  k
        have h2kf : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
          have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
          rw [this, 𝒯                 , 𝒯                 ]; ring
        calc
          (2 * (k + 1)).choose (k + 1) * (k + 1) * (k.factorial ^ 2 * (k + 1))
              = (2 * (k + 1)).choose (k + 1) * ((k + 1) * k.factorial) * ((k + 1) * k.factorial) := by ring
          _ = (2 * (k + 1)).choose (k + 1) * (k + 1).factorial * (k + 1).factorial := by rw [← hkf]
          _ = (2 * (k + 1)).factorial := e1
          _ = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := h2kf
          _ = (2 * k + 2) * (2 * k + 1) * ((2 * k).choose k * k.factorial * k.factorial) := by rw [← e2]
          _ = (2 * k).choose k * 2 * (2 * k + 1) * (k.factorial ^ 2 * (k + 1)) := by ring
      exact_mod_cast hnat
    have hsub : ((m - k : ℕ) : ℚ) = (m : ℚ) - (k : ℚ) := 𝔈            (by omega)
    rw [hsub] at h1
    push_cast at h1 h2 h3
    calc
      ((k : ℚ) + 1) ^ 3 * ((4 : ℚ) ^ m * (m.choose (k + 1) : ℚ) *
          ((m + (k + 1)).choose (k + 1) : ℚ) * ((2 * (k + 1)).choose (k + 1) : ℚ))
          = (4 : ℚ) ^ m * ((m.choose (k + 1) : ℚ) * ((k : ℚ) + 1)) *
            (((m + (k + 1)).choose (k + 1) : ℚ) * ((k : ℚ) + 1)) *
            (((2 * (k + 1)).choose (k + 1) : ℚ) * ((k : ℚ) + 1)) := by ring
      _ = (4 : ℚ) ^ m * ((m.choose k : ℚ) * ((m : ℚ) - (k : ℚ))) *
            (((m + k).choose k : ℚ) * ((m : ℚ) + (k : ℚ) + 1)) *
            (((2 * k).choose k : ℚ) * 2 * (2 * (k : ℚ) + 1)) := by rw [h1, h2, h3]
      _ = 2 * (2 * (k : ℚ) + 1) * ((m : ℚ) - (k : ℚ)) * ((m : ℚ) + (k : ℚ) + 1) *
            ((4 : ℚ) ^ m * (m.choose k : ℚ) * ((m + k).choose k : ℚ) * ((2 * k).choose k : ℚ)) := by ring
  · by_cases hkm' : k = m
    · subst k
      rw [𝒦                        (by omega : m < m + 1)]
      simp
    · rw [𝒦                        (by omega : m < k + 1),
        𝒦                        (by omega : m < k)]
      simp

private lemma Gleg_ode (m : ℕ) :
    let G := Gleg m
    let G1 := 𝒜                     G
    let G2 := 𝒜                     G1
    let G3 := 𝒜                     G2
    let lam : ℚ[X] := 𝒞            ((m * (m + 1) : ℕ) : ℚ)
    𝒢            ^ 2 * (4 * 𝒢            + 1) * G3 +
      3 * 𝒢            * (6 * 𝒢            + 1) * G2 +
      (1 + 12 * 𝒢            - 4 * lam * 𝒢           ) * G1 -
      2 * lam * G = 0 := by
  intro G G1 G2 G3 lam
  ext k
  rw [𝔶                    ]
  have hexp :
      𝒢            ^ 2 * (4 * 𝒢            + 1) * G3 +
        3 * 𝒢            * (6 * 𝒢            + 1) * G2 +
        (1 + 12 * 𝒢            - 4 * lam * 𝒢           ) * G1 - 2 * lam * G =
      𝒞            4 * (𝒢            ^ 3 * G3) + 𝒢            ^ 2 * G3 +
        𝒞            18 * (𝒢            ^ 2 * G2) + 𝒞            3 * (𝒢            * G2) +
        G1 + 𝒞            (12 - 4 * ((m * (m + 1) : ℕ) : ℚ)) * (𝒢            * G1) -
        𝒞            (2 * ((m * (m + 1) : ℕ) : ℚ)) * G := by
    simp only [lam, map_sub, map_mul, map_ofNat]; ring
  rw [hexp]
  simp only [𝔘                   , 𝔗                   , 𝒹                     ]
  have hcG1 : ∀ n : ℕ, G1.coeff n = G.coeff (n + 1) * ((n : ℚ) + 1) := by
    intro n; exact 𝓨                           G n
  have hcG2 : ∀ n : ℕ, G2.coeff n = G.coeff (n + 2) * ((n : ℚ) + 2) * ((n : ℚ) + 1) := by
    intro n; rw [show G2 = 𝒜                     G1 from rfl, 𝓨                          , hcG1]; push_cast; ring
  have hcG3 : ∀ n : ℕ, G3.coeff n =
      G.coeff (n + 3) * ((n : ℚ) + 3) * ((n : ℚ) + 2) * ((n : ℚ) + 1) := by
    intro n; rw [show G3 = 𝒜                     G2 from rfl, 𝓨                          , hcG2]; push_cast; ring
  have hrec := Gleg_coeff_rec m k
  rcases k with _ | _ | _ | k
  · simp only [𝓩                          , 𝕰                          , hcG1]
    simp only [𝓑            , zero_add] at hrec ⊢
    norm_num at hrec ⊢
    change G.coeff 1 - 2 * ((m : ℚ) * ((m : ℚ) + 1)) * G.coeff 0 = 0
    push_cast at hrec ⊢; linarith
  · simp only [𝓩                          , 𝔏                     , hcG1, hcG2]
    norm_num at hrec ⊢
    push_cast at hrec ⊢; linarith
  · simp only [𝓩                          , 𝔏                     , hcG1, hcG2, hcG3]
    norm_num at hrec ⊢
    push_cast at hrec ⊢; linarith
  · simp only [𝓩                          , 𝔏                     ]
    have h1 : 3 ≤ k + 1 + 1 + 1 := by omega
    have h2 : 2 ≤ k + 1 + 1 + 1 := by omega
    rw [if_pos h1, if_pos h2]
    simp only [hcG1, hcG2, hcG3]
    have s1 : k + 1 + 1 + 1 - 3 + 3 = k + 3 := by omega
    have s2 : k + 1 + 1 + 1 - 2 + 3 = k + 4 := by omega
    have s3 : k + 1 + 1 + 1 - 2 + 2 = k + 3 := by omega
    have s4 : k + 1 + 1 + 1 - 1 + 2 = k + 4 := by omega
    have s5 : k + 1 + 1 + 1 + 1 = k + 4 := by omega
    have s6 : k + 1 + 1 + 1 - 1 + 1 = k + 3 := by omega
    have s7 : k + 1 + 1 + 1 = k + 3 := by omega
    have s8 : k + 1 + 1 + 1 - 3 = k := by omega
    have s9 : k + 1 + 1 + 1 - 2 = k + 1 := by omega
    have s10 : k + 1 + 1 + 1 - 1 = k + 2 := by omega
    simp only [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10] at hrec ⊢
    push_cast at hrec ⊢
    linarith

private lemma L3_leg_Gleg_comp (m : ℕ) :
    L3_leg m ((Gleg m).comp (𝒞            (1 / 4 : ℚ) * (𝒢            ^ 2 - 1))) = 0 := by
  set G := Gleg m
  set v : ℚ[X] := 𝒞            (1 / 4 : ℚ) * (𝒢            ^ 2 - 1)
  have hdv : 𝒜                     v = 𝒞            (1 / 2 : ℚ) * 𝒢            := by
    simp only [v, 𝒽                          , 𝓊                        , 𝒱                        ,
      𝓇                      , 𝓐                        , sub_zero, pow_one, mul_one,
      𝓙             , ← mul_assoc, ← map_mul]
    norm_num
  have hd1 : 𝒜                     (G.comp v) =
      𝒞            (1 / 2 : ℚ) * 𝒢            * (𝒜                     G).comp v := by
    rw [𝓯                         , hdv, mul_comm]
  have hd2 : 𝒜                     (𝒜                     (G.comp v)) =
      𝒞            (1 / 2 : ℚ) * (𝒜                     G).comp v +
        𝒞            (1 / 4 : ℚ) * 𝒢            ^ 2 *
          (𝒜                     (𝒜                     G)).comp v := by
    rw [hd1, 𝒪                        , 𝒽                          , 𝓇                      ,
      𝓯                         , hdv]
    simp only [mul_one]
    have h4 : (𝒞            (1 / 2 : ℚ) * 𝒞            (1 / 2 : ℚ) : ℚ[X]) = 𝒞            (1 / 4 : ℚ) := by
      rw [← map_mul]; norm_num
    linear_combination 𝒢            ^ 2 * (𝒜                     (𝒜                     G)).comp v * h4
  have hd3 : 𝒜                     (𝒜                     (𝒜                     (G.comp v))) =
      𝒞            (3 / 4 : ℚ) * 𝒢            *
        (𝒜                     (𝒜                     G)).comp v +
      𝒞            (1 / 8 : ℚ) * 𝒢            ^ 3 *
        (𝒜                     (𝒜                     (𝒜                     G))).comp v := by
    rw [hd2, 𝒸                        , 𝒽                          , 𝓯                         , hdv,
      𝒪                        , 𝒽                          , 𝒱                        ,
      𝓇                      , 𝓯                         , hdv]
    simp only [pow_one, mul_one, 𝓙             , map_ofNat]
    have h1 : (𝒞            (1 / 2 : ℚ) * 𝒞            (1 / 2 : ℚ) + 𝒞            (1 / 4 : ℚ) * 2 : ℚ[X]) =
        𝒞            (3 / 4 : ℚ) := by
      rw [← map_ofNat 𝒞            2, ← map_mul, ← map_mul, ← map_add]; norm_num
    have h2 : (𝒞            (1 / 4 : ℚ) * 𝒞            (1 / 2 : ℚ) : ℚ[X]) = 𝒞            (1 / 8 : ℚ) := by
      rw [← map_mul]; norm_num
    linear_combination
      𝒢            * (𝒜                     (𝒜                     G)).comp v * h1 +
      𝒢            ^ 3 * (𝒜                     (𝒜                     (𝒜                     G))).comp v * h2
  have hcomp0 := congr_arg (fun q : ℚ[X] => q.comp v) (Gleg_ode m)
  simp only [𝔙                  , 𝕴                  , 𝓽                  , 𝔸                  ,
    𝔣                , 𝕂                , 𝔒                    , 𝔚                  ,
    𝕡                   , 𝓙             ] at hcomp0
  have hX2_eq : 𝒢            ^ 2 - 1 = 4 * v := by
    simp only [v]
    rw [← map_ofNat 𝒞            4, ← mul_assoc, ← map_mul]; norm_num
  have hX2 : 𝒢            ^ 2 = 4 * v + 1 := by linear_combination hX2_eq
  have hid :
      L3_leg m (G.comp v) =
        2 * 𝒢            *
          (v ^ 2 * (4 * v + 1) * (𝒜                     (𝒜                     (𝒜                     G))).comp v +
            3 * v * (6 * v + 1) * (𝒜                     (𝒜                     G)).comp v +
            (1 + 12 * v - 4 * 𝒞            ((m * (m + 1) : ℕ) : ℚ) * v) * (𝒜                     G).comp v -
            2 * 𝒞            ((m * (m + 1) : ℕ) : ℚ) * G.comp v) := by
    simp only [L3_leg]
    rw [hd3, hd2, hd1]
    have c1 : (𝒞            (1 / 2 : ℚ) : ℚ[X]) * 2 = 1 := by
      rw [← map_ofNat 𝒞            2, ← map_mul]; norm_num
    have c2 : (𝒞            (1 / 4 : ℚ) : ℚ[X]) * 4 = 1 := by
      rw [← map_ofNat 𝒞            4, ← map_mul]; norm_num
    have c3 : (𝒞            (3 / 4 : ℚ) : ℚ[X]) * 4 = 3 := by
      rw [← map_ofNat 𝒞            4, ← map_mul, show (3 / 4 : ℚ) * 4 = 3 by norm_num, map_ofNat]
    have c4 : (𝒞            (1 / 8 : ℚ) : ℚ[X]) * 8 = 1 := by
      rw [← map_ofNat 𝒞            8, ← map_mul]; norm_num
    -- Substitute X^2 - 1 = 4*v and X^2 = 4*v + 1
    have hX3 : 𝒢            ^ 3 = 𝒢            * (4 * v + 1) := by
      rw [pow_succ', hX2]
    rw [hX2_eq, hX3, hX2]
    linear_combination
      (2 * v ^ 2 * 𝒢            * (4 * v + 1) *
        (𝒜                     (𝒜                     (𝒜                     G))).comp v) * c4 +
      (4 * v ^ 2 * 𝒢            * (𝒜                     (𝒜                     G)).comp v) * c3 +
      (6 * v * 𝒢            * (4 * v + 1) * (𝒜                     (𝒜                     G)).comp v) * c2 +
      ((12 * v * 𝒢            + (12 * v + 2 - 8 * 𝒞            ((m * (m + 1) : ℕ) : ℚ) * v) * 𝒢           ) *
        (𝒜                     G).comp v) * c1
  rw [hid, hcomp0, mul_zero]

private lemma L3_leg_unique (m : ℕ) (U : ℚ[X]) (hode : L3_leg m U = 0) (hU1 : U.eval 1 = 0) :
    U = 0 := by
  by_contra hU_ne
  set lin : ℚ[X] := 𝒢            - 1
  have hlin_irr : Irreducible lin := 𝓪                                       (by
    have : lin = 𝒢            - 𝒞            1 := by simp [lin]
    rw [this, 𝕩                        ])
  obtain ⟨r, H, hU_eq, hnd⟩ := poly_extract_factor hlin_irr U hU_ne
  have hH1_ne : H.eval 1 ≠ 0 := by
    intro h0
    have hdvd : 𝒢            - 𝒞            1 ∣ H := 𝔁.mpr                         h0
    exact hnd (by simpa [lin] using hdvd)
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have : r = 0 := by omega
    rw [this, pow_zero, one_mul] at hU_eq
    exact hH1_ne (hU_eq ▸ hU1)
  have hdlin : 𝒜                     lin = 1 := by simp [lin]
  have hX2m1 : 𝒢            ^ 2 - 1 = lin * (𝒢            + 1) := by simp [lin]; ring
  have hlin_eval : lin.eval 1 = 0 := by simp [lin]
  rcases r with _ | _ | _ | k
  · omega
  · -- r = 1: U = lin * H
    rw [pow_one] at hU_eq
    have hd1 : 𝒜                     U = H + lin * 𝒜                     H := by
      rw [hU_eq, 𝒪                        , hdlin, one_mul]
    have hev := congr_arg (𝓥               1) hode
    simp only [L3_leg, hX2m1] at hev
    rw [hd1, hU_eq] at hev
    simp only [𝓘                  , 𝓣                  ,
      𝒿                  , 𝓃                  , 𝓎                , 𝓌                  ,
      𝓒                    , 𝓬                   , hlin_eval] at hev
    norm_num at hev
    exact hH1_ne (by linarith)
  · -- r = 2: U = lin^2 * H
    rw [show (0 + 1 + 1 : ℕ) = 2 from rfl] at hU_eq
    have hd1 : 𝒜                     U =
        lin * (2 * H + lin * 𝒜                     H) := by
      rw [hU_eq, 𝒪                        , 𝒱                        , hdlin]
      simp only [𝓙             , map_ofNat]; ring
    have hd2 : 𝒜                     (𝒜                     U) =
        2 * H + lin * (4 * 𝒜                     H + lin * 𝒜                     (𝒜                     H)) := by
      rw [hd1, 𝒪                        , 𝒸                        , 𝒪                        ,
        𝒪                        , 𝓧                          , hdlin]
      simp only [zero_mul, zero_add, one_mul]; ring
    have hfac :
        lin * (lin * (𝒢            + 1) ^ 2 * 𝒜                     (𝒜                     (𝒜                     U)) +
          6 * 𝒢            * (𝒢            + 1) *
            (2 * H + lin * (4 * 𝒜                     H + lin * 𝒜                     (𝒜                     H))) +
          (6 * 𝒢            ^ 2 - 2 - 4 * 𝒞            ((m * (m + 1) : ℕ) : ℚ) * (lin * (𝒢            + 1))) *
            (2 * H + lin * 𝒜                     H) -
          4 * 𝒞            ((m * (m + 1) : ℕ) : ℚ) * 𝒢            * lin * H) = 0 := by
      have hid :
          lin * (lin * (𝒢            + 1) ^ 2 * 𝒜                     (𝒜                     (𝒜                     U)) +
            6 * 𝒢            * (𝒢            + 1) *
              (2 * H + lin * (4 * 𝒜                     H + lin * 𝒜                     (𝒜                     H))) +
            (6 * 𝒢            ^ 2 - 2 - 4 * 𝒞            ((m * (m + 1) : ℕ) : ℚ) * (lin * (𝒢            + 1))) *
              (2 * H + lin * 𝒜                     H) -
            4 * 𝒞            ((m * (m + 1) : ℕ) : ℚ) * 𝒢            * lin * H) =
          L3_leg m U := by
        simp only [L3_leg, hX2m1]
        rw [hd2, hd1]
        linear_combination 4 * 𝒞            ((m * (m + 1) : ℕ) : ℚ) * 𝒢            * hU_eq
      rw [hid, hode]
    have hrem := (mul_eq_zero.mp hfac).resolve_left hlin_irr.ne_zero
    have hev := congr_arg (𝓥               1) hrem
    simp only [𝓘                  , 𝓣                  , 𝒿                  , 𝓃                  ,
      𝓎                , 𝓌                  , 𝓒                    , 𝓬                   ,
      hlin_eval] at hev
    norm_num at hev
    exact hH1_ne (by linarith)
  · -- r = k + 3: cancel lin^(k + 2)!
    set n := k + 3
    have hd1 : 𝒜                     U =
        lin ^ (k + 2) * (𝒞            (n : ℚ) * H + lin * 𝒜                     H) := by
      rw [hU_eq, 𝒪                        , 𝒱                        , hdlin]
      simp only [show k + 1 + 1 + 1 - 1 = k + 2 by omega, n, map_natCast]
      push_cast; ring
    have hd2 : 𝒜                     (𝒜                     U) =
        lin ^ (k + 1) * (𝒞            ((n : ℚ) * ((n : ℚ) - 1)) * H +
          lin * (𝒞            (2 * (n : ℚ)) * 𝒜                     H +
            lin * 𝒜                     (𝒜                     H))) := by
      rw [hd1, 𝒪                        , 𝒱                        , 𝒸                        ,
        𝒽                          , 𝒪                        , hdlin]
      simp only [show k + 2 - 1 = k + 1 by omega, n, map_mul, map_sub, map_ofNat, map_natCast, map_one]
      push_cast; ring
    have hd3 : 𝒜                     (𝒜                     (𝒜                     U)) =
        lin ^ k * (𝒞            ((n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2)) * H +
          lin * (𝒞            (3 * (n : ℚ) * ((n : ℚ) - 1)) * 𝒜                     H +
            lin * (𝒞            (3 * (n : ℚ)) * 𝒜                     (𝒜                     H) +
              lin * 𝒜                     (𝒜                     (𝒜                     H))))) := by
      rw [hd2, 𝒪                        , 𝒱                        , 𝒸                        ,
        𝒽                          , 𝒪                        , 𝒸                        ,
        𝒽                          , 𝒪                        , hdlin]
      simp only [show k + 1 - 1 = k by omega, n, map_mul, map_sub, map_ofNat, map_natCast, map_one]
      push_cast; ring
    have hfac :
        lin ^ (k + 2) * (
          (𝒢            + 1) ^ 2 *
            (𝒞            ((n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2)) * H +
              lin * (𝒞            (3 * (n : ℚ) * ((n : ℚ) - 1)) * 𝒜                     H +
                lin * (𝒞            (3 * (n : ℚ)) * 𝒜                     (𝒜                     H) +
                  lin * 𝒜                     (𝒜                     (𝒜                     H))))) +
          6 * 𝒢            * (𝒢            + 1) *
            (𝒞            ((n : ℚ) * ((n : ℚ) - 1)) * H +
              lin * (𝒞            (2 * (n : ℚ)) * 𝒜                     H +
                lin * 𝒜                     (𝒜                     H))) +
          (6 * 𝒢            ^ 2 - 2 - 4 * 𝒞            ((m * (m + 1) : ℕ) : ℚ) * (lin * (𝒢            + 1))) *
            (𝒞            (n : ℚ) * H + lin * 𝒜                     H) -
          4 * 𝒞            ((m * (m + 1) : ℕ) : ℚ) * 𝒢            * lin * H) = 0 := by
      have hid :
          lin ^ (k + 2) * (
            (𝒢            + 1) ^ 2 *
              (𝒞            ((n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2)) * H +
                lin * (𝒞            (3 * (n : ℚ) * ((n : ℚ) - 1)) * 𝒜                     H +
                  lin * (𝒞            (3 * (n : ℚ)) * 𝒜                     (𝒜                     H) +
                    lin * 𝒜                     (𝒜                     (𝒜                     H))))) +
            6 * 𝒢            * (𝒢            + 1) *
              (𝒞            ((n : ℚ) * ((n : ℚ) - 1)) * H +
                lin * (𝒞            (2 * (n : ℚ)) * 𝒜                     H +
                  lin * 𝒜                     (𝒜                     H))) +
            (6 * 𝒢            ^ 2 - 2 - 4 * 𝒞            ((m * (m + 1) : ℕ) : ℚ) * (lin * (𝒢            + 1))) *
              (𝒞            (n : ℚ) * H + lin * 𝒜                     H) -
            4 * 𝒞            ((m * (m + 1) : ℕ) : ℚ) * 𝒢            * lin * H) =
          L3_leg m U := by
        simp only [L3_leg, hX2m1]
        rw [hd3, hd2, hd1]
        conv_rhs => rw [hU_eq]
        ring
      rw [hid, hode]
    have hrem := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ hlin_irr.ne_zero)
    have hev := congr_arg (𝓥               1) hrem
    simp only [𝓘                  , 𝓣                  , 𝒿                  , 𝓃                  ,
      𝓦                , 𝓎                , 𝓌                  , 𝓒                    ,
      𝓬                   , hlin_eval, zero_mul, add_zero, mul_zero, sub_zero] at hev
    have h4n3 : 4 * (n : ℚ) ^ 3 * H.eval 1 = 0 := by
      linear_combination hev
    have hn_pos : (4 : ℚ) * (n : ℚ) ^ 3 ≠ 0 := by positivity
    exact hH1_ne ((mul_eq_zero.mp h4n3).resolve_left hn_pos)

private lemma Qleg_sq_eq_Gleg_comp (m : ℕ) :
    (Qleg m) ^ 2 = (Gleg m).comp (𝒞            (1 / 4 : ℚ) * (𝒢            ^ 2 - 1)) := by
  apply sub_eq_zero.mp
  apply L3_leg_unique m
  · rw [L3_leg_sub, L3_leg_sq_Qleg, L3_leg_Gleg_comp, sub_self]
  · rw [𝓘                  , 𝓃                  , 𝔷                   ]
    have hQ1 : (Qleg m).eval 1 = 2 ^ m := by
      unfold Qleg
      rw [𝓮                         , 𝓆                    m]
      · simp [𝓱              ]; norm_num
      · intro k hk hkm
        have hk_lt : k < m := by simp only [𝒩               ] at hk; omega
        simp [zero_pow (by omega : m - k ≠ 0)]
      · intro hnot; simp at hnot
    have hG0 : (Gleg m).eval 0 = 4 ^ m := by
      rw [← 𝓴                                 , Gleg_coeff]
      simp
    simp only [𝒿                  , 𝓦                , 𝓘                  , 𝓃                  ,
      𝓎                , 𝓌                  ]
    norm_num [hQ1, hG0]
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num

private lemma comp_X_sq_injective {p q : ℚ[X]}
    (h : p.comp (𝒢            ^ 2) = q.comp (𝒢            ^ 2)) : p = q := by
  ext k
  have hc := congr_arg (fun r : ℚ[X] => r.coeff (2 * k)) h
  have hcomp : ∀ r : ℚ[X], (r.comp (𝒢            ^ 2)).coeff (2 * k) = r.coeff k := by
    intro r
    rw [𝕬              , Polynomial.eval₂_eq_sum_range, 𝓚                          ]
    by_cases hk : k < r.natDegree + 1
    · rw [𝓆                    k]
      · rw [← pow_mul, 𝒹                     , mul_comm 2 k, 𝓾                          , mul_one]
      · intro i _ hik
        rw [← pow_mul, 𝒹                     , 𝓂                     , if_neg (by omega), mul_zero]
      · intro hnot; exact absurd (𝒩.mpr                hk) hnot
    · rw [𝔓                                        (by omega)]
      apply 𝓔                 
      intro i hi
      have hi' : i < r.natDegree + 1 := 𝒩.mp                hi
      rw [← pow_mul, 𝒹                     , 𝓂                     , if_neg (by omega), mul_zero]
  rw [hcomp p, hcomp q] at hc
  exact hc

private def Lm (m : ℕ) (a b : ℚ) : ℚ :=
  ∑ j ∈ 𝒬            (m / 2 + 1),
    ((m.choose (2 * j) * (2 * j).choose j : ℕ) : ℚ) * b ^ j * a ^ (m - 2 * j)

private lemma Lm_21_112_sq (m : ℕ) :
    (Lm m 21 112) ^ 2 =
      (-7 : ℚ) ^ m * ∑ k ∈ 𝒬            (m + 1),
        (m.choose k : ℚ) * ((m + k).choose k : ℚ) * ((2 * k).choose k : ℚ) * (-16 : ℚ) ^ k := by
  let Psq : ℚ[X] :=
    (if Even m then 1 else 4 * 𝒢           ) *
      (∑ j ∈ 𝒬            (m / 2 + 1),
        𝒞            ((m.choose (2 * j) * (2 * j).choose j : ℕ) : ℚ) *
          (𝒢            - 1) ^ j * (4 * 𝒢           ) ^ (m / 2 - j)) ^ 2
  have hPsq_comp : Psq.comp (𝒢            ^ 2) = (Qleg m) ^ 2 := by
    rw [Qleg_eq_trinom]
    simp only [Psq, 𝓽                  , 𝔸                  , 𝕢                  ,
      𝕂                , 𝔙                  , 𝔚                  , 𝔒                    ,
      𝔣                , 𝓙             ]
    split_ifs with hev
    · rw [𝔚                  , one_mul]
      congr 1
      apply 𝒳                rfl
      intro j hj
      have hjm : 2 * j ≤ m := by
        have := 𝒷.mp               (𝒩.mp                hj); omega
      obtain ⟨s, rfl⟩ := hev
      have hsub : (s + s) - 2 * j = 2 * (s - j) := by omega
      have hdiv : (s + s) / 2 = s := by omega
      rw [hdiv, hsub, pow_mul]
      have h2x : (2 * 𝒢            : ℚ[X]) ^ 2 = 4 * 𝒢            ^ 2 := by ring
      rw [h2x]
    · have hodd : Odd m := 𝕊.mp                    hev
      obtain ⟨s, rfl⟩ := hodd
      have hdiv : (2 * s + 1) / 2 = s := by omega
      rw [hdiv]
      simp only [𝓽                  , 𝔒                    , 𝔣                , 𝓙             ]
      have hpull :
          ∑ j ∈ 𝒬            (s + 1),
            𝒞            (((2 * s + 1).choose (2 * j) * (2 * j).choose j : ℕ) : ℚ) *
              (𝒢            ^ 2 - 1) ^ j * (2 * 𝒢           ) ^ (2 * s + 1 - 2 * j) =
          (2 * 𝒢           ) * ∑ j ∈ 𝒬            (s + 1),
            𝒞            (((2 * s + 1).choose (2 * j) * (2 * j).choose j : ℕ) : ℚ) *
              (𝒢            ^ 2 - 1) ^ j * (4 * 𝒢            ^ 2) ^ (s - j) := by
        rw [𝓉             ]
        apply 𝒳                rfl
        intro j hj
        have hjs : j ≤ s := 𝒷.mp               (𝒩.mp                hj)
        have hsub : 2 * s + 1 - 2 * j = 2 * (s - j) + 1 := by omega
        rw [hsub, pow_succ (2 * 𝒢           ), pow_mul (2 * 𝒢           )]
        have h2x : (2 * 𝒢            : ℚ[X]) ^ 2 = 4 * 𝒢            ^ 2 := by ring
        rw [h2x]; ring
      rw [hpull, mul_pow]
      have h2x : (2 * 𝒢            : ℚ[X]) ^ 2 = 4 * 𝒢            ^ 2 := by ring
      rw [h2x]
  have hG_comp :
      ((Gleg m).comp (𝒞            (1 / 4 : ℚ) * (𝒢            - 1))).comp (𝒢            ^ 2) =
        (Gleg m).comp (𝒞            (1 / 4 : ℚ) * (𝒢            ^ 2 - 1)) := by
    rw [𝕫                    ]
    simp [𝓽                  , 𝔙                  ]
  have hpoly_eq : Psq = (Gleg m).comp (𝒞            (1 / 4 : ℚ) * (𝒢            - 1)) :=
    comp_X_sq_injective (by rw [hPsq_comp, hG_comp, Qleg_sq_eq_Gleg_comp])
  have hev := congr_arg (fun q : ℚ[X] => (-7 / 4 : ℚ) ^ m * q.eval (-63)) hpoly_eq
  have hlhs : (-7 / 4 : ℚ) ^ m * Psq.eval (-63) = (Lm m 21 112) ^ 2 := by
    simp only [Psq, 𝒿                  , 𝓃                  , 𝓮                         ,
      𝓦                , 𝓘                  , 𝓌                  , 𝓒                    ,
      𝓎                ]
    split_ifs with hmev
    · obtain ⟨s, rfl⟩ := hmev
      have hdiv : (s + s) / 2 = s := by omega
      rw [hdiv, 𝓌                  , one_mul, show s + s = 2 * s by omega, pow_mul', ← mul_pow]
      congr 1
      rw [𝓉             ]
      unfold Lm
      rw [show (2 * s) / 2 = s by omega]
      apply 𝒳                rfl
      intro j hj
      have hjs : j ≤ s := 𝒷.mp               (𝒩.mp                hj)
      have hsplit : (-7 / 4 : ℚ) ^ s = (-7 / 4 : ℚ) ^ j * (-7 / 4 : ℚ) ^ (s - j) := by
        rw [← pow_add, 𝕐                   hjs]
      have hsub : 2 * s - 2 * j = 2 * (s - j) := by omega
      rw [hsplit, hsub, pow_mul]
      calc
        (-7 / 4 : ℚ) ^ j * (-7 / 4 : ℚ) ^ (s - j) *
            (((2 * s).choose (2 * j) * (2 * j).choose j : ℕ) * (-63 - 1) ^ j * (4 * -63) ^ (s - j))
            = (((2 * s).choose (2 * j) * (2 * j).choose j : ℕ) : ℚ) *
              ((-7 / 4 : ℚ) * (-63 - 1)) ^ j * ((-7 / 4 : ℚ) * (4 * -63)) ^ (s - j) := by
                simp only [mul_pow]; ring
        _ = (((2 * s).choose (2 * j) * (2 * j).choose j : ℕ) : ℚ) * 112 ^ j * (21 ^ 2) ^ (s - j) := by
              norm_num
    · have hodd : Odd m := 𝕊.mp                    hmev
      obtain ⟨s, rfl⟩ := hodd
      have hdiv : (2 * s + 1) / 2 = s := by omega
      rw [hdiv, 𝒿                  , 𝓒                    , 𝓎                ]
      have hfac : (-7 / 4 : ℚ) ^ (2 * s + 1) * (4 * -63) = ((-7 / 4 : ℚ) ^ s * 21) ^ 2 := by
        rw [pow_succ, mul_pow, ← pow_mul, show s * 2 = 2 * s by omega]; ring
      rw [← mul_assoc, hfac, ← mul_pow]
      congr 1
      rw [𝓉             ]
      unfold Lm
      rw [hdiv]
      apply 𝒳                rfl
      intro j hj
      have hjs : j ≤ s := 𝒷.mp               (𝒩.mp                hj)
      have hsplit : (-7 / 4 : ℚ) ^ s = (-7 / 4 : ℚ) ^ j * (-7 / 4 : ℚ) ^ (s - j) := by
        rw [← pow_add, 𝕐                   hjs]
      have hsub : 2 * s + 1 - 2 * j = 2 * (s - j) + 1 := by omega
      rw [hsplit, hsub, pow_succ, pow_mul]
      calc
        (-7 / 4 : ℚ) ^ j * (-7 / 4 : ℚ) ^ (s - j) * 21 *
            (((2 * s + 1).choose (2 * j) * (2 * j).choose j : ℕ) * (-63 - 1) ^ j * (4 * -63) ^ (s - j))
            = (((2 * s + 1).choose (2 * j) * (2 * j).choose j : ℕ) : ℚ) *
              ((-7 / 4 : ℚ) * (-63 - 1)) ^ j * (((-7 / 4 : ℚ) * (4 * -63)) ^ (s - j) * 21) := by
                simp only [mul_pow]; ring
        _ = (((2 * s + 1).choose (2 * j) * (2 * j).choose j : ℕ) : ℚ) * 112 ^ j * ((21 ^ 2) ^ (s - j) * 21) := by
              norm_num
  have hrhs :
      (-7 / 4 : ℚ) ^ m * ((Gleg m).comp (𝒞            (1 / 4 : ℚ) * (𝒢            - 1))).eval (-63) =
        (-7 : ℚ) ^ m * ∑ k ∈ 𝒬            (m + 1),
          (m.choose k : ℚ) * ((m + k).choose k : ℚ) * ((2 * k).choose k : ℚ) * (-16 : ℚ) ^ k := by
    rw [𝔷                   ]
    have hv : (𝒞            (1 / 4 : ℚ) * (𝒢            - 1)).eval (-63) = -16 := by
      simp; norm_num
    rw [hv]
    unfold Gleg
    rw [𝓮                         , 𝓉             , 𝓉             ]
    apply 𝒳                rfl
    intro k _
    simp only [𝒿                  , 𝓦                , 𝓃                  , 𝓎                ]
    have h4 : (-7 / 4 : ℚ) ^ m * (4 : ℚ) ^ m = (-7 : ℚ) ^ m := by
      rw [← mul_pow]; norm_num
    calc
      (-7 / 4 : ℚ) ^ m * ((4 : ℚ) ^ m * (m.choose k : ℚ) * ((m + k).choose k : ℚ) *
          ((2 * k).choose k : ℚ) * (-16 : ℚ) ^ k)
          = ((-7 / 4 : ℚ) ^ m * (4 : ℚ) ^ m) *
            ((m.choose k : ℚ) * ((m + k).choose k : ℚ) * ((2 * k).choose k : ℚ) * (-16 : ℚ) ^ k) := by ring
      _ = (-7 : ℚ) ^ m * ((m.choose k : ℚ) * ((m + k).choose k : ℚ) * ((2 * k).choose k : ℚ) * (-16 : ℚ) ^ k) := by
            rw [h4]
  rw [hlhs, hrhs] at hev
  exact hev

private lemma zmod7_sq_facts :
    ((1 : ℤ) : ZMod 7) ≠ 0 ∧ ((2 : ℤ) : ZMod 7) ≠ 0 ∧ ((4 : ℤ) : ZMod 7) ≠ 0 ∧
    IsSquare ((1 : ℤ) : ZMod 7) ∧ IsSquare ((2 : ℤ) : ZMod 7) ∧ IsSquare ((4 : ℤ) : ZMod 7) ∧
    ¬ IsSquare ((3 : ℤ) : ZMod 7) ∧ ¬ IsSquare ((5 : ℤ) : ZMod 7) ∧ ¬ IsSquare ((6 : ℤ) : ZMod 7) := by
  refine ⟨by decide, by decide, by decide, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ?_, ?_, ?_⟩
  · rintro ⟨r, hr⟩; fin_cases r <;> exact absurd hr (by decide)
  · rintro ⟨r, hr⟩; fin_cases r <;> exact absurd hr (by decide)
  · rintro ⟨r, hr⟩; fin_cases r <;> exact absurd hr (by decide)

private lemma neg_seven_pow_half_eq_one {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p)
    (hmod7 : p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) :
    (-7 : ZMod p) ^ ((p - 1) / 2) = 1 := by
  have hp : p.Prime := Fact.out
  have hp_odd : p ≠ 2 := by omega
  have h7_ne : p ≠ 7 := by omega
  have hdiv : p / 2 = (p - 1) / 2 := by
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_odd
    omega
  rw [← hdiv, ← 𝕛              (n := 7), ← 𝔰           , ← legendreSym.eq_pow]
  have hmul : legendreSym p (-7 : ℤ) = legendreSym p (-1 : ℤ) * legendreSym p (7 : ℤ) := by
    rw [show (-7 : ℤ) = (-1 : ℤ) * (7 : ℤ) by ring, legendreSym.mul]
  have : Fact (𝔍         7) := ⟨by decide⟩
  have hqr := legendreSym.quadratic_reciprocity (p := p) (q := 7) hp_odd (by omega) h7_ne
  have hneg1 : legendreSym p (-1 : ℤ) = (-1 : ℤ) ^ (p / 2) := by
    rw [legendreSym.at_neg_one hp_odd, ZMod.χ₄_nat_eq_if_mod_four]
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_odd
    split_ifs with h1 h2
    · omega
    · have : Even (p / 2) := ⟨p / 4, by omega⟩
      exact (this.neg_one_pow).symm
    · have : Odd (p / 2) := ⟨p / 4, by omega⟩
      exact (this.neg_one_pow).symm
  have h7p : legendreSym 7 (p : ℤ) = 1 := by
    rw [legendreSym.mod 7 (p : ℤ)]
    have hmod : (p : ℤ) % ((7 : ℕ) : ℤ) = 1 ∨ (p : ℤ) % ((7 : ℕ) : ℤ) = 2 ∨
        (p : ℤ) % ((7 : ℕ) : ℤ) = 4 := by omega
    have hf := zmod7_sq_facts
    rcases hmod with h | h | h
    · rw [h, legendreSym.eq_one_iff 7 hf.1]; exact hf.2.2.2.1
    · rw [h, legendreSym.eq_one_iff 7 hf.2.1]; exact hf.2.2.2.2.1
    · rw [h, legendreSym.eq_one_iff 7 hf.2.2.1]; exact hf.2.2.2.2.2.1
  have h7_eq : legendreSym p (7 : ℤ) = (-1 : ℤ) ^ (p / 2) := by
    have h3 : 7 / 2 = 3 := by decide
    have hpow : (-1 : ℤ) ^ (p / 2 * (7 / 2)) = (-1 : ℤ) ^ (p / 2) := by
      rw [h3, mul_comm, pow_mul]
      norm_num
    rw [h7p, one_mul, hpow] at hqr
    exact hqr
  have htot : legendreSym p (-7 : ℤ) = 1 := by
    rw [hmul, hneg1, h7_eq, ← mul_pow]
    norm_num
  rw [htot]
  simp

private lemma choose_half_mod_p {p k : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    (hk : k ≤ (p - 1) / 2) :
    (((p - 1) / 2).choose k : ZMod p) * (((p - 1) / 2 + k).choose k : ZMod p) * (-16 : ZMod p) ^ k =
      ((2 * k).choose k : ZMod p) ^ 2 := by
  have hp : p.Prime := Fact.out
  set m := (p - 1) / 2
  have h2m : (2 * (m : ZMod p) : ZMod p) = -1 := by
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_odd
    have hp_eq : 2 * m + 1 = p := by omega
    have h0 : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [hp_eq]; exact 𝕕                 p
    push_cast at h0
    linear_combination h0
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (by omega)
    have hk1_ne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd := (𝒰                        (k + 1) p).mp h0
      have := 𝓋             (by omega) hdvd; omega
    apply mul_left_cancel₀ (pow_ne_zero 2 hk1_ne)
    have h1 : (m.choose (k + 1) : ZMod p) * ((k + 1 : ℕ) : ZMod p) =
        (m.choose k : ZMod p) * ((m - k : ℕ) : ZMod p) := by
      have hc := congr_arg (fun t : ℕ => (t : ZMod p)) (𝓷                        m k)
      simpa only [𝓓           ] using hc
    have h2 : ((m + (k + 1)).choose (k + 1) : ZMod p) * ((k + 1 : ℕ) : ZMod p) =
        ((m + k).choose k : ZMod p) * ((m + k + 1 : ℕ) : ZMod p) := by
      have hc := congr_arg (fun t : ℕ => (t : ZMod p)) (choose_succ_succ_mul (m + k) k)
      rw [show m + (k + 1) = m + k + 1 by omega]
      simpa only [𝓓           ] using hc
    have h3 : ((2 * (k + 1)).choose (k + 1) : ZMod p) * ((k + 1 : ℕ) : ZMod p) =
        ((2 * k).choose k : ZMod p) * 2 * ((2 * k + 1 : ℕ) : ZMod p) := by
      have hnat : (2 * (k + 1)).choose (k + 1) * (k + 1) = (2 * k).choose k * 2 * (2 * k + 1) := by
        have e1 := 𝒥                                      (by omega : k + 1 ≤ 2 * (k + 1))
        have e2 := 𝒥                                      (by omega : k ≤ 2 * k)
        have s1 : 2 * (k + 1) - (k + 1) = k + 1 := by omega
        have s2 : 2 * k - k = k := by omega
        rw [s1] at e1; rw [s2] at e2
        apply 𝒾                          (by positivity : 0 < k.factorial ^ 2 * (k + 1))
        have hkf : (k + 1).factorial = (k + 1) * k.factorial := 𝒯                  k
        have h2kf : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
          have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
          rw [this, 𝒯                 , 𝒯                 ]; ring
        calc
          (2 * (k + 1)).choose (k + 1) * (k + 1) * (k.factorial ^ 2 * (k + 1))
              = (2 * (k + 1)).choose (k + 1) * ((k + 1) * k.factorial) * ((k + 1) * k.factorial) := by ring
          _ = (2 * (k + 1)).choose (k + 1) * (k + 1).factorial * (k + 1).factorial := by rw [← hkf]
          _ = (2 * (k + 1)).factorial := e1
          _ = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := h2kf
          _ = (2 * k + 2) * (2 * k + 1) * ((2 * k).choose k * k.factorial * k.factorial) := by rw [← e2]
          _ = (2 * k).choose k * 2 * (2 * k + 1) * (k.factorial ^ 2 * (k + 1)) := by ring
      have hc := congr_arg (fun t : ℕ => (t : ZMod p)) hnat
      simpa only [𝓓           , 𝓙             ] using hc
    have hsub : ((m - k : ℕ) : ZMod p) = (m : ZMod p) - (k : ZMod p) := 𝔈            (by omega)
    rw [hsub] at h1
    have hkey : ((m : ZMod p) - (k : ZMod p)) * ((m + k + 1 : ℕ) : ZMod p) * (-16 : ZMod p) =
        4 * ((2 * k + 1 : ℕ) : ZMod p) ^ 2 := by
      push_cast
      have h1' : (2 * (m : ZMod p) - 2 * (k : ZMod p)) * (2 * (m : ZMod p) + 2 * (k : ZMod p) + 2) =
          -(2 * (k : ZMod p) + 1) ^ 2 := by
        rw [h2m]; ring
      linear_combination (-4 : ZMod p) * h1'
    calc
      ((k + 1 : ℕ) : ZMod p) ^ 2 *
          ((m.choose (k + 1) : ZMod p) * ((m + (k + 1)).choose (k + 1) : ZMod p) * (-16 : ZMod p) ^ (k + 1))
          = ((m.choose (k + 1) : ZMod p) * ((k + 1 : ℕ) : ZMod p)) *
            (((m + (k + 1)).choose (k + 1) : ZMod p) * ((k + 1 : ℕ) : ZMod p)) *
            ((-16 : ZMod p) ^ k * (-16 : ZMod p)) := by rw [pow_succ]; ring
      _ = ((m.choose k : ZMod p) * ((m : ZMod p) - (k : ZMod p))) *
            (((m + k).choose k : ZMod p) * ((m + k + 1 : ℕ) : ZMod p)) *
            ((-16 : ZMod p) ^ k * (-16 : ZMod p)) := by rw [h1, h2]
      _ = ((m.choose k : ZMod p) * ((m + k).choose k : ZMod p) * (-16 : ZMod p) ^ k) *
            (((m : ZMod p) - (k : ZMod p)) * ((m + k + 1 : ℕ) : ZMod p) * (-16 : ZMod p)) := by ring
      _ = ((2 * k).choose k : ZMod p) ^ 2 * (4 * ((2 * k + 1 : ℕ) : ZMod p) ^ 2) := by
            rw [ih', hkey]
      _ = (((2 * k).choose k : ZMod p) * 2 * ((2 * k + 1 : ℕ) : ZMod p)) ^ 2 := by ring
      _ = (((2 * (k + 1)).choose (k + 1) : ZMod p) * ((k + 1 : ℕ) : ZMod p)) ^ 2 := by rw [← h3]
      _ = ((k + 1 : ℕ) : ZMod p) ^ 2 * ((2 * (k + 1)).choose (k + 1) : ZMod p) ^ 2 := by ring

private noncomputable def Sp (p : ℕ) [NeZero p] : ZMod p :=
  ∑ x : ZMod p, (x * (x ^ 2 + 21 * x + 112)) ^ ((p - 1) / 2)

private lemma sum_pow_eq_zero_or_neg_one {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (e : ℕ) (he : 0 < e) :
    ∑ x : K, x ^ e = if 𝒵            K - 1 ∣ e then -1 else 0 := by
  have h0 : (0 : K) ^ e = 0 := zero_pow (by omega)
  have h1 : ∑ x : K, x ^ e = ∑ x ∈ 𝓖           \ {(0 : K)}, x ^ e := by
    rw [← 𝕼                ({0} : Finset K).subset_univ, 𝔡                   , h0, add_zero]
  let φ : Kˣ ↪ K := ⟨fun x => x, Units.val_injective⟩
  have hmap : 𝓖.map           φ = 𝓖           \ {(0 : K)} := by
    ext x
    simp only [𝖈             , 𝔳              , true_and, 𝖇               , 𝔢                   , φ]
    change IsUnit x ↔ x ≠ 0
    exact isUnit_iff_ne_zero
  rw [h1, ← hmap, 𝖁             ]
  simpa [φ] using FiniteField.sum_pow_units K e

private lemma Sp_eq_neg_Lm {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p) :
    Sp p = -(∑ j ∈ 𝒬            ((p - 1) / 2 / 2 + 1),
      ((((p - 1) / 2).choose (2 * j) * (2 * j).choose j : ℕ) : ZMod p) *
        (112 : ZMod p) ^ j * (21 : ZMod p) ^ ((p - 1) / 2 - 2 * j)) := by
  have hp : p.Prime := Fact.out
  unfold Sp
  set m := (p - 1) / 2
  have h2m : 2 * m = p - 1 := by
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    omega
  have hexp : ∀ x : ZMod p,
      (x * (x ^ 2 + 21 * x + 112)) ^ m =
        ∑ s ∈ 𝒬            (m + 1), ∑ j ∈ 𝒬            (s + 1),
          ((m.choose s * s.choose j : ℕ) : ZMod p) * (112 : ZMod p) ^ j *
            (21 : ZMod p) ^ (m - s) * x ^ (m + (m - s) + 2 * (s - j)) := by
    intro x
    rw [mul_pow, show x ^ 2 + 21 * x + 112 = (x ^ 2 + 112) + 21 * x by ring,
      add_pow, 𝓉             ]
    apply 𝒳                rfl
    intro s _
    rw [show x ^ 2 + 112 = 112 + x ^ 2 by ring, add_pow, 𝔜             , 𝔜             ,
      𝓉             ]
    apply 𝒳                rfl
    intro j _
    rw [mul_pow, ← pow_mul, pow_add, pow_add]
    push_cast; ring
  simp_rw [hexp]
  rw [𝔲              ]
  have hswap :
      ∑ s ∈ 𝒬            (m + 1), ∑ x : ZMod p, ∑ j ∈ 𝒬            (s + 1),
          ((m.choose s * s.choose j : ℕ) : ZMod p) * (112 : ZMod p) ^ j *
            (21 : ZMod p) ^ (m - s) * x ^ (m + (m - s) + 2 * (s - j)) =
      ∑ s ∈ 𝒬            (m + 1), ∑ j ∈ 𝒬            (s + 1),
          ((m.choose s * s.choose j : ℕ) : ZMod p) * (112 : ZMod p) ^ j *
            (21 : ZMod p) ^ (m - s) * ∑ x : ZMod p, x ^ (m + (m - s) + 2 * (s - j)) := by
    apply 𝒳                rfl
    intro s _
    rw [𝔲              ]
    apply 𝒳                rfl
    intro j _
    rw [𝓉             ]
  rw [hswap]
  have hinner : ∀ s ∈ 𝒬            (m + 1),
      ∑ j ∈ 𝒬            (s + 1),
          ((m.choose s * s.choose j : ℕ) : ZMod p) * (112 : ZMod p) ^ j *
            (21 : ZMod p) ^ (m - s) * ∑ x : ZMod p, x ^ (m + (m - s) + 2 * (s - j)) =
      if Even s then
        -(((m.choose s * s.choose (s / 2) : ℕ) : ZMod p) * (112 : ZMod p) ^ (s / 2) *
          (21 : ZMod p) ^ (m - s))
      else 0 := by
    intro s hs
    have hsm : s ≤ m := 𝒷.mp               (𝒩.mp                hs)
    have hterm : ∀ j ∈ 𝒬            (s + 1),
        ((m.choose s * s.choose j : ℕ) : ZMod p) * (112 : ZMod p) ^ j *
            (21 : ZMod p) ^ (m - s) * ∑ x : ZMod p, x ^ (m + (m - s) + 2 * (s - j)) =
        if s = 2 * j then
          -(((m.choose s * s.choose j : ℕ) : ZMod p) * (112 : ZMod p) ^ j *
            (21 : ZMod p) ^ (m - s))
        else 0 := by
      intro j hj
      have hjs : j ≤ s := 𝒷.mp               (𝒩.mp                hj)
      rw [sum_pow_eq_zero_or_neg_one _ (by omega), 𝕁        ]
      have hdvd_iff : (p - 1 ∣ m + (m - s) + 2 * (s - j)) ↔ s = 2 * j := by
        constructor
        · intro hdvd
          obtain ⟨q, hq⟩ := hdvd
          have hpos : 0 < m + (m - s) + 2 * (s - j) := by omega
          have hlt2 : m + (m - s) + 2 * (s - j) < 2 * (p - 1) := by omega
          have hq1 : q = 1 := by nlinarith
          rw [hq1, mul_one] at hq
          omega
        · intro hEq
          have : m + (m - s) + 2 * (s - j) = p - 1 := by omega
          rw [this]
      rw [if_congr hdvd_iff rfl rfl]
      split_ifs <;> ring
    rw [𝒳                rfl hterm]
    split_ifs with hev
    · obtain ⟨j, rfl⟩ := hev
      rw [𝓆                    j]
      · rw [if_pos (by omega), show (j + j) / 2 = j by omega]
      · intro i _ hij; rw [if_neg (by omega)]
      · intro hnot; simp only [𝒩               ] at hnot; omega
    · apply 𝓔                 
      intro j _
      rw [if_neg]
      intro hEq
      exact hev ⟨j, by omega⟩
  rw [𝒳                rfl hinner, ← 𝕏                , ← 𝕿                     ]
  symm
  apply 𝔀               (fun j => 2 * j)
  · intro j hj
    simp only [𝒩               , 𝓲                ] at hj ⊢
    exact ⟨by omega, even_two_mul j⟩
  · intro j1 _ j2 _ heq; dsimp only at heq; omega
  · intro s hs
    simp only [𝓗             , 𝓲                , 𝒩               ] at hs
    obtain ⟨j, rfl⟩ := hs.2
    exact ⟨j, by simp only [𝓗             , 𝒩               ]; omega, by dsimp only; omega⟩
  · intro j _
    simp [𝓛                       j (by omega : 0 < 2)]

private lemma Qp_eval_neg_one_eq_Sp_sq {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p)
    (hmod7 : p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) :
    (Qp p).eval (-1) = (Sp p) ^ 2 := by
  set m := (p - 1) / 2
  have hQ := Qp_eval_neg_one (p := p) (by omega)
  have hSp := Sp_eq_neg_Lm hp11
  rw [hQ, hSp, neg_sq]
  -- Cast the exact integer identity from Lm_21_112_sq to ZMod p!
  have hZ :
      (∑ j ∈ 𝒬            (m / 2 + 1),
        ((m.choose (2 * j) * (2 * j).choose j : ℕ) : ℤ) * 112 ^ j * 21 ^ (m - 2 * j)) ^ 2 =
      (-7 : ℤ) ^ m * ∑ k ∈ 𝒬            (m + 1),
        (m.choose k : ℤ) * ((m + k).choose k : ℤ) * ((2 * k).choose k : ℤ) * (-16 : ℤ) ^ k := by
    have hQeq := Lm_21_112_sq m
    unfold Lm at hQeq
    exact_mod_cast hQeq
  have hmod := congr_arg (fun z : ℤ => (z : ZMod p)) hZ
  simp only [𝕠           , 𝔉           , 𝔊           , 𝔰           , 𝕛             ,
    𝓿               ] at hmod
  rw [hmod, neg_seven_pow_half_eq_one hp11 hmod7, one_mul]
  apply 𝒳                rfl
  intro k hk
  have hkm : k ≤ m := 𝒷.mp               (𝒩.mp                hk)
  have hc := choose_half_mod_p (p := p) (k := k) (by omega) hkm
  calc
    ((2 * k).choose k : ZMod p) ^ 3
        = ((2 * k).choose k : ZMod p) ^ 2 * ((2 * k).choose k : ZMod p) := by ring
    _ = ((m.choose k : ZMod p) * ((m + k).choose k : ZMod p) * (-16 : ZMod p) ^ k) *
          ((2 * k).choose k : ZMod p) := by rw [hc]
    _ = (m.choose k : ZMod p) * ((m + k).choose k : ZMod p) * ((2 * k).choose k : ZMod p) *
          (-16 : ZMod p) ^ k := by ring

end Parts1to5

section Part6

/-!
## Section 6: Nonvanishing of Sp p via elliptic curve E : y^2 = x^3 + 21 x^2 + 112 x
-/

private def Wshort {F : Type*} [CommRing F] (a b : F) : WeierstrassCurve.Affine F :=
  { a₁ := 0, a₂ := a, a₃ := 0, a₄ := b, a₆ := 0 }

private lemma Wshort_equation_iff {F : Type*} [CommRing F] (a b x y : F) :
    (Wshort a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x ^ 2 + b * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [Wshort]

private lemma Wshort_negY {F : Type*} [CommRing F] (a b x y : F) :
    (Wshort a b).negY x y = -y := by
  simp [Wshort]

private lemma Wshort_Δ {F : Type*} [CommRing F] (a b : F) :
    (Wshort a b).Δ = 16 * b ^ 2 * (a ^ 2 - 4 * b) := by
  simp only [Wshort, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private lemma Wshort_Δ_ne_zero {F : Type*} [Field F] {a b : F}
    (h2 : (2 : F) ≠ 0) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    (Wshort a b).Δ ≠ 0 := by
  rw [Wshort_Δ]
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = (2 : F) ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h2
  exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 2 hb)) hd

private lemma Wshort_isElliptic {F : Type*} [Field F] {a b : F}
    (h2 : (2 : F) ≠ 0) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    (Wshort a b).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (Wshort_Δ_ne_zero h2 hb hd)⟩

private lemma Wshort_addX_secant {F : Type*} [Field F] [DecidableEq F] {a b x₁ x₂ y₁ y₂ : F}
    (hx : x₁ ≠ x₂) :
    (Wshort a b).addX x₁ x₂ ((Wshort a b).slope x₁ x₂ y₁ y₂) =
      ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - a - x₁ - x₂ := by
  rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
  simp [Wshort]

private lemma Wshort_addY_secant {F : Type*} [Field F] [DecidableEq F] {a b x₁ x₂ y₁ y₂ : F}
    (hx : x₁ ≠ x₂) :
    (Wshort a b).addY x₁ x₂ y₁ ((Wshort a b).slope x₁ x₂ y₁ y₂) =
      -(((y₁ - y₂) / (x₁ - x₂)) *
        ((((y₁ - y₂) / (x₁ - x₂)) ^ 2 - a - x₁ - x₂) - x₁) + y₁) := by
  rw [WeierstrassCurve.Affine.addY, Wshort_negY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.slope_of_X_ne hx]
  simp [Wshort]

private lemma Wshort_addX_tangent {F : Type*} [Field F] [DecidableEq F] {a b x₁ y₁ : F}
    (h2 : (2 : F) ≠ 0) (hy : y₁ ≠ 0) :
    (Wshort a b).addX x₁ x₁ ((Wshort a b).slope x₁ x₁ y₁ y₁) =
      ((3 * x₁ ^ 2 + 2 * a * x₁ + b) / (2 * y₁)) ^ 2 - a - x₁ - x₁ := by
  have hyneg : y₁ ≠ (Wshort a b).negY x₁ y₁ := by
    rw [Wshort_negY]
    intro h
    exact mul_ne_zero h2 hy (by linear_combination h)
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyneg]
  simp only [Wshort, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, zero_mul, sub_zero,
    add_zero]
  have h2y : y₁ - -y₁ = 2 * y₁ := by ring
  rw [h2y]

private lemma Wshort_addY_tangent {F : Type*} [Field F] [DecidableEq F] {a b x₁ y₁ : F}
    (h2 : (2 : F) ≠ 0) (hy : y₁ ≠ 0) :
    (Wshort a b).addY x₁ x₁ y₁ ((Wshort a b).slope x₁ x₁ y₁ y₁) =
      -(((3 * x₁ ^ 2 + 2 * a * x₁ + b) / (2 * y₁)) *
        ((((3 * x₁ ^ 2 + 2 * a * x₁ + b) / (2 * y₁)) ^ 2 - a - x₁ - x₁) - x₁) + y₁) := by
  have hyneg : y₁ ≠ (Wshort a b).negY x₁ y₁ := by
    rw [Wshort_negY]
    intro h
    exact mul_ne_zero h2 hy (by linear_combination h)
  rw [WeierstrassCurve.Affine.addY, Wshort_negY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.slope_of_Y_ne rfl hyneg]
  simp only [Wshort, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, zero_mul, sub_zero,
    add_zero]
  have h2y : y₁ - -y₁ = 2 * y₁ := by ring
  rw [h2y]

private lemma Wshort_double_x {F : Type*} [Field F] [DecidableEq F] {a b x₁ y₁ : F}
    (h2 : (2 : F) ≠ 0) (hy : y₁ ≠ 0) (heq : y₁ ^ 2 = x₁ ^ 3 + a * x₁ ^ 2 + b * x₁) :
    (Wshort a b).addX x₁ x₁ ((Wshort a b).slope x₁ x₁ y₁ y₁) =
      (x₁ ^ 2 - b) ^ 2 / (4 * y₁ ^ 2) := by
  rw [Wshort_addX_tangent h2 hy]
  have h4y : (4 : F) * y₁ ^ 2 = (2 * y₁) ^ 2 := by ring
  rw [h4y]
  field_simp [h2, hy]
  linear_combination -(4 * a + 8 * x₁) * heq

private lemma Wshort_double_y {F : Type*} [Field F] [DecidableEq F] {a b x₁ y₁ : F}
    (h2 : (2 : F) ≠ 0) (hy : y₁ ≠ 0) (heq : y₁ ^ 2 = x₁ ^ 3 + a * x₁ ^ 2 + b * x₁) :
    (Wshort a b).addY x₁ x₁ y₁ ((Wshort a b).slope x₁ x₁ y₁ y₁) =
      (x₁ ^ 2 - b) * (x₁ ^ 4 + 2 * a * x₁ ^ 3 + 6 * b * x₁ ^ 2 + 2 * a * b * x₁ + b ^ 2) /
        (8 * y₁ ^ 3) := by
  rw [Wshort_addY_tangent h2 hy]
  have h8y : (8 : F) * y₁ ^ 3 = (2 * y₁) ^ 3 := by ring
  rw [h8y]
  field_simp [h2, hy]
  linear_combination
    (4 * (2 * a ^ 2 * x₁ + a * b + 7 * a * x₁ ^ 2 + b * x₁ + 7 * x₁ ^ 3 - 2 * y₁ ^ 2)) * heq

private lemma Wshort_add_y_linear {F : Type*} [Field F] [DecidableEq F] {a b x₁ x₂ y₁ y₂ : F}
    (hx : x₁ ≠ x₂)
    (h1 : y₁ ^ 2 = x₁ ^ 3 + a * x₁ ^ 2 + b * x₁)
    (h2 : y₂ ^ 2 = x₂ ^ 3 + a * x₂ ^ 2 + b * x₂) :
    (Wshort a b).addY x₁ x₂ y₁ ((Wshort a b).slope x₁ x₂ y₁ y₂) =
      (y₁ * (-2 * a * x₁ * x₂ - 2 * a * x₂ ^ 2 - b * x₁ - 3 * b * x₂ -
          3 * x₁ * x₂ ^ 2 - x₂ ^ 3) +
        y₂ * (2 * a * x₁ ^ 2 + 2 * a * x₁ * x₂ + 3 * b * x₁ + b * x₂ +
          x₁ ^ 3 + 3 * x₁ ^ 2 * x₂)) / (x₁ - x₂) ^ 3 := by
  rw [Wshort_addY_secant hx]
  have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  field_simp [hsub]
  linear_combination (-y₁ + 3 * y₂) * h1 + (-3 * y₁ + y₂) * h2

/-! ### Generic affine isomorphism between short Weierstrass curves -/

private lemma Wshort_iso_eq_fwd {F : Type*} [Field F] {A B a b u β U V : F} (hu : u ≠ 0)
    (h2 : A + 3 * β = u ^ 2 * a) (h4 : 3 * β ^ 2 + 2 * A * β + B = u ^ 4 * b)
    (h6 : β ^ 3 + A * β ^ 2 + B * β = 0) (h : (Wshort A B).Equation U V) :
    (Wshort a b).Equation ((U - β) / u ^ 2) (V / u ^ 3) := by
  rw [Wshort_equation_iff] at h ⊢
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
  field_simp [hu2, hu3]
  linear_combination h + (U - β) ^ 2 * h2 + (U - β) * h4 + h6

private lemma Wshort_iso_eq_bwd {F : Type*} [Field F] {A B a b u β X Y : F}
    (h2 : A + 3 * β = u ^ 2 * a) (h4 : 3 * β ^ 2 + 2 * A * β + B = u ^ 4 * b)
    (h6 : β ^ 3 + A * β ^ 2 + B * β = 0) (h : (Wshort a b).Equation X Y) :
    (Wshort A B).Equation (u ^ 2 * X + β) (u ^ 3 * Y) := by
  rw [Wshort_equation_iff] at h ⊢
  linear_combination u ^ 6 * h - u ^ 4 * X ^ 2 * h2 - u ^ 2 * X * h4 - h6

private noncomputable def Wshort_iso_fwd {F : Type*} [Field F]
    {A B a b u β : F} (hu : u ≠ 0)
    (hW2 : (Wshort a b).IsElliptic)
    (h2 : A + 3 * β = u ^ 2 * a) (h4 : 3 * β ^ 2 + 2 * A * β + B = u ^ 4 * b)
    (h6 : β ^ 3 + A * β ^ 2 + B * β = 0) :
    (Wshort A B).Point → (Wshort a b).Point
  | 0 => 0
  | .some U V h =>
    haveI := hW2
    WeierstrassCurve.Affine.Point.mk (Wshort_iso_eq_fwd hu h2 h4 h6 h.1)

private noncomputable def Wshort_iso_bwd {F : Type*} [Field F]
    {A B a b u β : F}
    (hW1 : (Wshort A B).IsElliptic)
    (h2 : A + 3 * β = u ^ 2 * a) (h4 : 3 * β ^ 2 + 2 * A * β + B = u ^ 4 * b)
    (h6 : β ^ 3 + A * β ^ 2 + B * β = 0) :
    (Wshort a b).Point → (Wshort A B).Point
  | 0 => 0
  | .some X Y h =>
    haveI := hW1
    WeierstrassCurve.Affine.Point.mk (Wshort_iso_eq_bwd h2 h4 h6 h.1)

private noncomputable def Wshort_iso {F : Type*} [Field F] [DecidableEq F]
    {A B a b u β : F} (hu : u ≠ 0)
    (hW1 : (Wshort A B).IsElliptic) (hW2 : (Wshort a b).IsElliptic)
    (h2 : A + 3 * β = u ^ 2 * a)
    (h4 : 3 * β ^ 2 + 2 * A * β + B = u ^ 4 * b)
    (h6 : β ^ 3 + A * β ^ 2 + B * β = 0) :
    (Wshort A B).Point ≃+ (Wshort a b).Point where
  toFun := Wshort_iso_fwd hu hW2 h2 h4 h6
  invFun := Wshort_iso_bwd hW1 h2 h4 h6
  left_inv := by
    haveI := hW1; haveI := hW2
    have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
    have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
    rintro (_ | ⟨U, V, h⟩)
    · rfl
    · simp only [Wshort_iso_fwd, Wshort_iso_bwd, WeierstrassCurve.Affine.Point.mk,
        WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨by field_simp [hu2]; ring, by field_simp [hu3]⟩
  right_inv := by
    haveI := hW1; haveI := hW2
    have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
    have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
    rintro (_ | ⟨X, Y, h⟩)
    · rfl
    · simp only [Wshort_iso_fwd, Wshort_iso_bwd, WeierstrassCurve.Affine.Point.mk,
        WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨by field_simp [hu2]; ring, by field_simp [hu3]⟩
  map_add' := by
    haveI := hW1; haveI := hW2
    have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
    have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
    rintro (_ | ⟨U₁, V₁, h₁⟩) (_ | ⟨U₂, V₂, h₂⟩)
    · rfl
    · rfl
    · rw [← WeierstrassCurve.Affine.Point.zero_def, add_zero]
      change Wshort_iso_fwd hu hW2 h2 h4 h6 (WeierstrassCurve.Affine.Point.some U₁ V₁ h₁) =
        Wshort_iso_fwd hu hW2 h2 h4 h6 (WeierstrassCurve.Affine.Point.some U₁ V₁ h₁) + 0
      rw [add_zero]
    · by_cases hxy : U₁ = U₂ ∧ V₁ = (Wshort A B).negY U₂ V₂
      · rcases hxy with ⟨rfl, hV⟩
        rw [Wshort_negY] at hV
        rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [Wshort_negY]; exact hV)]
        simp only [Wshort_iso_fwd, WeierstrassCurve.Affine.Point.mk]
        symm
        apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
        rw [Wshort_negY, hV, neg_div]
      · rw [WeierstrassCurve.Affine.Point.add_some hxy]
        have hxy' : ¬ ((U₁ - β) / u ^ 2 = (U₂ - β) / u ^ 2 ∧
            V₁ / u ^ 3 = (Wshort a b).negY ((U₂ - β) / u ^ 2) (V₂ / u ^ 3)) := by
          intro ⟨hU', hV'⟩
          apply hxy
          rw [Wshort_negY] at hV' ⊢
          refine ⟨?_, ?_⟩
          · have := congr_arg (· * u ^ 2) hU'
            field_simp [hu2] at this
            linear_combination this
          · have := congr_arg (· * u ^ 3) hV'
            field_simp [hu3] at this
            linear_combination this
        simp only [Wshort_iso_fwd, WeierstrassCurve.Affine.Point.mk]
        rw [WeierstrassCurve.Affine.Point.add_some hxy',
          WeierstrassCurve.Affine.Point.some.injEq]
        have hslope : (Wshort A B).slope U₁ U₂ V₁ V₂ =
            u * (Wshort a b).slope ((U₁ - β) / u ^ 2) ((U₂ - β) / u ^ 2)
              (V₁ / u ^ 3) (V₂ / u ^ 3) := by
          by_cases hU : U₁ = U₂
          · subst hU
            have hV : V₁ ≠ (Wshort A B).negY U₁ V₂ := fun hv => hxy ⟨rfl, hv⟩
            have hV' : V₁ / u ^ 3 ≠ (Wshort a b).negY ((U₁ - β) / u ^ 2) (V₂ / u ^ 3) :=
              fun hv => hxy' ⟨rfl, hv⟩
            rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hV,
              WeierstrassCurve.Affine.slope_of_Y_ne rfl hV']
            simp only [Wshort, WeierstrassCurve.Affine.negY, zero_mul, sub_zero]
            have hden : V₁ - -V₁ ≠ 0 := by
              have hVeq : V₁ = V₂ := by
                have h1' := h₁.1; have h2' := h₂.1
                rw [Wshort_equation_iff] at h1' h2'
                have hsq : (V₁ - V₂) * (V₁ + V₂) = 0 := by linear_combination h1' - h2'
                rcases mul_eq_zero.mp hsq with h | h
                · exact sub_eq_zero.mp h
                · exfalso; apply hV; rw [Wshort_negY]; linear_combination h
              rw [Wshort_negY, ← hVeq] at hV
              exact sub_ne_zero.mpr hV
            have hden' : V₁ / u ^ 3 - -(V₁ / u ^ 3) ≠ 0 := by
              intro h
              apply hden
              have := congr_arg (· * u ^ 3) h
              field_simp [hu3] at this
              linear_combination this
            have hnum : 3 * U₁ ^ 2 + 2 * A * U₁ + B =
                u ^ 4 * (3 * ((U₁ - β) / u ^ 2) ^ 2 + 2 * a * ((U₁ - β) / u ^ 2) + b) := by
              field_simp [hu2]
              linear_combination 2 * (U₁ - β) * h2 + h4
            rw [hnum]
            field_simp [hu, hu3, hden, hden']
          · have hU' : (U₁ - β) / u ^ 2 ≠ (U₂ - β) / u ^ 2 := by
              intro h; apply hU
              have := congr_arg (· * u ^ 2) h
              field_simp [hu2] at this
              linear_combination this
            rw [WeierstrassCurve.Affine.slope_of_X_ne hU,
              WeierstrassCurve.Affine.slope_of_X_ne hU']
            have hs1 : U₁ - U₂ ≠ 0 := sub_ne_zero.mpr hU
            have hs2 : (U₁ - β) / u ^ 2 - (U₂ - β) / u ^ 2 ≠ 0 := sub_ne_zero.mpr hU'
            field_simp [hu, hu2, hu3, hs1, hs2]
            ring
        set L := (Wshort a b).slope ((U₁ - β) / u ^ 2) ((U₂ - β) / u ^ 2) (V₁ / u ^ 3) (V₂ / u ^ 3)
        have hx_eq : ((Wshort A B).addX U₁ U₂ (u * L) - β) / u ^ 2 =
            (Wshort a b).addX ((U₁ - β) / u ^ 2) ((U₂ - β) / u ^ 2) L := by
          simp only [Wshort, WeierstrassCurve.Affine.addX, zero_mul, add_zero]
          field_simp [hu2]
          linear_combination -h2
        rw [hslope]
        refine ⟨hx_eq, ?_⟩
        rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.addY, Wshort_negY,
          Wshort_negY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negAddY]
        have hx_eq' : (Wshort A B).addX U₁ U₂ (u * L) - U₁ =
            u ^ 2 * ((Wshort a b).addX ((U₁ - β) / u ^ 2) ((U₂ - β) / u ^ 2) L -
              (U₁ - β) / u ^ 2) := by
          rw [← hx_eq]; field_simp [hu2]; ring
        rw [hx_eq']
        field_simp [hu3]

private lemma Wshort_iso_apply_some {F : Type*} [Field F] [DecidableEq F]
    {A B a b u β U V : F} (hu : u ≠ 0)
    (hW1 : (Wshort A B).IsElliptic) (hW2 : (Wshort a b).IsElliptic)
    (h2 : A + 3 * β = u ^ 2 * a) (h4 : 3 * β ^ 2 + 2 * A * β + B = u ^ 4 * b)
    (h6 : β ^ 3 + A * β ^ 2 + B * β = 0)
    (h : (Wshort A B).Nonsingular U V) :
    haveI := hW2
    Wshort_iso hu hW1 hW2 h2 h4 h6 (.some U V h) =
      WeierstrassCurve.Affine.Point.mk (Wshort_iso_eq_fwd hu h2 h4 h6 h.1) := rfl

private lemma Wshort_iso_symm_apply_some {F : Type*} [Field F] [DecidableEq F]
    {A B a b u β X Y : F} (hu : u ≠ 0)
    (hW1 : (Wshort A B).IsElliptic) (hW2 : (Wshort a b).IsElliptic)
    (h2 : A + 3 * β = u ^ 2 * a) (h4 : 3 * β ^ 2 + 2 * A * β + B = u ^ 4 * b)
    (h6 : β ^ 3 + A * β ^ 2 + B * β = 0)
    (h : (Wshort a b).Nonsingular X Y) :
    haveI := hW1
    (Wshort_iso hu hW1 hW2 h2 h4 h6).symm (.some X Y h) =
      WeierstrassCurve.Affine.Point.mk (Wshort_iso_eq_bwd h2 h4 h6 h.1) := rfl

/-! ### Generic Velu 2-isogeny between short Weierstrass curves -/

private lemma velu2_eq {F : Type*} [Field F] {a b x y : F}
    (hx : x ≠ 0) (heq : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x) :
    (y * (1 - b / x ^ 2)) ^ 2 =
      (x + a + b / x) ^ 3 + (-2 * a) * (x + a + b / x) ^ 2 +
        (a ^ 2 - 4 * b) * (x + a + b / x) := by
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  field_simp [hx, hx2]
  linear_combination (x ^ 2 - b) ^ 2 * heq

private lemma velu2_isElliptic_target {F : Type*} [Field F] {a b : F}
    (h2 : (2 : F) ≠ 0) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    (Wshort (-2 * a) (a ^ 2 - 4 * b)).IsElliptic := by
  apply Wshort_isElliptic h2 hd
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = (2 : F) ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h2
  have : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = 16 * b := by ring
  rw [this]; exact mul_ne_zero h16 hb

private noncomputable def velu2Fun {F : Type*} [Field F] [DecidableEq F]
    {a b : F} (h2 : (2 : F) ≠ 0) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    (Wshort a b).Point → (Wshort (-2 * a) (a ^ 2 - 4 * b)).Point
  | 0 => 0
  | .some x y h =>
    haveI := velu2_isElliptic_target h2 hb hd
    if hx : x = 0 then 0
    else WeierstrassCurve.Affine.Point.mk
      ((Wshort_equation_iff _ _ _ _).mpr (velu2_eq hx ((Wshort_equation_iff _ _ _ _).mp h.1)))

private noncomputable def velu2 {F : Type*} [Field F] [DecidableEq F]
    {a b : F} (h2 : (2 : F) ≠ 0) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    (Wshort a b).Point →+ (Wshort (-2 * a) (a ^ 2 - 4 * b)).Point where
  toFun := velu2Fun h2 hb hd
  map_zero' := rfl
  map_add' := by
    have h4 : (4 : F) ≠ 0 := by
      have : (4 : F) = (2 : F) ^ 2 := by norm_num
      rw [this]; exact pow_ne_zero 2 h2
    have h8 : (8 : F) ≠ 0 := by
      have : (8 : F) = (2 : F) ^ 3 := by norm_num
      rw [this]; exact pow_ne_zero 3 h2
    have hW1 : (Wshort a b).IsElliptic := Wshort_isElliptic h2 hb hd
    have hW2 : (Wshort (-2 * a) (a ^ 2 - 4 * b)).IsElliptic := velu2_isElliptic_target h2 hb hd
    haveI := hW1
    haveI := hW2
    let W1 := Wshort a b
    let W2 := Wshort (-2 * a) (a ^ 2 - 4 * b)
    have hT0_eq0 : W1.Equation 0 0 := (Wshort_equation_iff a b 0 0).mpr (by ring)
    let T0 : W1.Point := WeierstrassCurve.Affine.Point.mk hT0_eq0
    let f := velu2Fun h2 hb hd
    have hf_zero : f 0 = 0 := rfl
    have hf_T0 : f T0 = 0 := by
      simp only [f, velu2Fun, T0, WeierstrassCurve.Affine.Point.mk, ↓reduceDIte]
    have hT0_eq : ∀ {x y : F} (h : W1.Nonsingular x y), x = 0 →
        WeierstrassCurve.Affine.Point.some x y h = T0 := by
      intro x y h hx
      subst hx
      have hy0 : y = 0 := by
        have h1 := (Wshort_equation_iff a b 0 y).mp h.1
        have hsq : y ^ 2 = 0 := by linear_combination h1
        exact sq_eq_zero_iff.mp hsq
      subst hy0
      rfl
    have hT0_add_T0 : T0 + T0 = 0 := by
      change WeierstrassCurve.Affine.Point.some 0 0 _ +
        WeierstrassCurve.Affine.Point.some 0 0 _ = 0
      apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
      rw [Wshort_negY]; ring
    have hf_neg : ∀ P : W1.Point, f (-P) = -f P := by
      rintro (_ | ⟨x, y, h⟩)
      · rfl
      · simp only [WeierstrassCurve.Affine.Point.neg_some, f, velu2Fun]
        split_ifs with hx
        · rfl
        · simp only [WeierstrassCurve.Affine.Point.mk, WeierstrassCurve.Affine.Point.neg_some,
            WeierstrassCurve.Affine.Point.some.injEq, W1, Wshort_negY, true_and]
          ring
    have hadd_T0 : ∀ {x y : F} (h : W1.Nonsingular x y) (hx : x ≠ 0),
        ∃ h' : W1.Nonsingular (b / x) (-b * y / x ^ 2),
          WeierstrassCurve.Affine.Point.some x y h + T0 =
            WeierstrassCurve.Affine.Point.some (b / x) (-b * y / x ^ 2) h' := by
      intro x y h hx
      have heq := (Wshort_equation_iff a b x y).mp h.1
      have h'eq : W1.Equation (b / x) (-b * y / x ^ 2) := by
        rw [Wshort_equation_iff]
        field_simp [hx, hb]
        linear_combination heq
      have h' : W1.Nonsingular (b / x) (-b * y / x ^ 2) :=
        WeierstrassCurve.Affine.equation_iff_nonsingular.mp h'eq
      refine ⟨h', ?_⟩
      change WeierstrassCurve.Affine.Point.some x y h +
          WeierstrassCurve.Affine.Point.some 0 0 _ = _
      rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx,
        WeierstrassCurve.Affine.Point.some.injEq]
      rw [Wshort_addX_secant hx, Wshort_addY_secant hx]
      constructor
      · field_simp [hx]; linear_combination x * heq
      · field_simp [hx]; linear_combination -x ^ 2 * y * heq
    have hf_add_T0 : ∀ P : W1.Point, f (P + T0) = f P := by
      rintro (_ | ⟨x, y, h⟩)
      · rw [← WeierstrassCurve.Affine.Point.zero_def, zero_add, hf_T0, hf_zero]
      · by_cases hx : x = 0
        · rw [hT0_eq h hx, hT0_add_T0, hf_zero, hf_T0]
        · obtain ⟨h', hP⟩ := hadd_T0 h hx
          rw [hP]
          have hbx : b / x ≠ 0 := div_ne_zero hb hx
          simp only [f, velu2Fun, dif_neg hx, dif_neg hbx, WeierstrassCurve.Affine.Point.mk,
            WeierstrassCurve.Affine.Point.some.injEq]
          constructor
          · field_simp [hx, hb]; ring
          · field_simp [hx, hb]; ring
    have hf_double : ∀ P : W1.Point, f (P + P) = f P + f P := by
      rintro (_ | ⟨x, y, h⟩)
      · rfl
      · by_cases hx : x = 0
        · rw [hT0_eq h hx, hT0_add_T0, hf_zero, hf_T0]; rfl
        · have heq := (Wshort_equation_iff a b x y).mp h.1
          by_cases hy : y = 0
          · have hPP : WeierstrassCurve.Affine.Point.some x y h +
                WeierstrassCurve.Affine.Point.some x y h = 0 := by
              apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
              rw [Wshort_negY, hy, neg_zero]
            rw [hPP, hf_zero]
            simp only [f, velu2Fun, dif_neg hx, WeierstrassCurve.Affine.Point.mk]
            symm
            apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
            rw [Wshort_negY, hy]; ring
          · by_cases hxb : x ^ 2 = b
            · have hPP : WeierstrassCurve.Affine.Point.some x y h +
                  WeierstrassCurve.Affine.Point.some x y h = T0 := by
                have hyneg : y ≠ W1.negY x y := by
                  rw [Wshort_negY]; intro he
                  exact mul_ne_zero h2 hy (by linear_combination he)
                rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyneg]
                apply hT0_eq
                rw [Wshort_double_x h2 hy heq, hxb, sub_self, zero_pow two_ne_zero, zero_div]
              rw [hPP, hf_T0]
              simp only [f, velu2Fun, dif_neg hx, WeierstrassCurve.Affine.Point.mk]
              symm
              apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
              rw [Wshort_negY, ← hxb]
              have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
              field_simp [hx2]; ring
            · have hyneg : y ≠ W1.negY x y := by
                rw [Wshort_negY]; intro he
                exact mul_ne_zero h2 hy (by linear_combination he)
              have hY1 : y * (1 - b / x ^ 2) ≠ 0 := by
                apply mul_ne_zero hy
                intro h0
                apply hxb
                have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
                have := congr_arg (· * x ^ 2) h0
                field_simp [hx2] at this
                linear_combination this
              have hY1neg : y * (1 - b / x ^ 2) ≠
                  W2.negY (x + a + b / x) (y * (1 - b / x ^ 2)) := by
                rw [Wshort_negY]; intro he
                exact mul_ne_zero h2 hY1 (by linear_combination he)
              rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyneg]
              simp only [f, velu2Fun, dif_neg hx, WeierstrassCurve.Affine.Point.mk]
              rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hY1neg]
              have hx3 : (Wshort a b).addX x x ((Wshort a b).slope x x y y) ≠ 0 := by
                rw [Wshort_double_x h2 hy heq]
                apply div_ne_zero
                · exact pow_ne_zero 2 (sub_ne_zero.mpr hxb)
                · exact mul_ne_zero h4 (pow_ne_zero 2 hy)
              rw [dif_neg hx3]
              simp only [WeierstrassCurve.Affine.Point.mk, WeierstrassCurve.Affine.Point.some.injEq]
              have hX1_eq : x + a + b / x = y ^ 2 / x ^ 2 := by
                field_simp [hx]; linear_combination -heq
              have hW2eq : (y * (1 - b / x ^ 2)) ^ 2 =
                  (x + a + b / x) ^ 3 + (-2 * a) * (x + a + b / x) ^ 2 +
                    (a ^ 2 - 4 * b) * (x + a + b / x) := velu2_eq hx heq
              rw [Wshort_double_x h2 hy heq, Wshort_double_x h2 hY1 hW2eq,
                Wshort_double_y h2 hy heq, Wshort_double_y h2 hY1 hW2eq]
              have hxb0 : x ^ 2 - b ≠ 0 := sub_ne_zero.mpr hxb
              set P4 : F := x ^ 4 + 2 * a * x ^ 3 + 6 * b * x ^ 2 + 2 * a * b * x + b ^ 2
              have hP4 : y ^ 4 - (a ^ 2 - 4 * b) * x ^ 4 = x ^ 2 * P4 := by
                dsimp only [P4]
                linear_combination (a * x ^ 2 + b * x + x ^ 3 + y ^ 2) * heq
              have hX1_sub : (x + a + b / x) ^ 2 - (a ^ 2 - 4 * b) = P4 / x ^ 2 := by
                rw [hX1_eq]
                field_simp [hx]
                linear_combination hP4
              constructor
              · rw [hX1_sub]
                field_simp [hx, hy, h2, h4, hxb0]
                dsimp only [P4]
                linear_combination
                  (4 * (a * b ^ 2 + 2 * a * b * x ^ 2 + a * x ^ 4 + 4 * b ^ 2 * x +
                    4 * b * x ^ 3 + 4 * b * y ^ 2)) * heq
              · rw [hX1_sub, hX1_eq]
                field_simp [hx, hy, h2, h4, h8, hxb0]
                have hcore :
                    x ^ 4 * ((x ^ 2 - b) ^ 4 - 16 * b * y ^ 4) =
                      y ^ 8 + 2 * (-2 * a) * x ^ 2 * y ^ 6 + 6 * (a ^ 2 - 4 * b) * x ^ 4 * y ^ 4 +
                        2 * (-2 * a) * (a ^ 2 - 4 * b) * x ^ 6 * y ^ 2 +
                        (a ^ 2 - 4 * b) ^ 2 * x ^ 8 := by
                  linear_combination
                    (a ^ 3 * x ^ 6 - a ^ 2 * b * x ^ 5 - a ^ 2 * x ^ 7 + a * b ^ 2 * x ^ 4 -
                      6 * a * b * x ^ 6 + a * x ^ 8 - b ^ 3 * x ^ 3 + 5 * b ^ 2 * x ^ 5 +
                      5 * b * x ^ 7 - x ^ 9 - y ^ 6 +
                      y ^ 4 * (3 * a * x ^ 2 - b * x - x ^ 3) +
                      y ^ 2 * (-3 * a ^ 2 * x ^ 4 + 2 * a * b * x ^ 3 + 2 * a * x ^ 5 -
                        b ^ 2 * x ^ 2 + 6 * b * x ^ 4 - x ^ 6)) * heq
                linear_combination P4 * hcore
    intro P Q
    change f (P + Q) = f P + f Q
    rcases P with _ | ⟨x₁, y₁, h₁⟩
    · rw [← WeierstrassCurve.Affine.Point.zero_def, zero_add, hf_zero, zero_add]
    rcases Q with _ | ⟨x₂, y₂, h₂⟩
    · rw [← WeierstrassCurve.Affine.Point.zero_def, add_zero, hf_zero, add_zero]
    by_cases hx₁ : x₁ = 0
    · rw [hT0_eq h₁ hx₁, add_comm, hf_add_T0, hf_T0, zero_add]
    by_cases hx₂ : x₂ = 0
    · rw [hT0_eq h₂ hx₂, hf_add_T0, hf_T0, add_zero]
    by_cases hx12 : x₁ = x₂
    · rcases WeierstrassCurve.Affine.Point.X_eq_iff.mp hx12 with hPQ | hPQ
      · rw [← hPQ]; exact hf_double _
      · rw [hPQ, neg_add_cancel, hf_zero, hf_neg, neg_add_cancel]
    by_cases hprod : x₁ * x₂ = b
    · obtain ⟨h₁', hPT0⟩ := hadd_T0 h₁ hx₁
      have hx_eq : b / x₁ = x₂ := by
        field_simp [hx₁]; exact hprod.symm
      rcases WeierstrassCurve.Affine.Point.X_eq_iff.mp hx_eq with hQ | hQ
      · rw [← hPT0] at hQ
        rw [← hQ]
        calc
          f (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
              (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + T0))
              = f ((WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
                  WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) + T0) := by abel
          _ = f (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
                WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) := hf_add_T0 _
          _ = f _ + f _ := hf_double _
          _ = f _ + f (_ + T0) := by rw [hf_add_T0]
      · rw [← hPT0] at hQ
        have hQ' : WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
            -(WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + T0) := by
          rw [← neg_inj, neg_neg]; exact hQ.symm
        rw [hQ']
        have hsum : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
            -(WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + T0) = -T0 := by abel
        rw [hsum, hf_neg, hf_T0, neg_zero, hf_neg, hf_add_T0, add_neg_cancel]
    have hXne : x₁ + a + b / x₁ ≠ x₂ + a + b / x₂ := by
      intro hX
      have hdiff : (x₁ - x₂) * (x₁ * x₂ - b) = 0 := by
        have := congr_arg (· * (x₁ * x₂)) hX
        field_simp [hx₁, hx₂] at this
        linear_combination this
      rcases mul_eq_zero.mp hdiff with h | h
      · exact hx12 (sub_eq_zero.mp h)
      · exact hprod (sub_eq_zero.mp h)
    have heq₁ := (Wshort_equation_iff a b x₁ y₁).mp h₁.1
    have heq₂ := (Wshort_equation_iff a b x₂ y₂).mp h₂.1
    have hx3_ne : (Wshort a b).addX x₁ x₂ ((Wshort a b).slope x₁ x₂ y₁ y₂) ≠ 0 := by
      intro hx3_0
      have hsum_eq : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ = T0 := by
        rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx12]
        exact hT0_eq _ hx3_0
      have hneg_eq : WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
          -(WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) + T0 := by
        calc
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂
              = (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
                  WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) -
                WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ := by abel
          _ = T0 - WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ := by rw [hsum_eq]
          _ = -(WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) + T0 := by abel
      have hT0neg : -(WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) + T0 =
          -(WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + T0) := by
        have : T0 = -T0 := by
          calc T0 = T0 + 0 := (add_zero _).symm
            _ = T0 + -(T0 + T0) := by rw [hT0_add_T0, neg_zero]
            _ = -T0 := by abel
        nth_rw 1 [this]; abel
      obtain ⟨h₁', hPT0⟩ := hadd_T0 h₁ hx₁
      rw [hT0neg, hPT0, WeierstrassCurve.Affine.Point.neg_some,
        WeierstrassCurve.Affine.Point.some.injEq] at hneg_eq
      apply hprod
      have := congr_arg (· * x₁) hneg_eq.1
      field_simp [hx₁] at this
      linear_combination this
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx12]
    simp only [f, velu2Fun, dif_neg hx₁, dif_neg hx₂, dif_neg hx3_ne,
      WeierstrassCurve.Affine.Point.mk]
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne hXne,
      WeierstrassCurve.Affine.Point.some.injEq]
    set x₃ := (Wshort a b).addX x₁ x₂ ((Wshort a b).slope x₁ x₂ y₁ y₂)
    set y₃ := (Wshort a b).addY x₁ x₂ y₁ ((Wshort a b).slope x₁ x₂ y₁ y₂)
    set Np : F := (x₁ + x₂) * (x₁ * x₂ + b) + 2 * a * x₁ * x₂ - 2 * y₁ * y₂
    set Nm : F := (x₁ + x₂) * (x₁ * x₂ + b) + 2 * a * x₁ * x₂ + 2 * y₁ * y₂
    have hd1 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx12
    have hd2' : x₁ * x₂ - b ≠ 0 := sub_ne_zero.mpr hprod
    have hx3_val : x₃ = Np / (x₁ - x₂) ^ 2 := by
      change (Wshort a b).addX x₁ x₂ ((Wshort a b).slope x₁ x₂ y₁ y₂) = Np / (x₁ - x₂) ^ 2
      rw [Wshort_addX_secant hx12]
      field_simp [hd1]
      dsimp only [Np]
      linear_combination heq₁ + heq₂
    have hNp_Nm : Np * Nm = (x₁ - x₂) ^ 2 * (x₁ * x₂ - b) ^ 2 := by
      dsimp only [Np, Nm]
      linear_combination -4 * y₂ ^ 2 * heq₁ - 4 * (x₁ ^ 3 + a * x₁ ^ 2 + b * x₁) * heq₂
    have hinv_x3 : 1 / x₃ = Nm / (x₁ * x₂ - b) ^ 2 := by
      rw [hx3_val]
      have hNp0 : Np ≠ 0 := by
        intro h0
        apply hx3_ne
        rw [hx3_val, h0, zero_div]
      field_simp [hd1, hd2', hNp0]
      linear_combination hNp_Nm.symm
    constructor
    · rw [Wshort_addX_secant hXne]
      have hbx3 : b / x₃ = b * Nm / (x₁ * x₂ - b) ^ 2 := by
        rw [div_eq_mul_one_div, hinv_x3]; ring
      rw [hbx3, hx3_val]
      have hXsub : x₁ + a + b / x₁ - (x₂ + a + b / x₂) = (x₁ - x₂) * (x₁ * x₂ - b) / (x₁ * x₂) := by
        field_simp [hx₁, hx₂]; ring
      rw [hXsub]
      field_simp [hx₁, hx₂, hd1, hd2']
      dsimp only [Np, Nm]
      linear_combination
        -(x₂ ^ 4 * (x₁ ^ 2 - b) ^ 2) * heq₁ - (x₁ ^ 4 * (x₂ ^ 2 - b) ^ 2) * heq₂
    · have hPQ_T0 : (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) + T0 =
        (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + T0) +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ := by abel
      obtain ⟨h₁', hPT0⟩ := hadd_T0 h₁ hx₁
      have hbx1_ne : b / x₁ ≠ x₂ := by
        intro h; apply hprod
        have := congr_arg (· * x₁) h; field_simp [hx₁] at this; linear_combination this.symm
      have hPQT0_lhs : ∃ h3',
          (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
            WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) + T0 =
          WeierstrassCurve.Affine.Point.some (b / x₃) (-b * y₃ / x₃ ^ 2) h3' := by
        rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx12]
        exact hadd_T0 _ hx3_ne
      obtain ⟨h3', hL⟩ := hPQT0_lhs
      rw [hL, hPT0, WeierstrassCurve.Affine.Point.add_of_X_ne hbx1_ne,
        WeierstrassCurve.Affine.Point.some.injEq] at hPQ_T0
      have hy3_T0 : -b * y₃ / x₃ ^ 2 =
          W1.addY (b / x₁) x₂ (-b * y₁ / x₁ ^ 2) (W1.slope (b / x₁) x₂ (-b * y₁ / x₁ ^ 2) y₂) :=
        hPQ_T0.2
      have hLHS_split : y₃ * (1 - b / x₃ ^ 2) = y₃ + (-b * y₃ / x₃ ^ 2) := by ring
      rw [hLHS_split, hy3_T0]
      have h1'_eq := (Wshort_equation_iff a b (b / x₁) (-b * y₁ / x₁ ^ 2)).mp h₁'.1
      have hW2_eq1 : (y₁ * (1 - b / x₁ ^ 2)) ^ 2 =
          (x₁ + a + b / x₁) ^ 3 + (-2 * a) * (x₁ + a + b / x₁) ^ 2 +
            (a ^ 2 - 4 * b) * (x₁ + a + b / x₁) := velu2_eq hx₁ heq₁
      have hW2_eq2 : (y₂ * (1 - b / x₂ ^ 2)) ^ 2 =
          (x₂ + a + b / x₂) ^ 3 + (-2 * a) * (x₂ + a + b / x₂) ^ 2 +
            (a ^ 2 - 4 * b) * (x₂ + a + b / x₂) := velu2_eq hx₂ heq₂
      change W1.addY x₁ x₂ y₁ (W1.slope x₁ x₂ y₁ y₂) +
          W1.addY (b / x₁) x₂ (-b * y₁ / x₁ ^ 2) (W1.slope (b / x₁) x₂ (-b * y₁ / x₁ ^ 2) y₂) =
        W2.addY (x₁ + a + b / x₁) (x₂ + a + b / x₂) (y₁ * (1 - b / x₁ ^ 2))
          (W2.slope (x₁ + a + b / x₁) (x₂ + a + b / x₂)
            (y₁ * (1 - b / x₁ ^ 2)) (y₂ * (1 - b / x₂ ^ 2)))
      rw [Wshort_add_y_linear hx12 heq₁ heq₂,
        Wshort_add_y_linear hbx1_ne h1'_eq heq₂,
        Wshort_add_y_linear hXne hW2_eq1 hW2_eq2]
      have hXsub : x₁ + a + b / x₁ - (x₂ + a + b / x₂) = (x₁ - x₂) * (x₁ * x₂ - b) / (x₁ * x₂) := by
        field_simp [hx₁, hx₂]; ring
      have hbx1_sub : b / x₁ - x₂ = -(x₁ * x₂ - b) / x₁ := by
        field_simp [hx₁]; ring
      rw [hXsub, hbx1_sub]
      field_simp [hx₁, hx₂, hd1, hd2']
      ring

private lemma velu2_apply_some_zero {F : Type*} [Field F] [DecidableEq F]
    {a b x y : F} (h2 : (2 : F) ≠ 0) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (h : (Wshort a b).Nonsingular x y) (hx : x = 0) :
    velu2 h2 hb hd (.some x y h) = 0 := by
  change velu2Fun h2 hb hd (.some x y h) = 0
  simp only [velu2Fun, dif_pos hx]

private lemma velu2_apply_some_ne {F : Type*} [Field F] [DecidableEq F]
    {a b x y : F} (h2 : (2 : F) ≠ 0) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (h : (Wshort a b).Nonsingular x y) (hx : x ≠ 0) :
    haveI := velu2_isElliptic_target h2 hb hd
    velu2 h2 hb hd (.some x y h) =
      WeierstrassCurve.Affine.Point.mk
        ((Wshort_equation_iff _ _ _ _).mpr (velu2_eq hx ((Wshort_equation_iff _ _ _ _).mp h.1))) := by
  change velu2Fun h2 hb hd (.some x y h) = _
  simp only [velu2Fun, dif_neg hx]

/-! ### Dual Velu 2-isogeny composition equals multiplication by 2 -/

private lemma dual_velu2_comp {F : Type*} [Field F] [DecidableEq F]
    {a b : F} (h2 : (2 : F) ≠ 0) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (hd2 : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0)
    (hW1 : (Wshort a b).IsElliptic)
    (hW3 : (Wshort (-2 * (-2 * a)) ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b))).IsElliptic)
    (P : (Wshort a b).Point) :
    (Wshort_iso (u := 2) (β := 0) h2 hW3 hW1 (by ring) (by ring) (by ring))
      (velu2 h2 hd hd2 (velu2 h2 hb hd P)) = 2 • P := by
  haveI := hW1
  have hW2 : (Wshort (-2 * a) (a ^ 2 - 4 * b)).IsElliptic := velu2_isElliptic_target h2 hb hd
  haveI := hW2
  haveI := hW3
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = (2 : F) ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero 2 h2
  have h8 : (8 : F) ≠ 0 := by
    have : (8 : F) = (2 : F) ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero 3 h2
  rw [two_smul]
  rcases P with _ | ⟨x, y, h⟩
  · rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero, map_zero, map_zero, add_zero]
  by_cases hx : x = 0
  · subst hx
    have hy0 : y = 0 := sq_eq_zero_iff.mp (by
      have := (Wshort_equation_iff a b 0 y).mp h.1; linear_combination this)
    subst hy0
    rw [velu2_apply_some_zero h2 hb hd h rfl, map_zero, map_zero]
    symm
    apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
    rw [Wshort_negY]; ring
  have heq := (Wshort_equation_iff a b x y).mp h.1
  by_cases hy : y = 0
  · subst hy
    have hU0 : x + a + b / x = 0 := by
      field_simp [hx]
      apply mul_left_cancel₀ hx
      linear_combination -heq
    rw [velu2_apply_some_ne h2 hb hd h hx]
    simp only [WeierstrassCurve.Affine.Point.mk]
    rw [velu2_apply_some_zero h2 hd hd2 _ hU0, map_zero]
    symm
    apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
    rw [Wshort_negY]; ring
  have hU_eq : x + a + b / x = y ^ 2 / x ^ 2 := by
    field_simp [hx]; linear_combination -heq
  have hU_ne : x + a + b / x ≠ 0 := by
    rw [hU_eq]; exact div_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hx)
  have hyneg : y ≠ (Wshort a b).negY x y := by
    rw [Wshort_negY]; intro he; exact mul_ne_zero h2 hy (by linear_combination he)
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyneg]
  rw [velu2_apply_some_ne h2 hb hd h hx]
  simp only [WeierstrassCurve.Affine.Point.mk]
  rw [velu2_apply_some_ne h2 hd hd2 _ hU_ne]
  simp only [WeierstrassCurve.Affine.Point.mk]
  rw [Wshort_iso_apply_some]
  simp only [WeierstrassCurve.Affine.Point.mk, WeierstrassCurve.Affine.Point.some.injEq]
  rw [Wshort_double_x h2 hy heq, Wshort_double_y h2 hy heq]
  set U := x + a + b / x
  have hU2 : U = y ^ 2 / x ^ 2 := hU_eq
  constructor
  · have hnum : U + -2 * a + (a ^ 2 - 4 * b) / U = (x ^ 2 - b) ^ 2 / y ^ 2 := by
      have h1 : (U - a) ^ 2 - 4 * b = (x ^ 2 - b) ^ 2 / x ^ 2 := by
        dsimp only [U]; field_simp [hx]; ring
      have h2' : U + -2 * a + (a ^ 2 - 4 * b) / U = ((U - a) ^ 2 - 4 * b) / U := by
        field_simp [hU_ne]; ring
      rw [h2', h1, hU2]
      field_simp [hx, hy]
    rw [sub_zero, hnum]
    field_simp [h2, h4, hy]
    ring
  · rw [hU2, show (2 : F) ^ 3 = 8 by norm_num]
    field_simp [hx, hy, h2, h8]
    have hcore : y ^ 4 - (a ^ 2 - 4 * b) * x ^ 4 =
        x ^ 2 * (x ^ 4 + 2 * a * x ^ 3 + 6 * b * x ^ 2 + 2 * a * b * x + b ^ 2) := by
      linear_combination (a * x ^ 2 + b * x + x ^ 3 + y ^ 2) * heq
    linear_combination (x ^ 2 - b) * hcore

/-! ### Group theory: finite abelian group with φ^2 - φ + 2 = 0 -/

private lemma nat_mod_seven_of_prime_factors : ∀ n : ℕ, 1 ≤ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q % 7 = 0 ∨ q % 7 = 1 ∨ q % 7 = 2 ∨ q % 7 = 4) →
    n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4 := by
  intro n
  induction n using 𝓏                       with
  | h n ih =>
    intro hn hfac
    by_cases hn1 : n = 1
    · subst hn1; right; left; rfl
    · obtain ⟨q, hqp, hqdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      obtain ⟨m, rfl⟩ := hqdvd
      have hm1 : 1 ≤ m := by
        rcases eq_or_ne m 0 with rfl | hm0
        · simp at hn
        · omega
      have hmlt : m < q * m := by
        have := hqp.two_le
        nlinarith
      have hm_res := ih m hmlt hm1 (fun r hr hrd => hfac r hr (dvd_mul_of_dvd_right hrd q))
      have hq_res := hfac q hqp (dvd_mul_right q m)
      have hmul : (q * m) % 7 = ((q % 7) * (m % 7)) % 7 := 𝕆           q m 7
      rcases hq_res with hq | hq | hq | hq <;>
        rcases hm_res with hm | hm | hm | hm <;>
        rw [hq, hm] at hmul <;> omega

private lemma no_root_quad_mod_inert {q : ℕ} [Fact q.Prime]
    (hq7 : q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6) (c : ZMod q) :
    c ^ 2 - c + 2 ≠ 0 := by
  have hqp : q.Prime := Fact.out
  have hq_odd : q ≠ 2 := by omega
  have hq_ne7 : q ≠ 7 := by omega
  intro hc
  have hsq : (2 * c - 1) ^ 2 = (-7 : ZMod q) := by
    linear_combination 4 * hc
  have his : IsSquare (-7 : ZMod q) := ⟨2 * c - 1, by rw [← sq]; exact hsq.symm⟩
  have h7ne : ((-7 : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : (q : ℤ) ∣ (-7 : ℤ) := (𝓹                                 (-7) q).mp h0
    have hdvd7 : q ∣ 7 := Int.natCast_dvd_natCast.mp (dvd_neg.mp hdvd)
    have := (𝒻                          hqp (by decide : 𝔍         7)).mp hdvd7
    exact hq_ne7 this
  have hleg1 : legendreSym q (-7 : ℤ) = 1 :=
    (legendreSym.eq_one_iff q h7ne).mpr (by simpa using his)
  have : Fact (𝔍         7) := ⟨by decide⟩
  have hqr := legendreSym.quadratic_reciprocity (p := q) (q := 7) hq_odd (by omega) hq_ne7
  have hneg1 : legendreSym q (-1 : ℤ) = (-1 : ℤ) ^ (q / 2) := by
    rw [legendreSym.at_neg_one hq_odd, ZMod.χ₄_nat_eq_if_mod_four]
    have hodd : q % 2 = 1 := hqp.eq_two_or_odd.resolve_left hq_odd
    split_ifs with h1 h2
    · omega
    · have : Even (q / 2) := ⟨q / 4, by omega⟩
      exact (this.neg_one_pow).symm
    · have : Odd (q / 2) := ⟨q / 4, by omega⟩
      exact (this.neg_one_pow).symm
  have h7q : legendreSym 7 (q : ℤ) = -1 := by
    rw [legendreSym.mod 7 (q : ℤ)]
    have hmod : (q : ℤ) % ((7 : ℕ) : ℤ) = 3 ∨ (q : ℤ) % ((7 : ℕ) : ℤ) = 5 ∨
        (q : ℤ) % ((7 : ℕ) : ℤ) = 6 := by omega
    have hf := zmod7_sq_facts
    rcases hmod with h | h | h
    · rw [h, legendreSym.eq_neg_one_iff]; exact hf.2.2.2.2.2.2.1
    · rw [h, legendreSym.eq_neg_one_iff]; exact hf.2.2.2.2.2.2.2.1
    · rw [h, legendreSym.eq_neg_one_iff]; exact hf.2.2.2.2.2.2.2.2
  have hleg_neg : legendreSym q (-7 : ℤ) = -1 := by
    have hmul : legendreSym q (-7 : ℤ) = legendreSym q (-1 : ℤ) * legendreSym q (7 : ℤ) := by
      rw [show (-7 : ℤ) = (-1 : ℤ) * (7 : ℤ) by ring, legendreSym.mul]
    have h3 : 7 / 2 = 3 := by decide
    have hpow : (-1 : ℤ) ^ (q / 2 * (7 / 2)) = (-1 : ℤ) ^ (q / 2) := by
      rw [h3, mul_comm, pow_mul]; norm_num
    rw [h7q, hpow] at hqr
    have hq7 : legendreSym q (7 : ℤ) = -((-1 : ℤ) ^ (q / 2)) := by
      have : -1 * legendreSym q (7 : ℤ) = (-1 : ℤ) ^ (q / 2) := hqr
      linarith
    rw [hmul, hneg1, hq7]
    have : (-1 : ℤ) ^ (q / 2) * -((-1 : ℤ) ^ (q / 2)) = -(((-1 : ℤ) * (-1 : ℤ)) ^ (q / 2)) := by
      rw [mul_pow]; ring
    rw [this]
    norm_num
  omega

private lemma card_mod_seven_of_end_aux : ∀ n : ℕ,
    ∀ (G : Type) [AddCommGroup G] [Fintype G], 𝒵            G = n →
      ∀ (φ : G →+ G), (∀ x : G, φ (φ x) + 2 • x = φ x) →
        n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4 := by
  intro n
  induction n using 𝓏                       with
  | h n ih =>
    intro G _ _ hcard φ hφ
    have hn_pos : 1 ≤ n := by
      rw [← hcard]; exact 𝕍               
    by_cases hex : ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ (q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6)
    · obtain ⟨q, hqp, hqdvd, hq7⟩ := hex
      have : Fact q.Prime := ⟨hqp⟩
      obtain ⟨x, hx_ord⟩ := exists_prime_addOrderOf_dvd_card q (hcard.symm ▸ hqdvd)
      have hqx : q • x = 0 := by rw [← hx_ord]; exact addOrderOf_nsmul_eq_zero x
      have hqφx : q • φ x = 0 := by rw [← map_nsmul, hqx, map_zero]
      have hsmul_mod : ∀ (y : G) (hy : q • y = 0) (k : ℕ), (k % q) • y = k • y := by
        intro y hy k
        have hk : k = q * (k / q) + k % q := (𝔛               k q).symm
        conv_rhs => rw [hk, add_nsmul, mul_comm q (k / q), mul_nsmul', hy, smul_zero, zero_add]
      let f : ZMod q × ZMod q →+ G :=
        { toFun := fun p => p.1.val • x + p.2.val • φ x
          map_zero' := by simp
          map_add' := by
            intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
            simp only [Prod.mk_add_mk, 𝓺           , hsmul_mod x hqx, hsmul_mod (φ x) hqφx,
              add_nsmul]
            abel }
      have hf_inj : Function.Injective f := by
        rw [injective_iff_map_eq_zero]
        intro ⟨a, b⟩ hab
        change a.val • x + b.val • φ x = 0 at hab
        have hsmul_zmod : ∀ (y : G) (hy : q • y = 0) (u v : ZMod q),
            u.val • (v.val • y) = (u * v).val • y := by
          intro y hy u v
          rw [← mul_nsmul', 𝕜           , hsmul_mod y hy]
        by_cases hb0 : b = 0
        · subst hb0
          simp only [𝔑            , zero_smul, add_zero] at hab
          have hdvd : addOrderOf x ∣ a.val := addOrderOf_dvd_of_nsmul_eq_zero hab
          rw [hx_ord] at hdvd
          have ha0 : a.val = 0 := 𝕃                        hdvd a.val_lt
          have ha : a = 0 := by
            have := 𝓼                     a
            rw [ha0, 𝓑            ] at this
            exact this.symm
          exact Prod.ext ha rfl
        · exfalso
          set c : ZMod q := -(a * b⁻¹)
          have hφx_eq : φ x = c.val • x := by
            have h1 := congr_arg (fun g : G => (b⁻¹).val • g) hab
            simp only [smul_add, smul_zero, hsmul_zmod x hqx, hsmul_zmod (φ x) hqφx,
              inv_mul_cancel₀ hb0, 𝖌           , one_smul] at h1
            have hneg : (b⁻¹ * a).val • x + c.val • x = 0 := by
              rw [← add_nsmul, ← hsmul_mod x hqx, ← 𝓺           ]
              have : b⁻¹ * a + c = 0 := by dsimp only [c]; ring
              rw [this, 𝔑            , zero_smul]
            have h2 : (b⁻¹ * a).val • x + φ x = (b⁻¹ * a).val • x + c.val • x := by
              rw [h1, hneg]
            exact add_left_cancel h2
          have hφ2x : φ (φ x) = (c ^ 2).val • x := by
            rw [hφx_eq, map_nsmul, hφx_eq, hsmul_zmod x hqx, sq]
          have hrel := hφ x
          rw [hφ2x, hφx_eq] at hrel
          have h2val : (2 : ZMod q).val = 2 % q := by
            change ((2 : ℕ) : ZMod q).val = 2 % q
            exact 𝕗                (n := q) 2
          have h2eq : (2 : ℕ) • x = ((2 : ZMod q).val) • x := by
            rw [h2val, hsmul_mod x hqx 2]
          rw [h2eq] at hrel
          have hzero : (c ^ 2 - c + 2).val • x = 0 := by
            have h1 : (c ^ 2 + 2).val • x = c.val • x := by
              rw [𝓺           , hsmul_mod x hqx, add_nsmul]; exact hrel
            have h2 : (c ^ 2 + 2 + (-c)).val • x = (c + (-c)).val • x := by
              rw [𝓺           , hsmul_mod x hqx, add_nsmul, h1, ← add_nsmul,
                ← hsmul_mod x hqx, ← 𝓺           ]
            rw [add_neg_cancel, 𝔑            , zero_smul] at h2
            simpa only [show c ^ 2 + 2 + (-c) = c ^ 2 - c + 2 by ring] using h2
          have hdvd : addOrderOf x ∣ (c ^ 2 - c + 2).val := addOrderOf_dvd_of_nsmul_eq_zero hzero
          rw [hx_ord] at hdvd
          have hval0 : (c ^ 2 - c + 2).val = 0 :=
            𝕃                        hdvd (c ^ 2 - c + 2).val_lt
          have hroot : c ^ 2 - c + 2 = 0 := by
            have := 𝓼                     (c ^ 2 - c + 2)
            rw [hval0, 𝓑            ] at this
            exact this.symm
          exact no_root_quad_mod_inert hq7 c hroot
      let K : AddSubgroup G := f.range
      classical
      have hK_card : 𝒵            K = q * q := by
        have e : (ZMod q × ZMod q) ≃ K := Equiv.ofBijective
          (fun p => ⟨f p, p, rfl⟩)
          ⟨fun p₁ p₂ h => hf_inj (congr_arg Subtype.val h), fun ⟨y, p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩
        rw [← 𝓶                  e, 𝕸                , 𝕁        ]
      have hK_inv : K ≤ K.comap φ := by
        rintro _ ⟨⟨a, b⟩, rfl⟩
        change φ (a.val • x + b.val • φ x) ∈ K
        have hstep : φ (a.val • x + b.val • φ x) =
            f (-(2 * b), a + b) := by
          simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, map_nsmul]
          have hφ2 : φ (φ x) = φ x - 2 • x := eq_sub_of_add_eq (hφ x)
          rw [hφ2, smul_sub]
          have h2val : (2 : ZMod q).val = 2 % q := by
            change ((2 : ℕ) : ZMod q).val = 2 % q
            exact 𝕗                (n := q) 2
          have hsub : b.val • (2 • x) + (-(2 * b)).val • x = 0 := by
            rw [← mul_nsmul', ← hsmul_mod x hqx]
            have h2b : (b.val * 2) % q = (2 * b).val := by
              rw [mul_comm, 𝕜           , h2val, Nat.mod_mul_mod]
            rw [h2b, ← add_nsmul, ← hsmul_mod x hqx, ← 𝓺           , add_neg_cancel,
              𝔑            , zero_smul]
          have hab' : a.val • φ x + b.val • φ x = (a + b).val • φ x := by
            rw [← add_nsmul, ← hsmul_mod (φ x) hqφx, ← 𝓺           ]
          calc
            a.val • φ x + (b.val • φ x - b.val • (2 • x))
                = (a.val • φ x + b.val • φ x) - b.val • (2 • x) := by abel
            _ = (a + b).val • φ x - b.val • (2 • x) := by rw [hab']
            _ = (a + b).val • φ x - b.val • (2 • x) +
                  (b.val • (2 • x) + (-(2 * b)).val • x) := by rw [hsub, add_zero]
            _ = (-(2 * b)).val • x + (a + b).val • φ x := by abel
        rw [hstep]
        exact ⟨(-(2 * b), a + b), rfl⟩
      let φQ : (G ⧸ K) →+ (G ⧸ K) := QuotientAddGroup.map K K φ hK_inv
      have hφQ : ∀ z : G ⧸ K, φQ (φQ z) + 2 • z = φQ z := by
        intro z
        induction z using QuotientAddGroup.induction_on with
        | H g =>
          change QuotientAddGroup.mk (φ (φ g) + 2 • g) = QuotientAddGroup.mk (φ g)
          rw [hφ g]
      have hlag : 𝒵            (G ⧸ K) * 𝒵            K = 𝒵            G := by
        have h1 := AddSubgroup.card_mul_index K
        rw [AddSubgroup.index_eq_card] at h1
        rw [← 𝔖                       , ← 𝔖                       , ← 𝔖                       ,
          mul_comm]
        exact h1
      rw [hK_card, hcard] at hlag
      set m := 𝒵            (G ⧸ K)
      have hmlt : m < n := by
        have hq3 : 3 ≤ q := by omega
        have hqq : 9 ≤ q * q := by nlinarith
        have hmpos : 1 ≤ m := 𝕍               
        nlinarith
      have hm_res := ih m hmlt (G ⧸ K) rfl φQ hφQ
      have hmul : n % 7 = ((m % 7) * ((q * q) % 7)) % 7 := by
        rw [← hlag, 𝕆          ]
      have hqq7 : (q * q) % 7 = ((q % 7) * (q % 7)) % 7 := 𝕆           q q 7
      rcases hq7 with hq | hq | hq <;>
        rcases hm_res with hm | hm | hm | hm <;>
        rw [hq] at hqq7 <;> rw [hm, hqq7] at hmul <;> omega
    · apply nat_mod_seven_of_prime_factors n hn_pos
      intro q hqp hqdvd
      by_contra hbad
      apply hex
      exact ⟨q, hqp, hqdvd, by omega⟩

private lemma card_mod_seven_of_end {G : Type} [AddCommGroup G] [Fintype G]
    (φ : G →+ G) (hφ : ∀ x : G, φ (φ x) + 2 • x = φ x) :
    𝒵            G % 7 = 0 ∨ 𝒵            G % 7 = 1 ∨
      𝒵            G % 7 = 2 ∨ 𝒵            G % 7 = 4 :=
  card_mod_seven_of_end_aux (𝒵            G) G rfl φ hφ

/-! ### Counting points on Wshort over ZMod p via Legendre symbols -/

private lemma legendreSym_trichotomy {p : ℕ} [Fact p.Prime] (a : ℤ) :
    legendreSym p a = 0 ∨ legendreSym p a = 1 ∨ legendreSym p a = -1 := by
  by_cases ha0 : (a : ZMod p) = 0
  · left; exact (legendreSym.eq_zero_iff p a).mpr ha0
  · by_cases hsq : IsSquare (a : ZMod p)
    · right; left; exact (legendreSym.eq_one_iff p ha0).mpr hsq
    · right; right; exact (legendreSym.eq_neg_one_iff p).mpr hsq

private lemma card_sq_eq_zmod {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) (t : ZMod p) :
    (𝒵            {y : ZMod p // y ^ 2 = t} : ℤ) = 1 + (legendreSym p (t.val : ℤ) : ℤ) := by
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (𝒰                        2 p).mp (by exact_mod_cast h0)
    exact hp_odd ((𝒻                          hp 𝔔            ).mp hdvd)
  have ht_cast : ((t.val : ℤ) : ZMod p) = t := by
    rw [𝓿               , 𝓼                    ]
  by_cases ht0 : t = 0
  · subst ht0
    have hcard1 : 𝒵            {y : ZMod p // y ^ 2 = 0} = 1 := by
      have : Unique {y : ZMod p // y ^ 2 = 0} :=
        { default := ⟨0, by ring⟩
          uniq := fun ⟨y, hy⟩ => Subtype.ext (sq_eq_zero_iff.mp hy) }
      exact 𝕶                  
    rw [hcard1, 𝔑            , 𝓑            , legendreSym.at_zero]
    norm_num
  · by_cases hsq : IsSquare t
    · obtain ⟨r, hr⟩ := hsq
      have hr0 : r ≠ 0 := by
        intro h; subst h; simp at hr; exact ht0 hr
      have hrne : r ≠ -r := by
        intro h; exact mul_ne_zero h2ne hr0 (by linear_combination h)
      have hcard2 : 𝒵            {y : ZMod p // y ^ 2 = t} = 2 := by
        have e : Bool ≃ {y : ZMod p // y ^ 2 = t} :=
          { toFun := fun b => if b then ⟨r, by rw [sq, ← hr]⟩ else ⟨-r, by rw [neg_sq, sq, ← hr]⟩
            invFun := fun y => decide (y.1 = r)
            left_inv := by
              intro b; cases b <;> simp [hrne.symm]
            right_inv := by
              rintro ⟨y, hy⟩
              have hfac : (y - r) * (y + r) = 0 := by
                have : y ^ 2 = r ^ 2 := by rw [hy, hr, sq]
                linear_combination this
              rcases mul_eq_zero.mp hfac with h1 | h2
              · have hyr : y = r := sub_eq_zero.mp h1
                subst hyr; simp
              · have hyr : y = -r := eq_neg_of_add_eq_zero_left h2
                subst hyr; simp [hrne.symm] }
        rw [← 𝓶                  e, 𝕻                ]
      have hleg1 : legendreSym p (t.val : ℤ) = 1 := by
        rw [legendreSym.eq_one_iff p (by rw [ht_cast]; exact ht0), ht_cast]
        exact ⟨r, hr⟩
      rw [hcard2, hleg1]
      norm_num
    · have hcard0 : 𝒵            {y : ZMod p // y ^ 2 = t} = 0 := by
        rw [𝕺                       ]
        exact ⟨fun ⟨y, hy⟩ => hsq ⟨y, by rw [← sq, hy]⟩⟩
      have hleg_neg : legendreSym p (t.val : ℤ) = -1 := by
        rw [legendreSym.eq_neg_one_iff, ht_cast]
        exact hsq
      rw [hcard0, hleg_neg]
      norm_num

private lemma card_Wshort_eq {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    (a b : ZMod p) (hW : (Wshort a b).IsElliptic) [Fintype (Wshort a b).Point] :
    (𝒵            (Wshort a b).Point : ℤ) =
      (p : ℤ) + 1 + ∑ x : ZMod p, (legendreSym p ((x ^ 3 + a * x ^ 2 + b * x).val : ℤ) : ℤ) := by
  classical
  haveI := hW
  have hcard_eq : 𝒵            (Wshort a b).Point =
      1 + 𝒵            {xy : ZMod p × ZMod p // (Wshort a b).Equation xy.1 xy.2} := by
    have e : (Wshort a b).Point ≃
        Option {xy : ZMod p × ZMod p // (Wshort a b).Equation xy.1 xy.2} :=
      (Wshort a b).pointEquiv
    rw [𝓶                  e, 𝕹                  , add_comm]
  have hsigma : {xy : ZMod p × ZMod p // (Wshort a b).Equation xy.1 xy.2} ≃
      Σ x : ZMod p, {y : ZMod p // y ^ 2 = x ^ 3 + a * x ^ 2 + b * x} :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ => ⟨x, ⟨y, (Wshort_equation_iff a b x y).mp h⟩⟩
      invFun := fun ⟨x, ⟨y, h⟩⟩ => ⟨⟨x, y⟩, (Wshort_equation_iff a b x y).mpr h⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  rw [hcard_eq, 𝓶                  hsigma, 𝕷                 ]
  push_cast
  simp_rw [card_sq_eq_zmod hp_odd]
  rw [𝕀                     , 𝖅               , 𝕓               , 𝕁        , nsmul_eq_mul, mul_one]
  ring

private lemma card_WE_eq_p_add_one_of_Sp_zero {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p)
    (hSp : Sp p = 0)
    (hW : (Wshort (21 : ZMod p) (112 : ZMod p)).IsElliptic)
    [Fintype (Wshort (21 : ZMod p) (112 : ZMod p)).Point] :
    𝒵            (Wshort (21 : ZMod p) (112 : ZMod p)).Point = p + 1 := by
  have hp : p.Prime := Fact.out
  have hp_odd : p ≠ 2 := by omega
  let g : ZMod p → ℤ := fun x => legendreSym p ((x ^ 3 + 21 * x ^ 2 + 112 * x).val : ℤ)
  set S_Z : ℤ := ∑ x : ZMod p, g x
  have hcast : (S_Z : ZMod p) = Sp p := by
    dsimp only [S_Z, g, Sp]
    rw [𝔉            (R := ZMod p)]
    apply 𝒳                rfl
    intro x _
    have hdiv : p / 2 = (p - 1) / 2 := by
      have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_odd
      omega
    rw [legendreSym.eq_pow, hdiv, 𝓿               , 𝓼                    ]
    congr 1; ring
  have hdvd : (p : ℤ) ∣ S_Z := by
    rw [← 𝓹                                , hcast, hSp]
  have habs : |S_Z| < (p : ℤ) := by
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      have h0 : ((0 : ZMod p) ^ 3 + 21 * 0 ^ 2 + 112 * 0).val = 0 := by simp
      rw [h0, 𝓑            , legendreSym.at_zero]
    have hsplit : S_Z = ∑ x ∈ 𝓖.erase           (0 : ZMod p), g x := by
      dsimp only [S_Z]
      rw [← 𝖊                    _ _ (𝔳               (0 : ZMod p)), hg0, zero_add]
    have hupper : S_Z ≤ ((𝓖.erase           (0 : ZMod p)).card : ℤ) := by
      rw [hsplit]
      calc ∑ x ∈ 𝓖.erase           (0 : ZMod p), g x
          ≤ ∑ _x ∈ 𝓖.erase           (0 : ZMod p), (1 : ℤ) := by
            apply 𝕎                
            intro x _
            rcases legendreSym_trichotomy (p := p)
                ((x ^ 3 + 21 * x ^ 2 + 112 * x).val : ℤ) with h | h | h
            · dsimp only [g]; omega
            · dsimp only [g]; omega
            · dsimp only [g]; omega
        _ = ((𝓖.erase           (0 : ZMod p)).card : ℤ) := by simp
    have hlower : -((𝓖.erase           (0 : ZMod p)).card : ℤ) ≤ S_Z := by
      rw [hsplit]
      calc -((𝓖.erase           (0 : ZMod p)).card : ℤ)
          = ∑ _x ∈ 𝓖.erase           (0 : ZMod p), (-1 : ℤ) := by simp
        _ ≤ ∑ x ∈ 𝓖.erase           (0 : ZMod p), g x := by
            apply 𝕎                
            intro x _
            rcases legendreSym_trichotomy (p := p)
                ((x ^ 3 + 21 * x ^ 2 + 112 * x).val : ℤ) with h | h | h
            · dsimp only [g]; omega
            · dsimp only [g]; omega
            · dsimp only [g]; omega
    have hcard_erase : (𝓖.erase           (0 : ZMod p)).card = p - 1 := by
      rw [𝖉                        (𝔳               _), 𝕓               , 𝕁        ]
    rw [hcard_erase] at hupper hlower
    have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    rw [hp1] at hupper hlower
    rw [abs_lt]
    omega
  have hSZ0 : S_Z = 0 := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, abs_mul, abs_of_pos (by omega : (0 : ℤ) < (p : ℤ))] at habs
    have hk0 : |k| = 0 := by have := abs_nonneg k; nlinarith
    rw [abs_eq_zero.mp hk0, mul_zero] at hk
    exact hk
  have hcardZ := card_Wshort_eq hp_odd (21 : ZMod p) (112 : ZMod p) hW
  change (𝒵            (Wshort (21 : ZMod p) (112 : ZMod p)).Point : ℤ) = (p : ℤ) + 1 + S_Z at hcardZ
  rw [hSZ0, add_zero] at hcardZ
  exact_mod_cast hcardZ

/-! ### Case p % 7 = 1: explicit 7-torsion point on Wshort 21 112 -/

private lemma seven_dvd_card_WE_of_mod_seven_eq_one {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p)
    (hmod7 : p % 7 = 1)
    (hW : (Wshort (21 : ZMod p) (112 : ZMod p)).IsElliptic)
    [Fintype (Wshort (21 : ZMod p) (112 : ZMod p)).Point] :
    7 ∣ 𝒵            (Wshort (21 : ZMod p) (112 : ZMod p)).Point := by
  haveI := hW
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := (𝒰                        2 p).mp (by exact_mod_cast h0)
    have := (𝒻                          hp 𝔔            ).mp this
    omega
  have h7ne : (7 : ZMod p) ≠ 0 := by
    intro h0
    have := (𝒰                        7 p).mp (by exact_mod_cast h0)
    have := (𝒻                          hp (by decide : 𝔍         7)).mp this
    omega
  have : Fact (𝔍         7) := ⟨by decide⟩
  have h7dvd : 7 ∣ 𝒵            (ZMod p)ˣ := by
    rw [𝖍              ]
    omega
  obtain ⟨z, hz_ord⟩ := exists_prime_orderOf_dvd_card 7 h7dvd
  let ζ : ZMod p := z.val
  have hζ7 : ζ ^ 7 = 1 := by
    have hz7 : z ^ 7 = 1 := by rw [← hz_ord]; exact pow_orderOf_eq_one z
    change (z : ZMod p) ^ 7 = 1
    rw [← Units.val_pow_eq_pow_val, hz7, Units.val_one]
  have hζne1 : ζ ≠ 1 := by
    intro h1
    have : z = 1 := Units.ext h1
    rw [this, orderOf_one] at hz_ord
    omega
  let xP : ZMod p → ZMod p := fun r => 4 * (r + r ^ 6 - 2)
  let yP : ZMod p → ZMod p := fun r => 4 * (r - r ^ 6) + 8 * (r ^ 3 - r ^ 4)
  have hPhi : ∀ r : ZMod p, r ^ 7 = 1 → r ≠ 1 →
      r ^ 6 + r ^ 5 + r ^ 4 + r ^ 3 + r ^ 2 + r + 1 = 0 := by
    intro r hr7 hr1
    have hfac : (r - 1) * (r ^ 6 + r ^ 5 + r ^ 4 + r ^ 3 + r ^ 2 + r + 1) = 0 := by
      linear_combination hr7
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hr1)
  have hEq : ∀ r : ZMod p, r ^ 7 = 1 → r ≠ 1 →
      (Wshort (21 : ZMod p) (112 : ZMod p)).Equation (xP r) (yP r) := by
    intro r hr7 hr1
    rw [Wshort_equation_iff]
    have hΦ := hPhi r hr7 hr1
    dsimp only [xP, yP]
    linear_combination
      (-64 * r ^ 12 + 64 * r ^ 11 - 192 * r ^ 7 + 256 * r ^ 6 - 128 * r ^ 5 +
        128 * r ^ 4 - 128 * r ^ 3 - 64 * r ^ 2 + 64 * r + 64) * hΦ
  have hYne : ∀ r : ZMod p, r ^ 7 = 1 → r ≠ 1 → yP r ≠ 0 := by
    intro r hr7 hr1 hy0
    have hΦ := hPhi r hr7 hr1
    have hr12 : (r ^ 2) ^ 6 = r ^ 5 := by
      calc (r ^ 2) ^ 6 = r ^ 7 * r ^ 5 := by ring
        _ = r ^ 5 := by rw [hr7, one_mul]
    have hr8 : (r ^ 2) ^ 4 = r := by
      calc (r ^ 2) ^ 4 = r ^ 7 * r := by ring
        _ = r := by rw [hr7, one_mul]
    have hr24 : (r ^ 4) ^ 6 = r ^ 3 := by
      calc (r ^ 4) ^ 6 = (r ^ 7) ^ 3 * r ^ 3 := by ring
        _ = r ^ 3 := by rw [hr7, one_pow, one_mul]
    have hr12' : (r ^ 4) ^ 3 = r ^ 5 := by
      calc (r ^ 4) ^ 3 = r ^ 7 * r ^ 5 := by ring
        _ = r ^ 5 := by rw [hr7, one_mul]
    have hr16 : (r ^ 4) ^ 4 = r ^ 2 := by
      calc (r ^ 4) ^ 4 = (r ^ 7) ^ 2 * r ^ 2 := by ring
        _ = r ^ 2 := by rw [hr7, one_pow, one_mul]
    have hprod3 : yP r * yP (r ^ 2) * yP (r ^ 4) =
        -(448 : ZMod p) * (2 * r ^ 4 + 2 * r ^ 2 + 2 * r + 1) := by
      dsimp only [yP]
      rw [hr12, hr8, hr24, hr12', hr16, show (r ^ 2) ^ 3 = r ^ 6 by ring]
      linear_combination
        (-256 * r ^ 11 + 256 * r ^ 10 - 320 * r ^ 9 + 1024 * r ^ 8 - 576 * r ^ 7 +
          320 * r ^ 6 - 1152 * r ^ 5 + 1152 * r ^ 4 - 896 * r ^ 3 + 448 * r + 448) * hΦ
    have hnorm : (yP r * yP (r ^ 2) * yP (r ^ 4)) ^ 2 = -(1404928 : ZMod p) := by
      rw [hprod3]
      linear_combination (802816 * r ^ 2 - 802816 * r + 1605632) * hΦ
    rw [hy0, zero_mul, zero_mul, zero_pow two_ne_zero] at hnorm
    have h0 : (1404928 : ZMod p) = 0 := by linear_combination hnorm
    have hfac : (1404928 : ZMod p) = (2 : ZMod p) ^ 12 * (7 : ZMod p) ^ 3 := by norm_num
    rw [hfac] at h0
    exact mul_ne_zero (pow_ne_zero 12 h2ne) (pow_ne_zero 3 h7ne) h0
  let mkP : ∀ r : ZMod p, r ^ 7 = 1 → r ≠ 1 → (Wshort (21 : ZMod p) (112 : ZMod p)).Point :=
    fun r hr7 hr1 => WeierstrassCurve.Affine.Point.mk (hEq r hr7 hr1)
  have hdouble : ∀ r : ZMod p, (hr7 : r ^ 7 = 1) → (hr1 : r ≠ 1) →
      (hr4_7 : (r ^ 4) ^ 7 = 1) → (hr4_1 : r ^ 4 ≠ 1) →
      mkP r hr7 hr1 + mkP r hr7 hr1 = mkP (r ^ 4) hr4_7 hr4_1 := by
    intro r hr7 hr1 hr4_7 hr4_1
    have hy0 := hYne r hr7 hr1
    have hyneg : yP r ≠ (Wshort (21 : ZMod p) (112 : ZMod p)).negY (xP r) (yP r) := by
      rw [Wshort_negY]; intro he; exact mul_ne_zero h2ne hy0 (by linear_combination he)
    simp only [mkP, WeierstrassCurve.Affine.Point.mk]
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyneg,
      WeierstrassCurve.Affine.Point.some.injEq]
    rw [Wshort_addX_tangent h2ne hy0, Wshort_addY_tangent h2ne hy0]
    have hΦ := hPhi r hr7 hr1
    have hr24 : (r ^ 4) ^ 6 = r ^ 3 := by
      calc (r ^ 4) ^ 6 = (r ^ 7) ^ 3 * r ^ 3 := by ring
        _ = r ^ 3 := by rw [hr7, one_pow, one_mul]
    have hr12' : (r ^ 4) ^ 3 = r ^ 5 := by
      calc (r ^ 4) ^ 3 = r ^ 7 * r ^ 5 := by ring
        _ = r ^ 5 := by rw [hr7, one_mul]
    have hr16 : (r ^ 4) ^ 4 = r ^ 2 := by
      calc (r ^ 4) ^ 4 = (r ^ 7) ^ 2 * r ^ 2 := by ring
        _ = r ^ 2 := by rw [hr7, one_pow, one_mul]
    have hX4 : ((3 * xP r ^ 2 + 2 * 21 * xP r + 112) / (2 * yP r)) ^ 2 - 21 - xP r - xP r =
        xP (r ^ 4) := by
      field_simp [h2ne, hy0]
      dsimp only [xP, yP]
      rw [hr24]
      linear_combination
        (2304 * r ^ 18 - 2304 * r ^ 17 + 9216 * r ^ 13 - 12032 * r ^ 12 + 5120 * r ^ 11 -
          4608 * r ^ 10 + 4096 * r ^ 9 + 8960 * r ^ 8 - 13056 * r ^ 7 + 7168 * r ^ 6 -
          6144 * r ^ 5 + 5888 * r ^ 4 - 512 * r ^ 3 - 3840 * r ^ 2 + 512 * r + 1024) * hΦ
    refine ⟨hX4, ?_⟩
    rw [hX4]
    field_simp [h2ne, hy0]
    dsimp only [xP, yP]
    rw [hr24, hr12', hr16]
    linear_combination
      -(-192 * r ^ 12 + 192 * r ^ 11 + 192 * r ^ 10 - 192 * r ^ 8 - 576 * r ^ 7 +
        704 * r ^ 6 + 256 * r ^ 4 - 512 * r ^ 3 + 128 * r) * hΦ
  have hζ4_7 : (ζ ^ 4) ^ 7 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ7, one_pow]
  have hζ4_1 : ζ ^ 4 ≠ 1 := by
    intro h; apply hζne1
    have h8a : ζ ^ 8 = (ζ ^ 4) ^ 2 := by ring
    have h8b : ζ ^ 8 = ζ := by
      calc ζ ^ 8 = ζ ^ 7 * ζ := by ring
        _ = ζ := by rw [hζ7, one_mul]
    rw [← h8b, h8a, h, one_pow]
  have hζ2_7 : (ζ ^ 2) ^ 7 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ7, one_pow]
  have hζ2_1 : ζ ^ 2 ≠ 1 := by
    intro h; apply hζ4_1
    calc ζ ^ 4 = (ζ ^ 2) ^ 2 := by ring
      _ = 1 := by rw [h, one_pow]
  have h1 : mkP ζ hζ7 hζne1 + mkP ζ hζ7 hζne1 = mkP (ζ ^ 4) hζ4_7 hζ4_1 :=
    hdouble ζ hζ7 hζne1 hζ4_7 hζ4_1
  have h16 : (ζ ^ 4) ^ 4 = ζ ^ 2 := by
    calc (ζ ^ 4) ^ 4 = (ζ ^ 7) ^ 2 * ζ ^ 2 := by ring
      _ = ζ ^ 2 := by rw [hζ7, one_pow, one_mul]
  have h8 : (ζ ^ 2) ^ 4 = ζ := by
    calc (ζ ^ 2) ^ 4 = ζ ^ 7 * ζ := by ring
      _ = ζ := by rw [hζ7, one_mul]
  have h2 : mkP (ζ ^ 4) hζ4_7 hζ4_1 + mkP (ζ ^ 4) hζ4_7 hζ4_1 = mkP (ζ ^ 2) hζ2_7 hζ2_1 := by
    have := hdouble (ζ ^ 4) hζ4_7 hζ4_1 (by rw [h16]; exact hζ2_7) (by rw [h16]; exact hζ2_1)
    convert this using 1
    simp only [mkP, h16]
  have h3 : mkP (ζ ^ 2) hζ2_7 hζ2_1 + mkP (ζ ^ 2) hζ2_7 hζ2_1 = mkP ζ hζ7 hζne1 := by
    have := hdouble (ζ ^ 2) hζ2_7 hζ2_1 (by rw [h8]; exact hζ7) (by rw [h8]; exact hζne1)
    convert this using 1
    simp only [mkP, h8]
  set P₀ := mkP ζ hζ7 hζne1
  have h8P : 8 • P₀ = P₀ := by
    calc
      8 • P₀ = ((P₀ + P₀) + (P₀ + P₀)) + ((P₀ + P₀) + (P₀ + P₀)) := by
        simp only [show (8 : ℕ) = 2 + 2 + (2 + 2) by rfl, add_nsmul, two_smul]
      _ = mkP (ζ ^ 2) hζ2_7 hζ2_1 + mkP (ζ ^ 2) hζ2_7 hζ2_1 := by rw [h1, h2]
      _ = P₀ := h3
  have h7P : 7 • P₀ = 0 := by
    have : 7 • P₀ + P₀ = 0 + P₀ := by
      rw [← succ_nsmul, h8P, zero_add]
    exact add_right_cancel this
  have hP0_ne : P₀ ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _
  have hord : addOrderOf P₀ = 7 := addOrderOf_eq_prime h7P hP0_ne
  rw [← hord]
  exact addOrderOf_dvd_card (x := P₀)

/-! ### CM endomorphism on E1 for p % 7 ∈ {1, 2, 4} -/

private lemma card_WE_mod_seven {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p)
    (hmod7 : p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4)
    (hW : (Wshort (21 : ZMod p) (112 : ZMod p)).IsElliptic)
    [Fintype (Wshort (21 : ZMod p) (112 : ZMod p)).Point] :
    𝒵            (Wshort (21 : ZMod p) (112 : ZMod p)).Point % 7 = 0 ∨
    𝒵            (Wshort (21 : ZMod p) (112 : ZMod p)).Point % 7 = 1 ∨
    𝒵            (Wshort (21 : ZMod p) (112 : ZMod p)).Point % 7 = 2 ∨
    𝒵            (Wshort (21 : ZMod p) (112 : ZMod p)).Point % 7 = 4 := by
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := (𝒰                        2 p).mp (by exact_mod_cast h0)
    have := (𝒻                          hp 𝔔            ).mp this
    omega
  have h4ne : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = (2 : ZMod p) ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero 2 h2ne
  have h8ne : (8 : ZMod p) ≠ 0 := by
    have : (8 : ZMod p) = (2 : ZMod p) ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero 3 h2ne
  have h16ne : (16 : ZMod p) ≠ 0 := by
    have : (16 : ZMod p) = (2 : ZMod p) ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h2ne
  have h7ne : (7 : ZMod p) ≠ 0 := by
    intro h0
    have := (𝒰                        7 p).mp (by exact_mod_cast h0)
    have := (𝒻                          hp (by decide : 𝔍         7)).mp this
    omega
  have hs_ex : ∃ s : ZMod p, s ^ 2 = -7 := by
    have hpow := neg_seven_pow_half_eq_one hp11 hmod7
    have hdiv : p / 2 = (p - 1) / 2 := by
      have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
      omega
    have hleg : legendreSym p (-7 : ℤ) = 1 := by
      have hcast : (legendreSym p (-7 : ℤ) : ZMod p) = 1 := by
        rw [legendreSym.eq_pow, hdiv]; simpa using hpow
      rcases legendreSym_trichotomy (p := p) (-7) with h | h | h
      · rw [h, Int.cast_zero] at hcast; exact absurd hcast.symm one_ne_zero
      · exact h
      · rw [h, 𝔰           , 𝔯           ] at hcast
        exfalso; exact h2ne (by linear_combination -hcast)
    have hne0 : ((-7 : ℤ) : ZMod p) ≠ 0 := by simpa using neg_ne_zero.mpr h7ne
    obtain ⟨s, hs⟩ := (legendreSym.eq_one_iff p hne0).mp hleg
    exact ⟨s, by rw [sq, ← hs]; simp⟩
  obtain ⟨s, hs⟩ := hs_ex
  have hs0 : s ^ 2 + 7 = 0 := by linear_combination hs
  obtain ⟨inv2, h2inv2⟩ : ∃ t : ZMod p, 2 * t = 1 := ⟨(2 : ZMod p)⁻¹, mul_inv_cancel₀ h2ne⟩
  set w : ZMod p := (1 + s) * inv2
  set a : ZMod p := (-21 + 3 * s) * inv2
  set b : ZMod p := (-7 - 21 * s) * inv2
  set β : ZMod p := (-7 - 3 * s) * inv2
  set r₁ : ZMod p := (-21 + s) * inv2
  have h2w : 2 * w = 1 + s := by dsimp only [w]; linear_combination (1 + s) * h2inv2
  have h2a : 2 * a = -21 + 3 * s := by dsimp only [a]; linear_combination (-21 + 3 * s) * h2inv2
  have h2b : 2 * b = -7 - 21 * s := by dsimp only [b]; linear_combination (-7 - 21 * s) * h2inv2
  have h2β : 2 * β = -7 - 3 * s := by dsimp only [β]; linear_combination (-7 - 3 * s) * h2inv2
  have h2r₁ : 2 * r₁ = -21 + s := by dsimp only [r₁]; linear_combination (-21 + s) * h2inv2
  have h2w2 : 2 * w ^ 2 = -3 + s := by
    apply mul_left_cancel₀ h2ne
    linear_combination (s + 2 * w + 1) * h2w + hs0
  have h2w3 : 2 * w ^ 3 = -5 - s := by
    apply mul_left_cancel₀ h4ne
    linear_combination (s ^ 2 + 2 * s * w + 2 * s + 4 * w ^ 2 + 2 * w + 1) * h2w + (s + 3) * hs0
  have hw_ne : w ≠ 0 := by
    intro h0
    have : 2 * w * (1 - s) = 8 := by linear_combination (1 - s) * h2w - hs0
    rw [h0, mul_zero, zero_mul] at this
    exact h8ne this.symm
  have hw2_ne : w ^ 2 ≠ 0 := pow_ne_zero 2 hw_ne
  have hw3_ne : w ^ 3 ≠ 0 := pow_ne_zero 3 hw_ne
  have hb_ne : b ≠ 0 := by
    intro h0
    have hmul : 2 * b * (-1 + 3 * s) = 448 := by linear_combination (-1 + 3 * s) * h2b - 63 * hs0
    rw [h0, mul_zero, zero_mul] at hmul
    have h448 : (448 : ZMod p) = (2 : ZMod p) ^ 6 * 7 := by norm_num
    rw [h448] at hmul
    exact mul_ne_zero (pow_ne_zero 6 h2ne) h7ne hmul.symm
  have h2d : 2 * (a ^ 2 - 4 * b) = 217 + 21 * s := by
    apply mul_left_cancel₀ h2ne
    linear_combination (2 * a - 21 + 3 * s) * h2a - 8 * h2b + 9 * hs0
  have hd_ne : a ^ 2 - 4 * b ≠ 0 := by
    intro h0
    have hnorm : 2 * (a ^ 2 - 4 * b) * (31 - 3 * s) = 7 * 1024 := by
      linear_combination (31 - 3 * s) * h2d - 63 * hs0
    rw [h0, mul_zero, zero_mul] at hnorm
    have : (7 : ZMod p) * 1024 = 7 * (2 : ZMod p) ^ 10 := by norm_num
    rw [this] at hnorm
    exact mul_ne_zero h7ne (pow_ne_zero 10 h2ne) hnorm.symm
  have hd2_ne : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
    have : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = 16 * b := by ring
    rw [this]; exact mul_ne_zero h16ne hb_ne
  have hW1 : (Wshort a b).IsElliptic := Wshort_isElliptic h2ne hb_ne hd_ne
  have hW2 : (Wshort (-2 * a) (a ^ 2 - 4 * b)).IsElliptic := velu2_isElliptic_target h2ne hb_ne hd_ne
  have hW3 : (Wshort (-2 * (-2 * a)) ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b))).IsElliptic :=
    velu2_isElliptic_target h2ne hd_ne hd2_ne
  have := hW
  have := hW1
  have := hW2
  have := hW3
  have htrans2 : (21 : ZMod p) + 3 * r₁ = 1 ^ 2 * a := by
    apply mul_left_cancel₀ h2ne
    linear_combination 3 * h2r₁ - h2a
  have htrans4 : 3 * r₁ ^ 2 + 2 * 21 * r₁ + 112 = 1 ^ 4 * b := by
    apply mul_left_cancel₀ h4ne
    linear_combination (6 * r₁ + 3 * s + 21) * h2r₁ - 2 * h2b + 3 * hs0
  have htrans6 : r₁ ^ 3 + 21 * r₁ ^ 2 + 112 * r₁ = 0 := by
    apply mul_left_cancel₀ h8ne
    have hr1_quad : (2 * r₁) ^ 2 + 42 * (2 * r₁) + 448 = 0 := by
      linear_combination (2 * r₁ + 21 + s) * h2r₁ + hs0
    linear_combination 2 * r₁ * hr1_quad
  let transE : (Wshort (21 : ZMod p) (112 : ZMod p)).Point ≃+ (Wshort a b).Point :=
    Wshort_iso (u := 1) (β := r₁) one_ne_zero hW hW1 htrans2 htrans4 htrans6
  let : Fintype (Wshort a b).Point := 𝕒               _ transE.toEquiv
  suffices hE1 :
      𝒵            (Wshort a b).Point % 7 = 0 ∨
      𝒵            (Wshort a b).Point % 7 = 1 ∨
      𝒵            (Wshort a b).Point % 7 = 2 ∨
      𝒵            (Wshort a b).Point % 7 = 4 by
    rwa [𝓶                  transE.toEquiv]
  have hτ2 : -2 * a + 3 * β = w ^ 2 * a := by
    apply mul_left_cancel₀ h4ne
    linear_combination (-2 * w ^ 2 - 4) * h2a + 6 * h2β + (21 - 3 * s) * h2w2 - 3 * hs0
  have hτ4 : 3 * β ^ 2 + 2 * (-2 * a) * β + (a ^ 2 - 4 * b) = w ^ 4 * b := by
    apply mul_left_cancel₀ h8ne
    linear_combination
      (-16 * a + 12 * β - 18 * s - 42) * h2β + (24 * s + 56) * h2a + 4 * h2d +
      (-2 * b * s - 4 * b * w ^ 2 + 6 * b) * h2w2 + (-s ^ 2 + 6 * s - 9) * h2b +
      (21 * s + 7) * hs0
  have hτ6 : β ^ 3 + -2 * a * β ^ 2 + (a ^ 2 - 4 * b) * β = 0 := by
    apply mul_left_cancel₀ h8ne
    linear_combination
      (-8 * a * β + 12 * a * s + 28 * a + 4 * β ^ 2 - 6 * β * s - 14 * β +
        4 * (a ^ 2 - 4 * b) + 9 * s ^ 2 + 42 * s + 49) * h2β +
      (-18 * s ^ 2 - 84 * s - 98) * h2a + (-6 * s - 14) * h2d + (-81 * s - 189) * hs0
  let τ : (Wshort (-2 * a) (a ^ 2 - 4 * b)).Point ≃+ (Wshort a b).Point :=
    Wshort_iso (u := w) (β := β) hw_ne hW2 hW1 hτ2 hτ4 hτ6
  let scale4 : (Wshort (-2 * (-2 * a)) ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b))).Point ≃+
      (Wshort a b).Point :=
    Wshort_iso (u := 2) (β := 0) h2ne hW3 hW1 (by ring) (by ring) (by ring)
  let ι := velu2 h2ne hb_ne hd_ne
  let ι₂ := velu2 h2ne hd_ne hd2_ne
  let φ : (Wshort a b).Point →+ (Wshort a b).Point := τ.toAddMonoidHom.comp ι
  let φbar : (Wshort a b).Point →+ (Wshort a b).Point :=
    (scale4.toAddMonoidHom.comp ι₂).comp τ.symm.toAddMonoidHom
  have hcomp : ∀ P : (Wshort a b).Point, φbar (φ P) = 2 • P := by
    intro P
    change scale4 (ι₂ (τ.symm (τ (ι P)))) = 2 • P
    rw [τ.symm_apply_apply]
    exact dual_velu2_comp h2ne hb_ne hd_ne hd2_ne hW1 hW3 P
  -- Clean evaluation helpers for φ and φbar on affine points
  have hφ_ne : ∀ {X Y : ZMod p} (hP : (Wshort a b).Nonsingular X Y) (hX0 : X ≠ 0),
      ∃ h', φ (.some X Y hP) =
        WeierstrassCurve.Affine.Point.some ((X + a + b / X - β) / w ^ 2)
          (Y * (1 - b / X ^ 2) / w ^ 3) h' := by
    intro X Y hP hX0
    have h1 := velu2_apply_some_ne h2ne hb_ne hd_ne hP hX0
    have h2eq := Wshort_iso_eq_fwd hw_ne hτ2 hτ4 hτ6
      ((Wshort_equation_iff _ _ _ _).mpr (velu2_eq hX0 ((Wshort_equation_iff _ _ _ _).mp hP.1)))
    refine ⟨WeierstrassCurve.Affine.equation_iff_nonsingular.mp h2eq, ?_⟩
    change τ (ι (.some X Y hP)) = _
    rw [h1]
    simp only [WeierstrassCurve.Affine.Point.mk]
    exact Wshort_iso_apply_some hw_ne hW2 hW1 hτ2 hτ4 hτ6 _
  have hφbar_ne : ∀ {X Y : ZMod p} (hP : (Wshort a b).Nonsingular X Y)
      (hU0 : w ^ 2 * X + β ≠ 0),
      ∃ h', φbar (.some X Y hP) =
        WeierstrassCurve.Affine.Point.some
          (((w ^ 2 * X + β) + -2 * a + (a ^ 2 - 4 * b) / (w ^ 2 * X + β) - 0) / 2 ^ 2)
          ((w ^ 3 * Y) * (1 - (a ^ 2 - 4 * b) / (w ^ 2 * X + β) ^ 2) / 2 ^ 3) h' := by
    intro X Y hP hU0
    have hbwd := Wshort_iso_eq_bwd hτ2 hτ4 hτ6 hP.1
    have hv := (Wshort_equation_iff _ _ _ _).mpr
      (velu2_eq hU0 ((Wshort_equation_iff _ _ _ _).mp hbwd))
    have hfin := Wshort_iso_eq_fwd (a := a) (b := b) (u := 2) (β := 0) h2ne (by ring) (by ring) (by ring) hv
    refine ⟨WeierstrassCurve.Affine.equation_iff_nonsingular.mp hfin, ?_⟩
    change scale4 (ι₂ (τ.symm (.some X Y hP))) = _
    rw [Wshort_iso_symm_apply_some hw_ne hW2 hW1 hτ2 hτ4 hτ6 hP]
    simp only [WeierstrassCurve.Affine.Point.mk]
    rw [velu2_apply_some_ne h2ne hd_ne hd2_ne _ hU0]
    simp only [WeierstrassCurve.Affine.Point.mk]
    exact Wshort_iso_apply_some h2ne hW3 hW1 _ _ _ _
  have hsum : ∀ P : (Wshort a b).Point, φ P + φbar P = P := by
    intro P
    suffices h : φ P + (-P) = -φbar P by
      calc φ P + φbar P = (φ P + (-P) + φbar P) + P := by abel
        _ = (-φbar P + φbar P) + P := by rw [h]
        _ = P := by abel
    rcases P with _ | ⟨X, Y, hP⟩
    · rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero, map_zero, neg_zero, add_zero]
    have hPeq := (Wshort_equation_iff a b X Y).mp hP.1
    have hPeq2 : 2 * Y ^ 2 = 2 * X ^ 3 + (-21 + 3 * s) * X ^ 2 + (-7 - 21 * s) * X := by
      linear_combination 2 * hPeq + X ^ 2 * h2a + X * h2b
    have hU0_eq : w ^ 2 * X + β = w ^ 2 * (X + s) := by
      apply mul_left_cancel₀ h2ne
      linear_combination -s * h2w2 + h2β - hs0
    by_cases hX0 : X = 0
    · subst hX0
      have hY0 : Y = 0 := sq_eq_zero_iff.mp (by linear_combination hPeq)
      subst hY0
      have hφ0 : φ (WeierstrassCurve.Affine.Point.some 0 0 hP) = 0 := by
        change τ (ι (.some 0 0 hP)) = 0
        rw [velu2_apply_some_zero h2ne hb_ne hd_ne hP rfl, map_zero]
      rw [hφ0, zero_add]
      have hβ_ne : β ≠ 0 := by
        intro h0
        have : 2 * β * (-7 + 3 * s) = 112 := by linear_combination (-7 + 3 * s) * h2β - 9 * hs0
        rw [h0, mul_zero, zero_mul] at this
        have h112 : (112 : ZMod p) = (2 : ZMod p) ^ 4 * 7 := by norm_num
        rw [h112] at this
        exact mul_ne_zero (pow_ne_zero 4 h2ne) h7ne this.symm
      have hU0_0 : w ^ 2 * 0 + β = β := by ring
      have hU0_0_ne : w ^ 2 * 0 + β ≠ 0 := by rw [hU0_0]; exact hβ_ne
      obtain ⟨h', hfb⟩ := hφbar_ne hP hU0_0_ne
      rw [hfb]
      simp only [WeierstrassCurve.Affine.Point.neg_some,
        WeierstrassCurve.Affine.Point.some.injEq, Wshort_negY]
      constructor
      · rw [hU0_0, sub_zero, show (2 : ZMod p) ^ 2 = 4 by norm_num]
        field_simp [h4ne, hβ_ne]
        apply mul_left_cancel₀ h4ne
        linear_combination -((-4 * a + 2 * β - 3 * s - 7) * h2β + (6 * s + 14) * h2a +
          2 * h2d + 27 * hs0)
      · ring
    by_cases hXs : X = -s
    · subst hXs
      have hY0 : Y = 0 := sq_eq_zero_iff.mp (by
        have h2Y2 : 2 * Y ^ 2 = 0 := by
          linear_combination 2 * hPeq + s ^ 2 * h2a - s * h2b + s * hs0
        exact (mul_eq_zero.mp h2Y2).resolve_left h2ne)
      subst hY0
      have hU0_0 : w ^ 2 * (-s) + β = 0 := by rw [hU0_eq]; ring
      have hφbar0 : φbar (WeierstrassCurve.Affine.Point.some (-s) 0 hP) = 0 := by
        change scale4 (ι₂ (τ.symm (.some (-s) 0 hP))) = 0
        rw [Wshort_iso_symm_apply_some hw_ne hW2 hW1 hτ2 hτ4 hτ6 hP]
        simp only [WeierstrassCurve.Affine.Point.mk]
        rw [velu2_apply_some_zero h2ne hd_ne hd2_ne _ hU0_0, map_zero]
      rw [hφbar0, neg_zero]
      obtain ⟨h', hf⟩ := hφ_ne hP hX0
      have hφs : φ (WeierstrassCurve.Affine.Point.some (-s) 0 hP) =
          WeierstrassCurve.Affine.Point.some (-s) 0 hP := by
        rw [hf, WeierstrassCurve.Affine.Point.some.injEq]
        constructor
        · have hs_ne : s ≠ 0 := neg_ne_zero.mp hX0
          field_simp [hs_ne, hw2_ne]
          apply mul_left_cancel₀ h2ne
          linear_combination -(-s * h2a + h2b + s * h2β - s ^ 2 * h2w2 + (-s - 1) * hs0)
        · ring
      rw [hφs, add_neg_cancel]
    by_cases hX4 : X = (7 + s) * inv2
    · have h2X : 2 * X = 7 + s := by rw [hX4]; linear_combination (7 + s) * h2inv2
      have hY2_val : Y ^ 2 = -98 - 42 * s := by
        apply mul_left_cancel₀ h16ne
        have h8f : 8 * (2 * X ^ 3 + (-21 + 3 * s) * X ^ 2 + (-7 - 21 * s) * X -
            2 * (-98 - 42 * s)) = 0 := by
          linear_combination (8 * X ^ 2 + 16 * X * s - 56 * X + 8 * s ^ 2 - 56 * s - 224) * h2X +
            8 * s * hs0
        linear_combination 8 * hPeq2 + h8f
      have hYne : Y ≠ 0 := by
        intro hY0; rw [hY0, zero_pow two_ne_zero] at hY2_val
        have h0 : -98 - 42 * s = 0 := hY2_val.symm
        have hnorm : (-98 - 42 * s) * (-98 + 42 * s) = (7 : ZMod p) ^ 3 * (2 : ZMod p) ^ 6 := by
          linear_combination -1764 * hs0
        rw [h0, zero_mul] at hnorm
        exact mul_ne_zero (pow_ne_zero 3 h7ne) (pow_ne_zero 6 h2ne) hnorm.symm
      obtain ⟨h', hf⟩ := hφ_ne hP hX0
      have hφ_negP : φ (WeierstrassCurve.Affine.Point.some X Y hP) =
          -WeierstrassCurve.Affine.Point.some X Y hP := by
        rw [hf, WeierstrassCurve.Affine.Point.neg_some,
          WeierstrassCurve.Affine.Point.some.injEq, Wshort_negY]
        constructor
        · field_simp [hX0, hw2_ne]
          apply mul_left_cancel₀ h8ne
          linear_combination
            2 * (-2 * X * w ^ 2 + 2 * X + 2 * a - 2 * β - s * w ^ 2 + s - 7 * w ^ 2 + 7) * h2X +
            2 * (s + 7) * h2a + 4 * h2b + 2 * (-s - 7) * h2β +
            (-s ^ 2 - 14 * s - 49) * h2w2 + (3 - s) * hs0
        · have hfac : (1 - b / X ^ 2) / w ^ 3 = -1 := by
            field_simp [hX0, hw3_ne]
            apply mul_left_cancel₀ h8ne
            linear_combination
              2 * (2 * X * w ^ 3 + 2 * X + s * w ^ 3 + s + 7 * w ^ 3 + 7) * h2X -
              4 * h2b + (s ^ 2 + 14 * s + 49) * h2w3 + (-s - 17) * hs0
          rw [mul_div_assoc, hfac]; ring
      rw [hφ_negP]
      have hU0_ne : w ^ 2 * X + β ≠ 0 := by
        rw [hU0_eq]; exact mul_ne_zero hw2_ne (fun h => hXs (eq_neg_of_add_eq_zero_left h))
      obtain ⟨h'', hfb⟩ := hφbar_ne hP hU0_ne
      rw [hfb]
      have hnegY : -Y ≠ (Wshort a b).negY X (-Y) := by
        rw [Wshort_negY, neg_neg]; intro he
        exact mul_ne_zero h2ne hYne (by linear_combination -he)
      simp only [WeierstrassCurve.Affine.Point.neg_some, Wshort_negY]
      rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hnegY,
        WeierstrassCurve.Affine.Point.some.injEq]
      rw [Wshort_addX_tangent h2ne (neg_ne_zero.mpr hYne),
        Wshort_addY_tangent h2ne (neg_ne_zero.mpr hYne)]
      have h3X : 3 * X ^ 2 + 2 * a * X + b = -56 := by
        apply mul_left_cancel₀ h4ne
        linear_combination
          (3 * (2 * X + 7 + s) + 2 * (2 * a)) * h2X + 2 * (7 + s) * h2a + 2 * h2b + 9 * hs0
      have hX2_eq : ((3 * X ^ 2 + 2 * a * X + b) / (2 * -Y)) ^ 2 - a - X - X = -s := by
        rw [h3X]
        field_simp [h2ne, h4ne, hYne]
        apply mul_left_cancel₀ h2ne
        linear_combination
          (-4 * (2 * a + 4 * X - 2 * s)) * hY2_val +
          (-4 * (-98 - 42 * s)) * (h2a + 2 * h2X) +
          504 * hs0
      have hU0_val : 2 * (w ^ 2 * X + β) = -21 - s := by
        rw [hU0_eq]
        apply mul_left_cancel₀ h2ne
        linear_combination (2 * X + 2 * s) * h2w2 + (-3 + s) * h2X + 3 * hs0
      have hx2_eq : (w ^ 2 * X + β + -2 * a + (a ^ 2 - 4 * b) / (w ^ 2 * X + β) - 0) / 2 ^ 2 = -s := by
        rw [sub_zero, show (2 : ZMod p) ^ 2 = 4 by norm_num]
        field_simp [h4ne, hU0_ne]
        apply mul_left_cancel₀ h4ne
        linear_combination
          (2 * (w ^ 2 * X + β) + (-21 - s) - 2 * (2 * a) + 8 * s) * hU0_val -
          2 * (-21 - s) * h2a + 2 * h2d - hs0
      constructor
      · rw [hX2_eq, hx2_eq]
      · rw [hX2_eq, h3X]
        have hY_lhs : -((-56 / (2 * -Y)) * (-s - X) + -Y) = 0 := by
          field_simp [h2ne, hYne]
          apply mul_left_cancel₀ h2ne
          linear_combination 4 * hY2_val + 56 * h2X
        have hY_rhs : -(w ^ 3 * Y * (1 - (a ^ 2 - 4 * b) / (w ^ 2 * X + β) ^ 2) / 2 ^ 3) = 0 := by
          have hnum0 : (w ^ 2 * X + β) ^ 2 - (a ^ 2 - 4 * b) = 0 := by
            apply mul_left_cancel₀ h4ne
            linear_combination (2 * (w ^ 2 * X + β) + (-21 - s)) * hU0_val - 2 * h2d + hs0
          have h10 : 1 - (a ^ 2 - 4 * b) / (w ^ 2 * X + β) ^ 2 = 0 := by
            field_simp [hU0_ne]; linear_combination hnum0
          rw [h10]; ring
        rw [hY_lhs, hY_rhs]
    -- Generic case: X ≠ 0, X ≠ -s, X ≠ (7 + s) * inv2
    have hXs_ne : X + s ≠ 0 := fun h => hXs (eq_neg_of_add_eq_zero_left h)
    have hU0_ne : w ^ 2 * X + β ≠ 0 := by
      rw [hU0_eq]; exact mul_ne_zero hw2_ne hXs_ne
    set nx1 : ZMod p := (-s - 3) * X ^ 2 + (-2 * s + 42) * X + (35 * s - 63)
    set ny1 : ZMod p := (s - 5) * X ^ 2 - 49 * s - 91
    set nx2 : ZMod p := (s - 3) * X ^ 2 + (-12 * s + 28) * X
    set ny2 : ZMod p := (-s - 5) * X ^ 2 + (-10 * s + 14) * X + (56 * s - 56)
    have hx1_eq : (X + a + b / X - β) / w ^ 2 = nx1 / (8 * X) := by
      field_simp [hX0, hw2_ne, h8ne]
      apply mul_left_cancel₀ h2ne
      dsimp only [nx1]
      linear_combination
        8 * X * h2a + 8 * h2b - 8 * X * h2β -
        ((-s - 3) * X ^ 2 + (-2 * s + 42) * X + (35 * s - 63)) * h2w2 +
        (X ^ 2 + 2 * X - 35) * hs0
    have hy1_eq : Y * (1 - b / X ^ 2) / w ^ 3 = Y * ny1 / (16 * X ^ 2) := by
      field_simp [hX0, hw3_ne, h16ne]
      apply mul_left_cancel₀ h2ne
      dsimp only [ny1]
      linear_combination
        -16 * Y * h2b - Y * ((s - 5) * X ^ 2 - 49 * s - 91) * h2w3 +
        Y * (X ^ 2 - 49) * hs0
    have hx2_eq : (w ^ 2 * X + β + -2 * a + (a ^ 2 - 4 * b) / (w ^ 2 * X + β) - 0) / 2 ^ 2 =
        nx2 / (8 * (X + s)) := by
      rw [sub_zero, hU0_eq]
      have hden : 8 * (X + s) * w ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero h8ne hXs_ne) hw2_ne
      apply mul_left_cancel₀ hden
      have hstep : 8 * (X + s) * w ^ 2 *
            ((w ^ 2 * (X + s) + -2 * a + (a ^ 2 - 4 * b) / (w ^ 2 * (X + s))) / 2 ^ 2 -
              nx2 / (8 * (X + s))) =
          2 * (X + s) ^ 2 * (w ^ 2) ^ 2 - 4 * (X + s) * a * w ^ 2 + 2 * (a ^ 2 - 4 * b) -
            nx2 * w ^ 2 := by
        field_simp [h2ne, h4ne, h8ne, hw2_ne, hXs_ne]; ring
      have hzero : 2 * (X + s) ^ 2 * (w ^ 2) ^ 2 - 4 * (X + s) * a * w ^ 2 +
          2 * (a ^ 2 - 4 * b) - nx2 * w ^ 2 = 0 := by
        apply mul_left_cancel₀ h4ne
        dsimp only [nx2]
        linear_combination
          (4 * X ^ 2 * w ^ 2 - 8 * X * a + 4 * X * s ^ 2 + 8 * X * s * w ^ 2 + 12 * X * s -
            56 * X - 8 * a * s + 2 * s ^ 3 + 4 * s ^ 2 * w ^ 2 - 6 * s ^ 2) * h2w2 +
          (-4 * X * s + 12 * X - 4 * s ^ 2 + 12 * s) * h2a +
          4 * h2d + (-12 * X + 2 * s ^ 2 + s * (4 * X - 24) + 124) * hs0
      have hsub0 : 8 * (X + s) * w ^ 2 *
          ((w ^ 2 * (X + s) + -2 * a + (a ^ 2 - 4 * b) / (w ^ 2 * (X + s))) / 2 ^ 2 -
            nx2 / (8 * (X + s))) = 0 := by rw [hstep, hzero]
      linear_combination hsub0
    have hy2_eq : w ^ 3 * Y * (1 - (a ^ 2 - 4 * b) / (w ^ 2 * X + β) ^ 2) / 2 ^ 3 =
        Y * ny2 / (16 * (X + s) ^ 2) := by
      rw [hU0_eq]
      have hden : 16 * (X + s) ^ 2 * (w ^ 2) ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero h16ne (pow_ne_zero 2 hXs_ne)) (pow_ne_zero 2 hw2_ne)
      apply mul_left_cancel₀ hden
      have hstep : 16 * (X + s) ^ 2 * (w ^ 2) ^ 2 *
            (w ^ 3 * Y * (1 - (a ^ 2 - 4 * b) / (w ^ 2 * (X + s)) ^ 2) / 2 ^ 3 -
              Y * ny2 / (16 * (X + s) ^ 2)) =
          Y * (2 * (X + s) ^ 2 * (w ^ 2) ^ 2 * w ^ 3 - 2 * w ^ 3 * (a ^ 2 - 4 * b) -
            ny2 * (w ^ 2) ^ 2) := by
        field_simp [h2ne, h8ne, h16ne, hw2_ne, hXs_ne]; ring
      have hzero : 2 * (X + s) ^ 2 * (w ^ 2) ^ 2 * w ^ 3 - 2 * w ^ 3 * (a ^ 2 - 4 * b) -
          ny2 * (w ^ 2) ^ 2 = 0 := by
        apply mul_left_cancel₀ h8ne
        dsimp only [ny2]
        linear_combination
          (2 * X ^ 2 * s ^ 2 + 4 * X ^ 2 * s * w ^ 2 + 4 * X ^ 2 * s * w ^ 3 + 4 * X ^ 2 * s +
            8 * X ^ 2 * w ^ 2 * w ^ 3 + 20 * X ^ 2 * w ^ 2 - 12 * X ^ 2 * w ^ 3 - 30 * X ^ 2 +
            8 * X * s ^ 2 * w ^ 3 + 20 * X * s ^ 2 + 16 * X * s * w ^ 2 * w ^ 3 +
            40 * X * s * w ^ 2 - 24 * X * s * w ^ 3 - 88 * X * s - 56 * X * w ^ 2 + 84 * X +
            4 * s ^ 3 * w ^ 3 + 8 * s ^ 2 * w ^ 2 * w ^ 3 - 12 * s ^ 2 * w ^ 3 - 112 * s ^ 2 -
            224 * s * w ^ 2 + 448 * s + 224 * w ^ 2 - 336) * h2w2 +
          (2 * X ^ 2 * s ^ 2 - 12 * X ^ 2 * s + 18 * X ^ 2 + 4 * X * s ^ 3 - 24 * X * s ^ 2 +
            36 * X * s - 8 * (a ^ 2 - 4 * b) + 2 * s ^ 4 - 12 * s ^ 3 + 18 * s ^ 2) * h2w3 +
          (4 * s + 20) * h2d +
          (-36 * X - 2 * s ^ 3 + s ^ 2 * (2 - 4 * X) + s * (24 * X - 56) + 764) * hs0
      have hsub0 : 16 * (X + s) ^ 2 * (w ^ 2) ^ 2 *
          (w ^ 3 * Y * (1 - (a ^ 2 - 4 * b) / (w ^ 2 * (X + s)) ^ 2) / 2 ^ 3 -
            Y * ny2 / (16 * (X + s) ^ 2)) = 0 := by rw [hstep, hzero, mul_zero]
      linear_combination hsub0
    set dx : ZMod p := nx1 - 8 * X ^ 2
    set dy : ZMod p := ny1 + 16 * X ^ 2
    have hdx_ne : dx ≠ 0 := by
      intro hdx0
      have hmul : (-s - 11) * (X + s) * (2 * X - 7 - s) = 0 := by
        dsimp only [dx, nx1] at hdx0
        linear_combination 2 * hdx0 - (X - s - 18) * hs0
      have h11 : -s - 11 ≠ 0 := by
        intro h0
        have : (-s - 11) * (s - 11) = 128 := by linear_combination -hs0
        rw [h0, zero_mul] at this
        have h128 : (128 : ZMod p) = (2 : ZMod p) ^ 7 := by norm_num
        rw [h128] at this
        exact pow_ne_zero 7 h2ne this.symm
      rcases mul_eq_zero.mp hmul with h1 | h2
      · rcases mul_eq_zero.mp h1 with h1a | h1b
        · exact h11 h1a
        · exact hXs_ne h1b
      · apply hX4
        apply mul_left_cancel₀ h2ne
        linear_combination h2 - (7 + s) * h2inv2
    have hx1_ne_X : (X + a + b / X - β) / w ^ 2 ≠ X := by
      rw [hx1_eq]
      intro h
      apply hdx_ne
      dsimp only [dx]
      have := congr_arg (· * (8 * X)) h
      field_simp [h8ne, hX0] at this
      linear_combination this
    obtain ⟨h', hf⟩ := hφ_ne hP hX0
    obtain ⟨h'', hfb⟩ := hφbar_ne hP hU0_ne
    rw [hf, hfb]
    simp only [WeierstrassCurve.Affine.Point.neg_some]
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx1_ne_X,
      WeierstrassCurve.Affine.Point.some.injEq]
    rw [Wshort_addX_secant hx1_ne_X, Wshort_addY_secant hx1_ne_X, Wshort_negY, Wshort_negY]
    rw [hx1_eq, hy1_eq, hx2_eq, hy2_eq]
    have hlam : (Y * ny1 / (16 * X ^ 2) - -Y) / (nx1 / (8 * X) - X) =
        Y * dy / (2 * X * dx) := by
      have hsub1 : nx1 / (8 * X) - X = dx / (8 * X) := by
        dsimp only [dx]; field_simp [h8ne, hX0]
      have hsub2 : Y * ny1 / (16 * X ^ 2) - -Y = Y * dy / (16 * X ^ 2) := by
        dsimp only [dy]; field_simp [h16ne, hX0]; ring
      rw [hsub1, hsub2]
      field_simp [h2ne, h8ne, h16ne, hX0, hdx_ne]
      ring
    rw [hlam]
    have haddX_eq : (Y * dy / (2 * X * dx)) ^ 2 - a - nx1 / (8 * X) - X = nx2 / (8 * (X + s)) := by
      have h1 : 8 * X ^ 2 * dx ^ 2 * (X + s) *
            ((Y * dy / (2 * X * dx)) ^ 2 - a - nx1 / (8 * X) - X - nx2 / (8 * (X + s))) =
          0 := by
        have hstep : 8 * X ^ 2 * dx ^ 2 * (X + s) *
              ((Y * dy / (2 * X * dx)) ^ 2 - a - nx1 / (8 * X) - X - nx2 / (8 * (X + s))) =
            2 * Y ^ 2 * dy ^ 2 * (X + s) - 4 * (2 * a) * X ^ 2 * dx ^ 2 * (X + s) -
              X * nx1 * dx ^ 2 * (X + s) - 8 * X ^ 3 * dx ^ 2 * (X + s) -
              X ^ 2 * nx2 * dx ^ 2 := by
          field_simp [h2ne, h4ne, h8ne, hX0, hdx_ne, hXs_ne]; ring
        rw [hstep, h2a]
        dsimp only [dx, dy, nx1, ny1, nx2]
        linear_combination
          (((s - 5) * X ^ 2 - 49 * s - 91 + 16 * X ^ 2) ^ 2 * (X + s)) * hPeq2 +
          (143 * X ^ 7 - 2352 * X ^ 6 + 5502 * X ^ 5 + 21000 * X ^ 4 - 64533 * X ^ 3 +
            27440 * X ^ 2 +
            s ^ 2 * (X ^ 7 - 3 * X ^ 6 - 162 * X ^ 5 + 86 * X ^ 4 + 6993 * X ^ 3 -
              147 * X ^ 2 - 93296 * X) +
            s * (24 * X ^ 7 - 241 * X ^ 6 - 1852 * X ^ 5 + 13258 * X ^ 4 + 22428 * X ^ 3 -
              141953 * X ^ 2 + 27440 * X)) * hs0
      have hden : 8 * X ^ 2 * dx ^ 2 * (X + s) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero h8ne (pow_ne_zero 2 hX0)) (pow_ne_zero 2 hdx_ne)) hXs_ne
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hden)
    refine ⟨haddX_eq, ?_⟩
    rw [haddX_eq]
    have hdenY : 16 * X ^ 2 * dx * (X + s) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero h16ne (pow_ne_zero 2 hX0)) hdx_ne) (pow_ne_zero 2 hXs_ne)
    apply mul_left_cancel₀ hdenY
    have hstepY : 16 * X ^ 2 * dx * (X + s) ^ 2 *
          (-(Y * dy / (2 * X * dx) * (nx2 / (8 * (X + s)) - nx1 / (8 * X)) +
            Y * ny1 / (16 * X ^ 2)) - -(Y * ny2 / (16 * (X + s) ^ 2))) =
        Y * (-dy * (X + s) * (X * nx2 - (X + s) * nx1) - ny1 * dx * (X + s) ^ 2 +
          ny2 * X ^ 2 * dx) := by
      field_simp [h2ne, h8ne, h16ne, hX0, hdx_ne, hXs_ne]; ring
    have hzeroY : -dy * (X + s) * (X * nx2 - (X + s) * nx1) - ny1 * dx * (X + s) ^ 2 +
        ny2 * X ^ 2 * dx = 0 := by
      dsimp only [dx, dy, nx1, ny1, nx2, ny2]
      linear_combination
        (-70 * X ^ 4 - 98 * X ^ 3 + 504 * X ^ 2 +
          s * (-X ^ 5 + 4 * X ^ 4 + 17 * X ^ 3 - 420 * X ^ 2)) * hs0
    have hsubY : 16 * X ^ 2 * dx * (X + s) ^ 2 *
        (-(Y * dy / (2 * X * dx) * (nx2 / (8 * (X + s)) - nx1 / (8 * X)) +
          Y * ny1 / (16 * X ^ 2)) - -(Y * ny2 / (16 * (X + s) ^ 2))) = 0 := by
      rw [hstepY, hzeroY, mul_zero]
    linear_combination hsubY
  have hquad : ∀ P : (Wshort a b).Point, φ (φ P) + 2 • P = φ P := by
    intro P
    rw [← hcomp P]
    exact hsum (φ P)
  exact card_mod_seven_of_end φ hquad

/-! ### Main nonvanishing theorem: Sp p ≠ 0 for p ≥ 11, p % 7 ∈ {1, 2, 4} -/

private lemma Sp_ne_zero {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p)
    (hmod7 : p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) :
    Sp p ≠ 0 := by
  classical
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := (𝒰                        2 p).mp (by exact_mod_cast h0)
    have := (𝒻                          hp 𝔔            ).mp this
    omega
  have h7ne : (7 : ZMod p) ≠ 0 := by
    intro h0
    have := (𝒰                        7 p).mp (by exact_mod_cast h0)
    have := (𝒻                          hp (by decide : 𝔍         7)).mp this
    omega
  have h112ne : (112 : ZMod p) ≠ 0 := by
    have : (112 : ZMod p) = (2 : ZMod p) ^ 4 * 7 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero 4 h2ne) h7ne
  have hdne : (21 : ZMod p) ^ 2 - 4 * 112 ≠ 0 := by
    have : (21 : ZMod p) ^ 2 - 4 * 112 = -7 := by norm_num
    rw [this]; exact neg_ne_zero.mpr h7ne
  have hW : (Wshort (21 : ZMod p) (112 : ZMod p)).IsElliptic :=
    Wshort_isElliptic h2ne h112ne hdne
  have := hW
  have e : (Wshort (21 : ZMod p) (112 : ZMod p)).Point ≃
      Option {xy : ZMod p × ZMod p // (Wshort (21 : ZMod p) (112 : ZMod p)).Equation xy.1 xy.2} :=
    (Wshort (21 : ZMod p) (112 : ZMod p)).pointEquiv
  let : Fintype (Wshort (21 : ZMod p) (112 : ZMod p)).Point := 𝕒               _ e.symm
  intro hSp
  have hcard := card_WE_eq_p_add_one_of_Sp_zero hp11 hSp hW
  rcases hmod7 with h1 | h2 | h4
  · have h7dvd := seven_dvd_card_WE_of_mod_seven_eq_one hp11 h1 hW
    rw [hcard] at h7dvd
    omega
  · have hmod := card_WE_mod_seven hp11 (Or.inr (Or.inl h2)) hW
    rw [hcard] at hmod
    omega
  · have hmod := card_WE_mod_seven hp11 (Or.inr (Or.inr h4)) hW
    rw [hcard] at hmod
    omega

end Part6

section Final

open OMA.S_oeis_a279619

theorem main_proof :
    ∀ n p : ℕ, 1 ≤ n → p.Prime → (p % 7 = 0 ∨ p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) →
      ∃ z : ℤ, a n - ((𝓈          p n).map a).prod = (p : ℚ) * (z : ℚ) := by
  intro n p hn hp hmod
  have : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst hp2
    exact main_p_eq_two hn
  · by_cases hp7 : p = 7
    · subst hp7
      exact lucas_of_Qp_is_square (by omega) Qp_seven_is_square n hn
    · have hp11 : 11 ≤ p := by
        have hge2 : 2 ≤ p := hp.two_le
        by_contra hlt
        have hcases : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · omega
        · norm_num at hp
        · omega
        · norm_num at hp
        · norm_num at hp
        · norm_num at hp
        · norm_num at hp
      have hmod124 : p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4 := by
        rcases hmod with h0 | hrest
        · exfalso
          have h7dvd : 7 ∣ p := Nat.dvd_of_mod_eq_zero h0
          have hprime7 : 𝔍         7 := by norm_num
          have := (𝒻                          hprime7 hp).mp h7dvd
          omega
        · exact hrest
      have hSp : Sp p ≠ 0 := Sp_ne_zero hp11 hmod124
      have hQne : (Qp p).eval (-1) ≠ 0 := by
        rw [Qp_eval_neg_one_eq_Sp_sq hp11 hmod124]
        exact pow_ne_zero 2 hSp
      exact lucas_of_Qp_is_square hp2 (Qp_is_square_of_eval_neg_one_ne_zero hp11 hQne) n hn

end Final

end OMA.A279619Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a279619.main :=
  OMA.A279619Proof.main_proof
