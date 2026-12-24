import OMAStatements.S_oeis_a332878
import Mathlib
open ArithmeticFunction renaming zeta → 𝒾,coe_mul_zeta_apply → 𝒿,cardFactors_mul → 𝓴,moebius → 𝔀,isMultiplicative_zeta → 𝕓,isMultiplicative_moebius → 𝕔,coe_moebius_mul_coe_zeta → 𝕕,cardFactors_eq_one_iff_prime → 𝕖,cardFactors_apply_prime_pow → 𝕗,cardFactors_apply → 𝕘,cardFactors → 𝕙
open ArithmeticFunction.IsMultiplicative renaming iff_ne_zero → 𝓏
open Filter renaming eventually_gt_atTop → 𝓑,eventually_ge_atTop → 𝓰,tendsto_atTop → 𝖓,eventually_atTop → 𝖔
open Finset renaming sum_congr → 𝒢,mem_filter → 𝒩,sum_le_sum → 𝒪,sum_le_sum_of_subset_of_nonneg → 𝒯,Icc → 𝒳,mul_sum → 𝒵,range → 𝒸,mem_Icc → 𝓁,sum_filter → 𝓂,card_le_card_of_injOn → 𝓅,sum_sub_distrib → 𝓋,sum_add_distrib → 𝓌,sum_range_succ → 𝓎,mem_insert_of_mem → 𝓓,sum_range_succ' → 𝓖,mem_insert_self → 𝓗,sum_const → 𝓛,card_le_card → 𝓫,single_le_sum → 𝓿,prod_le_prod → 𝔂,sum_nonneg → 𝔏,sum_fiberwise_of_maps_to → 𝔒,sum_comm → 𝔔,prod_pos → 𝔖,sup_le → 𝔚,sum_neg_distrib → 𝔢,card → 𝔣,insert_erase → 𝔩,induction_on → 𝔪,erase_subset → 𝔫,Ioc → 𝔬,Ico → 𝔭,prod_nonneg → 𝔱,prod_insert → 𝔲,sum_subset → 𝔹,sum_insert → 𝔾,prod_congr → 𝕀,sum_empty → 𝕂,sum_boole → 𝕃,sum_mul → 𝕮,sum_image → 𝕯,sum_filter_add_sum_filter_not → 𝕰,sum_eq_zero → 𝕱,sum_div → 𝕲,sum_bij → 𝕳,prod_map_toList → 𝕴,prod_filter_mul_prod_filter_not → 𝕵,prod_div_distrib → 𝕶,prod_const_one → 𝕷,prod_const → 𝕸,prod_add → 𝕹,not_nonempty_iff_eq_empty → 𝕺,nodup_toList → 𝕻,mul_prod_erase → 𝕼,mem_range → 𝕽,mem_image → 𝕾,mem_Ico → 𝕿,le_sup → 𝖀,inter_eq_right → 𝖁,insert_subset → 𝖂,filter_union → 𝖃,filter_true_of_mem → 𝖄,filter_subset → 𝖅,filter_mem_eq_inter → 𝖆,exists_mem_eq_sup → 𝖇,erase_subset_erase → 𝖈,erase_insert → 𝖉,dvd_prod_of_mem → 𝖊,disjoint_left → 𝖋,card_union_of_disjoint → 𝖌,card_powersetCard → 𝖍,card_insert_of_notMem → 𝖎,card_filter_add_card_filter_not → 𝖏,card_erase_of_mem → 𝖐,card_eq_sum_card_fiberwise → 𝖑,abs_sum_le_sum_abs → 𝖒
open List renaming getD_eq_getElem → 𝔰,reverse_cons → 𝕍,prod_cons → 𝕝,prod_pos → Ă,pairwise_cons → ă,mem_reverse → Ą,mem_iff_getElem → ą,length_eq_zero_iff → Ć,length_cons → ć,le_sum_of_mem → Ĉ,getD_append_right → ĉ,getD_append → Ċ
open Nat renaming primesLE → 𝒞,prime_of_mem_primeFactors → 𝒰,mem_primesLE → 𝒱,factorial_pos → 𝒹,cast_nonneg → 𝒻,eq_zero_or_pos → 𝓀,pow_le_pow_right → 𝓃,dvd_of_mem_primeFactors → 𝓐,support_factorization → 𝓒,mul_le_mul_left → 𝓔,cast_sub → 𝓙,le_mul_of_pos_left → 𝓚,minFac → 𝓠,le_induction → 𝓢,Ioc_filter_dvd_card_eq_div → 𝓣,le_of_dvd → 𝓥,mul_le_mul_right → 𝓧,mem_primeFactors → 𝓨,lt_floor_add_one → 𝓩,div_le_div_right → 𝓪,cast_div_le → 𝓬,pow_log_le_self → 𝓮,ceil_lt_add_one → 𝓯,lt_or_ge → 𝓱,pos_of_ne_zero → 𝓳,zero_le → 𝓶,floor_le → 𝓼,cast_one → 𝓽,zero_lt_one → 𝓾,choose_zero_right → 𝔁,factorization_factorial_le_div_pred → 𝔃,factorial_le_pow → 𝔄,lt_two_pow_self → 𝔉,prime_two → 𝔊,coprime_primes → 𝔐,le_floor → 𝔓,div_eq_of_lt → 𝔗,factorization_factorial → 𝔜,sum_divisors_prime_pow → 𝔞,pos_of_mem_divisors → 𝔤,cast_mul → 𝔥,cast_add → 𝔦,one_le_iff_ne_zero → 𝔧,div_div_eq_div_mul → 𝔨,div_lt_iff_lt_mul → 𝔯,mul_pos → 𝔳,log_pos → 𝔴,cast_le → 𝔵,le_log_of_pow_le → 𝔸,lt_div_mul_add → 𝕆,factorial_succ → 𝕊,div_mul_cancel → 𝕌,primesLE_zero → 𝕏,primesLE_succ → 𝕐,dvd_prime_pow → 𝕒,mem_divisors → 𝕚,lt_succ_self → 𝕛,ceil_eq_zero → 𝕜,mul_le_mul → 𝕠,lt_add_one → 𝕡,cast_zero → 𝕤,cast_prod → 𝕥,ne_of_gt → 𝕦,le_ceil → 𝕨,div_pos → 𝕩
open Nat.Coprime renaming prod_right → 𝔘,pow → 𝕪
open Nat.Prime renaming dvd_factorial → 𝔙,not_coprime_iff_dvd → 𝕫,factorization_pos_of_dvd → 𝕬
open Real renaming log → 𝒜,log_le_log → 𝒥,exp → 𝒦,log_nonneg → 𝒬,log_pos → 𝒲,rpow_le_rpow_of_exponent_le → 𝒴,log_le_sub_one_of_pos → 𝒶,rpow_def_of_pos → 𝒷,rpow_le_rpow_of_nonpos → 𝒽,log_pow → 𝓆,log_div → 𝓇,rpow_natCast → 𝓈,rpow_pos_of_pos → 𝓉,rpow_add → 𝓊,exp_le_exp → 𝓍,exp_add → 𝓘,one_sub_inv_le_log_of_pos → 𝓜,pow_div_factorial_le_exp → 𝓦,exp_pos → 𝓭,exp_one_lt_d9 → 𝓲,rpow_le_rpow → 𝓵,rpow_nonneg → 𝓷,log_mul → 𝓸,log_exp → 𝓹,exp_log → 𝓺,tendsto_log_atTop → 𝓻,rpow_one → 𝔅,rpow_neg → 𝔇,rpow_mul → 𝔈,log_two_gt_d9 → 𝔍,exp_one_gt_d9 → 𝔎,log_nat_eq_sum_factorization → 𝔑,summable_nat_rpow_inv → 𝔛,mul_rpow → 𝔟,div_rpow → 𝔡,log_le_rpow_div → 𝔮,one_le_exp_iff → 𝔶,add_one_le_exp → 𝔷,log_two_lt_d9 → 𝕁,rpow_neg_one → 𝕄,one_le_rpow → 𝕎,log_zero → 𝕞,log_prod → 𝕟,log_one → 𝕢,exp_sum → 𝕣,zero_rpow → 𝖕,sqrt_le_iff → 𝖖,sqrt_eq_rpow → 𝖗,sqrt → 𝖘,rpow_ofNat → 𝖙,log_three_lt_d9 → 𝖚,log_rpow → 𝖛,log_lt_log → 𝖜,le_log_one_add_of_nonneg → 𝖝,isLittleO_log_id_atTop → 𝖞,exp_sub → 𝖟,exp_neg → Ā,exp_nat_mul → ā


/-! Disproof of the original four-part conjecture for OEIS A332878.
The contradiction selects a sufficiently large odd prime and counts moves with
power-of-two divisors. The separate written proof gives infinitely many failures
of the predecessor prediction and identifies one explicit Mersenne prime.
Written proof and contributors: https://github.com/lefttosolve2/open-math-agents/issues/195899
This version uses two weighted estimates from prior complete LTS proofs.
Their sources and the sources of the sieve and product bounds are credited below. -/

-- Recurrence and factor-count lemmas by rothsa, from the conditional reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/83a48edfc15ca96c62fb407aa2eb3e9a779cfa6d/reductions/oeis-a332878.R1.H2.R1.lean
namespace OMA.R_oeis_a332878_R1_H2_R1
open OMA.S_oeis_a332878

lemma terms_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

lemma terms_stable (i : ℕ) :
    ∀ k, i ≤ k → (terms k).reverse.getD i 0 = (terms i).reverse.getD i 0 := by
  intro k hk
  induction k, hk using 𝓢                with
  | base => rfl
  | succ k hik ih =>
    rw [terms, 𝕍                , Ċ                _ _ _ _ (by simp [terms_length]; omega), ih]

lemma getD_terms (i k : ℕ) (h : i ≤ k) : (terms k).reverse.getD i 0 = a (i + 1) := by
  rw [terms_stable i k h, a, Nat.add_sub_cancel, terms_stable i (i + 1) (by omega)]

lemma a_succ_succ (k : ℕ) : a (k + 2) = next (terms k) := by
  rw [← getD_terms (k + 1) (k + 1) le_rfl, terms, 𝕍                ,
    ĉ                      _ _ _ _ (by simp [terms_length])]
  simp [terms_length]

lemma a_one : a 1 = 1 := by
  simp [a, terms]

lemma head_terms (k : ℕ) : (terms k).headD 0 = a (k + 1) := by
  cases k with
  | zero => simp [terms, a_one]
  | succ k => simp [terms, a_succ_succ]

lemma mem_terms (k m : ℕ) : m ∈ terms k ↔ ∃ i, 1 ≤ i ∧ i ≤ k + 1 ∧ a i = m := by
  rw [← Ą               , ą                   ]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : i ≤ k := by simp [terms_length] at hi; omega
    refine ⟨i + 1, by omega, by omega, ?_⟩
    rw [← getD_terms i k hi', 𝔰                    _ _ hi]
  · rintro ⟨i, h1, h2, rfl⟩
    have hi : i - 1 < (terms k).reverse.length := by simp [terms_length]; omega
    refine ⟨i - 1, hi, ?_⟩
    rw [← 𝔰                    _ 0 hi, getD_terms (i - 1) k (by omega)]
    congr 1; omega

lemma next_spec (l : List ℕ) :
    0 < next l ∧ next l ∉ l ∧ (1 + Omega (l.headD 0)) ∣ next l ∧
      ∀ m, 0 < m → m ∉ l → (1 + Omega (l.headD 0)) ∣ m → next l ≤ m := by
  set d := 1 + Omega (l.headD 0)
  have hne : ({m | 0 < m ∧ m ∉ l ∧ d ∣ m} : Set ℕ).Nonempty := by
    refine ⟨d * (l.sum + 1), ?_, ?_, dvd_mul_right _ _⟩
    · positivity
    · intro hm
      have h1 := Ĉ                  hm
      have h2 : l.sum + 1 ≤ d * (l.sum + 1) := 𝓚                      _ (by omega)
      omega
  have hmem := Nat.sInf_mem hne
  refine ⟨hmem.1, hmem.2.1, hmem.2.2, fun m h1 h2 h3 => Nat.sInf_le ⟨h1, h2, h3⟩⟩

/-- The interface: positivity, freshness, divisibility and minimality, in terms of `a`. -/
lemma a_pos (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  cases k with
  | zero => simp [a_one]
  | succ k => rw [a_succ_succ]; exact (next_spec _).1

lemma a_dvd (n : ℕ) (hn : 1 ≤ n) : (1 + Omega (a n)) ∣ a (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a_succ_succ, ← head_terms]; exact (next_spec _).2.2.1

lemma a_fresh (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ n) : a i ≠ a (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  intro h
  apply (next_spec (terms k)).2.1
  rw [← a_succ_succ, mem_terms]
  exact ⟨i, hi1, hi2, h⟩

lemma a_min (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 0 < m) (hd : (1 + Omega (a n)) ∣ m)
    (hf : ∀ i, 1 ≤ i → i ≤ n → a i ≠ m) : a (n + 1) ≤ m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a_succ_succ]
  refine (next_spec (terms k)).2.2.2 m hm ?_ (by rw [head_terms]; exact hd)
  rw [mem_terms]
  rintro ⟨i, h1, h2, h3⟩
  exact hf i h1 h2 h3

lemma a_inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact a_fresh (j - 1) (by omega) i hi (by omega) (by rw [h]; congr 1; omega)
  · exact a_fresh (i - 1) (by omega) j hj (by omega) (by rw [← h]; congr 1; omega)

/-! Facts about `Omega`. -/

lemma Omega_eq_cardFactors (m : ℕ) : Omega m = 𝕙                              m := by
  rw [𝕘                                   ]; rfl

lemma Omega_eq_zero {m : ℕ} (hm : 0 < m) (h : Omega m = 0) : m = 1 := by
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hmem : p ∈ m.primeFactorsList := (Nat.mem_primeFactorsList (by omega)).mpr ⟨hp, hpd⟩
  unfold Omega at h
  rw [Ć.mp                       h] at hmem
  simp at hmem

lemma Omega_prime {p : ℕ} (hp : p.Prime) : Omega p = 1 := by
  simp [Omega, Nat.primeFactorsList_prime hp]

lemma prime_of_Omega_eq_one {m : ℕ} (h : Omega m = 1) : m.Prime := by
  rw [Omega_eq_cardFactors] at h
  exact 𝕖.mp                                               h

lemma Omega_two_pow (j : ℕ) : Omega (2 ^ j) = j := by
  simp [Omega, 𝔊.primeFactorsList_pow            ]

/-! Small terms. -/

lemma a_two : a 2 = 2 := by
  have h1 : a 2 ≤ 2 := a_min 1 le_rfl 2 (by norm_num) (by simp [a_one, Omega])
    (fun i hi1 hi2 => by obtain rfl : i = 1 := by omega
                         simp [a_one])
  have h2 : a 1 ≠ a 2 := a_fresh 1 le_rfl 1 le_rfl le_rfl
  have h3 := a_pos 2 (by norm_num)
  rw [a_one] at h2
  omega

lemma a_three : a 3 = 4 := by
  have hd : (1 + Omega (a 2)) = 2 := by rw [a_two, Omega_prime 𝔊            ]
  have h1 : a 3 ≤ 4 := a_min 2 (by norm_num) 4 (by norm_num) (by rw [hd]; norm_num)
    (fun i hi1 hi2 => by
      rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
      · simp [a_one]
      · simp [a_two])
  have h2 : a 1 ≠ a 3 := a_fresh 2 (by norm_num) 1 le_rfl (by norm_num)
  have h2' : a 2 ≠ a 3 := a_fresh 2 (by norm_num) 2 (by norm_num) le_rfl
  have h3 : 1 + Omega (a 2) ∣ a 3 := a_dvd 2 (by norm_num)
  have h4 := a_pos 3 (by norm_num)
  rw [hd] at h3
  rw [a_one] at h2
  rw [a_two] at h2'
  obtain ⟨c, hc⟩ := h3
  omega

/-! The derivation. -/

/-- The term before an odd prime `p` has `p - 1` prime factors. -/
lemma Omega_before_prime {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hp2 : 2 < p)
    (h : a (n + 1) = p) : Omega (a n) = p - 1 := by
  have hd := a_dvd n hn
  rw [h] at hd
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1
  · have h0 : Omega (a n) = 0 := by omega
    have := a_inj hn le_rfl (Omega_eq_zero (a_pos n hn) h0 |>.trans a_one.symm)
    subst this
    rw [a_two] at h; omega
  · omega

/-- After a term with `p - 1` prime factors, if `p` is still unused, comes `p`. -/
lemma prime_after {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hO : Omega (a n) = p - 1)
    (hf : ∀ i, 1 ≤ i → i ≤ n → a i ≠ p) : a (n + 1) = p := by
  have hd : 1 + Omega (a n) = p := by have := hp.two_le; omega
  have h1 := a_min n hn p hp.pos (by rw [hd]) hf
  have h2 := a_dvd n hn
  rw [hd] at h2
  have h3 := 𝓥             (a_pos (n + 1) (by omega)) h2
  omega
/-! More facts about `Omega`. -/

lemma Omega_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) : Omega (x * y) = Omega x + Omega y := by
  simp only [Omega_eq_cardFactors, 𝓴                                  hx hy]

lemma two_pow_Omega_le (m : ℕ) (hm : 0 < m) : 2 ^ Omega m ≤ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm2
  · simp [Omega]
  · obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
    have hmf := Nat.minFac_prime (show r + 2 ≠ 1 by omega)
    have hdvd := Nat.minFac_dvd (r + 2)
    have hq : 0 < (r + 2) / 𝓠          (r + 2) := 𝕩           (Nat.minFac_le (by omega)) hmf.pos
    have hlt : (r + 2) / 𝓠          (r + 2) < r + 2 := Nat.div_lt_self (by omega) hmf.one_lt
    have hO : Omega (r + 2) = Omega ((r + 2) / 𝓠          (r + 2)) + 1 := by
      simp [Omega, Nat.primeFactorsList_add_two]
    have h1 := ih _ hlt hq
    have h2 := hmf.two_le
    have h3 : 𝓠          (r + 2) * ((r + 2) / 𝓠          (r + 2)) = r + 2 := Nat.mul_div_cancel' hdvd
    rw [hO, pow_succ]
    calc 2 ^ Omega ((r + 2) / 𝓠          (r + 2)) * 2
        ≤ ((r + 2) / 𝓠          (r + 2)) * 𝓠          (r + 2) := 𝕠              h1 h2
      _ = r + 2 := by rw [mul_comm]; exact h3

lemma Omega_lt (m : ℕ) (hm : 0 < m) : Omega m < m :=
  lt_of_lt_of_le (𝔉                  ) (two_pow_Omega_le m hm)

end OMA.R_oeis_a332878_R1_H2_R1

namespace A332878
open OMA.S_oeis_a332878

/-- The term at index `k` is the first positive-index term to attain level `t`. -/
def FirstLevel (t k : ℕ) : Prop :=
  1 ≤ k ∧ t ≤ Omega (a k) ∧ ∀ i, 1 ≤ i → i < k → Omega (a i) < t

end A332878

-- The first-record calculation adapts rothsa's argument in the reduction credited above.
namespace A332878
open OMA.S_oeis_a332878
open OMA.R_oeis_a332878_R1_H2_R1

lemma firstLevel_of_reached {t n : ℕ} (hn : 1 ≤ n) (h : t ≤ Omega (a n)) :
    ∃ k, k ≤ n ∧ FirstLevel t k := by
  classical
  let hex : ∃ k, 1 ≤ k ∧ t ≤ Omega (a k) := ⟨n, hn, h⟩
  obtain ⟨hk, ht⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, Nat.find_min' hex ⟨hn, h⟩, hk, ht, ?_⟩
  intro i hi hik
  exact lt_of_not_ge (fun hO => Nat.find_min hex hik ⟨hi, hO⟩)

/-- The first level-`t` term is the least multiple of its driver with `t` factors. -/
lemma record_formula {t k : ℕ} (ht : 1 ≤ t) (h : FirstLevel t k) :
    ∃ s d, 1 ≤ s ∧ k = s + 1 ∧ d = 1 + Omega (a s) ∧ d ≤ t ∧
      a k = d * 2 ^ (t - Omega d) ∧ Omega (a k) = t := by
  obtain ⟨hk, hO, hearly⟩ := h
  have hk2 : 2 ≤ k := by
    by_contra hc
    obtain rfl : k = 1 := by omega
    simp [a_one, Omega] at hO
    omega
  obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
  have hs := hearly s (by omega) (by omega)
  set d := 1 + Omega (a s) with hd_def
  have hdpos : 0 < d := by omega
  have hΩd := Omega_lt d hdpos
  set y := d * 2 ^ (t - Omega d) with hy_def
  have hy0 : y ≠ 0 := by positivity
  have hΩy : Omega y = t := by
    rw [hy_def, Omega_mul (by omega) (by positivity), Omega_two_pow]
    omega
  obtain ⟨z, hz⟩ := a_dvd s (by omega)
  have hz0 : z ≠ 0 := by
    rintro rfl
    have hpoz := a_pos (s + 1) (by omega)
    rw [hz] at hpoz
    simp at hpoz
  have hge : y ≤ a (s + 1) := by
    rw [hz, hy_def]
    apply 𝓔                  
    have h1 : t ≤ Omega d + Omega z := by
      rw [← Omega_mul (by omega) hz0, ← hz]
      exact hO
    calc 2 ^ (t - Omega d) ≤ 2 ^ Omega z := 𝓃                    (by norm_num) (by omega)
      _ ≤ z := two_pow_Omega_le z (𝓳                  hz0)
  have hle : a (s + 1) ≤ y := by
    refine a_min s (by omega) y (𝓳                  hy0) (dvd_mul_right _ _) ?_
    intro i hi1 hi2 hai
    have hlt := hearly i hi1 (by omega)
    rw [hai, hΩy] at hlt
    omega
  have hay : a (s + 1) = y := le_antisymm hle hge
  exact ⟨s, d, by omega, rfl, hd_def, by omega, hay, hay ▸ hΩy⟩

/-- The first term that attains level `p-1` immediately precedes the odd prime `p`. -/
lemma prime_after_record {p k : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (h : FirstLevel (p - 1) k) : a (k + 1) = p := by
  obtain ⟨_, _, _, _, _, _, _, hO⟩ := record_formula (by omega) h
  refine prime_after h.1 hp hO ?_
  intro i hi hik hai
  have hi2 : 2 ≤ i := by
    by_contra hc
    obtain rfl : i = 1 := by omega
    rw [a_one] at hai
    omega
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have heq := Omega_before_prime (by omega) hp hp2 hai
  have hlt := h.2.2 j (by omega) (by omega)
  omega

/-- Every smaller positive multiple of the driver is already in the prefix. -/
lemma used_below_next {s y : ℕ} (hs : 1 ≤ s) (hy : 0 < y)
    (hd : 1 + Omega (a s) ∣ y) (hlt : y < a (s + 1)) :
    ∃ j, 1 ≤ j ∧ j ≤ s ∧ a j = y := by
  by_contra hc
  push Not at hc
  exact (Nat.not_le_of_lt hlt) (a_min s hs y hy hd hc)

end A332878

section
/-! The dyadic frontier argument follows Section 3 of Proofy's counterexample draft. -/

namespace A332878
open OMA.S_oeis_a332878
open OMA.R_oeis_a332878_R1_H2_R1

/-- The divisor that constrains the move from index `i` to `i+1`. -/
noncomputable def driver (i : ℕ) : ℕ := 1 + Omega (a i)

lemma driver_pos (i : ℕ) : 0 < driver i := by unfold driver; omega

lemma driver_le_of_before_record {t k i : ℕ} (h : FirstLevel t k) (hi : 1 ≤ i) (hik : i < k) :
    driver i ≤ t := by
  have hO := h.2.2 i hi hik
  unfold driver
  omega

/-- A fresh comparison for a move at any input strictly before the first record. -/
theorem before_record_move_bound {t k i : ℕ} (h : FirstLevel t k) (hi : 1 ≤ i) (hik : i < k) :
    a (i + 1) ≤ driver i * 2 ^ t := by
  have hpos := driver_pos i
  refine a_min i hi _ (by positivity) (dvd_mul_right _ _) ?_
  intro j hj hji heq
  have hO := h.2.2 j hj (by omega)
  rw [heq, Omega_mul (by omega) (by positivity), Omega_two_pow] at hO
  omega

/-- Every positive-index term through and including the record is at most `t*2^t`. -/
theorem record_prefix_bound {t k i : ℕ} (ht : 1 ≤ t) (h : FirstLevel t k)
    (hi : 1 ≤ i) (hik : i ≤ k) : a i ≤ t * 2 ^ t := by
  rcases eq_or_lt_of_le hi with h1 | h1
  · rw [← h1, a_one]
    exact 𝔳           (by omega) (by positivity)
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact (before_record_move_bound h (by omega) (by omega)).trans
      (𝓧                    _ (driver_le_of_before_record h (by omega) (by omega)))

/-- The moves before the index `k` with driver among `1, 2, ..., 2^j` (powers of two). -/
noncomputable def dyadicMoves (k j : ℕ) : Finset ℕ := by
  classical
  exact (𝔭          1 k).filter (fun i => ∃ e ≤ j, driver i = 2 ^ e)

lemma mem_dyadicMoves {k j i : ℕ} :
    i ∈ dyadicMoves k j ↔ 1 ≤ i ∧ i < k ∧ ∃ e ≤ j, driver i = 2 ^ e := by
  classical
  simp [dyadicMoves, and_assoc]

/-- The largest value selected by a move whose driver is a power of two at most `2^j`.
An empty set of moves gives zero. -/
noncomputable def frontier (k j : ℕ) : ℕ :=
  (dyadicMoves k j).sup (fun i => a (i + 1))

lemma selected_le_frontier {k j i e : ℕ} (hi : 1 ≤ i) (hik : i < k)
    (he : e ≤ j) (hd : driver i = 2 ^ e) : a (i + 1) ≤ frontier k j :=
  𝖀             (s := dyadicMoves k j) (f := fun u => a (u + 1))
    (mem_dyadicMoves.mpr ⟨hi, hik, e, he, hd⟩)

/-- Every prime factor of `r` exceeds `t`. This includes `r = 1`. -/
def Rough (t r : ℕ) : Prop := ∀ p, p.Prime → p ≤ t → ¬p ∣ r

lemma coprime_of_rough {g t r : ℕ} (hg : 0 < g) (hgt : g ≤ t) (hr : Rough t r) :
    g.Coprime r := by
  by_contra hc
  obtain ⟨p, hp, hpg, hpr⟩ := 𝕫.mp                             hc
  exact hr p hp (le_trans (𝓥             hg hpg) hgt) hpr

/-- A rough multiple in the newly covered interval was selected by its exact dyadic driver. -/
theorem frontier_forces_driver {t k j r : ℕ} (hrec : FirstLevel t k) (hr : Rough t r)
    (hlo : frontier k j < 2 ^ (j + 1) * r)
    (hhi : 2 ^ (j + 1) * r ≤ frontier k (j + 1)) :
    ∃ i, 1 ≤ i ∧ i < k ∧ driver i = 2 ^ (j + 1) ∧ a (i + 1) = 2 ^ (j + 1) * r := by
  classical
  have hne : (dyadicMoves k (j + 1)).Nonempty := by
    by_contra hc
    rw [𝕺                               ] at hc
    have hz : frontier k (j + 1) = 0 := by simp [frontier, hc]
    omega
  obtain ⟨u, hmem, hmax⟩ := 𝖇                        (dyadicMoves k (j + 1)) hne
    (fun i => a (i + 1))
  change frontier k (j + 1) = a (u + 1) at hmax
  obtain ⟨hu, huk, e, hej, hde⟩ := mem_dyadicMoves.mp hmem
  have hd : driver u = 2 ^ (j + 1) := by
    by_cases he : e ≤ j
    · have hsmall := selected_le_frontier hu huk he hde
      omega
    · rwa [show e = j + 1 by omega] at hde
  rw [hmax] at hhi
  rcases eq_or_lt_of_le hhi with heq | hlt
  · exact ⟨u, hu, huk, hd, heq.symm⟩
  have hrpos : 0 < r := by
    by_contra hc
    obtain rfl : r = 0 := by omega
    simp at hlo
  have hpow : 2 ≤ 2 ^ (j + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (j + 1) := 𝓃                    (by norm_num) (by omega)
  have hprod : 2 ≤ 2 ^ (j + 1) * r := by
    exact le_trans hpow (Nat.le_mul_of_pos_right _ hrpos)
  obtain ⟨v, hv, hvu, hva⟩ := used_below_next hu (by omega)
    (by change driver u ∣ _; rw [hd]; exact dvd_mul_right _ _) hlt
  have hv2 : 2 ≤ v := by
    by_contra hc
    obtain rfl : v = 1 := by omega
    rw [a_one] at hva
    omega
  obtain ⟨i, rfl⟩ : ∃ i, v = i + 1 := ⟨v - 1, by omega⟩
  have hig := driver_le_of_before_record hrec (by omega : 1 ≤ i) (by omega)
  have hdiv : driver i ∣ 2 ^ (j + 1) * r := hva ▸ a_dvd i (by omega)
  have hcop := coprime_of_rough (driver_pos i) hig hr
  obtain ⟨f, hfj, hdf⟩ := (𝕒                 𝔊            ).mp (hcop.dvd_of_dvd_mul_right hdiv)
  have hfe : f = j + 1 := by
    by_contra hc
    have hsmall := selected_le_frontier (by omega : 1 ≤ i) (by omega : i < k)
      (by omega : f ≤ j) hdf
    omega
  exact ⟨i, by omega, by omega, hfe ▸ hdf, hva⟩

/-- The moves counted by `N_d`. -/
noncomputable def driverMoves (k d : ℕ) : Finset ℕ := by
  classical
  exact (𝔭          1 k).filter (fun i => driver i = d)

/-- The positive `t`-rough quotients with `lo < d*r ≤ hi`, for positive `d`. -/
noncomputable def roughQuotients (t d lo hi : ℕ) : Finset ℕ := by
  classical
  exact (𝔬          (lo / d) (hi / d)).filter (Rough t)

theorem rough_count_le_driver_count {t k j : ℕ} (hrec : FirstLevel t k) :
    (roughQuotients t (2 ^ (j + 1)) (frontier k j) (frontier k (j + 1))).card ≤
      (driverMoves k (2 ^ (j + 1))).card := by
  classical
  let d := 2 ^ (j + 1)
  have hd : 0 < d := by dsimp [d]; positivity
  let S := roughQuotients t d (frontier k j) (frontier k (j + 1))
  have hmap : ∀ r ∈ S, ∃ i ∈ driverMoves k d, a (i + 1) = d * r := by
    intro r hr
    obtain ⟨⟨h₁, h₂⟩, hrough⟩ : (frontier k j / d < r ∧ r ≤ frontier k (j + 1) / d) ∧
        Rough t r := by simpa [S, roughQuotients] using hr
    have hlo : frontier k j < d * r := by simpa [mul_comm] using (𝔯                     hd).mp h₁
    have hhi : d * r ≤ frontier k (j + 1) := by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd).mp h₂
    obtain ⟨i, hi, hik, hdi, ha⟩ := frontier_forces_driver hrec hrough hlo hhi
    exact ⟨i, by simpa [driverMoves] using And.intro (And.intro hi hik) hdi, ha⟩
  choose! f hf hval using hmap
  apply 𝓅                            f
  · exact hf
  · intro r hr r' hr' heq
    have h := hval r hr
    rw [heq, hval r' hr'] at h
    exact (Nat.eq_of_mul_eq_mul_left hd h).symm



theorem frontier_mono (k j : ℕ) : frontier k j ≤ frontier k (j + 1) := by
  apply 𝔚            
  intro i hi
  obtain ⟨hi, hik, e, hej, hdi⟩ := mem_dyadicMoves.mp hi
  exact selected_le_frontier hi hik (by omega : e ≤ j + 1) hdi

theorem frontier_zero {k : ℕ} (hk : 2 ≤ k) : frontier k 0 = 2 := by
  apply le_antisymm
  · apply 𝔚            
    intro i hi
    obtain ⟨hi, _, e, he, hd⟩ := mem_dyadicMoves.mp hi
    obtain rfl : e = 0 := by omega
    have hO : Omega (a i) = 0 := by simpa [driver] using hd
    have heq := a_inj hi (by norm_num : 1 ≤ 1) ((Omega_eq_zero (a_pos i hi) hO).trans a_one.symm)
    obtain rfl : i = 1 := heq
    exact a_two.le
  · rw [← a_two]
    exact selected_le_frontier (by norm_num : 1 ≤ 1) (by omega) (le_refl 0)
      (by simp [driver, a_one, Omega])

/-- When the record is `2^t`, the last dyadic frontier reaches exactly that value. -/
theorem frontier_terminal {t k : ℕ} (ht : 1 ≤ t) (hrec : FirstLevel t k)
    (hx : a k = 2 ^ t) : frontier k (Nat.log 2 t) = 2 ^ t := by
  apply le_antisymm
  · apply 𝔚            
    intro i hi
    obtain ⟨hi, hik, e, _, hdi⟩ := mem_dyadicMoves.mp hi
    have hdb := driver_le_of_before_record hrec hi hik
    have he : e ≤ t := by have : e < 2 ^ e := 𝔉                  ; omega
    refine a_min i hi _ (by positivity) (by change driver i ∣ _; rw [hdi]; exact Nat.pow_dvd_pow 2 he) ?_
    intro v hv hvi hva
    exact (Nat.ne_of_lt (lt_of_le_of_lt hvi hik)) (a_inj hv hrec.1 (hva.trans hx.symm))
  · obtain ⟨s, d, hs, rfl, hd, hdt, _, _⟩ := record_formula ht hrec
    have hdvd := a_dvd s hs
    rw [hx, ← hd] at hdvd
    obtain ⟨e, _, hde⟩ := (𝕒                 𝔊            ).mp hdvd
    have helog := 𝔸                    (by norm_num : 1 < 2) (hde ▸ hdt)
    rw [← hx]
    exact selected_le_frontier hs (by omega) helog (hd.symm.trans hde)

/-- Weighted count over the powers `2, ..., 2^J`. -/
noncomputable def dyadicWeight (k J : ℕ) : ℚ :=
  ∑ j ∈ 𝒸            J, (2 : ℚ) ^ (j + 1) * (driverMoves k (2 ^ (j + 1))).card

/-- The sequence-specific lower bound from the usual rough-integer interval estimate.
The latter estimate is the only analytic hypothesis. -/
theorem dyadic_weight_lower_of_sieve {t k : ℕ} (ht : 1 ≤ t) (hrec : FirstLevel t k)
    (hx : a k = 2 ^ t) (ρ E : ℚ) (hE : 0 ≤ E)
    (hsieve : ∀ d lo hi : ℕ, 0 < d → lo ≤ hi →
      ρ * ((hi : ℚ) - lo) / d - E ≤ (roughQuotients t d lo hi).card) :
    ρ * ((2 : ℚ) ^ t - 2) - 2 * t * E ≤ dyadicWeight k (Nat.log 2 t) := by
  have hstep (j : ℕ) :
      ρ * ((frontier k (j + 1) : ℚ) - frontier k j) ≤
      (2 : ℚ) ^ (j + 1) * ((driverMoves k (2 ^ (j + 1))).card + E) := by
    have h₁ := hsieve (2 ^ (j + 1)) _ _ (by positivity) (frontier_mono k j)
    have h₂ := rough_count_le_driver_count (j := j) hrec
    have h₃ : ((roughQuotients t (2 ^ (j + 1)) (frontier k j) (frontier k (j + 1))).card : ℚ) ≤
        ((driverMoves k (2 ^ (j + 1))).card : ℚ) := by exact_mod_cast h₂
    push_cast at h₁
    have h₄ : ρ * ((frontier k (j + 1) : ℚ) - frontier k j) / (2:ℚ)^(j+1) ≤
        (driverMoves k (2 ^ (j + 1))).card + E := by linarith
    simpa [mul_comm] using (div_le_iff₀ (by positivity : 0 < (2:ℚ)^(j+1))).mp h₄
  have hsum (J : ℕ) : ρ * ((frontier k J : ℚ) - frontier k 0) ≤
      dyadicWeight k J + ((2 : ℚ) ^ (J + 1) - 2) * E := by
    induction J with
    | zero => simp [dyadicWeight]
    | succ j ih =>
      have hlocal := hstep j
      have hw : dyadicWeight k (j + 1) = dyadicWeight k j +
          (2 : ℚ) ^ (j + 1) * (driverMoves k (2 ^ (j + 1))).card := 𝓎                     _ _
      rw [hw, pow_succ _ (j + 1)]
      nlinarith only [ih, hlocal]
  obtain ⟨s, _, hs, hk, _, _, _, _⟩ := record_formula ht hrec
  have htot := hsum (Nat.log 2 t)
  rw [frontier_zero (by omega : 2 ≤ k), frontier_terminal ht hrec hx] at htot
  push_cast at htot
  have hpow : (2 : ℚ) ^ (Nat.log 2 t) ≤ t := by exact_mod_cast 𝓮                   2 (by omega : t ≠ 0)
  rw [pow_succ] at htot
  nlinarith only [htot, mul_le_mul_of_nonneg_right hpow hE, hE]


end A332878

end

section
-- The extracted density product explicitly types its prime factors as naturals.
/-! The interval sieve specializes inclusion-exclusion from @dwilfand-sys
and the multiple count from @MattGaiser to the greedy sequence frontier. -/

namespace LargeRange.A085265InclusionExclusion

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d02968fa8a042d0164a56089aefa4f26c50ae0d/proofs/oeis-a085265.lean#L703-L706 (via LTS Wiki)
def sift (ps : List ℕ) (F : ℕ → ℚ) (d : ℕ) : ℚ :=
  match ps with
  | [] => F d
  | p :: rest => sift rest F d - sift rest F (d*p)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d02968fa8a042d0164a56089aefa4f26c50ae0d/proofs/oeis-a085265.lean#L708-L728 (local dependencies of Wiki 399211)
def density (ps : List ℕ) : ℚ :=
  (ps.map fun p : ℕ => 1 - 1 / (p : ℚ)).prod

theorem sift_main (ps : List ℕ) (X : ℚ) (d : ℕ) :
    sift ps (fun t => X / (t : ℚ)) d = X / d * density ps := by
  induction ps generalizing d with
  | nil => simp [sift, density]
  | cons p rest ih =>
    change sift rest (fun t => X / (t : ℚ)) d -
      sift rest (fun t => X / (t : ℚ)) (d*p) = _
    rw [ih d, ih (d*p)]
    change X / (d : ℚ) * density rest - X / ((d*p : ℕ) : ℚ) * density rest =
      X / (d : ℚ) * ((1 - 1 / (p : ℚ)) * density rest)
    simp only [𝔥           , div_eq_mul_inv, mul_inv_rev, one_mul]
    ring

theorem sift_shift (ps : List ℕ) (F : ℕ → ℚ) (c : ℚ) (d : ℕ) :
    sift ps (fun t => F t + c) d = sift ps F d + (if ps = [] then c else 0) := by
  induction ps generalizing d with
  | nil => simp [sift]
  | cons p rest ih => simp [sift, ih] <;> ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d02968fa8a042d0164a56089aefa4f26c50ae0d/proofs/oeis-a085265.lean#L733-L746 (via LTS Wiki)
theorem sift_error (ps : List ℕ) (F H : ℕ → ℚ) (E : ℚ) (d : ℕ)
    (h : ∀ t : ℕ, t ∣ d*ps.prod → |F t - H t| ≤ E) :
    |sift ps F d - sift ps H d| ≤ (2:ℚ)^ps.length * E := by
  induction ps generalizing d with
  | nil => simpa [sift] using h d (by simp)
  | cons p rest ih =>
    have hd : d * rest.prod ∣ d * (p :: rest).prod := ⟨p, by simp only [𝕝             ]; ring⟩
    have hleft := ih d (fun t ht => h t (ht.trans hd))
    have hright := ih (d*p) (fun t ht => h t (by simpa [Nat.mul_assoc] using ht))
    obtain ⟨hl, hu⟩ := abs_le.mp hleft
    obtain ⟨hl', hu'⟩ := abs_le.mp hright
    simp only [sift, ć               , pow_succ]
    apply abs_le.mpr
    constructor <;> linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d02968fa8a042d0164a56089aefa4f26c50ae0d/proofs/oeis-a085265.lean#L748-L752 (local dependency of Wiki 399211)
theorem sift_sum {α : Type*} (s : Finset α) (ps : List ℕ) (F : α → ℕ → ℚ) (d : ℕ) :
    sift ps (fun t => ∑ x ∈ s, F x t) d = ∑ x ∈ s, sift ps (F x) d := by
  induction ps generalizing d with
  | nil => rfl
  | cons p rest ih => simp only [sift, ih, 𝓋                     ]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d02968fa8a042d0164a56089aefa4f26c50ae0d/proofs/oeis-a085265.lean#L756-L779 (via LTS Wiki)
theorem sift_indicator (ps : List ℕ) (x d : ℕ) (hpair : ps.Pairwise Nat.Coprime)
    (hp : ∀ p ∈ ps, Nat.Prime p) (hd : ∀ p ∈ ps, d.Coprime p) :
    sift ps (fun t => if t ∣ x then 1 else 0) d =
      if d ∣ x ∧ ps.prod.Coprime x then 1 else 0 := by
  induction ps generalizing d with
  | nil => simp [sift]
  | cons p rest ih =>
    obtain ⟨hpr, hr⟩ := ă.mp                  hpair
    have hprime := hp p (by simp)
    have hdp := hd p (by simp)
    have hprimes : ∀ q ∈ rest, Nat.Prime q := fun q hq => hp q (by simp [hq])
    have hcop : ∀ q ∈ rest, d.Coprime q := fun q hq => hd q (by simp [hq])
    have hcop' : ∀ q ∈ rest, (d*p).Coprime q := fun q hq =>
      (hcop q hq).mul_left (hpr q hq)
    have hmul : d*p ∣ x ↔ d ∣ x ∧ p ∣ x := by
      constructor
      · intro hh
        exact ⟨(Nat.dvd_mul_right d p).trans hh, (Nat.dvd_mul_left p d).trans hh⟩
      · rintro ⟨h1,h2⟩
        exact hdp.mul_dvd_of_dvd_of_dvd h1 h2
    simp only [sift, ih d hr hprimes hcop, ih (d*p) hr hprimes hcop',
      𝕝             , Nat.coprime_mul_iff_left, hprime.coprime_iff_not_dvd, hmul]
    by_cases h1 : d ∣ x <;> by_cases h2 : p ∣ x <;> by_cases h3 : rest.prod.Coprime x <;>
      simp [h1,h2,h3]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d02968fa8a042d0164a56089aefa4f26c50ae0d/proofs/oeis-a085265.lean#L784-L798 (via LTS Wiki)
theorem coprime_values_error_centered {α : Type*} (s : Finset α) (v : α → ℕ)
    (ps : List ℕ) (X c E : ℚ)
    (hpair : ps.Pairwise Nat.Coprime) (hp : ∀ p ∈ ps, Nat.Prime p)
    (h : ∀ d : ℕ, d ∣ ps.prod →
      |(∑ x ∈ s, if d ∣ v x then (1:ℚ) else 0) - (X/d + c)| ≤ E) :
    |(∑ x ∈ s, if ps.prod.Coprime (v x) then (1:ℚ) else 0)
        - (X * density ps + if ps = [] then c else 0)|
      ≤ (2:ℚ)^ps.length * E := by
  have bound := sift_error ps (fun d => ∑ x ∈ s, if d ∣ v x then (1:ℚ) else 0)
    (fun t => X / (t : ℚ) + c) E 1 (fun t ht => h t (by simpa using ht))
  rw [sift_sum, sift_shift, sift_main] at bound
  have hind (x : ℕ) : sift ps (fun t => if t ∣ x then 1 else 0) 1 =
      if ps.prod.Coprime x then 1 else 0 := by
    simpa using sift_indicator ps x 1 hpair hp (fun p _ => Nat.coprime_one_left p)
  simpa only [hind, 𝓽           , div_one] using bound

end LargeRange.A085265InclusionExclusion

namespace A332878
open OMA.S_oeis_a332878
open LargeRange.A085265InclusionExclusion
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d02968fa8a042d0164a56089aefa4f26c50ae0d/proofs/oeis-a342591.lean#L214-L229 (via LTS Wiki)
private lemma card_multiples (a b d : ℕ) (hab : a ≤ b) :
    ((Ioc a b).filter fun j => d ∣ j).card = b/d - a/d := by
  have hsplit : (Ioc 0 b).filter (fun j => d ∣ j) =
      (Ioc 0 a).filter (fun j => d ∣ j) ∪ (Ioc a b).filter (fun j => d ∣ j) := by
    ext j
    simp only [mem_filter, mem_Ioc, mem_union]
    omega
  have hd : Disjoint ((Ioc 0 a).filter fun j => d ∣ j)
      ((Ioc a b).filter fun j => d ∣ j) := by
    refine disjoint_left.mpr fun j hj hj' => ?_
    simp only [mem_filter, mem_Ioc] at hj hj'
    omega
  have h := congrArg card hsplit
  rw [card_union_of_disjoint hd, 𝓣                             ,
    𝓣                             ] at h
  omega

/-- The density of positive integers avoiding all prime divisors at most `t`. -/
def sieveDensity (t : ℕ) : ℚ := ∏ p ∈ t.primesLE, (1 - 1 / (p : ℚ))

private lemma floor_division_bounds (n m : ℕ) (hm : 0 < m) :
    (((n / m : ℕ) : ℚ) ≤ (n : ℚ) / m) ∧ (n : ℚ) / m < ((n / m : ℕ) : ℚ) + 1 := by
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm
  refine ⟨(le_div_iff₀ hmq).mpr ?_, (div_lt_iff₀ hmq).mpr ?_⟩
  · exact_mod_cast Nat.div_mul_le_self n m
  · exact_mod_cast (𝔯                     hm).mp (𝕛                (n / m))

/-- The rough quotient count differs from its interval density by at most one per prime subset. -/
theorem rough_interval_error (t d lo hi : ℕ) (hd : 0 < d) (hinterval : lo ≤ hi) :
    |((roughQuotients t d lo hi).card : ℚ) - sieveDensity t * ((hi : ℚ) - lo) / d| ≤
      (2 : ℚ) ^ t.primeCounting := by
  classical
  let ps := t.primesLE.toList
  have hmem {p : ℕ} : p ∈ ps ↔ p ≤ t ∧ p.Prime := by
    simp [ps, 𝒱               ]
  have hp : ∀ p ∈ ps, p.Prime := fun _ h => (hmem.mp h).2
  have hpair : ps.Pairwise Nat.Coprime := by
    apply List.Pairwise.imp_of_mem (R := (· ≠ ·)) _ (𝕻                   _)
    intro p q h₁ h₂ hne
    exact (𝔐                  (hp p h₁) (hp q h₂)).mpr hne
  have hcop (r : ℕ) : ps.prod.Coprime r ↔ Rough t r := by
    rw [Nat.coprime_list_prod_left_iff]
    exact ⟨fun hc p hprime hle => hprime.coprime_iff_not_dvd.mp (hc p (hmem.mpr ⟨hle, hprime⟩)),
      fun hr p h => (hp p h).coprime_iff_not_dvd.mpr (hr p (hp p h) (hmem.mp h).1)⟩
  have hprod : 0 < ps.prod := Ă             (fun p h => (hp p h).pos)
  have hlength : ps.length = t.primeCounting := by simp [ps, Nat.primesLE_card_eq_primeCounting]
  have hdensity : LargeRange.A085265InclusionExclusion.density ps = sieveDensity t := by
    unfold LargeRange.A085265InclusionExclusion.density sieveDensity
    dsimp only [ps]
    exact 𝕴                      t.primesLE (fun p : ℕ => 1 - 1 / (p : ℚ))
  have hb := coprime_values_error_centered (𝔬          (lo / d) (hi / d)) id ps
      (((hi : ℚ) - lo) / d) 0 1 hpair hp (by
    intro m hm
    have hmpos := Nat.pos_of_dvd_of_pos hm hprod
    have hD := 𝔳           hd hmpos
    have hq : (((hi : ℚ) - lo) / d) / m = (hi : ℚ) / ((d * m : ℕ) : ℚ) -
        (lo : ℚ) / ((d * m : ℕ) : ℚ) := by push_cast; rw [div_div, sub_div]
    simp only [id_eq, 𝕃               , add_zero, hq]
    rw [card_multiples _ _ _ (𝓪                    hinterval), 𝔨                     ,
      𝔨                     , 𝓙            (𝓪                    hinterval)]
    have h₁ := floor_division_bounds lo (d * m) hD
    have h₂ := floor_division_bounds hi (d * m) hD
    exact abs_le.mpr ⟨by linarith [h₁.1, h₂.2], by linarith [h₂.1, h₁.2]⟩)
  have hset : ((𝔬          (lo / d) (hi / d)).filter (fun x => ps.prod.Coprime (id x))) =
      roughQuotients t d lo hi := by
    ext r
    simp only [𝒩                , id_eq, hcop, roughQuotients]
  simp only [𝕃               , hset, ite_self, add_zero, mul_one, hlength, hdensity] at hb
  have heq : (((hi : ℚ) - lo) / d) * sieveDensity t = sieveDensity t * ((hi : ℚ) - lo) / d := by ring
  rwa [heq] at hb

/-- Inequality (2) for the actual A332878 sequence whenever the first level-`t` term is `2^t`. -/
theorem dyadic_weight_lower {t k : ℕ} (ht : 1 ≤ t) (hrec : FirstLevel t k)
    (hx : a k = 2 ^ t) :
    sieveDensity t * ((2 : ℚ) ^ t - 2) - 2 * t * (2 : ℚ) ^ t.primeCounting ≤
      dyadicWeight k (Nat.log 2 t) := by
  apply dyadic_weight_lower_of_sieve ht hrec hx _ _ (by positivity)
  intro d lo hi hd hinterval
  have h := (abs_le.mp (rough_interval_error t d lo hi hd hinterval)).1
  linarith


end A332878

end

section
-- Source slice: lines 27–487 of the Mertens donor credited below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d02968fa8a042d0164a56089aefa4f26c50ae0d/proofs/Erdos218.erdos_218.variants.ge.R1.H2.lean#L446-L487 (via LTS Wiki)
-- Credit: @carterleffen. The Mertens lemmas adapt the infrastructure in upstream PR 2471.
open scoped Classical

namespace OMALib.Mertens

open Real Finset

theorem log_factorial_eq_sum (N : ℕ) :
    𝒜        (N.factorial : ℝ) =
      ∑ p ∈ 𝒞            N, ((N.factorial.factorization p : ℕ) : ℝ) * 𝒜        p := by
  rw [𝔑                                ]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [𝓒                        , 𝓨                   ] at hp
    rw [𝒱               ]
    exact ⟨(𝔙                       hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [𝔗                h]
  rw [𝔜                           hp (𝕡              (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := 𝔴           hp.one_lt h
    omega
  have := 𝓿                    (f := fun i => N / p ^ i) (fun i _ => 𝓶           _) h1
  simpa using this

theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := 𝕆                  (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem log_factorial_le (N : ℕ) : 𝒜        (N.factorial : ℝ) ≤ N * 𝒜        N := by
  rcases 𝓀                  N with rfl | hN
  · simp
  rw [← 𝓆           ]
  apply 𝒥               (by exact_mod_cast 𝒹                 N)
  exact_mod_cast 𝔄                    N

theorem log_factorial_ge (N : ℕ) : N * 𝒜        N - N ≤ 𝒜        (N.factorial : ℝ) := by
  rcases 𝓀                  N with rfl | hN
  · simp
  have h := 𝓦                             (N : ℝ) (𝒻               N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast 𝒹                 N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := 𝒥               (by positivity) h
  rw [𝓹           , 𝓇            hNp.ne' hf.ne', 𝓆           ] at h2
  linarith


theorem summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => 𝒜        n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (𝔛.mpr                          (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases 𝓱            n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (𝒬               (by linarith))
      nlinarith
  · rcases 𝓱            n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : 𝒜        n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        𝔮                    hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← 𝓊             hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := 𝓉                    hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc 𝒜        n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ 𝒜        n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (𝒬               (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

/-- Mertens' first theorem, upper half, over the naturals. -/
theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ 𝒞            N, 𝒜        p / p ≤ 𝒜        N + 𝒜        4 := by
  rcases 𝓀                  N with rfl | hN
  · simp only [𝕏                , 𝕂               , 𝕤            , 𝕞            , zero_add]
    exact 𝒬               (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ 𝒞            N, 𝒜        p * ((N : ℝ) / p - 1) ≤ 𝒜        (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply 𝒪                
    intro p hp
    have hpp := (𝒱.mp                hp).2
    have hl : 0 ≤ 𝒜        p := 𝒬               (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ 𝒞            N, 𝒜        p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ 𝒞            N, 𝒜        p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, 𝒵             , ← 𝓋                     ]
    apply 𝒢                rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (𝒻               N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ 𝒞            N, 𝒜        p / p ≤ N * (𝒜        N + 𝒜        4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

/-- The convergent sum over primes of `log p / (p (p - 1))`, which bounds the contribution of
higher prime powers in Legendre's formula. -/
noncomputable def primePowerConst : ℝ := ∑' n : ℕ, 𝒜        n / ((n : ℝ) * ((n : ℝ) - 1))

theorem sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, 𝒜        p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases 𝓱            n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (𝒬               (by linarith))
    nlinarith

/-- Mertens' first theorem, lower half, over the naturals. -/
theorem sum_log_div_ge_nat (N : ℕ) :
    𝒜        N - 1 - primePowerConst ≤ ∑ p ∈ 𝒞            N, 𝒜        p / p := by
  rcases 𝓀                  N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : 𝒜        (N.factorial : ℝ) ≤
      ∑ p ∈ 𝒞            N, 𝒜        p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply 𝒪                
    intro p hp
    have hpp := (𝒱.mp                hp).2
    have hl : 0 ≤ 𝒜        p := 𝒬               (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast 𝔃                                       hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := 𝓬              
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [𝓙            hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ 𝒞            N, 𝒜        p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ 𝒞            N, 𝒜        p / p +
        ∑ p ∈ 𝒞            N, 𝒜        p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← 𝓌                     , 𝒵             ]
    apply 𝒢                rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (𝒞            N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (𝒜        N - 1 - primePowerConst) ≤ N * ∑ p ∈ 𝒞            N, 𝒜        p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr


theorem primePowerConst_nonneg : 0 ≤ primePowerConst := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

/-- The constant in Mertens' first theorem proved here. -/
noncomputable def mertens1Const : ℝ := 𝒜        4 + 1 + primePowerConst

theorem abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ 𝒞            N, 𝒜        p / p - 𝒜        N| ≤ mertens1Const := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ 𝒜        4 := 𝒬               (by norm_num)
  rw [abs_le]; unfold mertens1Const; constructor <;> linarith

theorem log_le_log_floor_add (x : ℝ) (hx : 1 ≤ x) :
    𝒜        ⌊x⌋₊ ≤ 𝒜        x ∧ 𝒜        x ≤ 𝒜        ⌊x⌋₊ + 𝒜        2 := by
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_floor_iff _ |>.mpr hx
  have hN : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN1
  have hle : (⌊x⌋₊ : ℝ) ≤ x := 𝓼            (by linarith)
  have hlt : x < ⌊x⌋₊ + 1 := 𝓩                    x
  constructor
  · exact 𝒥               (by linarith) hle
  · rw [← 𝓸            (by linarith) (by norm_num)]
    apply 𝒥               (by linarith)
    linarith

theorem sum_succ_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ 𝒞            (N + 1), f p =
      (∑ p ∈ 𝒞            N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [𝕐                ]
  split_ifs with h
  · rw [𝔾                , add_comm]
    intro hm
    have := (𝒱.mp                hm).1
    omega
  · simp

theorem recip_step (N : ℕ) :
    (∑ p ∈ 𝒞            (N + 1), (1 : ℝ) / p) - ∑ p ∈ 𝒞            N, (1 : ℝ) / p =
      ((∑ p ∈ 𝒞            (N + 1), 𝒜        p / p) - ∑ p ∈ 𝒞            N, 𝒜        p / p) /
        𝒜        ((N + 1 : ℕ) : ℝ) := by
  rw [sum_succ_eq, sum_succ_eq]
  split_ifs with h
  · have hl : 0 < 𝒜        ((N + 1 : ℕ) : ℝ) :=
      𝒲            (by exact_mod_cast h.one_lt)
    field_simp
    ring
  · simp


/-- Elementary comparison of `log b - log a` with `(b - a) / b`, for `0 < a ≤ b ≤ a + 1`. -/
theorem abs_log_sub_log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
    |(b - a) / b - (𝒜        b - 𝒜        a)| ≤ 1 / a - 1 / b := by
  have hb : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb ha
  have hlog : 𝒜        b - 𝒜        a = 𝒜        (b / a) := (𝓇            hb.ne' ha.ne').symm
  have hup := 𝒶                          hq
  have hlo := 𝓜                              hq
  rw [inv_div] at hlo
  rw [hlog]
  have e1 : (b - a) / b = 1 - a / b := by field_simp
  have e2 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have e3 : b / a - 1 - (1 - a / b) = (b - a) * ((b - a) / (a * b)) := by field_simp
  have hnn : 0 ≤ (b - a) / (a * b) := div_nonneg (by linarith) (by positivity)
  have e4 : (b - a) * ((b - a) / (a * b)) ≤ (b - a) / (a * b) := by
    have : b - a ≤ 1 := by linarith
    nlinarith
  rw [abs_le, e2, e1]
  constructor <;> nlinarith

/-- Partial sums used in the proof of Mertens' second theorem. -/
noncomputable def mertensG (N : ℕ) : ℝ :=
  (∑ p ∈ 𝒞            N, (1 : ℝ) / p) - 𝒜        (𝒜        N) -
    ((∑ p ∈ 𝒞            N, 𝒜        p / p) - 𝒜        N) / 𝒜        N

theorem mertensG_step (N : ℕ) (hN : 2 ≤ N) :
    |mertensG (N + 1) - mertensG N| ≤
      (mertens1Const + 1) * (1 / 𝒜        N - 1 / 𝒜        ((N + 1 : ℕ) : ℝ)) := by
  set a := 𝒜        N with ha_def
  set b := 𝒜        ((N + 1 : ℕ) : ℝ) with hb_def
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := 𝒲            (by linarith)
  have hab : a ≤ b := 𝒥               (by linarith) (by push_cast; linarith)
  have hb : 0 < b := by linarith
  have hb1 : b ≤ a + 1 := by
    have h1 : b - a = 𝒜        (((N + 1 : ℕ) : ℝ) / N) :=
      (𝓇            (by positivity) (by positivity)).symm
    have h2 := 𝒶                          (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
    have h3 : ((N + 1 : ℕ) : ℝ) / N - 1 ≤ 1 := by
      push_cast
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      linarith
    linarith
  set S0 := ∑ p ∈ 𝒞            N, 𝒜        p / p
  set S1 := ∑ p ∈ 𝒞            (N + 1), 𝒜        p / p
  set F0 := ∑ p ∈ 𝒞            N, (1 : ℝ) / p
  set F1 := ∑ p ∈ 𝒞            (N + 1), (1 : ℝ) / p
  have hstep : F1 - F0 = (S1 - S0) / b := recip_step N
  have hR : |S0 - a| ≤ mertens1Const := abs_sum_log_div_sub_log_le_nat N
  have hdiff : mertensG (N + 1) - mertensG N =
      (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (𝒜        b - 𝒜        a)) := by
    have e : mertensG (N + 1) - mertensG N =
        (F1 - F0) - (𝒜        b - 𝒜        a) - (S1 - b) / b + (S0 - a) / a := by
      simp only [mertensG]
      ring
    rw [e, hstep]
    field_simp
    ring
  have hE := abs_log_sub_log_sub_le ha hab hb1
  have hpos : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  rw [hdiff]
  calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (𝒜        b - 𝒜        a))|
      ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (𝒜        b - 𝒜        a)| := abs_add_le _ _
    _ ≤ mertens1Const * (1 / a - 1 / b) + (1 / a - 1 / b) := by
      rw [abs_mul, abs_of_nonneg hpos]
      gcongr
    _ = (mertens1Const + 1) * (1 / a - 1 / b) := by ring

theorem abs_mertensG_sub_le (N : ℕ) (hN : 2 ≤ N) :
    |mertensG N - mertensG 2| ≤ (mertens1Const + 1) * (1 / 𝒜        2 - 1 / 𝒜        N) := by
  induction N, hN using 𝓢                with
  | base => simp
  | succ n hn ih =>
    have hs := mertensG_step n hn
    calc |mertensG (n + 1) - mertensG 2|
        = |(mertensG (n + 1) - mertensG n) + (mertensG n - mertensG 2)| := by ring_nf
      _ ≤ |mertensG (n + 1) - mertensG n| + |mertensG n - mertensG 2| := abs_add_le _ _
      _ ≤ _ := add_le_add hs ih
      _ = _ := by push_cast; ring


/-- The constant in Mertens' second theorem over the naturals. -/
noncomputable def mertens2NatConst : ℝ :=
  |mertensG 2| + (2 * mertens1Const + 1) / 𝒜        2

theorem mertens1Const_nonneg : 0 ≤ mertens1Const := by
  have := primePowerConst_nonneg
  have h4 : 0 ≤ 𝒜        4 := 𝒬               (by norm_num)
  unfold mertens1Const; linarith

/-- **Mertens' second theorem** over the naturals: for `N ≥ 2`,
`|∑_{p ≤ N} 1 / p - log log N| ≤ mertens2NatConst`. -/
theorem abs_sum_inv_sub_log_log_le_nat (N : ℕ) (hN : 2 ≤ N) :
    |∑ p ∈ 𝒞            N, (1 : ℝ) / p - 𝒜        (𝒜        N)| ≤ mertens2NatConst := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : 0 < 𝒜        2 := 𝒲            (by norm_num)
  have hlN : 𝒜        2 ≤ 𝒜        N := 𝒥               (by norm_num) hN2
  have hlN0 : 0 < 𝒜        N := by linarith
  have hG := abs_mertensG_sub_le N hN
  have hR := abs_sum_log_div_sub_log_le_nat N
  have hC := mertens1Const_nonneg
  have e : ∑ p ∈ 𝒞            N, (1 : ℝ) / p - 𝒜        (𝒜        N) =
      mertensG 2 + (mertensG N - mertensG 2) +
        ((∑ p ∈ 𝒞            N, 𝒜        p / p) - 𝒜        N) / 𝒜        N := by
    rw [show mertensG 2 + (mertensG N - mertensG 2) = mertensG N by ring]
    unfold mertensG; ring
  rw [e]
  have h1 : |((∑ p ∈ 𝒞            N, 𝒜        p / p) - 𝒜        N) / 𝒜        N| ≤
      mertens1Const / 𝒜        2 := by
    rw [abs_div, abs_of_pos hlN0]
    calc _ ≤ mertens1Const / 𝒜        N := div_le_div_of_nonneg_right hR hlN0.le
      _ ≤ mertens1Const / 𝒜        2 := div_le_div_of_nonneg_left hC hl2 hlN
  have h2 : (mertens1Const + 1) * (1 / 𝒜        2 - 1 / 𝒜        N) ≤
      (mertens1Const + 1) / 𝒜        2 := by
    have : 0 ≤ 1 / 𝒜        N := by positivity
    have : (mertens1Const + 1) * (1 / 𝒜        2 - 1 / 𝒜        N) ≤
        (mertens1Const + 1) * (1 / 𝒜        2) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
    rw [div_eq_mul_one_div (mertens1Const + 1)]
    exact this
  have h3 : mertens2NatConst =
      |mertensG 2| + (mertens1Const + 1) / 𝒜        2 + mertens1Const / 𝒜        2 := by
    unfold mertens2NatConst; ring
  rw [h3]
  calc _ ≤ |mertensG 2 + (mertensG N - mertensG 2)| +
        |((∑ p ∈ 𝒞            N, 𝒜        p / p) - 𝒜        N) / 𝒜        N| := abs_add_le _ _
    _ ≤ |mertensG 2| + |mertensG N - mertensG 2| +
        |((∑ p ∈ 𝒞            N, 𝒜        p / p) - 𝒜        N) / 𝒜        N| := by
      gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

theorem log_log_floor_le (x : ℝ) (hx : 2 ≤ x) :
    𝒜        (𝒜        ⌊x⌋₊) ≤ 𝒜        (𝒜        x) ∧
      𝒜        (𝒜        x) ≤ 𝒜        (𝒜        ⌊x⌋₊) + 1 := by
  have hN2 : 2 ≤ ⌊x⌋₊ := 𝔓            (by exact_mod_cast hx)
  have hN2r : (2 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN2
  have hlN : 𝒜        2 ≤ 𝒜        ⌊x⌋₊ := 𝒥               (by norm_num) hN2r
  have hl2 : 0 < 𝒜        2 := 𝒲            (by norm_num)
  have hlN0 : 0 < 𝒜        ⌊x⌋₊ := by linarith
  obtain ⟨h1, h2⟩ := log_le_log_floor_add x (by linarith)
  have hlx : 0 < 𝒜        x := by linarith
  constructor
  · exact 𝒥               hlN0 h1
  · have hq := 𝒶                          (div_pos hlx hlN0)
    rw [𝓇            hlx.ne' hlN0.ne'] at hq
    have : 𝒜        x / 𝒜        ⌊x⌋₊ - 1 ≤ 1 := by
      rw [div_sub_one hlN0.ne', div_le_iff₀ hlN0]; linarith
    linarith

/-- The constant in Mertens' second theorem over the reals. -/
noncomputable def mertens2Const : ℝ := mertens2NatConst + 1

/-- **Mertens' second theorem.** For real `x ≥ 2`,
`|∑_{p ≤ x} 1 / p - log log x| ≤ mertens2Const`. -/
theorem abs_sum_inv_sub_log_log_le (x : ℝ) (hx : 2 ≤ x) :
    |∑ p ∈ 𝒞            ⌊x⌋₊, (1 : ℝ) / p - 𝒜        (𝒜        x)| ≤ mertens2Const := by
  have hN2 : 2 ≤ ⌊x⌋₊ := 𝔓            (by exact_mod_cast hx)
  have h := abs_sum_inv_sub_log_log_le_nat ⌊x⌋₊ hN2
  obtain ⟨h1, h2⟩ := log_log_floor_le x hx
  unfold mertens2Const
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

theorem log_one_sub_inv_bounds {p : ℕ} (hp : p.Prime) :
    -(1 / (p : ℝ)) - 𝒜        p / ((p : ℝ) * ((p : ℝ) - 1)) / 𝒜        2 ≤
        𝒜        (1 - 1 / (p : ℝ)) ∧
      𝒜        (1 - 1 / (p : ℝ)) ≤ -(1 / (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hl2 : 0 < 𝒜        2 := 𝒲            (by norm_num)
  constructor
  · have h := 𝓜                              hpos
    have e : 1 - (1 - 1 / (p : ℝ))⁻¹ = -(1 / (p : ℝ)) - 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    rw [e] at h
    have hden : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
    have hlp : 𝒜        2 ≤ 𝒜        p := 𝒥               (by norm_num) hp2
    have : 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        𝒜        p / ((p : ℝ) * ((p : ℝ) - 1)) / 𝒜        2 := by
      rw [div_div, div_le_div_iff₀ hden (by positivity)]
      nlinarith
    linarith
  · have h := 𝒶                          hpos
    linarith

/-- **Mertens' third theorem**, explicit form. For real `z ≥ 2`,
`exp (-c) / log z ≤ ∏_{p ≤ z} (1 - 1 / p) ≤ exp (mertens2Const) / log z`
with `c = mertens2Const + primePowerConst / log 2`. -/
theorem prod_one_sub_inv_bounds (z : ℝ) (hz : 2 ≤ z) :
    𝒦        (-(mertens2Const + primePowerConst / 𝒜        2)) / 𝒜        z ≤
        ∏ p ∈ 𝒞            ⌊z⌋₊, (1 - 1 / (p : ℝ)) ∧
      ∏ p ∈ 𝒞            ⌊z⌋₊, (1 - 1 / (p : ℝ)) ≤ 𝒦        mertens2Const / 𝒜        z := by
  have hlz : 0 < 𝒜        z := 𝒲            (by linarith)
  have hne : ∀ p ∈ 𝒞            ⌊z⌋₊, (1 - 1 / (p : ℝ)) ≠ 0 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝒱.mp                hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    intro h; linarith
  have hPpos : 0 < ∏ p ∈ 𝒞            ⌊z⌋₊, (1 - 1 / (p : ℝ)) := by
    apply 𝔖              
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝒱.mp                hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hlogP := 𝕟             (s := 𝒞            ⌊z⌋₊) (f := fun p => (1 - 1 / (p : ℝ))) hne
  have hup : 𝒜        (∏ p ∈ 𝒞            ⌊z⌋₊, (1 - 1 / (p : ℝ))) ≤
      -∑ p ∈ 𝒞            ⌊z⌋₊, (1 : ℝ) / p := by
    rw [hlogP, ← 𝔢                     ]
    exact 𝒪                 fun p hp => (log_one_sub_inv_bounds (𝒱.mp                hp).2).2
  have hlo : -∑ p ∈ 𝒞            ⌊z⌋₊, (1 : ℝ) / p - primePowerConst / 𝒜        2 ≤
      𝒜        (∏ p ∈ 𝒞            ⌊z⌋₊, (1 - 1 / (p : ℝ))) := by
    rw [hlogP]
    have hK := sum_log_div_mul_sub_one_le (𝒞            ⌊z⌋₊)
    have hl2 : 0 < 𝒜        2 := 𝒲            (by norm_num)
    have hK' : ∑ p ∈ 𝒞            ⌊z⌋₊, 𝒜        p / ((p : ℝ) * ((p : ℝ) - 1)) / 𝒜        2 ≤
        primePowerConst / 𝒜        2 := by
      rw [← 𝕲             ]; exact div_le_div_of_nonneg_right hK hl2.le
    have hs := 𝒪                 (s := 𝒞            ⌊z⌋₊) fun p hp =>
      (log_one_sub_inv_bounds (𝒱.mp                hp).2).1
    rw [𝓋                     , 𝔢                     ] at hs
    linarith
  have hM := abs_sum_inv_sub_log_log_le z hz
  rw [abs_le] at hM
  have hexp : ∀ t : ℝ, 𝒦        t / 𝒜        z = 𝒦        (t - 𝒜        (𝒜        z)) := by
    intro t
    rw [𝖟           , 𝓺            hlz]
  rw [hexp, hexp, ← 𝓺            hPpos]
  constructor
  · apply 𝓍.mpr              ; linarith [hM.1, hM.2]
  · apply 𝓍.mpr              ; linarith [hM.1, hM.2]


end OMALib.Mertens

end

section
-- Source slices: lines 22–1285 and 2645–2691. The final private lemma is exposed for use here.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d02968fa8a042d0164a56089aefa4f26c50ae0d/proofs/Erdos1100.erdos_1100.variants.normal_order.R1.H2.lean#L2645-L2691 (via LTS Wiki)
-- Credit: minimumnz, @marcusbuffett and @senamakel.
namespace OMA.Erdos1100H2

open Filter Finset Real ArithmeticFunction
open scoped Classical BigOperators Topology

/-! ### Part 1: Mertens First & Second Theorems -/

private lemma log_factorial_eq_sum (N : ℕ) :
    𝒜        (N.factorial : ℝ) =
      ∑ p ∈ 𝒞            N, ((N.factorial.factorization p : ℕ) : ℝ) * 𝒜        p := by
  rw [𝔑                                ]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [𝓒                        , 𝓨                   ] at hp
    rw [𝒱               ]
    exact ⟨(𝔙                       hp.1).1 hp.2.1, hp.1⟩
  · intro p _; simp

private lemma div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [𝔗                h]
  rw [𝔜                           hp (𝕡              (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := 𝔴           hp.one_lt h
    omega
  simpa using 𝓿                    (f := fun i => N / p ^ i) (fun _ _ => 𝓶           _) h1

private lemma real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := 𝕆                  (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

private lemma log_factorial_le (N : ℕ) : 𝒜        (N.factorial : ℝ) ≤ N * 𝒜        N := by
  rcases 𝓀                  N with rfl | hN
  · simp
  rw [← 𝓆           ]
  apply 𝒥               (by exact_mod_cast 𝒹                 N)
  exact_mod_cast 𝔄                    N

private lemma log_factorial_ge (N : ℕ) : N * 𝒜        N - N ≤ 𝒜        (N.factorial : ℝ) := by
  rcases 𝓀                  N with rfl | hN
  · simp
  have h := 𝓦                             (N : ℝ) (𝒻               N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast 𝒹                 N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := 𝒥               (by positivity) h
  rw [𝓹           , 𝓇            hNp.ne' hf.ne', 𝓆           ] at h2
  linarith

private lemma summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => 𝒜        n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (𝔛.mpr                          (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases 𝓱            n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (𝒬               (by linarith)); nlinarith
  · rcases 𝓱            n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : 𝒜        n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        𝔮                    hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← 𝓊             hn]; norm_num; ring
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc 𝒜        n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ 𝒜        n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (𝒬               (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

private lemma sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ 𝒞            N, 𝒜        p / p ≤ 𝒜        N + 𝒜        4 := by
  rcases 𝓀                  N with rfl | hN
  · simp only [𝕏                , 𝕂               , 𝕤            , 𝕞            , zero_add]
    exact 𝒬               (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ 𝒞            N, 𝒜        p * ((N : ℝ) / p - 1) ≤ 𝒜        (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply 𝒪                
    intro p hp
    have hpp := (𝒱.mp                hp).2
    have hl : 0 ≤ 𝒜        p := 𝒬               (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ 𝒞            N, 𝒜        p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ 𝒞            N, 𝒜        p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, 𝒵             , ← 𝓋                     ]
    exact 𝒢                rfl fun p _ => by ring
  have hth := Chebyshev.theta_le_log4_mul_x (𝒻               N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  exact le_of_mul_le_mul_left (by nlinarith) hNr

private noncomputable def primePowerConst : ℝ :=
  ∑' n : ℕ, 𝒜        n / ((n : ℝ) * ((n : ℝ) - 1))

private lemma sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, 𝒜        p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases 𝓱            n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (𝒬               (by linarith)); nlinarith

private lemma sum_log_div_ge_nat (N : ℕ) :
    𝒜        N - 1 - primePowerConst ≤ ∑ p ∈ 𝒞            N, 𝒜        p / p := by
  rcases 𝓀                  N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢; linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : 𝒜        (N.factorial : ℝ) ≤
      ∑ p ∈ 𝒞            N, 𝒜        p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply 𝒪                
    intro p hp
    have hpp := (𝒱.mp                hp).2
    have hl : 0 ≤ 𝒜        p := 𝒬               (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast 𝔃                                       hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := 𝓬              
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [𝓙            hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp; ring
    linarith
  have hsplit : ∑ p ∈ 𝒞            N, 𝒜        p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ 𝒞            N, 𝒜        p / p +
        ∑ p ∈ 𝒞            N, 𝒜        p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← 𝓌                     , 𝒵             ]
    exact 𝒢                rfl fun p _ => by ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (𝒞            N)
  have hf := log_factorial_ge N
  exact le_of_mul_le_mul_left (by nlinarith) hNr

private noncomputable def mertens1Const : ℝ := 𝒜        4 + 1 + primePowerConst

private lemma abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ 𝒞            N, 𝒜        p / p - 𝒜        N| ≤ mertens1Const := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 : 0 ≤ primePowerConst := by simpa using sum_log_div_mul_sub_one_le ∅
  have h4 : 0 ≤ 𝒜        4 := 𝒬               (by norm_num)
  rw [abs_le]; unfold mertens1Const; constructor <;> linarith

private lemma sum_succ_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ 𝒞            (N + 1), f p =
      (∑ p ∈ 𝒞            N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [𝕐                ]
  split_ifs with h
  · rw [𝔾                , add_comm]
    intro hm; have := (𝒱.mp                hm).1; omega
  · simp

private lemma recip_step (N : ℕ) :
    (∑ p ∈ 𝒞            (N + 1), (1 : ℝ) / p) - ∑ p ∈ 𝒞            N, (1 : ℝ) / p =
      ((∑ p ∈ 𝒞            (N + 1), 𝒜        p / p) - ∑ p ∈ 𝒞            N, 𝒜        p / p) /
        𝒜        ((N + 1 : ℕ) : ℝ) := by
  rw [sum_succ_eq, sum_succ_eq]
  split_ifs with h
  · have hl : 0 < 𝒜        ((N + 1 : ℕ) : ℝ) := 𝒲            (by exact_mod_cast h.one_lt)
    field_simp; ring
  · simp

private lemma abs_log_sub_log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
    |(b - a) / b - (𝒜        b - 𝒜        a)| ≤ 1 / a - 1 / b := by
  have hb : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb ha
  have hlog : 𝒜        b - 𝒜        a = 𝒜        (b / a) := (𝓇            hb.ne' ha.ne').symm
  have hup := 𝒶                          hq
  have hlo := 𝓜                              hq
  rw [inv_div] at hlo
  rw [hlog]
  have e1 : (b - a) / b = 1 - a / b := by field_simp
  have e2 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have e3 : b / a - 1 - (1 - a / b) = (b - a) * ((b - a) / (a * b)) := by field_simp
  have hnn : 0 ≤ (b - a) / (a * b) := div_nonneg (by linarith) (by positivity)
  have e4 : (b - a) * ((b - a) / (a * b)) ≤ (b - a) / (a * b) := by
    have : b - a ≤ 1 := by linarith
    nlinarith
  rw [abs_le, e2, e1]; constructor <;> nlinarith

private noncomputable def mertensG (N : ℕ) : ℝ :=
  (∑ p ∈ 𝒞            N, (1 : ℝ) / p) - 𝒜        (𝒜        N) -
    ((∑ p ∈ 𝒞            N, 𝒜        p / p) - 𝒜        N) / 𝒜        N

private lemma mertensG_step (N : ℕ) (hN : 2 ≤ N) :
    |mertensG (N + 1) - mertensG N| ≤
      (mertens1Const + 1) * (1 / 𝒜        N - 1 / 𝒜        ((N + 1 : ℕ) : ℝ)) := by
  set a := 𝒜        N
  set b := 𝒜        ((N + 1 : ℕ) : ℝ)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := 𝒲            (by linarith)
  have hab : a ≤ b := 𝒥               (by linarith) (by push_cast; linarith)
  have hb : 0 < b := by linarith
  have hb1 : b ≤ a + 1 := by
    have h1 : b - a = 𝒜        (((N + 1 : ℕ) : ℝ) / N) :=
      (𝓇            (by positivity) (by positivity)).symm
    have h2 := 𝒶                          (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
    have h3 : ((N + 1 : ℕ) : ℝ) / N - 1 ≤ 1 := by
      push_cast; rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]; linarith
    linarith
  set S0 := ∑ p ∈ 𝒞            N, 𝒜        p / p
  set S1 := ∑ p ∈ 𝒞            (N + 1), 𝒜        p / p
  set F0 := ∑ p ∈ 𝒞            N, (1 : ℝ) / p
  set F1 := ∑ p ∈ 𝒞            (N + 1), (1 : ℝ) / p
  have hstep : F1 - F0 = (S1 - S0) / b := recip_step N
  have hR : |S0 - a| ≤ mertens1Const := abs_sum_log_div_sub_log_le_nat N
  have hdiff : mertensG (N + 1) - mertensG N =
      (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (𝒜        b - 𝒜        a)) := by
    have e : mertensG (N + 1) - mertensG N =
        (F1 - F0) - (𝒜        b - 𝒜        a) - (S1 - b) / b + (S0 - a) / a := by
      simp only [mertensG]; ring
    rw [e, hstep]; field_simp; ring
  have hE := abs_log_sub_log_sub_le ha hab hb1
  have hpos : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  rw [hdiff]
  calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (𝒜        b - 𝒜        a))|
      ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (𝒜        b - 𝒜        a)| := abs_add_le _ _
    _ ≤ mertens1Const * (1 / a - 1 / b) + (1 / a - 1 / b) := by
      rw [abs_mul, abs_of_nonneg hpos]; gcongr
    _ = (mertens1Const + 1) * (1 / a - 1 / b) := by ring

private lemma mertensG_diff (m n : ℕ) (hm : 2 ≤ m) (hn : m ≤ n) :
    |mertensG n - mertensG m| ≤ (mertens1Const + 1) * (1 / 𝒜        m - 1 / 𝒜        n) := by
  induction n, hn using 𝓢                with
  | base => simp
  | succ n hn ih =>
    calc |mertensG (n + 1) - mertensG m|
        = |(mertensG (n + 1) - mertensG n) + (mertensG n - mertensG m)| := by ring_nf
      _ ≤ |mertensG (n + 1) - mertensG n| + |mertensG n - mertensG m| := abs_add_le _ _
      _ ≤ _ := add_le_add (mertensG_step n (hm.trans hn)) ih
      _ = _ := by ring

private lemma mertens_second_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 3 ≤ n →
      |(∑ p ∈ 𝒞            n, (1 : ℝ) / p) - 𝒜        (𝒜        n)| ≤ C := by
  have hC0 : 0 ≤ mertens1Const := (abs_nonneg _).trans (abs_sum_log_div_sub_log_le_nat 2)
  have hlog3 : 0 < 𝒜        (3 : ℝ) := 𝒲            (by norm_num)
  refine ⟨|mertensG 3| + (mertens1Const + 1) / 𝒜        3 + mertens1Const / 𝒜        3,
    by positivity, fun n hn => ?_⟩
  have hlogn : 𝒜        3 ≤ 𝒜        (n : ℝ) :=
    𝒥               (by norm_num) (by exact_mod_cast hn)
  have hlogn_pos : 0 < 𝒜        (n : ℝ) := lt_of_lt_of_le hlog3 hlogn
  have hG := mertensG_diff 3 n (by decide) hn
  have hR : |((∑ p ∈ 𝒞            n, 𝒜        p / p) - 𝒜        n) / 𝒜        n| ≤
      mertens1Const / 𝒜        3 := by
    rw [abs_div, abs_of_pos hlogn_pos]
    calc |∑ p ∈ 𝒞            n, 𝒜        p / p - 𝒜        n| / 𝒜        n
        ≤ mertens1Const / 𝒜        n := div_le_div_of_nonneg_right (abs_sum_log_div_sub_log_le_nat n) hlogn_pos.le
      _ ≤ mertens1Const / 𝒜        3 := div_le_div_of_nonneg_left hC0 hlog3 hlogn
  have h1 : (∑ p ∈ 𝒞            n, (1 : ℝ) / p) - 𝒜        (𝒜        n) =
      (mertensG n - mertensG 3) + mertensG 3 +
        ((∑ p ∈ 𝒞            n, 𝒜        p / p) - 𝒜        n) / 𝒜        n := by
    simp only [mertensG]; ring
  have hG2 : (mertens1Const + 1) * (1 / 𝒜        3 - 1 / 𝒜        n) ≤
      (mertens1Const + 1) / 𝒜        3 := by
    rw [mul_sub, mul_one_div]
    have : 0 ≤ (mertens1Const + 1) * (1 / 𝒜        n) := by positivity
    linarith
  rw [h1]
  calc |(mertensG n - mertensG 3) + mertensG 3 +
          ((∑ p ∈ 𝒞            n, 𝒜        p / p) - 𝒜        n) / 𝒜        n|
      ≤ |(mertensG n - mertensG 3) + mertensG 3| +
          |((∑ p ∈ 𝒞            n, 𝒜        p / p) - 𝒜        n) / 𝒜        n| := abs_add_le _ _
    _ ≤ |mertensG n - mertensG 3| + |mertensG 3| +
          |((∑ p ∈ 𝒞            n, 𝒜        p / p) - 𝒜        n) / 𝒜        n| := by
        linarith [abs_add_le (mertensG n - mertensG 3) (mertensG 3)]
    _ ≤ (mertens1Const + 1) / 𝒜        3 + |mertensG 3| + mertens1Const / 𝒜        3 := by
        linarith
    _ = _ := by ring

/-! ### Part 2: Even-Order Bonferroni Short-Interval Bound -/

/-- Partial binomial expansion `∑_{k ≤ m} C(s, k) (-t)^k`. -/
private def bonfSum (s m : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ range (m + 1), (s.choose k : ℝ) * (-t) ^ k

private lemma bonfSum_succ (s m : ℕ) (t : ℝ) :
    bonfSum (s + 1) (m + 1) t = bonfSum s (m + 1) t - t * bonfSum s m t := by
  unfold bonfSum
  rw [𝓖                     ]
  simp only [𝔁                    , 𝓽           , pow_zero, mul_one]
  have h1 : ∑ k ∈ range (m + 1), ((s + 1).choose (k + 1) : ℝ) * (-t) ^ (k + 1) =
      ∑ k ∈ range (m + 1), (s.choose (k + 1) : ℝ) * (-t) ^ (k + 1) +
      ∑ k ∈ range (m + 1), (s.choose k : ℝ) * (-t) ^ (k + 1) := by
    rw [← 𝓌                     ]
    refine 𝒢                rfl fun k _ => ?_
    rw [Nat.choose_succ_succ, 𝔦           ]; ring
  rw [h1]
  have h2 : ∑ k ∈ range (m + 1), (s.choose (k + 1) : ℝ) * (-t) ^ (k + 1) + 1 =
      ∑ k ∈ range (m + 2), (s.choose k : ℝ) * (-t) ^ k := by
    symm
    rw [𝓖                     ]
    simp only [𝔁                    , 𝓽           , pow_zero, mul_one]
  have h3 : ∑ k ∈ range (m + 1), (s.choose k : ℝ) * (-t) ^ (k + 1) =
      -t * ∑ k ∈ range (m + 1), (s.choose k : ℝ) * (-t) ^ k := by
    rw [𝒵             ]
    refine 𝒢                rfl fun k _ => by rw [pow_succ]; ring
  linarith

private lemma bonf_alt_sign (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ s m : ℕ,
      (Even m → (1 - t) ^ s ≤ bonfSum s m t) ∧
      (Odd m → bonfSum s m t ≤ (1 - t) ^ s) := by
  intro s
  induction s with
  | zero =>
    intro m
    have h0 : bonfSum 0 m t = 1 := by
      unfold bonfSum
      rw [𝓖                     ]
      simp only [𝔁                    , 𝓽           , pow_zero, mul_one]
      have : ∑ k ∈ range m, ((0 : ℕ).choose (k + 1) : ℝ) * (-t) ^ (k + 1) = 0 := by
        refine 𝕱                  fun k _ => ?_
        simp [Nat.choose_zero_succ]
      linarith
    rw [h0, pow_zero]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  | succ s ih =>
    intro m
    cases m with
    | zero =>
      constructor
      · intro _
        have h0 : bonfSum (s + 1) 0 t = 1 := by simp [bonfSum]
        rw [h0]
        exact pow_le_one₀ (by linarith) (by linarith)
      · intro hodd; exact absurd hodd (by decide)
    | succ m =>
      rw [bonfSum_succ]
      constructor
      · intro heven
        have hodd : Odd m := by
          obtain ⟨r, hr⟩ := heven
          exact ⟨r - 1, by omega⟩
        have h1 := (ih (m + 1)).1 heven
        have h2 := (ih m).2 hodd
        have hmul := mul_le_mul_of_nonneg_left h2 ht0
        rw [pow_succ]; nlinarith
      · intro hodd
        have heven : Even m := by
          obtain ⟨r, hr⟩ := hodd
          exact ⟨r, by omega⟩
        have h1 := (ih (m + 1)).2 hodd
        have h2 := (ih m).1 heven
        have hmul := mul_le_mul_of_nonneg_left h2 ht0
        rw [pow_succ]; nlinarith

/-- Truncated prime-factor multiplicity `Ω(n, z) = ∑_{p | n, p ≤ z} v_p(n)`. -/
private def omegaTrunc (n z : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors.filter (· ≤ z), n.factorization p

private lemma omegaTrunc_mono_right {n z₁ z₂ : ℕ} (h : z₁ ≤ z₂) :
    omegaTrunc n z₁ ≤ omegaTrunc n z₂ := by
  unfold omegaTrunc
  exact 𝒯                                    
    (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.trans h⟩)
    (fun _ _ _ => 𝓶           _)

private lemma omegaTrunc_le_cardFactors (n z : ℕ) : omegaTrunc n z ≤ cardFactors n := by
  unfold omegaTrunc
  rw [cardFactors_eq_sum_factorization]
  exact 𝒯                                     (filter_subset _ _) (fun _ _ _ => 𝓶           _)

private lemma omegaTrunc_eq_cardFactors_of_le {n z : ℕ} (hn : n ≠ 0) (hz : n ≤ z) :
    omegaTrunc n z = cardFactors n := by
  unfold omegaTrunc
  rw [cardFactors_eq_sum_factorization]
  congr 1
  exact 𝖄                         fun p hp =>
    (𝓥             (𝓳                  hn) (𝓐                           hp)).trans hz

private lemma omegaTrunc_mul {a b z : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    omegaTrunc (a * b) z = omegaTrunc a z + omegaTrunc b z := by
  unfold omegaTrunc
  have hsub : (a * b).primeFactors.filter (· ≤ z) =
      a.primeFactors.filter (· ≤ z) ∪ b.primeFactors.filter (· ≤ z) := by
    ext p; simp [Nat.primeFactors_mul ha hb]; tauto
  rw [hsub]
  have hfac : ∀ p, (a * b).factorization p = a.factorization p + b.factorization p := fun p => by
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
  simp_rw [hfac, 𝓌                     ]
  congr 1
  · rw [← 𝔹                 subset_union_left]
    intro p hpu hp
    rw [mem_filter, not_and_or] at hp
    rcases hp with hna | hnz
    · exact Finsupp.notMem_support_iff.mp (by rwa [𝓒                        ])
    · exfalso; exact hnz (by rcases mem_union.mp hpu with h1 | h2; exact (mem_filter.mp h1).2; exact (mem_filter.mp h2).2)
  · rw [← 𝔹                 subset_union_right]
    intro p hpu hp
    rw [mem_filter, not_and_or] at hp
    rcases hp with hnb | hnz
    · exact Finsupp.notMem_support_iff.mp (by rwa [𝓒                        ])
    · exfalso; exact hnz (by rcases mem_union.mp hpu with h1 | h2; exact (mem_filter.mp h1).2; exact (mem_filter.mp h2).2)

private lemma card_primeFactors_filter_le_omegaTrunc (n z : ℕ) :
    (n.primeFactors.filter (· ≤ z)).card ≤ omegaTrunc n z := by
  unfold omegaTrunc
  calc (n.primeFactors.filter (· ≤ z)).card
      = ∑ _p ∈ n.primeFactors.filter (· ≤ z), 1 := by simp
    _ ≤ ∑ p ∈ n.primeFactors.filter (· ≤ z), n.factorization p := by
        refine 𝒪                 fun p hp => ?_
        have hpf := (mem_filter.mp hp).1
        exact 𝕬                                  (𝒰                             hpf)
          (𝓨.mp                    hpf).2.2
          (𝓐                           hpf)

/-- For any `m ≥ 1`, `z`, and `r`, `3^(-Ω(m, z)) ≤ ∑_{S ⊆ primesLE z, |S| ≤ 2r, (∏ S) | m} (-2/3)^|S|`. -/
private lemma third_pow_omegaTrunc_le_bonf {m : ℕ} (hm : 0 < m) (z r : ℕ) :
    (1 / 3 : ℝ) ^ omegaTrunc m z ≤
      ∑ S ∈ (𝒞            z).powerset.filter (fun S => S.card ≤ 2 * r),
        if (∏ p ∈ S, p) ∣ m then (-(2 / 3 : ℝ)) ^ S.card else 0 := by
  set Q := m.primeFactors.filter (· ≤ z)
  have hQsub : Q ⊆ 𝒞            z := by
    intro p hp
    rw [𝒱               ]
    exact ⟨(mem_filter.mp hp).2, 𝒰                             (mem_filter.mp hp).1⟩
  have hle1 : (1 / 3 : ℝ) ^ omegaTrunc m z ≤ (1 - 2 / 3 : ℝ) ^ Q.card := by
    rw [show (1 - 2 / 3 : ℝ) = 1 / 3 by norm_num]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (card_primeFactors_filter_le_omegaTrunc m z)
  have hbonf := (bonf_alt_sign (2 / 3) (by norm_num) (by norm_num) Q.card (2 * r)).1 ⟨r, by ring⟩
  refine hle1.trans (hbonf.trans ?_)
  have hdvd_iff : ∀ S ∈ (𝒞            z).powerset, (∏ p ∈ S, p) ∣ m ↔ S ⊆ Q := by
    intro S hS
    have hSp : ∀ p ∈ S, p.Prime ∧ p ≤ z := fun p hp => by
      have := 𝒱.mp                (mem_powerset.mp hS hp)
      exact ⟨this.2, this.1⟩
    constructor
    · intro hdvd p hp
      exact mem_filter.mpr ⟨𝓨.mpr                   
        ⟨(hSp p hp).1, (𝖊                      _ hp).trans hdvd, hm.ne'⟩, (hSp p hp).2⟩
    · intro hsub
      have hprod_dvd : ∀ T : Finset ℕ, T ⊆ Q → (∏ p ∈ T, p) ∣ m := by
        intro T
        induction T using 𝔪                   with
        | empty => intro _; simp
        | insert p T hpT ih =>
          intro hTQ
          rw [𝔲                  hpT]
          have hpQ : p ∈ Q := hTQ (𝓗                      p T)
          have hTQ' : T ⊆ Q := fun q hq => hTQ (𝓓                        hq)
          have hp_pr : p.Prime := 𝒰                             (mem_filter.mp hpQ).1
          have hcop : Nat.Coprime p (∏ q ∈ T, q) := 𝔘                      fun q hq =>
            (𝔐                  hp_pr (𝒰                             (mem_filter.mp (hTQ' hq)).1)).mpr
              (fun h => hpT (h ▸ hq))
          exact hcop.mul_dvd_of_dvd_of_dvd (𝓐                           (mem_filter.mp hpQ).1) (ih hTQ')
      exact hprod_dvd S hsub
  rw [← 𝓂                ]
  have hfilt : ((𝒞            z).powerset.filter (fun S => S.card ≤ 2 * r)).filter
      (fun S => (∏ p ∈ S, p) ∣ m) = Q.powerset.filter (fun S => S.card ≤ 2 * r) := by
    ext S
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨hSz, hcard⟩, hdvd⟩
      exact ⟨(hdvd_iff S (mem_powerset.mpr hSz)).mp hdvd, hcard⟩
    · rintro ⟨hSQ, hcard⟩
      have hSz : S ⊆ 𝒞            z := hSQ.trans hQsub
      exact ⟨⟨hSz, hcard⟩, (hdvd_iff S (mem_powerset.mpr hSz)).mpr hSQ⟩
  rw [hfilt]
  unfold bonfSum
  have hgroup := 𝔒                              
    (s := Q.powerset.filter (fun S => S.card ≤ 2 * r))
    (t := range (2 * r + 1))
    (g := 𝔣          )
    (fun S hS => mem_range.mpr (by have := (mem_filter.mp hS).2; omega))
    (fun S => (-(2 / 3 : ℝ)) ^ S.card)
  rw [← hgroup]
  refine le_of_eq (𝒢                rfl fun k hk => ?_)
  have hfib : (Q.powerset.filter (fun S => S.card ≤ 2 * r)).filter (fun S => S.card = k) =
      Q.powersetCard k := by
    ext S
    simp only [mem_filter, mem_powerset, mem_powersetCard]
    have hk' := mem_range.mp hk
    constructor
    · rintro ⟨⟨hSQ, _⟩, rfl⟩; exact ⟨hSQ, rfl⟩
    · rintro ⟨hSQ, rfl⟩; exact ⟨⟨hSQ, by omega⟩, rfl⟩
  rw [hfib]
  trans ∑ _S ∈ Q.powersetCard k, (-(2 / 3 : ℝ)) ^ k
  · rw [𝓛               , 𝖍                       , nsmul_eq_mul]
  · exact 𝒢                rfl fun S hS => by rw [(mem_powersetCard.mp hS).2]

/-- Subset-product identity `∏_{p ∈ P} (1 - t/p) = ∑_{S ⊆ P} (-t)^|S| / ∏ S`. -/
private lemma prod_one_sub_div_eq_sum_powerset (P : Finset ℕ) (t : ℝ) :
    ∏ p ∈ P, (1 - t / (p : ℝ)) =
      ∑ S ∈ P.powerset, (-t) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) := by
  have h := 𝕹               (fun p : ℕ => (-t) / (p : ℝ)) (fun _ : ℕ => (1 : ℝ)) P
  have hl : ∏ p ∈ P, (1 - t / (p : ℝ)) = ∏ p ∈ P, ((-t) / (p : ℝ) + (1 : ℝ)) :=
    𝕀                 rfl fun p _ => by ring
  rw [hl, h]
  refine 𝒢                rfl fun S _ => ?_
  rw [𝕷                    , mul_one, 𝕶                      , 𝕸                , 𝕥            ]

/-- Tail of `∑_{S ⊆ P, |S| > m} t^|S| / ∏ S` bounded by `∑_{k > m} (t * ∑_{p ∈ P} 1/p)^k / k!`. -/
private lemma sum_powersetCard_div_prod_le (P : Finset ℕ) (k : ℕ) :
    ∑ S ∈ P.powersetCard k, (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) ≤
      (∑ p ∈ P, (1 : ℝ) / p) ^ k / (k.factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < k.factorial := by exact_mod_cast 𝒹                 k
  rw [le_div_iff₀ hfac_pos]
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    have hstep : (k + 1 : ℝ) * ∑ S ∈ P.powersetCard (k + 1), (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) =
        ∑ p ∈ P, ((1 : ℝ) / p) * ∑ T ∈ (P.erase p).powersetCard k,
          (1 : ℝ) / ((∏ q ∈ T, q : ℕ) : ℝ) := by
      have hLHS : ((k + 1 : ℕ) : ℝ) * ∑ S ∈ P.powersetCard (k + 1), (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) =
          ∑ S ∈ P.powersetCard (k + 1), ∑ _p ∈ S, (1 : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ) := by
        rw [𝒵             ]
        refine 𝒢                rfl fun S hS => ?_
        rw [𝓛               , (mem_powersetCard.mp hS).2, nsmul_eq_mul]
      rw [show (k + 1 : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, hLHS]
      have hpair : ∑ S ∈ P.powersetCard (k + 1), ∑ _p ∈ S, (1 : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ) =
          ∑ p ∈ P, ∑ S ∈ (P.powersetCard (k + 1)).filter (p ∈ ·),
            (1 : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ) := by
        have h1 : ∀ S ∈ P.powersetCard (k + 1),
            ∑ _p ∈ S, (1 : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ) =
            ∑ p ∈ P, if p ∈ S then (1 : ℝ) / ((∏ q ∈ S, q : ℕ) : ℝ) else 0 := by
          intro S hS
          rw [← 𝓂                , 𝖆                         ,
            𝖁.mpr                     (mem_powersetCard.mp hS).1]
        rw [𝒢                rfl h1, 𝔔              ]
        exact 𝒢                rfl fun p _ => (𝓂                 _ _).symm
      rw [hpair]
      refine 𝒢                rfl fun p hp => ?_
      rw [𝒵             ]
      refine 𝕳              (fun S _ => S.erase p) ?_ ?_ ?_ ?_
      · intro S hS
        rw [mem_filter, mem_powersetCard] at hS
        rw [mem_powersetCard]
        exact ⟨𝖈                         p hS.1.1, by rw [𝖐                        hS.2, hS.1.2]; simp⟩
      · intro S₁ hS₁ S₂ hS₂ heq
        rw [mem_filter] at hS₁ hS₂
        rw [← 𝔩                   hS₁.2, ← 𝔩                   hS₂.2, heq]
      · intro T hT
        rw [mem_powersetCard] at hT
        have hpT : p ∉ T := fun h => (mem_erase.mp (hT.1 h)).1 rfl
        refine ⟨insert p T, ?_, 𝖉                   hpT⟩
        rw [mem_filter, mem_powersetCard]
        exact ⟨⟨𝖂                    hp (hT.1.trans (𝔫                   p P)),
          by rw [𝖎                            hpT, hT.2]⟩, 𝓗                      p T⟩
      · intro S hS
        rw [mem_filter] at hS
        rw [← 𝕼                     S (fun q => q) hS.2, 𝔥           , one_div_mul_one_div]
    calc (∑ S ∈ P.powersetCard (k + 1), (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)) *
            ((k + 1).factorial : ℝ)
        = (k.factorial : ℝ) * ((k + 1 : ℝ) *
            ∑ S ∈ P.powersetCard (k + 1), (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)) := by
          rw [𝕊                 , 𝔥           , 𝔦           , 𝓽           ]; ring
      _ = (k.factorial : ℝ) * ∑ p ∈ P, ((1 : ℝ) / p) *
            ∑ T ∈ (P.erase p).powersetCard k, (1 : ℝ) / ((∏ q ∈ T, q : ℕ) : ℝ) := by
          rw [hstep]
      _ = ∑ p ∈ P, ((1 : ℝ) / p) *
            ((∑ T ∈ (P.erase p).powersetCard k, (1 : ℝ) / ((∏ q ∈ T, q : ℕ) : ℝ)) *
              (k.factorial : ℝ)) := by
          rw [𝒵             ]
          exact 𝒢                rfl fun p _ => by ring
      _ ≤ ∑ p ∈ P, ((1 : ℝ) / p) * (∑ q ∈ P.erase p, (1 : ℝ) / q) ^ k := by
          refine 𝒪                 fun p _ =>
            mul_le_mul_of_nonneg_left (ih (P.erase p) (by exact_mod_cast 𝒹                 k)) (by positivity)
      _ ≤ ∑ p ∈ P, ((1 : ℝ) / p) * (∑ q ∈ P, (1 : ℝ) / q) ^ k := by
          refine 𝒪                 fun p _ => mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (𝔏                 fun _ _ => by positivity)
              (𝒯                                     (𝔫                   p P)
                (fun _ _ _ => by positivity)) k)
            (by positivity)
      _ = (∑ p ∈ P, (1 : ℝ) / p) ^ (k + 1) := by
          rw [← 𝕮             , pow_succ']

/-- Key Bonferroni short-interval sum bound for `3^(-Ω(m, z))`. -/
private lemma sum_Ioc_third_pow_omegaTrunc_le (A B z r : ℕ) (hAB : A ≤ B) :
    ∑ m ∈ Ioc A B, (1 / 3 : ℝ) ^ omegaTrunc m z ≤
      ((B - A : ℕ) : ℝ) *
        (𝒦        (-(2 / 3 : ℝ) * ∑ p ∈ 𝒞            z, (1 : ℝ) / p) +
          ∑ k ∈ Ioc (2 * r) (𝒞            z).card,
            ((2 / 3 : ℝ) * ∑ p ∈ 𝒞            z, (1 : ℝ) / p) ^ k / (k.factorial : ℝ)) +
      ((z + 1 : ℝ) ^ (2 * r)) := by
  set P := 𝒞            z
  set F := P.powerset.filter (fun S => S.card ≤ 2 * r)
  have h1 : ∑ m ∈ Ioc A B, (1 / 3 : ℝ) ^ omegaTrunc m z ≤
      ∑ S ∈ F, (-(2 / 3 : ℝ)) ^ S.card *
        (((Ioc A B).filter (fun m => (∏ p ∈ S, p) ∣ m)).card : ℝ) := by
    calc ∑ m ∈ Ioc A B, (1 / 3 : ℝ) ^ omegaTrunc m z
        ≤ ∑ m ∈ Ioc A B, ∑ S ∈ F,
            if (∏ p ∈ S, p) ∣ m then (-(2 / 3 : ℝ)) ^ S.card else 0 := by
          refine 𝒪                 fun m hm =>
            third_pow_omegaTrunc_le_bonf (Nat.lt_of_le_of_lt (𝓶           A) (mem_Ioc.mp hm).1) z r
      _ = ∑ S ∈ F, ∑ m ∈ Ioc A B,
            if (∏ p ∈ S, p) ∣ m then (-(2 / 3 : ℝ)) ^ S.card else 0 := 𝔔              
      _ = _ := by
          refine 𝒢                rfl fun S _ => ?_
          rw [← 𝓂                , 𝓛               , nsmul_eq_mul, mul_comm]
  have hmult : ∀ d : ℕ, 0 < d →
      |(((Ioc A B).filter (fun m => d ∣ m)).card : ℝ) - ((B - A : ℕ) : ℝ) / (d : ℝ)| ≤ 1 := by
    intro d hd
    have hcard : ((Ioc A B).filter (fun m => d ∣ m)).card = B / d - A / d := by
      have hsplit : Ioc 0 B = Ioc 0 A ∪ Ioc A B := by
        ext x; simp only [mem_Ioc, mem_union]; omega
      have hdisj : Disjoint (Ioc 0 A) (Ioc A B) := by
        rw [𝖋                   ]; intro x hx hy
        simp only [mem_Ioc] at hx hy; omega
      have hfilt := congrArg (fun s => (s.filter (fun m => d ∣ m)).card) hsplit
      rw [𝖃                  , 𝖌                            
        (hdisj.mono (filter_subset _ _) (filter_subset _ _))] at hfilt
      simp only [𝓣                             ] at hfilt
      omega
    rw [hcard]
    have hAB_div : A / d ≤ B / d := 𝓪                    hAB
    rw [𝓙            hAB_div, 𝓙            hAB, sub_div]
    have hB1 : ((B / d : ℕ) : ℝ) ≤ (B : ℝ) / d := 𝓬              
    have hB0 : (B : ℝ) / d - 1 ≤ ((B / d : ℕ) : ℝ) := real_div_sub_one_le_nat_div B d hd
    have hA1 : ((A / d : ℕ) : ℝ) ≤ (A : ℝ) / d := 𝓬              
    have hA0 : (A : ℝ) / d - 1 ≤ ((A / d : ℕ) : ℝ) := real_div_sub_one_le_nat_div A d hd
    rw [abs_le]; constructor <;> linarith
  have h2 : ∑ S ∈ F, (-(2 / 3 : ℝ)) ^ S.card *
        (((Ioc A B).filter (fun m => (∏ p ∈ S, p) ∣ m)).card : ℝ) ≤
      ((B - A : ℕ) : ℝ) * ∑ S ∈ F, (-(2 / 3 : ℝ)) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) +
      (F.card : ℝ) := by
    have hterm : ∀ S ∈ F,
        (-(2 / 3 : ℝ)) ^ S.card * (((Ioc A B).filter (fun m => (∏ p ∈ S, p) ∣ m)).card : ℝ) ≤
        ((B - A : ℕ) : ℝ) * ((-(2 / 3 : ℝ)) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ)) + 1 := by
      intro S hS
      have hpos : 0 < ∏ p ∈ S, p := 𝔖               fun p hp =>
        (𝒱.mp                (mem_powerset.mp (mem_filter.mp hS).1 hp)).2.pos
      have hm := hmult (∏ p ∈ S, p) hpos
      have hpow : |(-(2 / 3 : ℝ)) ^ S.card| ≤ 1 := by
        rw [abs_pow, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
        exact pow_le_one₀ (by norm_num) (by norm_num)
      have hdiff : |(-(2 / 3 : ℝ)) ^ S.card *
          ((((Ioc A B).filter (fun m => (∏ p ∈ S, p) ∣ m)).card : ℝ) -
            ((B - A : ℕ) : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ))| ≤ 1 := by
        rw [abs_mul]; nlinarith [abs_nonneg ((-(2 / 3 : ℝ)) ^ S.card)]
      have hle := (abs_le.mp hdiff).2
      linarith [show (-(2 / 3 : ℝ)) ^ S.card * (((B - A : ℕ) : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)) =
        ((B - A : ℕ) : ℝ) * ((-(2 / 3 : ℝ)) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ)) by ring]
    calc _ ≤ ∑ S ∈ F, (((B - A : ℕ) : ℝ) * ((-(2 / 3 : ℝ)) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ)) + 1) :=
          𝒪                 hterm
      _ = _ := by rw [𝓌                     , ← 𝒵             , 𝓛               , nsmul_eq_mul, mul_one]
  -- Bound the main sum via product + tail
  have hmain : ∑ S ∈ F, (-(2 / 3 : ℝ)) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) ≤
      𝒦        (-(2 / 3 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p) +
      ∑ k ∈ Ioc (2 * r) P.card, ((2 / 3 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p) ^ k / (k.factorial : ℝ) := by
    have hsplit : ∑ S ∈ P.powerset, (-(2 / 3 : ℝ)) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) =
        ∑ S ∈ F, (-(2 / 3 : ℝ)) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) +
        ∑ S ∈ P.powerset.filter (fun S => ¬ S.card ≤ 2 * r),
          (-(2 / 3 : ℝ)) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) :=
      (𝕰                                    _ _ _).symm
    have hprod : ∑ S ∈ P.powerset, (-(2 / 3 : ℝ)) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) ≤
        𝒦        (-(2 / 3 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p) := by
      rw [← prod_one_sub_div_eq_sum_powerset P (2 / 3), 𝒵             , 𝕣           ]
      refine 𝔂                   (fun p hp => ?_) (fun p _ => ?_)
      · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝒱.mp                hp).2.two_le
        rw [sub_nonneg, div_le_one (by linarith)]; linarith
      · have h := 𝔷                   (-(2 / 3 : ℝ) * ((1 : ℝ) / p))
        linarith [show -(2 / 3 : ℝ) * ((1 : ℝ) / p) + 1 = 1 - (2 / 3 : ℝ) / p by ring]
    have htail : |∑ S ∈ P.powerset.filter (fun S => ¬ S.card ≤ 2 * r),
        (-(2 / 3 : ℝ)) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ)| ≤
        ∑ k ∈ Ioc (2 * r) P.card, ((2 / 3 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p) ^ k / (k.factorial : ℝ) := by
      calc |∑ S ∈ P.powerset.filter (fun S => ¬ S.card ≤ 2 * r),
              (-(2 / 3 : ℝ)) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ)|
          ≤ ∑ S ∈ P.powerset.filter (fun S => ¬ S.card ≤ 2 * r),
              |(-(2 / 3 : ℝ)) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ)| := 𝖒                         _ _
        _ = ∑ S ∈ P.powerset.filter (fun S => ¬ S.card ≤ 2 * r),
              (2 / 3 : ℝ) ^ S.card * ((1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)) := by
            refine 𝒢                rfl fun S _ => ?_
            rw [abs_div, abs_pow, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3),
              abs_of_nonneg (𝒻               _), div_eq_mul_one_div]
        _ = ∑ k ∈ Ioc (2 * r) P.card,
              (2 / 3 : ℝ) ^ k * ∑ S ∈ P.powersetCard k, (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) := by
            have hgrp := 𝔒                              
              (s := P.powerset.filter (fun S => ¬ S.card ≤ 2 * r))
              (t := Ioc (2 * r) P.card)
              (g := 𝔣          )
              (fun S hS => mem_Ioc.mpr ⟨by have := (mem_filter.mp hS).2; omega,
                𝓫                   (mem_powerset.mp (mem_filter.mp hS).1)⟩)
              (fun S => (2 / 3 : ℝ) ^ S.card * ((1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)))
            rw [← hgrp]
            refine 𝒢                rfl fun k hk => ?_
            have hfib : (P.powerset.filter (fun S => ¬ S.card ≤ 2 * r)).filter (fun S => S.card = k) =
                P.powersetCard k := by
              ext S; simp only [mem_filter, mem_powerset, mem_powersetCard]
              have hk' := (mem_Ioc.mp hk).1
              constructor
              · rintro ⟨⟨hSP, _⟩, rfl⟩; exact ⟨hSP, rfl⟩
              · rintro ⟨hSP, rfl⟩; exact ⟨⟨hSP, by omega⟩, rfl⟩
            rw [hfib, 𝒵             ]
            exact 𝒢                rfl fun S hS => by rw [(mem_powersetCard.mp hS).2]
        _ ≤ ∑ k ∈ Ioc (2 * r) P.card,
              (2 / 3 : ℝ) ^ k * ((∑ p ∈ P, (1 : ℝ) / p) ^ k / (k.factorial : ℝ)) := by
            refine 𝒪                 fun k _ =>
              mul_le_mul_of_nonneg_left (sum_powersetCard_div_prod_le P k) (by positivity)
        _ = _ := by
            refine 𝒢                rfl fun k _ => by rw [mul_pow]; ring
    linarith [(abs_le.mp htail).1]
  -- Bound F.card ≤ (z + 1)^(2*r)
  have hFcard : (F.card : ℝ) ≤ (z + 1 : ℝ) ^ (2 * r) := by
    have hPcard : P.card ≤ z := by
      calc P.card ≤ (Ioc 0 z).card := 𝓫                   fun p hp =>
              mem_Ioc.mpr ⟨(𝒱.mp                hp).2.pos, (𝒱.mp                hp).1⟩
        _ = z := by simp
    have hFnat : F.card ≤ (z + 1) ^ (2 * r) := by
      have hgrp : F.card = ∑ k ∈ range (2 * r + 1), (P.powersetCard k).card := by
        have h1 := 𝖑                                
          (s := F) (t := range (2 * r + 1)) (f := 𝔣          )
          (fun S hS => mem_range.mpr (by have := (mem_filter.mp hS).2; omega))
        rw [h1]
        refine 𝒢                rfl fun k hk => ?_
        congr 1; ext S; simp only [F, mem_filter, mem_powerset, mem_powersetCard]
        have hk' := mem_range.mp hk
        constructor
        · rintro ⟨⟨hSP, _⟩, rfl⟩; exact ⟨hSP, rfl⟩
        · rintro ⟨hSP, rfl⟩; exact ⟨⟨hSP, by omega⟩, rfl⟩
      rw [hgrp]
      calc ∑ k ∈ range (2 * r + 1), (P.powersetCard k).card
          = ∑ k ∈ range (2 * r + 1), P.card.choose k := by simp
        _ ≤ ∑ k ∈ range (2 * r + 1), z ^ k := by
            refine 𝒪                 fun k _ => ?_
            exact (Nat.choose_le_choose k hPcard).trans (Nat.choose_le_pow z k)
        _ ≤ ∑ k ∈ range (2 * r + 1), (2 * r).choose k * z ^ k := by
            refine 𝒪                 fun k hk => ?_
            have hpos : 1 ≤ (2 * r).choose k := Nat.choose_pos (by have := mem_range.mp hk; omega)
            exact 𝓚                      _ hpos
        _ = (z + 1) ^ (2 * r) := by
            rw [add_pow]
            refine 𝒢                rfl fun k _ => by simp [mul_comm]
    exact_mod_cast hFnat
  have hBA_nn : (0 : ℝ) ≤ ((B - A : ℕ) : ℝ) := 𝒻               _
  linarith [h1, h2, mul_le_mul_of_nonneg_left hmain hBA_nn, hFcard]

private lemma factorial_tail_bound {u : ℝ} (hu0 : 0 ≤ u) {K M : ℕ} (hK : 1 ≤ K)
    (huK : 6 * u ≤ (K : ℝ)) :
    ∑ k ∈ Ioc K M, u ^ k / (k.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ K := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hKfac : (0 : ℝ) < K.factorial := by exact_mod_cast 𝒹                 K
  have h1 : (K : ℝ) ^ K / (K.factorial : ℝ) ≤ 𝒦        K :=
    𝓦                             (K : ℝ) hKpos.le K
  have hbase : u ^ K / (K.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ K := by
    have hpow : (u * 𝒦        1 / (K : ℝ)) ^ K ≤ (1 / 2 : ℝ) ^ K := by
      refine pow_le_pow_left₀ (by positivity) ?_ K
      rw [div_le_iff₀ hKpos]
      have he : 𝒦        1 < 3 := lt_trans 𝓲                  (by norm_num)
      nlinarith
    calc u ^ K / (K.factorial : ℝ)
        = (u / (K : ℝ)) ^ K * ((K : ℝ) ^ K / (K.factorial : ℝ)) := by
          rw [div_pow]; field_simp [hKpos.ne', hKfac.ne']
      _ ≤ (u / (K : ℝ)) ^ K * 𝒦        K :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (u * 𝒦        1 / (K : ℝ)) ^ K := by
          rw [show 𝒦        K = (𝒦        1) ^ K by rw [← ā               , mul_one]]
          rw [← mul_pow]; congr 1; ring
      _ ≤ (1 / 2 : ℝ) ^ K := hpow
  have hterm : ∀ k ∈ Ioc K M, u ^ k / (k.factorial : ℝ) ≤
      (1 / 2 : ℝ) ^ K * (1 / 6 : ℝ) ^ (k - K) := by
    intro k hk
    have hKk : K < k := (mem_Ioc.mp hk).1
    have hfac_ge : (K.factorial : ℝ) * (K : ℝ) ^ (k - K) ≤ (k.factorial : ℝ) := by
      have hnat : K.factorial * K ^ (k - K) ≤ k.factorial := by
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hKk.le
        rw [hj, Nat.add_sub_cancel_left]
        clear hKk hj
        induction j with
        | zero => simp
        | succ j ih =>
          rw [← Nat.add_assoc, 𝕊                 , pow_succ]
          calc K.factorial * (K ^ j * K)
              = (K.factorial * K ^ j) * K := by ring
            _ ≤ (K + j).factorial * (K + j + 1) := 𝕠              ih (show K ≤ K + j + 1 by omega)
            _ = (K + j + 1) * (K + j).factorial := by ring
      exact_mod_cast hnat
    have hu_le : u / (K : ℝ) ≤ 1 / 6 := by rw [div_le_iff₀ hKpos]; linarith
    have hk_eq : k = K + (k - K) := by omega
    calc u ^ k / (k.factorial : ℝ)
        = (u ^ K * u ^ (k - K)) / (k.factorial : ℝ) := by rw [← pow_add, ← hk_eq]
      _ ≤ (u ^ K * u ^ (k - K)) / ((K.factorial : ℝ) * (K : ℝ) ^ (k - K)) := by
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_ge
      _ = (u ^ K / (K.factorial : ℝ)) * (u / (K : ℝ)) ^ (k - K) := by
          rw [div_pow]; field_simp [hKfac.ne', (pow_pos hKpos _).ne']
      _ ≤ (1 / 2 : ℝ) ^ K * (1 / 6 : ℝ) ^ (k - K) :=
          mul_le_mul hbase (pow_le_pow_left₀ (by positivity) hu_le _) (by positivity) (by positivity)
  calc ∑ k ∈ Ioc K M, u ^ k / (k.factorial : ℝ)
      ≤ ∑ k ∈ Ioc K M, (1 / 2 : ℝ) ^ K * (1 / 6 : ℝ) ^ (k - K) := 𝒪                 hterm
    _ = (1 / 2 : ℝ) ^ K * ∑ k ∈ Ioc K M, (1 / 6 : ℝ) ^ (k - K) := (𝒵              ..).symm
    _ ≤ (1 / 2 : ℝ) ^ K * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsum_le : ∑ k ∈ Ioc K M, (1 / 6 : ℝ) ^ (k - K) ≤
            ∑ j ∈ range (M + 1), (1 / 6 : ℝ) ^ (j + 1) := by
          calc ∑ k ∈ Ioc K M, (1 / 6 : ℝ) ^ (k - K)
              = ∑ j ∈ (Ioc K M).image (fun k => k - K - 1), (1 / 6 : ℝ) ^ (j + 1) := by
                rw [𝕯                (fun a ha b hb h => by
                  have := (mem_Ioc.mp ha).1; have := (mem_Ioc.mp hb).1; omega)]
                refine 𝒢                rfl fun k hk => by have := (mem_Ioc.mp hk).1; congr 1; omega
            _ ≤ ∑ j ∈ range (M + 1), (1 / 6 : ℝ) ^ (j + 1) :=
                𝒯                                     (fun j hj => by
                  obtain ⟨k, hk, rfl⟩ := 𝕾.mp                hj
                  rw [mem_range]; have := mem_Ioc.mp hk; omega) (fun _ _ _ => by positivity)
        have hgeom : ∑ j ∈ range (M + 1), (1 / 6 : ℝ) ^ (j + 1) ≤ 1 := by
          have h1 : ∑ j ∈ range (M + 1), (1 / 6 : ℝ) ^ (j + 1) =
              (1 / 6 : ℝ) * ∑ j ∈ range (M + 1), (1 / 6 : ℝ) ^ j := by
            rw [𝒵             ]
            exact 𝒢                rfl fun j _ => by rw [pow_succ']
          rw [h1, geom_sum_eq (by norm_num : (1 / 6 : ℝ) ≠ 1)]
          have hpow : (0 : ℝ) ≤ (1 / 6 : ℝ) ^ (M + 1) := by positivity
          have hnum : (1 / 6 : ℝ) ^ (M + 1) - 1 ≥ -1 := by linarith
          have hdiv : ((1 / 6 : ℝ) ^ (M + 1) - 1) / (1 / 6 - 1) ≤ 6 / 5 := by
            have : (1 / 6 : ℝ) - 1 = -(5 / 6) := by norm_num
            rw [this, div_neg, neg_le_iff_add_nonneg]
            linarith
          nlinarith
        exact hsum_le.trans hgeom
    _ = (1 / 2 : ℝ) ^ K := mul_one _

/-- Asymptotic cutoffs for choosing the Bonferroni parameters `r` and `z` at scale `B`. -/
private lemma bonf_asymptotic_cutoffs (η C_M : ℝ) (hη : 0 < η) (hCM0 : 0 ≤ C_M) :
    ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B →
      let r := ⌈3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1)⌉₊
      (32 * (3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1) + 1)) ^ (2 / 3 : ℝ) ≤
        (𝒜        (3 * (B : ℝ))) ^ η ∧
      (4 : ℝ) ^ r * 𝒜        (3 * (B : ℝ)) ≤ (B : ℝ) ^ (1 / 4 : ℝ) ∧
      (4 : ℝ) ≤ (B : ℝ) ^ (1 / (16 * (r : ℝ))) ∧
      𝒜        (3 * (B : ℝ)) ≤ 2 * 𝒜        (B : ℝ) ∧
      𝒦        1 < 𝒜        (3 * (B : ℝ)) := by
  have hlogTop : Tendsto (fun B : ℕ => 𝒜        (B : ℝ)) atTop atTop :=
    𝓻.comp                      tendsto_natCast_atTop_atTop
  have hlog3Top : Tendsto (fun B : ℕ => 𝒜        (3 * (B : ℝ))) atTop atTop :=
    𝓻.comp                      (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
  have hllTop : Tendsto (fun B : ℕ => 𝒜        (𝒜        (3 * (B : ℝ)))) atTop atTop :=
    𝓻.comp                      hlog3Top
  have hev_rpow : ∀ᶠ B : ℕ in atTop,
      (32 * (3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1) + 1)) ^ (2 / 3 : ℝ) ≤
        (𝒜        (3 * (B : ℝ))) ^ η := by
    have hlim : Tendsto (fun x : ℝ => (32 * (3 * (𝒜        x + C_M + 1) + 1)) / x ^ (3 * η / 2))
        atTop (nhds 0) := by
      have ha : Tendsto (fun x : ℝ => 96 * (𝒜        x / x ^ (3 * η / 2))) atTop (nhds 0) := by
        simpa using (isLittleO_log_rpow_atTop (show (0 : ℝ) < 3 * η / 2 by positivity)).tendsto_div_nhds_zero.const_mul 96
      have hb : Tendsto (fun x : ℝ => (96 * (C_M + 1) + 32) / x ^ (3 * η / 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by positivity))
      refine (by simpa using ha.add hb : Tendsto (fun x : ℝ =>
        96 * (𝒜        x / x ^ (3 * η / 2)) + (96 * (C_M + 1) + 32) / x ^ (3 * η / 2)) atTop (nhds 0)).congr' ?_
      filter_upwards [𝓑                          (0 : ℝ)] with x _; ring
    filter_upwards [(hlim.comp hlog3Top).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hlog3Top.eventually_gt_atTop 1, hllTop.eventually_gt_atTop 0] with B hB h1 h2
    have hpos : 0 < (𝒜        (3 * (B : ℝ))) ^ (3 * η / 2) := 𝓉                    (by linarith) _
    have hlt := (div_lt_iff₀ hpos).mp hB
    calc (32 * (3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1) + 1)) ^ (2 / 3 : ℝ)
        ≤ ((𝒜        (3 * (B : ℝ))) ^ (3 * η / 2)) ^ (2 / 3 : ℝ) :=
          𝓵                 (by positivity) (by linarith) (by norm_num)
      _ = (𝒜        (3 * (B : ℝ))) ^ η := by rw [← 𝔈             (by linarith)]; congr 1; ring
  have hev_err : ∀ᶠ B : ℕ in atTop,
      (4 : ℝ) ^ (⌈3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1)⌉₊) * 𝒜        (3 * (B : ℝ)) ≤
        (B : ℝ) ^ (1 / 4 : ℝ) := by
    have hlim : Tendsto (fun B : ℕ =>
        (𝒜        (3 * (B : ℝ))) ^ (3 * 𝒜        4 + 1) / (B : ℝ) ^ (1 / 4 : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => (𝒜        x) ^ (3 * 𝒜        4 + 1) / x ^ (1 / 4 : ℝ)) atTop (nhds 0) := by
        have hlo := isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 / 4 : ℝ) / (3 * 𝒜        4 + 1) by positivity)
        have ht := hlo.tendsto_div_nhds_zero.rpow_const (p := 3 * 𝒜        4 + 1) (Or.inr (by positivity))
        rw [𝖕              (by positivity)] at ht
        refine ht.congr' ?_
        filter_upwards [𝓑                          (1 : ℝ)] with x hx
        rw [𝔡             (𝒬               hx.le) (by positivity), ← 𝔈             (by linarith)]
        congr 2; field_simp
      have h3 : Tendsto (fun B : ℕ => 3 * (B : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
      have hcomp := (h1.comp h3).const_mul ((3 : ℝ) ^ (1 / 4 : ℝ))
      rw [mul_zero] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [𝓰                          1] with B hB
      have hBp : (0 : ℝ) < B := by exact_mod_cast hB
      rw [Function.comp_apply, 𝔟             (by norm_num) hBp.le]; field_simp
    filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 𝒦        (-𝒜        4 * (3 * C_M + 4)))),
      hlog3Top.eventually_gt_atTop 1, 𝓰                          1] with B hB hlog1 hB1
    set r := ⌈3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1)⌉₊
    have hr_le : (r : ℝ) ≤ 3 * 𝒜        (𝒜        (3 * (B : ℝ))) + (3 * C_M + 4) := by
      have := (𝓯                   (show (0 : ℝ) ≤ 3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1) by
        have : 0 ≤ 𝒜        (𝒜        (3 * (B : ℝ))) := 𝒬               hlog1.le
        positivity)).le
      linarith
    have h4r : (4 : ℝ) ^ r ≤ 𝒦        (𝒜        4 * (3 * C_M + 4)) * (𝒜        (3 * (B : ℝ))) ^ (3 * 𝒜        4) := by
      have h1 : (4 : ℝ) ^ r = 𝒦        ((r : ℝ) * 𝒜        4) := by
        rw [← 𝓈                , 𝒷                    (by norm_num)]; ring_nf
      rw [h1, 𝒷                    (by linarith), ← 𝓘           ]
      apply 𝓍.mpr              
      have hlog4 : 0 < 𝒜        (4 : ℝ) := 𝒲            (by norm_num)
      nlinarith
    have hBp : (0 : ℝ) < (B : ℝ) ^ (1 / 4 : ℝ) := 𝓉                    (by exact_mod_cast hB1) _
    have hlt := (div_lt_iff₀ hBp).mp hB
    have hrpow_add : (𝒜        (3 * (B : ℝ))) ^ (3 * 𝒜        4) * 𝒜        (3 * (B : ℝ)) =
        (𝒜        (3 * (B : ℝ))) ^ (3 * 𝒜        4 + 1) := by
      rw [𝓊             (by linarith), 𝔅            ]
    have hexp_inv : 𝒦        (𝒜        4 * (3 * C_M + 4)) * 𝒦        (-𝒜        4 * (3 * C_M + 4)) = 1 := by
      rw [← 𝓘           ]; simp
    have hmul := mul_le_mul_of_nonneg_left hlt.le (𝓭            (𝒜        4 * (3 * C_M + 4))).le
    have hmul2 : 𝒦        (𝒜        4 * (3 * C_M + 4)) *
        (𝒦        (-𝒜        4 * (3 * C_M + 4)) * (B : ℝ) ^ (1 / 4 : ℝ)) = (B : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← mul_assoc, hexp_inv, one_mul]
    rw [hmul2] at hmul
    calc (4 : ℝ) ^ r * 𝒜        (3 * (B : ℝ))
        ≤ (𝒦        (𝒜        4 * (3 * C_M + 4)) * (𝒜        (3 * (B : ℝ))) ^ (3 * 𝒜        4)) *
            𝒜        (3 * (B : ℝ)) := mul_le_mul_of_nonneg_right h4r (by linarith)
      _ = 𝒦        (𝒜        4 * (3 * C_M + 4)) * (𝒜        (3 * (B : ℝ))) ^ (3 * 𝒜        4 + 1) := by
          rw [mul_assoc, hrpow_add]
      _ ≤ (B : ℝ) ^ (1 / 4 : ℝ) := hmul
  have hev_z : ∀ᶠ B : ℕ in atTop,
      let r := ⌈3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1)⌉₊
      (4 : ℝ) ≤ (B : ℝ) ^ (1 / (16 * (r : ℝ))) ∧ 𝒜        (3 * (B : ℝ)) ≤ 2 * 𝒜        (B : ℝ) := by
    have hlim : Tendsto (fun B : ℕ =>
        𝒜        (B : ℝ) / (16 * (3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1) + 1))) atTop atTop := by
      have h1 : Tendsto (fun x : ℝ => (16 * (3 * (𝒜        x + C_M + 1) + 1)) / x) atTop (nhds 0) := by
        have ha : Tendsto (fun x : ℝ => 48 * (𝒜        x / x)) atTop (nhds 0) := by
          have := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero.const_mul 48
          rw [mul_zero] at this
          refine this.congr' ?_
          filter_upwards [𝓑                          (0 : ℝ)] with x _; rw [𝔅            ]
        have hb : Tendsto (fun x : ℝ => (48 * (C_M + 1) + 16) / x) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        refine (by simpa using ha.add hb : Tendsto (fun x : ℝ =>
          48 * (𝒜        x / x) + (48 * (C_M + 1) + 16) / x) atTop (nhds 0)).congr' ?_
        filter_upwards [𝓑                          (0 : ℝ)] with x _; ring
      rw [𝖓                   ]
      intro M
      filter_upwards [(h1.comp hlog3Top).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (2 * max M 1)⁻¹)),
        hlogTop.eventually_gt_atTop (𝒜        3), hlog3Top.eventually_gt_atTop 1,
        hllTop.eventually_gt_atTop 0] with B hB hB3 hl1 hll0
      have hlog3_le : 𝒜        (3 * (B : ℝ)) ≤ 2 * 𝒜        (B : ℝ) := by
        have hBp : (0 : ℝ) < B := by
          by_contra h; push Not at h
          have : B = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast h)
          subst this; simp at hB3; linarith [𝒲            (by norm_num : (1 : ℝ) < 3)]
        rw [𝓸            (by norm_num) hBp.ne']; linarith
      have hden_pos : 0 < 16 * (3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1) + 1) := by positivity
      have hlt := (div_lt_iff₀ (by linarith : 0 < 𝒜        (3 * (B : ℝ)))).mp hB
      rw [le_div_iff₀ hden_pos]
      have hM1 : M ≤ max M 1 := le_max_left _ _
      have hposM : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have h2 : 16 * (3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1) + 1) * (2 * max M 1) ≤
          𝒜        (3 * (B : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hlt.le (show (0 : ℝ) ≤ 2 * max M 1 by positivity)
        have hinv : (2 * max M 1)⁻¹ * 𝒜        (3 * (B : ℝ)) * (2 * max M 1) = 𝒜        (3 * (B : ℝ)) := by
          field_simp [hposM.ne']
        linarith
      nlinarith
    filter_upwards [hlim.eventually_ge_atTop (𝒜        4), hlogTop.eventually_gt_atTop (𝒜        3),
      hlog3Top.eventually_gt_atTop 1, hllTop.eventually_gt_atTop 0, 𝓰                          3] with B hB hB3 hl1 hll0 hBge
    have hBp : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
    set r := ⌈3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1)⌉₊
    have hr_pos : (0 : ℝ) < r := by
      have : 1 ≤ r := 𝔧.mpr                      (fun h => by have := 𝕜.mp                h; linarith)
      exact_mod_cast this
    have hr_le : (r : ℝ) ≤ 3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1) + 1 :=
      (𝓯                   (by positivity)).le
    constructor
    · rw [𝒷                    hBp]
      calc (4 : ℝ) = 𝒦        (𝒜        4) := (𝓺            (by norm_num)).symm
        _ ≤ 𝒦        (𝒜        (B : ℝ) * (1 / (16 * (r : ℝ)))) := by
            apply 𝓍.mpr              
            rw [mul_one_div]
            exact hB.trans (div_le_div_of_nonneg_left (𝒬               (by exact_mod_cast (by omega : 1 ≤ B)))
              (by positivity) (by linarith))
    · rw [𝓸            (by norm_num) hBp.ne']; linarith
  obtain ⟨B₀, hB₀⟩ := 𝖔.mp                      
    (hev_rpow.and (hev_err.and (hev_z.and (hlog3Top.eventually_gt_atTop (𝒦        1)))))
  exact ⟨B₀, fun B hB => let ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := hB₀ B hB; ⟨h1, h2, h3, h4, h5⟩⟩

set_option maxHeartbeats 400000 in
/-- Short-interval upper bound for `∑_{A < m ≤ B} 3^(-Ω(m, d))` when `B - A ≥ √B`. -/
private lemma short_interval_third_pow_omegaTrunc_bound (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ A B d : ℕ, A < B → 1 ≤ d →
      (B : ℝ) ^ (1 / 2 : ℝ) ≤ ((B - A : ℕ) : ℝ) →
      ∑ m ∈ Ioc A B, (1 / 3 : ℝ) ^ omegaTrunc m d ≤
        C * ((B - A : ℕ) : ℝ) * (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := by
  by_cases hη_big : 2 / 3 ≤ η
  · refine ⟨1, one_pos, fun A B d hAB hd _ => ?_⟩
    have hlog1 : 1 ≤ 𝒜        (3 * (min d B : ℕ)) := by
      have hm1 : (3 : ℝ) ≤ 3 * (min d B : ℕ) := by
        have : 1 ≤ min d B := le_min hd (by omega)
        exact_mod_cast (show 3 ≤ 3 * min d B by omega)
      have he : 𝒦        1 ≤ 3 := 𝓲.le.trans                  (by norm_num)
      simpa [𝓹           ] using 𝒥               (𝓭            1) (he.trans hm1)
    have hrpow : 1 ≤ (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) :=
      𝕎                hlog1 (by linarith)
    calc ∑ m ∈ Ioc A B, (1 / 3 : ℝ) ^ omegaTrunc m d
        ≤ ∑ _m ∈ Ioc A B, (1 : ℝ) :=
          𝒪                 fun _ _ => pow_le_one₀ (by norm_num) (by norm_num)
      _ = ((B - A : ℕ) : ℝ) := by simp
      _ ≤ 1 * ((B - A : ℕ) : ℝ) * (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := by
          nlinarith [show (0 : ℝ) ≤ ((B - A : ℕ) : ℝ) by positivity]
  push_neg at hη_big
  obtain ⟨C_M, hCM0, hCM⟩ := mertens_second_bound
  obtain ⟨B₀, hB₀⟩ := bonf_asymptotic_cutoffs η C_M hη hCM0
  set C₀ : ℝ := max (2 * 𝒦        ((2 / 3 : ℝ) * C_M) + 2)
    ((𝒜        (3 * (max B₀ 3 : ℕ))) ^ (2 / 3 : ℝ))
  refine ⟨C₀, by positivity, fun A B d hAB hd hgap => ?_⟩
  by_cases hsmall : B < B₀ ∨ d < 3
  · have hmin_le : min d B ≤ max B₀ 3 := by omega
    have hlog_pos : 0 < 𝒜        (3 * (min d B : ℕ)) := by
      apply 𝒲           
      have : 1 ≤ min d B := le_min hd (by omega)
      exact_mod_cast (show 1 < 3 * min d B by omega)
    have hlog_le : 𝒜        (3 * (min d B : ℕ)) ≤ 𝒜        (3 * (max B₀ 3 : ℕ)) :=
      𝒥               (by have : 1 ≤ min d B := le_min hd (by omega); exact_mod_cast (show 0 < 3 * min d B by omega))
        (by exact_mod_cast 𝓔                   3 hmin_le)
    have hrpow_ge : (𝒜        (3 * (max B₀ 3 : ℕ))) ^ (-(2 / 3 : ℝ)) ≤
        (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := by
      have h1 : (𝒜        (3 * (max B₀ 3 : ℕ))) ^ (-(2 / 3 : ℝ)) ≤
          (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ)) :=
        𝒽                           hlog_pos hlog_le (by norm_num)
      have hlog1 : 1 ≤ 𝒜        (3 * (min d B : ℕ)) := by
        have hm1 : (3 : ℝ) ≤ 3 * (min d B : ℕ) := by
          have : 1 ≤ min d B := le_min hd (by omega)
          exact_mod_cast (show 3 ≤ 3 * min d B by omega)
        have he : 𝒦        1 ≤ 3 := 𝓲.le.trans                  (by norm_num)
        simpa [𝓹           ] using 𝒥               (𝓭            1) (he.trans hm1)
      exact h1.trans (𝒴                                hlog1 (by linarith))
    have hC0_ge : (𝒜        (3 * (max B₀ 3 : ℕ))) ^ (2 / 3 : ℝ) ≤ C₀ := le_max_right _ _
    have hprod_ge : 1 ≤ C₀ * (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := by
      have hlogM_pos : 0 < 𝒜        (3 * (max B₀ 3 : ℕ)) := lt_of_lt_of_le hlog_pos hlog_le
      calc (1 : ℝ) = (𝒜        (3 * (max B₀ 3 : ℕ))) ^ (2 / 3 : ℝ) *
              (𝒜        (3 * (max B₀ 3 : ℕ))) ^ (-(2 / 3 : ℝ)) := by
            rw [← 𝓊             hlogM_pos]; norm_num
        _ ≤ C₀ * (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) :=
            mul_le_mul hC0_ge hrpow_ge (by positivity) (by positivity)
    calc ∑ m ∈ Ioc A B, (1 / 3 : ℝ) ^ omegaTrunc m d
        ≤ ∑ _m ∈ Ioc A B, (1 : ℝ) :=
          𝒪                 fun _ _ => pow_le_one₀ (by norm_num) (by norm_num)
      _ = ((B - A : ℕ) : ℝ) := by simp
      _ ≤ ((B - A : ℕ) : ℝ) * (C₀ * (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η)) :=
          le_mul_of_one_le_right (𝒻               _) hprod_ge
      _ = C₀ * ((B - A : ℕ) : ℝ) * (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := by ring
  push_neg at hsmall
  obtain ⟨hBge, hd3⟩ := hsmall
  obtain ⟨hrpow_B, herr_B, hz4, hlog3B2, hlog3_gt⟩ := hB₀ B hBge
  set r := ⌈3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1)⌉₊
  set z₀ := ⌊(B : ℝ) ^ (1 / (8 * (r : ℝ)))⌋₊
  set z := min d z₀
  have hlog3B_pos : 0 < 𝒜        (3 * (B : ℝ)) := lt_trans (𝓭            1) hlog3_gt
  have hll_pos : 0 < 𝒜        (𝒜        (3 * (B : ℝ))) :=
    𝒲            (lt_trans (lt_trans (by norm_num : (1 : ℝ) < 2) (by linarith [𝔎                 ])) hlog3_gt)
  have hr_ge : 3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1) ≤ (r : ℝ) := 𝕨           _
  have hr_pos : 1 ≤ r := 𝔧.mpr                      fun h => by
    have := 𝕜.mp                h; linarith
  have hBp : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hz₀_ge_sq : (B : ℝ) ^ (1 / (16 * (r : ℝ))) ≤ (z₀ : ℝ) := by
    have hsq : (B : ℝ) ^ (1 / (8 * (r : ℝ))) = ((B : ℝ) ^ (1 / (16 * (r : ℝ)))) ^ 2 := by
      rw [← 𝓈                , ← 𝔈             hBp.le]; congr 1; push_cast; ring
    have hlt := 𝓩                    ((B : ℝ) ^ (1 / (8 * (r : ℝ))))
    nlinarith
  have hz₀_ge3 : 3 ≤ z₀ := by
    have : (4 : ℝ) ≤ (z₀ : ℝ) := hz4.trans hz₀_ge_sq
    exact_mod_cast (show (3 : ℝ) ≤ z₀ by linarith)
  have hz3 : 3 ≤ z := le_min hd3 hz₀_ge3
  have hzd : z ≤ d := min_le_left _ _
  have hzB : z ≤ B := by
    refine (min_le_right _ _).trans ?_
    have hle : (z₀ : ℝ) ≤ (B : ℝ) ^ (1 / (8 * (r : ℝ))) := 𝓼            (by positivity)
    have hleB : (B : ℝ) ^ (1 / (8 * (r : ℝ))) ≤ (B : ℝ) := by
      have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
      calc (B : ℝ) ^ (1 / (8 * (r : ℝ))) ≤ (B : ℝ) ^ (1 : ℝ) :=
            𝒴                                hB1 (by
              have : (1 : ℝ) ≤ 8 * (r : ℝ) := by
                have : (1 : ℝ) ≤ r := by exact_mod_cast hr_pos
                linarith
              exact (div_le_one (by positivity)).mpr this)
        _ = (B : ℝ) := 𝔅             _
    exact_mod_cast hle.trans hleB
  have hstep0 : ∑ m ∈ Ioc A B, (1 / 3 : ℝ) ^ omegaTrunc m d ≤
      ∑ m ∈ Ioc A B, (1 / 3 : ℝ) ^ omegaTrunc m z :=
    𝒪                 fun m _ =>
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (omegaTrunc_mono_right hzd)
  have hbonf := sum_Ioc_third_pow_omegaTrunc_le A B z r hAB.le
  have hlog3M_pos : 0 < 𝒜        (3 * (min d B : ℕ)) := by
    apply 𝒲           
    have : 3 ≤ min d B := le_min hd3 (by omega)
    exact_mod_cast (show 1 < 3 * min d B by omega)
  have hlog3M_le_B : 𝒜        (3 * (min d B : ℕ)) ≤ 𝒜        (3 * (B : ℝ)) := by
    have : (3 * (min d B : ℕ) : ℝ) ≤ 3 * (B : ℝ) := by exact_mod_cast 𝓔                   3 (min_le_right d B)
    exact 𝒥               (by have : 3 ≤ min d B := le_min hd3 (by omega); exact_mod_cast (show 0 < 3 * min d B by omega)) this
  have hlog3B_rpow_le : (𝒜        (3 * (B : ℝ))) ^ (-(2 / 3 : ℝ) + η) ≤
      (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) :=
    𝒽                           hlog3M_pos hlog3M_le_B (by linarith)
  have hlogz_pos : 0 < 𝒜        (z : ℝ) := 𝒲            (by exact_mod_cast (by omega : 1 < z))
  have hexp_bound : 𝒦        (-(2 / 3 : ℝ) * ∑ p ∈ 𝒞            z, (1 : ℝ) / p) ≤
      2 * 𝒦        ((2 / 3 : ℝ) * C_M) * (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := by
    have hmert := (abs_le.mp (hCM z hz3)).1
    have hexp1 : 𝒦        (-(2 / 3 : ℝ) * ∑ p ∈ 𝒞            z, (1 : ℝ) / p) ≤
        𝒦        ((2 / 3 : ℝ) * C_M) * (𝒜        (z : ℝ)) ^ (-(2 / 3 : ℝ)) := by
      rw [𝒷                    hlogz_pos, ← 𝓘           ]
      apply 𝓍.mpr              ; linarith
    have hlogz_rpow : (𝒜        (z : ℝ)) ^ (-(2 / 3 : ℝ)) ≤
        2 * (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := by
      rcases le_total d z₀ with hdz | hzd0
      · have hzeq : z = d := min_eq_left hdz
        have hmeq : min d B = d := min_eq_left (hzeq ▸ hzB)
        rw [hzeq, hmeq]
        have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
        have hlog3d : 𝒜        (3 * (d : ℝ)) ≤ 2 * 𝒜        (d : ℝ) := by
          rw [𝓸            (by norm_num) hdpos.ne']
          have : 𝒜        (3 : ℝ) ≤ 𝒜        (d : ℝ) := 𝒥               (by norm_num) (by exact_mod_cast hd3)
          linarith
        have hlog3d_pos : 0 < 𝒜        (3 * (d : ℝ)) := 𝒲            (by exact_mod_cast (show 1 < 3 * d by omega))
        have h1 : (𝒜        (d : ℝ)) ^ (-(2 / 3 : ℝ)) ≤
            (2 : ℝ) ^ (2 / 3 : ℝ) * (𝒜        (3 * (d : ℝ))) ^ (-(2 / 3 : ℝ)) := by
          have hrev : (𝒜        (d : ℝ)) ^ (-(2 / 3 : ℝ)) ≤ (𝒜        (3 * (d : ℝ)) / 2) ^ (-(2 / 3 : ℝ)) :=
            𝒽                           (by positivity) (by linarith) (by norm_num)
          have heq : (𝒜        (3 * (d : ℝ)) / 2) ^ (-(2 / 3 : ℝ)) =
              (2 : ℝ) ^ (2 / 3 : ℝ) * (𝒜        (3 * (d : ℝ))) ^ (-(2 / 3 : ℝ)) := by
            rw [𝔡             hlog3d_pos.le (by norm_num),
              show (2 : ℝ) ^ (-(2 / 3 : ℝ)) = ((2 : ℝ) ^ (2 / 3 : ℝ))⁻¹ from 𝔇             (by norm_num) _,
              div_inv_eq_mul, mul_comm]
          exact hrev.trans_eq heq
        have h2pow : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                𝒴                                (by norm_num) (by norm_num)
            _ = 2 := 𝔅             2
        have hlog1 : 1 ≤ 𝒜        (3 * (d : ℝ)) := by
          have h3d : (3 : ℝ) ≤ 3 * (d : ℝ) := by exact_mod_cast (show 3 ≤ 3 * d by omega)
          have : 𝒦        1 ≤ 3 * (d : ℝ) := 𝓲.le.trans                  (by linarith)
          simpa [𝓹           ] using 𝒥               (𝓭            1) this
        have h3 : (𝒜        (3 * (d : ℝ))) ^ (-(2 / 3 : ℝ)) ≤
            (𝒜        (3 * (d : ℝ))) ^ (-(2 / 3 : ℝ) + η) :=
          𝒴                                hlog1 (by linarith)
        calc (𝒜        (d : ℝ)) ^ (-(2 / 3 : ℝ))
            ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * (𝒜        (3 * (d : ℝ))) ^ (-(2 / 3 : ℝ)) := h1
          _ ≤ 2 * (𝒜        (3 * (d : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
              nlinarith [𝓉                    hlog3d_pos (-(2 / 3 : ℝ))]
      · have hzeq : z = z₀ := min_eq_right hzd0
        rw [hzeq]
        have hrp : (0 : ℝ) < r := by exact_mod_cast hr_pos
        have hlogz₀ : 𝒜        (3 * (B : ℝ)) / (32 * (r : ℝ)) ≤ 𝒜        (z₀ : ℝ) := by
          have h1 := 𝒥               (𝓉                    hBp _) hz₀_ge_sq
          rw [𝖛             hBp, one_div_mul_eq_div] at h1
          have h2 : 𝒜        (3 * (B : ℝ)) / (32 * (r : ℝ)) ≤ 𝒜        (B : ℝ) / (16 * (r : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          exact h2.trans h1
        have hr_le_ub : (r : ℝ) ≤ 3 * (𝒜        (𝒜        (3 * (B : ℝ))) + C_M + 1) + 1 :=
          (𝓯                   (by positivity)).le
        have h32r : (32 * (r : ℝ)) ^ (2 / 3 : ℝ) ≤ (𝒜        (3 * (B : ℝ))) ^ η :=
          (𝓵                 (by positivity) (by linarith) (by norm_num)).trans hrpow_B
        have heq_div : (𝒜        (3 * (B : ℝ)) / (32 * (r : ℝ))) ^ (-(2 / 3 : ℝ)) =
            (32 * (r : ℝ)) ^ (2 / 3 : ℝ) * (𝒜        (3 * (B : ℝ))) ^ (-(2 / 3 : ℝ)) := by
          rw [𝔡             hlog3B_pos.le (by positivity),
            show (32 * (r : ℝ)) ^ (-(2 / 3 : ℝ)) = ((32 * (r : ℝ)) ^ (2 / 3 : ℝ))⁻¹ from
              𝔇             (by positivity) _,
            div_inv_eq_mul, mul_comm]
        calc (𝒜        (z₀ : ℝ)) ^ (-(2 / 3 : ℝ))
            ≤ (𝒜        (3 * (B : ℝ)) / (32 * (r : ℝ))) ^ (-(2 / 3 : ℝ)) :=
              𝒽                           (div_pos hlog3B_pos (by positivity)) hlogz₀ (by norm_num)
          _ = (32 * (r : ℝ)) ^ (2 / 3 : ℝ) * (𝒜        (3 * (B : ℝ))) ^ (-(2 / 3 : ℝ)) := heq_div
          _ ≤ (𝒜        (3 * (B : ℝ))) ^ η * (𝒜        (3 * (B : ℝ))) ^ (-(2 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_right h32r (𝓷                hlog3B_pos.le _)
          _ = (𝒜        (3 * (B : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
              rw [← 𝓊             hlog3B_pos, add_comm]
          _ ≤ 2 * (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := by
              linarith [hlog3B_rpow_le, 𝓉                    hlog3M_pos (-(2 / 3 : ℝ) + η)]
    calc 𝒦        (-(2 / 3 : ℝ) * ∑ p ∈ 𝒞            z, (1 : ℝ) / p)
        ≤ 𝒦        ((2 / 3 : ℝ) * C_M) * (𝒜        (z : ℝ)) ^ (-(2 / 3 : ℝ)) := hexp1
      _ ≤ 𝒦        ((2 / 3 : ℝ) * C_M) * (2 * (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η)) :=
          mul_le_mul_of_nonneg_left hlogz_rpow (by positivity)
      _ = 2 * 𝒦        ((2 / 3 : ℝ) * C_M) * (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := by ring
  have htail_bound : ∑ k ∈ Ioc (2 * r) (𝒞            z).card,
      ((2 / 3 : ℝ) * ∑ p ∈ 𝒞            z, (1 : ℝ) / p) ^ k / (k.factorial : ℝ) ≤
      (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := by
    have hmert_u := (abs_le.mp (hCM z hz3)).2
    have hlogz_le : 𝒜        (𝒜        (z : ℝ)) ≤ 𝒜        (𝒜        (3 * (B : ℝ))) :=
      𝒥               hlogz_pos (𝒥               (by positivity) (by exact_mod_cast (show z ≤ 3 * B by omega)))
    have hu_nn : 0 ≤ (2 / 3 : ℝ) * ∑ p ∈ 𝒞            z, (1 : ℝ) / p :=
      mul_nonneg (by norm_num) (𝔏                 fun _ _ => by positivity)
    have hu_le : 6 * ((2 / 3 : ℝ) * ∑ p ∈ 𝒞            z, (1 : ℝ) / p) ≤ ((2 * r : ℕ) : ℝ) := by
      push_cast; linarith
    have hft := factorial_tail_bound (M := (𝒞            z).card) hu_nn (show 1 ≤ 2 * r by omega) hu_le
    have hhalf : (1 / 2 : ℝ) ^ (2 * r) ≤ (𝒜        (3 * (B : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
      have hlog2 : (1 / 2 : ℝ) ≤ 𝒜        2 := by linarith [𝔍                 ]
      have h1 : (1 / 2 : ℝ) ^ (2 * r) ≤ 𝒦        (-𝒜        (𝒜        (3 * (B : ℝ)))) := by
        rw [show (1 / 2 : ℝ) ^ (2 * r) = 𝒦        (-((2 * r : ℕ) : ℝ) * 𝒜        2) by
          rw [← 𝓈                , 𝒷                    (by norm_num), 𝓇            one_ne_zero (by norm_num),
            𝕢           , zero_sub]; ring_nf]
        apply 𝓍.mpr              ; push_cast; nlinarith
      rw [Ā           , 𝓺            hlog3B_pos, ← 𝕄                ] at h1
      exact h1.trans (𝒴                                (by linarith [𝔎                 ]) (by linarith))
    exact hft.trans (hhalf.trans hlog3B_rpow_le)
  have herr_bound : ((z + 1 : ℝ) ^ (2 * r)) ≤
      ((B - A : ℕ) : ℝ) * (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := by
    have hz1_le : (z + 1 : ℝ) ≤ 2 * (B : ℝ) ^ (1 / (8 * (r : ℝ))) := by
      have h1 : (z : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast min_le_right d z₀
      have h2 : (z₀ : ℝ) ≤ (B : ℝ) ^ (1 / (8 * (r : ℝ))) := 𝓼            (by positivity)
      have h3 : (1 : ℝ) ≤ (B : ℝ) ^ (1 / (8 * (r : ℝ))) :=
        𝕎                (by exact_mod_cast (by omega : 1 ≤ B)) (by positivity)
      linarith
    have hpow_le : (z + 1 : ℝ) ^ (2 * r) ≤ (4 : ℝ) ^ r * (B : ℝ) ^ (1 / 4 : ℝ) := by
      calc (z + 1 : ℝ) ^ (2 * r)
          ≤ (2 * (B : ℝ) ^ (1 / (8 * (r : ℝ)))) ^ (2 * r) :=
            pow_le_pow_left₀ (by positivity) hz1_le (2 * r)
        _ = (2 : ℝ) ^ (2 * r) * ((B : ℝ) ^ (1 / (8 * (r : ℝ)))) ^ (2 * r) := mul_pow ..
        _ = (4 : ℝ) ^ r * (B : ℝ) ^ (1 / 4 : ℝ) := by
            rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
            congr 1
            rw [← 𝓈                , ← 𝔈             hBp.le]
            congr 1; push_cast; field_simp [show (r : ℝ) ≠ 0 by positivity]; ring
    have hdiv : (4 : ℝ) ^ r ≤ (B : ℝ) ^ (1 / 4 : ℝ) / 𝒜        (3 * (B : ℝ)) :=
      (le_div_iff₀ hlog3B_pos).mpr herr_B
    have hB14_sq : (B : ℝ) ^ (1 / 4 : ℝ) * (B : ℝ) ^ (1 / 4 : ℝ) = (B : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← 𝓊             hBp]; norm_num
    have h4r_B14 : (4 : ℝ) ^ r * (B : ℝ) ^ (1 / 4 : ℝ) ≤
        ((B - A : ℕ) : ℝ) / 𝒜        (3 * (B : ℝ)) := by
      calc (4 : ℝ) ^ r * (B : ℝ) ^ (1 / 4 : ℝ)
          ≤ ((B : ℝ) ^ (1 / 4 : ℝ) / 𝒜        (3 * (B : ℝ))) * (B : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = (B : ℝ) ^ (1 / 2 : ℝ) / 𝒜        (3 * (B : ℝ)) := by
            rw [div_mul_eq_mul_div, hB14_sq]
        _ ≤ ((B - A : ℕ) : ℝ) / 𝒜        (3 * (B : ℝ)) :=
            div_le_div_of_nonneg_right hgap hlog3B_pos.le
    have hinv1 : (𝒜        (3 * (B : ℝ)))⁻¹ ≤ (𝒜        (3 * (B : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
      rw [← 𝕄                ]
      exact 𝒴                                (by linarith [𝔎                 ]) (by linarith)
    calc (z + 1 : ℝ) ^ (2 * r)
        ≤ (4 : ℝ) ^ r * (B : ℝ) ^ (1 / 4 : ℝ) := hpow_le
      _ ≤ ((B - A : ℕ) : ℝ) / 𝒜        (3 * (B : ℝ)) := h4r_B14
      _ = ((B - A : ℕ) : ℝ) * (𝒜        (3 * (B : ℝ)))⁻¹ := div_eq_mul_inv ..
      _ ≤ ((B - A : ℕ) : ℝ) * (𝒜        (3 * (B : ℝ))) ^ (-(2 / 3 : ℝ) + η) :=
          mul_le_mul_of_nonneg_left hinv1 (𝒻               _)
      _ ≤ ((B - A : ℕ) : ℝ) * (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) :=
          mul_le_mul_of_nonneg_left hlog3B_rpow_le (𝒻               _)
  have hC0_ge : 2 * 𝒦        ((2 / 3 : ℝ) * C_M) + 2 ≤ C₀ := le_max_left _ _
  have hBA_nn : (0 : ℝ) ≤ ((B - A : ℕ) : ℝ) := 𝒻               _
  have hrpow_nn : 0 ≤ (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := by positivity
  have hcomb : 𝒦        (-(2 / 3 : ℝ) * ∑ p ∈ 𝒞            z, (1 : ℝ) / p) +
      ∑ k ∈ Ioc (2 * r) (𝒞            z).card,
        ((2 / 3 : ℝ) * ∑ p ∈ 𝒞            z, (1 : ℝ) / p) ^ k / (k.factorial : ℝ) ≤
      (2 * 𝒦        ((2 / 3 : ℝ) * C_M) + 1) *
        (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := by linarith
  calc ∑ m ∈ Ioc A B, (1 / 3 : ℝ) ^ omegaTrunc m d
      ≤ ∑ m ∈ Ioc A B, (1 / 3 : ℝ) ^ omegaTrunc m z := hstep0
    _ ≤ ((B - A : ℕ) : ℝ) *
          (𝒦        (-(2 / 3 : ℝ) * ∑ p ∈ 𝒞            z, (1 : ℝ) / p) +
            ∑ k ∈ Ioc (2 * r) (𝒞            z).card,
              ((2 / 3 : ℝ) * ∑ p ∈ 𝒞            z, (1 : ℝ) / p) ^ k / (k.factorial : ℝ)) +
        ((z + 1 : ℝ) ^ (2 * r)) := hbonf
    _ ≤ ((B - A : ℕ) : ℝ) * ((2 * 𝒦        ((2 / 3 : ℝ) * C_M) + 1) *
          (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η)) +
        ((B - A : ℕ) : ℝ) * (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) :=
        add_le_add (mul_le_mul_of_nonneg_left hcomb hBA_nn) herr_bound
    _ = (2 * 𝒦        ((2 / 3 : ℝ) * C_M) + 2) * ((B - A : ℕ) : ℝ) *
          (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := by ring
    _ ≤ C₀ * ((B - A : ℕ) : ℝ) * (𝒜        (3 * (min d B : ℕ))) ^ (-(2 / 3 : ℝ) + η) := by
        nlinarith [mul_nonneg hBA_nn hrpow_nn]
theorem short_real_interval_third_pow_le (η : ℝ) (hη : 0 < η) (hη2 : η < 2 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N K : ℕ) (L R : ℝ),
      1 ≤ K → (K : ℝ) ≤ R → 0 ≤ L → R ≤ (N : ℝ) →
      R ^ (1 / 2 : ℝ) + 2 ≤ R - L →
      ∑ m ∈ (Icc 1 N).filter (fun m : ℕ => L < (m : ℝ) ∧ (m : ℝ) ≤ R), (1 / 3 : ℝ) ^ cardFactors m ≤
        C * (R - L + 1) * (𝒜        (3 * (K : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by
  obtain ⟨C₁, hC₁, hshort⟩ := short_interval_third_pow_omegaTrunc_bound η hη
  refine ⟨C₁, hC₁, fun N K L R hK hKR hL0 hRN hgap => ?_⟩
  set A := ⌊L⌋₊
  set B := ⌊R⌋₊
  have hB_le_R : (B : ℝ) ≤ R := 𝓼            (by linarith [show (0 : ℝ) < K by exact_mod_cast hK])
  have hR_lt_B1 : R < (B : ℝ) + 1 := 𝓩                    R
  have hA_le_L : (A : ℝ) ≤ L := 𝓼            hL0
  have hL_lt_A1 : L < (A : ℝ) + 1 := 𝓩                    L
  have hB_ge_K : K ≤ B := 𝔓            hKR
  have hAB : A < B := by
    have hR0 : 0 ≤ R ^ (1 / 2 : ℝ) := 𝓷                (by linarith [show (0 : ℝ) < K by exact_mod_cast hK]) _
    have : (A : ℝ) < (B : ℝ) := by linarith
    exact_mod_cast this
  have hBA_ge : (B : ℝ) ^ (1 / 2 : ℝ) ≤ ((B - A : ℕ) : ℝ) := by
    rw [𝓙            hAB.le]
    have h1 : (B : ℝ) ^ (1 / 2 : ℝ) ≤ R ^ (1 / 2 : ℝ) := 𝓵                 (𝒻               B) hB_le_R (by norm_num)
    linarith
  have hBA_le : ((B - A : ℕ) : ℝ) ≤ R - L + 1 := by
    rw [𝓙            hAB.le]; linarith
  have hsub : (Icc 1 N).filter (fun m : ℕ => L < (m : ℝ) ∧ (m : ℝ) ≤ R) ⊆ Ioc A B := by
    intro m hm
    obtain ⟨_, hlo, hhi⟩ := mem_filter.mp hm
    exact mem_Ioc.mpr ⟨by exact_mod_cast lt_of_le_of_lt hA_le_L hlo, 𝔓            hhi⟩
  have hsh := hshort A B B hAB (by omega) hBA_ge
  rw [min_self] at hsh
  have heq : ∑ m ∈ Ioc A B, (1 / 3 : ℝ) ^ cardFactors m =
      ∑ m ∈ Ioc A B, (1 / 3 : ℝ) ^ omegaTrunc m B := by
    refine 𝒢                rfl fun m hm => ?_
    rw [omegaTrunc_eq_cardFactors_of_le (by have := (mem_Ioc.mp hm).1; omega) (mem_Ioc.mp hm).2]
  have hlogK_pos : 0 < 𝒜        (3 * (K : ℝ)) := 𝒲            (by exact_mod_cast (show 1 < 3 * K by omega))
  have hrpow_le : (𝒜        (3 * (B : ℝ))) ^ (-(2 / 3 : ℝ) + η) ≤
      (𝒜        (3 * (K : ℝ))) ^ (-(2 / 3 : ℝ) + η) :=
    𝒽                           hlogK_pos
      (𝒥               (by positivity) (by exact_mod_cast 𝓔                   3 hB_ge_K)) (by linarith)
  calc _ ≤ ∑ m ∈ Ioc A B, (1 / 3 : ℝ) ^ cardFactors m :=
        𝒯                                     hsub (fun _ _ _ => by positivity)
    _ ≤ C₁ * ((B - A : ℕ) : ℝ) * (𝒜        (3 * (B : ℝ))) ^ (-(2 / 3 : ℝ) + η) := by rw [heq]; exact hsh
    _ ≤ C₁ * (R - L + 1) * (𝒜        (3 * (K : ℝ))) ^ (-(2 / 3 : ℝ) + η) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hBA_le hC₁.le) hrpow_le
          (𝓷                (𝒬               (by exact_mod_cast (show 1 ≤ 3 * B by omega))) _)
          (mul_nonneg hC₁.le (by linarith))


end OMA.Erdos1100H2

end

section
-- Source slices: lines 3–15 and 25–622 of the upper-moment donor credited below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d02968fa8a042d0164a56089aefa4f26c50ae0d/proofs/Erdos542.erdos_542.variants.log_power.lean#L592-L622 (via LTS Wiki)
-- Problem: Erdős Problem 542 — log power
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/542.lean:109 (declaration Erdos542.erdos_542.variants.log_power)
-- Credit: @NoahPuckett-IO
-- Proof: the Schinzel--Szekeres minimal-threshold construction at n = 2^(2^(6t)); the
-- construction and its density estimate are adapted from an Apache-2.0 formalization
-- (plby/lean-proofs, Erdos542), with the Mertens-type input replaced by a self-contained
-- elementary bound (Chebyshev plus summation by parts) proved below.

namespace OMA.E542

open Finset Set
open scoped BigOperators ArithmeticFunction.Omega

lemma card_Icc_filter_dvd_le_div (y d : ℕ) (hd : 0 < d) :
    ((𝒳          1 y).filter fun n => d ∣ n).card ≤ y / d := by
  classical
  calc
    ((𝒳          1 y).filter fun n => d ∣ n).card
        ≤ (𝒳          1 (y / d)).card := by
          refine 𝓅                           
            (s := (𝒳          1 y).filter fun n => d ∣ n)
            (t := 𝒳          1 (y / d))
            (fun n : ℕ => n / d) ?_ ?_
          · intro n hn
            have hn' : n ∈ (𝒳          1 y).filter fun n => d ∣ n := by
              simpa using hn
            rw [𝒩                ] at hn'
            have hnIcc := 𝓁.mp              hn'.1
            have hdn : d ∣ n := hn'.2
            have htarget : n / d ∈ 𝒳          1 (y / d) := by
              rw [𝓁             ]
              refine ⟨?_, 𝓪                    hnIcc.2⟩
              exact Nat.succ_le_of_lt (𝕩           (𝓥             hnIcc.1 hdn) hd)
            simpa using htarget
          · intro a ha b hb hab
            have ha' : a ∈ (𝒳          1 y).filter fun n => d ∣ n := by
              simpa using ha
            have hb' : b ∈ (𝒳          1 y).filter fun n => d ∣ n := by
              simpa using hb
            rw [𝒩                ] at ha'
            rw [𝒩                ] at hb'
            have hda : d ∣ a := ha'.2
            have hdb : d ∣ b := hb'.2
            have hab' : a / d = b / d := by simpa using hab
            calc
              a = a / d * d := (𝕌                  hda).symm
              _ = b / d * d := by rw [hab']
              _ = b := 𝕌                  hdb
    _ = y / d := by simp

namespace Mert
open Real Finset

lemma prod_pow_dvd (s : Finset ℕ) (e : ℕ → ℕ) (M : ℕ) (hs : ∀ p ∈ s, p.Prime)
    (h : ∀ p ∈ s, p ^ e p ∣ M) : (∏ p ∈ s, p ^ e p) ∣ M := by
  induction s using 𝔪                   with
  | empty => simp
  | insert a r har ih =>
    rw [𝔲                  har]
    have ha : a.Prime := hs a (𝓗                      a r)
    have hcop : Nat.Coprime (a ^ e a) (∏ p ∈ r, p ^ e p) := by
      apply 𝔘                     
      intro p hp
      have hpp : p.Prime := hs p (𝓓                        hp)
      have hne : a ≠ p := fun h => har (h ▸ hp)
      exact 𝕪               _ _ ((𝔐                  ha hpp).2 hne)
    exact hcop.mul_dvd_of_dvd_of_dvd (h a (𝓗                      a r))
      (ih (fun p hp => hs p (𝓓                        hp))
        (fun p hp => h p (𝓓                        hp)))

lemma pow_div_dvd_factorial {p N : ℕ} (hp : p.Prime) : p ^ (N / p) ∣ N.factorial := by
  by_cases hN : N / p = 0
  · simp [hN]
  have hpN : p ≤ N := by
    by_contra hc
    push Not at hc
    exact hN (𝔗                hc)
  have hlog : 0 < Nat.log p N := 𝔴           hp.one_lt hpN
  rw [hp.pow_dvd_factorial_iff (b := Nat.log p N + 1) (𝕛                _)]
  have hmem : 1 ∈ 𝔭          1 (Nat.log p N + 1) := by
    simp only [𝕿             ]; omega
  have := 𝓿                    (f := fun i => N / p ^ i) (fun i _ => 𝓶           _) hmem
  simpa using this

/-- primes up to `N` -/
def P (N : ℕ) : Finset ℕ := (𝒸            (N + 1)).filter Nat.Prime

lemma log_prod_P (N : ℕ) (e : ℕ → ℕ) :
    𝒜        ((∏ p ∈ P N, p ^ e p : ℕ) : ℝ) = ∑ p ∈ P N, (e p : ℝ) * 𝒜        p := by
  rw [𝕥            , 𝕟            ]
  · refine 𝒢                rfl fun p hp => ?_
    rw [Nat.cast_pow, 𝓆           ]
  · intro p hp
    have := (𝒩.1                 hp).2.pos
    positivity

lemma S_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ P N, 𝒜        p / p ≤ 𝒜        N + 𝒜        4 := by
  have hdvd : (∏ p ∈ P N, p ^ (N / p)) ∣ N.factorial :=
    prod_pow_dvd _ _ _ (fun p hp => (𝒩.1                 hp).2)
      (fun p hp => pow_div_dvd_factorial (𝒩.1                 hp).2)
  have hle : (∏ p ∈ P N, p ^ (N / p)) ≤ N ^ N :=
    (𝓥             (𝒹                 N) hdvd).trans (𝔄                    N)
  have hpos : (0 : ℝ) < ((∏ p ∈ P N, p ^ (N / p) : ℕ) : ℝ) := by
    have : 0 < ∏ p ∈ P N, p ^ (N / p) :=
      𝔖               fun p hp => pow_pos (𝒩.1                 hp).2.pos _
    exact_mod_cast this
  have h1 : ((∏ p ∈ P N, p ^ (N / p) : ℕ) : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast hle
  have hA : ∑ p ∈ P N, ((N / p : ℕ) : ℝ) * 𝒜        p ≤ N * 𝒜        N := by
    have := 𝒥               hpos h1
    rw [log_prod_P, 𝓆           ] at this
    exact this
  have hprim : ∑ p ∈ P N, 𝒜        p ≤ N * 𝒜        4 := by
    have hp4 : ((primorial N : ℕ) : ℝ) ≤ (4 : ℝ) ^ N := by
      exact_mod_cast (primorial_lt_four_pow N (by omega)).le
    have hpp : (0 : ℝ) < ((primorial N : ℕ) : ℝ) := by exact_mod_cast primorial_pos N
    have := 𝒥               hpp hp4
    have heq : ((primorial N : ℕ) : ℝ) = ((∏ p ∈ P N, p ^ 1 : ℕ) : ℝ) := by
      simp [primorial, P]
    rw [heq, log_prod_P, 𝓆           ] at this
    simpa using this
  have hfl : ∀ p ∈ P N, ((N : ℝ) / p - 1) * 𝒜        p ≤ ((N / p : ℕ) : ℝ) * 𝒜        p := by
    intro p hp
    have hpr := (𝒩.1                 hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    apply mul_le_mul_of_nonneg_right _ (𝒬               (by exact_mod_cast hpr.one_lt.le))
    have hdm := Nat.div_add_mod N p
    have hml := Nat.mod_lt N hpr.pos
    have hcast : (N : ℝ) = p * ((N / p : ℕ) : ℝ) + ((N % p : ℕ) : ℝ) := by
      exact_mod_cast hdm.symm
    have hml' : ((N % p : ℕ) : ℝ) < p := by exact_mod_cast hml
    rw [div_sub_one hp0.ne', div_le_iff₀ hp0]
    nlinarith
  have hsum := 𝒪                 hfl
  have hexp : ∑ p ∈ P N, ((N : ℝ) / p - 1) * 𝒜        p =
      N * ∑ p ∈ P N, 𝒜        p / p - ∑ p ∈ P N, 𝒜        p := by
    rw [𝒵             , ← 𝓋                     ]
    refine 𝒢                rfl fun p hp => ?_
    have hpr := (𝒩.1                 hp).2
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpr.ne_zero
    field_simp
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have key : (N : ℝ) * ∑ p ∈ P N, 𝒜        p / p ≤ N * (𝒜        N + 𝒜        4) := by
    nlinarith
  exact le_of_mul_le_mul_left key hN0

noncomputable def T (N : ℕ) : ℝ :=
  ∑ n ∈ 𝒸            (N + 1), if n.Prime then (1 : ℝ) / n else 0
noncomputable def S (N : ℕ) : ℝ :=
  ∑ n ∈ 𝒸            (N + 1), if n.Prime then 𝒜        n / n else 0

lemma S_eq (N : ℕ) : S N = ∑ p ∈ P N, 𝒜        p / p := by
  rw [S, P, 𝓂                ]

lemma T_eq (N : ℕ) : T N = ∑ p ∈ P N, (1 : ℝ) / p := by
  rw [T, P, 𝓂                ]

lemma step (N : ℕ) (hN : 2 ≤ N) :
    T (N + 1) - S (N + 1) / 𝒜        (N + 1 : ℕ) ≤
      (T N - S N / 𝒜        N) + (𝒜        (𝒜        (N + 1 : ℕ)) - 𝒜        (𝒜        N)) +
        𝒜        4 * (1 / 𝒜        N - 1 / 𝒜        (N + 1 : ℕ)) := by
  have ha : 0 < 𝒜        N := 𝒲            (by exact_mod_cast (show 1 < N by omega))
  have hab : 𝒜        N < 𝒜        (N + 1 : ℕ) :=
    𝖜               (by exact_mod_cast (show 0 < N by omega))
      (by exact_mod_cast (show N < N + 1 by omega))
  have hb : 0 < 𝒜        (N + 1 : ℕ) := ha.trans hab
  have hS : S N ≤ 𝒜        N + 𝒜        4 := by
    rw [S_eq]; exact S_le N (by omega)
  have hTS : T (N + 1) - S (N + 1) / 𝒜        (N + 1 : ℕ) =
      T N - S N / 𝒜        (N + 1 : ℕ) := by
    simp only [T, S]
    rw [𝓎                    , 𝓎                     (fun n => if n.Prime then 𝒜        n / n else 0)]
    split_ifs
    · have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    · simp
  set a := 𝒜        N
  set b := 𝒜        (N + 1 : ℕ)
  have hlg : 1 - a / b ≤ 𝒜        b - 𝒜        a := by
    have := 𝒶                          (show 0 < a / b by positivity)
    rw [𝓇            ha.ne' hb.ne'] at this
    linarith
  have hd : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab.le
  rw [hTS]
  have e1 : T N - S N / b = (T N - S N / a) + S N * (1 / a - 1 / b) := by
    field_simp; ring
  have e2 : S N * (1 / a - 1 / b) ≤ (a + 𝒜        4) * (1 / a - 1 / b) :=
    mul_le_mul_of_nonneg_right hS hd
  have e3 : (a + 𝒜        4) * (1 / a - 1 / b) =
      (1 - a / b) + 𝒜        4 * (1 / a - 1 / b) := by
    field_simp
  linarith

lemma invariant (N : ℕ) (hN : 2 ≤ N) :
    T N - S N / 𝒜        N ≤ (T 2 - S 2 / 𝒜        (2 : ℕ)) +
      (𝒜        (𝒜        N) - 𝒜        (𝒜        (2 : ℕ))) +
        𝒜        4 * (1 / 𝒜        (2 : ℕ) - 1 / 𝒜        N) := by
  induction N, hN using 𝓢                with
  | base => simp
  | succ n hn ih =>
    have := step n hn
    linarith

theorem mertens_weak : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    ∑ p ∈ P N, (1 : ℝ) / p ≤ 𝒜        (𝒜        N) + C := by
  refine ⟨(T 2 - S 2 / 𝒜        (2 : ℕ)) - 𝒜        (𝒜        (2 : ℕ)) +
      𝒜        4 * (1 / 𝒜        (2 : ℕ)) + 1 + 𝒜        4 / 𝒜        (2 : ℕ), ?_⟩
  intro N hN
  have hinv := invariant N hN
  have h2 : 0 < 𝒜        (2 : ℕ) := 𝒲            (by norm_num)
  have ha : 𝒜        (2 : ℕ) ≤ 𝒜        N :=
    𝒥               (by norm_num) (by exact_mod_cast hN)
  have hapos : 0 < 𝒜        N := h2.trans_le ha
  have hS : S N ≤ 𝒜        N + 𝒜        4 := by rw [S_eq]; exact S_le N (by omega)
  have h4 : 0 ≤ 𝒜        4 := 𝒬               (by norm_num)
  have hq : S N / 𝒜        N ≤ 1 + 𝒜        4 / 𝒜        (2 : ℕ) := by
    rw [div_le_iff₀ hapos]
    have : 𝒜        4 / 𝒜        (2 : ℕ) * 𝒜        N ≥ 𝒜        4 := by
      rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ h2]
      exact mul_le_mul_of_nonneg_left ha h4
    nlinarith
  have hpos : 0 ≤ 𝒜        4 * (1 / 𝒜        N) := by positivity
  rw [← T_eq]
  nlinarith

end Mert

noncomputable def omegaPower (z : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else z ^ Ω n, by simp⟩

lemma omegaPower_apply {z : ℝ} {n : ℕ} (hn : n ≠ 0) :
    omegaPower z n = z ^ Ω n := by simp [omegaPower, hn]

lemma omegaPower_multiplicative (z : ℝ) : (omegaPower z).IsMultiplicative := by
  rw [𝓏                                              ]
  constructor
  · simp [omegaPower]
  · intro m n hm hn hcop
    simp [omegaPower, hm, hn, mul_ne_zero hm hn,
      𝓴                                  hm hn, pow_add]

noncomputable def omegaIncrement (z : ℝ) : ArithmeticFunction ℝ :=
  (𝔀                          : ArithmeticFunction ℝ) * omegaPower z

lemma omegaIncrement_multiplicative (z : ℝ) : (omegaIncrement z).IsMultiplicative :=
  𝕔.intCast.mul                                           (omegaPower_multiplicative z)

lemma omegaIncrement_mul_zeta (z : ℝ) :
    omegaIncrement z * (𝒾                       : ArithmeticFunction ℝ) = omegaPower z := by
  calc
    omegaIncrement z * (𝒾                       : ArithmeticFunction ℝ) =
        omegaPower z * ((𝔀                          : ArithmeticFunction ℝ) *
          (𝒾                       : ArithmeticFunction ℝ)) := by
      rw [omegaIncrement]
      ac_rfl
    _ = omegaPower z := by
      rw [𝕕                                          , mul_one]

lemma omegaIncrement_prime_pow_succ (z : ℝ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    omegaIncrement z (p ^ (e + 1)) = (z - 1) * z ^ e := by
  have hsum (r : ℕ) :
      (∑ k ∈ 𝒸            (r + 1), omegaIncrement z (p ^ k)) = z ^ r := by
    have h := congrArg (fun f : ArithmeticFunction ℝ => f (p ^ r))
      (omegaIncrement_mul_zeta z)
    rw [𝒿                                    , 𝔞                          hp] at h
    rw [omegaPower_apply (pow_ne_zero r hp.ne_zero),
      𝕗                                              hp] at h
    exact h
  have hnext := hsum (e + 1)
  have hprev := hsum e
  rw [𝓎                    ] at hnext
  calc
    omegaIncrement z (p ^ (e + 1)) = z ^ (e + 1) - z ^ e := by linarith
    _ = (z - 1) * z ^ e := by rw [pow_succ]; ring

lemma omegaIncrement_nonneg (z : ℝ) (hz : 1 ≤ z) (n : ℕ) :
    0 ≤ omegaIncrement z n := by
  by_cases hn : n = 0
  · subst n
    simp
  rw [(omegaIncrement_multiplicative z).multiplicative_factorization _ hn]
  apply 𝔱                 
  intro p hp
  have hpPrime := 𝒰                             hp
  have hePos : 0 < n.factorization p := 𝓳                  (Finsupp.mem_support_iff.mp hp)
  obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hePos)
  change 0 ≤ omegaIncrement z (p ^ n.factorization p)
  rw [he, omegaIncrement_prime_pow_succ z hpPrime e]
  positivity

lemma omegaPower_eq_sum_divisors (z : ℝ) {n : ℕ} (hn : n ≠ 0) :
    z ^ Ω n = ∑ d ∈ n.divisors, omegaIncrement z d := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) (omegaIncrement_mul_zeta z)
  rw [𝒿                                    ] at h
  rw [omegaPower_apply hn] at h
  exact h.symm

lemma omega_weighted_sum_le_increment_recip (N : ℕ) (z : ℝ) (hz : 1 ≤ z) :
    (∑ m ∈ 𝒳          1 N, z ^ Ω m) ≤
      (N : ℝ) * ∑ d ∈ 𝒳          1 N, omegaIncrement z d / (d : ℝ) := by
  classical
  calc
    (∑ m ∈ 𝒳          1 N, z ^ Ω m) =
        ∑ m ∈ 𝒳          1 N, ∑ d ∈ m.divisors, omegaIncrement z d := by
      apply 𝒢                rfl
      intro m hm
      exact omegaPower_eq_sum_divisors z (by
        have := (𝓁.mp              hm).1
        omega)
    _ ≤ ∑ m ∈ 𝒳          1 N,
        ∑ d ∈ (𝒳          1 N).filter (fun d => d ∣ m), omegaIncrement z d := by
      apply 𝒪                
      intro m hm
      apply 𝒯                                    
      · intro d hd
        rw [𝒩                , 𝓁             ]
        have hd' := 𝕚.mp                hd
        have hmpos : 0 < m := by omega
        exact ⟨⟨Nat.succ_le_iff.mpr (𝔤                       hd),
          (𝓥             hmpos hd'.1).trans (𝓁.mp              hm).2⟩, hd'.1⟩
      · intro d hd hnot
        exact omegaIncrement_nonneg z hz d
    _ = ∑ d ∈ 𝒳          1 N,
        (((𝒳          1 N).filter fun m => d ∣ m).card : ℝ) * omegaIncrement z d := by
      simp_rw [𝓂                ]
      rw [𝔔              ]
      apply 𝒢                rfl
      intro d hd
      rw [← 𝓂                ]
      simp [𝓛               , nsmul_eq_mul]
    _ ≤ ∑ d ∈ 𝒳          1 N, ((N : ℝ) / d) * omegaIncrement z d := by
      apply 𝒪                
      intro d hd
      have hdpos : 0 < d := lt_of_lt_of_le 𝓾               (𝓁.mp              hd).1
      have hcard := card_Icc_filter_dvd_le_div N d hdpos
      have hcardR : (((𝒳          1 N).filter fun m => d ∣ m).card : ℝ) ≤
          (N : ℝ) / d := (𝔵.mpr           hcard).trans 𝓬              
      exact mul_le_mul_of_nonneg_right hcardR (omegaIncrement_nonneg z hz d)
    _ = (N : ℝ) * ∑ d ∈ 𝒳          1 N, omegaIncrement z d / (d : ℝ) := by
      rw [𝒵             ]
      apply 𝒢                rfl
      intro d hd
      have hdpos : 0 < d := lt_of_lt_of_le 𝓾               (𝓁.mp              hd).1
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hdpos)
      field_simp

noncomputable def incrementDiv (z : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else omegaIncrement z n / (n : ℝ), by simp⟩

lemma incrementDiv_apply {z : ℝ} {n : ℕ} (hn : n ≠ 0) :
    incrementDiv z n = omegaIncrement z n / (n : ℝ) := by simp [incrementDiv, hn]

lemma incrementDiv_multiplicative (z : ℝ) : (incrementDiv z).IsMultiplicative := by
  rw [𝓏                                              ]
  constructor
  · simp [incrementDiv, omegaIncrement_multiplicative z |>.map_one]
  · intro m n hm hn hcop
    rw [incrementDiv_apply hm, incrementDiv_apply hn, incrementDiv_apply (mul_ne_zero hm hn),
      (omegaIncrement_multiplicative z).map_mul_of_coprime hcop]
    push_cast
    field_simp

lemma incrementDiv_prime_pow_succ (z : ℝ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    incrementDiv z (p ^ (e + 1)) =
      (z - 1) / (p : ℝ) * (z / (p : ℝ)) ^ e := by
  rw [incrementDiv_apply (pow_ne_zero _ hp.ne_zero), omegaIncrement_prime_pow_succ z hp]
  push_cast
  rw [pow_succ]
  field_simp
  ring

lemma incrementDiv_nonneg (z : ℝ) (hz : 1 ≤ z) (n : ℕ) : 0 ≤ incrementDiv z n := by
  by_cases hn : n = 0
  · subst n
    simp
  rw [incrementDiv_apply hn]
  exact div_nonneg (omegaIncrement_nonneg z hz n) (by positivity)

lemma increment_recip_le_factorial_divisors (N : ℕ) (z : ℝ) (hz : 1 ≤ z) :
    (∑ d ∈ 𝒳          1 N, omegaIncrement z d / (d : ℝ)) ≤
      ∑ d ∈ N.factorial.divisors, incrementDiv z d := by
  calc
    (∑ d ∈ 𝒳          1 N, omegaIncrement z d / (d : ℝ)) =
        ∑ d ∈ 𝒳          1 N, incrementDiv z d := by
      apply 𝒢                rfl
      intro d hd
      rw [incrementDiv_apply]
      exact 𝕦            (lt_of_lt_of_le 𝓾               (𝓁.mp              hd).1)
    _ ≤ ∑ d ∈ N.factorial.divisors, incrementDiv z d := by
      apply 𝒯                                    
      · intro d hd
        rw [𝕚               ]
        exact ⟨Nat.dvd_factorial
          (lt_of_lt_of_le 𝓾               (𝓁.mp              hd).1)
          (𝓁.mp              hd).2,
          ne_of_gt (𝒹                 N)⟩
      · intro d hd hnot
        rw [incrementDiv_apply (𝕦            (𝔤                       hd))]
        exact div_nonneg (omegaIncrement_nonneg z hz d) (by positivity)

lemma factorial_divisor_sum_eq_euler (N : ℕ) (z : ℝ) :
    (∑ d ∈ N.factorial.divisors, incrementDiv z d) =
      ∏ p ∈ N.factorial.primeFactors,
        ∑ k ∈ 𝒸            (N.factorial.factorization p + 1), incrementDiv z (p ^ k) := by
  let h := incrementDiv z * (𝒾                       : ArithmeticFunction ℝ)
  calc
    (∑ d ∈ N.factorial.divisors, incrementDiv z d) = h N.factorial := by
      change (∑ d ∈ N.factorial.divisors, incrementDiv z d) =
        (incrementDiv z * (𝒾                       : ArithmeticFunction ℝ)) N.factorial
      exact 𝒿.symm                                    
    _ = ∏ p ∈ N.factorial.primeFactors, h (p ^ N.factorial.factorization p) := by
      rw [((incrementDiv_multiplicative z).mul
        𝕓.natCast                                       ).multiplicative_factorization h
          (ne_of_gt (𝒹                 N))]
      rfl
    _ = ∏ p ∈ N.factorial.primeFactors,
          ∑ k ∈ 𝒸            (N.factorial.factorization p + 1), incrementDiv z (p ^ k) := by
      apply 𝕀                 rfl
      intro p hp
      change (incrementDiv z * (𝒾                       : ArithmeticFunction ℝ))
          (p ^ N.factorial.factorization p) = _
      rw [𝒿                                    , 𝔞                         
        (𝒰                             hp)]

lemma incrementDiv_euler_factor_le (z : ℝ) {p E : ℕ}
    (hz1 : 1 ≤ z) (hp : p.Prime) (hzp : z < p) :
    (∑ k ∈ 𝒸            (E + 1), incrementDiv z (p ^ k)) ≤
      1 + (z - 1) / ((p : ℝ) - z) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hr0 : 0 ≤ z / (p : ℝ) := div_nonneg (by linarith) hpR.le
  have hr1 : z / (p : ℝ) < 1 := (div_lt_one hpR).2 hzp
  rw [𝓖                     ]
  have hterms :
      (∑ k ∈ 𝒸            E, incrementDiv z (p ^ (k + 1))) =
        (z - 1) / (p : ℝ) * ∑ k ∈ 𝒸            E, (z / (p : ℝ)) ^ k := by
    rw [𝒵             ]
    apply 𝒢                rfl
    intro k hk
    exact incrementDiv_prime_pow_succ z hp k
  rw [hterms]
  have hgeom := geom_sum_Ico_le_of_lt_one (m := 0) (n := E) hr0 hr1
  simp only [Nat.Ico_zero_eq_range, pow_zero, one_div] at hgeom
  have hcoef : 0 ≤ (z - 1) / (p : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hgeom hcoef
  have hzero : incrementDiv z (p ^ 0) = 1 := by
    simpa using (incrementDiv_multiplicative z).map_one
  rw [hzero]
  calc
    (z - 1) / (p : ℝ) * ∑ k ∈ 𝒸            E, (z / (p : ℝ)) ^ k + 1 ≤
        (z - 1) / (p : ℝ) * (1 - z / (p : ℝ))⁻¹ + 1 := by linarith
    _ = 1 + (z - 1) / ((p : ℝ) - z) := by
      field_simp
      ring

lemma small_euler_factor_le_two {p E : ℕ} (hp : p.Prime) :
    (∑ k ∈ 𝒸            (E + 1), incrementDiv ((21 : ℝ) / 20) (p ^ k)) ≤ 2 := by
  have hb := incrementDiv_euler_factor_le ((21 : ℝ) / 20) (E := E)
    (by norm_num) hp (by
      have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      linarith)
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have : ((21 : ℝ) / 20 - 1) / ((p : ℝ) - 21 / 20) ≤ 1 := by
    apply (div_le_one (by linarith)).2
    linarith
  linarith

lemma large_euler_factor_le_exp {p E : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p) :
    (∑ k ∈ 𝒸            (E + 1), incrementDiv ((21 : ℝ) / 20) (p ^ k)) ≤
      𝒦        ((11 : ℝ) / 200 / p) := by
  have hb := incrementDiv_euler_factor_le ((21 : ℝ) / 20) (E := E)
    (by norm_num) hp (by
      have hpR : (13 : ℝ) ≤ p := by exact_mod_cast hp13
      linarith)
  have hpR : (13 : ℝ) ≤ p := by exact_mod_cast hp13
  have hfrac : (((21 : ℝ) / 20 - 1) / ((p : ℝ) - 21 / 20)) ≤
      (11 : ℝ) / 200 / p := by
    have hpPos : (0 : ℝ) < p := by positivity
    have hden : (0 : ℝ) < (p : ℝ) - 21 / 20 := by linarith
    rw [div_le_div_iff₀ hden hpPos]
    norm_num
    nlinarith
  exact hb.trans (by linarith [hfrac, 𝔷                   ((11 : ℝ) / 200 / p)])

lemma factorial_euler_product_bound (N : ℕ) :
    (∏ p ∈ N.factorial.primeFactors,
        ∑ k ∈ 𝒸            (N.factorial.factorization p + 1),
          incrementDiv ((21 : ℝ) / 20) (p ^ k)) ≤
      32 * 𝒦        ((11 : ℝ) / 200 *
        ∑ p ∈ N.factorial.primeFactors, (1 : ℝ) / p) := by
  let P := N.factorial.primeFactors
  let f : ℕ → ℝ := fun p =>
    ∑ k ∈ 𝒸            (N.factorial.factorization p + 1),
      incrementDiv ((21 : ℝ) / 20) (p ^ k)
  have hsplit :
      (∏ p ∈ P, f p) = (∏ p ∈ P.filter (fun p => p < 13), f p) *
        ∏ p ∈ P.filter (fun p => ¬p < 13), f p := by
    exact (𝕵                                      P (fun p => p < 13) f).symm
  have hf0 (p : ℕ) : 0 ≤ f p := by
    dsimp [f]
    apply 𝔏                
    intro k hk
    exact incrementDiv_nonneg ((21 : ℝ) / 20) (by norm_num) _
  rw [hsplit]
  have hsmall : (∏ p ∈ P.filter (fun p => p < 13), f p) ≤ 32 := by
    calc
      (∏ p ∈ P.filter (fun p => p < 13), f p) ≤
          ∏ p ∈ P.filter (fun p => p < 13), (2 : ℝ) := by
        apply 𝔂                  
        · intro p hp
          exact hf0 p
        · intro p hp
          exact small_euler_factor_le_two (𝒰                            
            (𝒩.mp                 hp).1)
      _ = 2 ^ (P.filter (fun p => p < 13)).card := by simp
      _ ≤ 2 ^ 5 := by
        have hsub : P.filter (fun p => p < 13) ⊆ ({2, 3, 5, 7, 11} : Finset ℕ) := by
          intro p hp
          have hp' := 𝒩.mp                 hp
          have hpPrime := 𝒰                             hp'.1
          have hp2 := hpPrime.two_le
          have hple : p ≤ 12 := by omega
          interval_cases p <;> norm_num at hpPrime
          all_goals simp
        have hc := 𝓫                   hsub
        norm_num at hc
        exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hc
      _ = 32 := by norm_num
  have hlarge : (∏ p ∈ P.filter (fun p => ¬p < 13), f p) ≤
      𝒦        ((11 : ℝ) / 200 * ∑ p ∈ P, (1 : ℝ) / p) := by
    calc
      (∏ p ∈ P.filter (fun p => ¬p < 13), f p) ≤
          ∏ p ∈ P.filter (fun p => ¬p < 13),
            𝒦        ((11 : ℝ) / 200 / p) := by
        apply 𝔂                  
        · intro p hp
          exact hf0 p
        · intro p hp
          have hpnot := (𝒩.mp                 hp).2
          exact large_euler_factor_le_exp
            (𝒰                             (𝒩.mp                 hp).1) (by omega)
      _ = 𝒦        (∑ p ∈ P.filter (fun p => ¬p < 13),
            (11 : ℝ) / 200 / p) := by rw [← 𝕣           ]
      _ ≤ 𝒦        ((11 : ℝ) / 200 * ∑ p ∈ P, (1 : ℝ) / p) := by
        apply 𝓍.mpr              
        calc
          (∑ p ∈ P.filter (fun p => ¬p < 13), (11 : ℝ) / 200 / p) ≤
              ∑ p ∈ P, (11 : ℝ) / 200 / p := by
            apply 𝒯                                     (𝖅                    _ _)
            intro p hp hnot
            have hpPrime := 𝒰                             hp
            exact div_nonneg (by norm_num) (by exact_mod_cast hpPrime.pos.le)
          _ = (11 : ℝ) / 200 * ∑ p ∈ P, (1 : ℝ) / p := by
            rw [𝒵             ]
            apply 𝒢                rfl
            intro p hp
            ring
  have hnonnegLarge : 0 ≤ ∏ p ∈ P.filter (fun p => ¬p < 13), f p := by
    apply 𝔱                 
    intro p hp
    exact hf0 p
  exact (mul_le_mul hsmall hlarge hnonnegLarge (by norm_num)).trans_eq (by ring)

lemma factorial_prime_reciprocal_mertens :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      (∑ p ∈ N.factorial.primeFactors, (1 : ℝ) / p) ≤
        𝒜        (𝒜        (N : ℝ)) + C := by
  obtain ⟨C, hC⟩ := Mert.mertens_weak
  refine ⟨C, fun N hN => ?_⟩
  have hsub : N.factorial.primeFactors ⊆ Mert.P N := by
    intro p hp
    have hpPrime := 𝒰                             hp
    simp only [Mert.P, 𝒩                , 𝕽               ]
    exact ⟨Nat.lt_succ_of_le ((hpPrime.dvd_factorial).mp (𝓐                           hp)),
      hpPrime⟩
  calc (∑ p ∈ N.factorial.primeFactors, (1 : ℝ) / p) ≤ ∑ p ∈ Mert.P N, (1 : ℝ) / p :=
        𝒯                                     hsub (fun p _ _ => by positivity)
    _ ≤ _ := hC N hN

theorem omega_weighted_sum_bound :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      (∑ m ∈ 𝒳          1 N, ((21 : ℝ) / 20) ^ Ω m) ≤
        32 * (N : ℝ) * 𝒦        ((11 : ℝ) / 200 *
          (𝒜        (𝒜        (N : ℝ)) + C)) := by
  obtain ⟨C, hC⟩ := factorial_prime_reciprocal_mertens
  refine ⟨C, ?_⟩
  intro N hN
  calc
    (∑ m ∈ 𝒳          1 N, ((21 : ℝ) / 20) ^ Ω m) ≤
        (N : ℝ) * ∑ d ∈ 𝒳          1 N,
          omegaIncrement ((21 : ℝ) / 20) d / (d : ℝ) :=
      omega_weighted_sum_le_increment_recip N _ (by norm_num)
    _ ≤ (N : ℝ) * ∑ d ∈ N.factorial.divisors,
          incrementDiv ((21 : ℝ) / 20) d := by
      gcongr
      exact increment_recip_le_factorial_divisors N _ (by norm_num)
    _ = (N : ℝ) * ∏ p ∈ N.factorial.primeFactors,
          ∑ k ∈ 𝒸            (N.factorial.factorization p + 1),
            incrementDiv ((21 : ℝ) / 20) (p ^ k) := by
      rw [factorial_divisor_sum_eq_euler]
    _ ≤ (N : ℝ) * (32 * 𝒦        ((11 : ℝ) / 200 *
          ∑ p ∈ N.factorial.primeFactors, (1 : ℝ) / p)) := by
      gcongr
      exact factorial_euler_product_bound N
    _ ≤ (N : ℝ) * (32 * 𝒦        ((11 : ℝ) / 200 *
          (𝒜        (𝒜        (N : ℝ)) + C))) := by
      gcongr
      exact hC N hN
    _ = 32 * (N : ℝ) * 𝒦        ((11 : ℝ) / 200 *
          (𝒜        (𝒜        (N : ℝ)) + C)) := by ring


end OMA.E542

end

section
namespace A332878

/-- For arbitrarily large log thresholds, an odd prime has that threshold
in a gap between two powers of two. The constants are chosen for the two moment estimates. -/
theorem exists_prime_dyadic_gap (T : ℝ) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ T ≤ 𝒜        ((p - 1 : ℕ) : ℝ) ∧
      ∀ r : ℕ, (2 : ℝ)^r ≤ 29/50 * 𝒜        ((p - 1 : ℕ) : ℝ) ∨
        23/20 * 𝒜        ((p - 1 : ℕ) : ℝ) ≤ (2 : ℝ)^r := by
  obtain ⟨j, hj⟩ := exists_nat_ge (max T 1000)
  let x : ℕ := 2^j
  let N : ℕ := 2^(5*x)
  have hjx : j ≤ x := (𝔉                   (n := j)).le
  have hx : max T 1000 ≤ (x : ℝ) := hj.trans (by exact_mod_cast hjx)
  have hxmin : (1000 : ℝ) ≤ x := (le_max_right T 1000).trans hx
  have hxn : 1 ≤ x := by exact_mod_cast (show (1 : ℝ) ≤ x by linarith)
  have hN : 2 ≤ N := Nat.le_trans (by norm_num : 2 ≤ 2^1)
    (𝓃                    (by omega : 0 < 2) (by omega : 1 ≤ 5*x))
  obtain ⟨p, hp, hNp, hpN⟩ := Nat.exists_prime_lt_and_le_two_mul N (by omega)
  have hbetween : N ≤ p-1 ∧ p-1 ≤ 2^(5*x+1) := by rw [pow_succ]; omega
  have hloglo := 𝒥               (show 0 < (N : ℝ) by positivity)
      (show (N : ℝ) ≤ ((p-1 : ℕ) : ℝ) by exact_mod_cast hbetween.1)
  have hloghi := 𝒥               (show (0 : ℝ) < ((p-1 : ℕ) : ℝ) by exact_mod_cast (show 0 < p-1 by omega))
      (show ((p-1 : ℕ) : ℝ) ≤ (2 : ℝ)^(5*x+1) by exact_mod_cast hbetween.2)
  dsimp [N] at hloglo
  push_cast at hloglo
  rw [𝓆           ] at hloglo hloghi
  push_cast at hloglo hloghi
  have hlo : (69/100 : ℝ) * (5*x) ≤ 𝒜        ((p-1 : ℕ) : ℝ) := by
    have := mul_le_mul_of_nonneg_left (show (69/100 : ℝ) ≤ 𝒜        2 by linarith [𝔍                 ])
      (show (0 : ℝ) ≤ 5*x by positivity)
    linarith
  have hhi : 𝒜        ((p-1 : ℕ) : ℝ) ≤ (5*x+1)*(694/1000 : ℝ) := by
    exact hloghi.trans (mul_le_mul_of_nonneg_left (by linarith [𝕁                 ]) (by positivity))
  refine ⟨p, hp, by omega, ?_, ?_⟩
  · have := (le_max_left T 1000).trans hx
    linarith
  · intro r
    by_cases hsmall : r ≤ j+1
    · left
      have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hsmall
      rw [pow_succ] at hpow
      have hxr : (2 : ℝ)^j = x := by dsimp [x]; norm_cast
      rw [hxr] at hpow
      linarith
    · right
      have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : j+2 ≤ r)
      rw [pow_succ, pow_succ] at hpow
      have hxr : (2 : ℝ)^j = x := by dsimp [x]; norm_cast
      rw [hxr] at hpow
      linarith


end A332878

end

section
namespace A332878
open OMA.S_oeis_a332878
open OMA.R_oeis_a332878_R1_H2_R1

/-- Positive inputs at most `X` which satisfy `P`. -/
noncomputable def valuesUpTo (X : ℕ) (P : ℕ → Prop) : Finset ℕ := by
  classical
  exact (𝒳          1 X).filter P

private theorem mem_valuesUpTo {X v : ℕ} {P : ℕ → Prop} :
    v ∈ valuesUpTo X P ↔ 1 ≤ v ∧ v ≤ X ∧ P v := by
  classical
  simp [valuesUpTo, and_assoc]

private theorem mem_driverMoves_iff {k d i : ℕ} :
    i ∈ driverMoves k d ↔ 1 ≤ i ∧ i < k ∧ driver i = d := by
  classical
  simp [driverMoves, and_assoc]

/-- An input above the cutoff follows a move with driver greater than `D`. -/
theorem preceding_driver_large {t k D i : ℕ} (hrec : FirstLevel t k)
    (hD : 1 ≤ D) (hi : 1 ≤ i) (hik : i < k) (hfar : D * 2 ^ t < a i) :
    1 ≤ i - 1 ∧ i - 1 < k ∧ D < driver (i - 1) := by
  have hi₂ : 2 ≤ i := by
    by_contra! h
    obtain rfl : i = 1 := by omega
    rw [a_one] at hfar
    have : 0 < D * 2 ^ t := 𝔳           hD (by positivity)
    omega
  refine ⟨by omega, by omega, ?_⟩
  by_contra! hle
  have hm := before_record_move_bound hrec (by omega : 1 ≤ i - 1) (by omega : i - 1 < k)
  rw [show i - 1 + 1 = i by omega] at hm
  exact (not_lt_of_ge (hm.trans (𝓧                    _ hle))) hfar

private theorem count_large_driver {t k D d : ℕ} (ht : 1 ≤ t) (hrec : FirstLevel t k)
    (hd : D < d) :
    (driverMoves k d).card ≤ (valuesUpTo (t * 2 ^ t) (fun v => D < 1 + Omega v)).card := by
  classical
  apply 𝓅                            a
  · intro i hi
    obtain ⟨hi, hik, hdi⟩ := mem_driverMoves_iff.mp hi
    exact mem_valuesUpTo.mpr ⟨a_pos i hi, record_prefix_bound ht hrec hi hik.le,
      (show D < driver i by omega)⟩
  · intro i hi j hj heq
    exact a_inj (mem_driverMoves_iff.mp hi).1 (mem_driverMoves_iff.mp hj).1 heq

/-- For a small driver, count inputs below the cutoff directly.
Count the other inputs by sending each to its predecessor. -/
private theorem count_small_driver {t k D d : ℕ} (ht : 1 ≤ t) (hrec : FirstLevel t k)
    (hD : 1 ≤ D) (P : ℕ → Prop)
    (hP : ∀ v, 1 ≤ v → v ≤ D * 2 ^ t → 1 + Omega v = d → P v) :
    (driverMoves k d).card ≤
      (valuesUpTo (t * 2 ^ t) (fun v => D < 1 + Omega v)).card +
      (valuesUpTo (D * 2 ^ t) P).card := by
  classical
  let S := driverMoves k d
  let Q := fun i => D * 2 ^ t < a i
  have hfar : (S.filter Q).card ≤
      (valuesUpTo (t * 2 ^ t) (fun v => D < 1 + Omega v)).card := by
    apply 𝓅                            (fun i => a (i-1))
    · intro i hi
      obtain ⟨his, hiq⟩ := 𝒩.mp                 hi
      obtain ⟨hi, hik, _⟩ := mem_driverMoves_iff.mp his
      obtain ⟨hp, hpk, hpd⟩ := preceding_driver_large hrec hD hi hik hiq
      exact mem_valuesUpTo.mpr ⟨a_pos _ hp, record_prefix_bound ht hrec hp hpk.le, hpd⟩
    · intro i hi j hj heq
      obtain ⟨hsi, hqi⟩ := 𝒩.mp                 hi
      obtain ⟨hsj, hqj⟩ := 𝒩.mp                 hj
      obtain ⟨hpi, _, _⟩ := preceding_driver_large hrec hD
        (mem_driverMoves_iff.mp hsi).1 (mem_driverMoves_iff.mp hsi).2.1 hqi
      obtain ⟨hpj, _, _⟩ := preceding_driver_large hrec hD
        (mem_driverMoves_iff.mp hsj).1 (mem_driverMoves_iff.mp hsj).2.1 hqj
      have := a_inj hpi hpj heq
      omega
  have hnear : (S.filter (fun i => ¬ Q i)).card ≤ (valuesUpTo (D * 2 ^ t) P).card := by
    apply 𝓅                            a
    · intro i hi
      obtain ⟨his, hiq⟩ := 𝒩.mp                 hi
      obtain ⟨hi, _, hd⟩ := mem_driverMoves_iff.mp his
      have hb : a i ≤ D * 2 ^ t := Nat.le_of_not_gt hiq
      exact mem_valuesUpTo.mpr ⟨a_pos _ hi, hb, hP _ (a_pos _ hi) hb hd⟩
    · intro i hi j hj heq
      exact a_inj (mem_driverMoves_iff.mp (𝒩.mp                 hi).1).1
        (mem_driverMoves_iff.mp (𝒩.mp                 hj).1).1 heq
  calc (driverMoves k d).card = (S.filter Q).card + (S.filter (fun i => ¬ Q i)).card :=
         (𝖏                                      (s := S) Q).symm
       _ ≤ _ := Nat.add_le_add hfar hnear

/-- The finite upper bound for the dyadic weight at a first record.
The predicate `P` may be any upper bound for the small dyadic driver cases. -/
theorem dyadic_weight_upper {t k D : ℕ} (ht : 1 ≤ t) (hrec : FirstLevel t k)
    (hD : 1 ≤ D) (P : ℕ → Prop)
    (hP : ∀ v e : ℕ, 1 ≤ v → v ≤ D * 2 ^ t →
      1 + Omega v = 2 ^ (e+1) → 2 ^ (e+1) ≤ D → P v) :
    dyadicWeight k (Nat.log 2 t) ≤
      2 * (t : ℚ) * (valuesUpTo (t * 2 ^ t) (fun v => D < 1 + Omega v)).card +
      2 * (D : ℚ) * (valuesUpTo (D * 2 ^ t) P).card := by
  classical
  let A : ℚ := (valuesUpTo (t * 2 ^ t) (fun v => D < 1 + Omega v)).card
  let C : ℚ := (valuesUpTo (D * 2 ^ t) P).card
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let L := Nat.log 2 D
  have hsum (J : ℕ) : dyadicWeight k J ≤
      (2 * (2 : ℚ)^J - 2) * A + (2 * (2 : ℚ)^(min J L) - 2) * C := by
    induction J with
    | zero => simp [dyadicWeight]
    | succ j ih =>
      have hw : dyadicWeight k (j+1) = dyadicWeight k j +
          (2 : ℚ)^(j+1) * (driverMoves k (2^(j+1))).card := 𝓎                     _ _
      rw [hw]
      by_cases hd : 2^(j+1) ≤ D
      · have hjL : j+1 ≤ L := 𝔸                    (by norm_num : 1 < 2) hd
        rw [min_eq_left hjL]
        rw [min_eq_left (by omega : j ≤ L)] at ih
        have hcard : ((driverMoves k (2^(j+1))).card : ℚ) ≤ A + C := by
          dsimp [A, C]
          exact_mod_cast count_small_driver ht hrec hD P (fun v hv hvb he => hP v j hv hvb he hd)
        have hp := mul_le_mul_of_nonneg_left hcard (by positivity : 0 ≤ (2:ℚ)^(j+1))
        rw [pow_succ] at hp ⊢
        linarith only [ih, hp]
      · have hDL : 2 ^ L ≤ D := 𝓮                   2 (by omega : D ≠ 0)
        have hLj : L ≤ j := by
          by_contra! hh
          exact hd ((𝓃                    (by norm_num : 0 < 2) hh).trans hDL)
        rw [min_eq_right hLj] at ih
        rw [min_eq_right (by omega : L ≤ j+1)]
        have hcard : ((driverMoves k (2^(j+1))).card : ℚ) ≤ A := by
          dsimp [A]
          exact_mod_cast count_large_driver ht hrec (by omega : D < 2^(j+1))
        have hp := mul_le_mul_of_nonneg_left hcard (by positivity : 0 ≤ (2:ℚ)^(j+1))
        rw [pow_succ] at hp ⊢
        linarith only [ih, hp]
  have htlog : (2 : ℚ)^(Nat.log 2 t) ≤ t := by
    exact_mod_cast 𝓮                   2 (by omega : t ≠ 0)
  have hDlog : (2 : ℚ)^(min (Nat.log 2 t) L) ≤ D := by
    exact_mod_cast (𝓃                    (by norm_num : 0 < 2) (min_le_right (Nat.log 2 t) L)).trans
      (𝓮                   2 (by omega : D ≠ 0))
  change _ ≤ 2 * (t : ℚ) * A + 2 * (D : ℚ) * C
  exact (hsum _).trans (add_le_add
    (mul_le_mul_of_nonneg_right (by linarith only [htlog]) hA)
    (mul_le_mul_of_nonneg_right (by linarith only [hDlog]) hC))


end A332878

end

section
namespace A332878

open Finset Real ArithmeticFunction
open scoped Classical BigOperators

/-- The two donor moments on the full positive interval on a dyadic scale. -/
theorem dyadic_moment_bounds :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧ ∀ t X : ℕ, 2 ≤ t → 2^t ≤ X → X ≤ t*2^t →
      (∑ m ∈ Icc 1 X, (21/20 : ℝ) ^ cardFactors m) ≤ U * X * (t : ℝ)^(11/200 : ℝ) ∧
      (∑ m ∈ Icc 1 X, (1/3 : ℝ) ^ cardFactors m) ≤ V * X * (t : ℝ)^(-(2/3:ℝ)+1/100) := by
  obtain ⟨A, hA⟩ := OMA.E542.omega_weighted_sum_bound
  obtain ⟨B, hB, hlow⟩ := OMA.Erdos1100H2.short_real_interval_third_pow_le
    (1/100 : ℝ) (by norm_num) (by norm_num)
  let u : ℝ := 11/200
  let v : ℝ := -(2/3:ℝ)+1/100
  refine ⟨32 * 𝒦        (u*A) * (2:ℝ)^u, 2 * B * (1/2:ℝ)^v,
    by positivity, by positivity, ?_⟩
  intro t X ht hBnd hTnd
  have h4 : 4 ≤ X := (show 2^2 ≤ 2^t from 𝓃                    (by decide) ht).trans hBnd
  have hx : (4:ℝ) ≤ X := by exact_mod_cast h4
  have htp : 0 < (t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have hxp : 0 < (X:ℝ) := by linarith
  have hlx : 0 < 𝒜        (X:ℝ) := 𝒲            (by linarith)
  have hlo := 𝒥               (by positivity : (0:ℝ) < 2^t)
    (show (2:ℝ)^t ≤ X by exact_mod_cast hBnd)
  have hhi := 𝒥               hxp (show (X:ℝ) ≤ (t:ℝ)*2^t by exact_mod_cast hTnd)
  rw [𝓆           ] at hlo
  rw [𝓸            htp.ne' (by positivity), 𝓆           ] at hhi
  have hlgU : 𝒜        (X:ℝ) ≤ 2*t := by
    have h1 := mul_le_mul_of_nonneg_left (show 𝒜        2 ≤ 1 by linarith [𝕁                 ]) htp.le
    linarith [𝒶                          htp]
  have hlgV : (1/2:ℝ)*t ≤ 𝒜        (3*(X:ℝ)) := by
    have := mul_le_mul_of_nonneg_left (show (1/2:ℝ) ≤ 𝒜        2 by linarith [𝔍                 ]) htp.le
    have := 𝒥               hxp (show (X:ℝ) ≤ 3*X by linarith)
    linarith
  constructor
  · calc
      _ ≤ 32 * (X:ℝ) * 𝒦        (u*(𝒜        (𝒜        (X:ℝ))+A)) := hA X (by omega)
      _ = (32 * 𝒦        (u*A)) * X * (𝒜        (X:ℝ))^u := by
        rw [mul_add, 𝓘           , 𝒷                    hlx]
        rw [mul_comm u (𝒜        (𝒜        (X:ℝ)))]
        ring
      _ ≤ (32 * 𝒦        (u*A)) * X * (2*(t:ℝ))^u := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact 𝓵                 hlx.le hlgU (by norm_num [u])
      _ = _ := by rw [𝔟             (by norm_num : (0:ℝ) ≤ 2) htp.le]; dsimp [u]; ring
  · have hgap : (X:ℝ) ^ (1/2:ℝ) + 2 ≤ (X:ℝ) - 0 := by
      rw [← 𝖗                ]
      have hh : 𝖘         (X:ℝ) ≤ X-2 := 𝖖.mpr               
        ⟨by linarith, by nlinarith [mul_nonneg (show (0:ℝ) ≤ X-4 by linarith) (show (0:ℝ) ≤ X-1 by linarith)]⟩
      linarith
    have hh := hlow X X 0 (X:ℝ) (by omega) le_rfl (by norm_num) le_rfl hgap
    have hfilter : (Icc 1 X).filter (fun m : ℕ => (0:ℝ) < m ∧ (m:ℝ) ≤ X) = Icc 1 X := by
      apply filter_true_of_mem
      intro m hm
      obtain ⟨hm1, hm2⟩ := mem_Icc.mp hm
      exact ⟨by exact_mod_cast (show 0 < m by omega), by exact_mod_cast hm2⟩
    rw [hfilter, sub_zero] at hh
    calc
      _ ≤ B * ((X:ℝ)+1) * (𝒜        (3*(X:ℝ)))^v := hh
      _ ≤ (B * (2*X)) * ((1/2:ℝ)*t)^v := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (by linarith) hB.le
        · exact 𝒽                           (by positivity) hlgV (by norm_num [v])
        · apply 𝓷               ; linarith
        · positivity
      _ = _ := by rw [𝔟             (by norm_num : (0:ℝ) ≤ 1/2) htp.le]; dsimp [v]; ring

/-- A finite count is bounded by a moment times a uniform inverse lower bound
for the weights on the selected set. -/
private theorem count_le_weighted {S : Finset ℕ} {P : ℕ → Prop} {w : ℕ → ℝ} {Z : ℝ}
    (hz : 0 ≤ Z) (hw : ∀ m, 0 ≤ w m) (hp : ∀ m, P m → 1 ≤ Z*w m) :
    ((S.filter P).card : ℝ) ≤ Z * ∑ m ∈ S, w m := by
  calc
    _ = ∑ _ ∈ S.filter P, (1:ℝ) := by simp
    _ ≤ ∑ m ∈ S.filter P, Z*w m := sum_le_sum (fun m hm => hp m (mem_filter.mp hm).2)
    _ ≤ ∑ m ∈ S, Z*w m := sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (fun m _ _ => mul_nonneg hz (hw m))
    _ = _ := (mul_sum ..).symm

private theorem upper_driver_tail {t X : ℕ} {U a b : ℝ}
    (ht : (1:ℝ) ≤ t) (hu : 0 ≤ U)
    (hU : (∑ m ∈ Icc 1 X, (21/20:ℝ)^cardFactors m) ≤ U*X*(t:ℝ)^(11/200:ℝ))
    (hab : (11/200:ℝ) - a*𝒜        (21/20) ≤ b) :
    (((Icc 1 X).filter (fun m => a*𝒜        t ≤ 1+(cardFactors m : ℝ))).card : ℝ) ≤
      ((21/20:ℝ)*U)*X*(t:ℝ)^b := by
  let q : ℝ := 21/20
  have hq : 0 < q := by norm_num [q]
  have ht0 : 0 < (t:ℝ) := by linarith
  let e := -(a*𝒜        q)
  have hbound := count_le_weighted (S := Icc 1 X) (P := fun m => a*𝒜        t ≤ 1+(cardFactors m : ℝ))
    (w := fun m => q^cardFactors m) (Z := q*(t:ℝ)^e) (by positivity) (fun m => by positivity)
    (by
      intro m hm
      have hlg := mul_le_mul_of_nonneg_right hm (𝒬               (by norm_num [q] : 1 ≤ q))
      rw [← 𝓈                 q, 𝒷                    hq, 𝒷                    ht0]
      conv_rhs => lhs; lhs; rw [← 𝓺            hq]
      rw [← 𝓘           , ← 𝓘           , 𝔶                  ]
      dsimp [e]
      linarith only [hlg])
  calc
    _ ≤ q * (t:ℝ)^e * ∑ m ∈ Icc 1 X, q^cardFactors m := hbound
    _ ≤ q * (t:ℝ)^e * (U*X*(t:ℝ)^(11/200:ℝ)) := mul_le_mul_of_nonneg_left hU (by positivity)
    _ = (q*U)*X*(t:ℝ)^((11/200:ℝ)+e) := by rw [𝓊             ht0]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact 𝒴                                ht (by simpa [e,q,sub_eq_add_neg] using hab)

private theorem lower_driver_tail {t X : ℕ} {V : ℝ}
    (ht : (1:ℝ) ≤ t) (hv : 0 ≤ V)
    (hV : (∑ m ∈ Icc 1 X, (1/3:ℝ)^cardFactors m) ≤
      V*X*(t:ℝ)^(-(2/3:ℝ)+1/100)) :
    (((Icc 1 X).filter (fun m => 1+(cardFactors m : ℝ) ≤ 29/50*𝒜        t)).card : ℝ) ≤
      V*X*(t:ℝ)^(-(1/1000:ℝ)) := by
  let e := (29/50:ℝ)*𝒜        3
  have ht0 : 0 < (t:ℝ) := by linarith
  have hbound := count_le_weighted (S := Icc 1 X) (P := fun m => 1+(cardFactors m : ℝ) ≤ 29/50*𝒜        t)
    (w := fun m => (1/3:ℝ)^cardFactors m) (Z := (t:ℝ)^e) (by positivity) (fun m => by positivity)
    (by
      intro m hm
      have hlg := mul_le_mul_of_nonneg_right
        (show (cardFactors m : ℝ) ≤ 29/50*𝒜        t by linarith) (𝒬               (by norm_num : (1:ℝ) ≤ 3))
      rw [← 𝓈                 (1/3:ℝ), 𝒷                    (by norm_num : (0:ℝ) < 1/3),
        𝒷                    ht0, ← 𝓘           , 𝔶                  , 𝓇            (by norm_num) (by norm_num),
        𝕢           ]
      dsimp [e]
      linarith only [hlg])
  calc
    _ ≤ (t:ℝ)^e * ∑ m ∈ Icc 1 X, (1/3:ℝ)^cardFactors m := hbound
    _ ≤ (t:ℝ)^e * (V*X*(t:ℝ)^(-(2/3:ℝ)+1/100)) := mul_le_mul_of_nonneg_left hV (by positivity)
    _ = V*X*(t:ℝ)^((-(2/3:ℝ)+1/100)+e) := by rw [𝓊             ht0 (-(2/3:ℝ)+1/100) e]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply 𝒴                                ht
      dsimp [e]
      linarith [𝖚                   ]

/-- Uniform lower and upper driver counts and the count above the far cutoff. -/
theorem driver_tail_counts :
    ∃ C : ℝ, 0 < C ∧ ∀ t X : ℕ, 2 ≤ t → 2^t ≤ X → X ≤ t*2^t →
      (((Icc 1 X).filter (fun m => 1+(cardFactors m : ℝ) ≤ 29/50*𝒜        t ∨
        23/20*𝒜        t ≤ 1+(cardFactors m : ℝ))).card : ℝ) ≤ C*X*(t:ℝ)^(-(1/1000:ℝ)) ∧
      (((Icc 1 X).filter (fun m => 100*𝒜        t ≤ 1+(cardFactors m : ℝ))).card : ℝ) ≤
        C*X*(t:ℝ)^(-4:ℝ) := by
  obtain ⟨U,V,hu,hv,hM⟩ := dyadic_moment_bounds
  refine ⟨V+(21/20:ℝ)*U, by positivity, ?_⟩
  intro t X ht hX hTX
  obtain ⟨hU,hV⟩ := hM t X ht hX hTX
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hlog : (2/41:ℝ) ≤ 𝒜        (21/20) := by
    convert 𝖝                             (by norm_num : (0:ℝ) ≤ 1/20) using 1 <;> norm_num
  constructor
  · have hsmall := lower_driver_tail ht1 hv.le hV
    have hlarge := upper_driver_tail (a := 23/20) (b := -(1/1000:ℝ)) ht1 hu.le hU (by linarith)
    rw [filter_or]
    apply le_trans (𝔵.mpr           (card_union_le ..))
    rw [𝔦           ]
    exact (add_le_add hsmall hlarge).trans_eq (by ring)
  · have hfar := upper_driver_tail (a := 100) (b := -4) ht1 hu.le hU (by linarith)
    apply hfar.trans
    gcongr
    linarith


end A332878

end

section
namespace A332878

open OMA.S_oeis_a332878
open OMALib.Mertens

private theorem square_le_two_pow {n : ℕ} (hn : 32 ≤ n) :
    32 * n ^ 2 ≤ 2 ^ n := by
  induction n, hn using 𝓢                with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    have hsq := 𝓔                   n (show 3 ≤ n by omega)
    nlinarith

/-- There are enough composite numbers below `t` to absorb the sieve error. -/
private theorem sieve_error_power_bound {t : ℕ} (ht : 1000 ≤ t) :
    2 * t ^ 2 * 2 ^ t.primeCounting ≤ 2 ^ t := by
  have hpi := Nat.primeCounting_add_le (a := 2) (k := 2) (by decide) le_rfl (t - 2)
  rw [show 2 + (t - 2) = t by omega, Nat.totient_two, one_mul] at hpi
  have hpi₂ : (2 : ℕ).primeCounting ≤ 3 := Nat.count_le Nat.Prime
  have hgap : t / 3 + t.primeCounting ≤ t := by omega
  have ht' : t ≤ 4 * (t / 3) := by omega
  have hpoly : 2 * t ^ 2 ≤ 32 * (t / 3) ^ 2 := by
    nlinarith only [Nat.pow_le_pow_left ht' 2]
  calc
    2 * t ^ 2 * 2 ^ t.primeCounting ≤ 2 ^ (t / 3) * 2 ^ t.primeCounting :=
      𝓧                    _ (hpoly.trans (square_le_two_pow (by omega)))
    _ = 2 ^ (t / 3 + t.primeCounting) := (pow_add ..).symm
    _ ≤ 2 ^ t := 𝓃                    (by decide) hgap

/-- Every first record equal to `2^t` has this lower bound for the normalized weight. -/
theorem dyadic_weight_scale_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ {t k : ℕ}, 1000 ≤ t → FirstLevel t k → a k = 2 ^ t →
      c / (2 * 𝒜        t) - 1 / (t : ℝ) ≤
        (dyadicWeight k (Nat.log 2 t) : ℝ) / (2 : ℝ) ^ t := by
  let c := 𝒦        (-(mertens2Const + primePowerConst / 𝒜        2))
  have hc : 0 < c := 𝓭            _
  refine ⟨c, hc, ?_⟩
  intro t k ht hrec hx
  have ht₂ : (2 : ℝ) ≤ t := by exact_mod_cast (show 2 ≤ t by omega)
  have htpos : 0 < (t : ℝ) := by linarith
  have hlog : 0 < 𝒜        t := 𝒲            (by linarith)
  have hcast : (sieveDensity t : ℝ) = ∏ p ∈ t.primesLE, (1 - 1 / (p : ℝ)) := by
    simp [sieveDensity]
  have hdensity : c / 𝒜        t ≤ (sieveDensity t : ℝ) := by
    rw [hcast]
    simpa only [Nat.floor_natCast] using (prod_one_sub_inv_bounds (t : ℝ) ht₂).1
  have hdensity_pos : 0 ≤ (sieveDensity t : ℝ) := (div_pos hc hlog).le.trans hdensity
  have hB : (4 : ℝ) ≤ (2 : ℝ) ^ t := by
    calc
      4 = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) (by omega)
  have hmain : c / (2 * 𝒜        t) * (2 : ℝ) ^ t ≤
      (sieveDensity t : ℝ) * ((2 : ℝ) ^ t - 2) := by
    calc
      _ = (c / 𝒜        t) * ((2 : ℝ) ^ t / 2) := by field_simp
      _ ≤ _ := mul_le_mul hdensity (by linarith) (by positivity) hdensity_pos
  have herror : 2 * (t : ℝ) * (2 : ℝ) ^ t.primeCounting ≤ 1 / (t : ℝ) * 2 ^ t := by
    rw [one_div_mul_eq_div]
    apply (le_div_iff₀ htpos).mpr
    calc
      _ = 2 * (t : ℝ) ^ 2 * (2 : ℝ) ^ t.primeCounting := by ring
      _ ≤ _ := by exact_mod_cast sieve_error_power_bound ht
  have hfrontier : (sieveDensity t : ℝ) * ((2 : ℝ) ^ t - 2) -
      2 * (t : ℝ) * (2 : ℝ) ^ t.primeCounting ≤ (dyadicWeight k (Nat.log 2 t) : ℝ) := by
    exact_mod_cast dyadic_weight_lower (by omega : 1 ≤ t) hrec hx
  apply (le_div_iff₀ (by positivity)).mpr
  rw [sub_mul]
  exact (sub_le_sub hmain herror).trans hfrontier


end A332878

end

section
open Filter Topology

namespace A332878

theorem eventual_weight_separation (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ N : ℕ, ∀ t : ℕ, N ≤ t → 1000 ≤ t ∧
      101 * 𝒜        (t : ℝ) ≤ (t : ℝ) ∧
      2*C*(t : ℝ)^(-2 : ℝ) +
        2*C*(101*𝒜        (t : ℝ))^2*(t : ℝ)^(-(1/1000) : ℝ) <
        c / (2*𝒜        (t : ℝ)) - 1/(t : ℝ) := by
  clear hC
  have h₁ : Tendsto (fun x : ℝ => 𝒜        x / x) atTop (𝓝 0) :=
    𝖞.tendsto_div_nhds_zero                          
  have h₂ : Tendsto (fun x : ℝ => 𝒜        x / x^(2 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (r := 2) (by norm_num)).tendsto_div_nhds_zero
  have h₃ : Tendsto (fun x : ℝ => 𝒜        x ^ (3 : ℕ) / x ^ (1/1000 : ℝ))
      atTop (𝓝 0) := by
    simpa only [𝖙              ] using
      (isLittleO_log_rpow_rpow_atTop 3 (show (0:ℝ) < 1/1000 by norm_num)).tendsto_div_nhds_zero
  have hsum : Tendsto (fun x : ℝ =>
      4*C*(𝒜        x / x^(2 : ℝ)) +
      (4*C*101^2)*(𝒜        x ^ (3 : ℕ) / x ^ (1/1000 : ℝ)) +
      2*(𝒜        x / x)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (((h₂.const_mul (4*C)).add (h₃.const_mul (4*C*101^2))).add (h₁.const_mul 2))
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (1000 : ℕ),
    tendsto_natCast_atTop_atTop.eventually (h₁.eventually_lt_const (show (0:ℝ) < 1/101 by norm_num)),
    tendsto_natCast_atTop_atTop.eventually (hsum.eventually_lt_const hc)] with t ht hsmall hbound
  have ht₁ : (1 : ℝ) < t := by exact_mod_cast (show 1 < t by omega)
  have ht₀ : (0 : ℝ) < t := zero_lt_one.trans ht₁
  have hlog := 𝒲            ht₁
  refine ⟨ht, ?_, ?_⟩
  · have h := (div_lt_iff₀ ht₀).mp hsmall
    linarith only [h]
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity : 0 < 2 * 𝒜        (t : ℝ)),
      𝔇             ht₀.le, 𝔇             ht₀.le]
    convert hbound using 1 <;> simp only [div_eq_mul_inv] <;> ring

end A332878

end

section
namespace A332878
open Finset ArithmeticFunction OMA.S_oeis_a332878 OMA.R_oeis_a332878_R1_H2_R1
open scoped Classical

/-- Convert the two frequency bounds into a bound on the weighted moves of the sequence. -/
theorem scaled_driver_upper {t k : ℕ} {C : ℝ} (hC : 0 < C)
    (ht : 1000 ≤ t) (hl : 1 ≤ 𝒜        (t : ℝ)) (hDmax : 101 * 𝒜        t ≤ t)
    (hk : FirstLevel t k)
    (hgap : ∀ r : ℕ, (2:ℝ)^r ≤ 29/50 * 𝒜        t ∨ 23/20 * 𝒜        t ≤ (2:ℝ)^r)
    (hcounts : ∀ X : ℕ, 2^t ≤ X → X ≤ t * 2^t →
      (((Icc 1 X).filter (fun v => 1+(cardFactors v : ℝ) ≤ 29/50*𝒜        t ∨
        23/20*𝒜        t ≤ 1+(cardFactors v : ℝ))).card : ℝ) ≤ C*X*(t:ℝ)^(-(1/1000:ℝ)) ∧
      (((Icc 1 X).filter (fun v => 100*𝒜        t ≤ 1+(cardFactors v : ℝ))).card : ℝ) ≤
        C*X*(t:ℝ)^(-4:ℝ)) :
    (dyadicWeight k (Nat.log 2 t) : ℝ) / (2:ℝ)^t ≤
      2*C*(t:ℝ)^(-2:ℝ) + 2*C*(101*𝒜        t)^2*(t:ℝ)^(-(1/1000):ℝ) := by
  classical
  let D : ℕ := ⌈100 * 𝒜        t⌉₊
  let P := fun v : ℕ => 1+(cardFactors v : ℝ) ≤ 29/50*𝒜        t ∨
                         23/20*𝒜        t ≤ 1+(cardFactors v : ℝ)
  have hD : 1 ≤ D := Nat.one_le_ceil_iff.mpr (by linarith)
  have hleft : 100*𝒜        t ≤ (D:ℝ) := 𝕨           _
  have hright : (D:ℝ) ≤ 101*𝒜        t := by
    have hx := 𝓯                   (show (0:ℝ) ≤ 100*𝒜        t by linarith)
    dsimp [D]
    linarith
  have hDt : D ≤ t := by exact_mod_cast hright.trans hDmax
  have hvalid : ∀ v e : ℕ, 1 ≤ v → v ≤ D * 2^t →
      1+Omega v = 2^(e+1) → 2^(e+1) ≤ D → P v := by
    intro v e _ _ hv _
    have heq : 1+(cardFactors v:ℝ) = (2:ℝ)^(e+1) := by
      exact_mod_cast (show 1+cardFactors v=2^(e+1) by rwa [← Omega_eq_cardFactors])
    simpa only [P, heq] using hgap (e+1)
  let A := valuesUpTo (t*2^t) (fun v => D < 1+Omega v)
  let S := valuesUpTo (D*2^t) P
  have hraw := dyadic_weight_upper (by omega : 1 ≤ t) hk hD P hvalid
  have hw : (dyadicWeight k (Nat.log 2 t) : ℝ) ≤
      2*(t:ℝ)*(A.card:ℝ)+2*(D:ℝ)*(S.card:ℝ) := by exact_mod_cast hraw
  have hsraw := (hcounts (D*2^t) (𝓚                      _ hD)
     (𝓧                    _ hDt)).1
  have hs : (S.card:ℝ) ≤ C*((D:ℝ)*(2:ℝ)^t)*(t:ℝ)^(-(1/1000):ℝ) := by
    simpa [S, valuesUpTo, P] using hsraw
  have hfar := (hcounts (t*2^t) (𝓚                      _ (by omega : 0 < t)) le_rfl).2
  have hsub : A ⊆ (Icc 1 (t*2^t)).filter (fun v => 100*𝒜        t ≤ 1+(cardFactors v:ℝ)) := by
    intro v hv
    have hm : v ∈ Icc 1 (t*2^t) ∧ D < 1+Omega v := by
      simpa only [A, valuesUpTo, 𝒩                ] using hv
    refine 𝒩.mpr                 ⟨hm.1, hleft.trans ?_⟩
    exact_mod_cast (show D ≤ 1 + cardFactors v by rw [← Omega_eq_cardFactors]; exact hm.2.le)
  have ha : (A.card:ℝ) ≤ C*((t:ℝ)*(2:ℝ)^t)*(t:ℝ)^(-4:ℝ) := by
    have hcast := (𝔵           (α := ℝ)).mpr (𝓫                   hsub)
    exact hcast.trans (by simpa using hfar)
  have htpos : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hB : (0:ℝ) < (2:ℝ)^t := by positivity
  have hexp : (t:ℝ)^2*(t:ℝ)^(-4:ℝ) = (t:ℝ)^(-2:ℝ) := by
    rw [← 𝓈                 (t:ℝ) 2, ← 𝓊             htpos]
    norm_num
  have hDs : (D:ℝ)^2 ≤ (101*𝒜        t)^2 := by gcongr
  apply (div_le_iff₀ hB).2
  calc (dyadicWeight k (Nat.log 2 t) : ℝ)
      ≤ _ := hw
    _ ≤ 2*t*(C*((t:ℝ)*(2:ℝ)^t)*(t:ℝ)^(-4:ℝ)) +
         2*D*(C*((D:ℝ)*(2:ℝ)^t)*(t:ℝ)^(-(1/1000):ℝ)) := by gcongr
    _ = (2*C*((t:ℝ)^2*(t:ℝ)^(-4:ℝ)) + 2*C*(D:ℝ)^2*(t:ℝ)^(-(1/1000):ℝ))*(2:ℝ)^t := by ring
    _ ≤ _ := by rw [hexp]; gcongr

end A332878

end

section
open A332878 OMA.S_oeis_a332878 OMA.R_oeis_a332878_R1_H2_R1

/-- The predecessor part of the original conjecture contradicts the counts of required moves. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a332878.main) := by
  intro horig
  obtain ⟨C, hC, hcounts⟩ := driver_tail_counts
  obtain ⟨c, hc, hlower⟩ := dyadic_weight_scale_lower
  obtain ⟨N, hsep⟩ := eventual_weight_separation c C hc hC
  obtain ⟨p, hp, hp2, hlog, hgap⟩ := exists_prime_dyadic_gap (max (N:ℝ) 1)
  let t := p-1
  have htpos : 0 < t := by dsimp [t]; omega
  have htr : 0 < (t:ℝ) := by exact_mod_cast htpos
  have hl : (1:ℝ) ≤ 𝒜        t := (le_max_right _ _).trans hlog
  have htN : N ≤ t := by
    exact_mod_cast ((le_max_left (N:ℝ) 1).trans hlog).trans
      (show 𝒜        t ≤ (t:ℝ) by linarith [𝒶                          htr])
  obtain ⟨ht, hD, hsep⟩ := hsep t htN
  obtain ⟨n, hn, ha⟩ := horig.1.surjOn (show 2^t ∈ {m : ℕ | 1 ≤ m} by
    exact Nat.one_le_pow _ _ (by norm_num))
  obtain ⟨k, _, hk⟩ := firstLevel_of_reached (show 1 ≤ n from hn)
    (show t ≤ Omega (a n) by rw [ha, Omega_two_pow])
  have hprime : a (k+1) = p := prime_after_record hp hp2 hk
  have hpwr : a k = 2^t := by
    have hsite := (horig.2.2.1 p (k+1) hp hp2 (by have := hk.1; omega)).mp hprime
    simpa [t] using hsite
  have hdown := hlower ht hk hpwr
  have hup := scaled_driver_upper hC ht hl hD hk hgap (fun X hx hX =>
    hcounts t X (by omega) hx hX)
  exact (not_lt_of_ge (hdown.trans hup)) hsep

end
