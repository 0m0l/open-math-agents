import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2

/-!
At valuation 16, reduce the remaining subset-sum question to a finite
cofactor classification. The 14 explicit proper-divisor subsets below
are checked with their exact excesses. The lower valuations retain the
original subset-sum goal.

Credit @parton69. This uses the valuation split and excess-subset method
of the parent reduction merged in PR #170337.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1

open Finset ArithmeticFunction

private theorem sigma_mul_value {m n a b : ℕ} (hm : sigma 1 m = a) (hn : sigma 1 n = b)
    (hc : Nat.Coprime m n) : sigma 1 (m*n) = a*b :=
  (isMultiplicative_sigma.map_mul_of_coprime hc).trans (congrArg₂ (·*·) hm hn)

private theorem checkedSubset (n e : ℕ) (s : Finset ℕ)
    (h : ∀ d ∈ s, d ∣ n ∧ d < n ∧ d ≤ e) (hs : ∑ d ∈ s, d = e) :
    ∃ t ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ (e : ℤ)),
      (∑ d ∈ t, (d : ℤ)) = (e : ℤ) := by
  refine ⟨s, ?_, ?_⟩
  · intro d hd
    obtain ⟨dvd, lt, le⟩ := h d hd
    exact mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨dvd, lt⟩, by exact_mod_cast le⟩
  · rw [← Nat.cast_sum]
    exact congrArg (fun value : ℕ => (value : ℤ)) hs

private theorem sigma3 : sigma 1 (3^16) = 64570081 := by
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3)]
  norm_num [Finset.sum_range_succ]

private theorem sigmaCase0 : sigma 1 7002360947221253235 = 14004722102562184896 := by
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (17^1) = 18 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 17)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (23^1) = 24 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 23)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (257^1) = 258 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 257)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (569^2) = 324331 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 569)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^16) (5^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^16 * 5^1) (17^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^16 * 5^1 * 17^1) (23^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^16 * 5^1 * 17^1 * 23^1) (257^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^16 * 5^1 * 17^1 * 23^1 * 257^1) (569^2))
  exact sigma5

private theorem witness0 :
    let E : ℤ := (sigma 1 7002360947221253235 : ℤ) - 2*(7002360947221253235 : ℤ)
    ∃ s ⊆ (7002360947221253235 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase0]
  have hex : ((14004722102562184896 : ℕ) : ℤ) - 2*(7002360947221253235 : ℤ) = ((208119678426 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 7002360947221253235 208119678426
    {3, 5, 15, 17, 23,
      45, 51, 69, 81, 115,
      135, 153, 207, 243, 255,
      257, 345, 391, 405, 459,
      569, 621, 729, 765, 771,
      1035, 1173, 1215, 1285, 1377,
      1707, 1863, 1955, 2187, 2295,
      2313, 2845, 3105, 3519, 3855,
      4131, 4369, 5121, 5589, 5865,
      5911, 1769445, 90810693, 9424043253, 198602985591}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase1 : sigma 1 70845820128827818893 = 141691641633152696232 := by
  have h1 : sigma 1 (7^2) = 57 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (13^1) = 14 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (17^1) = 18 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 17)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (257^1) = 258 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 257)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (769^2) = 592131 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 769)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^16) (7^2))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^16 * 7^2) (13^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^16 * 7^2 * 13^1) (17^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^16 * 7^2 * 13^1 * 17^1) (257^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^16 * 7^2 * 13^1 * 17^1 * 257^1) (769^2))
  exact sigma5

private theorem witness1 :
    let E : ℤ := (sigma 1 70845820128827818893 : ℤ) - 2*(70845820128827818893 : ℤ)
    ∃ s ⊆ (70845820128827818893 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase1]
  have hex : ((141691641633152696232 : ℕ) : ℤ) - 2*(70845820128827818893 : ℤ) = ((1375497058446 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 70845820128827818893 1375497058446
    {1, 3, 7, 9, 13,
      21, 27, 39, 49, 51,
      81, 91, 117, 119, 147,
      153, 189, 221, 243, 257,
      351, 357, 441, 459, 567,
      637, 663, 729, 769, 771,
      819, 833, 597051, 41405013, 10061418159,
      1365393628989}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase2 : sigma 1 84216156761897901279 = 168432313638442083840 := by
  have h1 : sigma 1 (7^1) = 8 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (11^1) = 12 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (29^1) = 30 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 29)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (61^1) = 62 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 61)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (67^1) = 68 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 67)]
    norm_num [Finset.sum_range_succ]
  have h6 : sigma 1 (463^2) = 214833 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 463)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^16) (7^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^16 * 7^1) (11^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^16 * 7^1 * 11^1) (29^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^16 * 7^1 * 11^1 * 29^1) (61^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^16 * 7^1 * 11^1 * 29^1 * 61^1) (67^1))
  have sigma6 := sigma_mul_value sigma5 h6
    (by decide +kernel : Nat.Coprime (3^16 * 7^1 * 11^1 * 29^1 * 61^1 * 67^1) (463^2))
  exact sigma6

private theorem witness2 :
    let E : ℤ := (sigma 1 84216156761897901279 : ℤ) - 2*(84216156761897901279 : ℤ)
    ∃ s ⊆ (84216156761897901279 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase2]
  have hex : ((168432313638442083840 : ℕ) : ℤ) - 2*(84216156761897901279 : ℤ) = ((114646281282 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 84216156761897901279 114646281282
    {3, 11, 21, 27, 29,
      33, 61, 63, 67, 77,
      81, 87, 99, 183, 189,
      201, 203, 231, 243, 261,
      297, 319, 427, 463, 549,
      567, 603, 609, 671, 693,
      729, 737, 783, 891, 957,
      1281, 1389, 1407, 1647, 1701,
      1769, 1809, 1827, 1943, 2013,
      2832291, 555906969, 114087513771}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase3 : sigma 1 233266156761223429767 = 466532314267634237952 := by
  have h1 : sigma 1 (7^2) = 57 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (11^1) = 12 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (47^1) = 48 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 47)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (83^1) = 84 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 83)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (97^1) = 98 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 97)]
    norm_num [Finset.sum_range_succ]
  have h6 : sigma 1 (163^2) = 26733 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 163)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^16) (7^2))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^16 * 7^2) (11^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^16 * 7^2 * 11^1) (47^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^16 * 7^2 * 11^1 * 47^1) (83^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^16 * 7^2 * 11^1 * 47^1 * 83^1) (97^1))
  have sigma6 := sigma_mul_value sigma5 h6
    (by decide +kernel : Nat.Coprime (3^16 * 7^2 * 11^1 * 47^1 * 83^1 * 97^1) (163^2))
  exact sigma6

private theorem witness3 :
    let E : ℤ := (sigma 1 233266156761223429767 : ℤ) - 2*(233266156761223429767 : ℤ)
    ∃ s ⊆ (233266156761223429767 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase3]
  have hex : ((466532314267634237952 : ℕ) : ℤ) - 2*(233266156761223429767 : ℤ) = ((745187378418 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 233266156761223429767 745187378418
    {3, 7, 9, 11, 27,
      33, 47, 49, 63, 77,
      81, 83, 97, 99, 141,
      147, 163, 189, 231, 243,
      249, 291, 297, 329, 423,
      441, 489, 517, 539, 567,
      581, 679, 729, 747, 351043,
      47781657, 7788410091, 737350826949}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase4 : sigma 1 303186742325886248739 = 606373493722732001280 := by
  have h1 : sigma 1 (7^1) = 8 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (13^1) = 14 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (19^1) = 20 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 19)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (47^1) = 48 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 47)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (157^1) = 158 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 157)]
    norm_num [Finset.sum_range_succ]
  have h6 : sigma 1 (743^2) = 552793 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 743)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^16) (7^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^16 * 7^1) (13^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^16 * 7^1 * 13^1) (19^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^16 * 7^1 * 13^1 * 19^1) (47^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^16 * 7^1 * 13^1 * 19^1 * 47^1) (157^1))
  have sigma6 := sigma_mul_value sigma5 h6
    (by decide +kernel : Nat.Coprime (3^16 * 7^1 * 13^1 * 19^1 * 47^1 * 157^1) (743^2))
  exact sigma6

private theorem witness4 :
    let E : ℤ := (sigma 1 303186742325886248739 : ℤ) - 2*(303186742325886248739 : ℤ)
    ∃ s ⊆ (303186742325886248739 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase4]
  have hex : ((606373493722732001280 : ℕ) : ℤ) - 2*(303186742325886248739 : ℤ) = ((9070959503802 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 303186742325886248739 9070959503802
    {7, 9, 13, 19, 21,
      27, 39, 47, 57, 63,
      81, 91, 117, 133, 141,
      157, 189, 243, 247, 273,
      329, 351, 399, 423, 471,
      513, 567, 611, 729, 741,
      743, 819, 148473, 14624469, 15399565857,
      9055545156333}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase5 : sigma 1 383951353999330608885 = 767902716908241649920 := by
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (17^1) = 18 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 17)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (29^1) = 30 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 29)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (151^1) = 152 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 151)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (211^1) = 212 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 211)]
    norm_num [Finset.sum_range_succ]
  have h6 : sigma 1 (337^2) = 113907 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 337)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^16) (5^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^16 * 5^1) (17^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^16 * 5^1 * 17^1) (29^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^16 * 5^1 * 17^1 * 29^1) (151^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^16 * 5^1 * 17^1 * 29^1 * 151^1) (211^1))
  have sigma6 := sigma_mul_value sigma5 h6
    (by decide +kernel : Nat.Coprime (3^16 * 5^1 * 17^1 * 29^1 * 151^1 * 211^1) (337^2))
  exact sigma6

private theorem witness5 :
    let E : ℤ := (sigma 1 383951353999330608885 : ℤ) - 2*(383951353999330608885 : ℤ)
    ∃ s ⊆ (383951353999330608885 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase5]
  have hex : ((767902716908241649920 : ℕ) : ℤ) - 2*(383951353999330608885 : ℤ) = ((8909580432150 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 383951353999330608885 8909580432150
    {1, 5, 9, 15, 17,
      27, 29, 45, 51, 81,
      85, 87, 135, 145, 151,
      153, 211, 243, 255, 261,
      337, 405, 435, 453, 459,
      493, 633, 729, 755, 783,
      1011, 570807, 11055285, 839842755, 157221630099,
      8751507324705}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase6 : sigma 1 384328773632615784075 = 768657549812688110400 := by
  have h1 : sigma 1 (5^2) = 31 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (19^1) = 20 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 19)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (59^1) = 60 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 59)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (283^1) = 284 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 283)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (1061^2) = 1126783 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1061)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^16) (5^2))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^16 * 5^2) (19^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^16 * 5^2 * 19^1) (59^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^16 * 5^2 * 19^1 * 59^1) (283^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^16 * 5^2 * 19^1 * 59^1 * 283^1) (1061^2))
  exact sigma5

private theorem witness6 :
    let E : ℤ := (sigma 1 384328773632615784075 : ℤ) - 2*(384328773632615784075 : ℤ)
    ∃ s ⊆ (384328773632615784075 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase6]
  have hex : ((768657549812688110400 : ℕ) : ℤ) - 2*(384328773632615784075 : ℤ) = ((2547456542250 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 384328773632615784075 2547456542250
    {1, 3, 5, 9, 15,
      19, 25, 27, 45, 57,
      75, 81, 95, 135, 171,
      177, 225, 243, 283, 285,
      295, 405, 475, 513, 531,
      675, 729, 849, 855, 885,
      1061, 1215, 1415, 1425, 1189381,
      53522145, 9919739925, 2537482077495}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase7 : sigma 1 439540858300323635955 = 879081723172807822080 := by
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (11^1) = 12 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (59^1) = 60 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 59)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (1031^1) = 1032 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1031)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (1747^2) = 3053757 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1747)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^16) (5^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^16 * 5^1) (11^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^16 * 5^1 * 11^1) (59^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^16 * 5^1 * 11^1 * 59^1) (1031^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^16 * 5^1 * 11^1 * 59^1 * 1031^1) (1747^2))
  exact sigma5

private theorem witness7 :
    let E : ℤ := (sigma 1 439540858300323635955 : ℤ) - 2*(439540858300323635955 : ℤ)
    ∃ s ⊆ (439540858300323635955 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase7]
  have hex : ((879081723172807822080 : ℕ) : ℤ) - 2*(439540858300323635955 : ℤ) = ((6572160550170 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 439540858300323635955 6572160550170
    {1, 3, 5, 9, 11,
      15, 27, 33, 55, 59,
      81, 99, 135, 165, 177,
      243, 295, 297, 405, 495,
      531, 649, 729, 885, 891,
      1031, 1215, 1593, 1747, 1947,
      2187, 2655, 103073, 2122605, 94065057,
      6086357577, 290943221301, 6275034661887}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase8 : sigma 1 558793011817137062511 = 1117586026447951988736 := by
  have h1 : sigma 1 (7^1) = 8 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (13^2) = 183 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (23^1) = 24 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 23)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (31^1) = 32 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 31)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (3923^2) = 15393853 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3923)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^16) (7^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^16 * 7^1) (13^2))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^16 * 7^1 * 13^2) (23^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^16 * 7^1 * 13^2 * 23^1) (31^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^16 * 7^1 * 13^2 * 23^1 * 31^1) (3923^2))
  exact sigma5

private theorem witness8 :
    let E : ℤ := (sigma 1 558793011817137062511 : ℤ) - 2*(558793011817137062511 : ℤ)
    ∃ s ⊆ (558793011817137062511 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase8]
  have hex : ((1117586026447951988736 : ℕ) : ℤ) - 2*(558793011817137062511 : ℤ) = ((2813677863714 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 558793011817137062511 2813677863714
    {1, 3, 7, 9, 13,
      21, 23, 27, 39, 63,
      69, 81, 91, 93, 117,
      161, 169, 189, 207, 217,
      243, 273, 279, 299, 351,
      403, 483, 567, 621, 651,
      713, 729, 819, 837, 897,
      1053, 531441, 59506083, 20617416729, 2793000398643}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase9 : sigma 1 607211947760273565633 = 1214423906583361622400 := by
  have h1 : sigma 1 (7^3) = 400 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (11^2) = 133 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (37^1) = 38 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 37)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (107^1) = 108 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 107)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (293^2) = 86143 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 293)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^16) (7^3))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^16 * 7^3) (11^2))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^16 * 7^3 * 11^2) (37^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^16 * 7^3 * 11^2 * 37^1) (107^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^16 * 7^3 * 11^2 * 37^1 * 107^1) (293^2))
  exact sigma5

private theorem witness9 :
    let E : ℤ := (sigma 1 607211947760273565633 : ℤ) - 2*(607211947760273565633 : ℤ)
    ∃ s ⊆ (607211947760273565633 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase9]
  have hex : ((1214423906583361622400 : ℕ) : ℤ) - 2*(607211947760273565633 : ℤ) = ((11062814491134 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 607211947760273565633 11062814491134
    {1, 7, 9, 11, 27,
      33, 37, 49, 63, 77,
      81, 99, 107, 111, 147,
      189, 231, 243, 259, 293,
      297, 321, 333, 343, 363,
      407, 441, 539, 567, 693,
      729, 749, 777, 847, 879,
      891, 963, 999, 1029, 1089,
      1177, 1221, 1323, 1617, 1701,
      2051, 2079, 2187, 2247, 2331,
      3361743, 546852789, 86231458467, 10976032784871}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase10 : sigma 1 712289746845266914575 = 1424579514709187107152 := by
  have h1 : sigma 1 (5^2) = 31 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (17^1) = 18 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 17)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (83^1) = 84 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 83)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (397^1) = 398 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 397)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (1087^2) = 1182657 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1087)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^16) (5^2))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^16 * 5^2) (17^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^16 * 5^2 * 17^1) (83^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^16 * 5^2 * 17^1 * 83^1) (397^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^16 * 5^2 * 17^1 * 83^1 * 397^1) (1087^2))
  exact sigma5

private theorem witness10 :
    let E : ℤ := (sigma 1 712289746845266914575 : ℤ) - 2*(712289746845266914575 : ℤ)
    ∃ s ⊆ (712289746845266914575 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase10]
  have hex : ((1424579514709187107152 : ℕ) : ℤ) - 2*(712289746845266914575 : ℤ) = ((21018653278002 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 712289746845266914575 21018653278002
    {3, 9, 15, 17, 25,
      27, 45, 75, 81, 83,
      135, 153, 225, 243, 249,
      255, 397, 405, 415, 425,
      459, 675, 729, 747, 765,
      1087, 1191, 1215, 1245, 1275,
      1377, 1985, 2025, 506175, 320931315,
      3749316255, 637048660275, 20377533845925}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase11 : sigma 1 719118707582202680745 = 1438237432339637529600 := by
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (19^1) = 20 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 19)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (23^1) = 24 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 23)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (179^1) = 180 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 179)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (307^1) = 308 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 307)]
    norm_num [Finset.sum_range_succ]
  have h6 : sigma 1 (373^2) = 139503 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 373)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^16) (5^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^16 * 5^1) (19^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^16 * 5^1 * 19^1) (23^1))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^16 * 5^1 * 19^1 * 23^1) (179^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^16 * 5^1 * 19^1 * 23^1 * 179^1) (307^1))
  have sigma6 := sigma_mul_value sigma5 h6
    (by decide +kernel : Nat.Coprime (3^16 * 5^1 * 19^1 * 23^1 * 179^1 * 307^1) (373^2))
  exact sigma6

private theorem witness11 :
    let E : ℤ := (sigma 1 719118707582202680745 : ℤ) - 2*(719118707582202680745 : ℤ)
    ∃ s ⊆ (719118707582202680745 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase11]
  have hex : ((1438237432339637529600 : ℕ) : ℤ) - 2*(719118707582202680745 : ℤ) = ((17175232168110 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 719118707582202680745 17175232168110
    {3, 9, 15, 19, 23,
      27, 45, 69, 81, 95,
      115, 135, 171, 179, 207,
      243, 285, 307, 345, 373,
      405, 437, 513, 537, 621,
      729, 855, 895, 921, 1035,
      1119, 1215, 1311, 1535, 1539,
      1611, 1863, 1865, 2185, 2187,
      2685, 2763, 3105, 494577, 253718001,
      10086156855, 328673480085, 16836218283915}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase12 : sigma 1 735054894763694197605 = 1470109790205162443232 := by
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (11^1) = 12 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (89^2) = 8011 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 89)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (211^1) = 212 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 211)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (431^2) = 186193 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 431)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^16) (5^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^16 * 5^1) (11^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^16 * 5^1 * 11^1) (89^2))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^16 * 5^1 * 11^1 * 89^2) (211^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^16 * 5^1 * 11^1 * 89^2 * 211^1) (431^2))
  exact sigma5

private theorem witness12 :
    let E : ℤ := (sigma 1 735054894763694197605 : ℤ) - 2*(735054894763694197605 : ℤ)
    ∃ s ⊆ (735054894763694197605 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase12]
  have hex : ((1470109790205162443232 : ℕ) : ℤ) - 2*(735054894763694197605 : ℤ) = ((677774048022 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 735054894763694197605 677774048022
    {1, 3, 5, 9, 11,
      15, 33, 45, 55, 81,
      89, 99, 135, 165, 211,
      243, 297, 405, 431, 445,
      495, 633, 729, 801, 891,
      979, 1055, 1215, 1293, 1335,
      1899, 2155, 2187, 5001755, 5046032295,
      672722995527}
    (by decide +kernel) (by decide +kernel)

private theorem sigmaCase13 : sigma 1 746427553426726533747 = 1492855128139604616192 := by
  have h1 : sigma 1 (7^1) = 8 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (11^1) = 12 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (29^2) = 871 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 29)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (31^1) = 32 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 31)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (2939^2) = 8640661 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2939)]
    norm_num [Finset.sum_range_succ]
  have sigma1 := sigma_mul_value sigma3 h1
    (by decide +kernel : Nat.Coprime (3^16) (7^1))
  have sigma2 := sigma_mul_value sigma1 h2
    (by decide +kernel : Nat.Coprime (3^16 * 7^1) (11^1))
  have sigma3 := sigma_mul_value sigma2 h3
    (by decide +kernel : Nat.Coprime (3^16 * 7^1 * 11^1) (29^2))
  have sigma4 := sigma_mul_value sigma3 h4
    (by decide +kernel : Nat.Coprime (3^16 * 7^1 * 11^1 * 29^2) (31^1))
  have sigma5 := sigma_mul_value sigma4 h5
    (by decide +kernel : Nat.Coprime (3^16 * 7^1 * 11^1 * 29^2 * 31^1) (2939^2))
  exact sigma5

private theorem witness13 :
    let E : ℤ := (sigma 1 746427553426726533747 : ℤ) - 2*(746427553426726533747 : ℤ)
    ∃ s ⊆ (746427553426726533747 : ℕ).properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  dsimp only
  rw [sigmaCase13]
  have hex : ((1492855128139604616192 : ℕ) : ℤ) - 2*(746427553426726533747 : ℤ) = ((21286151548698 : ℕ) : ℤ) := by
    norm_num
  rw [hex]
  exact checkedSubset 746427553426726533747 21286151548698
    {3, 7, 9, 11, 21,
      27, 29, 31, 33, 63,
      77, 87, 93, 99, 189,
      203, 217, 231, 243, 261,
      279, 297, 319, 567, 609,
      651, 693, 729, 783, 837,
      841, 891, 899, 957, 1701,
      1827, 1953, 6743979, 424870677, 8266298997,
      520776836811, 20756676781467}
    (by decide +kernel) (by decide +kernel)

private theorem valuation16Subset (n : ℕ)
    (hn : n ∈ ({7002360947221253235,
       70845820128827818893,
       84216156761897901279,
       233266156761223429767,
       303186742325886248739,
       383951353999330608885,
       384328773632615784075,
       439540858300323635955,
       558793011817137062511,
       607211947760273565633,
       712289746845266914575,
       719118707582202680745,
       735054894763694197605,
       746427553426726533747} : Finset ℕ)) :
    let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E := by
  simp only [mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact witness0
  · exact witness1
  · exact witness2
  · exact witness3
  · exact witness4
  · exact witness5
  · exact witness6
  · exact witness7
  · exact witness8
  · exact witness9
  · exact witness10
  · exact witness11
  · exact witness12
  · exact witness13

def H1 : Prop :=
∀ b q j : ℕ, 3 ≤ b.factorization 3 → b.factorization 3 < 16 →
    1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b*q^(j+2)
    n < 10^21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    5 < n.primeFactors.card →
    let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let D := (b : ℤ)-P
    let r := (2*P)%D
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    let G : ℤ := Nat.gcd (sigma 1 b) (2*b)
    0 < D → 0 < r → (q : ℤ) = (2*P)/D+2 →
    r*(q:ℤ)^(j+1) < 2*P+D → 2*P+D < r*(q:ℤ)^(j+2) →
    (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →
    G ∣ E → 0 < E →
    (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ P →
      (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
      (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
      E < L ∧ G < L) →
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

def H2 : Prop :=
  ∀ b q j : ℕ, b.factorization 3 = 16 →
    1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b*q^(j+2)
    n < 10^21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    5 < n.primeFactors.card → n ∈ ({7002360947221253235,
       70845820128827818893,
       84216156761897901279,
       233266156761223429767,
       303186742325886248739,
       383951353999330608885,
       384328773632615784075,
       439540858300323635955,
       558793011817137062511,
       607211947760273565633,
       712289746845266914575,
       719118707582202680745,
       735054894763694197605,
       746427553426726533747} : Finset ℕ)

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2.H1 := by
  intro low classify b q j atLeast below b1 prime q3 coprime largest
  by_cases h : b.factorization 3 < 16
  · exact low b q j atLeast h b1 prime q3 coprime largest
  · have valuation : b.factorization 3 = 16 := by omega
    dsimp only
    intro bound odd abundant primitive three card
    intros
    exact valuation16Subset _ (classify b q j valuation b1 prime q3 coprime largest
      bound odd abundant primitive three card)

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1
