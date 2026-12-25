import OMAReductions.R_OeisA255916_conjecture_1_R1
import Mathlib

/-
  Explicit witnesses for n ≤ 150 of H2 of OeisA255916.conjecture_1.R1.
  The leftover is the same statement for n > 150.
-/

namespace OMA.R_OeisA255916_conjecture_1_R1_H2_R1

private theorem exists_0 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (0 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (0 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-3 : ℤ), (-1 : ℤ), (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (1 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (1 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-7 : ℤ), (-1 : ℤ), (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (2 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (2 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-7 : ℤ), (-1 : ℤ), 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (3 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (3 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-7 : ℤ), 2, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (4 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (4 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-13 : ℤ), (-1 : ℤ), (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (5 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (5 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-13 : ℤ), (-1 : ℤ), 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (6 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (6 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-13 : ℤ), 2, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_7 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (7 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (7 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-17 : ℤ), (-1 : ℤ), (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (8 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (8 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-17 : ℤ), (-1 : ℤ), 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (9 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (9 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-17 : ℤ), 2, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (10 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (10 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-7 : ℤ), (-1 : ℤ), 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_11 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (11 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (11 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-7 : ℤ), 2, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (12 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (12 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-13 : ℤ), 5, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (13 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (13 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-23 : ℤ), (-1 : ℤ), (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (14 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (14 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-23 : ℤ), (-1 : ℤ), 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (15 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (15 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-23 : ℤ), 2, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (16 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (16 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-17 : ℤ), (-1 : ℤ), 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (17 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (17 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-17 : ℤ), 2, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (18 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (18 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-27 : ℤ), (-1 : ℤ), (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (19 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (19 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-27 : ℤ), (-1 : ℤ), 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (20 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (20 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-27 : ℤ), 2, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (21 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (21 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-23 : ℤ), 5, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (22 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (22 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-23 : ℤ), (-1 : ℤ), 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (23 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (23 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-23 : ℤ), 2, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (24 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (24 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-17 : ℤ), 5, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (25 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (25 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-13 : ℤ), 8, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (26 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (26 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-27 : ℤ), 5, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (27 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (27 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-33 : ℤ), (-1 : ℤ), (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (28 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (28 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-33 : ℤ), (-1 : ℤ), 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (29 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (29 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-33 : ℤ), 2, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (30 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (30 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-23 : ℤ), 5, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (31 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (31 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-17 : ℤ), (-1 : ℤ), 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (32 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (32 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-17 : ℤ), 2, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (33 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (33 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-7 : ℤ), 5, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (34 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (34 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-37 : ℤ), (-1 : ℤ), (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (35 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (35 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-37 : ℤ), (-1 : ℤ), 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (36 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (36 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-37 : ℤ), 2, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (37 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (37 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-33 : ℤ), 2, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (38 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (38 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-23 : ℤ), 2, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (39 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (39 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-27 : ℤ), 8, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (40 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (40 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-27 : ℤ), 8, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (41 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (41 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-7 : ℤ), 11, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (42 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (42 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-37 : ℤ), 5, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (43 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (43 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-37 : ℤ), (-1 : ℤ), 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (44 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (44 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-37 : ℤ), 2, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (45 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (45 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-23 : ℤ), 5, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (46 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (46 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-43 : ℤ), (-1 : ℤ), (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (47 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (47 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-43 : ℤ), (-1 : ℤ), 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (48 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (48 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-43 : ℤ), 2, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (49 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (49 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-33 : ℤ), 8, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (50 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (50 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-27 : ℤ), 5, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (51 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (51 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-37 : ℤ), 5, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (52 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (52 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-33 : ℤ), 2, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (53 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (53 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-23 : ℤ), 11, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (54 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (54 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-43 : ℤ), 5, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (55 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (55 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-47 : ℤ), (-1 : ℤ), (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (56 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (56 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-47 : ℤ), (-1 : ℤ), 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (57 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (57 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-47 : ℤ), 2, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (58 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (58 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-37 : ℤ), (-1 : ℤ), 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (59 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (59 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-37 : ℤ), 2, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (60 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (60 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-23 : ℤ), 2, 51, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (61 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (61 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-17 : ℤ), 5, 51, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (62 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (62 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-23 : ℤ), 11, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (63 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (63 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-47 : ℤ), 5, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (64 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (64 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-47 : ℤ), (-1 : ℤ), 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (65 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (65 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-47 : ℤ), 2, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (66 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (66 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-37 : ℤ), 5, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (67 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (67 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-43 : ℤ), 8, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (68 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (68 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-43 : ℤ), 8, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (69 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (69 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-13 : ℤ), 14, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (70 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (70 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-53 : ℤ), (-1 : ℤ), (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (71 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (71 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-53 : ℤ), (-1 : ℤ), 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (72 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (72 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-53 : ℤ), 2, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (73 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (73 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-33 : ℤ), (-1 : ℤ), 51, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (74 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (74 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-37 : ℤ), 11, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (75 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (75 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-37 : ℤ), 11, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (76 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (76 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-47 : ℤ), 8, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (77 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (77 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-47 : ℤ), 8, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (78 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (78 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-53 : ℤ), 5, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (79 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (79 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-53 : ℤ), (-1 : ℤ), 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (80 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (80 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-53 : ℤ), 2, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (81 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (81 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-57 : ℤ), (-1 : ℤ), (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (82 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (82 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-57 : ℤ), (-1 : ℤ), 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (83 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (83 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-57 : ℤ), 2, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (84 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (84 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-27 : ℤ), 14, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (85 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (85 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-47 : ℤ), 8, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (86 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (86 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-43 : ℤ), 11, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (87 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (87 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-53 : ℤ), 5, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (88 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (88 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-37 : ℤ), 5, 51, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (89 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (89 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-57 : ℤ), 5, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (90 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (90 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-57 : ℤ), (-1 : ℤ), 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (91 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (91 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-57 : ℤ), 2, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (92 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (92 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-53 : ℤ), 8, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (93 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (93 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-43 : ℤ), 2, 51, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (94 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (94 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-53 : ℤ), (-1 : ℤ), 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (95 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (95 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-53 : ℤ), 2, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (96 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (96 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-47 : ℤ), 11, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (97 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (97 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-7 : ℤ), 8, 65, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (98 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (98 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-57 : ℤ), 5, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (99 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (99 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-63 : ℤ), (-1 : ℤ), (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (100 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (100 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-63 : ℤ), (-1 : ℤ), 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (101 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (101 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-63 : ℤ), 2, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (102 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (102 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-57 : ℤ), 8, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (103 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (103 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-57 : ℤ), 8, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (104 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (104 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-47 : ℤ), 11, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (105 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (105 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-57 : ℤ), (-1 : ℤ), 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (106 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (106 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-57 : ℤ), 2, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (107 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (107 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-63 : ℤ), 5, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (108 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (108 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-63 : ℤ), (-1 : ℤ), 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (109 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (109 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-63 : ℤ), 2, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (110 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (110 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-53 : ℤ), 11, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (111 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (111 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-57 : ℤ), 8, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (112 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (112 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-67 : ℤ), (-1 : ℤ), (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (113 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (113 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-67 : ℤ), (-1 : ℤ), 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (114 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (114 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-67 : ℤ), 2, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (115 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (115 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-53 : ℤ), 8, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (116 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (116 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-63 : ℤ), 5, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (117 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (117 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-53 : ℤ), 2, 51, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (118 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (118 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-23 : ℤ), 17, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (119 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (119 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-53 : ℤ), 11, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (120 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (120 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-67 : ℤ), 5, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (121 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (121 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-67 : ℤ), (-1 : ℤ), 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (122 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (122 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-67 : ℤ), 2, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (123 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (123 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-63 : ℤ), (-1 : ℤ), 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (124 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (124 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-63 : ℤ), 2, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (125 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (125 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-23 : ℤ), 2, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (126 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (126 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-57 : ℤ), 8, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (127 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (127 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-57 : ℤ), (-1 : ℤ), 51, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (128 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (128 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-57 : ℤ), 2, 51, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (129 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (129 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-67 : ℤ), 5, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (130 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (130 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-57 : ℤ), 11, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (131 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (131 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-63 : ℤ), 5, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (132 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (132 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-43 : ℤ), 11, 51, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (133 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (133 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-73 : ℤ), (-1 : ℤ), (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (134 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (134 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-73 : ℤ), (-1 : ℤ), 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (135 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (135 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-73 : ℤ), 2, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (136 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (136 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-67 : ℤ), (-1 : ℤ), 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (137 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (137 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-67 : ℤ), 2, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (138 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (138 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-47 : ℤ), 5, 65, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (139 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (139 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-63 : ℤ), 11, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (140 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (140 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-63 : ℤ), 11, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (141 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (141 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-73 : ℤ), 5, (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (142 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (142 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-73 : ℤ), (-1 : ℤ), 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (143 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (143 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-73 : ℤ), 2, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (144 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (144 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-67 : ℤ), 5, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (145 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (145 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-63 : ℤ), (-1 : ℤ), 51, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (146 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (146 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-63 : ℤ), 2, 51, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (147 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (147 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-57 : ℤ), 14, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (148 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (148 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-77 : ℤ), (-1 : ℤ), (-5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (149 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (149 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-77 : ℤ), (-1 : ℤ), 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (150 : ℤ) + 844 ∧ u % 2 = 1)) : ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (150 : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w :=
  ⟨(-77 : ℤ), 2, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_0_19 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 19) (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (n : ℤ) + 844 ∧ u % 2 = 1)) :
    ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (n : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w := by
  interval_cases n
  · exact exists_0 hc
  · exact exists_1 hc
  · exact exists_2 hc
  · exact exists_3 hc
  · exact exists_4 hc
  · exact exists_5 hc
  · exact exists_6 hc
  · exact exists_7 hc
  · exact exists_8 hc
  · exact exists_9 hc
  · exact exists_10 hc
  · exact exists_11 hc
  · exact exists_12 hc
  · exact exists_13 hc
  · exact exists_14 hc
  · exact exists_15 hc
  · exact exists_16 hc
  · exact exists_17 hc
  · exact exists_18 hc
  · exact exists_19 hc
private theorem exists_block_20_39 (n : ℕ) (hlo : 20 ≤ n) (hhi : n ≤ 39) (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (n : ℤ) + 844 ∧ u % 2 = 1)) :
    ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (n : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w := by
  interval_cases n
  · exact exists_20 hc
  · exact exists_21 hc
  · exact exists_22 hc
  · exact exists_23 hc
  · exact exists_24 hc
  · exact exists_25 hc
  · exact exists_26 hc
  · exact exists_27 hc
  · exact exists_28 hc
  · exact exists_29 hc
  · exact exists_30 hc
  · exact exists_31 hc
  · exact exists_32 hc
  · exact exists_33 hc
  · exact exists_34 hc
  · exact exists_35 hc
  · exact exists_36 hc
  · exact exists_37 hc
  · exact exists_38 hc
  · exact exists_39 hc
private theorem exists_block_40_59 (n : ℕ) (hlo : 40 ≤ n) (hhi : n ≤ 59) (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (n : ℤ) + 844 ∧ u % 2 = 1)) :
    ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (n : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w := by
  interval_cases n
  · exact exists_40 hc
  · exact exists_41 hc
  · exact exists_42 hc
  · exact exists_43 hc
  · exact exists_44 hc
  · exact exists_45 hc
  · exact exists_46 hc
  · exact exists_47 hc
  · exact exists_48 hc
  · exact exists_49 hc
  · exact exists_50 hc
  · exact exists_51 hc
  · exact exists_52 hc
  · exact exists_53 hc
  · exact exists_54 hc
  · exact exists_55 hc
  · exact exists_56 hc
  · exact exists_57 hc
  · exact exists_58 hc
  · exact exists_59 hc
private theorem exists_block_60_79 (n : ℕ) (hlo : 60 ≤ n) (hhi : n ≤ 79) (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (n : ℤ) + 844 ∧ u % 2 = 1)) :
    ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (n : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w := by
  interval_cases n
  · exact exists_60 hc
  · exact exists_61 hc
  · exact exists_62 hc
  · exact exists_63 hc
  · exact exists_64 hc
  · exact exists_65 hc
  · exact exists_66 hc
  · exact exists_67 hc
  · exact exists_68 hc
  · exact exists_69 hc
  · exact exists_70 hc
  · exact exists_71 hc
  · exact exists_72 hc
  · exact exists_73 hc
  · exact exists_74 hc
  · exact exists_75 hc
  · exact exists_76 hc
  · exact exists_77 hc
  · exact exists_78 hc
  · exact exists_79 hc
private theorem exists_block_80_99 (n : ℕ) (hlo : 80 ≤ n) (hhi : n ≤ 99) (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (n : ℤ) + 844 ∧ u % 2 = 1)) :
    ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (n : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w := by
  interval_cases n
  · exact exists_80 hc
  · exact exists_81 hc
  · exact exists_82 hc
  · exact exists_83 hc
  · exact exists_84 hc
  · exact exists_85 hc
  · exact exists_86 hc
  · exact exists_87 hc
  · exact exists_88 hc
  · exact exists_89 hc
  · exact exists_90 hc
  · exact exists_91 hc
  · exact exists_92 hc
  · exact exists_93 hc
  · exact exists_94 hc
  · exact exists_95 hc
  · exact exists_96 hc
  · exact exists_97 hc
  · exact exists_98 hc
  · exact exists_99 hc
private theorem exists_block_100_119 (n : ℕ) (hlo : 100 ≤ n) (hhi : n ≤ 119) (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (n : ℤ) + 844 ∧ u % 2 = 1)) :
    ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (n : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w := by
  interval_cases n
  · exact exists_100 hc
  · exact exists_101 hc
  · exact exists_102 hc
  · exact exists_103 hc
  · exact exists_104 hc
  · exact exists_105 hc
  · exact exists_106 hc
  · exact exists_107 hc
  · exact exists_108 hc
  · exact exists_109 hc
  · exact exists_110 hc
  · exact exists_111 hc
  · exact exists_112 hc
  · exact exists_113 hc
  · exact exists_114 hc
  · exact exists_115 hc
  · exact exists_116 hc
  · exact exists_117 hc
  · exact exists_118 hc
  · exact exists_119 hc
private theorem exists_block_120_139 (n : ℕ) (hlo : 120 ≤ n) (hhi : n ≤ 139) (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (n : ℤ) + 844 ∧ u % 2 = 1)) :
    ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (n : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w := by
  interval_cases n
  · exact exists_120 hc
  · exact exists_121 hc
  · exact exists_122 hc
  · exact exists_123 hc
  · exact exists_124 hc
  · exact exists_125 hc
  · exact exists_126 hc
  · exact exists_127 hc
  · exact exists_128 hc
  · exact exists_129 hc
  · exact exists_130 hc
  · exact exists_131 hc
  · exact exists_132 hc
  · exact exists_133 hc
  · exact exists_134 hc
  · exact exists_135 hc
  · exact exists_136 hc
  · exact exists_137 hc
  · exact exists_138 hc
  · exact exists_139 hc
private theorem exists_block_140_150 (n : ℕ) (hlo : 140 ≤ n) (hhi : n ≤ 150) (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (n : ℤ) + 844 ∧ u % 2 = 1)) :
    ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (n : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w := by
  interval_cases n
  · exact exists_140 hc
  · exact exists_141 hc
  · exact exists_142 hc
  · exact exists_143 hc
  · exact exists_144 hc
  · exact exists_145 hc
  · exact exists_146 hc
  · exact exists_147 hc
  · exact exists_148 hc
  · exact exists_149 hc
  · exact exists_150 hc

private theorem exists_of_range (n : ℕ) (hlo : 0 ≤ n) (hN : n ≤ 150) (hc : (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (n : ℤ) + 844 ∧ u % 2 = 1)) :
    ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (n : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w := by
  rcases Nat.lt_or_ge n 20 with h20 | h20
  · exact exists_block_0_19 n hlo (Nat.lt_succ_iff.mp h20) hc
  rcases Nat.lt_or_ge n 40 with h40 | h40
  · exact exists_block_20_39 n h20 (Nat.lt_succ_iff.mp h40) hc
  rcases Nat.lt_or_ge n 60 with h60 | h60
  · exact exists_block_40_59 n h40 (Nat.lt_succ_iff.mp h60) hc
  rcases Nat.lt_or_ge n 80 with h80 | h80
  · exact exists_block_60_79 n h60 (Nat.lt_succ_iff.mp h80) hc
  rcases Nat.lt_or_ge n 100 with h100 | h100
  · exact exists_block_80_99 n h80 (Nat.lt_succ_iff.mp h100) hc
  rcases Nat.lt_or_ge n 120 with h120 | h120
  · exact exists_block_100_119 n h100 (Nat.lt_succ_iff.mp h120) hc
  rcases Nat.lt_or_ge n 140 with h140 | h140
  · exact exists_block_120_139 n h120 (Nat.lt_succ_iff.mp h140) hc
  exact exists_block_140_150 n h140 hN hc

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (n : ℤ) + 844 ∧ u % 2 = 1) → ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (n : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → (∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (n : ℤ) + 844 ∧ u % 2 = 1) → ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (n : ℤ) + 844 ∧ u % 2 = 1 ∧ v % 3 = 2 ∧ -1 ≤ v ∧ w % 14 = 9 ∧ -5 ≤ w

theorem H1_holds : H1 := by
  intro n hN hc
  exact exists_of_range n (Nat.zero_le n) hN hc

theorem main : H1 → H2 → OMA.R_OeisA255916_conjecture_1_R1.H2 := by
  intro h1 h2 n hc
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 n h hc
  · exact h1 n h hc

end OMA.R_OeisA255916_conjecture_1_R1_H2_R1
