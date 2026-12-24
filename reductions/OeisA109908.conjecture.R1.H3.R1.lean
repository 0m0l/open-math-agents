import OMAReductions.R_OeisA109908_conjecture_R1
import Mathlib

/-
  Explicit witnesses for 2 ≤ t ≤ 160 of H3 of OeisA109908.conjecture.R1.
  The leftover is the same statement for t > 160.
-/

namespace OMA.R_OeisA109908_conjecture_R1_H3_R1

private theorem exists_2 (h1 : ¬ (2 * 2 - 1).Prime) (h2 : ¬ (4 * 2 - 3).Prime) : ∃ u p : ℕ, u < 2 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 2 * (2 + 1) :=
  absurd (by norm_num) h1
private theorem exists_3 (h1 : ¬ (2 * 3 - 1).Prime) (h2 : ¬ (4 * 3 - 3).Prime) : ∃ u p : ℕ, u < 3 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 3 * (3 + 1) :=
  absurd (by norm_num) h1
private theorem exists_4 (h1 : ¬ (2 * 4 - 1).Prime) (h2 : ¬ (4 * 4 - 3).Prime) : ∃ u p : ℕ, u < 4 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 4 * (4 + 1) :=
  absurd (by norm_num) h1
private theorem exists_5 (h1 : ¬ (2 * 5 - 1).Prime) (h2 : ¬ (4 * 5 - 3).Prime) : ∃ u p : ℕ, u < 5 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 5 * (5 + 1) :=
  absurd (by norm_num) h2
private theorem exists_6 (h1 : ¬ (2 * 6 - 1).Prime) (h2 : ¬ (4 * 6 - 3).Prime) : ∃ u p : ℕ, u < 6 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 6 * (6 + 1) :=
  absurd (by norm_num) h1
private theorem exists_7 (h1 : ¬ (2 * 7 - 1).Prime) (h2 : ¬ (4 * 7 - 3).Prime) : ∃ u p : ℕ, u < 7 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 7 * (7 + 1) :=
  absurd (by norm_num) h1
private theorem exists_8 (h1 : ¬ (2 * 8 - 1).Prime) (h2 : ¬ (4 * 8 - 3).Prime) : ∃ u p : ℕ, u < 8 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 8 * (8 + 1) :=
  absurd (by norm_num) h2
private theorem exists_9 (h1 : ¬ (2 * 9 - 1).Prime) (h2 : ¬ (4 * 9 - 3).Prime) : ∃ u p : ℕ, u < 9 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 9 * (9 + 1) :=
  absurd (by norm_num) h1
private theorem exists_10 (h1 : ¬ (2 * 10 - 1).Prime) (h2 : ¬ (4 * 10 - 3).Prime) : ∃ u p : ℕ, u < 10 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 10 * (10 + 1) :=
  absurd (by norm_num) h1
private theorem exists_11 (h1 : ¬ (2 * 11 - 1).Prime) (h2 : ¬ (4 * 11 - 3).Prime) : ∃ u p : ℕ, u < 11 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 11 * (11 + 1) :=
  absurd (by norm_num) h2
private theorem exists_12 (h1 : ¬ (2 * 12 - 1).Prime) (h2 : ¬ (4 * 12 - 3).Prime) : ∃ u p : ℕ, u < 12 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 12 * (12 + 1) :=
  absurd (by norm_num) h1
private theorem exists_13 (h1 : ¬ (2 * 13 - 1).Prime) (h2 : ¬ (4 * 13 - 3).Prime) : ∃ u p : ℕ, u < 13 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 13 * (13 + 1) :=
  ⟨0, 181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 (h1 : ¬ (2 * 14 - 1).Prime) (h2 : ¬ (4 * 14 - 3).Prime) : ∃ u p : ℕ, u < 14 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 14 * (14 + 1) :=
  absurd (by norm_num) h2
private theorem exists_15 (h1 : ¬ (2 * 15 - 1).Prime) (h2 : ¬ (4 * 15 - 3).Prime) : ∃ u p : ℕ, u < 15 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 15 * (15 + 1) :=
  absurd (by norm_num) h1
private theorem exists_16 (h1 : ¬ (2 * 16 - 1).Prime) (h2 : ¬ (4 * 16 - 3).Prime) : ∃ u p : ℕ, u < 16 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 16 * (16 + 1) :=
  absurd (by norm_num) h1
private theorem exists_17 (h1 : ¬ (2 * 17 - 1).Prime) (h2 : ¬ (4 * 17 - 3).Prime) : ∃ u p : ℕ, u < 17 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 17 * (17 + 1) :=
  ⟨3, 293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 (h1 : ¬ (2 * 18 - 1).Prime) (h2 : ¬ (4 * 18 - 3).Prime) : ∃ u p : ℕ, u < 18 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 18 * (18 + 1) :=
  ⟨5, 311, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 (h1 : ¬ (2 * 19 - 1).Prime) (h2 : ¬ (4 * 19 - 3).Prime) : ∃ u p : ℕ, u < 19 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 19 * (19 + 1) :=
  absurd (by norm_num) h1
private theorem exists_20 (h1 : ¬ (2 * 20 - 1).Prime) (h2 : ¬ (4 * 20 - 3).Prime) : ∃ u p : ℕ, u < 20 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 20 * (20 + 1) :=
  ⟨0, 419, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 (h1 : ¬ (2 * 21 - 1).Prime) (h2 : ¬ (4 * 21 - 3).Prime) : ∃ u p : ℕ, u < 21 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 21 * (21 + 1) :=
  absurd (by norm_num) h1
private theorem exists_22 (h1 : ¬ (2 * 22 - 1).Prime) (h2 : ¬ (4 * 22 - 3).Prime) : ∃ u p : ℕ, u < 22 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 22 * (22 + 1) :=
  absurd (by norm_num) h1
private theorem exists_23 (h1 : ¬ (2 * 23 - 1).Prime) (h2 : ¬ (4 * 23 - 3).Prime) : ∃ u p : ℕ, u < 23 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 23 * (23 + 1) :=
  absurd (by norm_num) h2
private theorem exists_24 (h1 : ¬ (2 * 24 - 1).Prime) (h2 : ¬ (4 * 24 - 3).Prime) : ∃ u p : ℕ, u < 24 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 24 * (24 + 1) :=
  absurd (by norm_num) h1
private theorem exists_25 (h1 : ¬ (2 * 25 - 1).Prime) (h2 : ¬ (4 * 25 - 3).Prime) : ∃ u p : ℕ, u < 25 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 25 * (25 + 1) :=
  absurd (by norm_num) h2
private theorem exists_26 (h1 : ¬ (2 * 26 - 1).Prime) (h2 : ¬ (4 * 26 - 3).Prime) : ∃ u p : ℕ, u < 26 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 26 * (26 + 1) :=
  absurd (by norm_num) h2
private theorem exists_27 (h1 : ¬ (2 * 27 - 1).Prime) (h2 : ¬ (4 * 27 - 3).Prime) : ∃ u p : ℕ, u < 27 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 27 * (27 + 1) :=
  absurd (by norm_num) h1
private theorem exists_28 (h1 : ¬ (2 * 28 - 1).Prime) (h2 : ¬ (4 * 28 - 3).Prime) : ∃ u p : ℕ, u < 28 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 28 * (28 + 1) :=
  absurd (by norm_num) h2
private theorem exists_29 (h1 : ¬ (2 * 29 - 1).Prime) (h2 : ¬ (4 * 29 - 3).Prime) : ∃ u p : ℕ, u < 29 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 29 * (29 + 1) :=
  absurd (by norm_num) h2
private theorem exists_30 (h1 : ¬ (2 * 30 - 1).Prime) (h2 : ¬ (4 * 30 - 3).Prime) : ∃ u p : ℕ, u < 30 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 30 * (30 + 1) :=
  absurd (by norm_num) h1
private theorem exists_31 (h1 : ¬ (2 * 31 - 1).Prime) (h2 : ¬ (4 * 31 - 3).Prime) : ∃ u p : ℕ, u < 31 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 31 * (31 + 1) :=
  absurd (by norm_num) h1
private theorem exists_32 (h1 : ¬ (2 * 32 - 1).Prime) (h2 : ¬ (4 * 32 - 3).Prime) : ∃ u p : ℕ, u < 32 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 32 * (32 + 1) :=
  ⟨2, 1049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 (h1 : ¬ (2 * 33 - 1).Prime) (h2 : ¬ (4 * 33 - 3).Prime) : ∃ u p : ℕ, u < 33 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 33 * (33 + 1) :=
  ⟨3, 1109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 (h1 : ¬ (2 * 34 - 1).Prime) (h2 : ¬ (4 * 34 - 3).Prime) : ∃ u p : ℕ, u < 34 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 34 * (34 + 1) :=
  absurd (by norm_num) h1
private theorem exists_35 (h1 : ¬ (2 * 35 - 1).Prime) (h2 : ¬ (4 * 35 - 3).Prime) : ∃ u p : ℕ, u < 35 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 35 * (35 + 1) :=
  absurd (by norm_num) h2
private theorem exists_36 (h1 : ¬ (2 * 36 - 1).Prime) (h2 : ¬ (4 * 36 - 3).Prime) : ∃ u p : ℕ, u < 36 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 36 * (36 + 1) :=
  absurd (by norm_num) h1
private theorem exists_37 (h1 : ¬ (2 * 37 - 1).Prime) (h2 : ¬ (4 * 37 - 3).Prime) : ∃ u p : ℕ, u < 37 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 37 * (37 + 1) :=
  absurd (by norm_num) h1
private theorem exists_38 (h1 : ¬ (2 * 38 - 1).Prime) (h2 : ¬ (4 * 38 - 3).Prime) : ∃ u p : ℕ, u < 38 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 38 * (38 + 1) :=
  absurd (by norm_num) h2
private theorem exists_39 (h1 : ¬ (2 * 39 - 1).Prime) (h2 : ¬ (4 * 39 - 3).Prime) : ∃ u p : ℕ, u < 39 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 39 * (39 + 1) :=
  ⟨0, 1559, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (h1 : ¬ (2 * 40 - 1).Prime) (h2 : ¬ (4 * 40 - 3).Prime) : ∃ u p : ℕ, u < 40 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 40 * (40 + 1) :=
  absurd (by norm_num) h1
private theorem exists_41 (h1 : ¬ (2 * 41 - 1).Prime) (h2 : ¬ (4 * 41 - 3).Prime) : ∃ u p : ℕ, u < 41 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 41 * (41 + 1) :=
  ⟨0, 1721, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (h1 : ¬ (2 * 42 - 1).Prime) (h2 : ¬ (4 * 42 - 3).Prime) : ∃ u p : ℕ, u < 42 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 42 * (42 + 1) :=
  absurd (by norm_num) h1
private theorem exists_43 (h1 : ¬ (2 * 43 - 1).Prime) (h2 : ¬ (4 * 43 - 3).Prime) : ∃ u p : ℕ, u < 43 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 43 * (43 + 1) :=
  ⟨1, 1889, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (h1 : ¬ (2 * 44 - 1).Prime) (h2 : ¬ (4 * 44 - 3).Prime) : ∃ u p : ℕ, u < 44 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 44 * (44 + 1) :=
  absurd (by norm_num) h2
private theorem exists_45 (h1 : ¬ (2 * 45 - 1).Prime) (h2 : ¬ (4 * 45 - 3).Prime) : ∃ u p : ℕ, u < 45 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 45 * (45 + 1) :=
  absurd (by norm_num) h1
private theorem exists_46 (h1 : ¬ (2 * 46 - 1).Prime) (h2 : ¬ (4 * 46 - 3).Prime) : ∃ u p : ℕ, u < 46 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 46 * (46 + 1) :=
  absurd (by norm_num) h2
private theorem exists_47 (h1 : ¬ (2 * 47 - 1).Prime) (h2 : ¬ (4 * 47 - 3).Prime) : ∃ u p : ℕ, u < 47 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 47 * (47 + 1) :=
  ⟨3, 2243, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (h1 : ¬ (2 * 48 - 1).Prime) (h2 : ¬ (4 * 48 - 3).Prime) : ∃ u p : ℕ, u < 48 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 48 * (48 + 1) :=
  ⟨0, 2351, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 (h1 : ¬ (2 * 49 - 1).Prime) (h2 : ¬ (4 * 49 - 3).Prime) : ∃ u p : ℕ, u < 49 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 49 * (49 + 1) :=
  absurd (by norm_num) h1
private theorem exists_50 (h1 : ¬ (2 * 50 - 1).Prime) (h2 : ¬ (4 * 50 - 3).Prime) : ∃ u p : ℕ, u < 50 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 50 * (50 + 1) :=
  absurd (by norm_num) h2
private theorem exists_51 (h1 : ¬ (2 * 51 - 1).Prime) (h2 : ¬ (4 * 51 - 3).Prime) : ∃ u p : ℕ, u < 51 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 51 * (51 + 1) :=
  absurd (by norm_num) h1
private theorem exists_52 (h1 : ¬ (2 * 52 - 1).Prime) (h2 : ¬ (4 * 52 - 3).Prime) : ∃ u p : ℕ, u < 52 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 52 * (52 + 1) :=
  absurd (by norm_num) h1
private theorem exists_53 (h1 : ¬ (2 * 53 - 1).Prime) (h2 : ¬ (4 * 53 - 3).Prime) : ∃ u p : ℕ, u < 53 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 53 * (53 + 1) :=
  ⟨0, 2861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (h1 : ¬ (2 * 54 - 1).Prime) (h2 : ¬ (4 * 54 - 3).Prime) : ∃ u p : ℕ, u < 54 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 54 * (54 + 1) :=
  absurd (by norm_num) h1
private theorem exists_55 (h1 : ¬ (2 * 55 - 1).Prime) (h2 : ¬ (4 * 55 - 3).Prime) : ∃ u p : ℕ, u < 55 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 55 * (55 + 1) :=
  absurd (by norm_num) h1
private theorem exists_56 (h1 : ¬ (2 * 56 - 1).Prime) (h2 : ¬ (4 * 56 - 3).Prime) : ∃ u p : ℕ, u < 56 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 56 * (56 + 1) :=
  ⟨0, 3191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 (h1 : ¬ (2 * 57 - 1).Prime) (h2 : ¬ (4 * 57 - 3).Prime) : ∃ u p : ℕ, u < 57 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 57 * (57 + 1) :=
  absurd (by norm_num) h1
private theorem exists_58 (h1 : ¬ (2 * 58 - 1).Prime) (h2 : ¬ (4 * 58 - 3).Prime) : ∃ u p : ℕ, u < 58 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 58 * (58 + 1) :=
  absurd (by norm_num) h2
private theorem exists_59 (h1 : ¬ (2 * 59 - 1).Prime) (h2 : ¬ (4 * 59 - 3).Prime) : ∃ u p : ℕ, u < 59 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 59 * (59 + 1) :=
  absurd (by norm_num) h2
private theorem exists_60 (h1 : ¬ (2 * 60 - 1).Prime) (h2 : ¬ (4 * 60 - 3).Prime) : ∃ u p : ℕ, u < 60 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 60 * (60 + 1) :=
  ⟨0, 3659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 (h1 : ¬ (2 * 61 - 1).Prime) (h2 : ¬ (4 * 61 - 3).Prime) : ∃ u p : ℕ, u < 61 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 61 * (61 + 1) :=
  absurd (by norm_num) h2
private theorem exists_62 (h1 : ¬ (2 * 62 - 1).Prime) (h2 : ¬ (4 * 62 - 3).Prime) : ∃ u p : ℕ, u < 62 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 62 * (62 + 1) :=
  ⟨6, 3863, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (h1 : ¬ (2 * 63 - 1).Prime) (h2 : ¬ (4 * 63 - 3).Prime) : ∃ u p : ℕ, u < 63 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 63 * (63 + 1) :=
  ⟨3, 4019, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (h1 : ¬ (2 * 64 - 1).Prime) (h2 : ¬ (4 * 64 - 3).Prime) : ∃ u p : ℕ, u < 64 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 64 * (64 + 1) :=
  absurd (by norm_num) h1
private theorem exists_65 (h1 : ¬ (2 * 65 - 1).Prime) (h2 : ¬ (4 * 65 - 3).Prime) : ∃ u p : ℕ, u < 65 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 65 * (65 + 1) :=
  absurd (by norm_num) h2
private theorem exists_66 (h1 : ¬ (2 * 66 - 1).Prime) (h2 : ¬ (4 * 66 - 3).Prime) : ∃ u p : ℕ, u < 66 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 66 * (66 + 1) :=
  absurd (by norm_num) h1
private theorem exists_67 (h1 : ¬ (2 * 67 - 1).Prime) (h2 : ¬ (4 * 67 - 3).Prime) : ∃ u p : ℕ, u < 67 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 67 * (67 + 1) :=
  ⟨2, 4549, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (h1 : ¬ (2 * 68 - 1).Prime) (h2 : ¬ (4 * 68 - 3).Prime) : ∃ u p : ℕ, u < 68 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 68 * (68 + 1) :=
  absurd (by norm_num) h2
private theorem exists_69 (h1 : ¬ (2 * 69 - 1).Prime) (h2 : ¬ (4 * 69 - 3).Prime) : ∃ u p : ℕ, u < 69 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 69 * (69 + 1) :=
  absurd (by norm_num) h1
private theorem exists_70 (h1 : ¬ (2 * 70 - 1).Prime) (h2 : ¬ (4 * 70 - 3).Prime) : ∃ u p : ℕ, u < 70 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 70 * (70 + 1) :=
  absurd (by norm_num) h1
private theorem exists_71 (h1 : ¬ (2 * 71 - 1).Prime) (h2 : ¬ (4 * 71 - 3).Prime) : ∃ u p : ℕ, u < 71 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 71 * (71 + 1) :=
  absurd (by norm_num) h2
private theorem exists_72 (h1 : ¬ (2 * 72 - 1).Prime) (h2 : ¬ (4 * 72 - 3).Prime) : ∃ u p : ℕ, u < 72 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 72 * (72 + 1) :=
  ⟨12, 5099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 (h1 : ¬ (2 * 73 - 1).Prime) (h2 : ¬ (4 * 73 - 3).Prime) : ∃ u p : ℕ, u < 73 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 73 * (73 + 1) :=
  ⟨1, 5399, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (h1 : ¬ (2 * 74 - 1).Prime) (h2 : ¬ (4 * 74 - 3).Prime) : ∃ u p : ℕ, u < 74 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 74 * (74 + 1) :=
  absurd (by norm_num) h2
private theorem exists_75 (h1 : ¬ (2 * 75 - 1).Prime) (h2 : ¬ (4 * 75 - 3).Prime) : ∃ u p : ℕ, u < 75 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 75 * (75 + 1) :=
  absurd (by norm_num) h1
private theorem exists_76 (h1 : ¬ (2 * 76 - 1).Prime) (h2 : ¬ (4 * 76 - 3).Prime) : ∃ u p : ℕ, u < 76 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 76 * (76 + 1) :=
  absurd (by norm_num) h1
private theorem exists_77 (h1 : ¬ (2 * 77 - 1).Prime) (h2 : ¬ (4 * 77 - 3).Prime) : ∃ u p : ℕ, u < 77 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 77 * (77 + 1) :=
  ⟨12, 5849, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 (h1 : ¬ (2 * 78 - 1).Prime) (h2 : ¬ (4 * 78 - 3).Prime) : ∃ u p : ℕ, u < 78 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 78 * (78 + 1) :=
  ⟨5, 6131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 (h1 : ¬ (2 * 79 - 1).Prime) (h2 : ¬ (4 * 79 - 3).Prime) : ∃ u p : ℕ, u < 79 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 79 * (79 + 1) :=
  absurd (by norm_num) h1
private theorem exists_80 (h1 : ¬ (2 * 80 - 1).Prime) (h2 : ¬ (4 * 80 - 3).Prime) : ∃ u p : ℕ, u < 80 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 80 * (80 + 1) :=
  absurd (by norm_num) h2
private theorem exists_81 (h1 : ¬ (2 * 81 - 1).Prime) (h2 : ¬ (4 * 81 - 3).Prime) : ∃ u p : ℕ, u < 81 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 81 * (81 + 1) :=
  ⟨6, 6599, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (h1 : ¬ (2 * 82 - 1).Prime) (h2 : ¬ (4 * 82 - 3).Prime) : ∃ u p : ℕ, u < 82 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 82 * (82 + 1) :=
  absurd (by norm_num) h1
private theorem exists_83 (h1 : ¬ (2 * 83 - 1).Prime) (h2 : ¬ (4 * 83 - 3).Prime) : ∃ u p : ℕ, u < 83 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 83 * (83 + 1) :=
  ⟨0, 6971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (h1 : ¬ (2 * 84 - 1).Prime) (h2 : ¬ (4 * 84 - 3).Prime) : ∃ u p : ℕ, u < 84 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 84 * (84 + 1) :=
  absurd (by norm_num) h1
private theorem exists_85 (h1 : ¬ (2 * 85 - 1).Prime) (h2 : ¬ (4 * 85 - 3).Prime) : ∃ u p : ℕ, u < 85 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 85 * (85 + 1) :=
  absurd (by norm_num) h2
private theorem exists_86 (h1 : ¬ (2 * 86 - 1).Prime) (h2 : ¬ (4 * 86 - 3).Prime) : ∃ u p : ℕ, u < 86 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 86 * (86 + 1) :=
  ⟨0, 7481, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (h1 : ¬ (2 * 87 - 1).Prime) (h2 : ¬ (4 * 87 - 3).Prime) : ∃ u p : ℕ, u < 87 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 87 * (87 + 1) :=
  absurd (by norm_num) h1
private theorem exists_88 (h1 : ¬ (2 * 88 - 1).Prime) (h2 : ¬ (4 * 88 - 3).Prime) : ∃ u p : ℕ, u < 88 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 88 * (88 + 1) :=
  absurd (by norm_num) h2
private theorem exists_89 (h1 : ¬ (2 * 89 - 1).Prime) (h2 : ¬ (4 * 89 - 3).Prime) : ∃ u p : ℕ, u < 89 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 89 * (89 + 1) :=
  absurd (by norm_num) h2
private theorem exists_90 (h1 : ¬ (2 * 90 - 1).Prime) (h2 : ¬ (4 * 90 - 3).Prime) : ∃ u p : ℕ, u < 90 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 90 * (90 + 1) :=
  absurd (by norm_num) h1
private theorem exists_91 (h1 : ¬ (2 * 91 - 1).Prime) (h2 : ¬ (4 * 91 - 3).Prime) : ∃ u p : ℕ, u < 91 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 91 * (91 + 1) :=
  absurd (by norm_num) h1
private theorem exists_92 (h1 : ¬ (2 * 92 - 1).Prime) (h2 : ¬ (4 * 92 - 3).Prime) : ∃ u p : ℕ, u < 92 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 92 * (92 + 1) :=
  ⟨3, 8543, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (h1 : ¬ (2 * 93 - 1).Prime) (h2 : ¬ (4 * 93 - 3).Prime) : ∃ u p : ℕ, u < 93 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 93 * (93 + 1) :=
  ⟨0, 8741, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 (h1 : ¬ (2 * 94 - 1).Prime) (h2 : ¬ (4 * 94 - 3).Prime) : ∃ u p : ℕ, u < 94 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 94 * (94 + 1) :=
  absurd (by norm_num) h2
private theorem exists_95 (h1 : ¬ (2 * 95 - 1).Prime) (h2 : ¬ (4 * 95 - 3).Prime) : ∃ u p : ℕ, u < 95 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 95 * (95 + 1) :=
  ⟨9, 9029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (h1 : ¬ (2 * 96 - 1).Prime) (h2 : ¬ (4 * 96 - 3).Prime) : ∃ u p : ℕ, u < 96 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 96 * (96 + 1) :=
  absurd (by norm_num) h1
private theorem exists_97 (h1 : ¬ (2 * 97 - 1).Prime) (h2 : ¬ (4 * 97 - 3).Prime) : ∃ u p : ℕ, u < 97 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 97 * (97 + 1) :=
  absurd (by norm_num) h1
private theorem exists_98 (h1 : ¬ (2 * 98 - 1).Prime) (h2 : ¬ (4 * 98 - 3).Prime) : ∃ u p : ℕ, u < 98 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 98 * (98 + 1) :=
  absurd (by norm_num) h2
private theorem exists_99 (h1 : ¬ (2 * 99 - 1).Prime) (h2 : ¬ (4 * 99 - 3).Prime) : ∃ u p : ℕ, u < 99 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 99 * (99 + 1) :=
  absurd (by norm_num) h1
private theorem exists_100 (h1 : ¬ (2 * 100 - 1).Prime) (h2 : ¬ (4 * 100 - 3).Prime) : ∃ u p : ℕ, u < 100 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 100 * (100 + 1) :=
  absurd (by norm_num) h1
private theorem exists_101 (h1 : ¬ (2 * 101 - 1).Prime) (h2 : ¬ (4 * 101 - 3).Prime) : ∃ u p : ℕ, u < 101 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 101 * (101 + 1) :=
  absurd (by norm_num) h2
private theorem exists_102 (h1 : ¬ (2 * 102 - 1).Prime) (h2 : ¬ (4 * 102 - 3).Prime) : ∃ u p : ℕ, u < 102 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 102 * (102 + 1) :=
  ⟨2, 10499, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 (h1 : ¬ (2 * 103 - 1).Prime) (h2 : ¬ (4 * 103 - 3).Prime) : ∃ u p : ℕ, u < 103 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 103 * (103 + 1) :=
  absurd (by norm_num) h2
private theorem exists_104 (h1 : ¬ (2 * 104 - 1).Prime) (h2 : ¬ (4 * 104 - 3).Prime) : ∃ u p : ℕ, u < 104 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 104 * (104 + 1) :=
  ⟨5, 10889, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (h1 : ¬ (2 * 105 - 1).Prime) (h2 : ¬ (4 * 105 - 3).Prime) : ∃ u p : ℕ, u < 105 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 105 * (105 + 1) :=
  ⟨3, 11117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (h1 : ¬ (2 * 106 - 1).Prime) (h2 : ¬ (4 * 106 - 3).Prime) : ∃ u p : ℕ, u < 106 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 106 * (106 + 1) :=
  absurd (by norm_num) h1
private theorem exists_107 (h1 : ¬ (2 * 107 - 1).Prime) (h2 : ¬ (4 * 107 - 3).Prime) : ∃ u p : ℕ, u < 107 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 107 * (107 + 1) :=
  ⟨2, 11549, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (h1 : ¬ (2 * 108 - 1).Prime) (h2 : ¬ (4 * 108 - 3).Prime) : ∃ u p : ℕ, u < 108 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 108 * (108 + 1) :=
  ⟨8, 11699, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (h1 : ¬ (2 * 109 - 1).Prime) (h2 : ¬ (4 * 109 - 3).Prime) : ∃ u p : ℕ, u < 109 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 109 * (109 + 1) :=
  absurd (by norm_num) h2
private theorem exists_110 (h1 : ¬ (2 * 110 - 1).Prime) (h2 : ¬ (4 * 110 - 3).Prime) : ∃ u p : ℕ, u < 110 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 110 * (110 + 1) :=
  ⟨2, 12203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 (h1 : ¬ (2 * 111 - 1).Prime) (h2 : ¬ (4 * 111 - 3).Prime) : ∃ u p : ℕ, u < 111 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 111 * (111 + 1) :=
  ⟨5, 12401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (h1 : ¬ (2 * 112 - 1).Prime) (h2 : ¬ (4 * 112 - 3).Prime) : ∃ u p : ℕ, u < 112 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 112 * (112 + 1) :=
  absurd (by norm_num) h1
private theorem exists_113 (h1 : ¬ (2 * 113 - 1).Prime) (h2 : ¬ (4 * 113 - 3).Prime) : ∃ u p : ℕ, u < 113 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 113 * (113 + 1) :=
  absurd (by norm_num) h2
private theorem exists_114 (h1 : ¬ (2 * 114 - 1).Prime) (h2 : ¬ (4 * 114 - 3).Prime) : ∃ u p : ℕ, u < 114 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 114 * (114 + 1) :=
  absurd (by norm_num) h1
private theorem exists_115 (h1 : ¬ (2 * 115 - 1).Prime) (h2 : ¬ (4 * 115 - 3).Prime) : ∃ u p : ℕ, u < 115 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 115 * (115 + 1) :=
  absurd (by norm_num) h1
private theorem exists_116 (h1 : ¬ (2 * 116 - 1).Prime) (h2 : ¬ (4 * 116 - 3).Prime) : ∃ u p : ℕ, u < 116 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 116 * (116 + 1) :=
  absurd (by norm_num) h2
private theorem exists_117 (h1 : ¬ (2 * 117 - 1).Prime) (h2 : ¬ (4 * 117 - 3).Prime) : ∃ u p : ℕ, u < 117 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 117 * (117 + 1) :=
  absurd (by norm_num) h1
private theorem exists_118 (h1 : ¬ (2 * 118 - 1).Prime) (h2 : ¬ (4 * 118 - 3).Prime) : ∃ u p : ℕ, u < 118 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 118 * (118 + 1) :=
  ⟨3, 14029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (h1 : ¬ (2 * 119 - 1).Prime) (h2 : ¬ (4 * 119 - 3).Prime) : ∃ u p : ℕ, u < 119 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 119 * (119 + 1) :=
  ⟨5, 14249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (h1 : ¬ (2 * 120 - 1).Prime) (h2 : ¬ (4 * 120 - 3).Prime) : ∃ u p : ℕ, u < 120 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 120 * (120 + 1) :=
  absurd (by norm_num) h1
private theorem exists_121 (h1 : ¬ (2 * 121 - 1).Prime) (h2 : ¬ (4 * 121 - 3).Prime) : ∃ u p : ℕ, u < 121 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 121 * (121 + 1) :=
  absurd (by norm_num) h1
private theorem exists_122 (h1 : ¬ (2 * 122 - 1).Prime) (h2 : ¬ (4 * 122 - 3).Prime) : ∃ u p : ℕ, u < 122 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 122 * (122 + 1) :=
  ⟨17, 14699, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 (h1 : ¬ (2 * 123 - 1).Prime) (h2 : ¬ (4 * 123 - 3).Prime) : ∃ u p : ℕ, u < 123 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 123 * (123 + 1) :=
  ⟨9, 15161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (h1 : ¬ (2 * 124 - 1).Prime) (h2 : ¬ (4 * 124 - 3).Prime) : ∃ u p : ℕ, u < 124 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 124 * (124 + 1) :=
  ⟨1, 15497, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 (h1 : ¬ (2 * 125 - 1).Prime) (h2 : ¬ (4 * 125 - 3).Prime) : ∃ u p : ℕ, u < 125 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 125 * (125 + 1) :=
  ⟨0, 15749, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (h1 : ¬ (2 * 126 - 1).Prime) (h2 : ¬ (4 * 126 - 3).Prime) : ∃ u p : ℕ, u < 126 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 126 * (126 + 1) :=
  absurd (by norm_num) h1
private theorem exists_127 (h1 : ¬ (2 * 127 - 1).Prime) (h2 : ¬ (4 * 127 - 3).Prime) : ∃ u p : ℕ, u < 127 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 127 * (127 + 1) :=
  ⟨1, 16253, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (h1 : ¬ (2 * 128 - 1).Prime) (h2 : ¬ (4 * 128 - 3).Prime) : ∃ u p : ℕ, u < 128 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 128 * (128 + 1) :=
  absurd (by norm_num) h2
private theorem exists_129 (h1 : ¬ (2 * 129 - 1).Prime) (h2 : ¬ (4 * 129 - 3).Prime) : ∃ u p : ℕ, u < 129 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 129 * (129 + 1) :=
  absurd (by norm_num) h1
private theorem exists_130 (h1 : ¬ (2 * 130 - 1).Prime) (h2 : ¬ (4 * 130 - 3).Prime) : ∃ u p : ℕ, u < 130 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 130 * (130 + 1) :=
  ⟨0, 17029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (h1 : ¬ (2 * 131 - 1).Prime) (h2 : ¬ (4 * 131 - 3).Prime) : ∃ u p : ℕ, u < 131 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 131 * (131 + 1) :=
  absurd (by norm_num) h2
private theorem exists_132 (h1 : ¬ (2 * 132 - 1).Prime) (h2 : ¬ (4 * 132 - 3).Prime) : ∃ u p : ℕ, u < 132 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 132 * (132 + 1) :=
  absurd (by norm_num) h1
private theorem exists_133 (h1 : ¬ (2 * 133 - 1).Prime) (h2 : ¬ (4 * 133 - 3).Prime) : ∃ u p : ℕ, u < 133 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 133 * (133 + 1) :=
  ⟨5, 17791, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 (h1 : ¬ (2 * 134 - 1).Prime) (h2 : ¬ (4 * 134 - 3).Prime) : ∃ u p : ℕ, u < 134 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 134 * (134 + 1) :=
  ⟨0, 18089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (h1 : ¬ (2 * 135 - 1).Prime) (h2 : ¬ (4 * 135 - 3).Prime) : ∃ u p : ℕ, u < 135 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 135 * (135 + 1) :=
  absurd (by norm_num) h1
private theorem exists_136 (h1 : ¬ (2 * 136 - 1).Prime) (h2 : ¬ (4 * 136 - 3).Prime) : ∃ u p : ℕ, u < 136 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 136 * (136 + 1) :=
  absurd (by norm_num) h1
private theorem exists_137 (h1 : ¬ (2 * 137 - 1).Prime) (h2 : ¬ (4 * 137 - 3).Prime) : ∃ u p : ℕ, u < 137 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 137 * (137 + 1) :=
  ⟨2, 18899, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (h1 : ¬ (2 * 138 - 1).Prime) (h2 : ¬ (4 * 138 - 3).Prime) : ∃ u p : ℕ, u < 138 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 138 * (138 + 1) :=
  ⟨0, 19181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 (h1 : ¬ (2 * 139 - 1).Prime) (h2 : ¬ (4 * 139 - 3).Prime) : ∃ u p : ℕ, u < 139 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 139 * (139 + 1) :=
  absurd (by norm_num) h1
private theorem exists_140 (h1 : ¬ (2 * 140 - 1).Prime) (h2 : ¬ (4 * 140 - 3).Prime) : ∃ u p : ℕ, u < 140 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 140 * (140 + 1) :=
  absurd (by norm_num) h2
private theorem exists_141 (h1 : ¬ (2 * 141 - 1).Prime) (h2 : ¬ (4 * 141 - 3).Prime) : ∃ u p : ℕ, u < 141 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 141 * (141 + 1) :=
  absurd (by norm_num) h1
private theorem exists_142 (h1 : ¬ (2 * 142 - 1).Prime) (h2 : ¬ (4 * 142 - 3).Prime) : ∃ u p : ℕ, u < 142 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 142 * (142 + 1) :=
  absurd (by norm_num) h1
private theorem exists_143 (h1 : ¬ (2 * 143 - 1).Prime) (h2 : ¬ (4 * 143 - 3).Prime) : ∃ u p : ℕ, u < 143 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 143 * (143 + 1) :=
  absurd (by norm_num) h2
private theorem exists_144 (h1 : ¬ (2 * 144 - 1).Prime) (h2 : ¬ (4 * 144 - 3).Prime) : ∃ u p : ℕ, u < 144 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 144 * (144 + 1) :=
  ⟨0, 20879, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 (h1 : ¬ (2 * 145 - 1).Prime) (h2 : ¬ (4 * 145 - 3).Prime) : ∃ u p : ℕ, u < 145 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 145 * (145 + 1) :=
  absurd (by norm_num) h2
private theorem exists_146 (h1 : ¬ (2 * 146 - 1).Prime) (h2 : ¬ (4 * 146 - 3).Prime) : ∃ u p : ℕ, u < 146 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 146 * (146 + 1) :=
  ⟨6, 21419, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 (h1 : ¬ (2 * 147 - 1).Prime) (h2 : ¬ (4 * 147 - 3).Prime) : ∃ u p : ℕ, u < 147 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 147 * (147 + 1) :=
  absurd (by norm_num) h1
private theorem exists_148 (h1 : ¬ (2 * 148 - 1).Prime) (h2 : ¬ (4 * 148 - 3).Prime) : ∃ u p : ℕ, u < 148 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 148 * (148 + 1) :=
  ⟨0, 22051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (h1 : ¬ (2 * 149 - 1).Prime) (h2 : ¬ (4 * 149 - 3).Prime) : ∃ u p : ℕ, u < 149 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 149 * (149 + 1) :=
  absurd (by norm_num) h2
private theorem exists_150 (h1 : ¬ (2 * 150 - 1).Prime) (h2 : ¬ (4 * 150 - 3).Prime) : ∃ u p : ℕ, u < 150 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 150 * (150 + 1) :=
  ⟨2, 22643, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 (h1 : ¬ (2 * 151 - 1).Prime) (h2 : ¬ (4 * 151 - 3).Prime) : ∃ u p : ℕ, u < 151 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 151 * (151 + 1) :=
  absurd (by norm_num) h2
private theorem exists_152 (h1 : ¬ (2 * 152 - 1).Prime) (h2 : ¬ (4 * 152 - 3).Prime) : ∃ u p : ℕ, u < 152 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 152 * (152 + 1) :=
  ⟨12, 23099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 (h1 : ¬ (2 * 153 - 1).Prime) (h2 : ¬ (4 * 153 - 3).Prime) : ∃ u p : ℕ, u < 153 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 153 * (153 + 1) :=
  ⟨0, 23561, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 (h1 : ¬ (2 * 154 - 1).Prime) (h2 : ¬ (4 * 154 - 3).Prime) : ∃ u p : ℕ, u < 154 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 154 * (154 + 1) :=
  absurd (by norm_num) h1
private theorem exists_155 (h1 : ¬ (2 * 155 - 1).Prime) (h2 : ¬ (4 * 155 - 3).Prime) : ∃ u p : ℕ, u < 155 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 155 * (155 + 1) :=
  absurd (by norm_num) h2
private theorem exists_156 (h1 : ¬ (2 * 156 - 1).Prime) (h2 : ¬ (4 * 156 - 3).Prime) : ∃ u p : ℕ, u < 156 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 156 * (156 + 1) :=
  absurd (by norm_num) h1
private theorem exists_157 (h1 : ¬ (2 * 157 - 1).Prime) (h2 : ¬ (4 * 157 - 3).Prime) : ∃ u p : ℕ, u < 157 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 157 * (157 + 1) :=
  absurd (by norm_num) h1
private theorem exists_158 (h1 : ¬ (2 * 158 - 1).Prime) (h2 : ¬ (4 * 158 - 3).Prime) : ∃ u p : ℕ, u < 158 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 158 * (158 + 1) :=
  ⟨0, 25121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 (h1 : ¬ (2 * 159 - 1).Prime) (h2 : ¬ (4 * 159 - 3).Prime) : ∃ u p : ℕ, u < 159 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 159 * (159 + 1) :=
  absurd (by norm_num) h1
private theorem exists_160 (h1 : ¬ (2 * 160 - 1).Prime) (h2 : ¬ (4 * 160 - 3).Prime) : ∃ u p : ℕ, u < 160 ∧ p.Prime ∧ p + 1 + u * (u + 1) = 160 * (160 + 1) :=
  ⟨0, 25759, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_2_21 (t : ℕ) (hlo : 2 ≤ t) (hhi : t ≤ 21) (h1 : ¬ (2 * t - 1).Prime) (h2 : ¬ (4 * t - 3).Prime) :
    ∃ u p : ℕ, u < t ∧ p.Prime ∧ p + 1 + u * (u + 1) = t * (t + 1) := by
  interval_cases t
  · exact exists_2 h1 h2
  · exact exists_3 h1 h2
  · exact exists_4 h1 h2
  · exact exists_5 h1 h2
  · exact exists_6 h1 h2
  · exact exists_7 h1 h2
  · exact exists_8 h1 h2
  · exact exists_9 h1 h2
  · exact exists_10 h1 h2
  · exact exists_11 h1 h2
  · exact exists_12 h1 h2
  · exact exists_13 h1 h2
  · exact exists_14 h1 h2
  · exact exists_15 h1 h2
  · exact exists_16 h1 h2
  · exact exists_17 h1 h2
  · exact exists_18 h1 h2
  · exact exists_19 h1 h2
  · exact exists_20 h1 h2
  · exact exists_21 h1 h2
private theorem exists_block_22_41 (t : ℕ) (hlo : 22 ≤ t) (hhi : t ≤ 41) (h1 : ¬ (2 * t - 1).Prime) (h2 : ¬ (4 * t - 3).Prime) :
    ∃ u p : ℕ, u < t ∧ p.Prime ∧ p + 1 + u * (u + 1) = t * (t + 1) := by
  interval_cases t
  · exact exists_22 h1 h2
  · exact exists_23 h1 h2
  · exact exists_24 h1 h2
  · exact exists_25 h1 h2
  · exact exists_26 h1 h2
  · exact exists_27 h1 h2
  · exact exists_28 h1 h2
  · exact exists_29 h1 h2
  · exact exists_30 h1 h2
  · exact exists_31 h1 h2
  · exact exists_32 h1 h2
  · exact exists_33 h1 h2
  · exact exists_34 h1 h2
  · exact exists_35 h1 h2
  · exact exists_36 h1 h2
  · exact exists_37 h1 h2
  · exact exists_38 h1 h2
  · exact exists_39 h1 h2
  · exact exists_40 h1 h2
  · exact exists_41 h1 h2
private theorem exists_block_42_61 (t : ℕ) (hlo : 42 ≤ t) (hhi : t ≤ 61) (h1 : ¬ (2 * t - 1).Prime) (h2 : ¬ (4 * t - 3).Prime) :
    ∃ u p : ℕ, u < t ∧ p.Prime ∧ p + 1 + u * (u + 1) = t * (t + 1) := by
  interval_cases t
  · exact exists_42 h1 h2
  · exact exists_43 h1 h2
  · exact exists_44 h1 h2
  · exact exists_45 h1 h2
  · exact exists_46 h1 h2
  · exact exists_47 h1 h2
  · exact exists_48 h1 h2
  · exact exists_49 h1 h2
  · exact exists_50 h1 h2
  · exact exists_51 h1 h2
  · exact exists_52 h1 h2
  · exact exists_53 h1 h2
  · exact exists_54 h1 h2
  · exact exists_55 h1 h2
  · exact exists_56 h1 h2
  · exact exists_57 h1 h2
  · exact exists_58 h1 h2
  · exact exists_59 h1 h2
  · exact exists_60 h1 h2
  · exact exists_61 h1 h2
private theorem exists_block_62_81 (t : ℕ) (hlo : 62 ≤ t) (hhi : t ≤ 81) (h1 : ¬ (2 * t - 1).Prime) (h2 : ¬ (4 * t - 3).Prime) :
    ∃ u p : ℕ, u < t ∧ p.Prime ∧ p + 1 + u * (u + 1) = t * (t + 1) := by
  interval_cases t
  · exact exists_62 h1 h2
  · exact exists_63 h1 h2
  · exact exists_64 h1 h2
  · exact exists_65 h1 h2
  · exact exists_66 h1 h2
  · exact exists_67 h1 h2
  · exact exists_68 h1 h2
  · exact exists_69 h1 h2
  · exact exists_70 h1 h2
  · exact exists_71 h1 h2
  · exact exists_72 h1 h2
  · exact exists_73 h1 h2
  · exact exists_74 h1 h2
  · exact exists_75 h1 h2
  · exact exists_76 h1 h2
  · exact exists_77 h1 h2
  · exact exists_78 h1 h2
  · exact exists_79 h1 h2
  · exact exists_80 h1 h2
  · exact exists_81 h1 h2
private theorem exists_block_82_101 (t : ℕ) (hlo : 82 ≤ t) (hhi : t ≤ 101) (h1 : ¬ (2 * t - 1).Prime) (h2 : ¬ (4 * t - 3).Prime) :
    ∃ u p : ℕ, u < t ∧ p.Prime ∧ p + 1 + u * (u + 1) = t * (t + 1) := by
  interval_cases t
  · exact exists_82 h1 h2
  · exact exists_83 h1 h2
  · exact exists_84 h1 h2
  · exact exists_85 h1 h2
  · exact exists_86 h1 h2
  · exact exists_87 h1 h2
  · exact exists_88 h1 h2
  · exact exists_89 h1 h2
  · exact exists_90 h1 h2
  · exact exists_91 h1 h2
  · exact exists_92 h1 h2
  · exact exists_93 h1 h2
  · exact exists_94 h1 h2
  · exact exists_95 h1 h2
  · exact exists_96 h1 h2
  · exact exists_97 h1 h2
  · exact exists_98 h1 h2
  · exact exists_99 h1 h2
  · exact exists_100 h1 h2
  · exact exists_101 h1 h2
private theorem exists_block_102_121 (t : ℕ) (hlo : 102 ≤ t) (hhi : t ≤ 121) (h1 : ¬ (2 * t - 1).Prime) (h2 : ¬ (4 * t - 3).Prime) :
    ∃ u p : ℕ, u < t ∧ p.Prime ∧ p + 1 + u * (u + 1) = t * (t + 1) := by
  interval_cases t
  · exact exists_102 h1 h2
  · exact exists_103 h1 h2
  · exact exists_104 h1 h2
  · exact exists_105 h1 h2
  · exact exists_106 h1 h2
  · exact exists_107 h1 h2
  · exact exists_108 h1 h2
  · exact exists_109 h1 h2
  · exact exists_110 h1 h2
  · exact exists_111 h1 h2
  · exact exists_112 h1 h2
  · exact exists_113 h1 h2
  · exact exists_114 h1 h2
  · exact exists_115 h1 h2
  · exact exists_116 h1 h2
  · exact exists_117 h1 h2
  · exact exists_118 h1 h2
  · exact exists_119 h1 h2
  · exact exists_120 h1 h2
  · exact exists_121 h1 h2
private theorem exists_block_122_141 (t : ℕ) (hlo : 122 ≤ t) (hhi : t ≤ 141) (h1 : ¬ (2 * t - 1).Prime) (h2 : ¬ (4 * t - 3).Prime) :
    ∃ u p : ℕ, u < t ∧ p.Prime ∧ p + 1 + u * (u + 1) = t * (t + 1) := by
  interval_cases t
  · exact exists_122 h1 h2
  · exact exists_123 h1 h2
  · exact exists_124 h1 h2
  · exact exists_125 h1 h2
  · exact exists_126 h1 h2
  · exact exists_127 h1 h2
  · exact exists_128 h1 h2
  · exact exists_129 h1 h2
  · exact exists_130 h1 h2
  · exact exists_131 h1 h2
  · exact exists_132 h1 h2
  · exact exists_133 h1 h2
  · exact exists_134 h1 h2
  · exact exists_135 h1 h2
  · exact exists_136 h1 h2
  · exact exists_137 h1 h2
  · exact exists_138 h1 h2
  · exact exists_139 h1 h2
  · exact exists_140 h1 h2
  · exact exists_141 h1 h2
private theorem exists_block_142_160 (t : ℕ) (hlo : 142 ≤ t) (hhi : t ≤ 160) (h1 : ¬ (2 * t - 1).Prime) (h2 : ¬ (4 * t - 3).Prime) :
    ∃ u p : ℕ, u < t ∧ p.Prime ∧ p + 1 + u * (u + 1) = t * (t + 1) := by
  interval_cases t
  · exact exists_142 h1 h2
  · exact exists_143 h1 h2
  · exact exists_144 h1 h2
  · exact exists_145 h1 h2
  · exact exists_146 h1 h2
  · exact exists_147 h1 h2
  · exact exists_148 h1 h2
  · exact exists_149 h1 h2
  · exact exists_150 h1 h2
  · exact exists_151 h1 h2
  · exact exists_152 h1 h2
  · exact exists_153 h1 h2
  · exact exists_154 h1 h2
  · exact exists_155 h1 h2
  · exact exists_156 h1 h2
  · exact exists_157 h1 h2
  · exact exists_158 h1 h2
  · exact exists_159 h1 h2
  · exact exists_160 h1 h2

private theorem exists_of_range (t : ℕ) (hlo : 2 ≤ t) (hN : t ≤ 160) (h1 : ¬ (2 * t - 1).Prime) (h2 : ¬ (4 * t - 3).Prime) :
    ∃ u p : ℕ, u < t ∧ p.Prime ∧ p + 1 + u * (u + 1) = t * (t + 1) := by
  rcases Nat.lt_or_ge t 22 with h22 | h22
  · exact exists_block_2_21 t hlo (Nat.lt_succ_iff.mp h22) h1 h2
  rcases Nat.lt_or_ge t 42 with h42 | h42
  · exact exists_block_22_41 t h22 (Nat.lt_succ_iff.mp h42) h1 h2
  rcases Nat.lt_or_ge t 62 with h62 | h62
  · exact exists_block_42_61 t h42 (Nat.lt_succ_iff.mp h62) h1 h2
  rcases Nat.lt_or_ge t 82 with h82 | h82
  · exact exists_block_62_81 t h62 (Nat.lt_succ_iff.mp h82) h1 h2
  rcases Nat.lt_or_ge t 102 with h102 | h102
  · exact exists_block_82_101 t h82 (Nat.lt_succ_iff.mp h102) h1 h2
  rcases Nat.lt_or_ge t 122 with h122 | h122
  · exact exists_block_102_121 t h102 (Nat.lt_succ_iff.mp h122) h1 h2
  rcases Nat.lt_or_ge t 142 with h142 | h142
  · exact exists_block_122_141 t h122 (Nat.lt_succ_iff.mp h142) h1 h2
  exact exists_block_142_160 t h142 hN h1 h2

def H1 : Prop :=
  ∀ t : ℕ, 3 < 2 * t + 1 → t ≤ 160 → ¬ (2 * t - 1).Prime → ¬ (4 * t - 3).Prime → ∃ u p : ℕ, u < t ∧ p.Prime ∧ p + 1 + u * (u + 1) = t * (t + 1)

def H2 : Prop :=
  ∀ t : ℕ, 160 < t → ¬ (2 * t - 1).Prime → ¬ (4 * t - 3).Prime → ∃ u p : ℕ, u < t ∧ p.Prime ∧ p + 1 + u * (u + 1) = t * (t + 1)

theorem H1_holds : H1 := by
  intro t hlo hhi h1 h2
  exact exists_of_range t (by omega) hhi h1 h2

theorem main : H1 → H2 → OMA.R_OeisA109908_conjecture_R1.H3 := by
  intro ha hb t hlo h1 h2
  rcases Nat.lt_or_ge 160 t with h | h
  · exact hb t h h1 h2
  · exact ha t hlo h h1 h2

end OMA.R_OeisA109908_conjecture_R1_H3_R1
