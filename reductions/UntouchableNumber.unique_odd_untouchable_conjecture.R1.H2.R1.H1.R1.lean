import OMAReductions.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R1
import Mathlib

/-
  Every admissible n ≡ 0 (mod 4) with 28 ≤ n ≤ 300 satisfies UntouchableNumber H1.
  The leftover is every admissible n > 300.
-/

namespace OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R1_H1_R1

private theorem exists_28 (_ : 28 % 4 = 0) (_ : ¬ (28 - 3).Prime) (h1 : ¬ (28 - 5).Prime) (_ : ¬ (28 - 7).Prime) (_ : ¬ (28 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 28 :=
  absurd (by norm_num) h1
private theorem exists_29 (h4 : 29 % 4 = 0) (_ : ¬ (29 - 3).Prime) (_ : ¬ (29 - 5).Prime) (_ : ¬ (29 - 7).Prime) (_ : ¬ (29 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 29 :=
  by omega
private theorem exists_30 (h4 : 30 % 4 = 0) (_ : ¬ (30 - 3).Prime) (_ : ¬ (30 - 5).Prime) (_ : ¬ (30 - 7).Prime) (_ : ¬ (30 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 30 :=
  by omega
private theorem exists_31 (h4 : 31 % 4 = 0) (_ : ¬ (31 - 3).Prime) (_ : ¬ (31 - 5).Prime) (_ : ¬ (31 - 7).Prime) (_ : ¬ (31 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 31 :=
  by omega
private theorem exists_32 (_ : 32 % 4 = 0) (h0 : ¬ (32 - 3).Prime) (_ : ¬ (32 - 5).Prime) (_ : ¬ (32 - 7).Prime) (_ : ¬ (32 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 32 :=
  absurd (by norm_num) h0
private theorem exists_33 (h4 : 33 % 4 = 0) (_ : ¬ (33 - 3).Prime) (_ : ¬ (33 - 5).Prime) (_ : ¬ (33 - 7).Prime) (_ : ¬ (33 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 33 :=
  by omega
private theorem exists_34 (h4 : 34 % 4 = 0) (_ : ¬ (34 - 3).Prime) (_ : ¬ (34 - 5).Prime) (_ : ¬ (34 - 7).Prime) (_ : ¬ (34 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 34 :=
  by omega
private theorem exists_35 (h4 : 35 % 4 = 0) (_ : ¬ (35 - 3).Prime) (_ : ¬ (35 - 5).Prime) (_ : ¬ (35 - 7).Prime) (_ : ¬ (35 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 35 :=
  by omega
private theorem exists_36 (_ : 36 % 4 = 0) (_ : ¬ (36 - 3).Prime) (h1 : ¬ (36 - 5).Prime) (_ : ¬ (36 - 7).Prime) (_ : ¬ (36 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 36 :=
  absurd (by norm_num) h1
private theorem exists_37 (h4 : 37 % 4 = 0) (_ : ¬ (37 - 3).Prime) (_ : ¬ (37 - 5).Prime) (_ : ¬ (37 - 7).Prime) (_ : ¬ (37 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 37 :=
  by omega
private theorem exists_38 (h4 : 38 % 4 = 0) (_ : ¬ (38 - 3).Prime) (_ : ¬ (38 - 5).Prime) (_ : ¬ (38 - 7).Prime) (_ : ¬ (38 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 38 :=
  by omega
private theorem exists_39 (h4 : 39 % 4 = 0) (_ : ¬ (39 - 3).Prime) (_ : ¬ (39 - 5).Prime) (_ : ¬ (39 - 7).Prime) (_ : ¬ (39 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 39 :=
  by omega
private theorem exists_40 (_ : 40 % 4 = 0) (h0 : ¬ (40 - 3).Prime) (_ : ¬ (40 - 5).Prime) (_ : ¬ (40 - 7).Prime) (_ : ¬ (40 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 40 :=
  absurd (by norm_num) h0
private theorem exists_41 (h4 : 41 % 4 = 0) (_ : ¬ (41 - 3).Prime) (_ : ¬ (41 - 5).Prime) (_ : ¬ (41 - 7).Prime) (_ : ¬ (41 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 41 :=
  by omega
private theorem exists_42 (h4 : 42 % 4 = 0) (_ : ¬ (42 - 3).Prime) (_ : ¬ (42 - 5).Prime) (_ : ¬ (42 - 7).Prime) (_ : ¬ (42 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 42 :=
  by omega
private theorem exists_43 (h4 : 43 % 4 = 0) (_ : ¬ (43 - 3).Prime) (_ : ¬ (43 - 5).Prime) (_ : ¬ (43 - 7).Prime) (_ : ¬ (43 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 43 :=
  by omega
private theorem exists_44 (_ : 44 % 4 = 0) (h0 : ¬ (44 - 3).Prime) (_ : ¬ (44 - 5).Prime) (_ : ¬ (44 - 7).Prime) (_ : ¬ (44 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 44 :=
  absurd (by norm_num) h0
private theorem exists_45 (h4 : 45 % 4 = 0) (_ : ¬ (45 - 3).Prime) (_ : ¬ (45 - 5).Prime) (_ : ¬ (45 - 7).Prime) (_ : ¬ (45 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 45 :=
  by omega
private theorem exists_46 (h4 : 46 % 4 = 0) (_ : ¬ (46 - 3).Prime) (_ : ¬ (46 - 5).Prime) (_ : ¬ (46 - 7).Prime) (_ : ¬ (46 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 46 :=
  by omega
private theorem exists_47 (h4 : 47 % 4 = 0) (_ : ¬ (47 - 3).Prime) (_ : ¬ (47 - 5).Prime) (_ : ¬ (47 - 7).Prime) (_ : ¬ (47 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 47 :=
  by omega
private theorem exists_48 (_ : 48 % 4 = 0) (_ : ¬ (48 - 3).Prime) (h1 : ¬ (48 - 5).Prime) (_ : ¬ (48 - 7).Prime) (_ : ¬ (48 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 48 :=
  absurd (by norm_num) h1
private theorem exists_49 (h4 : 49 % 4 = 0) (_ : ¬ (49 - 3).Prime) (_ : ¬ (49 - 5).Prime) (_ : ¬ (49 - 7).Prime) (_ : ¬ (49 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 49 :=
  by omega
private theorem exists_50 (h4 : 50 % 4 = 0) (_ : ¬ (50 - 3).Prime) (_ : ¬ (50 - 5).Prime) (_ : ¬ (50 - 7).Prime) (_ : ¬ (50 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 50 :=
  by omega
private theorem exists_51 (h4 : 51 % 4 = 0) (_ : ¬ (51 - 3).Prime) (_ : ¬ (51 - 5).Prime) (_ : ¬ (51 - 7).Prime) (_ : ¬ (51 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 51 :=
  by omega
private theorem exists_52 (_ : 52 % 4 = 0) (_ : ¬ (52 - 3).Prime) (h1 : ¬ (52 - 5).Prime) (_ : ¬ (52 - 7).Prime) (_ : ¬ (52 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 52 :=
  absurd (by norm_num) h1
private theorem exists_53 (h4 : 53 % 4 = 0) (_ : ¬ (53 - 3).Prime) (_ : ¬ (53 - 5).Prime) (_ : ¬ (53 - 7).Prime) (_ : ¬ (53 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 53 :=
  by omega
private theorem exists_54 (h4 : 54 % 4 = 0) (_ : ¬ (54 - 3).Prime) (_ : ¬ (54 - 5).Prime) (_ : ¬ (54 - 7).Prime) (_ : ¬ (54 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 54 :=
  by omega
private theorem exists_55 (h4 : 55 % 4 = 0) (_ : ¬ (55 - 3).Prime) (_ : ¬ (55 - 5).Prime) (_ : ¬ (55 - 7).Prime) (_ : ¬ (55 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 55 :=
  by omega
private theorem exists_56 (_ : 56 % 4 = 0) (h0 : ¬ (56 - 3).Prime) (_ : ¬ (56 - 5).Prime) (_ : ¬ (56 - 7).Prime) (_ : ¬ (56 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 56 :=
  absurd (by norm_num) h0
private theorem exists_57 (h4 : 57 % 4 = 0) (_ : ¬ (57 - 3).Prime) (_ : ¬ (57 - 5).Prime) (_ : ¬ (57 - 7).Prime) (_ : ¬ (57 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 57 :=
  by omega
private theorem exists_58 (h4 : 58 % 4 = 0) (_ : ¬ (58 - 3).Prime) (_ : ¬ (58 - 5).Prime) (_ : ¬ (58 - 7).Prime) (_ : ¬ (58 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 58 :=
  by omega
private theorem exists_59 (h4 : 59 % 4 = 0) (_ : ¬ (59 - 3).Prime) (_ : ¬ (59 - 5).Prime) (_ : ¬ (59 - 7).Prime) (_ : ¬ (59 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 59 :=
  by omega
private theorem exists_60 (_ : 60 % 4 = 0) (_ : ¬ (60 - 3).Prime) (_ : ¬ (60 - 5).Prime) (h2 : ¬ (60 - 7).Prime) (_ : ¬ (60 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 60 :=
  absurd (by norm_num) h2
private theorem exists_61 (h4 : 61 % 4 = 0) (_ : ¬ (61 - 3).Prime) (_ : ¬ (61 - 5).Prime) (_ : ¬ (61 - 7).Prime) (_ : ¬ (61 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 61 :=
  by omega
private theorem exists_62 (h4 : 62 % 4 = 0) (_ : ¬ (62 - 3).Prime) (_ : ¬ (62 - 5).Prime) (_ : ¬ (62 - 7).Prime) (_ : ¬ (62 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 62 :=
  by omega
private theorem exists_63 (h4 : 63 % 4 = 0) (_ : ¬ (63 - 3).Prime) (_ : ¬ (63 - 5).Prime) (_ : ¬ (63 - 7).Prime) (_ : ¬ (63 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 63 :=
  by omega
private theorem exists_64 (_ : 64 % 4 = 0) (h0 : ¬ (64 - 3).Prime) (_ : ¬ (64 - 5).Prime) (_ : ¬ (64 - 7).Prime) (_ : ¬ (64 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 64 :=
  absurd (by norm_num) h0
private theorem exists_65 (h4 : 65 % 4 = 0) (_ : ¬ (65 - 3).Prime) (_ : ¬ (65 - 5).Prime) (_ : ¬ (65 - 7).Prime) (_ : ¬ (65 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 65 :=
  by omega
private theorem exists_66 (h4 : 66 % 4 = 0) (_ : ¬ (66 - 3).Prime) (_ : ¬ (66 - 5).Prime) (_ : ¬ (66 - 7).Prime) (_ : ¬ (66 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 66 :=
  by omega
private theorem exists_67 (h4 : 67 % 4 = 0) (_ : ¬ (67 - 3).Prime) (_ : ¬ (67 - 5).Prime) (_ : ¬ (67 - 7).Prime) (_ : ¬ (67 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 67 :=
  by omega
private theorem exists_68 (_ : 68 % 4 = 0) (_ : ¬ (68 - 3).Prime) (_ : ¬ (68 - 5).Prime) (h2 : ¬ (68 - 7).Prime) (_ : ¬ (68 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 68 :=
  absurd (by norm_num) h2
private theorem exists_69 (h4 : 69 % 4 = 0) (_ : ¬ (69 - 3).Prime) (_ : ¬ (69 - 5).Prime) (_ : ¬ (69 - 7).Prime) (_ : ¬ (69 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 69 :=
  by omega
private theorem exists_70 (h4 : 70 % 4 = 0) (_ : ¬ (70 - 3).Prime) (_ : ¬ (70 - 5).Prime) (_ : ¬ (70 - 7).Prime) (_ : ¬ (70 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 70 :=
  by omega
private theorem exists_71 (h4 : 71 % 4 = 0) (_ : ¬ (71 - 3).Prime) (_ : ¬ (71 - 5).Prime) (_ : ¬ (71 - 7).Prime) (_ : ¬ (71 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 71 :=
  by omega
private theorem exists_72 (_ : 72 % 4 = 0) (_ : ¬ (72 - 3).Prime) (h1 : ¬ (72 - 5).Prime) (_ : ¬ (72 - 7).Prime) (_ : ¬ (72 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 72 :=
  absurd (by norm_num) h1
private theorem exists_73 (h4 : 73 % 4 = 0) (_ : ¬ (73 - 3).Prime) (_ : ¬ (73 - 5).Prime) (_ : ¬ (73 - 7).Prime) (_ : ¬ (73 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 73 :=
  by omega
private theorem exists_74 (h4 : 74 % 4 = 0) (_ : ¬ (74 - 3).Prime) (_ : ¬ (74 - 5).Prime) (_ : ¬ (74 - 7).Prime) (_ : ¬ (74 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 74 :=
  by omega
private theorem exists_75 (h4 : 75 % 4 = 0) (_ : ¬ (75 - 3).Prime) (_ : ¬ (75 - 5).Prime) (_ : ¬ (75 - 7).Prime) (_ : ¬ (75 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 75 :=
  by omega
private theorem exists_76 (_ : 76 % 4 = 0) (h0 : ¬ (76 - 3).Prime) (_ : ¬ (76 - 5).Prime) (_ : ¬ (76 - 7).Prime) (_ : ¬ (76 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 76 :=
  absurd (by norm_num) h0
private theorem exists_77 (h4 : 77 % 4 = 0) (_ : ¬ (77 - 3).Prime) (_ : ¬ (77 - 5).Prime) (_ : ¬ (77 - 7).Prime) (_ : ¬ (77 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 77 :=
  by omega
private theorem exists_78 (h4 : 78 % 4 = 0) (_ : ¬ (78 - 3).Prime) (_ : ¬ (78 - 5).Prime) (_ : ¬ (78 - 7).Prime) (_ : ¬ (78 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 78 :=
  by omega
private theorem exists_79 (h4 : 79 % 4 = 0) (_ : ¬ (79 - 3).Prime) (_ : ¬ (79 - 5).Prime) (_ : ¬ (79 - 7).Prime) (_ : ¬ (79 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 79 :=
  by omega
private theorem exists_80 (_ : 80 % 4 = 0) (_ : ¬ (80 - 3).Prime) (_ : ¬ (80 - 5).Prime) (h2 : ¬ (80 - 7).Prime) (_ : ¬ (80 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 80 :=
  absurd (by norm_num) h2
private theorem exists_81 (h4 : 81 % 4 = 0) (_ : ¬ (81 - 3).Prime) (_ : ¬ (81 - 5).Prime) (_ : ¬ (81 - 7).Prime) (_ : ¬ (81 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 81 :=
  by omega
private theorem exists_82 (h4 : 82 % 4 = 0) (_ : ¬ (82 - 3).Prime) (_ : ¬ (82 - 5).Prime) (_ : ¬ (82 - 7).Prime) (_ : ¬ (82 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 82 :=
  by omega
private theorem exists_83 (h4 : 83 % 4 = 0) (_ : ¬ (83 - 3).Prime) (_ : ¬ (83 - 5).Prime) (_ : ¬ (83 - 7).Prime) (_ : ¬ (83 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 83 :=
  by omega
private theorem exists_84 (_ : 84 % 4 = 0) (_ : ¬ (84 - 3).Prime) (h1 : ¬ (84 - 5).Prime) (_ : ¬ (84 - 7).Prime) (_ : ¬ (84 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 84 :=
  absurd (by norm_num) h1
private theorem exists_85 (h4 : 85 % 4 = 0) (_ : ¬ (85 - 3).Prime) (_ : ¬ (85 - 5).Prime) (_ : ¬ (85 - 7).Prime) (_ : ¬ (85 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 85 :=
  by omega
private theorem exists_86 (h4 : 86 % 4 = 0) (_ : ¬ (86 - 3).Prime) (_ : ¬ (86 - 5).Prime) (_ : ¬ (86 - 7).Prime) (_ : ¬ (86 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 86 :=
  by omega
private theorem exists_87 (h4 : 87 % 4 = 0) (_ : ¬ (87 - 3).Prime) (_ : ¬ (87 - 5).Prime) (_ : ¬ (87 - 7).Prime) (_ : ¬ (87 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 87 :=
  by omega
private theorem exists_88 (_ : 88 % 4 = 0) (_ : ¬ (88 - 3).Prime) (h1 : ¬ (88 - 5).Prime) (_ : ¬ (88 - 7).Prime) (_ : ¬ (88 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 88 :=
  absurd (by norm_num) h1
private theorem exists_89 (h4 : 89 % 4 = 0) (_ : ¬ (89 - 3).Prime) (_ : ¬ (89 - 5).Prime) (_ : ¬ (89 - 7).Prime) (_ : ¬ (89 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 89 :=
  by omega
private theorem exists_90 (h4 : 90 % 4 = 0) (_ : ¬ (90 - 3).Prime) (_ : ¬ (90 - 5).Prime) (_ : ¬ (90 - 7).Prime) (_ : ¬ (90 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 90 :=
  by omega
private theorem exists_91 (h4 : 91 % 4 = 0) (_ : ¬ (91 - 3).Prime) (_ : ¬ (91 - 5).Prime) (_ : ¬ (91 - 7).Prime) (_ : ¬ (91 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 91 :=
  by omega
private theorem exists_92 (_ : 92 % 4 = 0) (h0 : ¬ (92 - 3).Prime) (_ : ¬ (92 - 5).Prime) (_ : ¬ (92 - 7).Prime) (_ : ¬ (92 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 92 :=
  absurd (by norm_num) h0
private theorem exists_93 (h4 : 93 % 4 = 0) (_ : ¬ (93 - 3).Prime) (_ : ¬ (93 - 5).Prime) (_ : ¬ (93 - 7).Prime) (_ : ¬ (93 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 93 :=
  by omega
private theorem exists_94 (h4 : 94 % 4 = 0) (_ : ¬ (94 - 3).Prime) (_ : ¬ (94 - 5).Prime) (_ : ¬ (94 - 7).Prime) (_ : ¬ (94 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 94 :=
  by omega
private theorem exists_95 (h4 : 95 % 4 = 0) (_ : ¬ (95 - 3).Prime) (_ : ¬ (95 - 5).Prime) (_ : ¬ (95 - 7).Prime) (_ : ¬ (95 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 95 :=
  by omega
private theorem exists_96 (_ : 96 % 4 = 0) (_ : ¬ (96 - 3).Prime) (_ : ¬ (96 - 5).Prime) (h2 : ¬ (96 - 7).Prime) (_ : ¬ (96 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 96 :=
  absurd (by norm_num) h2
private theorem exists_97 (h4 : 97 % 4 = 0) (_ : ¬ (97 - 3).Prime) (_ : ¬ (97 - 5).Prime) (_ : ¬ (97 - 7).Prime) (_ : ¬ (97 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 97 :=
  by omega
private theorem exists_98 (h4 : 98 % 4 = 0) (_ : ¬ (98 - 3).Prime) (_ : ¬ (98 - 5).Prime) (_ : ¬ (98 - 7).Prime) (_ : ¬ (98 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 98 :=
  by omega
private theorem exists_99 (h4 : 99 % 4 = 0) (_ : ¬ (99 - 3).Prime) (_ : ¬ (99 - 5).Prime) (_ : ¬ (99 - 7).Prime) (_ : ¬ (99 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 99 :=
  by omega
private theorem exists_100 (_ : 100 % 4 = 0) (h0 : ¬ (100 - 3).Prime) (_ : ¬ (100 - 5).Prime) (_ : ¬ (100 - 7).Prime) (_ : ¬ (100 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 100 :=
  absurd (by norm_num) h0
private theorem exists_101 (h4 : 101 % 4 = 0) (_ : ¬ (101 - 3).Prime) (_ : ¬ (101 - 5).Prime) (_ : ¬ (101 - 7).Prime) (_ : ¬ (101 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 101 :=
  by omega
private theorem exists_102 (h4 : 102 % 4 = 0) (_ : ¬ (102 - 3).Prime) (_ : ¬ (102 - 5).Prime) (_ : ¬ (102 - 7).Prime) (_ : ¬ (102 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 102 :=
  by omega
private theorem exists_103 (h4 : 103 % 4 = 0) (_ : ¬ (103 - 3).Prime) (_ : ¬ (103 - 5).Prime) (_ : ¬ (103 - 7).Prime) (_ : ¬ (103 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 103 :=
  by omega
private theorem exists_104 (_ : 104 % 4 = 0) (h0 : ¬ (104 - 3).Prime) (_ : ¬ (104 - 5).Prime) (_ : ¬ (104 - 7).Prime) (_ : ¬ (104 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 104 :=
  absurd (by norm_num) h0
private theorem exists_105 (h4 : 105 % 4 = 0) (_ : ¬ (105 - 3).Prime) (_ : ¬ (105 - 5).Prime) (_ : ¬ (105 - 7).Prime) (_ : ¬ (105 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 105 :=
  by omega
private theorem exists_106 (h4 : 106 % 4 = 0) (_ : ¬ (106 - 3).Prime) (_ : ¬ (106 - 5).Prime) (_ : ¬ (106 - 7).Prime) (_ : ¬ (106 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 106 :=
  by omega
private theorem exists_107 (h4 : 107 % 4 = 0) (_ : ¬ (107 - 3).Prime) (_ : ¬ (107 - 5).Prime) (_ : ¬ (107 - 7).Prime) (_ : ¬ (107 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 107 :=
  by omega
private theorem exists_108 (_ : 108 % 4 = 0) (_ : ¬ (108 - 3).Prime) (h1 : ¬ (108 - 5).Prime) (_ : ¬ (108 - 7).Prime) (_ : ¬ (108 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 108 :=
  absurd (by norm_num) h1
private theorem exists_109 (h4 : 109 % 4 = 0) (_ : ¬ (109 - 3).Prime) (_ : ¬ (109 - 5).Prime) (_ : ¬ (109 - 7).Prime) (_ : ¬ (109 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 109 :=
  by omega
private theorem exists_110 (h4 : 110 % 4 = 0) (_ : ¬ (110 - 3).Prime) (_ : ¬ (110 - 5).Prime) (_ : ¬ (110 - 7).Prime) (_ : ¬ (110 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 110 :=
  by omega
private theorem exists_111 (h4 : 111 % 4 = 0) (_ : ¬ (111 - 3).Prime) (_ : ¬ (111 - 5).Prime) (_ : ¬ (111 - 7).Prime) (_ : ¬ (111 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 111 :=
  by omega
private theorem exists_112 (_ : 112 % 4 = 0) (h0 : ¬ (112 - 3).Prime) (_ : ¬ (112 - 5).Prime) (_ : ¬ (112 - 7).Prime) (_ : ¬ (112 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 112 :=
  absurd (by norm_num) h0
private theorem exists_113 (h4 : 113 % 4 = 0) (_ : ¬ (113 - 3).Prime) (_ : ¬ (113 - 5).Prime) (_ : ¬ (113 - 7).Prime) (_ : ¬ (113 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 113 :=
  by omega
private theorem exists_114 (h4 : 114 % 4 = 0) (_ : ¬ (114 - 3).Prime) (_ : ¬ (114 - 5).Prime) (_ : ¬ (114 - 7).Prime) (_ : ¬ (114 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 114 :=
  by omega
private theorem exists_115 (h4 : 115 % 4 = 0) (_ : ¬ (115 - 3).Prime) (_ : ¬ (115 - 5).Prime) (_ : ¬ (115 - 7).Prime) (_ : ¬ (115 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 115 :=
  by omega
private theorem exists_116 (_ : 116 % 4 = 0) (h0 : ¬ (116 - 3).Prime) (_ : ¬ (116 - 5).Prime) (_ : ¬ (116 - 7).Prime) (_ : ¬ (116 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 116 :=
  absurd (by norm_num) h0
private theorem exists_117 (h4 : 117 % 4 = 0) (_ : ¬ (117 - 3).Prime) (_ : ¬ (117 - 5).Prime) (_ : ¬ (117 - 7).Prime) (_ : ¬ (117 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 117 :=
  by omega
private theorem exists_118 (h4 : 118 % 4 = 0) (_ : ¬ (118 - 3).Prime) (_ : ¬ (118 - 5).Prime) (_ : ¬ (118 - 7).Prime) (_ : ¬ (118 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 118 :=
  by omega
private theorem exists_119 (h4 : 119 % 4 = 0) (_ : ¬ (119 - 3).Prime) (_ : ¬ (119 - 5).Prime) (_ : ¬ (119 - 7).Prime) (_ : ¬ (119 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 119 :=
  by omega
private theorem exists_120 (_ : 120 % 4 = 0) (_ : ¬ (120 - 3).Prime) (_ : ¬ (120 - 5).Prime) (h2 : ¬ (120 - 7).Prime) (_ : ¬ (120 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 120 :=
  absurd (by norm_num) h2
private theorem exists_121 (h4 : 121 % 4 = 0) (_ : ¬ (121 - 3).Prime) (_ : ¬ (121 - 5).Prime) (_ : ¬ (121 - 7).Prime) (_ : ¬ (121 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 121 :=
  by omega
private theorem exists_122 (h4 : 122 % 4 = 0) (_ : ¬ (122 - 3).Prime) (_ : ¬ (122 - 5).Prime) (_ : ¬ (122 - 7).Prime) (_ : ¬ (122 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 122 :=
  by omega
private theorem exists_123 (h4 : 123 % 4 = 0) (_ : ¬ (123 - 3).Prime) (_ : ¬ (123 - 5).Prime) (_ : ¬ (123 - 7).Prime) (_ : ¬ (123 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 123 :=
  by omega
private theorem exists_124 (_ : 124 % 4 = 0) (_ : ¬ (124 - 3).Prime) (_ : ¬ (124 - 5).Prime) (_ : ¬ (124 - 7).Prime) (h3 : ¬ (124 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 124 :=
  absurd (by norm_num) h3
private theorem exists_125 (h4 : 125 % 4 = 0) (_ : ¬ (125 - 3).Prime) (_ : ¬ (125 - 5).Prime) (_ : ¬ (125 - 7).Prime) (_ : ¬ (125 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 125 :=
  by omega
private theorem exists_126 (h4 : 126 % 4 = 0) (_ : ¬ (126 - 3).Prime) (_ : ¬ (126 - 5).Prime) (_ : ¬ (126 - 7).Prime) (_ : ¬ (126 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 126 :=
  by omega
private theorem exists_127 (h4 : 127 % 4 = 0) (_ : ¬ (127 - 3).Prime) (_ : ¬ (127 - 5).Prime) (_ : ¬ (127 - 7).Prime) (_ : ¬ (127 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 127 :=
  by omega
private theorem exists_128 (_ : 128 % 4 = 0) (_ : ¬ (128 - 3).Prime) (_ : ¬ (128 - 5).Prime) (_ : ¬ (128 - 7).Prime) (_ : ¬ (128 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 128 :=
  ⟨19, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 (h4 : 129 % 4 = 0) (_ : ¬ (129 - 3).Prime) (_ : ¬ (129 - 5).Prime) (_ : ¬ (129 - 7).Prime) (_ : ¬ (129 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 129 :=
  by omega
private theorem exists_130 (h4 : 130 % 4 = 0) (_ : ¬ (130 - 3).Prime) (_ : ¬ (130 - 5).Prime) (_ : ¬ (130 - 7).Prime) (_ : ¬ (130 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 130 :=
  by omega
private theorem exists_131 (h4 : 131 % 4 = 0) (_ : ¬ (131 - 3).Prime) (_ : ¬ (131 - 5).Prime) (_ : ¬ (131 - 7).Prime) (_ : ¬ (131 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 131 :=
  by omega
private theorem exists_132 (_ : 132 % 4 = 0) (_ : ¬ (132 - 3).Prime) (h1 : ¬ (132 - 5).Prime) (_ : ¬ (132 - 7).Prime) (_ : ¬ (132 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 132 :=
  absurd (by norm_num) h1
private theorem exists_133 (h4 : 133 % 4 = 0) (_ : ¬ (133 - 3).Prime) (_ : ¬ (133 - 5).Prime) (_ : ¬ (133 - 7).Prime) (_ : ¬ (133 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 133 :=
  by omega
private theorem exists_134 (h4 : 134 % 4 = 0) (_ : ¬ (134 - 3).Prime) (_ : ¬ (134 - 5).Prime) (_ : ¬ (134 - 7).Prime) (_ : ¬ (134 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 134 :=
  by omega
private theorem exists_135 (h4 : 135 % 4 = 0) (_ : ¬ (135 - 3).Prime) (_ : ¬ (135 - 5).Prime) (_ : ¬ (135 - 7).Prime) (_ : ¬ (135 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 135 :=
  by omega
private theorem exists_136 (_ : 136 % 4 = 0) (_ : ¬ (136 - 3).Prime) (h1 : ¬ (136 - 5).Prime) (_ : ¬ (136 - 7).Prime) (_ : ¬ (136 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 136 :=
  absurd (by norm_num) h1
private theorem exists_137 (h4 : 137 % 4 = 0) (_ : ¬ (137 - 3).Prime) (_ : ¬ (137 - 5).Prime) (_ : ¬ (137 - 7).Prime) (_ : ¬ (137 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 137 :=
  by omega
private theorem exists_138 (h4 : 138 % 4 = 0) (_ : ¬ (138 - 3).Prime) (_ : ¬ (138 - 5).Prime) (_ : ¬ (138 - 7).Prime) (_ : ¬ (138 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 138 :=
  by omega
private theorem exists_139 (h4 : 139 % 4 = 0) (_ : ¬ (139 - 3).Prime) (_ : ¬ (139 - 5).Prime) (_ : ¬ (139 - 7).Prime) (_ : ¬ (139 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 139 :=
  by omega
private theorem exists_140 (_ : 140 % 4 = 0) (h0 : ¬ (140 - 3).Prime) (_ : ¬ (140 - 5).Prime) (_ : ¬ (140 - 7).Prime) (_ : ¬ (140 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 140 :=
  absurd (by norm_num) h0
private theorem exists_141 (h4 : 141 % 4 = 0) (_ : ¬ (141 - 3).Prime) (_ : ¬ (141 - 5).Prime) (_ : ¬ (141 - 7).Prime) (_ : ¬ (141 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 141 :=
  by omega
private theorem exists_142 (h4 : 142 % 4 = 0) (_ : ¬ (142 - 3).Prime) (_ : ¬ (142 - 5).Prime) (_ : ¬ (142 - 7).Prime) (_ : ¬ (142 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 142 :=
  by omega
private theorem exists_143 (h4 : 143 % 4 = 0) (_ : ¬ (143 - 3).Prime) (_ : ¬ (143 - 5).Prime) (_ : ¬ (143 - 7).Prime) (_ : ¬ (143 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 143 :=
  by omega
private theorem exists_144 (_ : 144 % 4 = 0) (_ : ¬ (144 - 3).Prime) (h1 : ¬ (144 - 5).Prime) (_ : ¬ (144 - 7).Prime) (_ : ¬ (144 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 144 :=
  absurd (by norm_num) h1
private theorem exists_145 (h4 : 145 % 4 = 0) (_ : ¬ (145 - 3).Prime) (_ : ¬ (145 - 5).Prime) (_ : ¬ (145 - 7).Prime) (_ : ¬ (145 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 145 :=
  by omega
private theorem exists_146 (h4 : 146 % 4 = 0) (_ : ¬ (146 - 3).Prime) (_ : ¬ (146 - 5).Prime) (_ : ¬ (146 - 7).Prime) (_ : ¬ (146 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 146 :=
  by omega
private theorem exists_147 (h4 : 147 % 4 = 0) (_ : ¬ (147 - 3).Prime) (_ : ¬ (147 - 5).Prime) (_ : ¬ (147 - 7).Prime) (_ : ¬ (147 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 147 :=
  by omega
private theorem exists_148 (_ : 148 % 4 = 0) (_ : ¬ (148 - 3).Prime) (_ : ¬ (148 - 5).Prime) (_ : ¬ (148 - 7).Prime) (h3 : ¬ (148 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 148 :=
  absurd (by norm_num) h3
private theorem exists_149 (h4 : 149 % 4 = 0) (_ : ¬ (149 - 3).Prime) (_ : ¬ (149 - 5).Prime) (_ : ¬ (149 - 7).Prime) (_ : ¬ (149 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 149 :=
  by omega
private theorem exists_150 (h4 : 150 % 4 = 0) (_ : ¬ (150 - 3).Prime) (_ : ¬ (150 - 5).Prime) (_ : ¬ (150 - 7).Prime) (_ : ¬ (150 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 150 :=
  by omega
private theorem exists_151 (h4 : 151 % 4 = 0) (_ : ¬ (151 - 3).Prime) (_ : ¬ (151 - 5).Prime) (_ : ¬ (151 - 7).Prime) (_ : ¬ (151 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 151 :=
  by omega
private theorem exists_152 (_ : 152 % 4 = 0) (h0 : ¬ (152 - 3).Prime) (_ : ¬ (152 - 5).Prime) (_ : ¬ (152 - 7).Prime) (_ : ¬ (152 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 152 :=
  absurd (by norm_num) h0
private theorem exists_153 (h4 : 153 % 4 = 0) (_ : ¬ (153 - 3).Prime) (_ : ¬ (153 - 5).Prime) (_ : ¬ (153 - 7).Prime) (_ : ¬ (153 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 153 :=
  by omega
private theorem exists_154 (h4 : 154 % 4 = 0) (_ : ¬ (154 - 3).Prime) (_ : ¬ (154 - 5).Prime) (_ : ¬ (154 - 7).Prime) (_ : ¬ (154 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 154 :=
  by omega
private theorem exists_155 (h4 : 155 % 4 = 0) (_ : ¬ (155 - 3).Prime) (_ : ¬ (155 - 5).Prime) (_ : ¬ (155 - 7).Prime) (_ : ¬ (155 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 155 :=
  by omega
private theorem exists_156 (_ : 156 % 4 = 0) (_ : ¬ (156 - 3).Prime) (h1 : ¬ (156 - 5).Prime) (_ : ¬ (156 - 7).Prime) (_ : ¬ (156 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 156 :=
  absurd (by norm_num) h1
private theorem exists_157 (h4 : 157 % 4 = 0) (_ : ¬ (157 - 3).Prime) (_ : ¬ (157 - 5).Prime) (_ : ¬ (157 - 7).Prime) (_ : ¬ (157 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 157 :=
  by omega
private theorem exists_158 (h4 : 158 % 4 = 0) (_ : ¬ (158 - 3).Prime) (_ : ¬ (158 - 5).Prime) (_ : ¬ (158 - 7).Prime) (_ : ¬ (158 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 158 :=
  by omega
private theorem exists_159 (h4 : 159 % 4 = 0) (_ : ¬ (159 - 3).Prime) (_ : ¬ (159 - 5).Prime) (_ : ¬ (159 - 7).Prime) (_ : ¬ (159 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 159 :=
  by omega
private theorem exists_160 (_ : 160 % 4 = 0) (h0 : ¬ (160 - 3).Prime) (_ : ¬ (160 - 5).Prime) (_ : ¬ (160 - 7).Prime) (_ : ¬ (160 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 160 :=
  absurd (by norm_num) h0
private theorem exists_161 (h4 : 161 % 4 = 0) (_ : ¬ (161 - 3).Prime) (_ : ¬ (161 - 5).Prime) (_ : ¬ (161 - 7).Prime) (_ : ¬ (161 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 161 :=
  by omega
private theorem exists_162 (h4 : 162 % 4 = 0) (_ : ¬ (162 - 3).Prime) (_ : ¬ (162 - 5).Prime) (_ : ¬ (162 - 7).Prime) (_ : ¬ (162 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 162 :=
  by omega
private theorem exists_163 (h4 : 163 % 4 = 0) (_ : ¬ (163 - 3).Prime) (_ : ¬ (163 - 5).Prime) (_ : ¬ (163 - 7).Prime) (_ : ¬ (163 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 163 :=
  by omega
private theorem exists_164 (_ : 164 % 4 = 0) (_ : ¬ (164 - 3).Prime) (_ : ¬ (164 - 5).Prime) (h2 : ¬ (164 - 7).Prime) (_ : ¬ (164 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 164 :=
  absurd (by norm_num) h2
private theorem exists_165 (h4 : 165 % 4 = 0) (_ : ¬ (165 - 3).Prime) (_ : ¬ (165 - 5).Prime) (_ : ¬ (165 - 7).Prime) (_ : ¬ (165 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 165 :=
  by omega
private theorem exists_166 (h4 : 166 % 4 = 0) (_ : ¬ (166 - 3).Prime) (_ : ¬ (166 - 5).Prime) (_ : ¬ (166 - 7).Prime) (_ : ¬ (166 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 166 :=
  by omega
private theorem exists_167 (h4 : 167 % 4 = 0) (_ : ¬ (167 - 3).Prime) (_ : ¬ (167 - 5).Prime) (_ : ¬ (167 - 7).Prime) (_ : ¬ (167 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 167 :=
  by omega
private theorem exists_168 (_ : 168 % 4 = 0) (_ : ¬ (168 - 3).Prime) (h1 : ¬ (168 - 5).Prime) (_ : ¬ (168 - 7).Prime) (_ : ¬ (168 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 168 :=
  absurd (by norm_num) h1
private theorem exists_169 (h4 : 169 % 4 = 0) (_ : ¬ (169 - 3).Prime) (_ : ¬ (169 - 5).Prime) (_ : ¬ (169 - 7).Prime) (_ : ¬ (169 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 169 :=
  by omega
private theorem exists_170 (h4 : 170 % 4 = 0) (_ : ¬ (170 - 3).Prime) (_ : ¬ (170 - 5).Prime) (_ : ¬ (170 - 7).Prime) (_ : ¬ (170 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 170 :=
  by omega
private theorem exists_171 (h4 : 171 % 4 = 0) (_ : ¬ (171 - 3).Prime) (_ : ¬ (171 - 5).Prime) (_ : ¬ (171 - 7).Prime) (_ : ¬ (171 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 171 :=
  by omega
private theorem exists_172 (_ : 172 % 4 = 0) (_ : ¬ (172 - 3).Prime) (h1 : ¬ (172 - 5).Prime) (_ : ¬ (172 - 7).Prime) (_ : ¬ (172 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 172 :=
  absurd (by norm_num) h1
private theorem exists_173 (h4 : 173 % 4 = 0) (_ : ¬ (173 - 3).Prime) (_ : ¬ (173 - 5).Prime) (_ : ¬ (173 - 7).Prime) (_ : ¬ (173 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 173 :=
  by omega
private theorem exists_174 (h4 : 174 % 4 = 0) (_ : ¬ (174 - 3).Prime) (_ : ¬ (174 - 5).Prime) (_ : ¬ (174 - 7).Prime) (_ : ¬ (174 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 174 :=
  by omega
private theorem exists_175 (h4 : 175 % 4 = 0) (_ : ¬ (175 - 3).Prime) (_ : ¬ (175 - 5).Prime) (_ : ¬ (175 - 7).Prime) (_ : ¬ (175 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 175 :=
  by omega
private theorem exists_176 (_ : 176 % 4 = 0) (h0 : ¬ (176 - 3).Prime) (_ : ¬ (176 - 5).Prime) (_ : ¬ (176 - 7).Prime) (_ : ¬ (176 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 176 :=
  absurd (by norm_num) h0
private theorem exists_177 (h4 : 177 % 4 = 0) (_ : ¬ (177 - 3).Prime) (_ : ¬ (177 - 5).Prime) (_ : ¬ (177 - 7).Prime) (_ : ¬ (177 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 177 :=
  by omega
private theorem exists_178 (h4 : 178 % 4 = 0) (_ : ¬ (178 - 3).Prime) (_ : ¬ (178 - 5).Prime) (_ : ¬ (178 - 7).Prime) (_ : ¬ (178 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 178 :=
  by omega
private theorem exists_179 (h4 : 179 % 4 = 0) (_ : ¬ (179 - 3).Prime) (_ : ¬ (179 - 5).Prime) (_ : ¬ (179 - 7).Prime) (_ : ¬ (179 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 179 :=
  by omega
private theorem exists_180 (_ : 180 % 4 = 0) (_ : ¬ (180 - 3).Prime) (_ : ¬ (180 - 5).Prime) (h2 : ¬ (180 - 7).Prime) (_ : ¬ (180 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 180 :=
  absurd (by norm_num) h2
private theorem exists_181 (h4 : 181 % 4 = 0) (_ : ¬ (181 - 3).Prime) (_ : ¬ (181 - 5).Prime) (_ : ¬ (181 - 7).Prime) (_ : ¬ (181 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 181 :=
  by omega
private theorem exists_182 (h4 : 182 % 4 = 0) (_ : ¬ (182 - 3).Prime) (_ : ¬ (182 - 5).Prime) (_ : ¬ (182 - 7).Prime) (_ : ¬ (182 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 182 :=
  by omega
private theorem exists_183 (h4 : 183 % 4 = 0) (_ : ¬ (183 - 3).Prime) (_ : ¬ (183 - 5).Prime) (_ : ¬ (183 - 7).Prime) (_ : ¬ (183 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 183 :=
  by omega
private theorem exists_184 (_ : 184 % 4 = 0) (h0 : ¬ (184 - 3).Prime) (_ : ¬ (184 - 5).Prime) (_ : ¬ (184 - 7).Prime) (_ : ¬ (184 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 184 :=
  absurd (by norm_num) h0
private theorem exists_185 (h4 : 185 % 4 = 0) (_ : ¬ (185 - 3).Prime) (_ : ¬ (185 - 5).Prime) (_ : ¬ (185 - 7).Prime) (_ : ¬ (185 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 185 :=
  by omega
private theorem exists_186 (h4 : 186 % 4 = 0) (_ : ¬ (186 - 3).Prime) (_ : ¬ (186 - 5).Prime) (_ : ¬ (186 - 7).Prime) (_ : ¬ (186 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 186 :=
  by omega
private theorem exists_187 (h4 : 187 % 4 = 0) (_ : ¬ (187 - 3).Prime) (_ : ¬ (187 - 5).Prime) (_ : ¬ (187 - 7).Prime) (_ : ¬ (187 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 187 :=
  by omega
private theorem exists_188 (_ : 188 % 4 = 0) (_ : ¬ (188 - 3).Prime) (_ : ¬ (188 - 5).Prime) (h2 : ¬ (188 - 7).Prime) (_ : ¬ (188 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 188 :=
  absurd (by norm_num) h2
private theorem exists_189 (h4 : 189 % 4 = 0) (_ : ¬ (189 - 3).Prime) (_ : ¬ (189 - 5).Prime) (_ : ¬ (189 - 7).Prime) (_ : ¬ (189 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 189 :=
  by omega
private theorem exists_190 (h4 : 190 % 4 = 0) (_ : ¬ (190 - 3).Prime) (_ : ¬ (190 - 5).Prime) (_ : ¬ (190 - 7).Prime) (_ : ¬ (190 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 190 :=
  by omega
private theorem exists_191 (h4 : 191 % 4 = 0) (_ : ¬ (191 - 3).Prime) (_ : ¬ (191 - 5).Prime) (_ : ¬ (191 - 7).Prime) (_ : ¬ (191 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 191 :=
  by omega
private theorem exists_192 (_ : 192 % 4 = 0) (_ : ¬ (192 - 3).Prime) (_ : ¬ (192 - 5).Prime) (_ : ¬ (192 - 7).Prime) (h3 : ¬ (192 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 192 :=
  absurd (by norm_num) h3
private theorem exists_193 (h4 : 193 % 4 = 0) (_ : ¬ (193 - 3).Prime) (_ : ¬ (193 - 5).Prime) (_ : ¬ (193 - 7).Prime) (_ : ¬ (193 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 193 :=
  by omega
private theorem exists_194 (h4 : 194 % 4 = 0) (_ : ¬ (194 - 3).Prime) (_ : ¬ (194 - 5).Prime) (_ : ¬ (194 - 7).Prime) (_ : ¬ (194 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 194 :=
  by omega
private theorem exists_195 (h4 : 195 % 4 = 0) (_ : ¬ (195 - 3).Prime) (_ : ¬ (195 - 5).Prime) (_ : ¬ (195 - 7).Prime) (_ : ¬ (195 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 195 :=
  by omega
private theorem exists_196 (_ : 196 % 4 = 0) (h0 : ¬ (196 - 3).Prime) (_ : ¬ (196 - 5).Prime) (_ : ¬ (196 - 7).Prime) (_ : ¬ (196 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 196 :=
  absurd (by norm_num) h0
private theorem exists_197 (h4 : 197 % 4 = 0) (_ : ¬ (197 - 3).Prime) (_ : ¬ (197 - 5).Prime) (_ : ¬ (197 - 7).Prime) (_ : ¬ (197 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 197 :=
  by omega
private theorem exists_198 (h4 : 198 % 4 = 0) (_ : ¬ (198 - 3).Prime) (_ : ¬ (198 - 5).Prime) (_ : ¬ (198 - 7).Prime) (_ : ¬ (198 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 198 :=
  by omega
private theorem exists_199 (h4 : 199 % 4 = 0) (_ : ¬ (199 - 3).Prime) (_ : ¬ (199 - 5).Prime) (_ : ¬ (199 - 7).Prime) (_ : ¬ (199 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 199 :=
  by omega
private theorem exists_200 (_ : 200 % 4 = 0) (h0 : ¬ (200 - 3).Prime) (_ : ¬ (200 - 5).Prime) (_ : ¬ (200 - 7).Prime) (_ : ¬ (200 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 200 :=
  absurd (by norm_num) h0
private theorem exists_201 (h4 : 201 % 4 = 0) (_ : ¬ (201 - 3).Prime) (_ : ¬ (201 - 5).Prime) (_ : ¬ (201 - 7).Prime) (_ : ¬ (201 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 201 :=
  by omega
private theorem exists_202 (h4 : 202 % 4 = 0) (_ : ¬ (202 - 3).Prime) (_ : ¬ (202 - 5).Prime) (_ : ¬ (202 - 7).Prime) (_ : ¬ (202 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 202 :=
  by omega
private theorem exists_203 (h4 : 203 % 4 = 0) (_ : ¬ (203 - 3).Prime) (_ : ¬ (203 - 5).Prime) (_ : ¬ (203 - 7).Prime) (_ : ¬ (203 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 203 :=
  by omega
private theorem exists_204 (_ : 204 % 4 = 0) (_ : ¬ (204 - 3).Prime) (h1 : ¬ (204 - 5).Prime) (_ : ¬ (204 - 7).Prime) (_ : ¬ (204 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 204 :=
  absurd (by norm_num) h1
private theorem exists_205 (h4 : 205 % 4 = 0) (_ : ¬ (205 - 3).Prime) (_ : ¬ (205 - 5).Prime) (_ : ¬ (205 - 7).Prime) (_ : ¬ (205 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 205 :=
  by omega
private theorem exists_206 (h4 : 206 % 4 = 0) (_ : ¬ (206 - 3).Prime) (_ : ¬ (206 - 5).Prime) (_ : ¬ (206 - 7).Prime) (_ : ¬ (206 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 206 :=
  by omega
private theorem exists_207 (h4 : 207 % 4 = 0) (_ : ¬ (207 - 3).Prime) (_ : ¬ (207 - 5).Prime) (_ : ¬ (207 - 7).Prime) (_ : ¬ (207 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 207 :=
  by omega
private theorem exists_208 (_ : 208 % 4 = 0) (_ : ¬ (208 - 3).Prime) (_ : ¬ (208 - 5).Prime) (_ : ¬ (208 - 7).Prime) (h3 : ¬ (208 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 208 :=
  absurd (by norm_num) h3
private theorem exists_209 (h4 : 209 % 4 = 0) (_ : ¬ (209 - 3).Prime) (_ : ¬ (209 - 5).Prime) (_ : ¬ (209 - 7).Prime) (_ : ¬ (209 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 209 :=
  by omega
private theorem exists_210 (h4 : 210 % 4 = 0) (_ : ¬ (210 - 3).Prime) (_ : ¬ (210 - 5).Prime) (_ : ¬ (210 - 7).Prime) (_ : ¬ (210 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 210 :=
  by omega
private theorem exists_211 (h4 : 211 % 4 = 0) (_ : ¬ (211 - 3).Prime) (_ : ¬ (211 - 5).Prime) (_ : ¬ (211 - 7).Prime) (_ : ¬ (211 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 211 :=
  by omega
private theorem exists_212 (_ : 212 % 4 = 0) (_ : ¬ (212 - 3).Prime) (_ : ¬ (212 - 5).Prime) (_ : ¬ (212 - 7).Prime) (_ : ¬ (212 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 212 :=
  ⟨13, 199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_213 (h4 : 213 % 4 = 0) (_ : ¬ (213 - 3).Prime) (_ : ¬ (213 - 5).Prime) (_ : ¬ (213 - 7).Prime) (_ : ¬ (213 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 213 :=
  by omega
private theorem exists_214 (h4 : 214 % 4 = 0) (_ : ¬ (214 - 3).Prime) (_ : ¬ (214 - 5).Prime) (_ : ¬ (214 - 7).Prime) (_ : ¬ (214 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 214 :=
  by omega
private theorem exists_215 (h4 : 215 % 4 = 0) (_ : ¬ (215 - 3).Prime) (_ : ¬ (215 - 5).Prime) (_ : ¬ (215 - 7).Prime) (_ : ¬ (215 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 215 :=
  by omega
private theorem exists_216 (_ : 216 % 4 = 0) (_ : ¬ (216 - 3).Prime) (h1 : ¬ (216 - 5).Prime) (_ : ¬ (216 - 7).Prime) (_ : ¬ (216 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 216 :=
  absurd (by norm_num) h1
private theorem exists_217 (h4 : 217 % 4 = 0) (_ : ¬ (217 - 3).Prime) (_ : ¬ (217 - 5).Prime) (_ : ¬ (217 - 7).Prime) (_ : ¬ (217 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 217 :=
  by omega
private theorem exists_218 (h4 : 218 % 4 = 0) (_ : ¬ (218 - 3).Prime) (_ : ¬ (218 - 5).Prime) (_ : ¬ (218 - 7).Prime) (_ : ¬ (218 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 218 :=
  by omega
private theorem exists_219 (h4 : 219 % 4 = 0) (_ : ¬ (219 - 3).Prime) (_ : ¬ (219 - 5).Prime) (_ : ¬ (219 - 7).Prime) (_ : ¬ (219 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 219 :=
  by omega
private theorem exists_220 (_ : 220 % 4 = 0) (_ : ¬ (220 - 3).Prime) (_ : ¬ (220 - 5).Prime) (_ : ¬ (220 - 7).Prime) (_ : ¬ (220 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 220 :=
  ⟨23, 197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_221 (h4 : 221 % 4 = 0) (_ : ¬ (221 - 3).Prime) (_ : ¬ (221 - 5).Prime) (_ : ¬ (221 - 7).Prime) (_ : ¬ (221 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 221 :=
  by omega
private theorem exists_222 (h4 : 222 % 4 = 0) (_ : ¬ (222 - 3).Prime) (_ : ¬ (222 - 5).Prime) (_ : ¬ (222 - 7).Prime) (_ : ¬ (222 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 222 :=
  by omega
private theorem exists_223 (h4 : 223 % 4 = 0) (_ : ¬ (223 - 3).Prime) (_ : ¬ (223 - 5).Prime) (_ : ¬ (223 - 7).Prime) (_ : ¬ (223 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 223 :=
  by omega
private theorem exists_224 (_ : 224 % 4 = 0) (_ : ¬ (224 - 3).Prime) (_ : ¬ (224 - 5).Prime) (_ : ¬ (224 - 7).Prime) (_ : ¬ (224 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 224 :=
  ⟨13, 211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_225 (h4 : 225 % 4 = 0) (_ : ¬ (225 - 3).Prime) (_ : ¬ (225 - 5).Prime) (_ : ¬ (225 - 7).Prime) (_ : ¬ (225 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 225 :=
  by omega
private theorem exists_226 (h4 : 226 % 4 = 0) (_ : ¬ (226 - 3).Prime) (_ : ¬ (226 - 5).Prime) (_ : ¬ (226 - 7).Prime) (_ : ¬ (226 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 226 :=
  by omega
private theorem exists_227 (h4 : 227 % 4 = 0) (_ : ¬ (227 - 3).Prime) (_ : ¬ (227 - 5).Prime) (_ : ¬ (227 - 7).Prime) (_ : ¬ (227 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 227 :=
  by omega
private theorem exists_228 (_ : 228 % 4 = 0) (_ : ¬ (228 - 3).Prime) (h1 : ¬ (228 - 5).Prime) (_ : ¬ (228 - 7).Prime) (_ : ¬ (228 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 228 :=
  absurd (by norm_num) h1
private theorem exists_229 (h4 : 229 % 4 = 0) (_ : ¬ (229 - 3).Prime) (_ : ¬ (229 - 5).Prime) (_ : ¬ (229 - 7).Prime) (_ : ¬ (229 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 229 :=
  by omega
private theorem exists_230 (h4 : 230 % 4 = 0) (_ : ¬ (230 - 3).Prime) (_ : ¬ (230 - 5).Prime) (_ : ¬ (230 - 7).Prime) (_ : ¬ (230 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 230 :=
  by omega
private theorem exists_231 (h4 : 231 % 4 = 0) (_ : ¬ (231 - 3).Prime) (_ : ¬ (231 - 5).Prime) (_ : ¬ (231 - 7).Prime) (_ : ¬ (231 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 231 :=
  by omega
private theorem exists_232 (_ : 232 % 4 = 0) (h0 : ¬ (232 - 3).Prime) (_ : ¬ (232 - 5).Prime) (_ : ¬ (232 - 7).Prime) (_ : ¬ (232 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 232 :=
  absurd (by norm_num) h0
private theorem exists_233 (h4 : 233 % 4 = 0) (_ : ¬ (233 - 3).Prime) (_ : ¬ (233 - 5).Prime) (_ : ¬ (233 - 7).Prime) (_ : ¬ (233 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 233 :=
  by omega
private theorem exists_234 (h4 : 234 % 4 = 0) (_ : ¬ (234 - 3).Prime) (_ : ¬ (234 - 5).Prime) (_ : ¬ (234 - 7).Prime) (_ : ¬ (234 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 234 :=
  by omega
private theorem exists_235 (h4 : 235 % 4 = 0) (_ : ¬ (235 - 3).Prime) (_ : ¬ (235 - 5).Prime) (_ : ¬ (235 - 7).Prime) (_ : ¬ (235 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 235 :=
  by omega
private theorem exists_236 (_ : 236 % 4 = 0) (h0 : ¬ (236 - 3).Prime) (_ : ¬ (236 - 5).Prime) (_ : ¬ (236 - 7).Prime) (_ : ¬ (236 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 236 :=
  absurd (by norm_num) h0
private theorem exists_237 (h4 : 237 % 4 = 0) (_ : ¬ (237 - 3).Prime) (_ : ¬ (237 - 5).Prime) (_ : ¬ (237 - 7).Prime) (_ : ¬ (237 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 237 :=
  by omega
private theorem exists_238 (h4 : 238 % 4 = 0) (_ : ¬ (238 - 3).Prime) (_ : ¬ (238 - 5).Prime) (_ : ¬ (238 - 7).Prime) (_ : ¬ (238 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 238 :=
  by omega
private theorem exists_239 (h4 : 239 % 4 = 0) (_ : ¬ (239 - 3).Prime) (_ : ¬ (239 - 5).Prime) (_ : ¬ (239 - 7).Prime) (_ : ¬ (239 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 239 :=
  by omega
private theorem exists_240 (_ : 240 % 4 = 0) (_ : ¬ (240 - 3).Prime) (_ : ¬ (240 - 5).Prime) (h2 : ¬ (240 - 7).Prime) (_ : ¬ (240 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 240 :=
  absurd (by norm_num) h2
private theorem exists_241 (h4 : 241 % 4 = 0) (_ : ¬ (241 - 3).Prime) (_ : ¬ (241 - 5).Prime) (_ : ¬ (241 - 7).Prime) (_ : ¬ (241 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 241 :=
  by omega
private theorem exists_242 (h4 : 242 % 4 = 0) (_ : ¬ (242 - 3).Prime) (_ : ¬ (242 - 5).Prime) (_ : ¬ (242 - 7).Prime) (_ : ¬ (242 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 242 :=
  by omega
private theorem exists_243 (h4 : 243 % 4 = 0) (_ : ¬ (243 - 3).Prime) (_ : ¬ (243 - 5).Prime) (_ : ¬ (243 - 7).Prime) (_ : ¬ (243 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 243 :=
  by omega
private theorem exists_244 (_ : 244 % 4 = 0) (h0 : ¬ (244 - 3).Prime) (_ : ¬ (244 - 5).Prime) (_ : ¬ (244 - 7).Prime) (_ : ¬ (244 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 244 :=
  absurd (by norm_num) h0
private theorem exists_245 (h4 : 245 % 4 = 0) (_ : ¬ (245 - 3).Prime) (_ : ¬ (245 - 5).Prime) (_ : ¬ (245 - 7).Prime) (_ : ¬ (245 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 245 :=
  by omega
private theorem exists_246 (h4 : 246 % 4 = 0) (_ : ¬ (246 - 3).Prime) (_ : ¬ (246 - 5).Prime) (_ : ¬ (246 - 7).Prime) (_ : ¬ (246 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 246 :=
  by omega
private theorem exists_247 (h4 : 247 % 4 = 0) (_ : ¬ (247 - 3).Prime) (_ : ¬ (247 - 5).Prime) (_ : ¬ (247 - 7).Prime) (_ : ¬ (247 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 247 :=
  by omega
private theorem exists_248 (_ : 248 % 4 = 0) (_ : ¬ (248 - 3).Prime) (_ : ¬ (248 - 5).Prime) (h2 : ¬ (248 - 7).Prime) (_ : ¬ (248 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 248 :=
  absurd (by norm_num) h2
private theorem exists_249 (h4 : 249 % 4 = 0) (_ : ¬ (249 - 3).Prime) (_ : ¬ (249 - 5).Prime) (_ : ¬ (249 - 7).Prime) (_ : ¬ (249 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 249 :=
  by omega
private theorem exists_250 (h4 : 250 % 4 = 0) (_ : ¬ (250 - 3).Prime) (_ : ¬ (250 - 5).Prime) (_ : ¬ (250 - 7).Prime) (_ : ¬ (250 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 250 :=
  by omega
private theorem exists_251 (h4 : 251 % 4 = 0) (_ : ¬ (251 - 3).Prime) (_ : ¬ (251 - 5).Prime) (_ : ¬ (251 - 7).Prime) (_ : ¬ (251 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 251 :=
  by omega
private theorem exists_252 (_ : 252 % 4 = 0) (_ : ¬ (252 - 3).Prime) (_ : ¬ (252 - 5).Prime) (_ : ¬ (252 - 7).Prime) (h3 : ¬ (252 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 252 :=
  absurd (by norm_num) h3
private theorem exists_253 (h4 : 253 % 4 = 0) (_ : ¬ (253 - 3).Prime) (_ : ¬ (253 - 5).Prime) (_ : ¬ (253 - 7).Prime) (_ : ¬ (253 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 253 :=
  by omega
private theorem exists_254 (h4 : 254 % 4 = 0) (_ : ¬ (254 - 3).Prime) (_ : ¬ (254 - 5).Prime) (_ : ¬ (254 - 7).Prime) (_ : ¬ (254 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 254 :=
  by omega
private theorem exists_255 (h4 : 255 % 4 = 0) (_ : ¬ (255 - 3).Prime) (_ : ¬ (255 - 5).Prime) (_ : ¬ (255 - 7).Prime) (_ : ¬ (255 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 255 :=
  by omega
private theorem exists_256 (_ : 256 % 4 = 0) (_ : ¬ (256 - 3).Prime) (h1 : ¬ (256 - 5).Prime) (_ : ¬ (256 - 7).Prime) (_ : ¬ (256 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 256 :=
  absurd (by norm_num) h1
private theorem exists_257 (h4 : 257 % 4 = 0) (_ : ¬ (257 - 3).Prime) (_ : ¬ (257 - 5).Prime) (_ : ¬ (257 - 7).Prime) (_ : ¬ (257 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 257 :=
  by omega
private theorem exists_258 (h4 : 258 % 4 = 0) (_ : ¬ (258 - 3).Prime) (_ : ¬ (258 - 5).Prime) (_ : ¬ (258 - 7).Prime) (_ : ¬ (258 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 258 :=
  by omega
private theorem exists_259 (h4 : 259 % 4 = 0) (_ : ¬ (259 - 3).Prime) (_ : ¬ (259 - 5).Prime) (_ : ¬ (259 - 7).Prime) (_ : ¬ (259 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 259 :=
  by omega
private theorem exists_260 (_ : 260 % 4 = 0) (h0 : ¬ (260 - 3).Prime) (_ : ¬ (260 - 5).Prime) (_ : ¬ (260 - 7).Prime) (_ : ¬ (260 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 260 :=
  absurd (by norm_num) h0
private theorem exists_261 (h4 : 261 % 4 = 0) (_ : ¬ (261 - 3).Prime) (_ : ¬ (261 - 5).Prime) (_ : ¬ (261 - 7).Prime) (_ : ¬ (261 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 261 :=
  by omega
private theorem exists_262 (h4 : 262 % 4 = 0) (_ : ¬ (262 - 3).Prime) (_ : ¬ (262 - 5).Prime) (_ : ¬ (262 - 7).Prime) (_ : ¬ (262 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 262 :=
  by omega
private theorem exists_263 (h4 : 263 % 4 = 0) (_ : ¬ (263 - 3).Prime) (_ : ¬ (263 - 5).Prime) (_ : ¬ (263 - 7).Prime) (_ : ¬ (263 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 263 :=
  by omega
private theorem exists_264 (_ : 264 % 4 = 0) (_ : ¬ (264 - 3).Prime) (_ : ¬ (264 - 5).Prime) (h2 : ¬ (264 - 7).Prime) (_ : ¬ (264 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 264 :=
  absurd (by norm_num) h2
private theorem exists_265 (h4 : 265 % 4 = 0) (_ : ¬ (265 - 3).Prime) (_ : ¬ (265 - 5).Prime) (_ : ¬ (265 - 7).Prime) (_ : ¬ (265 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 265 :=
  by omega
private theorem exists_266 (h4 : 266 % 4 = 0) (_ : ¬ (266 - 3).Prime) (_ : ¬ (266 - 5).Prime) (_ : ¬ (266 - 7).Prime) (_ : ¬ (266 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 266 :=
  by omega
private theorem exists_267 (h4 : 267 % 4 = 0) (_ : ¬ (267 - 3).Prime) (_ : ¬ (267 - 5).Prime) (_ : ¬ (267 - 7).Prime) (_ : ¬ (267 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 267 :=
  by omega
private theorem exists_268 (_ : 268 % 4 = 0) (_ : ¬ (268 - 3).Prime) (h1 : ¬ (268 - 5).Prime) (_ : ¬ (268 - 7).Prime) (_ : ¬ (268 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 268 :=
  absurd (by norm_num) h1
private theorem exists_269 (h4 : 269 % 4 = 0) (_ : ¬ (269 - 3).Prime) (_ : ¬ (269 - 5).Prime) (_ : ¬ (269 - 7).Prime) (_ : ¬ (269 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 269 :=
  by omega
private theorem exists_270 (h4 : 270 % 4 = 0) (_ : ¬ (270 - 3).Prime) (_ : ¬ (270 - 5).Prime) (_ : ¬ (270 - 7).Prime) (_ : ¬ (270 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 270 :=
  by omega
private theorem exists_271 (h4 : 271 % 4 = 0) (_ : ¬ (271 - 3).Prime) (_ : ¬ (271 - 5).Prime) (_ : ¬ (271 - 7).Prime) (_ : ¬ (271 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 271 :=
  by omega
private theorem exists_272 (_ : 272 % 4 = 0) (h0 : ¬ (272 - 3).Prime) (_ : ¬ (272 - 5).Prime) (_ : ¬ (272 - 7).Prime) (_ : ¬ (272 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 272 :=
  absurd (by norm_num) h0
private theorem exists_273 (h4 : 273 % 4 = 0) (_ : ¬ (273 - 3).Prime) (_ : ¬ (273 - 5).Prime) (_ : ¬ (273 - 7).Prime) (_ : ¬ (273 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 273 :=
  by omega
private theorem exists_274 (h4 : 274 % 4 = 0) (_ : ¬ (274 - 3).Prime) (_ : ¬ (274 - 5).Prime) (_ : ¬ (274 - 7).Prime) (_ : ¬ (274 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 274 :=
  by omega
private theorem exists_275 (h4 : 275 % 4 = 0) (_ : ¬ (275 - 3).Prime) (_ : ¬ (275 - 5).Prime) (_ : ¬ (275 - 7).Prime) (_ : ¬ (275 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 275 :=
  by omega
private theorem exists_276 (_ : 276 % 4 = 0) (_ : ¬ (276 - 3).Prime) (h1 : ¬ (276 - 5).Prime) (_ : ¬ (276 - 7).Prime) (_ : ¬ (276 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 276 :=
  absurd (by norm_num) h1
private theorem exists_277 (h4 : 277 % 4 = 0) (_ : ¬ (277 - 3).Prime) (_ : ¬ (277 - 5).Prime) (_ : ¬ (277 - 7).Prime) (_ : ¬ (277 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 277 :=
  by omega
private theorem exists_278 (h4 : 278 % 4 = 0) (_ : ¬ (278 - 3).Prime) (_ : ¬ (278 - 5).Prime) (_ : ¬ (278 - 7).Prime) (_ : ¬ (278 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 278 :=
  by omega
private theorem exists_279 (h4 : 279 % 4 = 0) (_ : ¬ (279 - 3).Prime) (_ : ¬ (279 - 5).Prime) (_ : ¬ (279 - 7).Prime) (_ : ¬ (279 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 279 :=
  by omega
private theorem exists_280 (_ : 280 % 4 = 0) (h0 : ¬ (280 - 3).Prime) (_ : ¬ (280 - 5).Prime) (_ : ¬ (280 - 7).Prime) (_ : ¬ (280 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 280 :=
  absurd (by norm_num) h0
private theorem exists_281 (h4 : 281 % 4 = 0) (_ : ¬ (281 - 3).Prime) (_ : ¬ (281 - 5).Prime) (_ : ¬ (281 - 7).Prime) (_ : ¬ (281 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 281 :=
  by omega
private theorem exists_282 (h4 : 282 % 4 = 0) (_ : ¬ (282 - 3).Prime) (_ : ¬ (282 - 5).Prime) (_ : ¬ (282 - 7).Prime) (_ : ¬ (282 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 282 :=
  by omega
private theorem exists_283 (h4 : 283 % 4 = 0) (_ : ¬ (283 - 3).Prime) (_ : ¬ (283 - 5).Prime) (_ : ¬ (283 - 7).Prime) (_ : ¬ (283 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 283 :=
  by omega
private theorem exists_284 (_ : 284 % 4 = 0) (h0 : ¬ (284 - 3).Prime) (_ : ¬ (284 - 5).Prime) (_ : ¬ (284 - 7).Prime) (_ : ¬ (284 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 284 :=
  absurd (by norm_num) h0
private theorem exists_285 (h4 : 285 % 4 = 0) (_ : ¬ (285 - 3).Prime) (_ : ¬ (285 - 5).Prime) (_ : ¬ (285 - 7).Prime) (_ : ¬ (285 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 285 :=
  by omega
private theorem exists_286 (h4 : 286 % 4 = 0) (_ : ¬ (286 - 3).Prime) (_ : ¬ (286 - 5).Prime) (_ : ¬ (286 - 7).Prime) (_ : ¬ (286 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 286 :=
  by omega
private theorem exists_287 (h4 : 287 % 4 = 0) (_ : ¬ (287 - 3).Prime) (_ : ¬ (287 - 5).Prime) (_ : ¬ (287 - 7).Prime) (_ : ¬ (287 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 287 :=
  by omega
private theorem exists_288 (_ : 288 % 4 = 0) (_ : ¬ (288 - 3).Prime) (h1 : ¬ (288 - 5).Prime) (_ : ¬ (288 - 7).Prime) (_ : ¬ (288 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 288 :=
  absurd (by norm_num) h1
private theorem exists_289 (h4 : 289 % 4 = 0) (_ : ¬ (289 - 3).Prime) (_ : ¬ (289 - 5).Prime) (_ : ¬ (289 - 7).Prime) (_ : ¬ (289 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 289 :=
  by omega
private theorem exists_290 (h4 : 290 % 4 = 0) (_ : ¬ (290 - 3).Prime) (_ : ¬ (290 - 5).Prime) (_ : ¬ (290 - 7).Prime) (_ : ¬ (290 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 290 :=
  by omega
private theorem exists_291 (h4 : 291 % 4 = 0) (_ : ¬ (291 - 3).Prime) (_ : ¬ (291 - 5).Prime) (_ : ¬ (291 - 7).Prime) (_ : ¬ (291 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 291 :=
  by omega
private theorem exists_292 (_ : 292 % 4 = 0) (_ : ¬ (292 - 3).Prime) (_ : ¬ (292 - 5).Prime) (_ : ¬ (292 - 7).Prime) (h3 : ¬ (292 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 292 :=
  absurd (by norm_num) h3
private theorem exists_293 (h4 : 293 % 4 = 0) (_ : ¬ (293 - 3).Prime) (_ : ¬ (293 - 5).Prime) (_ : ¬ (293 - 7).Prime) (_ : ¬ (293 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 293 :=
  by omega
private theorem exists_294 (h4 : 294 % 4 = 0) (_ : ¬ (294 - 3).Prime) (_ : ¬ (294 - 5).Prime) (_ : ¬ (294 - 7).Prime) (_ : ¬ (294 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 294 :=
  by omega
private theorem exists_295 (h4 : 295 % 4 = 0) (_ : ¬ (295 - 3).Prime) (_ : ¬ (295 - 5).Prime) (_ : ¬ (295 - 7).Prime) (_ : ¬ (295 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 295 :=
  by omega
private theorem exists_296 (_ : 296 % 4 = 0) (h0 : ¬ (296 - 3).Prime) (_ : ¬ (296 - 5).Prime) (_ : ¬ (296 - 7).Prime) (_ : ¬ (296 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 296 :=
  absurd (by norm_num) h0
private theorem exists_297 (h4 : 297 % 4 = 0) (_ : ¬ (297 - 3).Prime) (_ : ¬ (297 - 5).Prime) (_ : ¬ (297 - 7).Prime) (_ : ¬ (297 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 297 :=
  by omega
private theorem exists_298 (h4 : 298 % 4 = 0) (_ : ¬ (298 - 3).Prime) (_ : ¬ (298 - 5).Prime) (_ : ¬ (298 - 7).Prime) (_ : ¬ (298 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 298 :=
  by omega
private theorem exists_299 (h4 : 299 % 4 = 0) (_ : ¬ (299 - 3).Prime) (_ : ¬ (299 - 5).Prime) (_ : ¬ (299 - 7).Prime) (_ : ¬ (299 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 299 :=
  by omega
private theorem exists_300 (_ : 300 % 4 = 0) (_ : ¬ (300 - 3).Prime) (_ : ¬ (300 - 5).Prime) (h2 : ¬ (300 - 7).Prime) (_ : ¬ (300 - 11).Prime) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = 300 :=
  absurd (by norm_num) h2
private theorem exists_block_28_47 (n : ℕ) (hlo : 28 ≤ n) (hhi : n ≤ 47) (h4 : n % 4 = 0) (h3 : ¬ (n - 3).Prime) (h5 : ¬ (n - 5).Prime) (h7 : ¬ (n - 7).Prime) (h11 : ¬ (n - 11).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = n := by
  interval_cases n
  · exact exists_28 h4 h3 h5 h7 h11
  · exact exists_29 h4 h3 h5 h7 h11
  · exact exists_30 h4 h3 h5 h7 h11
  · exact exists_31 h4 h3 h5 h7 h11
  · exact exists_32 h4 h3 h5 h7 h11
  · exact exists_33 h4 h3 h5 h7 h11
  · exact exists_34 h4 h3 h5 h7 h11
  · exact exists_35 h4 h3 h5 h7 h11
  · exact exists_36 h4 h3 h5 h7 h11
  · exact exists_37 h4 h3 h5 h7 h11
  · exact exists_38 h4 h3 h5 h7 h11
  · exact exists_39 h4 h3 h5 h7 h11
  · exact exists_40 h4 h3 h5 h7 h11
  · exact exists_41 h4 h3 h5 h7 h11
  · exact exists_42 h4 h3 h5 h7 h11
  · exact exists_43 h4 h3 h5 h7 h11
  · exact exists_44 h4 h3 h5 h7 h11
  · exact exists_45 h4 h3 h5 h7 h11
  · exact exists_46 h4 h3 h5 h7 h11
  · exact exists_47 h4 h3 h5 h7 h11
private theorem exists_block_48_67 (n : ℕ) (hlo : 48 ≤ n) (hhi : n ≤ 67) (h4 : n % 4 = 0) (h3 : ¬ (n - 3).Prime) (h5 : ¬ (n - 5).Prime) (h7 : ¬ (n - 7).Prime) (h11 : ¬ (n - 11).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = n := by
  interval_cases n
  · exact exists_48 h4 h3 h5 h7 h11
  · exact exists_49 h4 h3 h5 h7 h11
  · exact exists_50 h4 h3 h5 h7 h11
  · exact exists_51 h4 h3 h5 h7 h11
  · exact exists_52 h4 h3 h5 h7 h11
  · exact exists_53 h4 h3 h5 h7 h11
  · exact exists_54 h4 h3 h5 h7 h11
  · exact exists_55 h4 h3 h5 h7 h11
  · exact exists_56 h4 h3 h5 h7 h11
  · exact exists_57 h4 h3 h5 h7 h11
  · exact exists_58 h4 h3 h5 h7 h11
  · exact exists_59 h4 h3 h5 h7 h11
  · exact exists_60 h4 h3 h5 h7 h11
  · exact exists_61 h4 h3 h5 h7 h11
  · exact exists_62 h4 h3 h5 h7 h11
  · exact exists_63 h4 h3 h5 h7 h11
  · exact exists_64 h4 h3 h5 h7 h11
  · exact exists_65 h4 h3 h5 h7 h11
  · exact exists_66 h4 h3 h5 h7 h11
  · exact exists_67 h4 h3 h5 h7 h11
private theorem exists_block_68_87 (n : ℕ) (hlo : 68 ≤ n) (hhi : n ≤ 87) (h4 : n % 4 = 0) (h3 : ¬ (n - 3).Prime) (h5 : ¬ (n - 5).Prime) (h7 : ¬ (n - 7).Prime) (h11 : ¬ (n - 11).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = n := by
  interval_cases n
  · exact exists_68 h4 h3 h5 h7 h11
  · exact exists_69 h4 h3 h5 h7 h11
  · exact exists_70 h4 h3 h5 h7 h11
  · exact exists_71 h4 h3 h5 h7 h11
  · exact exists_72 h4 h3 h5 h7 h11
  · exact exists_73 h4 h3 h5 h7 h11
  · exact exists_74 h4 h3 h5 h7 h11
  · exact exists_75 h4 h3 h5 h7 h11
  · exact exists_76 h4 h3 h5 h7 h11
  · exact exists_77 h4 h3 h5 h7 h11
  · exact exists_78 h4 h3 h5 h7 h11
  · exact exists_79 h4 h3 h5 h7 h11
  · exact exists_80 h4 h3 h5 h7 h11
  · exact exists_81 h4 h3 h5 h7 h11
  · exact exists_82 h4 h3 h5 h7 h11
  · exact exists_83 h4 h3 h5 h7 h11
  · exact exists_84 h4 h3 h5 h7 h11
  · exact exists_85 h4 h3 h5 h7 h11
  · exact exists_86 h4 h3 h5 h7 h11
  · exact exists_87 h4 h3 h5 h7 h11
private theorem exists_block_88_107 (n : ℕ) (hlo : 88 ≤ n) (hhi : n ≤ 107) (h4 : n % 4 = 0) (h3 : ¬ (n - 3).Prime) (h5 : ¬ (n - 5).Prime) (h7 : ¬ (n - 7).Prime) (h11 : ¬ (n - 11).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = n := by
  interval_cases n
  · exact exists_88 h4 h3 h5 h7 h11
  · exact exists_89 h4 h3 h5 h7 h11
  · exact exists_90 h4 h3 h5 h7 h11
  · exact exists_91 h4 h3 h5 h7 h11
  · exact exists_92 h4 h3 h5 h7 h11
  · exact exists_93 h4 h3 h5 h7 h11
  · exact exists_94 h4 h3 h5 h7 h11
  · exact exists_95 h4 h3 h5 h7 h11
  · exact exists_96 h4 h3 h5 h7 h11
  · exact exists_97 h4 h3 h5 h7 h11
  · exact exists_98 h4 h3 h5 h7 h11
  · exact exists_99 h4 h3 h5 h7 h11
  · exact exists_100 h4 h3 h5 h7 h11
  · exact exists_101 h4 h3 h5 h7 h11
  · exact exists_102 h4 h3 h5 h7 h11
  · exact exists_103 h4 h3 h5 h7 h11
  · exact exists_104 h4 h3 h5 h7 h11
  · exact exists_105 h4 h3 h5 h7 h11
  · exact exists_106 h4 h3 h5 h7 h11
  · exact exists_107 h4 h3 h5 h7 h11
private theorem exists_block_108_127 (n : ℕ) (hlo : 108 ≤ n) (hhi : n ≤ 127) (h4 : n % 4 = 0) (h3 : ¬ (n - 3).Prime) (h5 : ¬ (n - 5).Prime) (h7 : ¬ (n - 7).Prime) (h11 : ¬ (n - 11).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = n := by
  interval_cases n
  · exact exists_108 h4 h3 h5 h7 h11
  · exact exists_109 h4 h3 h5 h7 h11
  · exact exists_110 h4 h3 h5 h7 h11
  · exact exists_111 h4 h3 h5 h7 h11
  · exact exists_112 h4 h3 h5 h7 h11
  · exact exists_113 h4 h3 h5 h7 h11
  · exact exists_114 h4 h3 h5 h7 h11
  · exact exists_115 h4 h3 h5 h7 h11
  · exact exists_116 h4 h3 h5 h7 h11
  · exact exists_117 h4 h3 h5 h7 h11
  · exact exists_118 h4 h3 h5 h7 h11
  · exact exists_119 h4 h3 h5 h7 h11
  · exact exists_120 h4 h3 h5 h7 h11
  · exact exists_121 h4 h3 h5 h7 h11
  · exact exists_122 h4 h3 h5 h7 h11
  · exact exists_123 h4 h3 h5 h7 h11
  · exact exists_124 h4 h3 h5 h7 h11
  · exact exists_125 h4 h3 h5 h7 h11
  · exact exists_126 h4 h3 h5 h7 h11
  · exact exists_127 h4 h3 h5 h7 h11
private theorem exists_block_128_147 (n : ℕ) (hlo : 128 ≤ n) (hhi : n ≤ 147) (h4 : n % 4 = 0) (h3 : ¬ (n - 3).Prime) (h5 : ¬ (n - 5).Prime) (h7 : ¬ (n - 7).Prime) (h11 : ¬ (n - 11).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = n := by
  interval_cases n
  · exact exists_128 h4 h3 h5 h7 h11
  · exact exists_129 h4 h3 h5 h7 h11
  · exact exists_130 h4 h3 h5 h7 h11
  · exact exists_131 h4 h3 h5 h7 h11
  · exact exists_132 h4 h3 h5 h7 h11
  · exact exists_133 h4 h3 h5 h7 h11
  · exact exists_134 h4 h3 h5 h7 h11
  · exact exists_135 h4 h3 h5 h7 h11
  · exact exists_136 h4 h3 h5 h7 h11
  · exact exists_137 h4 h3 h5 h7 h11
  · exact exists_138 h4 h3 h5 h7 h11
  · exact exists_139 h4 h3 h5 h7 h11
  · exact exists_140 h4 h3 h5 h7 h11
  · exact exists_141 h4 h3 h5 h7 h11
  · exact exists_142 h4 h3 h5 h7 h11
  · exact exists_143 h4 h3 h5 h7 h11
  · exact exists_144 h4 h3 h5 h7 h11
  · exact exists_145 h4 h3 h5 h7 h11
  · exact exists_146 h4 h3 h5 h7 h11
  · exact exists_147 h4 h3 h5 h7 h11
private theorem exists_block_148_167 (n : ℕ) (hlo : 148 ≤ n) (hhi : n ≤ 167) (h4 : n % 4 = 0) (h3 : ¬ (n - 3).Prime) (h5 : ¬ (n - 5).Prime) (h7 : ¬ (n - 7).Prime) (h11 : ¬ (n - 11).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = n := by
  interval_cases n
  · exact exists_148 h4 h3 h5 h7 h11
  · exact exists_149 h4 h3 h5 h7 h11
  · exact exists_150 h4 h3 h5 h7 h11
  · exact exists_151 h4 h3 h5 h7 h11
  · exact exists_152 h4 h3 h5 h7 h11
  · exact exists_153 h4 h3 h5 h7 h11
  · exact exists_154 h4 h3 h5 h7 h11
  · exact exists_155 h4 h3 h5 h7 h11
  · exact exists_156 h4 h3 h5 h7 h11
  · exact exists_157 h4 h3 h5 h7 h11
  · exact exists_158 h4 h3 h5 h7 h11
  · exact exists_159 h4 h3 h5 h7 h11
  · exact exists_160 h4 h3 h5 h7 h11
  · exact exists_161 h4 h3 h5 h7 h11
  · exact exists_162 h4 h3 h5 h7 h11
  · exact exists_163 h4 h3 h5 h7 h11
  · exact exists_164 h4 h3 h5 h7 h11
  · exact exists_165 h4 h3 h5 h7 h11
  · exact exists_166 h4 h3 h5 h7 h11
  · exact exists_167 h4 h3 h5 h7 h11
private theorem exists_block_168_187 (n : ℕ) (hlo : 168 ≤ n) (hhi : n ≤ 187) (h4 : n % 4 = 0) (h3 : ¬ (n - 3).Prime) (h5 : ¬ (n - 5).Prime) (h7 : ¬ (n - 7).Prime) (h11 : ¬ (n - 11).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = n := by
  interval_cases n
  · exact exists_168 h4 h3 h5 h7 h11
  · exact exists_169 h4 h3 h5 h7 h11
  · exact exists_170 h4 h3 h5 h7 h11
  · exact exists_171 h4 h3 h5 h7 h11
  · exact exists_172 h4 h3 h5 h7 h11
  · exact exists_173 h4 h3 h5 h7 h11
  · exact exists_174 h4 h3 h5 h7 h11
  · exact exists_175 h4 h3 h5 h7 h11
  · exact exists_176 h4 h3 h5 h7 h11
  · exact exists_177 h4 h3 h5 h7 h11
  · exact exists_178 h4 h3 h5 h7 h11
  · exact exists_179 h4 h3 h5 h7 h11
  · exact exists_180 h4 h3 h5 h7 h11
  · exact exists_181 h4 h3 h5 h7 h11
  · exact exists_182 h4 h3 h5 h7 h11
  · exact exists_183 h4 h3 h5 h7 h11
  · exact exists_184 h4 h3 h5 h7 h11
  · exact exists_185 h4 h3 h5 h7 h11
  · exact exists_186 h4 h3 h5 h7 h11
  · exact exists_187 h4 h3 h5 h7 h11
private theorem exists_block_188_207 (n : ℕ) (hlo : 188 ≤ n) (hhi : n ≤ 207) (h4 : n % 4 = 0) (h3 : ¬ (n - 3).Prime) (h5 : ¬ (n - 5).Prime) (h7 : ¬ (n - 7).Prime) (h11 : ¬ (n - 11).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = n := by
  interval_cases n
  · exact exists_188 h4 h3 h5 h7 h11
  · exact exists_189 h4 h3 h5 h7 h11
  · exact exists_190 h4 h3 h5 h7 h11
  · exact exists_191 h4 h3 h5 h7 h11
  · exact exists_192 h4 h3 h5 h7 h11
  · exact exists_193 h4 h3 h5 h7 h11
  · exact exists_194 h4 h3 h5 h7 h11
  · exact exists_195 h4 h3 h5 h7 h11
  · exact exists_196 h4 h3 h5 h7 h11
  · exact exists_197 h4 h3 h5 h7 h11
  · exact exists_198 h4 h3 h5 h7 h11
  · exact exists_199 h4 h3 h5 h7 h11
  · exact exists_200 h4 h3 h5 h7 h11
  · exact exists_201 h4 h3 h5 h7 h11
  · exact exists_202 h4 h3 h5 h7 h11
  · exact exists_203 h4 h3 h5 h7 h11
  · exact exists_204 h4 h3 h5 h7 h11
  · exact exists_205 h4 h3 h5 h7 h11
  · exact exists_206 h4 h3 h5 h7 h11
  · exact exists_207 h4 h3 h5 h7 h11
private theorem exists_block_208_227 (n : ℕ) (hlo : 208 ≤ n) (hhi : n ≤ 227) (h4 : n % 4 = 0) (h3 : ¬ (n - 3).Prime) (h5 : ¬ (n - 5).Prime) (h7 : ¬ (n - 7).Prime) (h11 : ¬ (n - 11).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = n := by
  interval_cases n
  · exact exists_208 h4 h3 h5 h7 h11
  · exact exists_209 h4 h3 h5 h7 h11
  · exact exists_210 h4 h3 h5 h7 h11
  · exact exists_211 h4 h3 h5 h7 h11
  · exact exists_212 h4 h3 h5 h7 h11
  · exact exists_213 h4 h3 h5 h7 h11
  · exact exists_214 h4 h3 h5 h7 h11
  · exact exists_215 h4 h3 h5 h7 h11
  · exact exists_216 h4 h3 h5 h7 h11
  · exact exists_217 h4 h3 h5 h7 h11
  · exact exists_218 h4 h3 h5 h7 h11
  · exact exists_219 h4 h3 h5 h7 h11
  · exact exists_220 h4 h3 h5 h7 h11
  · exact exists_221 h4 h3 h5 h7 h11
  · exact exists_222 h4 h3 h5 h7 h11
  · exact exists_223 h4 h3 h5 h7 h11
  · exact exists_224 h4 h3 h5 h7 h11
  · exact exists_225 h4 h3 h5 h7 h11
  · exact exists_226 h4 h3 h5 h7 h11
  · exact exists_227 h4 h3 h5 h7 h11
private theorem exists_block_228_247 (n : ℕ) (hlo : 228 ≤ n) (hhi : n ≤ 247) (h4 : n % 4 = 0) (h3 : ¬ (n - 3).Prime) (h5 : ¬ (n - 5).Prime) (h7 : ¬ (n - 7).Prime) (h11 : ¬ (n - 11).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = n := by
  interval_cases n
  · exact exists_228 h4 h3 h5 h7 h11
  · exact exists_229 h4 h3 h5 h7 h11
  · exact exists_230 h4 h3 h5 h7 h11
  · exact exists_231 h4 h3 h5 h7 h11
  · exact exists_232 h4 h3 h5 h7 h11
  · exact exists_233 h4 h3 h5 h7 h11
  · exact exists_234 h4 h3 h5 h7 h11
  · exact exists_235 h4 h3 h5 h7 h11
  · exact exists_236 h4 h3 h5 h7 h11
  · exact exists_237 h4 h3 h5 h7 h11
  · exact exists_238 h4 h3 h5 h7 h11
  · exact exists_239 h4 h3 h5 h7 h11
  · exact exists_240 h4 h3 h5 h7 h11
  · exact exists_241 h4 h3 h5 h7 h11
  · exact exists_242 h4 h3 h5 h7 h11
  · exact exists_243 h4 h3 h5 h7 h11
  · exact exists_244 h4 h3 h5 h7 h11
  · exact exists_245 h4 h3 h5 h7 h11
  · exact exists_246 h4 h3 h5 h7 h11
  · exact exists_247 h4 h3 h5 h7 h11
private theorem exists_block_248_267 (n : ℕ) (hlo : 248 ≤ n) (hhi : n ≤ 267) (h4 : n % 4 = 0) (h3 : ¬ (n - 3).Prime) (h5 : ¬ (n - 5).Prime) (h7 : ¬ (n - 7).Prime) (h11 : ¬ (n - 11).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = n := by
  interval_cases n
  · exact exists_248 h4 h3 h5 h7 h11
  · exact exists_249 h4 h3 h5 h7 h11
  · exact exists_250 h4 h3 h5 h7 h11
  · exact exists_251 h4 h3 h5 h7 h11
  · exact exists_252 h4 h3 h5 h7 h11
  · exact exists_253 h4 h3 h5 h7 h11
  · exact exists_254 h4 h3 h5 h7 h11
  · exact exists_255 h4 h3 h5 h7 h11
  · exact exists_256 h4 h3 h5 h7 h11
  · exact exists_257 h4 h3 h5 h7 h11
  · exact exists_258 h4 h3 h5 h7 h11
  · exact exists_259 h4 h3 h5 h7 h11
  · exact exists_260 h4 h3 h5 h7 h11
  · exact exists_261 h4 h3 h5 h7 h11
  · exact exists_262 h4 h3 h5 h7 h11
  · exact exists_263 h4 h3 h5 h7 h11
  · exact exists_264 h4 h3 h5 h7 h11
  · exact exists_265 h4 h3 h5 h7 h11
  · exact exists_266 h4 h3 h5 h7 h11
  · exact exists_267 h4 h3 h5 h7 h11
private theorem exists_block_268_287 (n : ℕ) (hlo : 268 ≤ n) (hhi : n ≤ 287) (h4 : n % 4 = 0) (h3 : ¬ (n - 3).Prime) (h5 : ¬ (n - 5).Prime) (h7 : ¬ (n - 7).Prime) (h11 : ¬ (n - 11).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = n := by
  interval_cases n
  · exact exists_268 h4 h3 h5 h7 h11
  · exact exists_269 h4 h3 h5 h7 h11
  · exact exists_270 h4 h3 h5 h7 h11
  · exact exists_271 h4 h3 h5 h7 h11
  · exact exists_272 h4 h3 h5 h7 h11
  · exact exists_273 h4 h3 h5 h7 h11
  · exact exists_274 h4 h3 h5 h7 h11
  · exact exists_275 h4 h3 h5 h7 h11
  · exact exists_276 h4 h3 h5 h7 h11
  · exact exists_277 h4 h3 h5 h7 h11
  · exact exists_278 h4 h3 h5 h7 h11
  · exact exists_279 h4 h3 h5 h7 h11
  · exact exists_280 h4 h3 h5 h7 h11
  · exact exists_281 h4 h3 h5 h7 h11
  · exact exists_282 h4 h3 h5 h7 h11
  · exact exists_283 h4 h3 h5 h7 h11
  · exact exists_284 h4 h3 h5 h7 h11
  · exact exists_285 h4 h3 h5 h7 h11
  · exact exists_286 h4 h3 h5 h7 h11
  · exact exists_287 h4 h3 h5 h7 h11
private theorem exists_block_288_300 (n : ℕ) (hlo : 288 ≤ n) (hhi : n ≤ 300) (h4 : n % 4 = 0) (h3 : ¬ (n - 3).Prime) (h5 : ¬ (n - 5).Prime) (h7 : ¬ (n - 7).Prime) (h11 : ¬ (n - 11).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = n := by
  interval_cases n
  · exact exists_288 h4 h3 h5 h7 h11
  · exact exists_289 h4 h3 h5 h7 h11
  · exact exists_290 h4 h3 h5 h7 h11
  · exact exists_291 h4 h3 h5 h7 h11
  · exact exists_292 h4 h3 h5 h7 h11
  · exact exists_293 h4 h3 h5 h7 h11
  · exact exists_294 h4 h3 h5 h7 h11
  · exact exists_295 h4 h3 h5 h7 h11
  · exact exists_296 h4 h3 h5 h7 h11
  · exact exists_297 h4 h3 h5 h7 h11
  · exact exists_298 h4 h3 h5 h7 h11
  · exact exists_299 h4 h3 h5 h7 h11
  · exact exists_300 h4 h3 h5 h7 h11

private theorem exists_of_range (n : ℕ) (hn : 27 < n) (hN : n ≤ 300) (h4 : n % 4 = 0) (h3 : ¬ (n - 3).Prime) (h5 : ¬ (n - 5).Prime) (h7 : ¬ (n - 7).Prime) (h11 : ¬ (n - 11).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = n := by
  rcases Nat.lt_or_ge n 48 with h48 | h48
  · exact exists_block_28_47 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h48) h4 h3 h5 h7 h11
  rcases Nat.lt_or_ge n 68 with h68 | h68
  · exact exists_block_48_67 n h48 (Nat.lt_succ_iff.mp h68) h4 h3 h5 h7 h11
  rcases Nat.lt_or_ge n 88 with h88 | h88
  · exact exists_block_68_87 n h68 (Nat.lt_succ_iff.mp h88) h4 h3 h5 h7 h11
  rcases Nat.lt_or_ge n 108 with h108 | h108
  · exact exists_block_88_107 n h88 (Nat.lt_succ_iff.mp h108) h4 h3 h5 h7 h11
  rcases Nat.lt_or_ge n 128 with h128 | h128
  · exact exists_block_108_127 n h108 (Nat.lt_succ_iff.mp h128) h4 h3 h5 h7 h11
  rcases Nat.lt_or_ge n 148 with h148 | h148
  · exact exists_block_128_147 n h128 (Nat.lt_succ_iff.mp h148) h4 h3 h5 h7 h11
  rcases Nat.lt_or_ge n 168 with h168 | h168
  · exact exists_block_148_167 n h148 (Nat.lt_succ_iff.mp h168) h4 h3 h5 h7 h11
  rcases Nat.lt_or_ge n 188 with h188 | h188
  · exact exists_block_168_187 n h168 (Nat.lt_succ_iff.mp h188) h4 h3 h5 h7 h11
  rcases Nat.lt_or_ge n 208 with h208 | h208
  · exact exists_block_188_207 n h188 (Nat.lt_succ_iff.mp h208) h4 h3 h5 h7 h11
  rcases Nat.lt_or_ge n 228 with h228 | h228
  · exact exists_block_208_227 n h208 (Nat.lt_succ_iff.mp h228) h4 h3 h5 h7 h11
  rcases Nat.lt_or_ge n 248 with h248 | h248
  · exact exists_block_228_247 n h228 (Nat.lt_succ_iff.mp h248) h4 h3 h5 h7 h11
  rcases Nat.lt_or_ge n 268 with h268 | h268
  · exact exists_block_248_267 n h248 (Nat.lt_succ_iff.mp h268) h4 h3 h5 h7 h11
  rcases Nat.lt_or_ge n 288 with h288 | h288
  · exact exists_block_268_287 n h268 (Nat.lt_succ_iff.mp h288) h4 h3 h5 h7 h11
  exact exists_block_288_300 n h288 hN h4 h3 h5 h7 h11

def H1 : Prop :=
  ∀ n : ℕ, 28 ≤ n → n ≤ 300 → n % 4 = 0 → ¬ (n - 3).Prime → ¬ (n - 5).Prime → ¬ (n - 7).Prime → ¬ (n - 11).Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 4 = 0 → ¬ (n - 3).Prime → ¬ (n - 5).Prime → ¬ (n - 7).Prime → ¬ (n - 11).Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 ≤ p ∧ p < q ∧ p + q = n

theorem H1_holds : H1 := by
  intro n hn hN h4 h3 h5 h7 h11
  exact exists_of_range n (by omega) hN h4 h3 h5 h7 h11

theorem main : H1 → H2 → OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 n hn h4 h3 h5 h7 h11
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h h4 h3 h5 h7 h11
  · exact h1 n hn h h4 h3 h5 h7 h11

end OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R1_H1_R1
