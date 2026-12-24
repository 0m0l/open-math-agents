import OMAReductions.R_oeis_a155860_R1_H2_R1
import Mathlib

/-
  Every n with 50 ≤ n ≤ 200 satisfies A155860 H2.
  The leftover is every n > 200.
-/

namespace OMA.R_oeis_a155860_R1_H2_R1_H2_R1

private theorem exists_50 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 50 + 1) : ∃ a b : ℕ, (6 * 50 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_51 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 51 + 1) : ∃ a b : ℕ, (6 * 51 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_52 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 52 + 1) : ∃ a b : ℕ, (6 * 52 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, by norm_num⟩
private theorem exists_53 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 53 + 1) : ∃ a b : ℕ, (6 * 53 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_54 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 54 + 1) : ∃ a b : ℕ, (6 * 54 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_55 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 55 + 1) : ∃ a b : ℕ, (6 * 55 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_56 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 56 + 1) : ∃ a b : ℕ, (6 * 56 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, by norm_num⟩
private theorem exists_57 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 57 + 1) : ∃ a b : ℕ, (6 * 57 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, by norm_num⟩
private theorem exists_58 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 58 + 1) : ∃ a b : ℕ, (6 * 58 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, by norm_num⟩
private theorem exists_59 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 59 + 1) : ∃ a b : ℕ, (6 * 59 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_60 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 60 + 1) : ∃ a b : ℕ, (6 * 60 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_61 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 61 + 1) : ∃ a b : ℕ, (6 * 61 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_62 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 62 + 1) : ∃ a b : ℕ, (6 * 62 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_63 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 63 + 1) : ∃ a b : ℕ, (6 * 63 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, by norm_num⟩
private theorem exists_64 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 64 + 1) : ∃ a b : ℕ, (6 * 64 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, by norm_num⟩
private theorem exists_65 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 65 + 1) : ∃ a b : ℕ, (6 * 65 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_66 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 66 + 1) : ∃ a b : ℕ, (6 * 66 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_67 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 67 + 1) : ∃ a b : ℕ, (6 * 67 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_68 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 68 + 1) : ∃ a b : ℕ, (6 * 68 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_69 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 69 + 1) : ∃ a b : ℕ, (6 * 69 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_70 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 70 + 1) : ∃ a b : ℕ, (6 * 70 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, by norm_num⟩
private theorem exists_71 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 71 + 1) : ∃ a b : ℕ, (6 * 71 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_72 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 72 + 1) : ∃ a b : ℕ, (6 * 72 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_73 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 73 + 1) : ∃ a b : ℕ, (6 * 73 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_74 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 74 + 1) : ∃ a b : ℕ, (6 * 74 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_75 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 75 + 1) : ∃ a b : ℕ, (6 * 75 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_76 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 76 + 1) : ∃ a b : ℕ, (6 * 76 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_77 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 77 + 1) : ∃ a b : ℕ, (6 * 77 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_78 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 78 + 1) : ∃ a b : ℕ, (6 * 78 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_79 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 79 + 1) : ∃ a b : ℕ, (6 * 79 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_80 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 80 + 1) : ∃ a b : ℕ, (6 * 80 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_81 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 81 + 1) : ∃ a b : ℕ, (6 * 81 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_82 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 82 + 1) : ∃ a b : ℕ, (6 * 82 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_83 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 83 + 1) : ∃ a b : ℕ, (6 * 83 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_84 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 84 + 1) : ∃ a b : ℕ, (6 * 84 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_85 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 85 + 1) : ∃ a b : ℕ, (6 * 85 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_86 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 86 + 1) : ∃ a b : ℕ, (6 * 86 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_87 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 87 + 1) : ∃ a b : ℕ, (6 * 87 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_88 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 88 + 1) : ∃ a b : ℕ, (6 * 88 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_89 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 89 + 1) : ∃ a b : ℕ, (6 * 89 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_90 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 90 + 1) : ∃ a b : ℕ, (6 * 90 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, by norm_num⟩
private theorem exists_91 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 91 + 1) : ∃ a b : ℕ, (6 * 91 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, by norm_num⟩
private theorem exists_92 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 92 + 1) : ∃ a b : ℕ, (6 * 92 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, by norm_num⟩
private theorem exists_93 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 93 + 1) : ∃ a b : ℕ, (6 * 93 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, by norm_num⟩
private theorem exists_94 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 94 + 1) : ∃ a b : ℕ, (6 * 94 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_95 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 95 + 1) : ∃ a b : ℕ, (6 * 95 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_96 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 96 + 1) : ∃ a b : ℕ, (6 * 96 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_97 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 97 + 1) : ∃ a b : ℕ, (6 * 97 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_98 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 98 + 1) : ∃ a b : ℕ, (6 * 98 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, by norm_num⟩
private theorem exists_99 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 99 + 1) : ∃ a b : ℕ, (6 * 99 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_100 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 100 + 1) : ∃ a b : ℕ, (6 * 100 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_101 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 101 + 1) : ∃ a b : ℕ, (6 * 101 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_102 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 102 + 1) : ∃ a b : ℕ, (6 * 102 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_103 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 103 + 1) : ∃ a b : ℕ, (6 * 103 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, by norm_num⟩
private theorem exists_104 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 104 + 1) : ∃ a b : ℕ, (6 * 104 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_105 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 105 + 1) : ∃ a b : ℕ, (6 * 105 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_106 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 106 + 1) : ∃ a b : ℕ, (6 * 106 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, by norm_num⟩
private theorem exists_107 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 107 + 1) : ∃ a b : ℕ, (6 * 107 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, by norm_num⟩
private theorem exists_108 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 108 + 1) : ∃ a b : ℕ, (6 * 108 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_109 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 109 + 1) : ∃ a b : ℕ, (6 * 109 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_110 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 110 + 1) : ∃ a b : ℕ, (6 * 110 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_111 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 111 + 1) : ∃ a b : ℕ, (6 * 111 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_112 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 112 + 1) : ∃ a b : ℕ, (6 * 112 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_113 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 113 + 1) : ∃ a b : ℕ, (6 * 113 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, by norm_num⟩
private theorem exists_114 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 114 + 1) : ∃ a b : ℕ, (6 * 114 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_115 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 115 + 1) : ∃ a b : ℕ, (6 * 115 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_116 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 116 + 1) : ∃ a b : ℕ, (6 * 116 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_117 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 117 + 1) : ∃ a b : ℕ, (6 * 117 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, by norm_num⟩
private theorem exists_118 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 118 + 1) : ∃ a b : ℕ, (6 * 118 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_119 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 119 + 1) : ∃ a b : ℕ, (6 * 119 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_120 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 120 + 1) : ∃ a b : ℕ, (6 * 120 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨1, 1, by norm_num⟩
private theorem exists_121 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 121 + 1) : ∃ a b : ℕ, (6 * 121 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_122 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 122 + 1) : ∃ a b : ℕ, (6 * 122 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_123 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 123 + 1) : ∃ a b : ℕ, (6 * 123 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, by norm_num⟩
private theorem exists_124 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 124 + 1) : ∃ a b : ℕ, (6 * 124 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, by norm_num⟩
private theorem exists_125 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 125 + 1) : ∃ a b : ℕ, (6 * 125 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_126 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 126 + 1) : ∃ a b : ℕ, (6 * 126 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_127 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 127 + 1) : ∃ a b : ℕ, (6 * 127 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, by norm_num⟩
private theorem exists_128 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 128 + 1) : ∃ a b : ℕ, (6 * 128 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_129 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 129 + 1) : ∃ a b : ℕ, (6 * 129 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_130 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 130 + 1) : ∃ a b : ℕ, (6 * 130 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_131 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 131 + 1) : ∃ a b : ℕ, (6 * 131 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_132 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 132 + 1) : ∃ a b : ℕ, (6 * 132 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, by norm_num⟩
private theorem exists_133 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 133 + 1) : ∃ a b : ℕ, (6 * 133 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, by norm_num⟩
private theorem exists_134 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 134 + 1) : ∃ a b : ℕ, (6 * 134 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_135 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 135 + 1) : ∃ a b : ℕ, (6 * 135 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_136 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 136 + 1) : ∃ a b : ℕ, (6 * 136 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_137 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 137 + 1) : ∃ a b : ℕ, (6 * 137 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_138 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 138 + 1) : ∃ a b : ℕ, (6 * 138 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_139 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 139 + 1) : ∃ a b : ℕ, (6 * 139 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_140 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 140 + 1) : ∃ a b : ℕ, (6 * 140 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_141 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 141 + 1) : ∃ a b : ℕ, (6 * 141 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_142 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 142 + 1) : ∃ a b : ℕ, (6 * 142 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_143 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 143 + 1) : ∃ a b : ℕ, (6 * 143 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, by norm_num⟩
private theorem exists_144 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 144 + 1) : ∃ a b : ℕ, (6 * 144 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_145 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 145 + 1) : ∃ a b : ℕ, (6 * 145 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_146 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 146 + 1) : ∃ a b : ℕ, (6 * 146 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_147 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 147 + 1) : ∃ a b : ℕ, (6 * 147 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, by norm_num⟩
private theorem exists_148 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 148 + 1) : ∃ a b : ℕ, (6 * 148 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_149 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 149 + 1) : ∃ a b : ℕ, (6 * 149 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_150 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 150 + 1) : ∃ a b : ℕ, (6 * 150 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_151 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 151 + 1) : ∃ a b : ℕ, (6 * 151 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, by norm_num⟩
private theorem exists_152 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 152 + 1) : ∃ a b : ℕ, (6 * 152 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, by norm_num⟩
private theorem exists_153 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 153 + 1) : ∃ a b : ℕ, (6 * 153 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_154 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 154 + 1) : ∃ a b : ℕ, (6 * 154 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_155 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 155 + 1) : ∃ a b : ℕ, (6 * 155 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, by norm_num⟩
private theorem exists_156 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 156 + 1) : ∃ a b : ℕ, (6 * 156 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_157 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 157 + 1) : ∃ a b : ℕ, (6 * 157 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_158 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 158 + 1) : ∃ a b : ℕ, (6 * 158 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_159 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 159 + 1) : ∃ a b : ℕ, (6 * 159 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_160 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 160 + 1) : ∃ a b : ℕ, (6 * 160 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_161 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 161 + 1) : ∃ a b : ℕ, (6 * 161 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_162 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 162 + 1) : ∃ a b : ℕ, (6 * 162 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, by norm_num⟩
private theorem exists_163 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 163 + 1) : ∃ a b : ℕ, (6 * 163 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_164 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 164 + 1) : ∃ a b : ℕ, (6 * 164 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_165 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 165 + 1) : ∃ a b : ℕ, (6 * 165 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_166 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 166 + 1) : ∃ a b : ℕ, (6 * 166 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_167 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 167 + 1) : ∃ a b : ℕ, (6 * 167 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, by norm_num⟩
private theorem exists_168 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 168 + 1) : ∃ a b : ℕ, (6 * 168 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, by norm_num⟩
private theorem exists_169 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 169 + 1) : ∃ a b : ℕ, (6 * 169 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, by norm_num⟩
private theorem exists_170 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 170 + 1) : ∃ a b : ℕ, (6 * 170 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_171 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 171 + 1) : ∃ a b : ℕ, (6 * 171 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_172 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 172 + 1) : ∃ a b : ℕ, (6 * 172 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_173 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 173 + 1) : ∃ a b : ℕ, (6 * 173 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_174 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 174 + 1) : ∃ a b : ℕ, (6 * 174 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_175 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 175 + 1) : ∃ a b : ℕ, (6 * 175 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, by norm_num⟩
private theorem exists_176 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 176 + 1) : ∃ a b : ℕ, (6 * 176 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_177 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 177 + 1) : ∃ a b : ℕ, (6 * 177 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_178 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 178 + 1) : ∃ a b : ℕ, (6 * 178 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_179 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 179 + 1) : ∃ a b : ℕ, (6 * 179 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_180 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 180 + 1) : ∃ a b : ℕ, (6 * 180 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, by norm_num⟩
private theorem exists_181 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 181 + 1) : ∃ a b : ℕ, (6 * 181 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, by norm_num⟩
private theorem exists_182 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 182 + 1) : ∃ a b : ℕ, (6 * 182 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨1, 2, by norm_num⟩
private theorem exists_183 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 183 + 1) : ∃ a b : ℕ, (6 * 183 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_184 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 184 + 1) : ∃ a b : ℕ, (6 * 184 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_185 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 185 + 1) : ∃ a b : ℕ, (6 * 185 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_186 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 186 + 1) : ∃ a b : ℕ, (6 * 186 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_187 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 187 + 1) : ∃ a b : ℕ, (6 * 187 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_188 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 188 + 1) : ∃ a b : ℕ, (6 * 188 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, by norm_num⟩
private theorem exists_189 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 189 + 1) : ∃ a b : ℕ, (6 * 189 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, by norm_num⟩
private theorem exists_190 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 190 + 1) : ∃ a b : ℕ, (6 * 190 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, by norm_num⟩
private theorem exists_191 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 191 + 1) : ∃ a b : ℕ, (6 * 191 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, by norm_num⟩
private theorem exists_192 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 192 + 1) : ∃ a b : ℕ, (6 * 192 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, by norm_num⟩
private theorem exists_193 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 193 + 1) : ∃ a b : ℕ, (6 * 193 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_194 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 194 + 1) : ∃ a b : ℕ, (6 * 194 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_195 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 195 + 1) : ∃ a b : ℕ, (6 * 195 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_196 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 196 + 1) : ∃ a b : ℕ, (6 * 196 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, by norm_num⟩
private theorem exists_197 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 197 + 1) : ∃ a b : ℕ, (6 * 197 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 6, by norm_num⟩
private theorem exists_198 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 198 + 1) : ∃ a b : ℕ, (6 * 198 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_199 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 199 + 1) : ∃ a b : ℕ, (6 * 199 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_200 (_ : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * 200 + 1) : ∃ a b : ℕ, (6 * 200 + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, by norm_num⟩
private theorem exists_block_50_69 (n : ℕ) (hlo : 50 ≤ n) (hhi : n ≤ 69) (hno : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) :
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_50 hno
  · exact exists_51 hno
  · exact exists_52 hno
  · exact exists_53 hno
  · exact exists_54 hno
  · exact exists_55 hno
  · exact exists_56 hno
  · exact exists_57 hno
  · exact exists_58 hno
  · exact exists_59 hno
  · exact exists_60 hno
  · exact exists_61 hno
  · exact exists_62 hno
  · exact exists_63 hno
  · exact exists_64 hno
  · exact exists_65 hno
  · exact exists_66 hno
  · exact exists_67 hno
  · exact exists_68 hno
  · exact exists_69 hno
private theorem exists_block_70_89 (n : ℕ) (hlo : 70 ≤ n) (hhi : n ≤ 89) (hno : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) :
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_70 hno
  · exact exists_71 hno
  · exact exists_72 hno
  · exact exists_73 hno
  · exact exists_74 hno
  · exact exists_75 hno
  · exact exists_76 hno
  · exact exists_77 hno
  · exact exists_78 hno
  · exact exists_79 hno
  · exact exists_80 hno
  · exact exists_81 hno
  · exact exists_82 hno
  · exact exists_83 hno
  · exact exists_84 hno
  · exact exists_85 hno
  · exact exists_86 hno
  · exact exists_87 hno
  · exact exists_88 hno
  · exact exists_89 hno
private theorem exists_block_90_109 (n : ℕ) (hlo : 90 ≤ n) (hhi : n ≤ 109) (hno : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) :
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_90 hno
  · exact exists_91 hno
  · exact exists_92 hno
  · exact exists_93 hno
  · exact exists_94 hno
  · exact exists_95 hno
  · exact exists_96 hno
  · exact exists_97 hno
  · exact exists_98 hno
  · exact exists_99 hno
  · exact exists_100 hno
  · exact exists_101 hno
  · exact exists_102 hno
  · exact exists_103 hno
  · exact exists_104 hno
  · exact exists_105 hno
  · exact exists_106 hno
  · exact exists_107 hno
  · exact exists_108 hno
  · exact exists_109 hno
private theorem exists_block_110_129 (n : ℕ) (hlo : 110 ≤ n) (hhi : n ≤ 129) (hno : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) :
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_110 hno
  · exact exists_111 hno
  · exact exists_112 hno
  · exact exists_113 hno
  · exact exists_114 hno
  · exact exists_115 hno
  · exact exists_116 hno
  · exact exists_117 hno
  · exact exists_118 hno
  · exact exists_119 hno
  · exact exists_120 hno
  · exact exists_121 hno
  · exact exists_122 hno
  · exact exists_123 hno
  · exact exists_124 hno
  · exact exists_125 hno
  · exact exists_126 hno
  · exact exists_127 hno
  · exact exists_128 hno
  · exact exists_129 hno
private theorem exists_block_130_149 (n : ℕ) (hlo : 130 ≤ n) (hhi : n ≤ 149) (hno : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) :
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_130 hno
  · exact exists_131 hno
  · exact exists_132 hno
  · exact exists_133 hno
  · exact exists_134 hno
  · exact exists_135 hno
  · exact exists_136 hno
  · exact exists_137 hno
  · exact exists_138 hno
  · exact exists_139 hno
  · exact exists_140 hno
  · exact exists_141 hno
  · exact exists_142 hno
  · exact exists_143 hno
  · exact exists_144 hno
  · exact exists_145 hno
  · exact exists_146 hno
  · exact exists_147 hno
  · exact exists_148 hno
  · exact exists_149 hno
private theorem exists_block_150_169 (n : ℕ) (hlo : 150 ≤ n) (hhi : n ≤ 169) (hno : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) :
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_150 hno
  · exact exists_151 hno
  · exact exists_152 hno
  · exact exists_153 hno
  · exact exists_154 hno
  · exact exists_155 hno
  · exact exists_156 hno
  · exact exists_157 hno
  · exact exists_158 hno
  · exact exists_159 hno
  · exact exists_160 hno
  · exact exists_161 hno
  · exact exists_162 hno
  · exact exists_163 hno
  · exact exists_164 hno
  · exact exists_165 hno
  · exact exists_166 hno
  · exact exists_167 hno
  · exact exists_168 hno
  · exact exists_169 hno
private theorem exists_block_170_189 (n : ℕ) (hlo : 170 ≤ n) (hhi : n ≤ 189) (hno : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) :
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_170 hno
  · exact exists_171 hno
  · exact exists_172 hno
  · exact exists_173 hno
  · exact exists_174 hno
  · exact exists_175 hno
  · exact exists_176 hno
  · exact exists_177 hno
  · exact exists_178 hno
  · exact exists_179 hno
  · exact exists_180 hno
  · exact exists_181 hno
  · exact exists_182 hno
  · exact exists_183 hno
  · exact exists_184 hno
  · exact exists_185 hno
  · exact exists_186 hno
  · exact exists_187 hno
  · exact exists_188 hno
  · exact exists_189 hno
private theorem exists_block_190_200 (n : ℕ) (hlo : 190 ≤ n) (hhi : n ≤ 200) (hno : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) :
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_190 hno
  · exact exists_191 hno
  · exact exists_192 hno
  · exact exists_193 hno
  · exact exists_194 hno
  · exact exists_195 hno
  · exact exists_196 hno
  · exact exists_197 hno
  · exact exists_198 hno
  · exact exists_199 hno
  · exact exists_200 hno

private theorem exists_of_range (n : ℕ) (hn : 49 < n) (hN : n ≤ 200) (hno : ¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) :
    ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  rcases Nat.lt_or_ge n 70 with h70 | h70
  · exact exists_block_50_69 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h70) hno
  rcases Nat.lt_or_ge n 90 with h90 | h90
  · exact exists_block_70_89 n h70 (Nat.lt_succ_iff.mp h90) hno
  rcases Nat.lt_or_ge n 110 with h110 | h110
  · exact exists_block_90_109 n h90 (Nat.lt_succ_iff.mp h110) hno
  rcases Nat.lt_or_ge n 130 with h130 | h130
  · exact exists_block_110_129 n h110 (Nat.lt_succ_iff.mp h130) hno
  rcases Nat.lt_or_ge n 150 with h150 | h150
  · exact exists_block_130_149 n h130 (Nat.lt_succ_iff.mp h150) hno
  rcases Nat.lt_or_ge n 170 with h170 | h170
  · exact exists_block_150_169 n h150 (Nat.lt_succ_iff.mp h170) hno
  rcases Nat.lt_or_ge n 190 with h190 | h190
  · exact exists_block_170_189 n h170 (Nat.lt_succ_iff.mp h190) hno
  exact exists_block_190_200 n h190 hN hno

def H1 : Prop :=
  ∀ n : ℕ, 50 ≤ n → n ≤ 200 → (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) → ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 200 < n → (¬ ∃ a b : ℕ, 3 + 4 * 4 ^ a + 6 * 2 ^ b = 6 * n + 1) → ∃ a b : ℕ, (6 * n + 1 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime

theorem H1_holds : H1 := by
  intro n hn hN hno
  exact exists_of_range n (by omega) hN hno

theorem main : H1 → H2 → OMA.R_oeis_a155860_R1_H2_R1.H2 := by
  intro h1 h2 n hn hno
  rcases Nat.lt_or_ge 200 n with h | h
  · exact h2 n h hno
  · exact h1 n hn h hno

end OMA.R_oeis_a155860_R1_H2_R1_H2_R1
