import OMAReductions.R_oeis_a155860_R1_H2_R1
import Mathlib

/-
  Every n with 50 ≤ n ≤ 200 satisfies A155860 H1.
  The leftover is every n > 200.
-/

namespace OMA.R_oeis_a155860_R1_H2_R1_H1_R1

private theorem exists_50 : ∃ a b : ℕ, (6 * 50 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 50 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_51 : ∃ a b : ℕ, (6 * 51 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 51 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_52 : ∃ a b : ℕ, (6 * 52 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 52 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_53 : ∃ a b : ℕ, (6 * 53 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 53 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_54 : ∃ a b : ℕ, (6 * 54 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 54 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_55 : ∃ a b : ℕ, (6 * 55 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 55 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_56 : ∃ a b : ℕ, (6 * 56 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 56 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_57 : ∃ a b : ℕ, (6 * 57 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 57 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_58 : ∃ a b : ℕ, (6 * 58 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 58 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_59 : ∃ a b : ℕ, (6 * 59 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 59 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_60 : ∃ a b : ℕ, (6 * 60 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 60 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_61 : ∃ a b : ℕ, (6 * 61 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 61 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_62 : ∃ a b : ℕ, (6 * 62 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 62 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_63 : ∃ a b : ℕ, (6 * 63 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 63 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_64 : ∃ a b : ℕ, (6 * 64 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 64 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_65 : ∃ a b : ℕ, (6 * 65 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 65 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_66 : ∃ a b : ℕ, (6 * 66 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 66 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_67 : ∃ a b : ℕ, (6 * 67 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 67 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_68 : ∃ a b : ℕ, (6 * 68 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 68 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_69 : ∃ a b : ℕ, (6 * 69 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 69 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_70 : ∃ a b : ℕ, (6 * 70 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 70 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_71 : ∃ a b : ℕ, (6 * 71 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 71 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_72 : ∃ a b : ℕ, (6 * 72 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 72 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_73 : ∃ a b : ℕ, (6 * 73 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 73 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_74 : ∃ a b : ℕ, (6 * 74 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 74 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_75 : ∃ a b : ℕ, (6 * 75 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 75 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_76 : ∃ a b : ℕ, (6 * 76 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 76 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_77 : ∃ a b : ℕ, (6 * 77 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 77 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_78 : ∃ a b : ℕ, (6 * 78 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 78 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_79 : ∃ a b : ℕ, (6 * 79 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 79 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_80 : ∃ a b : ℕ, (6 * 80 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 80 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_81 : ∃ a b : ℕ, (6 * 81 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 81 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_82 : ∃ a b : ℕ, (6 * 82 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 82 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_83 : ∃ a b : ℕ, (6 * 83 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 83 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_84 : ∃ a b : ℕ, (6 * 84 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 84 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_85 : ∃ a b : ℕ, (6 * 85 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 85 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_86 : ∃ a b : ℕ, (6 * 86 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 86 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_87 : ∃ a b : ℕ, (6 * 87 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 87 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_88 : ∃ a b : ℕ, (6 * 88 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 88 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_89 : ∃ a b : ℕ, (6 * 89 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 89 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_90 : ∃ a b : ℕ, (6 * 90 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 90 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inr (by norm_num)⟩
private theorem exists_91 : ∃ a b : ℕ, (6 * 91 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 91 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_92 : ∃ a b : ℕ, (6 * 92 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 92 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_93 : ∃ a b : ℕ, (6 * 93 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 93 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_94 : ∃ a b : ℕ, (6 * 94 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 94 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_95 : ∃ a b : ℕ, (6 * 95 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 95 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_96 : ∃ a b : ℕ, (6 * 96 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 96 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_97 : ∃ a b : ℕ, (6 * 97 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 97 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_98 : ∃ a b : ℕ, (6 * 98 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 98 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_99 : ∃ a b : ℕ, (6 * 99 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 99 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_100 : ∃ a b : ℕ, (6 * 100 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 100 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_101 : ∃ a b : ℕ, (6 * 101 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 101 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_102 : ∃ a b : ℕ, (6 * 102 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 102 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_103 : ∃ a b : ℕ, (6 * 103 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 103 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_104 : ∃ a b : ℕ, (6 * 104 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 104 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_105 : ∃ a b : ℕ, (6 * 105 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 105 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_106 : ∃ a b : ℕ, (6 * 106 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 106 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_107 : ∃ a b : ℕ, (6 * 107 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 107 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_108 : ∃ a b : ℕ, (6 * 108 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 108 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_109 : ∃ a b : ℕ, (6 * 109 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 109 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_110 : ∃ a b : ℕ, (6 * 110 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 110 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_111 : ∃ a b : ℕ, (6 * 111 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 111 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_112 : ∃ a b : ℕ, (6 * 112 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 112 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_113 : ∃ a b : ℕ, (6 * 113 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 113 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_114 : ∃ a b : ℕ, (6 * 114 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 114 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_115 : ∃ a b : ℕ, (6 * 115 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 115 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_116 : ∃ a b : ℕ, (6 * 116 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 116 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_117 : ∃ a b : ℕ, (6 * 117 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 117 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_118 : ∃ a b : ℕ, (6 * 118 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 118 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_119 : ∃ a b : ℕ, (6 * 119 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 119 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_120 : ∃ a b : ℕ, (6 * 120 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 120 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_121 : ∃ a b : ℕ, (6 * 121 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 121 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_122 : ∃ a b : ℕ, (6 * 122 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 122 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_123 : ∃ a b : ℕ, (6 * 123 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 123 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_124 : ∃ a b : ℕ, (6 * 124 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 124 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_125 : ∃ a b : ℕ, (6 * 125 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 125 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_126 : ∃ a b : ℕ, (6 * 126 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 126 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_127 : ∃ a b : ℕ, (6 * 127 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 127 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_128 : ∃ a b : ℕ, (6 * 128 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 128 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_129 : ∃ a b : ℕ, (6 * 129 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 129 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_130 : ∃ a b : ℕ, (6 * 130 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 130 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_131 : ∃ a b : ℕ, (6 * 131 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 131 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_132 : ∃ a b : ℕ, (6 * 132 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 132 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_133 : ∃ a b : ℕ, (6 * 133 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 133 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_134 : ∃ a b : ℕ, (6 * 134 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 134 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_135 : ∃ a b : ℕ, (6 * 135 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 135 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_136 : ∃ a b : ℕ, (6 * 136 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 136 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_137 : ∃ a b : ℕ, (6 * 137 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 137 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_138 : ∃ a b : ℕ, (6 * 138 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 138 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_139 : ∃ a b : ℕ, (6 * 139 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 139 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_140 : ∃ a b : ℕ, (6 * 140 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 140 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_141 : ∃ a b : ℕ, (6 * 141 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 141 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_142 : ∃ a b : ℕ, (6 * 142 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 142 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_143 : ∃ a b : ℕ, (6 * 143 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 143 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_144 : ∃ a b : ℕ, (6 * 144 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 144 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_145 : ∃ a b : ℕ, (6 * 145 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 145 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_146 : ∃ a b : ℕ, (6 * 146 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 146 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_147 : ∃ a b : ℕ, (6 * 147 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 147 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_148 : ∃ a b : ℕ, (6 * 148 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 148 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_149 : ∃ a b : ℕ, (6 * 149 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 149 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_150 : ∃ a b : ℕ, (6 * 150 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 150 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_151 : ∃ a b : ℕ, (6 * 151 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 151 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_152 : ∃ a b : ℕ, (6 * 152 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 152 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_153 : ∃ a b : ℕ, (6 * 153 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 153 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_154 : ∃ a b : ℕ, (6 * 154 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 154 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_155 : ∃ a b : ℕ, (6 * 155 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 155 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_156 : ∃ a b : ℕ, (6 * 156 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 156 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_157 : ∃ a b : ℕ, (6 * 157 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 157 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_158 : ∃ a b : ℕ, (6 * 158 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 158 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_159 : ∃ a b : ℕ, (6 * 159 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 159 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_160 : ∃ a b : ℕ, (6 * 160 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 160 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_161 : ∃ a b : ℕ, (6 * 161 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 161 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_162 : ∃ a b : ℕ, (6 * 162 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 162 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_163 : ∃ a b : ℕ, (6 * 163 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 163 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_164 : ∃ a b : ℕ, (6 * 164 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 164 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_165 : ∃ a b : ℕ, (6 * 165 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 165 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_166 : ∃ a b : ℕ, (6 * 166 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 166 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_167 : ∃ a b : ℕ, (6 * 167 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 167 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_168 : ∃ a b : ℕ, (6 * 168 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 168 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_169 : ∃ a b : ℕ, (6 * 169 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 169 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_170 : ∃ a b : ℕ, (6 * 170 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 170 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_171 : ∃ a b : ℕ, (6 * 171 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 171 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_172 : ∃ a b : ℕ, (6 * 172 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 172 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_173 : ∃ a b : ℕ, (6 * 173 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 173 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_174 : ∃ a b : ℕ, (6 * 174 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 174 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_175 : ∃ a b : ℕ, (6 * 175 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 175 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_176 : ∃ a b : ℕ, (6 * 176 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 176 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_177 : ∃ a b : ℕ, (6 * 177 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 177 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_178 : ∃ a b : ℕ, (6 * 178 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 178 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_179 : ∃ a b : ℕ, (6 * 179 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 179 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_180 : ∃ a b : ℕ, (6 * 180 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 180 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_181 : ∃ a b : ℕ, (6 * 181 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 181 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_182 : ∃ a b : ℕ, (6 * 182 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 182 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_183 : ∃ a b : ℕ, (6 * 183 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 183 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_184 : ∃ a b : ℕ, (6 * 184 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 184 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_185 : ∃ a b : ℕ, (6 * 185 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 185 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_186 : ∃ a b : ℕ, (6 * 186 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 186 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_187 : ∃ a b : ℕ, (6 * 187 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 187 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_188 : ∃ a b : ℕ, (6 * 188 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 188 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_189 : ∃ a b : ℕ, (6 * 189 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 189 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_190 : ∃ a b : ℕ, (6 * 190 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 190 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_191 : ∃ a b : ℕ, (6 * 191 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 191 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_192 : ∃ a b : ℕ, (6 * 192 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 192 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_193 : ∃ a b : ℕ, (6 * 193 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 193 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_194 : ∃ a b : ℕ, (6 * 194 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 194 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_195 : ∃ a b : ℕ, (6 * 195 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 195 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_196 : ∃ a b : ℕ, (6 * 196 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 196 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_197 : ∃ a b : ℕ, (6 * 197 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 197 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_198 : ∃ a b : ℕ, (6 * 198 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 198 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_199 : ∃ a b : ℕ, (6 * 199 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 199 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_200 : ∃ a b : ℕ, (6 * 200 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 200 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_block_50_69 (n : ℕ) (hlo : 50 ≤ n) (hhi : n ≤ 69) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_50
  · exact exists_51
  · exact exists_52
  · exact exists_53
  · exact exists_54
  · exact exists_55
  · exact exists_56
  · exact exists_57
  · exact exists_58
  · exact exists_59
  · exact exists_60
  · exact exists_61
  · exact exists_62
  · exact exists_63
  · exact exists_64
  · exact exists_65
  · exact exists_66
  · exact exists_67
  · exact exists_68
  · exact exists_69
private theorem exists_block_70_89 (n : ℕ) (hlo : 70 ≤ n) (hhi : n ≤ 89) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_70
  · exact exists_71
  · exact exists_72
  · exact exists_73
  · exact exists_74
  · exact exists_75
  · exact exists_76
  · exact exists_77
  · exact exists_78
  · exact exists_79
  · exact exists_80
  · exact exists_81
  · exact exists_82
  · exact exists_83
  · exact exists_84
  · exact exists_85
  · exact exists_86
  · exact exists_87
  · exact exists_88
  · exact exists_89
private theorem exists_block_90_109 (n : ℕ) (hlo : 90 ≤ n) (hhi : n ≤ 109) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_90
  · exact exists_91
  · exact exists_92
  · exact exists_93
  · exact exists_94
  · exact exists_95
  · exact exists_96
  · exact exists_97
  · exact exists_98
  · exact exists_99
  · exact exists_100
  · exact exists_101
  · exact exists_102
  · exact exists_103
  · exact exists_104
  · exact exists_105
  · exact exists_106
  · exact exists_107
  · exact exists_108
  · exact exists_109
private theorem exists_block_110_129 (n : ℕ) (hlo : 110 ≤ n) (hhi : n ≤ 129) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_110
  · exact exists_111
  · exact exists_112
  · exact exists_113
  · exact exists_114
  · exact exists_115
  · exact exists_116
  · exact exists_117
  · exact exists_118
  · exact exists_119
  · exact exists_120
  · exact exists_121
  · exact exists_122
  · exact exists_123
  · exact exists_124
  · exact exists_125
  · exact exists_126
  · exact exists_127
  · exact exists_128
  · exact exists_129
private theorem exists_block_130_149 (n : ℕ) (hlo : 130 ≤ n) (hhi : n ≤ 149) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_130
  · exact exists_131
  · exact exists_132
  · exact exists_133
  · exact exists_134
  · exact exists_135
  · exact exists_136
  · exact exists_137
  · exact exists_138
  · exact exists_139
  · exact exists_140
  · exact exists_141
  · exact exists_142
  · exact exists_143
  · exact exists_144
  · exact exists_145
  · exact exists_146
  · exact exists_147
  · exact exists_148
  · exact exists_149
private theorem exists_block_150_169 (n : ℕ) (hlo : 150 ≤ n) (hhi : n ≤ 169) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_150
  · exact exists_151
  · exact exists_152
  · exact exists_153
  · exact exists_154
  · exact exists_155
  · exact exists_156
  · exact exists_157
  · exact exists_158
  · exact exists_159
  · exact exists_160
  · exact exists_161
  · exact exists_162
  · exact exists_163
  · exact exists_164
  · exact exists_165
  · exact exists_166
  · exact exists_167
  · exact exists_168
  · exact exists_169
private theorem exists_block_170_189 (n : ℕ) (hlo : 170 ≤ n) (hhi : n ≤ 189) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_170
  · exact exists_171
  · exact exists_172
  · exact exists_173
  · exact exists_174
  · exact exists_175
  · exact exists_176
  · exact exists_177
  · exact exists_178
  · exact exists_179
  · exact exists_180
  · exact exists_181
  · exact exists_182
  · exact exists_183
  · exact exists_184
  · exact exists_185
  · exact exists_186
  · exact exists_187
  · exact exists_188
  · exact exists_189
private theorem exists_block_190_200 (n : ℕ) (hlo : 190 ≤ n) (hhi : n ≤ 200) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_190
  · exact exists_191
  · exact exists_192
  · exact exists_193
  · exact exists_194
  · exact exists_195
  · exact exists_196
  · exact exists_197
  · exact exists_198
  · exact exists_199
  · exact exists_200

private theorem exists_of_range (n : ℕ) (hn : 49 < n) (hN : n ≤ 200) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  rcases Nat.lt_or_ge n 70 with h70 | h70
  · exact exists_block_50_69 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h70)
  rcases Nat.lt_or_ge n 90 with h90 | h90
  · exact exists_block_70_89 n h70 (Nat.lt_succ_iff.mp h90)
  rcases Nat.lt_or_ge n 110 with h110 | h110
  · exact exists_block_90_109 n h90 (Nat.lt_succ_iff.mp h110)
  rcases Nat.lt_or_ge n 130 with h130 | h130
  · exact exists_block_110_129 n h110 (Nat.lt_succ_iff.mp h130)
  rcases Nat.lt_or_ge n 150 with h150 | h150
  · exact exists_block_130_149 n h130 (Nat.lt_succ_iff.mp h150)
  rcases Nat.lt_or_ge n 170 with h170 | h170
  · exact exists_block_150_169 n h150 (Nat.lt_succ_iff.mp h170)
  rcases Nat.lt_or_ge n 190 with h190 | h190
  · exact exists_block_170_189 n h170 (Nat.lt_succ_iff.mp h190)
  exact exists_block_190_200 n h190 hN

def H1 : Prop :=
  ∀ n : ℕ, 50 ≤ n → n ≤ 200 → ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 200 < n → ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n (by omega) hN

theorem main : H1 → H2 → OMA.R_oeis_a155860_R1_H2_R1.H1 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 200 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a155860_R1_H2_R1_H1_R1
