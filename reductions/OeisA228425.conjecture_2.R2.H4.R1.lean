import OMAReductions.R_OeisA228425_conjecture_2_R2
import Mathlib

/-
  Explicit witnesses for 65 ≤ n ≤ 214 of H4 of OeisA228425.conjecture_2.R2.
  The leftover is the same statement for n > 214.
-/

namespace OMA.R_OeisA228425_conjecture_2_R2_H4_R1

private theorem exists_65 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 65 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨12, 53, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_66 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 66 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨14, 52, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_67 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 67 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨1, 66, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_68 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 68 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨6, 62, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_69 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 69 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨1, 68, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_70 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 70 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨26, 44, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_71 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 71 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨28, 43, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_72 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 72 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨7, 65, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_73 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 73 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨4, 69, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_74 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 74 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨22, 52, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_75 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 75 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨16, 59, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_76 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 76 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨2, 74, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_77 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 77 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨9, 68, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_78 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 78 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨31, 47, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_79 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 79 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨5, 74, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_80 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 80 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨43, 37, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_81 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 81 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨5, 76, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_82 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 82 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨6, 76, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_83 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 83 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨1, 82, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_84 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 84 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨19, 65, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_85 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 85 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨12, 73, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_86 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 86 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨3, 83, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_87 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 87 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨1, 86, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_88 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 88 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨6, 82, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_89 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 89 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨1, 88, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_90 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 90 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨19, 71, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_91 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 91 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨20, 71, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_92 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 92 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨3, 89, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_93 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 93 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨28, 65, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_94 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 94 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨14, 80, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_95 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 95 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨4, 91, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_96 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 96 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨2, 94, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_97 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 97 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨9, 88, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_98 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 98 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨3, 95, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_99 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 99 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨1, 98, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_100 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 100 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨3, 97, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_101 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 101 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨1, 100, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_102 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 102 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨7, 95, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_103 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 103 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨1, 102, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_104 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 104 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨6, 98, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_105 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 105 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨4, 101, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_106 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 106 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨3, 103, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_107 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 107 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨1, 106, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_108 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 108 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨14, 94, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_109 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 109 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨4, 105, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_110 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 110 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨3, 107, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_111 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 111 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨1, 110, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_112 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 112 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨6, 106, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_113 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 113 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨4, 109, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_114 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 114 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨2, 112, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_115 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 115 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨4, 111, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_116 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 116 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨15, 101, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_117 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 117 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨1, 116, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_118 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 118 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨3, 115, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_119 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 119 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨40, 79, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_120 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 120 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨7, 113, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_121 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 121 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨12, 109, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_122 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 122 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨7, 115, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_123 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 123 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨4, 119, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_124 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 124 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨2, 122, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_125 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 125 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨33, 92, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_126 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 126 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨11, 115, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_127 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 127 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨1, 126, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_128 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 128 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨10, 118, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_129 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 129 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨1, 128, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_130 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 130 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨6, 124, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_131 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 131 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨1, 130, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_132 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 132 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨7, 125, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_133 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 133 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨4, 129, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_134 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 134 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨39, 95, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_135 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 135 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨8, 127, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_136 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 136 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨11, 125, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_137 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 137 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨12, 125, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_138 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 138 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨11, 127, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_139 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 139 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨1, 138, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_140 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 140 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨6, 134, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_141 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 141 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨1, 140, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_142 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 142 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨3, 139, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_143 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 143 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨1, 142, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_144 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 144 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨2, 142, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_145 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 145 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨1, 144, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_146 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 146 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨3, 143, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_147 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 147 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨41, 106, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_148 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 148 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨14, 134, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_149 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 149 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨4, 145, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_150 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 150 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨14, 136, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_151 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 151 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨13, 138, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_152 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 152 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨6, 146, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_153 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 153 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨5, 148, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_154 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 154 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨6, 148, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_155 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 155 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨4, 151, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_156 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 156 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨22, 134, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_157 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 157 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨9, 148, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_158 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 158 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨10, 148, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_159 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 159 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨32, 127, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_160 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 160 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨19, 141, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_161 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 161 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨9, 152, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_162 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 162 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨22, 140, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_163 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 163 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨1, 162, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_164 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 164 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨6, 158, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_165 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 165 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨1, 164, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_166 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 166 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨3, 163, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_167 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 167 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨1, 166, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_168 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 168 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨10, 158, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_169 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 169 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨4, 165, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_170 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 170 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨6, 164, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_171 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 171 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨8, 163, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_172 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 172 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨19, 153, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_173 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 173 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨1, 172, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_174 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 174 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨2, 172, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_175 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 175 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨4, 171, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_176 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 176 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨19, 157, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_177 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 177 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨1, 176, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_178 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 178 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨11, 167, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_179 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 179 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨16, 163, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_180 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 180 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨2, 178, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_181 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 181 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨1, 180, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_182 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 182 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨3, 179, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_183 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 183 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨25, 158, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_184 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 184 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨6, 178, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_185 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 185 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨4, 181, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_186 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 186 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨7, 179, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_187 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 187 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨16, 171, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_188 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 188 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨10, 178, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_189 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 189 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨17, 172, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_190 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 190 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨3, 187, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_191 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 191 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨13, 178, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_192 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 192 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨34, 158, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_193 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 193 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨5, 188, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_194 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 194 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨27, 167, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_195 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 195 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨37, 158, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_196 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 196 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨10, 186, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_197 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 197 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨4, 193, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_198 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 198 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨19, 179, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_199 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 199 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨1, 198, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_200 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 200 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨22, 178, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_201 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 201 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨1, 200, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_202 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 202 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨22, 180, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_203 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 203 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨48, 155, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_204 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 204 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨7, 197, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_205 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 205 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨16, 189, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_206 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 206 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨15, 191, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_207 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 207 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨4, 203, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_208 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 208 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨3, 205, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_209 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 209 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨9, 200, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_210 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 210 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨19, 191, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_211 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 211 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨1, 210, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_212 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 212 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨3, 209, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_213 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 213 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨8, 205, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_214 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 214 ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) :=
  ⟨7, 207, by norm_num, by norm_num, by norm_num, by unfold Nat.polygonalNumber; norm_num⟩
private theorem exists_block_65_84 (n : ℕ) (hlo : 65 ≤ n) (hhi : n ≤ 84) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) := by
  interval_cases n
  · exact exists_65
  · exact exists_66
  · exact exists_67
  · exact exists_68
  · exact exists_69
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
private theorem exists_block_85_104 (n : ℕ) (hlo : 85 ≤ n) (hhi : n ≤ 104) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) := by
  interval_cases n
  · exact exists_85
  · exact exists_86
  · exact exists_87
  · exact exists_88
  · exact exists_89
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
private theorem exists_block_105_124 (n : ℕ) (hlo : 105 ≤ n) (hhi : n ≤ 124) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) := by
  interval_cases n
  · exact exists_105
  · exact exists_106
  · exact exists_107
  · exact exists_108
  · exact exists_109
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
private theorem exists_block_125_144 (n : ℕ) (hlo : 125 ≤ n) (hhi : n ≤ 144) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) := by
  interval_cases n
  · exact exists_125
  · exact exists_126
  · exact exists_127
  · exact exists_128
  · exact exists_129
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
private theorem exists_block_145_164 (n : ℕ) (hlo : 145 ≤ n) (hhi : n ≤ 164) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) := by
  interval_cases n
  · exact exists_145
  · exact exists_146
  · exact exists_147
  · exact exists_148
  · exact exists_149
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
private theorem exists_block_165_184 (n : ℕ) (hlo : 165 ≤ n) (hhi : n ≤ 184) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) := by
  interval_cases n
  · exact exists_165
  · exact exists_166
  · exact exists_167
  · exact exists_168
  · exact exists_169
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
private theorem exists_block_185_204 (n : ℕ) (hlo : 185 ≤ n) (hhi : n ≤ 204) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) := by
  interval_cases n
  · exact exists_185
  · exact exists_186
  · exact exists_187
  · exact exists_188
  · exact exists_189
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
  · exact exists_201
  · exact exists_202
  · exact exists_203
  · exact exists_204
private theorem exists_block_205_214 (n : ℕ) (hlo : 205 ≤ n) (hhi : n ≤ 214) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) := by
  interval_cases n
  · exact exists_205
  · exact exists_206
  · exact exists_207
  · exact exists_208
  · exact exists_209
  · exact exists_210
  · exact exists_211
  · exact exists_212
  · exact exists_213
  · exact exists_214

private theorem exists_of_range (n : ℕ) (hlo : 65 ≤ n) (hN : n ≤ 214) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y) := by
  rcases Nat.lt_or_ge n 85 with h85 | h85
  · exact exists_block_65_84 n hlo (Nat.lt_succ_iff.mp h85)
  rcases Nat.lt_or_ge n 105 with h105 | h105
  · exact exists_block_85_104 n h85 (Nat.lt_succ_iff.mp h105)
  rcases Nat.lt_or_ge n 125 with h125 | h125
  · exact exists_block_105_124 n h105 (Nat.lt_succ_iff.mp h125)
  rcases Nat.lt_or_ge n 145 with h145 | h145
  · exact exists_block_125_144 n h125 (Nat.lt_succ_iff.mp h145)
  rcases Nat.lt_or_ge n 165 with h165 | h165
  · exact exists_block_145_164 n h145 (Nat.lt_succ_iff.mp h165)
  rcases Nat.lt_or_ge n 185 with h185 | h185
  · exact exists_block_165_184 n h165 (Nat.lt_succ_iff.mp h185)
  rcases Nat.lt_or_ge n 205 with h205 | h205
  · exact exists_block_185_204 n h185 (Nat.lt_succ_iff.mp h205)
  exact exists_block_205_214 n h205 hN

def H1 : Prop :=
  ∀ n : ℕ, 64 < n → n ≤ 214 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y)

def H2 : Prop :=
  ∀ n : ℕ, 214 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n (by omega) hN

theorem main : H1 → H2 → OMA.R_OeisA228425_conjecture_2_R2.H4 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 214 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_OeisA228425_conjecture_2_R2_H4_R1
