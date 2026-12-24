import OMAReductions.R_OeisA234246_conjecture_6_R2_H2_R1
import Mathlib


/-
  Every n with 100 < n ≤ 250 satisfies the leftover claim H1 of OeisA234246.conjecture_6.R2.H2.R1, by explicit witnesses.
  The leftover is every n > 250.
-/

namespace OMA.R_OeisA234246_conjecture_6_R2_H2_R1_H1_R1

private theorem exists_101 (ho : Odd 101) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 101 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨57, 11, 1, 7, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_102 (ho : Odd 102) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 102 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_103 (ho : Odd 103) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 103 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨77, 13, 0, 8, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_104 (ho : Odd 104) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 104 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_105 (ho : Odd 105) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 105 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨79, 13, 0, 9, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_106 (ho : Odd 106) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 106 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_107 (ho : Odd 107) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 107 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨57, 25, 0, 7, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_108 (ho : Odd 108) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 108 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_109 (ho : Odd 109) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 109 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨75, 17, 0, 7, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_110 (ho : Odd 110) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 110 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_111 (ho : Odd 111) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 111 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨73, 19, 0, 9, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_112 (ho : Odd 112) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 112 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_113 (ho : Odd 113) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 113 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨83, 15, 0, 9, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_114 (ho : Odd 114) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 114 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_115 (ho : Odd 115) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 115 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨109, 3, 0, 10, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_116 (ho : Odd 116) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 116 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_117 (ho : Odd 117) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 117 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨107, 5, 0, 10, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_118 (ho : Odd 118) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 118 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_119 (ho : Odd 119) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 119 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨93, 13, 0, 8, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_120 (ho : Odd 120) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 120 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_121 (ho : Odd 121) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 121 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨115, 3, 0, 9, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_122 (ho : Odd 122) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 122 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_123 (ho : Odd 123) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 123 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨101, 11, 0, 10, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_124 (ho : Odd 124) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 124 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_125 (ho : Odd 125) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 125 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨99, 13, 0, 8, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_126 (ho : Odd 126) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 126 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_127 (ho : Odd 127) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 127 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨73, 27, 0, 9, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_128 (ho : Odd 128) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 128 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_129 (ho : Odd 129) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 129 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨91, 19, 0, 9, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_130 (ho : Odd 130) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 130 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_131 (ho : Odd 131) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 131 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨57, 37, 0, 8, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_132 (ho : Odd 132) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 132 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_133 (ho : Odd 133) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 133 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨103, 15, 0, 10, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_134 (ho : Odd 134) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 134 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_135 (ho : Odd 135) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 135 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨105, 15, 0, 7, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_136 (ho : Odd 136) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 136 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_137 (ho : Odd 137) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 137 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨131, 3, 0, 11, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_138 (ho : Odd 138) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 138 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_139 (ho : Odd 139) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 139 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨133, 3, 0, 10, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_140 (ho : Odd 140) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 140 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_141 (ho : Odd 141) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 141 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨127, 7, 0, 11, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_142 (ho : Odd 142) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 142 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_143 (ho : Odd 143) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 143 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨129, 7, 0, 9, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_144 (ho : Odd 144) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 144 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_145 (ho : Odd 145) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 145 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨127, 9, 0, 11, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_146 (ho : Odd 146) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 146 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_147 (ho : Odd 147) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 147 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨129, 9, 0, 9, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_148 (ho : Odd 148) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 148 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_149 (ho : Odd 149) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 149 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨111, 19, 0, 9, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_150 (ho : Odd 150) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 150 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_151 (ho : Odd 151) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 151 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨65, 43, 0, 9, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_152 (ho : Odd 152) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 152 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_153 (ho : Odd 153) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 153 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨71, 41, 0, 10, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_154 (ho : Odd 154) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 154 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_155 (ho : Odd 155) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 155 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨117, 19, 0, 9, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_156 (ho : Odd 156) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 156 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_157 (ho : Odd 157) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 157 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨67, 45, 0, 9, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_158 (ho : Odd 158) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 158 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_159 (ho : Odd 159) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 159 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨33, 63, 0, 7, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_160 (ho : Odd 160) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 160 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_161 (ho : Odd 161) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 161 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨147, 7, 0, 9, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_162 (ho : Odd 162) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 162 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_163 (ho : Odd 163) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 163 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨113, 25, 0, 11, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_164 (ho : Odd 164) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 164 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_165 (ho : Odd 165) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 165 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨151, 7, 0, 12, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_166 (ho : Odd 166) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 166 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_167 (ho : Odd 167) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 167 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨121, 23, 0, 11, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_168 (ho : Odd 168) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 168 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_169 (ho : Odd 169) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 169 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨151, 9, 0, 12, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_170 (ho : Odd 170) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 170 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_171 (ho : Odd 171) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 171 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨117, 27, 0, 9, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_172 (ho : Odd 172) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 172 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_173 (ho : Odd 173) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 173 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨159, 7, 0, 10, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_174 (ho : Odd 174) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 174 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_175 (ho : Odd 175) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 175 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨105, 35, 0, 8, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_176 (ho : Odd 176) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 176 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_177 (ho : Odd 177) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 177 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨171, 3, 0, 10, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_178 (ho : Odd 178) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 178 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_179 (ho : Odd 179) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 179 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨149, 15, 0, 12, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_180 (ho : Odd 180) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 180 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_181 (ho : Odd 181) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 181 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨155, 13, 0, 11, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_182 (ho : Odd 182) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 182 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_183 (ho : Odd 183) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 183 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨105, 39, 0, 8, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_184 (ho : Odd 184) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 184 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_185 (ho : Odd 185) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 185 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨143, 21, 0, 11, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_186 (ho : Odd 186) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 186 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_187 (ho : Odd 187) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 187 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨181, 3, 0, 13, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_188 (ho : Odd 188) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 188 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_189 (ho : Odd 189) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 189 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨179, 5, 0, 13, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_190 (ho : Odd 190) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 190 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_191 (ho : Odd 191) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 191 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨105, 43, 0, 9, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_192 (ho : Odd 192) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 192 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_193 (ho : Odd 193) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 193 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨139, 27, 0, 12, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_194 (ho : Odd 194) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 194 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_195 (ho : Odd 195) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 195 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨189, 3, 0, 10, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_196 (ho : Odd 196) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 196 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_197 (ho : Odd 197) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 197 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨155, 21, 0, 11, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_198 (ho : Odd 198) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 198 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_199 (ho : Odd 199) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 199 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨109, 45, 0, 11, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_200 (ho : Odd 200) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 200 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_201 (ho : Odd 201) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 201 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨175, 13, 0, 11, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_202 (ho : Odd 202) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 202 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_203 (ho : Odd 203) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 203 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨137, 33, 0, 12, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_204 (ho : Odd 204) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 204 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_205 (ho : Odd 205) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 205 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨67, 69, 0, 10, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_206 (ho : Odd 206) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 206 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_207 (ho : Odd 207) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 207 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨81, 63, 0, 9, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_208 (ho : Odd 208) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 208 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_209 (ho : Odd 209) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 209 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨183, 13, 0, 11, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_210 (ho : Odd 210) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 210 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_211 (ho : Odd 211) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 211 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨185, 13, 0, 12, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_212 (ho : Odd 212) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 212 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_213 (ho : Odd 213) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 213 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨163, 25, 0, 13, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_214 (ho : Odd 214) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 214 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_215 (ho : Odd 215) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 215 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨209, 3, 0, 13, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_216 (ho : Odd 216) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 216 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_217 (ho : Odd 217) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 217 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨175, 21, 0, 11, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_218 (ho : Odd 218) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 218 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_219 (ho : Odd 219) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 219 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨97, 61, 0, 12, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_220 (ho : Odd 220) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 220 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_221 (ho : Odd 221) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 221 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨71, 75, 0, 10, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_222 (ho : Odd 222) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 222 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_223 (ho : Odd 223) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 223 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨217, 3, 0, 13, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_224 (ho : Odd 224) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 224 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_225 (ho : Odd 225) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 225 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨199, 13, 0, 14, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_226 (ho : Odd 226) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 226 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_227 (ho : Odd 227) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 227 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨185, 21, 0, 12, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_228 (ho : Odd 228) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 228 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_229 (ho : Odd 229) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 229 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨163, 33, 0, 13, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_230 (ho : Odd 230) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 230 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_231 (ho : Odd 231) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 231 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨193, 19, 0, 14, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_232 (ho : Odd 232) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 232 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_233 (ho : Odd 233) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 233 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨187, 23, 0, 13, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_234 (ho : Odd 234) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 234 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_235 (ho : Odd 235) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 235 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨199, 9, 1, 14, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_236 (ho : Odd 236) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 236 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_237 (ho : Odd 237) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 237 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨131, 53, 0, 13, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_238 (ho : Odd 238) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 238 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_239 (ho : Odd 239) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 239 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨161, 39, 0, 12, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_240 (ho : Odd 240) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 240 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_241 (ho : Odd 241) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 241 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨199, 21, 0, 14, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_242 (ho : Odd 242) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 242 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_243 (ho : Odd 243) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 243 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨181, 31, 0, 14, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_244 (ho : Odd 244) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 244 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_245 (ho : Odd 245) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 245 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨239, 3, 0, 15, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_246 (ho : Odd 246) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 246 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_247 (ho : Odd 247) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 247 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨213, 17, 0, 12, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_248 (ho : Odd 248) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 248 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_249 (ho : Odd 249) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 249 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  ⟨175, 37, 0, 12, by set_option maxRecDepth 100000 in decide, by set_option maxRecDepth 100000 in decide, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_250 (ho : Odd 250) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = 250 ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) :=
  absurd ho (by set_option maxRecDepth 100000 in decide)
private theorem exists_block_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120) (ho : Odd n) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = n ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) := by
  interval_cases n
  · exact exists_101 ho
  · exact exists_102 ho
  · exact exists_103 ho
  · exact exists_104 ho
  · exact exists_105 ho
  · exact exists_106 ho
  · exact exists_107 ho
  · exact exists_108 ho
  · exact exists_109 ho
  · exact exists_110 ho
  · exact exists_111 ho
  · exact exists_112 ho
  · exact exists_113 ho
  · exact exists_114 ho
  · exact exists_115 ho
  · exact exists_116 ho
  · exact exists_117 ho
  · exact exists_118 ho
  · exact exists_119 ho
  · exact exists_120 ho
private theorem exists_block_121_140 (n : ℕ) (hlo : 121 ≤ n) (hhi : n ≤ 140) (ho : Odd n) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = n ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) := by
  interval_cases n
  · exact exists_121 ho
  · exact exists_122 ho
  · exact exists_123 ho
  · exact exists_124 ho
  · exact exists_125 ho
  · exact exists_126 ho
  · exact exists_127 ho
  · exact exists_128 ho
  · exact exists_129 ho
  · exact exists_130 ho
  · exact exists_131 ho
  · exact exists_132 ho
  · exact exists_133 ho
  · exact exists_134 ho
  · exact exists_135 ho
  · exact exists_136 ho
  · exact exists_137 ho
  · exact exists_138 ho
  · exact exists_139 ho
  · exact exists_140 ho
private theorem exists_block_141_160 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 160) (ho : Odd n) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = n ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) := by
  interval_cases n
  · exact exists_141 ho
  · exact exists_142 ho
  · exact exists_143 ho
  · exact exists_144 ho
  · exact exists_145 ho
  · exact exists_146 ho
  · exact exists_147 ho
  · exact exists_148 ho
  · exact exists_149 ho
  · exact exists_150 ho
  · exact exists_151 ho
  · exact exists_152 ho
  · exact exists_153 ho
  · exact exists_154 ho
  · exact exists_155 ho
  · exact exists_156 ho
  · exact exists_157 ho
  · exact exists_158 ho
  · exact exists_159 ho
  · exact exists_160 ho
private theorem exists_block_161_180 (n : ℕ) (hlo : 161 ≤ n) (hhi : n ≤ 180) (ho : Odd n) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = n ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) := by
  interval_cases n
  · exact exists_161 ho
  · exact exists_162 ho
  · exact exists_163 ho
  · exact exists_164 ho
  · exact exists_165 ho
  · exact exists_166 ho
  · exact exists_167 ho
  · exact exists_168 ho
  · exact exists_169 ho
  · exact exists_170 ho
  · exact exists_171 ho
  · exact exists_172 ho
  · exact exists_173 ho
  · exact exists_174 ho
  · exact exists_175 ho
  · exact exists_176 ho
  · exact exists_177 ho
  · exact exists_178 ho
  · exact exists_179 ho
  · exact exists_180 ho
private theorem exists_block_181_200 (n : ℕ) (hlo : 181 ≤ n) (hhi : n ≤ 200) (ho : Odd n) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = n ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) := by
  interval_cases n
  · exact exists_181 ho
  · exact exists_182 ho
  · exact exists_183 ho
  · exact exists_184 ho
  · exact exists_185 ho
  · exact exists_186 ho
  · exact exists_187 ho
  · exact exists_188 ho
  · exact exists_189 ho
  · exact exists_190 ho
  · exact exists_191 ho
  · exact exists_192 ho
  · exact exists_193 ho
  · exact exists_194 ho
  · exact exists_195 ho
  · exact exists_196 ho
  · exact exists_197 ho
  · exact exists_198 ho
  · exact exists_199 ho
  · exact exists_200 ho
private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) (ho : Odd n) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = n ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) := by
  interval_cases n
  · exact exists_201 ho
  · exact exists_202 ho
  · exact exists_203 ho
  · exact exists_204 ho
  · exact exists_205 ho
  · exact exists_206 ho
  · exact exists_207 ho
  · exact exists_208 ho
  · exact exists_209 ho
  · exact exists_210 ho
  · exact exists_211 ho
  · exact exists_212 ho
  · exact exists_213 ho
  · exact exists_214 ho
  · exact exists_215 ho
  · exact exists_216 ho
  · exact exists_217 ho
  · exact exists_218 ho
  · exact exists_219 ho
  · exact exists_220 ho
private theorem exists_block_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240) (ho : Odd n) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = n ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) := by
  interval_cases n
  · exact exists_221 ho
  · exact exists_222 ho
  · exact exists_223 ho
  · exact exists_224 ho
  · exact exists_225 ho
  · exact exists_226 ho
  · exact exists_227 ho
  · exact exists_228 ho
  · exact exists_229 ho
  · exact exists_230 ho
  · exact exists_231 ho
  · exact exists_232 ho
  · exact exists_233 ho
  · exact exists_234 ho
  · exact exists_235 ho
  · exact exists_236 ho
  · exact exists_237 ho
  · exact exists_238 ho
  · exact exists_239 ho
  · exact exists_240 ho
private theorem exists_block_241_250 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 250) (ho : Odd n) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = n ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) := by
  interval_cases n
  · exact exists_241 ho
  · exact exists_242 ho
  · exact exists_243 ho
  · exact exists_244 ho
  · exact exists_245 ho
  · exact exists_246 ho
  · exact exists_247 ho
  · exact exists_248 ho
  · exact exists_249 ho
  · exact exists_250 ho

private theorem exists_of_range (n : ℕ) (hn : 100 < n) (hN : n ≤ 250) (ho : Odd n) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = n ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1) := by
  rcases Nat.lt_or_ge n 121 with h121 | h121
  · exact exists_block_101_120 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h121) ho
  rcases Nat.lt_or_ge n 141 with h141 | h141
  · exact exists_block_121_140 n h121 (Nat.lt_succ_iff.mp h141) ho
  rcases Nat.lt_or_ge n 161 with h161 | h161
  · exact exists_block_141_160 n h141 (Nat.lt_succ_iff.mp h161) ho
  rcases Nat.lt_or_ge n 181 with h181 | h181
  · exact exists_block_161_180 n h161 (Nat.lt_succ_iff.mp h181) ho
  rcases Nat.lt_or_ge n 201 with h201 | h201
  · exact exists_block_181_200 n h181 (Nat.lt_succ_iff.mp h201) ho
  rcases Nat.lt_or_ge n 221 with h221 | h221
  · exact exists_block_201_220 n h201 (Nat.lt_succ_iff.mp h221) ho
  rcases Nat.lt_or_ge n 241 with h241 | h241
  · exact exists_block_221_240 n h221 (Nat.lt_succ_iff.mp h241) ho
  exact exists_block_241_250 n h241 hN ho

def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 250 → Odd n →
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = n ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1)

def H2 : Prop :=
  ∀ n : ℕ, 250 < n → Odd n →
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧
      a + 2 ^ (e + 1) * b = n ∧
      a.totient + 2 ^ e * b.totient = m * (m + 1)

theorem H1_holds : H1 := by
  intro n hn hN ho
  exact exists_of_range n hn hN ho

theorem main : H1 → H2 → OMA.R_OeisA234246_conjecture_6_R2_H2_R1.H1 := by
  intro h1 h2 n hn ho
  rcases Nat.lt_or_ge 250 n with h | h
  · exact h2 n h ho
  · exact h1 n hn h ho

end OMA.R_OeisA234246_conjecture_6_R2_H2_R1_H1_R1
