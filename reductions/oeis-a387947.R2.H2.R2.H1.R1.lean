import OMAReductions.R_oeis_a387947_R2_H2_R2
import Mathlib

/-
  Explicit witnesses for primes p with 51 ≤ p ≤ 550 of H1 of oeis-a387947.R2.H2.R2.
  The leftover is the same statement for primes p > 550.
-/

namespace OMA.R_oeis_a387947_R2_H2_R2_H1_R1

private theorem exists_51 (hp : Nat.Prime 51) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 51 + 2 :=
  absurd hp (by norm_num)
private theorem exists_52 (hp : Nat.Prime 52) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 52 + 2 :=
  absurd hp (by norm_num)
private theorem exists_53 (hp : Nat.Prime 53) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 53 + 2 :=
  ⟨103, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (hp : Nat.Prime 54) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 54 + 2 :=
  absurd hp (by norm_num)
private theorem exists_55 (hp : Nat.Prime 55) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 55 + 2 :=
  absurd hp (by norm_num)
private theorem exists_56 (hp : Nat.Prime 56) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 56 + 2 :=
  absurd hp (by norm_num)
private theorem exists_57 (hp : Nat.Prime 57) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 57 + 2 :=
  absurd hp (by norm_num)
private theorem exists_58 (hp : Nat.Prime 58) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 58 + 2 :=
  absurd hp (by norm_num)
private theorem exists_59 (hp : Nat.Prime 59) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 59 + 2 :=
  ⟨113, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (hp : Nat.Prime 60) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 60 + 2 :=
  absurd hp (by norm_num)
private theorem exists_61 (hp : Nat.Prime 61) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 61 + 2 :=
  ⟨113, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (hp : Nat.Prime 62) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 62 + 2 :=
  absurd hp (by norm_num)
private theorem exists_63 (hp : Nat.Prime 63) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 63 + 2 :=
  absurd hp (by norm_num)
private theorem exists_64 (hp : Nat.Prime 64) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 64 + 2 :=
  absurd hp (by norm_num)
private theorem exists_65 (hp : Nat.Prime 65) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 65 + 2 :=
  absurd hp (by norm_num)
private theorem exists_66 (hp : Nat.Prime 66) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 66 + 2 :=
  absurd hp (by norm_num)
private theorem exists_67 (hp : Nat.Prime 67) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 67 + 2 :=
  ⟨131, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (hp : Nat.Prime 68) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 68 + 2 :=
  absurd hp (by norm_num)
private theorem exists_69 (hp : Nat.Prime 69) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 69 + 2 :=
  absurd hp (by norm_num)
private theorem exists_70 (hp : Nat.Prime 70) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 70 + 2 :=
  absurd hp (by norm_num)
private theorem exists_71 (hp : Nat.Prime 71) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 71 + 2 :=
  ⟨139, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (hp : Nat.Prime 72) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 72 + 2 :=
  absurd hp (by norm_num)
private theorem exists_73 (hp : Nat.Prime 73) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 73 + 2 :=
  ⟨137, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (hp : Nat.Prime 74) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 74 + 2 :=
  absurd hp (by norm_num)
private theorem exists_75 (hp : Nat.Prime 75) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 75 + 2 :=
  absurd hp (by norm_num)
private theorem exists_76 (hp : Nat.Prime 76) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 76 + 2 :=
  absurd hp (by norm_num)
private theorem exists_77 (hp : Nat.Prime 77) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 77 + 2 :=
  absurd hp (by norm_num)
private theorem exists_78 (hp : Nat.Prime 78) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 78 + 2 :=
  absurd hp (by norm_num)
private theorem exists_79 (hp : Nat.Prime 79) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 79 + 2 :=
  ⟨157, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (hp : Nat.Prime 80) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 80 + 2 :=
  absurd hp (by norm_num)
private theorem exists_81 (hp : Nat.Prime 81) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 81 + 2 :=
  absurd hp (by norm_num)
private theorem exists_82 (hp : Nat.Prime 82) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 82 + 2 :=
  absurd hp (by norm_num)
private theorem exists_83 (hp : Nat.Prime 83) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 83 + 2 :=
  ⟨163, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (hp : Nat.Prime 84) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 84 + 2 :=
  absurd hp (by norm_num)
private theorem exists_85 (hp : Nat.Prime 85) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 85 + 2 :=
  absurd hp (by norm_num)
private theorem exists_86 (hp : Nat.Prime 86) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 86 + 2 :=
  absurd hp (by norm_num)
private theorem exists_87 (hp : Nat.Prime 87) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 87 + 2 :=
  absurd hp (by norm_num)
private theorem exists_88 (hp : Nat.Prime 88) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 88 + 2 :=
  absurd hp (by norm_num)
private theorem exists_89 (hp : Nat.Prime 89) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 89 + 2 :=
  ⟨173, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (hp : Nat.Prime 90) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 90 + 2 :=
  absurd hp (by norm_num)
private theorem exists_91 (hp : Nat.Prime 91) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 91 + 2 :=
  absurd hp (by norm_num)
private theorem exists_92 (hp : Nat.Prime 92) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 92 + 2 :=
  absurd hp (by norm_num)
private theorem exists_93 (hp : Nat.Prime 93) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 93 + 2 :=
  absurd hp (by norm_num)
private theorem exists_94 (hp : Nat.Prime 94) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 94 + 2 :=
  absurd hp (by norm_num)
private theorem exists_95 (hp : Nat.Prime 95) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 95 + 2 :=
  absurd hp (by norm_num)
private theorem exists_96 (hp : Nat.Prime 96) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 96 + 2 :=
  absurd hp (by norm_num)
private theorem exists_97 (hp : Nat.Prime 97) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 97 + 2 :=
  ⟨193, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (hp : Nat.Prime 98) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 98 + 2 :=
  absurd hp (by norm_num)
private theorem exists_99 (hp : Nat.Prime 99) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 99 + 2 :=
  absurd hp (by norm_num)
private theorem exists_100 (hp : Nat.Prime 100) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 100 + 2 :=
  absurd hp (by norm_num)
private theorem exists_101 (hp : Nat.Prime 101) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 101 + 2 :=
  ⟨199, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (hp : Nat.Prime 102) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 102 + 2 :=
  absurd hp (by norm_num)
private theorem exists_103 (hp : Nat.Prime 103) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 103 + 2 :=
  ⟨197, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (hp : Nat.Prime 104) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 104 + 2 :=
  absurd hp (by norm_num)
private theorem exists_105 (hp : Nat.Prime 105) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 105 + 2 :=
  absurd hp (by norm_num)
private theorem exists_106 (hp : Nat.Prime 106) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 106 + 2 :=
  absurd hp (by norm_num)
private theorem exists_107 (hp : Nat.Prime 107) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 107 + 2 :=
  ⟨211, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (hp : Nat.Prime 108) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 108 + 2 :=
  absurd hp (by norm_num)
private theorem exists_109 (hp : Nat.Prime 109) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 109 + 2 :=
  ⟨197, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hp : Nat.Prime 110) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 110 + 2 :=
  absurd hp (by norm_num)
private theorem exists_111 (hp : Nat.Prime 111) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 111 + 2 :=
  absurd hp (by norm_num)
private theorem exists_112 (hp : Nat.Prime 112) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 112 + 2 :=
  absurd hp (by norm_num)
private theorem exists_113 (hp : Nat.Prime 113) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 113 + 2 :=
  ⟨223, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (hp : Nat.Prime 114) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 114 + 2 :=
  absurd hp (by norm_num)
private theorem exists_115 (hp : Nat.Prime 115) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 115 + 2 :=
  absurd hp (by norm_num)
private theorem exists_116 (hp : Nat.Prime 116) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 116 + 2 :=
  absurd hp (by norm_num)
private theorem exists_117 (hp : Nat.Prime 117) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 117 + 2 :=
  absurd hp (by norm_num)
private theorem exists_118 (hp : Nat.Prime 118) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 118 + 2 :=
  absurd hp (by norm_num)
private theorem exists_119 (hp : Nat.Prime 119) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 119 + 2 :=
  absurd hp (by norm_num)
private theorem exists_120 (hp : Nat.Prime 120) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 120 + 2 :=
  absurd hp (by norm_num)
private theorem exists_121 (hp : Nat.Prime 121) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 121 + 2 :=
  absurd hp (by norm_num)
private theorem exists_122 (hp : Nat.Prime 122) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 122 + 2 :=
  absurd hp (by norm_num)
private theorem exists_123 (hp : Nat.Prime 123) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 123 + 2 :=
  absurd hp (by norm_num)
private theorem exists_124 (hp : Nat.Prime 124) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 124 + 2 :=
  absurd hp (by norm_num)
private theorem exists_125 (hp : Nat.Prime 125) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 125 + 2 :=
  absurd hp (by norm_num)
private theorem exists_126 (hp : Nat.Prime 126) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 126 + 2 :=
  absurd hp (by norm_num)
private theorem exists_127 (hp : Nat.Prime 127) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 127 + 2 :=
  ⟨251, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (hp : Nat.Prime 128) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 128 + 2 :=
  absurd hp (by norm_num)
private theorem exists_129 (hp : Nat.Prime 129) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 129 + 2 :=
  absurd hp (by norm_num)
private theorem exists_130 (hp : Nat.Prime 130) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 130 + 2 :=
  absurd hp (by norm_num)
private theorem exists_131 (hp : Nat.Prime 131) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 131 + 2 :=
  ⟨257, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hp : Nat.Prime 132) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 132 + 2 :=
  absurd hp (by norm_num)
private theorem exists_133 (hp : Nat.Prime 133) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 133 + 2 :=
  absurd hp (by norm_num)
private theorem exists_134 (hp : Nat.Prime 134) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 134 + 2 :=
  absurd hp (by norm_num)
private theorem exists_135 (hp : Nat.Prime 135) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 135 + 2 :=
  absurd hp (by norm_num)
private theorem exists_136 (hp : Nat.Prime 136) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 136 + 2 :=
  absurd hp (by norm_num)
private theorem exists_137 (hp : Nat.Prime 137) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 137 + 2 :=
  ⟨271, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (hp : Nat.Prime 138) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 138 + 2 :=
  absurd hp (by norm_num)
private theorem exists_139 (hp : Nat.Prime 139) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 139 + 2 :=
  ⟨277, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hp : Nat.Prime 140) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 140 + 2 :=
  absurd hp (by norm_num)
private theorem exists_141 (hp : Nat.Prime 141) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 141 + 2 :=
  absurd hp (by norm_num)
private theorem exists_142 (hp : Nat.Prime 142) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 142 + 2 :=
  absurd hp (by norm_num)
private theorem exists_143 (hp : Nat.Prime 143) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 143 + 2 :=
  absurd hp (by norm_num)
private theorem exists_144 (hp : Nat.Prime 144) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 144 + 2 :=
  absurd hp (by norm_num)
private theorem exists_145 (hp : Nat.Prime 145) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 145 + 2 :=
  absurd hp (by norm_num)
private theorem exists_146 (hp : Nat.Prime 146) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 146 + 2 :=
  absurd hp (by norm_num)
private theorem exists_147 (hp : Nat.Prime 147) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 147 + 2 :=
  absurd hp (by norm_num)
private theorem exists_148 (hp : Nat.Prime 148) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 148 + 2 :=
  absurd hp (by norm_num)
private theorem exists_149 (hp : Nat.Prime 149) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 149 + 2 :=
  ⟨293, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hp : Nat.Prime 150) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 150 + 2 :=
  absurd hp (by norm_num)
private theorem exists_151 (hp : Nat.Prime 151) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 151 + 2 :=
  ⟨293, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (hp : Nat.Prime 152) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 152 + 2 :=
  absurd hp (by norm_num)
private theorem exists_153 (hp : Nat.Prime 153) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 153 + 2 :=
  absurd hp (by norm_num)
private theorem exists_154 (hp : Nat.Prime 154) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 154 + 2 :=
  absurd hp (by norm_num)
private theorem exists_155 (hp : Nat.Prime 155) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 155 + 2 :=
  absurd hp (by norm_num)
private theorem exists_156 (hp : Nat.Prime 156) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 156 + 2 :=
  absurd hp (by norm_num)
private theorem exists_157 (hp : Nat.Prime 157) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 157 + 2 :=
  ⟨313, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 (hp : Nat.Prime 158) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 158 + 2 :=
  absurd hp (by norm_num)
private theorem exists_159 (hp : Nat.Prime 159) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 159 + 2 :=
  absurd hp (by norm_num)
private theorem exists_160 (hp : Nat.Prime 160) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 160 + 2 :=
  absurd hp (by norm_num)
private theorem exists_161 (hp : Nat.Prime 161) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 161 + 2 :=
  absurd hp (by norm_num)
private theorem exists_162 (hp : Nat.Prime 162) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 162 + 2 :=
  absurd hp (by norm_num)
private theorem exists_163 (hp : Nat.Prime 163) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 163 + 2 :=
  ⟨317, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 (hp : Nat.Prime 164) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 164 + 2 :=
  absurd hp (by norm_num)
private theorem exists_165 (hp : Nat.Prime 165) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 165 + 2 :=
  absurd hp (by norm_num)
private theorem exists_166 (hp : Nat.Prime 166) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 166 + 2 :=
  absurd hp (by norm_num)
private theorem exists_167 (hp : Nat.Prime 167) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 167 + 2 :=
  ⟨331, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 (hp : Nat.Prime 168) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 168 + 2 :=
  absurd hp (by norm_num)
private theorem exists_169 (hp : Nat.Prime 169) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 169 + 2 :=
  absurd hp (by norm_num)
private theorem exists_170 (hp : Nat.Prime 170) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 170 + 2 :=
  absurd hp (by norm_num)
private theorem exists_171 (hp : Nat.Prime 171) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 171 + 2 :=
  absurd hp (by norm_num)
private theorem exists_172 (hp : Nat.Prime 172) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 172 + 2 :=
  absurd hp (by norm_num)
private theorem exists_173 (hp : Nat.Prime 173) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 173 + 2 :=
  ⟨337, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 (hp : Nat.Prime 174) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 174 + 2 :=
  absurd hp (by norm_num)
private theorem exists_175 (hp : Nat.Prime 175) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 175 + 2 :=
  absurd hp (by norm_num)
private theorem exists_176 (hp : Nat.Prime 176) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 176 + 2 :=
  absurd hp (by norm_num)
private theorem exists_177 (hp : Nat.Prime 177) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 177 + 2 :=
  absurd hp (by norm_num)
private theorem exists_178 (hp : Nat.Prime 178) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 178 + 2 :=
  absurd hp (by norm_num)
private theorem exists_179 (hp : Nat.Prime 179) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 179 + 2 :=
  ⟨353, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 (hp : Nat.Prime 180) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 180 + 2 :=
  absurd hp (by norm_num)
private theorem exists_181 (hp : Nat.Prime 181) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 181 + 2 :=
  ⟨359, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_182 (hp : Nat.Prime 182) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 182 + 2 :=
  absurd hp (by norm_num)
private theorem exists_183 (hp : Nat.Prime 183) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 183 + 2 :=
  absurd hp (by norm_num)
private theorem exists_184 (hp : Nat.Prime 184) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 184 + 2 :=
  absurd hp (by norm_num)
private theorem exists_185 (hp : Nat.Prime 185) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 185 + 2 :=
  absurd hp (by norm_num)
private theorem exists_186 (hp : Nat.Prime 186) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 186 + 2 :=
  absurd hp (by norm_num)
private theorem exists_187 (hp : Nat.Prime 187) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 187 + 2 :=
  absurd hp (by norm_num)
private theorem exists_188 (hp : Nat.Prime 188) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 188 + 2 :=
  absurd hp (by norm_num)
private theorem exists_189 (hp : Nat.Prime 189) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 189 + 2 :=
  absurd hp (by norm_num)
private theorem exists_190 (hp : Nat.Prime 190) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 190 + 2 :=
  absurd hp (by norm_num)
private theorem exists_191 (hp : Nat.Prime 191) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 191 + 2 :=
  ⟨379, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 (hp : Nat.Prime 192) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 192 + 2 :=
  absurd hp (by norm_num)
private theorem exists_193 (hp : Nat.Prime 193) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 193 + 2 :=
  ⟨383, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 (hp : Nat.Prime 194) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 194 + 2 :=
  absurd hp (by norm_num)
private theorem exists_195 (hp : Nat.Prime 195) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 195 + 2 :=
  absurd hp (by norm_num)
private theorem exists_196 (hp : Nat.Prime 196) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 196 + 2 :=
  absurd hp (by norm_num)
private theorem exists_197 (hp : Nat.Prime 197) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 197 + 2 :=
  ⟨389, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 (hp : Nat.Prime 198) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 198 + 2 :=
  absurd hp (by norm_num)
private theorem exists_199 (hp : Nat.Prime 199) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 199 + 2 :=
  ⟨397, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_200 (hp : Nat.Prime 200) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 200 + 2 :=
  absurd hp (by norm_num)
private theorem exists_201 (hp : Nat.Prime 201) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 201 + 2 :=
  absurd hp (by norm_num)
private theorem exists_202 (hp : Nat.Prime 202) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 202 + 2 :=
  absurd hp (by norm_num)
private theorem exists_203 (hp : Nat.Prime 203) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 203 + 2 :=
  absurd hp (by norm_num)
private theorem exists_204 (hp : Nat.Prime 204) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 204 + 2 :=
  absurd hp (by norm_num)
private theorem exists_205 (hp : Nat.Prime 205) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 205 + 2 :=
  absurd hp (by norm_num)
private theorem exists_206 (hp : Nat.Prime 206) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 206 + 2 :=
  absurd hp (by norm_num)
private theorem exists_207 (hp : Nat.Prime 207) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 207 + 2 :=
  absurd hp (by norm_num)
private theorem exists_208 (hp : Nat.Prime 208) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 208 + 2 :=
  absurd hp (by norm_num)
private theorem exists_209 (hp : Nat.Prime 209) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 209 + 2 :=
  absurd hp (by norm_num)
private theorem exists_210 (hp : Nat.Prime 210) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 210 + 2 :=
  absurd hp (by norm_num)
private theorem exists_211 (hp : Nat.Prime 211) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 211 + 2 :=
  ⟨421, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_212 (hp : Nat.Prime 212) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 212 + 2 :=
  absurd hp (by norm_num)
private theorem exists_213 (hp : Nat.Prime 213) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 213 + 2 :=
  absurd hp (by norm_num)
private theorem exists_214 (hp : Nat.Prime 214) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 214 + 2 :=
  absurd hp (by norm_num)
private theorem exists_215 (hp : Nat.Prime 215) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 215 + 2 :=
  absurd hp (by norm_num)
private theorem exists_216 (hp : Nat.Prime 216) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 216 + 2 :=
  absurd hp (by norm_num)
private theorem exists_217 (hp : Nat.Prime 217) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 217 + 2 :=
  absurd hp (by norm_num)
private theorem exists_218 (hp : Nat.Prime 218) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 218 + 2 :=
  absurd hp (by norm_num)
private theorem exists_219 (hp : Nat.Prime 219) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 219 + 2 :=
  absurd hp (by norm_num)
private theorem exists_220 (hp : Nat.Prime 220) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 220 + 2 :=
  absurd hp (by norm_num)
private theorem exists_221 (hp : Nat.Prime 221) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 221 + 2 :=
  absurd hp (by norm_num)
private theorem exists_222 (hp : Nat.Prime 222) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 222 + 2 :=
  absurd hp (by norm_num)
private theorem exists_223 (hp : Nat.Prime 223) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 223 + 2 :=
  ⟨443, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_224 (hp : Nat.Prime 224) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 224 + 2 :=
  absurd hp (by norm_num)
private theorem exists_225 (hp : Nat.Prime 225) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 225 + 2 :=
  absurd hp (by norm_num)
private theorem exists_226 (hp : Nat.Prime 226) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 226 + 2 :=
  absurd hp (by norm_num)
private theorem exists_227 (hp : Nat.Prime 227) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 227 + 2 :=
  ⟨449, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_228 (hp : Nat.Prime 228) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 228 + 2 :=
  absurd hp (by norm_num)
private theorem exists_229 (hp : Nat.Prime 229) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 229 + 2 :=
  ⟨457, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_230 (hp : Nat.Prime 230) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 230 + 2 :=
  absurd hp (by norm_num)
private theorem exists_231 (hp : Nat.Prime 231) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 231 + 2 :=
  absurd hp (by norm_num)
private theorem exists_232 (hp : Nat.Prime 232) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 232 + 2 :=
  absurd hp (by norm_num)
private theorem exists_233 (hp : Nat.Prime 233) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 233 + 2 :=
  ⟨463, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_234 (hp : Nat.Prime 234) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 234 + 2 :=
  absurd hp (by norm_num)
private theorem exists_235 (hp : Nat.Prime 235) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 235 + 2 :=
  absurd hp (by norm_num)
private theorem exists_236 (hp : Nat.Prime 236) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 236 + 2 :=
  absurd hp (by norm_num)
private theorem exists_237 (hp : Nat.Prime 237) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 237 + 2 :=
  absurd hp (by norm_num)
private theorem exists_238 (hp : Nat.Prime 238) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 238 + 2 :=
  absurd hp (by norm_num)
private theorem exists_239 (hp : Nat.Prime 239) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 239 + 2 :=
  ⟨467, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_240 (hp : Nat.Prime 240) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 240 + 2 :=
  absurd hp (by norm_num)
private theorem exists_241 (hp : Nat.Prime 241) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 241 + 2 :=
  ⟨479, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_242 (hp : Nat.Prime 242) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 242 + 2 :=
  absurd hp (by norm_num)
private theorem exists_243 (hp : Nat.Prime 243) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 243 + 2 :=
  absurd hp (by norm_num)
private theorem exists_244 (hp : Nat.Prime 244) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 244 + 2 :=
  absurd hp (by norm_num)
private theorem exists_245 (hp : Nat.Prime 245) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 245 + 2 :=
  absurd hp (by norm_num)
private theorem exists_246 (hp : Nat.Prime 246) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 246 + 2 :=
  absurd hp (by norm_num)
private theorem exists_247 (hp : Nat.Prime 247) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 247 + 2 :=
  absurd hp (by norm_num)
private theorem exists_248 (hp : Nat.Prime 248) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 248 + 2 :=
  absurd hp (by norm_num)
private theorem exists_249 (hp : Nat.Prime 249) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 249 + 2 :=
  absurd hp (by norm_num)
private theorem exists_250 (hp : Nat.Prime 250) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 250 + 2 :=
  absurd hp (by norm_num)
private theorem exists_251 (hp : Nat.Prime 251) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 251 + 2 :=
  ⟨499, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_252 (hp : Nat.Prime 252) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 252 + 2 :=
  absurd hp (by norm_num)
private theorem exists_253 (hp : Nat.Prime 253) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 253 + 2 :=
  absurd hp (by norm_num)
private theorem exists_254 (hp : Nat.Prime 254) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 254 + 2 :=
  absurd hp (by norm_num)
private theorem exists_255 (hp : Nat.Prime 255) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 255 + 2 :=
  absurd hp (by norm_num)
private theorem exists_256 (hp : Nat.Prime 256) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 256 + 2 :=
  absurd hp (by norm_num)
private theorem exists_257 (hp : Nat.Prime 257) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 257 + 2 :=
  ⟨509, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_258 (hp : Nat.Prime 258) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 258 + 2 :=
  absurd hp (by norm_num)
private theorem exists_259 (hp : Nat.Prime 259) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 259 + 2 :=
  absurd hp (by norm_num)
private theorem exists_260 (hp : Nat.Prime 260) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 260 + 2 :=
  absurd hp (by norm_num)
private theorem exists_261 (hp : Nat.Prime 261) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 261 + 2 :=
  absurd hp (by norm_num)
private theorem exists_262 (hp : Nat.Prime 262) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 262 + 2 :=
  absurd hp (by norm_num)
private theorem exists_263 (hp : Nat.Prime 263) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 263 + 2 :=
  ⟨523, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_264 (hp : Nat.Prime 264) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 264 + 2 :=
  absurd hp (by norm_num)
private theorem exists_265 (hp : Nat.Prime 265) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 265 + 2 :=
  absurd hp (by norm_num)
private theorem exists_266 (hp : Nat.Prime 266) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 266 + 2 :=
  absurd hp (by norm_num)
private theorem exists_267 (hp : Nat.Prime 267) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 267 + 2 :=
  absurd hp (by norm_num)
private theorem exists_268 (hp : Nat.Prime 268) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 268 + 2 :=
  absurd hp (by norm_num)
private theorem exists_269 (hp : Nat.Prime 269) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 269 + 2 :=
  ⟨523, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_270 (hp : Nat.Prime 270) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 270 + 2 :=
  absurd hp (by norm_num)
private theorem exists_271 (hp : Nat.Prime 271) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 271 + 2 :=
  ⟨541, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_272 (hp : Nat.Prime 272) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 272 + 2 :=
  absurd hp (by norm_num)
private theorem exists_273 (hp : Nat.Prime 273) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 273 + 2 :=
  absurd hp (by norm_num)
private theorem exists_274 (hp : Nat.Prime 274) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 274 + 2 :=
  absurd hp (by norm_num)
private theorem exists_275 (hp : Nat.Prime 275) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 275 + 2 :=
  absurd hp (by norm_num)
private theorem exists_276 (hp : Nat.Prime 276) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 276 + 2 :=
  absurd hp (by norm_num)
private theorem exists_277 (hp : Nat.Prime 277) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 277 + 2 :=
  ⟨509, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_278 (hp : Nat.Prime 278) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 278 + 2 :=
  absurd hp (by norm_num)
private theorem exists_279 (hp : Nat.Prime 279) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 279 + 2 :=
  absurd hp (by norm_num)
private theorem exists_280 (hp : Nat.Prime 280) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 280 + 2 :=
  absurd hp (by norm_num)
private theorem exists_281 (hp : Nat.Prime 281) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 281 + 2 :=
  ⟨557, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_282 (hp : Nat.Prime 282) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 282 + 2 :=
  absurd hp (by norm_num)
private theorem exists_283 (hp : Nat.Prime 283) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 283 + 2 :=
  ⟨563, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_284 (hp : Nat.Prime 284) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 284 + 2 :=
  absurd hp (by norm_num)
private theorem exists_285 (hp : Nat.Prime 285) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 285 + 2 :=
  absurd hp (by norm_num)
private theorem exists_286 (hp : Nat.Prime 286) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 286 + 2 :=
  absurd hp (by norm_num)
private theorem exists_287 (hp : Nat.Prime 287) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 287 + 2 :=
  absurd hp (by norm_num)
private theorem exists_288 (hp : Nat.Prime 288) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 288 + 2 :=
  absurd hp (by norm_num)
private theorem exists_289 (hp : Nat.Prime 289) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 289 + 2 :=
  absurd hp (by norm_num)
private theorem exists_290 (hp : Nat.Prime 290) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 290 + 2 :=
  absurd hp (by norm_num)
private theorem exists_291 (hp : Nat.Prime 291) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 291 + 2 :=
  absurd hp (by norm_num)
private theorem exists_292 (hp : Nat.Prime 292) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 292 + 2 :=
  absurd hp (by norm_num)
private theorem exists_293 (hp : Nat.Prime 293) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 293 + 2 :=
  ⟨577, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_294 (hp : Nat.Prime 294) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 294 + 2 :=
  absurd hp (by norm_num)
private theorem exists_295 (hp : Nat.Prime 295) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 295 + 2 :=
  absurd hp (by norm_num)
private theorem exists_296 (hp : Nat.Prime 296) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 296 + 2 :=
  absurd hp (by norm_num)
private theorem exists_297 (hp : Nat.Prime 297) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 297 + 2 :=
  absurd hp (by norm_num)
private theorem exists_298 (hp : Nat.Prime 298) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 298 + 2 :=
  absurd hp (by norm_num)
private theorem exists_299 (hp : Nat.Prime 299) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 299 + 2 :=
  absurd hp (by norm_num)
private theorem exists_300 (hp : Nat.Prime 300) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 300 + 2 :=
  absurd hp (by norm_num)
private theorem exists_301 (hp : Nat.Prime 301) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 301 + 2 :=
  absurd hp (by norm_num)
private theorem exists_302 (hp : Nat.Prime 302) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 302 + 2 :=
  absurd hp (by norm_num)
private theorem exists_303 (hp : Nat.Prime 303) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 303 + 2 :=
  absurd hp (by norm_num)
private theorem exists_304 (hp : Nat.Prime 304) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 304 + 2 :=
  absurd hp (by norm_num)
private theorem exists_305 (hp : Nat.Prime 305) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 305 + 2 :=
  absurd hp (by norm_num)
private theorem exists_306 (hp : Nat.Prime 306) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 306 + 2 :=
  absurd hp (by norm_num)
private theorem exists_307 (hp : Nat.Prime 307) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 307 + 2 :=
  ⟨613, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 (hp : Nat.Prime 308) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 308 + 2 :=
  absurd hp (by norm_num)
private theorem exists_309 (hp : Nat.Prime 309) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 309 + 2 :=
  absurd hp (by norm_num)
private theorem exists_310 (hp : Nat.Prime 310) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 310 + 2 :=
  absurd hp (by norm_num)
private theorem exists_311 (hp : Nat.Prime 311) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 311 + 2 :=
  ⟨619, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 (hp : Nat.Prime 312) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 312 + 2 :=
  absurd hp (by norm_num)
private theorem exists_313 (hp : Nat.Prime 313) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 313 + 2 :=
  ⟨617, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 (hp : Nat.Prime 314) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 314 + 2 :=
  absurd hp (by norm_num)
private theorem exists_315 (hp : Nat.Prime 315) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 315 + 2 :=
  absurd hp (by norm_num)
private theorem exists_316 (hp : Nat.Prime 316) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 316 + 2 :=
  absurd hp (by norm_num)
private theorem exists_317 (hp : Nat.Prime 317) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 317 + 2 :=
  ⟨631, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 (hp : Nat.Prime 318) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 318 + 2 :=
  absurd hp (by norm_num)
private theorem exists_319 (hp : Nat.Prime 319) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 319 + 2 :=
  absurd hp (by norm_num)
private theorem exists_320 (hp : Nat.Prime 320) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 320 + 2 :=
  absurd hp (by norm_num)
private theorem exists_321 (hp : Nat.Prime 321) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 321 + 2 :=
  absurd hp (by norm_num)
private theorem exists_322 (hp : Nat.Prime 322) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 322 + 2 :=
  absurd hp (by norm_num)
private theorem exists_323 (hp : Nat.Prime 323) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 323 + 2 :=
  absurd hp (by norm_num)
private theorem exists_324 (hp : Nat.Prime 324) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 324 + 2 :=
  absurd hp (by norm_num)
private theorem exists_325 (hp : Nat.Prime 325) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 325 + 2 :=
  absurd hp (by norm_num)
private theorem exists_326 (hp : Nat.Prime 326) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 326 + 2 :=
  absurd hp (by norm_num)
private theorem exists_327 (hp : Nat.Prime 327) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 327 + 2 :=
  absurd hp (by norm_num)
private theorem exists_328 (hp : Nat.Prime 328) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 328 + 2 :=
  absurd hp (by norm_num)
private theorem exists_329 (hp : Nat.Prime 329) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 329 + 2 :=
  absurd hp (by norm_num)
private theorem exists_330 (hp : Nat.Prime 330) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 330 + 2 :=
  absurd hp (by norm_num)
private theorem exists_331 (hp : Nat.Prime 331) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 331 + 2 :=
  ⟨661, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 (hp : Nat.Prime 332) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 332 + 2 :=
  absurd hp (by norm_num)
private theorem exists_333 (hp : Nat.Prime 333) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 333 + 2 :=
  absurd hp (by norm_num)
private theorem exists_334 (hp : Nat.Prime 334) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 334 + 2 :=
  absurd hp (by norm_num)
private theorem exists_335 (hp : Nat.Prime 335) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 335 + 2 :=
  absurd hp (by norm_num)
private theorem exists_336 (hp : Nat.Prime 336) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 336 + 2 :=
  absurd hp (by norm_num)
private theorem exists_337 (hp : Nat.Prime 337) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 337 + 2 :=
  ⟨673, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 (hp : Nat.Prime 338) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 338 + 2 :=
  absurd hp (by norm_num)
private theorem exists_339 (hp : Nat.Prime 339) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 339 + 2 :=
  absurd hp (by norm_num)
private theorem exists_340 (hp : Nat.Prime 340) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 340 + 2 :=
  absurd hp (by norm_num)
private theorem exists_341 (hp : Nat.Prime 341) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 341 + 2 :=
  absurd hp (by norm_num)
private theorem exists_342 (hp : Nat.Prime 342) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 342 + 2 :=
  absurd hp (by norm_num)
private theorem exists_343 (hp : Nat.Prime 343) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 343 + 2 :=
  absurd hp (by norm_num)
private theorem exists_344 (hp : Nat.Prime 344) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 344 + 2 :=
  absurd hp (by norm_num)
private theorem exists_345 (hp : Nat.Prime 345) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 345 + 2 :=
  absurd hp (by norm_num)
private theorem exists_346 (hp : Nat.Prime 346) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 346 + 2 :=
  absurd hp (by norm_num)
private theorem exists_347 (hp : Nat.Prime 347) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 347 + 2 :=
  ⟨691, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 (hp : Nat.Prime 348) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 348 + 2 :=
  absurd hp (by norm_num)
private theorem exists_349 (hp : Nat.Prime 349) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 349 + 2 :=
  ⟨683, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 (hp : Nat.Prime 350) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 350 + 2 :=
  absurd hp (by norm_num)
private theorem exists_351 (hp : Nat.Prime 351) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 351 + 2 :=
  absurd hp (by norm_num)
private theorem exists_352 (hp : Nat.Prime 352) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 352 + 2 :=
  absurd hp (by norm_num)
private theorem exists_353 (hp : Nat.Prime 353) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 353 + 2 :=
  ⟨701, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 (hp : Nat.Prime 354) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 354 + 2 :=
  absurd hp (by norm_num)
private theorem exists_355 (hp : Nat.Prime 355) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 355 + 2 :=
  absurd hp (by norm_num)
private theorem exists_356 (hp : Nat.Prime 356) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 356 + 2 :=
  absurd hp (by norm_num)
private theorem exists_357 (hp : Nat.Prime 357) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 357 + 2 :=
  absurd hp (by norm_num)
private theorem exists_358 (hp : Nat.Prime 358) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 358 + 2 :=
  absurd hp (by norm_num)
private theorem exists_359 (hp : Nat.Prime 359) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 359 + 2 :=
  ⟨709, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 (hp : Nat.Prime 360) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 360 + 2 :=
  absurd hp (by norm_num)
private theorem exists_361 (hp : Nat.Prime 361) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 361 + 2 :=
  absurd hp (by norm_num)
private theorem exists_362 (hp : Nat.Prime 362) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 362 + 2 :=
  absurd hp (by norm_num)
private theorem exists_363 (hp : Nat.Prime 363) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 363 + 2 :=
  absurd hp (by norm_num)
private theorem exists_364 (hp : Nat.Prime 364) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 364 + 2 :=
  absurd hp (by norm_num)
private theorem exists_365 (hp : Nat.Prime 365) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 365 + 2 :=
  absurd hp (by norm_num)
private theorem exists_366 (hp : Nat.Prime 366) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 366 + 2 :=
  absurd hp (by norm_num)
private theorem exists_367 (hp : Nat.Prime 367) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 367 + 2 :=
  ⟨733, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 (hp : Nat.Prime 368) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 368 + 2 :=
  absurd hp (by norm_num)
private theorem exists_369 (hp : Nat.Prime 369) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 369 + 2 :=
  absurd hp (by norm_num)
private theorem exists_370 (hp : Nat.Prime 370) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 370 + 2 :=
  absurd hp (by norm_num)
private theorem exists_371 (hp : Nat.Prime 371) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 371 + 2 :=
  absurd hp (by norm_num)
private theorem exists_372 (hp : Nat.Prime 372) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 372 + 2 :=
  absurd hp (by norm_num)
private theorem exists_373 (hp : Nat.Prime 373) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 373 + 2 :=
  ⟨743, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 (hp : Nat.Prime 374) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 374 + 2 :=
  absurd hp (by norm_num)
private theorem exists_375 (hp : Nat.Prime 375) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 375 + 2 :=
  absurd hp (by norm_num)
private theorem exists_376 (hp : Nat.Prime 376) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 376 + 2 :=
  absurd hp (by norm_num)
private theorem exists_377 (hp : Nat.Prime 377) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 377 + 2 :=
  absurd hp (by norm_num)
private theorem exists_378 (hp : Nat.Prime 378) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 378 + 2 :=
  absurd hp (by norm_num)
private theorem exists_379 (hp : Nat.Prime 379) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 379 + 2 :=
  ⟨757, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 (hp : Nat.Prime 380) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 380 + 2 :=
  absurd hp (by norm_num)
private theorem exists_381 (hp : Nat.Prime 381) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 381 + 2 :=
  absurd hp (by norm_num)
private theorem exists_382 (hp : Nat.Prime 382) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 382 + 2 :=
  absurd hp (by norm_num)
private theorem exists_383 (hp : Nat.Prime 383) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 383 + 2 :=
  ⟨761, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 (hp : Nat.Prime 384) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 384 + 2 :=
  absurd hp (by norm_num)
private theorem exists_385 (hp : Nat.Prime 385) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 385 + 2 :=
  absurd hp (by norm_num)
private theorem exists_386 (hp : Nat.Prime 386) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 386 + 2 :=
  absurd hp (by norm_num)
private theorem exists_387 (hp : Nat.Prime 387) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 387 + 2 :=
  absurd hp (by norm_num)
private theorem exists_388 (hp : Nat.Prime 388) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 388 + 2 :=
  absurd hp (by norm_num)
private theorem exists_389 (hp : Nat.Prime 389) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 389 + 2 :=
  ⟨773, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 (hp : Nat.Prime 390) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 390 + 2 :=
  absurd hp (by norm_num)
private theorem exists_391 (hp : Nat.Prime 391) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 391 + 2 :=
  absurd hp (by norm_num)
private theorem exists_392 (hp : Nat.Prime 392) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 392 + 2 :=
  absurd hp (by norm_num)
private theorem exists_393 (hp : Nat.Prime 393) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 393 + 2 :=
  absurd hp (by norm_num)
private theorem exists_394 (hp : Nat.Prime 394) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 394 + 2 :=
  absurd hp (by norm_num)
private theorem exists_395 (hp : Nat.Prime 395) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 395 + 2 :=
  absurd hp (by norm_num)
private theorem exists_396 (hp : Nat.Prime 396) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 396 + 2 :=
  absurd hp (by norm_num)
private theorem exists_397 (hp : Nat.Prime 397) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 397 + 2 :=
  ⟨773, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 (hp : Nat.Prime 398) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 398 + 2 :=
  absurd hp (by norm_num)
private theorem exists_399 (hp : Nat.Prime 399) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 399 + 2 :=
  absurd hp (by norm_num)
private theorem exists_400 (hp : Nat.Prime 400) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 400 + 2 :=
  absurd hp (by norm_num)
private theorem exists_401 (hp : Nat.Prime 401) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 401 + 2 :=
  ⟨797, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 (hp : Nat.Prime 402) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 402 + 2 :=
  absurd hp (by norm_num)
private theorem exists_403 (hp : Nat.Prime 403) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 403 + 2 :=
  absurd hp (by norm_num)
private theorem exists_404 (hp : Nat.Prime 404) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 404 + 2 :=
  absurd hp (by norm_num)
private theorem exists_405 (hp : Nat.Prime 405) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 405 + 2 :=
  absurd hp (by norm_num)
private theorem exists_406 (hp : Nat.Prime 406) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 406 + 2 :=
  absurd hp (by norm_num)
private theorem exists_407 (hp : Nat.Prime 407) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 407 + 2 :=
  absurd hp (by norm_num)
private theorem exists_408 (hp : Nat.Prime 408) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 408 + 2 :=
  absurd hp (by norm_num)
private theorem exists_409 (hp : Nat.Prime 409) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 409 + 2 :=
  ⟨809, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 (hp : Nat.Prime 410) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 410 + 2 :=
  absurd hp (by norm_num)
private theorem exists_411 (hp : Nat.Prime 411) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 411 + 2 :=
  absurd hp (by norm_num)
private theorem exists_412 (hp : Nat.Prime 412) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 412 + 2 :=
  absurd hp (by norm_num)
private theorem exists_413 (hp : Nat.Prime 413) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 413 + 2 :=
  absurd hp (by norm_num)
private theorem exists_414 (hp : Nat.Prime 414) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 414 + 2 :=
  absurd hp (by norm_num)
private theorem exists_415 (hp : Nat.Prime 415) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 415 + 2 :=
  absurd hp (by norm_num)
private theorem exists_416 (hp : Nat.Prime 416) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 416 + 2 :=
  absurd hp (by norm_num)
private theorem exists_417 (hp : Nat.Prime 417) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 417 + 2 :=
  absurd hp (by norm_num)
private theorem exists_418 (hp : Nat.Prime 418) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 418 + 2 :=
  absurd hp (by norm_num)
private theorem exists_419 (hp : Nat.Prime 419) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 419 + 2 :=
  ⟨829, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 (hp : Nat.Prime 420) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 420 + 2 :=
  absurd hp (by norm_num)
private theorem exists_421 (hp : Nat.Prime 421) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 421 + 2 :=
  ⟨839, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 (hp : Nat.Prime 422) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 422 + 2 :=
  absurd hp (by norm_num)
private theorem exists_423 (hp : Nat.Prime 423) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 423 + 2 :=
  absurd hp (by norm_num)
private theorem exists_424 (hp : Nat.Prime 424) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 424 + 2 :=
  absurd hp (by norm_num)
private theorem exists_425 (hp : Nat.Prime 425) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 425 + 2 :=
  absurd hp (by norm_num)
private theorem exists_426 (hp : Nat.Prime 426) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 426 + 2 :=
  absurd hp (by norm_num)
private theorem exists_427 (hp : Nat.Prime 427) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 427 + 2 :=
  absurd hp (by norm_num)
private theorem exists_428 (hp : Nat.Prime 428) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 428 + 2 :=
  absurd hp (by norm_num)
private theorem exists_429 (hp : Nat.Prime 429) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 429 + 2 :=
  absurd hp (by norm_num)
private theorem exists_430 (hp : Nat.Prime 430) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 430 + 2 :=
  absurd hp (by norm_num)
private theorem exists_431 (hp : Nat.Prime 431) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 431 + 2 :=
  ⟨859, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 (hp : Nat.Prime 432) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 432 + 2 :=
  absurd hp (by norm_num)
private theorem exists_433 (hp : Nat.Prime 433) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 433 + 2 :=
  ⟨863, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 (hp : Nat.Prime 434) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 434 + 2 :=
  absurd hp (by norm_num)
private theorem exists_435 (hp : Nat.Prime 435) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 435 + 2 :=
  absurd hp (by norm_num)
private theorem exists_436 (hp : Nat.Prime 436) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 436 + 2 :=
  absurd hp (by norm_num)
private theorem exists_437 (hp : Nat.Prime 437) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 437 + 2 :=
  absurd hp (by norm_num)
private theorem exists_438 (hp : Nat.Prime 438) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 438 + 2 :=
  absurd hp (by norm_num)
private theorem exists_439 (hp : Nat.Prime 439) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 439 + 2 :=
  ⟨877, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 (hp : Nat.Prime 440) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 440 + 2 :=
  absurd hp (by norm_num)
private theorem exists_441 (hp : Nat.Prime 441) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 441 + 2 :=
  absurd hp (by norm_num)
private theorem exists_442 (hp : Nat.Prime 442) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 442 + 2 :=
  absurd hp (by norm_num)
private theorem exists_443 (hp : Nat.Prime 443) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 443 + 2 :=
  ⟨883, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 (hp : Nat.Prime 444) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 444 + 2 :=
  absurd hp (by norm_num)
private theorem exists_445 (hp : Nat.Prime 445) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 445 + 2 :=
  absurd hp (by norm_num)
private theorem exists_446 (hp : Nat.Prime 446) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 446 + 2 :=
  absurd hp (by norm_num)
private theorem exists_447 (hp : Nat.Prime 447) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 447 + 2 :=
  absurd hp (by norm_num)
private theorem exists_448 (hp : Nat.Prime 448) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 448 + 2 :=
  absurd hp (by norm_num)
private theorem exists_449 (hp : Nat.Prime 449) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 449 + 2 :=
  ⟨887, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 (hp : Nat.Prime 450) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 450 + 2 :=
  absurd hp (by norm_num)
private theorem exists_451 (hp : Nat.Prime 451) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 451 + 2 :=
  absurd hp (by norm_num)
private theorem exists_452 (hp : Nat.Prime 452) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 452 + 2 :=
  absurd hp (by norm_num)
private theorem exists_453 (hp : Nat.Prime 453) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 453 + 2 :=
  absurd hp (by norm_num)
private theorem exists_454 (hp : Nat.Prime 454) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 454 + 2 :=
  absurd hp (by norm_num)
private theorem exists_455 (hp : Nat.Prime 455) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 455 + 2 :=
  absurd hp (by norm_num)
private theorem exists_456 (hp : Nat.Prime 456) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 456 + 2 :=
  absurd hp (by norm_num)
private theorem exists_457 (hp : Nat.Prime 457) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 457 + 2 :=
  ⟨911, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 (hp : Nat.Prime 458) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 458 + 2 :=
  absurd hp (by norm_num)
private theorem exists_459 (hp : Nat.Prime 459) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 459 + 2 :=
  absurd hp (by norm_num)
private theorem exists_460 (hp : Nat.Prime 460) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 460 + 2 :=
  absurd hp (by norm_num)
private theorem exists_461 (hp : Nat.Prime 461) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 461 + 2 :=
  ⟨919, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 (hp : Nat.Prime 462) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 462 + 2 :=
  absurd hp (by norm_num)
private theorem exists_463 (hp : Nat.Prime 463) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 463 + 2 :=
  ⟨911, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 (hp : Nat.Prime 464) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 464 + 2 :=
  absurd hp (by norm_num)
private theorem exists_465 (hp : Nat.Prime 465) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 465 + 2 :=
  absurd hp (by norm_num)
private theorem exists_466 (hp : Nat.Prime 466) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 466 + 2 :=
  absurd hp (by norm_num)
private theorem exists_467 (hp : Nat.Prime 467) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 467 + 2 :=
  ⟨929, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 (hp : Nat.Prime 468) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 468 + 2 :=
  absurd hp (by norm_num)
private theorem exists_469 (hp : Nat.Prime 469) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 469 + 2 :=
  absurd hp (by norm_num)
private theorem exists_470 (hp : Nat.Prime 470) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 470 + 2 :=
  absurd hp (by norm_num)
private theorem exists_471 (hp : Nat.Prime 471) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 471 + 2 :=
  absurd hp (by norm_num)
private theorem exists_472 (hp : Nat.Prime 472) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 472 + 2 :=
  absurd hp (by norm_num)
private theorem exists_473 (hp : Nat.Prime 473) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 473 + 2 :=
  absurd hp (by norm_num)
private theorem exists_474 (hp : Nat.Prime 474) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 474 + 2 :=
  absurd hp (by norm_num)
private theorem exists_475 (hp : Nat.Prime 475) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 475 + 2 :=
  absurd hp (by norm_num)
private theorem exists_476 (hp : Nat.Prime 476) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 476 + 2 :=
  absurd hp (by norm_num)
private theorem exists_477 (hp : Nat.Prime 477) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 477 + 2 :=
  absurd hp (by norm_num)
private theorem exists_478 (hp : Nat.Prime 478) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 478 + 2 :=
  absurd hp (by norm_num)
private theorem exists_479 (hp : Nat.Prime 479) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 479 + 2 :=
  ⟨953, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 (hp : Nat.Prime 480) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 480 + 2 :=
  absurd hp (by norm_num)
private theorem exists_481 (hp : Nat.Prime 481) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 481 + 2 :=
  absurd hp (by norm_num)
private theorem exists_482 (hp : Nat.Prime 482) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 482 + 2 :=
  absurd hp (by norm_num)
private theorem exists_483 (hp : Nat.Prime 483) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 483 + 2 :=
  absurd hp (by norm_num)
private theorem exists_484 (hp : Nat.Prime 484) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 484 + 2 :=
  absurd hp (by norm_num)
private theorem exists_485 (hp : Nat.Prime 485) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 485 + 2 :=
  absurd hp (by norm_num)
private theorem exists_486 (hp : Nat.Prime 486) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 486 + 2 :=
  absurd hp (by norm_num)
private theorem exists_487 (hp : Nat.Prime 487) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 487 + 2 :=
  ⟨971, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 (hp : Nat.Prime 488) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 488 + 2 :=
  absurd hp (by norm_num)
private theorem exists_489 (hp : Nat.Prime 489) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 489 + 2 :=
  absurd hp (by norm_num)
private theorem exists_490 (hp : Nat.Prime 490) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 490 + 2 :=
  absurd hp (by norm_num)
private theorem exists_491 (hp : Nat.Prime 491) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 491 + 2 :=
  ⟨977, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 (hp : Nat.Prime 492) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 492 + 2 :=
  absurd hp (by norm_num)
private theorem exists_493 (hp : Nat.Prime 493) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 493 + 2 :=
  absurd hp (by norm_num)
private theorem exists_494 (hp : Nat.Prime 494) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 494 + 2 :=
  absurd hp (by norm_num)
private theorem exists_495 (hp : Nat.Prime 495) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 495 + 2 :=
  absurd hp (by norm_num)
private theorem exists_496 (hp : Nat.Prime 496) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 496 + 2 :=
  absurd hp (by norm_num)
private theorem exists_497 (hp : Nat.Prime 497) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 497 + 2 :=
  absurd hp (by norm_num)
private theorem exists_498 (hp : Nat.Prime 498) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 498 + 2 :=
  absurd hp (by norm_num)
private theorem exists_499 (hp : Nat.Prime 499) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 499 + 2 :=
  ⟨997, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 (hp : Nat.Prime 500) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 500 + 2 :=
  absurd hp (by norm_num)
private theorem exists_501 (hp : Nat.Prime 501) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 501 + 2 :=
  absurd hp (by norm_num)
private theorem exists_502 (hp : Nat.Prime 502) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 502 + 2 :=
  absurd hp (by norm_num)
private theorem exists_503 (hp : Nat.Prime 503) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 503 + 2 :=
  ⟨997, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 (hp : Nat.Prime 504) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 504 + 2 :=
  absurd hp (by norm_num)
private theorem exists_505 (hp : Nat.Prime 505) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 505 + 2 :=
  absurd hp (by norm_num)
private theorem exists_506 (hp : Nat.Prime 506) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 506 + 2 :=
  absurd hp (by norm_num)
private theorem exists_507 (hp : Nat.Prime 507) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 507 + 2 :=
  absurd hp (by norm_num)
private theorem exists_508 (hp : Nat.Prime 508) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 508 + 2 :=
  absurd hp (by norm_num)
private theorem exists_509 (hp : Nat.Prime 509) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 509 + 2 :=
  ⟨1013, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 (hp : Nat.Prime 510) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 510 + 2 :=
  absurd hp (by norm_num)
private theorem exists_511 (hp : Nat.Prime 511) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 511 + 2 :=
  absurd hp (by norm_num)
private theorem exists_512 (hp : Nat.Prime 512) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 512 + 2 :=
  absurd hp (by norm_num)
private theorem exists_513 (hp : Nat.Prime 513) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 513 + 2 :=
  absurd hp (by norm_num)
private theorem exists_514 (hp : Nat.Prime 514) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 514 + 2 :=
  absurd hp (by norm_num)
private theorem exists_515 (hp : Nat.Prime 515) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 515 + 2 :=
  absurd hp (by norm_num)
private theorem exists_516 (hp : Nat.Prime 516) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 516 + 2 :=
  absurd hp (by norm_num)
private theorem exists_517 (hp : Nat.Prime 517) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 517 + 2 :=
  absurd hp (by norm_num)
private theorem exists_518 (hp : Nat.Prime 518) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 518 + 2 :=
  absurd hp (by norm_num)
private theorem exists_519 (hp : Nat.Prime 519) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 519 + 2 :=
  absurd hp (by norm_num)
private theorem exists_520 (hp : Nat.Prime 520) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 520 + 2 :=
  absurd hp (by norm_num)
private theorem exists_521 (hp : Nat.Prime 521) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 521 + 2 :=
  ⟨1039, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 (hp : Nat.Prime 522) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 522 + 2 :=
  absurd hp (by norm_num)
private theorem exists_523 (hp : Nat.Prime 523) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 523 + 2 :=
  ⟨1031, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 (hp : Nat.Prime 524) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 524 + 2 :=
  absurd hp (by norm_num)
private theorem exists_525 (hp : Nat.Prime 525) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 525 + 2 :=
  absurd hp (by norm_num)
private theorem exists_526 (hp : Nat.Prime 526) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 526 + 2 :=
  absurd hp (by norm_num)
private theorem exists_527 (hp : Nat.Prime 527) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 527 + 2 :=
  absurd hp (by norm_num)
private theorem exists_528 (hp : Nat.Prime 528) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 528 + 2 :=
  absurd hp (by norm_num)
private theorem exists_529 (hp : Nat.Prime 529) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 529 + 2 :=
  absurd hp (by norm_num)
private theorem exists_530 (hp : Nat.Prime 530) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 530 + 2 :=
  absurd hp (by norm_num)
private theorem exists_531 (hp : Nat.Prime 531) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 531 + 2 :=
  absurd hp (by norm_num)
private theorem exists_532 (hp : Nat.Prime 532) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 532 + 2 :=
  absurd hp (by norm_num)
private theorem exists_533 (hp : Nat.Prime 533) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 533 + 2 :=
  absurd hp (by norm_num)
private theorem exists_534 (hp : Nat.Prime 534) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 534 + 2 :=
  absurd hp (by norm_num)
private theorem exists_535 (hp : Nat.Prime 535) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 535 + 2 :=
  absurd hp (by norm_num)
private theorem exists_536 (hp : Nat.Prime 536) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 536 + 2 :=
  absurd hp (by norm_num)
private theorem exists_537 (hp : Nat.Prime 537) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 537 + 2 :=
  absurd hp (by norm_num)
private theorem exists_538 (hp : Nat.Prime 538) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 538 + 2 :=
  absurd hp (by norm_num)
private theorem exists_539 (hp : Nat.Prime 539) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 539 + 2 :=
  absurd hp (by norm_num)
private theorem exists_540 (hp : Nat.Prime 540) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 540 + 2 :=
  absurd hp (by norm_num)
private theorem exists_541 (hp : Nat.Prime 541) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 541 + 2 :=
  ⟨1061, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 (hp : Nat.Prime 542) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 542 + 2 :=
  absurd hp (by norm_num)
private theorem exists_543 (hp : Nat.Prime 543) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 543 + 2 :=
  absurd hp (by norm_num)
private theorem exists_544 (hp : Nat.Prime 544) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 544 + 2 :=
  absurd hp (by norm_num)
private theorem exists_545 (hp : Nat.Prime 545) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 545 + 2 :=
  absurd hp (by norm_num)
private theorem exists_546 (hp : Nat.Prime 546) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 546 + 2 :=
  absurd hp (by norm_num)
private theorem exists_547 (hp : Nat.Prime 547) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 547 + 2 :=
  ⟨1093, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 (hp : Nat.Prime 548) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 548 + 2 :=
  absurd hp (by norm_num)
private theorem exists_549 (hp : Nat.Prime 549) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 549 + 2 :=
  absurd hp (by norm_num)
private theorem exists_550 (hp : Nat.Prime 550) : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * 550 + 2 :=
  absurd hp (by norm_num)
private theorem exists_block_51_70 (p : ℕ) (hlo : 51 ≤ p) (hhi : p ≤ 70) (hp : Nat.Prime p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2 := by
  interval_cases p
  · exact exists_51 hp
  · exact exists_52 hp
  · exact exists_53 hp
  · exact exists_54 hp
  · exact exists_55 hp
  · exact exists_56 hp
  · exact exists_57 hp
  · exact exists_58 hp
  · exact exists_59 hp
  · exact exists_60 hp
  · exact exists_61 hp
  · exact exists_62 hp
  · exact exists_63 hp
  · exact exists_64 hp
  · exact exists_65 hp
  · exact exists_66 hp
  · exact exists_67 hp
  · exact exists_68 hp
  · exact exists_69 hp
  · exact exists_70 hp
private theorem exists_block_71_90 (p : ℕ) (hlo : 71 ≤ p) (hhi : p ≤ 90) (hp : Nat.Prime p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2 := by
  interval_cases p
  · exact exists_71 hp
  · exact exists_72 hp
  · exact exists_73 hp
  · exact exists_74 hp
  · exact exists_75 hp
  · exact exists_76 hp
  · exact exists_77 hp
  · exact exists_78 hp
  · exact exists_79 hp
  · exact exists_80 hp
  · exact exists_81 hp
  · exact exists_82 hp
  · exact exists_83 hp
  · exact exists_84 hp
  · exact exists_85 hp
  · exact exists_86 hp
  · exact exists_87 hp
  · exact exists_88 hp
  · exact exists_89 hp
  · exact exists_90 hp
private theorem exists_block_91_110 (p : ℕ) (hlo : 91 ≤ p) (hhi : p ≤ 110) (hp : Nat.Prime p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2 := by
  interval_cases p
  · exact exists_91 hp
  · exact exists_92 hp
  · exact exists_93 hp
  · exact exists_94 hp
  · exact exists_95 hp
  · exact exists_96 hp
  · exact exists_97 hp
  · exact exists_98 hp
  · exact exists_99 hp
  · exact exists_100 hp
  · exact exists_101 hp
  · exact exists_102 hp
  · exact exists_103 hp
  · exact exists_104 hp
  · exact exists_105 hp
  · exact exists_106 hp
  · exact exists_107 hp
  · exact exists_108 hp
  · exact exists_109 hp
  · exact exists_110 hp
private theorem exists_block_111_130 (p : ℕ) (hlo : 111 ≤ p) (hhi : p ≤ 130) (hp : Nat.Prime p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2 := by
  interval_cases p
  · exact exists_111 hp
  · exact exists_112 hp
  · exact exists_113 hp
  · exact exists_114 hp
  · exact exists_115 hp
  · exact exists_116 hp
  · exact exists_117 hp
  · exact exists_118 hp
  · exact exists_119 hp
  · exact exists_120 hp
  · exact exists_121 hp
  · exact exists_122 hp
  · exact exists_123 hp
  · exact exists_124 hp
  · exact exists_125 hp
  · exact exists_126 hp
  · exact exists_127 hp
  · exact exists_128 hp
  · exact exists_129 hp
  · exact exists_130 hp
private theorem exists_block_131_150 (p : ℕ) (hlo : 131 ≤ p) (hhi : p ≤ 150) (hp : Nat.Prime p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2 := by
  interval_cases p
  · exact exists_131 hp
  · exact exists_132 hp
  · exact exists_133 hp
  · exact exists_134 hp
  · exact exists_135 hp
  · exact exists_136 hp
  · exact exists_137 hp
  · exact exists_138 hp
  · exact exists_139 hp
  · exact exists_140 hp
  · exact exists_141 hp
  · exact exists_142 hp
  · exact exists_143 hp
  · exact exists_144 hp
  · exact exists_145 hp
  · exact exists_146 hp
  · exact exists_147 hp
  · exact exists_148 hp
  · exact exists_149 hp
  · exact exists_150 hp
private theorem exists_block_151_170 (p : ℕ) (hlo : 151 ≤ p) (hhi : p ≤ 170) (hp : Nat.Prime p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2 := by
  interval_cases p
  · exact exists_151 hp
  · exact exists_152 hp
  · exact exists_153 hp
  · exact exists_154 hp
  · exact exists_155 hp
  · exact exists_156 hp
  · exact exists_157 hp
  · exact exists_158 hp
  · exact exists_159 hp
  · exact exists_160 hp
  · exact exists_161 hp
  · exact exists_162 hp
  · exact exists_163 hp
  · exact exists_164 hp
  · exact exists_165 hp
  · exact exists_166 hp
  · exact exists_167 hp
  · exact exists_168 hp
  · exact exists_169 hp
  · exact exists_170 hp
private theorem exists_block_171_190 (p : ℕ) (hlo : 171 ≤ p) (hhi : p ≤ 190) (hp : Nat.Prime p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2 := by
  interval_cases p
  · exact exists_171 hp
  · exact exists_172 hp
  · exact exists_173 hp
  · exact exists_174 hp
  · exact exists_175 hp
  · exact exists_176 hp
  · exact exists_177 hp
  · exact exists_178 hp
  · exact exists_179 hp
  · exact exists_180 hp
  · exact exists_181 hp
  · exact exists_182 hp
  · exact exists_183 hp
  · exact exists_184 hp
  · exact exists_185 hp
  · exact exists_186 hp
  · exact exists_187 hp
  · exact exists_188 hp
  · exact exists_189 hp
  · exact exists_190 hp
private theorem exists_block_191_210 (p : ℕ) (hlo : 191 ≤ p) (hhi : p ≤ 210) (hp : Nat.Prime p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2 := by
  interval_cases p
  · exact exists_191 hp
  · exact exists_192 hp
  · exact exists_193 hp
  · exact exists_194 hp
  · exact exists_195 hp
  · exact exists_196 hp
  · exact exists_197 hp
  · exact exists_198 hp
  · exact exists_199 hp
  · exact exists_200 hp
  · exact exists_201 hp
  · exact exists_202 hp
  · exact exists_203 hp
  · exact exists_204 hp
  · exact exists_205 hp
  · exact exists_206 hp
  · exact exists_207 hp
  · exact exists_208 hp
  · exact exists_209 hp
  · exact exists_210 hp
private theorem exists_block_211_230 (p : ℕ) (hlo : 211 ≤ p) (hhi : p ≤ 230) (hp : Nat.Prime p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2 := by
  interval_cases p
  · exact exists_211 hp
  · exact exists_212 hp
  · exact exists_213 hp
  · exact exists_214 hp
  · exact exists_215 hp
  · exact exists_216 hp
  · exact exists_217 hp
  · exact exists_218 hp
  · exact exists_219 hp
  · exact exists_220 hp
  · exact exists_221 hp
  · exact exists_222 hp
  · exact exists_223 hp
  · exact exists_224 hp
  · exact exists_225 hp
  · exact exists_226 hp
  · exact exists_227 hp
  · exact exists_228 hp
  · exact exists_229 hp
  · exact exists_230 hp
private theorem exists_block_231_250 (p : ℕ) (hlo : 231 ≤ p) (hhi : p ≤ 250) (hp : Nat.Prime p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2 := by
  interval_cases p
  · exact exists_231 hp
  · exact exists_232 hp
  · exact exists_233 hp
  · exact exists_234 hp
  · exact exists_235 hp
  · exact exists_236 hp
  · exact exists_237 hp
  · exact exists_238 hp
  · exact exists_239 hp
  · exact exists_240 hp
  · exact exists_241 hp
  · exact exists_242 hp
  · exact exists_243 hp
  · exact exists_244 hp
  · exact exists_245 hp
  · exact exists_246 hp
  · exact exists_247 hp
  · exact exists_248 hp
  · exact exists_249 hp
  · exact exists_250 hp
private theorem exists_block_251_270 (p : ℕ) (hlo : 251 ≤ p) (hhi : p ≤ 270) (hp : Nat.Prime p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2 := by
  interval_cases p
  · exact exists_251 hp
  · exact exists_252 hp
  · exact exists_253 hp
  · exact exists_254 hp
  · exact exists_255 hp
  · exact exists_256 hp
  · exact exists_257 hp
  · exact exists_258 hp
  · exact exists_259 hp
  · exact exists_260 hp
  · exact exists_261 hp
  · exact exists_262 hp
  · exact exists_263 hp
  · exact exists_264 hp
  · exact exists_265 hp
  · exact exists_266 hp
  · exact exists_267 hp
  · exact exists_268 hp
  · exact exists_269 hp
  · exact exists_270 hp
private theorem exists_block_271_290 (p : ℕ) (hlo : 271 ≤ p) (hhi : p ≤ 290) (hp : Nat.Prime p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2 := by
  interval_cases p
  · exact exists_271 hp
  · exact exists_272 hp
  · exact exists_273 hp
  · exact exists_274 hp
  · exact exists_275 hp
  · exact exists_276 hp
  · exact exists_277 hp
  · exact exists_278 hp
  · exact exists_279 hp
  · exact exists_280 hp
  · exact exists_281 hp
  · exact exists_282 hp
  · exact exists_283 hp
  · exact exists_284 hp
  · exact exists_285 hp
  · exact exists_286 hp
  · exact exists_287 hp
  · exact exists_288 hp
  · exact exists_289 hp
  · exact exists_290 hp
private theorem exists_block_291_310 (p : ℕ) (hlo : 291 ≤ p) (hhi : p ≤ 310) (hp : Nat.Prime p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2 := by
  interval_cases p
  · exact exists_291 hp
  · exact exists_292 hp
  · exact exists_293 hp
  · exact exists_294 hp
  · exact exists_295 hp
  · exact exists_296 hp
  · exact exists_297 hp
  · exact exists_298 hp
  · exact exists_299 hp
  · exact exists_300 hp
  · exact exists_301 hp
  · exact exists_302 hp
  · exact exists_303 hp
  · exact exists_304 hp
  · exact exists_305 hp
  · exact exists_306 hp
  · exact exists_307 hp
  · exact exists_308 hp
  · exact exists_309 hp
  · exact exists_310 hp
private theorem exists_block_311_330 (p : ℕ) (hlo : 311 ≤ p) (hhi : p ≤ 330) (hp : Nat.Prime p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2 := by
  interval_cases p
  · exact exists_311 hp
  · exact exists_312 hp
  · exact exists_313 hp
  · exact exists_314 hp
  · exact exists_315 hp
  · exact exists_316 hp
  · exact exists_317 hp
  · exact exists_318 hp
  · exact exists_319 hp
  · exact exists_320 hp
  · exact exists_321 hp
  · exact exists_322 hp
  · exact exists_323 hp
  · exact exists_324 hp
  · exact exists_325 hp
  · exact exists_326 hp
  · exact exists_327 hp
  · exact exists_328 hp
  · exact exists_329 hp
  · exact exists_330 hp
private theorem exists_block_331_350 (p : ℕ) (hlo : 331 ≤ p) (hhi : p ≤ 350) (hp : Nat.Prime p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2 := by
  interval_cases p
  · exact exists_331 hp
  · exact exists_332 hp
  · exact exists_333 hp
  · exact exists_334 hp
  · exact exists_335 hp
  · exact exists_336 hp
  · exact exists_337 hp
  · exact exists_338 hp
  · exact exists_339 hp
  · exact exists_340 hp
  · exact exists_341 hp
  · exact exists_342 hp
  · exact exists_343 hp
  · exact exists_344 hp
  · exact exists_345 hp
  · exact exists_346 hp
  · exact exists_347 hp
  · exact exists_348 hp
  · exact exists_349 hp
  · exact exists_350 hp
private theorem exists_block_351_370 (p : ℕ) (hlo : 351 ≤ p) (hhi : p ≤ 370) (hp : Nat.Prime p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2 := by
  interval_cases p
  · exact exists_351 hp
  · exact exists_352 hp
  · exact exists_353 hp
  · exact exists_354 hp
  · exact exists_355 hp
  · exact exists_356 hp
  · exact exists_357 hp
  · exact exists_358 hp
  · exact exists_359 hp
  · exact exists_360 hp
  · exact exists_361 hp
  · exact exists_362 hp
  · exact exists_363 hp
  · exact exists_364 hp
  · exact exists_365 hp
  · exact exists_366 hp
  · exact exists_367 hp
  · exact exists_368 hp
  · exact exists_369 hp
  · exact exists_370 hp
private theorem exists_block_371_390 (p : ℕ) (hlo : 371 ≤ p) (hhi : p ≤ 390) (hp : Nat.Prime p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2 := by
  interval_cases p
  · exact exists_371 hp
  · exact exists_372 hp
  · exact exists_373 hp
  · exact exists_374 hp
  · exact exists_375 hp
  · exact exists_376 hp
  · exact exists_377 hp
  · exact exists_378 hp
  · exact exists_379 hp
  · exact exists_380 hp
  · exact exists_381 hp
  · exact exists_382 hp
  · exact exists_383 hp
  · exact exists_384 hp
  · exact exists_385 hp
  · exact exists_386 hp
  · exact exists_387 hp
  · exact exists_388 hp
  · exact exists_389 hp
  · exact exists_390 hp
private theorem exists_block_391_410 (p : ℕ) (hlo : 391 ≤ p) (hhi : p ≤ 410) (hp : Nat.Prime p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2 := by
  interval_cases p
  · exact exists_391 hp
  · exact exists_392 hp
  · exact exists_393 hp
  · exact exists_394 hp
  · exact exists_395 hp
  · exact exists_396 hp
  · exact exists_397 hp
  · exact exists_398 hp
  · exact exists_399 hp
  · exact exists_400 hp
  · exact exists_401 hp
  · exact exists_402 hp
  · exact exists_403 hp
  · exact exists_404 hp
  · exact exists_405 hp
  · exact exists_406 hp
  · exact exists_407 hp
  · exact exists_408 hp
  · exact exists_409 hp
  · exact exists_410 hp
private theorem exists_block_411_430 (p : ℕ) (hlo : 411 ≤ p) (hhi : p ≤ 430) (hp : Nat.Prime p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2 := by
  interval_cases p
  · exact exists_411 hp
  · exact exists_412 hp
  · exact exists_413 hp
  · exact exists_414 hp
  · exact exists_415 hp
  · exact exists_416 hp
  · exact exists_417 hp
  · exact exists_418 hp
  · exact exists_419 hp
  · exact exists_420 hp
  · exact exists_421 hp
  · exact exists_422 hp
  · exact exists_423 hp
  · exact exists_424 hp
  · exact exists_425 hp
  · exact exists_426 hp
  · exact exists_427 hp
  · exact exists_428 hp
  · exact exists_429 hp
  · exact exists_430 hp
private theorem exists_block_431_450 (p : ℕ) (hlo : 431 ≤ p) (hhi : p ≤ 450) (hp : Nat.Prime p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2 := by
  interval_cases p
  · exact exists_431 hp
  · exact exists_432 hp
  · exact exists_433 hp
  · exact exists_434 hp
  · exact exists_435 hp
  · exact exists_436 hp
  · exact exists_437 hp
  · exact exists_438 hp
  · exact exists_439 hp
  · exact exists_440 hp
  · exact exists_441 hp
  · exact exists_442 hp
  · exact exists_443 hp
  · exact exists_444 hp
  · exact exists_445 hp
  · exact exists_446 hp
  · exact exists_447 hp
  · exact exists_448 hp
  · exact exists_449 hp
  · exact exists_450 hp
private theorem exists_block_451_470 (p : ℕ) (hlo : 451 ≤ p) (hhi : p ≤ 470) (hp : Nat.Prime p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2 := by
  interval_cases p
  · exact exists_451 hp
  · exact exists_452 hp
  · exact exists_453 hp
  · exact exists_454 hp
  · exact exists_455 hp
  · exact exists_456 hp
  · exact exists_457 hp
  · exact exists_458 hp
  · exact exists_459 hp
  · exact exists_460 hp
  · exact exists_461 hp
  · exact exists_462 hp
  · exact exists_463 hp
  · exact exists_464 hp
  · exact exists_465 hp
  · exact exists_466 hp
  · exact exists_467 hp
  · exact exists_468 hp
  · exact exists_469 hp
  · exact exists_470 hp
private theorem exists_block_471_490 (p : ℕ) (hlo : 471 ≤ p) (hhi : p ≤ 490) (hp : Nat.Prime p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2 := by
  interval_cases p
  · exact exists_471 hp
  · exact exists_472 hp
  · exact exists_473 hp
  · exact exists_474 hp
  · exact exists_475 hp
  · exact exists_476 hp
  · exact exists_477 hp
  · exact exists_478 hp
  · exact exists_479 hp
  · exact exists_480 hp
  · exact exists_481 hp
  · exact exists_482 hp
  · exact exists_483 hp
  · exact exists_484 hp
  · exact exists_485 hp
  · exact exists_486 hp
  · exact exists_487 hp
  · exact exists_488 hp
  · exact exists_489 hp
  · exact exists_490 hp
private theorem exists_block_491_510 (p : ℕ) (hlo : 491 ≤ p) (hhi : p ≤ 510) (hp : Nat.Prime p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2 := by
  interval_cases p
  · exact exists_491 hp
  · exact exists_492 hp
  · exact exists_493 hp
  · exact exists_494 hp
  · exact exists_495 hp
  · exact exists_496 hp
  · exact exists_497 hp
  · exact exists_498 hp
  · exact exists_499 hp
  · exact exists_500 hp
  · exact exists_501 hp
  · exact exists_502 hp
  · exact exists_503 hp
  · exact exists_504 hp
  · exact exists_505 hp
  · exact exists_506 hp
  · exact exists_507 hp
  · exact exists_508 hp
  · exact exists_509 hp
  · exact exists_510 hp
private theorem exists_block_511_530 (p : ℕ) (hlo : 511 ≤ p) (hhi : p ≤ 530) (hp : Nat.Prime p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2 := by
  interval_cases p
  · exact exists_511 hp
  · exact exists_512 hp
  · exact exists_513 hp
  · exact exists_514 hp
  · exact exists_515 hp
  · exact exists_516 hp
  · exact exists_517 hp
  · exact exists_518 hp
  · exact exists_519 hp
  · exact exists_520 hp
  · exact exists_521 hp
  · exact exists_522 hp
  · exact exists_523 hp
  · exact exists_524 hp
  · exact exists_525 hp
  · exact exists_526 hp
  · exact exists_527 hp
  · exact exists_528 hp
  · exact exists_529 hp
  · exact exists_530 hp
private theorem exists_block_531_550 (p : ℕ) (hlo : 531 ≤ p) (hhi : p ≤ 550) (hp : Nat.Prime p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2 := by
  interval_cases p
  · exact exists_531 hp
  · exact exists_532 hp
  · exact exists_533 hp
  · exact exists_534 hp
  · exact exists_535 hp
  · exact exists_536 hp
  · exact exists_537 hp
  · exact exists_538 hp
  · exact exists_539 hp
  · exact exists_540 hp
  · exact exists_541 hp
  · exact exists_542 hp
  · exact exists_543 hp
  · exact exists_544 hp
  · exact exists_545 hp
  · exact exists_546 hp
  · exact exists_547 hp
  · exact exists_548 hp
  · exact exists_549 hp
  · exact exists_550 hp

private theorem exists_of_range (p : ℕ) (hlo : 51 ≤ p) (hN : p ≤ 550) (hp : Nat.Prime p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2 := by
  rcases Nat.lt_or_ge p 71 with h71 | h71
  · exact exists_block_51_70 p hlo (Nat.lt_succ_iff.mp h71) hp
  rcases Nat.lt_or_ge p 91 with h91 | h91
  · exact exists_block_71_90 p h71 (Nat.lt_succ_iff.mp h91) hp
  rcases Nat.lt_or_ge p 111 with h111 | h111
  · exact exists_block_91_110 p h91 (Nat.lt_succ_iff.mp h111) hp
  rcases Nat.lt_or_ge p 131 with h131 | h131
  · exact exists_block_111_130 p h111 (Nat.lt_succ_iff.mp h131) hp
  rcases Nat.lt_or_ge p 151 with h151 | h151
  · exact exists_block_131_150 p h131 (Nat.lt_succ_iff.mp h151) hp
  rcases Nat.lt_or_ge p 171 with h171 | h171
  · exact exists_block_151_170 p h151 (Nat.lt_succ_iff.mp h171) hp
  rcases Nat.lt_or_ge p 191 with h191 | h191
  · exact exists_block_171_190 p h171 (Nat.lt_succ_iff.mp h191) hp
  rcases Nat.lt_or_ge p 211 with h211 | h211
  · exact exists_block_191_210 p h191 (Nat.lt_succ_iff.mp h211) hp
  rcases Nat.lt_or_ge p 231 with h231 | h231
  · exact exists_block_211_230 p h211 (Nat.lt_succ_iff.mp h231) hp
  rcases Nat.lt_or_ge p 251 with h251 | h251
  · exact exists_block_231_250 p h231 (Nat.lt_succ_iff.mp h251) hp
  rcases Nat.lt_or_ge p 271 with h271 | h271
  · exact exists_block_251_270 p h251 (Nat.lt_succ_iff.mp h271) hp
  rcases Nat.lt_or_ge p 291 with h291 | h291
  · exact exists_block_271_290 p h271 (Nat.lt_succ_iff.mp h291) hp
  rcases Nat.lt_or_ge p 311 with h311 | h311
  · exact exists_block_291_310 p h291 (Nat.lt_succ_iff.mp h311) hp
  rcases Nat.lt_or_ge p 331 with h331 | h331
  · exact exists_block_311_330 p h311 (Nat.lt_succ_iff.mp h331) hp
  rcases Nat.lt_or_ge p 351 with h351 | h351
  · exact exists_block_331_350 p h331 (Nat.lt_succ_iff.mp h351) hp
  rcases Nat.lt_or_ge p 371 with h371 | h371
  · exact exists_block_351_370 p h351 (Nat.lt_succ_iff.mp h371) hp
  rcases Nat.lt_or_ge p 391 with h391 | h391
  · exact exists_block_371_390 p h371 (Nat.lt_succ_iff.mp h391) hp
  rcases Nat.lt_or_ge p 411 with h411 | h411
  · exact exists_block_391_410 p h391 (Nat.lt_succ_iff.mp h411) hp
  rcases Nat.lt_or_ge p 431 with h431 | h431
  · exact exists_block_411_430 p h411 (Nat.lt_succ_iff.mp h431) hp
  rcases Nat.lt_or_ge p 451 with h451 | h451
  · exact exists_block_431_450 p h431 (Nat.lt_succ_iff.mp h451) hp
  rcases Nat.lt_or_ge p 471 with h471 | h471
  · exact exists_block_451_470 p h451 (Nat.lt_succ_iff.mp h471) hp
  rcases Nat.lt_or_ge p 491 with h491 | h491
  · exact exists_block_471_490 p h471 (Nat.lt_succ_iff.mp h491) hp
  rcases Nat.lt_or_ge p 511 with h511 | h511
  · exact exists_block_491_510 p h491 (Nat.lt_succ_iff.mp h511) hp
  rcases Nat.lt_or_ge p 531 with h531 | h531
  · exact exists_block_511_530 p h511 (Nat.lt_succ_iff.mp h531) hp
  exact exists_block_531_550 p h531 hN hp

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 100 < 2 * p → p ≤ 550 → ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 550 < p → ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2

theorem H1_holds : H1 := by
  intro p hp hlo hhi
  exact exists_of_range p (by omega) hhi hp

theorem main : H1 → H2 → OMA.R_oeis_a387947_R2_H2_R2.H1 := by
  intro h1 h2 p hp hlo
  rcases Nat.lt_or_ge 550 p with h | h
  · exact h2 p hp h
  · exact h1 p hp hlo h

end OMA.R_oeis_a387947_R2_H2_R2_H1_R1
