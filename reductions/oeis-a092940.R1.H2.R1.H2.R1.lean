import OMAReductions.R_oeis_a092940_R1_H2_R1
import Mathlib

/-
  Every m with 90 ≤ m ≤ 240 satisfies A092940 H2.
  The leftover is every m > 240.
-/

namespace OMA.R_oeis_a092940_R1_H2_R1_H2_R1

private theorem exists_90 (hp : Nat.Prime (6 * 90 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 90 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 90 ∧ Nat.Prime (6 * (90 - d) + 5) ∧ Nat.Prime (6 * (90 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_91 (hp : Nat.Prime (6 * 91 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 91 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 91 ∧ Nat.Prime (6 * (91 - d) + 5) ∧ Nat.Prime (6 * (91 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_92 (_ : Nat.Prime (6 * 92 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 92 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 92 ∧ Nat.Prime (6 * (92 - d) + 5) ∧ Nat.Prime (6 * (92 + d) + 5) :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (_ : Nat.Prime (6 * 93 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 93 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 93 ∧ Nat.Prime (6 * (93 - d) + 5) ∧ Nat.Prime (6 * (93 + d) + 5) :=
  absurd (by norm_num) h2
private theorem exists_94 (_ : Nat.Prime (6 * 94 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 94 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 94 ∧ Nat.Prime (6 * (94 - d) + 5) ∧ Nat.Prime (6 * (94 + d) + 5) :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (hp : Nat.Prime (6 * 95 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 95 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 95 ∧ Nat.Prime (6 * (95 - d) + 5) ∧ Nat.Prime (6 * (95 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_96 (hp : Nat.Prime (6 * 96 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 96 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 96 ∧ Nat.Prime (6 * (96 - d) + 5) ∧ Nat.Prime (6 * (96 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_97 (_ : Nat.Prime (6 * 97 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 97 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 97 ∧ Nat.Prime (6 * (97 - d) + 5) ∧ Nat.Prime (6 * (97 + d) + 5) :=
  absurd (by norm_num) h2
private theorem exists_98 (_ : Nat.Prime (6 * 98 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 98 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 98 ∧ Nat.Prime (6 * (98 - d) + 5) ∧ Nat.Prime (6 * (98 + d) + 5) :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (_ : Nat.Prime (6 * 99 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 99 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 99 ∧ Nat.Prime (6 * (99 - d) + 5) ∧ Nat.Prime (6 * (99 + d) + 5) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 (hp : Nat.Prime (6 * 100 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 100 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 100 ∧ Nat.Prime (6 * (100 - d) + 5) ∧ Nat.Prime (6 * (100 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_101 (hp : Nat.Prime (6 * 101 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 101 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 101 ∧ Nat.Prime (6 * (101 - d) + 5) ∧ Nat.Prime (6 * (101 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_102 (_ : Nat.Prime (6 * 102 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 102 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 102 ∧ Nat.Prime (6 * (102 - d) + 5) ∧ Nat.Prime (6 * (102 + d) + 5) :=
  absurd (by norm_num) h2
private theorem exists_103 (hp : Nat.Prime (6 * 103 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 103 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 103 ∧ Nat.Prime (6 * (103 - d) + 5) ∧ Nat.Prime (6 * (103 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_104 (hp : Nat.Prime (6 * 104 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 104 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 104 ∧ Nat.Prime (6 * (104 - d) + 5) ∧ Nat.Prime (6 * (104 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_105 (hp : Nat.Prime (6 * 105 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 105 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 105 ∧ Nat.Prime (6 * (105 - d) + 5) ∧ Nat.Prime (6 * (105 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_106 (_ : Nat.Prime (6 * 106 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 106 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 106 ∧ Nat.Prime (6 * (106 - d) + 5) ∧ Nat.Prime (6 * (106 + d) + 5) :=
  absurd (by norm_num) h2
private theorem exists_107 (_ : Nat.Prime (6 * 107 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 107 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 107 ∧ Nat.Prime (6 * (107 - d) + 5) ∧ Nat.Prime (6 * (107 + d) + 5) :=
  absurd (by norm_num) h2
private theorem exists_108 (_ : Nat.Prime (6 * 108 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 108 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 108 ∧ Nat.Prime (6 * (108 - d) + 5) ∧ Nat.Prime (6 * (108 + d) + 5) :=
  absurd (by norm_num) h2
private theorem exists_109 (_ : Nat.Prime (6 * 109 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 109 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 109 ∧ Nat.Prime (6 * (109 - d) + 5) ∧ Nat.Prime (6 * (109 + d) + 5) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hp : Nat.Prime (6 * 110 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 110 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 110 ∧ Nat.Prime (6 * (110 - d) + 5) ∧ Nat.Prime (6 * (110 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_111 (hp : Nat.Prime (6 * 111 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 111 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 111 ∧ Nat.Prime (6 * (111 - d) + 5) ∧ Nat.Prime (6 * (111 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_112 (_ : Nat.Prime (6 * 112 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 112 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 112 ∧ Nat.Prime (6 * (112 - d) + 5) ∧ Nat.Prime (6 * (112 + d) + 5) :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (_ : Nat.Prime (6 * 113 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 113 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 113 ∧ Nat.Prime (6 * (113 - d) + 5) ∧ Nat.Prime (6 * (113 + d) + 5) :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (hp : Nat.Prime (6 * 114 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 114 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 114 ∧ Nat.Prime (6 * (114 - d) + 5) ∧ Nat.Prime (6 * (114 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_115 (hp : Nat.Prime (6 * 115 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 115 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 115 ∧ Nat.Prime (6 * (115 - d) + 5) ∧ Nat.Prime (6 * (115 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_116 (_ : Nat.Prime (6 * 116 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 116 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 116 ∧ Nat.Prime (6 * (116 - d) + 5) ∧ Nat.Prime (6 * (116 + d) + 5) :=
  absurd (by norm_num) h2
private theorem exists_117 (hp : Nat.Prime (6 * 117 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 117 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 117 ∧ Nat.Prime (6 * (117 - d) + 5) ∧ Nat.Prime (6 * (117 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_118 (hp : Nat.Prime (6 * 118 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 118 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 118 ∧ Nat.Prime (6 * (118 - d) + 5) ∧ Nat.Prime (6 * (118 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_119 (_ : Nat.Prime (6 * 119 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 119 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 119 ∧ Nat.Prime (6 * (119 - d) + 5) ∧ Nat.Prime (6 * (119 + d) + 5) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (hp : Nat.Prime (6 * 120 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 120 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 120 ∧ Nat.Prime (6 * (120 - d) + 5) ∧ Nat.Prime (6 * (120 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_121 (hp : Nat.Prime (6 * 121 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 121 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 121 ∧ Nat.Prime (6 * (121 - d) + 5) ∧ Nat.Prime (6 * (121 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_122 (hp : Nat.Prime (6 * 122 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 122 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 122 ∧ Nat.Prime (6 * (122 - d) + 5) ∧ Nat.Prime (6 * (122 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_123 (_ : Nat.Prime (6 * 123 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 123 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 123 ∧ Nat.Prime (6 * (123 - d) + 5) ∧ Nat.Prime (6 * (123 + d) + 5) :=
  absurd (by norm_num) h2
private theorem exists_124 (hp : Nat.Prime (6 * 124 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 124 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 124 ∧ Nat.Prime (6 * (124 - d) + 5) ∧ Nat.Prime (6 * (124 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_125 (hp : Nat.Prime (6 * 125 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 125 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 125 ∧ Nat.Prime (6 * (125 - d) + 5) ∧ Nat.Prime (6 * (125 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_126 (_ : Nat.Prime (6 * 126 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 126 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 126 ∧ Nat.Prime (6 * (126 - d) + 5) ∧ Nat.Prime (6 * (126 + d) + 5) :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 (hp : Nat.Prime (6 * 127 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 127 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 127 ∧ Nat.Prime (6 * (127 - d) + 5) ∧ Nat.Prime (6 * (127 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_128 (_ : Nat.Prime (6 * 128 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 128 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 128 ∧ Nat.Prime (6 * (128 - d) + 5) ∧ Nat.Prime (6 * (128 + d) + 5) :=
  absurd (by norm_num) h2
private theorem exists_129 (hp : Nat.Prime (6 * 129 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 129 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 129 ∧ Nat.Prime (6 * (129 - d) + 5) ∧ Nat.Prime (6 * (129 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_130 (hp : Nat.Prime (6 * 130 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 130 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 130 ∧ Nat.Prime (6 * (130 - d) + 5) ∧ Nat.Prime (6 * (130 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_131 (hp : Nat.Prime (6 * 131 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 131 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 131 ∧ Nat.Prime (6 * (131 - d) + 5) ∧ Nat.Prime (6 * (131 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_132 (_ : Nat.Prime (6 * 132 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 132 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 132 ∧ Nat.Prime (6 * (132 - d) + 5) ∧ Nat.Prime (6 * (132 + d) + 5) :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (hp : Nat.Prime (6 * 133 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 133 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 133 ∧ Nat.Prime (6 * (133 - d) + 5) ∧ Nat.Prime (6 * (133 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_134 (_ : Nat.Prime (6 * 134 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 134 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 134 ∧ Nat.Prime (6 * (134 - d) + 5) ∧ Nat.Prime (6 * (134 + d) + 5) :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (hp : Nat.Prime (6 * 135 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 135 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 135 ∧ Nat.Prime (6 * (135 - d) + 5) ∧ Nat.Prime (6 * (135 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_136 (_ : Nat.Prime (6 * 136 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 136 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 136 ∧ Nat.Prime (6 * (136 - d) + 5) ∧ Nat.Prime (6 * (136 + d) + 5) :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (_ : Nat.Prime (6 * 137 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 137 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 137 ∧ Nat.Prime (6 * (137 - d) + 5) ∧ Nat.Prime (6 * (137 + d) + 5) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (hp : Nat.Prime (6 * 138 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 138 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 138 ∧ Nat.Prime (6 * (138 - d) + 5) ∧ Nat.Prime (6 * (138 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_139 (_ : Nat.Prime (6 * 139 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 139 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 139 ∧ Nat.Prime (6 * (139 - d) + 5) ∧ Nat.Prime (6 * (139 + d) + 5) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hp : Nat.Prime (6 * 140 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 140 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 140 ∧ Nat.Prime (6 * (140 - d) + 5) ∧ Nat.Prime (6 * (140 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_141 (hp : Nat.Prime (6 * 141 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 141 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 141 ∧ Nat.Prime (6 * (141 - d) + 5) ∧ Nat.Prime (6 * (141 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_142 (_ : Nat.Prime (6 * 142 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 142 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 142 ∧ Nat.Prime (6 * (142 - d) + 5) ∧ Nat.Prime (6 * (142 + d) + 5) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (_ : Nat.Prime (6 * 143 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 143 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 143 ∧ Nat.Prime (6 * (143 - d) + 5) ∧ Nat.Prime (6 * (143 + d) + 5) :=
  absurd (by norm_num) h2
private theorem exists_144 (hp : Nat.Prime (6 * 144 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 144 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 144 ∧ Nat.Prime (6 * (144 - d) + 5) ∧ Nat.Prime (6 * (144 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_145 (hp : Nat.Prime (6 * 145 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 145 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 145 ∧ Nat.Prime (6 * (145 - d) + 5) ∧ Nat.Prime (6 * (145 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_146 (_ : Nat.Prime (6 * 146 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 146 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 146 ∧ Nat.Prime (6 * (146 - d) + 5) ∧ Nat.Prime (6 * (146 + d) + 5) :=
  absurd (by norm_num) h2
private theorem exists_147 (_ : Nat.Prime (6 * 147 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 147 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 147 ∧ Nat.Prime (6 * (147 - d) + 5) ∧ Nat.Prime (6 * (147 + d) + 5) :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (hp : Nat.Prime (6 * 148 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 148 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 148 ∧ Nat.Prime (6 * (148 - d) + 5) ∧ Nat.Prime (6 * (148 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_149 (hp : Nat.Prime (6 * 149 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 149 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 149 ∧ Nat.Prime (6 * (149 - d) + 5) ∧ Nat.Prime (6 * (149 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_150 (hp : Nat.Prime (6 * 150 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 150 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 150 ∧ Nat.Prime (6 * (150 - d) + 5) ∧ Nat.Prime (6 * (150 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_151 (_ : Nat.Prime (6 * 151 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 151 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 151 ∧ Nat.Prime (6 * (151 - d) + 5) ∧ Nat.Prime (6 * (151 + d) + 5) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (hp : Nat.Prime (6 * 152 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 152 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 152 ∧ Nat.Prime (6 * (152 - d) + 5) ∧ Nat.Prime (6 * (152 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_153 (hp : Nat.Prime (6 * 153 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 153 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 153 ∧ Nat.Prime (6 * (153 - d) + 5) ∧ Nat.Prime (6 * (153 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_154 (_ : Nat.Prime (6 * 154 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 154 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 154 ∧ Nat.Prime (6 * (154 - d) + 5) ∧ Nat.Prime (6 * (154 + d) + 5) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 (hp : Nat.Prime (6 * 155 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 155 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 155 ∧ Nat.Prime (6 * (155 - d) + 5) ∧ Nat.Prime (6 * (155 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_156 (_ : Nat.Prime (6 * 156 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 156 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 156 ∧ Nat.Prime (6 * (156 - d) + 5) ∧ Nat.Prime (6 * (156 + d) + 5) :=
  absurd (by norm_num) h2
private theorem exists_157 (_ : Nat.Prime (6 * 157 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 157 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 157 ∧ Nat.Prime (6 * (157 - d) + 5) ∧ Nat.Prime (6 * (157 + d) + 5) :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 (_ : Nat.Prime (6 * 158 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 158 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 158 ∧ Nat.Prime (6 * (158 - d) + 5) ∧ Nat.Prime (6 * (158 + d) + 5) :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 (hp : Nat.Prime (6 * 159 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 159 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 159 ∧ Nat.Prime (6 * (159 - d) + 5) ∧ Nat.Prime (6 * (159 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_160 (hp : Nat.Prime (6 * 160 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 160 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 160 ∧ Nat.Prime (6 * (160 - d) + 5) ∧ Nat.Prime (6 * (160 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_161 (_ : Nat.Prime (6 * 161 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 161 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 161 ∧ Nat.Prime (6 * (161 - d) + 5) ∧ Nat.Prime (6 * (161 + d) + 5) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_162 (_ : Nat.Prime (6 * 162 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 162 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 162 ∧ Nat.Prime (6 * (162 - d) + 5) ∧ Nat.Prime (6 * (162 + d) + 5) :=
  absurd (by norm_num) h2
private theorem exists_163 (_ : Nat.Prime (6 * 163 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 163 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 163 ∧ Nat.Prime (6 * (163 - d) + 5) ∧ Nat.Prime (6 * (163 + d) + 5) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 (hp : Nat.Prime (6 * 164 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 164 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 164 ∧ Nat.Prime (6 * (164 - d) + 5) ∧ Nat.Prime (6 * (164 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_165 (hp : Nat.Prime (6 * 165 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 165 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 165 ∧ Nat.Prime (6 * (165 - d) + 5) ∧ Nat.Prime (6 * (165 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_166 (hp : Nat.Prime (6 * 166 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 166 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 166 ∧ Nat.Prime (6 * (166 - d) + 5) ∧ Nat.Prime (6 * (166 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_167 (hp : Nat.Prime (6 * 167 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 167 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 167 ∧ Nat.Prime (6 * (167 - d) + 5) ∧ Nat.Prime (6 * (167 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_168 (_ : Nat.Prime (6 * 168 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 168 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 168 ∧ Nat.Prime (6 * (168 - d) + 5) ∧ Nat.Prime (6 * (168 + d) + 5) :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_169 (_ : Nat.Prime (6 * 169 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 169 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 169 ∧ Nat.Prime (6 * (169 - d) + 5) ∧ Nat.Prime (6 * (169 + d) + 5) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_170 (hp : Nat.Prime (6 * 170 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 170 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 170 ∧ Nat.Prime (6 * (170 - d) + 5) ∧ Nat.Prime (6 * (170 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_171 (_ : Nat.Prime (6 * 171 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 171 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 171 ∧ Nat.Prime (6 * (171 - d) + 5) ∧ Nat.Prime (6 * (171 + d) + 5) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_172 (hp : Nat.Prime (6 * 172 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 172 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 172 ∧ Nat.Prime (6 * (172 - d) + 5) ∧ Nat.Prime (6 * (172 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_173 (hp : Nat.Prime (6 * 173 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 173 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 173 ∧ Nat.Prime (6 * (173 - d) + 5) ∧ Nat.Prime (6 * (173 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_174 (_ : Nat.Prime (6 * 174 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 174 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 174 ∧ Nat.Prime (6 * (174 - d) + 5) ∧ Nat.Prime (6 * (174 + d) + 5) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_175 (hp : Nat.Prime (6 * 175 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 175 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 175 ∧ Nat.Prime (6 * (175 - d) + 5) ∧ Nat.Prime (6 * (175 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_176 (_ : Nat.Prime (6 * 176 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 176 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 176 ∧ Nat.Prime (6 * (176 - d) + 5) ∧ Nat.Prime (6 * (176 + d) + 5) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_177 (hp : Nat.Prime (6 * 177 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 177 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 177 ∧ Nat.Prime (6 * (177 - d) + 5) ∧ Nat.Prime (6 * (177 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_178 (hp : Nat.Prime (6 * 178 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 178 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 178 ∧ Nat.Prime (6 * (178 - d) + 5) ∧ Nat.Prime (6 * (178 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_179 (hp : Nat.Prime (6 * 179 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 179 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 179 ∧ Nat.Prime (6 * (179 - d) + 5) ∧ Nat.Prime (6 * (179 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_180 (hp : Nat.Prime (6 * 180 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 180 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 180 ∧ Nat.Prime (6 * (180 - d) + 5) ∧ Nat.Prime (6 * (180 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_181 (_ : Nat.Prime (6 * 181 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 181 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 181 ∧ Nat.Prime (6 * (181 - d) + 5) ∧ Nat.Prime (6 * (181 + d) + 5) :=
  absurd (by norm_num) h2
private theorem exists_182 (_ : Nat.Prime (6 * 182 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 182 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 182 ∧ Nat.Prime (6 * (182 - d) + 5) ∧ Nat.Prime (6 * (182 + d) + 5) :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_183 (_ : Nat.Prime (6 * 183 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 183 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 183 ∧ Nat.Prime (6 * (183 - d) + 5) ∧ Nat.Prime (6 * (183 + d) + 5) :=
  absurd (by norm_num) h2
private theorem exists_184 (_ : Nat.Prime (6 * 184 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 184 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 184 ∧ Nat.Prime (6 * (184 - d) + 5) ∧ Nat.Prime (6 * (184 + d) + 5) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_185 (hp : Nat.Prime (6 * 185 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 185 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 185 ∧ Nat.Prime (6 * (185 - d) + 5) ∧ Nat.Prime (6 * (185 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_186 (hp : Nat.Prime (6 * 186 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 186 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 186 ∧ Nat.Prime (6 * (186 - d) + 5) ∧ Nat.Prime (6 * (186 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_187 (hp : Nat.Prime (6 * 187 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 187 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 187 ∧ Nat.Prime (6 * (187 - d) + 5) ∧ Nat.Prime (6 * (187 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_188 (hp : Nat.Prime (6 * 188 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 188 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 188 ∧ Nat.Prime (6 * (188 - d) + 5) ∧ Nat.Prime (6 * (188 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_189 (hp : Nat.Prime (6 * 189 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 189 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 189 ∧ Nat.Prime (6 * (189 - d) + 5) ∧ Nat.Prime (6 * (189 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_190 (hp : Nat.Prime (6 * 190 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 190 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 190 ∧ Nat.Prime (6 * (190 - d) + 5) ∧ Nat.Prime (6 * (190 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_191 (_ : Nat.Prime (6 * 191 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 191 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 191 ∧ Nat.Prime (6 * (191 - d) + 5) ∧ Nat.Prime (6 * (191 + d) + 5) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 (hp : Nat.Prime (6 * 192 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 192 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 192 ∧ Nat.Prime (6 * (192 - d) + 5) ∧ Nat.Prime (6 * (192 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_193 (_ : Nat.Prime (6 * 193 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 193 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 193 ∧ Nat.Prime (6 * (193 - d) + 5) ∧ Nat.Prime (6 * (193 + d) + 5) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 (hp : Nat.Prime (6 * 194 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 194 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 194 ∧ Nat.Prime (6 * (194 - d) + 5) ∧ Nat.Prime (6 * (194 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_195 (hp : Nat.Prime (6 * 195 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 195 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 195 ∧ Nat.Prime (6 * (195 - d) + 5) ∧ Nat.Prime (6 * (195 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_196 (_ : Nat.Prime (6 * 196 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 196 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 196 ∧ Nat.Prime (6 * (196 - d) + 5) ∧ Nat.Prime (6 * (196 + d) + 5) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_197 (_ : Nat.Prime (6 * 197 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 197 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 197 ∧ Nat.Prime (6 * (197 - d) + 5) ∧ Nat.Prime (6 * (197 + d) + 5) :=
  absurd (by norm_num) h2
private theorem exists_198 (_ : Nat.Prime (6 * 198 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 198 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 198 ∧ Nat.Prime (6 * (198 - d) + 5) ∧ Nat.Prime (6 * (198 + d) + 5) :=
  absurd (by norm_num) h2
private theorem exists_199 (hp : Nat.Prime (6 * 199 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 199 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 199 ∧ Nat.Prime (6 * (199 - d) + 5) ∧ Nat.Prime (6 * (199 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_200 (hp : Nat.Prime (6 * 200 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 200 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 200 ∧ Nat.Prime (6 * (200 - d) + 5) ∧ Nat.Prime (6 * (200 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_201 (hp : Nat.Prime (6 * 201 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 201 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 201 ∧ Nat.Prime (6 * (201 - d) + 5) ∧ Nat.Prime (6 * (201 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_202 (_ : Nat.Prime (6 * 202 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 202 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 202 ∧ Nat.Prime (6 * (202 - d) + 5) ∧ Nat.Prime (6 * (202 + d) + 5) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_203 (_ : Nat.Prime (6 * 203 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 203 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 203 ∧ Nat.Prime (6 * (203 - d) + 5) ∧ Nat.Prime (6 * (203 + d) + 5) :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_204 (_ : Nat.Prime (6 * 204 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 204 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 204 ∧ Nat.Prime (6 * (204 - d) + 5) ∧ Nat.Prime (6 * (204 + d) + 5) :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_205 (hp : Nat.Prime (6 * 205 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 205 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 205 ∧ Nat.Prime (6 * (205 - d) + 5) ∧ Nat.Prime (6 * (205 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_206 (hp : Nat.Prime (6 * 206 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 206 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 206 ∧ Nat.Prime (6 * (206 - d) + 5) ∧ Nat.Prime (6 * (206 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_207 (hp : Nat.Prime (6 * 207 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 207 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 207 ∧ Nat.Prime (6 * (207 - d) + 5) ∧ Nat.Prime (6 * (207 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_208 (hp : Nat.Prime (6 * 208 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 208 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 208 ∧ Nat.Prime (6 * (208 - d) + 5) ∧ Nat.Prime (6 * (208 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_209 (_ : Nat.Prime (6 * 209 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 209 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 209 ∧ Nat.Prime (6 * (209 - d) + 5) ∧ Nat.Prime (6 * (209 + d) + 5) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_210 (hp : Nat.Prime (6 * 210 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 210 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 210 ∧ Nat.Prime (6 * (210 - d) + 5) ∧ Nat.Prime (6 * (210 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_211 (hp : Nat.Prime (6 * 211 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 211 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 211 ∧ Nat.Prime (6 * (211 - d) + 5) ∧ Nat.Prime (6 * (211 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_212 (_ : Nat.Prime (6 * 212 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 212 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 212 ∧ Nat.Prime (6 * (212 - d) + 5) ∧ Nat.Prime (6 * (212 + d) + 5) :=
  absurd (by norm_num) h2
private theorem exists_213 (_ : Nat.Prime (6 * 213 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 213 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 213 ∧ Nat.Prime (6 * (213 - d) + 5) ∧ Nat.Prime (6 * (213 + d) + 5) :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_214 (_ : Nat.Prime (6 * 214 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 214 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 214 ∧ Nat.Prime (6 * (214 - d) + 5) ∧ Nat.Prime (6 * (214 + d) + 5) :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_215 (hp : Nat.Prime (6 * 215 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 215 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 215 ∧ Nat.Prime (6 * (215 - d) + 5) ∧ Nat.Prime (6 * (215 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_216 (_ : Nat.Prime (6 * 216 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 216 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 216 ∧ Nat.Prime (6 * (216 - d) + 5) ∧ Nat.Prime (6 * (216 + d) + 5) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_217 (_ : Nat.Prime (6 * 217 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 217 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 217 ∧ Nat.Prime (6 * (217 - d) + 5) ∧ Nat.Prime (6 * (217 + d) + 5) :=
  ⟨20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_218 (hp : Nat.Prime (6 * 218 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 218 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 218 ∧ Nat.Prime (6 * (218 - d) + 5) ∧ Nat.Prime (6 * (218 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_219 (_ : Nat.Prime (6 * 219 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 219 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 219 ∧ Nat.Prime (6 * (219 - d) + 5) ∧ Nat.Prime (6 * (219 + d) + 5) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_220 (hp : Nat.Prime (6 * 220 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 220 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 220 ∧ Nat.Prime (6 * (220 - d) + 5) ∧ Nat.Prime (6 * (220 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_221 (hp : Nat.Prime (6 * 221 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 221 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 221 ∧ Nat.Prime (6 * (221 - d) + 5) ∧ Nat.Prime (6 * (221 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_222 (hp : Nat.Prime (6 * 222 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 222 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 222 ∧ Nat.Prime (6 * (222 - d) + 5) ∧ Nat.Prime (6 * (222 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_223 (hp : Nat.Prime (6 * 223 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 223 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 223 ∧ Nat.Prime (6 * (223 - d) + 5) ∧ Nat.Prime (6 * (223 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_224 (hp : Nat.Prime (6 * 224 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 224 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 224 ∧ Nat.Prime (6 * (224 - d) + 5) ∧ Nat.Prime (6 * (224 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_225 (hp : Nat.Prime (6 * 225 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 225 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 225 ∧ Nat.Prime (6 * (225 - d) + 5) ∧ Nat.Prime (6 * (225 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_226 (_ : Nat.Prime (6 * 226 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 226 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 226 ∧ Nat.Prime (6 * (226 - d) + 5) ∧ Nat.Prime (6 * (226 + d) + 5) :=
  absurd (by norm_num) h2
private theorem exists_227 (_ : Nat.Prime (6 * 227 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 227 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 227 ∧ Nat.Prime (6 * (227 - d) + 5) ∧ Nat.Prime (6 * (227 + d) + 5) :=
  absurd (by norm_num) h2
private theorem exists_228 (_ : Nat.Prime (6 * 228 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 228 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 228 ∧ Nat.Prime (6 * (228 - d) + 5) ∧ Nat.Prime (6 * (228 + d) + 5) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_229 (hp : Nat.Prime (6 * 229 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 229 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 229 ∧ Nat.Prime (6 * (229 - d) + 5) ∧ Nat.Prime (6 * (229 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_230 (hp : Nat.Prime (6 * 230 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 230 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 230 ∧ Nat.Prime (6 * (230 - d) + 5) ∧ Nat.Prime (6 * (230 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_231 (hp : Nat.Prime (6 * 231 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 231 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 231 ∧ Nat.Prime (6 * (231 - d) + 5) ∧ Nat.Prime (6 * (231 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_232 (hp : Nat.Prime (6 * 232 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 232 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 232 ∧ Nat.Prime (6 * (232 - d) + 5) ∧ Nat.Prime (6 * (232 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_233 (hp : Nat.Prime (6 * 233 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 233 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 233 ∧ Nat.Prime (6 * (233 - d) + 5) ∧ Nat.Prime (6 * (233 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_234 (_ : Nat.Prime (6 * 234 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 234 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 234 ∧ Nat.Prime (6 * (234 - d) + 5) ∧ Nat.Prime (6 * (234 + d) + 5) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_235 (hp : Nat.Prime (6 * 235 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 235 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 235 ∧ Nat.Prime (6 * (235 - d) + 5) ∧ Nat.Prime (6 * (235 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_236 (hp : Nat.Prime (6 * 236 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 236 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 236 ∧ Nat.Prime (6 * (236 - d) + 5) ∧ Nat.Prime (6 * (236 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_237 (_ : Nat.Prime (6 * 237 + 5)) (h2 : ¬ Nat.Prime (2 * (6 * 237 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 237 ∧ Nat.Prime (6 * (237 - d) + 5) ∧ Nat.Prime (6 * (237 + d) + 5) :=
  absurd (by norm_num) h2
private theorem exists_238 (_ : Nat.Prime (6 * 238 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 238 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 238 ∧ Nat.Prime (6 * (238 - d) + 5) ∧ Nat.Prime (6 * (238 + d) + 5) :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_239 (_ : Nat.Prime (6 * 239 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 239 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 239 ∧ Nat.Prime (6 * (239 - d) + 5) ∧ Nat.Prime (6 * (239 + d) + 5) :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_240 (hp : Nat.Prime (6 * 240 + 5)) (_ : ¬ Nat.Prime (2 * (6 * 240 + 5) - 3)) : ∃ d : ℕ, 0 < d ∧ d ≤ 240 ∧ Nat.Prime (6 * (240 - d) + 5) ∧ Nat.Prime (6 * (240 + d) + 5) :=
  absurd hp (by norm_num)
private theorem exists_block_90_109 (m : ℕ) (hlo : 90 ≤ m) (hhi : m ≤ 109) (hp : Nat.Prime (6 * m + 5)) (h2 : ¬ Nat.Prime (2 * (6 * m + 5) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5) := by
  interval_cases m
  · exact exists_90 hp h2
  · exact exists_91 hp h2
  · exact exists_92 hp h2
  · exact exists_93 hp h2
  · exact exists_94 hp h2
  · exact exists_95 hp h2
  · exact exists_96 hp h2
  · exact exists_97 hp h2
  · exact exists_98 hp h2
  · exact exists_99 hp h2
  · exact exists_100 hp h2
  · exact exists_101 hp h2
  · exact exists_102 hp h2
  · exact exists_103 hp h2
  · exact exists_104 hp h2
  · exact exists_105 hp h2
  · exact exists_106 hp h2
  · exact exists_107 hp h2
  · exact exists_108 hp h2
  · exact exists_109 hp h2
private theorem exists_block_110_129 (m : ℕ) (hlo : 110 ≤ m) (hhi : m ≤ 129) (hp : Nat.Prime (6 * m + 5)) (h2 : ¬ Nat.Prime (2 * (6 * m + 5) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5) := by
  interval_cases m
  · exact exists_110 hp h2
  · exact exists_111 hp h2
  · exact exists_112 hp h2
  · exact exists_113 hp h2
  · exact exists_114 hp h2
  · exact exists_115 hp h2
  · exact exists_116 hp h2
  · exact exists_117 hp h2
  · exact exists_118 hp h2
  · exact exists_119 hp h2
  · exact exists_120 hp h2
  · exact exists_121 hp h2
  · exact exists_122 hp h2
  · exact exists_123 hp h2
  · exact exists_124 hp h2
  · exact exists_125 hp h2
  · exact exists_126 hp h2
  · exact exists_127 hp h2
  · exact exists_128 hp h2
  · exact exists_129 hp h2
private theorem exists_block_130_149 (m : ℕ) (hlo : 130 ≤ m) (hhi : m ≤ 149) (hp : Nat.Prime (6 * m + 5)) (h2 : ¬ Nat.Prime (2 * (6 * m + 5) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5) := by
  interval_cases m
  · exact exists_130 hp h2
  · exact exists_131 hp h2
  · exact exists_132 hp h2
  · exact exists_133 hp h2
  · exact exists_134 hp h2
  · exact exists_135 hp h2
  · exact exists_136 hp h2
  · exact exists_137 hp h2
  · exact exists_138 hp h2
  · exact exists_139 hp h2
  · exact exists_140 hp h2
  · exact exists_141 hp h2
  · exact exists_142 hp h2
  · exact exists_143 hp h2
  · exact exists_144 hp h2
  · exact exists_145 hp h2
  · exact exists_146 hp h2
  · exact exists_147 hp h2
  · exact exists_148 hp h2
  · exact exists_149 hp h2
private theorem exists_block_150_169 (m : ℕ) (hlo : 150 ≤ m) (hhi : m ≤ 169) (hp : Nat.Prime (6 * m + 5)) (h2 : ¬ Nat.Prime (2 * (6 * m + 5) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5) := by
  interval_cases m
  · exact exists_150 hp h2
  · exact exists_151 hp h2
  · exact exists_152 hp h2
  · exact exists_153 hp h2
  · exact exists_154 hp h2
  · exact exists_155 hp h2
  · exact exists_156 hp h2
  · exact exists_157 hp h2
  · exact exists_158 hp h2
  · exact exists_159 hp h2
  · exact exists_160 hp h2
  · exact exists_161 hp h2
  · exact exists_162 hp h2
  · exact exists_163 hp h2
  · exact exists_164 hp h2
  · exact exists_165 hp h2
  · exact exists_166 hp h2
  · exact exists_167 hp h2
  · exact exists_168 hp h2
  · exact exists_169 hp h2
private theorem exists_block_170_189 (m : ℕ) (hlo : 170 ≤ m) (hhi : m ≤ 189) (hp : Nat.Prime (6 * m + 5)) (h2 : ¬ Nat.Prime (2 * (6 * m + 5) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5) := by
  interval_cases m
  · exact exists_170 hp h2
  · exact exists_171 hp h2
  · exact exists_172 hp h2
  · exact exists_173 hp h2
  · exact exists_174 hp h2
  · exact exists_175 hp h2
  · exact exists_176 hp h2
  · exact exists_177 hp h2
  · exact exists_178 hp h2
  · exact exists_179 hp h2
  · exact exists_180 hp h2
  · exact exists_181 hp h2
  · exact exists_182 hp h2
  · exact exists_183 hp h2
  · exact exists_184 hp h2
  · exact exists_185 hp h2
  · exact exists_186 hp h2
  · exact exists_187 hp h2
  · exact exists_188 hp h2
  · exact exists_189 hp h2
private theorem exists_block_190_209 (m : ℕ) (hlo : 190 ≤ m) (hhi : m ≤ 209) (hp : Nat.Prime (6 * m + 5)) (h2 : ¬ Nat.Prime (2 * (6 * m + 5) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5) := by
  interval_cases m
  · exact exists_190 hp h2
  · exact exists_191 hp h2
  · exact exists_192 hp h2
  · exact exists_193 hp h2
  · exact exists_194 hp h2
  · exact exists_195 hp h2
  · exact exists_196 hp h2
  · exact exists_197 hp h2
  · exact exists_198 hp h2
  · exact exists_199 hp h2
  · exact exists_200 hp h2
  · exact exists_201 hp h2
  · exact exists_202 hp h2
  · exact exists_203 hp h2
  · exact exists_204 hp h2
  · exact exists_205 hp h2
  · exact exists_206 hp h2
  · exact exists_207 hp h2
  · exact exists_208 hp h2
  · exact exists_209 hp h2
private theorem exists_block_210_229 (m : ℕ) (hlo : 210 ≤ m) (hhi : m ≤ 229) (hp : Nat.Prime (6 * m + 5)) (h2 : ¬ Nat.Prime (2 * (6 * m + 5) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5) := by
  interval_cases m
  · exact exists_210 hp h2
  · exact exists_211 hp h2
  · exact exists_212 hp h2
  · exact exists_213 hp h2
  · exact exists_214 hp h2
  · exact exists_215 hp h2
  · exact exists_216 hp h2
  · exact exists_217 hp h2
  · exact exists_218 hp h2
  · exact exists_219 hp h2
  · exact exists_220 hp h2
  · exact exists_221 hp h2
  · exact exists_222 hp h2
  · exact exists_223 hp h2
  · exact exists_224 hp h2
  · exact exists_225 hp h2
  · exact exists_226 hp h2
  · exact exists_227 hp h2
  · exact exists_228 hp h2
  · exact exists_229 hp h2
private theorem exists_block_230_240 (m : ℕ) (hlo : 230 ≤ m) (hhi : m ≤ 240) (hp : Nat.Prime (6 * m + 5)) (h2 : ¬ Nat.Prime (2 * (6 * m + 5) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5) := by
  interval_cases m
  · exact exists_230 hp h2
  · exact exists_231 hp h2
  · exact exists_232 hp h2
  · exact exists_233 hp h2
  · exact exists_234 hp h2
  · exact exists_235 hp h2
  · exact exists_236 hp h2
  · exact exists_237 hp h2
  · exact exists_238 hp h2
  · exact exists_239 hp h2
  · exact exists_240 hp h2

private theorem exists_of_range (m : ℕ) (hn : 89 < m) (hN : m ≤ 240) (hp : Nat.Prime (6 * m + 5)) (h2 : ¬ Nat.Prime (2 * (6 * m + 5) - 3)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5) := by
  rcases Nat.lt_or_ge m 110 with h110 | h110
  · exact exists_block_90_109 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h110) hp h2
  rcases Nat.lt_or_ge m 130 with h130 | h130
  · exact exists_block_110_129 m h110 (Nat.lt_succ_iff.mp h130) hp h2
  rcases Nat.lt_or_ge m 150 with h150 | h150
  · exact exists_block_130_149 m h130 (Nat.lt_succ_iff.mp h150) hp h2
  rcases Nat.lt_or_ge m 170 with h170 | h170
  · exact exists_block_150_169 m h150 (Nat.lt_succ_iff.mp h170) hp h2
  rcases Nat.lt_or_ge m 190 with h190 | h190
  · exact exists_block_170_189 m h170 (Nat.lt_succ_iff.mp h190) hp h2
  rcases Nat.lt_or_ge m 210 with h210 | h210
  · exact exists_block_190_209 m h190 (Nat.lt_succ_iff.mp h210) hp h2
  rcases Nat.lt_or_ge m 230 with h230 | h230
  · exact exists_block_210_229 m h210 (Nat.lt_succ_iff.mp h230) hp h2
  exact exists_block_230_240 m h230 hN hp h2

def H1 : Prop :=
  ∀ m : ℕ, 541 < 6 * m + 5 → m ≤ 240 → Nat.Prime (6 * m + 5) → ¬ Nat.Prime (2 * (6 * m + 5) - 3) → ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5)

def H2 : Prop :=
  ∀ m : ℕ, 240 < m → Nat.Prime (6 * m + 5) → ¬ Nat.Prime (2 * (6 * m + 5) - 3) → ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ Nat.Prime (6 * (m - d) + 5) ∧ Nat.Prime (6 * (m + d) + 5)

theorem H1_holds : H1 := by
  intro m hm hN hp h2
  exact exists_of_range m (by omega) hN hp h2

theorem main : H1 → H2 → OMA.R_oeis_a092940_R1_H2_R1.H2 := by
  intro h1 h2 m hm hp hn2
  rcases Nat.lt_or_ge 240 m with h | h
  · exact h2 m h hp hn2
  · exact h1 m hm h hp hn2

end OMA.R_oeis_a092940_R1_H2_R1_H2_R1
