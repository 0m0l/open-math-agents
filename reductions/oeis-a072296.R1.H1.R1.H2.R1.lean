import OMAReductions.R_oeis_a072296_R1_H1_R1
import Mathlib

/-
  Every m with 60 < m ≤ 210 and m % 6 ∈ {2, 4} is a sum of two primes.
  The leftover is every such m > 210 (with the parent side conditions).
-/

namespace OMA.R_oeis_a072296_R1_H1_R1_H2_R1

private theorem exists_61 (hm : (61 % 6 = 2 ∨ 61 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 61 :=
  absurd hm (by decide)
private theorem exists_62 (hm : (62 % 6 = 2 ∨ 62 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 62 :=
  ⟨3, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (hm : (63 % 6 = 2 ∨ 63 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 63 :=
  absurd hm (by decide)
private theorem exists_64 (hm : (64 % 6 = 2 ∨ 64 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 64 :=
  ⟨3, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 (hm : (65 % 6 = 2 ∨ 65 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 65 :=
  absurd hm (by decide)
private theorem exists_66 (hm : (66 % 6 = 2 ∨ 66 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 66 :=
  absurd hm (by decide)
private theorem exists_67 (hm : (67 % 6 = 2 ∨ 67 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 67 :=
  absurd hm (by decide)
private theorem exists_68 (hm : (68 % 6 = 2 ∨ 68 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 68 :=
  ⟨7, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (hm : (69 % 6 = 2 ∨ 69 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 69 :=
  absurd hm (by decide)
private theorem exists_70 (hm : (70 % 6 = 2 ∨ 70 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 70 :=
  ⟨3, 67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 (hm : (71 % 6 = 2 ∨ 71 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 71 :=
  absurd hm (by decide)
private theorem exists_72 (hm : (72 % 6 = 2 ∨ 72 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 72 :=
  absurd hm (by decide)
private theorem exists_73 (hm : (73 % 6 = 2 ∨ 73 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 73 :=
  absurd hm (by decide)
private theorem exists_74 (hm : (74 % 6 = 2 ∨ 74 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 74 :=
  ⟨3, 71, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (hm : (75 % 6 = 2 ∨ 75 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 75 :=
  absurd hm (by decide)
private theorem exists_76 (hm : (76 % 6 = 2 ∨ 76 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 76 :=
  ⟨3, 73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 (hm : (77 % 6 = 2 ∨ 77 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 77 :=
  absurd hm (by decide)
private theorem exists_78 (hm : (78 % 6 = 2 ∨ 78 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 78 :=
  absurd hm (by decide)
private theorem exists_79 (hm : (79 % 6 = 2 ∨ 79 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 79 :=
  absurd hm (by decide)
private theorem exists_80 (hm : (80 % 6 = 2 ∨ 80 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 80 :=
  ⟨7, 73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 (hm : (81 % 6 = 2 ∨ 81 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 81 :=
  absurd hm (by decide)
private theorem exists_82 (hm : (82 % 6 = 2 ∨ 82 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 82 :=
  ⟨3, 79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 (hm : (83 % 6 = 2 ∨ 83 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 83 :=
  absurd hm (by decide)
private theorem exists_84 (hm : (84 % 6 = 2 ∨ 84 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 84 :=
  absurd hm (by decide)
private theorem exists_85 (hm : (85 % 6 = 2 ∨ 85 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 85 :=
  absurd hm (by decide)
private theorem exists_86 (hm : (86 % 6 = 2 ∨ 86 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 86 :=
  ⟨3, 83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (hm : (87 % 6 = 2 ∨ 87 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 87 :=
  absurd hm (by decide)
private theorem exists_88 (hm : (88 % 6 = 2 ∨ 88 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 88 :=
  ⟨5, 83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (hm : (89 % 6 = 2 ∨ 89 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 89 :=
  absurd hm (by decide)
private theorem exists_90 (hm : (90 % 6 = 2 ∨ 90 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 90 :=
  absurd hm (by decide)
private theorem exists_91 (hm : (91 % 6 = 2 ∨ 91 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 91 :=
  absurd hm (by decide)
private theorem exists_92 (hm : (92 % 6 = 2 ∨ 92 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 92 :=
  ⟨3, 89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (hm : (93 % 6 = 2 ∨ 93 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 93 :=
  absurd hm (by decide)
private theorem exists_94 (hm : (94 % 6 = 2 ∨ 94 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 94 :=
  ⟨5, 89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (hm : (95 % 6 = 2 ∨ 95 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 95 :=
  absurd hm (by decide)
private theorem exists_96 (hm : (96 % 6 = 2 ∨ 96 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 96 :=
  absurd hm (by decide)
private theorem exists_97 (hm : (97 % 6 = 2 ∨ 97 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 97 :=
  absurd hm (by decide)
private theorem exists_98 (hm : (98 % 6 = 2 ∨ 98 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 98 :=
  ⟨19, 79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (hm : (99 % 6 = 2 ∨ 99 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 99 :=
  absurd hm (by decide)
private theorem exists_100 (hm : (100 % 6 = 2 ∨ 100 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 100 :=
  ⟨3, 97, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 (hm : (101 % 6 = 2 ∨ 101 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 101 :=
  absurd hm (by decide)
private theorem exists_102 (hm : (102 % 6 = 2 ∨ 102 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 102 :=
  absurd hm (by decide)
private theorem exists_103 (hm : (103 % 6 = 2 ∨ 103 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 103 :=
  absurd hm (by decide)
private theorem exists_104 (hm : (104 % 6 = 2 ∨ 104 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 104 :=
  ⟨3, 101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (hm : (105 % 6 = 2 ∨ 105 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 105 :=
  absurd hm (by decide)
private theorem exists_106 (hm : (106 % 6 = 2 ∨ 106 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 106 :=
  ⟨3, 103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (hm : (107 % 6 = 2 ∨ 107 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 107 :=
  absurd hm (by decide)
private theorem exists_108 (hm : (108 % 6 = 2 ∨ 108 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 108 :=
  absurd hm (by decide)
private theorem exists_109 (hm : (109 % 6 = 2 ∨ 109 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 109 :=
  absurd hm (by decide)
private theorem exists_110 (hm : (110 % 6 = 2 ∨ 110 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 110 :=
  ⟨3, 107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 (hm : (111 % 6 = 2 ∨ 111 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 111 :=
  absurd hm (by decide)
private theorem exists_112 (hm : (112 % 6 = 2 ∨ 112 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 112 :=
  ⟨3, 109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (hm : (113 % 6 = 2 ∨ 113 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 113 :=
  absurd hm (by decide)
private theorem exists_114 (hm : (114 % 6 = 2 ∨ 114 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 114 :=
  absurd hm (by decide)
private theorem exists_115 (hm : (115 % 6 = 2 ∨ 115 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 115 :=
  absurd hm (by decide)
private theorem exists_116 (hm : (116 % 6 = 2 ∨ 116 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 116 :=
  ⟨3, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (hm : (117 % 6 = 2 ∨ 117 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 117 :=
  absurd hm (by decide)
private theorem exists_118 (hm : (118 % 6 = 2 ∨ 118 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 118 :=
  ⟨5, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (hm : (119 % 6 = 2 ∨ 119 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 119 :=
  absurd hm (by decide)
private theorem exists_120 (hm : (120 % 6 = 2 ∨ 120 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 120 :=
  absurd hm (by decide)
private theorem exists_121 (hm : (121 % 6 = 2 ∨ 121 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 121 :=
  absurd hm (by decide)
private theorem exists_122 (hm : (122 % 6 = 2 ∨ 122 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 122 :=
  ⟨13, 109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 (hm : (123 % 6 = 2 ∨ 123 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 123 :=
  absurd hm (by decide)
private theorem exists_124 (hm : (124 % 6 = 2 ∨ 124 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 124 :=
  ⟨11, 113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 (hm : (125 % 6 = 2 ∨ 125 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 125 :=
  absurd hm (by decide)
private theorem exists_126 (hm : (126 % 6 = 2 ∨ 126 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 126 :=
  absurd hm (by decide)
private theorem exists_127 (hm : (127 % 6 = 2 ∨ 127 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 127 :=
  absurd hm (by decide)
private theorem exists_128 (hm : (128 % 6 = 2 ∨ 128 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 128 :=
  ⟨19, 109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 (hm : (129 % 6 = 2 ∨ 129 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 129 :=
  absurd hm (by decide)
private theorem exists_130 (hm : (130 % 6 = 2 ∨ 130 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 130 :=
  ⟨3, 127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (hm : (131 % 6 = 2 ∨ 131 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 131 :=
  absurd hm (by decide)
private theorem exists_132 (hm : (132 % 6 = 2 ∨ 132 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 132 :=
  absurd hm (by decide)
private theorem exists_133 (hm : (133 % 6 = 2 ∨ 133 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 133 :=
  absurd hm (by decide)
private theorem exists_134 (hm : (134 % 6 = 2 ∨ 134 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 134 :=
  ⟨3, 131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (hm : (135 % 6 = 2 ∨ 135 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 135 :=
  absurd hm (by decide)
private theorem exists_136 (hm : (136 % 6 = 2 ∨ 136 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 136 :=
  ⟨5, 131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (hm : (137 % 6 = 2 ∨ 137 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 137 :=
  absurd hm (by decide)
private theorem exists_138 (hm : (138 % 6 = 2 ∨ 138 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 138 :=
  absurd hm (by decide)
private theorem exists_139 (hm : (139 % 6 = 2 ∨ 139 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 139 :=
  absurd hm (by decide)
private theorem exists_140 (hm : (140 % 6 = 2 ∨ 140 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 140 :=
  ⟨3, 137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (hm : (141 % 6 = 2 ∨ 141 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 141 :=
  absurd hm (by decide)
private theorem exists_142 (hm : (142 % 6 = 2 ∨ 142 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 142 :=
  ⟨3, 139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (hm : (143 % 6 = 2 ∨ 143 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 143 :=
  absurd hm (by decide)
private theorem exists_144 (hm : (144 % 6 = 2 ∨ 144 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 144 :=
  absurd hm (by decide)
private theorem exists_145 (hm : (145 % 6 = 2 ∨ 145 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 145 :=
  absurd hm (by decide)
private theorem exists_146 (hm : (146 % 6 = 2 ∨ 146 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 146 :=
  ⟨7, 139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 (hm : (147 % 6 = 2 ∨ 147 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 147 :=
  absurd hm (by decide)
private theorem exists_148 (hm : (148 % 6 = 2 ∨ 148 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 148 :=
  ⟨11, 137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (hm : (149 % 6 = 2 ∨ 149 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 149 :=
  absurd hm (by decide)
private theorem exists_150 (hm : (150 % 6 = 2 ∨ 150 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 150 :=
  absurd hm (by decide)
private theorem exists_151 (hm : (151 % 6 = 2 ∨ 151 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 151 :=
  absurd hm (by decide)
private theorem exists_152 (hm : (152 % 6 = 2 ∨ 152 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 152 :=
  ⟨3, 149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 (hm : (153 % 6 = 2 ∨ 153 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 153 :=
  absurd hm (by decide)
private theorem exists_154 (hm : (154 % 6 = 2 ∨ 154 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 154 :=
  ⟨3, 151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 (hm : (155 % 6 = 2 ∨ 155 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 155 :=
  absurd hm (by decide)
private theorem exists_156 (hm : (156 % 6 = 2 ∨ 156 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 156 :=
  absurd hm (by decide)
private theorem exists_157 (hm : (157 % 6 = 2 ∨ 157 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 157 :=
  absurd hm (by decide)
private theorem exists_158 (hm : (158 % 6 = 2 ∨ 158 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 158 :=
  ⟨7, 151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 (hm : (159 % 6 = 2 ∨ 159 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 159 :=
  absurd hm (by decide)
private theorem exists_160 (hm : (160 % 6 = 2 ∨ 160 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 160 :=
  ⟨3, 157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_161 (hm : (161 % 6 = 2 ∨ 161 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 161 :=
  absurd hm (by decide)
private theorem exists_162 (hm : (162 % 6 = 2 ∨ 162 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 162 :=
  absurd hm (by decide)
private theorem exists_163 (hm : (163 % 6 = 2 ∨ 163 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 163 :=
  absurd hm (by decide)
private theorem exists_164 (hm : (164 % 6 = 2 ∨ 164 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 164 :=
  ⟨7, 157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_165 (hm : (165 % 6 = 2 ∨ 165 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 165 :=
  absurd hm (by decide)
private theorem exists_166 (hm : (166 % 6 = 2 ∨ 166 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 166 :=
  ⟨3, 163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_167 (hm : (167 % 6 = 2 ∨ 167 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 167 :=
  absurd hm (by decide)
private theorem exists_168 (hm : (168 % 6 = 2 ∨ 168 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 168 :=
  absurd hm (by decide)
private theorem exists_169 (hm : (169 % 6 = 2 ∨ 169 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 169 :=
  absurd hm (by decide)
private theorem exists_170 (hm : (170 % 6 = 2 ∨ 170 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 170 :=
  ⟨3, 167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_171 (hm : (171 % 6 = 2 ∨ 171 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 171 :=
  absurd hm (by decide)
private theorem exists_172 (hm : (172 % 6 = 2 ∨ 172 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 172 :=
  ⟨5, 167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_173 (hm : (173 % 6 = 2 ∨ 173 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 173 :=
  absurd hm (by decide)
private theorem exists_174 (hm : (174 % 6 = 2 ∨ 174 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 174 :=
  absurd hm (by decide)
private theorem exists_175 (hm : (175 % 6 = 2 ∨ 175 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 175 :=
  absurd hm (by decide)
private theorem exists_176 (hm : (176 % 6 = 2 ∨ 176 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 176 :=
  ⟨3, 173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_177 (hm : (177 % 6 = 2 ∨ 177 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 177 :=
  absurd hm (by decide)
private theorem exists_178 (hm : (178 % 6 = 2 ∨ 178 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 178 :=
  ⟨5, 173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_179 (hm : (179 % 6 = 2 ∨ 179 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 179 :=
  absurd hm (by decide)
private theorem exists_180 (hm : (180 % 6 = 2 ∨ 180 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 180 :=
  absurd hm (by decide)
private theorem exists_181 (hm : (181 % 6 = 2 ∨ 181 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 181 :=
  absurd hm (by decide)
private theorem exists_182 (hm : (182 % 6 = 2 ∨ 182 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 182 :=
  ⟨3, 179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_183 (hm : (183 % 6 = 2 ∨ 183 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 183 :=
  absurd hm (by decide)
private theorem exists_184 (hm : (184 % 6 = 2 ∨ 184 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 184 :=
  ⟨3, 181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_185 (hm : (185 % 6 = 2 ∨ 185 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 185 :=
  absurd hm (by decide)
private theorem exists_186 (hm : (186 % 6 = 2 ∨ 186 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 186 :=
  absurd hm (by decide)
private theorem exists_187 (hm : (187 % 6 = 2 ∨ 187 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 187 :=
  absurd hm (by decide)
private theorem exists_188 (hm : (188 % 6 = 2 ∨ 188 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 188 :=
  ⟨7, 181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_189 (hm : (189 % 6 = 2 ∨ 189 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 189 :=
  absurd hm (by decide)
private theorem exists_190 (hm : (190 % 6 = 2 ∨ 190 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 190 :=
  ⟨11, 179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_191 (hm : (191 % 6 = 2 ∨ 191 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 191 :=
  absurd hm (by decide)
private theorem exists_192 (hm : (192 % 6 = 2 ∨ 192 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 192 :=
  absurd hm (by decide)
private theorem exists_193 (hm : (193 % 6 = 2 ∨ 193 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 193 :=
  absurd hm (by decide)
private theorem exists_194 (hm : (194 % 6 = 2 ∨ 194 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 194 :=
  ⟨3, 191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_195 (hm : (195 % 6 = 2 ∨ 195 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 195 :=
  absurd hm (by decide)
private theorem exists_196 (hm : (196 % 6 = 2 ∨ 196 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 196 :=
  ⟨3, 193, by norm_num, by norm_num, by norm_num⟩
private theorem exists_197 (hm : (197 % 6 = 2 ∨ 197 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 197 :=
  absurd hm (by decide)
private theorem exists_198 (hm : (198 % 6 = 2 ∨ 198 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 198 :=
  absurd hm (by decide)
private theorem exists_199 (hm : (199 % 6 = 2 ∨ 199 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 199 :=
  absurd hm (by decide)
private theorem exists_200 (hm : (200 % 6 = 2 ∨ 200 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 200 :=
  ⟨3, 197, by norm_num, by norm_num, by norm_num⟩
private theorem exists_201 (hm : (201 % 6 = 2 ∨ 201 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 201 :=
  absurd hm (by decide)
private theorem exists_202 (hm : (202 % 6 = 2 ∨ 202 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 202 :=
  ⟨3, 199, by norm_num, by norm_num, by norm_num⟩
private theorem exists_203 (hm : (203 % 6 = 2 ∨ 203 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 203 :=
  absurd hm (by decide)
private theorem exists_204 (hm : (204 % 6 = 2 ∨ 204 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 204 :=
  absurd hm (by decide)
private theorem exists_205 (hm : (205 % 6 = 2 ∨ 205 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 205 :=
  absurd hm (by decide)
private theorem exists_206 (hm : (206 % 6 = 2 ∨ 206 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 206 :=
  ⟨7, 199, by norm_num, by norm_num, by norm_num⟩
private theorem exists_207 (hm : (207 % 6 = 2 ∨ 207 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 207 :=
  absurd hm (by decide)
private theorem exists_208 (hm : (208 % 6 = 2 ∨ 208 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 208 :=
  ⟨11, 197, by norm_num, by norm_num, by norm_num⟩
private theorem exists_209 (hm : (209 % 6 = 2 ∨ 209 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 209 :=
  absurd hm (by decide)
private theorem exists_210 (hm : (210 % 6 = 2 ∨ 210 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 210 :=
  absurd hm (by decide)
private theorem exists_block_61_80 (m : ℕ) (hlo : 61 ≤ m) (hhi : m ≤ 80) (hm : (m % 6 = 2 ∨ m % 6 = 4)) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_61 hm
  · exact exists_62 hm
  · exact exists_63 hm
  · exact exists_64 hm
  · exact exists_65 hm
  · exact exists_66 hm
  · exact exists_67 hm
  · exact exists_68 hm
  · exact exists_69 hm
  · exact exists_70 hm
  · exact exists_71 hm
  · exact exists_72 hm
  · exact exists_73 hm
  · exact exists_74 hm
  · exact exists_75 hm
  · exact exists_76 hm
  · exact exists_77 hm
  · exact exists_78 hm
  · exact exists_79 hm
  · exact exists_80 hm
private theorem exists_block_81_100 (m : ℕ) (hlo : 81 ≤ m) (hhi : m ≤ 100) (hm : (m % 6 = 2 ∨ m % 6 = 4)) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_81 hm
  · exact exists_82 hm
  · exact exists_83 hm
  · exact exists_84 hm
  · exact exists_85 hm
  · exact exists_86 hm
  · exact exists_87 hm
  · exact exists_88 hm
  · exact exists_89 hm
  · exact exists_90 hm
  · exact exists_91 hm
  · exact exists_92 hm
  · exact exists_93 hm
  · exact exists_94 hm
  · exact exists_95 hm
  · exact exists_96 hm
  · exact exists_97 hm
  · exact exists_98 hm
  · exact exists_99 hm
  · exact exists_100 hm
private theorem exists_block_101_120 (m : ℕ) (hlo : 101 ≤ m) (hhi : m ≤ 120) (hm : (m % 6 = 2 ∨ m % 6 = 4)) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_101 hm
  · exact exists_102 hm
  · exact exists_103 hm
  · exact exists_104 hm
  · exact exists_105 hm
  · exact exists_106 hm
  · exact exists_107 hm
  · exact exists_108 hm
  · exact exists_109 hm
  · exact exists_110 hm
  · exact exists_111 hm
  · exact exists_112 hm
  · exact exists_113 hm
  · exact exists_114 hm
  · exact exists_115 hm
  · exact exists_116 hm
  · exact exists_117 hm
  · exact exists_118 hm
  · exact exists_119 hm
  · exact exists_120 hm
private theorem exists_block_121_140 (m : ℕ) (hlo : 121 ≤ m) (hhi : m ≤ 140) (hm : (m % 6 = 2 ∨ m % 6 = 4)) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_121 hm
  · exact exists_122 hm
  · exact exists_123 hm
  · exact exists_124 hm
  · exact exists_125 hm
  · exact exists_126 hm
  · exact exists_127 hm
  · exact exists_128 hm
  · exact exists_129 hm
  · exact exists_130 hm
  · exact exists_131 hm
  · exact exists_132 hm
  · exact exists_133 hm
  · exact exists_134 hm
  · exact exists_135 hm
  · exact exists_136 hm
  · exact exists_137 hm
  · exact exists_138 hm
  · exact exists_139 hm
  · exact exists_140 hm
private theorem exists_block_141_160 (m : ℕ) (hlo : 141 ≤ m) (hhi : m ≤ 160) (hm : (m % 6 = 2 ∨ m % 6 = 4)) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_141 hm
  · exact exists_142 hm
  · exact exists_143 hm
  · exact exists_144 hm
  · exact exists_145 hm
  · exact exists_146 hm
  · exact exists_147 hm
  · exact exists_148 hm
  · exact exists_149 hm
  · exact exists_150 hm
  · exact exists_151 hm
  · exact exists_152 hm
  · exact exists_153 hm
  · exact exists_154 hm
  · exact exists_155 hm
  · exact exists_156 hm
  · exact exists_157 hm
  · exact exists_158 hm
  · exact exists_159 hm
  · exact exists_160 hm
private theorem exists_block_161_180 (m : ℕ) (hlo : 161 ≤ m) (hhi : m ≤ 180) (hm : (m % 6 = 2 ∨ m % 6 = 4)) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_161 hm
  · exact exists_162 hm
  · exact exists_163 hm
  · exact exists_164 hm
  · exact exists_165 hm
  · exact exists_166 hm
  · exact exists_167 hm
  · exact exists_168 hm
  · exact exists_169 hm
  · exact exists_170 hm
  · exact exists_171 hm
  · exact exists_172 hm
  · exact exists_173 hm
  · exact exists_174 hm
  · exact exists_175 hm
  · exact exists_176 hm
  · exact exists_177 hm
  · exact exists_178 hm
  · exact exists_179 hm
  · exact exists_180 hm
private theorem exists_block_181_200 (m : ℕ) (hlo : 181 ≤ m) (hhi : m ≤ 200) (hm : (m % 6 = 2 ∨ m % 6 = 4)) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_181 hm
  · exact exists_182 hm
  · exact exists_183 hm
  · exact exists_184 hm
  · exact exists_185 hm
  · exact exists_186 hm
  · exact exists_187 hm
  · exact exists_188 hm
  · exact exists_189 hm
  · exact exists_190 hm
  · exact exists_191 hm
  · exact exists_192 hm
  · exact exists_193 hm
  · exact exists_194 hm
  · exact exists_195 hm
  · exact exists_196 hm
  · exact exists_197 hm
  · exact exists_198 hm
  · exact exists_199 hm
  · exact exists_200 hm
private theorem exists_block_201_210 (m : ℕ) (hlo : 201 ≤ m) (hhi : m ≤ 210) (hm : (m % 6 = 2 ∨ m % 6 = 4)) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_201 hm
  · exact exists_202 hm
  · exact exists_203 hm
  · exact exists_204 hm
  · exact exists_205 hm
  · exact exists_206 hm
  · exact exists_207 hm
  · exact exists_208 hm
  · exact exists_209 hm
  · exact exists_210 hm

private theorem exists_of_range (m : ℕ) (hn : 60 < m) (hN : m ≤ 210) (hm : (m % 6 = 2 ∨ m % 6 = 4)) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  rcases Nat.lt_or_ge m 81 with h81 | h81
  · exact exists_block_61_80 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h81) hm
  rcases Nat.lt_or_ge m 101 with h101 | h101
  · exact exists_block_81_100 m h81 (Nat.lt_succ_iff.mp h101) hm
  rcases Nat.lt_or_ge m 121 with h121 | h121
  · exact exists_block_101_120 m h101 (Nat.lt_succ_iff.mp h121) hm
  rcases Nat.lt_or_ge m 141 with h141 | h141
  · exact exists_block_121_140 m h121 (Nat.lt_succ_iff.mp h141) hm
  rcases Nat.lt_or_ge m 161 with h161 | h161
  · exact exists_block_141_160 m h141 (Nat.lt_succ_iff.mp h161) hm
  rcases Nat.lt_or_ge m 181 with h181 | h181
  · exact exists_block_161_180 m h161 (Nat.lt_succ_iff.mp h181) hm
  rcases Nat.lt_or_ge m 201 with h201 | h201
  · exact exists_block_181_200 m h181 (Nat.lt_succ_iff.mp h201) hm
  exact exists_block_201_210 m h201 hN hm

def H1 : Prop :=
  ∀ m : ℕ, 60 < m → m ≤ 210 → (m % 6 = 2 ∨ m % 6 = 4) → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m

def H2 : Prop :=
  ∀ m : ℕ, 210 < m → (m % 6 = 2 ∨ m % 6 = 4) → ¬ (m / 2).Prime → ¬ (m - 3).Prime → ¬ (m - 5).Prime → ¬ (m - 7).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m

theorem H1_holds : H1 := by
  intro m hn hN hm
  exact exists_of_range m hn hN hm

theorem main : H1 → H2 → OMA.R_oeis_a072296_R1_H1_R1.H2 := by
  intro h1 h2 m hl hm n1 n2 n3 n4
  rcases Nat.lt_or_ge 210 m with h | h
  · exact h2 m h hm n1 n2 n3 n4
  · exact h1 m hl h hm

end OMA.R_oeis_a072296_R1_H1_R1_H2_R1
