import OMAReductions.R_oeis_a083382_R1_H2_R1_H2_R1
import Mathlib

/-
  Every m with 60 ≤ m ≤ 209 has a prime strictly between m*m and m*(m+1).
  The leftover is every m > 209.
-/

namespace OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H2_R1

private theorem exists_60 : ∃ p : ℕ, p.Prime ∧ 60 * 60 < p ∧ p < 60 * (60 + 1) :=
  ⟨3607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 : ∃ p : ℕ, p.Prime ∧ 61 * 61 < p ∧ p < 61 * (61 + 1) :=
  ⟨3727, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 : ∃ p : ℕ, p.Prime ∧ 62 * 62 < p ∧ p < 62 * (62 + 1) :=
  ⟨3847, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 : ∃ p : ℕ, p.Prime ∧ 63 * 63 < p ∧ p < 63 * (63 + 1) :=
  ⟨3989, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 : ∃ p : ℕ, p.Prime ∧ 64 * 64 < p ∧ p < 64 * (64 + 1) :=
  ⟨4099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 : ∃ p : ℕ, p.Prime ∧ 65 * 65 < p ∧ p < 65 * (65 + 1) :=
  ⟨4229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 : ∃ p : ℕ, p.Prime ∧ 66 * 66 < p ∧ p < 66 * (66 + 1) :=
  ⟨4357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 : ∃ p : ℕ, p.Prime ∧ 67 * 67 < p ∧ p < 67 * (67 + 1) :=
  ⟨4493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 : ∃ p : ℕ, p.Prime ∧ 68 * 68 < p ∧ p < 68 * (68 + 1) :=
  ⟨4637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 : ∃ p : ℕ, p.Prime ∧ 69 * 69 < p ∧ p < 69 * (69 + 1) :=
  ⟨4783, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 : ∃ p : ℕ, p.Prime ∧ 70 * 70 < p ∧ p < 70 * (70 + 1) :=
  ⟨4903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 : ∃ p : ℕ, p.Prime ∧ 71 * 71 < p ∧ p < 71 * (71 + 1) :=
  ⟨5051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 : ∃ p : ℕ, p.Prime ∧ 72 * 72 < p ∧ p < 72 * (72 + 1) :=
  ⟨5189, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 : ∃ p : ℕ, p.Prime ∧ 73 * 73 < p ∧ p < 73 * (73 + 1) :=
  ⟨5333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 : ∃ p : ℕ, p.Prime ∧ 74 * 74 < p ∧ p < 74 * (74 + 1) :=
  ⟨5477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 : ∃ p : ℕ, p.Prime ∧ 75 * 75 < p ∧ p < 75 * (75 + 1) :=
  ⟨5639, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 : ∃ p : ℕ, p.Prime ∧ 76 * 76 < p ∧ p < 76 * (76 + 1) :=
  ⟨5779, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 : ∃ p : ℕ, p.Prime ∧ 77 * 77 < p ∧ p < 77 * (77 + 1) :=
  ⟨5939, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 : ∃ p : ℕ, p.Prime ∧ 78 * 78 < p ∧ p < 78 * (78 + 1) :=
  ⟨6089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 : ∃ p : ℕ, p.Prime ∧ 79 * 79 < p ∧ p < 79 * (79 + 1) :=
  ⟨6247, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 : ∃ p : ℕ, p.Prime ∧ 80 * 80 < p ∧ p < 80 * (80 + 1) :=
  ⟨6421, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 : ∃ p : ℕ, p.Prime ∧ 81 * 81 < p ∧ p < 81 * (81 + 1) :=
  ⟨6563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 : ∃ p : ℕ, p.Prime ∧ 82 * 82 < p ∧ p < 82 * (82 + 1) :=
  ⟨6733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 : ∃ p : ℕ, p.Prime ∧ 83 * 83 < p ∧ p < 83 * (83 + 1) :=
  ⟨6899, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 : ∃ p : ℕ, p.Prime ∧ 84 * 84 < p ∧ p < 84 * (84 + 1) :=
  ⟨7057, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 : ∃ p : ℕ, p.Prime ∧ 85 * 85 < p ∧ p < 85 * (85 + 1) :=
  ⟨7229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 : ∃ p : ℕ, p.Prime ∧ 86 * 86 < p ∧ p < 86 * (86 + 1) :=
  ⟨7411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 : ∃ p : ℕ, p.Prime ∧ 87 * 87 < p ∧ p < 87 * (87 + 1) :=
  ⟨7573, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 : ∃ p : ℕ, p.Prime ∧ 88 * 88 < p ∧ p < 88 * (88 + 1) :=
  ⟨7753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 : ∃ p : ℕ, p.Prime ∧ 89 * 89 < p ∧ p < 89 * (89 + 1) :=
  ⟨7927, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 : ∃ p : ℕ, p.Prime ∧ 90 * 90 < p ∧ p < 90 * (90 + 1) :=
  ⟨8101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 : ∃ p : ℕ, p.Prime ∧ 91 * 91 < p ∧ p < 91 * (91 + 1) :=
  ⟨8287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 : ∃ p : ℕ, p.Prime ∧ 92 * 92 < p ∧ p < 92 * (92 + 1) :=
  ⟨8467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 : ∃ p : ℕ, p.Prime ∧ 93 * 93 < p ∧ p < 93 * (93 + 1) :=
  ⟨8663, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 : ∃ p : ℕ, p.Prime ∧ 94 * 94 < p ∧ p < 94 * (94 + 1) :=
  ⟨8837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 : ∃ p : ℕ, p.Prime ∧ 95 * 95 < p ∧ p < 95 * (95 + 1) :=
  ⟨9029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 : ∃ p : ℕ, p.Prime ∧ 96 * 96 < p ∧ p < 96 * (96 + 1) :=
  ⟨9221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 : ∃ p : ℕ, p.Prime ∧ 97 * 97 < p ∧ p < 97 * (97 + 1) :=
  ⟨9413, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 : ∃ p : ℕ, p.Prime ∧ 98 * 98 < p ∧ p < 98 * (98 + 1) :=
  ⟨9613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 : ∃ p : ℕ, p.Prime ∧ 99 * 99 < p ∧ p < 99 * (99 + 1) :=
  ⟨9803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 : ∃ p : ℕ, p.Prime ∧ 100 * 100 < p ∧ p < 100 * (100 + 1) :=
  ⟨10007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 : ∃ p : ℕ, p.Prime ∧ 101 * 101 < p ∧ p < 101 * (101 + 1) :=
  ⟨10211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 : ∃ p : ℕ, p.Prime ∧ 102 * 102 < p ∧ p < 102 * (102 + 1) :=
  ⟨10427, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 : ∃ p : ℕ, p.Prime ∧ 103 * 103 < p ∧ p < 103 * (103 + 1) :=
  ⟨10613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 : ∃ p : ℕ, p.Prime ∧ 104 * 104 < p ∧ p < 104 * (104 + 1) :=
  ⟨10831, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 : ∃ p : ℕ, p.Prime ∧ 105 * 105 < p ∧ p < 105 * (105 + 1) :=
  ⟨11027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 : ∃ p : ℕ, p.Prime ∧ 106 * 106 < p ∧ p < 106 * (106 + 1) :=
  ⟨11239, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 : ∃ p : ℕ, p.Prime ∧ 107 * 107 < p ∧ p < 107 * (107 + 1) :=
  ⟨11467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 : ∃ p : ℕ, p.Prime ∧ 108 * 108 < p ∧ p < 108 * (108 + 1) :=
  ⟨11677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 : ∃ p : ℕ, p.Prime ∧ 109 * 109 < p ∧ p < 109 * (109 + 1) :=
  ⟨11887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 : ∃ p : ℕ, p.Prime ∧ 110 * 110 < p ∧ p < 110 * (110 + 1) :=
  ⟨12101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 : ∃ p : ℕ, p.Prime ∧ 111 * 111 < p ∧ p < 111 * (111 + 1) :=
  ⟨12323, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 : ∃ p : ℕ, p.Prime ∧ 112 * 112 < p ∧ p < 112 * (112 + 1) :=
  ⟨12547, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 : ∃ p : ℕ, p.Prime ∧ 113 * 113 < p ∧ p < 113 * (113 + 1) :=
  ⟨12781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 : ∃ p : ℕ, p.Prime ∧ 114 * 114 < p ∧ p < 114 * (114 + 1) :=
  ⟨13001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 : ∃ p : ℕ, p.Prime ∧ 115 * 115 < p ∧ p < 115 * (115 + 1) :=
  ⟨13229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 : ∃ p : ℕ, p.Prime ∧ 116 * 116 < p ∧ p < 116 * (116 + 1) :=
  ⟨13457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 : ∃ p : ℕ, p.Prime ∧ 117 * 117 < p ∧ p < 117 * (117 + 1) :=
  ⟨13691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 : ∃ p : ℕ, p.Prime ∧ 118 * 118 < p ∧ p < 118 * (118 + 1) :=
  ⟨13931, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 : ∃ p : ℕ, p.Prime ∧ 119 * 119 < p ∧ p < 119 * (119 + 1) :=
  ⟨14173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 : ∃ p : ℕ, p.Prime ∧ 120 * 120 < p ∧ p < 120 * (120 + 1) :=
  ⟨14401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 : ∃ p : ℕ, p.Prime ∧ 121 * 121 < p ∧ p < 121 * (121 + 1) :=
  ⟨14653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 : ∃ p : ℕ, p.Prime ∧ 122 * 122 < p ∧ p < 122 * (122 + 1) :=
  ⟨14887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 : ∃ p : ℕ, p.Prime ∧ 123 * 123 < p ∧ p < 123 * (123 + 1) :=
  ⟨15131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 : ∃ p : ℕ, p.Prime ∧ 124 * 124 < p ∧ p < 124 * (124 + 1) :=
  ⟨15377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 : ∃ p : ℕ, p.Prime ∧ 125 * 125 < p ∧ p < 125 * (125 + 1) :=
  ⟨15629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 : ∃ p : ℕ, p.Prime ∧ 126 * 126 < p ∧ p < 126 * (126 + 1) :=
  ⟨15877, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 : ∃ p : ℕ, p.Prime ∧ 127 * 127 < p ∧ p < 127 * (127 + 1) :=
  ⟨16139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 : ∃ p : ℕ, p.Prime ∧ 128 * 128 < p ∧ p < 128 * (128 + 1) :=
  ⟨16411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 : ∃ p : ℕ, p.Prime ∧ 129 * 129 < p ∧ p < 129 * (129 + 1) :=
  ⟨16649, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 : ∃ p : ℕ, p.Prime ∧ 130 * 130 < p ∧ p < 130 * (130 + 1) :=
  ⟨16901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 : ∃ p : ℕ, p.Prime ∧ 131 * 131 < p ∧ p < 131 * (131 + 1) :=
  ⟨17167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 : ∃ p : ℕ, p.Prime ∧ 132 * 132 < p ∧ p < 132 * (132 + 1) :=
  ⟨17431, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 : ∃ p : ℕ, p.Prime ∧ 133 * 133 < p ∧ p < 133 * (133 + 1) :=
  ⟨17707, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 : ∃ p : ℕ, p.Prime ∧ 134 * 134 < p ∧ p < 134 * (134 + 1) :=
  ⟨17957, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 : ∃ p : ℕ, p.Prime ∧ 135 * 135 < p ∧ p < 135 * (135 + 1) :=
  ⟨18229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 : ∃ p : ℕ, p.Prime ∧ 136 * 136 < p ∧ p < 136 * (136 + 1) :=
  ⟨18503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 : ∃ p : ℕ, p.Prime ∧ 137 * 137 < p ∧ p < 137 * (137 + 1) :=
  ⟨18773, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 : ∃ p : ℕ, p.Prime ∧ 138 * 138 < p ∧ p < 138 * (138 + 1) :=
  ⟨19051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 : ∃ p : ℕ, p.Prime ∧ 139 * 139 < p ∧ p < 139 * (139 + 1) :=
  ⟨19333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 : ∃ p : ℕ, p.Prime ∧ 140 * 140 < p ∧ p < 140 * (140 + 1) :=
  ⟨19603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 : ∃ p : ℕ, p.Prime ∧ 141 * 141 < p ∧ p < 141 * (141 + 1) :=
  ⟨19889, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 : ∃ p : ℕ, p.Prime ∧ 142 * 142 < p ∧ p < 142 * (142 + 1) :=
  ⟨20173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 : ∃ p : ℕ, p.Prime ∧ 143 * 143 < p ∧ p < 143 * (143 + 1) :=
  ⟨20477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 : ∃ p : ℕ, p.Prime ∧ 144 * 144 < p ∧ p < 144 * (144 + 1) :=
  ⟨20743, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 : ∃ p : ℕ, p.Prime ∧ 145 * 145 < p ∧ p < 145 * (145 + 1) :=
  ⟨21031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 : ∃ p : ℕ, p.Prime ∧ 146 * 146 < p ∧ p < 146 * (146 + 1) :=
  ⟨21317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 : ∃ p : ℕ, p.Prime ∧ 147 * 147 < p ∧ p < 147 * (147 + 1) :=
  ⟨21611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 : ∃ p : ℕ, p.Prime ∧ 148 * 148 < p ∧ p < 148 * (148 + 1) :=
  ⟨21911, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 : ∃ p : ℕ, p.Prime ∧ 149 * 149 < p ∧ p < 149 * (149 + 1) :=
  ⟨22229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 : ∃ p : ℕ, p.Prime ∧ 150 * 150 < p ∧ p < 150 * (150 + 1) :=
  ⟨22501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 : ∃ p : ℕ, p.Prime ∧ 151 * 151 < p ∧ p < 151 * (151 + 1) :=
  ⟨22807, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 : ∃ p : ℕ, p.Prime ∧ 152 * 152 < p ∧ p < 152 * (152 + 1) :=
  ⟨23117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 : ∃ p : ℕ, p.Prime ∧ 153 * 153 < p ∧ p < 153 * (153 + 1) :=
  ⟨23417, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 : ∃ p : ℕ, p.Prime ∧ 154 * 154 < p ∧ p < 154 * (154 + 1) :=
  ⟨23719, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 : ∃ p : ℕ, p.Prime ∧ 155 * 155 < p ∧ p < 155 * (155 + 1) :=
  ⟨24029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_156 : ∃ p : ℕ, p.Prime ∧ 156 * 156 < p ∧ p < 156 * (156 + 1) :=
  ⟨24337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_157 : ∃ p : ℕ, p.Prime ∧ 157 * 157 < p ∧ p < 157 * (157 + 1) :=
  ⟨24659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 : ∃ p : ℕ, p.Prime ∧ 158 * 158 < p ∧ p < 158 * (158 + 1) :=
  ⟨24967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 : ∃ p : ℕ, p.Prime ∧ 159 * 159 < p ∧ p < 159 * (159 + 1) :=
  ⟨25301, by norm_num, by norm_num, by norm_num⟩
private theorem exists_160 : ∃ p : ℕ, p.Prime ∧ 160 * 160 < p ∧ p < 160 * (160 + 1) :=
  ⟨25601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_161 : ∃ p : ℕ, p.Prime ∧ 161 * 161 < p ∧ p < 161 * (161 + 1) :=
  ⟨25931, by norm_num, by norm_num, by norm_num⟩
private theorem exists_162 : ∃ p : ℕ, p.Prime ∧ 162 * 162 < p ∧ p < 162 * (162 + 1) :=
  ⟨26249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_163 : ∃ p : ℕ, p.Prime ∧ 163 * 163 < p ∧ p < 163 * (163 + 1) :=
  ⟨26573, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 : ∃ p : ℕ, p.Prime ∧ 164 * 164 < p ∧ p < 164 * (164 + 1) :=
  ⟨26903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_165 : ∃ p : ℕ, p.Prime ∧ 165 * 165 < p ∧ p < 165 * (165 + 1) :=
  ⟨27239, by norm_num, by norm_num, by norm_num⟩
private theorem exists_166 : ∃ p : ℕ, p.Prime ∧ 166 * 166 < p ∧ p < 166 * (166 + 1) :=
  ⟨27581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_167 : ∃ p : ℕ, p.Prime ∧ 167 * 167 < p ∧ p < 167 * (167 + 1) :=
  ⟨27893, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 : ∃ p : ℕ, p.Prime ∧ 168 * 168 < p ∧ p < 168 * (168 + 1) :=
  ⟨28229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_169 : ∃ p : ℕ, p.Prime ∧ 169 * 169 < p ∧ p < 169 * (169 + 1) :=
  ⟨28571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_170 : ∃ p : ℕ, p.Prime ∧ 170 * 170 < p ∧ p < 170 * (170 + 1) :=
  ⟨28901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_171 : ∃ p : ℕ, p.Prime ∧ 171 * 171 < p ∧ p < 171 * (171 + 1) :=
  ⟨29243, by norm_num, by norm_num, by norm_num⟩
private theorem exists_172 : ∃ p : ℕ, p.Prime ∧ 172 * 172 < p ∧ p < 172 * (172 + 1) :=
  ⟨29587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_173 : ∃ p : ℕ, p.Prime ∧ 173 * 173 < p ∧ p < 173 * (173 + 1) :=
  ⟨29947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 : ∃ p : ℕ, p.Prime ∧ 174 * 174 < p ∧ p < 174 * (174 + 1) :=
  ⟨30293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_175 : ∃ p : ℕ, p.Prime ∧ 175 * 175 < p ∧ p < 175 * (175 + 1) :=
  ⟨30631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_176 : ∃ p : ℕ, p.Prime ∧ 176 * 176 < p ∧ p < 176 * (176 + 1) :=
  ⟨30977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_177 : ∃ p : ℕ, p.Prime ∧ 177 * 177 < p ∧ p < 177 * (177 + 1) :=
  ⟨31333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_178 : ∃ p : ℕ, p.Prime ∧ 178 * 178 < p ∧ p < 178 * (178 + 1) :=
  ⟨31687, by norm_num, by norm_num, by norm_num⟩
private theorem exists_179 : ∃ p : ℕ, p.Prime ∧ 179 * 179 < p ∧ p < 179 * (179 + 1) :=
  ⟨32051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 : ∃ p : ℕ, p.Prime ∧ 180 * 180 < p ∧ p < 180 * (180 + 1) :=
  ⟨32401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_181 : ∃ p : ℕ, p.Prime ∧ 181 * 181 < p ∧ p < 181 * (181 + 1) :=
  ⟨32771, by norm_num, by norm_num, by norm_num⟩
private theorem exists_182 : ∃ p : ℕ, p.Prime ∧ 182 * 182 < p ∧ p < 182 * (182 + 1) :=
  ⟨33149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_183 : ∃ p : ℕ, p.Prime ∧ 183 * 183 < p ∧ p < 183 * (183 + 1) :=
  ⟨33493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_184 : ∃ p : ℕ, p.Prime ∧ 184 * 184 < p ∧ p < 184 * (184 + 1) :=
  ⟨33857, by norm_num, by norm_num, by norm_num⟩
private theorem exists_185 : ∃ p : ℕ, p.Prime ∧ 185 * 185 < p ∧ p < 185 * (185 + 1) :=
  ⟨34231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_186 : ∃ p : ℕ, p.Prime ∧ 186 * 186 < p ∧ p < 186 * (186 + 1) :=
  ⟨34603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_187 : ∃ p : ℕ, p.Prime ∧ 187 * 187 < p ∧ p < 187 * (187 + 1) :=
  ⟨34981, by norm_num, by norm_num, by norm_num⟩
private theorem exists_188 : ∃ p : ℕ, p.Prime ∧ 188 * 188 < p ∧ p < 188 * (188 + 1) :=
  ⟨35353, by norm_num, by norm_num, by norm_num⟩
private theorem exists_189 : ∃ p : ℕ, p.Prime ∧ 189 * 189 < p ∧ p < 189 * (189 + 1) :=
  ⟨35729, by norm_num, by norm_num, by norm_num⟩
private theorem exists_190 : ∃ p : ℕ, p.Prime ∧ 190 * 190 < p ∧ p < 190 * (190 + 1) :=
  ⟨36107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_191 : ∃ p : ℕ, p.Prime ∧ 191 * 191 < p ∧ p < 191 * (191 + 1) :=
  ⟨36493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 : ∃ p : ℕ, p.Prime ∧ 192 * 192 < p ∧ p < 192 * (192 + 1) :=
  ⟨36871, by norm_num, by norm_num, by norm_num⟩
private theorem exists_193 : ∃ p : ℕ, p.Prime ∧ 193 * 193 < p ∧ p < 193 * (193 + 1) :=
  ⟨37253, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 : ∃ p : ℕ, p.Prime ∧ 194 * 194 < p ∧ p < 194 * (194 + 1) :=
  ⟨37643, by norm_num, by norm_num, by norm_num⟩
private theorem exists_195 : ∃ p : ℕ, p.Prime ∧ 195 * 195 < p ∧ p < 195 * (195 + 1) :=
  ⟨38039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_196 : ∃ p : ℕ, p.Prime ∧ 196 * 196 < p ∧ p < 196 * (196 + 1) :=
  ⟨38431, by norm_num, by norm_num, by norm_num⟩
private theorem exists_197 : ∃ p : ℕ, p.Prime ∧ 197 * 197 < p ∧ p < 197 * (197 + 1) :=
  ⟨38821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 : ∃ p : ℕ, p.Prime ∧ 198 * 198 < p ∧ p < 198 * (198 + 1) :=
  ⟨39209, by norm_num, by norm_num, by norm_num⟩
private theorem exists_199 : ∃ p : ℕ, p.Prime ∧ 199 * 199 < p ∧ p < 199 * (199 + 1) :=
  ⟨39607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_200 : ∃ p : ℕ, p.Prime ∧ 200 * 200 < p ∧ p < 200 * (200 + 1) :=
  ⟨40009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_201 : ∃ p : ℕ, p.Prime ∧ 201 * 201 < p ∧ p < 201 * (201 + 1) :=
  ⟨40423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_202 : ∃ p : ℕ, p.Prime ∧ 202 * 202 < p ∧ p < 202 * (202 + 1) :=
  ⟨40813, by norm_num, by norm_num, by norm_num⟩
private theorem exists_203 : ∃ p : ℕ, p.Prime ∧ 203 * 203 < p ∧ p < 203 * (203 + 1) :=
  ⟨41213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_204 : ∃ p : ℕ, p.Prime ∧ 204 * 204 < p ∧ p < 204 * (204 + 1) :=
  ⟨41617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_205 : ∃ p : ℕ, p.Prime ∧ 205 * 205 < p ∧ p < 205 * (205 + 1) :=
  ⟨42043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_206 : ∃ p : ℕ, p.Prime ∧ 206 * 206 < p ∧ p < 206 * (206 + 1) :=
  ⟨42437, by norm_num, by norm_num, by norm_num⟩
private theorem exists_207 : ∃ p : ℕ, p.Prime ∧ 207 * 207 < p ∧ p < 207 * (207 + 1) :=
  ⟨42853, by norm_num, by norm_num, by norm_num⟩
private theorem exists_208 : ∃ p : ℕ, p.Prime ∧ 208 * 208 < p ∧ p < 208 * (208 + 1) :=
  ⟨43271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_209 : ∃ p : ℕ, p.Prime ∧ 209 * 209 < p ∧ p < 209 * (209 + 1) :=
  ⟨43691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_60_79 (m : ℕ) (hlo : 60 ≤ m) (hhi : m ≤ 79) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * (m + 1) := by
  interval_cases m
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
private theorem exists_block_80_99 (m : ℕ) (hlo : 80 ≤ m) (hhi : m ≤ 99) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * (m + 1) := by
  interval_cases m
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
private theorem exists_block_100_119 (m : ℕ) (hlo : 100 ≤ m) (hhi : m ≤ 119) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * (m + 1) := by
  interval_cases m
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
private theorem exists_block_120_139 (m : ℕ) (hlo : 120 ≤ m) (hhi : m ≤ 139) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * (m + 1) := by
  interval_cases m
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
private theorem exists_block_140_159 (m : ℕ) (hlo : 140 ≤ m) (hhi : m ≤ 159) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * (m + 1) := by
  interval_cases m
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
private theorem exists_block_160_179 (m : ℕ) (hlo : 160 ≤ m) (hhi : m ≤ 179) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * (m + 1) := by
  interval_cases m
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
private theorem exists_block_180_199 (m : ℕ) (hlo : 180 ≤ m) (hhi : m ≤ 199) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * (m + 1) := by
  interval_cases m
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
private theorem exists_block_200_209 (m : ℕ) (hlo : 200 ≤ m) (hhi : m ≤ 209) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * (m + 1) := by
  interval_cases m
  · exact exists_200
  · exact exists_201
  · exact exists_202
  · exact exists_203
  · exact exists_204
  · exact exists_205
  · exact exists_206
  · exact exists_207
  · exact exists_208
  · exact exists_209

private theorem exists_of_range (m : ℕ) (hn : 59 < m) (hN : m ≤ 209) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * (m + 1) := by
  rcases Nat.lt_or_ge m 80 with h80 | h80
  · exact exists_block_60_79 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h80)
  rcases Nat.lt_or_ge m 100 with h100 | h100
  · exact exists_block_80_99 m h80 (Nat.lt_succ_iff.mp h100)
  rcases Nat.lt_or_ge m 120 with h120 | h120
  · exact exists_block_100_119 m h100 (Nat.lt_succ_iff.mp h120)
  rcases Nat.lt_or_ge m 140 with h140 | h140
  · exact exists_block_120_139 m h120 (Nat.lt_succ_iff.mp h140)
  rcases Nat.lt_or_ge m 160 with h160 | h160
  · exact exists_block_140_159 m h140 (Nat.lt_succ_iff.mp h160)
  rcases Nat.lt_or_ge m 180 with h180 | h180
  · exact exists_block_160_179 m h160 (Nat.lt_succ_iff.mp h180)
  rcases Nat.lt_or_ge m 200 with h200 | h200
  · exact exists_block_180_199 m h180 (Nat.lt_succ_iff.mp h200)
  exact exists_block_200_209 m h200 hN

def H1 : Prop :=
  ∀ m : ℕ, 60 ≤ m → m ≤ 209 → ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * (m + 1)

def H2 : Prop :=
  ∀ m : ℕ, 209 < m → ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * (m + 1)

theorem H1_holds : H1 := by
  intro m hn hN
  exact exists_of_range m hn hN

theorem main : H1 → H2 → OMA.R_oeis_a083382_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hm
  rcases Nat.lt_or_ge 209 m with h | h
  · exact h2 m h
  · exact h1 m hm h

end OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H2_R1
