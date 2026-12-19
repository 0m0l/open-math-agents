import OMAReductions.R_oeis_a072341_R1
import Mathlib

/-
  Every n with 60 < n ≤ 210 has some k ≤ n such that k * sigma n + 1 is prime.
  The leftover is the same claim for every n > 210.
-/

namespace OMA.R_oeis_a072341_R1_H2_R1

open OMA.S_oeis_a072341

private theorem exists_61 :
    ∃ k : ℕ, k ≤ 61 ∧ Nat.Prime (k * sigma 61 + 1) := by
  refine ⟨5, by decide, ?_⟩
  have hs : sigma 61 = 62 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_62 :
    ∃ k : ℕ, k ≤ 62 ∧ Nat.Prime (k * sigma 62 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 62 = 96 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_63 :
    ∃ k : ℕ, k ≤ 63 ∧ Nat.Prime (k * sigma 63 + 1) := by
  refine ⟨3, by decide, ?_⟩
  have hs : sigma 63 = 104 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_64 :
    ∃ k : ℕ, k ≤ 64 ∧ Nat.Prime (k * sigma 64 + 1) := by
  refine ⟨4, by decide, ?_⟩
  have hs : sigma 64 = 127 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_65 :
    ∃ k : ℕ, k ≤ 65 ∧ Nat.Prime (k * sigma 65 + 1) := by
  refine ⟨4, by decide, ?_⟩
  have hs : sigma 65 = 84 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_66 :
    ∃ k : ℕ, k ≤ 66 ∧ Nat.Prime (k * sigma 66 + 1) := by
  refine ⟨3, by decide, ?_⟩
  have hs : sigma 66 = 144 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_67 :
    ∃ k : ℕ, k ≤ 67 ∧ Nat.Prime (k * sigma 67 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 67 = 68 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_68 :
    ∃ k : ℕ, k ≤ 68 ∧ Nat.Prime (k * sigma 68 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 68 = 126 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_69 :
    ∃ k : ℕ, k ≤ 69 ∧ Nat.Prime (k * sigma 69 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 69 = 96 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_70 :
    ∃ k : ℕ, k ≤ 70 ∧ Nat.Prime (k * sigma 70 + 1) := by
  refine ⟨3, by decide, ?_⟩
  have hs : sigma 70 = 144 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_71 :
    ∃ k : ℕ, k ≤ 71 ∧ Nat.Prime (k * sigma 71 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 71 = 72 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_72 :
    ∃ k : ℕ, k ≤ 72 ∧ Nat.Prime (k * sigma 72 + 1) := by
  refine ⟨6, by decide, ?_⟩
  have hs : sigma 72 = 195 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_73 :
    ∃ k : ℕ, k ≤ 73 ∧ Nat.Prime (k * sigma 73 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 73 = 74 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_74 :
    ∃ k : ℕ, k ≤ 74 ∧ Nat.Prime (k * sigma 74 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 74 = 114 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_75 :
    ∃ k : ℕ, k ≤ 75 ∧ Nat.Prime (k * sigma 75 + 1) := by
  refine ⟨3, by decide, ?_⟩
  have hs : sigma 75 = 124 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_76 :
    ∃ k : ℕ, k ≤ 76 ∧ Nat.Prime (k * sigma 76 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 76 = 140 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_77 :
    ∃ k : ℕ, k ≤ 77 ∧ Nat.Prime (k * sigma 77 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 77 = 96 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_78 :
    ∃ k : ℕ, k ≤ 78 ∧ Nat.Prime (k * sigma 78 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 78 = 168 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_79 :
    ∃ k : ℕ, k ≤ 79 ∧ Nat.Prime (k * sigma 79 + 1) := by
  refine ⟨3, by decide, ?_⟩
  have hs : sigma 79 = 80 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_80 :
    ∃ k : ℕ, k ≤ 80 ∧ Nat.Prime (k * sigma 80 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 80 = 186 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_81 :
    ∃ k : ℕ, k ≤ 81 ∧ Nat.Prime (k * sigma 81 + 1) := by
  refine ⟨6, by decide, ?_⟩
  have hs : sigma 81 = 121 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_82 :
    ∃ k : ℕ, k ≤ 82 ∧ Nat.Prime (k * sigma 82 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 82 = 126 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_83 :
    ∃ k : ℕ, k ≤ 83 ∧ Nat.Prime (k * sigma 83 + 1) := by
  refine ⟨4, by decide, ?_⟩
  have hs : sigma 83 = 84 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_84 :
    ∃ k : ℕ, k ≤ 84 ∧ Nat.Prime (k * sigma 84 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 84 = 224 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_85 :
    ∃ k : ℕ, k ≤ 85 ∧ Nat.Prime (k * sigma 85 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 85 = 108 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_86 :
    ∃ k : ℕ, k ≤ 86 ∧ Nat.Prime (k * sigma 86 + 1) := by
  refine ⟨3, by decide, ?_⟩
  have hs : sigma 86 = 132 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_87 :
    ∃ k : ℕ, k ≤ 87 ∧ Nat.Prime (k * sigma 87 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 87 = 120 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_88 :
    ∃ k : ℕ, k ≤ 88 ∧ Nat.Prime (k * sigma 88 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 88 = 180 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_89 :
    ∃ k : ℕ, k ≤ 89 ∧ Nat.Prime (k * sigma 89 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 89 = 90 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_90 :
    ∃ k : ℕ, k ≤ 90 ∧ Nat.Prime (k * sigma 90 + 1) := by
  refine ⟨4, by decide, ?_⟩
  have hs : sigma 90 = 234 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_91 :
    ∃ k : ℕ, k ≤ 91 ∧ Nat.Prime (k * sigma 91 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 91 = 112 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_92 :
    ∃ k : ℕ, k ≤ 92 ∧ Nat.Prime (k * sigma 92 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 92 = 168 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_93 :
    ∃ k : ℕ, k ≤ 93 ∧ Nat.Prime (k * sigma 93 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 93 = 128 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_94 :
    ∃ k : ℕ, k ≤ 94 ∧ Nat.Prime (k * sigma 94 + 1) := by
  refine ⟨3, by decide, ?_⟩
  have hs : sigma 94 = 144 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_95 :
    ∃ k : ℕ, k ≤ 95 ∧ Nat.Prime (k * sigma 95 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 95 = 120 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_96 :
    ∃ k : ℕ, k ≤ 96 ∧ Nat.Prime (k * sigma 96 + 1) := by
  refine ⟨3, by decide, ?_⟩
  have hs : sigma 96 = 252 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_97 :
    ∃ k : ℕ, k ≤ 97 ∧ Nat.Prime (k * sigma 97 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 97 = 98 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_98 :
    ∃ k : ℕ, k ≤ 98 ∧ Nat.Prime (k * sigma 98 + 1) := by
  refine ⟨12, by decide, ?_⟩
  have hs : sigma 98 = 171 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_99 :
    ∃ k : ℕ, k ≤ 99 ∧ Nat.Prime (k * sigma 99 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 99 = 156 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_100 :
    ∃ k : ℕ, k ≤ 100 ∧ Nat.Prime (k * sigma 100 + 1) := by
  refine ⟨6, by decide, ?_⟩
  have hs : sigma 100 = 217 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_101 :
    ∃ k : ℕ, k ≤ 101 ∧ Nat.Prime (k * sigma 101 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 101 = 102 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_102 :
    ∃ k : ℕ, k ≤ 102 ∧ Nat.Prime (k * sigma 102 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 102 = 216 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_103 :
    ∃ k : ℕ, k ≤ 103 ∧ Nat.Prime (k * sigma 103 + 1) := by
  refine ⟨3, by decide, ?_⟩
  have hs : sigma 103 = 104 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_104 :
    ∃ k : ℕ, k ≤ 104 ∧ Nat.Prime (k * sigma 104 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 104 = 210 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_105 :
    ∃ k : ℕ, k ≤ 105 ∧ Nat.Prime (k * sigma 105 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 105 = 192 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_106 :
    ∃ k : ℕ, k ≤ 106 ∧ Nat.Prime (k * sigma 106 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 106 = 162 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_107 :
    ∃ k : ℕ, k ≤ 107 ∧ Nat.Prime (k * sigma 107 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 107 = 108 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_108 :
    ∃ k : ℕ, k ≤ 108 ∧ Nat.Prime (k * sigma 108 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 108 = 280 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_109 :
    ∃ k : ℕ, k ≤ 109 ∧ Nat.Prime (k * sigma 109 + 1) := by
  refine ⟨3, by decide, ?_⟩
  have hs : sigma 109 = 110 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_110 :
    ∃ k : ℕ, k ≤ 110 ∧ Nat.Prime (k * sigma 110 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 110 = 216 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_111 :
    ∃ k : ℕ, k ≤ 111 ∧ Nat.Prime (k * sigma 111 + 1) := by
  refine ⟨3, by decide, ?_⟩
  have hs : sigma 111 = 152 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_112 :
    ∃ k : ℕ, k ≤ 112 ∧ Nat.Prime (k * sigma 112 + 1) := by
  refine ⟨6, by decide, ?_⟩
  have hs : sigma 112 = 248 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_113 :
    ∃ k : ℕ, k ≤ 113 ∧ Nat.Prime (k * sigma 113 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 113 = 114 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_114 :
    ∃ k : ℕ, k ≤ 114 ∧ Nat.Prime (k * sigma 114 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 114 = 240 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_115 :
    ∃ k : ℕ, k ≤ 115 ∧ Nat.Prime (k * sigma 115 + 1) := by
  refine ⟨3, by decide, ?_⟩
  have hs : sigma 115 = 144 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_116 :
    ∃ k : ℕ, k ≤ 116 ∧ Nat.Prime (k * sigma 116 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 116 = 210 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_117 :
    ∃ k : ℕ, k ≤ 117 ∧ Nat.Prime (k * sigma 117 + 1) := by
  refine ⟨3, by decide, ?_⟩
  have hs : sigma 117 = 182 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_118 :
    ∃ k : ℕ, k ≤ 118 ∧ Nat.Prime (k * sigma 118 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 118 = 180 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_119 :
    ∃ k : ℕ, k ≤ 119 ∧ Nat.Prime (k * sigma 119 + 1) := by
  refine ⟨3, by decide, ?_⟩
  have hs : sigma 119 = 144 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_120 :
    ∃ k : ℕ, k ≤ 120 ∧ Nat.Prime (k * sigma 120 + 1) := by
  refine ⟨5, by decide, ?_⟩
  have hs : sigma 120 = 360 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_121 :
    ∃ k : ℕ, k ≤ 121 ∧ Nat.Prime (k * sigma 121 + 1) := by
  refine ⟨12, by decide, ?_⟩
  have hs : sigma 121 = 133 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_122 :
    ∃ k : ℕ, k ≤ 122 ∧ Nat.Prime (k * sigma 122 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 122 = 186 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_123 :
    ∃ k : ℕ, k ≤ 123 ∧ Nat.Prime (k * sigma 123 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 123 = 168 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_124 :
    ∃ k : ℕ, k ≤ 124 ∧ Nat.Prime (k * sigma 124 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 124 = 224 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_125 :
    ∃ k : ℕ, k ≤ 125 ∧ Nat.Prime (k * sigma 125 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 125 = 156 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_126 :
    ∃ k : ℕ, k ≤ 126 ∧ Nat.Prime (k * sigma 126 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 126 = 312 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_127 :
    ∃ k : ℕ, k ≤ 127 ∧ Nat.Prime (k * sigma 127 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 127 = 128 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_128 :
    ∃ k : ℕ, k ≤ 128 ∧ Nat.Prime (k * sigma 128 + 1) := by
  refine ⟨4, by decide, ?_⟩
  have hs : sigma 128 = 255 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_129 :
    ∃ k : ℕ, k ≤ 129 ∧ Nat.Prime (k * sigma 129 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 129 = 176 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_130 :
    ∃ k : ℕ, k ≤ 130 ∧ Nat.Prime (k * sigma 130 + 1) := by
  refine ⟨3, by decide, ?_⟩
  have hs : sigma 130 = 252 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_131 :
    ∃ k : ℕ, k ≤ 131 ∧ Nat.Prime (k * sigma 131 + 1) := by
  refine ⟨3, by decide, ?_⟩
  have hs : sigma 131 = 132 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_132 :
    ∃ k : ℕ, k ≤ 132 ∧ Nat.Prime (k * sigma 132 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 132 = 336 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_133 :
    ∃ k : ℕ, k ≤ 133 ∧ Nat.Prime (k * sigma 133 + 1) := by
  refine ⟨4, by decide, ?_⟩
  have hs : sigma 133 = 160 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_134 :
    ∃ k : ℕ, k ≤ 134 ∧ Nat.Prime (k * sigma 134 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 134 = 204 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_135 :
    ∃ k : ℕ, k ≤ 135 ∧ Nat.Prime (k * sigma 135 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 135 = 240 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_136 :
    ∃ k : ℕ, k ≤ 136 ∧ Nat.Prime (k * sigma 136 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 136 = 270 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_137 :
    ∃ k : ℕ, k ≤ 137 ∧ Nat.Prime (k * sigma 137 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 137 = 138 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_138 :
    ∃ k : ℕ, k ≤ 138 ∧ Nat.Prime (k * sigma 138 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 138 = 288 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_139 :
    ∃ k : ℕ, k ≤ 139 ∧ Nat.Prime (k * sigma 139 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 139 = 140 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_140 :
    ∃ k : ℕ, k ≤ 140 ∧ Nat.Prime (k * sigma 140 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 140 = 336 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_141 :
    ∃ k : ℕ, k ≤ 141 ∧ Nat.Prime (k * sigma 141 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 141 = 192 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_142 :
    ∃ k : ℕ, k ≤ 142 ∧ Nat.Prime (k * sigma 142 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 142 = 216 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_143 :
    ∃ k : ℕ, k ≤ 143 ∧ Nat.Prime (k * sigma 143 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 143 = 168 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_144 :
    ∃ k : ℕ, k ≤ 144 ∧ Nat.Prime (k * sigma 144 + 1) := by
  refine ⟨4, by decide, ?_⟩
  have hs : sigma 144 = 403 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_145 :
    ∃ k : ℕ, k ≤ 145 ∧ Nat.Prime (k * sigma 145 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 145 = 180 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_146 :
    ∃ k : ℕ, k ≤ 146 ∧ Nat.Prime (k * sigma 146 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 146 = 222 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_147 :
    ∃ k : ℕ, k ≤ 147 ∧ Nat.Prime (k * sigma 147 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 147 = 228 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_148 :
    ∃ k : ℕ, k ≤ 148 ∧ Nat.Prime (k * sigma 148 + 1) := by
  refine ⟨6, by decide, ?_⟩
  have hs : sigma 148 = 266 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_149 :
    ∃ k : ℕ, k ≤ 149 ∧ Nat.Prime (k * sigma 149 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 149 = 150 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_150 :
    ∃ k : ℕ, k ≤ 150 ∧ Nat.Prime (k * sigma 150 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 150 = 372 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_151 :
    ∃ k : ℕ, k ≤ 151 ∧ Nat.Prime (k * sigma 151 + 1) := by
  refine ⟨3, by decide, ?_⟩
  have hs : sigma 151 = 152 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_152 :
    ∃ k : ℕ, k ≤ 152 ∧ Nat.Prime (k * sigma 152 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 152 = 300 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_153 :
    ∃ k : ℕ, k ≤ 153 ∧ Nat.Prime (k * sigma 153 + 1) := by
  refine ⟨4, by decide, ?_⟩
  have hs : sigma 153 = 234 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_154 :
    ∃ k : ℕ, k ≤ 154 ∧ Nat.Prime (k * sigma 154 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 154 = 288 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_155 :
    ∃ k : ℕ, k ≤ 155 ∧ Nat.Prime (k * sigma 155 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 155 = 192 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_156 :
    ∃ k : ℕ, k ≤ 156 ∧ Nat.Prime (k * sigma 156 + 1) := by
  refine ⟨8, by decide, ?_⟩
  have hs : sigma 156 = 392 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_157 :
    ∃ k : ℕ, k ≤ 157 ∧ Nat.Prime (k * sigma 157 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 157 = 158 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_158 :
    ∃ k : ℕ, k ≤ 158 ∧ Nat.Prime (k * sigma 158 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 158 = 240 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_159 :
    ∃ k : ℕ, k ≤ 159 ∧ Nat.Prime (k * sigma 159 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 159 = 216 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_160 :
    ∃ k : ℕ, k ≤ 160 ∧ Nat.Prime (k * sigma 160 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 160 = 378 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_161 :
    ∃ k : ℕ, k ≤ 161 ∧ Nat.Prime (k * sigma 161 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 161 = 192 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_162 :
    ∃ k : ℕ, k ≤ 162 ∧ Nat.Prime (k * sigma 162 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 162 = 363 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_163 :
    ∃ k : ℕ, k ≤ 163 ∧ Nat.Prime (k * sigma 163 + 1) := by
  refine ⟨5, by decide, ?_⟩
  have hs : sigma 163 = 164 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_164 :
    ∃ k : ℕ, k ≤ 164 ∧ Nat.Prime (k * sigma 164 + 1) := by
  refine ⟨3, by decide, ?_⟩
  have hs : sigma 164 = 294 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_165 :
    ∃ k : ℕ, k ≤ 165 ∧ Nat.Prime (k * sigma 165 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 165 = 288 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_166 :
    ∃ k : ℕ, k ≤ 166 ∧ Nat.Prime (k * sigma 166 + 1) := by
  refine ⟨3, by decide, ?_⟩
  have hs : sigma 166 = 252 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_167 :
    ∃ k : ℕ, k ≤ 167 ∧ Nat.Prime (k * sigma 167 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 167 = 168 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_168 :
    ∃ k : ℕ, k ≤ 168 ∧ Nat.Prime (k * sigma 168 + 1) := by
  refine ⟨7, by decide, ?_⟩
  have hs : sigma 168 = 480 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_169 :
    ∃ k : ℕ, k ≤ 169 ∧ Nat.Prime (k * sigma 169 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 169 = 183 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_170 :
    ∃ k : ℕ, k ≤ 170 ∧ Nat.Prime (k * sigma 170 + 1) := by
  refine ⟨4, by decide, ?_⟩
  have hs : sigma 170 = 324 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_171 :
    ∃ k : ℕ, k ≤ 171 ∧ Nat.Prime (k * sigma 171 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 171 = 260 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_172 :
    ∃ k : ℕ, k ≤ 172 ∧ Nat.Prime (k * sigma 172 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 172 = 308 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_173 :
    ∃ k : ℕ, k ≤ 173 ∧ Nat.Prime (k * sigma 173 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 173 = 174 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_174 :
    ∃ k : ℕ, k ≤ 174 ∧ Nat.Prime (k * sigma 174 + 1) := by
  refine ⟨5, by decide, ?_⟩
  have hs : sigma 174 = 360 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_175 :
    ∃ k : ℕ, k ≤ 175 ∧ Nat.Prime (k * sigma 175 + 1) := by
  refine ⟨6, by decide, ?_⟩
  have hs : sigma 175 = 248 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_176 :
    ∃ k : ℕ, k ≤ 176 ∧ Nat.Prime (k * sigma 176 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 176 = 372 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_177 :
    ∃ k : ℕ, k ≤ 177 ∧ Nat.Prime (k * sigma 177 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 177 = 240 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_178 :
    ∃ k : ℕ, k ≤ 178 ∧ Nat.Prime (k * sigma 178 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 178 = 270 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_179 :
    ∃ k : ℕ, k ≤ 179 ∧ Nat.Prime (k * sigma 179 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 179 = 180 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_180 :
    ∃ k : ℕ, k ≤ 180 ∧ Nat.Prime (k * sigma 180 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 180 = 546 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_181 :
    ∃ k : ℕ, k ≤ 181 ∧ Nat.Prime (k * sigma 181 + 1) := by
  refine ⟨3, by decide, ?_⟩
  have hs : sigma 181 = 182 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_182 :
    ∃ k : ℕ, k ≤ 182 ∧ Nat.Prime (k * sigma 182 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 182 = 336 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_183 :
    ∃ k : ℕ, k ≤ 183 ∧ Nat.Prime (k * sigma 183 + 1) := by
  refine ⟨6, by decide, ?_⟩
  have hs : sigma 183 = 248 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_184 :
    ∃ k : ℕ, k ≤ 184 ∧ Nat.Prime (k * sigma 184 + 1) := by
  refine ⟨5, by decide, ?_⟩
  have hs : sigma 184 = 360 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_185 :
    ∃ k : ℕ, k ≤ 185 ∧ Nat.Prime (k * sigma 185 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 185 = 228 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_186 :
    ∃ k : ℕ, k ≤ 186 ∧ Nat.Prime (k * sigma 186 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 186 = 384 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_187 :
    ∃ k : ℕ, k ≤ 187 ∧ Nat.Prime (k * sigma 187 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 187 = 216 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_188 :
    ∃ k : ℕ, k ≤ 188 ∧ Nat.Prime (k * sigma 188 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 188 = 336 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_189 :
    ∃ k : ℕ, k ≤ 189 ∧ Nat.Prime (k * sigma 189 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 189 = 320 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_190 :
    ∃ k : ℕ, k ≤ 190 ∧ Nat.Prime (k * sigma 190 + 1) := by
  refine ⟨5, by decide, ?_⟩
  have hs : sigma 190 = 360 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_191 :
    ∃ k : ℕ, k ≤ 191 ∧ Nat.Prime (k * sigma 191 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 191 = 192 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_192 :
    ∃ k : ℕ, k ≤ 192 ∧ Nat.Prime (k * sigma 192 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 192 = 508 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_193 :
    ∃ k : ℕ, k ≤ 193 ∧ Nat.Prime (k * sigma 193 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 193 = 194 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_194 :
    ∃ k : ℕ, k ≤ 194 ∧ Nat.Prime (k * sigma 194 + 1) := by
  refine ⟨3, by decide, ?_⟩
  have hs : sigma 194 = 294 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_195 :
    ∃ k : ℕ, k ≤ 195 ∧ Nat.Prime (k * sigma 195 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 195 = 336 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_196 :
    ∃ k : ℕ, k ≤ 196 ∧ Nat.Prime (k * sigma 196 + 1) := by
  refine ⟨4, by decide, ?_⟩
  have hs : sigma 196 = 399 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_197 :
    ∃ k : ℕ, k ≤ 197 ∧ Nat.Prime (k * sigma 197 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 197 = 198 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_198 :
    ∃ k : ℕ, k ≤ 198 ∧ Nat.Prime (k * sigma 198 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 198 = 468 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_199 :
    ∃ k : ℕ, k ≤ 199 ∧ Nat.Prime (k * sigma 199 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 199 = 200 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_200 :
    ∃ k : ℕ, k ≤ 200 ∧ Nat.Prime (k * sigma 200 + 1) := by
  refine ⟨4, by decide, ?_⟩
  have hs : sigma 200 = 465 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_201 :
    ∃ k : ℕ, k ≤ 201 ∧ Nat.Prime (k * sigma 201 + 1) := by
  refine ⟨5, by decide, ?_⟩
  have hs : sigma 201 = 272 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_202 :
    ∃ k : ℕ, k ≤ 202 ∧ Nat.Prime (k * sigma 202 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 202 = 306 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_203 :
    ∃ k : ℕ, k ≤ 203 ∧ Nat.Prime (k * sigma 203 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 203 = 240 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_204 :
    ∃ k : ℕ, k ≤ 204 ∧ Nat.Prime (k * sigma 204 + 1) := by
  refine ⟨2, by decide, ?_⟩
  have hs : sigma 204 = 504 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_205 :
    ∃ k : ℕ, k ≤ 205 ∧ Nat.Prime (k * sigma 205 + 1) := by
  refine ⟨3, by decide, ?_⟩
  have hs : sigma 205 = 252 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_206 :
    ∃ k : ℕ, k ≤ 206 ∧ Nat.Prime (k * sigma 206 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 206 = 312 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_207 :
    ∃ k : ℕ, k ≤ 207 ∧ Nat.Prime (k * sigma 207 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 207 = 312 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_208 :
    ∃ k : ℕ, k ≤ 208 ∧ Nat.Prime (k * sigma 208 + 1) := by
  refine ⟨3, by decide, ?_⟩
  have hs : sigma 208 = 434 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_209 :
    ∃ k : ℕ, k ≤ 209 ∧ Nat.Prime (k * sigma 209 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 209 = 240 := by
    unfold sigma
    decide
  rw [hs]
  norm_num
private theorem exists_210 :
    ∃ k : ℕ, k ≤ 210 ∧ Nat.Prime (k * sigma 210 + 1) := by
  refine ⟨1, by decide, ?_⟩
  have hs : sigma 210 = 576 := by
    unfold sigma
    decide
  rw [hs]
  norm_num

private theorem exists_block_61_80 (n : ℕ) (hlo : 61 ≤ n) (hhi : n ≤ 80) (h1 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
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
  · exact exists_80
private theorem exists_block_81_100 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 100) (h1 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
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
  · exact exists_100
private theorem exists_block_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120) (h1 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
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
  · exact exists_120
private theorem exists_block_121_140 (n : ℕ) (hlo : 121 ≤ n) (hhi : n ≤ 140) (h1 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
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
  · exact exists_140
private theorem exists_block_141_160 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 160) (h1 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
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
  · exact exists_160
private theorem exists_block_161_180 (n : ℕ) (hlo : 161 ≤ n) (hhi : n ≤ 180) (h1 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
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
  · exact exists_180
private theorem exists_block_181_200 (n : ℕ) (hlo : 181 ≤ n) (hhi : n ≤ 200) (h1 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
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
  · exact exists_200
private theorem exists_block_201_210 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 210) (h1 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
  · exact exists_201
  · exact exists_202
  · exact exists_203
  · exact exists_204
  · exact exists_205
  · exact exists_206
  · exact exists_207
  · exact exists_208
  · exact exists_209
  · exact exists_210

private theorem exists_of_range (n : ℕ) (hn : 60 < n) (hN : n ≤ 210) (h1 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  have hlo : 61 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 210 := hN
  rcases Nat.lt_or_ge n 81 with hcut81 | hcut81
  · exact exists_block_61_80 n hlo (Nat.lt_succ_iff.mp hcut81) h1
  rcases Nat.lt_or_ge n 101 with hcut101 | hcut101
  · exact exists_block_81_100 n hcut81 (Nat.lt_succ_iff.mp hcut101) h1
  rcases Nat.lt_or_ge n 121 with hcut121 | hcut121
  · exact exists_block_101_120 n hcut101 (Nat.lt_succ_iff.mp hcut121) h1
  rcases Nat.lt_or_ge n 141 with hcut141 | hcut141
  · exact exists_block_121_140 n hcut121 (Nat.lt_succ_iff.mp hcut141) h1
  rcases Nat.lt_or_ge n 161 with hcut161 | hcut161
  · exact exists_block_141_160 n hcut141 (Nat.lt_succ_iff.mp hcut161) h1
  rcases Nat.lt_or_ge n 181 with hcut181 | hcut181
  · exact exists_block_161_180 n hcut161 (Nat.lt_succ_iff.mp hcut181) h1
  rcases Nat.lt_or_ge n 201 with hcut201 | hcut201
  · exact exists_block_181_200 n hcut181 (Nat.lt_succ_iff.mp hcut201) h1
  exact exists_block_201_210 n hcut201 hhi h1

def H1 : Prop :=
  ∀ n : ℕ, 60 < n → n ≤ 210 → 1 ≤ n →
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1)

def H2 : Prop :=
  ∀ n : ℕ, 210 < n → 1 ≤ n →
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1)

theorem H1_holds : H1 := by
  intro n hn hN h1
  exact exists_of_range n hn hN h1

theorem main : H1 → H2 → OMA.R_oeis_a072341_R1.H2 := by
  intro h1 h2 n hn h1n
  rcases Nat.lt_or_ge 210 n with h | h
  · exact h2 n h h1n
  · exact h1 n hn h h1n

end OMA.R_oeis_a072341_R1_H2_R1
