import OMAReductions.R_oeis_a350088_R1
import Mathlib

/-
  Every n with 128 < n ≤ 300 satisfies the claim H3 of oeis-a350088.R1, by explicit witnesses.
  The leftover is every n > 300.
-/

namespace OMA.R_oeis_a350088_R1_H3_R1

private theorem exists_129 (hc : 129 % 16 ≠ 0) (hs : ¬ IsSquare 129) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 129 % 2 ∧
      129 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨9, 2, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 (hc : 130 % 16 ≠ 0) (hs : ¬ IsSquare 130) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 130 % 2 ∧
      130 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 3, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (hc : 131 % 16 ≠ 0) (hs : ¬ IsSquare 131) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 131 % 2 ∧
      131 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨8, 1, 1, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 1, 1, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hc : 132 % 16 ≠ 0) (hs : ¬ IsSquare 132) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 132 % 2 ∧
      132 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 3, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (hc : 133 % 16 ≠ 0) (hs : ¬ IsSquare 133) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 133 % 2 ∧
      133 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨10, 1, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 (hc : 134 % 16 ≠ 0) (hs : ¬ IsSquare 134) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 134 % 2 ∧
      134 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 3, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (hc : 135 % 16 ≠ 0) (hs : ¬ IsSquare 135) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 135 % 2 ∧
      135 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨11, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1, 1, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 (hc : 136 % 16 ≠ 0) (hs : ¬ IsSquare 136) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 136 % 2 ∧
      136 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 3, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (hc : 137 % 16 ≠ 0) (hs : ¬ IsSquare 137) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 137 % 2 ∧
      137 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨11, 2, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (hc : 138 % 16 ≠ 0) (hs : ¬ IsSquare 138) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 138 % 2 ∧
      138 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 3, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 (hc : 139 % 16 ≠ 0) (hs : ¬ IsSquare 139) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 139 % 2 ∧
      139 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨11, 2, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hc : 140 % 16 ≠ 0) (hs : ¬ IsSquare 140) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 140 % 2 ∧
      140 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨10, 1, 2, 0, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2, 2, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (hc : 141 % 16 ≠ 0) (hs : ¬ IsSquare 141) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 141 % 2 ∧
      141 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨11, 2, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (hc : 142 % 16 ≠ 0) (hs : ¬ IsSquare 142) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 142 % 2 ∧
      142 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 3, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (hc : 143 % 16 ≠ 0) (hs : ¬ IsSquare 143) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 143 % 2 ∧
      143 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨11, 2, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 (hc : 144 % 16 ≠ 0) (hs : ¬ IsSquare 144) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 144 % 2 ∧
      144 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_145 (hc : 145 % 16 ≠ 0) (hs : ¬ IsSquare 145) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 145 % 2 ∧
      145 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨12, 1, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 1, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (hc : 146 % 16 ≠ 0) (hs : ¬ IsSquare 146) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 146 % 2 ∧
      146 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨12, 0, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 0, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 (hc : 147 % 16 ≠ 0) (hs : ¬ IsSquare 147) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 147 % 2 ∧
      147 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨12, 1, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 1, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (hc : 148 % 16 ≠ 0) (hs : ¬ IsSquare 148) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 148 % 2 ∧
      148 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨10, 2, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 2, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (hc : 149 % 16 ≠ 0) (hs : ¬ IsSquare 149) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 149 % 2 ∧
      149 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 3, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hc : 150 % 16 ≠ 0) (hs : ¬ IsSquare 150) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 150 % 2 ∧
      150 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨12, 0, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 0, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 (hc : 151 % 16 ≠ 0) (hs : ¬ IsSquare 151) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 151 % 2 ∧
      151 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨12, 1, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 1, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (hc : 152 % 16 ≠ 0) (hs : ¬ IsSquare 152) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 152 % 2 ∧
      152 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨10, 2, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 2, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 (hc : 153 % 16 ≠ 0) (hs : ¬ IsSquare 153) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 153 % 2 ∧
      153 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨11, 0, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 0, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 (hc : 154 % 16 ≠ 0) (hs : ¬ IsSquare 154) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 154 % 2 ∧
      154 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨11, 1, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 (hc : 155 % 16 ≠ 0) (hs : ¬ IsSquare 155) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 155 % 2 ∧
      155 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨10, 2, 2, 0, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 0, 0, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_156 (hc : 156 % 16 ≠ 0) (hs : ¬ IsSquare 156) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 156 % 2 ∧
      156 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 3, 1, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 1, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_157 (hc : 157 % 16 ≠ 0) (hs : ¬ IsSquare 157) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 157 % 2 ∧
      157 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨11, 0, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 0, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 (hc : 158 % 16 ≠ 0) (hs : ¬ IsSquare 158) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 158 % 2 ∧
      158 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨11, 1, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 (hc : 159 % 16 ≠ 0) (hs : ¬ IsSquare 159) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 159 % 2 ∧
      159 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨10, 2, 2, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 2, 2, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_160 (hc : 160 % 16 ≠ 0) (hs : ¬ IsSquare 160) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 160 % 2 ∧
      160 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_161 (hc : 161 % 16 ≠ 0) (hs : ¬ IsSquare 161) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 161 % 2 ∧
      161 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨9, 2, 0, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2, 0, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_162 (hc : 162 % 16 ≠ 0) (hs : ¬ IsSquare 162) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 162 % 2 ∧
      162 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨9, 3, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_163 (hc : 163 % 16 ≠ 0) (hs : ¬ IsSquare 163) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 163 % 2 ∧
      163 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 (hc : 164 % 16 ≠ 0) (hs : ¬ IsSquare 164) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 164 % 2 ∧
      164 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨9, 3, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_165 (hc : 165 % 16 ≠ 0) (hs : ¬ IsSquare 165) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 165 % 2 ∧
      165 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨10, 1, 0, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 0, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_166 (hc : 166 % 16 ≠ 0) (hs : ¬ IsSquare 166) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 166 % 2 ∧
      166 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 0, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_167 (hc : 167 % 16 ≠ 0) (hs : ¬ IsSquare 167) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 167 % 2 ∧
      167 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 1, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 (hc : 168 % 16 ≠ 0) (hs : ¬ IsSquare 168) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 168 % 2 ∧
      168 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨9, 3, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_169 (hc : 169 % 16 ≠ 0) (hs : ¬ IsSquare 169) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 169 % 2 ∧
      169 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd ⟨13, by norm_num⟩ hs
private theorem exists_170 (hc : 170 % 16 ≠ 0) (hs : ¬ IsSquare 170) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 170 % 2 ∧
      170 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨13, 1, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_171 (hc : 171 % 16 ≠ 0) (hs : ¬ IsSquare 171) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 171 % 2 ∧
      171 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨13, 0, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 0, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_172 (hc : 172 % 16 ≠ 0) (hs : ¬ IsSquare 172) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 172 % 2 ∧
      172 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨13, 1, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_173 (hc : 173 % 16 ≠ 0) (hs : ¬ IsSquare 173) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 173 % 2 ∧
      173 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨13, 0, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 0, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 (hc : 174 % 16 ≠ 0) (hs : ¬ IsSquare 174) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 174 % 2 ∧
      174 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨13, 1, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_175 (hc : 175 % 16 ≠ 0) (hs : ¬ IsSquare 175) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 175 % 2 ∧
      175 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨13, 0, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 0, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_176 (hc : 176 % 16 ≠ 0) (hs : ¬ IsSquare 176) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 176 % 2 ∧
      176 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_177 (hc : 177 % 16 ≠ 0) (hs : ¬ IsSquare 177) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 177 % 2 ∧
      177 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨12, 1, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 1, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_178 (hc : 178 % 16 ≠ 0) (hs : ¬ IsSquare 178) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 178 % 2 ∧
      178 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 0, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 0, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_179 (hc : 179 % 16 ≠ 0) (hs : ¬ IsSquare 179) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 179 % 2 ∧
      179 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 1, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 (hc : 180 % 16 ≠ 0) (hs : ¬ IsSquare 180) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 180 % 2 ∧
      180 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨12, 0, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 0, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_181 (hc : 181 % 16 ≠ 0) (hs : ¬ IsSquare 181) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 181 % 2 ∧
      181 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨10, 3, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 3, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_182 (hc : 182 % 16 ≠ 0) (hs : ¬ IsSquare 182) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 182 % 2 ∧
      182 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 2, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_183 (hc : 183 % 16 ≠ 0) (hs : ¬ IsSquare 183) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 183 % 2 ∧
      183 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨10, 3, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 3, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_184 (hc : 184 % 16 ≠ 0) (hs : ¬ IsSquare 184) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 184 % 2 ∧
      184 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨12, 1, 2, 0, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 0, 0, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_185 (hc : 185 % 16 ≠ 0) (hs : ¬ IsSquare 185) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 185 % 2 ∧
      185 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨13, 2, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_186 (hc : 186 % 16 ≠ 0) (hs : ¬ IsSquare 186) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 186 % 2 ∧
      186 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 2, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_187 (hc : 187 % 16 ≠ 0) (hs : ¬ IsSquare 187) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 187 % 2 ∧
      187 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨13, 2, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_188 (hc : 188 % 16 ≠ 0) (hs : ¬ IsSquare 188) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 188 % 2 ∧
      188 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 1, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_189 (hc : 189 % 16 ≠ 0) (hs : ¬ IsSquare 189) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 189 % 2 ∧
      189 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨13, 2, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_190 (hc : 190 % 16 ≠ 0) (hs : ¬ IsSquare 190) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 190 % 2 ∧
      190 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨10, 3, 1, 0, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1, 3, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_191 (hc : 191 % 16 ≠ 0) (hs : ¬ IsSquare 191) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 191 % 2 ∧
      191 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨13, 2, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 (hc : 192 % 16 ≠ 0) (hs : ¬ IsSquare 192) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 192 % 2 ∧
      192 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_193 (hc : 193 % 16 ≠ 0) (hs : ¬ IsSquare 193) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 193 % 2 ∧
      193 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨9, 2, 2, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 2, 2, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 (hc : 194 % 16 ≠ 0) (hs : ¬ IsSquare 194) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 194 % 2 ∧
      194 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨9, 3, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 3, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_195 (hc : 195 % 16 ≠ 0) (hs : ¬ IsSquare 195) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 195 % 2 ∧
      195 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 1, 3, 0, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1, 1, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_196 (hc : 196 % 16 ≠ 0) (hs : ¬ IsSquare 196) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 196 % 2 ∧
      196 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd ⟨14, by norm_num⟩ hs
private theorem exists_197 (hc : 197 % 16 ≠ 0) (hs : ¬ IsSquare 197) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 197 % 2 ∧
      197 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨14, 1, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 (hc : 198 % 16 ≠ 0) (hs : ¬ IsSquare 198) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 198 % 2 ∧
      198 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨14, 0, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 0, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_199 (hc : 199 % 16 ≠ 0) (hs : ¬ IsSquare 199) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 199 % 2 ∧
      199 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨14, 1, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_200 (hc : 200 % 16 ≠ 0) (hs : ¬ IsSquare 200) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 200 % 2 ∧
      200 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨14, 0, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 0, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_201 (hc : 201 % 16 ≠ 0) (hs : ¬ IsSquare 201) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 201 % 2 ∧
      201 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨13, 0, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 0, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_202 (hc : 202 % 16 ≠ 0) (hs : ¬ IsSquare 202) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 202 % 2 ∧
      202 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨11, 3, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_203 (hc : 203 % 16 ≠ 0) (hs : ¬ IsSquare 203) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 203 % 2 ∧
      203 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 2, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_204 (hc : 204 % 16 ≠ 0) (hs : ¬ IsSquare 204) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 204 % 2 ∧
      204 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨11, 3, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_205 (hc : 205 % 16 ≠ 0) (hs : ¬ IsSquare 205) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 205 % 2 ∧
      205 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨13, 0, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 0, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_206 (hc : 206 % 16 ≠ 0) (hs : ¬ IsSquare 206) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 206 % 2 ∧
      206 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨11, 3, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_207 (hc : 207 % 16 ≠ 0) (hs : ¬ IsSquare 207) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 207 % 2 ∧
      207 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 2, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_208 (hc : 208 % 16 ≠ 0) (hs : ¬ IsSquare 208) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 208 % 2 ∧
      208 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_209 (hc : 209 % 16 ≠ 0) (hs : ¬ IsSquare 209) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 209 % 2 ∧
      209 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨12, 1, 0, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 1, 0, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_210 (hc : 210 % 16 ≠ 0) (hs : ¬ IsSquare 210) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 210 % 2 ∧
      210 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨12, 0, 1, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 0, 1, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_211 (hc : 211 % 16 ≠ 0) (hs : ¬ IsSquare 211) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 211 % 2 ∧
      211 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 0, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 0, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_212 (hc : 212 % 16 ≠ 0) (hs : ¬ IsSquare 212) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 212 % 2 ∧
      212 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨14, 2, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 2, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_213 (hc : 213 % 16 ≠ 0) (hs : ¬ IsSquare 213) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 213 % 2 ∧
      213 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨10, 3, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 3, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_214 (hc : 214 % 16 ≠ 0) (hs : ¬ IsSquare 214) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 214 % 2 ∧
      214 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨14, 2, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 2, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_215 (hc : 215 % 16 ≠ 0) (hs : ¬ IsSquare 215) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 215 % 2 ∧
      215 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 0, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 0, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_216 (hc : 216 % 16 ≠ 0) (hs : ¬ IsSquare 216) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 216 % 2 ∧
      216 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨14, 2, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 2, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_217 (hc : 217 % 16 ≠ 0) (hs : ¬ IsSquare 217) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 217 % 2 ∧
      217 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨13, 2, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_218 (hc : 218 % 16 ≠ 0) (hs : ¬ IsSquare 218) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 218 % 2 ∧
      218 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨14, 2, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 2, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_219 (hc : 219 % 16 ≠ 0) (hs : ¬ IsSquare 219) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 219 % 2 ∧
      219 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨14, 2, 0, 0, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3, 1, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_220 (hc : 220 % 16 ≠ 0) (hs : ¬ IsSquare 220) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 220 % 2 ∧
      220 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨10, 3, 2, 0, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 1, 0, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_221 (hc : 221 % 16 ≠ 0) (hs : ¬ IsSquare 221) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 221 % 2 ∧
      221 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨13, 2, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_222 (hc : 222 % 16 ≠ 0) (hs : ¬ IsSquare 222) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 222 % 2 ∧
      222 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 0, 3, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 0, 3, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_223 (hc : 223 % 16 ≠ 0) (hs : ¬ IsSquare 223) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 223 % 2 ∧
      223 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨14, 2, 0, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 2, 0, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_224 (hc : 224 % 16 ≠ 0) (hs : ¬ IsSquare 224) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 224 % 2 ∧
      224 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_225 (hc : 225 % 16 ≠ 0) (hs : ¬ IsSquare 225) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 225 % 2 ∧
      225 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd ⟨15, by norm_num⟩ hs
private theorem exists_226 (hc : 226 % 16 ≠ 0) (hs : ¬ IsSquare 226) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 226 % 2 ∧
      226 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨15, 1, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 1, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_227 (hc : 227 % 16 ≠ 0) (hs : ¬ IsSquare 227) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 227 % 2 ∧
      227 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨15, 0, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 0, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_228 (hc : 228 % 16 ≠ 0) (hs : ¬ IsSquare 228) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 228 % 2 ∧
      228 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨15, 1, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 1, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_229 (hc : 229 % 16 ≠ 0) (hs : ¬ IsSquare 229) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 229 % 2 ∧
      229 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨14, 1, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_230 (hc : 230 % 16 ≠ 0) (hs : ¬ IsSquare 230) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 230 % 2 ∧
      230 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨15, 1, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 1, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_231 (hc : 231 % 16 ≠ 0) (hs : ¬ IsSquare 231) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 231 % 2 ∧
      231 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨15, 0, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 0, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_232 (hc : 232 % 16 ≠ 0) (hs : ¬ IsSquare 232) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 232 % 2 ∧
      232 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨15, 1, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 1, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_233 (hc : 233 % 16 ≠ 0) (hs : ¬ IsSquare 233) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 233 % 2 ∧
      233 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨14, 1, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_234 (hc : 234 % 16 ≠ 0) (hs : ¬ IsSquare 234) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 234 % 2 ∧
      234 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨11, 3, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_235 (hc : 235 % 16 ≠ 0) (hs : ¬ IsSquare 235) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 235 % 2 ∧
      235 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨13, 0, 1, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 0, 1, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_236 (hc : 236 % 16 ≠ 0) (hs : ¬ IsSquare 236) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 236 % 2 ∧
      236 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨13, 1, 1, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1, 1, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_237 (hc : 237 % 16 ≠ 0) (hs : ¬ IsSquare 237) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 237 % 2 ∧
      237 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨15, 1, 0, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 1, 0, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_238 (hc : 238 % 16 ≠ 0) (hs : ¬ IsSquare 238) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 238 % 2 ∧
      238 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨11, 3, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_239 (hc : 239 % 16 ≠ 0) (hs : ¬ IsSquare 239) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 239 % 2 ∧
      239 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨15, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 1, 1, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_240 (hc : 240 % 16 ≠ 0) (hs : ¬ IsSquare 240) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 240 % 2 ∧
      240 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_241 (hc : 241 % 16 ≠ 0) (hs : ¬ IsSquare 241) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 241 % 2 ∧
      241 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨15, 2, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 2, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_242 (hc : 242 % 16 ≠ 0) (hs : ¬ IsSquare 242) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 242 % 2 ∧
      242 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨8, 2, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 2, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_243 (hc : 243 % 16 ≠ 0) (hs : ¬ IsSquare 243) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 243 % 2 ∧
      243 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨15, 2, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 2, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_244 (hc : 244 % 16 ≠ 0) (hs : ¬ IsSquare 244) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 244 % 2 ∧
      244 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨14, 2, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 2, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_245 (hc : 245 % 16 ≠ 0) (hs : ¬ IsSquare 245) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 245 % 2 ∧
      245 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨15, 2, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 2, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_246 (hc : 246 % 16 ≠ 0) (hs : ¬ IsSquare 246) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 246 % 2 ∧
      246 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨8, 2, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 2, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_247 (hc : 247 % 16 ≠ 0) (hs : ¬ IsSquare 247) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 247 % 2 ∧
      247 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 3, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_248 (hc : 248 % 16 ≠ 0) (hs : ¬ IsSquare 248) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 248 % 2 ∧
      248 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨14, 2, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 2, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_249 (hc : 249 % 16 ≠ 0) (hs : ¬ IsSquare 249) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 249 % 2 ∧
      249 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨13, 2, 0, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 2, 0, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_250 (hc : 250 % 16 ≠ 0) (hs : ¬ IsSquare 250) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 250 % 2 ∧
      250 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨13, 3, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_251 (hc : 251 % 16 ≠ 0) (hs : ¬ IsSquare 251) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 251 % 2 ∧
      251 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 3, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_252 (hc : 252 % 16 ≠ 0) (hs : ¬ IsSquare 252) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 252 % 2 ∧
      252 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨13, 3, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_253 (hc : 253 % 16 ≠ 0) (hs : ¬ IsSquare 253) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 253 % 2 ∧
      253 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨8, 2, 3, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 2, 3, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_254 (hc : 254 % 16 ≠ 0) (hs : ¬ IsSquare 254) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 254 % 2 ∧
      254 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨13, 3, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_255 (hc : 255 % 16 ≠ 0) (hs : ¬ IsSquare 255) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 255 % 2 ∧
      255 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨14, 2, 2, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 2, 2, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_256 (hc : 256 % 16 ≠ 0) (hs : ¬ IsSquare 256) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 256 % 2 ∧
      256 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_257 (hc : 257 % 16 ≠ 0) (hs : ¬ IsSquare 257) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 257 % 2 ∧
      257 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨16, 1, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 1, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_258 (hc : 258 % 16 ≠ 0) (hs : ¬ IsSquare 258) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 258 % 2 ∧
      258 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨16, 0, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 0, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_259 (hc : 259 % 16 ≠ 0) (hs : ¬ IsSquare 259) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 259 % 2 ∧
      259 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨16, 1, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 1, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_260 (hc : 260 % 16 ≠ 0) (hs : ¬ IsSquare 260) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 260 % 2 ∧
      260 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_261 (hc : 261 % 16 ≠ 0) (hs : ¬ IsSquare 261) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 261 % 2 ∧
      261 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨16, 1, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 1, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_262 (hc : 262 % 16 ≠ 0) (hs : ¬ IsSquare 262) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 262 % 2 ∧
      262 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_263 (hc : 263 % 16 ≠ 0) (hs : ¬ IsSquare 263) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 263 % 2 ∧
      263 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨10, 1, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_264 (hc : 264 % 16 ≠ 0) (hs : ¬ IsSquare 264) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 264 % 2 ∧
      264 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_265 (hc : 265 % 16 ≠ 0) (hs : ¬ IsSquare 265) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 265 % 2 ∧
      265 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 4, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_266 (hc : 266 % 16 ≠ 0) (hs : ¬ IsSquare 266) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 266 % 2 ∧
      266 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_267 (hc : 267 % 16 ≠ 0) (hs : ¬ IsSquare 267) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 267 % 2 ∧
      267 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 4, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_268 (hc : 268 % 16 ≠ 0) (hs : ¬ IsSquare 268) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 268 % 2 ∧
      268 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 3, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_269 (hc : 269 % 16 ≠ 0) (hs : ¬ IsSquare 269) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 269 % 2 ∧
      269 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 4, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_270 (hc : 270 % 16 ≠ 0) (hs : ¬ IsSquare 270) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 270 % 2 ∧
      270 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨10, 1, 3, 0, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 1, 1, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_271 (hc : 271 % 16 ≠ 0) (hs : ¬ IsSquare 271) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 271 % 2 ∧
      271 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 4, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_272 (hc : 272 % 16 ≠ 0) (hs : ¬ IsSquare 272) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 272 % 2 ∧
      272 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_273 (hc : 273 % 16 ≠ 0) (hs : ¬ IsSquare 273) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 273 % 2 ∧
      273 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨15, 2, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 2, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_274 (hc : 274 % 16 ≠ 0) (hs : ¬ IsSquare 274) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 274 % 2 ∧
      274 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨16, 2, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 2, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_275 (hc : 275 % 16 ≠ 0) (hs : ¬ IsSquare 275) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 275 % 2 ∧
      275 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 0, 3, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 0, 3, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_276 (hc : 276 % 16 ≠ 0) (hs : ¬ IsSquare 276) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 276 % 2 ∧
      276 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨16, 2, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 2, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_277 (hc : 277 % 16 ≠ 0) (hs : ¬ IsSquare 277) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 277 % 2 ∧
      277 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨14, 3, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 3, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_278 (hc : 278 % 16 ≠ 0) (hs : ¬ IsSquare 278) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 278 % 2 ∧
      278 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨10, 2, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 2, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_279 (hc : 279 % 16 ≠ 0) (hs : ¬ IsSquare 279) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 279 % 2 ∧
      279 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨14, 3, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 3, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_280 (hc : 280 % 16 ≠ 0) (hs : ¬ IsSquare 280) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 280 % 2 ∧
      280 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨15, 2, 2, 0, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 0, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_281 (hc : 281 % 16 ≠ 0) (hs : ¬ IsSquare 281) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 281 % 2 ∧
      281 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 4, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_282 (hc : 282 % 16 ≠ 0) (hs : ¬ IsSquare 282) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 282 % 2 ∧
      282 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨13, 3, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_283 (hc : 283 % 16 ≠ 0) (hs : ¬ IsSquare 283) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 283 % 2 ∧
      283 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 4, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_284 (hc : 284 % 16 ≠ 0) (hs : ¬ IsSquare 284) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 284 % 2 ∧
      284 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨11, 1, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_285 (hc : 285 % 16 ≠ 0) (hs : ¬ IsSquare 285) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 285 % 2 ∧
      285 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 4, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_286 (hc : 286 % 16 ≠ 0) (hs : ¬ IsSquare 286) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 286 % 2 ∧
      286 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨13, 3, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_287 (hc : 287 % 16 ≠ 0) (hs : ¬ IsSquare 287) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 287 % 2 ∧
      287 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 4, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_288 (hc : 288 % 16 ≠ 0) (hs : ¬ IsSquare 288) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 288 % 2 ∧
      288 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_289 (hc : 289 % 16 ≠ 0) (hs : ¬ IsSquare 289) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 289 % 2 ∧
      289 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd ⟨17, by norm_num⟩ hs
private theorem exists_290 (hc : 290 % 16 ≠ 0) (hs : ¬ IsSquare 290) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 290 % 2 ∧
      290 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨17, 1, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_291 (hc : 291 % 16 ≠ 0) (hs : ¬ IsSquare 291) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 291 % 2 ∧
      291 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨17, 0, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 0, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_292 (hc : 292 % 16 ≠ 0) (hs : ¬ IsSquare 292) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 292 % 2 ∧
      292 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 4, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 0, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_293 (hc : 293 % 16 ≠ 0) (hs : ¬ IsSquare 293) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 293 % 2 ∧
      293 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨17, 0, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 0, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_294 (hc : 294 % 16 ≠ 0) (hs : ¬ IsSquare 294) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 294 % 2 ∧
      294 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 4, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_295 (hc : 295 % 16 ≠ 0) (hs : ¬ IsSquare 295) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 295 % 2 ∧
      295 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨17, 0, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 0, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_296 (hc : 296 % 16 ≠ 0) (hs : ¬ IsSquare 296) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 296 % 2 ∧
      296 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 4, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_297 (hc : 297 % 16 ≠ 0) (hs : ¬ IsSquare 297) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 297 % 2 ∧
      297 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 4, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_298 (hc : 298 % 16 ≠ 0) (hs : ¬ IsSquare 298) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 298 % 2 ∧
      298 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 4, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_299 (hc : 299 % 16 ≠ 0) (hs : ¬ IsSquare 299) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 299 % 2 ∧
      299 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨11, 2, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_300 (hc : 300 % 16 ≠ 0) (hs : ¬ IsSquare 300) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 300 % 2 ∧
      300 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨17, 0, 0, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 0, 0, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_129_148 (n : ℕ) (hlo : 129 ≤ n) (hhi : n ≤ 148) (hc : n % 16 ≠ 0) (hs : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_129 hc hs
  · exact exists_130 hc hs
  · exact exists_131 hc hs
  · exact exists_132 hc hs
  · exact exists_133 hc hs
  · exact exists_134 hc hs
  · exact exists_135 hc hs
  · exact exists_136 hc hs
  · exact exists_137 hc hs
  · exact exists_138 hc hs
  · exact exists_139 hc hs
  · exact exists_140 hc hs
  · exact exists_141 hc hs
  · exact exists_142 hc hs
  · exact exists_143 hc hs
  · exact exists_144 hc hs
  · exact exists_145 hc hs
  · exact exists_146 hc hs
  · exact exists_147 hc hs
  · exact exists_148 hc hs
private theorem exists_block_149_168 (n : ℕ) (hlo : 149 ≤ n) (hhi : n ≤ 168) (hc : n % 16 ≠ 0) (hs : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_149 hc hs
  · exact exists_150 hc hs
  · exact exists_151 hc hs
  · exact exists_152 hc hs
  · exact exists_153 hc hs
  · exact exists_154 hc hs
  · exact exists_155 hc hs
  · exact exists_156 hc hs
  · exact exists_157 hc hs
  · exact exists_158 hc hs
  · exact exists_159 hc hs
  · exact exists_160 hc hs
  · exact exists_161 hc hs
  · exact exists_162 hc hs
  · exact exists_163 hc hs
  · exact exists_164 hc hs
  · exact exists_165 hc hs
  · exact exists_166 hc hs
  · exact exists_167 hc hs
  · exact exists_168 hc hs
private theorem exists_block_169_188 (n : ℕ) (hlo : 169 ≤ n) (hhi : n ≤ 188) (hc : n % 16 ≠ 0) (hs : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_169 hc hs
  · exact exists_170 hc hs
  · exact exists_171 hc hs
  · exact exists_172 hc hs
  · exact exists_173 hc hs
  · exact exists_174 hc hs
  · exact exists_175 hc hs
  · exact exists_176 hc hs
  · exact exists_177 hc hs
  · exact exists_178 hc hs
  · exact exists_179 hc hs
  · exact exists_180 hc hs
  · exact exists_181 hc hs
  · exact exists_182 hc hs
  · exact exists_183 hc hs
  · exact exists_184 hc hs
  · exact exists_185 hc hs
  · exact exists_186 hc hs
  · exact exists_187 hc hs
  · exact exists_188 hc hs
private theorem exists_block_189_208 (n : ℕ) (hlo : 189 ≤ n) (hhi : n ≤ 208) (hc : n % 16 ≠ 0) (hs : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_189 hc hs
  · exact exists_190 hc hs
  · exact exists_191 hc hs
  · exact exists_192 hc hs
  · exact exists_193 hc hs
  · exact exists_194 hc hs
  · exact exists_195 hc hs
  · exact exists_196 hc hs
  · exact exists_197 hc hs
  · exact exists_198 hc hs
  · exact exists_199 hc hs
  · exact exists_200 hc hs
  · exact exists_201 hc hs
  · exact exists_202 hc hs
  · exact exists_203 hc hs
  · exact exists_204 hc hs
  · exact exists_205 hc hs
  · exact exists_206 hc hs
  · exact exists_207 hc hs
  · exact exists_208 hc hs
private theorem exists_block_209_228 (n : ℕ) (hlo : 209 ≤ n) (hhi : n ≤ 228) (hc : n % 16 ≠ 0) (hs : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_209 hc hs
  · exact exists_210 hc hs
  · exact exists_211 hc hs
  · exact exists_212 hc hs
  · exact exists_213 hc hs
  · exact exists_214 hc hs
  · exact exists_215 hc hs
  · exact exists_216 hc hs
  · exact exists_217 hc hs
  · exact exists_218 hc hs
  · exact exists_219 hc hs
  · exact exists_220 hc hs
  · exact exists_221 hc hs
  · exact exists_222 hc hs
  · exact exists_223 hc hs
  · exact exists_224 hc hs
  · exact exists_225 hc hs
  · exact exists_226 hc hs
  · exact exists_227 hc hs
  · exact exists_228 hc hs
private theorem exists_block_229_248 (n : ℕ) (hlo : 229 ≤ n) (hhi : n ≤ 248) (hc : n % 16 ≠ 0) (hs : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_229 hc hs
  · exact exists_230 hc hs
  · exact exists_231 hc hs
  · exact exists_232 hc hs
  · exact exists_233 hc hs
  · exact exists_234 hc hs
  · exact exists_235 hc hs
  · exact exists_236 hc hs
  · exact exists_237 hc hs
  · exact exists_238 hc hs
  · exact exists_239 hc hs
  · exact exists_240 hc hs
  · exact exists_241 hc hs
  · exact exists_242 hc hs
  · exact exists_243 hc hs
  · exact exists_244 hc hs
  · exact exists_245 hc hs
  · exact exists_246 hc hs
  · exact exists_247 hc hs
  · exact exists_248 hc hs
private theorem exists_block_249_268 (n : ℕ) (hlo : 249 ≤ n) (hhi : n ≤ 268) (hc : n % 16 ≠ 0) (hs : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_249 hc hs
  · exact exists_250 hc hs
  · exact exists_251 hc hs
  · exact exists_252 hc hs
  · exact exists_253 hc hs
  · exact exists_254 hc hs
  · exact exists_255 hc hs
  · exact exists_256 hc hs
  · exact exists_257 hc hs
  · exact exists_258 hc hs
  · exact exists_259 hc hs
  · exact exists_260 hc hs
  · exact exists_261 hc hs
  · exact exists_262 hc hs
  · exact exists_263 hc hs
  · exact exists_264 hc hs
  · exact exists_265 hc hs
  · exact exists_266 hc hs
  · exact exists_267 hc hs
  · exact exists_268 hc hs
private theorem exists_block_269_288 (n : ℕ) (hlo : 269 ≤ n) (hhi : n ≤ 288) (hc : n % 16 ≠ 0) (hs : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_269 hc hs
  · exact exists_270 hc hs
  · exact exists_271 hc hs
  · exact exists_272 hc hs
  · exact exists_273 hc hs
  · exact exists_274 hc hs
  · exact exists_275 hc hs
  · exact exists_276 hc hs
  · exact exists_277 hc hs
  · exact exists_278 hc hs
  · exact exists_279 hc hs
  · exact exists_280 hc hs
  · exact exists_281 hc hs
  · exact exists_282 hc hs
  · exact exists_283 hc hs
  · exact exists_284 hc hs
  · exact exists_285 hc hs
  · exact exists_286 hc hs
  · exact exists_287 hc hs
  · exact exists_288 hc hs
private theorem exists_block_289_300 (n : ℕ) (hlo : 289 ≤ n) (hhi : n ≤ 300) (hc : n % 16 ≠ 0) (hs : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_289 hc hs
  · exact exists_290 hc hs
  · exact exists_291 hc hs
  · exact exists_292 hc hs
  · exact exists_293 hc hs
  · exact exists_294 hc hs
  · exact exists_295 hc hs
  · exact exists_296 hc hs
  · exact exists_297 hc hs
  · exact exists_298 hc hs
  · exact exists_299 hc hs
  · exact exists_300 hc hs

private theorem exists_of_range (n : ℕ) (hn : 128 < n) (hN : n ≤ 300) (hc : n % 16 ≠ 0) (hs : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  rcases Nat.lt_or_ge n 149 with h149 | h149
  · exact exists_block_129_148 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h149) hc hs
  rcases Nat.lt_or_ge n 169 with h169 | h169
  · exact exists_block_149_168 n h149 (Nat.lt_succ_iff.mp h169) hc hs
  rcases Nat.lt_or_ge n 189 with h189 | h189
  · exact exists_block_169_188 n h169 (Nat.lt_succ_iff.mp h189) hc hs
  rcases Nat.lt_or_ge n 209 with h209 | h209
  · exact exists_block_189_208 n h189 (Nat.lt_succ_iff.mp h209) hc hs
  rcases Nat.lt_or_ge n 229 with h229 | h229
  · exact exists_block_209_228 n h209 (Nat.lt_succ_iff.mp h229) hc hs
  rcases Nat.lt_or_ge n 249 with h249 | h249
  · exact exists_block_229_248 n h229 (Nat.lt_succ_iff.mp h249) hc hs
  rcases Nat.lt_or_ge n 269 with h269 | h269
  · exact exists_block_249_268 n h249 (Nat.lt_succ_iff.mp h269) hc hs
  rcases Nat.lt_or_ge n 289 with h289 | h289
  · exact exists_block_269_288 n h269 (Nat.lt_succ_iff.mp h289) hc hs
  exact exists_block_289_300 n h289 hN hc hs

def H1 : Prop :=
  ∀ n : ℕ, 128 < n → n ≤ 300 → n % 16 ≠ 0 → ¬ IsSquare n →
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 16 ≠ 0 → ¬ IsSquare n →
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4

theorem H1_holds : H1 := by
  intro n hn hN hc hs
  exact exists_of_range n hn hN hc hs

theorem main : H1 → H2 → OMA.R_oeis_a350088_R1.H3 := by
  intro h1 h2 c hcv n hn hc hs
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h hc hs c hcv
  · exact h1 n hn h hc hs c hcv

end OMA.R_oeis_a350088_R1_H3_R1
