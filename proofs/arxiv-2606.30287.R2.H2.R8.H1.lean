import OMAReductions.R_arxiv_2606_30287_R2_H2_R8
namespace BernoulliNine
open Finset
noncomputable def atom {n : ℕ} (p : ℝ) (x : Fin n → Bool) : ℝ :=
 ∏ i, if x i then p else 1-p
noncomputable def sel (w : Fin 9 → ℝ) (x : Fin 9 → Bool) : ℝ :=
 ∑ i, if x i then w i else 0
noncomputable def ss (w : Fin 9 → ℝ) (i : Fin 210) : ℝ :=
 (![![w 0 + w 1 + w 2, w 0 + w 1 + w 3, w 0 + w 1 + w 4, w 0 + w 1 + w 5, w 0 + w 1 + w 6, w 0 + w 1 + w 7, w 0 + w 1 + w 8, w 0 + w 2 + w 3, w 0 + w 2 + w 4, w 0 + w 2 + w 5, w 0 + w 2 + w 6, w 0 + w 2 + w 7, w 0 + w 2 + w 8, w 0 + w 3 + w 4],
  ![w 0 + w 3 + w 5, w 0 + w 3 + w 6, w 0 + w 3 + w 7, w 0 + w 3 + w 8, w 0 + w 4 + w 5, w 0 + w 4 + w 6, w 0 + w 4 + w 7, w 0 + w 4 + w 8, w 0 + w 5 + w 6, w 0 + w 5 + w 7, w 0 + w 5 + w 8, w 0 + w 6 + w 7, w 0 + w 6 + w 8, w 0 + w 7 + w 8],
  ![w 1 + w 2 + w 3, w 1 + w 2 + w 4, w 1 + w 2 + w 5, w 1 + w 2 + w 6, w 1 + w 2 + w 7, w 1 + w 2 + w 8, w 1 + w 3 + w 4, w 1 + w 3 + w 5, w 1 + w 3 + w 6, w 1 + w 3 + w 7, w 1 + w 3 + w 8, w 1 + w 4 + w 5, w 1 + w 4 + w 6, w 1 + w 4 + w 7],
  ![w 1 + w 4 + w 8, w 1 + w 5 + w 6, w 1 + w 5 + w 7, w 1 + w 5 + w 8, w 1 + w 6 + w 7, w 1 + w 6 + w 8, w 1 + w 7 + w 8, w 2 + w 3 + w 4, w 2 + w 3 + w 5, w 2 + w 3 + w 6, w 2 + w 3 + w 7, w 2 + w 3 + w 8, w 2 + w 4 + w 5, w 2 + w 4 + w 6],
  ![w 2 + w 4 + w 7, w 2 + w 4 + w 8, w 2 + w 5 + w 6, w 2 + w 5 + w 7, w 2 + w 5 + w 8, w 2 + w 6 + w 7, w 2 + w 6 + w 8, w 2 + w 7 + w 8, w 3 + w 4 + w 5, w 3 + w 4 + w 6, w 3 + w 4 + w 7, w 3 + w 4 + w 8, w 3 + w 5 + w 6, w 3 + w 5 + w 7],
  ![w 3 + w 5 + w 8, w 3 + w 6 + w 7, w 3 + w 6 + w 8, w 3 + w 7 + w 8, w 4 + w 5 + w 6, w 4 + w 5 + w 7, w 4 + w 5 + w 8, w 4 + w 6 + w 7, w 4 + w 6 + w 8, w 4 + w 7 + w 8, w 5 + w 6 + w 7, w 5 + w 6 + w 8, w 5 + w 7 + w 8, w 6 + w 7 + w 8],
  ![w 0 + w 1 + w 2 + w 3, w 0 + w 1 + w 2 + w 4, w 0 + w 1 + w 2 + w 5, w 0 + w 1 + w 2 + w 6, w 0 + w 1 + w 2 + w 7, w 0 + w 1 + w 2 + w 8, w 0 + w 1 + w 3 + w 4, w 0 + w 1 + w 3 + w 5, w 0 + w 1 + w 3 + w 6, w 0 + w 1 + w 3 + w 7, w 0 + w 1 + w 3 + w 8, w 0 + w 1 + w 4 + w 5, w 0 + w 1 + w 4 + w 6, w 0 + w 1 + w 4 + w 7],
  ![w 0 + w 1 + w 4 + w 8, w 0 + w 1 + w 5 + w 6, w 0 + w 1 + w 5 + w 7, w 0 + w 1 + w 5 + w 8, w 0 + w 1 + w 6 + w 7, w 0 + w 1 + w 6 + w 8, w 0 + w 1 + w 7 + w 8, w 0 + w 2 + w 3 + w 4, w 0 + w 2 + w 3 + w 5, w 0 + w 2 + w 3 + w 6, w 0 + w 2 + w 3 + w 7, w 0 + w 2 + w 3 + w 8, w 0 + w 2 + w 4 + w 5, w 0 + w 2 + w 4 + w 6],
  ![w 0 + w 2 + w 4 + w 7, w 0 + w 2 + w 4 + w 8, w 0 + w 2 + w 5 + w 6, w 0 + w 2 + w 5 + w 7, w 0 + w 2 + w 5 + w 8, w 0 + w 2 + w 6 + w 7, w 0 + w 2 + w 6 + w 8, w 0 + w 2 + w 7 + w 8, w 0 + w 3 + w 4 + w 5, w 0 + w 3 + w 4 + w 6, w 0 + w 3 + w 4 + w 7, w 0 + w 3 + w 4 + w 8, w 0 + w 3 + w 5 + w 6, w 0 + w 3 + w 5 + w 7],
  ![w 0 + w 3 + w 5 + w 8, w 0 + w 3 + w 6 + w 7, w 0 + w 3 + w 6 + w 8, w 0 + w 3 + w 7 + w 8, w 0 + w 4 + w 5 + w 6, w 0 + w 4 + w 5 + w 7, w 0 + w 4 + w 5 + w 8, w 0 + w 4 + w 6 + w 7, w 0 + w 4 + w 6 + w 8, w 0 + w 4 + w 7 + w 8, w 0 + w 5 + w 6 + w 7, w 0 + w 5 + w 6 + w 8, w 0 + w 5 + w 7 + w 8, w 0 + w 6 + w 7 + w 8],
  ![w 1 + w 2 + w 3 + w 4, w 1 + w 2 + w 3 + w 5, w 1 + w 2 + w 3 + w 6, w 1 + w 2 + w 3 + w 7, w 1 + w 2 + w 3 + w 8, w 1 + w 2 + w 4 + w 5, w 1 + w 2 + w 4 + w 6, w 1 + w 2 + w 4 + w 7, w 1 + w 2 + w 4 + w 8, w 1 + w 2 + w 5 + w 6, w 1 + w 2 + w 5 + w 7, w 1 + w 2 + w 5 + w 8, w 1 + w 2 + w 6 + w 7, w 1 + w 2 + w 6 + w 8],
  ![w 1 + w 2 + w 7 + w 8, w 1 + w 3 + w 4 + w 5, w 1 + w 3 + w 4 + w 6, w 1 + w 3 + w 4 + w 7, w 1 + w 3 + w 4 + w 8, w 1 + w 3 + w 5 + w 6, w 1 + w 3 + w 5 + w 7, w 1 + w 3 + w 5 + w 8, w 1 + w 3 + w 6 + w 7, w 1 + w 3 + w 6 + w 8, w 1 + w 3 + w 7 + w 8, w 1 + w 4 + w 5 + w 6, w 1 + w 4 + w 5 + w 7, w 1 + w 4 + w 5 + w 8],
  ![w 1 + w 4 + w 6 + w 7, w 1 + w 4 + w 6 + w 8, w 1 + w 4 + w 7 + w 8, w 1 + w 5 + w 6 + w 7, w 1 + w 5 + w 6 + w 8, w 1 + w 5 + w 7 + w 8, w 1 + w 6 + w 7 + w 8, w 2 + w 3 + w 4 + w 5, w 2 + w 3 + w 4 + w 6, w 2 + w 3 + w 4 + w 7, w 2 + w 3 + w 4 + w 8, w 2 + w 3 + w 5 + w 6, w 2 + w 3 + w 5 + w 7, w 2 + w 3 + w 5 + w 8],
  ![w 2 + w 3 + w 6 + w 7, w 2 + w 3 + w 6 + w 8, w 2 + w 3 + w 7 + w 8, w 2 + w 4 + w 5 + w 6, w 2 + w 4 + w 5 + w 7, w 2 + w 4 + w 5 + w 8, w 2 + w 4 + w 6 + w 7, w 2 + w 4 + w 6 + w 8, w 2 + w 4 + w 7 + w 8, w 2 + w 5 + w 6 + w 7, w 2 + w 5 + w 6 + w 8, w 2 + w 5 + w 7 + w 8, w 2 + w 6 + w 7 + w 8, w 3 + w 4 + w 5 + w 6],
  ![w 3 + w 4 + w 5 + w 7, w 3 + w 4 + w 5 + w 8, w 3 + w 4 + w 6 + w 7, w 3 + w 4 + w 6 + w 8, w 3 + w 4 + w 7 + w 8, w 3 + w 5 + w 6 + w 7, w 3 + w 5 + w 6 + w 8, w 3 + w 5 + w 7 + w 8, w 3 + w 6 + w 7 + w 8, w 4 + w 5 + w 6 + w 7, w 4 + w 5 + w 6 + w 8, w 4 + w 5 + w 7 + w 8, w 4 + w 6 + w 7 + w 8, w 5 + w 6 + w 7 + w 8]] : Fin 15 → Fin 14 → ℝ)
  ⟨i.val / 14, by have := i.isLt; omega⟩
  ⟨i.val % 14, Nat.mod_lt _ (by decide)⟩
noncomputable def z (w : Fin 9 → ℝ) (p : ℝ) (i : Fin 210) : ℝ :=
 if ss w i ≤ p then 1 else 0
noncomputable def L3 (z : Fin 210 → ℝ) : ℝ :=
 z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 + z 7 + z 8 + z 9 + z 10 + z 11 + z 12 + z 13 + z 14 + z 15 + z 16 + z 17 + z 18 + z 19 + z 20 + z 21 + z 22 + z 23 + z 24 + z 25 + z 26 + z 27 + z 28 + z 29 + z 30 + z 31 + z 32 + z 33 + z 34 + z 35 + z 36 + z 37 + z 38 + z 39 + z 40 + z 41 + z 42 + z 43 + z 44 + z 45 + z 46 + z 47 + z 48 + z 49 + z 50 + z 51 + z 52 + z 53 + z 54 + z 55 + z 56 + z 57 + z 58 + z 59 + z 60 + z 61 + z 62 + z 63 + z 64 + z 65 + z 66 + z 67 + z 68 + z 69 + z 70 + z 71 + z 72 + z 73 + z 74 + z 75 + z 76 + z 77 + z 78 + z 79 + z 80 + z 81 + z 82 + z 83
noncomputable def L4 (z : Fin 210 → ℝ) : ℝ :=
 z 84 + z 85 + z 86 + z 87 + z 88 + z 89 + z 90 + z 91 + z 92 + z 93 + z 94 + z 95 + z 96 + z 97 + z 98 + z 99 + z 100 + z 101 + z 102 + z 103 + z 104 + z 105 + z 106 + z 107 + z 108 + z 109 + z 110 + z 111 + z 112 + z 113 + z 114 + z 115 + z 116 + z 117 + z 118 + z 119 + z 120 + z 121 + z 122 + z 123 + z 124 + z 125 + z 126 + z 127 + z 128 + z 129 + z 130 + z 131 + z 132 + z 133 + z 134 + z 135 + z 136 + z 137 + z 138 + z 139 + z 140 + z 141 + z 142 + z 143 + z 144 + z 145 + z 146 + z 147 + z 148 + z 149 + z 150 + z 151 + z 152 + z 153 + z 154 + z 155 + z 156 + z 157 + z 158 + z 159 + z 160 + z 161 + z 162 + z 163 + z 164 + z 165 + z 166 + z 167 + z 168 + z 169 + z 170 + z 171 + z 172 + z 173 + z 174 + z 175 + z 176 + z 177 + z 178 + z 179 + z 180 + z 181 + z 182 + z 183 + z 184 + z 185 + z 186 + z 187 + z 188 + z 189 + z 190 + z 191 + z 192 + z 193 + z 194 + z 195 + z 196 + z 197 + z 198 + z 199 + z 200 + z 201 + z 202 + z 203 + z 204 + z 205 + z 206 + z 207 + z 208 + z 209
private lemma ln (w : Fin 9 → ℝ) (p : ℝ) (i : Fin 210) :
  0 ≤ z w p i := by unfold z; split_ifs <;> norm_num
private lemma lu (w : Fin 9 → ℝ) (p : ℝ) (i : Fin 210) :
  z w p i ≤ 1 := by unfold z; split_ifs <;> norm_num
private lemma l0 (w : Fin 9 → ℝ) (p : ℝ) (i : Fin 210)
  (h : p < ss w i) : z w p i ≤ 0 := by
 simp [z, not_le.mpr h]
private lemma l2 (w : Fin 9 → ℝ) (p : ℝ) (i j : Fin 210)
  (h : 2*p < ss w i + ss w j) : z w p i + z w p j ≤ 1 := by
 unfold z
 split_ifs <;> norm_num <;> linarith
private lemma l3 (w : Fin 9 → ℝ) (p : ℝ) (i j k : Fin 210)
  (h : 3*p < ss w i + ss w j + ss w k) :
  z w p i + z w p j + z w p k ≤ 2 := by
 unfold z
 split_ifs <;> norm_num <;> linarith
private lemma lm (w : Fin 9 → ℝ) (p : ℝ) (i j : Fin 210)
  (h : ss w j ≤ ss w i) : z w p i - z w p j ≤ 0 := by
 unfold z
 split_ifs <;> norm_num <;> linarith
private def lv (i : Fin 210) : Fin 9 :=
 (![![1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3],
  ![3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 6, 6, 7],
  ![2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4],
  ![4, 5, 5, 5, 6, 6, 7, 3, 3, 3, 3, 3, 4, 4],
  ![4, 4, 5, 5, 5, 6, 6, 7, 4, 4, 4, 4, 5, 5],
  ![5, 6, 6, 7, 5, 5, 5, 6, 6, 7, 6, 6, 7, 7],
  ![2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4],
  ![4, 5, 5, 5, 6, 6, 7, 3, 3, 3, 3, 3, 4, 4],
  ![4, 4, 5, 5, 5, 6, 6, 7, 4, 4, 4, 4, 5, 5],
  ![5, 6, 6, 7, 5, 5, 5, 6, 6, 7, 6, 6, 7, 7],
  ![3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 6, 6],
  ![7, 4, 4, 4, 4, 5, 5, 5, 6, 6, 7, 5, 5, 5],
  ![6, 6, 7, 6, 6, 7, 7, 4, 4, 4, 4, 5, 5, 5],
  ![6, 6, 7, 5, 5, 5, 6, 6, 7, 6, 6, 7, 7, 5],
  ![5, 5, 6, 6, 7, 6, 6, 7, 7, 6, 6, 7, 7, 7]] : Fin 15 → Fin 14 → Fin 9)
  ⟨i.val / 14, by have := i.isLt; omega⟩
  ⟨i.val % 14, Nat.mod_lt _ (by decide)⟩
private def rv (i : Fin 210) : Fin 9 :=
 (![![2, 3, 4, 5, 6, 7, 8, 3, 4, 5, 6, 7, 8, 4],
  ![5, 6, 7, 8, 5, 6, 7, 8, 6, 7, 8, 7, 8, 8],
  ![3, 4, 5, 6, 7, 8, 4, 5, 6, 7, 8, 5, 6, 7],
  ![8, 6, 7, 8, 7, 8, 8, 4, 5, 6, 7, 8, 5, 6],
  ![7, 8, 6, 7, 8, 7, 8, 8, 5, 6, 7, 8, 6, 7],
  ![8, 7, 8, 8, 6, 7, 8, 7, 8, 8, 7, 8, 8, 8],
  ![3, 4, 5, 6, 7, 8, 4, 5, 6, 7, 8, 5, 6, 7],
  ![8, 6, 7, 8, 7, 8, 8, 4, 5, 6, 7, 8, 5, 6],
  ![7, 8, 6, 7, 8, 7, 8, 8, 5, 6, 7, 8, 6, 7],
  ![8, 7, 8, 8, 6, 7, 8, 7, 8, 8, 7, 8, 8, 8],
  ![4, 5, 6, 7, 8, 5, 6, 7, 8, 6, 7, 8, 7, 8],
  ![8, 5, 6, 7, 8, 6, 7, 8, 7, 8, 8, 6, 7, 8],
  ![7, 8, 8, 7, 8, 8, 8, 5, 6, 7, 8, 6, 7, 8],
  ![7, 8, 8, 6, 7, 8, 7, 8, 8, 7, 8, 8, 8, 6],
  ![7, 8, 7, 8, 8, 7, 8, 8, 8, 7, 8, 8, 8, 8]] : Fin 15 → Fin 14 → Fin 9)
  ⟨i.val / 14, by have := i.isLt; omega⟩
  ⟨i.val % 14, Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private lemma pl (w : Fin 9 → ℝ) (hw : ∀ i, 0 ≤ w i) (j : Fin 210) :
  w (lv j) + w (rv j) ≤ ss w j := by
 fin_cases j
 ·
  change w 1+w 2 ≤ w 0 + w 1 + w 2
  linarith only [hw 0]
 ·
  change w 1+w 3 ≤ w 0 + w 1 + w 3
  linarith only [hw 0]
 ·
  change w 1+w 4 ≤ w 0 + w 1 + w 4
  linarith only [hw 0]
 ·
  change w 1+w 5 ≤ w 0 + w 1 + w 5
  linarith only [hw 0]
 ·
  change w 1+w 6 ≤ w 0 + w 1 + w 6
  linarith only [hw 0]
 ·
  change w 1+w 7 ≤ w 0 + w 1 + w 7
  linarith only [hw 0]
 ·
  change w 1+w 8 ≤ w 0 + w 1 + w 8
  linarith only [hw 0]
 ·
  change w 2+w 3 ≤ w 0 + w 2 + w 3
  linarith only [hw 0]
 ·
  change w 2+w 4 ≤ w 0 + w 2 + w 4
  linarith only [hw 0]
 ·
  change w 2+w 5 ≤ w 0 + w 2 + w 5
  linarith only [hw 0]
 ·
  change w 2+w 6 ≤ w 0 + w 2 + w 6
  linarith only [hw 0]
 ·
  change w 2+w 7 ≤ w 0 + w 2 + w 7
  linarith only [hw 0]
 ·
  change w 2+w 8 ≤ w 0 + w 2 + w 8
  linarith only [hw 0]
 ·
  change w 3+w 4 ≤ w 0 + w 3 + w 4
  linarith only [hw 0]
 ·
  change w 3+w 5 ≤ w 0 + w 3 + w 5
  linarith only [hw 0]
 ·
  change w 3+w 6 ≤ w 0 + w 3 + w 6
  linarith only [hw 0]
 ·
  change w 3+w 7 ≤ w 0 + w 3 + w 7
  linarith only [hw 0]
 ·
  change w 3+w 8 ≤ w 0 + w 3 + w 8
  linarith only [hw 0]
 ·
  change w 4+w 5 ≤ w 0 + w 4 + w 5
  linarith only [hw 0]
 ·
  change w 4+w 6 ≤ w 0 + w 4 + w 6
  linarith only [hw 0]
 ·
  change w 4+w 7 ≤ w 0 + w 4 + w 7
  linarith only [hw 0]
 ·
  change w 4+w 8 ≤ w 0 + w 4 + w 8
  linarith only [hw 0]
 ·
  change w 5+w 6 ≤ w 0 + w 5 + w 6
  linarith only [hw 0]
 ·
  change w 5+w 7 ≤ w 0 + w 5 + w 7
  linarith only [hw 0]
 ·
  change w 5+w 8 ≤ w 0 + w 5 + w 8
  linarith only [hw 0]
 ·
  change w 6+w 7 ≤ w 0 + w 6 + w 7
  linarith only [hw 0]
 ·
  change w 6+w 8 ≤ w 0 + w 6 + w 8
  linarith only [hw 0]
 ·
  change w 7+w 8 ≤ w 0 + w 7 + w 8
  linarith only [hw 0]
 ·
  change w 2+w 3 ≤ w 1 + w 2 + w 3
  linarith only [hw 1]
 ·
  change w 2+w 4 ≤ w 1 + w 2 + w 4
  linarith only [hw 1]
 ·
  change w 2+w 5 ≤ w 1 + w 2 + w 5
  linarith only [hw 1]
 ·
  change w 2+w 6 ≤ w 1 + w 2 + w 6
  linarith only [hw 1]
 ·
  change w 2+w 7 ≤ w 1 + w 2 + w 7
  linarith only [hw 1]
 ·
  change w 2+w 8 ≤ w 1 + w 2 + w 8
  linarith only [hw 1]
 ·
  change w 3+w 4 ≤ w 1 + w 3 + w 4
  linarith only [hw 1]
 ·
  change w 3+w 5 ≤ w 1 + w 3 + w 5
  linarith only [hw 1]
 ·
  change w 3+w 6 ≤ w 1 + w 3 + w 6
  linarith only [hw 1]
 ·
  change w 3+w 7 ≤ w 1 + w 3 + w 7
  linarith only [hw 1]
 ·
  change w 3+w 8 ≤ w 1 + w 3 + w 8
  linarith only [hw 1]
 ·
  change w 4+w 5 ≤ w 1 + w 4 + w 5
  linarith only [hw 1]
 ·
  change w 4+w 6 ≤ w 1 + w 4 + w 6
  linarith only [hw 1]
 ·
  change w 4+w 7 ≤ w 1 + w 4 + w 7
  linarith only [hw 1]
 ·
  change w 4+w 8 ≤ w 1 + w 4 + w 8
  linarith only [hw 1]
 ·
  change w 5+w 6 ≤ w 1 + w 5 + w 6
  linarith only [hw 1]
 ·
  change w 5+w 7 ≤ w 1 + w 5 + w 7
  linarith only [hw 1]
 ·
  change w 5+w 8 ≤ w 1 + w 5 + w 8
  linarith only [hw 1]
 ·
  change w 6+w 7 ≤ w 1 + w 6 + w 7
  linarith only [hw 1]
 ·
  change w 6+w 8 ≤ w 1 + w 6 + w 8
  linarith only [hw 1]
 ·
  change w 7+w 8 ≤ w 1 + w 7 + w 8
  linarith only [hw 1]
 ·
  change w 3+w 4 ≤ w 2 + w 3 + w 4
  linarith only [hw 2]
 ·
  change w 3+w 5 ≤ w 2 + w 3 + w 5
  linarith only [hw 2]
 ·
  change w 3+w 6 ≤ w 2 + w 3 + w 6
  linarith only [hw 2]
 ·
  change w 3+w 7 ≤ w 2 + w 3 + w 7
  linarith only [hw 2]
 ·
  change w 3+w 8 ≤ w 2 + w 3 + w 8
  linarith only [hw 2]
 ·
  change w 4+w 5 ≤ w 2 + w 4 + w 5
  linarith only [hw 2]
 ·
  change w 4+w 6 ≤ w 2 + w 4 + w 6
  linarith only [hw 2]
 ·
  change w 4+w 7 ≤ w 2 + w 4 + w 7
  linarith only [hw 2]
 ·
  change w 4+w 8 ≤ w 2 + w 4 + w 8
  linarith only [hw 2]
 ·
  change w 5+w 6 ≤ w 2 + w 5 + w 6
  linarith only [hw 2]
 ·
  change w 5+w 7 ≤ w 2 + w 5 + w 7
  linarith only [hw 2]
 ·
  change w 5+w 8 ≤ w 2 + w 5 + w 8
  linarith only [hw 2]
 ·
  change w 6+w 7 ≤ w 2 + w 6 + w 7
  linarith only [hw 2]
 ·
  change w 6+w 8 ≤ w 2 + w 6 + w 8
  linarith only [hw 2]
 ·
  change w 7+w 8 ≤ w 2 + w 7 + w 8
  linarith only [hw 2]
 ·
  change w 4+w 5 ≤ w 3 + w 4 + w 5
  linarith only [hw 3]
 ·
  change w 4+w 6 ≤ w 3 + w 4 + w 6
  linarith only [hw 3]
 ·
  change w 4+w 7 ≤ w 3 + w 4 + w 7
  linarith only [hw 3]
 ·
  change w 4+w 8 ≤ w 3 + w 4 + w 8
  linarith only [hw 3]
 ·
  change w 5+w 6 ≤ w 3 + w 5 + w 6
  linarith only [hw 3]
 ·
  change w 5+w 7 ≤ w 3 + w 5 + w 7
  linarith only [hw 3]
 ·
  change w 5+w 8 ≤ w 3 + w 5 + w 8
  linarith only [hw 3]
 ·
  change w 6+w 7 ≤ w 3 + w 6 + w 7
  linarith only [hw 3]
 ·
  change w 6+w 8 ≤ w 3 + w 6 + w 8
  linarith only [hw 3]
 ·
  change w 7+w 8 ≤ w 3 + w 7 + w 8
  linarith only [hw 3]
 ·
  change w 5+w 6 ≤ w 4 + w 5 + w 6
  linarith only [hw 4]
 ·
  change w 5+w 7 ≤ w 4 + w 5 + w 7
  linarith only [hw 4]
 ·
  change w 5+w 8 ≤ w 4 + w 5 + w 8
  linarith only [hw 4]
 ·
  change w 6+w 7 ≤ w 4 + w 6 + w 7
  linarith only [hw 4]
 ·
  change w 6+w 8 ≤ w 4 + w 6 + w 8
  linarith only [hw 4]
 ·
  change w 7+w 8 ≤ w 4 + w 7 + w 8
  linarith only [hw 4]
 ·
  change w 6+w 7 ≤ w 5 + w 6 + w 7
  linarith only [hw 5]
 ·
  change w 6+w 8 ≤ w 5 + w 6 + w 8
  linarith only [hw 5]
 ·
  change w 7+w 8 ≤ w 5 + w 7 + w 8
  linarith only [hw 5]
 ·
  change w 7+w 8 ≤ w 6 + w 7 + w 8
  linarith only [hw 6]
 ·
  change w 2+w 3 ≤ w 0 + w 1 + w 2 + w 3
  linarith only [hw 0, hw 1]
 ·
  change w 2+w 4 ≤ w 0 + w 1 + w 2 + w 4
  linarith only [hw 0, hw 1]
 ·
  change w 2+w 5 ≤ w 0 + w 1 + w 2 + w 5
  linarith only [hw 0, hw 1]
 ·
  change w 2+w 6 ≤ w 0 + w 1 + w 2 + w 6
  linarith only [hw 0, hw 1]
 ·
  change w 2+w 7 ≤ w 0 + w 1 + w 2 + w 7
  linarith only [hw 0, hw 1]
 ·
  change w 2+w 8 ≤ w 0 + w 1 + w 2 + w 8
  linarith only [hw 0, hw 1]
 ·
  change w 3+w 4 ≤ w 0 + w 1 + w 3 + w 4
  linarith only [hw 0, hw 1]
 ·
  change w 3+w 5 ≤ w 0 + w 1 + w 3 + w 5
  linarith only [hw 0, hw 1]
 ·
  change w 3+w 6 ≤ w 0 + w 1 + w 3 + w 6
  linarith only [hw 0, hw 1]
 ·
  change w 3+w 7 ≤ w 0 + w 1 + w 3 + w 7
  linarith only [hw 0, hw 1]
 ·
  change w 3+w 8 ≤ w 0 + w 1 + w 3 + w 8
  linarith only [hw 0, hw 1]
 ·
  change w 4+w 5 ≤ w 0 + w 1 + w 4 + w 5
  linarith only [hw 0, hw 1]
 ·
  change w 4+w 6 ≤ w 0 + w 1 + w 4 + w 6
  linarith only [hw 0, hw 1]
 ·
  change w 4+w 7 ≤ w 0 + w 1 + w 4 + w 7
  linarith only [hw 0, hw 1]
 ·
  change w 4+w 8 ≤ w 0 + w 1 + w 4 + w 8
  linarith only [hw 0, hw 1]
 ·
  change w 5+w 6 ≤ w 0 + w 1 + w 5 + w 6
  linarith only [hw 0, hw 1]
 ·
  change w 5+w 7 ≤ w 0 + w 1 + w 5 + w 7
  linarith only [hw 0, hw 1]
 ·
  change w 5+w 8 ≤ w 0 + w 1 + w 5 + w 8
  linarith only [hw 0, hw 1]
 ·
  change w 6+w 7 ≤ w 0 + w 1 + w 6 + w 7
  linarith only [hw 0, hw 1]
 ·
  change w 6+w 8 ≤ w 0 + w 1 + w 6 + w 8
  linarith only [hw 0, hw 1]
 ·
  change w 7+w 8 ≤ w 0 + w 1 + w 7 + w 8
  linarith only [hw 0, hw 1]
 ·
  change w 3+w 4 ≤ w 0 + w 2 + w 3 + w 4
  linarith only [hw 0, hw 2]
 ·
  change w 3+w 5 ≤ w 0 + w 2 + w 3 + w 5
  linarith only [hw 0, hw 2]
 ·
  change w 3+w 6 ≤ w 0 + w 2 + w 3 + w 6
  linarith only [hw 0, hw 2]
 ·
  change w 3+w 7 ≤ w 0 + w 2 + w 3 + w 7
  linarith only [hw 0, hw 2]
 ·
  change w 3+w 8 ≤ w 0 + w 2 + w 3 + w 8
  linarith only [hw 0, hw 2]
 ·
  change w 4+w 5 ≤ w 0 + w 2 + w 4 + w 5
  linarith only [hw 0, hw 2]
 ·
  change w 4+w 6 ≤ w 0 + w 2 + w 4 + w 6
  linarith only [hw 0, hw 2]
 ·
  change w 4+w 7 ≤ w 0 + w 2 + w 4 + w 7
  linarith only [hw 0, hw 2]
 ·
  change w 4+w 8 ≤ w 0 + w 2 + w 4 + w 8
  linarith only [hw 0, hw 2]
 ·
  change w 5+w 6 ≤ w 0 + w 2 + w 5 + w 6
  linarith only [hw 0, hw 2]
 ·
  change w 5+w 7 ≤ w 0 + w 2 + w 5 + w 7
  linarith only [hw 0, hw 2]
 ·
  change w 5+w 8 ≤ w 0 + w 2 + w 5 + w 8
  linarith only [hw 0, hw 2]
 ·
  change w 6+w 7 ≤ w 0 + w 2 + w 6 + w 7
  linarith only [hw 0, hw 2]
 ·
  change w 6+w 8 ≤ w 0 + w 2 + w 6 + w 8
  linarith only [hw 0, hw 2]
 ·
  change w 7+w 8 ≤ w 0 + w 2 + w 7 + w 8
  linarith only [hw 0, hw 2]
 ·
  change w 4+w 5 ≤ w 0 + w 3 + w 4 + w 5
  linarith only [hw 0, hw 3]
 ·
  change w 4+w 6 ≤ w 0 + w 3 + w 4 + w 6
  linarith only [hw 0, hw 3]
 ·
  change w 4+w 7 ≤ w 0 + w 3 + w 4 + w 7
  linarith only [hw 0, hw 3]
 ·
  change w 4+w 8 ≤ w 0 + w 3 + w 4 + w 8
  linarith only [hw 0, hw 3]
 ·
  change w 5+w 6 ≤ w 0 + w 3 + w 5 + w 6
  linarith only [hw 0, hw 3]
 ·
  change w 5+w 7 ≤ w 0 + w 3 + w 5 + w 7
  linarith only [hw 0, hw 3]
 ·
  change w 5+w 8 ≤ w 0 + w 3 + w 5 + w 8
  linarith only [hw 0, hw 3]
 ·
  change w 6+w 7 ≤ w 0 + w 3 + w 6 + w 7
  linarith only [hw 0, hw 3]
 ·
  change w 6+w 8 ≤ w 0 + w 3 + w 6 + w 8
  linarith only [hw 0, hw 3]
 ·
  change w 7+w 8 ≤ w 0 + w 3 + w 7 + w 8
  linarith only [hw 0, hw 3]
 ·
  change w 5+w 6 ≤ w 0 + w 4 + w 5 + w 6
  linarith only [hw 0, hw 4]
 ·
  change w 5+w 7 ≤ w 0 + w 4 + w 5 + w 7
  linarith only [hw 0, hw 4]
 ·
  change w 5+w 8 ≤ w 0 + w 4 + w 5 + w 8
  linarith only [hw 0, hw 4]
 ·
  change w 6+w 7 ≤ w 0 + w 4 + w 6 + w 7
  linarith only [hw 0, hw 4]
 ·
  change w 6+w 8 ≤ w 0 + w 4 + w 6 + w 8
  linarith only [hw 0, hw 4]
 ·
  change w 7+w 8 ≤ w 0 + w 4 + w 7 + w 8
  linarith only [hw 0, hw 4]
 ·
  change w 6+w 7 ≤ w 0 + w 5 + w 6 + w 7
  linarith only [hw 0, hw 5]
 ·
  change w 6+w 8 ≤ w 0 + w 5 + w 6 + w 8
  linarith only [hw 0, hw 5]
 ·
  change w 7+w 8 ≤ w 0 + w 5 + w 7 + w 8
  linarith only [hw 0, hw 5]
 ·
  change w 7+w 8 ≤ w 0 + w 6 + w 7 + w 8
  linarith only [hw 0, hw 6]
 ·
  change w 3+w 4 ≤ w 1 + w 2 + w 3 + w 4
  linarith only [hw 1, hw 2]
 ·
  change w 3+w 5 ≤ w 1 + w 2 + w 3 + w 5
  linarith only [hw 1, hw 2]
 ·
  change w 3+w 6 ≤ w 1 + w 2 + w 3 + w 6
  linarith only [hw 1, hw 2]
 ·
  change w 3+w 7 ≤ w 1 + w 2 + w 3 + w 7
  linarith only [hw 1, hw 2]
 ·
  change w 3+w 8 ≤ w 1 + w 2 + w 3 + w 8
  linarith only [hw 1, hw 2]
 ·
  change w 4+w 5 ≤ w 1 + w 2 + w 4 + w 5
  linarith only [hw 1, hw 2]
 ·
  change w 4+w 6 ≤ w 1 + w 2 + w 4 + w 6
  linarith only [hw 1, hw 2]
 ·
  change w 4+w 7 ≤ w 1 + w 2 + w 4 + w 7
  linarith only [hw 1, hw 2]
 ·
  change w 4+w 8 ≤ w 1 + w 2 + w 4 + w 8
  linarith only [hw 1, hw 2]
 ·
  change w 5+w 6 ≤ w 1 + w 2 + w 5 + w 6
  linarith only [hw 1, hw 2]
 ·
  change w 5+w 7 ≤ w 1 + w 2 + w 5 + w 7
  linarith only [hw 1, hw 2]
 ·
  change w 5+w 8 ≤ w 1 + w 2 + w 5 + w 8
  linarith only [hw 1, hw 2]
 ·
  change w 6+w 7 ≤ w 1 + w 2 + w 6 + w 7
  linarith only [hw 1, hw 2]
 ·
  change w 6+w 8 ≤ w 1 + w 2 + w 6 + w 8
  linarith only [hw 1, hw 2]
 ·
  change w 7+w 8 ≤ w 1 + w 2 + w 7 + w 8
  linarith only [hw 1, hw 2]
 ·
  change w 4+w 5 ≤ w 1 + w 3 + w 4 + w 5
  linarith only [hw 1, hw 3]
 ·
  change w 4+w 6 ≤ w 1 + w 3 + w 4 + w 6
  linarith only [hw 1, hw 3]
 ·
  change w 4+w 7 ≤ w 1 + w 3 + w 4 + w 7
  linarith only [hw 1, hw 3]
 ·
  change w 4+w 8 ≤ w 1 + w 3 + w 4 + w 8
  linarith only [hw 1, hw 3]
 ·
  change w 5+w 6 ≤ w 1 + w 3 + w 5 + w 6
  linarith only [hw 1, hw 3]
 ·
  change w 5+w 7 ≤ w 1 + w 3 + w 5 + w 7
  linarith only [hw 1, hw 3]
 ·
  change w 5+w 8 ≤ w 1 + w 3 + w 5 + w 8
  linarith only [hw 1, hw 3]
 ·
  change w 6+w 7 ≤ w 1 + w 3 + w 6 + w 7
  linarith only [hw 1, hw 3]
 ·
  change w 6+w 8 ≤ w 1 + w 3 + w 6 + w 8
  linarith only [hw 1, hw 3]
 ·
  change w 7+w 8 ≤ w 1 + w 3 + w 7 + w 8
  linarith only [hw 1, hw 3]
 ·
  change w 5+w 6 ≤ w 1 + w 4 + w 5 + w 6
  linarith only [hw 1, hw 4]
 ·
  change w 5+w 7 ≤ w 1 + w 4 + w 5 + w 7
  linarith only [hw 1, hw 4]
 ·
  change w 5+w 8 ≤ w 1 + w 4 + w 5 + w 8
  linarith only [hw 1, hw 4]
 ·
  change w 6+w 7 ≤ w 1 + w 4 + w 6 + w 7
  linarith only [hw 1, hw 4]
 ·
  change w 6+w 8 ≤ w 1 + w 4 + w 6 + w 8
  linarith only [hw 1, hw 4]
 ·
  change w 7+w 8 ≤ w 1 + w 4 + w 7 + w 8
  linarith only [hw 1, hw 4]
 ·
  change w 6+w 7 ≤ w 1 + w 5 + w 6 + w 7
  linarith only [hw 1, hw 5]
 ·
  change w 6+w 8 ≤ w 1 + w 5 + w 6 + w 8
  linarith only [hw 1, hw 5]
 ·
  change w 7+w 8 ≤ w 1 + w 5 + w 7 + w 8
  linarith only [hw 1, hw 5]
 ·
  change w 7+w 8 ≤ w 1 + w 6 + w 7 + w 8
  linarith only [hw 1, hw 6]
 ·
  change w 4+w 5 ≤ w 2 + w 3 + w 4 + w 5
  linarith only [hw 2, hw 3]
 ·
  change w 4+w 6 ≤ w 2 + w 3 + w 4 + w 6
  linarith only [hw 2, hw 3]
 ·
  change w 4+w 7 ≤ w 2 + w 3 + w 4 + w 7
  linarith only [hw 2, hw 3]
 ·
  change w 4+w 8 ≤ w 2 + w 3 + w 4 + w 8
  linarith only [hw 2, hw 3]
 ·
  change w 5+w 6 ≤ w 2 + w 3 + w 5 + w 6
  linarith only [hw 2, hw 3]
 ·
  change w 5+w 7 ≤ w 2 + w 3 + w 5 + w 7
  linarith only [hw 2, hw 3]
 ·
  change w 5+w 8 ≤ w 2 + w 3 + w 5 + w 8
  linarith only [hw 2, hw 3]
 ·
  change w 6+w 7 ≤ w 2 + w 3 + w 6 + w 7
  linarith only [hw 2, hw 3]
 ·
  change w 6+w 8 ≤ w 2 + w 3 + w 6 + w 8
  linarith only [hw 2, hw 3]
 ·
  change w 7+w 8 ≤ w 2 + w 3 + w 7 + w 8
  linarith only [hw 2, hw 3]
 ·
  change w 5+w 6 ≤ w 2 + w 4 + w 5 + w 6
  linarith only [hw 2, hw 4]
 ·
  change w 5+w 7 ≤ w 2 + w 4 + w 5 + w 7
  linarith only [hw 2, hw 4]
 ·
  change w 5+w 8 ≤ w 2 + w 4 + w 5 + w 8
  linarith only [hw 2, hw 4]
 ·
  change w 6+w 7 ≤ w 2 + w 4 + w 6 + w 7
  linarith only [hw 2, hw 4]
 ·
  change w 6+w 8 ≤ w 2 + w 4 + w 6 + w 8
  linarith only [hw 2, hw 4]
 ·
  change w 7+w 8 ≤ w 2 + w 4 + w 7 + w 8
  linarith only [hw 2, hw 4]
 ·
  change w 6+w 7 ≤ w 2 + w 5 + w 6 + w 7
  linarith only [hw 2, hw 5]
 ·
  change w 6+w 8 ≤ w 2 + w 5 + w 6 + w 8
  linarith only [hw 2, hw 5]
 ·
  change w 7+w 8 ≤ w 2 + w 5 + w 7 + w 8
  linarith only [hw 2, hw 5]
 ·
  change w 7+w 8 ≤ w 2 + w 6 + w 7 + w 8
  linarith only [hw 2, hw 6]
 ·
  change w 5+w 6 ≤ w 3 + w 4 + w 5 + w 6
  linarith only [hw 3, hw 4]
 ·
  change w 5+w 7 ≤ w 3 + w 4 + w 5 + w 7
  linarith only [hw 3, hw 4]
 ·
  change w 5+w 8 ≤ w 3 + w 4 + w 5 + w 8
  linarith only [hw 3, hw 4]
 ·
  change w 6+w 7 ≤ w 3 + w 4 + w 6 + w 7
  linarith only [hw 3, hw 4]
 ·
  change w 6+w 8 ≤ w 3 + w 4 + w 6 + w 8
  linarith only [hw 3, hw 4]
 ·
  change w 7+w 8 ≤ w 3 + w 4 + w 7 + w 8
  linarith only [hw 3, hw 4]
 ·
  change w 6+w 7 ≤ w 3 + w 5 + w 6 + w 7
  linarith only [hw 3, hw 5]
 ·
  change w 6+w 8 ≤ w 3 + w 5 + w 6 + w 8
  linarith only [hw 3, hw 5]
 ·
  change w 7+w 8 ≤ w 3 + w 5 + w 7 + w 8
  linarith only [hw 3, hw 5]
 ·
  change w 7+w 8 ≤ w 3 + w 6 + w 7 + w 8
  linarith only [hw 3, hw 6]
 ·
  change w 6+w 7 ≤ w 4 + w 5 + w 6 + w 7
  linarith only [hw 4, hw 5]
 ·
  change w 6+w 8 ≤ w 4 + w 5 + w 6 + w 8
  linarith only [hw 4, hw 5]
 ·
  change w 7+w 8 ≤ w 4 + w 5 + w 7 + w 8
  linarith only [hw 4, hw 5]
 ·
  change w 7+w 8 ≤ w 4 + w 6 + w 7 + w 8
  linarith only [hw 4, hw 6]
 ·
  change w 7+w 8 ≤ w 5 + w 6 + w 7 + w 8
  linarith only [hw 5, hw 6]
private lemma lz (w : Fin 9 → ℝ) (p : ℝ) (hw : ∀ i, 0 ≤ w i) (j : Fin 210)
  (h : p < w (lv j) + w (rv j)) : z w p j ≤ 0 :=
 l0 w p j (lt_of_lt_of_le h (pl w hw j))
noncomputable def PG (w : Fin 9 → ℝ) (p : ℝ) : Fin 21 → Bool :=
 ![decide (p < w 2+w 3), decide (p < w 2+w 4), decide (p < w 2+w 5), decide (p < w 2+w 6), decide (p < w 2+w 7), decide (p < w 2+w 8), decide (p < w 3+w 4), decide (p < w 3+w 5), decide (p < w 3+w 6), decide (p < w 3+w 7), decide (p < w 3+w 8), decide (p < w 4+w 5), decide (p < w 4+w 6), decide (p < w 4+w 7), decide (p < w 4+w 8), decide (p < w 5+w 6), decide (p < w 5+w 7), decide (p < w 5+w 8), decide (p < w 6+w 7), decide (p < w 6+w 8), decide (p < w 7+w 8)]
noncomputable def ff (g : Fin 21 → Bool) (i : Fin 126) : Bool :=
 (![![((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 0) || (g 1) || (g 6))) && (((g 15) || (g 20))) && (((g 16) || (g 19))) && (((g 17) || (g 18)))), ((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 0) || (g 2) || (g 7))) && (((g 12) || (g 20))) && (((g 13) || (g 19))) && (((g 14) || (g 18)))), ((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 0) || (g 3) || (g 8))) && (((g 11) || (g 20))) && (((g 13) || (g 17))) && (((g 14) || (g 16)))), ((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 0) || (g 4) || (g 9))) && (((g 11) || (g 19))) && (((g 12) || (g 17))) && (((g 14) || (g 15)))), ((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 0) || (g 5) || (g 10))) && (((g 11) || (g 18))) && (((g 12) || (g 16))) && (((g 13) || (g 15)))), ((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 1) || (g 2) || (g 11))) && (((g 8) || (g 20))) && (((g 9) || (g 19))) && (((g 10) || (g 18)))), ((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 1) || (g 3) || (g 12))) && (((g 7) || (g 20))) && (((g 9) || (g 17))) && (((g 10) || (g 16))))],
  ![((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 1) || (g 4) || (g 13))) && (((g 7) || (g 19))) && (((g 8) || (g 17))) && (((g 10) || (g 15)))), ((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 1) || (g 5) || (g 14))) && (((g 7) || (g 18))) && (((g 8) || (g 16))) && (((g 9) || (g 15)))), ((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 2) || (g 3) || (g 15))) && (((g 6) || (g 20))) && (((g 9) || (g 14))) && (((g 10) || (g 13)))), ((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 2) || (g 4) || (g 16))) && (((g 6) || (g 19))) && (((g 8) || (g 14))) && (((g 10) || (g 12)))), ((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 2) || (g 5) || (g 17))) && (((g 6) || (g 18))) && (((g 8) || (g 13))) && (((g 9) || (g 12)))), ((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 3) || (g 4) || (g 18))) && (((g 6) || (g 17))) && (((g 7) || (g 14))) && (((g 10) || (g 11)))), ((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 3) || (g 5) || (g 19))) && (((g 6) || (g 16))) && (((g 7) || (g 13))) && (((g 9) || (g 11))))],
  ![((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 4) || (g 5) || (g 20))) && (((g 6) || (g 15))) && (((g 7) || (g 12))) && (((g 8) || (g 11)))), ((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 6) || (g 7) || (g 11))) && (((g 3) || (g 20))) && (((g 4) || (g 19))) && (((g 5) || (g 18)))), ((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 6) || (g 8) || (g 12))) && (((g 2) || (g 20))) && (((g 4) || (g 17))) && (((g 5) || (g 16)))), ((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 6) || (g 9) || (g 13))) && (((g 2) || (g 19))) && (((g 3) || (g 17))) && (((g 5) || (g 15)))), ((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 6) || (g 10) || (g 14))) && (((g 2) || (g 18))) && (((g 3) || (g 16))) && (((g 4) || (g 15)))), ((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 7) || (g 8) || (g 15))) && (((g 1) || (g 20))) && (((g 4) || (g 14))) && (((g 5) || (g 13)))), ((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 7) || (g 9) || (g 16))) && (((g 1) || (g 19))) && (((g 3) || (g 14))) && (((g 5) || (g 12))))],
  ![((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 7) || (g 10) || (g 17))) && (((g 1) || (g 18))) && (((g 3) || (g 13))) && (((g 4) || (g 12)))), ((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 8) || (g 9) || (g 18))) && (((g 1) || (g 17))) && (((g 2) || (g 14))) && (((g 5) || (g 11)))), ((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 8) || (g 10) || (g 19))) && (((g 1) || (g 16))) && (((g 2) || (g 13))) && (((g 4) || (g 11)))), ((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 9) || (g 10) || (g 20))) && (((g 1) || (g 15))) && (((g 2) || (g 12))) && (((g 3) || (g 11)))), ((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 11) || (g 12) || (g 15))) && (((g 0) || (g 20))) && (((g 4) || (g 10))) && (((g 5) || (g 9)))), ((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 11) || (g 13) || (g 16))) && (((g 0) || (g 19))) && (((g 3) || (g 10))) && (((g 5) || (g 8)))), ((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 11) || (g 14) || (g 17))) && (((g 0) || (g 18))) && (((g 3) || (g 9))) && (((g 4) || (g 8))))],
  ![((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 12) || (g 13) || (g 18))) && (((g 0) || (g 17))) && (((g 2) || (g 10))) && (((g 5) || (g 7)))), ((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 12) || (g 14) || (g 19))) && (((g 0) || (g 16))) && (((g 2) || (g 9))) && (((g 4) || (g 7)))), ((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 13) || (g 14) || (g 20))) && (((g 0) || (g 15))) && (((g 2) || (g 8))) && (((g 3) || (g 7)))), ((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 15) || (g 16) || (g 18))) && (((g 0) || (g 14))) && (((g 1) || (g 10))) && (((g 5) || (g 6)))), ((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 15) || (g 17) || (g 19))) && (((g 0) || (g 13))) && (((g 1) || (g 9))) && (((g 4) || (g 6)))), ((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 16) || (g 17) || (g 20))) && (((g 0) || (g 12))) && (((g 1) || (g 8))) && (((g 3) || (g 6)))), ((!((false) || (false) || (false) || (false) || (false) || (false) || (false) || (g 18) || (g 19) || (g 20))) && (((g 0) || (g 11))) && (((g 1) || (g 7))) && (((g 2) || (g 6))))],
  ![((!((false) || (false) || (false) || (false) || (g 0) || (g 1) || (g 2) || (g 6) || (g 7) || (g 11))) && (((false) || (g 20))) && (((false) || (g 19))) && (((false) || (g 18)))), ((!((false) || (false) || (false) || (false) || (g 0) || (g 1) || (g 3) || (g 6) || (g 8) || (g 12))) && (((false) || (g 20))) && (((false) || (g 17))) && (((false) || (g 16)))), ((!((false) || (false) || (false) || (false) || (g 0) || (g 1) || (g 4) || (g 6) || (g 9) || (g 13))) && (((false) || (g 19))) && (((false) || (g 17))) && (((false) || (g 15)))), ((!((false) || (false) || (false) || (false) || (g 0) || (g 1) || (g 5) || (g 6) || (g 10) || (g 14))) && (((false) || (g 18))) && (((false) || (g 16))) && (((false) || (g 15)))), ((!((false) || (false) || (false) || (false) || (g 0) || (g 2) || (g 3) || (g 7) || (g 8) || (g 15))) && (((false) || (g 20))) && (((false) || (g 14))) && (((false) || (g 13)))), ((!((false) || (false) || (false) || (false) || (g 0) || (g 2) || (g 4) || (g 7) || (g 9) || (g 16))) && (((false) || (g 19))) && (((false) || (g 14))) && (((false) || (g 12)))), ((!((false) || (false) || (false) || (false) || (g 0) || (g 2) || (g 5) || (g 7) || (g 10) || (g 17))) && (((false) || (g 18))) && (((false) || (g 13))) && (((false) || (g 12))))],
  ![((!((false) || (false) || (false) || (false) || (g 0) || (g 3) || (g 4) || (g 8) || (g 9) || (g 18))) && (((false) || (g 17))) && (((false) || (g 14))) && (((false) || (g 11)))), ((!((false) || (false) || (false) || (false) || (g 0) || (g 3) || (g 5) || (g 8) || (g 10) || (g 19))) && (((false) || (g 16))) && (((false) || (g 13))) && (((false) || (g 11)))), ((!((false) || (false) || (false) || (false) || (g 0) || (g 4) || (g 5) || (g 9) || (g 10) || (g 20))) && (((false) || (g 15))) && (((false) || (g 12))) && (((false) || (g 11)))), ((!((false) || (false) || (false) || (false) || (g 1) || (g 2) || (g 3) || (g 11) || (g 12) || (g 15))) && (((false) || (g 20))) && (((false) || (g 10))) && (((false) || (g 9)))), ((!((false) || (false) || (false) || (false) || (g 1) || (g 2) || (g 4) || (g 11) || (g 13) || (g 16))) && (((false) || (g 19))) && (((false) || (g 10))) && (((false) || (g 8)))), ((!((false) || (false) || (false) || (false) || (g 1) || (g 2) || (g 5) || (g 11) || (g 14) || (g 17))) && (((false) || (g 18))) && (((false) || (g 9))) && (((false) || (g 8)))), ((!((false) || (false) || (false) || (false) || (g 1) || (g 3) || (g 4) || (g 12) || (g 13) || (g 18))) && (((false) || (g 17))) && (((false) || (g 10))) && (((false) || (g 7))))],
  ![((!((false) || (false) || (false) || (false) || (g 1) || (g 3) || (g 5) || (g 12) || (g 14) || (g 19))) && (((false) || (g 16))) && (((false) || (g 9))) && (((false) || (g 7)))), ((!((false) || (false) || (false) || (false) || (g 1) || (g 4) || (g 5) || (g 13) || (g 14) || (g 20))) && (((false) || (g 15))) && (((false) || (g 8))) && (((false) || (g 7)))), ((!((false) || (false) || (false) || (false) || (g 2) || (g 3) || (g 4) || (g 15) || (g 16) || (g 18))) && (((false) || (g 14))) && (((false) || (g 10))) && (((false) || (g 6)))), ((!((false) || (false) || (false) || (false) || (g 2) || (g 3) || (g 5) || (g 15) || (g 17) || (g 19))) && (((false) || (g 13))) && (((false) || (g 9))) && (((false) || (g 6)))), ((!((false) || (false) || (false) || (false) || (g 2) || (g 4) || (g 5) || (g 16) || (g 17) || (g 20))) && (((false) || (g 12))) && (((false) || (g 8))) && (((false) || (g 6)))), ((!((false) || (false) || (false) || (false) || (g 3) || (g 4) || (g 5) || (g 18) || (g 19) || (g 20))) && (((false) || (g 11))) && (((false) || (g 7))) && (((false) || (g 6)))), ((!((false) || (false) || (false) || (false) || (g 6) || (g 7) || (g 8) || (g 11) || (g 12) || (g 15))) && (((false) || (g 20))) && (((false) || (g 5))) && (((false) || (g 4))))],
  ![((!((false) || (false) || (false) || (false) || (g 6) || (g 7) || (g 9) || (g 11) || (g 13) || (g 16))) && (((false) || (g 19))) && (((false) || (g 5))) && (((false) || (g 3)))), ((!((false) || (false) || (false) || (false) || (g 6) || (g 7) || (g 10) || (g 11) || (g 14) || (g 17))) && (((false) || (g 18))) && (((false) || (g 4))) && (((false) || (g 3)))), ((!((false) || (false) || (false) || (false) || (g 6) || (g 8) || (g 9) || (g 12) || (g 13) || (g 18))) && (((false) || (g 17))) && (((false) || (g 5))) && (((false) || (g 2)))), ((!((false) || (false) || (false) || (false) || (g 6) || (g 8) || (g 10) || (g 12) || (g 14) || (g 19))) && (((false) || (g 16))) && (((false) || (g 4))) && (((false) || (g 2)))), ((!((false) || (false) || (false) || (false) || (g 6) || (g 9) || (g 10) || (g 13) || (g 14) || (g 20))) && (((false) || (g 15))) && (((false) || (g 3))) && (((false) || (g 2)))), ((!((false) || (false) || (false) || (false) || (g 7) || (g 8) || (g 9) || (g 15) || (g 16) || (g 18))) && (((false) || (g 14))) && (((false) || (g 5))) && (((false) || (g 1)))), ((!((false) || (false) || (false) || (false) || (g 7) || (g 8) || (g 10) || (g 15) || (g 17) || (g 19))) && (((false) || (g 13))) && (((false) || (g 4))) && (((false) || (g 1))))],
  ![((!((false) || (false) || (false) || (false) || (g 7) || (g 9) || (g 10) || (g 16) || (g 17) || (g 20))) && (((false) || (g 12))) && (((false) || (g 3))) && (((false) || (g 1)))), ((!((false) || (false) || (false) || (false) || (g 8) || (g 9) || (g 10) || (g 18) || (g 19) || (g 20))) && (((false) || (g 11))) && (((false) || (g 2))) && (((false) || (g 1)))), ((!((false) || (false) || (false) || (false) || (g 11) || (g 12) || (g 13) || (g 15) || (g 16) || (g 18))) && (((false) || (g 10))) && (((false) || (g 5))) && (((false) || (g 0)))), ((!((false) || (false) || (false) || (false) || (g 11) || (g 12) || (g 14) || (g 15) || (g 17) || (g 19))) && (((false) || (g 9))) && (((false) || (g 4))) && (((false) || (g 0)))), ((!((false) || (false) || (false) || (false) || (g 11) || (g 13) || (g 14) || (g 16) || (g 17) || (g 20))) && (((false) || (g 8))) && (((false) || (g 3))) && (((false) || (g 0)))), ((!((false) || (false) || (false) || (false) || (g 12) || (g 13) || (g 14) || (g 18) || (g 19) || (g 20))) && (((false) || (g 7))) && (((false) || (g 2))) && (((false) || (g 0)))), ((!((false) || (false) || (false) || (false) || (g 15) || (g 16) || (g 17) || (g 18) || (g 19) || (g 20))) && (((false) || (g 6))) && (((false) || (g 1))) && (((false) || (g 0))))],
  ![((!((false) || (false) || (false) || (false) || (g 0) || (g 1) || (g 2) || (g 6) || (g 7) || (g 11))) && (((false) || (g 20))) && (((false) || (g 19))) && (((false) || (g 18)))), ((!((false) || (false) || (false) || (false) || (g 0) || (g 1) || (g 3) || (g 6) || (g 8) || (g 12))) && (((false) || (g 20))) && (((false) || (g 17))) && (((false) || (g 16)))), ((!((false) || (false) || (false) || (false) || (g 0) || (g 1) || (g 4) || (g 6) || (g 9) || (g 13))) && (((false) || (g 19))) && (((false) || (g 17))) && (((false) || (g 15)))), ((!((false) || (false) || (false) || (false) || (g 0) || (g 1) || (g 5) || (g 6) || (g 10) || (g 14))) && (((false) || (g 18))) && (((false) || (g 16))) && (((false) || (g 15)))), ((!((false) || (false) || (false) || (false) || (g 0) || (g 2) || (g 3) || (g 7) || (g 8) || (g 15))) && (((false) || (g 20))) && (((false) || (g 14))) && (((false) || (g 13)))), ((!((false) || (false) || (false) || (false) || (g 0) || (g 2) || (g 4) || (g 7) || (g 9) || (g 16))) && (((false) || (g 19))) && (((false) || (g 14))) && (((false) || (g 12)))), ((!((false) || (false) || (false) || (false) || (g 0) || (g 2) || (g 5) || (g 7) || (g 10) || (g 17))) && (((false) || (g 18))) && (((false) || (g 13))) && (((false) || (g 12))))],
  ![((!((false) || (false) || (false) || (false) || (g 0) || (g 3) || (g 4) || (g 8) || (g 9) || (g 18))) && (((false) || (g 17))) && (((false) || (g 14))) && (((false) || (g 11)))), ((!((false) || (false) || (false) || (false) || (g 0) || (g 3) || (g 5) || (g 8) || (g 10) || (g 19))) && (((false) || (g 16))) && (((false) || (g 13))) && (((false) || (g 11)))), ((!((false) || (false) || (false) || (false) || (g 0) || (g 4) || (g 5) || (g 9) || (g 10) || (g 20))) && (((false) || (g 15))) && (((false) || (g 12))) && (((false) || (g 11)))), ((!((false) || (false) || (false) || (false) || (g 1) || (g 2) || (g 3) || (g 11) || (g 12) || (g 15))) && (((false) || (g 20))) && (((false) || (g 10))) && (((false) || (g 9)))), ((!((false) || (false) || (false) || (false) || (g 1) || (g 2) || (g 4) || (g 11) || (g 13) || (g 16))) && (((false) || (g 19))) && (((false) || (g 10))) && (((false) || (g 8)))), ((!((false) || (false) || (false) || (false) || (g 1) || (g 2) || (g 5) || (g 11) || (g 14) || (g 17))) && (((false) || (g 18))) && (((false) || (g 9))) && (((false) || (g 8)))), ((!((false) || (false) || (false) || (false) || (g 1) || (g 3) || (g 4) || (g 12) || (g 13) || (g 18))) && (((false) || (g 17))) && (((false) || (g 10))) && (((false) || (g 7))))],
  ![((!((false) || (false) || (false) || (false) || (g 1) || (g 3) || (g 5) || (g 12) || (g 14) || (g 19))) && (((false) || (g 16))) && (((false) || (g 9))) && (((false) || (g 7)))), ((!((false) || (false) || (false) || (false) || (g 1) || (g 4) || (g 5) || (g 13) || (g 14) || (g 20))) && (((false) || (g 15))) && (((false) || (g 8))) && (((false) || (g 7)))), ((!((false) || (false) || (false) || (false) || (g 2) || (g 3) || (g 4) || (g 15) || (g 16) || (g 18))) && (((false) || (g 14))) && (((false) || (g 10))) && (((false) || (g 6)))), ((!((false) || (false) || (false) || (false) || (g 2) || (g 3) || (g 5) || (g 15) || (g 17) || (g 19))) && (((false) || (g 13))) && (((false) || (g 9))) && (((false) || (g 6)))), ((!((false) || (false) || (false) || (false) || (g 2) || (g 4) || (g 5) || (g 16) || (g 17) || (g 20))) && (((false) || (g 12))) && (((false) || (g 8))) && (((false) || (g 6)))), ((!((false) || (false) || (false) || (false) || (g 3) || (g 4) || (g 5) || (g 18) || (g 19) || (g 20))) && (((false) || (g 11))) && (((false) || (g 7))) && (((false) || (g 6)))), ((!((false) || (false) || (false) || (false) || (g 6) || (g 7) || (g 8) || (g 11) || (g 12) || (g 15))) && (((false) || (g 20))) && (((false) || (g 5))) && (((false) || (g 4))))],
  ![((!((false) || (false) || (false) || (false) || (g 6) || (g 7) || (g 9) || (g 11) || (g 13) || (g 16))) && (((false) || (g 19))) && (((false) || (g 5))) && (((false) || (g 3)))), ((!((false) || (false) || (false) || (false) || (g 6) || (g 7) || (g 10) || (g 11) || (g 14) || (g 17))) && (((false) || (g 18))) && (((false) || (g 4))) && (((false) || (g 3)))), ((!((false) || (false) || (false) || (false) || (g 6) || (g 8) || (g 9) || (g 12) || (g 13) || (g 18))) && (((false) || (g 17))) && (((false) || (g 5))) && (((false) || (g 2)))), ((!((false) || (false) || (false) || (false) || (g 6) || (g 8) || (g 10) || (g 12) || (g 14) || (g 19))) && (((false) || (g 16))) && (((false) || (g 4))) && (((false) || (g 2)))), ((!((false) || (false) || (false) || (false) || (g 6) || (g 9) || (g 10) || (g 13) || (g 14) || (g 20))) && (((false) || (g 15))) && (((false) || (g 3))) && (((false) || (g 2)))), ((!((false) || (false) || (false) || (false) || (g 7) || (g 8) || (g 9) || (g 15) || (g 16) || (g 18))) && (((false) || (g 14))) && (((false) || (g 5))) && (((false) || (g 1)))), ((!((false) || (false) || (false) || (false) || (g 7) || (g 8) || (g 10) || (g 15) || (g 17) || (g 19))) && (((false) || (g 13))) && (((false) || (g 4))) && (((false) || (g 1))))],
  ![((!((false) || (false) || (false) || (false) || (g 7) || (g 9) || (g 10) || (g 16) || (g 17) || (g 20))) && (((false) || (g 12))) && (((false) || (g 3))) && (((false) || (g 1)))), ((!((false) || (false) || (false) || (false) || (g 8) || (g 9) || (g 10) || (g 18) || (g 19) || (g 20))) && (((false) || (g 11))) && (((false) || (g 2))) && (((false) || (g 1)))), ((!((false) || (false) || (false) || (false) || (g 11) || (g 12) || (g 13) || (g 15) || (g 16) || (g 18))) && (((false) || (g 10))) && (((false) || (g 5))) && (((false) || (g 0)))), ((!((false) || (false) || (false) || (false) || (g 11) || (g 12) || (g 14) || (g 15) || (g 17) || (g 19))) && (((false) || (g 9))) && (((false) || (g 4))) && (((false) || (g 0)))), ((!((false) || (false) || (false) || (false) || (g 11) || (g 13) || (g 14) || (g 16) || (g 17) || (g 20))) && (((false) || (g 8))) && (((false) || (g 3))) && (((false) || (g 0)))), ((!((false) || (false) || (false) || (false) || (g 12) || (g 13) || (g 14) || (g 18) || (g 19) || (g 20))) && (((false) || (g 7))) && (((false) || (g 2))) && (((false) || (g 0)))), ((!((false) || (false) || (false) || (false) || (g 15) || (g 16) || (g 17) || (g 18) || (g 19) || (g 20))) && (((false) || (g 6))) && (((false) || (g 1))) && (((false) || (g 0))))],
  ![((!((g 0) || (g 1) || (g 2) || (g 3) || (g 6) || (g 7) || (g 8) || (g 11) || (g 12) || (g 15))) && (((false) || (g 20))) && (((false) || (false))) && (((false) || (false)))), ((!((g 0) || (g 1) || (g 2) || (g 4) || (g 6) || (g 7) || (g 9) || (g 11) || (g 13) || (g 16))) && (((false) || (g 19))) && (((false) || (false))) && (((false) || (false)))), ((!((g 0) || (g 1) || (g 2) || (g 5) || (g 6) || (g 7) || (g 10) || (g 11) || (g 14) || (g 17))) && (((false) || (g 18))) && (((false) || (false))) && (((false) || (false)))), ((!((g 0) || (g 1) || (g 3) || (g 4) || (g 6) || (g 8) || (g 9) || (g 12) || (g 13) || (g 18))) && (((false) || (g 17))) && (((false) || (false))) && (((false) || (false)))), ((!((g 0) || (g 1) || (g 3) || (g 5) || (g 6) || (g 8) || (g 10) || (g 12) || (g 14) || (g 19))) && (((false) || (g 16))) && (((false) || (false))) && (((false) || (false)))), ((!((g 0) || (g 1) || (g 4) || (g 5) || (g 6) || (g 9) || (g 10) || (g 13) || (g 14) || (g 20))) && (((false) || (g 15))) && (((false) || (false))) && (((false) || (false)))), ((!((g 0) || (g 2) || (g 3) || (g 4) || (g 7) || (g 8) || (g 9) || (g 15) || (g 16) || (g 18))) && (((false) || (g 14))) && (((false) || (false))) && (((false) || (false))))],
  ![((!((g 0) || (g 2) || (g 3) || (g 5) || (g 7) || (g 8) || (g 10) || (g 15) || (g 17) || (g 19))) && (((false) || (g 13))) && (((false) || (false))) && (((false) || (false)))), ((!((g 0) || (g 2) || (g 4) || (g 5) || (g 7) || (g 9) || (g 10) || (g 16) || (g 17) || (g 20))) && (((false) || (g 12))) && (((false) || (false))) && (((false) || (false)))), ((!((g 0) || (g 3) || (g 4) || (g 5) || (g 8) || (g 9) || (g 10) || (g 18) || (g 19) || (g 20))) && (((false) || (g 11))) && (((false) || (false))) && (((false) || (false)))), ((!((g 1) || (g 2) || (g 3) || (g 4) || (g 11) || (g 12) || (g 13) || (g 15) || (g 16) || (g 18))) && (((false) || (g 10))) && (((false) || (false))) && (((false) || (false)))), ((!((g 1) || (g 2) || (g 3) || (g 5) || (g 11) || (g 12) || (g 14) || (g 15) || (g 17) || (g 19))) && (((false) || (g 9))) && (((false) || (false))) && (((false) || (false)))), ((!((g 1) || (g 2) || (g 4) || (g 5) || (g 11) || (g 13) || (g 14) || (g 16) || (g 17) || (g 20))) && (((false) || (g 8))) && (((false) || (false))) && (((false) || (false)))), ((!((g 1) || (g 3) || (g 4) || (g 5) || (g 12) || (g 13) || (g 14) || (g 18) || (g 19) || (g 20))) && (((false) || (g 7))) && (((false) || (false))) && (((false) || (false))))],
  ![((!((g 2) || (g 3) || (g 4) || (g 5) || (g 15) || (g 16) || (g 17) || (g 18) || (g 19) || (g 20))) && (((false) || (g 6))) && (((false) || (false))) && (((false) || (false)))), ((!((g 6) || (g 7) || (g 8) || (g 9) || (g 11) || (g 12) || (g 13) || (g 15) || (g 16) || (g 18))) && (((false) || (g 5))) && (((false) || (false))) && (((false) || (false)))), ((!((g 6) || (g 7) || (g 8) || (g 10) || (g 11) || (g 12) || (g 14) || (g 15) || (g 17) || (g 19))) && (((false) || (g 4))) && (((false) || (false))) && (((false) || (false)))), ((!((g 6) || (g 7) || (g 9) || (g 10) || (g 11) || (g 13) || (g 14) || (g 16) || (g 17) || (g 20))) && (((false) || (g 3))) && (((false) || (false))) && (((false) || (false)))), ((!((g 6) || (g 8) || (g 9) || (g 10) || (g 12) || (g 13) || (g 14) || (g 18) || (g 19) || (g 20))) && (((false) || (g 2))) && (((false) || (false))) && (((false) || (false)))), ((!((g 7) || (g 8) || (g 9) || (g 10) || (g 15) || (g 16) || (g 17) || (g 18) || (g 19) || (g 20))) && (((false) || (g 1))) && (((false) || (false))) && (((false) || (false)))), ((!((g 11) || (g 12) || (g 13) || (g 14) || (g 15) || (g 16) || (g 17) || (g 18) || (g 19) || (g 20))) && (((false) || (g 0))) && (((false) || (false))) && (((false) || (false))))]] : Fin 18 → Fin 7 → Bool)
  ⟨i.val / 7, by have := i.isLt; omega⟩
  ⟨i.val % 7, Nat.mod_lt _ (by decide)⟩
noncomputable def EC (g : Fin 21 → Bool) : ℝ :=
 (if g 0 then (1:ℝ) else 0) +
 (if g 1 then (1:ℝ) else 0) +
 (if g 2 then (1:ℝ) else 0) +
 (if g 3 then (1:ℝ) else 0) +
 (if g 4 then (1:ℝ) else 0) +
 (if g 5 then (1:ℝ) else 0) +
 (if g 6 then (1:ℝ) else 0) +
 (if g 7 then (1:ℝ) else 0) +
 (if g 8 then (1:ℝ) else 0) +
 (if g 9 then (1:ℝ) else 0) +
 (if g 10 then (1:ℝ) else 0) +
 (if g 11 then (1:ℝ) else 0) +
 (if g 12 then (1:ℝ) else 0) +
 (if g 13 then (1:ℝ) else 0) +
 (if g 14 then (1:ℝ) else 0) +
 (if g 15 then (1:ℝ) else 0) +
 (if g 16 then (1:ℝ) else 0) +
 (if g 17 then (1:ℝ) else 0) +
 (if g 18 then (1:ℝ) else 0) +
 (if g 19 then (1:ℝ) else 0) +
 (if g 20 then (1:ℝ) else 0)
noncomputable def FL (g : Fin 21 → Bool) : ℝ :=
 (if ff g 0 then (1:ℝ) else 0) +
 (if ff g 1 then (1:ℝ) else 0) +
 (if ff g 2 then (1:ℝ) else 0) +
 (if ff g 3 then (1:ℝ) else 0) +
 (if ff g 4 then (1:ℝ) else 0) +
 (if ff g 5 then (1:ℝ) else 0) +
 (if ff g 6 then (1:ℝ) else 0) +
 (if ff g 7 then (1:ℝ) else 0) +
 (if ff g 8 then (1:ℝ) else 0) +
 (if ff g 9 then (1:ℝ) else 0) +
 (if ff g 10 then (1:ℝ) else 0) +
 (if ff g 11 then (1:ℝ) else 0) +
 (if ff g 12 then (1:ℝ) else 0) +
 (if ff g 13 then (1:ℝ) else 0) +
 (if ff g 14 then (1:ℝ) else 0) +
 (if ff g 15 then (1:ℝ) else 0) +
 (if ff g 16 then (1:ℝ) else 0) +
 (if ff g 17 then (1:ℝ) else 0) +
 (if ff g 18 then (1:ℝ) else 0) +
 (if ff g 19 then (1:ℝ) else 0) +
 (if ff g 20 then (1:ℝ) else 0) +
 (if ff g 21 then (1:ℝ) else 0) +
 (if ff g 22 then (1:ℝ) else 0) +
 (if ff g 23 then (1:ℝ) else 0) +
 (if ff g 24 then (1:ℝ) else 0) +
 (if ff g 25 then (1:ℝ) else 0) +
 (if ff g 26 then (1:ℝ) else 0) +
 (if ff g 27 then (1:ℝ) else 0) +
 (if ff g 28 then (1:ℝ) else 0) +
 (if ff g 29 then (1:ℝ) else 0) +
 (if ff g 30 then (1:ℝ) else 0) +
 (if ff g 31 then (1:ℝ) else 0) +
 (if ff g 32 then (1:ℝ) else 0) +
 (if ff g 33 then (1:ℝ) else 0) +
 (if ff g 34 then (1:ℝ) else 0) +
 (if ff g 35 then (1:ℝ) else 0) +
 (if ff g 36 then (1:ℝ) else 0) +
 (if ff g 37 then (1:ℝ) else 0) +
 (if ff g 38 then (1:ℝ) else 0) +
 (if ff g 39 then (1:ℝ) else 0) +
 (if ff g 40 then (1:ℝ) else 0) +
 (if ff g 41 then (1:ℝ) else 0) +
 (if ff g 42 then (1:ℝ) else 0) +
 (if ff g 43 then (1:ℝ) else 0) +
 (if ff g 44 then (1:ℝ) else 0) +
 (if ff g 45 then (1:ℝ) else 0) +
 (if ff g 46 then (1:ℝ) else 0) +
 (if ff g 47 then (1:ℝ) else 0) +
 (if ff g 48 then (1:ℝ) else 0) +
 (if ff g 49 then (1:ℝ) else 0) +
 (if ff g 50 then (1:ℝ) else 0) +
 (if ff g 51 then (1:ℝ) else 0) +
 (if ff g 52 then (1:ℝ) else 0) +
 (if ff g 53 then (1:ℝ) else 0) +
 (if ff g 54 then (1:ℝ) else 0) +
 (if ff g 55 then (1:ℝ) else 0) +
 (if ff g 56 then (1:ℝ) else 0) +
 (if ff g 57 then (1:ℝ) else 0) +
 (if ff g 58 then (1:ℝ) else 0) +
 (if ff g 59 then (1:ℝ) else 0) +
 (if ff g 60 then (1:ℝ) else 0) +
 (if ff g 61 then (1:ℝ) else 0) +
 (if ff g 62 then (1:ℝ) else 0) +
 (if ff g 63 then (1:ℝ) else 0) +
 (if ff g 64 then (1:ℝ) else 0) +
 (if ff g 65 then (1:ℝ) else 0) +
 (if ff g 66 then (1:ℝ) else 0) +
 (if ff g 67 then (1:ℝ) else 0) +
 (if ff g 68 then (1:ℝ) else 0) +
 (if ff g 69 then (1:ℝ) else 0) +
 (if ff g 70 then (1:ℝ) else 0) +
 (if ff g 71 then (1:ℝ) else 0) +
 (if ff g 72 then (1:ℝ) else 0) +
 (if ff g 73 then (1:ℝ) else 0) +
 (if ff g 74 then (1:ℝ) else 0) +
 (if ff g 75 then (1:ℝ) else 0) +
 (if ff g 76 then (1:ℝ) else 0) +
 (if ff g 77 then (1:ℝ) else 0) +
 (if ff g 78 then (1:ℝ) else 0) +
 (if ff g 79 then (1:ℝ) else 0) +
 (if ff g 80 then (1:ℝ) else 0) +
 (if ff g 81 then (1:ℝ) else 0) +
 (if ff g 82 then (1:ℝ) else 0) +
 (if ff g 83 then (1:ℝ) else 0) +
 (if ff g 84 then (1:ℝ) else 0) +
 (if ff g 85 then (1:ℝ) else 0) +
 (if ff g 86 then (1:ℝ) else 0) +
 (if ff g 87 then (1:ℝ) else 0) +
 (if ff g 88 then (1:ℝ) else 0) +
 (if ff g 89 then (1:ℝ) else 0) +
 (if ff g 90 then (1:ℝ) else 0) +
 (if ff g 91 then (1:ℝ) else 0) +
 (if ff g 92 then (1:ℝ) else 0) +
 (if ff g 93 then (1:ℝ) else 0) +
 (if ff g 94 then (1:ℝ) else 0) +
 (if ff g 95 then (1:ℝ) else 0) +
 (if ff g 96 then (1:ℝ) else 0) +
 (if ff g 97 then (1:ℝ) else 0) +
 (if ff g 98 then (1:ℝ) else 0) +
 (if ff g 99 then (1:ℝ) else 0) +
 (if ff g 100 then (1:ℝ) else 0) +
 (if ff g 101 then (1:ℝ) else 0) +
 (if ff g 102 then (1:ℝ) else 0) +
 (if ff g 103 then (1:ℝ) else 0) +
 (if ff g 104 then (1:ℝ) else 0) +
 (if ff g 105 then (1:ℝ) else 0) +
 (if ff g 106 then (1:ℝ) else 0) +
 (if ff g 107 then (1:ℝ) else 0) +
 (if ff g 108 then (1:ℝ) else 0) +
 (if ff g 109 then (1:ℝ) else 0) +
 (if ff g 110 then (1:ℝ) else 0) +
 (if ff g 111 then (1:ℝ) else 0) +
 (if ff g 112 then (1:ℝ) else 0) +
 (if ff g 113 then (1:ℝ) else 0) +
 (if ff g 114 then (1:ℝ) else 0) +
 (if ff g 115 then (1:ℝ) else 0) +
 (if ff g 116 then (1:ℝ) else 0) +
 (if ff g 117 then (1:ℝ) else 0) +
 (if ff g 118 then (1:ℝ) else 0) +
 (if ff g 119 then (1:ℝ) else 0) +
 (if ff g 120 then (1:ℝ) else 0) +
 (if ff g 121 then (1:ℝ) else 0) +
 (if ff g 122 then (1:ℝ) else 0) +
 (if ff g 123 then (1:ℝ) else 0) +
 (if ff g 124 then (1:ℝ) else 0) +
 (if ff g 125 then (1:ℝ) else 0)
noncomputable def TC (g : Fin 21 → Bool) : ℝ :=
 (if ((g 0) && (g 1) && (g 6)) then (1:ℝ) else 0) +
 (if ((g 0) && (g 2) && (g 7)) then (1:ℝ) else 0) +
 (if ((g 0) && (g 3) && (g 8)) then (1:ℝ) else 0) +
 (if ((g 0) && (g 4) && (g 9)) then (1:ℝ) else 0) +
 (if ((g 0) && (g 5) && (g 10)) then (1:ℝ) else 0) +
 (if ((g 1) && (g 2) && (g 11)) then (1:ℝ) else 0) +
 (if ((g 1) && (g 3) && (g 12)) then (1:ℝ) else 0) +
 (if ((g 1) && (g 4) && (g 13)) then (1:ℝ) else 0) +
 (if ((g 1) && (g 5) && (g 14)) then (1:ℝ) else 0) +
 (if ((g 2) && (g 3) && (g 15)) then (1:ℝ) else 0) +
 (if ((g 2) && (g 4) && (g 16)) then (1:ℝ) else 0) +
 (if ((g 2) && (g 5) && (g 17)) then (1:ℝ) else 0) +
 (if ((g 3) && (g 4) && (g 18)) then (1:ℝ) else 0) +
 (if ((g 3) && (g 5) && (g 19)) then (1:ℝ) else 0) +
 (if ((g 4) && (g 5) && (g 20)) then (1:ℝ) else 0) +
 (if ((g 6) && (g 7) && (g 11)) then (1:ℝ) else 0) +
 (if ((g 6) && (g 8) && (g 12)) then (1:ℝ) else 0) +
 (if ((g 6) && (g 9) && (g 13)) then (1:ℝ) else 0) +
 (if ((g 6) && (g 10) && (g 14)) then (1:ℝ) else 0) +
 (if ((g 7) && (g 8) && (g 15)) then (1:ℝ) else 0) +
 (if ((g 7) && (g 9) && (g 16)) then (1:ℝ) else 0) +
 (if ((g 7) && (g 10) && (g 17)) then (1:ℝ) else 0) +
 (if ((g 8) && (g 9) && (g 18)) then (1:ℝ) else 0) +
 (if ((g 8) && (g 10) && (g 19)) then (1:ℝ) else 0) +
 (if ((g 9) && (g 10) && (g 20)) then (1:ℝ) else 0) +
 (if ((g 11) && (g 12) && (g 15)) then (1:ℝ) else 0) +
 (if ((g 11) && (g 13) && (g 16)) then (1:ℝ) else 0) +
 (if ((g 11) && (g 14) && (g 17)) then (1:ℝ) else 0) +
 (if ((g 12) && (g 13) && (g 18)) then (1:ℝ) else 0) +
 (if ((g 12) && (g 14) && (g 19)) then (1:ℝ) else 0) +
 (if ((g 13) && (g 14) && (g 20)) then (1:ℝ) else 0) +
 (if ((g 15) && (g 16) && (g 18)) then (1:ℝ) else 0) +
 (if ((g 15) && (g 17) && (g 19)) then (1:ℝ) else 0) +
 (if ((g 16) && (g 17) && (g 20)) then (1:ℝ) else 0) +
 (if ((g 18) && (g 19) && (g 20)) then (1:ℝ) else 0)
noncomputable def good (g : Fin 21 → Bool) (z : Fin 210 → ℝ) (x : Fin 9 → Bool) : ℝ :=
 match x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8 with
 | false, false, false, false, false, false, false, false, false => 0
 | false, false, false, false, false, false, false, false, true => 0
 | false, false, false, false, false, false, false, true, false => 0
 | false, false, false, false, false, false, false, true, true => (if g 20 then (1:ℝ) else 0)
 | false, false, false, false, false, false, true, false, false => 0
 | false, false, false, false, false, false, true, false, true => (if g 19 then (1:ℝ) else 0)
 | false, false, false, false, false, false, true, true, false => (if g 18 then (1:ℝ) else 0)
 | false, false, false, false, false, false, true, true, true => 1-z 83
 | false, false, false, false, false, true, false, false, false => 0
 | false, false, false, false, false, true, false, false, true => (if g 17 then (1:ℝ) else 0)
 | false, false, false, false, false, true, false, true, false => (if g 16 then (1:ℝ) else 0)
 | false, false, false, false, false, true, false, true, true => 1-z 82
 | false, false, false, false, false, true, true, false, false => (if g 15 then (1:ℝ) else 0)
 | false, false, false, false, false, true, true, false, true => 1-z 81
 | false, false, false, false, false, true, true, true, false => 1-z 80
 | false, false, false, false, false, true, true, true, true => 1-z 209
 | false, false, false, false, true, false, false, false, false => 0
 | false, false, false, false, true, false, false, false, true => (if g 14 then (1:ℝ) else 0)
 | false, false, false, false, true, false, false, true, false => (if g 13 then (1:ℝ) else 0)
 | false, false, false, false, true, false, false, true, true => 1-z 79
 | false, false, false, false, true, false, true, false, false => (if g 12 then (1:ℝ) else 0)
 | false, false, false, false, true, false, true, false, true => 1-z 78
 | false, false, false, false, true, false, true, true, false => 1-z 77
 | false, false, false, false, true, false, true, true, true => 1-z 208
 | false, false, false, false, true, true, false, false, false => (if g 11 then (1:ℝ) else 0)
 | false, false, false, false, true, true, false, false, true => 1-z 76
 | false, false, false, false, true, true, false, true, false => 1-z 75
 | false, false, false, false, true, true, false, true, true => 1-z 207
 | false, false, false, false, true, true, true, false, false => 1-z 74
 | false, false, false, false, true, true, true, false, true => 1-z 206
 | false, false, false, false, true, true, true, true, false => 1-z 205
 | false, false, false, false, true, true, true, true, true => 1-(if ff g 125 then (1:ℝ) else 0)
 | false, false, false, true, false, false, false, false, false => 0
 | false, false, false, true, false, false, false, false, true => (if g 10 then (1:ℝ) else 0)
 | false, false, false, true, false, false, false, true, false => (if g 9 then (1:ℝ) else 0)
 | false, false, false, true, false, false, false, true, true => 1-z 73
 | false, false, false, true, false, false, true, false, false => (if g 8 then (1:ℝ) else 0)
 | false, false, false, true, false, false, true, false, true => 1-z 72
 | false, false, false, true, false, false, true, true, false => 1-z 71
 | false, false, false, true, false, false, true, true, true => 1-z 204
 | false, false, false, true, false, true, false, false, false => (if g 7 then (1:ℝ) else 0)
 | false, false, false, true, false, true, false, false, true => 1-z 70
 | false, false, false, true, false, true, false, true, false => 1-z 69
 | false, false, false, true, false, true, false, true, true => 1-z 203
 | false, false, false, true, false, true, true, false, false => 1-z 68
 | false, false, false, true, false, true, true, false, true => 1-z 202
 | false, false, false, true, false, true, true, true, false => 1-z 201
 | false, false, false, true, false, true, true, true, true => 1-(if ff g 124 then (1:ℝ) else 0)
 | false, false, false, true, true, false, false, false, false => (if g 6 then (1:ℝ) else 0)
 | false, false, false, true, true, false, false, false, true => 1-z 67
 | false, false, false, true, true, false, false, true, false => 1-z 66
 | false, false, false, true, true, false, false, true, true => 1-z 200
 | false, false, false, true, true, false, true, false, false => 1-z 65
 | false, false, false, true, true, false, true, false, true => 1-z 199
 | false, false, false, true, true, false, true, true, false => 1-z 198
 | false, false, false, true, true, false, true, true, true => 1-(if ff g 123 then (1:ℝ) else 0)
 | false, false, false, true, true, true, false, false, false => 1-z 64
 | false, false, false, true, true, true, false, false, true => 1-z 197
 | false, false, false, true, true, true, false, true, false => 1-z 196
 | false, false, false, true, true, true, false, true, true => 1-(if ff g 122 then (1:ℝ) else 0)
 | false, false, false, true, true, true, true, false, false => 1-z 195
 | false, false, false, true, true, true, true, false, true => 1-(if ff g 121 then (1:ℝ) else 0)
 | false, false, false, true, true, true, true, true, false => 1-(if ff g 120 then (1:ℝ) else 0)
 | false, false, false, true, true, true, true, true, true => 1-(if ((false) && (false) && (false)) then (1:ℝ) else 0)
 | false, false, true, false, false, false, false, false, false => 0
 | false, false, true, false, false, false, false, false, true => (if g 5 then (1:ℝ) else 0)
 | false, false, true, false, false, false, false, true, false => (if g 4 then (1:ℝ) else 0)
 | false, false, true, false, false, false, false, true, true => 1-z 63
 | false, false, true, false, false, false, true, false, false => (if g 3 then (1:ℝ) else 0)
 | false, false, true, false, false, false, true, false, true => 1-z 62
 | false, false, true, false, false, false, true, true, false => 1-z 61
 | false, false, true, false, false, false, true, true, true => 1-z 194
 | false, false, true, false, false, true, false, false, false => (if g 2 then (1:ℝ) else 0)
 | false, false, true, false, false, true, false, false, true => 1-z 60
 | false, false, true, false, false, true, false, true, false => 1-z 59
 | false, false, true, false, false, true, false, true, true => 1-z 193
 | false, false, true, false, false, true, true, false, false => 1-z 58
 | false, false, true, false, false, true, true, false, true => 1-z 192
 | false, false, true, false, false, true, true, true, false => 1-z 191
 | false, false, true, false, false, true, true, true, true => 1-(if ff g 119 then (1:ℝ) else 0)
 | false, false, true, false, true, false, false, false, false => (if g 1 then (1:ℝ) else 0)
 | false, false, true, false, true, false, false, false, true => 1-z 57
 | false, false, true, false, true, false, false, true, false => 1-z 56
 | false, false, true, false, true, false, false, true, true => 1-z 190
 | false, false, true, false, true, false, true, false, false => 1-z 55
 | false, false, true, false, true, false, true, false, true => 1-z 189
 | false, false, true, false, true, false, true, true, false => 1-z 188
 | false, false, true, false, true, false, true, true, true => 1-(if ff g 118 then (1:ℝ) else 0)
 | false, false, true, false, true, true, false, false, false => 1-z 54
 | false, false, true, false, true, true, false, false, true => 1-z 187
 | false, false, true, false, true, true, false, true, false => 1-z 186
 | false, false, true, false, true, true, false, true, true => 1-(if ff g 117 then (1:ℝ) else 0)
 | false, false, true, false, true, true, true, false, false => 1-z 185
 | false, false, true, false, true, true, true, false, true => 1-(if ff g 116 then (1:ℝ) else 0)
 | false, false, true, false, true, true, true, true, false => 1-(if ff g 115 then (1:ℝ) else 0)
 | false, false, true, false, true, true, true, true, true => 1-(if ((false) && (false) && (false)) then (1:ℝ) else 0)
 | false, false, true, true, false, false, false, false, false => (if g 0 then (1:ℝ) else 0)
 | false, false, true, true, false, false, false, false, true => 1-z 53
 | false, false, true, true, false, false, false, true, false => 1-z 52
 | false, false, true, true, false, false, false, true, true => 1-z 184
 | false, false, true, true, false, false, true, false, false => 1-z 51
 | false, false, true, true, false, false, true, false, true => 1-z 183
 | false, false, true, true, false, false, true, true, false => 1-z 182
 | false, false, true, true, false, false, true, true, true => 1-(if ff g 114 then (1:ℝ) else 0)
 | false, false, true, true, false, true, false, false, false => 1-z 50
 | false, false, true, true, false, true, false, false, true => 1-z 181
 | false, false, true, true, false, true, false, true, false => 1-z 180
 | false, false, true, true, false, true, false, true, true => 1-(if ff g 113 then (1:ℝ) else 0)
 | false, false, true, true, false, true, true, false, false => 1-z 179
 | false, false, true, true, false, true, true, false, true => 1-(if ff g 112 then (1:ℝ) else 0)
 | false, false, true, true, false, true, true, true, false => 1-(if ff g 111 then (1:ℝ) else 0)
 | false, false, true, true, false, true, true, true, true => 1-(if ((false) && (false) && (false)) then (1:ℝ) else 0)
 | false, false, true, true, true, false, false, false, false => 1-z 49
 | false, false, true, true, true, false, false, false, true => 1-z 178
 | false, false, true, true, true, false, false, true, false => 1-z 177
 | false, false, true, true, true, false, false, true, true => 1-(if ff g 110 then (1:ℝ) else 0)
 | false, false, true, true, true, false, true, false, false => 1-z 176
 | false, false, true, true, true, false, true, false, true => 1-(if ff g 109 then (1:ℝ) else 0)
 | false, false, true, true, true, false, true, true, false => 1-(if ff g 108 then (1:ℝ) else 0)
 | false, false, true, true, true, false, true, true, true => 1-(if ((false) && (false) && (false)) then (1:ℝ) else 0)
 | false, false, true, true, true, true, false, false, false => 1-z 175
 | false, false, true, true, true, true, false, false, true => 1-(if ff g 107 then (1:ℝ) else 0)
 | false, false, true, true, true, true, false, true, false => 1-(if ff g 106 then (1:ℝ) else 0)
 | false, false, true, true, true, true, false, true, true => 1-(if ((false) && (false) && (false)) then (1:ℝ) else 0)
 | false, false, true, true, true, true, true, false, false => 1-(if ff g 105 then (1:ℝ) else 0)
 | false, false, true, true, true, true, true, false, true => 1-(if ((false) && (false) && (false)) then (1:ℝ) else 0)
 | false, false, true, true, true, true, true, true, false => 1-(if ((false) && (false) && (false)) then (1:ℝ) else 0)
 | false, false, true, true, true, true, true, true, true => 1
 | false, true, false, false, false, false, false, false, false => 0
 | false, true, false, false, false, false, false, false, true => (if false then (1:ℝ) else 0)
 | false, true, false, false, false, false, false, true, false => (if false then (1:ℝ) else 0)
 | false, true, false, false, false, false, false, true, true => 1-z 48
 | false, true, false, false, false, false, true, false, false => (if false then (1:ℝ) else 0)
 | false, true, false, false, false, false, true, false, true => 1-z 47
 | false, true, false, false, false, false, true, true, false => 1-z 46
 | false, true, false, false, false, false, true, true, true => 1-z 174
 | false, true, false, false, false, true, false, false, false => (if false then (1:ℝ) else 0)
 | false, true, false, false, false, true, false, false, true => 1-z 45
 | false, true, false, false, false, true, false, true, false => 1-z 44
 | false, true, false, false, false, true, false, true, true => 1-z 173
 | false, true, false, false, false, true, true, false, false => 1-z 43
 | false, true, false, false, false, true, true, false, true => 1-z 172
 | false, true, false, false, false, true, true, true, false => 1-z 171
 | false, true, false, false, false, true, true, true, true => 1-(if ff g 104 then (1:ℝ) else 0)
 | false, true, false, false, true, false, false, false, false => (if false then (1:ℝ) else 0)
 | false, true, false, false, true, false, false, false, true => 1-z 42
 | false, true, false, false, true, false, false, true, false => 1-z 41
 | false, true, false, false, true, false, false, true, true => 1-z 170
 | false, true, false, false, true, false, true, false, false => 1-z 40
 | false, true, false, false, true, false, true, false, true => 1-z 169
 | false, true, false, false, true, false, true, true, false => 1-z 168
 | false, true, false, false, true, false, true, true, true => 1-(if ff g 103 then (1:ℝ) else 0)
 | false, true, false, false, true, true, false, false, false => 1-z 39
 | false, true, false, false, true, true, false, false, true => 1-z 167
 | false, true, false, false, true, true, false, true, false => 1-z 166
 | false, true, false, false, true, true, false, true, true => 1-(if ff g 102 then (1:ℝ) else 0)
 | false, true, false, false, true, true, true, false, false => 1-z 165
 | false, true, false, false, true, true, true, false, true => 1-(if ff g 101 then (1:ℝ) else 0)
 | false, true, false, false, true, true, true, true, false => 1-(if ff g 100 then (1:ℝ) else 0)
 | false, true, false, false, true, true, true, true, true => 1-(if ((false) && (false) && (g 0)) then (1:ℝ) else 0)
 | false, true, false, true, false, false, false, false, false => (if false then (1:ℝ) else 0)
 | false, true, false, true, false, false, false, false, true => 1-z 38
 | false, true, false, true, false, false, false, true, false => 1-z 37
 | false, true, false, true, false, false, false, true, true => 1-z 164
 | false, true, false, true, false, false, true, false, false => 1-z 36
 | false, true, false, true, false, false, true, false, true => 1-z 163
 | false, true, false, true, false, false, true, true, false => 1-z 162
 | false, true, false, true, false, false, true, true, true => 1-(if ff g 99 then (1:ℝ) else 0)
 | false, true, false, true, false, true, false, false, false => 1-z 35
 | false, true, false, true, false, true, false, false, true => 1-z 161
 | false, true, false, true, false, true, false, true, false => 1-z 160
 | false, true, false, true, false, true, false, true, true => 1-(if ff g 98 then (1:ℝ) else 0)
 | false, true, false, true, false, true, true, false, false => 1-z 159
 | false, true, false, true, false, true, true, false, true => 1-(if ff g 97 then (1:ℝ) else 0)
 | false, true, false, true, false, true, true, true, false => 1-(if ff g 96 then (1:ℝ) else 0)
 | false, true, false, true, false, true, true, true, true => 1-(if ((false) && (false) && (g 1)) then (1:ℝ) else 0)
 | false, true, false, true, true, false, false, false, false => 1-z 34
 | false, true, false, true, true, false, false, false, true => 1-z 158
 | false, true, false, true, true, false, false, true, false => 1-z 157
 | false, true, false, true, true, false, false, true, true => 1-(if ff g 95 then (1:ℝ) else 0)
 | false, true, false, true, true, false, true, false, false => 1-z 156
 | false, true, false, true, true, false, true, false, true => 1-(if ff g 94 then (1:ℝ) else 0)
 | false, true, false, true, true, false, true, true, false => 1-(if ff g 93 then (1:ℝ) else 0)
 | false, true, false, true, true, false, true, true, true => 1-(if ((false) && (false) && (g 2)) then (1:ℝ) else 0)
 | false, true, false, true, true, true, false, false, false => 1-z 155
 | false, true, false, true, true, true, false, false, true => 1-(if ff g 92 then (1:ℝ) else 0)
 | false, true, false, true, true, true, false, true, false => 1-(if ff g 91 then (1:ℝ) else 0)
 | false, true, false, true, true, true, false, true, true => 1-(if ((false) && (false) && (g 3)) then (1:ℝ) else 0)
 | false, true, false, true, true, true, true, false, false => 1-(if ff g 90 then (1:ℝ) else 0)
 | false, true, false, true, true, true, true, false, true => 1-(if ((false) && (false) && (g 4)) then (1:ℝ) else 0)
 | false, true, false, true, true, true, true, true, false => 1-(if ((false) && (false) && (g 5)) then (1:ℝ) else 0)
 | false, true, false, true, true, true, true, true, true => 1
 | false, true, true, false, false, false, false, false, false => (if false then (1:ℝ) else 0)
 | false, true, true, false, false, false, false, false, true => 1-z 33
 | false, true, true, false, false, false, false, true, false => 1-z 32
 | false, true, true, false, false, false, false, true, true => 1-z 154
 | false, true, true, false, false, false, true, false, false => 1-z 31
 | false, true, true, false, false, false, true, false, true => 1-z 153
 | false, true, true, false, false, false, true, true, false => 1-z 152
 | false, true, true, false, false, false, true, true, true => 1-(if ff g 89 then (1:ℝ) else 0)
 | false, true, true, false, false, true, false, false, false => 1-z 30
 | false, true, true, false, false, true, false, false, true => 1-z 151
 | false, true, true, false, false, true, false, true, false => 1-z 150
 | false, true, true, false, false, true, false, true, true => 1-(if ff g 88 then (1:ℝ) else 0)
 | false, true, true, false, false, true, true, false, false => 1-z 149
 | false, true, true, false, false, true, true, false, true => 1-(if ff g 87 then (1:ℝ) else 0)
 | false, true, true, false, false, true, true, true, false => 1-(if ff g 86 then (1:ℝ) else 0)
 | false, true, true, false, false, true, true, true, true => 1-(if ((false) && (false) && (g 6)) then (1:ℝ) else 0)
 | false, true, true, false, true, false, false, false, false => 1-z 29
 | false, true, true, false, true, false, false, false, true => 1-z 148
 | false, true, true, false, true, false, false, true, false => 1-z 147
 | false, true, true, false, true, false, false, true, true => 1-(if ff g 85 then (1:ℝ) else 0)
 | false, true, true, false, true, false, true, false, false => 1-z 146
 | false, true, true, false, true, false, true, false, true => 1-(if ff g 84 then (1:ℝ) else 0)
 | false, true, true, false, true, false, true, true, false => 1-(if ff g 83 then (1:ℝ) else 0)
 | false, true, true, false, true, false, true, true, true => 1-(if ((false) && (false) && (g 7)) then (1:ℝ) else 0)
 | false, true, true, false, true, true, false, false, false => 1-z 145
 | false, true, true, false, true, true, false, false, true => 1-(if ff g 82 then (1:ℝ) else 0)
 | false, true, true, false, true, true, false, true, false => 1-(if ff g 81 then (1:ℝ) else 0)
 | false, true, true, false, true, true, false, true, true => 1-(if ((false) && (false) && (g 8)) then (1:ℝ) else 0)
 | false, true, true, false, true, true, true, false, false => 1-(if ff g 80 then (1:ℝ) else 0)
 | false, true, true, false, true, true, true, false, true => 1-(if ((false) && (false) && (g 9)) then (1:ℝ) else 0)
 | false, true, true, false, true, true, true, true, false => 1-(if ((false) && (false) && (g 10)) then (1:ℝ) else 0)
 | false, true, true, false, true, true, true, true, true => 1
 | false, true, true, true, false, false, false, false, false => 1-z 28
 | false, true, true, true, false, false, false, false, true => 1-z 144
 | false, true, true, true, false, false, false, true, false => 1-z 143
 | false, true, true, true, false, false, false, true, true => 1-(if ff g 79 then (1:ℝ) else 0)
 | false, true, true, true, false, false, true, false, false => 1-z 142
 | false, true, true, true, false, false, true, false, true => 1-(if ff g 78 then (1:ℝ) else 0)
 | false, true, true, true, false, false, true, true, false => 1-(if ff g 77 then (1:ℝ) else 0)
 | false, true, true, true, false, false, true, true, true => 1-(if ((false) && (false) && (g 11)) then (1:ℝ) else 0)
 | false, true, true, true, false, true, false, false, false => 1-z 141
 | false, true, true, true, false, true, false, false, true => 1-(if ff g 76 then (1:ℝ) else 0)
 | false, true, true, true, false, true, false, true, false => 1-(if ff g 75 then (1:ℝ) else 0)
 | false, true, true, true, false, true, false, true, true => 1-(if ((false) && (false) && (g 12)) then (1:ℝ) else 0)
 | false, true, true, true, false, true, true, false, false => 1-(if ff g 74 then (1:ℝ) else 0)
 | false, true, true, true, false, true, true, false, true => 1-(if ((false) && (false) && (g 13)) then (1:ℝ) else 0)
 | false, true, true, true, false, true, true, true, false => 1-(if ((false) && (false) && (g 14)) then (1:ℝ) else 0)
 | false, true, true, true, false, true, true, true, true => 1
 | false, true, true, true, true, false, false, false, false => 1-z 140
 | false, true, true, true, true, false, false, false, true => 1-(if ff g 73 then (1:ℝ) else 0)
 | false, true, true, true, true, false, false, true, false => 1-(if ff g 72 then (1:ℝ) else 0)
 | false, true, true, true, true, false, false, true, true => 1-(if ((false) && (false) && (g 15)) then (1:ℝ) else 0)
 | false, true, true, true, true, false, true, false, false => 1-(if ff g 71 then (1:ℝ) else 0)
 | false, true, true, true, true, false, true, false, true => 1-(if ((false) && (false) && (g 16)) then (1:ℝ) else 0)
 | false, true, true, true, true, false, true, true, false => 1-(if ((false) && (false) && (g 17)) then (1:ℝ) else 0)
 | false, true, true, true, true, false, true, true, true => 1
 | false, true, true, true, true, true, false, false, false => 1-(if ff g 70 then (1:ℝ) else 0)
 | false, true, true, true, true, true, false, false, true => 1-(if ((false) && (false) && (g 18)) then (1:ℝ) else 0)
 | false, true, true, true, true, true, false, true, false => 1-(if ((false) && (false) && (g 19)) then (1:ℝ) else 0)
 | false, true, true, true, true, true, false, true, true => 1
 | false, true, true, true, true, true, true, false, false => 1-(if ((false) && (false) && (g 20)) then (1:ℝ) else 0)
 | false, true, true, true, true, true, true, false, true => 1
 | false, true, true, true, true, true, true, true, false => 1
 | false, true, true, true, true, true, true, true, true => 1
 | true, false, false, false, false, false, false, false, false => 0
 | true, false, false, false, false, false, false, false, true => (if false then (1:ℝ) else 0)
 | true, false, false, false, false, false, false, true, false => (if false then (1:ℝ) else 0)
 | true, false, false, false, false, false, false, true, true => 1-z 27
 | true, false, false, false, false, false, true, false, false => (if false then (1:ℝ) else 0)
 | true, false, false, false, false, false, true, false, true => 1-z 26
 | true, false, false, false, false, false, true, true, false => 1-z 25
 | true, false, false, false, false, false, true, true, true => 1-z 139
 | true, false, false, false, false, true, false, false, false => (if false then (1:ℝ) else 0)
 | true, false, false, false, false, true, false, false, true => 1-z 24
 | true, false, false, false, false, true, false, true, false => 1-z 23
 | true, false, false, false, false, true, false, true, true => 1-z 138
 | true, false, false, false, false, true, true, false, false => 1-z 22
 | true, false, false, false, false, true, true, false, true => 1-z 137
 | true, false, false, false, false, true, true, true, false => 1-z 136
 | true, false, false, false, false, true, true, true, true => 1-(if ff g 69 then (1:ℝ) else 0)
 | true, false, false, false, true, false, false, false, false => (if false then (1:ℝ) else 0)
 | true, false, false, false, true, false, false, false, true => 1-z 21
 | true, false, false, false, true, false, false, true, false => 1-z 20
 | true, false, false, false, true, false, false, true, true => 1-z 135
 | true, false, false, false, true, false, true, false, false => 1-z 19
 | true, false, false, false, true, false, true, false, true => 1-z 134
 | true, false, false, false, true, false, true, true, false => 1-z 133
 | true, false, false, false, true, false, true, true, true => 1-(if ff g 68 then (1:ℝ) else 0)
 | true, false, false, false, true, true, false, false, false => 1-z 18
 | true, false, false, false, true, true, false, false, true => 1-z 132
 | true, false, false, false, true, true, false, true, false => 1-z 131
 | true, false, false, false, true, true, false, true, true => 1-(if ff g 67 then (1:ℝ) else 0)
 | true, false, false, false, true, true, true, false, false => 1-z 130
 | true, false, false, false, true, true, true, false, true => 1-(if ff g 66 then (1:ℝ) else 0)
 | true, false, false, false, true, true, true, true, false => 1-(if ff g 65 then (1:ℝ) else 0)
 | true, false, false, false, true, true, true, true, true => 1-(if ((false) && (false) && (g 0)) then (1:ℝ) else 0)
 | true, false, false, true, false, false, false, false, false => (if false then (1:ℝ) else 0)
 | true, false, false, true, false, false, false, false, true => 1-z 17
 | true, false, false, true, false, false, false, true, false => 1-z 16
 | true, false, false, true, false, false, false, true, true => 1-z 129
 | true, false, false, true, false, false, true, false, false => 1-z 15
 | true, false, false, true, false, false, true, false, true => 1-z 128
 | true, false, false, true, false, false, true, true, false => 1-z 127
 | true, false, false, true, false, false, true, true, true => 1-(if ff g 64 then (1:ℝ) else 0)
 | true, false, false, true, false, true, false, false, false => 1-z 14
 | true, false, false, true, false, true, false, false, true => 1-z 126
 | true, false, false, true, false, true, false, true, false => 1-z 125
 | true, false, false, true, false, true, false, true, true => 1-(if ff g 63 then (1:ℝ) else 0)
 | true, false, false, true, false, true, true, false, false => 1-z 124
 | true, false, false, true, false, true, true, false, true => 1-(if ff g 62 then (1:ℝ) else 0)
 | true, false, false, true, false, true, true, true, false => 1-(if ff g 61 then (1:ℝ) else 0)
 | true, false, false, true, false, true, true, true, true => 1-(if ((false) && (false) && (g 1)) then (1:ℝ) else 0)
 | true, false, false, true, true, false, false, false, false => 1-z 13
 | true, false, false, true, true, false, false, false, true => 1-z 123
 | true, false, false, true, true, false, false, true, false => 1-z 122
 | true, false, false, true, true, false, false, true, true => 1-(if ff g 60 then (1:ℝ) else 0)
 | true, false, false, true, true, false, true, false, false => 1-z 121
 | true, false, false, true, true, false, true, false, true => 1-(if ff g 59 then (1:ℝ) else 0)
 | true, false, false, true, true, false, true, true, false => 1-(if ff g 58 then (1:ℝ) else 0)
 | true, false, false, true, true, false, true, true, true => 1-(if ((false) && (false) && (g 2)) then (1:ℝ) else 0)
 | true, false, false, true, true, true, false, false, false => 1-z 120
 | true, false, false, true, true, true, false, false, true => 1-(if ff g 57 then (1:ℝ) else 0)
 | true, false, false, true, true, true, false, true, false => 1-(if ff g 56 then (1:ℝ) else 0)
 | true, false, false, true, true, true, false, true, true => 1-(if ((false) && (false) && (g 3)) then (1:ℝ) else 0)
 | true, false, false, true, true, true, true, false, false => 1-(if ff g 55 then (1:ℝ) else 0)
 | true, false, false, true, true, true, true, false, true => 1-(if ((false) && (false) && (g 4)) then (1:ℝ) else 0)
 | true, false, false, true, true, true, true, true, false => 1-(if ((false) && (false) && (g 5)) then (1:ℝ) else 0)
 | true, false, false, true, true, true, true, true, true => 1
 | true, false, true, false, false, false, false, false, false => (if false then (1:ℝ) else 0)
 | true, false, true, false, false, false, false, false, true => 1-z 12
 | true, false, true, false, false, false, false, true, false => 1-z 11
 | true, false, true, false, false, false, false, true, true => 1-z 119
 | true, false, true, false, false, false, true, false, false => 1-z 10
 | true, false, true, false, false, false, true, false, true => 1-z 118
 | true, false, true, false, false, false, true, true, false => 1-z 117
 | true, false, true, false, false, false, true, true, true => 1-(if ff g 54 then (1:ℝ) else 0)
 | true, false, true, false, false, true, false, false, false => 1-z 9
 | true, false, true, false, false, true, false, false, true => 1-z 116
 | true, false, true, false, false, true, false, true, false => 1-z 115
 | true, false, true, false, false, true, false, true, true => 1-(if ff g 53 then (1:ℝ) else 0)
 | true, false, true, false, false, true, true, false, false => 1-z 114
 | true, false, true, false, false, true, true, false, true => 1-(if ff g 52 then (1:ℝ) else 0)
 | true, false, true, false, false, true, true, true, false => 1-(if ff g 51 then (1:ℝ) else 0)
 | true, false, true, false, false, true, true, true, true => 1-(if ((false) && (false) && (g 6)) then (1:ℝ) else 0)
 | true, false, true, false, true, false, false, false, false => 1-z 8
 | true, false, true, false, true, false, false, false, true => 1-z 113
 | true, false, true, false, true, false, false, true, false => 1-z 112
 | true, false, true, false, true, false, false, true, true => 1-(if ff g 50 then (1:ℝ) else 0)
 | true, false, true, false, true, false, true, false, false => 1-z 111
 | true, false, true, false, true, false, true, false, true => 1-(if ff g 49 then (1:ℝ) else 0)
 | true, false, true, false, true, false, true, true, false => 1-(if ff g 48 then (1:ℝ) else 0)
 | true, false, true, false, true, false, true, true, true => 1-(if ((false) && (false) && (g 7)) then (1:ℝ) else 0)
 | true, false, true, false, true, true, false, false, false => 1-z 110
 | true, false, true, false, true, true, false, false, true => 1-(if ff g 47 then (1:ℝ) else 0)
 | true, false, true, false, true, true, false, true, false => 1-(if ff g 46 then (1:ℝ) else 0)
 | true, false, true, false, true, true, false, true, true => 1-(if ((false) && (false) && (g 8)) then (1:ℝ) else 0)
 | true, false, true, false, true, true, true, false, false => 1-(if ff g 45 then (1:ℝ) else 0)
 | true, false, true, false, true, true, true, false, true => 1-(if ((false) && (false) && (g 9)) then (1:ℝ) else 0)
 | true, false, true, false, true, true, true, true, false => 1-(if ((false) && (false) && (g 10)) then (1:ℝ) else 0)
 | true, false, true, false, true, true, true, true, true => 1
 | true, false, true, true, false, false, false, false, false => 1-z 7
 | true, false, true, true, false, false, false, false, true => 1-z 109
 | true, false, true, true, false, false, false, true, false => 1-z 108
 | true, false, true, true, false, false, false, true, true => 1-(if ff g 44 then (1:ℝ) else 0)
 | true, false, true, true, false, false, true, false, false => 1-z 107
 | true, false, true, true, false, false, true, false, true => 1-(if ff g 43 then (1:ℝ) else 0)
 | true, false, true, true, false, false, true, true, false => 1-(if ff g 42 then (1:ℝ) else 0)
 | true, false, true, true, false, false, true, true, true => 1-(if ((false) && (false) && (g 11)) then (1:ℝ) else 0)
 | true, false, true, true, false, true, false, false, false => 1-z 106
 | true, false, true, true, false, true, false, false, true => 1-(if ff g 41 then (1:ℝ) else 0)
 | true, false, true, true, false, true, false, true, false => 1-(if ff g 40 then (1:ℝ) else 0)
 | true, false, true, true, false, true, false, true, true => 1-(if ((false) && (false) && (g 12)) then (1:ℝ) else 0)
 | true, false, true, true, false, true, true, false, false => 1-(if ff g 39 then (1:ℝ) else 0)
 | true, false, true, true, false, true, true, false, true => 1-(if ((false) && (false) && (g 13)) then (1:ℝ) else 0)
 | true, false, true, true, false, true, true, true, false => 1-(if ((false) && (false) && (g 14)) then (1:ℝ) else 0)
 | true, false, true, true, false, true, true, true, true => 1
 | true, false, true, true, true, false, false, false, false => 1-z 105
 | true, false, true, true, true, false, false, false, true => 1-(if ff g 38 then (1:ℝ) else 0)
 | true, false, true, true, true, false, false, true, false => 1-(if ff g 37 then (1:ℝ) else 0)
 | true, false, true, true, true, false, false, true, true => 1-(if ((false) && (false) && (g 15)) then (1:ℝ) else 0)
 | true, false, true, true, true, false, true, false, false => 1-(if ff g 36 then (1:ℝ) else 0)
 | true, false, true, true, true, false, true, false, true => 1-(if ((false) && (false) && (g 16)) then (1:ℝ) else 0)
 | true, false, true, true, true, false, true, true, false => 1-(if ((false) && (false) && (g 17)) then (1:ℝ) else 0)
 | true, false, true, true, true, false, true, true, true => 1
 | true, false, true, true, true, true, false, false, false => 1-(if ff g 35 then (1:ℝ) else 0)
 | true, false, true, true, true, true, false, false, true => 1-(if ((false) && (false) && (g 18)) then (1:ℝ) else 0)
 | true, false, true, true, true, true, false, true, false => 1-(if ((false) && (false) && (g 19)) then (1:ℝ) else 0)
 | true, false, true, true, true, true, false, true, true => 1
 | true, false, true, true, true, true, true, false, false => 1-(if ((false) && (false) && (g 20)) then (1:ℝ) else 0)
 | true, false, true, true, true, true, true, false, true => 1
 | true, false, true, true, true, true, true, true, false => 1
 | true, false, true, true, true, true, true, true, true => 1
 | true, true, false, false, false, false, false, false, false => (if false then (1:ℝ) else 0)
 | true, true, false, false, false, false, false, false, true => 1-z 6
 | true, true, false, false, false, false, false, true, false => 1-z 5
 | true, true, false, false, false, false, false, true, true => 1-z 104
 | true, true, false, false, false, false, true, false, false => 1-z 4
 | true, true, false, false, false, false, true, false, true => 1-z 103
 | true, true, false, false, false, false, true, true, false => 1-z 102
 | true, true, false, false, false, false, true, true, true => 1-(if ff g 34 then (1:ℝ) else 0)
 | true, true, false, false, false, true, false, false, false => 1-z 3
 | true, true, false, false, false, true, false, false, true => 1-z 101
 | true, true, false, false, false, true, false, true, false => 1-z 100
 | true, true, false, false, false, true, false, true, true => 1-(if ff g 33 then (1:ℝ) else 0)
 | true, true, false, false, false, true, true, false, false => 1-z 99
 | true, true, false, false, false, true, true, false, true => 1-(if ff g 32 then (1:ℝ) else 0)
 | true, true, false, false, false, true, true, true, false => 1-(if ff g 31 then (1:ℝ) else 0)
 | true, true, false, false, false, true, true, true, true => 1-(if ((g 0) && (g 1) && (g 6)) then (1:ℝ) else 0)
 | true, true, false, false, true, false, false, false, false => 1-z 2
 | true, true, false, false, true, false, false, false, true => 1-z 98
 | true, true, false, false, true, false, false, true, false => 1-z 97
 | true, true, false, false, true, false, false, true, true => 1-(if ff g 30 then (1:ℝ) else 0)
 | true, true, false, false, true, false, true, false, false => 1-z 96
 | true, true, false, false, true, false, true, false, true => 1-(if ff g 29 then (1:ℝ) else 0)
 | true, true, false, false, true, false, true, true, false => 1-(if ff g 28 then (1:ℝ) else 0)
 | true, true, false, false, true, false, true, true, true => 1-(if ((g 0) && (g 2) && (g 7)) then (1:ℝ) else 0)
 | true, true, false, false, true, true, false, false, false => 1-z 95
 | true, true, false, false, true, true, false, false, true => 1-(if ff g 27 then (1:ℝ) else 0)
 | true, true, false, false, true, true, false, true, false => 1-(if ff g 26 then (1:ℝ) else 0)
 | true, true, false, false, true, true, false, true, true => 1-(if ((g 0) && (g 3) && (g 8)) then (1:ℝ) else 0)
 | true, true, false, false, true, true, true, false, false => 1-(if ff g 25 then (1:ℝ) else 0)
 | true, true, false, false, true, true, true, false, true => 1-(if ((g 0) && (g 4) && (g 9)) then (1:ℝ) else 0)
 | true, true, false, false, true, true, true, true, false => 1-(if ((g 0) && (g 5) && (g 10)) then (1:ℝ) else 0)
 | true, true, false, false, true, true, true, true, true => 1
 | true, true, false, true, false, false, false, false, false => 1-z 1
 | true, true, false, true, false, false, false, false, true => 1-z 94
 | true, true, false, true, false, false, false, true, false => 1-z 93
 | true, true, false, true, false, false, false, true, true => 1-(if ff g 24 then (1:ℝ) else 0)
 | true, true, false, true, false, false, true, false, false => 1-z 92
 | true, true, false, true, false, false, true, false, true => 1-(if ff g 23 then (1:ℝ) else 0)
 | true, true, false, true, false, false, true, true, false => 1-(if ff g 22 then (1:ℝ) else 0)
 | true, true, false, true, false, false, true, true, true => 1-(if ((g 1) && (g 2) && (g 11)) then (1:ℝ) else 0)
 | true, true, false, true, false, true, false, false, false => 1-z 91
 | true, true, false, true, false, true, false, false, true => 1-(if ff g 21 then (1:ℝ) else 0)
 | true, true, false, true, false, true, false, true, false => 1-(if ff g 20 then (1:ℝ) else 0)
 | true, true, false, true, false, true, false, true, true => 1-(if ((g 1) && (g 3) && (g 12)) then (1:ℝ) else 0)
 | true, true, false, true, false, true, true, false, false => 1-(if ff g 19 then (1:ℝ) else 0)
 | true, true, false, true, false, true, true, false, true => 1-(if ((g 1) && (g 4) && (g 13)) then (1:ℝ) else 0)
 | true, true, false, true, false, true, true, true, false => 1-(if ((g 1) && (g 5) && (g 14)) then (1:ℝ) else 0)
 | true, true, false, true, false, true, true, true, true => 1
 | true, true, false, true, true, false, false, false, false => 1-z 90
 | true, true, false, true, true, false, false, false, true => 1-(if ff g 18 then (1:ℝ) else 0)
 | true, true, false, true, true, false, false, true, false => 1-(if ff g 17 then (1:ℝ) else 0)
 | true, true, false, true, true, false, false, true, true => 1-(if ((g 2) && (g 3) && (g 15)) then (1:ℝ) else 0)
 | true, true, false, true, true, false, true, false, false => 1-(if ff g 16 then (1:ℝ) else 0)
 | true, true, false, true, true, false, true, false, true => 1-(if ((g 2) && (g 4) && (g 16)) then (1:ℝ) else 0)
 | true, true, false, true, true, false, true, true, false => 1-(if ((g 2) && (g 5) && (g 17)) then (1:ℝ) else 0)
 | true, true, false, true, true, false, true, true, true => 1
 | true, true, false, true, true, true, false, false, false => 1-(if ff g 15 then (1:ℝ) else 0)
 | true, true, false, true, true, true, false, false, true => 1-(if ((g 3) && (g 4) && (g 18)) then (1:ℝ) else 0)
 | true, true, false, true, true, true, false, true, false => 1-(if ((g 3) && (g 5) && (g 19)) then (1:ℝ) else 0)
 | true, true, false, true, true, true, false, true, true => 1
 | true, true, false, true, true, true, true, false, false => 1-(if ((g 4) && (g 5) && (g 20)) then (1:ℝ) else 0)
 | true, true, false, true, true, true, true, false, true => 1
 | true, true, false, true, true, true, true, true, false => 1
 | true, true, false, true, true, true, true, true, true => 1
 | true, true, true, false, false, false, false, false, false => 1-z 0
 | true, true, true, false, false, false, false, false, true => 1-z 89
 | true, true, true, false, false, false, false, true, false => 1-z 88
 | true, true, true, false, false, false, false, true, true => 1-(if ff g 14 then (1:ℝ) else 0)
 | true, true, true, false, false, false, true, false, false => 1-z 87
 | true, true, true, false, false, false, true, false, true => 1-(if ff g 13 then (1:ℝ) else 0)
 | true, true, true, false, false, false, true, true, false => 1-(if ff g 12 then (1:ℝ) else 0)
 | true, true, true, false, false, false, true, true, true => 1-(if ((g 6) && (g 7) && (g 11)) then (1:ℝ) else 0)
 | true, true, true, false, false, true, false, false, false => 1-z 86
 | true, true, true, false, false, true, false, false, true => 1-(if ff g 11 then (1:ℝ) else 0)
 | true, true, true, false, false, true, false, true, false => 1-(if ff g 10 then (1:ℝ) else 0)
 | true, true, true, false, false, true, false, true, true => 1-(if ((g 6) && (g 8) && (g 12)) then (1:ℝ) else 0)
 | true, true, true, false, false, true, true, false, false => 1-(if ff g 9 then (1:ℝ) else 0)
 | true, true, true, false, false, true, true, false, true => 1-(if ((g 6) && (g 9) && (g 13)) then (1:ℝ) else 0)
 | true, true, true, false, false, true, true, true, false => 1-(if ((g 6) && (g 10) && (g 14)) then (1:ℝ) else 0)
 | true, true, true, false, false, true, true, true, true => 1
 | true, true, true, false, true, false, false, false, false => 1-z 85
 | true, true, true, false, true, false, false, false, true => 1-(if ff g 8 then (1:ℝ) else 0)
 | true, true, true, false, true, false, false, true, false => 1-(if ff g 7 then (1:ℝ) else 0)
 | true, true, true, false, true, false, false, true, true => 1-(if ((g 7) && (g 8) && (g 15)) then (1:ℝ) else 0)
 | true, true, true, false, true, false, true, false, false => 1-(if ff g 6 then (1:ℝ) else 0)
 | true, true, true, false, true, false, true, false, true => 1-(if ((g 7) && (g 9) && (g 16)) then (1:ℝ) else 0)
 | true, true, true, false, true, false, true, true, false => 1-(if ((g 7) && (g 10) && (g 17)) then (1:ℝ) else 0)
 | true, true, true, false, true, false, true, true, true => 1
 | true, true, true, false, true, true, false, false, false => 1-(if ff g 5 then (1:ℝ) else 0)
 | true, true, true, false, true, true, false, false, true => 1-(if ((g 8) && (g 9) && (g 18)) then (1:ℝ) else 0)
 | true, true, true, false, true, true, false, true, false => 1-(if ((g 8) && (g 10) && (g 19)) then (1:ℝ) else 0)
 | true, true, true, false, true, true, false, true, true => 1
 | true, true, true, false, true, true, true, false, false => 1-(if ((g 9) && (g 10) && (g 20)) then (1:ℝ) else 0)
 | true, true, true, false, true, true, true, false, true => 1
 | true, true, true, false, true, true, true, true, false => 1
 | true, true, true, false, true, true, true, true, true => 1
 | true, true, true, true, false, false, false, false, false => 1-z 84
 | true, true, true, true, false, false, false, false, true => 1-(if ff g 4 then (1:ℝ) else 0)
 | true, true, true, true, false, false, false, true, false => 1-(if ff g 3 then (1:ℝ) else 0)
 | true, true, true, true, false, false, false, true, true => 1-(if ((g 11) && (g 12) && (g 15)) then (1:ℝ) else 0)
 | true, true, true, true, false, false, true, false, false => 1-(if ff g 2 then (1:ℝ) else 0)
 | true, true, true, true, false, false, true, false, true => 1-(if ((g 11) && (g 13) && (g 16)) then (1:ℝ) else 0)
 | true, true, true, true, false, false, true, true, false => 1-(if ((g 11) && (g 14) && (g 17)) then (1:ℝ) else 0)
 | true, true, true, true, false, false, true, true, true => 1
 | true, true, true, true, false, true, false, false, false => 1-(if ff g 1 then (1:ℝ) else 0)
 | true, true, true, true, false, true, false, false, true => 1-(if ((g 12) && (g 13) && (g 18)) then (1:ℝ) else 0)
 | true, true, true, true, false, true, false, true, false => 1-(if ((g 12) && (g 14) && (g 19)) then (1:ℝ) else 0)
 | true, true, true, true, false, true, false, true, true => 1
 | true, true, true, true, false, true, true, false, false => 1-(if ((g 13) && (g 14) && (g 20)) then (1:ℝ) else 0)
 | true, true, true, true, false, true, true, false, true => 1
 | true, true, true, true, false, true, true, true, false => 1
 | true, true, true, true, false, true, true, true, true => 1
 | true, true, true, true, true, false, false, false, false => 1-(if ff g 0 then (1:ℝ) else 0)
 | true, true, true, true, true, false, false, false, true => 1-(if ((g 15) && (g 16) && (g 18)) then (1:ℝ) else 0)
 | true, true, true, true, true, false, false, true, false => 1-(if ((g 15) && (g 17) && (g 19)) then (1:ℝ) else 0)
 | true, true, true, true, true, false, false, true, true => 1
 | true, true, true, true, true, false, true, false, false => 1-(if ((g 16) && (g 17) && (g 20)) then (1:ℝ) else 0)
 | true, true, true, true, true, false, true, false, true => 1
 | true, true, true, true, true, false, true, true, false => 1
 | true, true, true, true, true, false, true, true, true => 1
 | true, true, true, true, true, true, false, false, false => 1-(if ((g 18) && (g 19) && (g 20)) then (1:ℝ) else 0)
 | true, true, true, true, true, true, false, false, true => 1
 | true, true, true, true, true, true, false, true, false => 1
 | true, true, true, true, true, true, false, true, true => 1
 | true, true, true, true, true, true, true, false, false => 1
 | true, true, true, true, true, true, true, false, true => 1
 | true, true, true, true, true, true, true, true, false => 1
 | true, true, true, true, true, true, true, true, true => 1
private lemma sum_fun_succ {A : Type*} [Fintype A] (n : ℕ)
  (f : (Fin (n+1) → A) → ℝ) :
  (∑ x, f x) = ∑ a, ∑ x, f (Fin.cons a x) := by
 rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => A))]
 exact Fintype.sum_prod_type _
private lemma cons_2 {A : Type*} {n : ℕ} (a : A) (x : Fin (n+2) → A) :
  Fin.cons (α := fun _ : Fin (n+3) => A) a x 2 = x 1 := rfl
private lemma cons_3 {A : Type*} {n : ℕ} (a : A) (x : Fin (n+3) → A) :
  Fin.cons (α := fun _ : Fin (n+4) => A) a x 3 = x 2 := rfl
private lemma cons_4 {A : Type*} {n : ℕ} (a : A) (x : Fin (n+4) → A) :
  Fin.cons (α := fun _ : Fin (n+5) => A) a x 4 = x 3 := rfl
private lemma cons_5 {A : Type*} {n : ℕ} (a : A) (x : Fin (n+5) → A) :
  Fin.cons (α := fun _ : Fin (n+6) => A) a x 5 = x 4 := rfl
private lemma cons_6 {A : Type*} {n : ℕ} (a : A) (x : Fin (n+6) → A) :
  Fin.cons (α := fun _ : Fin (n+7) => A) a x 6 = x 5 := rfl
private lemma cons_7 {A : Type*} {n : ℕ} (a : A) (x : Fin (n+7) → A) :
  Fin.cons (α := fun _ : Fin (n+8) => A) a x 7 = x 6 := rfl
private lemma cons_8 {A : Type*} {n : ℕ} (a : A) (x : Fin (n+8) → A) :
  Fin.cons (α := fun _ : Fin (n+9) => A) a x 8 = x 7 := rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private lemma good_mass (g : Fin 21 → Bool) (z : Fin 210 → ℝ) (p : ℝ) :
  (∑ x : Fin 9 → Bool, atom p x * good g z x) =
   EC g*p^2*(1-p)^7 + (84-L3 z)*p^3*(1-p)^6 +
   (126-L4 z)*p^4*(1-p)^5 + (126-FL g)*p^5*(1-p)^4 +
   (84-TC g)*p^6*(1-p)^3 + 36*p^7*(1-p)^2 + 9*p^8*(1-p) + p^9 := by
 simp only [sum_fun_succ, Fintype.sum_bool, Fintype.sum_unique]
 simp only [atom, Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.cons_zero, Fin.cons_one,
  cons_2, cons_3, cons_4, cons_5, cons_6, cons_7, cons_8, good,
  Bool.false_eq_true, if_false, if_true, mul_one,
  Fin.reduceFinMk, Fin.cons_succ]
 simp only [L3, L4, EC, FL, TC,
  Bool.false_eq_true, if_false, Bool.false_or, Bool.or_false, Bool.not_false,
  Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, if_true]
 generalize 1-p = q
 ring
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma good_le_one (g : Fin 21 → Bool) (w : Fin 9 → ℝ) (p : ℝ)
  (x : Fin 9 → Bool) : good g (z w p) x ≤ 1 := by
 cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;> cases h4 : x 4 <;> cases h5 : x 5 <;> cases h6 : x 6 <;> cases h7 : x 7 <;> cases h8 : x 8 <;>
  simp only [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, z] <;> (try split_ifs) <;> norm_num
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private lemma good_zero_of_losing (w : Fin 9 → ℝ) (p : ℝ)
  (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
  (light : ∀ i, w i < p)
  (iso : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
  (x : Fin 9 → Bool) (losing : sel w x ≤ p) :
  good (PG w p) (z w p) x = 0 := by
 have total : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 = 1 := by
  simpa [Fin.sum_univ_succ, add_assoc] using hs
 cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;> cases h4 : x 4 <;> cases h5 : x 5 <;> cases h6 : x 6 <;> cases h7 : x 7 <;> cases h8 : x 8
 all_goals simp [sel, Fin.sum_univ_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, add_assoc] at losing
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, not_lt.mpr losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, not_lt.mpr losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, not_lt.mpr losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, not_lt.mpr losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, not_lt.mpr losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, not_lt.mpr losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, not_lt.mpr losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, not_lt.mpr losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, not_lt.mpr losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, not_lt.mpr losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  exfalso
  linarith [(iso 2).1, (iso 3).2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, not_lt.mpr losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, not_lt.mpr losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, not_lt.mpr losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, not_lt.mpr losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  exfalso
  linarith [(iso 2).1, (iso 4).2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, not_lt.mpr losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  exfalso
  linarith [(iso 2).1, (iso 5).2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  exfalso
  linarith [(iso 2).1, (iso 6).2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  exfalso
  linarith [(iso 2).1, (iso 7).2]
 ·
  exfalso
  linarith [(iso 2).1, (iso 8).2]
 ·
  exfalso
  linarith [(iso 1).1, light 2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, not_lt.mpr losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, not_lt.mpr losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, not_lt.mpr losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, not_lt.mpr losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  exfalso
  linarith [(iso 3).1, (iso 4).2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, not_lt.mpr losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  exfalso
  linarith [(iso 3).1, (iso 5).2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  exfalso
  linarith [(iso 3).1, (iso 6).2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  exfalso
  linarith [(iso 3).1, (iso 7).2]
 ·
  exfalso
  linarith [(iso 3).1, (iso 8).2]
 ·
  exfalso
  linarith [(iso 1).1, light 3]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, not_lt.mpr losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  exfalso
  linarith [(iso 4).1, (iso 5).2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  exfalso
  linarith [(iso 4).1, (iso 6).2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  exfalso
  linarith [(iso 4).1, (iso 7).2]
 ·
  exfalso
  linarith [(iso 4).1, (iso 8).2]
 ·
  exfalso
  linarith [(iso 1).1, light 4]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  exfalso
  linarith [(iso 5).1, (iso 6).2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  exfalso
  linarith [(iso 5).1, (iso 7).2]
 ·
  exfalso
  linarith [(iso 5).1, (iso 8).2]
 ·
  exfalso
  linarith [(iso 1).1, light 5]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  exfalso
  linarith [(iso 6).1, (iso 7).2]
 ·
  exfalso
  linarith [(iso 6).1, (iso 8).2]
 ·
  exfalso
  linarith [(iso 1).1, light 6]
 ·
  exfalso
  linarith [(iso 7).1, (iso 8).2]
 ·
  exfalso
  linarith [(iso 1).1, light 7]
 ·
  exfalso
  linarith [(iso 1).1, light 8]
 ·
  exfalso
  linarith [light 0, light 1]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 5+w 6 := by linarith [hw 1, hw 7, hw 8]
  have hn5 : ¬ p < w 5+w 7 := by linarith [hw 1, hw 6, hw 8]
  have hn6 : ¬ p < w 5+w 8 := by linarith [hw 1, hw 6, hw 7]
  have hn7 : ¬ p < w 6+w 7 := by linarith [hw 1, hw 5, hw 8]
  have hn8 : ¬ p < w 6+w 8 := by linarith [hw 1, hw 5, hw 7]
  have hn9 : ¬ p < w 7+w 8 := by linarith [hw 1, hw 5, hw 6]
  have he0 : p < w 3 + w 4 := by linarith [(iso 2).1]
  have he1 : p < w 2 + w 4 := by linarith [(iso 3).1]
  have he2 : p < w 2 + w 3 := by linarith [(iso 4).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 4+w 6 := by linarith [hw 1, hw 7, hw 8]
  have hn5 : ¬ p < w 4+w 7 := by linarith [hw 1, hw 6, hw 8]
  have hn6 : ¬ p < w 4+w 8 := by linarith [hw 1, hw 6, hw 7]
  have hn7 : ¬ p < w 6+w 7 := by linarith [hw 1, hw 4, hw 8]
  have hn8 : ¬ p < w 6+w 8 := by linarith [hw 1, hw 4, hw 7]
  have hn9 : ¬ p < w 7+w 8 := by linarith [hw 1, hw 4, hw 6]
  have he0 : p < w 3 + w 5 := by linarith [(iso 2).1]
  have he1 : p < w 2 + w 5 := by linarith [(iso 3).1]
  have he2 : p < w 2 + w 3 := by linarith [(iso 5).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 4+w 5 := by linarith [hw 1, hw 7, hw 8]
  have hn5 : ¬ p < w 4+w 7 := by linarith [hw 1, hw 5, hw 8]
  have hn6 : ¬ p < w 4+w 8 := by linarith [hw 1, hw 5, hw 7]
  have hn7 : ¬ p < w 5+w 7 := by linarith [hw 1, hw 4, hw 8]
  have hn8 : ¬ p < w 5+w 8 := by linarith [hw 1, hw 4, hw 7]
  have hn9 : ¬ p < w 7+w 8 := by linarith [hw 1, hw 4, hw 5]
  have he0 : p < w 3 + w 6 := by linarith [(iso 2).1]
  have he1 : p < w 2 + w 6 := by linarith [(iso 3).1]
  have he2 : p < w 2 + w 3 := by linarith [(iso 6).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 4+w 5 := by linarith [hw 1, hw 6, hw 8]
  have hn5 : ¬ p < w 4+w 6 := by linarith [hw 1, hw 5, hw 8]
  have hn6 : ¬ p < w 4+w 8 := by linarith [hw 1, hw 5, hw 6]
  have hn7 : ¬ p < w 5+w 6 := by linarith [hw 1, hw 4, hw 8]
  have hn8 : ¬ p < w 5+w 8 := by linarith [hw 1, hw 4, hw 6]
  have hn9 : ¬ p < w 6+w 8 := by linarith [hw 1, hw 4, hw 5]
  have he0 : p < w 3 + w 7 := by linarith [(iso 2).1]
  have he1 : p < w 2 + w 7 := by linarith [(iso 3).1]
  have he2 : p < w 2 + w 3 := by linarith [(iso 7).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  have hn4 : ¬ p < w 4+w 5 := by linarith [hw 1, hw 6, hw 7]
  have hn5 : ¬ p < w 4+w 6 := by linarith [hw 1, hw 5, hw 7]
  have hn6 : ¬ p < w 4+w 7 := by linarith [hw 1, hw 5, hw 6]
  have hn7 : ¬ p < w 5+w 6 := by linarith [hw 1, hw 4, hw 7]
  have hn8 : ¬ p < w 5+w 7 := by linarith [hw 1, hw 4, hw 6]
  have hn9 : ¬ p < w 6+w 7 := by linarith [hw 1, hw 4, hw 5]
  have he0 : p < w 3 + w 8 := by linarith [(iso 2).1]
  have he1 : p < w 2 + w 8 := by linarith [(iso 3).1]
  have he2 : p < w 2 + w 3 := by linarith [(iso 8).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  exfalso
  linarith [(iso 2).1, light 3]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 3+w 6 := by linarith [hw 1, hw 7, hw 8]
  have hn5 : ¬ p < w 3+w 7 := by linarith [hw 1, hw 6, hw 8]
  have hn6 : ¬ p < w 3+w 8 := by linarith [hw 1, hw 6, hw 7]
  have hn7 : ¬ p < w 6+w 7 := by linarith [hw 1, hw 3, hw 8]
  have hn8 : ¬ p < w 6+w 8 := by linarith [hw 1, hw 3, hw 7]
  have hn9 : ¬ p < w 7+w 8 := by linarith [hw 1, hw 3, hw 6]
  have he0 : p < w 4 + w 5 := by linarith [(iso 2).1]
  have he1 : p < w 2 + w 5 := by linarith [(iso 4).1]
  have he2 : p < w 2 + w 4 := by linarith [(iso 5).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 3+w 5 := by linarith [hw 1, hw 7, hw 8]
  have hn5 : ¬ p < w 3+w 7 := by linarith [hw 1, hw 5, hw 8]
  have hn6 : ¬ p < w 3+w 8 := by linarith [hw 1, hw 5, hw 7]
  have hn7 : ¬ p < w 5+w 7 := by linarith [hw 1, hw 3, hw 8]
  have hn8 : ¬ p < w 5+w 8 := by linarith [hw 1, hw 3, hw 7]
  have hn9 : ¬ p < w 7+w 8 := by linarith [hw 1, hw 3, hw 5]
  have he0 : p < w 4 + w 6 := by linarith [(iso 2).1]
  have he1 : p < w 2 + w 6 := by linarith [(iso 4).1]
  have he2 : p < w 2 + w 4 := by linarith [(iso 6).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 3+w 5 := by linarith [hw 1, hw 6, hw 8]
  have hn5 : ¬ p < w 3+w 6 := by linarith [hw 1, hw 5, hw 8]
  have hn6 : ¬ p < w 3+w 8 := by linarith [hw 1, hw 5, hw 6]
  have hn7 : ¬ p < w 5+w 6 := by linarith [hw 1, hw 3, hw 8]
  have hn8 : ¬ p < w 5+w 8 := by linarith [hw 1, hw 3, hw 6]
  have hn9 : ¬ p < w 6+w 8 := by linarith [hw 1, hw 3, hw 5]
  have he0 : p < w 4 + w 7 := by linarith [(iso 2).1]
  have he1 : p < w 2 + w 7 := by linarith [(iso 4).1]
  have he2 : p < w 2 + w 4 := by linarith [(iso 7).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  have hn4 : ¬ p < w 3+w 5 := by linarith [hw 1, hw 6, hw 7]
  have hn5 : ¬ p < w 3+w 6 := by linarith [hw 1, hw 5, hw 7]
  have hn6 : ¬ p < w 3+w 7 := by linarith [hw 1, hw 5, hw 6]
  have hn7 : ¬ p < w 5+w 6 := by linarith [hw 1, hw 3, hw 7]
  have hn8 : ¬ p < w 5+w 7 := by linarith [hw 1, hw 3, hw 6]
  have hn9 : ¬ p < w 6+w 7 := by linarith [hw 1, hw 3, hw 5]
  have he0 : p < w 4 + w 8 := by linarith [(iso 2).1]
  have he1 : p < w 2 + w 8 := by linarith [(iso 4).1]
  have he2 : p < w 2 + w 4 := by linarith [(iso 8).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  exfalso
  linarith [(iso 2).1, light 4]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 3+w 4 := by linarith [hw 1, hw 7, hw 8]
  have hn5 : ¬ p < w 3+w 7 := by linarith [hw 1, hw 4, hw 8]
  have hn6 : ¬ p < w 3+w 8 := by linarith [hw 1, hw 4, hw 7]
  have hn7 : ¬ p < w 4+w 7 := by linarith [hw 1, hw 3, hw 8]
  have hn8 : ¬ p < w 4+w 8 := by linarith [hw 1, hw 3, hw 7]
  have hn9 : ¬ p < w 7+w 8 := by linarith [hw 1, hw 3, hw 4]
  have he0 : p < w 5 + w 6 := by linarith [(iso 2).1]
  have he1 : p < w 2 + w 6 := by linarith [(iso 5).1]
  have he2 : p < w 2 + w 5 := by linarith [(iso 6).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 3+w 4 := by linarith [hw 1, hw 6, hw 8]
  have hn5 : ¬ p < w 3+w 6 := by linarith [hw 1, hw 4, hw 8]
  have hn6 : ¬ p < w 3+w 8 := by linarith [hw 1, hw 4, hw 6]
  have hn7 : ¬ p < w 4+w 6 := by linarith [hw 1, hw 3, hw 8]
  have hn8 : ¬ p < w 4+w 8 := by linarith [hw 1, hw 3, hw 6]
  have hn9 : ¬ p < w 6+w 8 := by linarith [hw 1, hw 3, hw 4]
  have he0 : p < w 5 + w 7 := by linarith [(iso 2).1]
  have he1 : p < w 2 + w 7 := by linarith [(iso 5).1]
  have he2 : p < w 2 + w 5 := by linarith [(iso 7).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  have hn4 : ¬ p < w 3+w 4 := by linarith [hw 1, hw 6, hw 7]
  have hn5 : ¬ p < w 3+w 6 := by linarith [hw 1, hw 4, hw 7]
  have hn6 : ¬ p < w 3+w 7 := by linarith [hw 1, hw 4, hw 6]
  have hn7 : ¬ p < w 4+w 6 := by linarith [hw 1, hw 3, hw 7]
  have hn8 : ¬ p < w 4+w 7 := by linarith [hw 1, hw 3, hw 6]
  have hn9 : ¬ p < w 6+w 7 := by linarith [hw 1, hw 3, hw 4]
  have he0 : p < w 5 + w 8 := by linarith [(iso 2).1]
  have he1 : p < w 2 + w 8 := by linarith [(iso 5).1]
  have he2 : p < w 2 + w 5 := by linarith [(iso 8).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  exfalso
  linarith [(iso 2).1, light 5]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 3+w 4 := by linarith [hw 1, hw 5, hw 8]
  have hn5 : ¬ p < w 3+w 5 := by linarith [hw 1, hw 4, hw 8]
  have hn6 : ¬ p < w 3+w 8 := by linarith [hw 1, hw 4, hw 5]
  have hn7 : ¬ p < w 4+w 5 := by linarith [hw 1, hw 3, hw 8]
  have hn8 : ¬ p < w 4+w 8 := by linarith [hw 1, hw 3, hw 5]
  have hn9 : ¬ p < w 5+w 8 := by linarith [hw 1, hw 3, hw 4]
  have he0 : p < w 6 + w 7 := by linarith [(iso 2).1]
  have he1 : p < w 2 + w 7 := by linarith [(iso 6).1]
  have he2 : p < w 2 + w 6 := by linarith [(iso 7).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  have hn4 : ¬ p < w 3+w 4 := by linarith [hw 1, hw 5, hw 7]
  have hn5 : ¬ p < w 3+w 5 := by linarith [hw 1, hw 4, hw 7]
  have hn6 : ¬ p < w 3+w 7 := by linarith [hw 1, hw 4, hw 5]
  have hn7 : ¬ p < w 4+w 5 := by linarith [hw 1, hw 3, hw 7]
  have hn8 : ¬ p < w 4+w 7 := by linarith [hw 1, hw 3, hw 5]
  have hn9 : ¬ p < w 5+w 7 := by linarith [hw 1, hw 3, hw 4]
  have he0 : p < w 6 + w 8 := by linarith [(iso 2).1]
  have he1 : p < w 2 + w 8 := by linarith [(iso 6).1]
  have he2 : p < w 2 + w 6 := by linarith [(iso 8).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  exfalso
  linarith [(iso 2).1, light 6]
 ·
  have hn4 : ¬ p < w 3+w 4 := by linarith [hw 1, hw 5, hw 6]
  have hn5 : ¬ p < w 3+w 5 := by linarith [hw 1, hw 4, hw 6]
  have hn6 : ¬ p < w 3+w 6 := by linarith [hw 1, hw 4, hw 5]
  have hn7 : ¬ p < w 4+w 5 := by linarith [hw 1, hw 3, hw 6]
  have hn8 : ¬ p < w 4+w 6 := by linarith [hw 1, hw 3, hw 5]
  have hn9 : ¬ p < w 5+w 6 := by linarith [hw 1, hw 3, hw 4]
  have he0 : p < w 7 + w 8 := by linarith [(iso 2).1]
  have he1 : p < w 2 + w 8 := by linarith [(iso 7).1]
  have he2 : p < w 2 + w 7 := by linarith [(iso 8).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  exfalso
  linarith [(iso 2).1, light 7]
 ·
  exfalso
  linarith [(iso 2).1, light 8]
 ·
  exfalso
  linarith [light 0, light 2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 2+w 6 := by linarith [hw 1, hw 7, hw 8]
  have hn5 : ¬ p < w 2+w 7 := by linarith [hw 1, hw 6, hw 8]
  have hn6 : ¬ p < w 2+w 8 := by linarith [hw 1, hw 6, hw 7]
  have hn7 : ¬ p < w 6+w 7 := by linarith [hw 1, hw 2, hw 8]
  have hn8 : ¬ p < w 6+w 8 := by linarith [hw 1, hw 2, hw 7]
  have hn9 : ¬ p < w 7+w 8 := by linarith [hw 1, hw 2, hw 6]
  have he0 : p < w 4 + w 5 := by linarith [(iso 3).1]
  have he1 : p < w 3 + w 5 := by linarith [(iso 4).1]
  have he2 : p < w 3 + w 4 := by linarith [(iso 5).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 2+w 5 := by linarith [hw 1, hw 7, hw 8]
  have hn5 : ¬ p < w 2+w 7 := by linarith [hw 1, hw 5, hw 8]
  have hn6 : ¬ p < w 2+w 8 := by linarith [hw 1, hw 5, hw 7]
  have hn7 : ¬ p < w 5+w 7 := by linarith [hw 1, hw 2, hw 8]
  have hn8 : ¬ p < w 5+w 8 := by linarith [hw 1, hw 2, hw 7]
  have hn9 : ¬ p < w 7+w 8 := by linarith [hw 1, hw 2, hw 5]
  have he0 : p < w 4 + w 6 := by linarith [(iso 3).1]
  have he1 : p < w 3 + w 6 := by linarith [(iso 4).1]
  have he2 : p < w 3 + w 4 := by linarith [(iso 6).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 2+w 5 := by linarith [hw 1, hw 6, hw 8]
  have hn5 : ¬ p < w 2+w 6 := by linarith [hw 1, hw 5, hw 8]
  have hn6 : ¬ p < w 2+w 8 := by linarith [hw 1, hw 5, hw 6]
  have hn7 : ¬ p < w 5+w 6 := by linarith [hw 1, hw 2, hw 8]
  have hn8 : ¬ p < w 5+w 8 := by linarith [hw 1, hw 2, hw 6]
  have hn9 : ¬ p < w 6+w 8 := by linarith [hw 1, hw 2, hw 5]
  have he0 : p < w 4 + w 7 := by linarith [(iso 3).1]
  have he1 : p < w 3 + w 7 := by linarith [(iso 4).1]
  have he2 : p < w 3 + w 4 := by linarith [(iso 7).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  have hn4 : ¬ p < w 2+w 5 := by linarith [hw 1, hw 6, hw 7]
  have hn5 : ¬ p < w 2+w 6 := by linarith [hw 1, hw 5, hw 7]
  have hn6 : ¬ p < w 2+w 7 := by linarith [hw 1, hw 5, hw 6]
  have hn7 : ¬ p < w 5+w 6 := by linarith [hw 1, hw 2, hw 7]
  have hn8 : ¬ p < w 5+w 7 := by linarith [hw 1, hw 2, hw 6]
  have hn9 : ¬ p < w 6+w 7 := by linarith [hw 1, hw 2, hw 5]
  have he0 : p < w 4 + w 8 := by linarith [(iso 3).1]
  have he1 : p < w 3 + w 8 := by linarith [(iso 4).1]
  have he2 : p < w 3 + w 4 := by linarith [(iso 8).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  exfalso
  linarith [(iso 3).1, light 4]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 2+w 4 := by linarith [hw 1, hw 7, hw 8]
  have hn5 : ¬ p < w 2+w 7 := by linarith [hw 1, hw 4, hw 8]
  have hn6 : ¬ p < w 2+w 8 := by linarith [hw 1, hw 4, hw 7]
  have hn7 : ¬ p < w 4+w 7 := by linarith [hw 1, hw 2, hw 8]
  have hn8 : ¬ p < w 4+w 8 := by linarith [hw 1, hw 2, hw 7]
  have hn9 : ¬ p < w 7+w 8 := by linarith [hw 1, hw 2, hw 4]
  have he0 : p < w 5 + w 6 := by linarith [(iso 3).1]
  have he1 : p < w 3 + w 6 := by linarith [(iso 5).1]
  have he2 : p < w 3 + w 5 := by linarith [(iso 6).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 2+w 4 := by linarith [hw 1, hw 6, hw 8]
  have hn5 : ¬ p < w 2+w 6 := by linarith [hw 1, hw 4, hw 8]
  have hn6 : ¬ p < w 2+w 8 := by linarith [hw 1, hw 4, hw 6]
  have hn7 : ¬ p < w 4+w 6 := by linarith [hw 1, hw 2, hw 8]
  have hn8 : ¬ p < w 4+w 8 := by linarith [hw 1, hw 2, hw 6]
  have hn9 : ¬ p < w 6+w 8 := by linarith [hw 1, hw 2, hw 4]
  have he0 : p < w 5 + w 7 := by linarith [(iso 3).1]
  have he1 : p < w 3 + w 7 := by linarith [(iso 5).1]
  have he2 : p < w 3 + w 5 := by linarith [(iso 7).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  have hn4 : ¬ p < w 2+w 4 := by linarith [hw 1, hw 6, hw 7]
  have hn5 : ¬ p < w 2+w 6 := by linarith [hw 1, hw 4, hw 7]
  have hn6 : ¬ p < w 2+w 7 := by linarith [hw 1, hw 4, hw 6]
  have hn7 : ¬ p < w 4+w 6 := by linarith [hw 1, hw 2, hw 7]
  have hn8 : ¬ p < w 4+w 7 := by linarith [hw 1, hw 2, hw 6]
  have hn9 : ¬ p < w 6+w 7 := by linarith [hw 1, hw 2, hw 4]
  have he0 : p < w 5 + w 8 := by linarith [(iso 3).1]
  have he1 : p < w 3 + w 8 := by linarith [(iso 5).1]
  have he2 : p < w 3 + w 5 := by linarith [(iso 8).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  exfalso
  linarith [(iso 3).1, light 5]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 2+w 4 := by linarith [hw 1, hw 5, hw 8]
  have hn5 : ¬ p < w 2+w 5 := by linarith [hw 1, hw 4, hw 8]
  have hn6 : ¬ p < w 2+w 8 := by linarith [hw 1, hw 4, hw 5]
  have hn7 : ¬ p < w 4+w 5 := by linarith [hw 1, hw 2, hw 8]
  have hn8 : ¬ p < w 4+w 8 := by linarith [hw 1, hw 2, hw 5]
  have hn9 : ¬ p < w 5+w 8 := by linarith [hw 1, hw 2, hw 4]
  have he0 : p < w 6 + w 7 := by linarith [(iso 3).1]
  have he1 : p < w 3 + w 7 := by linarith [(iso 6).1]
  have he2 : p < w 3 + w 6 := by linarith [(iso 7).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  have hn4 : ¬ p < w 2+w 4 := by linarith [hw 1, hw 5, hw 7]
  have hn5 : ¬ p < w 2+w 5 := by linarith [hw 1, hw 4, hw 7]
  have hn6 : ¬ p < w 2+w 7 := by linarith [hw 1, hw 4, hw 5]
  have hn7 : ¬ p < w 4+w 5 := by linarith [hw 1, hw 2, hw 7]
  have hn8 : ¬ p < w 4+w 7 := by linarith [hw 1, hw 2, hw 5]
  have hn9 : ¬ p < w 5+w 7 := by linarith [hw 1, hw 2, hw 4]
  have he0 : p < w 6 + w 8 := by linarith [(iso 3).1]
  have he1 : p < w 3 + w 8 := by linarith [(iso 6).1]
  have he2 : p < w 3 + w 6 := by linarith [(iso 8).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  exfalso
  linarith [(iso 3).1, light 6]
 ·
  have hn4 : ¬ p < w 2+w 4 := by linarith [hw 1, hw 5, hw 6]
  have hn5 : ¬ p < w 2+w 5 := by linarith [hw 1, hw 4, hw 6]
  have hn6 : ¬ p < w 2+w 6 := by linarith [hw 1, hw 4, hw 5]
  have hn7 : ¬ p < w 4+w 5 := by linarith [hw 1, hw 2, hw 6]
  have hn8 : ¬ p < w 4+w 6 := by linarith [hw 1, hw 2, hw 5]
  have hn9 : ¬ p < w 5+w 6 := by linarith [hw 1, hw 2, hw 4]
  have he0 : p < w 7 + w 8 := by linarith [(iso 3).1]
  have he1 : p < w 3 + w 8 := by linarith [(iso 7).1]
  have he2 : p < w 3 + w 7 := by linarith [(iso 8).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  exfalso
  linarith [(iso 3).1, light 7]
 ·
  exfalso
  linarith [(iso 3).1, light 8]
 ·
  exfalso
  linarith [light 0, light 3]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 2+w 3 := by linarith [hw 1, hw 7, hw 8]
  have hn5 : ¬ p < w 2+w 7 := by linarith [hw 1, hw 3, hw 8]
  have hn6 : ¬ p < w 2+w 8 := by linarith [hw 1, hw 3, hw 7]
  have hn7 : ¬ p < w 3+w 7 := by linarith [hw 1, hw 2, hw 8]
  have hn8 : ¬ p < w 3+w 8 := by linarith [hw 1, hw 2, hw 7]
  have hn9 : ¬ p < w 7+w 8 := by linarith [hw 1, hw 2, hw 3]
  have he0 : p < w 5 + w 6 := by linarith [(iso 4).1]
  have he1 : p < w 4 + w 6 := by linarith [(iso 5).1]
  have he2 : p < w 4 + w 5 := by linarith [(iso 6).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 2+w 3 := by linarith [hw 1, hw 6, hw 8]
  have hn5 : ¬ p < w 2+w 6 := by linarith [hw 1, hw 3, hw 8]
  have hn6 : ¬ p < w 2+w 8 := by linarith [hw 1, hw 3, hw 6]
  have hn7 : ¬ p < w 3+w 6 := by linarith [hw 1, hw 2, hw 8]
  have hn8 : ¬ p < w 3+w 8 := by linarith [hw 1, hw 2, hw 6]
  have hn9 : ¬ p < w 6+w 8 := by linarith [hw 1, hw 2, hw 3]
  have he0 : p < w 5 + w 7 := by linarith [(iso 4).1]
  have he1 : p < w 4 + w 7 := by linarith [(iso 5).1]
  have he2 : p < w 4 + w 5 := by linarith [(iso 7).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  have hn4 : ¬ p < w 2+w 3 := by linarith [hw 1, hw 6, hw 7]
  have hn5 : ¬ p < w 2+w 6 := by linarith [hw 1, hw 3, hw 7]
  have hn6 : ¬ p < w 2+w 7 := by linarith [hw 1, hw 3, hw 6]
  have hn7 : ¬ p < w 3+w 6 := by linarith [hw 1, hw 2, hw 7]
  have hn8 : ¬ p < w 3+w 7 := by linarith [hw 1, hw 2, hw 6]
  have hn9 : ¬ p < w 6+w 7 := by linarith [hw 1, hw 2, hw 3]
  have he0 : p < w 5 + w 8 := by linarith [(iso 4).1]
  have he1 : p < w 4 + w 8 := by linarith [(iso 5).1]
  have he2 : p < w 4 + w 5 := by linarith [(iso 8).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  exfalso
  linarith [(iso 4).1, light 5]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 2+w 3 := by linarith [hw 1, hw 5, hw 8]
  have hn5 : ¬ p < w 2+w 5 := by linarith [hw 1, hw 3, hw 8]
  have hn6 : ¬ p < w 2+w 8 := by linarith [hw 1, hw 3, hw 5]
  have hn7 : ¬ p < w 3+w 5 := by linarith [hw 1, hw 2, hw 8]
  have hn8 : ¬ p < w 3+w 8 := by linarith [hw 1, hw 2, hw 5]
  have hn9 : ¬ p < w 5+w 8 := by linarith [hw 1, hw 2, hw 3]
  have he0 : p < w 6 + w 7 := by linarith [(iso 4).1]
  have he1 : p < w 4 + w 7 := by linarith [(iso 6).1]
  have he2 : p < w 4 + w 6 := by linarith [(iso 7).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  have hn4 : ¬ p < w 2+w 3 := by linarith [hw 1, hw 5, hw 7]
  have hn5 : ¬ p < w 2+w 5 := by linarith [hw 1, hw 3, hw 7]
  have hn6 : ¬ p < w 2+w 7 := by linarith [hw 1, hw 3, hw 5]
  have hn7 : ¬ p < w 3+w 5 := by linarith [hw 1, hw 2, hw 7]
  have hn8 : ¬ p < w 3+w 7 := by linarith [hw 1, hw 2, hw 5]
  have hn9 : ¬ p < w 5+w 7 := by linarith [hw 1, hw 2, hw 3]
  have he0 : p < w 6 + w 8 := by linarith [(iso 4).1]
  have he1 : p < w 4 + w 8 := by linarith [(iso 6).1]
  have he2 : p < w 4 + w 6 := by linarith [(iso 8).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  exfalso
  linarith [(iso 4).1, light 6]
 ·
  have hn4 : ¬ p < w 2+w 3 := by linarith [hw 1, hw 5, hw 6]
  have hn5 : ¬ p < w 2+w 5 := by linarith [hw 1, hw 3, hw 6]
  have hn6 : ¬ p < w 2+w 6 := by linarith [hw 1, hw 3, hw 5]
  have hn7 : ¬ p < w 3+w 5 := by linarith [hw 1, hw 2, hw 6]
  have hn8 : ¬ p < w 3+w 6 := by linarith [hw 1, hw 2, hw 5]
  have hn9 : ¬ p < w 5+w 6 := by linarith [hw 1, hw 2, hw 3]
  have he0 : p < w 7 + w 8 := by linarith [(iso 4).1]
  have he1 : p < w 4 + w 8 := by linarith [(iso 7).1]
  have he2 : p < w 4 + w 7 := by linarith [(iso 8).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  exfalso
  linarith [(iso 4).1, light 7]
 ·
  exfalso
  linarith [(iso 4).1, light 8]
 ·
  exfalso
  linarith [light 0, light 4]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 2+w 3 := by linarith [hw 1, hw 4, hw 8]
  have hn5 : ¬ p < w 2+w 4 := by linarith [hw 1, hw 3, hw 8]
  have hn6 : ¬ p < w 2+w 8 := by linarith [hw 1, hw 3, hw 4]
  have hn7 : ¬ p < w 3+w 4 := by linarith [hw 1, hw 2, hw 8]
  have hn8 : ¬ p < w 3+w 8 := by linarith [hw 1, hw 2, hw 4]
  have hn9 : ¬ p < w 4+w 8 := by linarith [hw 1, hw 2, hw 3]
  have he0 : p < w 6 + w 7 := by linarith [(iso 5).1]
  have he1 : p < w 5 + w 7 := by linarith [(iso 6).1]
  have he2 : p < w 5 + w 6 := by linarith [(iso 7).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  have hn4 : ¬ p < w 2+w 3 := by linarith [hw 1, hw 4, hw 7]
  have hn5 : ¬ p < w 2+w 4 := by linarith [hw 1, hw 3, hw 7]
  have hn6 : ¬ p < w 2+w 7 := by linarith [hw 1, hw 3, hw 4]
  have hn7 : ¬ p < w 3+w 4 := by linarith [hw 1, hw 2, hw 7]
  have hn8 : ¬ p < w 3+w 7 := by linarith [hw 1, hw 2, hw 4]
  have hn9 : ¬ p < w 4+w 7 := by linarith [hw 1, hw 2, hw 3]
  have he0 : p < w 6 + w 8 := by linarith [(iso 5).1]
  have he1 : p < w 5 + w 8 := by linarith [(iso 6).1]
  have he2 : p < w 5 + w 6 := by linarith [(iso 8).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  exfalso
  linarith [(iso 5).1, light 6]
 ·
  have hn4 : ¬ p < w 2+w 3 := by linarith [hw 1, hw 4, hw 6]
  have hn5 : ¬ p < w 2+w 4 := by linarith [hw 1, hw 3, hw 6]
  have hn6 : ¬ p < w 2+w 6 := by linarith [hw 1, hw 3, hw 4]
  have hn7 : ¬ p < w 3+w 4 := by linarith [hw 1, hw 2, hw 6]
  have hn8 : ¬ p < w 3+w 6 := by linarith [hw 1, hw 2, hw 4]
  have hn9 : ¬ p < w 4+w 6 := by linarith [hw 1, hw 2, hw 3]
  have he0 : p < w 7 + w 8 := by linarith [(iso 5).1]
  have he1 : p < w 5 + w 8 := by linarith [(iso 7).1]
  have he2 : p < w 5 + w 7 := by linarith [(iso 8).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  exfalso
  linarith [(iso 5).1, light 7]
 ·
  exfalso
  linarith [(iso 5).1, light 8]
 ·
  exfalso
  linarith [light 0, light 5]
 ·
  have hn4 : ¬ p < w 2+w 3 := by linarith [hw 1, hw 4, hw 5]
  have hn5 : ¬ p < w 2+w 4 := by linarith [hw 1, hw 3, hw 5]
  have hn6 : ¬ p < w 2+w 5 := by linarith [hw 1, hw 3, hw 4]
  have hn7 : ¬ p < w 3+w 4 := by linarith [hw 1, hw 2, hw 5]
  have hn8 : ¬ p < w 3+w 5 := by linarith [hw 1, hw 2, hw 4]
  have hn9 : ¬ p < w 4+w 5 := by linarith [hw 1, hw 2, hw 3]
  have he0 : p < w 7 + w 8 := by linarith [(iso 6).1]
  have he1 : p < w 6 + w 8 := by linarith [(iso 7).1]
  have he2 : p < w 6 + w 7 := by linarith [(iso 8).1]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  exfalso
  linarith [(iso 6).1, light 7]
 ·
  exfalso
  linarith [(iso 6).1, light 8]
 ·
  exfalso
  linarith [light 0, light 6]
 ·
  exfalso
  linarith [(iso 7).1, light 8]
 ·
  exfalso
  linarith [light 0, light 7]
 ·
  exfalso
  linarith [light 0, light 8]
 ·
  exfalso
  linarith [light 0]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 5+w 6 := by linarith [hw 0, hw 7, hw 8]
  have hn5 : ¬ p < w 5+w 7 := by linarith [hw 0, hw 6, hw 8]
  have hn6 : ¬ p < w 5+w 8 := by linarith [hw 0, hw 6, hw 7]
  have hn7 : ¬ p < w 6+w 7 := by linarith [hw 0, hw 5, hw 8]
  have hn8 : ¬ p < w 6+w 8 := by linarith [hw 0, hw 5, hw 7]
  have hn9 : ¬ p < w 7+w 8 := by linarith [hw 0, hw 5, hw 6]
  have he0 : p < w 3 + w 4 := by linarith [(iso 2).2]
  have he1 : p < w 2 + w 4 := by linarith [(iso 3).2]
  have he2 : p < w 2 + w 3 := by linarith [(iso 4).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 4+w 6 := by linarith [hw 0, hw 7, hw 8]
  have hn5 : ¬ p < w 4+w 7 := by linarith [hw 0, hw 6, hw 8]
  have hn6 : ¬ p < w 4+w 8 := by linarith [hw 0, hw 6, hw 7]
  have hn7 : ¬ p < w 6+w 7 := by linarith [hw 0, hw 4, hw 8]
  have hn8 : ¬ p < w 6+w 8 := by linarith [hw 0, hw 4, hw 7]
  have hn9 : ¬ p < w 7+w 8 := by linarith [hw 0, hw 4, hw 6]
  have he0 : p < w 3 + w 5 := by linarith [(iso 2).2]
  have he1 : p < w 2 + w 5 := by linarith [(iso 3).2]
  have he2 : p < w 2 + w 3 := by linarith [(iso 5).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 4+w 5 := by linarith [hw 0, hw 7, hw 8]
  have hn5 : ¬ p < w 4+w 7 := by linarith [hw 0, hw 5, hw 8]
  have hn6 : ¬ p < w 4+w 8 := by linarith [hw 0, hw 5, hw 7]
  have hn7 : ¬ p < w 5+w 7 := by linarith [hw 0, hw 4, hw 8]
  have hn8 : ¬ p < w 5+w 8 := by linarith [hw 0, hw 4, hw 7]
  have hn9 : ¬ p < w 7+w 8 := by linarith [hw 0, hw 4, hw 5]
  have he0 : p < w 3 + w 6 := by linarith [(iso 2).2]
  have he1 : p < w 2 + w 6 := by linarith [(iso 3).2]
  have he2 : p < w 2 + w 3 := by linarith [(iso 6).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 4+w 5 := by linarith [hw 0, hw 6, hw 8]
  have hn5 : ¬ p < w 4+w 6 := by linarith [hw 0, hw 5, hw 8]
  have hn6 : ¬ p < w 4+w 8 := by linarith [hw 0, hw 5, hw 6]
  have hn7 : ¬ p < w 5+w 6 := by linarith [hw 0, hw 4, hw 8]
  have hn8 : ¬ p < w 5+w 8 := by linarith [hw 0, hw 4, hw 6]
  have hn9 : ¬ p < w 6+w 8 := by linarith [hw 0, hw 4, hw 5]
  have he0 : p < w 3 + w 7 := by linarith [(iso 2).2]
  have he1 : p < w 2 + w 7 := by linarith [(iso 3).2]
  have he2 : p < w 2 + w 3 := by linarith [(iso 7).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  have hn4 : ¬ p < w 4+w 5 := by linarith [hw 0, hw 6, hw 7]
  have hn5 : ¬ p < w 4+w 6 := by linarith [hw 0, hw 5, hw 7]
  have hn6 : ¬ p < w 4+w 7 := by linarith [hw 0, hw 5, hw 6]
  have hn7 : ¬ p < w 5+w 6 := by linarith [hw 0, hw 4, hw 7]
  have hn8 : ¬ p < w 5+w 7 := by linarith [hw 0, hw 4, hw 6]
  have hn9 : ¬ p < w 6+w 7 := by linarith [hw 0, hw 4, hw 5]
  have he0 : p < w 3 + w 8 := by linarith [(iso 2).2]
  have he1 : p < w 2 + w 8 := by linarith [(iso 3).2]
  have he2 : p < w 2 + w 3 := by linarith [(iso 8).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  exfalso
  linarith [(iso 2).2, light 3]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 3+w 6 := by linarith [hw 0, hw 7, hw 8]
  have hn5 : ¬ p < w 3+w 7 := by linarith [hw 0, hw 6, hw 8]
  have hn6 : ¬ p < w 3+w 8 := by linarith [hw 0, hw 6, hw 7]
  have hn7 : ¬ p < w 6+w 7 := by linarith [hw 0, hw 3, hw 8]
  have hn8 : ¬ p < w 6+w 8 := by linarith [hw 0, hw 3, hw 7]
  have hn9 : ¬ p < w 7+w 8 := by linarith [hw 0, hw 3, hw 6]
  have he0 : p < w 4 + w 5 := by linarith [(iso 2).2]
  have he1 : p < w 2 + w 5 := by linarith [(iso 4).2]
  have he2 : p < w 2 + w 4 := by linarith [(iso 5).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 3+w 5 := by linarith [hw 0, hw 7, hw 8]
  have hn5 : ¬ p < w 3+w 7 := by linarith [hw 0, hw 5, hw 8]
  have hn6 : ¬ p < w 3+w 8 := by linarith [hw 0, hw 5, hw 7]
  have hn7 : ¬ p < w 5+w 7 := by linarith [hw 0, hw 3, hw 8]
  have hn8 : ¬ p < w 5+w 8 := by linarith [hw 0, hw 3, hw 7]
  have hn9 : ¬ p < w 7+w 8 := by linarith [hw 0, hw 3, hw 5]
  have he0 : p < w 4 + w 6 := by linarith [(iso 2).2]
  have he1 : p < w 2 + w 6 := by linarith [(iso 4).2]
  have he2 : p < w 2 + w 4 := by linarith [(iso 6).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 3+w 5 := by linarith [hw 0, hw 6, hw 8]
  have hn5 : ¬ p < w 3+w 6 := by linarith [hw 0, hw 5, hw 8]
  have hn6 : ¬ p < w 3+w 8 := by linarith [hw 0, hw 5, hw 6]
  have hn7 : ¬ p < w 5+w 6 := by linarith [hw 0, hw 3, hw 8]
  have hn8 : ¬ p < w 5+w 8 := by linarith [hw 0, hw 3, hw 6]
  have hn9 : ¬ p < w 6+w 8 := by linarith [hw 0, hw 3, hw 5]
  have he0 : p < w 4 + w 7 := by linarith [(iso 2).2]
  have he1 : p < w 2 + w 7 := by linarith [(iso 4).2]
  have he2 : p < w 2 + w 4 := by linarith [(iso 7).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  have hn4 : ¬ p < w 3+w 5 := by linarith [hw 0, hw 6, hw 7]
  have hn5 : ¬ p < w 3+w 6 := by linarith [hw 0, hw 5, hw 7]
  have hn6 : ¬ p < w 3+w 7 := by linarith [hw 0, hw 5, hw 6]
  have hn7 : ¬ p < w 5+w 6 := by linarith [hw 0, hw 3, hw 7]
  have hn8 : ¬ p < w 5+w 7 := by linarith [hw 0, hw 3, hw 6]
  have hn9 : ¬ p < w 6+w 7 := by linarith [hw 0, hw 3, hw 5]
  have he0 : p < w 4 + w 8 := by linarith [(iso 2).2]
  have he1 : p < w 2 + w 8 := by linarith [(iso 4).2]
  have he2 : p < w 2 + w 4 := by linarith [(iso 8).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  exfalso
  linarith [(iso 2).2, light 4]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 3+w 4 := by linarith [hw 0, hw 7, hw 8]
  have hn5 : ¬ p < w 3+w 7 := by linarith [hw 0, hw 4, hw 8]
  have hn6 : ¬ p < w 3+w 8 := by linarith [hw 0, hw 4, hw 7]
  have hn7 : ¬ p < w 4+w 7 := by linarith [hw 0, hw 3, hw 8]
  have hn8 : ¬ p < w 4+w 8 := by linarith [hw 0, hw 3, hw 7]
  have hn9 : ¬ p < w 7+w 8 := by linarith [hw 0, hw 3, hw 4]
  have he0 : p < w 5 + w 6 := by linarith [(iso 2).2]
  have he1 : p < w 2 + w 6 := by linarith [(iso 5).2]
  have he2 : p < w 2 + w 5 := by linarith [(iso 6).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 3+w 4 := by linarith [hw 0, hw 6, hw 8]
  have hn5 : ¬ p < w 3+w 6 := by linarith [hw 0, hw 4, hw 8]
  have hn6 : ¬ p < w 3+w 8 := by linarith [hw 0, hw 4, hw 6]
  have hn7 : ¬ p < w 4+w 6 := by linarith [hw 0, hw 3, hw 8]
  have hn8 : ¬ p < w 4+w 8 := by linarith [hw 0, hw 3, hw 6]
  have hn9 : ¬ p < w 6+w 8 := by linarith [hw 0, hw 3, hw 4]
  have he0 : p < w 5 + w 7 := by linarith [(iso 2).2]
  have he1 : p < w 2 + w 7 := by linarith [(iso 5).2]
  have he2 : p < w 2 + w 5 := by linarith [(iso 7).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  have hn4 : ¬ p < w 3+w 4 := by linarith [hw 0, hw 6, hw 7]
  have hn5 : ¬ p < w 3+w 6 := by linarith [hw 0, hw 4, hw 7]
  have hn6 : ¬ p < w 3+w 7 := by linarith [hw 0, hw 4, hw 6]
  have hn7 : ¬ p < w 4+w 6 := by linarith [hw 0, hw 3, hw 7]
  have hn8 : ¬ p < w 4+w 7 := by linarith [hw 0, hw 3, hw 6]
  have hn9 : ¬ p < w 6+w 7 := by linarith [hw 0, hw 3, hw 4]
  have he0 : p < w 5 + w 8 := by linarith [(iso 2).2]
  have he1 : p < w 2 + w 8 := by linarith [(iso 5).2]
  have he2 : p < w 2 + w 5 := by linarith [(iso 8).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  exfalso
  linarith [(iso 2).2, light 5]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 3+w 4 := by linarith [hw 0, hw 5, hw 8]
  have hn5 : ¬ p < w 3+w 5 := by linarith [hw 0, hw 4, hw 8]
  have hn6 : ¬ p < w 3+w 8 := by linarith [hw 0, hw 4, hw 5]
  have hn7 : ¬ p < w 4+w 5 := by linarith [hw 0, hw 3, hw 8]
  have hn8 : ¬ p < w 4+w 8 := by linarith [hw 0, hw 3, hw 5]
  have hn9 : ¬ p < w 5+w 8 := by linarith [hw 0, hw 3, hw 4]
  have he0 : p < w 6 + w 7 := by linarith [(iso 2).2]
  have he1 : p < w 2 + w 7 := by linarith [(iso 6).2]
  have he2 : p < w 2 + w 6 := by linarith [(iso 7).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  have hn4 : ¬ p < w 3+w 4 := by linarith [hw 0, hw 5, hw 7]
  have hn5 : ¬ p < w 3+w 5 := by linarith [hw 0, hw 4, hw 7]
  have hn6 : ¬ p < w 3+w 7 := by linarith [hw 0, hw 4, hw 5]
  have hn7 : ¬ p < w 4+w 5 := by linarith [hw 0, hw 3, hw 7]
  have hn8 : ¬ p < w 4+w 7 := by linarith [hw 0, hw 3, hw 5]
  have hn9 : ¬ p < w 5+w 7 := by linarith [hw 0, hw 3, hw 4]
  have he0 : p < w 6 + w 8 := by linarith [(iso 2).2]
  have he1 : p < w 2 + w 8 := by linarith [(iso 6).2]
  have he2 : p < w 2 + w 6 := by linarith [(iso 8).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  exfalso
  linarith [(iso 2).2, light 6]
 ·
  have hn4 : ¬ p < w 3+w 4 := by linarith [hw 0, hw 5, hw 6]
  have hn5 : ¬ p < w 3+w 5 := by linarith [hw 0, hw 4, hw 6]
  have hn6 : ¬ p < w 3+w 6 := by linarith [hw 0, hw 4, hw 5]
  have hn7 : ¬ p < w 4+w 5 := by linarith [hw 0, hw 3, hw 6]
  have hn8 : ¬ p < w 4+w 6 := by linarith [hw 0, hw 3, hw 5]
  have hn9 : ¬ p < w 5+w 6 := by linarith [hw 0, hw 3, hw 4]
  have he0 : p < w 7 + w 8 := by linarith [(iso 2).2]
  have he1 : p < w 2 + w 8 := by linarith [(iso 7).2]
  have he2 : p < w 2 + w 7 := by linarith [(iso 8).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  exfalso
  linarith [(iso 2).2, light 7]
 ·
  exfalso
  linarith [(iso 2).2, light 8]
 ·
  exfalso
  linarith [light 1, light 2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 2+w 6 := by linarith [hw 0, hw 7, hw 8]
  have hn5 : ¬ p < w 2+w 7 := by linarith [hw 0, hw 6, hw 8]
  have hn6 : ¬ p < w 2+w 8 := by linarith [hw 0, hw 6, hw 7]
  have hn7 : ¬ p < w 6+w 7 := by linarith [hw 0, hw 2, hw 8]
  have hn8 : ¬ p < w 6+w 8 := by linarith [hw 0, hw 2, hw 7]
  have hn9 : ¬ p < w 7+w 8 := by linarith [hw 0, hw 2, hw 6]
  have he0 : p < w 4 + w 5 := by linarith [(iso 3).2]
  have he1 : p < w 3 + w 5 := by linarith [(iso 4).2]
  have he2 : p < w 3 + w 4 := by linarith [(iso 5).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 2+w 5 := by linarith [hw 0, hw 7, hw 8]
  have hn5 : ¬ p < w 2+w 7 := by linarith [hw 0, hw 5, hw 8]
  have hn6 : ¬ p < w 2+w 8 := by linarith [hw 0, hw 5, hw 7]
  have hn7 : ¬ p < w 5+w 7 := by linarith [hw 0, hw 2, hw 8]
  have hn8 : ¬ p < w 5+w 8 := by linarith [hw 0, hw 2, hw 7]
  have hn9 : ¬ p < w 7+w 8 := by linarith [hw 0, hw 2, hw 5]
  have he0 : p < w 4 + w 6 := by linarith [(iso 3).2]
  have he1 : p < w 3 + w 6 := by linarith [(iso 4).2]
  have he2 : p < w 3 + w 4 := by linarith [(iso 6).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 2+w 5 := by linarith [hw 0, hw 6, hw 8]
  have hn5 : ¬ p < w 2+w 6 := by linarith [hw 0, hw 5, hw 8]
  have hn6 : ¬ p < w 2+w 8 := by linarith [hw 0, hw 5, hw 6]
  have hn7 : ¬ p < w 5+w 6 := by linarith [hw 0, hw 2, hw 8]
  have hn8 : ¬ p < w 5+w 8 := by linarith [hw 0, hw 2, hw 6]
  have hn9 : ¬ p < w 6+w 8 := by linarith [hw 0, hw 2, hw 5]
  have he0 : p < w 4 + w 7 := by linarith [(iso 3).2]
  have he1 : p < w 3 + w 7 := by linarith [(iso 4).2]
  have he2 : p < w 3 + w 4 := by linarith [(iso 7).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  have hn4 : ¬ p < w 2+w 5 := by linarith [hw 0, hw 6, hw 7]
  have hn5 : ¬ p < w 2+w 6 := by linarith [hw 0, hw 5, hw 7]
  have hn6 : ¬ p < w 2+w 7 := by linarith [hw 0, hw 5, hw 6]
  have hn7 : ¬ p < w 5+w 6 := by linarith [hw 0, hw 2, hw 7]
  have hn8 : ¬ p < w 5+w 7 := by linarith [hw 0, hw 2, hw 6]
  have hn9 : ¬ p < w 6+w 7 := by linarith [hw 0, hw 2, hw 5]
  have he0 : p < w 4 + w 8 := by linarith [(iso 3).2]
  have he1 : p < w 3 + w 8 := by linarith [(iso 4).2]
  have he2 : p < w 3 + w 4 := by linarith [(iso 8).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  exfalso
  linarith [(iso 3).2, light 4]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 2+w 4 := by linarith [hw 0, hw 7, hw 8]
  have hn5 : ¬ p < w 2+w 7 := by linarith [hw 0, hw 4, hw 8]
  have hn6 : ¬ p < w 2+w 8 := by linarith [hw 0, hw 4, hw 7]
  have hn7 : ¬ p < w 4+w 7 := by linarith [hw 0, hw 2, hw 8]
  have hn8 : ¬ p < w 4+w 8 := by linarith [hw 0, hw 2, hw 7]
  have hn9 : ¬ p < w 7+w 8 := by linarith [hw 0, hw 2, hw 4]
  have he0 : p < w 5 + w 6 := by linarith [(iso 3).2]
  have he1 : p < w 3 + w 6 := by linarith [(iso 5).2]
  have he2 : p < w 3 + w 5 := by linarith [(iso 6).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 2+w 4 := by linarith [hw 0, hw 6, hw 8]
  have hn5 : ¬ p < w 2+w 6 := by linarith [hw 0, hw 4, hw 8]
  have hn6 : ¬ p < w 2+w 8 := by linarith [hw 0, hw 4, hw 6]
  have hn7 : ¬ p < w 4+w 6 := by linarith [hw 0, hw 2, hw 8]
  have hn8 : ¬ p < w 4+w 8 := by linarith [hw 0, hw 2, hw 6]
  have hn9 : ¬ p < w 6+w 8 := by linarith [hw 0, hw 2, hw 4]
  have he0 : p < w 5 + w 7 := by linarith [(iso 3).2]
  have he1 : p < w 3 + w 7 := by linarith [(iso 5).2]
  have he2 : p < w 3 + w 5 := by linarith [(iso 7).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  have hn4 : ¬ p < w 2+w 4 := by linarith [hw 0, hw 6, hw 7]
  have hn5 : ¬ p < w 2+w 6 := by linarith [hw 0, hw 4, hw 7]
  have hn6 : ¬ p < w 2+w 7 := by linarith [hw 0, hw 4, hw 6]
  have hn7 : ¬ p < w 4+w 6 := by linarith [hw 0, hw 2, hw 7]
  have hn8 : ¬ p < w 4+w 7 := by linarith [hw 0, hw 2, hw 6]
  have hn9 : ¬ p < w 6+w 7 := by linarith [hw 0, hw 2, hw 4]
  have he0 : p < w 5 + w 8 := by linarith [(iso 3).2]
  have he1 : p < w 3 + w 8 := by linarith [(iso 5).2]
  have he2 : p < w 3 + w 5 := by linarith [(iso 8).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  exfalso
  linarith [(iso 3).2, light 5]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 2+w 4 := by linarith [hw 0, hw 5, hw 8]
  have hn5 : ¬ p < w 2+w 5 := by linarith [hw 0, hw 4, hw 8]
  have hn6 : ¬ p < w 2+w 8 := by linarith [hw 0, hw 4, hw 5]
  have hn7 : ¬ p < w 4+w 5 := by linarith [hw 0, hw 2, hw 8]
  have hn8 : ¬ p < w 4+w 8 := by linarith [hw 0, hw 2, hw 5]
  have hn9 : ¬ p < w 5+w 8 := by linarith [hw 0, hw 2, hw 4]
  have he0 : p < w 6 + w 7 := by linarith [(iso 3).2]
  have he1 : p < w 3 + w 7 := by linarith [(iso 6).2]
  have he2 : p < w 3 + w 6 := by linarith [(iso 7).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  have hn4 : ¬ p < w 2+w 4 := by linarith [hw 0, hw 5, hw 7]
  have hn5 : ¬ p < w 2+w 5 := by linarith [hw 0, hw 4, hw 7]
  have hn6 : ¬ p < w 2+w 7 := by linarith [hw 0, hw 4, hw 5]
  have hn7 : ¬ p < w 4+w 5 := by linarith [hw 0, hw 2, hw 7]
  have hn8 : ¬ p < w 4+w 7 := by linarith [hw 0, hw 2, hw 5]
  have hn9 : ¬ p < w 5+w 7 := by linarith [hw 0, hw 2, hw 4]
  have he0 : p < w 6 + w 8 := by linarith [(iso 3).2]
  have he1 : p < w 3 + w 8 := by linarith [(iso 6).2]
  have he2 : p < w 3 + w 6 := by linarith [(iso 8).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  exfalso
  linarith [(iso 3).2, light 6]
 ·
  have hn4 : ¬ p < w 2+w 4 := by linarith [hw 0, hw 5, hw 6]
  have hn5 : ¬ p < w 2+w 5 := by linarith [hw 0, hw 4, hw 6]
  have hn6 : ¬ p < w 2+w 6 := by linarith [hw 0, hw 4, hw 5]
  have hn7 : ¬ p < w 4+w 5 := by linarith [hw 0, hw 2, hw 6]
  have hn8 : ¬ p < w 4+w 6 := by linarith [hw 0, hw 2, hw 5]
  have hn9 : ¬ p < w 5+w 6 := by linarith [hw 0, hw 2, hw 4]
  have he0 : p < w 7 + w 8 := by linarith [(iso 3).2]
  have he1 : p < w 3 + w 8 := by linarith [(iso 7).2]
  have he2 : p < w 3 + w 7 := by linarith [(iso 8).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  exfalso
  linarith [(iso 3).2, light 7]
 ·
  exfalso
  linarith [(iso 3).2, light 8]
 ·
  exfalso
  linarith [light 1, light 3]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 2+w 3 := by linarith [hw 0, hw 7, hw 8]
  have hn5 : ¬ p < w 2+w 7 := by linarith [hw 0, hw 3, hw 8]
  have hn6 : ¬ p < w 2+w 8 := by linarith [hw 0, hw 3, hw 7]
  have hn7 : ¬ p < w 3+w 7 := by linarith [hw 0, hw 2, hw 8]
  have hn8 : ¬ p < w 3+w 8 := by linarith [hw 0, hw 2, hw 7]
  have hn9 : ¬ p < w 7+w 8 := by linarith [hw 0, hw 2, hw 3]
  have he0 : p < w 5 + w 6 := by linarith [(iso 4).2]
  have he1 : p < w 4 + w 6 := by linarith [(iso 5).2]
  have he2 : p < w 4 + w 5 := by linarith [(iso 6).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 2+w 3 := by linarith [hw 0, hw 6, hw 8]
  have hn5 : ¬ p < w 2+w 6 := by linarith [hw 0, hw 3, hw 8]
  have hn6 : ¬ p < w 2+w 8 := by linarith [hw 0, hw 3, hw 6]
  have hn7 : ¬ p < w 3+w 6 := by linarith [hw 0, hw 2, hw 8]
  have hn8 : ¬ p < w 3+w 8 := by linarith [hw 0, hw 2, hw 6]
  have hn9 : ¬ p < w 6+w 8 := by linarith [hw 0, hw 2, hw 3]
  have he0 : p < w 5 + w 7 := by linarith [(iso 4).2]
  have he1 : p < w 4 + w 7 := by linarith [(iso 5).2]
  have he2 : p < w 4 + w 5 := by linarith [(iso 7).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  have hn4 : ¬ p < w 2+w 3 := by linarith [hw 0, hw 6, hw 7]
  have hn5 : ¬ p < w 2+w 6 := by linarith [hw 0, hw 3, hw 7]
  have hn6 : ¬ p < w 2+w 7 := by linarith [hw 0, hw 3, hw 6]
  have hn7 : ¬ p < w 3+w 6 := by linarith [hw 0, hw 2, hw 7]
  have hn8 : ¬ p < w 3+w 7 := by linarith [hw 0, hw 2, hw 6]
  have hn9 : ¬ p < w 6+w 7 := by linarith [hw 0, hw 2, hw 3]
  have he0 : p < w 5 + w 8 := by linarith [(iso 4).2]
  have he1 : p < w 4 + w 8 := by linarith [(iso 5).2]
  have he2 : p < w 4 + w 5 := by linarith [(iso 8).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  exfalso
  linarith [(iso 4).2, light 5]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 2+w 3 := by linarith [hw 0, hw 5, hw 8]
  have hn5 : ¬ p < w 2+w 5 := by linarith [hw 0, hw 3, hw 8]
  have hn6 : ¬ p < w 2+w 8 := by linarith [hw 0, hw 3, hw 5]
  have hn7 : ¬ p < w 3+w 5 := by linarith [hw 0, hw 2, hw 8]
  have hn8 : ¬ p < w 3+w 8 := by linarith [hw 0, hw 2, hw 5]
  have hn9 : ¬ p < w 5+w 8 := by linarith [hw 0, hw 2, hw 3]
  have he0 : p < w 6 + w 7 := by linarith [(iso 4).2]
  have he1 : p < w 4 + w 7 := by linarith [(iso 6).2]
  have he2 : p < w 4 + w 6 := by linarith [(iso 7).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  have hn4 : ¬ p < w 2+w 3 := by linarith [hw 0, hw 5, hw 7]
  have hn5 : ¬ p < w 2+w 5 := by linarith [hw 0, hw 3, hw 7]
  have hn6 : ¬ p < w 2+w 7 := by linarith [hw 0, hw 3, hw 5]
  have hn7 : ¬ p < w 3+w 5 := by linarith [hw 0, hw 2, hw 7]
  have hn8 : ¬ p < w 3+w 7 := by linarith [hw 0, hw 2, hw 5]
  have hn9 : ¬ p < w 5+w 7 := by linarith [hw 0, hw 2, hw 3]
  have he0 : p < w 6 + w 8 := by linarith [(iso 4).2]
  have he1 : p < w 4 + w 8 := by linarith [(iso 6).2]
  have he2 : p < w 4 + w 6 := by linarith [(iso 8).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  exfalso
  linarith [(iso 4).2, light 6]
 ·
  have hn4 : ¬ p < w 2+w 3 := by linarith [hw 0, hw 5, hw 6]
  have hn5 : ¬ p < w 2+w 5 := by linarith [hw 0, hw 3, hw 6]
  have hn6 : ¬ p < w 2+w 6 := by linarith [hw 0, hw 3, hw 5]
  have hn7 : ¬ p < w 3+w 5 := by linarith [hw 0, hw 2, hw 6]
  have hn8 : ¬ p < w 3+w 6 := by linarith [hw 0, hw 2, hw 5]
  have hn9 : ¬ p < w 5+w 6 := by linarith [hw 0, hw 2, hw 3]
  have he0 : p < w 7 + w 8 := by linarith [(iso 4).2]
  have he1 : p < w 4 + w 8 := by linarith [(iso 7).2]
  have he2 : p < w 4 + w 7 := by linarith [(iso 8).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  exfalso
  linarith [(iso 4).2, light 7]
 ·
  exfalso
  linarith [(iso 4).2, light 8]
 ·
  exfalso
  linarith [light 1, light 4]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn4 : ¬ p < w 2+w 3 := by linarith [hw 0, hw 4, hw 8]
  have hn5 : ¬ p < w 2+w 4 := by linarith [hw 0, hw 3, hw 8]
  have hn6 : ¬ p < w 2+w 8 := by linarith [hw 0, hw 3, hw 4]
  have hn7 : ¬ p < w 3+w 4 := by linarith [hw 0, hw 2, hw 8]
  have hn8 : ¬ p < w 3+w 8 := by linarith [hw 0, hw 2, hw 4]
  have hn9 : ¬ p < w 4+w 8 := by linarith [hw 0, hw 2, hw 3]
  have he0 : p < w 6 + w 7 := by linarith [(iso 5).2]
  have he1 : p < w 5 + w 7 := by linarith [(iso 6).2]
  have he2 : p < w 5 + w 6 := by linarith [(iso 7).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  have hn4 : ¬ p < w 2+w 3 := by linarith [hw 0, hw 4, hw 7]
  have hn5 : ¬ p < w 2+w 4 := by linarith [hw 0, hw 3, hw 7]
  have hn6 : ¬ p < w 2+w 7 := by linarith [hw 0, hw 3, hw 4]
  have hn7 : ¬ p < w 3+w 4 := by linarith [hw 0, hw 2, hw 7]
  have hn8 : ¬ p < w 3+w 7 := by linarith [hw 0, hw 2, hw 4]
  have hn9 : ¬ p < w 4+w 7 := by linarith [hw 0, hw 2, hw 3]
  have he0 : p < w 6 + w 8 := by linarith [(iso 5).2]
  have he1 : p < w 5 + w 8 := by linarith [(iso 6).2]
  have he2 : p < w 5 + w 6 := by linarith [(iso 8).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  exfalso
  linarith [(iso 5).2, light 6]
 ·
  have hn4 : ¬ p < w 2+w 3 := by linarith [hw 0, hw 4, hw 6]
  have hn5 : ¬ p < w 2+w 4 := by linarith [hw 0, hw 3, hw 6]
  have hn6 : ¬ p < w 2+w 6 := by linarith [hw 0, hw 3, hw 4]
  have hn7 : ¬ p < w 3+w 4 := by linarith [hw 0, hw 2, hw 6]
  have hn8 : ¬ p < w 3+w 6 := by linarith [hw 0, hw 2, hw 4]
  have hn9 : ¬ p < w 4+w 6 := by linarith [hw 0, hw 2, hw 3]
  have he0 : p < w 7 + w 8 := by linarith [(iso 5).2]
  have he1 : p < w 5 + w 8 := by linarith [(iso 7).2]
  have he2 : p < w 5 + w 7 := by linarith [(iso 8).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  exfalso
  linarith [(iso 5).2, light 7]
 ·
  exfalso
  linarith [(iso 5).2, light 8]
 ·
  exfalso
  linarith [light 1, light 5]
 ·
  have hn4 : ¬ p < w 2+w 3 := by linarith [hw 0, hw 4, hw 5]
  have hn5 : ¬ p < w 2+w 4 := by linarith [hw 0, hw 3, hw 5]
  have hn6 : ¬ p < w 2+w 5 := by linarith [hw 0, hw 3, hw 4]
  have hn7 : ¬ p < w 3+w 4 := by linarith [hw 0, hw 2, hw 5]
  have hn8 : ¬ p < w 3+w 5 := by linarith [hw 0, hw 2, hw 4]
  have hn9 : ¬ p < w 4+w 5 := by linarith [hw 0, hw 2, hw 3]
  have he0 : p < w 7 + w 8 := by linarith [(iso 6).2]
  have he1 : p < w 6 + w 8 := by linarith [(iso 7).2]
  have he2 : p < w 6 + w 7 := by linarith [(iso 8).2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn4, hn5, hn6, hn7, hn8, hn9, he0, he1, he2]
 ·
  exfalso
  linarith [(iso 6).2, light 7]
 ·
  exfalso
  linarith [(iso 6).2, light 8]
 ·
  exfalso
  linarith [light 1, light 6]
 ·
  exfalso
  linarith [(iso 7).2, light 8]
 ·
  exfalso
  linarith [light 1, light 7]
 ·
  exfalso
  linarith [light 1, light 8]
 ·
  exfalso
  linarith [light 1]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn7 : ¬ p < w 6+w 7 := by linarith [hw 0, hw 1, hw 8]
  have hn8 : ¬ p < w 6+w 8 := by linarith [hw 0, hw 1, hw 7]
  have hn9 : ¬ p < w 7+w 8 := by linarith [hw 0, hw 1, hw 6]
  have he0 : p < w 2 + w 3 ∨ p < w 4 + w 5 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 2 + w 4 ∨ p < w 3 + w 5 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 2 + w 5 ∨ p < w 3 + w 4 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn7 : ¬ p < w 5+w 7 := by linarith [hw 0, hw 1, hw 8]
  have hn8 : ¬ p < w 5+w 8 := by linarith [hw 0, hw 1, hw 7]
  have hn9 : ¬ p < w 7+w 8 := by linarith [hw 0, hw 1, hw 5]
  have he0 : p < w 2 + w 3 ∨ p < w 4 + w 6 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 2 + w 4 ∨ p < w 3 + w 6 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 2 + w 6 ∨ p < w 3 + w 4 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn7 : ¬ p < w 5+w 6 := by linarith [hw 0, hw 1, hw 8]
  have hn8 : ¬ p < w 5+w 8 := by linarith [hw 0, hw 1, hw 6]
  have hn9 : ¬ p < w 6+w 8 := by linarith [hw 0, hw 1, hw 5]
  have he0 : p < w 2 + w 3 ∨ p < w 4 + w 7 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 2 + w 4 ∨ p < w 3 + w 7 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 2 + w 7 ∨ p < w 3 + w 4 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  have hn7 : ¬ p < w 5+w 6 := by linarith [hw 0, hw 1, hw 7]
  have hn8 : ¬ p < w 5+w 7 := by linarith [hw 0, hw 1, hw 6]
  have hn9 : ¬ p < w 6+w 7 := by linarith [hw 0, hw 1, hw 5]
  have he0 : p < w 2 + w 3 ∨ p < w 4 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 2 + w 4 ∨ p < w 3 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 2 + w 8 ∨ p < w 3 + w 4 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  have he0 : p < w 2+w 3 := by linarith [light 4]
  have he1 : p < w 2+w 4 := by linarith [light 3]
  have he2 : p < w 3+w 4 := by linarith [light 2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn7 : ¬ p < w 4+w 7 := by linarith [hw 0, hw 1, hw 8]
  have hn8 : ¬ p < w 4+w 8 := by linarith [hw 0, hw 1, hw 7]
  have hn9 : ¬ p < w 7+w 8 := by linarith [hw 0, hw 1, hw 4]
  have he0 : p < w 2 + w 3 ∨ p < w 5 + w 6 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 2 + w 5 ∨ p < w 3 + w 6 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 2 + w 6 ∨ p < w 3 + w 5 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn7 : ¬ p < w 4+w 6 := by linarith [hw 0, hw 1, hw 8]
  have hn8 : ¬ p < w 4+w 8 := by linarith [hw 0, hw 1, hw 6]
  have hn9 : ¬ p < w 6+w 8 := by linarith [hw 0, hw 1, hw 4]
  have he0 : p < w 2 + w 3 ∨ p < w 5 + w 7 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 2 + w 5 ∨ p < w 3 + w 7 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 2 + w 7 ∨ p < w 3 + w 5 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  have hn7 : ¬ p < w 4+w 6 := by linarith [hw 0, hw 1, hw 7]
  have hn8 : ¬ p < w 4+w 7 := by linarith [hw 0, hw 1, hw 6]
  have hn9 : ¬ p < w 6+w 7 := by linarith [hw 0, hw 1, hw 4]
  have he0 : p < w 2 + w 3 ∨ p < w 5 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 2 + w 5 ∨ p < w 3 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 2 + w 8 ∨ p < w 3 + w 5 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  have he0 : p < w 2+w 3 := by linarith [light 5]
  have he1 : p < w 2+w 5 := by linarith [light 3]
  have he2 : p < w 3+w 5 := by linarith [light 2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn7 : ¬ p < w 4+w 5 := by linarith [hw 0, hw 1, hw 8]
  have hn8 : ¬ p < w 4+w 8 := by linarith [hw 0, hw 1, hw 5]
  have hn9 : ¬ p < w 5+w 8 := by linarith [hw 0, hw 1, hw 4]
  have he0 : p < w 2 + w 3 ∨ p < w 6 + w 7 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 2 + w 6 ∨ p < w 3 + w 7 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 2 + w 7 ∨ p < w 3 + w 6 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  have hn7 : ¬ p < w 4+w 5 := by linarith [hw 0, hw 1, hw 7]
  have hn8 : ¬ p < w 4+w 7 := by linarith [hw 0, hw 1, hw 5]
  have hn9 : ¬ p < w 5+w 7 := by linarith [hw 0, hw 1, hw 4]
  have he0 : p < w 2 + w 3 ∨ p < w 6 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 2 + w 6 ∨ p < w 3 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 2 + w 8 ∨ p < w 3 + w 6 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  have he0 : p < w 2+w 3 := by linarith [light 6]
  have he1 : p < w 2+w 6 := by linarith [light 3]
  have he2 : p < w 3+w 6 := by linarith [light 2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  have hn7 : ¬ p < w 4+w 5 := by linarith [hw 0, hw 1, hw 6]
  have hn8 : ¬ p < w 4+w 6 := by linarith [hw 0, hw 1, hw 5]
  have hn9 : ¬ p < w 5+w 6 := by linarith [hw 0, hw 1, hw 4]
  have he0 : p < w 2 + w 3 ∨ p < w 7 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 2 + w 7 ∨ p < w 3 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 2 + w 8 ∨ p < w 3 + w 7 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  have he0 : p < w 2+w 3 := by linarith [light 7]
  have he1 : p < w 2+w 7 := by linarith [light 3]
  have he2 : p < w 3+w 7 := by linarith [light 2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  have he0 : p < w 2+w 3 := by linarith [light 8]
  have he1 : p < w 2+w 8 := by linarith [light 3]
  have he2 : p < w 3+w 8 := by linarith [light 2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  exfalso
  linarith [light 2, light 3]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn7 : ¬ p < w 3+w 7 := by linarith [hw 0, hw 1, hw 8]
  have hn8 : ¬ p < w 3+w 8 := by linarith [hw 0, hw 1, hw 7]
  have hn9 : ¬ p < w 7+w 8 := by linarith [hw 0, hw 1, hw 3]
  have he0 : p < w 2 + w 4 ∨ p < w 5 + w 6 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 2 + w 5 ∨ p < w 4 + w 6 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 2 + w 6 ∨ p < w 4 + w 5 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn7 : ¬ p < w 3+w 6 := by linarith [hw 0, hw 1, hw 8]
  have hn8 : ¬ p < w 3+w 8 := by linarith [hw 0, hw 1, hw 6]
  have hn9 : ¬ p < w 6+w 8 := by linarith [hw 0, hw 1, hw 3]
  have he0 : p < w 2 + w 4 ∨ p < w 5 + w 7 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 2 + w 5 ∨ p < w 4 + w 7 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 2 + w 7 ∨ p < w 4 + w 5 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  have hn7 : ¬ p < w 3+w 6 := by linarith [hw 0, hw 1, hw 7]
  have hn8 : ¬ p < w 3+w 7 := by linarith [hw 0, hw 1, hw 6]
  have hn9 : ¬ p < w 6+w 7 := by linarith [hw 0, hw 1, hw 3]
  have he0 : p < w 2 + w 4 ∨ p < w 5 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 2 + w 5 ∨ p < w 4 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 2 + w 8 ∨ p < w 4 + w 5 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  have he0 : p < w 2+w 4 := by linarith [light 5]
  have he1 : p < w 2+w 5 := by linarith [light 4]
  have he2 : p < w 4+w 5 := by linarith [light 2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn7 : ¬ p < w 3+w 5 := by linarith [hw 0, hw 1, hw 8]
  have hn8 : ¬ p < w 3+w 8 := by linarith [hw 0, hw 1, hw 5]
  have hn9 : ¬ p < w 5+w 8 := by linarith [hw 0, hw 1, hw 3]
  have he0 : p < w 2 + w 4 ∨ p < w 6 + w 7 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 2 + w 6 ∨ p < w 4 + w 7 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 2 + w 7 ∨ p < w 4 + w 6 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  have hn7 : ¬ p < w 3+w 5 := by linarith [hw 0, hw 1, hw 7]
  have hn8 : ¬ p < w 3+w 7 := by linarith [hw 0, hw 1, hw 5]
  have hn9 : ¬ p < w 5+w 7 := by linarith [hw 0, hw 1, hw 3]
  have he0 : p < w 2 + w 4 ∨ p < w 6 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 2 + w 6 ∨ p < w 4 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 2 + w 8 ∨ p < w 4 + w 6 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  have he0 : p < w 2+w 4 := by linarith [light 6]
  have he1 : p < w 2+w 6 := by linarith [light 4]
  have he2 : p < w 4+w 6 := by linarith [light 2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  have hn7 : ¬ p < w 3+w 5 := by linarith [hw 0, hw 1, hw 6]
  have hn8 : ¬ p < w 3+w 6 := by linarith [hw 0, hw 1, hw 5]
  have hn9 : ¬ p < w 5+w 6 := by linarith [hw 0, hw 1, hw 3]
  have he0 : p < w 2 + w 4 ∨ p < w 7 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 2 + w 7 ∨ p < w 4 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 2 + w 8 ∨ p < w 4 + w 7 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  have he0 : p < w 2+w 4 := by linarith [light 7]
  have he1 : p < w 2+w 7 := by linarith [light 4]
  have he2 : p < w 4+w 7 := by linarith [light 2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  have he0 : p < w 2+w 4 := by linarith [light 8]
  have he1 : p < w 2+w 8 := by linarith [light 4]
  have he2 : p < w 4+w 8 := by linarith [light 2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  exfalso
  linarith [light 2, light 4]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn7 : ¬ p < w 3+w 4 := by linarith [hw 0, hw 1, hw 8]
  have hn8 : ¬ p < w 3+w 8 := by linarith [hw 0, hw 1, hw 4]
  have hn9 : ¬ p < w 4+w 8 := by linarith [hw 0, hw 1, hw 3]
  have he0 : p < w 2 + w 5 ∨ p < w 6 + w 7 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 2 + w 6 ∨ p < w 5 + w 7 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 2 + w 7 ∨ p < w 5 + w 6 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  have hn7 : ¬ p < w 3+w 4 := by linarith [hw 0, hw 1, hw 7]
  have hn8 : ¬ p < w 3+w 7 := by linarith [hw 0, hw 1, hw 4]
  have hn9 : ¬ p < w 4+w 7 := by linarith [hw 0, hw 1, hw 3]
  have he0 : p < w 2 + w 5 ∨ p < w 6 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 2 + w 6 ∨ p < w 5 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 2 + w 8 ∨ p < w 5 + w 6 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  have he0 : p < w 2+w 5 := by linarith [light 6]
  have he1 : p < w 2+w 6 := by linarith [light 5]
  have he2 : p < w 5+w 6 := by linarith [light 2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  have hn7 : ¬ p < w 3+w 4 := by linarith [hw 0, hw 1, hw 6]
  have hn8 : ¬ p < w 3+w 6 := by linarith [hw 0, hw 1, hw 4]
  have hn9 : ¬ p < w 4+w 6 := by linarith [hw 0, hw 1, hw 3]
  have he0 : p < w 2 + w 5 ∨ p < w 7 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 2 + w 7 ∨ p < w 5 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 2 + w 8 ∨ p < w 5 + w 7 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  have he0 : p < w 2+w 5 := by linarith [light 7]
  have he1 : p < w 2+w 7 := by linarith [light 5]
  have he2 : p < w 5+w 7 := by linarith [light 2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  have he0 : p < w 2+w 5 := by linarith [light 8]
  have he1 : p < w 2+w 8 := by linarith [light 5]
  have he2 : p < w 5+w 8 := by linarith [light 2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  exfalso
  linarith [light 2, light 5]
 ·
  have hn7 : ¬ p < w 3+w 4 := by linarith [hw 0, hw 1, hw 5]
  have hn8 : ¬ p < w 3+w 5 := by linarith [hw 0, hw 1, hw 4]
  have hn9 : ¬ p < w 4+w 5 := by linarith [hw 0, hw 1, hw 3]
  have he0 : p < w 2 + w 6 ∨ p < w 7 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 2 + w 7 ∨ p < w 6 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 2 + w 8 ∨ p < w 6 + w 7 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  have he0 : p < w 2+w 6 := by linarith [light 7]
  have he1 : p < w 2+w 7 := by linarith [light 6]
  have he2 : p < w 6+w 7 := by linarith [light 2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  have he0 : p < w 2+w 6 := by linarith [light 8]
  have he1 : p < w 2+w 8 := by linarith [light 6]
  have he2 : p < w 6+w 8 := by linarith [light 2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  exfalso
  linarith [light 2, light 6]
 ·
  have he0 : p < w 2+w 7 := by linarith [light 8]
  have he1 : p < w 2+w 8 := by linarith [light 7]
  have he2 : p < w 7+w 8 := by linarith [light 2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  exfalso
  linarith [light 2, light 7]
 ·
  exfalso
  linarith [light 2, light 8]
 ·
  exfalso
  linarith [light 2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn7 : ¬ p < w 2+w 7 := by linarith [hw 0, hw 1, hw 8]
  have hn8 : ¬ p < w 2+w 8 := by linarith [hw 0, hw 1, hw 7]
  have hn9 : ¬ p < w 7+w 8 := by linarith [hw 0, hw 1, hw 2]
  have he0 : p < w 3 + w 4 ∨ p < w 5 + w 6 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 3 + w 5 ∨ p < w 4 + w 6 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 3 + w 6 ∨ p < w 4 + w 5 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn7 : ¬ p < w 2+w 6 := by linarith [hw 0, hw 1, hw 8]
  have hn8 : ¬ p < w 2+w 8 := by linarith [hw 0, hw 1, hw 6]
  have hn9 : ¬ p < w 6+w 8 := by linarith [hw 0, hw 1, hw 2]
  have he0 : p < w 3 + w 4 ∨ p < w 5 + w 7 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 3 + w 5 ∨ p < w 4 + w 7 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 3 + w 7 ∨ p < w 4 + w 5 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  have hn7 : ¬ p < w 2+w 6 := by linarith [hw 0, hw 1, hw 7]
  have hn8 : ¬ p < w 2+w 7 := by linarith [hw 0, hw 1, hw 6]
  have hn9 : ¬ p < w 6+w 7 := by linarith [hw 0, hw 1, hw 2]
  have he0 : p < w 3 + w 4 ∨ p < w 5 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 3 + w 5 ∨ p < w 4 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 3 + w 8 ∨ p < w 4 + w 5 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  have he0 : p < w 3+w 4 := by linarith [light 5]
  have he1 : p < w 3+w 5 := by linarith [light 4]
  have he2 : p < w 4+w 5 := by linarith [light 3]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn7 : ¬ p < w 2+w 5 := by linarith [hw 0, hw 1, hw 8]
  have hn8 : ¬ p < w 2+w 8 := by linarith [hw 0, hw 1, hw 5]
  have hn9 : ¬ p < w 5+w 8 := by linarith [hw 0, hw 1, hw 2]
  have he0 : p < w 3 + w 4 ∨ p < w 6 + w 7 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 3 + w 6 ∨ p < w 4 + w 7 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 3 + w 7 ∨ p < w 4 + w 6 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  have hn7 : ¬ p < w 2+w 5 := by linarith [hw 0, hw 1, hw 7]
  have hn8 : ¬ p < w 2+w 7 := by linarith [hw 0, hw 1, hw 5]
  have hn9 : ¬ p < w 5+w 7 := by linarith [hw 0, hw 1, hw 2]
  have he0 : p < w 3 + w 4 ∨ p < w 6 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 3 + w 6 ∨ p < w 4 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 3 + w 8 ∨ p < w 4 + w 6 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  have he0 : p < w 3+w 4 := by linarith [light 6]
  have he1 : p < w 3+w 6 := by linarith [light 4]
  have he2 : p < w 4+w 6 := by linarith [light 3]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  have hn7 : ¬ p < w 2+w 5 := by linarith [hw 0, hw 1, hw 6]
  have hn8 : ¬ p < w 2+w 6 := by linarith [hw 0, hw 1, hw 5]
  have hn9 : ¬ p < w 5+w 6 := by linarith [hw 0, hw 1, hw 2]
  have he0 : p < w 3 + w 4 ∨ p < w 7 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 3 + w 7 ∨ p < w 4 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 3 + w 8 ∨ p < w 4 + w 7 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  have he0 : p < w 3+w 4 := by linarith [light 7]
  have he1 : p < w 3+w 7 := by linarith [light 4]
  have he2 : p < w 4+w 7 := by linarith [light 3]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  have he0 : p < w 3+w 4 := by linarith [light 8]
  have he1 : p < w 3+w 8 := by linarith [light 4]
  have he2 : p < w 4+w 8 := by linarith [light 3]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  exfalso
  linarith [light 3, light 4]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn7 : ¬ p < w 2+w 4 := by linarith [hw 0, hw 1, hw 8]
  have hn8 : ¬ p < w 2+w 8 := by linarith [hw 0, hw 1, hw 4]
  have hn9 : ¬ p < w 4+w 8 := by linarith [hw 0, hw 1, hw 2]
  have he0 : p < w 3 + w 5 ∨ p < w 6 + w 7 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 3 + w 6 ∨ p < w 5 + w 7 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 3 + w 7 ∨ p < w 5 + w 6 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  have hn7 : ¬ p < w 2+w 4 := by linarith [hw 0, hw 1, hw 7]
  have hn8 : ¬ p < w 2+w 7 := by linarith [hw 0, hw 1, hw 4]
  have hn9 : ¬ p < w 4+w 7 := by linarith [hw 0, hw 1, hw 2]
  have he0 : p < w 3 + w 5 ∨ p < w 6 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 3 + w 6 ∨ p < w 5 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 3 + w 8 ∨ p < w 5 + w 6 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  have he0 : p < w 3+w 5 := by linarith [light 6]
  have he1 : p < w 3+w 6 := by linarith [light 5]
  have he2 : p < w 5+w 6 := by linarith [light 3]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  have hn7 : ¬ p < w 2+w 4 := by linarith [hw 0, hw 1, hw 6]
  have hn8 : ¬ p < w 2+w 6 := by linarith [hw 0, hw 1, hw 4]
  have hn9 : ¬ p < w 4+w 6 := by linarith [hw 0, hw 1, hw 2]
  have he0 : p < w 3 + w 5 ∨ p < w 7 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 3 + w 7 ∨ p < w 5 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 3 + w 8 ∨ p < w 5 + w 7 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  have he0 : p < w 3+w 5 := by linarith [light 7]
  have he1 : p < w 3+w 7 := by linarith [light 5]
  have he2 : p < w 5+w 7 := by linarith [light 3]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  have he0 : p < w 3+w 5 := by linarith [light 8]
  have he1 : p < w 3+w 8 := by linarith [light 5]
  have he2 : p < w 5+w 8 := by linarith [light 3]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  exfalso
  linarith [light 3, light 5]
 ·
  have hn7 : ¬ p < w 2+w 4 := by linarith [hw 0, hw 1, hw 5]
  have hn8 : ¬ p < w 2+w 5 := by linarith [hw 0, hw 1, hw 4]
  have hn9 : ¬ p < w 4+w 5 := by linarith [hw 0, hw 1, hw 2]
  have he0 : p < w 3 + w 6 ∨ p < w 7 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 3 + w 7 ∨ p < w 6 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 3 + w 8 ∨ p < w 6 + w 7 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  have he0 : p < w 3+w 6 := by linarith [light 7]
  have he1 : p < w 3+w 7 := by linarith [light 6]
  have he2 : p < w 6+w 7 := by linarith [light 3]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  have he0 : p < w 3+w 6 := by linarith [light 8]
  have he1 : p < w 3+w 8 := by linarith [light 6]
  have he2 : p < w 6+w 8 := by linarith [light 3]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  exfalso
  linarith [light 3, light 6]
 ·
  have he0 : p < w 3+w 7 := by linarith [light 8]
  have he1 : p < w 3+w 8 := by linarith [light 7]
  have he2 : p < w 7+w 8 := by linarith [light 3]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  exfalso
  linarith [light 3, light 7]
 ·
  exfalso
  linarith [light 3, light 8]
 ·
  exfalso
  linarith [light 3]
 ·
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, z, ss, add_assoc, losing]
 ·
  have hn7 : ¬ p < w 2+w 3 := by linarith [hw 0, hw 1, hw 8]
  have hn8 : ¬ p < w 2+w 8 := by linarith [hw 0, hw 1, hw 3]
  have hn9 : ¬ p < w 3+w 8 := by linarith [hw 0, hw 1, hw 2]
  have he0 : p < w 4 + w 5 ∨ p < w 6 + w 7 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 4 + w 6 ∨ p < w 5 + w 7 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 4 + w 7 ∨ p < w 5 + w 6 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  have hn7 : ¬ p < w 2+w 3 := by linarith [hw 0, hw 1, hw 7]
  have hn8 : ¬ p < w 2+w 7 := by linarith [hw 0, hw 1, hw 3]
  have hn9 : ¬ p < w 3+w 7 := by linarith [hw 0, hw 1, hw 2]
  have he0 : p < w 4 + w 5 ∨ p < w 6 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 4 + w 6 ∨ p < w 5 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 4 + w 8 ∨ p < w 5 + w 6 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  have he0 : p < w 4+w 5 := by linarith [light 6]
  have he1 : p < w 4+w 6 := by linarith [light 5]
  have he2 : p < w 5+w 6 := by linarith [light 4]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  have hn7 : ¬ p < w 2+w 3 := by linarith [hw 0, hw 1, hw 6]
  have hn8 : ¬ p < w 2+w 6 := by linarith [hw 0, hw 1, hw 3]
  have hn9 : ¬ p < w 3+w 6 := by linarith [hw 0, hw 1, hw 2]
  have he0 : p < w 4 + w 5 ∨ p < w 7 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 4 + w 7 ∨ p < w 5 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 4 + w 8 ∨ p < w 5 + w 7 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  have he0 : p < w 4+w 5 := by linarith [light 7]
  have he1 : p < w 4+w 7 := by linarith [light 5]
  have he2 : p < w 5+w 7 := by linarith [light 4]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  have he0 : p < w 4+w 5 := by linarith [light 8]
  have he1 : p < w 4+w 8 := by linarith [light 5]
  have he2 : p < w 5+w 8 := by linarith [light 4]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  exfalso
  linarith [light 4, light 5]
 ·
  have hn7 : ¬ p < w 2+w 3 := by linarith [hw 0, hw 1, hw 5]
  have hn8 : ¬ p < w 2+w 5 := by linarith [hw 0, hw 1, hw 3]
  have hn9 : ¬ p < w 3+w 5 := by linarith [hw 0, hw 1, hw 2]
  have he0 : p < w 4 + w 6 ∨ p < w 7 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 4 + w 7 ∨ p < w 6 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 4 + w 8 ∨ p < w 6 + w 7 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  have he0 : p < w 4+w 6 := by linarith [light 7]
  have he1 : p < w 4+w 7 := by linarith [light 6]
  have he2 : p < w 6+w 7 := by linarith [light 4]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  have he0 : p < w 4+w 6 := by linarith [light 8]
  have he1 : p < w 4+w 8 := by linarith [light 6]
  have he2 : p < w 6+w 8 := by linarith [light 4]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  exfalso
  linarith [light 4, light 6]
 ·
  have he0 : p < w 4+w 7 := by linarith [light 8]
  have he1 : p < w 4+w 8 := by linarith [light 7]
  have he2 : p < w 7+w 8 := by linarith [light 4]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  exfalso
  linarith [light 4, light 7]
 ·
  exfalso
  linarith [light 4, light 8]
 ·
  exfalso
  linarith [light 4]
 ·
  have hn7 : ¬ p < w 2+w 3 := by linarith [hw 0, hw 1, hw 4]
  have hn8 : ¬ p < w 2+w 4 := by linarith [hw 0, hw 1, hw 3]
  have hn9 : ¬ p < w 3+w 4 := by linarith [hw 0, hw 1, hw 2]
  have he0 : p < w 5 + w 6 ∨ p < w 7 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he1 : p < w 5 + w 7 ∨ p < w 6 + w 8 := by
   by_contra! h
   linarith [h.1,h.2]
  have he2 : p < w 5 + w 8 ∨ p < w 6 + w 7 := by
   by_contra! h
   linarith [h.1,h.2]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, Bool.or_eq_true, hn7, hn8, hn9, he0, he1, he2]
 ·
  have he0 : p < w 5+w 6 := by linarith [light 7]
  have he1 : p < w 5+w 7 := by linarith [light 6]
  have he2 : p < w 6+w 7 := by linarith [light 5]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  have he0 : p < w 5+w 6 := by linarith [light 8]
  have he1 : p < w 5+w 8 := by linarith [light 6]
  have he2 : p < w 6+w 8 := by linarith [light 5]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  exfalso
  linarith [light 5, light 6]
 ·
  have he0 : p < w 5+w 7 := by linarith [light 8]
  have he1 : p < w 5+w 8 := by linarith [light 7]
  have he2 : p < w 7+w 8 := by linarith [light 5]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  exfalso
  linarith [light 5, light 7]
 ·
  exfalso
  linarith [light 5, light 8]
 ·
  exfalso
  linarith [light 5]
 ·
  have he0 : p < w 6+w 7 := by linarith [light 8]
  have he1 : p < w 6+w 8 := by linarith [light 7]
  have he2 : p < w 7+w 8 := by linarith [light 6]
  simp [good, h0, h1, h2, h3, h4, h5, h6, h7, h8, ff, PG, he0, he1, he2]
 ·
  exfalso
  linarith [light 6, light 7]
 ·
  exfalso
  linarith [light 6, light 8]
 ·
  exfalso
  linarith [light 6]
 ·
  exfalso
  linarith [light 7, light 8]
 ·
  exfalso
  linarith [light 7]
 ·
  exfalso
  linarith [light 8]
 ·
  exfalso
  linarith []
private lemma tail_lower (w : Fin 9 → ℝ) (p K : ℝ)
  (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
  (hp : 0 ≤ p) (hi : p < 1/3) (light : ∀ i, w i < p)
  (iso : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
  (hloss : (1-p)*L3 (z w p) + p*L4 (z w p) ≤ K) :
  EC (PG w p)*p^2*(1-p)^7 + 84*p^3*(1-p)^6 +
   126*p^4*(1-p)^5 - K*p^3*(1-p)^5 + (126-FL (PG w p))*p^5*(1-p)^4 +
   (84-TC (PG w p))*p^6*(1-p)^3 +
   36*p^7*(1-p)^2 + 9*p^8*(1-p) + p^9 ≤
  ∑ x : Fin 9 → Bool, atom p x * (if p < sel w x then (1:ℝ) else 0) := by
 have hq : 0 ≤ 1-p := by linarith
 have hc : 0 ≤ p^3*(1-p)^5 := by positivity
 have hh := mul_le_mul_of_nonneg_right hloss hc
 calc
  _ ≤ ∑ x : Fin 9 → Bool, atom p x * good (PG w p) (z w p) x := by
   rw [good_mass]
   nlinarith only [hh]
  _ ≤ _ := by
   apply sum_le_sum
   intro x _
   apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun i _ => by split_ifs <;> assumption))
   by_cases hx : p < sel w x
   ·
    simpa only [hx, if_true] using good_le_one (PG w p) w p x
   ·
    rw [if_neg hx, good_zero_of_losing w p hw hs hi light iso x (le_of_not_gt hx)]
private def cliqueEvent (x : Fin 9 → Bool) : Bool :=
 (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 8) ||
 (x 6 && x 7) || (x 6 && x 8) || (x 7 && x 8)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma clique_mass (p : ℝ) :
  (∑ x : Fin 9 → Bool, atom p x * (if cliqueEvent x then (1:ℝ) else 0)) =
   6*p^2*(1-p)^2 + 4*p^3*(1-p) + p^4 := by
 simp only [sum_fun_succ, Fintype.sum_bool, Fintype.sum_unique]
 simp only [atom, Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.cons_zero, Fin.cons_one,
  cons_2, cons_3, cons_4, cons_5, cons_6, cons_7, cons_8, cliqueEvent,
  Bool.false_eq_true, if_false, if_true, mul_one, mul_zero,
  Bool.false_or, Bool.or_false, Bool.false_and, Bool.and_false,
  Bool.true_and, Bool.and_true, Bool.true_or, Bool.or_true,
  Fin.reduceFinMk, Fin.cons_succ]
 ring
private lemma clique_wins (w : Fin 9 → ℝ) (p : ℝ)
  (hw : ∀ i, 0 ≤ w i) (mono : Monotone w) (win : p < w 5+w 6)
  (x : Fin 9 → Bool) (hx : cliqueEvent x = true) : p < sel w x := by
 have hn (i : Fin 9) : 0 ≤ if x i then w i else 0 := by
  split_ifs
  ·
   exact hw i
  ·
   exact le_rfl
 cases h5 : x 5 <;> cases h6 : x 6 <;> cases h7 : x 7 <;> cases h8 : x 8
 ·
  simp [cliqueEvent, h5, h6, h7, h8] at hx
 ·
  simp [cliqueEvent, h5, h6, h7, h8] at hx
 ·
  simp [cliqueEvent, h5, h6, h7, h8] at hx
 ·
  simp [sel, Fin.sum_univ_succ, h5, h6, h7, h8]
  linarith only [win, hn 0, hn 1, hn 2, hn 3, hn 4, mono (show (5:Fin 9) ≤ 7 by decide), mono (show (6:Fin 9) ≤ 8 by decide)]
 ·
  simp [cliqueEvent, h5, h6, h7, h8] at hx
 ·
  simp [sel, Fin.sum_univ_succ, h5, h6, h7, h8]
  linarith only [win, hn 0, hn 1, hn 2, hn 3, hn 4, mono (show (5:Fin 9) ≤ 6 by decide), mono (show (6:Fin 9) ≤ 8 by decide)]
 ·
  simp [sel, Fin.sum_univ_succ, h5, h6, h7, h8]
  linarith only [win, hn 0, hn 1, hn 2, hn 3, hn 4, mono (show (5:Fin 9) ≤ 6 by decide), mono (show (6:Fin 9) ≤ 7 by decide)]
 ·
  simp [sel, Fin.sum_univ_succ, h5, h6, h7, h8]
  linarith only [win, hn 0, hn 1, hn 2, hn 3, hn 4, hw 8, mono (show (5:Fin 9) ≤ 6 by decide), mono (show (6:Fin 9) ≤ 7 by decide)]
 ·
  simp [cliqueEvent, h5, h6, h7, h8] at hx
 ·
  simp [sel, Fin.sum_univ_succ, h5, h6, h7, h8]
  linarith only [win, hn 0, hn 1, hn 2, hn 3, hn 4, mono (show (5:Fin 9) ≤ 5 by decide), mono (show (6:Fin 9) ≤ 8 by decide)]
 ·
  simp [sel, Fin.sum_univ_succ, h5, h6, h7, h8]
  linarith only [win, hn 0, hn 1, hn 2, hn 3, hn 4, mono (show (5:Fin 9) ≤ 5 by decide), mono (show (6:Fin 9) ≤ 7 by decide)]
 ·
  simp [sel, Fin.sum_univ_succ, h5, h6, h7, h8]
  linarith only [win, hn 0, hn 1, hn 2, hn 3, hn 4, hw 8, mono (show (5:Fin 9) ≤ 5 by decide), mono (show (6:Fin 9) ≤ 7 by decide)]
 ·
  simp [sel, Fin.sum_univ_succ, h5, h6, h7, h8]
  linarith only [win, hn 0, hn 1, hn 2, hn 3, hn 4, mono (show (5:Fin 9) ≤ 5 by decide), mono (show (6:Fin 9) ≤ 6 by decide)]
 ·
  simp [sel, Fin.sum_univ_succ, h5, h6, h7, h8]
  linarith only [win, hn 0, hn 1, hn 2, hn 3, hn 4, hw 8, mono (show (5:Fin 9) ≤ 5 by decide), mono (show (6:Fin 9) ≤ 6 by decide)]
 ·
  simp [sel, Fin.sum_univ_succ, h5, h6, h7, h8]
  linarith only [win, hn 0, hn 1, hn 2, hn 3, hn 4, hw 7, mono (show (5:Fin 9) ≤ 5 by decide), mono (show (6:Fin 9) ≤ 6 by decide)]
 ·
  simp [sel, Fin.sum_univ_succ, h5, h6, h7, h8]
  linarith only [win, hn 0, hn 1, hn 2, hn 3, hn 4, hw 7, hw 8, mono (show (5:Fin 9) ≤ 5 by decide), mono (show (6:Fin 9) ≤ 6 by decide)]
private lemma clique_tail (w : Fin 9 → ℝ) (p : ℝ)
  (hw : ∀ i, 0 ≤ w i) (lo : 1/4 ≤ p) (hi : p < 1/3)
  (mono : Monotone w) (win : p < w 5+w 6) :
  p ≤ ∑ x : Fin 9 → Bool, atom p x * (if p < sel w x then (1:ℝ) else 0) := by
 have hpoly : p ≤ 6*p^2*(1-p)^2 + 4*p^3*(1-p) + p^4 := by
  have cert : 6*p^2*(1-p)^2 + 4*p^3*(1-p) + p^4 - p =
    243*(1/3-p)^4 + 2160*(p-1/4)*(1/3-p)^3 +
    5184*(p-1/4)^2*(1/3-p)^2 + 4800*(p-1/4)^3*(1/3-p) +
    1536*(p-1/4)^4 := by ring
  have ha : 0 ≤ p-1/4 := by linarith
  have hb : 0 ≤ 1/3-p := by linarith
  apply sub_nonneg.mp
  rw [cert]
  positivity
 apply hpoly.trans
 rw [← clique_mass]
 apply sum_le_sum
 intro x _
 apply mul_le_mul_of_nonneg_left
 ·
  cases hx : cliqueEvent x
  ·
   simp only [Bool.false_eq_true, if_false]
   split_ifs <;> norm_num
  ·
   simp [clique_wins w p hw mono win x hx]
 ·
  apply prod_nonneg
  intro i _
  split_ifs <;> linarith
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
private def loss_bound_0_lo (w : Fin 9 → ℝ) (p : ℝ)
  (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
  (light : ∀ i, w i < p) (mono : Monotone w)
  (iso : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
  (hlow : p < 2/7)
  (lo : (1:ℝ)/4 ≤ p)
  (e0 : w 2+w 3 ≤ p)
  (e1 : w 2+w 4 ≤ p)
  (e2 : w 2+w 5 ≤ p)
  (e3 : w 2+w 6 ≤ p)
  (e4 : w 2+w 7 ≤ p)
  (e5 : w 2+w 8 ≤ p)
  (e6 : w 3+w 4 ≤ p)
  (e7 : w 3+w 5 ≤ p)
  (e8 : w 3+w 6 ≤ p)
  (e9 : w 3+w 7 ≤ p)
  (e10 : w 3+w 8 ≤ p)
  (e11 : w 4+w 5 ≤ p)
  (e12 : w 4+w 6 ≤ p)
  (e13 : w 4+w 7 ≤ p)
  (e14 : w 4+w 8 ≤ p)
  (e15 : w 5+w 6 ≤ p)
  (e16 : w 5+w 7 ≤ p)
  (e17 : w 5+w 8 ≤ p)
  (e18 : w 6+w 7 ≤ p)
  (e19 : w 6+w 8 ≤ p)
  (e20 : w 7+w 8 ≤ p) :
  (1-p)*L3 (z w p) + p*L4 (z w p) ≤ (36 + (-36)*p) := by
 have total : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 = 1 := by
  simpa [Fin.sum_univ_succ, add_assoc] using hs
 have c36 := l0 w p 84 (by
  change p < w 0 + w 1 + w 2 + w 3
  linarith only [total, hlow, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20])
 have c37 := l0 w p 85 (by
  change p < w 0 + w 1 + w 2 + w 4
  linarith only [total, hlow, e7, e8, e9, e10, e15, e16, e17, e18, e19, e20])
 have c38 := l0 w p 86 (by
  change p < w 0 + w 1 + w 2 + w 5
  linarith only [total, hlow, e6, e8, e9, e10, e12, e13, e14, e18, e19, e20])
 have c39 := l0 w p 87 (by
  change p < w 0 + w 1 + w 2 + w 6
  linarith only [total, hlow, e6, e7, e9, e10, e11, e13, e14, e16, e17, e20])
 have c40 := l0 w p 88 (by
  change p < w 0 + w 1 + w 2 + w 7
  linarith only [total, hlow, e6, e7, e8, e10, e11, e12, e14, e15, e17, e19])
 have c41 := l0 w p 89 (by
  change p < w 0 + w 1 + w 2 + w 8
  linarith only [total, hlow, e6, e7, e8, e9, e11, e12, e13, e15, e16, e18])
 have c42 := l0 w p 90 (by
  change p < w 0 + w 1 + w 3 + w 4
  linarith only [total, hlow, e2, e3, e4, e5, e15, e16, e17, e18, e19, e20])
 have c43 := l0 w p 91 (by
  change p < w 0 + w 1 + w 3 + w 5
  linarith only [total, hlow, e1, e3, e4, e5, e12, e13, e14, e18, e19, e20])
 have c44 := l0 w p 92 (by
  change p < w 0 + w 1 + w 3 + w 6
  linarith only [total, hlow, e1, e2, e4, e5, e11, e13, e14, e16, e17, e20])
 have c45 := l0 w p 93 (by
  change p < w 0 + w 1 + w 3 + w 7
  linarith only [total, hlow, e1, e2, e3, e5, e11, e12, e14, e15, e17, e19])
 have c46 := l0 w p 94 (by
  change p < w 0 + w 1 + w 3 + w 8
  linarith only [total, hlow, e1, e2, e3, e4, e11, e12, e13, e15, e16, e18])
 have c47 := l0 w p 95 (by
  change p < w 0 + w 1 + w 4 + w 5
  linarith only [total, hlow, e0, e3, e4, e5, e8, e9, e10, e18, e19, e20])
 have c48 := l0 w p 96 (by
  change p < w 0 + w 1 + w 4 + w 6
  linarith only [total, hlow, e0, e2, e4, e5, e7, e9, e10, e16, e17, e20])
 have c49 := l0 w p 97 (by
  change p < w 0 + w 1 + w 4 + w 7
  linarith only [total, hlow, e0, e2, e3, e5, e7, e8, e10, e15, e17, e19])
 have c50 := l0 w p 98 (by
  change p < w 0 + w 1 + w 4 + w 8
  linarith only [total, hlow, e0, e2, e3, e4, e7, e8, e9, e15, e16, e18])
 have c51 := l0 w p 99 (by
  change p < w 0 + w 1 + w 5 + w 6
  linarith only [total, hlow, e0, e1, e4, e5, e6, e9, e10, e13, e14, e20])
 have c52 := l0 w p 100 (by
  change p < w 0 + w 1 + w 5 + w 7
  linarith only [total, hlow, e0, e1, e3, e5, e6, e8, e10, e12, e14, e19])
 have c53 := l0 w p 101 (by
  change p < w 0 + w 1 + w 5 + w 8
  linarith only [total, hlow, e0, e1, e3, e4, e6, e8, e9, e12, e13, e18])
 have c54 := l0 w p 102 (by
  change p < w 0 + w 1 + w 6 + w 7
  linarith only [total, hlow, e0, e1, e2, e5, e6, e7, e10, e11, e14, e17])
 have c55 := l0 w p 103 (by
  change p < w 0 + w 1 + w 6 + w 8
  linarith only [total, hlow, e0, e1, e2, e4, e6, e7, e9, e11, e13, e16])
 have c56 := l0 w p 104 (by
  change p < w 0 + w 1 + w 7 + w 8
  linarith only [total, hlow, e0, e1, e2, e3, e6, e7, e8, e11, e12, e15])
 have c57 := l0 w p 105 (by
  change p < w 0 + w 2 + w 3 + w 4
  linarith only [total, hlow, (iso 5).2, (iso 6).2, (iso 7).2, (iso 8).2, e15, e16, e17, e18, e19, e20])
 have c58 := l0 w p 106 (by
  change p < w 0 + w 2 + w 3 + w 5
  linarith only [total, hlow, (iso 4).2, (iso 6).2, (iso 7).2, (iso 8).2, e12, e13, e14, e18, e19, e20])
 have c59 := l0 w p 107 (by
  change p < w 0 + w 2 + w 3 + w 6
  linarith only [total, hlow, (iso 4).2, (iso 5).2, (iso 7).2, (iso 8).2, e11, e13, e14, e16, e17, e20])
 have c60 := l0 w p 108 (by
  change p < w 0 + w 2 + w 3 + w 7
  linarith only [total, hlow, (iso 4).2, (iso 5).2, (iso 6).2, (iso 8).2, e11, e12, e14, e15, e17, e19])
 have c61 := l0 w p 109 (by
  change p < w 0 + w 2 + w 3 + w 8
  linarith only [total, hlow, (iso 4).2, (iso 5).2, (iso 6).2, (iso 7).2, e11, e12, e13, e15, e16, e18])
 have c62 := l0 w p 110 (by
  change p < w 0 + w 2 + w 4 + w 5
  linarith only [total, hlow, (iso 3).2, (iso 6).2, (iso 7).2, (iso 8).2, e8, e9, e10, e18, e19, e20])
 have c63 := l0 w p 111 (by
  change p < w 0 + w 2 + w 4 + w 6
  linarith only [total, hlow, (iso 3).2, (iso 5).2, (iso 7).2, (iso 8).2, e7, e9, e10, e16, e17, e20])
 have c64 := l0 w p 112 (by
  change p < w 0 + w 2 + w 4 + w 7
  linarith only [total, hlow, (iso 3).2, (iso 5).2, (iso 6).2, (iso 8).2, e7, e8, e10, e15, e17, e19])
 have c65 := l0 w p 113 (by
  change p < w 0 + w 2 + w 4 + w 8
  linarith only [total, hlow, (iso 3).2, (iso 5).2, (iso 6).2, (iso 7).2, e7, e8, e9, e15, e16, e18])
 have c66 := l0 w p 114 (by
  change p < w 0 + w 2 + w 5 + w 6
  linarith only [total, hlow, (iso 3).2, (iso 4).2, (iso 7).2, (iso 8).2, e6, e9, e10, e13, e14, e20])
 have c67 := l0 w p 115 (by
  change p < w 0 + w 2 + w 5 + w 7
  linarith only [total, hlow, (iso 3).2, (iso 4).2, (iso 6).2, (iso 8).2, e6, e8, e10, e12, e14, e19])
 have c68 := l0 w p 116 (by
  change p < w 0 + w 2 + w 5 + w 8
  linarith only [total, hlow, (iso 3).2, (iso 4).2, (iso 6).2, (iso 7).2, e6, e8, e9, e12, e13, e18])
 have c69 := l0 w p 117 (by
  change p < w 0 + w 2 + w 6 + w 7
  linarith only [total, hlow, (iso 3).2, (iso 4).2, (iso 5).2, (iso 8).2, e6, e7, e10, e11, e14, e17])
 have c70 := l0 w p 118 (by
  change p < w 0 + w 2 + w 6 + w 8
  linarith only [total, hlow, (iso 3).2, (iso 4).2, (iso 5).2, (iso 7).2, e6, e7, e9, e11, e13, e16])
 have c71 := l0 w p 119 (by
  change p < w 0 + w 2 + w 7 + w 8
  linarith only [total, hlow, (iso 3).2, (iso 4).2, (iso 5).2, (iso 6).2, e6, e7, e8, e11, e12, e15])
 have c72 := l0 w p 120 (by
  change p < w 0 + w 3 + w 4 + w 5
  linarith only [total, hlow, (iso 2).2, (iso 6).2, (iso 7).2, (iso 8).2, e3, e4, e5, e18, e19, e20])
 have c73 := l0 w p 121 (by
  change p < w 0 + w 3 + w 4 + w 6
  linarith only [total, hlow, (iso 2).2, (iso 5).2, (iso 7).2, (iso 8).2, e2, e4, e5, e16, e17, e20])
 have c74 := l0 w p 122 (by
  change p < w 0 + w 3 + w 4 + w 7
  linarith only [total, hlow, (iso 2).2, (iso 5).2, (iso 6).2, (iso 8).2, e2, e3, e5, e15, e17, e19])
 have c75 := l0 w p 123 (by
  change p < w 0 + w 3 + w 4 + w 8
  linarith only [total, hlow, (iso 2).2, (iso 5).2, (iso 6).2, (iso 7).2, e2, e3, e4, e15, e16, e18])
 have c76 := l0 w p 124 (by
  change p < w 0 + w 3 + w 5 + w 6
  linarith only [total, hlow, (iso 2).2, (iso 4).2, (iso 7).2, (iso 8).2, e1, e4, e5, e13, e14, e20])
 have c77 := l0 w p 125 (by
  change p < w 0 + w 3 + w 5 + w 7
  linarith only [total, hlow, (iso 2).2, (iso 4).2, (iso 6).2, (iso 8).2, e1, e3, e5, e12, e14, e19])
 have c78 := l0 w p 126 (by
  change p < w 0 + w 3 + w 5 + w 8
  linarith only [total, hlow, (iso 2).2, (iso 4).2, (iso 6).2, (iso 7).2, e1, e3, e4, e12, e13, e18])
 have c79 := l0 w p 127 (by
  change p < w 0 + w 3 + w 6 + w 7
  linarith only [total, hlow, (iso 2).2, (iso 4).2, (iso 5).2, (iso 8).2, e1, e2, e5, e11, e14, e17])
 have c80 := l0 w p 128 (by
  change p < w 0 + w 3 + w 6 + w 8
  linarith only [total, hlow, (iso 2).2, (iso 4).2, (iso 5).2, (iso 7).2, e1, e2, e4, e11, e13, e16])
 have c81 := l0 w p 129 (by
  change p < w 0 + w 3 + w 7 + w 8
  linarith only [total, hlow, (iso 2).2, (iso 4).2, (iso 5).2, (iso 6).2, e1, e2, e3, e11, e12, e15])
 have c82 := l0 w p 130 (by
  change p < w 0 + w 4 + w 5 + w 6
  linarith only [total, hlow, (iso 2).2, (iso 3).2, (iso 7).2, (iso 8).2, e0, e4, e5, e9, e10, e20])
 have c83 := l0 w p 131 (by
  change p < w 0 + w 4 + w 5 + w 7
  linarith only [total, hlow, (iso 2).2, (iso 3).2, (iso 6).2, (iso 8).2, e0, e3, e5, e8, e10, e19])
 have c84 := l0 w p 132 (by
  change p < w 0 + w 4 + w 5 + w 8
  linarith only [total, hlow, (iso 2).2, (iso 3).2, (iso 6).2, (iso 7).2, e0, e3, e4, e8, e9, e18])
 have c85 := l0 w p 133 (by
  change p < w 0 + w 4 + w 6 + w 7
  linarith only [total, hlow, (iso 2).2, (iso 3).2, (iso 5).2, (iso 8).2, e0, e2, e5, e7, e10, e17])
 have c86 := l0 w p 134 (by
  change p < w 0 + w 4 + w 6 + w 8
  linarith only [total, hlow, (iso 2).2, (iso 3).2, (iso 5).2, (iso 7).2, e0, e2, e4, e7, e9, e16])
 have c87 := l0 w p 135 (by
  change p < w 0 + w 4 + w 7 + w 8
  linarith only [total, hlow, (iso 2).2, (iso 3).2, (iso 5).2, (iso 6).2, e0, e2, e3, e7, e8, e15])
 have c88 := l0 w p 136 (by
  change p < w 0 + w 5 + w 6 + w 7
  linarith only [total, hlow, (iso 2).2, (iso 3).2, (iso 4).2, (iso 8).2, e0, e1, e5, e6, e10, e14])
 have c89 := l0 w p 137 (by
  change p < w 0 + w 5 + w 6 + w 8
  linarith only [total, hlow, (iso 2).2, (iso 3).2, (iso 4).2, (iso 7).2, e0, e1, e4, e6, e9, e13])
 have c90 := l0 w p 138 (by
  change p < w 0 + w 5 + w 7 + w 8
  linarith only [total, hlow, (iso 2).2, (iso 3).2, (iso 4).2, (iso 6).2, e0, e1, e3, e6, e8, e12])
 have c91 := l0 w p 139 (by
  change p < w 0 + w 6 + w 7 + w 8
  linarith only [total, hlow, (iso 2).2, (iso 3).2, (iso 4).2, (iso 5).2, e0, e1, e2, e6, e7, e11])
 have c92 := l0 w p 140 (by
  change p < w 1 + w 2 + w 3 + w 4
  linarith only [total, hlow, (iso 5).1, (iso 6).1, (iso 7).1, (iso 8).1, e15, e16, e17, e18, e19, e20])
 have c93 := l0 w p 141 (by
  change p < w 1 + w 2 + w 3 + w 5
  linarith only [total, hlow, (iso 4).1, (iso 6).1, (iso 7).1, (iso 8).1, e12, e13, e14, e18, e19, e20])
 have c94 := l0 w p 142 (by
  change p < w 1 + w 2 + w 3 + w 6
  linarith only [total, hlow, (iso 4).1, (iso 5).1, (iso 7).1, (iso 8).1, e11, e13, e14, e16, e17, e20])
 have c95 := l0 w p 143 (by
  change p < w 1 + w 2 + w 3 + w 7
  linarith only [total, hlow, (iso 4).1, (iso 5).1, (iso 6).1, (iso 8).1, e11, e12, e14, e15, e17, e19])
 have c96 := l0 w p 144 (by
  change p < w 1 + w 2 + w 3 + w 8
  linarith only [total, hlow, (iso 4).1, (iso 5).1, (iso 6).1, (iso 7).1, e11, e12, e13, e15, e16, e18])
 have c97 := l0 w p 145 (by
  change p < w 1 + w 2 + w 4 + w 5
  linarith only [total, hlow, (iso 3).1, (iso 6).1, (iso 7).1, (iso 8).1, e8, e9, e10, e18, e19, e20])
 have c98 := l0 w p 146 (by
  change p < w 1 + w 2 + w 4 + w 6
  linarith only [total, hlow, (iso 3).1, (iso 5).1, (iso 7).1, (iso 8).1, e7, e9, e10, e16, e17, e20])
 have c99 := l0 w p 147 (by
  change p < w 1 + w 2 + w 4 + w 7
  linarith only [total, hlow, (iso 3).1, (iso 5).1, (iso 6).1, (iso 8).1, e7, e8, e10, e15, e17, e19])
 have c100 := l0 w p 148 (by
  change p < w 1 + w 2 + w 4 + w 8
  linarith only [total, hlow, (iso 3).1, (iso 5).1, (iso 6).1, (iso 7).1, e7, e8, e9, e15, e16, e18])
 have c101 := l0 w p 149 (by
  change p < w 1 + w 2 + w 5 + w 6
  linarith only [total, hlow, (iso 3).1, (iso 4).1, (iso 7).1, (iso 8).1, e6, e9, e10, e13, e14, e20])
 have c102 := l0 w p 150 (by
  change p < w 1 + w 2 + w 5 + w 7
  linarith only [total, hlow, (iso 3).1, (iso 4).1, (iso 6).1, (iso 8).1, e6, e8, e10, e12, e14, e19])
 have c103 := l0 w p 151 (by
  change p < w 1 + w 2 + w 5 + w 8
  linarith only [total, hlow, (iso 3).1, (iso 4).1, (iso 6).1, (iso 7).1, e6, e8, e9, e12, e13, e18])
 have c104 := l0 w p 152 (by
  change p < w 1 + w 2 + w 6 + w 7
  linarith only [total, hlow, (iso 3).1, (iso 4).1, (iso 5).1, (iso 8).1, e6, e7, e10, e11, e14, e17])
 have c105 := l0 w p 153 (by
  change p < w 1 + w 2 + w 6 + w 8
  linarith only [total, hlow, (iso 3).1, (iso 4).1, (iso 5).1, (iso 7).1, e6, e7, e9, e11, e13, e16])
 have c106 := l0 w p 154 (by
  change p < w 1 + w 2 + w 7 + w 8
  linarith only [total, hlow, (iso 3).1, (iso 4).1, (iso 5).1, (iso 6).1, e6, e7, e8, e11, e12, e15])
 have c107 := l0 w p 155 (by
  change p < w 1 + w 3 + w 4 + w 5
  linarith only [total, hlow, (iso 2).1, (iso 6).1, (iso 7).1, (iso 8).1, e3, e4, e5, e18, e19, e20])
 have c108 := l0 w p 156 (by
  change p < w 1 + w 3 + w 4 + w 6
  linarith only [total, hlow, (iso 2).1, (iso 5).1, (iso 7).1, (iso 8).1, e2, e4, e5, e16, e17, e20])
 have c109 := l0 w p 157 (by
  change p < w 1 + w 3 + w 4 + w 7
  linarith only [total, hlow, (iso 2).1, (iso 5).1, (iso 6).1, (iso 8).1, e2, e3, e5, e15, e17, e19])
 have c110 := l0 w p 158 (by
  change p < w 1 + w 3 + w 4 + w 8
  linarith only [total, hlow, (iso 2).1, (iso 5).1, (iso 6).1, (iso 7).1, e2, e3, e4, e15, e16, e18])
 have c111 := l0 w p 159 (by
  change p < w 1 + w 3 + w 5 + w 6
  linarith only [total, hlow, (iso 2).1, (iso 4).1, (iso 7).1, (iso 8).1, e1, e4, e5, e13, e14, e20])
 have c112 := l0 w p 160 (by
  change p < w 1 + w 3 + w 5 + w 7
  linarith only [total, hlow, (iso 2).1, (iso 4).1, (iso 6).1, (iso 8).1, e1, e3, e5, e12, e14, e19])
 have c113 := l0 w p 161 (by
  change p < w 1 + w 3 + w 5 + w 8
  linarith only [total, hlow, (iso 2).1, (iso 4).1, (iso 6).1, (iso 7).1, e1, e3, e4, e12, e13, e18])
 have c114 := l0 w p 162 (by
  change p < w 1 + w 3 + w 6 + w 7
  linarith only [total, hlow, (iso 2).1, (iso 4).1, (iso 5).1, (iso 8).1, e1, e2, e5, e11, e14, e17])
 have c115 := l0 w p 163 (by
  change p < w 1 + w 3 + w 6 + w 8
  linarith only [total, hlow, (iso 2).1, (iso 4).1, (iso 5).1, (iso 7).1, e1, e2, e4, e11, e13, e16])
 have c116 := l0 w p 164 (by
  change p < w 1 + w 3 + w 7 + w 8
  linarith only [total, hlow, (iso 2).1, (iso 4).1, (iso 5).1, (iso 6).1, e1, e2, e3, e11, e12, e15])
 have c117 := l0 w p 165 (by
  change p < w 1 + w 4 + w 5 + w 6
  linarith only [total, hlow, (iso 2).1, (iso 3).1, (iso 7).1, (iso 8).1, e0, e4, e5, e9, e10, e20])
 have c118 := l0 w p 166 (by
  change p < w 1 + w 4 + w 5 + w 7
  linarith only [total, hlow, (iso 2).1, (iso 3).1, (iso 6).1, (iso 8).1, e0, e3, e5, e8, e10, e19])
 have c119 := l0 w p 167 (by
  change p < w 1 + w 4 + w 5 + w 8
  linarith only [total, hlow, (iso 2).1, (iso 3).1, (iso 6).1, (iso 7).1, e0, e3, e4, e8, e9, e18])
 have c120 := l0 w p 168 (by
  change p < w 1 + w 4 + w 6 + w 7
  linarith only [total, hlow, (iso 2).1, (iso 3).1, (iso 5).1, (iso 8).1, e0, e2, e5, e7, e10, e17])
 have c121 := l0 w p 169 (by
  change p < w 1 + w 4 + w 6 + w 8
  linarith only [total, hlow, (iso 2).1, (iso 3).1, (iso 5).1, (iso 7).1, e0, e2, e4, e7, e9, e16])
 have c122 := l0 w p 170 (by
  change p < w 1 + w 4 + w 7 + w 8
  linarith only [total, hlow, (iso 2).1, (iso 3).1, (iso 5).1, (iso 6).1, e0, e2, e3, e7, e8, e15])
 have c123 := l0 w p 171 (by
  change p < w 1 + w 5 + w 6 + w 7
  linarith only [total, hlow, (iso 2).1, (iso 3).1, (iso 4).1, (iso 8).1, e0, e1, e5, e6, e10, e14])
 have c124 := l0 w p 172 (by
  change p < w 1 + w 5 + w 6 + w 8
  linarith only [total, hlow, (iso 2).1, (iso 3).1, (iso 4).1, (iso 7).1, e0, e1, e4, e6, e9, e13])
 have c125 := l0 w p 173 (by
  change p < w 1 + w 5 + w 7 + w 8
  linarith only [total, hlow, (iso 2).1, (iso 3).1, (iso 4).1, (iso 6).1, e0, e1, e3, e6, e8, e12])
 have c126 := l0 w p 174 (by
  change p < w 1 + w 6 + w 7 + w 8
  linarith only [total, hlow, (iso 2).1, (iso 3).1, (iso 4).1, (iso 5).1, e0, e1, e2, e6, e7, e11])
 have c127 := l0 w p 175 (by
  change p < w 2 + w 3 + w 4 + w 5
  linarith only [total, hlow, (iso 1).1, (iso 6).1, (iso 7).1, (iso 8).1, (iso 6).2, (iso 7).2, (iso 8).2, e18, e19, e20])
 have c128 := l0 w p 176 (by
  change p < w 2 + w 3 + w 4 + w 6
  linarith only [total, hlow, (iso 1).1, (iso 5).1, (iso 7).1, (iso 8).1, (iso 5).2, (iso 7).2, (iso 8).2, e16, e17, e20])
 have c129 := l0 w p 177 (by
  change p < w 2 + w 3 + w 4 + w 7
  linarith only [total, hlow, (iso 1).1, (iso 5).1, (iso 6).1, (iso 8).1, (iso 5).2, (iso 6).2, (iso 8).2, e15, e17, e19])
 have c130 := l0 w p 178 (by
  change p < w 2 + w 3 + w 4 + w 8
  linarith only [total, hlow, (iso 1).1, (iso 5).1, (iso 6).1, (iso 7).1, (iso 5).2, (iso 6).2, (iso 7).2, e15, e16, e18])
 have c131 := l0 w p 179 (by
  change p < w 2 + w 3 + w 5 + w 6
  linarith only [total, hlow, (iso 1).1, (iso 4).1, (iso 7).1, (iso 8).1, (iso 4).2, (iso 7).2, (iso 8).2, e13, e14, e20])
 have c132 := l0 w p 180 (by
  change p < w 2 + w 3 + w 5 + w 7
  linarith only [total, hlow, (iso 1).1, (iso 4).1, (iso 6).1, (iso 8).1, (iso 4).2, (iso 6).2, (iso 8).2, e12, e14, e19])
 have c133 := l0 w p 181 (by
  change p < w 2 + w 3 + w 5 + w 8
  linarith only [total, hlow, (iso 1).1, (iso 4).1, (iso 6).1, (iso 7).1, (iso 4).2, (iso 6).2, (iso 7).2, e12, e13, e18])
 have c134 := l0 w p 182 (by
  change p < w 2 + w 3 + w 6 + w 7
  linarith only [total, hlow, (iso 1).1, (iso 4).1, (iso 5).1, (iso 8).1, (iso 4).2, (iso 5).2, (iso 8).2, e11, e14, e17])
 have c135 := l0 w p 183 (by
  change p < w 2 + w 3 + w 6 + w 8
  linarith only [total, hlow, (iso 1).1, (iso 4).1, (iso 5).1, (iso 7).1, (iso 4).2, (iso 5).2, (iso 7).2, e11, e13, e16])
 have c136 := l0 w p 184 (by
  change p < w 2 + w 3 + w 7 + w 8
  linarith only [total, hlow, (iso 1).1, (iso 4).1, (iso 5).1, (iso 6).1, (iso 4).2, (iso 5).2, (iso 6).2, e11, e12, e15])
 have c137 := l0 w p 185 (by
  change p < w 2 + w 4 + w 5 + w 6
  linarith only [total, hlow, (iso 1).1, (iso 3).1, (iso 7).1, (iso 8).1, (iso 3).2, (iso 7).2, (iso 8).2, e9, e10, e20])
 have c138 := l0 w p 186 (by
  change p < w 2 + w 4 + w 5 + w 7
  linarith only [total, hlow, (iso 1).1, (iso 3).1, (iso 6).1, (iso 8).1, (iso 3).2, (iso 6).2, (iso 8).2, e8, e10, e19])
 have c139 := l0 w p 187 (by
  change p < w 2 + w 4 + w 5 + w 8
  linarith only [total, hlow, (iso 1).1, (iso 3).1, (iso 6).1, (iso 7).1, (iso 3).2, (iso 6).2, (iso 7).2, e8, e9, e18])
 have c140 := l0 w p 188 (by
  change p < w 2 + w 4 + w 6 + w 7
  linarith only [total, hlow, (iso 1).1, (iso 3).1, (iso 5).1, (iso 8).1, (iso 3).2, (iso 5).2, (iso 8).2, e7, e10, e17])
 have c141 := l0 w p 189 (by
  change p < w 2 + w 4 + w 6 + w 8
  linarith only [total, hlow, (iso 1).1, (iso 3).1, (iso 5).1, (iso 7).1, (iso 3).2, (iso 5).2, (iso 7).2, e7, e9, e16])
 have c142 := l0 w p 190 (by
  change p < w 2 + w 4 + w 7 + w 8
  linarith only [total, hlow, (iso 1).1, (iso 3).1, (iso 5).1, (iso 6).1, (iso 3).2, (iso 5).2, (iso 6).2, e7, e8, e15])
 have c143 := l0 w p 191 (by
  change p < w 2 + w 5 + w 6 + w 7
  linarith only [total, hlow, (iso 1).1, (iso 3).1, (iso 4).1, (iso 8).1, (iso 3).2, (iso 4).2, (iso 8).2, e6, e10, e14])
 have c144 := l0 w p 192 (by
  change p < w 2 + w 5 + w 6 + w 8
  linarith only [total, hlow, (iso 1).1, (iso 3).1, (iso 4).1, (iso 7).1, (iso 3).2, (iso 4).2, (iso 7).2, e6, e9, e13])
 have c145 := l0 w p 193 (by
  change p < w 2 + w 5 + w 7 + w 8
  linarith only [total, hlow, (iso 1).1, (iso 3).1, (iso 4).1, (iso 6).1, (iso 3).2, (iso 4).2, (iso 6).2, e6, e8, e12])
 have c146 := l0 w p 194 (by
  change p < w 2 + w 6 + w 7 + w 8
  linarith only [total, hlow, (iso 1).1, (iso 3).1, (iso 4).1, (iso 5).1, (iso 3).2, (iso 4).2, (iso 5).2, e6, e7, e11])
 have c147 := l0 w p 195 (by
  change p < w 3 + w 4 + w 5 + w 6
  linarith only [total, hlow, (iso 1).1, (iso 2).1, (iso 7).1, (iso 8).1, (iso 2).2, (iso 7).2, (iso 8).2, e4, e5, e20])
 have c148 := l0 w p 196 (by
  change p < w 3 + w 4 + w 5 + w 7
  linarith only [total, hlow, (iso 1).1, (iso 2).1, (iso 6).1, (iso 8).1, (iso 2).2, (iso 6).2, (iso 8).2, e3, e5, e19])
 have c149 := l0 w p 197 (by
  change p < w 3 + w 4 + w 5 + w 8
  linarith only [total, hlow, (iso 1).1, (iso 2).1, (iso 6).1, (iso 7).1, (iso 2).2, (iso 6).2, (iso 7).2, e3, e4, e18])
 have c150 := l0 w p 198 (by
  change p < w 3 + w 4 + w 6 + w 7
  linarith only [total, hlow, (iso 1).1, (iso 2).1, (iso 5).1, (iso 8).1, (iso 2).2, (iso 5).2, (iso 8).2, e2, e5, e17])
 have c151 := l0 w p 199 (by
  change p < w 3 + w 4 + w 6 + w 8
  linarith only [total, hlow, (iso 1).1, (iso 2).1, (iso 5).1, (iso 7).1, (iso 2).2, (iso 5).2, (iso 7).2, e2, e4, e16])
 have c152 := l0 w p 200 (by
  change p < w 3 + w 4 + w 7 + w 8
  linarith only [total, hlow, (iso 1).1, (iso 2).1, (iso 5).1, (iso 6).1, (iso 2).2, (iso 5).2, (iso 6).2, e2, e3, e15])
 have c153 := l0 w p 201 (by
  change p < w 3 + w 5 + w 6 + w 7
  linarith only [total, hlow, (iso 1).1, (iso 2).1, (iso 4).1, (iso 8).1, (iso 2).2, (iso 4).2, (iso 8).2, e1, e5, e14])
 have c154 := l0 w p 202 (by
  change p < w 3 + w 5 + w 6 + w 8
  linarith only [total, hlow, (iso 1).1, (iso 2).1, (iso 4).1, (iso 7).1, (iso 2).2, (iso 4).2, (iso 7).2, e1, e4, e13])
 have c155 := l0 w p 203 (by
  change p < w 3 + w 5 + w 7 + w 8
  linarith only [total, hlow, (iso 1).1, (iso 2).1, (iso 4).1, (iso 6).1, (iso 2).2, (iso 4).2, (iso 6).2, e1, e3, e12])
 have c156 := l0 w p 204 (by
  change p < w 3 + w 6 + w 7 + w 8
  linarith only [total, hlow, (iso 1).1, (iso 2).1, (iso 4).1, (iso 5).1, (iso 2).2, (iso 4).2, (iso 5).2, e1, e2, e11])
 have c157 := l0 w p 205 (by
  change p < w 4 + w 5 + w 6 + w 7
  linarith only [total, hlow, (iso 1).1, (iso 2).1, (iso 3).1, (iso 8).1, (iso 2).2, (iso 3).2, (iso 8).2, e0, e5, e10])
 have c158 := l0 w p 206 (by
  change p < w 4 + w 5 + w 6 + w 8
  linarith only [total, hlow, (iso 1).1, (iso 2).1, (iso 3).1, (iso 7).1, (iso 2).2, (iso 3).2, (iso 7).2, e0, e4, e9])
 have c159 := l0 w p 207 (by
  change p < w 4 + w 5 + w 7 + w 8
  linarith only [total, hlow, (iso 1).1, (iso 2).1, (iso 3).1, (iso 6).1, (iso 2).2, (iso 3).2, (iso 6).2, e0, e3, e8])
 have c160 := l0 w p 208 (by
  change p < w 4 + w 6 + w 7 + w 8
  linarith only [total, hlow, (iso 1).1, (iso 2).1, (iso 3).1, (iso 5).1, (iso 2).2, (iso 3).2, (iso 5).2, e0, e2, e7])
 have c161 := l0 w p 209 (by
  change p < w 5 + w 6 + w 7 + w 8
  linarith only [total, hlow, (iso 1).1, (iso 2).1, (iso 3).1, (iso 4).1, (iso 2).2, (iso 3).2, (iso 4).2, e0, e1, e6])
 have c162 := l0 w p 35 (by
  change p < w 1 + w 3 + w 5
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (1/2:ℝ)*(e18) + (1/2:ℝ)*(e19) + (1/2:ℝ)*(e20) + (2)*(hlose)
  linarith only [total, hb, hlow])
 have c163 := l0 w p 36 (by
  change p < w 1 + w 3 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (5:Fin 9) ≤ 6 by decide)) + (1/2:ℝ)*(e11) + (e20) + (2)*(hlose)
  linarith only [total, hb, hlow])
 have c164 := l0 w p 37 (by
  change p < w 1 + w 3 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (1/2:ℝ)*(e11) + (1/2:ℝ)*(e14) + (1/2:ℝ)*(e17) + (2)*(hlose)
  linarith only [total, hb, hlow])
 have c165 := l0 w p 38 (by
  change p < w 1 + w 3 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (1/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (e11) + (1/2:ℝ)*(e18) + (2)*(hlose)
  linarith only [total, hb, hlow])
 have c166 := l0 w p 39 (by
  change p < w 1 + w 4 + w 5
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (2)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (1/2:ℝ)*(e18) + (1/2:ℝ)*(e19) + (1/2:ℝ)*(e20) + (2)*(hlose)
  linarith only [total, hb, hlow])
 have c167 := l0 w p 40 (by
  change p < w 1 + w 4 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (5:Fin 9) ≤ 6 by decide)) + (1/2:ℝ)*(e4) + (1/2:ℝ)*(e5) + (1/2:ℝ)*(e20) + (2)*(hlose)
  linarith only [total, hb, hlow])
 have c168 := l0 w p 41 (by
  change p < w 1 + w 4 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (1/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (e5) + (1/2:ℝ)*(e15) + (2)*(hlose)
  linarith only [total, hb, hlow])
 have c169 := l0 w p 42 (by
  change p < w 1 + w 4 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/2:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (1/2:ℝ)*(e0) + (e15) + (2)*(hlose)
  linarith only [total, hb, hlow])
 have c170 := l0 w p 43 (by
  change p < w 1 + w 5 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/2:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (5:Fin 9) ≤ 6 by decide)) + (1/2:ℝ)*(e0) + (e20) + (2)*(hlose)
  linarith only [total, hb, hlow])
 have c171 := l0 w p 44 (by
  change p < w 1 + w 5 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/2:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (1/2:ℝ)*(e0) + (1/2:ℝ)*(e5) + (1/2:ℝ)*(e14) + (2)*(hlose)
  linarith only [total, hb, hlow])
 have c172 := l0 w p 45 (by
  change p < w 1 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (1/2:ℝ)*(e0) + (1/2:ℝ)*(e3) + (1/2:ℝ)*(e8) + (2)*(hlose)
  linarith only [total, hb, hlow])
 have c173 := l0 w p 46 (by
  change p < w 1 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/2:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (2)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (1/2:ℝ)*(e1) + (1/2:ℝ)*(e5) + (1/2:ℝ)*(e10) + (2)*(hlose)
  linarith only [total, hb, hlow])
 have c174 := l0 w p 47 (by
  change p < w 1 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (e0) + (1/2:ℝ)*(e11) + (2)*(hlose)
  linarith only [total, hb, hlow])
 have c175 := l0 w p 48 (by
  change p < w 1 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (5:Fin 9) ≤ 6 by decide)) + (2)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (e0) + (1/2:ℝ)*(e11) + (2)*(hlose)
  linarith only [total, hb, hlow])
 have c176 := l0 w p 50 (by
  change p < w 2 + w 3 + w 5
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (1/2:ℝ)*(e18) + (1/2:ℝ)*(e19) + (1/2:ℝ)*(e20) + (2)*(hlose)
  linarith only [total, hb, hlow])
 have c177 := l0 w p 51 (by
  change p < w 2 + w 3 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (5:Fin 9) ≤ 6 by decide)) + (1/2:ℝ)*(e13) + (1/2:ℝ)*(e14) + (1/2:ℝ)*(e20) + (2)*(hlose)
  linarith only [total, hb, hlow])
 have c178 := l0 w p 52 (by
  change p < w 2 + w 3 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (1/2:ℝ)*(e11) + (1/2:ℝ)*(e14) + (1/2:ℝ)*(e17) + (2)*(hlose)
  linarith only [total, hb, hlow])
 have c179 := l0 w p 53 (by
  change p < w 2 + w 3 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (1/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (e11) + (1/2:ℝ)*(e18) + (2)*(hlose)
  linarith only [total, hb, hlow])
 have c180 := l0 w p 54 (by
  change p < w 2 + w 4 + w 5
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (2)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (1/2:ℝ)*(e18) + (1/2:ℝ)*(e19) + (1/2:ℝ)*(e20) + (2)*(hlose)
  linarith only [total, hb, hlow])
 have c181 := l0 w p 55 (by
  change p < w 2 + w 4 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (2/3:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (5/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (4/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (e20) + (7/3:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c182 := l0 w p 56 (by
  change p < w 2 + w 4 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (2/3:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (5/3:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/3:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (4/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (4/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (1/3:ℝ)*((iso 8).1) + (2/3:ℝ)*(e17) + (7/3:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c183 := l0 w p 57 (by
  change p < w 2 + w 4 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (13/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/2:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3/2:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/4:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (3/2:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3/4:ℝ)*(e15) + (5/2:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c184 := l0 w p 58 (by
  change p < w 2 + w 5 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (2/3:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (5/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (8/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (4/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (e20) + (7/3:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c185 := l0 w p 59 (by
  change p < w 2 + w 5 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (1/3:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (4/3:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (2/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (5/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (1/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (4/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (2/3:ℝ)*((iso 8).1) + (1/3:ℝ)*(e10) + (7/3:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c186 := l0 w p 60 (by
  change p < w 2 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c187 := l0 w p 61 (by
  change p < w 2 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (1/3:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (4/3:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (2/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (5/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (8/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (4/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (2/3:ℝ)*((iso 8).1) + (1/3:ℝ)*(e10) + (7/3:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c188 := l0 w p 62 (by
  change p < w 2 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c189 := l0 w p 63 (by
  change p < w 2 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (4)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c190 := l0 w p 64 (by
  change p < w 3 + w 4 + w 5
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (2)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (1/2:ℝ)*(e18) + (1/2:ℝ)*(e19) + (1/2:ℝ)*(e20) + (2)*(hlose)
  linarith only [total, hb, hlow])
 have c191 := l0 w p 65 (by
  change p < w 3 + w 4 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (5/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (4/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (e20) + (7/3:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c192 := l0 w p 66 (by
  change p < w 3 + w 4 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (2/3:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (5/3:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (8/3:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (4/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (4/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (1/3:ℝ)*((iso 8).1) + (2/3:ℝ)*(e17) + (7/3:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c193 := l0 w p 67 (by
  change p < w 3 + w 4 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (13/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3/2:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/4:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (3/2:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3/4:ℝ)*(e15) + (5/2:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c194 := l0 w p 68 (by
  change p < w 3 + w 5 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (5/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (8/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (4/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (e20) + (7/3:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c195 := l0 w p 69 (by
  change p < w 3 + w 5 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (2/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (5/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (1/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (4/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + ((iso 8).1) + (7/3:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c196 := l0 w p 70 (by
  change p < w 3 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c197 := l0 w p 71 (by
  change p < w 3 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (2/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (5/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (8/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (4/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + ((iso 8).1) + (7/3:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c198 := l0 w p 72 (by
  change p < w 3 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c199 := l0 w p 73 (by
  change p < w 3 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (4)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c200 := l0 w p 74 (by
  change p < w 4 + w 5 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (4)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (8/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (4/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (e20) + (7/3:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c201 := l0 w p 75 (by
  change p < w 4 + w 5 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (5/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (1/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (4/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + ((iso 8).1) + (7/3:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c202 := l0 w p 76 (by
  change p < w 4 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (4)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c203 := l0 w p 77 (by
  change p < w 4 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (5/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (8/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (4/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + ((iso 8).1) + (7/3:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c204 := l0 w p 78 (by
  change p < w 4 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (4)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c205 := l0 w p 79 (by
  change p < w 4 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (4)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (4)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c206 := l0 w p 80 (by
  change p < w 5 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (4)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (8/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (4/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + ((iso 8).1) + (7/3:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c207 := l0 w p 81 (by
  change p < w 5 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (4)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (5)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c208 := l0 w p 82 (by
  change p < w 5 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (4)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (5)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (4)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c209 := l0 w p 83 (by
  change p < w 6 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (4)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (5)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (6)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (4)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have U (j : Fin 210) : z w p j ≤ 1 := lu w p j
 have N (j : Fin 210) : 0 ≤ z w p j := ln w p j
 generalize he : z w p = zz at *
 have ep0 : (3/4:ℝ)*L3 zz + (1/4:ℝ)*L4 zz ≤ 27 := by
  dsimp only [L3, L4]
  linear_combination (3/4:ℝ)*(U 0) + (3/4:ℝ)*(U 1) + (3/4:ℝ)*(U 2) + (3/4:ℝ)*(U 3) + (3/4:ℝ)*(U 4) + (3/4:ℝ)*(U 5) + (3/4:ℝ)*(U 6) + (3/4:ℝ)*(U 7) + (3/4:ℝ)*(U 8) + (3/4:ℝ)*(U 9) + (3/4:ℝ)*(U 10) + (3/4:ℝ)*(U 11) + (3/4:ℝ)*(U 12) + (3/4:ℝ)*(U 13) + (3/4:ℝ)*(U 14) + (3/4:ℝ)*(U 15) + (3/4:ℝ)*(U 16) + (3/4:ℝ)*(U 17) + (3/4:ℝ)*(U 18) + (3/4:ℝ)*(U 19) + (3/4:ℝ)*(U 20) + (3/4:ℝ)*(U 21) + (3/4:ℝ)*(U 22) + (3/4:ℝ)*(U 23) + (3/4:ℝ)*(U 24) + (3/4:ℝ)*(U 25) + (3/4:ℝ)*(U 26) + (3/4:ℝ)*(U 27) + (3/4:ℝ)*(U 28) + (3/4:ℝ)*(U 29) + (3/4:ℝ)*(U 30) + (3/4:ℝ)*(U 31) + (3/4:ℝ)*(U 32) + (3/4:ℝ)*(U 33) + (3/4:ℝ)*(U 34) + (3/4:ℝ)*(U 49) + (1/4:ℝ)*c36 + (1/4:ℝ)*c37 + (1/4:ℝ)*c38 + (1/4:ℝ)*c39 + (1/4:ℝ)*c40 + (1/4:ℝ)*c41 + (1/4:ℝ)*c42 + (1/4:ℝ)*c43 + (1/4:ℝ)*c44 + (1/4:ℝ)*c45 + (1/4:ℝ)*c46 + (1/4:ℝ)*c47 + (1/4:ℝ)*c48 + (1/4:ℝ)*c49 + (1/4:ℝ)*c50 + (1/4:ℝ)*c51 + (1/4:ℝ)*c52 + (1/4:ℝ)*c53 + (1/4:ℝ)*c54 + (1/4:ℝ)*c55 + (1/4:ℝ)*c56 + (1/4:ℝ)*c57 + (1/4:ℝ)*c58 + (1/4:ℝ)*c59 + (1/4:ℝ)*c60 + (1/4:ℝ)*c61 + (1/4:ℝ)*c62 + (1/4:ℝ)*c63 + (1/4:ℝ)*c64 + (1/4:ℝ)*c65 + (1/4:ℝ)*c66 + (1/4:ℝ)*c67 + (1/4:ℝ)*c68 + (1/4:ℝ)*c69 + (1/4:ℝ)*c70 + (1/4:ℝ)*c71 + (1/4:ℝ)*c72 + (1/4:ℝ)*c73 + (1/4:ℝ)*c74 + (1/4:ℝ)*c75 + (1/4:ℝ)*c76 + (1/4:ℝ)*c77 + (1/4:ℝ)*c78 + (1/4:ℝ)*c79 + (1/4:ℝ)*c80 + (1/4:ℝ)*c81 + (1/4:ℝ)*c82 + (1/4:ℝ)*c83 + (1/4:ℝ)*c84 + (1/4:ℝ)*c85 + (1/4:ℝ)*c86 + (1/4:ℝ)*c87 + (1/4:ℝ)*c88 + (1/4:ℝ)*c89 + (1/4:ℝ)*c90 + (1/4:ℝ)*c91 + (1/4:ℝ)*c92 + (1/4:ℝ)*c93 + (1/4:ℝ)*c94 + (1/4:ℝ)*c95 + (1/4:ℝ)*c96 + (1/4:ℝ)*c97 + (1/4:ℝ)*c98 + (1/4:ℝ)*c99 + (1/4:ℝ)*c100 + (1/4:ℝ)*c101 + (1/4:ℝ)*c102 + (1/4:ℝ)*c103 + (1/4:ℝ)*c104 + (1/4:ℝ)*c105 + (1/4:ℝ)*c106 + (1/4:ℝ)*c107 + (1/4:ℝ)*c108 + (1/4:ℝ)*c109 + (1/4:ℝ)*c110 + (1/4:ℝ)*c111 + (1/4:ℝ)*c112 + (1/4:ℝ)*c113 + (1/4:ℝ)*c114 + (1/4:ℝ)*c115 + (1/4:ℝ)*c116 + (1/4:ℝ)*c117 + (1/4:ℝ)*c118 + (1/4:ℝ)*c119 + (1/4:ℝ)*c120 + (1/4:ℝ)*c121 + (1/4:ℝ)*c122 + (1/4:ℝ)*c123 + (1/4:ℝ)*c124 + (1/4:ℝ)*c125 + (1/4:ℝ)*c126 + (1/4:ℝ)*c127 + (1/4:ℝ)*c128 + (1/4:ℝ)*c129 + (1/4:ℝ)*c130 + (1/4:ℝ)*c131 + (1/4:ℝ)*c132 + (1/4:ℝ)*c133 + (1/4:ℝ)*c134 + (1/4:ℝ)*c135 + (1/4:ℝ)*c136 + (1/4:ℝ)*c137 + (1/4:ℝ)*c138 + (1/4:ℝ)*c139 + (1/4:ℝ)*c140 + (1/4:ℝ)*c141 + (1/4:ℝ)*c142 + (1/4:ℝ)*c143 + (1/4:ℝ)*c144 + (1/4:ℝ)*c145 + (1/4:ℝ)*c146 + (1/4:ℝ)*c147 + (1/4:ℝ)*c148 + (1/4:ℝ)*c149 + (1/4:ℝ)*c150 + (1/4:ℝ)*c151 + (1/4:ℝ)*c152 + (1/4:ℝ)*c153 + (1/4:ℝ)*c154 + (1/4:ℝ)*c155 + (1/4:ℝ)*c156 + (1/4:ℝ)*c157 + (1/4:ℝ)*c158 + (1/4:ℝ)*c159 + (1/4:ℝ)*c160 + (1/4:ℝ)*c161 + (3/4:ℝ)*c162 + (3/4:ℝ)*c163 + (3/4:ℝ)*c164 + (3/4:ℝ)*c165 + (3/4:ℝ)*c166 + (3/4:ℝ)*c167 + (3/4:ℝ)*c168 + (3/4:ℝ)*c169 + (3/4:ℝ)*c170 + (3/4:ℝ)*c171 + (3/4:ℝ)*c172 + (3/4:ℝ)*c173 + (3/4:ℝ)*c174 + (3/4:ℝ)*c175 + (3/4:ℝ)*c176 + (3/4:ℝ)*c177 + (3/4:ℝ)*c178 + (3/4:ℝ)*c179 + (3/4:ℝ)*c180 + (3/4:ℝ)*c181 + (3/4:ℝ)*c182 + (3/4:ℝ)*c183 + (3/4:ℝ)*c184 + (3/4:ℝ)*c185 + (3/4:ℝ)*c186 + (3/4:ℝ)*c187 + (3/4:ℝ)*c188 + (3/4:ℝ)*c189 + (3/4:ℝ)*c190 + (3/4:ℝ)*c191 + (3/4:ℝ)*c192 + (3/4:ℝ)*c193 + (3/4:ℝ)*c194 + (3/4:ℝ)*c195 + (3/4:ℝ)*c196 + (3/4:ℝ)*c197 + (3/4:ℝ)*c198 + (3/4:ℝ)*c199 + (3/4:ℝ)*c200 + (3/4:ℝ)*c201 + (3/4:ℝ)*c202 + (3/4:ℝ)*c203 + (3/4:ℝ)*c204 + (3/4:ℝ)*c205 + (3/4:ℝ)*c206 + (3/4:ℝ)*c207 + (3/4:ℝ)*c208 + (3/4:ℝ)*c209
 have ep1 : (5/7:ℝ)*L3 zz + (2/7:ℝ)*L4 zz ≤ (180:ℝ)/7 := by
  dsimp only [L3, L4]
  linear_combination (5/7:ℝ)*(U 0) + (5/7:ℝ)*(U 1) + (5/7:ℝ)*(U 2) + (5/7:ℝ)*(U 3) + (5/7:ℝ)*(U 4) + (5/7:ℝ)*(U 5) + (5/7:ℝ)*(U 6) + (5/7:ℝ)*(U 7) + (5/7:ℝ)*(U 8) + (5/7:ℝ)*(U 9) + (5/7:ℝ)*(U 10) + (5/7:ℝ)*(U 11) + (5/7:ℝ)*(U 12) + (5/7:ℝ)*(U 13) + (5/7:ℝ)*(U 14) + (5/7:ℝ)*(U 15) + (5/7:ℝ)*(U 16) + (5/7:ℝ)*(U 17) + (5/7:ℝ)*(U 18) + (5/7:ℝ)*(U 19) + (5/7:ℝ)*(U 20) + (5/7:ℝ)*(U 21) + (5/7:ℝ)*(U 22) + (5/7:ℝ)*(U 23) + (5/7:ℝ)*(U 24) + (5/7:ℝ)*(U 25) + (5/7:ℝ)*(U 26) + (5/7:ℝ)*(U 27) + (5/7:ℝ)*(U 28) + (5/7:ℝ)*(U 29) + (5/7:ℝ)*(U 30) + (5/7:ℝ)*(U 31) + (5/7:ℝ)*(U 32) + (5/7:ℝ)*(U 33) + (5/7:ℝ)*(U 34) + (5/7:ℝ)*(U 49) + (2/7:ℝ)*c36 + (2/7:ℝ)*c37 + (2/7:ℝ)*c38 + (2/7:ℝ)*c39 + (2/7:ℝ)*c40 + (2/7:ℝ)*c41 + (2/7:ℝ)*c42 + (2/7:ℝ)*c43 + (2/7:ℝ)*c44 + (2/7:ℝ)*c45 + (2/7:ℝ)*c46 + (2/7:ℝ)*c47 + (2/7:ℝ)*c48 + (2/7:ℝ)*c49 + (2/7:ℝ)*c50 + (2/7:ℝ)*c51 + (2/7:ℝ)*c52 + (2/7:ℝ)*c53 + (2/7:ℝ)*c54 + (2/7:ℝ)*c55 + (2/7:ℝ)*c56 + (2/7:ℝ)*c57 + (2/7:ℝ)*c58 + (2/7:ℝ)*c59 + (2/7:ℝ)*c60 + (2/7:ℝ)*c61 + (2/7:ℝ)*c62 + (2/7:ℝ)*c63 + (2/7:ℝ)*c64 + (2/7:ℝ)*c65 + (2/7:ℝ)*c66 + (2/7:ℝ)*c67 + (2/7:ℝ)*c68 + (2/7:ℝ)*c69 + (2/7:ℝ)*c70 + (2/7:ℝ)*c71 + (2/7:ℝ)*c72 + (2/7:ℝ)*c73 + (2/7:ℝ)*c74 + (2/7:ℝ)*c75 + (2/7:ℝ)*c76 + (2/7:ℝ)*c77 + (2/7:ℝ)*c78 + (2/7:ℝ)*c79 + (2/7:ℝ)*c80 + (2/7:ℝ)*c81 + (2/7:ℝ)*c82 + (2/7:ℝ)*c83 + (2/7:ℝ)*c84 + (2/7:ℝ)*c85 + (2/7:ℝ)*c86 + (2/7:ℝ)*c87 + (2/7:ℝ)*c88 + (2/7:ℝ)*c89 + (2/7:ℝ)*c90 + (2/7:ℝ)*c91 + (2/7:ℝ)*c92 + (2/7:ℝ)*c93 + (2/7:ℝ)*c94 + (2/7:ℝ)*c95 + (2/7:ℝ)*c96 + (2/7:ℝ)*c97 + (2/7:ℝ)*c98 + (2/7:ℝ)*c99 + (2/7:ℝ)*c100 + (2/7:ℝ)*c101 + (2/7:ℝ)*c102 + (2/7:ℝ)*c103 + (2/7:ℝ)*c104 + (2/7:ℝ)*c105 + (2/7:ℝ)*c106 + (2/7:ℝ)*c107 + (2/7:ℝ)*c108 + (2/7:ℝ)*c109 + (2/7:ℝ)*c110 + (2/7:ℝ)*c111 + (2/7:ℝ)*c112 + (2/7:ℝ)*c113 + (2/7:ℝ)*c114 + (2/7:ℝ)*c115 + (2/7:ℝ)*c116 + (2/7:ℝ)*c117 + (2/7:ℝ)*c118 + (2/7:ℝ)*c119 + (2/7:ℝ)*c120 + (2/7:ℝ)*c121 + (2/7:ℝ)*c122 + (2/7:ℝ)*c123 + (2/7:ℝ)*c124 + (2/7:ℝ)*c125 + (2/7:ℝ)*c126 + (2/7:ℝ)*c127 + (2/7:ℝ)*c128 + (2/7:ℝ)*c129 + (2/7:ℝ)*c130 + (2/7:ℝ)*c131 + (2/7:ℝ)*c132 + (2/7:ℝ)*c133 + (2/7:ℝ)*c134 + (2/7:ℝ)*c135 + (2/7:ℝ)*c136 + (2/7:ℝ)*c137 + (2/7:ℝ)*c138 + (2/7:ℝ)*c139 + (2/7:ℝ)*c140 + (2/7:ℝ)*c141 + (2/7:ℝ)*c142 + (2/7:ℝ)*c143 + (2/7:ℝ)*c144 + (2/7:ℝ)*c145 + (2/7:ℝ)*c146 + (2/7:ℝ)*c147 + (2/7:ℝ)*c148 + (2/7:ℝ)*c149 + (2/7:ℝ)*c150 + (2/7:ℝ)*c151 + (2/7:ℝ)*c152 + (2/7:ℝ)*c153 + (2/7:ℝ)*c154 + (2/7:ℝ)*c155 + (2/7:ℝ)*c156 + (2/7:ℝ)*c157 + (2/7:ℝ)*c158 + (2/7:ℝ)*c159 + (2/7:ℝ)*c160 + (2/7:ℝ)*c161 + (5/7:ℝ)*c162 + (5/7:ℝ)*c163 + (5/7:ℝ)*c164 + (5/7:ℝ)*c165 + (5/7:ℝ)*c166 + (5/7:ℝ)*c167 + (5/7:ℝ)*c168 + (5/7:ℝ)*c169 + (5/7:ℝ)*c170 + (5/7:ℝ)*c171 + (5/7:ℝ)*c172 + (5/7:ℝ)*c173 + (5/7:ℝ)*c174 + (5/7:ℝ)*c175 + (5/7:ℝ)*c176 + (5/7:ℝ)*c177 + (5/7:ℝ)*c178 + (5/7:ℝ)*c179 + (5/7:ℝ)*c180 + (5/7:ℝ)*c181 + (5/7:ℝ)*c182 + (5/7:ℝ)*c183 + (5/7:ℝ)*c184 + (5/7:ℝ)*c185 + (5/7:ℝ)*c186 + (5/7:ℝ)*c187 + (5/7:ℝ)*c188 + (5/7:ℝ)*c189 + (5/7:ℝ)*c190 + (5/7:ℝ)*c191 + (5/7:ℝ)*c192 + (5/7:ℝ)*c193 + (5/7:ℝ)*c194 + (5/7:ℝ)*c195 + (5/7:ℝ)*c196 + (5/7:ℝ)*c197 + (5/7:ℝ)*c198 + (5/7:ℝ)*c199 + (5/7:ℝ)*c200 + (5/7:ℝ)*c201 + (5/7:ℝ)*c202 + (5/7:ℝ)*c203 + (5/7:ℝ)*c204 + (5/7:ℝ)*c205 + (5/7:ℝ)*c206 + (5/7:ℝ)*c207 + (5/7:ℝ)*c208 + (5/7:ℝ)*c209
 have hleft : 0 ≤ (2:ℝ)/7-p := by linarith only [hlow]
 have hright : 0 ≤ p-(1/4:ℝ) := by linarith only [lo]
 have h0 := mul_le_mul_of_nonneg_left ep0 hleft
 have h1 := mul_le_mul_of_nonneg_left ep1 hright
 linear_combination (28)*h0 + (28)*h1
private def polynomial_0_lo (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (2:ℝ)/7) :
  p ≤ 0*p^2*(1-p)^7 + 84*p^3*(1-p)^6 + 126*p^4*(1-p)^5 - (36 + (-36)*p)*p^3*(1-p)^5 + 126*p^5*(1-p)^4 + 84*p^6*(1-p)^3 + 36*p^7*(1-p)^2 + 9*p^8*(1-p) + p^9 := by
 have hl : 0 ≤ (28*p-7) := by linarith
 have hr : 0 ≤ (8-28*p) := by linarith
 have certificate : 0*p^2*(1-p)^7 + 84*p^3*(1-p)^6 + 126*p^4*(1-p)^5 - (36 + (-36)*p)*p^3*(1-p)^5 + 126*p^5*(1-p)^4 + 84*p^6*(1-p)^3 + 36*p^7*(1-p)^2 + 9*p^8*(1-p) + p^9 - p =
  (3225/65536:ℝ)*(28*p-7)^0*(8-28*p)^9 +
  (226157/458752:ℝ)*(28*p-7)^1*(8-28*p)^8 +
  (109135/50176:ℝ)*(28*p-7)^2*(8-28*p)^7 +
  (975493/175616:ℝ)*(28*p-7)^3*(8-28*p)^6 +
  (1392025/153664:ℝ)*(28*p-7)^4*(8-28*p)^5 +
  (21065857/2151296:ℝ)*(28*p-7)^5*(8-28*p)^4 +
  (825964/117649:ℝ)*(28*p-7)^6*(8-28*p)^3 +
  (2652743/823543:ℝ)*(28*p-7)^7*(8-28*p)^2 +
  (19798783/23059204:ℝ)*(28*p-7)^8*(8-28*p)^1 +
  (4089630/40353607:ℝ)*(28*p-7)^9*(8-28*p)^0 := by ring
 apply sub_nonneg.mp
 rw [certificate]
 positivity
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
private def loss_bound_0_hi (w : Fin 9 → ℝ) (p : ℝ)
  (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
  (light : ∀ i, w i < p) (mono : Monotone w)
  (iso : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
  (lo : (2:ℝ)/7 ≤ p)
  (e0 : w 2+w 3 ≤ p)
  (e1 : w 2+w 4 ≤ p)
  (e2 : w 2+w 5 ≤ p)
  (e3 : w 2+w 6 ≤ p)
  (e4 : w 2+w 7 ≤ p)
  (e5 : w 2+w 8 ≤ p)
  (e6 : w 3+w 4 ≤ p)
  (e7 : w 3+w 5 ≤ p)
  (e8 : w 3+w 6 ≤ p)
  (e9 : w 3+w 7 ≤ p)
  (e10 : w 3+w 8 ≤ p)
  (e11 : w 4+w 5 ≤ p)
  (e12 : w 4+w 6 ≤ p)
  (e13 : w 4+w 7 ≤ p)
  (e14 : w 4+w 8 ≤ p)
  (e15 : w 5+w 6 ≤ p)
  (e16 : w 5+w 7 ≤ p)
  (e17 : w 5+w 8 ≤ p)
  (e18 : w 6+w 7 ≤ p)
  (e19 : w 6+w 8 ≤ p)
  (e20 : w 7+w 8 ≤ p) :
  (1-p)*L3 (z w p) + p*L4 (z w p) ≤ (49 + (-28)*p) := by
 have total : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 = 1 := by
  simpa [Fin.sum_univ_succ, add_assoc] using hs
 have c20 := l2 w p 18 142 (by
  change 2*p < (w 0 + w 4 + w 5) + (w 1 + w 2 + w 3 + w 6)
  linarith only [total, hi, e20])
 have c21 := l2 w p 18 143 (by
  change 2*p < (w 0 + w 4 + w 5) + (w 1 + w 2 + w 3 + w 7)
  linarith only [total, hi, e19])
 have c22 := l2 w p 18 144 (by
  change 2*p < (w 0 + w 4 + w 5) + (w 1 + w 2 + w 3 + w 8)
  linarith only [total, hi, e18])
 have c23 := l2 w p 20 141 (by
  change 2*p < (w 0 + w 4 + w 7) + (w 1 + w 2 + w 3 + w 5)
  linarith only [total, hi, e19])
 have c24 := l2 w p 22 140 (by
  change 2*p < (w 0 + w 5 + w 6) + (w 1 + w 2 + w 3 + w 4)
  linarith only [total, hi, e20])
 have c25 := l2 w p 24 143 (by
  change 2*p < (w 0 + w 5 + w 8) + (w 1 + w 2 + w 3 + w 7)
  linarith only [total, hi, e12])
 have c26 := l2 w p 31 120 (by
  change 2*p < (w 1 + w 2 + w 6) + (w 0 + w 3 + w 4 + w 5)
  linarith only [total, hi, e20])
 have c27 := l2 w p 36 110 (by
  change 2*p < (w 1 + w 3 + w 6) + (w 0 + w 2 + w 4 + w 5)
  linarith only [total, hi, e20])
 have c28 := l2 w p 39 107 (by
  change 2*p < (w 1 + w 4 + w 5) + (w 0 + w 2 + w 3 + w 6)
  linarith only [total, hi, e20])
 have c29 := l2 w p 39 109 (by
  change 2*p < (w 1 + w 4 + w 5) + (w 0 + w 2 + w 3 + w 8)
  linarith only [total, hi, e18])
 have c30 := l2 w p 41 106 (by
  change 2*p < (w 1 + w 4 + w 7) + (w 0 + w 2 + w 3 + w 5)
  linarith only [total, hi, e19])
 have c31 := l2 w p 43 108 (by
  change 2*p < (w 1 + w 5 + w 6) + (w 0 + w 2 + w 3 + w 7)
  linarith only [total, hi, e14])
 have c32 := l2 w p 45 108 (by
  change 2*p < (w 1 + w 5 + w 8) + (w 0 + w 2 + w 3 + w 7)
  linarith only [total, hi, e12])
 have c33 := l2 w p 46 105 (by
  change 2*p < (w 1 + w 6 + w 7) + (w 0 + w 2 + w 3 + w 4)
  linarith only [total, hi, e17])
 have c34 := l3 w p 49 43 27 (by
  change 3*p < (w 2 + w 3 + w 4) + (w 1 + w 5 + w 6) + (w 0 + w 7 + w 8)
  linarith only [total, hi])
 have c35 := l2 w p 49 100 (by
  change 2*p < (w 2 + w 3 + w 4) + (w 0 + w 1 + w 5 + w 7)
  linarith only [total, hi, e19])
 have c36 := l3 w p 50 41 26 (by
  change 3*p < (w 2 + w 3 + w 5) + (w 1 + w 4 + w 7) + (w 0 + w 6 + w 8)
  linarith only [total, hi])
 have c37 := l3 w p 50 42 25 (by
  change 3*p < (w 2 + w 3 + w 5) + (w 1 + w 4 + w 8) + (w 0 + w 6 + w 7)
  linarith only [total, hi])
 have c38 := l2 w p 50 104 (by
  change 2*p < (w 2 + w 3 + w 5) + (w 0 + w 1 + w 7 + w 8)
  linarith only [total, hi, e12])
 have c39 := l3 w p 51 44 21 (by
  change 3*p < (w 2 + w 3 + w 6) + (w 1 + w 5 + w 7) + (w 0 + w 4 + w 8)
  linarith only [total, hi])
 have c40 := l2 w p 51 95 (by
  change 2*p < (w 2 + w 3 + w 6) + (w 0 + w 1 + w 4 + w 5)
  linarith only [total, hi, e20])
 have c41 := l3 w p 52 43 21 (by
  change 3*p < (w 2 + w 3 + w 7) + (w 1 + w 5 + w 6) + (w 0 + w 4 + w 8)
  linarith only [total, hi])
 have c42 := l2 w p 52 95 (by
  change 2*p < (w 2 + w 3 + w 7) + (w 0 + w 1 + w 4 + w 5)
  linarith only [total, hi, e19])
 have c43 := l2 w p 52 96 (by
  change 2*p < (w 2 + w 3 + w 7) + (w 0 + w 1 + w 4 + w 6)
  linarith only [total, hi, e17])
 have c44 := l3 w p 53 40 23 (by
  change 3*p < (w 2 + w 3 + w 8) + (w 1 + w 4 + w 6) + (w 0 + w 5 + w 7)
  linarith only [total, hi])
 have c45 := l3 w p 53 41 22 (by
  change 3*p < (w 2 + w 3 + w 8) + (w 1 + w 4 + w 7) + (w 0 + w 5 + w 6)
  linarith only [total, hi])
 have c46 := l3 w p 53 44 19 (by
  change 3*p < (w 2 + w 3 + w 8) + (w 1 + w 5 + w 7) + (w 0 + w 4 + w 6)
  linarith only [total, hi])
 have c47 := l3 w p 54 47 16 (by
  change 3*p < (w 2 + w 4 + w 5) + (w 1 + w 6 + w 8) + (w 0 + w 3 + w 7)
  linarith only [total, hi])
 have c48 := l3 w p 55 35 27 (by
  change 3*p < (w 2 + w 4 + w 6) + (w 1 + w 3 + w 5) + (w 0 + w 7 + w 8)
  linarith only [total, hi])
 have c49 := l2 w p 55 93 (by
  change 2*p < (w 2 + w 4 + w 6) + (w 0 + w 1 + w 3 + w 7)
  linarith only [total, hi, e17])
 have c50 := l2 w p 55 94 (by
  change 2*p < (w 2 + w 4 + w 6) + (w 0 + w 1 + w 3 + w 8)
  linarith only [total, hi, e16])
 have c51 := l2 w p 56 92 (by
  change 2*p < (w 2 + w 4 + w 7) + (w 0 + w 1 + w 3 + w 6)
  linarith only [total, hi, e17])
 have c52 := l2 w p 56 94 (by
  change 2*p < (w 2 + w 4 + w 7) + (w 0 + w 1 + w 3 + w 8)
  linarith only [total, hi, e15])
 have c53 := l2 w p 56 99 (by
  change 2*p < (w 2 + w 4 + w 7) + (w 0 + w 1 + w 5 + w 6)
  linarith only [total, hi, e10])
 have c54 := l3 w p 57 36 23 (by
  change 3*p < (w 2 + w 4 + w 8) + (w 1 + w 3 + w 6) + (w 0 + w 5 + w 7)
  linarith only [total, hi])
 have c55 := l3 w p 57 46 14 (by
  change 3*p < (w 2 + w 4 + w 8) + (w 1 + w 6 + w 7) + (w 0 + w 3 + w 5)
  linarith only [total, hi])
 have c56 := l3 w p 58 48 13 (by
  change 3*p < (w 2 + w 5 + w 6) + (w 1 + w 7 + w 8) + (w 0 + w 3 + w 4)
  linarith only [total, hi])
 have c57 := l3 w p 59 38 19 (by
  change 3*p < (w 2 + w 5 + w 7) + (w 1 + w 3 + w 8) + (w 0 + w 4 + w 6)
  linarith only [total, hi])
 have c58 := l3 w p 59 40 17 (by
  change 3*p < (w 2 + w 5 + w 7) + (w 1 + w 4 + w 6) + (w 0 + w 3 + w 8)
  linarith only [total, hi])
 have c59 := l2 w p 59 90 (by
  change 2*p < (w 2 + w 5 + w 7) + (w 0 + w 1 + w 3 + w 4)
  linarith only [total, hi, e19])
 have c60 := l3 w p 61 34 24 (by
  change 3*p < (w 2 + w 6 + w 7) + (w 1 + w 3 + w 4) + (w 0 + w 5 + w 8)
  linarith only [total, hi])
 have c61 := l3 w p 61 39 17 (by
  change 3*p < (w 2 + w 6 + w 7) + (w 1 + w 4 + w 5) + (w 0 + w 3 + w 8)
  linarith only [total, hi])
 have c62 := l2 w p 61 90 (by
  change 2*p < (w 2 + w 6 + w 7) + (w 0 + w 1 + w 3 + w 4)
  linarith only [total, hi, e17])
 have c63 := l2 w p 61 98 (by
  change 2*p < (w 2 + w 6 + w 7) + (w 0 + w 1 + w 4 + w 8)
  linarith only [total, hi, e7])
 have c64 := l2 w p 64 87 (by
  change 2*p < (w 3 + w 4 + w 5) + (w 0 + w 1 + w 2 + w 6)
  linarith only [total, hi, e20])
 have c65 := l2 w p 64 89 (by
  change 2*p < (w 3 + w 4 + w 5) + (w 0 + w 1 + w 2 + w 8)
  linarith only [total, hi, e18])
 have c66 := l2 w p 64 102 (by
  change 2*p < (w 3 + w 4 + w 5) + (w 0 + w 1 + w 6 + w 7)
  linarith only [total, hi, e5])
 have c67 := l3 w p 65 45 11 (by
  change 3*p < (w 3 + w 4 + w 6) + (w 1 + w 5 + w 8) + (w 0 + w 2 + w 7)
  linarith only [total, hi])
 have c68 := l2 w p 65 89 (by
  change 2*p < (w 3 + w 4 + w 6) + (w 0 + w 1 + w 2 + w 8)
  linarith only [total, hi, e16])
 have c69 := l3 w p 66 30 26 (by
  change 3*p < (w 3 + w 4 + w 7) + (w 1 + w 2 + w 5) + (w 0 + w 6 + w 8)
  linarith only [total, hi])
 have c70 := l2 w p 66 86 (by
  change 2*p < (w 3 + w 4 + w 7) + (w 0 + w 1 + w 2 + w 5)
  linarith only [total, hi, e19])
 have c71 := l3 w p 67 30 25 (by
  change 3*p < (w 3 + w 4 + w 8) + (w 1 + w 2 + w 5) + (w 0 + w 6 + w 7)
  linarith only [total, hi])
 have c72 := l3 w p 67 32 22 (by
  change 3*p < (w 3 + w 4 + w 8) + (w 1 + w 2 + w 7) + (w 0 + w 5 + w 6)
  linarith only [total, hi])
 have c73 := l3 w p 68 33 20 (by
  change 3*p < (w 3 + w 5 + w 6) + (w 1 + w 2 + w 8) + (w 0 + w 4 + w 7)
  linarith only [total, hi])
 have c74 := l2 w p 68 85 (by
  change 2*p < (w 3 + w 5 + w 6) + (w 0 + w 1 + w 2 + w 4)
  linarith only [total, hi, e20])
 have c75 := l3 w p 69 33 19 (by
  change 3*p < (w 3 + w 5 + w 7) + (w 1 + w 2 + w 8) + (w 0 + w 4 + w 6)
  linarith only [total, hi])
 have c76 := l2 w p 69 96 (by
  change 2*p < (w 3 + w 5 + w 7) + (w 0 + w 1 + w 4 + w 6)
  linarith only [total, hi, e5])
 have c77 := l2 w p 69 103 (by
  change 2*p < (w 3 + w 5 + w 7) + (w 0 + w 1 + w 6 + w 8)
  linarith only [total, hi, e1])
 have c78 := l3 w p 71 42 9 (by
  change 3*p < (w 3 + w 6 + w 7) + (w 1 + w 4 + w 8) + (w 0 + w 2 + w 5)
  linarith only [total, hi])
 have c79 := l2 w p 71 101 (by
  change 2*p < (w 3 + w 6 + w 7) + (w 0 + w 1 + w 5 + w 8)
  linarith only [total, hi, e1])
 have c80 := l3 w p 74 38 11 (by
  change 3*p < (w 4 + w 5 + w 6) + (w 1 + w 3 + w 8) + (w 0 + w 2 + w 7)
  linarith only [total, hi])
 have c81 := l2 w p 74 88 (by
  change 2*p < (w 4 + w 5 + w 6) + (w 0 + w 1 + w 2 + w 7)
  linarith only [total, hi, e10])
 have c82 := l2 w p 74 104 (by
  change 2*p < (w 4 + w 5 + w 6) + (w 0 + w 1 + w 7 + w 8)
  linarith only [total, hi, e0])
 have c83 := l3 w p 75 31 17 (by
  change 3*p < (w 4 + w 5 + w 7) + (w 1 + w 2 + w 6) + (w 0 + w 3 + w 8)
  linarith only [total, hi])
 have c84 := l2 w p 75 84 (by
  change 2*p < (w 4 + w 5 + w 7) + (w 0 + w 1 + w 2 + w 3)
  linarith only [total, hi, e19])
 have c85 := l3 w p 77 28 24 (by
  change 3*p < (w 4 + w 6 + w 7) + (w 1 + w 2 + w 3) + (w 0 + w 5 + w 8)
  linarith only [total, hi])
 have c86 := l2 w p 77 91 (by
  change 2*p < (w 4 + w 6 + w 7) + (w 0 + w 1 + w 3 + w 5)
  linarith only [total, hi, e5])
 have c87 := l3 w p 80 34 12 (by
  change 3*p < (w 5 + w 6 + w 7) + (w 1 + w 3 + w 4) + (w 0 + w 2 + w 8)
  linarith only [total, hi])
 have c88 := l0 w p 60 (by
  change p < w 2 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c89 := l0 w p 62 (by
  change p < w 2 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c90 := l0 w p 63 (by
  change p < w 2 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (4)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c91 := l0 w p 70 (by
  change p < w 3 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c92 := l0 w p 72 (by
  change p < w 3 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c93 := l0 w p 73 (by
  change p < w 3 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (4)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c94 := l0 w p 76 (by
  change p < w 4 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (4)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c95 := l0 w p 78 (by
  change p < w 4 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (4)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c96 := l0 w p 79 (by
  change p < w 4 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (4)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (4)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c97 := l0 w p 81 (by
  change p < w 5 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (4)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (5)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c98 := l0 w p 82 (by
  change p < w 5 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (4)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (5)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (4)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c99 := l0 w p 83 (by
  change p < w 6 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (4)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (5)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (6)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (4)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c100 := l0 w p 111 (by
  change p < w 0 + w 2 + w 4 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (5:Fin 9) ≤ 6 by decide)) + (e20) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c101 := l0 w p 112 (by
  change p < w 0 + w 2 + w 4 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (e17) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c102 := l0 w p 113 (by
  change p < w 0 + w 2 + w 4 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (e15) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c103 := l0 w p 114 (by
  change p < w 0 + w 2 + w 5 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (5:Fin 9) ≤ 6 by decide)) + (e20) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c104 := l0 w p 115 (by
  change p < w 0 + w 2 + w 5 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (e10) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c105 := l0 w p 116 (by
  change p < w 0 + w 2 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (e12) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c106 := l0 w p 117 (by
  change p < w 0 + w 2 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (2)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (e10) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c107 := l0 w p 118 (by
  change p < w 0 + w 2 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (e6) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c108 := l0 w p 119 (by
  change p < w 0 + w 2 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (5:Fin 9) ≤ 6 by decide)) + (2)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (e6) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c109 := l0 w p 121 (by
  change p < w 0 + w 3 + w 4 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (5:Fin 9) ≤ 6 by decide)) + (e20) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c110 := l0 w p 122 (by
  change p < w 0 + w 3 + w 4 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (e17) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c111 := l0 w p 123 (by
  change p < w 0 + w 3 + w 4 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (e15) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c112 := l0 w p 124 (by
  change p < w 0 + w 3 + w 5 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (5:Fin 9) ≤ 6 by decide)) + (e20) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c113 := l0 w p 125 (by
  change p < w 0 + w 3 + w 5 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + ((iso 8).2) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c114 := l0 w p 126 (by
  change p < w 0 + w 3 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (1/2:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (3/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (7/4:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (1/4:ℝ)*(e20) + (5/2:ℝ)*(hlose) + (3/2:ℝ)*(hw 0)
  linarith only [total, hb, hi])
 have c115 := l0 w p 127 (by
  change p < w 0 + w 3 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (2)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + ((iso 8).2) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c116 := l0 w p 128 (by
  change p < w 0 + w 3 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (8/3:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (1/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (4/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (7/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (2/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (5/3:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (8/3:ℝ)*(hlose) + (5/3:ℝ)*(hw 0)
  linarith only [total, hb, hi])
 have c117 := l0 w p 129 (by
  change p < w 0 + w 3 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (8/3:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (1/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (4/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (7/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (10/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (5/3:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (8/3:ℝ)*(hlose) + (5/3:ℝ)*(hw 0)
  linarith only [total, hb, hi])
 have c118 := l0 w p 130 (by
  change p < w 0 + w 4 + w 5 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (5:Fin 9) ≤ 6 by decide)) + (e20) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c119 := l0 w p 131 (by
  change p < w 0 + w 4 + w 5 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (2:Fin 9) ≤ 3 by decide)) + (2)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + ((iso 8).2) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c120 := l0 w p 132 (by
  change p < w 0 + w 4 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (3/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (3/2:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (1/4:ℝ)*(e18) + (5/2:ℝ)*(hlose) + (3/2:ℝ)*(hw 0)
  linarith only [total, hb, hi])
 have c121 := l0 w p 133 (by
  change p < w 0 + w 4 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (2:Fin 9) ≤ 3 by decide)) + (2)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (2)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + ((iso 8).2) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c122 := l0 w p 134 (by
  change p < w 0 + w 4 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (8/3:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (4/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (7/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (2/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (5/3:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (8/3:ℝ)*(hlose) + (5/3:ℝ)*(hw 0)
  linarith only [total, hb, hi])
 have c123 := l0 w p 135 (by
  change p < w 0 + w 4 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (8/3:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (4/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (7/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (10/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (5/3:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (8/3:ℝ)*(hlose) + (5/3:ℝ)*(hw 0)
  linarith only [total, hb, hi])
 have c124 := l0 w p 136 (by
  change p < w 0 + w 5 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (2:Fin 9) ≤ 3 by decide)) + (2)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (3)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (2)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + ((iso 8).2) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c125 := l0 w p 137 (by
  change p < w 0 + w 5 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (8/3:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (4)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (7/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (2/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (5/3:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (8/3:ℝ)*(hlose) + (5/3:ℝ)*(hw 0)
  linarith only [total, hb, hi])
 have c126 := l0 w p 138 (by
  change p < w 0 + w 5 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (8/3:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (4)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (7/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (10/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (5/3:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (8/3:ℝ)*(hlose) + (5/3:ℝ)*(hw 0)
  linarith only [total, hb, hi])
 have c127 := l0 w p 139 (by
  change p < w 0 + w 6 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (8/3:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (4)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (5)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (10/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (5/3:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (8/3:ℝ)*(hlose) + (5/3:ℝ)*(hw 0)
  linarith only [total, hb, hi])
 have c128 := l0 w p 145 (by
  change p < w 1 + w 2 + w 4 + w 5
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/2:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (1/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (1/2:ℝ)*(e18) + (e20) + (3/2:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c129 := l0 w p 146 (by
  change p < w 1 + w 2 + w 4 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/2:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/2:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/2:ℝ)*(e10) + (1/2:ℝ)*(e16) + (1/2:ℝ)*(e20) + (3/2:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c130 := l0 w p 147 (by
  change p < w 1 + w 2 + w 4 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/2:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/2:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (1/2:ℝ)*(e7) + (1/2:ℝ)*(e17) + (1/2:ℝ)*(e19) + (3/2:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c131 := l0 w p 148 (by
  change p < w 1 + w 2 + w 4 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/2:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/2:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/2:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (1/2:ℝ)*(e7) + (1/2:ℝ)*(e15) + (1/2:ℝ)*(e18) + (3/2:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c132 := l0 w p 149 (by
  change p < w 1 + w 2 + w 5 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/2:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/2:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (1/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/2:ℝ)*(e6) + (e20) + (3/2:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c133 := l0 w p 150 (by
  change p < w 1 + w 2 + w 5 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/2:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (1/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (1/2:ℝ)*(e6) + (1/2:ℝ)*(e10) + (1/2:ℝ)*(e19) + (3/2:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c134 := l0 w p 151 (by
  change p < w 1 + w 2 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/2:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (1/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (1/2:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3/4:ℝ)*(e6) + (3/4:ℝ)*(e18) + (3/2:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c135 := l0 w p 152 (by
  change p < w 1 + w 2 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/2:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (5:Fin 9) ≤ 6 by decide)) + (1/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (1/2:ℝ)*(e6) + (1/2:ℝ)*(e10) + (1/2:ℝ)*(e14) + (3/2:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c136 := l0 w p 153 (by
  change p < w 1 + w 2 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/2:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/2:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (e6) + (1/2:ℝ)*(e16) + (3/2:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c137 := l0 w p 154 (by
  change p < w 1 + w 2 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/2:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (1/2:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (e6) + (1/2:ℝ)*(e15) + (3/2:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c138 := l0 w p 155 (by
  change p < w 1 + w 3 + w 4 + w 5
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/2:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3/2:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (1/2:ℝ)*(e18) + (1/2:ℝ)*(e19) + (1/2:ℝ)*(e20) + (3/2:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c139 := l0 w p 156 (by
  change p < w 1 + w 3 + w 4 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (17/6:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/3:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (4/3:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (2/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (2/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/6:ℝ)*(e16) + (1/6:ℝ)*(e17) + (5/6:ℝ)*(e20) + (5/3:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c140 := l0 w p 157 (by
  change p < w 1 + w 3 + w 4 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (17/6:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/3:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (4/3:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (2/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (5/6:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (2/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (1/6:ℝ)*(e15) + (e19) + (5/3:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c141 := l0 w p 158 (by
  change p < w 1 + w 3 + w 4 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (17/6:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/3:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (4/3:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (2/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/6:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (2/3:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (5/6:ℝ)*(e15) + (1/3:ℝ)*(e18) + (5/3:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c142 := l0 w p 159 (by
  change p < w 1 + w 3 + w 5 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/4:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (5/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (1/2:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (3/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/4:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (e20) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c143 := l0 w p 160 (by
  change p < w 1 + w 3 + w 5 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (3/4:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (3/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (1/4:ℝ)*((iso 8).1) + (1/4:ℝ)*(e5) + (1/4:ℝ)*(e14) + (1/4:ℝ)*(e19) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c144 := l0 w p 161 (by
  change p < w 1 + w 3 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (5/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (1/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (1/2:ℝ)*(e18) + (2)*(hlose)
  linarith only [total, hb, hi])
 have c145 := l0 w p 162 (by
  change p < w 1 + w 3 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (3/4:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (3/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (1/4:ℝ)*((iso 8).1) + (1/4:ℝ)*(e5) + (1/2:ℝ)*(e14) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c146 := l0 w p 163 (by
  change p < w 1 + w 3 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (5/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (1/2:ℝ)*(e11) + (2)*(hlose)
  linarith only [total, hb, hi])
 have c147 := l0 w p 164 (by
  change p < w 1 + w 3 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (5/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (5:Fin 9) ≤ 6 by decide)) + (2)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (1/2:ℝ)*(e11) + (2)*(hlose)
  linarith only [total, hb, hi])
 have c148 := l0 w p 165 (by
  change p < w 1 + w 4 + w 5 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/4:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (5/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (9/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (3/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/4:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (e20) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c149 := l0 w p 166 (by
  change p < w 1 + w 4 + w 5 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (3/4:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (1/2:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3/2:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (3/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (1/4:ℝ)*((iso 8).1) + (1/2:ℝ)*(e5) + (1/4:ℝ)*(e19) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c150 := l0 w p 167 (by
  change p < w 1 + w 4 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (5/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (2)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (1/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (1/2:ℝ)*(e18) + (2)*(hlose)
  linarith only [total, hb, hi])
 have c151 := l0 w p 168 (by
  change p < w 1 + w 4 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (3/4:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (1/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (5/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (1/4:ℝ)*((iso 8).1) + (3/4:ℝ)*(e5) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c152 := l0 w p 169 (by
  change p < w 1 + w 4 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/3:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (2)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (2/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (5/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (4/3:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (7/3:ℝ)*(hlose) + (1/3:ℝ)*(hw 1)
  linarith only [total, hb, hi])
 have c153 := l0 w p 170 (by
  change p < w 1 + w 4 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/3:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (2)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (2/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (5/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (8/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (4/3:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (7/3:ℝ)*(hlose) + (1/3:ℝ)*(hw 1)
  linarith only [total, hb, hi])
 have c154 := l0 w p 171 (by
  change p < w 1 + w 5 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (3/4:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (1/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (5/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (9/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (1/4:ℝ)*((iso 8).1) + (3/4:ℝ)*(e5) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c155 := l0 w p 172 (by
  change p < w 1 + w 5 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/3:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (2)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (3)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (5/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (4/3:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (7/3:ℝ)*(hlose) + (1/3:ℝ)*(hw 1)
  linarith only [total, hb, hi])
 have c156 := l0 w p 173 (by
  change p < w 1 + w 5 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/3:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (2)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (3)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (5/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (8/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (4/3:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (7/3:ℝ)*(hlose) + (1/3:ℝ)*(hw 1)
  linarith only [total, hb, hi])
 have c157 := l0 w p 174 (by
  change p < w 1 + w 6 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/3:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (2)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (3)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (4)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (8/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (4/3:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (7/3:ℝ)*(hlose) + (1/3:ℝ)*(hw 1)
  linarith only [total, hb, hi])
 have c158 := l0 w p 175 (by
  change p < w 2 + w 3 + w 4 + w 5
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3/2:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (1/2:ℝ)*(e18) + (1/2:ℝ)*(e19) + (1/2:ℝ)*(e20) + (3/2:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c159 := l0 w p 176 (by
  change p < w 2 + w 3 + w 4 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (17/6:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (4/3:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (2/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (2/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/6:ℝ)*(e16) + (1/6:ℝ)*(e17) + (5/6:ℝ)*(e20) + (5/3:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c160 := l0 w p 177 (by
  change p < w 2 + w 3 + w 4 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (17/6:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (4/3:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (2/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (5/6:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (2/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (1/6:ℝ)*(e15) + (e19) + (5/3:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c161 := l0 w p 178 (by
  change p < w 2 + w 3 + w 4 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (17/6:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (4/3:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (2/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (2/3:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (5/6:ℝ)*(e15) + (1/6:ℝ)*(e16) + (1/6:ℝ)*(e18) + (5/3:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c162 := l0 w p 179 (by
  change p < w 2 + w 3 + w 5 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (5/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (1/2:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (3/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/4:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (e20) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c163 := l0 w p 180 (by
  change p < w 2 + w 3 + w 5 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (1/2:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (3/2:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (1/2:ℝ)*((iso 8).1) + (1/4:ℝ)*(e14) + (1/4:ℝ)*(e19) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c164 := l0 w p 181 (by
  change p < w 2 + w 3 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (5/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (1/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (1/2:ℝ)*(e18) + (2)*(hlose)
  linarith only [total, hb, hi])
 have c165 := l0 w p 182 (by
  change p < w 2 + w 3 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (1/2:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (3/2:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (1/2:ℝ)*((iso 8).1) + (1/2:ℝ)*(e14) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c166 := l0 w p 183 (by
  change p < w 2 + w 3 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (5/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (1/2:ℝ)*(e11) + (2)*(hlose)
  linarith only [total, hb, hi])
 have c167 := l0 w p 184 (by
  change p < w 2 + w 3 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (5/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (5:Fin 9) ≤ 6 by decide)) + (2)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (1/2:ℝ)*(e11) + (2)*(hlose)
  linarith only [total, hb, hi])
 have c168 := l0 w p 185 (by
  change p < w 2 + w 4 + w 5 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (5/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (9/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (3/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/4:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (e20) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c169 := l0 w p 186 (by
  change p < w 2 + w 4 + w 5 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (1/4:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (5/4:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/2:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3/2:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (3/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (3/4:ℝ)*((iso 8).1) + (1/4:ℝ)*(e19) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c170 := l0 w p 187 (by
  change p < w 2 + w 4 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (5/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (2)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (1/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (1/2:ℝ)*(e18) + (2)*(hlose)
  linarith only [total, hb, hi])
 have c171 := l0 w p 188 (by
  change p < w 2 + w 4 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (1/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (5/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + ((iso 8).1) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c172 := l0 w p 189 (by
  change p < w 2 + w 4 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (9/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (7/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (5/4:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (9/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c173 := l0 w p 190 (by
  change p < w 2 + w 4 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (9/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (7/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (5/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (5/4:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (9/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c174 := l0 w p 191 (by
  change p < w 2 + w 5 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (1/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (5/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (9/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + ((iso 8).1) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c175 := l0 w p 192 (by
  change p < w 2 + w 5 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (9/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (7/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (11/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (5/4:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (9/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c176 := l0 w p 193 (by
  change p < w 2 + w 5 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (9/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (7/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (11/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (5/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (5/4:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (9/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c177 := l0 w p 194 (by
  change p < w 2 + w 6 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (9/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (7/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (11/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (15/4:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (5/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (5/4:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (9/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c178 := l0 w p 195 (by
  change p < w 3 + w 4 + w 5 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (9/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (3/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/4:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (e20) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c179 := l0 w p 196 (by
  change p < w 3 + w 4 + w 5 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (1/4:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (5/4:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (9/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3/2:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (3/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (3/4:ℝ)*((iso 8).1) + (1/4:ℝ)*(e19) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c180 := l0 w p 197 (by
  change p < w 3 + w 4 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (5/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (2)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (1/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (1/2:ℝ)*(e18) + (2)*(hlose)
  linarith only [total, hb, hi])
 have c181 := l0 w p 198 (by
  change p < w 3 + w 4 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (5/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + ((iso 8).1) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c182 := l0 w p 199 (by
  change p < w 3 + w 4 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (9/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (7/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (5/4:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (9/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c183 := l0 w p 200 (by
  change p < w 3 + w 4 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (9/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (7/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (5/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (5/4:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (9/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c184 := l0 w p 201 (by
  change p < w 3 + w 5 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (5/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (9/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + ((iso 8).1) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c185 := l0 w p 202 (by
  change p < w 3 + w 5 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (9/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (7/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (11/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (5/4:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (9/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c186 := l0 w p 203 (by
  change p < w 3 + w 5 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (9/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (7/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (11/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (5/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (5/4:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (9/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c187 := l0 w p 204 (by
  change p < w 3 + w 6 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (9/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (7/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (11/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (15/4:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (5/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (5/4:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (9/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c188 := l0 w p 205 (by
  change p < w 4 + w 5 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (9/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + ((iso 8).1) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c189 := l0 w p 206 (by
  change p < w 4 + w 5 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (9/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (4)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (11/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (5/4:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (9/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c190 := l0 w p 207 (by
  change p < w 4 + w 5 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (9/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (4)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (11/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (5/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (5/4:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (9/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c191 := l0 w p 208 (by
  change p < w 4 + w 6 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (9/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (4)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (11/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (15/4:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (5/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (5/4:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (9/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c192 := l0 w p 209 (by
  change p < w 5 + w 6 + w 7 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (9/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (4)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (5)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (15/4:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (5/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (5/4:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (9/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c193 := lm w p 32 11 (by
  change w 0 + w 2 + w 7 ≤ w 1 + w 2 + w 7
  linarith only [mono (show (0:Fin 9) ≤ 1 by decide)])
 have c194 := lm w p 35 30 (by
  change w 1 + w 2 + w 5 ≤ w 1 + w 3 + w 5
  linarith only [mono (show (2:Fin 9) ≤ 3 by decide)])
 have c195 := lm w p 35 34 (by
  change w 1 + w 3 + w 4 ≤ w 1 + w 3 + w 5
  linarith only [mono (show (4:Fin 9) ≤ 5 by decide)])
 have c196 := lm w p 75 74 (by
  change w 4 + w 5 + w 6 ≤ w 4 + w 5 + w 7
  linarith only [mono (show (6:Fin 9) ≤ 7 by decide)])
 have c197 := lm w p 97 96 (by
  change w 0 + w 1 + w 4 + w 6 ≤ w 0 + w 1 + w 4 + w 7
  linarith only [mono (show (6:Fin 9) ≤ 7 by decide)])
 have c201 := l2 w p 19 141 (by
  change 2*p < (w 0 + w 4 + w 6) + (w 1 + w 2 + w 3 + w 5)
  linarith only [total, hi, e20])
 have c202 := l2 w p 19 143 (by
  change 2*p < (w 0 + w 4 + w 6) + (w 1 + w 2 + w 3 + w 7)
  linarith only [total, hi, e17])
 have c203 := l2 w p 40 109 (by
  change 2*p < (w 1 + w 4 + w 6) + (w 0 + w 2 + w 3 + w 8)
  linarith only [total, hi, e16])
 have c204 := l2 w p 48 106 (by
  change 2*p < (w 1 + w 7 + w 8) + (w 0 + w 2 + w 3 + w 5)
  linarith only [total, hi, e12])
 have c205 := l3 w p 49 46 24 (by
  change 3*p < (w 2 + w 3 + w 4) + (w 1 + w 6 + w 7) + (w 0 + w 5 + w 8)
  linarith only [total, hi])
 have c206 := l3 w p 50 40 27 (by
  change 3*p < (w 2 + w 3 + w 5) + (w 1 + w 4 + w 6) + (w 0 + w 7 + w 8)
  linarith only [total, hi])
 have c207 := l2 w p 53 97 (by
  change 2*p < (w 2 + w 3 + w 8) + (w 0 + w 1 + w 4 + w 7)
  linarith only [total, hi, e15])
 have c208 := l3 w p 54 46 17 (by
  change 3*p < (w 2 + w 4 + w 5) + (w 1 + w 6 + w 7) + (w 0 + w 3 + w 8)
  linarith only [total, hi])
 have c209 := l2 w p 55 100 (by
  change 2*p < (w 2 + w 4 + w 6) + (w 0 + w 1 + w 5 + w 7)
  linarith only [total, hi, e10])
 have c210 := l3 w p 57 35 25 (by
  change 3*p < (w 2 + w 4 + w 8) + (w 1 + w 3 + w 5) + (w 0 + w 6 + w 7)
  linarith only [total, hi])
 have c211 := l2 w p 57 92 (by
  change 2*p < (w 2 + w 4 + w 8) + (w 0 + w 1 + w 3 + w 6)
  linarith only [total, hi, e16])
 have c212 := l2 w p 57 102 (by
  change 2*p < (w 2 + w 4 + w 8) + (w 0 + w 1 + w 6 + w 7)
  linarith only [total, hi, e7])
 have c213 := l2 w p 58 90 (by
  change 2*p < (w 2 + w 5 + w 6) + (w 0 + w 1 + w 3 + w 4)
  linarith only [total, hi, e20])
 have c214 := l2 w p 59 92 (by
  change 2*p < (w 2 + w 5 + w 7) + (w 0 + w 1 + w 3 + w 6)
  linarith only [total, hi, e14])
 have c215 := l2 w p 64 88 (by
  change 2*p < (w 3 + w 4 + w 5) + (w 0 + w 1 + w 2 + w 7)
  linarith only [total, hi, e19])
 have c216 := l3 w p 67 31 23 (by
  change 3*p < (w 3 + w 4 + w 8) + (w 1 + w 2 + w 6) + (w 0 + w 5 + w 7)
  linarith only [total, hi])
 have c217 := l3 w p 67 43 11 (by
  change 3*p < (w 3 + w 4 + w 8) + (w 1 + w 5 + w 6) + (w 0 + w 2 + w 7)
  linarith only [total, hi])
 have c218 := l2 w p 67 102 (by
  change 2*p < (w 3 + w 4 + w 8) + (w 0 + w 1 + w 6 + w 7)
  linarith only [total, hi, e2])
 have c219 := l3 w p 69 42 10 (by
  change 3*p < (w 3 + w 5 + w 7) + (w 1 + w 4 + w 8) + (w 0 + w 2 + w 6)
  linarith only [total, hi])
 have c220 := l2 w p 69 85 (by
  change 2*p < (w 3 + w 5 + w 7) + (w 0 + w 1 + w 2 + w 4)
  linarith only [total, hi, e19])
 have c221 := l2 w p 71 86 (by
  change 2*p < (w 3 + w 6 + w 7) + (w 0 + w 1 + w 2 + w 5)
  linarith only [total, hi, e14])
 have c222 := l3 w p 74 32 17 (by
  change 3*p < (w 4 + w 5 + w 6) + (w 1 + w 2 + w 7) + (w 0 + w 3 + w 8)
  linarith only [total, hi])
 have c223 := l3 w p 75 47 7 (by
  change 3*p < (w 4 + w 5 + w 7) + (w 1 + w 6 + w 8) + (w 0 + w 2 + w 3)
  linarith only [total, hi])
 have c224 := l2 w p 75 103 (by
  change 2*p < (w 4 + w 5 + w 7) + (w 0 + w 1 + w 6 + w 8)
  linarith only [total, hi, e0])
 have c225 := lm w p 20 19 (by
  change w 0 + w 4 + w 6 ≤ w 0 + w 4 + w 7
  linarith only [mono (show (6:Fin 9) ≤ 7 by decide)])
 have c226 := lm w p 41 20 (by
  change w 0 + w 4 + w 7 ≤ w 1 + w 4 + w 7
  linarith only [mono (show (0:Fin 9) ≤ 1 by decide)])
 have c227 := lm w p 57 53 (by
  change w 2 + w 3 + w 8 ≤ w 2 + w 4 + w 8
  linarith only [mono (show (3:Fin 9) ≤ 4 by decide)])
 have U (j : Fin 210) : z w p j ≤ 1 := lu w p j
 have N (j : Fin 210) : 0 ≤ z w p j := ln w p j
 generalize he : z w p = zz at *
 have ep0 : (5/7:ℝ)*L3 zz + (2/7:ℝ)*L4 zz ≤ 41 := by
  dsimp only [L3, L4]
  linear_combination (5/7:ℝ)*(U 0) + (5/7:ℝ)*(U 1) + (5/7:ℝ)*(U 2) + (5/7:ℝ)*(U 3) + (5/7:ℝ)*(U 4) + (5/7:ℝ)*(U 5) + (5/7:ℝ)*(U 6) + (5/7:ℝ)*(U 7) + (5/7:ℝ)*(U 8) + (2/7:ℝ)*(U 9) + (5/7:ℝ)*(U 10) + (2/7:ℝ)*(U 14) + (5/7:ℝ)*(U 15) + (2/7:ℝ)*(U 28) + (5/7:ℝ)*(U 29) + (1/7:ℝ)*(U 31) + (1/7:ℝ)*(U 32) + (1/7:ℝ)*(U 35) + (1/7:ℝ)*(U 36) + (5/7:ℝ)*(U 37) + (2/7:ℝ)*c20 + (1/7:ℝ)*c21 + (2/7:ℝ)*c22 + (2/7:ℝ)*c23 + (2/7:ℝ)*c24 + (1/7:ℝ)*c25 + (2/7:ℝ)*c26 + (2/7:ℝ)*c27 + (2/7:ℝ)*c28 + (2/7:ℝ)*c29 + (2/7:ℝ)*c30 + (1/7:ℝ)*c31 + (1/7:ℝ)*c32 + (2/7:ℝ)*c33 + (3/7:ℝ)*c34 + (2/7:ℝ)*c35 + (2/7:ℝ)*c36 + (2/7:ℝ)*c37 + (1/7:ℝ)*c38 + (4/7:ℝ)*c39 + (1/7:ℝ)*c40 + (1/7:ℝ)*c41 + (1/7:ℝ)*c42 + (3/7:ℝ)*c43 + (3/7:ℝ)*c44 + (1/7:ℝ)*c45 + (1/7:ℝ)*c46 + (5/7:ℝ)*c47 + (2/7:ℝ)*c48 + (2/7:ℝ)*c49 + (1/7:ℝ)*c50 + (2/7:ℝ)*c51 + (1/7:ℝ)*c52 + (2/7:ℝ)*c53 + (2/7:ℝ)*c54 + (3/7:ℝ)*c55 + (5/7:ℝ)*c56 + (2/7:ℝ)*c57 + (2/7:ℝ)*c58 + (1/7:ℝ)*c59 + (1/7:ℝ)*c60 + (1/7:ℝ)*c61 + (1/7:ℝ)*c62 + (2/7:ℝ)*c63 + (2/7:ℝ)*c64 + (1/7:ℝ)*c65 + (2/7:ℝ)*c66 + (4/7:ℝ)*c67 + (1/7:ℝ)*c68 + (3/7:ℝ)*c69 + (2/7:ℝ)*c70 + (3/7:ℝ)*c71 + (2/7:ℝ)*c72 + (3/7:ℝ)*c73 + (2/7:ℝ)*c74 + (2/7:ℝ)*c75 + (1/7:ℝ)*c76 + (2/7:ℝ)*c77 + (3/7:ℝ)*c78 + (2/7:ℝ)*c79 + (3/7:ℝ)*c80 + (2/7:ℝ)*c81 + (1/7:ℝ)*c82 + (2/7:ℝ)*c83 + (2/7:ℝ)*c84 + (3/7:ℝ)*c85 + (2/7:ℝ)*c86 + (5/7:ℝ)*c87 + (5/7:ℝ)*c88 + (5/7:ℝ)*c89 + (5/7:ℝ)*c90 + (5/7:ℝ)*c91 + (5/7:ℝ)*c92 + (5/7:ℝ)*c93 + (5/7:ℝ)*c94 + (5/7:ℝ)*c95 + (5/7:ℝ)*c96 + (5/7:ℝ)*c97 + (5/7:ℝ)*c98 + (5/7:ℝ)*c99 + (2/7:ℝ)*c100 + (2/7:ℝ)*c101 + (2/7:ℝ)*c102 + (2/7:ℝ)*c103 + (2/7:ℝ)*c104 + (2/7:ℝ)*c105 + (2/7:ℝ)*c106 + (2/7:ℝ)*c107 + (2/7:ℝ)*c108 + (2/7:ℝ)*c109 + (2/7:ℝ)*c110 + (2/7:ℝ)*c111 + (2/7:ℝ)*c112 + (2/7:ℝ)*c113 + (2/7:ℝ)*c114 + (2/7:ℝ)*c115 + (2/7:ℝ)*c116 + (2/7:ℝ)*c117 + (2/7:ℝ)*c118 + (2/7:ℝ)*c119 + (2/7:ℝ)*c120 + (2/7:ℝ)*c121 + (2/7:ℝ)*c122 + (2/7:ℝ)*c123 + (2/7:ℝ)*c124 + (2/7:ℝ)*c125 + (2/7:ℝ)*c126 + (2/7:ℝ)*c127 + (2/7:ℝ)*c128 + (2/7:ℝ)*c129 + (2/7:ℝ)*c130 + (2/7:ℝ)*c131 + (2/7:ℝ)*c132 + (2/7:ℝ)*c133 + (2/7:ℝ)*c134 + (2/7:ℝ)*c135 + (2/7:ℝ)*c136 + (2/7:ℝ)*c137 + (2/7:ℝ)*c138 + (2/7:ℝ)*c139 + (2/7:ℝ)*c140 + (2/7:ℝ)*c141 + (2/7:ℝ)*c142 + (2/7:ℝ)*c143 + (2/7:ℝ)*c144 + (2/7:ℝ)*c145 + (2/7:ℝ)*c146 + (2/7:ℝ)*c147 + (2/7:ℝ)*c148 + (2/7:ℝ)*c149 + (2/7:ℝ)*c150 + (2/7:ℝ)*c151 + (2/7:ℝ)*c152 + (2/7:ℝ)*c153 + (2/7:ℝ)*c154 + (2/7:ℝ)*c155 + (2/7:ℝ)*c156 + (2/7:ℝ)*c157 + (2/7:ℝ)*c158 + (2/7:ℝ)*c159 + (2/7:ℝ)*c160 + (2/7:ℝ)*c161 + (2/7:ℝ)*c162 + (2/7:ℝ)*c163 + (2/7:ℝ)*c164 + (2/7:ℝ)*c165 + (2/7:ℝ)*c166 + (2/7:ℝ)*c167 + (2/7:ℝ)*c168 + (2/7:ℝ)*c169 + (2/7:ℝ)*c170 + (2/7:ℝ)*c171 + (2/7:ℝ)*c172 + (2/7:ℝ)*c173 + (2/7:ℝ)*c174 + (2/7:ℝ)*c175 + (2/7:ℝ)*c176 + (2/7:ℝ)*c177 + (2/7:ℝ)*c178 + (2/7:ℝ)*c179 + (2/7:ℝ)*c180 + (2/7:ℝ)*c181 + (2/7:ℝ)*c182 + (2/7:ℝ)*c183 + (2/7:ℝ)*c184 + (2/7:ℝ)*c185 + (2/7:ℝ)*c186 + (2/7:ℝ)*c187 + (2/7:ℝ)*c188 + (2/7:ℝ)*c189 + (2/7:ℝ)*c190 + (2/7:ℝ)*c191 + (2/7:ℝ)*c192 + (2/7:ℝ)*c193 + (1/7:ℝ)*c194 + (1/7:ℝ)*c195 + (1/7:ℝ)*c196 + (2/7:ℝ)*c197
 have ep1 : (2/3:ℝ)*L3 zz + (1/3:ℝ)*L4 zz ≤ (119:ℝ)/3 := by
  dsimp only [L3, L4]
  linear_combination (2/3:ℝ)*(U 0) + (2/3:ℝ)*(U 1) + (2/3:ℝ)*(U 2) + (2/3:ℝ)*(U 3) + (2/3:ℝ)*(U 4) + (2/3:ℝ)*(U 5) + (2/3:ℝ)*(U 6) + (4/9:ℝ)*(U 7) + (2/3:ℝ)*(U 8) + (2/3:ℝ)*(U 9) + (5/9:ℝ)*(U 10) + (1/3:ℝ)*(U 13) + (2/3:ℝ)*(U 14) + (2/3:ℝ)*(U 15) + (2/9:ℝ)*(U 16) + (1/3:ℝ)*(U 28) + (2/3:ℝ)*(U 29) + (5/9:ℝ)*(U 32) + (5/9:ℝ)*(U 35) + (2/9:ℝ)*(U 36) + (2/3:ℝ)*(U 37) + (1/9:ℝ)*(U 41) + (1/3:ℝ)*c20 + (1/3:ℝ)*c22 + (1/3:ℝ)*c201 + (1/9:ℝ)*c202 + (1/3:ℝ)*c24 + (2/9:ℝ)*c25 + (1/3:ℝ)*c26 + (1/3:ℝ)*c27 + (1/3:ℝ)*c28 + (1/3:ℝ)*c203 + (1/3:ℝ)*c32 + (1/3:ℝ)*c33 + (1/3:ℝ)*c204 + (5/9:ℝ)*c34 + (1/9:ℝ)*c205 + (1/9:ℝ)*c206 + (5/9:ℝ)*c37 + (2/3:ℝ)*c39 + (1/3:ℝ)*c42 + (1/3:ℝ)*c43 + (2/9:ℝ)*c44 + (1/3:ℝ)*c45 + (1/3:ℝ)*c207 + (2/9:ℝ)*c208 + (4/9:ℝ)*c47 + (1/3:ℝ)*c49 + (1/3:ℝ)*c209 + (1/3:ℝ)*c52 + (1/3:ℝ)*c53 + (1/9:ℝ)*c210 + (1/9:ℝ)*c54 + (1/9:ℝ)*c211 + (1/9:ℝ)*c212 + (1/3:ℝ)*c56 + (1/3:ℝ)*c213 + (4/9:ℝ)*c57 + (2/9:ℝ)*c214 + (1/3:ℝ)*c61 + (1/3:ℝ)*c63 + (1/3:ℝ)*c64 + (1/3:ℝ)*c215 + (1/3:ℝ)*c67 + (1/3:ℝ)*c68 + (2/3:ℝ)*c69 + (1/3:ℝ)*c216 + (1/9:ℝ)*c217 + (2/9:ℝ)*c218 + (2/3:ℝ)*c73 + (1/9:ℝ)*c219 + (1/3:ℝ)*c220 + (2/9:ℝ)*c77 + (1/3:ℝ)*c221 + (1/3:ℝ)*c79 + (1/9:ℝ)*c222 + (2/9:ℝ)*c80 + (1/3:ℝ)*c82 + (2/9:ℝ)*c223 + (1/3:ℝ)*c84 + (1/9:ℝ)*c224 + (1/3:ℝ)*c85 + (1/3:ℝ)*c86 + (2/3:ℝ)*c87 + (2/3:ℝ)*c88 + (2/3:ℝ)*c89 + (2/3:ℝ)*c90 + (2/3:ℝ)*c91 + (2/3:ℝ)*c92 + (2/3:ℝ)*c93 + (2/3:ℝ)*c94 + (2/3:ℝ)*c95 + (2/3:ℝ)*c96 + (2/3:ℝ)*c97 + (2/3:ℝ)*c98 + (2/3:ℝ)*c99 + (1/3:ℝ)*c100 + (1/3:ℝ)*c101 + (1/3:ℝ)*c102 + (1/3:ℝ)*c103 + (1/3:ℝ)*c104 + (1/3:ℝ)*c105 + (1/3:ℝ)*c106 + (1/3:ℝ)*c107 + (1/3:ℝ)*c108 + (1/3:ℝ)*c109 + (1/3:ℝ)*c110 + (1/3:ℝ)*c111 + (1/3:ℝ)*c112 + (1/3:ℝ)*c113 + (1/3:ℝ)*c114 + (1/3:ℝ)*c115 + (1/3:ℝ)*c116 + (1/3:ℝ)*c117 + (1/3:ℝ)*c118 + (1/3:ℝ)*c119 + (1/3:ℝ)*c120 + (1/3:ℝ)*c121 + (1/3:ℝ)*c122 + (1/3:ℝ)*c123 + (1/3:ℝ)*c124 + (1/3:ℝ)*c125 + (1/3:ℝ)*c126 + (1/3:ℝ)*c127 + (1/3:ℝ)*c128 + (1/3:ℝ)*c129 + (1/3:ℝ)*c130 + (1/3:ℝ)*c131 + (1/3:ℝ)*c132 + (1/3:ℝ)*c133 + (1/3:ℝ)*c134 + (1/3:ℝ)*c135 + (1/3:ℝ)*c136 + (1/3:ℝ)*c137 + (1/3:ℝ)*c138 + (1/3:ℝ)*c139 + (1/3:ℝ)*c140 + (1/3:ℝ)*c141 + (1/3:ℝ)*c142 + (1/3:ℝ)*c143 + (1/3:ℝ)*c144 + (1/3:ℝ)*c145 + (1/3:ℝ)*c146 + (1/3:ℝ)*c147 + (1/3:ℝ)*c148 + (1/3:ℝ)*c149 + (1/3:ℝ)*c150 + (1/3:ℝ)*c151 + (1/3:ℝ)*c152 + (1/3:ℝ)*c153 + (1/3:ℝ)*c154 + (1/3:ℝ)*c155 + (1/3:ℝ)*c156 + (1/3:ℝ)*c157 + (1/3:ℝ)*c158 + (1/3:ℝ)*c159 + (1/3:ℝ)*c160 + (1/3:ℝ)*c161 + (1/3:ℝ)*c162 + (1/3:ℝ)*c163 + (1/3:ℝ)*c164 + (1/3:ℝ)*c165 + (1/3:ℝ)*c166 + (1/3:ℝ)*c167 + (1/3:ℝ)*c168 + (1/3:ℝ)*c169 + (1/3:ℝ)*c170 + (1/3:ℝ)*c171 + (1/3:ℝ)*c172 + (1/3:ℝ)*c173 + (1/3:ℝ)*c174 + (1/3:ℝ)*c175 + (1/3:ℝ)*c176 + (1/3:ℝ)*c177 + (1/3:ℝ)*c178 + (1/3:ℝ)*c179 + (1/3:ℝ)*c180 + (1/3:ℝ)*c181 + (1/3:ℝ)*c182 + (1/3:ℝ)*c183 + (1/3:ℝ)*c184 + (1/3:ℝ)*c185 + (1/3:ℝ)*c186 + (1/3:ℝ)*c187 + (1/3:ℝ)*c188 + (1/3:ℝ)*c189 + (1/3:ℝ)*c190 + (1/3:ℝ)*c191 + (1/3:ℝ)*c192 + (2/9:ℝ)*c225 + (2/9:ℝ)*c226 + (2/9:ℝ)*c227
 have hleft : 0 ≤ (1:ℝ)/3-p := by linarith only [hi]
 have hright : 0 ≤ p-(2/7:ℝ) := by linarith only [lo]
 have h0 := mul_le_mul_of_nonneg_left ep0 hleft
 have h1 := mul_le_mul_of_nonneg_left ep1 hright
 linear_combination (21)*h0 + (21)*h1
private def polynomial_0_hi (p : ℝ) (lo : (2:ℝ)/7 ≤ p) (hi : p ≤ (1:ℝ)/3) :
  p ≤ 0*p^2*(1-p)^7 + 84*p^3*(1-p)^6 + 126*p^4*(1-p)^5 - (49 + (-28)*p)*p^3*(1-p)^5 + 126*p^5*(1-p)^4 + 84*p^6*(1-p)^3 + 36*p^7*(1-p)^2 + 9*p^8*(1-p) + p^9 := by
 have hl : 0 ≤ (21*p-6) := by linarith
 have hr : 0 ≤ (7-21*p) := by linarith
 have certificate : 0*p^2*(1-p)^7 + 84*p^3*(1-p)^6 + 126*p^4*(1-p)^5 - (49 + (-28)*p)*p^3*(1-p)^5 + 126*p^5*(1-p)^4 + 84*p^6*(1-p)^3 + 36*p^7*(1-p)^2 + 9*p^8*(1-p) + p^9 - p =
  (28870/823543:ℝ)*(21*p-6)^0*(7-21*p)^9 +
  (924341/2470629:ℝ)*(21*p-6)^1*(7-21*p)^8 +
  (1428506/823543:ℝ)*(21*p-6)^2*(7-21*p)^7 +
  (2091913/453789:ℝ)*(21*p-6)^3*(7-21*p)^6 +
  (503533/64827:ℝ)*(21*p-6)^4*(7-21*p)^5 +
  (239678/27783:ℝ)*(21*p-6)^5*(7-21*p)^4 +
  (226028/35721:ℝ)*(21*p-6)^6*(7-21*p)^3 +
  (15104/5103:ℝ)*(21*p-6)^7*(7-21*p)^2 +
  (4093/5103:ℝ)*(21*p-6)^8*(7-21*p)^1 +
  (70/729:ℝ)*(21*p-6)^9*(7-21*p)^0 := by ring
 apply sub_nonneg.mp
 rw [certificate]
 positivity
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
private def loss_bound_1_lo (w : Fin 9 → ℝ) (p : ℝ)
  (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
  (light : ∀ i, w i < p) (mono : Monotone w)
  (iso : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
  (hlow : p < 2/7)
  (lo : (1:ℝ)/4 ≤ p)
  (e0 : w 2+w 3 ≤ p)
  (e1 : w 2+w 4 ≤ p)
  (e2 : w 2+w 5 ≤ p)
  (e3 : w 2+w 6 ≤ p)
  (e4 : w 2+w 7 ≤ p)
  (e5 : w 2+w 8 ≤ p)
  (e6 : w 3+w 4 ≤ p)
  (e7 : w 3+w 5 ≤ p)
  (e8 : w 3+w 6 ≤ p)
  (e9 : w 3+w 7 ≤ p)
  (e10 : w 3+w 8 ≤ p)
  (e11 : w 4+w 5 ≤ p)
  (e12 : w 4+w 6 ≤ p)
  (e13 : w 4+w 7 ≤ p)
  (e14 : w 4+w 8 ≤ p)
  (e15 : w 5+w 6 ≤ p)
  (e16 : w 5+w 7 ≤ p)
  (e17 : w 5+w 8 ≤ p)
  (e18 : w 6+w 7 ≤ p)
  (e19 : w 6+w 8 ≤ p)
  (e20 : p < w 7+w 8) :
  (1-p)*L3 (z w p) + p*L4 (z w p) ≤ (47 + (-47)*p) := by
 have total : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 = 1 := by
  simpa [Fin.sum_univ_succ, add_assoc] using hs
 have c25 := lz w p hw 27 e20
 have c36 := lz w p hw 48 e20
 have c43 := lz w p hw 63 e20
 have c45 := lz w p hw 73 e20
 have c47 := lz w p hw 79 e20
 have c48 := lz w p hw 82 e20
 have c49 := lz w p hw 83 e20
 have c50 := l0 w p 88 (by
  change p < w 0 + w 1 + w 2 + w 7
  linarith only [total, hlow, e6, e7, e8, e10, e11, e12, e14, e15, e17, e19])
 have c51 := l0 w p 89 (by
  change p < w 0 + w 1 + w 2 + w 8
  linarith only [total, hlow, e6, e7, e8, e9, e11, e12, e13, e15, e16, e18])
 have c52 := l0 w p 93 (by
  change p < w 0 + w 1 + w 3 + w 7
  linarith only [total, hlow, e1, e2, e3, e5, e11, e12, e14, e15, e17, e19])
 have c53 := l0 w p 94 (by
  change p < w 0 + w 1 + w 3 + w 8
  linarith only [total, hlow, e1, e2, e3, e4, e11, e12, e13, e15, e16, e18])
 have c54 := l0 w p 97 (by
  change p < w 0 + w 1 + w 4 + w 7
  linarith only [total, hlow, e0, e2, e3, e5, e7, e8, e10, e15, e17, e19])
 have c55 := l0 w p 98 (by
  change p < w 0 + w 1 + w 4 + w 8
  linarith only [total, hlow, e0, e2, e3, e4, e7, e8, e9, e15, e16, e18])
 have c56 := l0 w p 100 (by
  change p < w 0 + w 1 + w 5 + w 7
  linarith only [total, hlow, e0, e1, e3, e5, e6, e8, e10, e12, e14, e19])
 have c57 := l0 w p 101 (by
  change p < w 0 + w 1 + w 5 + w 8
  linarith only [total, hlow, e0, e1, e3, e4, e6, e8, e9, e12, e13, e18])
 have c58 := l0 w p 102 (by
  change p < w 0 + w 1 + w 6 + w 7
  linarith only [total, hlow, e0, e1, e2, e5, e6, e7, e10, e11, e14, e17])
 have c59 := l0 w p 103 (by
  change p < w 0 + w 1 + w 6 + w 8
  linarith only [total, hlow, e0, e1, e2, e4, e6, e7, e9, e11, e13, e16])
 have c60 := lz w p hw 104 e20
 have c61 := l0 w p 108 (by
  change p < w 0 + w 2 + w 3 + w 7
  linarith only [total, hlow, (iso 4).2, (iso 5).2, (iso 6).2, (iso 8).2, e11, e12, e14, e15, e17, e19])
 have c62 := l0 w p 109 (by
  change p < w 0 + w 2 + w 3 + w 8
  linarith only [total, hlow, (iso 4).2, (iso 5).2, (iso 6).2, (iso 7).2, e11, e12, e13, e15, e16, e18])
 have c63 := l0 w p 112 (by
  change p < w 0 + w 2 + w 4 + w 7
  linarith only [total, hlow, (iso 3).2, (iso 5).2, (iso 6).2, (iso 8).2, e7, e8, e10, e15, e17, e19])
 have c64 := l0 w p 113 (by
  change p < w 0 + w 2 + w 4 + w 8
  linarith only [total, hlow, (iso 3).2, (iso 5).2, (iso 6).2, (iso 7).2, e7, e8, e9, e15, e16, e18])
 have c65 := l0 w p 115 (by
  change p < w 0 + w 2 + w 5 + w 7
  linarith only [total, hlow, (iso 3).2, (iso 4).2, (iso 6).2, (iso 8).2, e6, e8, e10, e12, e14, e19])
 have c66 := l0 w p 116 (by
  change p < w 0 + w 2 + w 5 + w 8
  linarith only [total, hlow, (iso 3).2, (iso 4).2, (iso 6).2, (iso 7).2, e6, e8, e9, e12, e13, e18])
 have c67 := l0 w p 117 (by
  change p < w 0 + w 2 + w 6 + w 7
  linarith only [total, hlow, (iso 3).2, (iso 4).2, (iso 5).2, (iso 8).2, e6, e7, e10, e11, e14, e17])
 have c68 := l0 w p 118 (by
  change p < w 0 + w 2 + w 6 + w 8
  linarith only [total, hlow, (iso 3).2, (iso 4).2, (iso 5).2, (iso 7).2, e6, e7, e9, e11, e13, e16])
 have c69 := lz w p hw 119 e20
 have c70 := l0 w p 122 (by
  change p < w 0 + w 3 + w 4 + w 7
  linarith only [total, hlow, (iso 2).2, (iso 5).2, (iso 6).2, (iso 8).2, e2, e3, e5, e15, e17, e19])
 have c71 := l0 w p 123 (by
  change p < w 0 + w 3 + w 4 + w 8
  linarith only [total, hlow, (iso 2).2, (iso 5).2, (iso 6).2, (iso 7).2, e2, e3, e4, e15, e16, e18])
 have c72 := l0 w p 125 (by
  change p < w 0 + w 3 + w 5 + w 7
  linarith only [total, hlow, (iso 2).2, (iso 4).2, (iso 6).2, (iso 8).2, e1, e3, e5, e12, e14, e19])
 have c73 := l0 w p 126 (by
  change p < w 0 + w 3 + w 5 + w 8
  linarith only [total, hlow, (iso 2).2, (iso 4).2, (iso 6).2, (iso 7).2, e1, e3, e4, e12, e13, e18])
 have c74 := l0 w p 127 (by
  change p < w 0 + w 3 + w 6 + w 7
  linarith only [total, hlow, (iso 2).2, (iso 4).2, (iso 5).2, (iso 8).2, e1, e2, e5, e11, e14, e17])
 have c75 := l0 w p 128 (by
  change p < w 0 + w 3 + w 6 + w 8
  linarith only [total, hlow, (iso 2).2, (iso 4).2, (iso 5).2, (iso 7).2, e1, e2, e4, e11, e13, e16])
 have c76 := lz w p hw 129 e20
 have c77 := l0 w p 131 (by
  change p < w 0 + w 4 + w 5 + w 7
  linarith only [total, hlow, (iso 2).2, (iso 3).2, (iso 6).2, (iso 8).2, e0, e3, e5, e8, e10, e19])
 have c78 := l0 w p 132 (by
  change p < w 0 + w 4 + w 5 + w 8
  linarith only [total, hlow, (iso 2).2, (iso 3).2, (iso 6).2, (iso 7).2, e0, e3, e4, e8, e9, e18])
 have c79 := l0 w p 133 (by
  change p < w 0 + w 4 + w 6 + w 7
  linarith only [total, hlow, (iso 2).2, (iso 3).2, (iso 5).2, (iso 8).2, e0, e2, e5, e7, e10, e17])
 have c80 := l0 w p 134 (by
  change p < w 0 + w 4 + w 6 + w 8
  linarith only [total, hlow, (iso 2).2, (iso 3).2, (iso 5).2, (iso 7).2, e0, e2, e4, e7, e9, e16])
 have c81 := lz w p hw 135 e20
 have c82 := l0 w p 136 (by
  change p < w 0 + w 5 + w 6 + w 7
  linarith only [total, hlow, (iso 2).2, (iso 3).2, (iso 4).2, (iso 8).2, e0, e1, e5, e6, e10, e14])
 have c83 := l0 w p 137 (by
  change p < w 0 + w 5 + w 6 + w 8
  linarith only [total, hlow, (iso 2).2, (iso 3).2, (iso 4).2, (iso 7).2, e0, e1, e4, e6, e9, e13])
 have c84 := lz w p hw 138 e20
 have c85 := lz w p hw 139 e20
 have c86 := l0 w p 143 (by
  change p < w 1 + w 2 + w 3 + w 7
  linarith only [total, hlow, (iso 4).1, (iso 5).1, (iso 6).1, (iso 8).1, e11, e12, e14, e15, e17, e19])
 have c87 := l0 w p 144 (by
  change p < w 1 + w 2 + w 3 + w 8
  linarith only [total, hlow, (iso 4).1, (iso 5).1, (iso 6).1, (iso 7).1, e11, e12, e13, e15, e16, e18])
 have c88 := l0 w p 147 (by
  change p < w 1 + w 2 + w 4 + w 7
  linarith only [total, hlow, (iso 3).1, (iso 5).1, (iso 6).1, (iso 8).1, e7, e8, e10, e15, e17, e19])
 have c89 := l0 w p 148 (by
  change p < w 1 + w 2 + w 4 + w 8
  linarith only [total, hlow, (iso 3).1, (iso 5).1, (iso 6).1, (iso 7).1, e7, e8, e9, e15, e16, e18])
 have c90 := l0 w p 150 (by
  change p < w 1 + w 2 + w 5 + w 7
  linarith only [total, hlow, (iso 3).1, (iso 4).1, (iso 6).1, (iso 8).1, e6, e8, e10, e12, e14, e19])
 have c91 := l0 w p 151 (by
  change p < w 1 + w 2 + w 5 + w 8
  linarith only [total, hlow, (iso 3).1, (iso 4).1, (iso 6).1, (iso 7).1, e6, e8, e9, e12, e13, e18])
 have c92 := l0 w p 152 (by
  change p < w 1 + w 2 + w 6 + w 7
  linarith only [total, hlow, (iso 3).1, (iso 4).1, (iso 5).1, (iso 8).1, e6, e7, e10, e11, e14, e17])
 have c93 := l0 w p 153 (by
  change p < w 1 + w 2 + w 6 + w 8
  linarith only [total, hlow, (iso 3).1, (iso 4).1, (iso 5).1, (iso 7).1, e6, e7, e9, e11, e13, e16])
 have c94 := lz w p hw 154 e20
 have c95 := l0 w p 157 (by
  change p < w 1 + w 3 + w 4 + w 7
  linarith only [total, hlow, (iso 2).1, (iso 5).1, (iso 6).1, (iso 8).1, e2, e3, e5, e15, e17, e19])
 have c96 := l0 w p 158 (by
  change p < w 1 + w 3 + w 4 + w 8
  linarith only [total, hlow, (iso 2).1, (iso 5).1, (iso 6).1, (iso 7).1, e2, e3, e4, e15, e16, e18])
 have c97 := l0 w p 160 (by
  change p < w 1 + w 3 + w 5 + w 7
  linarith only [total, hlow, (iso 2).1, (iso 4).1, (iso 6).1, (iso 8).1, e1, e3, e5, e12, e14, e19])
 have c98 := l0 w p 161 (by
  change p < w 1 + w 3 + w 5 + w 8
  linarith only [total, hlow, (iso 2).1, (iso 4).1, (iso 6).1, (iso 7).1, e1, e3, e4, e12, e13, e18])
 have c99 := l0 w p 162 (by
  change p < w 1 + w 3 + w 6 + w 7
  linarith only [total, hlow, (iso 2).1, (iso 4).1, (iso 5).1, (iso 8).1, e1, e2, e5, e11, e14, e17])
 have c100 := l0 w p 163 (by
  change p < w 1 + w 3 + w 6 + w 8
  linarith only [total, hlow, (iso 2).1, (iso 4).1, (iso 5).1, (iso 7).1, e1, e2, e4, e11, e13, e16])
 have c101 := lz w p hw 164 e20
 have c102 := l0 w p 166 (by
  change p < w 1 + w 4 + w 5 + w 7
  linarith only [total, hlow, (iso 2).1, (iso 3).1, (iso 6).1, (iso 8).1, e0, e3, e5, e8, e10, e19])
 have c103 := l0 w p 167 (by
  change p < w 1 + w 4 + w 5 + w 8
  linarith only [total, hlow, (iso 2).1, (iso 3).1, (iso 6).1, (iso 7).1, e0, e3, e4, e8, e9, e18])
 have c104 := l0 w p 168 (by
  change p < w 1 + w 4 + w 6 + w 7
  linarith only [total, hlow, (iso 2).1, (iso 3).1, (iso 5).1, (iso 8).1, e0, e2, e5, e7, e10, e17])
 have c105 := l0 w p 169 (by
  change p < w 1 + w 4 + w 6 + w 8
  linarith only [total, hlow, (iso 2).1, (iso 3).1, (iso 5).1, (iso 7).1, e0, e2, e4, e7, e9, e16])
 have c106 := lz w p hw 170 e20
 have c107 := l0 w p 171 (by
  change p < w 1 + w 5 + w 6 + w 7
  linarith only [total, hlow, (iso 2).1, (iso 3).1, (iso 4).1, (iso 8).1, e0, e1, e5, e6, e10, e14])
 have c108 := l0 w p 172 (by
  change p < w 1 + w 5 + w 6 + w 8
  linarith only [total, hlow, (iso 2).1, (iso 3).1, (iso 4).1, (iso 7).1, e0, e1, e4, e6, e9, e13])
 have c109 := lz w p hw 173 e20
 have c110 := lz w p hw 174 e20
 have c111 := l0 w p 177 (by
  change p < w 2 + w 3 + w 4 + w 7
  linarith only [total, hlow, (iso 1).1, (iso 5).1, (iso 6).1, (iso 8).1, (iso 5).2, (iso 6).2, (iso 8).2, e15, e17, e19])
 have c112 := l0 w p 178 (by
  change p < w 2 + w 3 + w 4 + w 8
  linarith only [total, hlow, (iso 1).1, (iso 5).1, (iso 6).1, (iso 7).1, (iso 5).2, (iso 6).2, (iso 7).2, e15, e16, e18])
 have c113 := l0 w p 180 (by
  change p < w 2 + w 3 + w 5 + w 7
  linarith only [total, hlow, (iso 1).1, (iso 4).1, (iso 6).1, (iso 8).1, (iso 4).2, (iso 6).2, (iso 8).2, e12, e14, e19])
 have c114 := l0 w p 181 (by
  change p < w 2 + w 3 + w 5 + w 8
  linarith only [total, hlow, (iso 1).1, (iso 4).1, (iso 6).1, (iso 7).1, (iso 4).2, (iso 6).2, (iso 7).2, e12, e13, e18])
 have c115 := l0 w p 182 (by
  change p < w 2 + w 3 + w 6 + w 7
  linarith only [total, hlow, (iso 1).1, (iso 4).1, (iso 5).1, (iso 8).1, (iso 4).2, (iso 5).2, (iso 8).2, e11, e14, e17])
 have c116 := l0 w p 183 (by
  change p < w 2 + w 3 + w 6 + w 8
  linarith only [total, hlow, (iso 1).1, (iso 4).1, (iso 5).1, (iso 7).1, (iso 4).2, (iso 5).2, (iso 7).2, e11, e13, e16])
 have c117 := lz w p hw 184 e20
 have c118 := l0 w p 186 (by
  change p < w 2 + w 4 + w 5 + w 7
  linarith only [total, hlow, (iso 1).1, (iso 3).1, (iso 6).1, (iso 8).1, (iso 3).2, (iso 6).2, (iso 8).2, e8, e10, e19])
 have c119 := l0 w p 187 (by
  change p < w 2 + w 4 + w 5 + w 8
  linarith only [total, hlow, (iso 1).1, (iso 3).1, (iso 6).1, (iso 7).1, (iso 3).2, (iso 6).2, (iso 7).2, e8, e9, e18])
 have c120 := l0 w p 188 (by
  change p < w 2 + w 4 + w 6 + w 7
  linarith only [total, hlow, (iso 1).1, (iso 3).1, (iso 5).1, (iso 8).1, (iso 3).2, (iso 5).2, (iso 8).2, e7, e10, e17])
 have c121 := l0 w p 189 (by
  change p < w 2 + w 4 + w 6 + w 8
  linarith only [total, hlow, (iso 1).1, (iso 3).1, (iso 5).1, (iso 7).1, (iso 3).2, (iso 5).2, (iso 7).2, e7, e9, e16])
 have c122 := lz w p hw 190 e20
 have c123 := l0 w p 191 (by
  change p < w 2 + w 5 + w 6 + w 7
  linarith only [total, hlow, (iso 1).1, (iso 3).1, (iso 4).1, (iso 8).1, (iso 3).2, (iso 4).2, (iso 8).2, e6, e10, e14])
 have c124 := l0 w p 192 (by
  change p < w 2 + w 5 + w 6 + w 8
  linarith only [total, hlow, (iso 1).1, (iso 3).1, (iso 4).1, (iso 7).1, (iso 3).2, (iso 4).2, (iso 7).2, e6, e9, e13])
 have c125 := lz w p hw 193 e20
 have c126 := lz w p hw 194 e20
 have c127 := l0 w p 196 (by
  change p < w 3 + w 4 + w 5 + w 7
  linarith only [total, hlow, (iso 1).1, (iso 2).1, (iso 6).1, (iso 8).1, (iso 2).2, (iso 6).2, (iso 8).2, e3, e5, e19])
 have c128 := l0 w p 197 (by
  change p < w 3 + w 4 + w 5 + w 8
  linarith only [total, hlow, (iso 1).1, (iso 2).1, (iso 6).1, (iso 7).1, (iso 2).2, (iso 6).2, (iso 7).2, e3, e4, e18])
 have c129 := l0 w p 198 (by
  change p < w 3 + w 4 + w 6 + w 7
  linarith only [total, hlow, (iso 1).1, (iso 2).1, (iso 5).1, (iso 8).1, (iso 2).2, (iso 5).2, (iso 8).2, e2, e5, e17])
 have c130 := l0 w p 199 (by
  change p < w 3 + w 4 + w 6 + w 8
  linarith only [total, hlow, (iso 1).1, (iso 2).1, (iso 5).1, (iso 7).1, (iso 2).2, (iso 5).2, (iso 7).2, e2, e4, e16])
 have c131 := lz w p hw 200 e20
 have c132 := l0 w p 201 (by
  change p < w 3 + w 5 + w 6 + w 7
  linarith only [total, hlow, (iso 1).1, (iso 2).1, (iso 4).1, (iso 8).1, (iso 2).2, (iso 4).2, (iso 8).2, e1, e5, e14])
 have c133 := l0 w p 202 (by
  change p < w 3 + w 5 + w 6 + w 8
  linarith only [total, hlow, (iso 1).1, (iso 2).1, (iso 4).1, (iso 7).1, (iso 2).2, (iso 4).2, (iso 7).2, e1, e4, e13])
 have c134 := lz w p hw 203 e20
 have c135 := lz w p hw 204 e20
 have c136 := l0 w p 205 (by
  change p < w 4 + w 5 + w 6 + w 7
  linarith only [total, hlow, (iso 1).1, (iso 2).1, (iso 3).1, (iso 8).1, (iso 2).2, (iso 3).2, (iso 8).2, e0, e5, e10])
 have c137 := l0 w p 206 (by
  change p < w 4 + w 5 + w 6 + w 8
  linarith only [total, hlow, (iso 1).1, (iso 2).1, (iso 3).1, (iso 7).1, (iso 2).2, (iso 3).2, (iso 7).2, e0, e4, e9])
 have c138 := lz w p hw 207 e20
 have c139 := lz w p hw 208 e20
 have c140 := lz w p hw 209 e20
 have c141 := l3 w p 64 32 26 (by
  change 3*p < (w 3 + w 4 + w 5) + (w 1 + w 2 + w 7) + (w 0 + w 6 + w 8)
  linarith only [total, hi])
 have c142 := l3 w p 65 33 23 (by
  change 3*p < (w 3 + w 4 + w 6) + (w 1 + w 2 + w 8) + (w 0 + w 5 + w 7)
  linarith only [total, hi])
 have c143 := l0 w p 37 (by
  change p < w 1 + w 3 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (1/2:ℝ)*(e11) + (1/2:ℝ)*(e14) + (1/2:ℝ)*(e17) + (2)*(hlose)
  linarith only [total, hb, hlow])
 have c144 := l0 w p 38 (by
  change p < w 1 + w 3 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (1/2:ℝ)*(e11) + (e15) + (2)*(hlose)
  linarith only [total, hb, hlow])
 have c145 := l0 w p 41 (by
  change p < w 1 + w 4 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (1/2:ℝ)*(e2) + (1/2:ℝ)*(e5) + (1/2:ℝ)*(e17) + (2)*(hlose)
  linarith only [total, hb, hlow])
 have c146 := l0 w p 42 (by
  change p < w 1 + w 4 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (1/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (e2) + (1/2:ℝ)*(e18) + (2)*(hlose)
  linarith only [total, hb, hlow])
 have c147 := l0 w p 44 (by
  change p < w 1 + w 5 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (1/2:ℝ)*(e0) + (1/2:ℝ)*(e5) + (1/2:ℝ)*(e10) + (2)*(hlose)
  linarith only [total, hb, hlow])
 have c148 := l0 w p 45 (by
  change p < w 1 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (1/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (1/2:ℝ)*(e0) + (1/2:ℝ)*(e3) + (1/2:ℝ)*(e9) + (2)*(hlose)
  linarith only [total, hb, hlow])
 have c149 := l0 w p 46 (by
  change p < w 1 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (2)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (1/2:ℝ)*(e0) + (1/2:ℝ)*(e5) + (1/2:ℝ)*(e10) + (2)*(hlose)
  linarith only [total, hb, hlow])
 have c150 := l0 w p 47 (by
  change p < w 1 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (e0) + (1/2:ℝ)*(e11) + (2)*(hlose)
  linarith only [total, hb, hlow])
 have c151 := l0 w p 52 (by
  change p < w 2 + w 3 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (1/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (1/2:ℝ)*(e11) + (1/2:ℝ)*(e14) + (1/2:ℝ)*(e19) + (2)*(hlose)
  linarith only [total, hb, hlow])
 have c152 := l0 w p 53 (by
  change p < w 2 + w 3 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (1/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (e11) + (1/2:ℝ)*(e18) + (2)*(hlose)
  linarith only [total, hb, hlow])
 have c153 := l0 w p 56 (by
  change p < w 2 + w 4 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (5/3:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/3:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (4/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (4/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (1/3:ℝ)*((iso 8).2) + (2/3:ℝ)*(e17) + (7/3:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c154 := l0 w p 57 (by
  change p < w 2 + w 4 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (13/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/2:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3/2:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/4:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (3/2:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3/4:ℝ)*(e15) + (5/2:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c155 := l0 w p 59 (by
  change p < w 2 + w 5 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (1/3:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (4/3:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (2/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (5/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (1/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (4/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (2/3:ℝ)*((iso 8).1) + (1/3:ℝ)*(e10) + (7/3:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c156 := l0 w p 60 (by
  change p < w 2 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c157 := l0 w p 61 (by
  change p < w 2 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (4/3:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (2/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (5/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (8/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (4/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (2/3:ℝ)*((iso 8).2) + (1/3:ℝ)*(e10) + (7/3:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c158 := l0 w p 62 (by
  change p < w 2 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c159 := l0 w p 66 (by
  change p < w 3 + w 4 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (2/3:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (5/3:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (8/3:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (4/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (5:Fin 9) ≤ 6 by decide)) + (4/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (1/3:ℝ)*((iso 8).1) + (2/3:ℝ)*(e19) + (7/3:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c160 := l0 w p 67 (by
  change p < w 3 + w 4 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (13/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3/2:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/4:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (3/2:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3/4:ℝ)*(e15) + (5/2:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c161 := l0 w p 69 (by
  change p < w 3 + w 5 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (2/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (5/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (1/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (4/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + ((iso 8).1) + (7/3:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c162 := l0 w p 70 (by
  change p < w 3 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c163 := l0 w p 71 (by
  change p < w 3 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (2/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (5/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (8/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (4/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + ((iso 8).1) + (7/3:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c164 := l0 w p 72 (by
  change p < w 3 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c165 := l0 w p 75 (by
  change p < w 4 + w 5 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (5/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (1/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (4/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + ((iso 8).1) + (7/3:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c166 := l0 w p 76 (by
  change p < w 4 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (4)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c167 := l0 w p 77 (by
  change p < w 4 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (5/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (8/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (4/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (e5) + (7/3:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c168 := l0 w p 78 (by
  change p < w 4 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (4)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c169 := l0 w p 80 (by
  change p < w 5 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (4)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (8/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (4/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (e5) + (7/3:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c170 := l0 w p 81 (by
  change p < w 5 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (4)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (5)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c171 := l0 w p 84 (by
  change p < w 0 + w 1 + w 2 + w 3
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (1/2:ℝ)*(e11) + (1/2:ℝ)*(e14) + (1/2:ℝ)*(e17) + (e18) + (hlose)
  linarith only [total, hb, hlow])
 have c172 := l0 w p 85 (by
  change p < w 0 + w 1 + w 2 + w 4
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (1/2:ℝ)*(e7) + (1/2:ℝ)*(e10) + (1/2:ℝ)*(e17) + (e18) + (hlose)
  linarith only [total, hb, hlow])
 have c173 := l0 w p 86 (by
  change p < w 0 + w 1 + w 2 + w 5
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (1/2:ℝ)*(e6) + (1/2:ℝ)*(e10) + (1/2:ℝ)*(e14) + (e18) + (hlose)
  linarith only [total, hb, hlow])
 have c174 := l0 w p 87 (by
  change p < w 0 + w 1 + w 2 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (1/2:ℝ)*(e6) + (1/2:ℝ)*(e10) + (1/2:ℝ)*(e14) + (e16) + (hlose)
  linarith only [total, hb, hlow])
 have c175 := l0 w p 90 (by
  change p < w 0 + w 1 + w 3 + w 4
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (1/2:ℝ)*(e2) + (1/2:ℝ)*(e5) + (1/2:ℝ)*(e17) + (e18) + (hlose)
  linarith only [total, hb, hlow])
 have c176 := l0 w p 91 (by
  change p < w 0 + w 1 + w 3 + w 5
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (1/2:ℝ)*(e1) + (1/2:ℝ)*(e5) + (1/2:ℝ)*(e14) + (e18) + (hlose)
  linarith only [total, hb, hlow])
 have c177 := l0 w p 92 (by
  change p < w 0 + w 1 + w 3 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (1/2:ℝ)*(e2) + (1/2:ℝ)*(e5) + (e13) + (1/2:ℝ)*(e17) + (hlose)
  linarith only [total, hb, hlow])
 have c178 := l0 w p 95 (by
  change p < w 0 + w 1 + w 4 + w 5
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (1/2:ℝ)*(e0) + (1/2:ℝ)*(e5) + (1/2:ℝ)*(e10) + (e18) + (hlose)
  linarith only [total, hb, hlow])
 have c179 := l0 w p 96 (by
  change p < w 0 + w 1 + w 4 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (1/2:ℝ)*(e0) + (1/2:ℝ)*(e5) + (1/2:ℝ)*(e10) + (e16) + (hlose)
  linarith only [total, hb, hlow])
 have c180 := l0 w p 99 (by
  change p < w 0 + w 1 + w 5 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/2:ℝ)*p := by
   linear_combination (1/2:ℝ)*(e0) + (1/2:ℝ)*(e5) + (1/2:ℝ)*(e10) + (e13) + (hlose)
  linarith only [total, hb, hlow])
 have c181 := l0 w p 105 (by
  change p < w 0 + w 2 + w 3 + w 4
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2/3:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (1/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (e17) + (e18) + (4/3:ℝ)*(hlose) + (1/3:ℝ)*(hw 0)
  linarith only [total, hb, hlow])
 have c182 := l0 w p 106 (by
  change p < w 0 + w 2 + w 3 + w 5
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (2/3:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/3:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (1/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (1/3:ℝ)*((iso 8).2) + (2/3:ℝ)*(e14) + (e18) + (4/3:ℝ)*(hlose) + (1/3:ℝ)*(hw 0)
  linarith only [total, hb, hlow])
 have c183 := l0 w p 107 (by
  change p < w 0 + w 2 + w 3 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (2/3:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/3:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (1/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/3:ℝ)*((iso 7).2) + (e14) + (2/3:ℝ)*(e16) + (4/3:ℝ)*(hlose) + (1/3:ℝ)*(hw 0)
  linarith only [total, hb, hlow])
 have c184 := l0 w p 110 (by
  change p < w 0 + w 2 + w 4 + w 5
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (1/3:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (2/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (2/3:ℝ)*((iso 8).2) + (1/3:ℝ)*(e10) + (e18) + (4/3:ℝ)*(hlose) + (1/3:ℝ)*(hw 0)
  linarith only [total, hb, hlow])
 have c185 := l0 w p 111 (by
  change p < w 0 + w 2 + w 4 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (1/3:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/3:ℝ)*((iso 7).2) + (1/3:ℝ)*((iso 8).2) + (2/3:ℝ)*(e10) + (2/3:ℝ)*(e16) + (4/3:ℝ)*(hlose) + (1/3:ℝ)*(hw 0)
  linarith only [total, hb, hlow])
 have c186 := l0 w p 114 (by
  change p < w 0 + w 2 + w 5 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (1/3:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (2/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (1/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (2/3:ℝ)*((iso 7).2) + (e10) + (1/3:ℝ)*(e13) + (4/3:ℝ)*(hlose) + (1/3:ℝ)*(hw 0)
  linarith only [total, hb, hlow])
 have c187 := l0 w p 120 (by
  change p < w 0 + w 3 + w 4 + w 5
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (mono (show (2:Fin 9) ≤ 3 by decide)) + (2/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + ((iso 8).2) + (e18) + (4/3:ℝ)*(hlose) + (1/3:ℝ)*(hw 0)
  linarith only [total, hb, hlow])
 have c188 := l0 w p 121 (by
  change p < w 0 + w 3 + w 4 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (2/3:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (1/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (2/3:ℝ)*((iso 7).2) + (1/3:ℝ)*((iso 8).2) + (1/3:ℝ)*(e4) + (2/3:ℝ)*(e17) + (4/3:ℝ)*(hlose) + (1/3:ℝ)*(hw 0)
  linarith only [total, hb, hlow])
 have c189 := l0 w p 124 (by
  change p < w 0 + w 3 + w 5 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (1/3:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/3:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (2/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (1/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (2/3:ℝ)*((iso 8).2) + (e4) + (1/3:ℝ)*(e14) + (4/3:ℝ)*(hlose) + (1/3:ℝ)*(hw 0)
  linarith only [total, hb, hlow])
 have c190 := l0 w p 130 (by
  change p < w 0 + w 4 + w 5 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (10/3:ℝ)*p := by
   linear_combination (mono (show (3:Fin 9) ≤ 4 by decide)) + (2/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (1/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + ((iso 8).2) + (e4) + (4/3:ℝ)*(hlose) + (1/3:ℝ)*(hw 0)
  linarith only [total, hb, hlow])
 have c191 := l0 w p 140 (by
  change p < w 1 + w 2 + w 3 + w 4
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (13/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (3/4:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/2:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (1/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (e17) + (e18) + (5/4:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c192 := l0 w p 141 (by
  change p < w 1 + w 2 + w 3 + w 5
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (13/4:ℝ)*p := by
   linear_combination (3/4:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (1/2:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (1/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (1/4:ℝ)*((iso 8).1) + (3/4:ℝ)*(e14) + (e18) + (5/4:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c193 := l0 w p 142 (by
  change p < w 1 + w 2 + w 3 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (13/4:ℝ)*p := by
   linear_combination (3/4:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (1/2:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (1/4:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/4:ℝ)*((iso 7).1) + (e14) + (3/4:ℝ)*(e16) + (5/4:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c194 := l0 w p 145 (by
  change p < w 1 + w 2 + w 4 + w 5
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (13/4:ℝ)*p := by
   linear_combination (1/2:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (1/4:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/2:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (1/2:ℝ)*((iso 7).1) + (1/2:ℝ)*(e9) + (e19) + (5/4:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c195 := l0 w p 146 (by
  change p < w 1 + w 2 + w 4 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (13/4:ℝ)*p := by
   linear_combination (1/2:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (1/4:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/4:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/4:ℝ)*((iso 7).1) + (1/4:ℝ)*((iso 8).1) + (3/4:ℝ)*(e9) + (3/4:ℝ)*(e17) + (5/4:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c196 := l0 w p 149 (by
  change p < w 1 + w 2 + w 5 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (13/4:ℝ)*p := by
   linear_combination (1/2:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (1/4:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (1/4:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/2:ℝ)*((iso 8).1) + (e9) + (1/2:ℝ)*(e14) + (5/4:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c197 := l0 w p 155 (by
  change p < w 1 + w 3 + w 4 + w 5
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (13/4:ℝ)*p := by
   linear_combination (1/4:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (3/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (1/2:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/4:ℝ)*((iso 8).1) + (1/4:ℝ)*(e4) + (3/4:ℝ)*(e18) + (1/4:ℝ)*(e19) + (5/4:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c198 := l0 w p 156 (by
  change p < w 1 + w 3 + w 4 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (13/4:ℝ)*p := by
   linear_combination (1/4:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (1/2:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (1/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/4:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (3/4:ℝ)*((iso 8).1) + (1/2:ℝ)*(e4) + (1/2:ℝ)*(e16) + (1/4:ℝ)*(e17) + (5/4:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c199 := l0 w p 159 (by
  change p < w 1 + w 3 + w 5 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (13/4:ℝ)*p := by
   linear_combination (1/4:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (1/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (1/4:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/4:ℝ)*((iso 7).1) + (1/2:ℝ)*((iso 8).1) + (3/4:ℝ)*(e4) + (1/2:ℝ)*(e14) + (5/4:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c200 := l0 w p 165 (by
  change p < w 1 + w 4 + w 5 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (13/4:ℝ)*p := by
   linear_combination (1/4:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (1/4:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (3/4:ℝ)*((iso 8).1) + (e4) + (1/4:ℝ)*(e14) + (5/4:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c201 := l0 w p 175 (by
  change p < w 2 + w 3 + w 4 + w 5
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (13/4:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (3/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (1/2:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + ((iso 8).1) + (e18) + (5/4:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c202 := l0 w p 176 (by
  change p < w 2 + w 3 + w 4 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (13/4:ℝ)*p := by
   linear_combination (3/4:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/2:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (1/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/4:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + ((iso 8).1) + (1/4:ℝ)*((iso 7).2) + (3/4:ℝ)*(e16) + (5/4:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c203 := l0 w p 179 (by
  change p < w 2 + w 3 + w 5 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (13/4:ℝ)*p := by
   linear_combination (1/2:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (1/4:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + ((iso 8).1) + (1/2:ℝ)*((iso 7).2) + (1/2:ℝ)*(e13) + (5/4:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c204 := l0 w p 185 (by
  change p < w 2 + w 4 + w 5 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (13/4:ℝ)*p := by
   linear_combination (1/4:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (1/4:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + ((iso 7).1) + (3/4:ℝ)*((iso 8).2) + (1/4:ℝ)*(e14) + (5/4:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have c205 := l0 w p 195 (by
  change p < w 3 + w 4 + w 5 + w 6
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (13/4:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (3/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (1/4:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + ((iso 8).1) + (e4) + (5/4:ℝ)*(hlose)
  linarith only [total, hb, hlow])
 have U (j : Fin 210) : z w p j ≤ 1 := lu w p j
 have N (j : Fin 210) : 0 ≤ z w p j := ln w p j
 generalize he : z w p = zz at *
 have ep0 : (3/4:ℝ)*L3 zz + (1/4:ℝ)*L4 zz ≤ (141:ℝ)/4 := by
  dsimp only [L3, L4]
  linear_combination (3/4:ℝ)*(U 0) + (3/4:ℝ)*(U 1) + (3/4:ℝ)*(U 2) + (3/4:ℝ)*(U 3) + (3/4:ℝ)*(U 4) + (3/4:ℝ)*(U 5) + (3/4:ℝ)*(U 6) + (3/4:ℝ)*(U 7) + (3/4:ℝ)*(U 8) + (3/4:ℝ)*(U 9) + (3/4:ℝ)*(U 10) + (3/4:ℝ)*(U 11) + (3/4:ℝ)*(U 12) + (3/4:ℝ)*(U 13) + (3/4:ℝ)*(U 14) + (3/4:ℝ)*(U 15) + (3/4:ℝ)*(U 16) + (3/4:ℝ)*(U 17) + (3/4:ℝ)*(U 18) + (3/4:ℝ)*(U 19) + (3/4:ℝ)*(U 20) + (3/4:ℝ)*(U 21) + (3/4:ℝ)*(U 22) + (3/4:ℝ)*(U 24) + (3/4:ℝ)*(U 25) + (3/4:ℝ)*c25 + (3/4:ℝ)*(U 28) + (3/4:ℝ)*(U 29) + (3/4:ℝ)*(U 30) + (3/4:ℝ)*(U 31) + (3/4:ℝ)*(U 34) + (3/4:ℝ)*(U 35) + (3/4:ℝ)*(U 36) + (3/4:ℝ)*(U 39) + (3/4:ℝ)*(U 40) + (3/4:ℝ)*(U 43) + (3/4:ℝ)*c36 + (3/4:ℝ)*(U 49) + (3/4:ℝ)*(U 50) + (3/4:ℝ)*(U 51) + (3/4:ℝ)*(U 54) + (3/4:ℝ)*(U 55) + (3/4:ℝ)*(U 58) + (3/4:ℝ)*c43 + (3/4:ℝ)*(U 68) + (3/4:ℝ)*c45 + (3/4:ℝ)*(U 74) + (3/4:ℝ)*c47 + (3/4:ℝ)*c48 + (3/4:ℝ)*c49 + (1/4:ℝ)*c50 + (1/4:ℝ)*c51 + (1/4:ℝ)*c52 + (1/4:ℝ)*c53 + (1/4:ℝ)*c54 + (1/4:ℝ)*c55 + (1/4:ℝ)*c56 + (1/4:ℝ)*c57 + (1/4:ℝ)*c58 + (1/4:ℝ)*c59 + (1/4:ℝ)*c60 + (1/4:ℝ)*c61 + (1/4:ℝ)*c62 + (1/4:ℝ)*c63 + (1/4:ℝ)*c64 + (1/4:ℝ)*c65 + (1/4:ℝ)*c66 + (1/4:ℝ)*c67 + (1/4:ℝ)*c68 + (1/4:ℝ)*c69 + (1/4:ℝ)*c70 + (1/4:ℝ)*c71 + (1/4:ℝ)*c72 + (1/4:ℝ)*c73 + (1/4:ℝ)*c74 + (1/4:ℝ)*c75 + (1/4:ℝ)*c76 + (1/4:ℝ)*c77 + (1/4:ℝ)*c78 + (1/4:ℝ)*c79 + (1/4:ℝ)*c80 + (1/4:ℝ)*c81 + (1/4:ℝ)*c82 + (1/4:ℝ)*c83 + (1/4:ℝ)*c84 + (1/4:ℝ)*c85 + (1/4:ℝ)*c86 + (1/4:ℝ)*c87 + (1/4:ℝ)*c88 + (1/4:ℝ)*c89 + (1/4:ℝ)*c90 + (1/4:ℝ)*c91 + (1/4:ℝ)*c92 + (1/4:ℝ)*c93 + (1/4:ℝ)*c94 + (1/4:ℝ)*c95 + (1/4:ℝ)*c96 + (1/4:ℝ)*c97 + (1/4:ℝ)*c98 + (1/4:ℝ)*c99 + (1/4:ℝ)*c100 + (1/4:ℝ)*c101 + (1/4:ℝ)*c102 + (1/4:ℝ)*c103 + (1/4:ℝ)*c104 + (1/4:ℝ)*c105 + (1/4:ℝ)*c106 + (1/4:ℝ)*c107 + (1/4:ℝ)*c108 + (1/4:ℝ)*c109 + (1/4:ℝ)*c110 + (1/4:ℝ)*c111 + (1/4:ℝ)*c112 + (1/4:ℝ)*c113 + (1/4:ℝ)*c114 + (1/4:ℝ)*c115 + (1/4:ℝ)*c116 + (1/4:ℝ)*c117 + (1/4:ℝ)*c118 + (1/4:ℝ)*c119 + (1/4:ℝ)*c120 + (1/4:ℝ)*c121 + (1/4:ℝ)*c122 + (1/4:ℝ)*c123 + (1/4:ℝ)*c124 + (1/4:ℝ)*c125 + (1/4:ℝ)*c126 + (1/4:ℝ)*c127 + (1/4:ℝ)*c128 + (1/4:ℝ)*c129 + (1/4:ℝ)*c130 + (1/4:ℝ)*c131 + (1/4:ℝ)*c132 + (1/4:ℝ)*c133 + (1/4:ℝ)*c134 + (1/4:ℝ)*c135 + (1/4:ℝ)*c136 + (1/4:ℝ)*c137 + (1/4:ℝ)*c138 + (1/4:ℝ)*c139 + (1/4:ℝ)*c140 + (3/4:ℝ)*c141 + (3/4:ℝ)*c142 + (3/4:ℝ)*c143 + (3/4:ℝ)*c144 + (3/4:ℝ)*c145 + (3/4:ℝ)*c146 + (3/4:ℝ)*c147 + (3/4:ℝ)*c148 + (3/4:ℝ)*c149 + (3/4:ℝ)*c150 + (3/4:ℝ)*c151 + (3/4:ℝ)*c152 + (3/4:ℝ)*c153 + (3/4:ℝ)*c154 + (3/4:ℝ)*c155 + (3/4:ℝ)*c156 + (3/4:ℝ)*c157 + (3/4:ℝ)*c158 + (3/4:ℝ)*c159 + (3/4:ℝ)*c160 + (3/4:ℝ)*c161 + (3/4:ℝ)*c162 + (3/4:ℝ)*c163 + (3/4:ℝ)*c164 + (3/4:ℝ)*c165 + (3/4:ℝ)*c166 + (3/4:ℝ)*c167 + (3/4:ℝ)*c168 + (3/4:ℝ)*c169 + (3/4:ℝ)*c170 + (1/4:ℝ)*c171 + (1/4:ℝ)*c172 + (1/4:ℝ)*c173 + (1/4:ℝ)*c174 + (1/4:ℝ)*c175 + (1/4:ℝ)*c176 + (1/4:ℝ)*c177 + (1/4:ℝ)*c178 + (1/4:ℝ)*c179 + (1/4:ℝ)*c180 + (1/4:ℝ)*c181 + (1/4:ℝ)*c182 + (1/4:ℝ)*c183 + (1/4:ℝ)*c184 + (1/4:ℝ)*c185 + (1/4:ℝ)*c186 + (1/4:ℝ)*c187 + (1/4:ℝ)*c188 + (1/4:ℝ)*c189 + (1/4:ℝ)*c190 + (1/4:ℝ)*c191 + (1/4:ℝ)*c192 + (1/4:ℝ)*c193 + (1/4:ℝ)*c194 + (1/4:ℝ)*c195 + (1/4:ℝ)*c196 + (1/4:ℝ)*c197 + (1/4:ℝ)*c198 + (1/4:ℝ)*c199 + (1/4:ℝ)*c200 + (1/4:ℝ)*c201 + (1/4:ℝ)*c202 + (1/4:ℝ)*c203 + (1/4:ℝ)*c204 + (1/4:ℝ)*c205
 have ep1 : (5/7:ℝ)*L3 zz + (2/7:ℝ)*L4 zz ≤ (235:ℝ)/7 := by
  dsimp only [L3, L4]
  linear_combination (5/7:ℝ)*(U 0) + (5/7:ℝ)*(U 1) + (5/7:ℝ)*(U 2) + (5/7:ℝ)*(U 3) + (5/7:ℝ)*(U 4) + (5/7:ℝ)*(U 5) + (5/7:ℝ)*(U 6) + (5/7:ℝ)*(U 7) + (5/7:ℝ)*(U 8) + (5/7:ℝ)*(U 9) + (5/7:ℝ)*(U 10) + (5/7:ℝ)*(U 11) + (5/7:ℝ)*(U 12) + (5/7:ℝ)*(U 13) + (5/7:ℝ)*(U 14) + (5/7:ℝ)*(U 15) + (5/7:ℝ)*(U 16) + (5/7:ℝ)*(U 17) + (5/7:ℝ)*(U 18) + (5/7:ℝ)*(U 19) + (5/7:ℝ)*(U 20) + (5/7:ℝ)*(U 21) + (5/7:ℝ)*(U 22) + (5/7:ℝ)*(U 24) + (5/7:ℝ)*(U 25) + (5/7:ℝ)*c25 + (5/7:ℝ)*(U 28) + (5/7:ℝ)*(U 29) + (5/7:ℝ)*(U 30) + (5/7:ℝ)*(U 31) + (5/7:ℝ)*(U 34) + (5/7:ℝ)*(U 35) + (5/7:ℝ)*(U 36) + (5/7:ℝ)*(U 39) + (5/7:ℝ)*(U 40) + (5/7:ℝ)*(U 43) + (5/7:ℝ)*c36 + (5/7:ℝ)*(U 49) + (5/7:ℝ)*(U 50) + (5/7:ℝ)*(U 51) + (5/7:ℝ)*(U 54) + (5/7:ℝ)*(U 55) + (5/7:ℝ)*(U 58) + (5/7:ℝ)*c43 + (5/7:ℝ)*(U 68) + (5/7:ℝ)*c45 + (5/7:ℝ)*(U 74) + (5/7:ℝ)*c47 + (5/7:ℝ)*c48 + (5/7:ℝ)*c49 + (2/7:ℝ)*c50 + (2/7:ℝ)*c51 + (2/7:ℝ)*c52 + (2/7:ℝ)*c53 + (2/7:ℝ)*c54 + (2/7:ℝ)*c55 + (2/7:ℝ)*c56 + (2/7:ℝ)*c57 + (2/7:ℝ)*c58 + (2/7:ℝ)*c59 + (2/7:ℝ)*c60 + (2/7:ℝ)*c61 + (2/7:ℝ)*c62 + (2/7:ℝ)*c63 + (2/7:ℝ)*c64 + (2/7:ℝ)*c65 + (2/7:ℝ)*c66 + (2/7:ℝ)*c67 + (2/7:ℝ)*c68 + (2/7:ℝ)*c69 + (2/7:ℝ)*c70 + (2/7:ℝ)*c71 + (2/7:ℝ)*c72 + (2/7:ℝ)*c73 + (2/7:ℝ)*c74 + (2/7:ℝ)*c75 + (2/7:ℝ)*c76 + (2/7:ℝ)*c77 + (2/7:ℝ)*c78 + (2/7:ℝ)*c79 + (2/7:ℝ)*c80 + (2/7:ℝ)*c81 + (2/7:ℝ)*c82 + (2/7:ℝ)*c83 + (2/7:ℝ)*c84 + (2/7:ℝ)*c85 + (2/7:ℝ)*c86 + (2/7:ℝ)*c87 + (2/7:ℝ)*c88 + (2/7:ℝ)*c89 + (2/7:ℝ)*c90 + (2/7:ℝ)*c91 + (2/7:ℝ)*c92 + (2/7:ℝ)*c93 + (2/7:ℝ)*c94 + (2/7:ℝ)*c95 + (2/7:ℝ)*c96 + (2/7:ℝ)*c97 + (2/7:ℝ)*c98 + (2/7:ℝ)*c99 + (2/7:ℝ)*c100 + (2/7:ℝ)*c101 + (2/7:ℝ)*c102 + (2/7:ℝ)*c103 + (2/7:ℝ)*c104 + (2/7:ℝ)*c105 + (2/7:ℝ)*c106 + (2/7:ℝ)*c107 + (2/7:ℝ)*c108 + (2/7:ℝ)*c109 + (2/7:ℝ)*c110 + (2/7:ℝ)*c111 + (2/7:ℝ)*c112 + (2/7:ℝ)*c113 + (2/7:ℝ)*c114 + (2/7:ℝ)*c115 + (2/7:ℝ)*c116 + (2/7:ℝ)*c117 + (2/7:ℝ)*c118 + (2/7:ℝ)*c119 + (2/7:ℝ)*c120 + (2/7:ℝ)*c121 + (2/7:ℝ)*c122 + (2/7:ℝ)*c123 + (2/7:ℝ)*c124 + (2/7:ℝ)*c125 + (2/7:ℝ)*c126 + (2/7:ℝ)*c127 + (2/7:ℝ)*c128 + (2/7:ℝ)*c129 + (2/7:ℝ)*c130 + (2/7:ℝ)*c131 + (2/7:ℝ)*c132 + (2/7:ℝ)*c133 + (2/7:ℝ)*c134 + (2/7:ℝ)*c135 + (2/7:ℝ)*c136 + (2/7:ℝ)*c137 + (2/7:ℝ)*c138 + (2/7:ℝ)*c139 + (2/7:ℝ)*c140 + (5/7:ℝ)*c141 + (5/7:ℝ)*c142 + (5/7:ℝ)*c143 + (5/7:ℝ)*c144 + (5/7:ℝ)*c145 + (5/7:ℝ)*c146 + (5/7:ℝ)*c147 + (5/7:ℝ)*c148 + (5/7:ℝ)*c149 + (5/7:ℝ)*c150 + (5/7:ℝ)*c151 + (5/7:ℝ)*c152 + (5/7:ℝ)*c153 + (5/7:ℝ)*c154 + (5/7:ℝ)*c155 + (5/7:ℝ)*c156 + (5/7:ℝ)*c157 + (5/7:ℝ)*c158 + (5/7:ℝ)*c159 + (5/7:ℝ)*c160 + (5/7:ℝ)*c161 + (5/7:ℝ)*c162 + (5/7:ℝ)*c163 + (5/7:ℝ)*c164 + (5/7:ℝ)*c165 + (5/7:ℝ)*c166 + (5/7:ℝ)*c167 + (5/7:ℝ)*c168 + (5/7:ℝ)*c169 + (5/7:ℝ)*c170 + (2/7:ℝ)*c171 + (2/7:ℝ)*c172 + (2/7:ℝ)*c173 + (2/7:ℝ)*c174 + (2/7:ℝ)*c175 + (2/7:ℝ)*c176 + (2/7:ℝ)*c177 + (2/7:ℝ)*c178 + (2/7:ℝ)*c179 + (2/7:ℝ)*c180 + (2/7:ℝ)*c181 + (2/7:ℝ)*c182 + (2/7:ℝ)*c183 + (2/7:ℝ)*c184 + (2/7:ℝ)*c185 + (2/7:ℝ)*c186 + (2/7:ℝ)*c187 + (2/7:ℝ)*c188 + (2/7:ℝ)*c189 + (2/7:ℝ)*c190 + (2/7:ℝ)*c191 + (2/7:ℝ)*c192 + (2/7:ℝ)*c193 + (2/7:ℝ)*c194 + (2/7:ℝ)*c195 + (2/7:ℝ)*c196 + (2/7:ℝ)*c197 + (2/7:ℝ)*c198 + (2/7:ℝ)*c199 + (2/7:ℝ)*c200 + (2/7:ℝ)*c201 + (2/7:ℝ)*c202 + (2/7:ℝ)*c203 + (2/7:ℝ)*c204 + (2/7:ℝ)*c205
 have hleft : 0 ≤ (2:ℝ)/7-p := by linarith only [hlow]
 have hright : 0 ≤ p-(1/4:ℝ) := by linarith only [lo]
 have h0 := mul_le_mul_of_nonneg_left ep0 hleft
 have h1 := mul_le_mul_of_nonneg_left ep1 hright
 linear_combination (28)*h0 + (28)*h1
private def polynomial_1_lo (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (2:ℝ)/7) :
  p ≤ 1*p^2*(1-p)^7 + 84*p^3*(1-p)^6 + 126*p^4*(1-p)^5 - (47 + (-47)*p)*p^3*(1-p)^5 + 126*p^5*(1-p)^4 + 84*p^6*(1-p)^3 + 36*p^7*(1-p)^2 + 9*p^8*(1-p) + p^9 := by
 have hl : 0 ≤ (28*p-7) := by linarith
 have hr : 0 ≤ (8-28*p) := by linarith
 have certificate : 1*p^2*(1-p)^7 + 84*p^3*(1-p)^6 + 126*p^4*(1-p)^5 - (47 + (-47)*p)*p^3*(1-p)^5 + 126*p^5*(1-p)^4 + 84*p^6*(1-p)^3 + 36*p^7*(1-p)^2 + 9*p^8*(1-p) + p^9 - p =
  (1767/65536:ℝ)*(28*p-7)^0*(8-28*p)^9 +
  (33029/114688:ℝ)*(28*p-7)^1*(8-28*p)^8 +
  (536525/401408:ℝ)*(28*p-7)^2*(8-28*p)^7 +
  (4996997/1404928:ℝ)*(28*p-7)^3*(8-28*p)^6 +
  (1844585/307328:ℝ)*(28*p-7)^4*(8-28*p)^5 +
  (28731839/4302592:ℝ)*(28*p-7)^5*(8-28*p)^4 +
  (18476473/3764768:ℝ)*(28*p-7)^6*(8-28*p)^3 +
  (30315763/13176688:ℝ)*(28*p-7)^7*(8-28*p)^2 +
  (14411283/23059204:ℝ)*(28*p-7)^8*(8-28*p)^1 +
  (3027130/40353607:ℝ)*(28*p-7)^9*(8-28*p)^0 := by ring
 apply sub_nonneg.mp
 rw [certificate]
 positivity
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
private def loss_bound_1_hi (w : Fin 9 → ℝ) (p : ℝ)
  (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
  (light : ∀ i, w i < p) (mono : Monotone w)
  (iso : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
  (lo : (2:ℝ)/7 ≤ p)
  (e0 : w 2+w 3 ≤ p)
  (e1 : w 2+w 4 ≤ p)
  (e2 : w 2+w 5 ≤ p)
  (e3 : w 2+w 6 ≤ p)
  (e4 : w 2+w 7 ≤ p)
  (e5 : w 2+w 8 ≤ p)
  (e6 : w 3+w 4 ≤ p)
  (e7 : w 3+w 5 ≤ p)
  (e8 : w 3+w 6 ≤ p)
  (e9 : w 3+w 7 ≤ p)
  (e10 : w 3+w 8 ≤ p)
  (e11 : w 4+w 5 ≤ p)
  (e12 : w 4+w 6 ≤ p)
  (e13 : w 4+w 7 ≤ p)
  (e14 : w 4+w 8 ≤ p)
  (e15 : w 5+w 6 ≤ p)
  (e16 : w 5+w 7 ≤ p)
  (e17 : w 5+w 8 ≤ p)
  (e18 : w 6+w 7 ≤ p)
  (e19 : w 6+w 8 ≤ p)
  (e20 : p < w 7+w 8) :
  (1-p)*L3 (z w p) + p*L4 (z w p) ≤ ((105:ℝ)/2 + (-35)*p) := by
 have total : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 = 1 := by
  simpa [Fin.sum_univ_succ, add_assoc] using hs
 have c13 := lz w p hw 27 e20
 have c22 := lz w p hw 48 e20
 have c24 := lz w p hw 63 e20
 have c28 := lz w p hw 73 e20
 have c30 := lz w p hw 79 e20
 have c31 := lz w p hw 82 e20
 have c32 := lz w p hw 83 e20
 have c33 := lz w p hw 104 e20
 have c34 := lz w p hw 119 e20
 have c35 := lz w p hw 129 e20
 have c36 := lz w p hw 135 e20
 have c37 := lz w p hw 138 e20
 have c38 := lz w p hw 139 e20
 have c39 := lz w p hw 154 e20
 have c40 := lz w p hw 164 e20
 have c41 := lz w p hw 170 e20
 have c42 := lz w p hw 173 e20
 have c43 := lz w p hw 174 e20
 have c44 := lz w p hw 184 e20
 have c45 := lz w p hw 190 e20
 have c46 := lz w p hw 193 e20
 have c47 := lz w p hw 194 e20
 have c48 := lz w p hw 200 e20
 have c49 := lz w p hw 203 e20
 have c50 := lz w p hw 204 e20
 have c51 := lz w p hw 207 e20
 have c52 := lz w p hw 208 e20
 have c53 := lz w p hw 209 e20
 have c54 := l2 w p 5 175 (by
  change 2*p < (w 0 + w 1 + w 7) + (w 2 + w 3 + w 4 + w 5)
  linarith only [total, hi, e19])
 have c55 := l2 w p 5 176 (by
  change 2*p < (w 0 + w 1 + w 7) + (w 2 + w 3 + w 4 + w 6)
  linarith only [total, hi, e17])
 have c56 := l2 w p 5 179 (by
  change 2*p < (w 0 + w 1 + w 7) + (w 2 + w 3 + w 5 + w 6)
  linarith only [total, hi, e14])
 have c57 := l2 w p 6 179 (by
  change 2*p < (w 0 + w 1 + w 8) + (w 2 + w 3 + w 5 + w 6)
  linarith only [total, hi, e13])
 have c58 := l2 w p 6 185 (by
  change 2*p < (w 0 + w 1 + w 8) + (w 2 + w 4 + w 5 + w 6)
  linarith only [total, hi, e9])
 have c59 := l2 w p 6 195 (by
  change 2*p < (w 0 + w 1 + w 8) + (w 3 + w 4 + w 5 + w 6)
  linarith only [total, hi, e4])
 have c60 := l2 w p 11 155 (by
  change 2*p < (w 0 + w 2 + w 7) + (w 1 + w 3 + w 4 + w 5)
  linarith only [total, hi, e19])
 have c61 := l2 w p 11 156 (by
  change 2*p < (w 0 + w 2 + w 7) + (w 1 + w 3 + w 4 + w 6)
  linarith only [total, hi, e17])
 have c62 := l2 w p 11 159 (by
  change 2*p < (w 0 + w 2 + w 7) + (w 1 + w 3 + w 5 + w 6)
  linarith only [total, hi, e14])
 have c63 := l2 w p 12 159 (by
  change 2*p < (w 0 + w 2 + w 8) + (w 1 + w 3 + w 5 + w 6)
  linarith only [total, hi, e13])
 have c64 := l2 w p 12 165 (by
  change 2*p < (w 0 + w 2 + w 8) + (w 1 + w 4 + w 5 + w 6)
  linarith only [total, hi, e9])
 have c65 := l2 w p 16 145 (by
  change 2*p < (w 0 + w 3 + w 7) + (w 1 + w 2 + w 4 + w 5)
  linarith only [total, hi, e19])
 have c66 := l2 w p 16 146 (by
  change 2*p < (w 0 + w 3 + w 7) + (w 1 + w 2 + w 4 + w 6)
  linarith only [total, hi, e17])
 have c67 := l2 w p 16 149 (by
  change 2*p < (w 0 + w 3 + w 7) + (w 1 + w 2 + w 5 + w 6)
  linarith only [total, hi, e14])
 have c68 := l2 w p 17 149 (by
  change 2*p < (w 0 + w 3 + w 8) + (w 1 + w 2 + w 5 + w 6)
  linarith only [total, hi, e13])
 have c69 := l2 w p 18 143 (by
  change 2*p < (w 0 + w 4 + w 5) + (w 1 + w 2 + w 3 + w 7)
  linarith only [total, hi, e19])
 have c70 := l2 w p 18 144 (by
  change 2*p < (w 0 + w 4 + w 5) + (w 1 + w 2 + w 3 + w 8)
  linarith only [total, hi, e18])
 have c71 := l2 w p 20 142 (by
  change 2*p < (w 0 + w 4 + w 7) + (w 1 + w 2 + w 3 + w 6)
  linarith only [total, hi, e17])
 have c72 := l2 w p 26 141 (by
  change 2*p < (w 0 + w 6 + w 8) + (w 1 + w 2 + w 3 + w 5)
  linarith only [total, hi, e13])
 have c73 := l2 w p 32 120 (by
  change 2*p < (w 1 + w 2 + w 7) + (w 0 + w 3 + w 4 + w 5)
  linarith only [total, hi, e19])
 have c74 := l2 w p 32 121 (by
  change 2*p < (w 1 + w 2 + w 7) + (w 0 + w 3 + w 4 + w 6)
  linarith only [total, hi, e17])
 have c75 := l2 w p 33 130 (by
  change 2*p < (w 1 + w 2 + w 8) + (w 0 + w 4 + w 5 + w 6)
  linarith only [total, hi, e9])
 have c76 := l2 w p 37 114 (by
  change 2*p < (w 1 + w 3 + w 7) + (w 0 + w 2 + w 5 + w 6)
  linarith only [total, hi, e14])
 have c77 := l2 w p 38 110 (by
  change 2*p < (w 1 + w 3 + w 8) + (w 0 + w 2 + w 4 + w 5)
  linarith only [total, hi, e18])
 have c78 := l2 w p 39 109 (by
  change 2*p < (w 1 + w 4 + w 5) + (w 0 + w 2 + w 3 + w 8)
  linarith only [total, hi, e18])
 have c79 := l2 w p 41 106 (by
  change 2*p < (w 1 + w 4 + w 7) + (w 0 + w 2 + w 3 + w 5)
  linarith only [total, hi, e19])
 have c80 := l2 w p 41 107 (by
  change 2*p < (w 1 + w 4 + w 7) + (w 0 + w 2 + w 3 + w 6)
  linarith only [total, hi, e17])
 have c81 := l2 w p 41 124 (by
  change 2*p < (w 1 + w 4 + w 7) + (w 0 + w 3 + w 5 + w 6)
  linarith only [total, hi, e5])
 have c82 := l2 w p 42 107 (by
  change 2*p < (w 1 + w 4 + w 8) + (w 0 + w 2 + w 3 + w 6)
  linarith only [total, hi, e16])
 have c83 := l2 w p 43 108 (by
  change 2*p < (w 1 + w 5 + w 6) + (w 0 + w 2 + w 3 + w 7)
  linarith only [total, hi, e14])
 have c84 := l2 w p 44 105 (by
  change 2*p < (w 1 + w 5 + w 7) + (w 0 + w 2 + w 3 + w 4)
  linarith only [total, hi, e19])
 have c85 := l2 w p 45 105 (by
  change 2*p < (w 1 + w 5 + w 8) + (w 0 + w 2 + w 3 + w 4)
  linarith only [total, hi, e18])
 have c86 := l2 w p 46 110 (by
  change 2*p < (w 1 + w 6 + w 7) + (w 0 + w 2 + w 4 + w 5)
  linarith only [total, hi, e10])
 have c87 := l3 w p 49 45 25 (by
  change 3*p < (w 2 + w 3 + w 4) + (w 1 + w 5 + w 8) + (w 0 + w 6 + w 7)
  linarith only [total, hi])
 have c88 := l3 w p 49 46 24 (by
  change 3*p < (w 2 + w 3 + w 4) + (w 1 + w 6 + w 7) + (w 0 + w 5 + w 8)
  linarith only [total, hi])
 have c89 := l3 w p 50 46 21 (by
  change 3*p < (w 2 + w 3 + w 5) + (w 1 + w 6 + w 7) + (w 0 + w 4 + w 8)
  linarith only [total, hi])
 have c90 := l3 w p 50 47 20 (by
  change 3*p < (w 2 + w 3 + w 5) + (w 1 + w 6 + w 8) + (w 0 + w 4 + w 7)
  linarith only [total, hi])
 have c91 := l3 w p 51 42 23 (by
  change 3*p < (w 2 + w 3 + w 6) + (w 1 + w 4 + w 8) + (w 0 + w 5 + w 7)
  linarith only [total, hi])
 have c92 := l2 w p 51 97 (by
  change 2*p < (w 2 + w 3 + w 6) + (w 0 + w 1 + w 4 + w 7)
  linarith only [total, hi, e17])
 have c93 := l3 w p 52 39 26 (by
  change 3*p < (w 2 + w 3 + w 7) + (w 1 + w 4 + w 5) + (w 0 + w 6 + w 8)
  linarith only [total, hi])
 have c94 := l3 w p 52 40 24 (by
  change 3*p < (w 2 + w 3 + w 7) + (w 1 + w 4 + w 6) + (w 0 + w 5 + w 8)
  linarith only [total, hi])
 have c95 := l3 w p 53 40 23 (by
  change 3*p < (w 2 + w 3 + w 8) + (w 1 + w 4 + w 6) + (w 0 + w 5 + w 7)
  linarith only [total, hi])
 have c96 := l3 w p 53 43 20 (by
  change 3*p < (w 2 + w 3 + w 8) + (w 1 + w 5 + w 6) + (w 0 + w 4 + w 7)
  linarith only [total, hi])
 have c97 := l2 w p 53 95 (by
  change 2*p < (w 2 + w 3 + w 8) + (w 0 + w 1 + w 4 + w 5)
  linarith only [total, hi, e18])
 have c98 := l3 w p 54 38 25 (by
  change 3*p < (w 2 + w 4 + w 5) + (w 1 + w 3 + w 8) + (w 0 + w 6 + w 7)
  linarith only [total, hi])
 have c99 := l2 w p 54 93 (by
  change 2*p < (w 2 + w 4 + w 5) + (w 0 + w 1 + w 3 + w 7)
  linarith only [total, hi, e19])
 have c100 := l2 w p 54 102 (by
  change 2*p < (w 2 + w 4 + w 5) + (w 0 + w 1 + w 6 + w 7)
  linarith only [total, hi, e10])
 have c101 := l2 w p 54 103 (by
  change 2*p < (w 2 + w 4 + w 5) + (w 0 + w 1 + w 6 + w 8)
  linarith only [total, hi, e9])
 have c102 := l3 w p 55 38 23 (by
  change 3*p < (w 2 + w 4 + w 6) + (w 1 + w 3 + w 8) + (w 0 + w 5 + w 7)
  linarith only [total, hi])
 have c103 := l3 w p 55 44 17 (by
  change 3*p < (w 2 + w 4 + w 6) + (w 1 + w 5 + w 7) + (w 0 + w 3 + w 8)
  linarith only [total, hi])
 have c104 := l3 w p 56 36 24 (by
  change 3*p < (w 2 + w 4 + w 7) + (w 1 + w 3 + w 6) + (w 0 + w 5 + w 8)
  linarith only [total, hi])
 have c105 := l3 w p 56 47 14 (by
  change 3*p < (w 2 + w 4 + w 7) + (w 1 + w 6 + w 8) + (w 0 + w 3 + w 5)
  linarith only [total, hi])
 have c106 := l2 w p 56 99 (by
  change 2*p < (w 2 + w 4 + w 7) + (w 0 + w 1 + w 5 + w 6)
  linarith only [total, hi, e10])
 have c107 := l3 w p 57 37 22 (by
  change 3*p < (w 2 + w 4 + w 8) + (w 1 + w 3 + w 7) + (w 0 + w 5 + w 6)
  linarith only [total, hi])
 have c108 := l2 w p 58 94 (by
  change 2*p < (w 2 + w 5 + w 6) + (w 0 + w 1 + w 3 + w 8)
  linarith only [total, hi, e13])
 have c109 := l2 w p 59 90 (by
  change 2*p < (w 2 + w 5 + w 7) + (w 0 + w 1 + w 3 + w 4)
  linarith only [total, hi, e19])
 have c110 := l2 w p 59 96 (by
  change 2*p < (w 2 + w 5 + w 7) + (w 0 + w 1 + w 4 + w 6)
  linarith only [total, hi, e10])
 have c111 := l2 w p 61 91 (by
  change 2*p < (w 2 + w 6 + w 7) + (w 0 + w 1 + w 3 + w 5)
  linarith only [total, hi, e14])
 have c112 := l2 w p 64 88 (by
  change 2*p < (w 3 + w 4 + w 5) + (w 0 + w 1 + w 2 + w 7)
  linarith only [total, hi, e19])
 have c113 := l2 w p 64 103 (by
  change 2*p < (w 3 + w 4 + w 5) + (w 0 + w 1 + w 6 + w 8)
  linarith only [total, hi, e4])
 have c114 := l2 w p 65 100 (by
  change 2*p < (w 3 + w 4 + w 6) + (w 0 + w 1 + w 5 + w 7)
  linarith only [total, hi, e5])
 have c115 := l2 w p 65 101 (by
  change 2*p < (w 3 + w 4 + w 6) + (w 0 + w 1 + w 5 + w 8)
  linarith only [total, hi, e4])
 have c116 := l3 w p 66 47 9 (by
  change 3*p < (w 3 + w 4 + w 7) + (w 1 + w 6 + w 8) + (w 0 + w 2 + w 5)
  linarith only [total, hi])
 have c117 := l2 w p 66 87 (by
  change 2*p < (w 3 + w 4 + w 7) + (w 0 + w 1 + w 2 + w 6)
  linarith only [total, hi, e17])
 have c118 := l3 w p 67 59 4 (by
  change 3*p < (w 3 + w 4 + w 8) + (w 2 + w 5 + w 7) + (w 0 + w 1 + w 6)
  linarith only [total, hi])
 have c119 := l3 w p 67 61 3 (by
  change 3*p < (w 3 + w 4 + w 8) + (w 2 + w 6 + w 7) + (w 0 + w 1 + w 5)
  linarith only [total, hi])
 have c120 := l3 w p 68 32 21 (by
  change 3*p < (w 3 + w 5 + w 6) + (w 1 + w 2 + w 7) + (w 0 + w 4 + w 8)
  linarith only [total, hi])
 have c121 := l2 w p 68 98 (by
  change 2*p < (w 3 + w 5 + w 6) + (w 0 + w 1 + w 4 + w 8)
  linarith only [total, hi, e4])
 have c122 := l3 w p 69 40 12 (by
  change 3*p < (w 3 + w 5 + w 7) + (w 1 + w 4 + w 6) + (w 0 + w 2 + w 8)
  linarith only [total, hi])
 have c123 := l2 w p 69 96 (by
  change 2*p < (w 3 + w 5 + w 7) + (w 0 + w 1 + w 4 + w 6)
  linarith only [total, hi, e5])
 have c124 := l2 w p 69 111 (by
  change 2*p < (w 3 + w 5 + w 7) + (w 0 + w 2 + w 4 + w 6)
  linarith only [total, hi, (iso 8).2])
 have c125 := l3 w p 71 42 9 (by
  change 3*p < (w 3 + w 6 + w 7) + (w 1 + w 4 + w 8) + (w 0 + w 2 + w 5)
  linarith only [total, hi])
 have c126 := l3 w p 71 57 3 (by
  change 3*p < (w 3 + w 6 + w 7) + (w 2 + w 4 + w 8) + (w 0 + w 1 + w 5)
  linarith only [total, hi])
 have c127 := l2 w p 71 85 (by
  change 2*p < (w 3 + w 6 + w 7) + (w 0 + w 1 + w 2 + w 4)
  linarith only [total, hi, e17])
 have c128 := l2 w p 74 89 (by
  change 2*p < (w 4 + w 5 + w 6) + (w 0 + w 1 + w 2 + w 8)
  linarith only [total, hi, e9])
 have c129 := l3 w p 75 38 10 (by
  change 3*p < (w 4 + w 5 + w 7) + (w 1 + w 3 + w 8) + (w 0 + w 2 + w 6)
  linarith only [total, hi])
 have c130 := l3 w p 75 47 7 (by
  change 3*p < (w 4 + w 5 + w 7) + (w 1 + w 6 + w 8) + (w 0 + w 2 + w 3)
  linarith only [total, hi])
 have c131 := l2 w p 75 92 (by
  change 2*p < (w 4 + w 5 + w 7) + (w 0 + w 1 + w 3 + w 6)
  linarith only [total, hi, e5])
 have c132 := l3 w p 77 38 9 (by
  change 3*p < (w 4 + w 6 + w 7) + (w 1 + w 3 + w 8) + (w 0 + w 2 + w 5)
  linarith only [total, hi])
 have c133 := l2 w p 77 84 (by
  change 2*p < (w 4 + w 6 + w 7) + (w 0 + w 1 + w 2 + w 3)
  linarith only [total, hi, e17])
 have c134 := l2 w p 77 86 (by
  change 2*p < (w 4 + w 6 + w 7) + (w 0 + w 1 + w 2 + w 5)
  linarith only [total, hi, e10])
 have c135 := l3 w p 80 33 13 (by
  change 3*p < (w 5 + w 6 + w 7) + (w 1 + w 2 + w 8) + (w 0 + w 3 + w 4)
  linarith only [total, hi])
 have c136 := l2 w p 80 140 (by
  change 2*p < (w 5 + w 6 + w 7) + (w 1 + w 2 + w 3 + w 4)
  linarith only [total, hi, (iso 8).1])
 have c137 := l0 w p 60 (by
  change p < w 2 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c138 := l0 w p 62 (by
  change p < w 2 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c139 := l0 w p 70 (by
  change p < w 3 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c140 := l0 w p 72 (by
  change p < w 3 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c141 := l0 w p 76 (by
  change p < w 4 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (4)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c142 := l0 w p 78 (by
  change p < w 4 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (4)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (2)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c143 := l0 w p 81 (by
  change p < w 5 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (4)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (5)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (2)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (3)*(hlose)
  linarith only [total, hb, hi])
 have c144 := l0 w p 112 (by
  change p < w 0 + w 2 + w 4 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (e17) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c145 := l0 w p 113 (by
  change p < w 0 + w 2 + w 4 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (e15) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c146 := l0 w p 115 (by
  change p < w 0 + w 2 + w 5 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (e10) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c147 := l0 w p 116 (by
  change p < w 0 + w 2 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (e12) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c148 := l0 w p 117 (by
  change p < w 0 + w 2 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (2)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (e10) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c149 := l0 w p 118 (by
  change p < w 0 + w 2 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (e6) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c150 := l0 w p 122 (by
  change p < w 0 + w 3 + w 4 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + (e19) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c151 := l0 w p 123 (by
  change p < w 0 + w 3 + w 4 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (e15) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c152 := l0 w p 125 (by
  change p < w 0 + w 3 + w 5 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + ((iso 8).2) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c153 := l0 w p 126 (by
  change p < w 0 + w 3 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (1/2:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (3/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (3/2:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (1/4:ℝ)*(e18) + (5/2:ℝ)*(hlose) + (3/2:ℝ)*(hw 0)
  linarith only [total, hb, hi])
 have c154 := l0 w p 127 (by
  change p < w 0 + w 3 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (2)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + ((iso 8).2) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c155 := l0 w p 128 (by
  change p < w 0 + w 3 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (8/3:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (1/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (4/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (7/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (2/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (5/3:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (8/3:ℝ)*(hlose) + (5/3:ℝ)*(hw 0)
  linarith only [total, hb, hi])
 have c156 := l0 w p 131 (by
  change p < w 0 + w 4 + w 5 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (2:Fin 9) ≤ 3 by decide)) + (2)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + ((iso 8).2) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c157 := l0 w p 132 (by
  change p < w 0 + w 4 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (3/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (3/2:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (1/4:ℝ)*(e18) + (5/2:ℝ)*(hlose) + (3/2:ℝ)*(hw 0)
  linarith only [total, hb, hi])
 have c158 := l0 w p 133 (by
  change p < w 0 + w 4 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (2:Fin 9) ≤ 3 by decide)) + (2)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (2)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + ((iso 8).2) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c159 := l0 w p 134 (by
  change p < w 0 + w 4 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (8/3:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (4/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (7/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (2/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (5/3:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (8/3:ℝ)*(hlose) + (5/3:ℝ)*(hw 0)
  linarith only [total, hb, hi])
 have c160 := l0 w p 136 (by
  change p < w 0 + w 5 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (2:Fin 9) ≤ 3 by decide)) + (2)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (3)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (2)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (6:Fin 9) ≤ 7 by decide)) + ((iso 8).2) + (2)*(hlose) + (hw 0)
  linarith only [total, hb, hi])
 have c161 := l0 w p 137 (by
  change p < w 0 + w 5 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (8/3:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (4)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (7/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (2/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (5/3:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (8/3:ℝ)*(hlose) + (5/3:ℝ)*(hw 0)
  linarith only [total, hb, hi])
 have c162 := l0 w p 147 (by
  change p < w 1 + w 2 + w 4 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/2:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/2:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (1/2:ℝ)*(e7) + (e19) + (3/2:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c163 := l0 w p 148 (by
  change p < w 1 + w 2 + w 4 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/2:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/2:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/2:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (1/2:ℝ)*(e7) + (1/2:ℝ)*(e15) + (1/2:ℝ)*(e18) + (3/2:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c164 := l0 w p 150 (by
  change p < w 1 + w 2 + w 5 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/2:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (1/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (1/4:ℝ)*(e8) + (3/4:ℝ)*(e10) + (1/4:ℝ)*(e11) + (1/4:ℝ)*(e19) + (3/2:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c165 := l0 w p 151 (by
  change p < w 1 + w 2 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/2:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (1/2:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (e8) + (1/2:ℝ)*(e13) + (3/2:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c166 := l0 w p 152 (by
  change p < w 1 + w 2 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/2:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (5:Fin 9) ≤ 6 by decide)) + (1/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (1/2:ℝ)*(e6) + (1/2:ℝ)*(e10) + (1/2:ℝ)*(e17) + (3/2:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c167 := l0 w p 153 (by
  change p < w 1 + w 2 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (3)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/2:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (1/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/2:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (e7) + (1/2:ℝ)*(e13) + (3/2:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c168 := l0 w p 157 (by
  change p < w 1 + w 3 + w 4 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (17/6:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/3:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (4/3:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (2/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (2/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (1/6:ℝ)*(e15) + (5/6:ℝ)*(e17) + (1/6:ℝ)*(e19) + (5/3:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c169 := l0 w p 158 (by
  change p < w 1 + w 3 + w 4 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (17/6:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/3:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (4/3:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (2/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/6:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (2/3:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (5/6:ℝ)*(e15) + (1/3:ℝ)*(e18) + (5/3:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c170 := l0 w p 160 (by
  change p < w 1 + w 3 + w 5 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (3/4:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (3/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (1/4:ℝ)*((iso 8).1) + (1/4:ℝ)*(e5) + (1/4:ℝ)*(e14) + (1/4:ℝ)*(e19) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c171 := l0 w p 161 (by
  change p < w 1 + w 3 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (5/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (1/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (1/2:ℝ)*(e18) + (2)*(hlose)
  linarith only [total, hb, hi])
 have c172 := l0 w p 162 (by
  change p < w 1 + w 3 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (3/4:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (1/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (1/4:ℝ)*((iso 8).1) + (3/4:ℝ)*(e14) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c173 := l0 w p 163 (by
  change p < w 1 + w 3 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (5/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (1/2:ℝ)*(e11) + (2)*(hlose)
  linarith only [total, hb, hi])
 have c174 := l0 w p 166 (by
  change p < w 1 + w 4 + w 5 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (1/4:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/2:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3/2:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (3/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (3/4:ℝ)*(e5) + (1/4:ℝ)*(e19) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c175 := l0 w p 167 (by
  change p < w 1 + w 4 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (5/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (2)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (1/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (1/2:ℝ)*(e18) + (2)*(hlose)
  linarith only [total, hb, hi])
 have c176 := l0 w p 168 (by
  change p < w 1 + w 4 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (3/4:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (1/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (5/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (1/4:ℝ)*((iso 8).1) + (3/4:ℝ)*(e5) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c177 := l0 w p 169 (by
  change p < w 1 + w 4 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/3:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (2)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (2/3:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (5/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (4/3:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (7/3:ℝ)*(hlose) + (1/3:ℝ)*(hw 1)
  linarith only [total, hb, hi])
 have c178 := l0 w p 171 (by
  change p < w 1 + w 5 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (3/4:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (1/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (5/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (9/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (1/4:ℝ)*((iso 8).1) + (3/4:ℝ)*(e5) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c179 := l0 w p 172 (by
  change p < w 1 + w 5 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (7/3:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (2)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (3)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (5/3:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (4/3:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (7/3:ℝ)*(hlose) + (1/3:ℝ)*(hw 1)
  linarith only [total, hb, hi])
 have c180 := l0 w p 177 (by
  change p < w 2 + w 3 + w 4 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (17/6:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (4/3:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (2/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (2/3:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (1/6:ℝ)*(e15) + (5/6:ℝ)*(e17) + (1/6:ℝ)*(e19) + (5/3:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c181 := l0 w p 178 (by
  change p < w 2 + w 3 + w 4 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (17/6:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (4/3:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (2/3:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/6:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (2/3:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (5/6:ℝ)*(e15) + (1/3:ℝ)*(e18) + (5/3:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c182 := l0 w p 180 (by
  change p < w 2 + w 3 + w 5 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (3/2:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (1/2:ℝ)*((iso 8).2) + (1/4:ℝ)*(e14) + (1/4:ℝ)*(e19) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c183 := l0 w p 181 (by
  change p < w 2 + w 3 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (5/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (1/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (1/2:ℝ)*(e18) + (2)*(hlose)
  linarith only [total, hb, hi])
 have c184 := l0 w p 182 (by
  change p < w 2 + w 3 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (1/2:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (3/2:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (1/2:ℝ)*((iso 8).1) + (1/2:ℝ)*(e17) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c185 := l0 w p 183 (by
  change p < w 2 + w 3 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (5/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (mono (show (5:Fin 9) ≤ 6 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (1/2:ℝ)*(e11) + (2)*(hlose)
  linarith only [total, hb, hi])
 have c186 := l0 w p 186 (by
  change p < w 2 + w 4 + w 5 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (1/4:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (5/4:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (1/2:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3/2:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (3/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (3/4:ℝ)*((iso 8).1) + (1/4:ℝ)*(e19) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c187 := l0 w p 187 (by
  change p < w 2 + w 4 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (5/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (mono (show (2:Fin 9) ≤ 3 by decide)) + (2)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (1/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (1/2:ℝ)*(e18) + (2)*(hlose)
  linarith only [total, hb, hi])
 have c188 := l0 w p 188 (by
  change p < w 2 + w 4 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (1:Fin 9) ≤ 2 by decide)) + (1/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (5/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + ((iso 8).2) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c189 := l0 w p 189 (by
  change p < w 2 + w 4 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (9/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (7/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (5/4:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (9/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c190 := l0 w p 191 (by
  change p < w 2 + w 5 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (mono (show (1:Fin 9) ≤ 2 by decide)) + (1/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (5/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (9/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + ((iso 8).2) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c191 := l0 w p 192 (by
  change p < w 2 + w 5 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (9/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (7/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (11/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (5/4:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (9/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c192 := l0 w p 196 (by
  change p < w 3 + w 4 + w 5 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (1/4:ℝ)*(mono (show (0:Fin 9) ≤ 1 by decide)) + (5/4:ℝ)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (9/4:ℝ)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3/2:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (3/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (3/4:ℝ)*((iso 8).1) + (1/4:ℝ)*(e19) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c193 := l0 w p 197 (by
  change p < w 3 + w 4 + w 5 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (5/2:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (2)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (mono (show (4:Fin 9) ≤ 5 by decide)) + (1/2:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (mono (show (7:Fin 9) ≤ 8 by decide)) + (1/2:ℝ)*(e18) + (2)*(hlose)
  linarith only [total, hb, hi])
 have c194 := l0 w p 198 (by
  change p < w 3 + w 4 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (5/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + ((iso 8).1) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c195 := l0 w p 199 (by
  change p < w 3 + w 4 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (9/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (7/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (1/2:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (5/4:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (9/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c196 := l0 w p 201 (by
  change p < w 3 + w 5 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (5/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (9/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (e5) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c197 := l0 w p 202 (by
  change p < w 3 + w 5 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (9/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (7/4:ℝ)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (11/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (5/4:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (9/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c198 := l0 w p 205 (by
  change p < w 4 + w 5 + w 6 + w 7
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (11/4:ℝ)*p := by
   linear_combination (mono (show (1:Fin 9) ≤ 2 by decide)) + (2)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (3)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (9/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (3/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + ((iso 8).1) + (7/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c199 := l0 w p 206 (by
  change p < w 4 + w 5 + w 6 + w 8
  by_contra! hlose
  have hb : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 ≤ (9/4:ℝ)*p := by
   linear_combination (mono (show (0:Fin 9) ≤ 1 by decide)) + (2)*(mono (show (1:Fin 9) ≤ 2 by decide)) + (3)*(mono (show (2:Fin 9) ≤ 3 by decide)) + (4)*(mono (show (3:Fin 9) ≤ 4 by decide)) + (11/4:ℝ)*(mono (show (4:Fin 9) ≤ 5 by decide)) + (3/2:ℝ)*(mono (show (5:Fin 9) ≤ 6 by decide)) + (1/4:ℝ)*(mono (show (6:Fin 9) ≤ 7 by decide)) + (5/4:ℝ)*(mono (show (7:Fin 9) ≤ 8 by decide)) + (9/4:ℝ)*(hlose)
  linarith only [total, hb, hi])
 have c200 := lm w p 59 44 (by
  change w 1 + w 5 + w 7 ≤ w 2 + w 5 + w 7
  linarith only [mono (show (1:Fin 9) ≤ 2 by decide)])
 have c201 := lm w p 75 69 (by
  change w 3 + w 5 + w 7 ≤ w 4 + w 5 + w 7
  linarith only [mono (show (3:Fin 9) ≤ 4 by decide)])
 have c203 := l2 w p 17 185 (by
  change 2*p < (w 0 + w 3 + w 8) + (w 2 + w 4 + w 5 + w 6)
  linarith only [total, hi, (iso 7).2])
 have c204 := l2 w p 32 195 (by
  change 2*p < (w 1 + w 2 + w 7) + (w 3 + w 4 + w 5 + w 6)
  linarith only [total, hi, (iso 8).1])
 have c205 := l2 w p 33 121 (by
  change 2*p < (w 1 + w 2 + w 8) + (w 0 + w 3 + w 4 + w 6)
  linarith only [total, hi, e16])
 have c206 := l2 w p 37 130 (by
  change 2*p < (w 1 + w 3 + w 7) + (w 0 + w 4 + w 5 + w 6)
  linarith only [total, hi, e5])
 have c207 := l3 w p 49 47 23 (by
  change 3*p < (w 2 + w 3 + w 4) + (w 1 + w 6 + w 8) + (w 0 + w 5 + w 7)
  linarith only [total, hi])
 have c208 := l3 w p 51 44 21 (by
  change 3*p < (w 2 + w 3 + w 6) + (w 1 + w 5 + w 7) + (w 0 + w 4 + w 8)
  linarith only [total, hi])
 have c209 := l2 w p 51 98 (by
  change 2*p < (w 2 + w 3 + w 6) + (w 0 + w 1 + w 4 + w 8)
  linarith only [total, hi, e16])
 have c210 := l3 w p 53 46 18 (by
  change 3*p < (w 2 + w 3 + w 8) + (w 1 + w 6 + w 7) + (w 0 + w 4 + w 5)
  linarith only [total, hi])
 have c211 := l2 w p 55 93 (by
  change 2*p < (w 2 + w 4 + w 6) + (w 0 + w 1 + w 3 + w 7)
  linarith only [total, hi, e17])
 have c212 := l2 w p 55 94 (by
  change 2*p < (w 2 + w 4 + w 6) + (w 0 + w 1 + w 3 + w 8)
  linarith only [total, hi, e16])
 have c213 := l2 w p 57 91 (by
  change 2*p < (w 2 + w 4 + w 8) + (w 0 + w 1 + w 3 + w 5)
  linarith only [total, hi, e18])
 have c214 := l2 w p 61 95 (by
  change 2*p < (w 2 + w 6 + w 7) + (w 0 + w 1 + w 4 + w 5)
  linarith only [total, hi, e10])
 have c215 := l2 w p 64 89 (by
  change 2*p < (w 3 + w 4 + w 5) + (w 0 + w 1 + w 2 + w 8)
  linarith only [total, hi, e18])
 have c216 := l2 w p 66 86 (by
  change 2*p < (w 3 + w 4 + w 7) + (w 0 + w 1 + w 2 + w 5)
  linarith only [total, hi, e19])
 have c217 := l3 w p 67 30 25 (by
  change 3*p < (w 3 + w 4 + w 8) + (w 1 + w 2 + w 5) + (w 0 + w 6 + w 7)
  linarith only [total, hi])
 have c218 := l3 w p 69 42 10 (by
  change 3*p < (w 3 + w 5 + w 7) + (w 1 + w 4 + w 8) + (w 0 + w 2 + w 6)
  linarith only [total, hi])
 have c219 := l3 w p 71 45 8 (by
  change 3*p < (w 3 + w 6 + w 7) + (w 1 + w 5 + w 8) + (w 0 + w 2 + w 4)
  linarith only [total, hi])
 have c220 := l2 w p 74 144 (by
  change 2*p < (w 4 + w 5 + w 6) + (w 1 + w 2 + w 3 + w 8)
  linarith only [total, hi, (iso 7).1])
 have c221 := lm w p 85 84 (by
  change w 0 + w 1 + w 2 + w 3 ≤ w 0 + w 1 + w 2 + w 4
  linarith only [mono (show (3:Fin 9) ≤ 4 by decide)])
 have c222 := lm w p 195 185 (by
  change w 2 + w 4 + w 5 + w 6 ≤ w 3 + w 4 + w 5 + w 6
  linarith only [mono (show (2:Fin 9) ≤ 3 by decide)])
 have U (j : Fin 210) : z w p j ≤ 1 := lu w p j
 have N (j : Fin 210) : 0 ≤ z w p j := ln w p j
 generalize he : z w p = zz at *
 have ep0 : (5/7:ℝ)*L3 zz + (2/7:ℝ)*L4 zz ≤ (85:ℝ)/2 := by
  dsimp only [L3, L4]
  linear_combination (5/7:ℝ)*(U 0) + (5/7:ℝ)*(U 1) + (5/7:ℝ)*(U 2) + (3/7:ℝ)*(U 4) + (17/28:ℝ)*(U 7) + (5/7:ℝ)*(U 8) + (1/2:ℝ)*(U 10) + (2/7:ℝ)*(U 13) + (19/28:ℝ)*(U 14) + (5/7:ℝ)*(U 15) + (1/7:ℝ)*(U 18) + (5/7:ℝ)*(U 19) + (2/7:ℝ)*(U 22) + (5/7:ℝ)*c13 + (5/7:ℝ)*(U 28) + (5/7:ℝ)*(U 29) + (5/7:ℝ)*(U 30) + (5/7:ℝ)*(U 31) + (5/7:ℝ)*(U 34) + (5/7:ℝ)*(U 35) + (9/28:ℝ)*(U 36) + (1/7:ℝ)*(U 43) + (5/7:ℝ)*c22 + (3/7:ℝ)*(U 58) + (5/7:ℝ)*c24 + (1/4:ℝ)*(U 64) + (1/7:ℝ)*(U 65) + (2/7:ℝ)*(U 68) + (5/7:ℝ)*c28 + (3/7:ℝ)*(U 74) + (5/7:ℝ)*c30 + (5/7:ℝ)*c31 + (5/7:ℝ)*c32 + (2/7:ℝ)*c33 + (2/7:ℝ)*c34 + (2/7:ℝ)*c35 + (2/7:ℝ)*c36 + (2/7:ℝ)*c37 + (2/7:ℝ)*c38 + (2/7:ℝ)*c39 + (2/7:ℝ)*c40 + (2/7:ℝ)*c41 + (2/7:ℝ)*c42 + (2/7:ℝ)*c43 + (2/7:ℝ)*c44 + (2/7:ℝ)*c45 + (2/7:ℝ)*c46 + (2/7:ℝ)*c47 + (2/7:ℝ)*c48 + (2/7:ℝ)*c49 + (2/7:ℝ)*c50 + (2/7:ℝ)*c51 + (2/7:ℝ)*c52 + (2/7:ℝ)*c53 + (2/7:ℝ)*c54 + (2/7:ℝ)*c55 + (1/7:ℝ)*c56 + (1/7:ℝ)*c57 + (2/7:ℝ)*c58 + (2/7:ℝ)*c59 + (2/7:ℝ)*c60 + (2/7:ℝ)*c61 + (1/7:ℝ)*c62 + (1/7:ℝ)*c63 + (2/7:ℝ)*c64 + (2/7:ℝ)*c65 + (2/7:ℝ)*c66 + (1/7:ℝ)*c67 + (1/7:ℝ)*c68 + (2/7:ℝ)*c69 + (2/7:ℝ)*c70 + (2/7:ℝ)*c71 + (2/7:ℝ)*c72 + (2/7:ℝ)*c73 + (2/7:ℝ)*c74 + (2/7:ℝ)*c75 + (2/7:ℝ)*c76 + (5/28:ℝ)*c77 + (2/7:ℝ)*c78 + (2/7:ℝ)*c79 + (1/7:ℝ)*c80 + (2/7:ℝ)*c81 + (1/7:ℝ)*c82 + (2/7:ℝ)*c83 + (1/4:ℝ)*c84 + (1/28:ℝ)*c85 + (3/28:ℝ)*c86 + (19/28:ℝ)*c87 + (1/28:ℝ)*c88 + (4/7:ℝ)*c89 + (1/7:ℝ)*c90 + (3/7:ℝ)*c91 + (2/7:ℝ)*c92 + (3/7:ℝ)*c93 + (2/7:ℝ)*c94 + (1/7:ℝ)*c95 + (2/7:ℝ)*c96 + (2/7:ℝ)*c97 + (1/28:ℝ)*c98 + (2/7:ℝ)*c99 + (2/7:ℝ)*c100 + (3/28:ℝ)*c101 + (1/7:ℝ)*c102 + (4/7:ℝ)*c103 + (11/28:ℝ)*c104 + (1/28:ℝ)*c105 + (2/7:ℝ)*c106 + (3/7:ℝ)*c107 + (2/7:ℝ)*c108 + (2/7:ℝ)*c109 + (1/28:ℝ)*c110 + (2/7:ℝ)*c111 + (2/7:ℝ)*c112 + (5/28:ℝ)*c113 + (2/7:ℝ)*c114 + (2/7:ℝ)*c115 + (3/7:ℝ)*c116 + (2/7:ℝ)*c117 + (2/7:ℝ)*c118 + (3/7:ℝ)*c119 + (1/7:ℝ)*c120 + (2/7:ℝ)*c121 + (2/7:ℝ)*c122 + (1/4:ℝ)*c123 + (2/7:ℝ)*c124 + (1/7:ℝ)*c125 + (2/7:ℝ)*c126 + (2/7:ℝ)*c127 + (2/7:ℝ)*c128 + (3/14:ℝ)*c129 + (3/28:ℝ)*c130 + (2/7:ℝ)*c131 + (1/7:ℝ)*c132 + (2/7:ℝ)*c133 + (2/7:ℝ)*c134 + (3/7:ℝ)*c135 + (2/7:ℝ)*c136 + (5/7:ℝ)*c137 + (5/7:ℝ)*c138 + (5/7:ℝ)*c139 + (5/7:ℝ)*c140 + (5/7:ℝ)*c141 + (5/7:ℝ)*c142 + (5/7:ℝ)*c143 + (2/7:ℝ)*c144 + (2/7:ℝ)*c145 + (2/7:ℝ)*c146 + (2/7:ℝ)*c147 + (2/7:ℝ)*c148 + (2/7:ℝ)*c149 + (2/7:ℝ)*c150 + (2/7:ℝ)*c151 + (2/7:ℝ)*c152 + (2/7:ℝ)*c153 + (2/7:ℝ)*c154 + (2/7:ℝ)*c155 + (2/7:ℝ)*c156 + (2/7:ℝ)*c157 + (2/7:ℝ)*c158 + (2/7:ℝ)*c159 + (2/7:ℝ)*c160 + (2/7:ℝ)*c161 + (2/7:ℝ)*c162 + (2/7:ℝ)*c163 + (2/7:ℝ)*c164 + (2/7:ℝ)*c165 + (2/7:ℝ)*c166 + (2/7:ℝ)*c167 + (2/7:ℝ)*c168 + (2/7:ℝ)*c169 + (2/7:ℝ)*c170 + (2/7:ℝ)*c171 + (2/7:ℝ)*c172 + (2/7:ℝ)*c173 + (2/7:ℝ)*c174 + (2/7:ℝ)*c175 + (2/7:ℝ)*c176 + (2/7:ℝ)*c177 + (2/7:ℝ)*c178 + (2/7:ℝ)*c179 + (2/7:ℝ)*c180 + (2/7:ℝ)*c181 + (2/7:ℝ)*c182 + (2/7:ℝ)*c183 + (2/7:ℝ)*c184 + (2/7:ℝ)*c185 + (2/7:ℝ)*c186 + (2/7:ℝ)*c187 + (2/7:ℝ)*c188 + (2/7:ℝ)*c189 + (2/7:ℝ)*c190 + (2/7:ℝ)*c191 + (2/7:ℝ)*c192 + (2/7:ℝ)*c193 + (2/7:ℝ)*c194 + (2/7:ℝ)*c195 + (2/7:ℝ)*c196 + (2/7:ℝ)*c197 + (2/7:ℝ)*c198 + (2/7:ℝ)*c199 + (3/28:ℝ)*c200 + (3/28:ℝ)*c201
 have ep1 : (2/3:ℝ)*L3 zz + (1/3:ℝ)*L4 zz ≤ (245:ℝ)/6 := by
  dsimp only [L3, L4]
  linear_combination (2/3:ℝ)*(U 0) + (2/3:ℝ)*(U 1) + (2/3:ℝ)*(U 2) + (2/3:ℝ)*(U 4) + (2/3:ℝ)*(U 7) + (1/3:ℝ)*(U 8) + (2/3:ℝ)*(U 9) + (1/3:ℝ)*(U 13) + (2/3:ℝ)*(U 14) + (2/3:ℝ)*(U 15) + (2/3:ℝ)*(U 19) + (2/3:ℝ)*(U 22) + (2/3:ℝ)*c13 + (2/3:ℝ)*(U 28) + (2/3:ℝ)*(U 29) + (1/3:ℝ)*(U 30) + (2/3:ℝ)*(U 31) + (2/3:ℝ)*(U 34) + (2/3:ℝ)*(U 35) + (1/3:ℝ)*(U 36) + (1/3:ℝ)*(U 43) + (2/3:ℝ)*c22 + (1/2:ℝ)*(U 58) + (2/3:ℝ)*c24 + (1/3:ℝ)*(U 68) + (2/3:ℝ)*c28 + (1/3:ℝ)*(U 74) + (2/3:ℝ)*c30 + (2/3:ℝ)*c31 + (2/3:ℝ)*c32 + (1/3:ℝ)*c33 + (1/3:ℝ)*c34 + (1/3:ℝ)*c35 + (1/3:ℝ)*c36 + (1/3:ℝ)*c37 + (1/3:ℝ)*c38 + (1/3:ℝ)*c39 + (1/3:ℝ)*c40 + (1/3:ℝ)*c41 + (1/3:ℝ)*c42 + (1/3:ℝ)*c43 + (1/3:ℝ)*c44 + (1/3:ℝ)*c45 + (1/3:ℝ)*c46 + (1/3:ℝ)*c47 + (1/3:ℝ)*c48 + (1/3:ℝ)*c49 + (1/3:ℝ)*c50 + (1/3:ℝ)*c51 + (1/3:ℝ)*c52 + (1/3:ℝ)*c53 + (1/3:ℝ)*c54 + (1/3:ℝ)*c55 + (1/3:ℝ)*c57 + (1/3:ℝ)*c58 + (1/3:ℝ)*c60 + (1/3:ℝ)*c61 + (1/3:ℝ)*c63 + (1/3:ℝ)*c64 + (1/3:ℝ)*c65 + (1/3:ℝ)*c66 + (1/3:ℝ)*c68 + (1/6:ℝ)*c203 + (1/3:ℝ)*c69 + (1/3:ℝ)*c71 + (1/3:ℝ)*c72 + (1/3:ℝ)*c73 + (1/6:ℝ)*c204 + (1/3:ℝ)*c205 + (1/3:ℝ)*c76 + (1/3:ℝ)*c206 + (1/3:ℝ)*c77 + (1/3:ℝ)*c78 + (1/3:ℝ)*c79 + (1/3:ℝ)*c81 + (1/3:ℝ)*c82 + (1/3:ℝ)*c83 + (1/3:ℝ)*c84 + (1/3:ℝ)*c87 + (1/3:ℝ)*c207 + (1/3:ℝ)*c89 + (1/3:ℝ)*c90 + (1/6:ℝ)*c208 + (1/3:ℝ)*c92 + (1/6:ℝ)*c209 + (1/3:ℝ)*c93 + (1/3:ℝ)*c94 + (1/3:ℝ)*c95 + (1/3:ℝ)*c210 + (1/3:ℝ)*c100 + (1/3:ℝ)*c101 + (1/6:ℝ)*c103 + (1/3:ℝ)*c211 + (1/6:ℝ)*c212 + (1/3:ℝ)*c104 + (1/3:ℝ)*c106 + (1/3:ℝ)*c213 + (1/6:ℝ)*c108 + (1/3:ℝ)*c109 + (1/3:ℝ)*c110 + (1/3:ℝ)*c214 + (1/3:ℝ)*c112 + (1/3:ℝ)*c215 + (1/3:ℝ)*c114 + (1/3:ℝ)*c115 + (1/3:ℝ)*c216 + (1/3:ℝ)*c117 + (1/3:ℝ)*c217 + (1/3:ℝ)*c119 + (1/6:ℝ)*c120 + (1/6:ℝ)*c121 + (1/3:ℝ)*c218 + (1/3:ℝ)*c124 + (1/3:ℝ)*c219 + (1/3:ℝ)*c126 + (1/3:ℝ)*c220 + (1/3:ℝ)*c129 + (1/3:ℝ)*c131 + (2/3:ℝ)*c133 + (1/3:ℝ)*c135 + (1/3:ℝ)*c136 + (2/3:ℝ)*c137 + (2/3:ℝ)*c138 + (2/3:ℝ)*c139 + (2/3:ℝ)*c140 + (2/3:ℝ)*c141 + (2/3:ℝ)*c142 + (2/3:ℝ)*c143 + (1/3:ℝ)*c144 + (1/3:ℝ)*c145 + (1/3:ℝ)*c146 + (1/3:ℝ)*c147 + (1/3:ℝ)*c148 + (1/3:ℝ)*c149 + (1/3:ℝ)*c150 + (1/3:ℝ)*c151 + (1/3:ℝ)*c152 + (1/3:ℝ)*c153 + (1/3:ℝ)*c154 + (1/3:ℝ)*c155 + (1/3:ℝ)*c156 + (1/3:ℝ)*c157 + (1/3:ℝ)*c158 + (1/3:ℝ)*c159 + (1/3:ℝ)*c160 + (1/3:ℝ)*c161 + (1/3:ℝ)*c162 + (1/3:ℝ)*c163 + (1/3:ℝ)*c164 + (1/3:ℝ)*c165 + (1/3:ℝ)*c166 + (1/3:ℝ)*c167 + (1/3:ℝ)*c168 + (1/3:ℝ)*c169 + (1/3:ℝ)*c170 + (1/3:ℝ)*c171 + (1/3:ℝ)*c172 + (1/3:ℝ)*c173 + (1/3:ℝ)*c174 + (1/3:ℝ)*c175 + (1/3:ℝ)*c176 + (1/3:ℝ)*c177 + (1/3:ℝ)*c178 + (1/3:ℝ)*c179 + (1/3:ℝ)*c180 + (1/3:ℝ)*c181 + (1/3:ℝ)*c182 + (1/3:ℝ)*c183 + (1/3:ℝ)*c184 + (1/3:ℝ)*c185 + (1/3:ℝ)*c186 + (1/3:ℝ)*c187 + (1/3:ℝ)*c188 + (1/3:ℝ)*c189 + (1/3:ℝ)*c190 + (1/3:ℝ)*c191 + (1/3:ℝ)*c192 + (1/3:ℝ)*c193 + (1/3:ℝ)*c194 + (1/3:ℝ)*c195 + (1/3:ℝ)*c196 + (1/3:ℝ)*c197 + (1/3:ℝ)*c198 + (1/3:ℝ)*c199 + (1/3:ℝ)*c221 + (1/6:ℝ)*c222
 have hleft : 0 ≤ (1:ℝ)/3-p := by linarith only [hi]
 have hright : 0 ≤ p-(2/7:ℝ) := by linarith only [lo]
 have h0 := mul_le_mul_of_nonneg_left ep0 hleft
 have h1 := mul_le_mul_of_nonneg_left ep1 hright
 linear_combination (21)*h0 + (21)*h1
private def polynomial_1_hi (p : ℝ) (lo : (2:ℝ)/7 ≤ p) (hi : p ≤ (1:ℝ)/3) :
  p ≤ 1*p^2*(1-p)^7 + 84*p^3*(1-p)^6 + 126*p^4*(1-p)^5 - ((105:ℝ)/2 + (-35)*p)*p^3*(1-p)^5 + 126*p^5*(1-p)^4 + 84*p^6*(1-p)^3 + 36*p^7*(1-p)^2 + 9*p^8*(1-p) + p^9 := by
 have hl : 0 ≤ (21*p-6) := by linarith
 have hr : 0 ≤ (7-21*p) := by linarith
 have certificate : 1*p^2*(1-p)^7 + 84*p^3*(1-p)^6 + 126*p^4*(1-p)^5 - ((105:ℝ)/2 + (-35)*p)*p^3*(1-p)^5 + 126*p^5*(1-p)^4 + 84*p^6*(1-p)^3 + 36*p^7*(1-p)^2 + 9*p^8*(1-p) + p^9 - p =
  (1464630/40353607:ℝ)*(21*p-6)^0*(7-21*p)^9 +
  (6651637/17294403:ℝ)*(21*p-6)^1*(7-21*p)^8 +
  (1461006/823543:ℝ)*(21*p-6)^2*(7-21*p)^7 +
  (4262701/907578:ℝ)*(21*p-6)^3*(7-21*p)^6 +
  (3069223/388962:ℝ)*(21*p-6)^4*(7-21*p)^5 +
  (728825/83349:ℝ)*(21*p-6)^5*(7-21*p)^4 +
  (32672/5103:ℝ)*(21*p-6)^6*(7-21*p)^3 +
  (106832/35721:ℝ)*(21*p-6)^7*(7-21*p)^2 +
  (37181/45927:ℝ)*(21*p-6)^8*(7-21*p)^1 +
  (1906/19683:ℝ)*(21*p-6)^9*(7-21*p)^0 := by ring
 apply sub_nonneg.mp
 rw [certificate]
 positivity
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
private def counts_0 :
  let g : Fin 21 → Bool := ![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]
  EC g = 0 ∧ FL g = 0 ∧ TC g = 0 := by
 change (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 0 ∧
  (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 0 ∧
  (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 0
 norm_num
private def case_0 (w : Fin 9 → ℝ) (p : ℝ)
  (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
  (light : ∀ i, w i < p) (mono : Monotone w)
  (iso : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
  (e0 : w 2+w 3 ≤ p)
  (e1 : w 2+w 4 ≤ p)
  (e2 : w 2+w 5 ≤ p)
  (e3 : w 2+w 6 ≤ p)
  (e4 : w 2+w 7 ≤ p)
  (e5 : w 2+w 8 ≤ p)
  (e6 : w 3+w 4 ≤ p)
  (e7 : w 3+w 5 ≤ p)
  (e8 : w 3+w 6 ≤ p)
  (e9 : w 3+w 7 ≤ p)
  (e10 : w 3+w 8 ≤ p)
  (e11 : w 4+w 5 ≤ p)
  (e12 : w 4+w 6 ≤ p)
  (e13 : w 4+w 7 ≤ p)
  (e14 : w 4+w 8 ≤ p)
  (e15 : w 5+w 6 ≤ p)
  (e16 : w 5+w 7 ≤ p)
  (e17 : w 5+w 8 ≤ p)
  (e18 : w 6+w 7 ≤ p)
  (e19 : w 6+w 8 ≤ p)
  (e20 : w 7+w 8 ≤ p) :
  p ≤ ∑ x : Fin 9 → Bool, atom p x * (if p < sel w x then (1:ℝ) else 0) := by
 have hg : PG w p = ![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] := by
  simp [PG, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, not_lt.mpr e9, not_lt.mpr e10, not_lt.mpr e11, not_lt.mpr e12, not_lt.mpr e13, not_lt.mpr e14, not_lt.mpr e15, not_lt.mpr e16, not_lt.mpr e17, not_lt.mpr e18, not_lt.mpr e19, not_lt.mpr e20]
 by_cases hlow : p < 2/7
 ·
  have hloss := loss_bound_0_lo w p hw hs hi light mono iso hlow lo e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20
  have lower := tail_lower w p (36 + (-36)*p) hw hs (by linarith) hi light iso hloss
  apply le_trans ?_ lower
  convert polynomial_0_lo p lo hlow.le using 1 <;> norm_num [hg, counts_0.1, counts_0.2.1, counts_0.2.2] <;> rfl
 ·
  have hloss := loss_bound_0_hi w p hw hs hi light mono iso (le_of_not_gt hlow) e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20
  have lower := tail_lower w p (49 + (-28)*p) hw hs (by linarith) hi light iso hloss
  apply le_trans ?_ lower
  convert polynomial_0_hi p (le_of_not_gt hlow) hi.le using 1 <;> norm_num [hg, counts_0.1, counts_0.2.1, counts_0.2.2] <;> rfl
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
private def counts_1 :
  let g : Fin 21 → Bool := ![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true]
  EC g = 1 ∧ FL g = 0 ∧ TC g = 0 := by
 change (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1:ℝ) = 1 ∧
  (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 0 ∧
  (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 0
 norm_num
private def case_1 (w : Fin 9 → ℝ) (p : ℝ)
  (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
  (light : ∀ i, w i < p) (mono : Monotone w)
  (iso : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
  (e0 : w 2+w 3 ≤ p)
  (e1 : w 2+w 4 ≤ p)
  (e2 : w 2+w 5 ≤ p)
  (e3 : w 2+w 6 ≤ p)
  (e4 : w 2+w 7 ≤ p)
  (e5 : w 2+w 8 ≤ p)
  (e6 : w 3+w 4 ≤ p)
  (e7 : w 3+w 5 ≤ p)
  (e8 : w 3+w 6 ≤ p)
  (e9 : w 3+w 7 ≤ p)
  (e10 : w 3+w 8 ≤ p)
  (e11 : w 4+w 5 ≤ p)
  (e12 : w 4+w 6 ≤ p)
  (e13 : w 4+w 7 ≤ p)
  (e14 : w 4+w 8 ≤ p)
  (e15 : w 5+w 6 ≤ p)
  (e16 : w 5+w 7 ≤ p)
  (e17 : w 5+w 8 ≤ p)
  (e18 : w 6+w 7 ≤ p)
  (e19 : w 6+w 8 ≤ p)
  (e20 : p < w 7+w 8) :
  p ≤ ∑ x : Fin 9 → Bool, atom p x * (if p < sel w x then (1:ℝ) else 0) := by
 have hg : PG w p = ![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true] := by
  simp [PG, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, not_lt.mpr e9, not_lt.mpr e10, not_lt.mpr e11, not_lt.mpr e12, not_lt.mpr e13, not_lt.mpr e14, not_lt.mpr e15, not_lt.mpr e16, not_lt.mpr e17, not_lt.mpr e18, not_lt.mpr e19, e20]
 by_cases hlow : p < 2/7
 ·
  have hloss := loss_bound_1_lo w p hw hs hi light mono iso hlow lo e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20
  have lower := tail_lower w p (47 + (-47)*p) hw hs (by linarith) hi light iso hloss
  apply le_trans ?_ lower
  convert polynomial_1_lo p lo hlow.le using 1 <;> norm_num [hg, counts_1.1, counts_1.2.1, counts_1.2.2] <;> rfl
 ·
  have hloss := loss_bound_1_hi w p hw hs hi light mono iso (le_of_not_gt hlow) e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20
  have lower := tail_lower w p ((105:ℝ)/2 + (-35)*p) hw hs (by linarith) hi light iso hloss
  apply le_trans ?_ lower
  convert polynomial_1_hi p (le_of_not_gt hlow) hi.le using 1 <;> norm_num [hg, counts_1.1, counts_1.2.1, counts_1.2.2] <;> rfl
set_option maxHeartbeats 6000000 in
private def ordered_tail (w : Fin 9 → ℝ) (p : ℝ)
  (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
  (light : ∀ i, w i < p) (mono : Monotone w)
  (iso : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
  (region : EC (PG w p) ≤ 1) :
  p ≤ ∑ x : Fin 9 → Bool, atom p x * (if p < sel w x then (1:ℝ) else 0) := by
 by_cases win : p < w 5+w 6
 ·
  exact clique_tail w p hw lo hi mono win
 ·
  by_cases h0 : p < w 2+w 8
  ·
   have e5 : p < w 2+w 8 := by
    linarith only [h0, mono (show (2:Fin 9) ≤ 2 by decide)]
   have e10 : p < w 3+w 8 := by
    linarith only [h0, mono (show (2:Fin 9) ≤ 3 by decide)]
   have e14 : p < w 4+w 8 := by
    linarith only [h0, mono (show (2:Fin 9) ≤ 4 by decide)]
   have e17 : p < w 5+w 8 := by
    linarith only [h0, mono (show (2:Fin 9) ≤ 5 by decide)]
   have e19 : p < w 6+w 8 := by
    linarith only [h0, mono (show (2:Fin 9) ≤ 6 by decide)]
   have e20 : p < w 7+w 8 := by
    linarith only [h0, mono (show (2:Fin 9) ≤ 7 by decide)]
   by_cases h1 : p < w 2+w 7
   ·
    have e4 : p < w 2+w 7 := by
     linarith only [h1, mono (show (2:Fin 9) ≤ 2 by decide)]
    have e9 : p < w 3+w 7 := by
     linarith only [h1, mono (show (2:Fin 9) ≤ 3 by decide)]
    have e13 : p < w 4+w 7 := by
     linarith only [h1, mono (show (2:Fin 9) ≤ 4 by decide)]
    have e16 : p < w 5+w 7 := by
     linarith only [h1, mono (show (2:Fin 9) ≤ 5 by decide)]
    have e18 : p < w 6+w 7 := by
     linarith only [h1, mono (show (2:Fin 9) ≤ 6 by decide)]
    by_cases h2 : p < w 2+w 6
    ·
     have e3 : p < w 2+w 6 := by
      linarith only [h2, mono (show (2:Fin 9) ≤ 2 by decide)]
     have e8 : p < w 3+w 6 := by
      linarith only [h2, mono (show (2:Fin 9) ≤ 3 by decide)]
     have e12 : p < w 4+w 6 := by
      linarith only [h2, mono (show (2:Fin 9) ≤ 4 by decide)]
     have e15 : p < w 5+w 6 := by
      linarith only [h2, mono (show (2:Fin 9) ≤ 5 by decide)]
     by_cases h3 : p < w 2+w 5
     ·
      have e2 : p < w 2+w 5 := by
       linarith only [h3, mono (show (2:Fin 9) ≤ 2 by decide)]
      have e7 : p < w 3+w 5 := by
       linarith only [h3, mono (show (2:Fin 9) ≤ 3 by decide)]
      have e11 : p < w 4+w 5 := by
       linarith only [h3, mono (show (2:Fin 9) ≤ 4 by decide)]
      by_cases h4 : p < w 2+w 4
      ·
       have e1 : p < w 2+w 4 := by
        linarith only [h4, mono (show (2:Fin 9) ≤ 2 by decide)]
       have e6 : p < w 3+w 4 := by
        linarith only [h4, mono (show (2:Fin 9) ≤ 3 by decide)]
       by_cases h5 : p < w 2+w 3
       ·
        have e0 : p < w 2+w 3 := by
         linarith only [h5, mono (show (2:Fin 9) ≤ 2 by decide)]
        exact False.elim (win e15)
       ·
        have e0 : w 2+w 3 ≤ p := by
         linarith only [h5, mono (show (3:Fin 9) ≤ 3 by decide)]
        exact False.elim (win e15)
      ·
       have e0 : w 2+w 3 ≤ p := by
        linarith only [h4, mono (show (3:Fin 9) ≤ 4 by decide)]
       have e1 : w 2+w 4 ≤ p := by
        linarith only [h4, mono (show (4:Fin 9) ≤ 4 by decide)]
       by_cases h5 : p < w 3+w 4
       ·
        have e6 : p < w 3+w 4 := by
         linarith only [h5, mono (show (3:Fin 9) ≤ 3 by decide)]
        exact False.elim (win e15)
       ·
        have e6 : w 3+w 4 ≤ p := by
         linarith only [h5, mono (show (4:Fin 9) ≤ 4 by decide)]
        exact False.elim (win e15)
     ·
      have e0 : w 2+w 3 ≤ p := by
       linarith only [h3, mono (show (3:Fin 9) ≤ 5 by decide)]
      have e1 : w 2+w 4 ≤ p := by
       linarith only [h3, mono (show (4:Fin 9) ≤ 5 by decide)]
      have e2 : w 2+w 5 ≤ p := by
       linarith only [h3, mono (show (5:Fin 9) ≤ 5 by decide)]
      by_cases h4 : p < w 3+w 5
      ·
       have e7 : p < w 3+w 5 := by
        linarith only [h4, mono (show (3:Fin 9) ≤ 3 by decide)]
       have e11 : p < w 4+w 5 := by
        linarith only [h4, mono (show (3:Fin 9) ≤ 4 by decide)]
       by_cases h5 : p < w 3+w 4
       ·
        have e6 : p < w 3+w 4 := by
         linarith only [h5, mono (show (3:Fin 9) ≤ 3 by decide)]
        exact False.elim (win e15)
       ·
        have e6 : w 3+w 4 ≤ p := by
         linarith only [h5, mono (show (4:Fin 9) ≤ 4 by decide)]
        exact False.elim (win e15)
      ·
       have e6 : w 3+w 4 ≤ p := by
        linarith only [h4, mono (show (4:Fin 9) ≤ 5 by decide)]
       have e7 : w 3+w 5 ≤ p := by
        linarith only [h4, mono (show (5:Fin 9) ≤ 5 by decide)]
       by_cases h5 : p < w 4+w 5
       ·
        have e11 : p < w 4+w 5 := by
         linarith only [h5, mono (show (4:Fin 9) ≤ 4 by decide)]
        exact False.elim (win e15)
       ·
        have e11 : w 4+w 5 ≤ p := by
         linarith only [h5, mono (show (5:Fin 9) ≤ 5 by decide)]
        exact False.elim (win e15)
    ·
     have e0 : w 2+w 3 ≤ p := by
      linarith only [h2, mono (show (3:Fin 9) ≤ 6 by decide)]
     have e1 : w 2+w 4 ≤ p := by
      linarith only [h2, mono (show (4:Fin 9) ≤ 6 by decide)]
     have e2 : w 2+w 5 ≤ p := by
      linarith only [h2, mono (show (5:Fin 9) ≤ 6 by decide)]
     have e3 : w 2+w 6 ≤ p := by
      linarith only [h2, mono (show (6:Fin 9) ≤ 6 by decide)]
     by_cases h3 : p < w 3+w 6
     ·
      have e8 : p < w 3+w 6 := by
       linarith only [h3, mono (show (3:Fin 9) ≤ 3 by decide)]
      have e12 : p < w 4+w 6 := by
       linarith only [h3, mono (show (3:Fin 9) ≤ 4 by decide)]
      have e15 : p < w 5+w 6 := by
       linarith only [h3, mono (show (3:Fin 9) ≤ 5 by decide)]
      by_cases h4 : p < w 3+w 5
      ·
       have e7 : p < w 3+w 5 := by
        linarith only [h4, mono (show (3:Fin 9) ≤ 3 by decide)]
       have e11 : p < w 4+w 5 := by
        linarith only [h4, mono (show (3:Fin 9) ≤ 4 by decide)]
       by_cases h5 : p < w 3+w 4
       ·
        have e6 : p < w 3+w 4 := by
         linarith only [h5, mono (show (3:Fin 9) ≤ 3 by decide)]
        exact False.elim (win e15)
       ·
        have e6 : w 3+w 4 ≤ p := by
         linarith only [h5, mono (show (4:Fin 9) ≤ 4 by decide)]
        exact False.elim (win e15)
      ·
       have e6 : w 3+w 4 ≤ p := by
        linarith only [h4, mono (show (4:Fin 9) ≤ 5 by decide)]
       have e7 : w 3+w 5 ≤ p := by
        linarith only [h4, mono (show (5:Fin 9) ≤ 5 by decide)]
       by_cases h5 : p < w 4+w 5
       ·
        have e11 : p < w 4+w 5 := by
         linarith only [h5, mono (show (4:Fin 9) ≤ 4 by decide)]
        exact False.elim (win e15)
       ·
        have e11 : w 4+w 5 ≤ p := by
         linarith only [h5, mono (show (5:Fin 9) ≤ 5 by decide)]
        exact False.elim (win e15)
     ·
      have e6 : w 3+w 4 ≤ p := by
       linarith only [h3, mono (show (4:Fin 9) ≤ 6 by decide)]
      have e7 : w 3+w 5 ≤ p := by
       linarith only [h3, mono (show (5:Fin 9) ≤ 6 by decide)]
      have e8 : w 3+w 6 ≤ p := by
       linarith only [h3, mono (show (6:Fin 9) ≤ 6 by decide)]
      by_cases h4 : p < w 4+w 6
      ·
       have e12 : p < w 4+w 6 := by
        linarith only [h4, mono (show (4:Fin 9) ≤ 4 by decide)]
       have e15 : p < w 5+w 6 := by
        linarith only [h4, mono (show (4:Fin 9) ≤ 5 by decide)]
       by_cases h5 : p < w 4+w 5
       ·
        have e11 : p < w 4+w 5 := by
         linarith only [h5, mono (show (4:Fin 9) ≤ 4 by decide)]
        exact False.elim (win e15)
       ·
        have e11 : w 4+w 5 ≤ p := by
         linarith only [h5, mono (show (5:Fin 9) ≤ 5 by decide)]
        exact False.elim (win e15)
      ·
       have e11 : w 4+w 5 ≤ p := by
        linarith only [h4, mono (show (5:Fin 9) ≤ 6 by decide)]
       have e12 : w 4+w 6 ≤ p := by
        linarith only [h4, mono (show (6:Fin 9) ≤ 6 by decide)]
       by_cases h5 : p < w 5+w 6
       ·
        have e15 : p < w 5+w 6 := by
         linarith only [h5, mono (show (5:Fin 9) ≤ 5 by decide)]
        exact False.elim (win e15)
       ·
        have e15 : w 5+w 6 ≤ p := by
         linarith only [h5, mono (show (6:Fin 9) ≤ 6 by decide)]
        exfalso
        simp [EC, PG, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, e4, e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, e9, e10, not_lt.mpr e11, not_lt.mpr e12, e13, e14, not_lt.mpr e15, e16, e17, e18, e19, e20] at region <;> norm_num at region
   ·
    have e0 : w 2+w 3 ≤ p := by
     linarith only [h1, mono (show (3:Fin 9) ≤ 7 by decide)]
    have e1 : w 2+w 4 ≤ p := by
     linarith only [h1, mono (show (4:Fin 9) ≤ 7 by decide)]
    have e2 : w 2+w 5 ≤ p := by
     linarith only [h1, mono (show (5:Fin 9) ≤ 7 by decide)]
    have e3 : w 2+w 6 ≤ p := by
     linarith only [h1, mono (show (6:Fin 9) ≤ 7 by decide)]
    have e4 : w 2+w 7 ≤ p := by
     linarith only [h1, mono (show (7:Fin 9) ≤ 7 by decide)]
    by_cases h2 : p < w 3+w 7
    ·
     have e9 : p < w 3+w 7 := by
      linarith only [h2, mono (show (3:Fin 9) ≤ 3 by decide)]
     have e13 : p < w 4+w 7 := by
      linarith only [h2, mono (show (3:Fin 9) ≤ 4 by decide)]
     have e16 : p < w 5+w 7 := by
      linarith only [h2, mono (show (3:Fin 9) ≤ 5 by decide)]
     have e18 : p < w 6+w 7 := by
      linarith only [h2, mono (show (3:Fin 9) ≤ 6 by decide)]
     by_cases h3 : p < w 3+w 6
     ·
      have e8 : p < w 3+w 6 := by
       linarith only [h3, mono (show (3:Fin 9) ≤ 3 by decide)]
      have e12 : p < w 4+w 6 := by
       linarith only [h3, mono (show (3:Fin 9) ≤ 4 by decide)]
      have e15 : p < w 5+w 6 := by
       linarith only [h3, mono (show (3:Fin 9) ≤ 5 by decide)]
      by_cases h4 : p < w 3+w 5
      ·
       have e7 : p < w 3+w 5 := by
        linarith only [h4, mono (show (3:Fin 9) ≤ 3 by decide)]
       have e11 : p < w 4+w 5 := by
        linarith only [h4, mono (show (3:Fin 9) ≤ 4 by decide)]
       by_cases h5 : p < w 3+w 4
       ·
        have e6 : p < w 3+w 4 := by
         linarith only [h5, mono (show (3:Fin 9) ≤ 3 by decide)]
        exact False.elim (win e15)
       ·
        have e6 : w 3+w 4 ≤ p := by
         linarith only [h5, mono (show (4:Fin 9) ≤ 4 by decide)]
        exact False.elim (win e15)
      ·
       have e6 : w 3+w 4 ≤ p := by
        linarith only [h4, mono (show (4:Fin 9) ≤ 5 by decide)]
       have e7 : w 3+w 5 ≤ p := by
        linarith only [h4, mono (show (5:Fin 9) ≤ 5 by decide)]
       by_cases h5 : p < w 4+w 5
       ·
        have e11 : p < w 4+w 5 := by
         linarith only [h5, mono (show (4:Fin 9) ≤ 4 by decide)]
        exact False.elim (win e15)
       ·
        have e11 : w 4+w 5 ≤ p := by
         linarith only [h5, mono (show (5:Fin 9) ≤ 5 by decide)]
        exact False.elim (win e15)
     ·
      have e6 : w 3+w 4 ≤ p := by
       linarith only [h3, mono (show (4:Fin 9) ≤ 6 by decide)]
      have e7 : w 3+w 5 ≤ p := by
       linarith only [h3, mono (show (5:Fin 9) ≤ 6 by decide)]
      have e8 : w 3+w 6 ≤ p := by
       linarith only [h3, mono (show (6:Fin 9) ≤ 6 by decide)]
      by_cases h4 : p < w 4+w 6
      ·
       have e12 : p < w 4+w 6 := by
        linarith only [h4, mono (show (4:Fin 9) ≤ 4 by decide)]
       have e15 : p < w 5+w 6 := by
        linarith only [h4, mono (show (4:Fin 9) ≤ 5 by decide)]
       by_cases h5 : p < w 4+w 5
       ·
        have e11 : p < w 4+w 5 := by
         linarith only [h5, mono (show (4:Fin 9) ≤ 4 by decide)]
        exact False.elim (win e15)
       ·
        have e11 : w 4+w 5 ≤ p := by
         linarith only [h5, mono (show (5:Fin 9) ≤ 5 by decide)]
        exact False.elim (win e15)
      ·
       have e11 : w 4+w 5 ≤ p := by
        linarith only [h4, mono (show (5:Fin 9) ≤ 6 by decide)]
       have e12 : w 4+w 6 ≤ p := by
        linarith only [h4, mono (show (6:Fin 9) ≤ 6 by decide)]
       by_cases h5 : p < w 5+w 6
       ·
        have e15 : p < w 5+w 6 := by
         linarith only [h5, mono (show (5:Fin 9) ≤ 5 by decide)]
        exact False.elim (win e15)
       ·
        have e15 : w 5+w 6 ≤ p := by
         linarith only [h5, mono (show (6:Fin 9) ≤ 6 by decide)]
        exfalso
        simp [EC, PG, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, e9, e10, not_lt.mpr e11, not_lt.mpr e12, e13, e14, not_lt.mpr e15, e16, e17, e18, e19, e20] at region <;> norm_num at region
    ·
     have e6 : w 3+w 4 ≤ p := by
      linarith only [h2, mono (show (4:Fin 9) ≤ 7 by decide)]
     have e7 : w 3+w 5 ≤ p := by
      linarith only [h2, mono (show (5:Fin 9) ≤ 7 by decide)]
     have e8 : w 3+w 6 ≤ p := by
      linarith only [h2, mono (show (6:Fin 9) ≤ 7 by decide)]
     have e9 : w 3+w 7 ≤ p := by
      linarith only [h2, mono (show (7:Fin 9) ≤ 7 by decide)]
     by_cases h3 : p < w 4+w 7
     ·
      have e13 : p < w 4+w 7 := by
       linarith only [h3, mono (show (4:Fin 9) ≤ 4 by decide)]
      have e16 : p < w 5+w 7 := by
       linarith only [h3, mono (show (4:Fin 9) ≤ 5 by decide)]
      have e18 : p < w 6+w 7 := by
       linarith only [h3, mono (show (4:Fin 9) ≤ 6 by decide)]
      by_cases h4 : p < w 4+w 6
      ·
       have e12 : p < w 4+w 6 := by
        linarith only [h4, mono (show (4:Fin 9) ≤ 4 by decide)]
       have e15 : p < w 5+w 6 := by
        linarith only [h4, mono (show (4:Fin 9) ≤ 5 by decide)]
       by_cases h5 : p < w 4+w 5
       ·
        have e11 : p < w 4+w 5 := by
         linarith only [h5, mono (show (4:Fin 9) ≤ 4 by decide)]
        exact False.elim (win e15)
       ·
        have e11 : w 4+w 5 ≤ p := by
         linarith only [h5, mono (show (5:Fin 9) ≤ 5 by decide)]
        exact False.elim (win e15)
      ·
       have e11 : w 4+w 5 ≤ p := by
        linarith only [h4, mono (show (5:Fin 9) ≤ 6 by decide)]
       have e12 : w 4+w 6 ≤ p := by
        linarith only [h4, mono (show (6:Fin 9) ≤ 6 by decide)]
       by_cases h5 : p < w 5+w 6
       ·
        have e15 : p < w 5+w 6 := by
         linarith only [h5, mono (show (5:Fin 9) ≤ 5 by decide)]
        exact False.elim (win e15)
       ·
        have e15 : w 5+w 6 ≤ p := by
         linarith only [h5, mono (show (6:Fin 9) ≤ 6 by decide)]
        exfalso
        simp [EC, PG, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, not_lt.mpr e9, e10, not_lt.mpr e11, not_lt.mpr e12, e13, e14, not_lt.mpr e15, e16, e17, e18, e19, e20] at region <;> norm_num at region
     ·
      have e11 : w 4+w 5 ≤ p := by
       linarith only [h3, mono (show (5:Fin 9) ≤ 7 by decide)]
      have e12 : w 4+w 6 ≤ p := by
       linarith only [h3, mono (show (6:Fin 9) ≤ 7 by decide)]
      have e13 : w 4+w 7 ≤ p := by
       linarith only [h3, mono (show (7:Fin 9) ≤ 7 by decide)]
      by_cases h4 : p < w 5+w 7
      ·
       have e16 : p < w 5+w 7 := by
        linarith only [h4, mono (show (5:Fin 9) ≤ 5 by decide)]
       have e18 : p < w 6+w 7 := by
        linarith only [h4, mono (show (5:Fin 9) ≤ 6 by decide)]
       by_cases h5 : p < w 5+w 6
       ·
        have e15 : p < w 5+w 6 := by
         linarith only [h5, mono (show (5:Fin 9) ≤ 5 by decide)]
        exact False.elim (win e15)
       ·
        have e15 : w 5+w 6 ≤ p := by
         linarith only [h5, mono (show (6:Fin 9) ≤ 6 by decide)]
        exfalso
        simp [EC, PG, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, not_lt.mpr e9, e10, not_lt.mpr e11, not_lt.mpr e12, not_lt.mpr e13, e14, not_lt.mpr e15, e16, e17, e18, e19, e20] at region <;> norm_num at region
      ·
       have e15 : w 5+w 6 ≤ p := by
        linarith only [h4, mono (show (6:Fin 9) ≤ 7 by decide)]
       have e16 : w 5+w 7 ≤ p := by
        linarith only [h4, mono (show (7:Fin 9) ≤ 7 by decide)]
       by_cases h5 : p < w 6+w 7
       ·
        have e18 : p < w 6+w 7 := by
         linarith only [h5, mono (show (6:Fin 9) ≤ 6 by decide)]
        exfalso
        simp [EC, PG, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, not_lt.mpr e9, e10, not_lt.mpr e11, not_lt.mpr e12, not_lt.mpr e13, e14, not_lt.mpr e15, not_lt.mpr e16, e17, e18, e19, e20] at region <;> norm_num at region
       ·
        have e18 : w 6+w 7 ≤ p := by
         linarith only [h5, mono (show (7:Fin 9) ≤ 7 by decide)]
        exfalso
        simp [EC, PG, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, not_lt.mpr e9, e10, not_lt.mpr e11, not_lt.mpr e12, not_lt.mpr e13, e14, not_lt.mpr e15, not_lt.mpr e16, e17, not_lt.mpr e18, e19, e20] at region <;> norm_num at region
  ·
   have e0 : w 2+w 3 ≤ p := by
    linarith only [h0, mono (show (3:Fin 9) ≤ 8 by decide)]
   have e1 : w 2+w 4 ≤ p := by
    linarith only [h0, mono (show (4:Fin 9) ≤ 8 by decide)]
   have e2 : w 2+w 5 ≤ p := by
    linarith only [h0, mono (show (5:Fin 9) ≤ 8 by decide)]
   have e3 : w 2+w 6 ≤ p := by
    linarith only [h0, mono (show (6:Fin 9) ≤ 8 by decide)]
   have e4 : w 2+w 7 ≤ p := by
    linarith only [h0, mono (show (7:Fin 9) ≤ 8 by decide)]
   have e5 : w 2+w 8 ≤ p := by
    linarith only [h0, mono (show (8:Fin 9) ≤ 8 by decide)]
   by_cases h1 : p < w 3+w 8
   ·
    have e10 : p < w 3+w 8 := by
     linarith only [h1, mono (show (3:Fin 9) ≤ 3 by decide)]
    have e14 : p < w 4+w 8 := by
     linarith only [h1, mono (show (3:Fin 9) ≤ 4 by decide)]
    have e17 : p < w 5+w 8 := by
     linarith only [h1, mono (show (3:Fin 9) ≤ 5 by decide)]
    have e19 : p < w 6+w 8 := by
     linarith only [h1, mono (show (3:Fin 9) ≤ 6 by decide)]
    have e20 : p < w 7+w 8 := by
     linarith only [h1, mono (show (3:Fin 9) ≤ 7 by decide)]
    by_cases h2 : p < w 3+w 7
    ·
     have e9 : p < w 3+w 7 := by
      linarith only [h2, mono (show (3:Fin 9) ≤ 3 by decide)]
     have e13 : p < w 4+w 7 := by
      linarith only [h2, mono (show (3:Fin 9) ≤ 4 by decide)]
     have e16 : p < w 5+w 7 := by
      linarith only [h2, mono (show (3:Fin 9) ≤ 5 by decide)]
     have e18 : p < w 6+w 7 := by
      linarith only [h2, mono (show (3:Fin 9) ≤ 6 by decide)]
     by_cases h3 : p < w 3+w 6
     ·
      have e8 : p < w 3+w 6 := by
       linarith only [h3, mono (show (3:Fin 9) ≤ 3 by decide)]
      have e12 : p < w 4+w 6 := by
       linarith only [h3, mono (show (3:Fin 9) ≤ 4 by decide)]
      have e15 : p < w 5+w 6 := by
       linarith only [h3, mono (show (3:Fin 9) ≤ 5 by decide)]
      by_cases h4 : p < w 3+w 5
      ·
       have e7 : p < w 3+w 5 := by
        linarith only [h4, mono (show (3:Fin 9) ≤ 3 by decide)]
       have e11 : p < w 4+w 5 := by
        linarith only [h4, mono (show (3:Fin 9) ≤ 4 by decide)]
       by_cases h5 : p < w 3+w 4
       ·
        have e6 : p < w 3+w 4 := by
         linarith only [h5, mono (show (3:Fin 9) ≤ 3 by decide)]
        exact False.elim (win e15)
       ·
        have e6 : w 3+w 4 ≤ p := by
         linarith only [h5, mono (show (4:Fin 9) ≤ 4 by decide)]
        exact False.elim (win e15)
      ·
       have e6 : w 3+w 4 ≤ p := by
        linarith only [h4, mono (show (4:Fin 9) ≤ 5 by decide)]
       have e7 : w 3+w 5 ≤ p := by
        linarith only [h4, mono (show (5:Fin 9) ≤ 5 by decide)]
       by_cases h5 : p < w 4+w 5
       ·
        have e11 : p < w 4+w 5 := by
         linarith only [h5, mono (show (4:Fin 9) ≤ 4 by decide)]
        exact False.elim (win e15)
       ·
        have e11 : w 4+w 5 ≤ p := by
         linarith only [h5, mono (show (5:Fin 9) ≤ 5 by decide)]
        exact False.elim (win e15)
     ·
      have e6 : w 3+w 4 ≤ p := by
       linarith only [h3, mono (show (4:Fin 9) ≤ 6 by decide)]
      have e7 : w 3+w 5 ≤ p := by
       linarith only [h3, mono (show (5:Fin 9) ≤ 6 by decide)]
      have e8 : w 3+w 6 ≤ p := by
       linarith only [h3, mono (show (6:Fin 9) ≤ 6 by decide)]
      by_cases h4 : p < w 4+w 6
      ·
       have e12 : p < w 4+w 6 := by
        linarith only [h4, mono (show (4:Fin 9) ≤ 4 by decide)]
       have e15 : p < w 5+w 6 := by
        linarith only [h4, mono (show (4:Fin 9) ≤ 5 by decide)]
       by_cases h5 : p < w 4+w 5
       ·
        have e11 : p < w 4+w 5 := by
         linarith only [h5, mono (show (4:Fin 9) ≤ 4 by decide)]
        exact False.elim (win e15)
       ·
        have e11 : w 4+w 5 ≤ p := by
         linarith only [h5, mono (show (5:Fin 9) ≤ 5 by decide)]
        exact False.elim (win e15)
      ·
       have e11 : w 4+w 5 ≤ p := by
        linarith only [h4, mono (show (5:Fin 9) ≤ 6 by decide)]
       have e12 : w 4+w 6 ≤ p := by
        linarith only [h4, mono (show (6:Fin 9) ≤ 6 by decide)]
       by_cases h5 : p < w 5+w 6
       ·
        have e15 : p < w 5+w 6 := by
         linarith only [h5, mono (show (5:Fin 9) ≤ 5 by decide)]
        exact False.elim (win e15)
       ·
        have e15 : w 5+w 6 ≤ p := by
         linarith only [h5, mono (show (6:Fin 9) ≤ 6 by decide)]
        exfalso
        simp [EC, PG, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, e9, e10, not_lt.mpr e11, not_lt.mpr e12, e13, e14, not_lt.mpr e15, e16, e17, e18, e19, e20] at region <;> norm_num at region
    ·
     have e6 : w 3+w 4 ≤ p := by
      linarith only [h2, mono (show (4:Fin 9) ≤ 7 by decide)]
     have e7 : w 3+w 5 ≤ p := by
      linarith only [h2, mono (show (5:Fin 9) ≤ 7 by decide)]
     have e8 : w 3+w 6 ≤ p := by
      linarith only [h2, mono (show (6:Fin 9) ≤ 7 by decide)]
     have e9 : w 3+w 7 ≤ p := by
      linarith only [h2, mono (show (7:Fin 9) ≤ 7 by decide)]
     by_cases h3 : p < w 4+w 7
     ·
      have e13 : p < w 4+w 7 := by
       linarith only [h3, mono (show (4:Fin 9) ≤ 4 by decide)]
      have e16 : p < w 5+w 7 := by
       linarith only [h3, mono (show (4:Fin 9) ≤ 5 by decide)]
      have e18 : p < w 6+w 7 := by
       linarith only [h3, mono (show (4:Fin 9) ≤ 6 by decide)]
      by_cases h4 : p < w 4+w 6
      ·
       have e12 : p < w 4+w 6 := by
        linarith only [h4, mono (show (4:Fin 9) ≤ 4 by decide)]
       have e15 : p < w 5+w 6 := by
        linarith only [h4, mono (show (4:Fin 9) ≤ 5 by decide)]
       by_cases h5 : p < w 4+w 5
       ·
        have e11 : p < w 4+w 5 := by
         linarith only [h5, mono (show (4:Fin 9) ≤ 4 by decide)]
        exact False.elim (win e15)
       ·
        have e11 : w 4+w 5 ≤ p := by
         linarith only [h5, mono (show (5:Fin 9) ≤ 5 by decide)]
        exact False.elim (win e15)
      ·
       have e11 : w 4+w 5 ≤ p := by
        linarith only [h4, mono (show (5:Fin 9) ≤ 6 by decide)]
       have e12 : w 4+w 6 ≤ p := by
        linarith only [h4, mono (show (6:Fin 9) ≤ 6 by decide)]
       by_cases h5 : p < w 5+w 6
       ·
        have e15 : p < w 5+w 6 := by
         linarith only [h5, mono (show (5:Fin 9) ≤ 5 by decide)]
        exact False.elim (win e15)
       ·
        have e15 : w 5+w 6 ≤ p := by
         linarith only [h5, mono (show (6:Fin 9) ≤ 6 by decide)]
        exfalso
        simp [EC, PG, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, not_lt.mpr e9, e10, not_lt.mpr e11, not_lt.mpr e12, e13, e14, not_lt.mpr e15, e16, e17, e18, e19, e20] at region <;> norm_num at region
     ·
      have e11 : w 4+w 5 ≤ p := by
       linarith only [h3, mono (show (5:Fin 9) ≤ 7 by decide)]
      have e12 : w 4+w 6 ≤ p := by
       linarith only [h3, mono (show (6:Fin 9) ≤ 7 by decide)]
      have e13 : w 4+w 7 ≤ p := by
       linarith only [h3, mono (show (7:Fin 9) ≤ 7 by decide)]
      by_cases h4 : p < w 5+w 7
      ·
       have e16 : p < w 5+w 7 := by
        linarith only [h4, mono (show (5:Fin 9) ≤ 5 by decide)]
       have e18 : p < w 6+w 7 := by
        linarith only [h4, mono (show (5:Fin 9) ≤ 6 by decide)]
       by_cases h5 : p < w 5+w 6
       ·
        have e15 : p < w 5+w 6 := by
         linarith only [h5, mono (show (5:Fin 9) ≤ 5 by decide)]
        exact False.elim (win e15)
       ·
        have e15 : w 5+w 6 ≤ p := by
         linarith only [h5, mono (show (6:Fin 9) ≤ 6 by decide)]
        exfalso
        simp [EC, PG, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, not_lt.mpr e9, e10, not_lt.mpr e11, not_lt.mpr e12, not_lt.mpr e13, e14, not_lt.mpr e15, e16, e17, e18, e19, e20] at region <;> norm_num at region
      ·
       have e15 : w 5+w 6 ≤ p := by
        linarith only [h4, mono (show (6:Fin 9) ≤ 7 by decide)]
       have e16 : w 5+w 7 ≤ p := by
        linarith only [h4, mono (show (7:Fin 9) ≤ 7 by decide)]
       by_cases h5 : p < w 6+w 7
       ·
        have e18 : p < w 6+w 7 := by
         linarith only [h5, mono (show (6:Fin 9) ≤ 6 by decide)]
        exfalso
        simp [EC, PG, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, not_lt.mpr e9, e10, not_lt.mpr e11, not_lt.mpr e12, not_lt.mpr e13, e14, not_lt.mpr e15, not_lt.mpr e16, e17, e18, e19, e20] at region <;> norm_num at region
       ·
        have e18 : w 6+w 7 ≤ p := by
         linarith only [h5, mono (show (7:Fin 9) ≤ 7 by decide)]
        exfalso
        simp [EC, PG, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, not_lt.mpr e9, e10, not_lt.mpr e11, not_lt.mpr e12, not_lt.mpr e13, e14, not_lt.mpr e15, not_lt.mpr e16, e17, not_lt.mpr e18, e19, e20] at region <;> norm_num at region
   ·
    have e6 : w 3+w 4 ≤ p := by
     linarith only [h1, mono (show (4:Fin 9) ≤ 8 by decide)]
    have e7 : w 3+w 5 ≤ p := by
     linarith only [h1, mono (show (5:Fin 9) ≤ 8 by decide)]
    have e8 : w 3+w 6 ≤ p := by
     linarith only [h1, mono (show (6:Fin 9) ≤ 8 by decide)]
    have e9 : w 3+w 7 ≤ p := by
     linarith only [h1, mono (show (7:Fin 9) ≤ 8 by decide)]
    have e10 : w 3+w 8 ≤ p := by
     linarith only [h1, mono (show (8:Fin 9) ≤ 8 by decide)]
    by_cases h2 : p < w 4+w 8
    ·
     have e14 : p < w 4+w 8 := by
      linarith only [h2, mono (show (4:Fin 9) ≤ 4 by decide)]
     have e17 : p < w 5+w 8 := by
      linarith only [h2, mono (show (4:Fin 9) ≤ 5 by decide)]
     have e19 : p < w 6+w 8 := by
      linarith only [h2, mono (show (4:Fin 9) ≤ 6 by decide)]
     have e20 : p < w 7+w 8 := by
      linarith only [h2, mono (show (4:Fin 9) ≤ 7 by decide)]
     by_cases h3 : p < w 4+w 7
     ·
      have e13 : p < w 4+w 7 := by
       linarith only [h3, mono (show (4:Fin 9) ≤ 4 by decide)]
      have e16 : p < w 5+w 7 := by
       linarith only [h3, mono (show (4:Fin 9) ≤ 5 by decide)]
      have e18 : p < w 6+w 7 := by
       linarith only [h3, mono (show (4:Fin 9) ≤ 6 by decide)]
      by_cases h4 : p < w 4+w 6
      ·
       have e12 : p < w 4+w 6 := by
        linarith only [h4, mono (show (4:Fin 9) ≤ 4 by decide)]
       have e15 : p < w 5+w 6 := by
        linarith only [h4, mono (show (4:Fin 9) ≤ 5 by decide)]
       by_cases h5 : p < w 4+w 5
       ·
        have e11 : p < w 4+w 5 := by
         linarith only [h5, mono (show (4:Fin 9) ≤ 4 by decide)]
        exact False.elim (win e15)
       ·
        have e11 : w 4+w 5 ≤ p := by
         linarith only [h5, mono (show (5:Fin 9) ≤ 5 by decide)]
        exact False.elim (win e15)
      ·
       have e11 : w 4+w 5 ≤ p := by
        linarith only [h4, mono (show (5:Fin 9) ≤ 6 by decide)]
       have e12 : w 4+w 6 ≤ p := by
        linarith only [h4, mono (show (6:Fin 9) ≤ 6 by decide)]
       by_cases h5 : p < w 5+w 6
       ·
        have e15 : p < w 5+w 6 := by
         linarith only [h5, mono (show (5:Fin 9) ≤ 5 by decide)]
        exact False.elim (win e15)
       ·
        have e15 : w 5+w 6 ≤ p := by
         linarith only [h5, mono (show (6:Fin 9) ≤ 6 by decide)]
        exfalso
        simp [EC, PG, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, not_lt.mpr e9, not_lt.mpr e10, not_lt.mpr e11, not_lt.mpr e12, e13, e14, not_lt.mpr e15, e16, e17, e18, e19, e20] at region <;> norm_num at region
     ·
      have e11 : w 4+w 5 ≤ p := by
       linarith only [h3, mono (show (5:Fin 9) ≤ 7 by decide)]
      have e12 : w 4+w 6 ≤ p := by
       linarith only [h3, mono (show (6:Fin 9) ≤ 7 by decide)]
      have e13 : w 4+w 7 ≤ p := by
       linarith only [h3, mono (show (7:Fin 9) ≤ 7 by decide)]
      by_cases h4 : p < w 5+w 7
      ·
       have e16 : p < w 5+w 7 := by
        linarith only [h4, mono (show (5:Fin 9) ≤ 5 by decide)]
       have e18 : p < w 6+w 7 := by
        linarith only [h4, mono (show (5:Fin 9) ≤ 6 by decide)]
       by_cases h5 : p < w 5+w 6
       ·
        have e15 : p < w 5+w 6 := by
         linarith only [h5, mono (show (5:Fin 9) ≤ 5 by decide)]
        exact False.elim (win e15)
       ·
        have e15 : w 5+w 6 ≤ p := by
         linarith only [h5, mono (show (6:Fin 9) ≤ 6 by decide)]
        exfalso
        simp [EC, PG, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, not_lt.mpr e9, not_lt.mpr e10, not_lt.mpr e11, not_lt.mpr e12, not_lt.mpr e13, e14, not_lt.mpr e15, e16, e17, e18, e19, e20] at region <;> norm_num at region
      ·
       have e15 : w 5+w 6 ≤ p := by
        linarith only [h4, mono (show (6:Fin 9) ≤ 7 by decide)]
       have e16 : w 5+w 7 ≤ p := by
        linarith only [h4, mono (show (7:Fin 9) ≤ 7 by decide)]
       by_cases h5 : p < w 6+w 7
       ·
        have e18 : p < w 6+w 7 := by
         linarith only [h5, mono (show (6:Fin 9) ≤ 6 by decide)]
        exfalso
        simp [EC, PG, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, not_lt.mpr e9, not_lt.mpr e10, not_lt.mpr e11, not_lt.mpr e12, not_lt.mpr e13, e14, not_lt.mpr e15, not_lt.mpr e16, e17, e18, e19, e20] at region <;> norm_num at region
       ·
        have e18 : w 6+w 7 ≤ p := by
         linarith only [h5, mono (show (7:Fin 9) ≤ 7 by decide)]
        exfalso
        simp [EC, PG, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, not_lt.mpr e9, not_lt.mpr e10, not_lt.mpr e11, not_lt.mpr e12, not_lt.mpr e13, e14, not_lt.mpr e15, not_lt.mpr e16, e17, not_lt.mpr e18, e19, e20] at region <;> norm_num at region
    ·
     have e11 : w 4+w 5 ≤ p := by
      linarith only [h2, mono (show (5:Fin 9) ≤ 8 by decide)]
     have e12 : w 4+w 6 ≤ p := by
      linarith only [h2, mono (show (6:Fin 9) ≤ 8 by decide)]
     have e13 : w 4+w 7 ≤ p := by
      linarith only [h2, mono (show (7:Fin 9) ≤ 8 by decide)]
     have e14 : w 4+w 8 ≤ p := by
      linarith only [h2, mono (show (8:Fin 9) ≤ 8 by decide)]
     by_cases h3 : p < w 5+w 8
     ·
      have e17 : p < w 5+w 8 := by
       linarith only [h3, mono (show (5:Fin 9) ≤ 5 by decide)]
      have e19 : p < w 6+w 8 := by
       linarith only [h3, mono (show (5:Fin 9) ≤ 6 by decide)]
      have e20 : p < w 7+w 8 := by
       linarith only [h3, mono (show (5:Fin 9) ≤ 7 by decide)]
      by_cases h4 : p < w 5+w 7
      ·
       have e16 : p < w 5+w 7 := by
        linarith only [h4, mono (show (5:Fin 9) ≤ 5 by decide)]
       have e18 : p < w 6+w 7 := by
        linarith only [h4, mono (show (5:Fin 9) ≤ 6 by decide)]
       by_cases h5 : p < w 5+w 6
       ·
        have e15 : p < w 5+w 6 := by
         linarith only [h5, mono (show (5:Fin 9) ≤ 5 by decide)]
        exact False.elim (win e15)
       ·
        have e15 : w 5+w 6 ≤ p := by
         linarith only [h5, mono (show (6:Fin 9) ≤ 6 by decide)]
        exfalso
        simp [EC, PG, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, not_lt.mpr e9, not_lt.mpr e10, not_lt.mpr e11, not_lt.mpr e12, not_lt.mpr e13, not_lt.mpr e14, not_lt.mpr e15, e16, e17, e18, e19, e20] at region <;> norm_num at region
      ·
       have e15 : w 5+w 6 ≤ p := by
        linarith only [h4, mono (show (6:Fin 9) ≤ 7 by decide)]
       have e16 : w 5+w 7 ≤ p := by
        linarith only [h4, mono (show (7:Fin 9) ≤ 7 by decide)]
       by_cases h5 : p < w 6+w 7
       ·
        have e18 : p < w 6+w 7 := by
         linarith only [h5, mono (show (6:Fin 9) ≤ 6 by decide)]
        exfalso
        simp [EC, PG, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, not_lt.mpr e9, not_lt.mpr e10, not_lt.mpr e11, not_lt.mpr e12, not_lt.mpr e13, not_lt.mpr e14, not_lt.mpr e15, not_lt.mpr e16, e17, e18, e19, e20] at region <;> norm_num at region
       ·
        have e18 : w 6+w 7 ≤ p := by
         linarith only [h5, mono (show (7:Fin 9) ≤ 7 by decide)]
        exfalso
        simp [EC, PG, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, not_lt.mpr e9, not_lt.mpr e10, not_lt.mpr e11, not_lt.mpr e12, not_lt.mpr e13, not_lt.mpr e14, not_lt.mpr e15, not_lt.mpr e16, e17, not_lt.mpr e18, e19, e20] at region <;> norm_num at region
     ·
      have e15 : w 5+w 6 ≤ p := by
       linarith only [h3, mono (show (6:Fin 9) ≤ 8 by decide)]
      have e16 : w 5+w 7 ≤ p := by
       linarith only [h3, mono (show (7:Fin 9) ≤ 8 by decide)]
      have e17 : w 5+w 8 ≤ p := by
       linarith only [h3, mono (show (8:Fin 9) ≤ 8 by decide)]
      by_cases h4 : p < w 6+w 8
      ·
       have e19 : p < w 6+w 8 := by
        linarith only [h4, mono (show (6:Fin 9) ≤ 6 by decide)]
       have e20 : p < w 7+w 8 := by
        linarith only [h4, mono (show (6:Fin 9) ≤ 7 by decide)]
       by_cases h5 : p < w 6+w 7
       ·
        have e18 : p < w 6+w 7 := by
         linarith only [h5, mono (show (6:Fin 9) ≤ 6 by decide)]
        exfalso
        simp [EC, PG, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, not_lt.mpr e9, not_lt.mpr e10, not_lt.mpr e11, not_lt.mpr e12, not_lt.mpr e13, not_lt.mpr e14, not_lt.mpr e15, not_lt.mpr e16, not_lt.mpr e17, e18, e19, e20] at region <;> norm_num at region
       ·
        have e18 : w 6+w 7 ≤ p := by
         linarith only [h5, mono (show (7:Fin 9) ≤ 7 by decide)]
        exfalso
        simp [EC, PG, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, not_lt.mpr e9, not_lt.mpr e10, not_lt.mpr e11, not_lt.mpr e12, not_lt.mpr e13, not_lt.mpr e14, not_lt.mpr e15, not_lt.mpr e16, not_lt.mpr e17, not_lt.mpr e18, e19, e20] at region <;> norm_num at region
      ·
       have e18 : w 6+w 7 ≤ p := by
        linarith only [h4, mono (show (7:Fin 9) ≤ 8 by decide)]
       have e19 : w 6+w 8 ≤ p := by
        linarith only [h4, mono (show (8:Fin 9) ≤ 8 by decide)]
       by_cases h5 : p < w 7+w 8
       ·
        have e20 : p < w 7+w 8 := by
         linarith only [h5, mono (show (7:Fin 9) ≤ 7 by decide)]
        exact case_1 w p hw hs lo hi light mono iso e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20
       ·
        have e20 : w 7+w 8 ≤ p := by
         linarith only [h5, mono (show (8:Fin 9) ≤ 8 by decide)]
        exact case_0 w p hw hs lo hi light mono iso e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20
private def nonpartner_mass {m : ℕ} (w : Fin m → ℝ) (p : ℝ)
  (hs : ∑ i, w i = 1) (hp : p < 1/3)
  (hpartners : ∀ i, (∑ j, if j ≠ i ∧ p < w i + w j then w j else 0) ≤ 2*p)
  (i : Fin m) :
  p - w i < ∑ j ∈ univ.filter (fun j => j ≠ i ∧ w i + w j ≤ p), w j := by
 classical
 have heq : w i + (∑ j ∈ univ.filter (fun j => j ≠ i ∧ w i + w j ≤ p), w j) +
   (∑ j, if j ≠ i ∧ p < w i + w j then w j else 0) = 1 := by
  rw [sum_filter]
  have hone : w i = ∑ j : Fin m, if j = i then w j else 0 := by simp
  rw [hone, ← sum_add_distrib, ← sum_add_distrib, ← hs]
  apply sum_congr rfl
  intro j _
  by_cases hji : j = i
  ·
   simp [hji]
  ·
   by_cases hwin : p < w i + w j
   ·
    simp [hji, hwin, not_le.mpr hwin]
   ·
    simp [hji, hwin, le_of_not_gt hwin]
 have h := hpartners i
 linarith
private def two_isolated (w : Fin 9 → ℝ) (p : ℝ)
  (hs : ∑ i, w i = 1) (hi : p < 1/3) (light : ∀ i, w i < p)
  (partners : ∀ i, (∑ j, if j ≠ i ∧ p < w i+w j then w j else 0) ≤ 2*p) :
  ∃ a b : Fin 9, a ≠ b ∧ ∀ j, w a+w j ≤ p ∧ w b+w j ≤ p := by
 classical
 obtain ⟨i,_,hmax⟩ := univ.exists_max_image w (by simp : (univ : Finset (Fin 9)).Nonempty)
 let N := univ.filter (fun j => j ≠ i ∧ w i+w j ≤ p)
 have mass : p-w i < ∑ j ∈ N, w j := nonpartner_mass w p hs hi partners i
 have upper : (∑ j ∈ N, w j) ≤ (N.card:ℝ)*(p-w i) := by
  calc
   _ ≤ ∑ _j ∈ N, (p-w i) := by
    apply sum_le_sum
    intro j hj
    have h := (mem_filter.mp hj).2.2
    linarith
   _ = _ := by simp; ring
 have hcard : 1 < N.card := by
  by_contra hn
  have hc : (N.card:ℝ) ≤ 1 := by exact_mod_cast (show N.card ≤ 1 by omega)
  have hp : 0 ≤ p-w i := by linarith [light i]
  have hh := mul_le_mul_of_nonneg_right hc hp
  linarith
 obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hcard
 refine ⟨a,b,hab,fun j => ?_⟩
 have hA := (mem_filter.mp ha).2.2
 have hB := (mem_filter.mp hb).2.2
 have hj := hmax j (mem_univ j)
 constructor <;> linarith
private def sorted_isolates (w : Fin 9 → ℝ) (p : ℝ)
  (hs : ∑ i, w i = 1) (hi : p < 1/3) (light : ∀ i, w i < p)
  (partners : ∀ i, (∑ j, if j ≠ i ∧ p < w i+w j then w j else 0) ≤ 2*p)
  (mono : Monotone w) : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p := by
 obtain ⟨a,b,hab,his⟩ := two_isolated w p hs hi light partners
 have h1 : w 1+w 8 ≤ p := by
  by_cases ha : (1:Fin 9) ≤ a
  ·
   linarith [(his 8).1, mono ha]
  ·
   have hb : (1:Fin 9) ≤ b := by
    have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
    simp only [Fin.le_iff_val_le_val, Fin.val_one] at ha ⊢
    omega
   linarith [(his 8).2, mono hb]
 intro j
 have hj : j ≤ (8:Fin 9) := by omega
 constructor
 ·
  linarith [mono hj, mono (show (0:Fin 9) ≤ 1 by decide)]
 ·
  linarith [mono hj]
private def edge_count (w : Fin 9 → ℝ) (p : ℝ)
  (iso : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p) :
  EC (PG w p) =
   ((∑ i : Fin 9, ∑ j : Fin 9, if i < j ∧ p < w i+w j then (1:ℕ) else 0):ℝ) := by
 simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
 simp [EC, PG, Fin.sum_univ_succ, add_assoc,
  not_lt.mpr (iso 1).1, not_lt.mpr (iso 2).1, not_lt.mpr (iso 3).1, not_lt.mpr (iso 4).1, not_lt.mpr (iso 5).1, not_lt.mpr (iso 6).1, not_lt.mpr (iso 7).1, not_lt.mpr (iso 8).1, not_lt.mpr (iso 2).2, not_lt.mpr (iso 3).2, not_lt.mpr (iso 4).2, not_lt.mpr (iso 5).2, not_lt.mpr (iso 6).2, not_lt.mpr (iso 7).2, not_lt.mpr (iso 8).2]
end BernoulliNine
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_arxiv_2606_30287_R2_H2_R8.H1 := by
 intro w p hw hs lo hi light partners mono
 dsimp only
 intro region
 have iso := BernoulliNine.sorted_isolates w p hs hi light partners mono
 apply BernoulliNine.ordered_tail w p hw hs lo hi light mono iso
 rw [BernoulliNine.edge_count w p iso]
 exact_mod_cast region
