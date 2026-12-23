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
private def selected_pair (w : Fin 9 → ℝ) (p : ℝ) (hw : ∀ i, 0 ≤ w i)
 (i j : Fin 9) (ne : i ≠ j) (win : p < w i+w j) (x : Fin 9 → Bool)
 (hi : x i = true) (hj : x j = true) : p < sel w x := by
 have hsum := Finset.sum_le_sum_of_subset_of_nonneg
  (f := fun k : Fin 9 => if x k then w k else (0:ℝ))
  (s := {i,j}) (t := Finset.univ) (Finset.subset_univ _) (by
   intro k _ _
   split_ifs
   · exact hw k
   · exact le_rfl)
 have hsub : w i+w j ≤ sel w x := by simpa [sel, ne, hi, hj] using hsum
 exact win.trans_le hsub
private def pairEvent10 (x : Fin 9 → Bool) : Bool :=
 (x 4 && x 8) || (x 5 && x 7) || (x 5 && x 8) || (x 6 && x 7) || (x 6 && x 8) || (x 7 && x 8)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private def pair_mass10 (p : ℝ) :
 (∑ x : Fin 9 → Bool, atom p x * (if pairEvent10 x then (1:ℝ) else 0)) =
 6*p^2*(1-p)^5 + 21*p^3*(1-p)^4 + 29*p^4*(1-p)^3 + 20*p^5*(1-p)^2 + 7*p^6*(1-p)^1 + 1*p^7*(1-p)^0 := by
 simp only [sum_fun_succ, Fintype.sum_bool, Fintype.sum_unique]
 simp only [atom, Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.cons_zero, Fin.cons_one,
  cons_2, cons_3, cons_4, cons_5, cons_6, cons_7, cons_8, pairEvent10,
  Bool.false_eq_true, if_false, if_true, mul_one, mul_zero,
  Bool.false_or, Bool.or_false, Bool.false_and, Bool.and_false,
  Bool.true_and, Bool.and_true, Bool.true_or, Bool.or_true,
  Fin.reduceFinMk, Fin.cons_succ]
 ring
private def pair_wins10 (w : Fin 9 → ℝ) (p : ℝ) (hw : ∀ i, 0 ≤ w i)
 (e0 : p < w 4+w 8)
 (e1 : p < w 5+w 7)
 (e2 : p < w 5+w 8)
 (e3 : p < w 6+w 7)
 (e4 : p < w 6+w 8)
 (e5 : p < w 7+w 8)
 (x : Fin 9 → Bool) (hx : pairEvent10 x = true) : p < sel w x := by
 simp only [pairEvent10, Bool.or_eq_true, Bool.and_eq_true, or_assoc] at hx
 rcases hx with h | h | h | h | h | h
 · exact selected_pair w p hw 4 8 (by decide) e0 x h.1 h.2
 · exact selected_pair w p hw 5 7 (by decide) e1 x h.1 h.2
 · exact selected_pair w p hw 5 8 (by decide) e2 x h.1 h.2
 · exact selected_pair w p hw 6 7 (by decide) e3 x h.1 h.2
 · exact selected_pair w p hw 6 8 (by decide) e4 x h.1 h.2
 · exact selected_pair w p hw 7 8 (by decide) e5 x h.1 h.2
private def pair_poly10 (p : ℝ) (lo : 1/4 ≤ p) (hi : p < 1/3) :
 p ≤ 6*p^2*(1-p)^5 + 21*p^3*(1-p)^4 + 29*p^4*(1-p)^3 + 20*p^5*(1-p)^2 + 7*p^6*(1-p)^1 + 1*p^7*(1-p)^0 := by
 have hl : 0 ≤ 12*p-3 := by linarith
 have hr : 0 ≤ 4-12*p := by linarith
 have cert : 6*p^2*(1-p)^5 + 21*p^3*(1-p)^4 + 29*p^4*(1-p)^3 + 20*p^5*(1-p)^2 + 7*p^6*(1-p)^1 + 1*p^7*(1-p)^0 - p =
  (3/1024:ℝ)*(12*p-3)^0*(4-12*p)^7 +
  (109/1536:ℝ)*(12*p-3)^1*(4-12*p)^6 +
  (3419/9216:ℝ)*(12*p-3)^2*(4-12*p)^5 +
  (3077/3456:ℝ)*(12*p-3)^3*(4-12*p)^4 +
  (673/576:ℝ)*(12*p-3)^4*(4-12*p)^3 +
  (3383/3888:ℝ)*(12*p-3)^5*(4-12*p)^2 +
  (337/972:ℝ)*(12*p-3)^6*(4-12*p)^1 +
  (14/243:ℝ)*(12*p-3)^7*(4-12*p)^0 := by ring
 apply sub_nonneg.mp
 rw [cert]
 positivity
private def pair_tail10 (w : Fin 9 → ℝ) (p : ℝ) (hw : ∀ i, 0 ≤ w i)
 (lo : 1/4 ≤ p) (hi : p < 1/3)
 (e0 : p < w 4+w 8)
 (e1 : p < w 5+w 7)
 (e2 : p < w 5+w 8)
 (e3 : p < w 6+w 7)
 (e4 : p < w 6+w 8)
 (e5 : p < w 7+w 8)
 : p ≤ ∑ x : Fin 9 → Bool, atom p x * (if p < sel w x then (1:ℝ) else 0) := by
 apply (pair_poly10 p lo hi).trans
 rw [← pair_mass10]
 apply sum_le_sum
 intro x _
 apply mul_le_mul_of_nonneg_left
 · cases hx : pairEvent10 x
   · simp only [Bool.false_eq_true, if_false]
     split_ifs <;> norm_num
   · simp [pair_wins10 w p hw e0 e1 e2 e3 e4 e5 x hx]
 · apply prod_nonneg
   intro i _
   split_ifs <;> linarith
private def pairEvent33 (x : Fin 9 → Bool) : Bool :=
 (x 2 && x 8) || (x 3 && x 8) || (x 4 && x 8) || (x 5 && x 8) || (x 6 && x 7) || (x 6 && x 8) || (x 7 && x 8)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private def pair_mass33 (p : ℝ) :
 (∑ x : Fin 9 → Bool, atom p x * (if pairEvent33 x then (1:ℝ) else 0)) =
 7*p^2*(1-p)^5 + 19*p^3*(1-p)^4 + 26*p^4*(1-p)^3 + 19*p^5*(1-p)^2 + 7*p^6*(1-p)^1 + 1*p^7*(1-p)^0 := by
 simp only [sum_fun_succ, Fintype.sum_bool, Fintype.sum_unique]
 simp only [atom, Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.cons_zero, Fin.cons_one,
  cons_2, cons_3, cons_4, cons_5, cons_6, cons_7, cons_8, pairEvent33,
  Bool.false_eq_true, if_false, if_true, mul_one, mul_zero,
  Bool.false_or, Bool.or_false, Bool.false_and, Bool.and_false,
  Bool.true_and, Bool.and_true, Bool.true_or, Bool.or_true,
  Fin.reduceFinMk, Fin.cons_succ]
 ring
private def pair_wins33 (w : Fin 9 → ℝ) (p : ℝ) (hw : ∀ i, 0 ≤ w i)
 (e0 : p < w 2+w 8)
 (e1 : p < w 3+w 8)
 (e2 : p < w 4+w 8)
 (e3 : p < w 5+w 8)
 (e4 : p < w 6+w 7)
 (e5 : p < w 6+w 8)
 (e6 : p < w 7+w 8)
 (x : Fin 9 → Bool) (hx : pairEvent33 x = true) : p < sel w x := by
 simp only [pairEvent33, Bool.or_eq_true, Bool.and_eq_true, or_assoc] at hx
 rcases hx with h | h | h | h | h | h | h
 · exact selected_pair w p hw 2 8 (by decide) e0 x h.1 h.2
 · exact selected_pair w p hw 3 8 (by decide) e1 x h.1 h.2
 · exact selected_pair w p hw 4 8 (by decide) e2 x h.1 h.2
 · exact selected_pair w p hw 5 8 (by decide) e3 x h.1 h.2
 · exact selected_pair w p hw 6 7 (by decide) e4 x h.1 h.2
 · exact selected_pair w p hw 6 8 (by decide) e5 x h.1 h.2
 · exact selected_pair w p hw 7 8 (by decide) e6 x h.1 h.2
private def pair_poly33 (p : ℝ) (lo : 1/4 ≤ p) (hi : p < 1/3) :
 p ≤ 7*p^2*(1-p)^5 + 19*p^3*(1-p)^4 + 26*p^4*(1-p)^3 + 19*p^5*(1-p)^2 + 7*p^6*(1-p)^1 + 1*p^7*(1-p)^0 := by
 have hl : 0 ≤ 12*p-3 := by linarith
 have hr : 0 ≤ 4-12*p := by linarith
 have cert : 7*p^2*(1-p)^5 + 19*p^3*(1-p)^4 + 26*p^4*(1-p)^3 + 19*p^5*(1-p)^2 + 7*p^6*(1-p)^1 + 1*p^7*(1-p)^0 - p =
  (39/16384:ℝ)*(12*p-3)^0*(4-12*p)^7 +
  (707/12288:ℝ)*(12*p-3)^1*(4-12*p)^6 +
  (43/144:ℝ)*(12*p-3)^2*(4-12*p)^5 +
  (1229/1728:ℝ)*(12*p-3)^3*(4-12*p)^4 +
  (1601/1728:ℝ)*(12*p-3)^4*(4-12*p)^3 +
  (37/54:ℝ)*(12*p-3)^5*(4-12*p)^2 +
  (791/2916:ℝ)*(12*p-3)^6*(4-12*p)^1 +
  (98/2187:ℝ)*(12*p-3)^7*(4-12*p)^0 := by ring
 apply sub_nonneg.mp
 rw [cert]
 positivity
private def pair_tail33 (w : Fin 9 → ℝ) (p : ℝ) (hw : ∀ i, 0 ≤ w i)
 (lo : 1/4 ≤ p) (hi : p < 1/3)
 (e0 : p < w 2+w 8)
 (e1 : p < w 3+w 8)
 (e2 : p < w 4+w 8)
 (e3 : p < w 5+w 8)
 (e4 : p < w 6+w 7)
 (e5 : p < w 6+w 8)
 (e6 : p < w 7+w 8)
 : p ≤ ∑ x : Fin 9 → Bool, atom p x * (if p < sel w x then (1:ℝ) else 0) := by
 apply (pair_poly33 p lo hi).trans
 rw [← pair_mass33]
 apply sum_le_sum
 intro x _
 apply mul_le_mul_of_nonneg_left
 · cases hx : pairEvent33 x
   · simp only [Bool.false_eq_true, if_false]
     split_ifs <;> norm_num
   · simp [pair_wins33 w p hw e0 e1 e2 e3 e4 e5 e6 x hx]
 · apply prod_nonneg
   intro i _
   split_ifs <;> linarith
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
private def loss_bound_17_hi (w : Fin 9 → ℝ) (p : ℝ)
  (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
  (light : ∀ i, w i < p) (mono : Monotone w)
  (iso : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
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
  (e10 : p < w 3+w 8)
  (e11 : w 4+w 5 ≤ p)
  (e12 : w 4+w 6 ≤ p)
  (e13 : w 4+w 7 ≤ p)
  (e14 : p < w 4+w 8)
  (e15 : w 5+w 6 ≤ p)
  (e16 : w 5+w 7 ≤ p)
  (e17 : p < w 5+w 8)
  (e18 : p < w 6+w 7)
  (e19 : p < w 6+w 8)
  (e20 : p < w 7+w 8) :
  (1-p)*L3 (z w p) + p*L4 (z w p) ≤ (47 + (-11)*p) := by
 have total : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 = 1 := by
  simpa [Fin.sum_univ_succ, add_assoc] using hs
 have c14 := lz w p hw 17 e10
 have c17 := lz w p hw 21 e14
 have c20 := lz w p hw 24 e17
 have c21 := lz w p hw 25 e18
 have c22 := lz w p hw 26 e19
 have c23 := lz w p hw 27 e20
 have c32 := lz w p hw 38 e10
 have c36 := lz w p hw 42 e14
 have c39 := lz w p hw 45 e17
 have c40 := lz w p hw 46 e18
 have c41 := lz w p hw 47 e19
 have c42 := lz w p hw 48 e20
 have c47 := lz w p hw 53 e10
 have c51 := lz w p hw 57 e14
 have c54 := lz w p hw 60 e17
 have c55 := lz w p hw 61 e18
 have c56 := lz w p hw 62 e19
 have c57 := lz w p hw 63 e20
 have c59 := lz w p hw 67 e14
 have c60 := lz w p hw 70 e17
 have c61 := lz w p hw 71 e18
 have c62 := lz w p hw 72 e19
 have c63 := lz w p hw 73 e20
 have c64 := lz w p hw 76 e17
 have c65 := lz w p hw 77 e18
 have c66 := lz w p hw 78 e19
 have c67 := lz w p hw 79 e20
 have c68 := lz w p hw 80 e18
 have c69 := lz w p hw 81 e19
 have c70 := lz w p hw 82 e20
 have c71 := lz w p hw 83 e20
 have c80 := lz w p hw 94 e10
 have c82 := lz w p hw 98 e14
 have c83 := lz w p hw 101 e17
 have c84 := lz w p hw 102 e18
 have c85 := lz w p hw 103 e19
 have c86 := lz w p hw 104 e20
 have c90 := lz w p hw 109 e10
 have c92 := lz w p hw 113 e14
 have c93 := lz w p hw 116 e17
 have c94 := lz w p hw 117 e18
 have c95 := lz w p hw 118 e19
 have c96 := lz w p hw 119 e20
 have c98 := lz w p hw 123 e14
 have c99 := lz w p hw 126 e17
 have c100 := lz w p hw 127 e18
 have c101 := lz w p hw 128 e19
 have c102 := lz w p hw 129 e20
 have c103 := lz w p hw 132 e17
 have c104 := lz w p hw 133 e18
 have c105 := lz w p hw 134 e19
 have c106 := lz w p hw 135 e20
 have c107 := lz w p hw 136 e18
 have c108 := lz w p hw 137 e19
 have c109 := lz w p hw 138 e20
 have c110 := lz w p hw 139 e20
 have c115 := lz w p hw 144 e10
 have c118 := lz w p hw 148 e14
 have c119 := lz w p hw 151 e17
 have c120 := lz w p hw 152 e18
 have c121 := lz w p hw 153 e19
 have c122 := lz w p hw 154 e20
 have c124 := lz w p hw 158 e14
 have c125 := lz w p hw 161 e17
 have c126 := lz w p hw 162 e18
 have c127 := lz w p hw 163 e19
 have c128 := lz w p hw 164 e20
 have c129 := lz w p hw 167 e17
 have c130 := lz w p hw 168 e18
 have c131 := lz w p hw 169 e19
 have c132 := lz w p hw 170 e20
 have c133 := lz w p hw 171 e18
 have c134 := lz w p hw 172 e19
 have c135 := lz w p hw 173 e20
 have c136 := lz w p hw 174 e20
 have c138 := lz w p hw 178 e14
 have c139 := lz w p hw 181 e17
 have c140 := lz w p hw 182 e18
 have c141 := lz w p hw 183 e19
 have c142 := lz w p hw 184 e20
 have c143 := lz w p hw 187 e17
 have c144 := lz w p hw 188 e18
 have c145 := lz w p hw 189 e19
 have c146 := lz w p hw 190 e20
 have c147 := lz w p hw 191 e18
 have c148 := lz w p hw 192 e19
 have c149 := lz w p hw 193 e20
 have c150 := lz w p hw 194 e20
 have c151 := lz w p hw 197 e17
 have c152 := lz w p hw 198 e18
 have c153 := lz w p hw 199 e19
 have c154 := lz w p hw 200 e20
 have c155 := lz w p hw 201 e18
 have c156 := lz w p hw 202 e19
 have c157 := lz w p hw 203 e20
 have c158 := lz w p hw 204 e20
 have c159 := lz w p hw 205 e18
 have c160 := lz w p hw 206 e19
 have c161 := lz w p hw 207 e20
 have c162 := lz w p hw 208 e20
 have c163 := lz w p hw 209 e20
 have c164 := l2 w p 4 196 (by
  change 2*p < (w 0 + w 1 + w 6) + (w 3 + w 4 + w 5 + w 7)
  linarith only [total, hi, e5])
 have c165 := l2 w p 5 195 (by
  change 2*p < (w 0 + w 1 + w 7) + (w 3 + w 4 + w 5 + w 6)
  linarith only [total, hi, e5])
 have c166 := l2 w p 6 176 (by
  change 2*p < (w 0 + w 1 + w 8) + (w 2 + w 3 + w 4 + w 6)
  linarith only [total, hi, e16])
 have c167 := l2 w p 6 177 (by
  change 2*p < (w 0 + w 1 + w 8) + (w 2 + w 3 + w 4 + w 7)
  linarith only [total, hi, e15])
 have c168 := l2 w p 6 179 (by
  change 2*p < (w 0 + w 1 + w 8) + (w 2 + w 3 + w 5 + w 6)
  linarith only [total, hi, e13])
 have c169 := l2 w p 15 166 (by
  change 2*p < (w 0 + w 3 + w 6) + (w 1 + w 4 + w 5 + w 7)
  linarith only [total, hi, e5])
 have c170 := l2 w p 15 186 (by
  change 2*p < (w 0 + w 3 + w 6) + (w 2 + w 4 + w 5 + w 7)
  linarith only [total, hi, (iso 8).2])
 have c171 := l2 w p 16 165 (by
  change 2*p < (w 0 + w 3 + w 7) + (w 1 + w 4 + w 5 + w 6)
  linarith only [total, hi, e5])
 have c172 := l2 w p 16 185 (by
  change 2*p < (w 0 + w 3 + w 7) + (w 2 + w 4 + w 5 + w 6)
  linarith only [total, hi, (iso 8).2])
 have c173 := l2 w p 19 160 (by
  change 2*p < (w 0 + w 4 + w 6) + (w 1 + w 3 + w 5 + w 7)
  linarith only [total, hi, e5])
 have c174 := l2 w p 19 180 (by
  change 2*p < (w 0 + w 4 + w 6) + (w 2 + w 3 + w 5 + w 7)
  linarith only [total, hi, (iso 8).2])
 have c175 := l2 w p 20 159 (by
  change 2*p < (w 0 + w 4 + w 7) + (w 1 + w 3 + w 5 + w 6)
  linarith only [total, hi, e5])
 have c176 := l2 w p 22 157 (by
  change 2*p < (w 0 + w 5 + w 6) + (w 1 + w 3 + w 4 + w 7)
  linarith only [total, hi, e5])
 have c177 := l2 w p 23 156 (by
  change 2*p < (w 0 + w 5 + w 7) + (w 1 + w 3 + w 4 + w 6)
  linarith only [total, hi, e5])
 have c178 := l2 w p 33 121 (by
  change 2*p < (w 1 + w 2 + w 8) + (w 0 + w 3 + w 4 + w 6)
  linarith only [total, hi, e16])
 have c179 := l2 w p 37 130 (by
  change 2*p < (w 1 + w 3 + w 7) + (w 0 + w 4 + w 5 + w 6)
  linarith only [total, hi, e5])
 have c180 := l2 w p 41 124 (by
  change 2*p < (w 1 + w 4 + w 7) + (w 0 + w 3 + w 5 + w 6)
  linarith only [total, hi, e5])
 have c181 := l2 w p 51 131 (by
  change 2*p < (w 2 + w 3 + w 6) + (w 0 + w 4 + w 5 + w 7)
  linarith only [total, hi, (iso 8).2])
 have c182 := l2 w p 55 125 (by
  change 2*p < (w 2 + w 4 + w 6) + (w 0 + w 3 + w 5 + w 7)
  linarith only [total, hi, (iso 8).2])
 have c183 := l2 w p 65 89 (by
  change 2*p < (w 3 + w 4 + w 6) + (w 0 + w 1 + w 2 + w 8)
  linarith only [total, hi, e16])
 have c184 := l2 w p 65 100 (by
  change 2*p < (w 3 + w 4 + w 6) + (w 0 + w 1 + w 5 + w 7)
  linarith only [total, hi, e5])
 have c185 := l2 w p 65 115 (by
  change 2*p < (w 3 + w 4 + w 6) + (w 0 + w 2 + w 5 + w 7)
  linarith only [total, hi, (iso 8).2])
 have c186 := l2 w p 65 150 (by
  change 2*p < (w 3 + w 4 + w 6) + (w 1 + w 2 + w 5 + w 7)
  linarith only [total, hi, (iso 8).1])
 have c187 := l2 w p 66 99 (by
  change 2*p < (w 3 + w 4 + w 7) + (w 0 + w 1 + w 5 + w 6)
  linarith only [total, hi, e5])
 have c188 := l2 w p 66 114 (by
  change 2*p < (w 3 + w 4 + w 7) + (w 0 + w 2 + w 5 + w 6)
  linarith only [total, hi, (iso 8).2])
 have c189 := l2 w p 68 97 (by
  change 2*p < (w 3 + w 5 + w 6) + (w 0 + w 1 + w 4 + w 7)
  linarith only [total, hi, e5])
 have c190 := l2 w p 68 112 (by
  change 2*p < (w 3 + w 5 + w 6) + (w 0 + w 2 + w 4 + w 7)
  linarith only [total, hi, (iso 8).2])
 have c191 := l2 w p 68 147 (by
  change 2*p < (w 3 + w 5 + w 6) + (w 1 + w 2 + w 4 + w 7)
  linarith only [total, hi, (iso 8).1])
 have c192 := l3 w p 69 33 19 (by
  change 3*p < (w 3 + w 5 + w 7) + (w 1 + w 2 + w 8) + (w 0 + w 4 + w 6)
  linarith only [total, hi])
 have c193 := l2 w p 69 96 (by
  change 2*p < (w 3 + w 5 + w 7) + (w 0 + w 1 + w 4 + w 6)
  linarith only [total, hi, e5])
 have c194 := l2 w p 69 111 (by
  change 2*p < (w 3 + w 5 + w 7) + (w 0 + w 2 + w 4 + w 6)
  linarith only [total, hi, (iso 8).2])
 have c195 := l3 w p 74 33 16 (by
  change 3*p < (w 4 + w 5 + w 6) + (w 1 + w 2 + w 8) + (w 0 + w 3 + w 7)
  linarith only [total, hi])
 have c196 := l2 w p 74 93 (by
  change 2*p < (w 4 + w 5 + w 6) + (w 0 + w 1 + w 3 + w 7)
  linarith only [total, hi, e5])
 have c197 := l2 w p 74 108 (by
  change 2*p < (w 4 + w 5 + w 6) + (w 0 + w 2 + w 3 + w 7)
  linarith only [total, hi, (iso 8).2])
 have c198 := l3 w p 75 36 12 (by
  change 3*p < (w 4 + w 5 + w 7) + (w 1 + w 3 + w 6) + (w 0 + w 2 + w 8)
  linarith only [total, hi])
 have c199 := l2 w p 149 122 (by
  change 2*p < (w 1 + w 2 + w 5 + w 6) + (w 0 + w 3 + w 4 + w 7)
  linarith only [total, hi, (light 8).le])
 have c200 := lm w p 66 65 (by
  change w 3 + w 4 + w 6 ≤ w 3 + w 4 + w 7
  linarith only [mono (show (6:Fin 9) ≤ 7 by decide)])
 have c204 := l2 w p 20 179 (by
  change 2*p < (w 0 + w 4 + w 7) + (w 2 + w 3 + w 5 + w 6)
  linarith only [total, hi, (iso 8).2])
 have c205 := l2 w p 33 124 (by
  change 2*p < (w 1 + w 2 + w 8) + (w 0 + w 3 + w 5 + w 6)
  linarith only [total, hi, e13])
 have c206 := l2 w p 74 89 (by
  change 2*p < (w 4 + w 5 + w 6) + (w 0 + w 1 + w 2 + w 8)
  linarith only [total, hi, e9])
 have U (j : Fin 210) : z w p j ≤ 1 := lu w p j
 have N (j : Fin 210) : 0 ≤ z w p j := ln w p j
 generalize he : z w p = zz at *
 have ep0 : (3/4:ℝ)*L3 zz + (1/4:ℝ)*L4 zz ≤ (177:ℝ)/4 := by
  dsimp only [L3, L4]
  linear_combination (3/4:ℝ)*(U 0) + (3/4:ℝ)*(U 1) + (3/4:ℝ)*(U 2) + (3/4:ℝ)*(U 3) + (1/2:ℝ)*(U 4) + (1/2:ℝ)*(U 5) + (3/4:ℝ)*(U 7) + (3/4:ℝ)*(U 8) + (3/4:ℝ)*(U 9) + (3/4:ℝ)*(U 10) + (3/4:ℝ)*(U 11) + (3/4:ℝ)*(U 13) + (3/4:ℝ)*(U 14) + (1/4:ℝ)*(U 15) + (3/4:ℝ)*c14 + (3/4:ℝ)*(U 18) + (1/2:ℝ)*(U 20) + (3/4:ℝ)*c17 + (1/2:ℝ)*(U 22) + (1/2:ℝ)*(U 23) + (3/4:ℝ)*c20 + (3/4:ℝ)*c21 + (3/4:ℝ)*c22 + (3/4:ℝ)*c23 + (3/4:ℝ)*(U 28) + (3/4:ℝ)*(U 29) + (3/4:ℝ)*(U 30) + (3/4:ℝ)*(U 31) + (3/4:ℝ)*(U 32) + (3/4:ℝ)*(U 34) + (3/4:ℝ)*(U 35) + (1/2:ℝ)*(U 37) + (3/4:ℝ)*c32 + (3/4:ℝ)*(U 39) + (3/4:ℝ)*(U 40) + (1/2:ℝ)*(U 41) + (3/4:ℝ)*c36 + (3/4:ℝ)*(U 43) + (3/4:ℝ)*(U 44) + (3/4:ℝ)*c39 + (3/4:ℝ)*c40 + (3/4:ℝ)*c41 + (3/4:ℝ)*c42 + (3/4:ℝ)*(U 49) + (3/4:ℝ)*(U 50) + (1/2:ℝ)*(U 51) + (3/4:ℝ)*(U 52) + (3/4:ℝ)*c47 + (3/4:ℝ)*(U 54) + (1/2:ℝ)*(U 55) + (3/4:ℝ)*(U 56) + (3/4:ℝ)*c51 + (3/4:ℝ)*(U 58) + (3/4:ℝ)*(U 59) + (3/4:ℝ)*c54 + (3/4:ℝ)*c55 + (3/4:ℝ)*c56 + (3/4:ℝ)*c57 + (3/4:ℝ)*(U 64) + (3/4:ℝ)*c59 + (3/4:ℝ)*c60 + (3/4:ℝ)*c61 + (3/4:ℝ)*c62 + (3/4:ℝ)*c63 + (3/4:ℝ)*c64 + (3/4:ℝ)*c65 + (3/4:ℝ)*c66 + (3/4:ℝ)*c67 + (3/4:ℝ)*c68 + (3/4:ℝ)*c69 + (3/4:ℝ)*c70 + (3/4:ℝ)*c71 + (1/4:ℝ)*(U 84) + (1/4:ℝ)*(U 85) + (1/4:ℝ)*(U 86) + (1/4:ℝ)*(U 87) + (1/4:ℝ)*(U 88) + (1/4:ℝ)*(U 90) + (1/4:ℝ)*(U 91) + (1/4:ℝ)*(U 92) + (1/4:ℝ)*c80 + (1/4:ℝ)*(U 95) + (1/4:ℝ)*c82 + (1/4:ℝ)*c83 + (1/4:ℝ)*c84 + (1/4:ℝ)*c85 + (1/4:ℝ)*c86 + (1/4:ℝ)*(U 105) + (1/4:ℝ)*(U 106) + (1/4:ℝ)*(U 107) + (1/4:ℝ)*c90 + (1/4:ℝ)*(U 110) + (1/4:ℝ)*c92 + (1/4:ℝ)*c93 + (1/4:ℝ)*c94 + (1/4:ℝ)*c95 + (1/4:ℝ)*c96 + (1/4:ℝ)*(U 120) + (1/4:ℝ)*c98 + (1/4:ℝ)*c99 + (1/4:ℝ)*c100 + (1/4:ℝ)*c101 + (1/4:ℝ)*c102 + (1/4:ℝ)*c103 + (1/4:ℝ)*c104 + (1/4:ℝ)*c105 + (1/4:ℝ)*c106 + (1/4:ℝ)*c107 + (1/4:ℝ)*c108 + (1/4:ℝ)*c109 + (1/4:ℝ)*c110 + (1/4:ℝ)*(U 140) + (1/4:ℝ)*(U 141) + (1/4:ℝ)*(U 142) + (1/4:ℝ)*(U 143) + (1/4:ℝ)*c115 + (1/4:ℝ)*(U 145) + (1/4:ℝ)*(U 146) + (1/4:ℝ)*c118 + (1/4:ℝ)*c119 + (1/4:ℝ)*c120 + (1/4:ℝ)*c121 + (1/4:ℝ)*c122 + (1/4:ℝ)*(U 155) + (1/4:ℝ)*c124 + (1/4:ℝ)*c125 + (1/4:ℝ)*c126 + (1/4:ℝ)*c127 + (1/4:ℝ)*c128 + (1/4:ℝ)*c129 + (1/4:ℝ)*c130 + (1/4:ℝ)*c131 + (1/4:ℝ)*c132 + (1/4:ℝ)*c133 + (1/4:ℝ)*c134 + (1/4:ℝ)*c135 + (1/4:ℝ)*c136 + (1/4:ℝ)*(U 175) + (1/4:ℝ)*c138 + (1/4:ℝ)*c139 + (1/4:ℝ)*c140 + (1/4:ℝ)*c141 + (1/4:ℝ)*c142 + (1/4:ℝ)*c143 + (1/4:ℝ)*c144 + (1/4:ℝ)*c145 + (1/4:ℝ)*c146 + (1/4:ℝ)*c147 + (1/4:ℝ)*c148 + (1/4:ℝ)*c149 + (1/4:ℝ)*c150 + (1/4:ℝ)*c151 + (1/4:ℝ)*c152 + (1/4:ℝ)*c153 + (1/4:ℝ)*c154 + (1/4:ℝ)*c155 + (1/4:ℝ)*c156 + (1/4:ℝ)*c157 + (1/4:ℝ)*c158 + (1/4:ℝ)*c159 + (1/4:ℝ)*c160 + (1/4:ℝ)*c161 + (1/4:ℝ)*c162 + (1/4:ℝ)*c163 + (1/4:ℝ)*c164 + (1/4:ℝ)*c165 + (1/4:ℝ)*c166 + (1/4:ℝ)*c167 + (1/4:ℝ)*c168 + (1/4:ℝ)*c169 + (1/4:ℝ)*c170 + (1/4:ℝ)*c171 + (1/4:ℝ)*c172 + (1/4:ℝ)*c173 + (1/4:ℝ)*c174 + (1/4:ℝ)*c175 + (1/4:ℝ)*c176 + (1/4:ℝ)*c177 + (1/4:ℝ)*c178 + (1/4:ℝ)*c179 + (1/4:ℝ)*c180 + (1/4:ℝ)*c181 + (1/4:ℝ)*c182 + (1/4:ℝ)*c183 + (1/4:ℝ)*c184 + (1/4:ℝ)*c185 + (1/4:ℝ)*c186 + (1/4:ℝ)*c187 + (1/4:ℝ)*c188 + (1/4:ℝ)*c189 + (1/4:ℝ)*c190 + (1/4:ℝ)*c191 + (1/4:ℝ)*c192 + (1/4:ℝ)*c193 + (1/4:ℝ)*c194 + (1/4:ℝ)*c195 + (1/4:ℝ)*c196 + (1/4:ℝ)*c197 + (3/4:ℝ)*c198 + (1/4:ℝ)*c199 + (1/4:ℝ)*c200
 have ep1 : (2/3:ℝ)*L3 zz + (1/3:ℝ)*L4 zz ≤ (130:ℝ)/3 := by
  dsimp only [L3, L4]
  linear_combination (2/3:ℝ)*(U 0) + (2/3:ℝ)*(U 1) + (2/3:ℝ)*(U 2) + (2/3:ℝ)*(U 3) + (1/3:ℝ)*(U 4) + (1/3:ℝ)*(U 5) + (2/3:ℝ)*(U 7) + (2/3:ℝ)*(U 8) + (2/3:ℝ)*(U 9) + (2/3:ℝ)*(U 10) + (2/3:ℝ)*(U 11) + (2/3:ℝ)*(U 13) + (2/3:ℝ)*(U 14) + (2/3:ℝ)*c14 + (2/3:ℝ)*(U 18) + (2/3:ℝ)*c17 + (1/3:ℝ)*(U 22) + (1/3:ℝ)*(U 23) + (2/3:ℝ)*c20 + (2/3:ℝ)*c21 + (2/3:ℝ)*c22 + (2/3:ℝ)*c23 + (2/3:ℝ)*(U 28) + (2/3:ℝ)*(U 29) + (2/3:ℝ)*(U 30) + (2/3:ℝ)*(U 31) + (2/3:ℝ)*(U 32) + (2/3:ℝ)*(U 34) + (2/3:ℝ)*(U 35) + (1/3:ℝ)*(U 37) + (2/3:ℝ)*c32 + (2/3:ℝ)*(U 39) + (2/3:ℝ)*(U 40) + (2/3:ℝ)*(U 41) + (2/3:ℝ)*c36 + (2/3:ℝ)*(U 43) + (2/3:ℝ)*(U 44) + (2/3:ℝ)*c39 + (2/3:ℝ)*c40 + (2/3:ℝ)*c41 + (2/3:ℝ)*c42 + (2/3:ℝ)*(U 49) + (2/3:ℝ)*(U 50) + (1/3:ℝ)*(U 51) + (2/3:ℝ)*(U 52) + (2/3:ℝ)*c47 + (2/3:ℝ)*(U 54) + (1/3:ℝ)*(U 55) + (2/3:ℝ)*(U 56) + (2/3:ℝ)*c51 + (2/3:ℝ)*(U 58) + (2/3:ℝ)*(U 59) + (2/3:ℝ)*c54 + (2/3:ℝ)*c55 + (2/3:ℝ)*c56 + (2/3:ℝ)*c57 + (2/3:ℝ)*(U 64) + (2/3:ℝ)*c59 + (2/3:ℝ)*c60 + (2/3:ℝ)*c61 + (2/3:ℝ)*c62 + (2/3:ℝ)*c63 + (2/3:ℝ)*c64 + (2/3:ℝ)*c65 + (2/3:ℝ)*c66 + (2/3:ℝ)*c67 + (2/3:ℝ)*c68 + (2/3:ℝ)*c69 + (2/3:ℝ)*c70 + (2/3:ℝ)*c71 + (1/3:ℝ)*(U 84) + (1/3:ℝ)*(U 85) + (1/3:ℝ)*(U 86) + (1/3:ℝ)*(U 87) + (1/3:ℝ)*(U 88) + (1/3:ℝ)*(U 90) + (1/3:ℝ)*(U 91) + (1/3:ℝ)*(U 92) + (1/3:ℝ)*c80 + (1/3:ℝ)*(U 95) + (1/3:ℝ)*c82 + (1/3:ℝ)*c83 + (1/3:ℝ)*c84 + (1/3:ℝ)*c85 + (1/3:ℝ)*c86 + (1/3:ℝ)*(U 105) + (1/3:ℝ)*(U 106) + (1/3:ℝ)*(U 107) + (1/3:ℝ)*(U 108) + (1/3:ℝ)*c90 + (1/3:ℝ)*(U 110) + (1/3:ℝ)*c92 + (1/3:ℝ)*c93 + (1/3:ℝ)*c94 + (1/3:ℝ)*c95 + (1/3:ℝ)*c96 + (1/3:ℝ)*(U 120) + (1/3:ℝ)*c98 + (1/3:ℝ)*c99 + (1/3:ℝ)*c100 + (1/3:ℝ)*c101 + (1/3:ℝ)*c102 + (1/3:ℝ)*c103 + (1/3:ℝ)*c104 + (1/3:ℝ)*c105 + (1/3:ℝ)*c106 + (1/3:ℝ)*c107 + (1/3:ℝ)*c108 + (1/3:ℝ)*c109 + (1/3:ℝ)*c110 + (1/3:ℝ)*(U 140) + (1/3:ℝ)*(U 141) + (1/3:ℝ)*(U 142) + (1/3:ℝ)*(U 143) + (1/3:ℝ)*c115 + (1/3:ℝ)*(U 145) + (1/3:ℝ)*(U 146) + (1/3:ℝ)*(U 147) + (1/3:ℝ)*c118 + (1/3:ℝ)*(U 150) + (1/3:ℝ)*c119 + (1/3:ℝ)*c120 + (1/3:ℝ)*c121 + (1/3:ℝ)*c122 + (1/3:ℝ)*(U 155) + (1/3:ℝ)*c124 + (1/3:ℝ)*c125 + (1/3:ℝ)*c126 + (1/3:ℝ)*c127 + (1/3:ℝ)*c128 + (1/3:ℝ)*c129 + (1/3:ℝ)*c130 + (1/3:ℝ)*c131 + (1/3:ℝ)*c132 + (1/3:ℝ)*c133 + (1/3:ℝ)*c134 + (1/3:ℝ)*c135 + (1/3:ℝ)*c136 + (1/3:ℝ)*(U 175) + (1/3:ℝ)*c138 + (1/3:ℝ)*c139 + (1/3:ℝ)*c140 + (1/3:ℝ)*c141 + (1/3:ℝ)*c142 + (1/3:ℝ)*c143 + (1/3:ℝ)*c144 + (1/3:ℝ)*c145 + (1/3:ℝ)*c146 + (1/3:ℝ)*c147 + (1/3:ℝ)*c148 + (1/3:ℝ)*c149 + (1/3:ℝ)*c150 + (1/3:ℝ)*c151 + (1/3:ℝ)*c152 + (1/3:ℝ)*c153 + (1/3:ℝ)*c154 + (1/3:ℝ)*c155 + (1/3:ℝ)*c156 + (1/3:ℝ)*c157 + (1/3:ℝ)*c158 + (1/3:ℝ)*c159 + (1/3:ℝ)*c160 + (1/3:ℝ)*c161 + (1/3:ℝ)*c162 + (1/3:ℝ)*c163 + (1/3:ℝ)*c164 + (1/3:ℝ)*c165 + (1/3:ℝ)*c166 + (1/3:ℝ)*c167 + (1/3:ℝ)*c169 + (1/3:ℝ)*c170 + (1/3:ℝ)*c171 + (1/3:ℝ)*c172 + (1/3:ℝ)*c173 + (1/3:ℝ)*c174 + (1/3:ℝ)*c175 + (1/3:ℝ)*c204 + (1/3:ℝ)*c176 + (1/3:ℝ)*c177 + (1/3:ℝ)*c178 + (1/3:ℝ)*c205 + (1/3:ℝ)*c179 + (1/3:ℝ)*c181 + (1/3:ℝ)*c182 + (1/3:ℝ)*c184 + (1/3:ℝ)*c185 + (1/3:ℝ)*c187 + (1/3:ℝ)*c188 + (1/3:ℝ)*c189 + (1/3:ℝ)*c190 + (1/3:ℝ)*c193 + (1/3:ℝ)*c194 + (1/3:ℝ)*c206 + (1/3:ℝ)*c196 + (2/3:ℝ)*c198 + (1/3:ℝ)*c199
 have hleft : 0 ≤ (1:ℝ)/3-p := by linarith only [hi]
 have hright : 0 ≤ p-(1/4:ℝ) := by linarith only [lo]
 have h0 := mul_le_mul_of_nonneg_left ep0 hleft
 have h1 := mul_le_mul_of_nonneg_left ep1 hright
 linear_combination (12)*h0 + (12)*h1
private def polynomial_17_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
  p ≤ 6*p^2*(1-p)^7 + 84*p^3*(1-p)^6 + 126*p^4*(1-p)^5 - (47 + (-11)*p)*p^3*(1-p)^5 + 114*p^5*(1-p)^4 + 83*p^6*(1-p)^3 + 36*p^7*(1-p)^2 + 9*p^8*(1-p) + p^9 := by
 have hl : 0 ≤ (12*p-3) := by linarith
 have hr : 0 ≤ (4-12*p) := by linarith
 have certificate : 6*p^2*(1-p)^7 + 84*p^3*(1-p)^6 + 126*p^4*(1-p)^5 - (47 + (-11)*p)*p^3*(1-p)^5 + 114*p^5*(1-p)^4 + 83*p^6*(1-p)^3 + 36*p^7*(1-p)^2 + 9*p^8*(1-p) + p^9 - p =
  (129/4096:ℝ)*(12*p-3)^0*(4-12*p)^9 +
  (4349/12288:ℝ)*(12*p-3)^1*(4-12*p)^8 +
  (20965/12288:ℝ)*(12*p-3)^2*(4-12*p)^7 +
  (517015/110592:ℝ)*(12*p-3)^3*(4-12*p)^6 +
  (223189/27648:ℝ)*(12*p-3)^4*(4-12*p)^5 +
  (15805/1728:ℝ)*(12*p-3)^5*(4-12*p)^4 +
  (106055/15552:ℝ)*(12*p-3)^6*(4-12*p)^3 +
  (2095/648:ℝ)*(12*p-3)^7*(4-12*p)^2 +
  (287/324:ℝ)*(12*p-3)^8*(4-12*p)^1 +
  (26/243:ℝ)*(12*p-3)^9*(4-12*p)^0 := by ring
 apply sub_nonneg.mp
 rw [certificate]
 positivity
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
private def loss_bound_32_hi (w : Fin 9 → ℝ) (p : ℝ)
  (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hi : p < 1/3)
  (light : ∀ i, w i < p) (mono : Monotone w)
  (iso : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
  (lo : (1:ℝ)/4 ≤ p)
  (e0 : w 2+w 3 ≤ p)
  (e1 : w 2+w 4 ≤ p)
  (e2 : w 2+w 5 ≤ p)
  (e3 : w 2+w 6 ≤ p)
  (e4 : w 2+w 7 ≤ p)
  (e5 : p < w 2+w 8)
  (e6 : w 3+w 4 ≤ p)
  (e7 : w 3+w 5 ≤ p)
  (e8 : w 3+w 6 ≤ p)
  (e9 : w 3+w 7 ≤ p)
  (e10 : p < w 3+w 8)
  (e11 : w 4+w 5 ≤ p)
  (e12 : w 4+w 6 ≤ p)
  (e13 : w 4+w 7 ≤ p)
  (e14 : p < w 4+w 8)
  (e15 : w 5+w 6 ≤ p)
  (e16 : w 5+w 7 ≤ p)
  (e17 : p < w 5+w 8)
  (e18 : w 6+w 7 ≤ p)
  (e19 : p < w 6+w 8)
  (e20 : p < w 7+w 8) :
  (1-p)*L3 (z w p) + p*L4 (z w p) ≤ (54 + (-33)*p) := by
 have total : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 = 1 := by
  simpa [Fin.sum_univ_succ, add_assoc] using hs
 have c11 := lz w p hw 12 e5
 have c16 := lz w p hw 17 e10
 have c20 := lz w p hw 21 e14
 have c23 := lz w p hw 24 e17
 have c25 := lz w p hw 26 e19
 have c26 := lz w p hw 27 e20
 have c32 := lz w p hw 33 e5
 have c37 := lz w p hw 38 e10
 have c41 := lz w p hw 42 e14
 have c44 := lz w p hw 45 e17
 have c46 := lz w p hw 47 e19
 have c47 := lz w p hw 48 e20
 have c52 := lz w p hw 53 e10
 have c56 := lz w p hw 57 e14
 have c57 := lz w p hw 60 e17
 have c58 := lz w p hw 62 e19
 have c59 := lz w p hw 63 e20
 have c60 := lz w p hw 67 e14
 have c63 := lz w p hw 70 e17
 have c65 := lz w p hw 72 e19
 have c66 := lz w p hw 73 e20
 have c69 := lz w p hw 76 e17
 have c71 := lz w p hw 78 e19
 have c72 := lz w p hw 79 e20
 have c74 := lz w p hw 81 e19
 have c75 := lz w p hw 82 e20
 have c76 := lz w p hw 83 e20
 have c82 := lz w p hw 89 e5
 have c87 := lz w p hw 94 e10
 have c91 := lz w p hw 98 e14
 have c94 := lz w p hw 101 e17
 have c96 := lz w p hw 103 e19
 have c97 := lz w p hw 104 e20
 have c98 := lz w p hw 109 e10
 have c99 := lz w p hw 113 e14
 have c100 := lz w p hw 116 e17
 have c101 := lz w p hw 118 e19
 have c102 := lz w p hw 119 e20
 have c103 := lz w p hw 123 e14
 have c104 := lz w p hw 126 e17
 have c105 := lz w p hw 128 e19
 have c106 := lz w p hw 129 e20
 have c107 := lz w p hw 132 e17
 have c108 := lz w p hw 134 e19
 have c109 := lz w p hw 135 e20
 have c110 := lz w p hw 137 e19
 have c111 := lz w p hw 138 e20
 have c112 := lz w p hw 139 e20
 have c113 := lz w p hw 144 e10
 have c114 := lz w p hw 148 e14
 have c115 := lz w p hw 151 e17
 have c116 := lz w p hw 153 e19
 have c117 := lz w p hw 154 e20
 have c118 := lz w p hw 158 e14
 have c119 := lz w p hw 161 e17
 have c120 := lz w p hw 163 e19
 have c121 := lz w p hw 164 e20
 have c122 := lz w p hw 167 e17
 have c123 := lz w p hw 169 e19
 have c124 := lz w p hw 170 e20
 have c125 := lz w p hw 172 e19
 have c126 := lz w p hw 173 e20
 have c127 := lz w p hw 174 e20
 have c128 := lz w p hw 178 e14
 have c129 := lz w p hw 181 e17
 have c130 := lz w p hw 183 e19
 have c131 := lz w p hw 184 e20
 have c132 := lz w p hw 187 e17
 have c133 := lz w p hw 189 e19
 have c134 := lz w p hw 190 e20
 have c135 := lz w p hw 192 e19
 have c136 := lz w p hw 193 e20
 have c137 := lz w p hw 194 e20
 have c138 := lz w p hw 197 e17
 have c139 := lz w p hw 199 e19
 have c140 := lz w p hw 200 e20
 have c141 := lz w p hw 202 e19
 have c142 := lz w p hw 203 e20
 have c143 := lz w p hw 204 e20
 have c144 := lz w p hw 206 e19
 have c145 := lz w p hw 207 e20
 have c146 := lz w p hw 208 e20
 have c147 := lz w p hw 209 e20
 have c148 := l2 w p 7 205 (by
  change 2*p < (w 0 + w 2 + w 3) + (w 4 + w 5 + w 6 + w 7)
  linarith only [total, hi, (iso 8).2])
 have c149 := l2 w p 8 201 (by
  change 2*p < (w 0 + w 2 + w 4) + (w 3 + w 5 + w 6 + w 7)
  linarith only [total, hi, (iso 8).2])
 have c150 := l2 w p 9 198 (by
  change 2*p < (w 0 + w 2 + w 5) + (w 3 + w 4 + w 6 + w 7)
  linarith only [total, hi, (iso 8).2])
 have c151 := l2 w p 10 196 (by
  change 2*p < (w 0 + w 2 + w 6) + (w 3 + w 4 + w 5 + w 7)
  linarith only [total, hi, (iso 8).2])
 have c152 := l2 w p 11 195 (by
  change 2*p < (w 0 + w 2 + w 7) + (w 3 + w 4 + w 5 + w 6)
  linarith only [total, hi, (iso 8).2])
 have c153 := l2 w p 13 191 (by
  change 2*p < (w 0 + w 3 + w 4) + (w 2 + w 5 + w 6 + w 7)
  linarith only [total, hi, (iso 8).2])
 have c154 := l2 w p 14 188 (by
  change 2*p < (w 0 + w 3 + w 5) + (w 2 + w 4 + w 6 + w 7)
  linarith only [total, hi, (iso 8).2])
 have c155 := l2 w p 15 186 (by
  change 2*p < (w 0 + w 3 + w 6) + (w 2 + w 4 + w 5 + w 7)
  linarith only [total, hi, (iso 8).2])
 have c156 := l2 w p 16 185 (by
  change 2*p < (w 0 + w 3 + w 7) + (w 2 + w 4 + w 5 + w 6)
  linarith only [total, hi, (iso 8).2])
 have c157 := l2 w p 18 182 (by
  change 2*p < (w 0 + w 4 + w 5) + (w 2 + w 3 + w 6 + w 7)
  linarith only [total, hi, (iso 8).2])
 have c158 := l2 w p 19 180 (by
  change 2*p < (w 0 + w 4 + w 6) + (w 2 + w 3 + w 5 + w 7)
  linarith only [total, hi, (iso 8).2])
 have c159 := l2 w p 20 179 (by
  change 2*p < (w 0 + w 4 + w 7) + (w 2 + w 3 + w 5 + w 6)
  linarith only [total, hi, (iso 8).2])
 have c160 := l2 w p 22 177 (by
  change 2*p < (w 0 + w 5 + w 6) + (w 2 + w 3 + w 4 + w 7)
  linarith only [total, hi, (iso 8).2])
 have c161 := l2 w p 23 176 (by
  change 2*p < (w 0 + w 5 + w 7) + (w 2 + w 3 + w 4 + w 6)
  linarith only [total, hi, (iso 8).2])
 have c162 := l2 w p 25 175 (by
  change 2*p < (w 0 + w 6 + w 7) + (w 2 + w 3 + w 4 + w 5)
  linarith only [total, hi, (iso 8).2])
 have c163 := l2 w p 49 136 (by
  change 2*p < (w 2 + w 3 + w 4) + (w 0 + w 5 + w 6 + w 7)
  linarith only [total, hi, (iso 8).2])
 have c164 := l2 w p 49 171 (by
  change 2*p < (w 2 + w 3 + w 4) + (w 1 + w 5 + w 6 + w 7)
  linarith only [total, hi, (iso 8).1])
 have c165 := l2 w p 50 133 (by
  change 2*p < (w 2 + w 3 + w 5) + (w 0 + w 4 + w 6 + w 7)
  linarith only [total, hi, (iso 8).2])
 have c166 := l2 w p 50 168 (by
  change 2*p < (w 2 + w 3 + w 5) + (w 1 + w 4 + w 6 + w 7)
  linarith only [total, hi, (iso 8).1])
 have c167 := l2 w p 51 131 (by
  change 2*p < (w 2 + w 3 + w 6) + (w 0 + w 4 + w 5 + w 7)
  linarith only [total, hi, (iso 8).2])
 have c168 := l2 w p 51 166 (by
  change 2*p < (w 2 + w 3 + w 6) + (w 1 + w 4 + w 5 + w 7)
  linarith only [total, hi, (iso 8).1])
 have c169 := l2 w p 52 130 (by
  change 2*p < (w 2 + w 3 + w 7) + (w 0 + w 4 + w 5 + w 6)
  linarith only [total, hi, (iso 8).2])
 have c170 := l2 w p 52 165 (by
  change 2*p < (w 2 + w 3 + w 7) + (w 1 + w 4 + w 5 + w 6)
  linarith only [total, hi, (iso 8).1])
 have c171 := l2 w p 54 127 (by
  change 2*p < (w 2 + w 4 + w 5) + (w 0 + w 3 + w 6 + w 7)
  linarith only [total, hi, (iso 8).2])
 have c172 := l2 w p 54 162 (by
  change 2*p < (w 2 + w 4 + w 5) + (w 1 + w 3 + w 6 + w 7)
  linarith only [total, hi, (iso 8).1])
 have c173 := l2 w p 55 125 (by
  change 2*p < (w 2 + w 4 + w 6) + (w 0 + w 3 + w 5 + w 7)
  linarith only [total, hi, (iso 8).2])
 have c174 := l2 w p 55 160 (by
  change 2*p < (w 2 + w 4 + w 6) + (w 1 + w 3 + w 5 + w 7)
  linarith only [total, hi, (iso 8).1])
 have c175 := l2 w p 56 124 (by
  change 2*p < (w 2 + w 4 + w 7) + (w 0 + w 3 + w 5 + w 6)
  linarith only [total, hi, (iso 8).2])
 have c176 := l2 w p 56 159 (by
  change 2*p < (w 2 + w 4 + w 7) + (w 1 + w 3 + w 5 + w 6)
  linarith only [total, hi, (iso 8).1])
 have c177 := l2 w p 58 122 (by
  change 2*p < (w 2 + w 5 + w 6) + (w 0 + w 3 + w 4 + w 7)
  linarith only [total, hi, (iso 8).2])
 have c178 := l2 w p 58 157 (by
  change 2*p < (w 2 + w 5 + w 6) + (w 1 + w 3 + w 4 + w 7)
  linarith only [total, hi, (iso 8).1])
 have c179 := l2 w p 59 121 (by
  change 2*p < (w 2 + w 5 + w 7) + (w 0 + w 3 + w 4 + w 6)
  linarith only [total, hi, (iso 8).2])
 have c180 := l2 w p 59 156 (by
  change 2*p < (w 2 + w 5 + w 7) + (w 1 + w 3 + w 4 + w 6)
  linarith only [total, hi, (iso 8).1])
 have c181 := l2 w p 61 120 (by
  change 2*p < (w 2 + w 6 + w 7) + (w 0 + w 3 + w 4 + w 5)
  linarith only [total, hi, (iso 8).2])
 have c182 := l2 w p 61 155 (by
  change 2*p < (w 2 + w 6 + w 7) + (w 1 + w 3 + w 4 + w 5)
  linarith only [total, hi, (iso 8).1])
 have c183 := l3 w p 64 61 6 (by
  change 3*p < (w 3 + w 4 + w 5) + (w 2 + w 6 + w 7) + (w 0 + w 1 + w 8)
  linarith only [total, hi])
 have c184 := l2 w p 64 117 (by
  change 2*p < (w 3 + w 4 + w 5) + (w 0 + w 2 + w 6 + w 7)
  linarith only [total, hi, (iso 8).2])
 have c185 := l2 w p 64 152 (by
  change 2*p < (w 3 + w 4 + w 5) + (w 1 + w 2 + w 6 + w 7)
  linarith only [total, hi, (iso 8).1])
 have c186 := l3 w p 65 59 6 (by
  change 3*p < (w 3 + w 4 + w 6) + (w 2 + w 5 + w 7) + (w 0 + w 1 + w 8)
  linarith only [total, hi])
 have c187 := l2 w p 65 115 (by
  change 2*p < (w 3 + w 4 + w 6) + (w 0 + w 2 + w 5 + w 7)
  linarith only [total, hi, (iso 8).2])
 have c188 := l2 w p 65 150 (by
  change 2*p < (w 3 + w 4 + w 6) + (w 1 + w 2 + w 5 + w 7)
  linarith only [total, hi, (iso 8).1])
 have c189 := l3 w p 66 58 6 (by
  change 3*p < (w 3 + w 4 + w 7) + (w 2 + w 5 + w 6) + (w 0 + w 1 + w 8)
  linarith only [total, hi])
 have c190 := l2 w p 66 114 (by
  change 2*p < (w 3 + w 4 + w 7) + (w 0 + w 2 + w 5 + w 6)
  linarith only [total, hi, (iso 8).2])
 have c191 := l2 w p 66 149 (by
  change 2*p < (w 3 + w 4 + w 7) + (w 1 + w 2 + w 5 + w 6)
  linarith only [total, hi, (iso 8).1])
 have c192 := l2 w p 68 112 (by
  change 2*p < (w 3 + w 5 + w 6) + (w 0 + w 2 + w 4 + w 7)
  linarith only [total, hi, (iso 8).2])
 have c193 := l2 w p 68 147 (by
  change 2*p < (w 3 + w 5 + w 6) + (w 1 + w 2 + w 4 + w 7)
  linarith only [total, hi, (iso 8).1])
 have c194 := l2 w p 69 111 (by
  change 2*p < (w 3 + w 5 + w 7) + (w 0 + w 2 + w 4 + w 6)
  linarith only [total, hi, (iso 8).2])
 have c195 := l2 w p 69 146 (by
  change 2*p < (w 3 + w 5 + w 7) + (w 1 + w 2 + w 4 + w 6)
  linarith only [total, hi, (iso 8).1])
 have c196 := l2 w p 71 110 (by
  change 2*p < (w 3 + w 6 + w 7) + (w 0 + w 2 + w 4 + w 5)
  linarith only [total, hi, (iso 8).2])
 have c197 := l2 w p 71 145 (by
  change 2*p < (w 3 + w 6 + w 7) + (w 1 + w 2 + w 4 + w 5)
  linarith only [total, hi, (iso 8).1])
 have c198 := l2 w p 74 108 (by
  change 2*p < (w 4 + w 5 + w 6) + (w 0 + w 2 + w 3 + w 7)
  linarith only [total, hi, (iso 8).2])
 have c199 := l2 w p 74 143 (by
  change 2*p < (w 4 + w 5 + w 6) + (w 1 + w 2 + w 3 + w 7)
  linarith only [total, hi, (iso 8).1])
 have c200 := l2 w p 75 107 (by
  change 2*p < (w 4 + w 5 + w 7) + (w 0 + w 2 + w 3 + w 6)
  linarith only [total, hi, (iso 8).2])
 have c201 := l2 w p 75 142 (by
  change 2*p < (w 4 + w 5 + w 7) + (w 1 + w 2 + w 3 + w 6)
  linarith only [total, hi, (iso 8).1])
 have c202 := l2 w p 77 106 (by
  change 2*p < (w 4 + w 6 + w 7) + (w 0 + w 2 + w 3 + w 5)
  linarith only [total, hi, (iso 8).2])
 have c203 := l2 w p 77 141 (by
  change 2*p < (w 4 + w 6 + w 7) + (w 1 + w 2 + w 3 + w 5)
  linarith only [total, hi, (iso 8).1])
 have c204 := l2 w p 80 105 (by
  change 2*p < (w 5 + w 6 + w 7) + (w 0 + w 2 + w 3 + w 4)
  linarith only [total, hi, (iso 8).2])
 have c205 := l2 w p 80 140 (by
  change 2*p < (w 5 + w 6 + w 7) + (w 1 + w 2 + w 3 + w 4)
  linarith only [total, hi, (iso 8).1])
 have c206 := l2 w p 6 175 (by
  change 2*p < (w 0 + w 1 + w 8) + (w 2 + w 3 + w 4 + w 5)
  linarith only [total, hi, e18])
 have c207 := l2 w p 6 176 (by
  change 2*p < (w 0 + w 1 + w 8) + (w 2 + w 3 + w 4 + w 6)
  linarith only [total, hi, e16])
 have U (j : Fin 210) : z w p j ≤ 1 := lu w p j
 have N (j : Fin 210) : 0 ≤ z w p j := ln w p j
 generalize he : z w p = zz at *
 have ep0 : (3/4:ℝ)*L3 zz + (1/4:ℝ)*L4 zz ≤ (183:ℝ)/4 := by
  dsimp only [L3, L4]
  linear_combination (3/4:ℝ)*(U 0) + (3/4:ℝ)*(U 1) + (3/4:ℝ)*(U 2) + (3/4:ℝ)*(U 3) + (3/4:ℝ)*(U 4) + (3/4:ℝ)*(U 5) + (1/2:ℝ)*(U 7) + (1/2:ℝ)*(U 8) + (1/2:ℝ)*(U 9) + (1/2:ℝ)*(U 10) + (1/2:ℝ)*(U 11) + (3/4:ℝ)*c11 + (1/2:ℝ)*(U 13) + (1/2:ℝ)*(U 14) + (1/2:ℝ)*(U 15) + (1/2:ℝ)*(U 16) + (3/4:ℝ)*c16 + (1/2:ℝ)*(U 18) + (1/2:ℝ)*(U 19) + (1/2:ℝ)*(U 20) + (3/4:ℝ)*c20 + (1/2:ℝ)*(U 22) + (1/2:ℝ)*(U 23) + (3/4:ℝ)*c23 + (1/2:ℝ)*(U 25) + (3/4:ℝ)*c25 + (3/4:ℝ)*c26 + (3/4:ℝ)*(U 28) + (3/4:ℝ)*(U 29) + (3/4:ℝ)*(U 30) + (3/4:ℝ)*(U 31) + (3/4:ℝ)*(U 32) + (3/4:ℝ)*c32 + (3/4:ℝ)*(U 34) + (3/4:ℝ)*(U 35) + (3/4:ℝ)*(U 36) + (3/4:ℝ)*(U 37) + (3/4:ℝ)*c37 + (3/4:ℝ)*(U 39) + (3/4:ℝ)*(U 40) + (3/4:ℝ)*(U 41) + (3/4:ℝ)*c41 + (3/4:ℝ)*(U 43) + (3/4:ℝ)*(U 44) + (3/4:ℝ)*c44 + (3/4:ℝ)*(U 46) + (3/4:ℝ)*c46 + (3/4:ℝ)*c47 + (1/4:ℝ)*(U 49) + (1/4:ℝ)*(U 50) + (1/4:ℝ)*(U 51) + (1/4:ℝ)*(U 52) + (3/4:ℝ)*c52 + (1/4:ℝ)*(U 54) + (1/4:ℝ)*(U 55) + (1/4:ℝ)*(U 56) + (3/4:ℝ)*c56 + (3/4:ℝ)*c57 + (3/4:ℝ)*c58 + (3/4:ℝ)*c59 + (3/4:ℝ)*c60 + (1/4:ℝ)*(U 68) + (1/4:ℝ)*(U 69) + (3/4:ℝ)*c63 + (1/4:ℝ)*(U 71) + (3/4:ℝ)*c65 + (3/4:ℝ)*c66 + (1/4:ℝ)*(U 74) + (1/4:ℝ)*(U 75) + (3/4:ℝ)*c69 + (1/4:ℝ)*(U 77) + (3/4:ℝ)*c71 + (3/4:ℝ)*c72 + (1/4:ℝ)*(U 80) + (3/4:ℝ)*c74 + (3/4:ℝ)*c75 + (3/4:ℝ)*c76 + (1/4:ℝ)*(U 84) + (1/4:ℝ)*(U 85) + (1/4:ℝ)*(U 86) + (1/4:ℝ)*(U 87) + (1/4:ℝ)*(U 88) + (1/4:ℝ)*c82 + (1/4:ℝ)*(U 90) + (1/4:ℝ)*(U 91) + (1/4:ℝ)*(U 92) + (1/4:ℝ)*(U 93) + (1/4:ℝ)*c87 + (1/4:ℝ)*(U 95) + (1/4:ℝ)*(U 96) + (1/4:ℝ)*(U 97) + (1/4:ℝ)*c91 + (1/4:ℝ)*(U 99) + (1/4:ℝ)*(U 100) + (1/4:ℝ)*c94 + (1/4:ℝ)*(U 102) + (1/4:ℝ)*c96 + (1/4:ℝ)*c97 + (1/4:ℝ)*c98 + (1/4:ℝ)*c99 + (1/4:ℝ)*c100 + (1/4:ℝ)*c101 + (1/4:ℝ)*c102 + (1/4:ℝ)*c103 + (1/4:ℝ)*c104 + (1/4:ℝ)*c105 + (1/4:ℝ)*c106 + (1/4:ℝ)*c107 + (1/4:ℝ)*c108 + (1/4:ℝ)*c109 + (1/4:ℝ)*c110 + (1/4:ℝ)*c111 + (1/4:ℝ)*c112 + (1/4:ℝ)*c113 + (1/4:ℝ)*c114 + (1/4:ℝ)*c115 + (1/4:ℝ)*c116 + (1/4:ℝ)*c117 + (1/4:ℝ)*c118 + (1/4:ℝ)*c119 + (1/4:ℝ)*c120 + (1/4:ℝ)*c121 + (1/4:ℝ)*c122 + (1/4:ℝ)*c123 + (1/4:ℝ)*c124 + (1/4:ℝ)*c125 + (1/4:ℝ)*c126 + (1/4:ℝ)*c127 + (1/4:ℝ)*c128 + (1/4:ℝ)*c129 + (1/4:ℝ)*c130 + (1/4:ℝ)*c131 + (1/4:ℝ)*c132 + (1/4:ℝ)*c133 + (1/4:ℝ)*c134 + (1/4:ℝ)*c135 + (1/4:ℝ)*c136 + (1/4:ℝ)*c137 + (1/4:ℝ)*c138 + (1/4:ℝ)*c139 + (1/4:ℝ)*c140 + (1/4:ℝ)*c141 + (1/4:ℝ)*c142 + (1/4:ℝ)*c143 + (1/4:ℝ)*c144 + (1/4:ℝ)*c145 + (1/4:ℝ)*c146 + (1/4:ℝ)*c147 + (1/4:ℝ)*c148 + (1/4:ℝ)*c149 + (1/4:ℝ)*c150 + (1/4:ℝ)*c151 + (1/4:ℝ)*c152 + (1/4:ℝ)*c153 + (1/4:ℝ)*c154 + (1/4:ℝ)*c155 + (1/4:ℝ)*c156 + (1/4:ℝ)*c157 + (1/4:ℝ)*c158 + (1/4:ℝ)*c159 + (1/4:ℝ)*c160 + (1/4:ℝ)*c161 + (1/4:ℝ)*c162 + (1/4:ℝ)*c163 + (1/4:ℝ)*c164 + (1/4:ℝ)*c165 + (1/4:ℝ)*c166 + (1/4:ℝ)*c167 + (1/4:ℝ)*c168 + (1/4:ℝ)*c169 + (1/4:ℝ)*c170 + (1/4:ℝ)*c171 + (1/4:ℝ)*c172 + (1/4:ℝ)*c173 + (1/4:ℝ)*c174 + (1/4:ℝ)*c175 + (1/4:ℝ)*c176 + (1/4:ℝ)*c177 + (1/4:ℝ)*c178 + (1/4:ℝ)*c179 + (1/4:ℝ)*c180 + (1/4:ℝ)*c181 + (1/4:ℝ)*c182 + (1/4:ℝ)*c183 + (1/4:ℝ)*c184 + (1/4:ℝ)*c185 + (1/4:ℝ)*c186 + (1/4:ℝ)*c187 + (1/4:ℝ)*c188 + (1/4:ℝ)*c189 + (1/4:ℝ)*c190 + (1/4:ℝ)*c191 + (1/4:ℝ)*c192 + (1/4:ℝ)*c193 + (1/4:ℝ)*c194 + (1/4:ℝ)*c195 + (1/4:ℝ)*c196 + (1/4:ℝ)*c197 + (1/4:ℝ)*c198 + (1/4:ℝ)*c199 + (1/4:ℝ)*c200 + (1/4:ℝ)*c201 + (1/4:ℝ)*c202 + (1/4:ℝ)*c203 + (1/4:ℝ)*c204 + (1/4:ℝ)*c205
 have ep1 : (2/3:ℝ)*L3 zz + (1/3:ℝ)*L4 zz ≤ 43 := by
  dsimp only [L3, L4]
  linear_combination (2/3:ℝ)*(U 0) + (2/3:ℝ)*(U 1) + (2/3:ℝ)*(U 2) + (2/3:ℝ)*(U 3) + (2/3:ℝ)*(U 4) + (2/3:ℝ)*(U 5) + (1/3:ℝ)*(U 7) + (1/3:ℝ)*(U 8) + (1/3:ℝ)*(U 9) + (1/3:ℝ)*(U 10) + (1/3:ℝ)*(U 11) + (2/3:ℝ)*c11 + (1/3:ℝ)*(U 13) + (1/3:ℝ)*(U 14) + (1/3:ℝ)*(U 15) + (1/3:ℝ)*(U 16) + (2/3:ℝ)*c16 + (1/3:ℝ)*(U 18) + (1/3:ℝ)*(U 19) + (1/3:ℝ)*(U 20) + (2/3:ℝ)*c20 + (1/3:ℝ)*(U 22) + (2/3:ℝ)*(U 23) + (2/3:ℝ)*c23 + (2/3:ℝ)*(U 25) + (2/3:ℝ)*c25 + (2/3:ℝ)*c26 + (2/3:ℝ)*(U 28) + (2/3:ℝ)*(U 29) + (2/3:ℝ)*(U 30) + (2/3:ℝ)*(U 31) + (2/3:ℝ)*(U 32) + (2/3:ℝ)*c32 + (2/3:ℝ)*(U 34) + (2/3:ℝ)*(U 35) + (2/3:ℝ)*(U 36) + (2/3:ℝ)*(U 37) + (2/3:ℝ)*c37 + (2/3:ℝ)*(U 39) + (2/3:ℝ)*(U 40) + (2/3:ℝ)*(U 41) + (2/3:ℝ)*c41 + (2/3:ℝ)*(U 43) + (2/3:ℝ)*(U 44) + (2/3:ℝ)*c44 + (2/3:ℝ)*(U 46) + (2/3:ℝ)*c46 + (2/3:ℝ)*c47 + (2/3:ℝ)*c52 + (2/3:ℝ)*c56 + (2/3:ℝ)*c57 + (2/3:ℝ)*c58 + (2/3:ℝ)*c59 + (2/3:ℝ)*c60 + (2/3:ℝ)*c63 + (2/3:ℝ)*c65 + (2/3:ℝ)*c66 + (2/3:ℝ)*c69 + (2/3:ℝ)*c71 + (2/3:ℝ)*c72 + (2/3:ℝ)*c74 + (2/3:ℝ)*c75 + (2/3:ℝ)*c76 + (1/3:ℝ)*(U 84) + (1/3:ℝ)*(U 85) + (1/3:ℝ)*(U 86) + (1/3:ℝ)*(U 87) + (1/3:ℝ)*(U 88) + (1/3:ℝ)*c82 + (1/3:ℝ)*(U 90) + (1/3:ℝ)*(U 91) + (1/3:ℝ)*(U 92) + (1/3:ℝ)*(U 93) + (1/3:ℝ)*c87 + (1/3:ℝ)*(U 95) + (1/3:ℝ)*(U 96) + (1/3:ℝ)*(U 97) + (1/3:ℝ)*c91 + (1/3:ℝ)*(U 99) + (1/3:ℝ)*(U 100) + (1/3:ℝ)*c94 + (1/3:ℝ)*(U 102) + (1/3:ℝ)*c96 + (1/3:ℝ)*c97 + (1/3:ℝ)*c98 + (1/3:ℝ)*c99 + (1/3:ℝ)*c100 + (1/3:ℝ)*c101 + (1/3:ℝ)*c102 + (1/3:ℝ)*c103 + (1/3:ℝ)*c104 + (1/3:ℝ)*c105 + (1/3:ℝ)*c106 + (1/3:ℝ)*c107 + (1/3:ℝ)*c108 + (1/3:ℝ)*c109 + (1/3:ℝ)*c110 + (1/3:ℝ)*c111 + (1/3:ℝ)*c112 + (1/3:ℝ)*c113 + (1/3:ℝ)*c114 + (1/3:ℝ)*c115 + (1/3:ℝ)*c116 + (1/3:ℝ)*c117 + (1/3:ℝ)*c118 + (1/3:ℝ)*c119 + (1/3:ℝ)*c120 + (1/3:ℝ)*c121 + (1/3:ℝ)*c122 + (1/3:ℝ)*c123 + (1/3:ℝ)*c124 + (1/3:ℝ)*c125 + (1/3:ℝ)*c126 + (1/3:ℝ)*c127 + (1/3:ℝ)*c128 + (1/3:ℝ)*c129 + (1/3:ℝ)*c130 + (1/3:ℝ)*c131 + (1/3:ℝ)*c132 + (1/3:ℝ)*c133 + (1/3:ℝ)*c134 + (1/3:ℝ)*c135 + (1/3:ℝ)*c136 + (1/3:ℝ)*c137 + (1/3:ℝ)*c138 + (1/3:ℝ)*c139 + (1/3:ℝ)*c140 + (1/3:ℝ)*c141 + (1/3:ℝ)*c142 + (1/3:ℝ)*c143 + (1/3:ℝ)*c144 + (1/3:ℝ)*c145 + (1/3:ℝ)*c146 + (1/3:ℝ)*c147 + (1/3:ℝ)*c206 + (1/3:ℝ)*c207 + (1/3:ℝ)*c148 + (1/3:ℝ)*c149 + (1/3:ℝ)*c150 + (1/3:ℝ)*c151 + (1/3:ℝ)*c152 + (1/3:ℝ)*c153 + (1/3:ℝ)*c154 + (1/3:ℝ)*c155 + (1/3:ℝ)*c156 + (1/3:ℝ)*c157 + (1/3:ℝ)*c158 + (1/3:ℝ)*c159 + (1/3:ℝ)*c160 + (1/3:ℝ)*c163 + (1/3:ℝ)*c164 + (1/3:ℝ)*c165 + (1/3:ℝ)*c166 + (1/3:ℝ)*c167 + (1/3:ℝ)*c168 + (1/3:ℝ)*c169 + (1/3:ℝ)*c170 + (1/3:ℝ)*c171 + (1/3:ℝ)*c172 + (1/3:ℝ)*c173 + (1/3:ℝ)*c174 + (1/3:ℝ)*c175 + (1/3:ℝ)*c176 + (1/3:ℝ)*c177 + (1/3:ℝ)*c178 + (1/3:ℝ)*c179 + (1/3:ℝ)*c180 + (1/3:ℝ)*c181 + (1/3:ℝ)*c182 + (1/3:ℝ)*c184 + (1/3:ℝ)*c185 + (1/3:ℝ)*c187 + (1/3:ℝ)*c188 + (1/3:ℝ)*c190 + (1/3:ℝ)*c191 + (1/3:ℝ)*c192 + (1/3:ℝ)*c193 + (1/3:ℝ)*c194 + (1/3:ℝ)*c195 + (1/3:ℝ)*c196 + (1/3:ℝ)*c197 + (1/3:ℝ)*c198 + (1/3:ℝ)*c199 + (1/3:ℝ)*c200 + (1/3:ℝ)*c201 + (1/3:ℝ)*c202 + (1/3:ℝ)*c203 + (1/3:ℝ)*c204 + (1/3:ℝ)*c205
 have hleft : 0 ≤ (1:ℝ)/3-p := by linarith only [hi]
 have hright : 0 ≤ p-(1/4:ℝ) := by linarith only [lo]
 have h0 := mul_le_mul_of_nonneg_left ep0 hleft
 have h1 := mul_le_mul_of_nonneg_left ep1 hright
 linear_combination (12)*h0 + (12)*h1
private def polynomial_32_hi (p : ℝ) (lo : (1:ℝ)/4 ≤ p) (hi : p ≤ (1:ℝ)/3) :
  p ≤ 6*p^2*(1-p)^7 + 84*p^3*(1-p)^6 + 126*p^4*(1-p)^5 - (54 + (-33)*p)*p^3*(1-p)^5 + 106*p^5*(1-p)^4 + 84*p^6*(1-p)^3 + 36*p^7*(1-p)^2 + 9*p^8*(1-p) + p^9 := by
 have hl : 0 ≤ (12*p-3) := by linarith
 have hr : 0 ≤ (4-12*p) := by linarith
 have certificate : 6*p^2*(1-p)^7 + 84*p^3*(1-p)^6 + 126*p^4*(1-p)^5 - (54 + (-33)*p)*p^3*(1-p)^5 + 106*p^5*(1-p)^4 + 84*p^6*(1-p)^3 + 36*p^7*(1-p)^2 + 9*p^8*(1-p) + p^9 - p =
  (6177/262144:ℝ)*(12*p-3)^0*(4-12*p)^9 +
  (55841/196608:ℝ)*(12*p-3)^1*(4-12*p)^8 +
  (35267/24576:ℝ)*(12*p-3)^2*(4-12*p)^7 +
  (74977/18432:ℝ)*(12*p-3)^3*(4-12*p)^6 +
  (597805/82944:ℝ)*(12*p-3)^4*(4-12*p)^5 +
  (259201/31104:ℝ)*(12*p-3)^5*(4-12*p)^4 +
  (36833/5832:ℝ)*(12*p-3)^6*(4-12*p)^3 +
  (6637/2187:ℝ)*(12*p-3)^7*(4-12*p)^2 +
  (22067/26244:ℝ)*(12*p-3)^8*(4-12*p)^1 +
  (2018/19683:ℝ)*(12*p-3)^9*(4-12*p)^0 := by ring
 apply sub_nonneg.mp
 rw [certificate]
 positivity
private def case_10 (w : Fin 9 → ℝ) (p : ℝ)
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
  (e14 : p < w 4+w 8)
  (e15 : w 5+w 6 ≤ p)
  (e16 : p < w 5+w 7)
  (e17 : p < w 5+w 8)
  (e18 : p < w 6+w 7)
  (e19 : p < w 6+w 8)
  (e20 : p < w 7+w 8) :
  p ≤ ∑ x : Fin 9 → Bool, atom p x * (if p < sel w x then (1:ℝ) else 0) := by
 exact pair_tail10 w p hw lo hi e14 e16 e17 e18 e19 e20
private def case_12 (w : Fin 9 → ℝ) (p : ℝ)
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
  (e13 : p < w 4+w 7)
  (e14 : p < w 4+w 8)
  (e15 : w 5+w 6 ≤ p)
  (e16 : p < w 5+w 7)
  (e17 : p < w 5+w 8)
  (e18 : p < w 6+w 7)
  (e19 : p < w 6+w 8)
  (e20 : p < w 7+w 8) :
  p ≤ ∑ x : Fin 9 → Bool, atom p x * (if p < sel w x then (1:ℝ) else 0) := by
 exact pair_tail10 w p hw lo hi e14 e16 e17 e18 e19 e20
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
private def counts_17 :
  let g : Fin 21 → Bool := ![false,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,true,true,true,true]
  EC g = 6 ∧ FL g = 12 ∧ TC g = 1 := by
 change (0+0+0+0+0+0+0+0+0+0+1+0+0+0+1+0+0+1+1+1+1:ℝ) = 6 ∧
  (1+1+1+1+0+1+1+1+0+1+1+0+0+0+0+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 12 ∧
  (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+1:ℝ) = 1
 norm_num
private def case_17 (w : Fin 9 → ℝ) (p : ℝ)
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
  (e10 : p < w 3+w 8)
  (e11 : w 4+w 5 ≤ p)
  (e12 : w 4+w 6 ≤ p)
  (e13 : w 4+w 7 ≤ p)
  (e14 : p < w 4+w 8)
  (e15 : w 5+w 6 ≤ p)
  (e16 : w 5+w 7 ≤ p)
  (e17 : p < w 5+w 8)
  (e18 : p < w 6+w 7)
  (e19 : p < w 6+w 8)
  (e20 : p < w 7+w 8) :
  p ≤ ∑ x : Fin 9 → Bool, atom p x * (if p < sel w x then (1:ℝ) else 0) := by
 have hg : PG w p = ![false,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,true,true,true,true] := by
  simp [PG, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, not_lt.mpr e9, e10, not_lt.mpr e11, not_lt.mpr e12, not_lt.mpr e13, e14, not_lt.mpr e15, not_lt.mpr e16, e17, e18, e19, e20]
 have hloss := loss_bound_17_hi w p hw hs hi light mono iso lo e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20
 have lower := tail_lower w p (47 + (-11)*p) hw hs (by linarith) hi light iso hloss
 apply le_trans ?_ lower
 convert polynomial_17_hi p lo hi.le using 1 <;> norm_num [hg, counts_17.1, counts_17.2.1, counts_17.2.2] <;> rfl
private def case_18 (w : Fin 9 → ℝ) (p : ℝ)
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
  (e10 : p < w 3+w 8)
  (e11 : w 4+w 5 ≤ p)
  (e12 : w 4+w 6 ≤ p)
  (e13 : w 4+w 7 ≤ p)
  (e14 : p < w 4+w 8)
  (e15 : w 5+w 6 ≤ p)
  (e16 : p < w 5+w 7)
  (e17 : p < w 5+w 8)
  (e18 : p < w 6+w 7)
  (e19 : p < w 6+w 8)
  (e20 : p < w 7+w 8) :
  p ≤ ∑ x : Fin 9 → Bool, atom p x * (if p < sel w x then (1:ℝ) else 0) := by
 exact pair_tail10 w p hw lo hi e14 e16 e17 e18 e19 e20
private def case_20 (w : Fin 9 → ℝ) (p : ℝ)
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
  (e10 : p < w 3+w 8)
  (e11 : w 4+w 5 ≤ p)
  (e12 : w 4+w 6 ≤ p)
  (e13 : p < w 4+w 7)
  (e14 : p < w 4+w 8)
  (e15 : w 5+w 6 ≤ p)
  (e16 : p < w 5+w 7)
  (e17 : p < w 5+w 8)
  (e18 : p < w 6+w 7)
  (e19 : p < w 6+w 8)
  (e20 : p < w 7+w 8) :
  p ≤ ∑ x : Fin 9 → Bool, atom p x * (if p < sel w x then (1:ℝ) else 0) := by
 exact pair_tail10 w p hw lo hi e14 e16 e17 e18 e19 e20
private def case_24 (w : Fin 9 → ℝ) (p : ℝ)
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
  (e9 : p < w 3+w 7)
  (e10 : p < w 3+w 8)
  (e11 : w 4+w 5 ≤ p)
  (e12 : w 4+w 6 ≤ p)
  (e13 : p < w 4+w 7)
  (e14 : p < w 4+w 8)
  (e15 : w 5+w 6 ≤ p)
  (e16 : p < w 5+w 7)
  (e17 : p < w 5+w 8)
  (e18 : p < w 6+w 7)
  (e19 : p < w 6+w 8)
  (e20 : p < w 7+w 8) :
  p ≤ ∑ x : Fin 9 → Bool, atom p x * (if p < sel w x then (1:ℝ) else 0) := by
 exact pair_tail10 w p hw lo hi e14 e16 e17 e18 e19 e20
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 30000 in
private def counts_32 :
  let g : Fin 21 → Bool := ![false,false,false,false,false,true,false,false,false,false,true,false,false,false,true,false,false,true,false,true,true]
  EC g = 6 ∧ FL g = 20 ∧ TC g = 0 := by
 change (0+0+0+0+0+1+0+0+0+0+1+0+0+0+1+0+0+1+0+1+1:ℝ) = 6 ∧
  (1+1+1+1+0+1+1+1+0+1+1+0+1+0+0+1+1+1+0+1+1+0+1+0+0+1+1+0+1+0+0+1+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 20 ∧
  (0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0+0:ℝ) = 0
 norm_num
private def case_32 (w : Fin 9 → ℝ) (p : ℝ)
  (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
  (light : ∀ i, w i < p) (mono : Monotone w)
  (iso : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
  (e0 : w 2+w 3 ≤ p)
  (e1 : w 2+w 4 ≤ p)
  (e2 : w 2+w 5 ≤ p)
  (e3 : w 2+w 6 ≤ p)
  (e4 : w 2+w 7 ≤ p)
  (e5 : p < w 2+w 8)
  (e6 : w 3+w 4 ≤ p)
  (e7 : w 3+w 5 ≤ p)
  (e8 : w 3+w 6 ≤ p)
  (e9 : w 3+w 7 ≤ p)
  (e10 : p < w 3+w 8)
  (e11 : w 4+w 5 ≤ p)
  (e12 : w 4+w 6 ≤ p)
  (e13 : w 4+w 7 ≤ p)
  (e14 : p < w 4+w 8)
  (e15 : w 5+w 6 ≤ p)
  (e16 : w 5+w 7 ≤ p)
  (e17 : p < w 5+w 8)
  (e18 : w 6+w 7 ≤ p)
  (e19 : p < w 6+w 8)
  (e20 : p < w 7+w 8) :
  p ≤ ∑ x : Fin 9 → Bool, atom p x * (if p < sel w x then (1:ℝ) else 0) := by
 have hg : PG w p = ![false,false,false,false,false,true,false,false,false,false,true,false,false,false,true,false,false,true,false,true,true] := by
  simp [PG, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, not_lt.mpr e9, e10, not_lt.mpr e11, not_lt.mpr e12, not_lt.mpr e13, e14, not_lt.mpr e15, not_lt.mpr e16, e17, not_lt.mpr e18, e19, e20]
 have hloss := loss_bound_32_hi w p hw hs hi light mono iso lo e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20
 have lower := tail_lower w p (54 + (-33)*p) hw hs (by linarith) hi light iso hloss
 apply le_trans ?_ lower
 convert polynomial_32_hi p lo hi.le using 1 <;> norm_num [hg, counts_32.1, counts_32.2.1, counts_32.2.2] <;> rfl
private def case_33 (w : Fin 9 → ℝ) (p : ℝ)
  (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
  (light : ∀ i, w i < p) (mono : Monotone w)
  (iso : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
  (e0 : w 2+w 3 ≤ p)
  (e1 : w 2+w 4 ≤ p)
  (e2 : w 2+w 5 ≤ p)
  (e3 : w 2+w 6 ≤ p)
  (e4 : w 2+w 7 ≤ p)
  (e5 : p < w 2+w 8)
  (e6 : w 3+w 4 ≤ p)
  (e7 : w 3+w 5 ≤ p)
  (e8 : w 3+w 6 ≤ p)
  (e9 : w 3+w 7 ≤ p)
  (e10 : p < w 3+w 8)
  (e11 : w 4+w 5 ≤ p)
  (e12 : w 4+w 6 ≤ p)
  (e13 : w 4+w 7 ≤ p)
  (e14 : p < w 4+w 8)
  (e15 : w 5+w 6 ≤ p)
  (e16 : w 5+w 7 ≤ p)
  (e17 : p < w 5+w 8)
  (e18 : p < w 6+w 7)
  (e19 : p < w 6+w 8)
  (e20 : p < w 7+w 8) :
  p ≤ ∑ x : Fin 9 → Bool, atom p x * (if p < sel w x then (1:ℝ) else 0) := by
 exact pair_tail33 w p hw lo hi e5 e10 e14 e17 e18 e19 e20
private def case_34 (w : Fin 9 → ℝ) (p : ℝ)
  (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
  (light : ∀ i, w i < p) (mono : Monotone w)
  (iso : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
  (e0 : w 2+w 3 ≤ p)
  (e1 : w 2+w 4 ≤ p)
  (e2 : w 2+w 5 ≤ p)
  (e3 : w 2+w 6 ≤ p)
  (e4 : w 2+w 7 ≤ p)
  (e5 : p < w 2+w 8)
  (e6 : w 3+w 4 ≤ p)
  (e7 : w 3+w 5 ≤ p)
  (e8 : w 3+w 6 ≤ p)
  (e9 : w 3+w 7 ≤ p)
  (e10 : p < w 3+w 8)
  (e11 : w 4+w 5 ≤ p)
  (e12 : w 4+w 6 ≤ p)
  (e13 : w 4+w 7 ≤ p)
  (e14 : p < w 4+w 8)
  (e15 : w 5+w 6 ≤ p)
  (e16 : p < w 5+w 7)
  (e17 : p < w 5+w 8)
  (e18 : p < w 6+w 7)
  (e19 : p < w 6+w 8)
  (e20 : p < w 7+w 8) :
  p ≤ ∑ x : Fin 9 → Bool, atom p x * (if p < sel w x then (1:ℝ) else 0) := by
 exact pair_tail10 w p hw lo hi e14 e16 e17 e18 e19 e20
private def case_36 (w : Fin 9 → ℝ) (p : ℝ)
  (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
  (light : ∀ i, w i < p) (mono : Monotone w)
  (iso : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
  (e0 : w 2+w 3 ≤ p)
  (e1 : w 2+w 4 ≤ p)
  (e2 : w 2+w 5 ≤ p)
  (e3 : w 2+w 6 ≤ p)
  (e4 : w 2+w 7 ≤ p)
  (e5 : p < w 2+w 8)
  (e6 : w 3+w 4 ≤ p)
  (e7 : w 3+w 5 ≤ p)
  (e8 : w 3+w 6 ≤ p)
  (e9 : w 3+w 7 ≤ p)
  (e10 : p < w 3+w 8)
  (e11 : w 4+w 5 ≤ p)
  (e12 : w 4+w 6 ≤ p)
  (e13 : p < w 4+w 7)
  (e14 : p < w 4+w 8)
  (e15 : w 5+w 6 ≤ p)
  (e16 : p < w 5+w 7)
  (e17 : p < w 5+w 8)
  (e18 : p < w 6+w 7)
  (e19 : p < w 6+w 8)
  (e20 : p < w 7+w 8) :
  p ≤ ∑ x : Fin 9 → Bool, atom p x * (if p < sel w x then (1:ℝ) else 0) := by
 exact pair_tail10 w p hw lo hi e14 e16 e17 e18 e19 e20
private def case_40 (w : Fin 9 → ℝ) (p : ℝ)
  (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
  (light : ∀ i, w i < p) (mono : Monotone w)
  (iso : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
  (e0 : w 2+w 3 ≤ p)
  (e1 : w 2+w 4 ≤ p)
  (e2 : w 2+w 5 ≤ p)
  (e3 : w 2+w 6 ≤ p)
  (e4 : w 2+w 7 ≤ p)
  (e5 : p < w 2+w 8)
  (e6 : w 3+w 4 ≤ p)
  (e7 : w 3+w 5 ≤ p)
  (e8 : w 3+w 6 ≤ p)
  (e9 : p < w 3+w 7)
  (e10 : p < w 3+w 8)
  (e11 : w 4+w 5 ≤ p)
  (e12 : w 4+w 6 ≤ p)
  (e13 : p < w 4+w 7)
  (e14 : p < w 4+w 8)
  (e15 : w 5+w 6 ≤ p)
  (e16 : p < w 5+w 7)
  (e17 : p < w 5+w 8)
  (e18 : p < w 6+w 7)
  (e19 : p < w 6+w 8)
  (e20 : p < w 7+w 8) :
  p ≤ ∑ x : Fin 9 → Bool, atom p x * (if p < sel w x then (1:ℝ) else 0) := by
 exact pair_tail10 w p hw lo hi e14 e16 e17 e18 e19 e20
private def case_48 (w : Fin 9 → ℝ) (p : ℝ)
  (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
  (light : ∀ i, w i < p) (mono : Monotone w)
  (iso : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
  (e0 : w 2+w 3 ≤ p)
  (e1 : w 2+w 4 ≤ p)
  (e2 : w 2+w 5 ≤ p)
  (e3 : w 2+w 6 ≤ p)
  (e4 : p < w 2+w 7)
  (e5 : p < w 2+w 8)
  (e6 : w 3+w 4 ≤ p)
  (e7 : w 3+w 5 ≤ p)
  (e8 : w 3+w 6 ≤ p)
  (e9 : p < w 3+w 7)
  (e10 : p < w 3+w 8)
  (e11 : w 4+w 5 ≤ p)
  (e12 : w 4+w 6 ≤ p)
  (e13 : p < w 4+w 7)
  (e14 : p < w 4+w 8)
  (e15 : w 5+w 6 ≤ p)
  (e16 : p < w 5+w 7)
  (e17 : p < w 5+w 8)
  (e18 : p < w 6+w 7)
  (e19 : p < w 6+w 8)
  (e20 : p < w 7+w 8) :
  p ≤ ∑ x : Fin 9 → Bool, atom p x * (if p < sel w x then (1:ℝ) else 0) := by
 exact pair_tail10 w p hw lo hi e14 e16 e17 e18 e19 e20
set_option maxHeartbeats 6000000 in
private def ordered_tail (w : Fin 9 → ℝ) (p : ℝ)
  (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (lo : 1/4 ≤ p) (hi : p < 1/3)
  (light : ∀ i, w i < p) (mono : Monotone w)
  (iso : ∀ j, w 0+w j ≤ p ∧ w 1+w j ≤ p)
  (region : 5 < EC (PG w p)) :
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
        exact case_48 w p hw hs lo hi light mono iso e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20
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
        exact case_40 w p hw hs lo hi light mono iso e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20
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
        exact case_36 w p hw hs lo hi light mono iso e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20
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
        exact case_34 w p hw hs lo hi light mono iso e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20
      ·
       have e15 : w 5+w 6 ≤ p := by
        linarith only [h4, mono (show (6:Fin 9) ≤ 7 by decide)]
       have e16 : w 5+w 7 ≤ p := by
        linarith only [h4, mono (show (7:Fin 9) ≤ 7 by decide)]
       by_cases h5 : p < w 6+w 7
       ·
        have e18 : p < w 6+w 7 := by
         linarith only [h5, mono (show (6:Fin 9) ≤ 6 by decide)]
        exact case_33 w p hw hs lo hi light mono iso e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20
       ·
        have e18 : w 6+w 7 ≤ p := by
         linarith only [h5, mono (show (7:Fin 9) ≤ 7 by decide)]
        exact case_32 w p hw hs lo hi light mono iso e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20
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
        exact case_24 w p hw hs lo hi light mono iso e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20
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
        exact case_20 w p hw hs lo hi light mono iso e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20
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
        exact case_18 w p hw hs lo hi light mono iso e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20
      ·
       have e15 : w 5+w 6 ≤ p := by
        linarith only [h4, mono (show (6:Fin 9) ≤ 7 by decide)]
       have e16 : w 5+w 7 ≤ p := by
        linarith only [h4, mono (show (7:Fin 9) ≤ 7 by decide)]
       by_cases h5 : p < w 6+w 7
       ·
        have e18 : p < w 6+w 7 := by
         linarith only [h5, mono (show (6:Fin 9) ≤ 6 by decide)]
        exact case_17 w p hw hs lo hi light mono iso e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20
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
        exact case_12 w p hw hs lo hi light mono iso e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20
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
        exact case_10 w p hw hs lo hi light mono iso e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20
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
        exfalso
        simp [EC, PG, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, not_lt.mpr e9, not_lt.mpr e10, not_lt.mpr e11, not_lt.mpr e12, not_lt.mpr e13, not_lt.mpr e14, not_lt.mpr e15, not_lt.mpr e16, not_lt.mpr e17, not_lt.mpr e18, not_lt.mpr e19, e20] at region <;> norm_num at region
       ·
        have e20 : w 7+w 8 ≤ p := by
         linarith only [h5, mono (show (8:Fin 9) ≤ 8 by decide)]
        exfalso
        simp [EC, PG, not_lt.mpr e0, not_lt.mpr e1, not_lt.mpr e2, not_lt.mpr e3, not_lt.mpr e4, not_lt.mpr e5, not_lt.mpr e6, not_lt.mpr e7, not_lt.mpr e8, not_lt.mpr e9, not_lt.mpr e10, not_lt.mpr e11, not_lt.mpr e12, not_lt.mpr e13, not_lt.mpr e14, not_lt.mpr e15, not_lt.mpr e16, not_lt.mpr e17, not_lt.mpr e18, not_lt.mpr e19, not_lt.mpr e20] at region <;> norm_num at region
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
theorem OMA.solution : OMA.R_arxiv_2606_30287_R2_H2_R8.H3 := by
 intro w p hw hs lo hi light partners mono
 dsimp only
 intro region
 have iso := BernoulliNine.sorted_isolates w p hs hi light partners mono
 apply BernoulliNine.ordered_tail w p hw hs lo hi light mono iso
 rw [BernoulliNine.edge_count w p iso]
 exact_mod_cast region
