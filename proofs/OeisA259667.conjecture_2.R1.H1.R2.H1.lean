import OMAReductions.R_OeisA259667_conjecture_2_R1_H1_R2
import Mathlib
/-! `4^81 ≡ 1 (mod 3^5)`, `4^243 ≡ 1 (mod 3^6)`; a `2` in the explicit tail is a ternary digit. -/
lemma OMA.P89A259667.digit (i : ℕ) : ∀ x : ℕ, 0 < x / 3 ^ i → x / 3 ^ i % 3 ∈ Nat.digits 3 x := by
  induction i with
  | zero =>
    intro x hx
    simp only [pow_zero, Nat.div_one] at hx ⊢
    rw [Nat.digits_def' (by norm_num) hx]
    exact List.mem_cons_self ..
  | succ i ih =>
    intro x hx
    have e : x / 3 ^ (i + 1) = x / 3 / 3 ^ i := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [e] at hx ⊢
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h; simp at hx
      · exact h
    rw [Nat.digits_def' (by norm_num) hx0]
    exact List.mem_cons_of_mem _ (ih (x / 3) hx)

lemma OMA.P89A259667.period (P M q r : ℕ) (h : 4 ^ P % M = 1) : 4 ^ (P * q + r) % M = 4 ^ r % M := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show P * (q + 1) + r = (P * q + r) + P by ring, pow_add, Nat.mul_mod, h, mul_one, Nat.mod_mod, ih]


lemma big243 (j : ℕ) (hj : 3^15 ≤ j) : 243 ≤ 4 ^ j :=
  le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))

lemma hmod81 {j : ℕ} (r : ℕ) (h : j % 81 = r) (v : ℕ)
    (hv : 4 ^ r % 243 = v := by decide +kernel) : 4 ^ j % 243 = v := by
  rw [show j = 81 * (j / 81) + r by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
  exact hv

lemma tail (x i d : ℕ) (hd : d = 3 ^ i)
    (hval : x / d % 3 = 2 := by omega)
    (hpos : 0 < x / d := by omega) : 2 ∈ Nat.digits 3 x := by
  subst hd
  have := OMA.P89A259667.digit i x hpos
  rwa [hval] at this


theorem OMA.solution : OMA.R_OeisA259667_conjecture_2_R1_H1_R2.H1 := by
  intro j hj _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hbig := big243 j hj
    have ht := hmod81 2 h 16
    generalize 4 ^ j = x at ht hbig
    exact tail x 1 3 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 3 h 64
    generalize 4 ^ j = x at ht hbig
    exact tail x 3 27 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 5 h 52
    generalize 4 ^ j = x at ht hbig
    exact tail x 1 3 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 6 h 208
    generalize 4 ^ j = x at ht hbig
    exact tail x 2 9 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 7 h 103
    generalize 4 ^ j = x at ht hbig
    exact tail x 2 9 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 8 h 169
    generalize 4 ^ j = x at ht hbig
    exact tail x 1 3 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 9 h 190
    generalize 4 ^ j = x at ht hbig
    exact tail x 4 81 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 11 h 124
    generalize 4 ^ j = x at ht hbig
    exact tail x 1 3 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 14 h 160
    generalize 4 ^ j = x at ht hbig
    exact tail x 1 3 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 15 h 154
    generalize 4 ^ j = x at ht hbig
    exact tail x 2 9 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 16 h 130
    generalize 4 ^ j = x at ht hbig
    exact tail x 2 9 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 17 h 34
    generalize 4 ^ j = x at ht hbig
    exact tail x 1 3 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 18 h 136
    generalize 4 ^ j = x at ht hbig
    exact tail x 3 27 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 19 h 58
    generalize 4 ^ j = x at ht hbig
    exact tail x 3 27 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 20 h 232
    generalize 4 ^ j = x at ht hbig
    exact tail x 1 3 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 21 h 199
    generalize 4 ^ j = x at ht hbig
    exact tail x 4 81 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 22 h 67
    generalize 4 ^ j = x at ht hbig
    exact tail x 3 27 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 23 h 25
    generalize 4 ^ j = x at ht hbig
    exact tail x 1 3 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 24 h 100
    generalize 4 ^ j = x at ht hbig
    exact tail x 2 9 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 25 h 157
    generalize 4 ^ j = x at ht hbig
    exact tail x 2 9 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 26 h 142
    generalize 4 ^ j = x at ht hbig
    exact tail x 1 3 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 29 h 97
    generalize 4 ^ j = x at ht hbig
    exact tail x 1 3 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 30 h 145
    generalize 4 ^ j = x at ht hbig
    exact tail x 3 27 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 32 h 133
    generalize 4 ^ j = x at ht hbig
    exact tail x 1 3 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 33 h 46
    generalize 4 ^ j = x at ht hbig
    exact tail x 2 9 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 34 h 184
    generalize 4 ^ j = x at ht hbig
    exact tail x 2 9 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 35 h 7
    generalize 4 ^ j = x at ht hbig
    exact tail x 1 3 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 38 h 205
    generalize 4 ^ j = x at ht hbig
    exact tail x 1 3 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 41 h 241
    generalize 4 ^ j = x at ht hbig
    exact tail x 1 3 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 42 h 235
    generalize 4 ^ j = x at ht hbig
    exact tail x 2 9 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 43 h 211
    generalize 4 ^ j = x at ht hbig
    exact tail x 2 9 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 44 h 115
    generalize 4 ^ j = x at ht hbig
    exact tail x 1 3 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 45 h 217
    generalize 4 ^ j = x at ht hbig
    exact tail x 3 27 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 46 h 139
    generalize 4 ^ j = x at ht hbig
    exact tail x 3 27 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 47 h 70
    generalize 4 ^ j = x at ht hbig
    exact tail x 1 3 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 49 h 148
    generalize 4 ^ j = x at ht hbig
    exact tail x 3 27 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 50 h 106
    generalize 4 ^ j = x at ht hbig
    exact tail x 1 3 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 51 h 181
    generalize 4 ^ j = x at ht hbig
    exact tail x 2 9 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 52 h 238
    generalize 4 ^ j = x at ht hbig
    exact tail x 2 9 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 53 h 223
    generalize 4 ^ j = x at ht hbig
    exact tail x 1 3 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 54 h 163
    generalize 4 ^ j = x at ht hbig
    exact tail x 4 81 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 55 h 166
    generalize 4 ^ j = x at ht hbig
    exact tail x 4 81 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 56 h 178
    generalize 4 ^ j = x at ht hbig
    exact tail x 1 3 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 57 h 226
    generalize 4 ^ j = x at ht hbig
    exact tail x 3 27 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 58 h 175
    generalize 4 ^ j = x at ht hbig
    exact tail x 4 81 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 59 h 214
    generalize 4 ^ j = x at ht hbig
    exact tail x 1 3 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 60 h 127
    generalize 4 ^ j = x at ht hbig
    exact tail x 2 9 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 61 h 22
    generalize 4 ^ j = x at ht hbig
    exact tail x 2 9 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 62 h 88
    generalize 4 ^ j = x at ht hbig
    exact tail x 1 3 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 64 h 193
    generalize 4 ^ j = x at ht hbig
    exact tail x 4 81 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 65 h 43
    generalize 4 ^ j = x at ht hbig
    exact tail x 1 3 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 66 h 172
    generalize 4 ^ j = x at ht hbig
    exact tail x 4 81 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 67 h 202
    generalize 4 ^ j = x at ht hbig
    exact tail x 4 81 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 68 h 79
    generalize 4 ^ j = x at ht hbig
    exact tail x 1 3 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 69 h 73
    generalize 4 ^ j = x at ht hbig
    exact tail x 2 9 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 70 h 49
    generalize 4 ^ j = x at ht hbig
    exact tail x 2 9 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 71 h 196
    generalize 4 ^ j = x at ht hbig
    exact tail x 1 3 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 72 h 55
    generalize 4 ^ j = x at ht hbig
    exact tail x 3 27 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 73 h 220
    generalize 4 ^ j = x at ht hbig
    exact tail x 3 27 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 74 h 151
    generalize 4 ^ j = x at ht hbig
    exact tail x 1 3 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 76 h 229
    generalize 4 ^ j = x at ht hbig
    exact tail x 3 27 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 77 h 187
    generalize 4 ^ j = x at ht hbig
    exact tail x 1 3 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 78 h 19
    generalize 4 ^ j = x at ht hbig
    exact tail x 2 9 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 79 h 76
    generalize 4 ^ j = x at ht hbig
    exact tail x 2 9 (by norm_num)
  · have hbig := big243 j hj
    have ht := hmod81 80 h 61
    generalize 4 ^ j = x at ht hbig
    exact tail x 1 3 (by norm_num)
