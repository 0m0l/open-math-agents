import OMAReductions.R_oeis_a401145_R1_H1_R1_H2_R1

-- Credit: @vavo

private theorem pair_case (n a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hd : a ≠ b)
    (hs : a + b = n) (hp : Nat.Prime (n + a*b)) :
    ∃ s : Finset ℕ, (∀ x ∈ s, 0 < x) ∧ ∑ x ∈ s, x = n ∧ Nat.Prime (n + ∏ x ∈ s, x) := by
  refine ⟨{a,b}, ?_, ?_, ?_⟩
  · simp [ha,hb]
  · simpa [hd] using hs
  · simpa [hd] using hp

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_oeis_a401145_R1_H1_R1_H2_R1.H1 := by
  intro n hl hu _ hm
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 4*k+3 := ⟨n/4, by omega⟩
  have h : k ≤ 75 := by omega
  subst n
  clear hl hu hm
  interval_cases k
  · exact pair_case 3 1 2 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 7 1 6 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 11 2 9 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 15 1 14 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 19 1 18 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 23 3 20 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 27 1 26 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 31 1 30 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 35 2 33 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 39 2 37 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 43 3 40 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 47 2 45 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 51 1 50 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 55 1 54 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 59 2 57 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 63 5 58 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 67 2 65 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 71 5 66 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 75 1 74 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 79 1 78 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 83 8 75 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 87 1 86 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 91 1 90 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 95 2 93 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 99 1 98 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 103 4 99 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 107 2 105 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 111 5 106 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 115 1 114 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 119 2 117 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 123 4 119 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 127 3 124 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 131 2 129 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 135 1 134 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 139 1 138 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 143 3 140 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 147 1 146 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 151 2 149 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 155 2 153 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 159 1 158 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 163 3 160 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 167 3 164 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 171 2 169 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 175 1 174 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 179 5 174 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 183 8 175 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 187 1 186 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 191 2 189 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 195 1 194 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 199 1 198 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 203 5 198 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 207 2 205 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 211 1 210 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 215 2 213 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 219 2 217 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 223 3 220 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 227 2 225 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 231 1 230 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 235 2 233 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 239 3 236 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 243 5 238 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 247 6 241 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 251 5 246 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 255 1 254 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 259 2 257 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 263 5 258 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 267 2 265 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 271 1 270 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 275 2 273 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 279 1 278 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 283 3 280 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 287 2 285 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 291 4 287 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 295 2 293 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 299 3 296 (by decide) (by decide) (by decide) rfl (by norm_num)
  · exact pair_case 303 4 299 (by decide) (by decide) (by decide) rfl (by norm_num)
