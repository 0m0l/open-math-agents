import OMAReductions.R_oeis_a228430_R1

/-!
Existence of both Sun representations for every n > 300 is checked outright
for 301 ≤ n ≤ 320 by exhibiting explicit summands. The remaining work uses
the computational bound 1500 named in the statement comments: the finite
mid-range 321 ≤ n ≤ 1500, and the open tail n > 1500.
-/

namespace OMA.R_oeis_a228430_R1_H2_R1

/-- Both representations exist for 321 ≤ n ≤ 1500. -/
def H1 : Prop :=
  (∀ n : ℕ, 321 ≤ n → n ≤ 1500 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 4 + y * (y + 1) / 2).Prime) ∧
  ∀ n : ℕ, 321 ≤ n → n ≤ 1500 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 3 + y * (y + 1) / 2).Prime

/-- Both representations exist for n > 1500. -/
def H2 : Prop :=
  (∀ n : ℕ, 1500 < n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 4 + y * (y + 1) / 2).Prime) ∧
  ∀ n : ℕ, 1500 < n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ 3 + y * (y + 1) / 2).Prime

lemma quartic_301 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 301 ∧ (x ^ 4 + y * (y + 1) / 2).Prime :=
  ⟨9, 292, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_302 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 302 ∧ (x ^ 4 + y * (y + 1) / 2).Prime :=
  ⟨7, 295, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_303 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 303 ∧ (x ^ 4 + y * (y + 1) / 2).Prime :=
  ⟨31, 272, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_304 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 304 ∧ (x ^ 4 + y * (y + 1) / 2).Prime :=
  ⟨9, 295, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_305 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 305 ∧ (x ^ 4 + y * (y + 1) / 2).Prime :=
  ⟨4, 301, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_306 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 306 ∧ (x ^ 4 + y * (y + 1) / 2).Prime :=
  ⟨7, 299, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_307 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 307 ∧ (x ^ 4 + y * (y + 1) / 2).Prime :=
  ⟨2, 305, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_308 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 308 ∧ (x ^ 4 + y * (y + 1) / 2).Prime :=
  ⟨1, 307, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_309 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 309 ∧ (x ^ 4 + y * (y + 1) / 2).Prime :=
  ⟨8, 301, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_310 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 310 ∧ (x ^ 4 + y * (y + 1) / 2).Prime :=
  ⟨12, 298, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_311 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 311 ∧ (x ^ 4 + y * (y + 1) / 2).Prime :=
  ⟨2, 309, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_312 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 312 ∧ (x ^ 4 + y * (y + 1) / 2).Prime :=
  ⟨2, 310, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_313 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 313 ∧ (x ^ 4 + y * (y + 1) / 2).Prime :=
  ⟨16, 297, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_314 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 314 ∧ (x ^ 4 + y * (y + 1) / 2).Prime :=
  ⟨19, 295, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_315 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 315 ∧ (x ^ 4 + y * (y + 1) / 2).Prime :=
  ⟨2, 313, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_316 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 316 ∧ (x ^ 4 + y * (y + 1) / 2).Prime :=
  ⟨21, 295, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_317 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 317 ∧ (x ^ 4 + y * (y + 1) / 2).Prime :=
  ⟨1, 316, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_318 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 318 ∧ (x ^ 4 + y * (y + 1) / 2).Prime :=
  ⟨4, 314, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_319 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 319 ∧ (x ^ 4 + y * (y + 1) / 2).Prime :=
  ⟨7, 312, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma quartic_320 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 320 ∧ (x ^ 4 + y * (y + 1) / 2).Prime :=
  ⟨22, 298, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_301 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 301 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨12, 289, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_302 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 302 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨16, 286, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_303 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 303 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨10, 293, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_304 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 304 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨9, 295, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_305 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 305 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨116, 189, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_306 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 306 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨4, 302, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_307 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 307 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨6, 301, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_308 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 308 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨1, 307, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_309 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 309 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨13, 296, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_310 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 310 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨7, 303, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_311 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 311 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨2, 309, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_312 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 312 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨58, 254, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_313 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 313 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨5, 308, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_314 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 314 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨11, 303, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_315 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 315 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨22, 293, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_316 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 316 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨2, 314, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_317 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 317 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨1, 316, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_318 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 318 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨7, 311, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_319 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 319 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨2, 317, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma cubic_320 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 320 ∧ (x ^ 3 + y * (y + 1) / 2).Prime :=
  ⟨17, 303, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem main : H1 → H2 → OMA.R_oeis_a228430_R1.H2 := by
  intro h1 h2
  constructor
  · intro n hn
    by_cases h320 : n ≤ 320
    · have : n = 301 ∨ n = 302 ∨ n = 303 ∨ n = 304 ∨ n = 305 ∨ n = 306 ∨ n = 307 ∨ n = 308 ∨ n = 309 ∨ n = 310 ∨ n = 311 ∨ n = 312 ∨ n = 313 ∨ n = 314 ∨ n = 315 ∨ n = 316 ∨ n = 317 ∨ n = 318 ∨ n = 319 ∨ n = 320 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact quartic_301
      · exact quartic_302
      · exact quartic_303
      · exact quartic_304
      · exact quartic_305
      · exact quartic_306
      · exact quartic_307
      · exact quartic_308
      · exact quartic_309
      · exact quartic_310
      · exact quartic_311
      · exact quartic_312
      · exact quartic_313
      · exact quartic_314
      · exact quartic_315
      · exact quartic_316
      · exact quartic_317
      · exact quartic_318
      · exact quartic_319
      · exact quartic_320
    · have h321 : 321 ≤ n := by omega
      by_cases h1500 : n ≤ 1500
      · exact h1.1 n h321 h1500
      · exact h2.1 n (by omega)
  · intro n hn
    by_cases h320 : n ≤ 320
    · have : n = 301 ∨ n = 302 ∨ n = 303 ∨ n = 304 ∨ n = 305 ∨ n = 306 ∨ n = 307 ∨ n = 308 ∨ n = 309 ∨ n = 310 ∨ n = 311 ∨ n = 312 ∨ n = 313 ∨ n = 314 ∨ n = 315 ∨ n = 316 ∨ n = 317 ∨ n = 318 ∨ n = 319 ∨ n = 320 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact cubic_301
      · exact cubic_302
      · exact cubic_303
      · exact cubic_304
      · exact cubic_305
      · exact cubic_306
      · exact cubic_307
      · exact cubic_308
      · exact cubic_309
      · exact cubic_310
      · exact cubic_311
      · exact cubic_312
      · exact cubic_313
      · exact cubic_314
      · exact cubic_315
      · exact cubic_316
      · exact cubic_317
      · exact cubic_318
      · exact cubic_319
      · exact cubic_320
    · have h321 : 321 ≤ n := by omega
      by_cases h1500 : n ≤ 1500
      · exact h1.2 n h321 h1500
      · exact h2.2 n (by omega)

end OMA.R_oeis_a228430_R1_H2_R1
