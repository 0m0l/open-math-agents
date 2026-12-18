import OMAReductions.R_oeis_a157996_R1
import Mathlib

/-
  Every prime q with 17 ≤ q ≤ 400 is 1 + p₁ + p₂ for primes p₁, p₂ with p₁ + 2 < p₂.
  The leftover is the same claim for every prime q > 400.
-/

namespace OMA.R_oeis_a157996_R1_H1_R1

private theorem exists_17 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 17 = 1 + p₁ + p₂ :=
  ⟨3, 13, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_19 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 19 = 1 + p₁ + p₂ :=
  ⟨5, 13, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_23 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 23 = 1 + p₁ + p₂ :=
  ⟨3, 19, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_29 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 29 = 1 + p₁ + p₂ :=
  ⟨5, 23, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_31 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 31 = 1 + p₁ + p₂ :=
  ⟨7, 23, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_37 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 37 = 1 + p₁ + p₂ :=
  ⟨5, 31, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_41 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 41 = 1 + p₁ + p₂ :=
  ⟨3, 37, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_43 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 43 = 1 + p₁ + p₂ :=
  ⟨5, 37, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_47 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 47 = 1 + p₁ + p₂ :=
  ⟨3, 43, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_53 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 53 = 1 + p₁ + p₂ :=
  ⟨5, 47, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_59 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 59 = 1 + p₁ + p₂ :=
  ⟨5, 53, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_61 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 61 = 1 + p₁ + p₂ :=
  ⟨7, 53, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_67 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 67 = 1 + p₁ + p₂ :=
  ⟨5, 61, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_71 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 71 = 1 + p₁ + p₂ :=
  ⟨3, 67, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_73 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 73 = 1 + p₁ + p₂ :=
  ⟨5, 67, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_79 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 79 = 1 + p₁ + p₂ :=
  ⟨5, 73, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_83 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 83 = 1 + p₁ + p₂ :=
  ⟨3, 79, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_89 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 89 = 1 + p₁ + p₂ :=
  ⟨5, 83, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_97 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 97 = 1 + p₁ + p₂ :=
  ⟨7, 89, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_101 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 101 = 1 + p₁ + p₂ :=
  ⟨3, 97, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_103 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 103 = 1 + p₁ + p₂ :=
  ⟨5, 97, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_107 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 107 = 1 + p₁ + p₂ :=
  ⟨3, 103, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_109 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 109 = 1 + p₁ + p₂ :=
  ⟨5, 103, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_113 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 113 = 1 + p₁ + p₂ :=
  ⟨3, 109, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_127 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 127 = 1 + p₁ + p₂ :=
  ⟨13, 113, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_131 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 131 = 1 + p₁ + p₂ :=
  ⟨3, 127, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_137 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 137 = 1 + p₁ + p₂ :=
  ⟨5, 131, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_139 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 139 = 1 + p₁ + p₂ :=
  ⟨7, 131, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_149 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 149 = 1 + p₁ + p₂ :=
  ⟨11, 137, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_151 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 151 = 1 + p₁ + p₂ :=
  ⟨11, 139, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_157 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 157 = 1 + p₁ + p₂ :=
  ⟨5, 151, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_163 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 163 = 1 + p₁ + p₂ :=
  ⟨5, 157, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_167 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 167 = 1 + p₁ + p₂ :=
  ⟨3, 163, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_173 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 173 = 1 + p₁ + p₂ :=
  ⟨5, 167, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_179 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 179 = 1 + p₁ + p₂ :=
  ⟨5, 173, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_181 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 181 = 1 + p₁ + p₂ :=
  ⟨7, 173, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_191 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 191 = 1 + p₁ + p₂ :=
  ⟨11, 179, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_193 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 193 = 1 + p₁ + p₂ :=
  ⟨11, 181, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_197 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 197 = 1 + p₁ + p₂ :=
  ⟨3, 193, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_199 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 199 = 1 + p₁ + p₂ :=
  ⟨5, 193, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_211 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 211 = 1 + p₁ + p₂ :=
  ⟨11, 199, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_223 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 223 = 1 + p₁ + p₂ :=
  ⟨11, 211, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_227 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 227 = 1 + p₁ + p₂ :=
  ⟨3, 223, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_229 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 229 = 1 + p₁ + p₂ :=
  ⟨5, 223, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_233 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 233 = 1 + p₁ + p₂ :=
  ⟨3, 229, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_239 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 239 = 1 + p₁ + p₂ :=
  ⟨5, 233, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_241 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 241 = 1 + p₁ + p₂ :=
  ⟨7, 233, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_251 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 251 = 1 + p₁ + p₂ :=
  ⟨11, 239, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_257 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 257 = 1 + p₁ + p₂ :=
  ⟨5, 251, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_263 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 263 = 1 + p₁ + p₂ :=
  ⟨5, 257, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_269 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 269 = 1 + p₁ + p₂ :=
  ⟨5, 263, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_271 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 271 = 1 + p₁ + p₂ :=
  ⟨7, 263, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_277 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 277 = 1 + p₁ + p₂ :=
  ⟨5, 271, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_281 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 281 = 1 + p₁ + p₂ :=
  ⟨3, 277, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_283 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 283 = 1 + p₁ + p₂ :=
  ⟨5, 277, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_293 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 293 = 1 + p₁ + p₂ :=
  ⟨11, 281, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_307 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 307 = 1 + p₁ + p₂ :=
  ⟨13, 293, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_311 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 311 = 1 + p₁ + p₂ :=
  ⟨3, 307, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_313 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 313 = 1 + p₁ + p₂ :=
  ⟨5, 307, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_317 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 317 = 1 + p₁ + p₂ :=
  ⟨3, 313, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_331 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 331 = 1 + p₁ + p₂ :=
  ⟨13, 317, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_337 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 337 = 1 + p₁ + p₂ :=
  ⟨5, 331, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_347 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 347 = 1 + p₁ + p₂ :=
  ⟨29, 317, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_349 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 349 = 1 + p₁ + p₂ :=
  ⟨11, 337, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_353 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 353 = 1 + p₁ + p₂ :=
  ⟨3, 349, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_359 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 359 = 1 + p₁ + p₂ :=
  ⟨5, 353, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_367 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 367 = 1 + p₁ + p₂ :=
  ⟨7, 359, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_373 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 373 = 1 + p₁ + p₂ :=
  ⟨5, 367, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_379 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 379 = 1 + p₁ + p₂ :=
  ⟨5, 373, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_383 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 383 = 1 + p₁ + p₂ :=
  ⟨3, 379, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_389 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 389 = 1 + p₁ + p₂ :=
  ⟨5, 383, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_397 : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 397 = 1 + p₁ + p₂ :=
  ⟨7, 389, by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_block_17_36 (q : ℕ) (hq : q.Prime) (hlo : 17 ≤ q) (hhi : q ≤ 36) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
  · exact exists_17
  · exact absurd hq (by norm_num)
  · exact exists_19
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_23
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_29
  · exact absurd hq (by norm_num)
  · exact exists_31
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
private theorem exists_block_37_56 (q : ℕ) (hq : q.Prime) (hlo : 37 ≤ q) (hhi : q ≤ 56) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
  · exact exists_37
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_41
  · exact absurd hq (by norm_num)
  · exact exists_43
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_47
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_53
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
private theorem exists_block_57_76 (q : ℕ) (hq : q.Prime) (hlo : 57 ≤ q) (hhi : q ≤ 76) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_59
  · exact absurd hq (by norm_num)
  · exact exists_61
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_67
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_71
  · exact absurd hq (by norm_num)
  · exact exists_73
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
private theorem exists_block_77_96 (q : ℕ) (hq : q.Prime) (hlo : 77 ≤ q) (hhi : q ≤ 96) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_79
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_83
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_89
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
private theorem exists_block_97_116 (q : ℕ) (hq : q.Prime) (hlo : 97 ≤ q) (hhi : q ≤ 116) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
  · exact exists_97
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_101
  · exact absurd hq (by norm_num)
  · exact exists_103
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_107
  · exact absurd hq (by norm_num)
  · exact exists_109
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_113
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
private theorem exists_block_117_136 (q : ℕ) (hq : q.Prime) (hlo : 117 ≤ q) (hhi : q ≤ 136) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_127
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_131
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
private theorem exists_block_137_156 (q : ℕ) (hq : q.Prime) (hlo : 137 ≤ q) (hhi : q ≤ 156) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
  · exact exists_137
  · exact absurd hq (by norm_num)
  · exact exists_139
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_149
  · exact absurd hq (by norm_num)
  · exact exists_151
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
private theorem exists_block_157_176 (q : ℕ) (hq : q.Prime) (hlo : 157 ≤ q) (hhi : q ≤ 176) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
  · exact exists_157
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_163
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_167
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_173
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
private theorem exists_block_177_196 (q : ℕ) (hq : q.Prime) (hlo : 177 ≤ q) (hhi : q ≤ 196) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_179
  · exact absurd hq (by norm_num)
  · exact exists_181
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_191
  · exact absurd hq (by norm_num)
  · exact exists_193
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
private theorem exists_block_197_216 (q : ℕ) (hq : q.Prime) (hlo : 197 ≤ q) (hhi : q ≤ 216) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
  · exact exists_197
  · exact absurd hq (by norm_num)
  · exact exists_199
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_211
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
private theorem exists_block_217_236 (q : ℕ) (hq : q.Prime) (hlo : 217 ≤ q) (hhi : q ≤ 236) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_223
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_227
  · exact absurd hq (by norm_num)
  · exact exists_229
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_233
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
private theorem exists_block_237_256 (q : ℕ) (hq : q.Prime) (hlo : 237 ≤ q) (hhi : q ≤ 256) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_239
  · exact absurd hq (by norm_num)
  · exact exists_241
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_251
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
private theorem exists_block_257_276 (q : ℕ) (hq : q.Prime) (hlo : 257 ≤ q) (hhi : q ≤ 276) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
  · exact exists_257
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_263
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_269
  · exact absurd hq (by norm_num)
  · exact exists_271
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
private theorem exists_block_277_296 (q : ℕ) (hq : q.Prime) (hlo : 277 ≤ q) (hhi : q ≤ 296) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
  · exact exists_277
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_281
  · exact absurd hq (by norm_num)
  · exact exists_283
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_293
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
private theorem exists_block_297_316 (q : ℕ) (hq : q.Prime) (hlo : 297 ≤ q) (hhi : q ≤ 316) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_307
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_311
  · exact absurd hq (by norm_num)
  · exact exists_313
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
private theorem exists_block_317_336 (q : ℕ) (hq : q.Prime) (hlo : 317 ≤ q) (hhi : q ≤ 336) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
  · exact exists_317
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_331
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
private theorem exists_block_337_356 (q : ℕ) (hq : q.Prime) (hlo : 337 ≤ q) (hhi : q ≤ 356) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
  · exact exists_337
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_347
  · exact absurd hq (by norm_num)
  · exact exists_349
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_353
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
private theorem exists_block_357_376 (q : ℕ) (hq : q.Prime) (hlo : 357 ≤ q) (hhi : q ≤ 376) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_359
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_367
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_373
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
private theorem exists_block_377_396 (q : ℕ) (hq : q.Prime) (hlo : 377 ≤ q) (hhi : q ≤ 396) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_379
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_383
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact exists_389
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
private theorem exists_block_397_400 (q : ℕ) (hq : q.Prime) (hlo : 397 ≤ q) (hhi : q ≤ 400) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
  · exact exists_397
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)

private theorem exists_of_range (q : ℕ) (hq : q.Prime) (hlo : 17 ≤ q) (hhi : q ≤ 400) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  rcases Nat.lt_or_ge q 37 with h37 | h37
  · exact exists_block_17_36 q hq hlo (Nat.lt_succ_iff.mp h37)
  rcases Nat.lt_or_ge q 57 with h57 | h57
  · exact exists_block_37_56 q hq h37 (Nat.lt_succ_iff.mp h57)
  rcases Nat.lt_or_ge q 77 with h77 | h77
  · exact exists_block_57_76 q hq h57 (Nat.lt_succ_iff.mp h77)
  rcases Nat.lt_or_ge q 97 with h97 | h97
  · exact exists_block_77_96 q hq h77 (Nat.lt_succ_iff.mp h97)
  rcases Nat.lt_or_ge q 117 with h117 | h117
  · exact exists_block_97_116 q hq h97 (Nat.lt_succ_iff.mp h117)
  rcases Nat.lt_or_ge q 137 with h137 | h137
  · exact exists_block_117_136 q hq h117 (Nat.lt_succ_iff.mp h137)
  rcases Nat.lt_or_ge q 157 with h157 | h157
  · exact exists_block_137_156 q hq h137 (Nat.lt_succ_iff.mp h157)
  rcases Nat.lt_or_ge q 177 with h177 | h177
  · exact exists_block_157_176 q hq h157 (Nat.lt_succ_iff.mp h177)
  rcases Nat.lt_or_ge q 197 with h197 | h197
  · exact exists_block_177_196 q hq h177 (Nat.lt_succ_iff.mp h197)
  rcases Nat.lt_or_ge q 217 with h217 | h217
  · exact exists_block_197_216 q hq h197 (Nat.lt_succ_iff.mp h217)
  rcases Nat.lt_or_ge q 237 with h237 | h237
  · exact exists_block_217_236 q hq h217 (Nat.lt_succ_iff.mp h237)
  rcases Nat.lt_or_ge q 257 with h257 | h257
  · exact exists_block_237_256 q hq h237 (Nat.lt_succ_iff.mp h257)
  rcases Nat.lt_or_ge q 277 with h277 | h277
  · exact exists_block_257_276 q hq h257 (Nat.lt_succ_iff.mp h277)
  rcases Nat.lt_or_ge q 297 with h297 | h297
  · exact exists_block_277_296 q hq h277 (Nat.lt_succ_iff.mp h297)
  rcases Nat.lt_or_ge q 317 with h317 | h317
  · exact exists_block_297_316 q hq h297 (Nat.lt_succ_iff.mp h317)
  rcases Nat.lt_or_ge q 337 with h337 | h337
  · exact exists_block_317_336 q hq h317 (Nat.lt_succ_iff.mp h337)
  rcases Nat.lt_or_ge q 357 with h357 | h357
  · exact exists_block_337_356 q hq h337 (Nat.lt_succ_iff.mp h357)
  rcases Nat.lt_or_ge q 377 with h377 | h377
  · exact exists_block_357_376 q hq h357 (Nat.lt_succ_iff.mp h377)
  rcases Nat.lt_or_ge q 397 with h397 | h397
  · exact exists_block_377_396 q hq h377 (Nat.lt_succ_iff.mp h397)
  exact exists_block_397_400 q hq h397 hhi

def H1 : Prop := ∀ q : ℕ, q.Prime → 17 ≤ q → q ≤ 400 → ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂

def H2 : Prop := ∀ q : ℕ, q.Prime → 400 < q → ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂

theorem H1_holds : H1 := fun q hq hlo hhi => exists_of_range q hq hlo hhi

theorem main : H1 → H2 → OMA.R_oeis_a157996_R1.H1 := by
  intro h1 h2 q hq hlo
  rcases Nat.lt_or_ge 400 q with h | h
  · exact h2 q hq h
  · exact h1 q hq hlo h

end OMA.R_oeis_a157996_R1_H1_R1
