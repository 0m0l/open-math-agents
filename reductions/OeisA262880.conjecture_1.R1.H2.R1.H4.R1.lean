import OMAReductions.R_OeisA262880_conjecture_1_R1_H2_R1
import Mathlib

/-
  Explicit witnesses for 256 < n ≤ 600 of H4 of OeisA262880.conjecture_1.R1.H2.R1; excluded cases are discharged by contradiction.
  The leftover is the same statement for n > 600.
-/

namespace OMA.R_OeisA262880_conjecture_1_R1_H2_R1_H4_R1

private theorem exists_257 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 257 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 257 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 257 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 0, 4, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_258 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 258 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 258 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 258 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 21 3 (by decide))
private theorem exists_259 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 259 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 259 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 259 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 6, 2, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_260 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 260 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 260 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 260 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 1, 4, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_261 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 261 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 261 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 261 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 9 6 (by decide))
private theorem exists_262 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 262 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 262 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 262 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 0, 4, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_263 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 263 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 263 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 263 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 1, 4, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_264 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 264 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 264 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 264 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 6, 2, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_265 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 265 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 265 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 265 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 2, 4, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_266 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 266 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 266 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 266 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 0, 4, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_267 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 267 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 267 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 267 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 0, 4, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_268 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 268 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 268 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 268 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 1, 4, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_269 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 269 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 269 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 269 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 0, 4, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_270 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 270 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 270 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 270 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 1, 4, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_271 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 271 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 271 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 271 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 10 6 (by decide))
private theorem exists_272 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 272 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 272 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 272 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 1, 0, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_273 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 273 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 273 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 273 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 0, 0, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_274 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 274 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 274 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 274 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 20 4 (by decide))
private theorem exists_275 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 275 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 275 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 275 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 2, 4, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_276 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 276 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 276 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 276 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 23 0 (by decide))
private theorem exists_277 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 277 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 277 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 277 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 23 1 (by decide))
private theorem exists_278 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 278 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 278 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 278 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 17 5 (by decide))
private theorem exists_279 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 279 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 279 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 279 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 2, 0, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_280 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 280 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 280 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 280 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 22 3 (by decide))
private theorem exists_281 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 281 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 281 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 281 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 2, 0, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_282 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 282 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 282 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 282 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 11 6 (by decide))
private theorem exists_283 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 283 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 283 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 283 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 2, 1, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_284 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 284 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 284 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 284 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 23 2 (by decide))
private theorem exists_285 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 285 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 285 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 285 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 2, 1, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_286 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 286 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 286 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 286 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 3, 4, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_287 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 287 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 287 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 287 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 0, 4, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_288 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 288 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 288 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 288 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 2, 1, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_289 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 289 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 289 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 289 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 3, 4, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_290 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 290 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 290 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 290 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 1, 1, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_291 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 291 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 291 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 291 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 0, 0, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_292 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 292 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 292 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 292 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 2, 1, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_293 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 293 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 293 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 293 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 3, 4, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_294 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 294 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 294 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 294 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 12 6 (by decide))
private theorem exists_295 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 295 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 295 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 295 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 21 4 (by decide))
private theorem exists_296 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 296 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 296 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 296 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 18 5 (by decide))
private theorem exists_297 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 297 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 297 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 297 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 6, 0, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_298 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 298 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 298 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 298 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 3, 0, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_299 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 299 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 299 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 299 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 6, 0, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_300 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 300 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 300 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 300 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 24 0 (by decide))
private theorem exists_301 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 301 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 301 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 301 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 24 1 (by decide))
private theorem exists_302 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 302 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 302 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 302 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 3, 1, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_303 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 303 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 303 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 303 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 23 3 (by decide))
private theorem exists_304 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 304 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 304 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 304 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 1, 2, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_305 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 305 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 305 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 305 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 0, 2, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_306 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 306 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 306 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 306 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 1, 2, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_307 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 307 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 307 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 307 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 13 6 (by decide))
private theorem exists_308 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 308 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 308 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 308 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 24 2 (by decide))
private theorem exists_309 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 309 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 309 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 309 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 1, 2, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_310 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 310 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 310 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 310 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 6, 1, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_311 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 311 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 311 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 311 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 2, 2, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_312 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 312 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 312 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 312 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 0, 2, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_313 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 313 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 313 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 313 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 2, 2, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_314 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 314 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 314 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 314 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 5, 3, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_315 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 315 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 315 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 315 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 19 5 (by decide))
private theorem exists_316 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 316 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 316 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 316 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 5, 3, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_317 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 317 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 317 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 317 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 22 4 (by decide))
private theorem exists_318 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 318 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 318 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 318 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 1, 2, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_319 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 319 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 319 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 319 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 5, 3, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_320 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 320 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 320 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 320 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 2, 2, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_321 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 321 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 321 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 321 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 14 6 (by decide))
private theorem exists_322 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 322 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 322 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 322 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 3, 1, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_323 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 323 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 323 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 323 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 4, 4, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_324 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 324 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 324 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 324 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 1, 2, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_325 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 325 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 325 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 325 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 25 0 (by decide))
private theorem exists_326 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 326 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 326 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 326 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 25 1 (by decide))
private theorem exists_327 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 327 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 327 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 327 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 24 3 (by decide))
private theorem exists_328 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 328 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 328 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 328 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 5, 3, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_329 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 329 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 329 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 329 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 6, 2, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_330 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 330 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 330 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 330 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 3, 2, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_331 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 331 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 331 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 331 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 4, 4, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_332 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 332 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 332 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 332 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 3, 2, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_333 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 333 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 333 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 333 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 25 2 (by decide))
private theorem exists_334 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 334 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 334 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 334 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 6, 2, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_335 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 335 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 335 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 335 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 20 5 (by decide))
private theorem exists_336 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 336 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 336 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 336 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 15 6 (by decide))
private theorem exists_337 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 337 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 337 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 337 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 0, 4, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_338 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 338 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 338 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 338 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 1, 4, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_339 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 339 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 339 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 339 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 4, 1, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_340 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 340 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 340 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 340 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 23 4 (by decide))
private theorem exists_341 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 341 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 341 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 341 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 4, 1, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_342 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 342 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 342 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 342 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 0, 4, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_343 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 343 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 343 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 343 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 1, 4, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_344 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 344 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 344 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 344 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 1 7 (by decide))
private theorem exists_345 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 345 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 345 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 345 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 2, 4, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_346 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 346 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 346 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 346 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 2 7 (by decide))
private theorem exists_347 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 347 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 347 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 347 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 2, 4, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_348 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 348 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 348 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 348 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 7, 1, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_349 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 349 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 349 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 349 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 3 7 (by decide))
private theorem exists_350 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 350 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 350 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 350 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 7, 1, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_351 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 351 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 351 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 351 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 26 0 (by decide))
private theorem exists_352 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 352 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 352 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 352 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 16 6 (by decide))
private theorem exists_353 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 353 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 353 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 353 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 4 7 (by decide))
private theorem exists_354 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 354 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 354 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 354 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 7, 0, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_355 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 355 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 355 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 355 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 6, 3, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_356 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 356 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 356 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 356 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 21 5 (by decide))
private theorem exists_357 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 357 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 357 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 357 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 7, 1, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_358 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 358 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 358 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 358 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 5 7 (by decide))
private theorem exists_359 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 359 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 359 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 359 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 26 2 (by decide))
private theorem exists_360 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 360 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 360 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 360 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 7, 1, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_361 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 361 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 361 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 361 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨12, 3, 4, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_362 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 362 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 362 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 362 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 7, 1, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_363 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 363 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 363 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 363 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 7, 1, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_364 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 364 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 364 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 364 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 6 7 (by decide))
private theorem exists_365 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 365 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 365 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 365 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 2, 4, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_366 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 366 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 366 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 366 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 3, 4, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_367 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 367 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 367 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 367 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 4, 2, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_368 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 368 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 368 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 368 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 7, 0, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_369 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 369 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 369 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 369 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 17 6 (by decide))
private theorem exists_370 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 370 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 370 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 370 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨8, 6, 3, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_371 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 371 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 371 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 371 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 7 7 (by decide))
private theorem exists_372 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 372 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 372 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 372 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 4, 2, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_373 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 373 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 373 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 373 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 3, 4, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_374 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 374 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 374 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 374 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 7, 0, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_375 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 375 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 375 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 375 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨7, 7, 1, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_376 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 376 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 376 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 376 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 7, 2, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_377 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 377 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 377 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 377 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨15, 1, 4, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_378 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 378 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 378 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 378 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 22 5 (by decide))
private theorem exists_379 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 379 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 379 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 379 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 8 7 (by decide))
private theorem exists_380 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 380 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 380 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 380 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 1, 3, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_381 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 381 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 381 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 381 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 0, 3, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_382 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 382 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 382 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 382 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 5, 4, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_383 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 383 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 383 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 383 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨8, 7, 1, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_384 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 384 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 384 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 384 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 5, 4, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_385 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 385 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 385 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 385 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 1, 3, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_386 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 386 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 386 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 386 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 27 2 (by decide))
private theorem exists_387 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 387 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 387 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 387 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 18 6 (by decide))
private theorem exists_388 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 388 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 388 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 388 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 9 7 (by decide))
private theorem exists_389 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 389 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 389 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 389 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 25 4 (by decide))
private theorem exists_390 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 390 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 390 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 390 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 7, 2, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_391 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 391 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 391 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 391 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 7, 2, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_392 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 392 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 392 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 392 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 5, 4, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_393 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 393 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 393 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 393 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 0, 3, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_394 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 394 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 394 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 394 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 5, 4, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_395 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 395 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 395 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 395 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 7, 2, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_396 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 396 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 396 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 396 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 5, 0, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_397 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 397 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 397 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 397 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 5, 4, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_398 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 398 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 398 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 398 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 10 7 (by decide))
private theorem exists_399 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 399 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 399 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 399 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 0, 3, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_400 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 400 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 400 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 400 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 5, 1, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_401 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 401 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 401 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 401 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 23 5 (by decide))
private theorem exists_402 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 402 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 402 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 402 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 5, 1, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_403 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 403 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 403 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 403 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 4, 4, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_404 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 404 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 404 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 404 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨11, 4, 1, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_405 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 405 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 405 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 405 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 27 3 (by decide))
private theorem exists_406 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 406 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 406 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 406 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 19 6 (by decide))
private theorem exists_407 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 407 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 407 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 407 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 28 1 (by decide))
private theorem exists_408 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 408 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 408 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 408 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 3, 3, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_409 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 409 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 409 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 409 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 11 7 (by decide))
private theorem exists_410 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 410 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 410 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 410 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 6, 3, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_411 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 411 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 411 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 411 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 3, 3, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_412 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 412 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 412 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 412 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 5, 4, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_413 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 413 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 413 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 413 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨7, 7, 2, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_414 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 414 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 414 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 414 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 28 2 (by decide))
private theorem exists_415 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 415 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 415 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 415 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 26 4 (by decide))
private theorem exists_416 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 416 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 416 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 416 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 5, 0, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_417 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 417 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 417 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 417 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨8, 5, 4, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_418 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 418 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 418 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 418 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨10, 3, 4, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_419 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 419 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 419 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 419 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 6, 3, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_420 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 420 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 420 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 420 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 3, 3, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_421 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 421 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 421 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 421 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 12 7 (by decide))
private theorem exists_422 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 422 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 422 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 422 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨8, 2, 3, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_423 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 423 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 423 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 423 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨7, 5, 0, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_424 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 424 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 424 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 424 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 7, 0, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_425 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 425 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 425 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 425 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 24 5 (by decide))
private theorem exists_426 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 426 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 426 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 426 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 20 6 (by decide))
private theorem exists_427 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 427 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 427 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 427 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨7, 5, 1, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_428 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 428 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 428 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 428 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 7, 1, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_429 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 429 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 429 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 429 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 7, 0, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_430 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 430 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 430 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 430 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 7, 1, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_431 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 431 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 431 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 431 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨8, 5, 0, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_432 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 432 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 432 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 432 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨7, 6, 3, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_433 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 433 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 433 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 433 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 28 3 (by decide))
private theorem exists_434 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 434 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 434 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 434 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 13 7 (by decide))
private theorem exists_435 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 435 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 435 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 435 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 29 0 (by decide))
private theorem exists_436 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 436 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 436 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 436 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 29 1 (by decide))
private theorem exists_437 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 437 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 437 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 437 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 7, 1, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_438 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 438 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 438 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 438 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 7, 0, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_439 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 439 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 439 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 439 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨14, 6, 3, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_440 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 440 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 440 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 440 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨8, 6, 3, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_441 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 441 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 441 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 441 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨8, 3, 3, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_442 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 442 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 442 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 442 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 27 4 (by decide))
private theorem exists_443 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 443 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 443 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 443 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 29 2 (by decide))
private theorem exists_444 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 444 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 444 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 444 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 7, 0, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_445 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 445 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 445 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 445 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 4, 3, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_446 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 446 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 446 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 446 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨10, 5, 4, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_447 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 447 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 447 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 447 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 21 6 (by decide))
private theorem exists_448 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 448 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 448 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 448 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 14 7 (by decide))
private theorem exists_449 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 449 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 449 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 449 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨9, 6, 3, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_450 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 450 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 450 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 450 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 25 5 (by decide))
private theorem exists_451 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 451 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 451 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 451 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨7, 7, 0, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_452 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 452 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 452 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 452 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 7, 3, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_453 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 453 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 453 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 453 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨12, 7, 2, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_454 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 454 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 454 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 454 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 7, 3, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_455 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 455 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 455 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 455 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨7, 7, 1, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_456 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 456 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 456 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 456 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 7, 2, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_457 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 457 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 457 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 457 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 7, 3, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_458 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 458 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 458 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 458 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 7, 2, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_459 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 459 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 459 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 459 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨8, 7, 0, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_460 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 460 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 460 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 460 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨10, 3, 3, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_461 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 461 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 461 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 461 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 7, 2, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_462 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 462 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 462 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 462 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 29 3 (by decide))
private theorem exists_463 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 463 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 463 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 463 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 15 7 (by decide))
private theorem exists_464 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 464 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 464 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 464 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 7, 3, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_465 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 465 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 465 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 465 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 30 0 (by decide))
private theorem exists_466 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 466 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 466 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 466 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 30 1 (by decide))
private theorem exists_467 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 467 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 467 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 467 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 7, 3, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_468 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 468 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 468 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 468 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨9, 7, 0, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_469 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 469 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 469 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 469 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 22 6 (by decide))
private theorem exists_470 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 470 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 470 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 470 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 28 4 (by decide))
private theorem exists_471 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 471 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 471 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 471 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 7, 3, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_472 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 472 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 472 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 472 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 7, 3, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_473 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 473 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 473 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 473 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 30 2 (by decide))
private theorem exists_474 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 474 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 474 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 474 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨16, 4, 1, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_475 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 475 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 475 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 475 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 6, 4, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_476 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 476 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 476 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 476 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 26 5 (by decide))
private theorem exists_477 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 477 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 477 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 477 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨12, 5, 1, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_478 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 478 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 478 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 478 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 6, 4, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_479 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 479 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 479 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 479 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 16 7 (by decide))
private theorem exists_480 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 480 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 480 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 480 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨14, 7, 2, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_481 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 481 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 481 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 481 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨17, 6, 2, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_482 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 482 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 482 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 482 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 6, 4, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_483 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 483 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 483 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 483 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 6, 4, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_484 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 484 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 484 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 484 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨14, 1, 3, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_485 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 485 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 485 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 485 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 6, 4, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_486 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 486 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 486 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 486 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨13, 5, 0, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_487 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 487 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 487 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 487 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 6, 0, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_488 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 488 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 488 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 488 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 6, 4, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_489 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 489 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 489 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 489 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 6, 0, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_490 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 490 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 490 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 490 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨13, 5, 1, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_491 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 491 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 491 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 491 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 6, 1, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_492 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 492 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 492 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 492 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 23 6 (by decide))
private theorem exists_493 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 493 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 493 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 493 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 6, 1, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_494 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 494 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 494 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 494 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨27, 2, 3, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_495 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 495 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 495 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 495 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨13, 6, 3, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_496 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 496 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 496 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 496 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 17 7 (by decide))
private theorem exists_497 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 497 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 497 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 497 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 31 1 (by decide))
private theorem exists_498 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 498 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 498 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 498 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨15, 0, 3, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_499 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 499 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 499 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 499 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 29 4 (by decide))
private theorem exists_500 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 500 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 500 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 500 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 6, 1, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_501 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 501 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 501 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 501 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 0, 5, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_502 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 502 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 502 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 502 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 1, 5, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_503 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 503 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 503 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 503 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 27 5 (by decide))
private theorem exists_504 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 504 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 504 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 504 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 31 2 (by decide))
private theorem exists_505 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 505 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 505 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 505 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 6, 1, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_506 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 506 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 506 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 506 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 5, 3, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_507 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 507 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 507 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 507 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 1, 5, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_508 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 508 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 508 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 508 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨8, 6, 4, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_509 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 509 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 509 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 509 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 2, 5, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_510 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 510 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 510 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 510 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 0, 5, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_511 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 511 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 511 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 511 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 0, 5, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_512 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 512 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 512 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 512 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 1, 5, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_513 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 513 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 513 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 513 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 1 8 (by decide))
private theorem exists_514 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 514 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 514 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 514 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 18 7 (by decide))
private theorem exists_515 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 515 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 515 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 515 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 2 8 (by decide))
private theorem exists_516 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 516 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 516 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 516 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 24 6 (by decide))
private theorem exists_517 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 517 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 517 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 517 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 8, 1, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_518 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 518 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 518 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 518 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 3 8 (by decide))
private theorem exists_519 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 519 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 519 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 519 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 2, 5, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_520 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 520 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 520 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 520 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 0, 5, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_521 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 521 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 521 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 521 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 2, 5, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_522 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 522 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 522 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 522 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 4 8 (by decide))
private theorem exists_523 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 523 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 523 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 523 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 31 3 (by decide))
private theorem exists_524 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 524 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 524 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 524 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 2, 5, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_525 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 525 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 525 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 525 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 8, 0, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_526 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 526 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 526 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 526 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 8, 1, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_527 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 527 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 527 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 527 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 5 8 (by decide))
private theorem exists_528 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 528 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 528 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 528 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 32 0 (by decide))
private theorem exists_529 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 529 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 529 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 529 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 30 4 (by decide))
private theorem exists_530 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 530 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 530 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 530 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 3, 5, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_531 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 531 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 531 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 531 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 28 5 (by decide))
private theorem exists_532 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 532 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 532 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 532 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 7, 3, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_533 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 533 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 533 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 533 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 6 8 (by decide))
private theorem exists_534 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 534 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 534 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 534 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 7, 3, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_535 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 535 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 535 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 535 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 2, 4, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_536 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 536 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 536 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 536 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 32 2 (by decide))
private theorem exists_537 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 537 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 537 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 537 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 2, 4, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_538 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 538 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 538 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 538 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 3, 5, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_539 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 539 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 539 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 539 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 2, 5, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_540 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 540 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 540 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 540 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 7 8 (by decide))
private theorem exists_541 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 541 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 541 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 541 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 25 6 (by decide))
private theorem exists_542 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 542 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 542 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 542 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 3, 5, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_543 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 543 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 543 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 543 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 3, 5, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_544 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 544 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 544 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 544 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 2, 4, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_545 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 545 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 545 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 545 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 8, 2, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_546 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 546 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 546 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 546 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 7, 3, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_547 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 547 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 547 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 547 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 8, 2, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_548 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 548 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 548 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 548 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 8 8 (by decide))
private theorem exists_549 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 549 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 549 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 549 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 2, 4, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_550 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 550 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 550 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 550 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 8, 2, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_551 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 551 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 551 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 551 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨21, 4, 4, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_552 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 552 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 552 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 552 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 3, 5, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_553 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 553 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 553 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 553 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 20 7 (by decide))
private theorem exists_554 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 554 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 554 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 554 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 3, 4, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_555 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 555 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 555 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 555 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 32 3 (by decide))
private theorem exists_556 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 556 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 556 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 556 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 3, 4, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_557 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 557 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 557 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 557 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 9 8 (by decide))
private theorem exists_558 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 558 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 558 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 558 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 6, 4, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_559 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 559 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 559 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 559 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 3, 4, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_560 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 560 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 560 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 560 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 29 5 (by decide))
private theorem exists_561 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 561 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 561 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 561 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 33 0 (by decide))
private theorem exists_562 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 562 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 562 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 562 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 33 1 (by decide))
private theorem exists_563 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 563 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 563 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 563 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 3, 4, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_564 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 564 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 564 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 564 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 8, 2, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_565 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 565 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 565 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 565 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 4, 5, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_566 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 566 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 566 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 566 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨10, 1, 5, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_567 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 567 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 567 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 567 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 10 8 (by decide))
private theorem exists_568 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 568 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 568 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 568 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 3, 4, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_569 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 569 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 569 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 569 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 33 2 (by decide))
private theorem exists_570 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 570 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 570 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 570 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 4, 5, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_571 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 571 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 571 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 571 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨9, 8, 1, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_572 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 572 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 572 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 572 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨7, 8, 2, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_573 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 573 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 573 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 573 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 6, 4, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_574 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 574 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 574 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 574 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 21 7 (by decide))
private theorem exists_575 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 575 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 575 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 575 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 4, 5, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_576 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 576 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 576 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 576 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨9, 7, 3, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_577 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 577 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 577 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 577 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 4, 5, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_578 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 578 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 578 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 578 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 11 8 (by decide))
private theorem exists_579 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 579 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 579 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 579 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 4, 5, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_580 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 580 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 580 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 580 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 4, 5, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_581 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 581 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 581 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 581 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 0, 5, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_582 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 582 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 582 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 582 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 1, 5, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_583 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 583 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 583 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 583 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 0, 5, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_584 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 584 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 584 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 584 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 1, 5, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_585 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 585 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 585 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 585 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 4, 5, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_586 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 586 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 586 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 586 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 0, 5, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_587 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 587 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 587 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 587 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 1, 5, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_588 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 588 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 588 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 588 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 33 3 (by decide))
private theorem exists_589 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 589 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 589 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 589 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 2, 5, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_590 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 590 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 590 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 590 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 12 8 (by decide))
private theorem exists_591 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 591 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 591 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 591 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 4, 4, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_592 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 592 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 592 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 592 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 32 4 (by decide))
private theorem exists_593 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 593 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 593 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 593 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 8, 0, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_594 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 594 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 594 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 594 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 27 6 (by decide))
private theorem exists_595 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 595 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 595 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 595 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 34 0 (by decide))
private theorem exists_596 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 596 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 596 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 596 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 22 7 (by decide))
private theorem exists_597 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 597 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 597 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 597 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 8, 1, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_598 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 598 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 598 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 598 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 8, 0, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_599 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 599 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 599 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 599 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 8, 1, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_600 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 600 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 600 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 600 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 7, 4, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_block_257_276 (n : ℕ) (hlo : 257 ≤ n) (hhi : n ≤ 276) (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (hp2 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  interval_cases n
  · exact exists_257 hp1 hp2
  · exact exists_258 hp1 hp2
  · exact exists_259 hp1 hp2
  · exact exists_260 hp1 hp2
  · exact exists_261 hp1 hp2
  · exact exists_262 hp1 hp2
  · exact exists_263 hp1 hp2
  · exact exists_264 hp1 hp2
  · exact exists_265 hp1 hp2
  · exact exists_266 hp1 hp2
  · exact exists_267 hp1 hp2
  · exact exists_268 hp1 hp2
  · exact exists_269 hp1 hp2
  · exact exists_270 hp1 hp2
  · exact exists_271 hp1 hp2
  · exact exists_272 hp1 hp2
  · exact exists_273 hp1 hp2
  · exact exists_274 hp1 hp2
  · exact exists_275 hp1 hp2
  · exact exists_276 hp1 hp2
private theorem exists_block_277_296 (n : ℕ) (hlo : 277 ≤ n) (hhi : n ≤ 296) (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (hp2 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  interval_cases n
  · exact exists_277 hp1 hp2
  · exact exists_278 hp1 hp2
  · exact exists_279 hp1 hp2
  · exact exists_280 hp1 hp2
  · exact exists_281 hp1 hp2
  · exact exists_282 hp1 hp2
  · exact exists_283 hp1 hp2
  · exact exists_284 hp1 hp2
  · exact exists_285 hp1 hp2
  · exact exists_286 hp1 hp2
  · exact exists_287 hp1 hp2
  · exact exists_288 hp1 hp2
  · exact exists_289 hp1 hp2
  · exact exists_290 hp1 hp2
  · exact exists_291 hp1 hp2
  · exact exists_292 hp1 hp2
  · exact exists_293 hp1 hp2
  · exact exists_294 hp1 hp2
  · exact exists_295 hp1 hp2
  · exact exists_296 hp1 hp2
private theorem exists_block_297_316 (n : ℕ) (hlo : 297 ≤ n) (hhi : n ≤ 316) (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (hp2 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  interval_cases n
  · exact exists_297 hp1 hp2
  · exact exists_298 hp1 hp2
  · exact exists_299 hp1 hp2
  · exact exists_300 hp1 hp2
  · exact exists_301 hp1 hp2
  · exact exists_302 hp1 hp2
  · exact exists_303 hp1 hp2
  · exact exists_304 hp1 hp2
  · exact exists_305 hp1 hp2
  · exact exists_306 hp1 hp2
  · exact exists_307 hp1 hp2
  · exact exists_308 hp1 hp2
  · exact exists_309 hp1 hp2
  · exact exists_310 hp1 hp2
  · exact exists_311 hp1 hp2
  · exact exists_312 hp1 hp2
  · exact exists_313 hp1 hp2
  · exact exists_314 hp1 hp2
  · exact exists_315 hp1 hp2
  · exact exists_316 hp1 hp2
private theorem exists_block_317_336 (n : ℕ) (hlo : 317 ≤ n) (hhi : n ≤ 336) (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (hp2 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  interval_cases n
  · exact exists_317 hp1 hp2
  · exact exists_318 hp1 hp2
  · exact exists_319 hp1 hp2
  · exact exists_320 hp1 hp2
  · exact exists_321 hp1 hp2
  · exact exists_322 hp1 hp2
  · exact exists_323 hp1 hp2
  · exact exists_324 hp1 hp2
  · exact exists_325 hp1 hp2
  · exact exists_326 hp1 hp2
  · exact exists_327 hp1 hp2
  · exact exists_328 hp1 hp2
  · exact exists_329 hp1 hp2
  · exact exists_330 hp1 hp2
  · exact exists_331 hp1 hp2
  · exact exists_332 hp1 hp2
  · exact exists_333 hp1 hp2
  · exact exists_334 hp1 hp2
  · exact exists_335 hp1 hp2
  · exact exists_336 hp1 hp2
private theorem exists_block_337_356 (n : ℕ) (hlo : 337 ≤ n) (hhi : n ≤ 356) (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (hp2 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  interval_cases n
  · exact exists_337 hp1 hp2
  · exact exists_338 hp1 hp2
  · exact exists_339 hp1 hp2
  · exact exists_340 hp1 hp2
  · exact exists_341 hp1 hp2
  · exact exists_342 hp1 hp2
  · exact exists_343 hp1 hp2
  · exact exists_344 hp1 hp2
  · exact exists_345 hp1 hp2
  · exact exists_346 hp1 hp2
  · exact exists_347 hp1 hp2
  · exact exists_348 hp1 hp2
  · exact exists_349 hp1 hp2
  · exact exists_350 hp1 hp2
  · exact exists_351 hp1 hp2
  · exact exists_352 hp1 hp2
  · exact exists_353 hp1 hp2
  · exact exists_354 hp1 hp2
  · exact exists_355 hp1 hp2
  · exact exists_356 hp1 hp2
private theorem exists_block_357_376 (n : ℕ) (hlo : 357 ≤ n) (hhi : n ≤ 376) (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (hp2 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  interval_cases n
  · exact exists_357 hp1 hp2
  · exact exists_358 hp1 hp2
  · exact exists_359 hp1 hp2
  · exact exists_360 hp1 hp2
  · exact exists_361 hp1 hp2
  · exact exists_362 hp1 hp2
  · exact exists_363 hp1 hp2
  · exact exists_364 hp1 hp2
  · exact exists_365 hp1 hp2
  · exact exists_366 hp1 hp2
  · exact exists_367 hp1 hp2
  · exact exists_368 hp1 hp2
  · exact exists_369 hp1 hp2
  · exact exists_370 hp1 hp2
  · exact exists_371 hp1 hp2
  · exact exists_372 hp1 hp2
  · exact exists_373 hp1 hp2
  · exact exists_374 hp1 hp2
  · exact exists_375 hp1 hp2
  · exact exists_376 hp1 hp2
private theorem exists_block_377_396 (n : ℕ) (hlo : 377 ≤ n) (hhi : n ≤ 396) (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (hp2 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  interval_cases n
  · exact exists_377 hp1 hp2
  · exact exists_378 hp1 hp2
  · exact exists_379 hp1 hp2
  · exact exists_380 hp1 hp2
  · exact exists_381 hp1 hp2
  · exact exists_382 hp1 hp2
  · exact exists_383 hp1 hp2
  · exact exists_384 hp1 hp2
  · exact exists_385 hp1 hp2
  · exact exists_386 hp1 hp2
  · exact exists_387 hp1 hp2
  · exact exists_388 hp1 hp2
  · exact exists_389 hp1 hp2
  · exact exists_390 hp1 hp2
  · exact exists_391 hp1 hp2
  · exact exists_392 hp1 hp2
  · exact exists_393 hp1 hp2
  · exact exists_394 hp1 hp2
  · exact exists_395 hp1 hp2
  · exact exists_396 hp1 hp2
private theorem exists_block_397_416 (n : ℕ) (hlo : 397 ≤ n) (hhi : n ≤ 416) (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (hp2 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  interval_cases n
  · exact exists_397 hp1 hp2
  · exact exists_398 hp1 hp2
  · exact exists_399 hp1 hp2
  · exact exists_400 hp1 hp2
  · exact exists_401 hp1 hp2
  · exact exists_402 hp1 hp2
  · exact exists_403 hp1 hp2
  · exact exists_404 hp1 hp2
  · exact exists_405 hp1 hp2
  · exact exists_406 hp1 hp2
  · exact exists_407 hp1 hp2
  · exact exists_408 hp1 hp2
  · exact exists_409 hp1 hp2
  · exact exists_410 hp1 hp2
  · exact exists_411 hp1 hp2
  · exact exists_412 hp1 hp2
  · exact exists_413 hp1 hp2
  · exact exists_414 hp1 hp2
  · exact exists_415 hp1 hp2
  · exact exists_416 hp1 hp2
private theorem exists_block_417_436 (n : ℕ) (hlo : 417 ≤ n) (hhi : n ≤ 436) (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (hp2 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  interval_cases n
  · exact exists_417 hp1 hp2
  · exact exists_418 hp1 hp2
  · exact exists_419 hp1 hp2
  · exact exists_420 hp1 hp2
  · exact exists_421 hp1 hp2
  · exact exists_422 hp1 hp2
  · exact exists_423 hp1 hp2
  · exact exists_424 hp1 hp2
  · exact exists_425 hp1 hp2
  · exact exists_426 hp1 hp2
  · exact exists_427 hp1 hp2
  · exact exists_428 hp1 hp2
  · exact exists_429 hp1 hp2
  · exact exists_430 hp1 hp2
  · exact exists_431 hp1 hp2
  · exact exists_432 hp1 hp2
  · exact exists_433 hp1 hp2
  · exact exists_434 hp1 hp2
  · exact exists_435 hp1 hp2
  · exact exists_436 hp1 hp2
private theorem exists_block_437_456 (n : ℕ) (hlo : 437 ≤ n) (hhi : n ≤ 456) (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (hp2 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  interval_cases n
  · exact exists_437 hp1 hp2
  · exact exists_438 hp1 hp2
  · exact exists_439 hp1 hp2
  · exact exists_440 hp1 hp2
  · exact exists_441 hp1 hp2
  · exact exists_442 hp1 hp2
  · exact exists_443 hp1 hp2
  · exact exists_444 hp1 hp2
  · exact exists_445 hp1 hp2
  · exact exists_446 hp1 hp2
  · exact exists_447 hp1 hp2
  · exact exists_448 hp1 hp2
  · exact exists_449 hp1 hp2
  · exact exists_450 hp1 hp2
  · exact exists_451 hp1 hp2
  · exact exists_452 hp1 hp2
  · exact exists_453 hp1 hp2
  · exact exists_454 hp1 hp2
  · exact exists_455 hp1 hp2
  · exact exists_456 hp1 hp2
private theorem exists_block_457_476 (n : ℕ) (hlo : 457 ≤ n) (hhi : n ≤ 476) (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (hp2 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  interval_cases n
  · exact exists_457 hp1 hp2
  · exact exists_458 hp1 hp2
  · exact exists_459 hp1 hp2
  · exact exists_460 hp1 hp2
  · exact exists_461 hp1 hp2
  · exact exists_462 hp1 hp2
  · exact exists_463 hp1 hp2
  · exact exists_464 hp1 hp2
  · exact exists_465 hp1 hp2
  · exact exists_466 hp1 hp2
  · exact exists_467 hp1 hp2
  · exact exists_468 hp1 hp2
  · exact exists_469 hp1 hp2
  · exact exists_470 hp1 hp2
  · exact exists_471 hp1 hp2
  · exact exists_472 hp1 hp2
  · exact exists_473 hp1 hp2
  · exact exists_474 hp1 hp2
  · exact exists_475 hp1 hp2
  · exact exists_476 hp1 hp2
private theorem exists_block_477_496 (n : ℕ) (hlo : 477 ≤ n) (hhi : n ≤ 496) (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (hp2 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  interval_cases n
  · exact exists_477 hp1 hp2
  · exact exists_478 hp1 hp2
  · exact exists_479 hp1 hp2
  · exact exists_480 hp1 hp2
  · exact exists_481 hp1 hp2
  · exact exists_482 hp1 hp2
  · exact exists_483 hp1 hp2
  · exact exists_484 hp1 hp2
  · exact exists_485 hp1 hp2
  · exact exists_486 hp1 hp2
  · exact exists_487 hp1 hp2
  · exact exists_488 hp1 hp2
  · exact exists_489 hp1 hp2
  · exact exists_490 hp1 hp2
  · exact exists_491 hp1 hp2
  · exact exists_492 hp1 hp2
  · exact exists_493 hp1 hp2
  · exact exists_494 hp1 hp2
  · exact exists_495 hp1 hp2
  · exact exists_496 hp1 hp2
private theorem exists_block_497_516 (n : ℕ) (hlo : 497 ≤ n) (hhi : n ≤ 516) (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (hp2 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  interval_cases n
  · exact exists_497 hp1 hp2
  · exact exists_498 hp1 hp2
  · exact exists_499 hp1 hp2
  · exact exists_500 hp1 hp2
  · exact exists_501 hp1 hp2
  · exact exists_502 hp1 hp2
  · exact exists_503 hp1 hp2
  · exact exists_504 hp1 hp2
  · exact exists_505 hp1 hp2
  · exact exists_506 hp1 hp2
  · exact exists_507 hp1 hp2
  · exact exists_508 hp1 hp2
  · exact exists_509 hp1 hp2
  · exact exists_510 hp1 hp2
  · exact exists_511 hp1 hp2
  · exact exists_512 hp1 hp2
  · exact exists_513 hp1 hp2
  · exact exists_514 hp1 hp2
  · exact exists_515 hp1 hp2
  · exact exists_516 hp1 hp2
private theorem exists_block_517_536 (n : ℕ) (hlo : 517 ≤ n) (hhi : n ≤ 536) (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (hp2 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  interval_cases n
  · exact exists_517 hp1 hp2
  · exact exists_518 hp1 hp2
  · exact exists_519 hp1 hp2
  · exact exists_520 hp1 hp2
  · exact exists_521 hp1 hp2
  · exact exists_522 hp1 hp2
  · exact exists_523 hp1 hp2
  · exact exists_524 hp1 hp2
  · exact exists_525 hp1 hp2
  · exact exists_526 hp1 hp2
  · exact exists_527 hp1 hp2
  · exact exists_528 hp1 hp2
  · exact exists_529 hp1 hp2
  · exact exists_530 hp1 hp2
  · exact exists_531 hp1 hp2
  · exact exists_532 hp1 hp2
  · exact exists_533 hp1 hp2
  · exact exists_534 hp1 hp2
  · exact exists_535 hp1 hp2
  · exact exists_536 hp1 hp2
private theorem exists_block_537_556 (n : ℕ) (hlo : 537 ≤ n) (hhi : n ≤ 556) (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (hp2 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  interval_cases n
  · exact exists_537 hp1 hp2
  · exact exists_538 hp1 hp2
  · exact exists_539 hp1 hp2
  · exact exists_540 hp1 hp2
  · exact exists_541 hp1 hp2
  · exact exists_542 hp1 hp2
  · exact exists_543 hp1 hp2
  · exact exists_544 hp1 hp2
  · exact exists_545 hp1 hp2
  · exact exists_546 hp1 hp2
  · exact exists_547 hp1 hp2
  · exact exists_548 hp1 hp2
  · exact exists_549 hp1 hp2
  · exact exists_550 hp1 hp2
  · exact exists_551 hp1 hp2
  · exact exists_552 hp1 hp2
  · exact exists_553 hp1 hp2
  · exact exists_554 hp1 hp2
  · exact exists_555 hp1 hp2
  · exact exists_556 hp1 hp2
private theorem exists_block_557_576 (n : ℕ) (hlo : 557 ≤ n) (hhi : n ≤ 576) (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (hp2 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  interval_cases n
  · exact exists_557 hp1 hp2
  · exact exists_558 hp1 hp2
  · exact exists_559 hp1 hp2
  · exact exists_560 hp1 hp2
  · exact exists_561 hp1 hp2
  · exact exists_562 hp1 hp2
  · exact exists_563 hp1 hp2
  · exact exists_564 hp1 hp2
  · exact exists_565 hp1 hp2
  · exact exists_566 hp1 hp2
  · exact exists_567 hp1 hp2
  · exact exists_568 hp1 hp2
  · exact exists_569 hp1 hp2
  · exact exists_570 hp1 hp2
  · exact exists_571 hp1 hp2
  · exact exists_572 hp1 hp2
  · exact exists_573 hp1 hp2
  · exact exists_574 hp1 hp2
  · exact exists_575 hp1 hp2
  · exact exists_576 hp1 hp2
private theorem exists_block_577_596 (n : ℕ) (hlo : 577 ≤ n) (hhi : n ≤ 596) (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (hp2 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  interval_cases n
  · exact exists_577 hp1 hp2
  · exact exists_578 hp1 hp2
  · exact exists_579 hp1 hp2
  · exact exists_580 hp1 hp2
  · exact exists_581 hp1 hp2
  · exact exists_582 hp1 hp2
  · exact exists_583 hp1 hp2
  · exact exists_584 hp1 hp2
  · exact exists_585 hp1 hp2
  · exact exists_586 hp1 hp2
  · exact exists_587 hp1 hp2
  · exact exists_588 hp1 hp2
  · exact exists_589 hp1 hp2
  · exact exists_590 hp1 hp2
  · exact exists_591 hp1 hp2
  · exact exists_592 hp1 hp2
  · exact exists_593 hp1 hp2
  · exact exists_594 hp1 hp2
  · exact exists_595 hp1 hp2
  · exact exists_596 hp1 hp2
private theorem exists_block_597_600 (n : ℕ) (hlo : 597 ≤ n) (hhi : n ≤ 600) (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (hp2 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  interval_cases n
  · exact exists_597 hp1 hp2
  · exact exists_598 hp1 hp2
  · exact exists_599 hp1 hp2
  · exact exists_600 hp1 hp2

private theorem exists_of_range (n : ℕ) (hn : 256 < n) (hN : n ≤ 600) (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (hp2 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  rcases Nat.lt_or_ge n 277 with h277 | h277
  · exact exists_block_257_276 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h277) hp1 hp2
  rcases Nat.lt_or_ge n 297 with h297 | h297
  · exact exists_block_277_296 n h277 (Nat.lt_succ_iff.mp h297) hp1 hp2
  rcases Nat.lt_or_ge n 317 with h317 | h317
  · exact exists_block_297_316 n h297 (Nat.lt_succ_iff.mp h317) hp1 hp2
  rcases Nat.lt_or_ge n 337 with h337 | h337
  · exact exists_block_317_336 n h317 (Nat.lt_succ_iff.mp h337) hp1 hp2
  rcases Nat.lt_or_ge n 357 with h357 | h357
  · exact exists_block_337_356 n h337 (Nat.lt_succ_iff.mp h357) hp1 hp2
  rcases Nat.lt_or_ge n 377 with h377 | h377
  · exact exists_block_357_376 n h357 (Nat.lt_succ_iff.mp h377) hp1 hp2
  rcases Nat.lt_or_ge n 397 with h397 | h397
  · exact exists_block_377_396 n h377 (Nat.lt_succ_iff.mp h397) hp1 hp2
  rcases Nat.lt_or_ge n 417 with h417 | h417
  · exact exists_block_397_416 n h397 (Nat.lt_succ_iff.mp h417) hp1 hp2
  rcases Nat.lt_or_ge n 437 with h437 | h437
  · exact exists_block_417_436 n h417 (Nat.lt_succ_iff.mp h437) hp1 hp2
  rcases Nat.lt_or_ge n 457 with h457 | h457
  · exact exists_block_437_456 n h437 (Nat.lt_succ_iff.mp h457) hp1 hp2
  rcases Nat.lt_or_ge n 477 with h477 | h477
  · exact exists_block_457_476 n h457 (Nat.lt_succ_iff.mp h477) hp1 hp2
  rcases Nat.lt_or_ge n 497 with h497 | h497
  · exact exists_block_477_496 n h477 (Nat.lt_succ_iff.mp h497) hp1 hp2
  rcases Nat.lt_or_ge n 517 with h517 | h517
  · exact exists_block_497_516 n h497 (Nat.lt_succ_iff.mp h517) hp1 hp2
  rcases Nat.lt_or_ge n 537 with h537 | h537
  · exact exists_block_517_536 n h517 (Nat.lt_succ_iff.mp h537) hp1 hp2
  rcases Nat.lt_or_ge n 557 with h557 | h557
  · exact exists_block_537_556 n h537 (Nat.lt_succ_iff.mp h557) hp1 hp2
  rcases Nat.lt_or_ge n 577 with h577 | h577
  · exact exists_block_557_576 n h557 (Nat.lt_succ_iff.mp h577) hp1 hp2
  rcases Nat.lt_or_ge n 597 with h597 | h597
  · exact exists_block_577_596 n h577 (Nat.lt_succ_iff.mp h597) hp1 hp2
  exact exists_block_597_600 n h597 hN hp1 hp2

def H1 : Prop :=
  ∀ n : ℕ, 256 < n → n ≤ 600 → (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1) → (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3) → ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1) → (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3) → ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3

theorem H1_holds : H1 := by
  intro n hn hN hp1 hp2
  exact exists_of_range n hn hN hp1 hp2

theorem main : H1 → H2 → OMA.R_OeisA262880_conjecture_1_R1_H2_R1.H4 := by
  intro h1 h2 n hn hp1 hp2
  rcases Nat.lt_or_ge 600 n with h | h
  · exact h2 n h hp1 hp2
  · exact h1 n hn h hp1 hp2

end OMA.R_OeisA262880_conjecture_1_R1_H2_R1_H4_R1
