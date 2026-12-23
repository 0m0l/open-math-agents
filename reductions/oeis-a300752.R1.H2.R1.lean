import OMAReductions.R_oeis_a300752_R1
import Mathlib

/-
  Every n with 300 < n ≤ 400 is an explicit sum of four squares in which
  x + 3 y + 5 z is a positive square and at least one of 3 x, y, z is a square.
  The leftover is the same claim for every n > 400.
-/

namespace OMA.R_oeis_a300752_R1_H2_R1

private theorem exists_301 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 301 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨2, 14, 1, 10, by decide, by decide, ⟨7, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
private theorem exists_302 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 302 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨1, 16, 3, 6, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inl ⟨4, by decide⟩)⟩
private theorem exists_303 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 303 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨2, 3, 1, 17, by decide, by decide, ⟨4, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
private theorem exists_304 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 304 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨4, 0, 12, 12, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_305 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 305 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 10, 14, 3, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_306 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 306 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 12, 9, 9, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_307 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 307 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨5, 5, 1, 16, by decide, by decide, ⟨5, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
private theorem exists_308 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 308 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨1, 1, 9, 15, by decide, by decide, ⟨7, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_309 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 309 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨7, 14, 0, 8, by decide, by decide, ⟨7, by decide⟩, Or.inr (Or.inr ⟨0, by decide⟩)⟩
private theorem exists_310 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 310 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 2, 15, 9, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_311 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 311 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨3, 9, 14, 5, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨3, by decide⟩⟩
private theorem exists_312 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 312 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 10, 14, 4, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_313 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 313 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 12, 0, 13, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_314 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 314 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 0, 5, 17, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_315 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 315 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 5, 17, 1, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_316 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 316 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨2, 4, 10, 14, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inl ⟨2, by decide⟩)⟩
private theorem exists_317 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 317 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 13, 2, 12, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_318 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 318 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 5, 2, 17, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_319 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 319 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨5, 2, 1, 17, by decide, by decide, ⟨4, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
private theorem exists_320 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 320 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨16, 0, 0, 8, by decide, by decide, ⟨4, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_321 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 321 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 10, 14, 5, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_322 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 322 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨2, 14, 1, 11, by decide, by decide, ⟨7, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
private theorem exists_323 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 323 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 5, 17, 3, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_324 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 324 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 8, 8, 14, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_325 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 325 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 12, 9, 10, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_326 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 326 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 3, 11, 14, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_327 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 327 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨1, 1, 1, 18, by decide, by decide, ⟨3, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_328 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 328 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 18, 2, 0, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_329 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 329 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 2, 6, 17, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_330 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 330 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 5, 17, 4, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_331 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 331 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨1, 5, 4, 17, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inr ⟨2, by decide⟩)⟩
private theorem exists_332 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 332 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 2, 2, 18, by decide, by decide, ⟨4, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_333 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 333 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 3, 0, 18, by decide, by decide, ⟨3, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_334 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 334 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 17, 6, 3, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_335 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 335 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨3, 1, 6, 17, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨3, by decide⟩⟩
private theorem exists_336 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 336 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨8, 4, 16, 0, by decide, by decide, ⟨10, by decide⟩, Or.inr (Or.inl ⟨2, by decide⟩)⟩
private theorem exists_337 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 337 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 7, 12, 12, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_338 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 338 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 13, 5, 12, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_339 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 339 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 5, 17, 5, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_340 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 340 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 12, 0, 14, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_341 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 341 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 17, 6, 4, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_342 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 342 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 13, 2, 13, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_343 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 343 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨1, 6, 9, 15, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_344 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 344 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 18, 2, 4, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_345 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 345 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 8, 5, 16, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_346 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 346 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 12, 9, 11, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_347 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 347 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 7, 3, 17, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_348 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 348 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨7, 1, 3, 17, by decide, by decide, ⟨5, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_349 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 349 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 0, 5, 18, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_350 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 350 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 2, 15, 11, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_351 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 351 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨3, 14, 11, 5, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨3, by decide⟩⟩
private theorem exists_352 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 352 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨8, 4, 16, 4, by decide, by decide, ⟨10, by decide⟩, Or.inr (Or.inl ⟨2, by decide⟩)⟩
private theorem exists_353 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 353 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 5, 2, 18, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_354 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 354 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨1, 8, 0, 17, by decide, by decide, ⟨5, by decide⟩, Or.inr (Or.inr ⟨0, by decide⟩)⟩
private theorem exists_355 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 355 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 3, 11, 15, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_356 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 356 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨3, 1, 15, 11, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨3, by decide⟩⟩
private theorem exists_357 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 357 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨1, 0, 16, 10, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_358 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 358 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨1, 10, 1, 16, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
private theorem exists_359 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 359 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨2, 9, 7, 15, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inl ⟨3, by decide⟩)⟩
private theorem exists_360 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 360 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 10, 14, 8, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_361 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 361 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 17, 6, 6, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_362 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 362 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 3, 8, 17, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_363 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 363 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 5, 17, 7, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_364 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 364 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 2, 6, 18, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_365 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 365 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨2, 6, 1, 18, by decide, by decide, ⟨5, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
private theorem exists_366 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 366 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨1, 5, 4, 18, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inr ⟨2, by decide⟩)⟩
private theorem exists_367 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 367 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨2, 1, 19, 1, by decide, by decide, ⟨10, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_368 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 368 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨8, 12, 4, 12, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inr ⟨2, by decide⟩)⟩
private theorem exists_369 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 369 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 2, 2, 19, by decide, by decide, ⟨4, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_370 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 370 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 3, 0, 19, by decide, by decide, ⟨3, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_371 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 371 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 15, 11, 5, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_372 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 372 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨1, 1, 9, 17, by decide, by decide, ⟨7, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_373 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 373 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 2, 15, 12, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_374 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 374 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 17, 6, 7, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_375 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 375 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨2, 1, 19, 3, by decide, by decide, ⟨10, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_376 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 376 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨2, 4, 10, 16, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inl ⟨2, by decide⟩)⟩
private theorem exists_377 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 377 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 10, 14, 9, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_378 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 378 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 5, 17, 8, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_379 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 379 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨3, 1, 15, 12, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨3, by decide⟩⟩
private theorem exists_380 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 380 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨3, 11, 9, 13, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨3, by decide⟩⟩
private theorem exists_381 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 381 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨8, 16, 5, 6, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inl ⟨4, by decide⟩)⟩
private theorem exists_382 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 382 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 7, 3, 18, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_383 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 383 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨3, 17, 2, 9, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨3, by decide⟩⟩
private theorem exists_384 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 384 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 8, 8, 16, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_385 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 385 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨2, 14, 4, 13, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inr ⟨2, by decide⟩)⟩
private theorem exists_386 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 386 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 0, 5, 19, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_387 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 387 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨1, 5, 0, 19, by decide, by decide, ⟨4, by decide⟩, Or.inr (Or.inr ⟨0, by decide⟩)⟩
private theorem exists_388 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 388 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨13, 1, 13, 7, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_389 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 389 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 7, 12, 14, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_390 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 390 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 5, 2, 19, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_391 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 391 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨1, 10, 1, 17, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
private theorem exists_392 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 392 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 18, 2, 8, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_393 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 393 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨2, 4, 7, 18, by decide, by decide, ⟨7, by decide⟩, Or.inr (Or.inl ⟨2, by decide⟩)⟩
private theorem exists_394 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 394 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 12, 9, 13, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_395 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 395 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 5, 17, 9, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_396 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 396 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 10, 14, 10, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_397 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 397 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 3, 8, 18, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_398 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 398 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 2, 15, 13, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_399 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 399 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨5, 18, 1, 7, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
private theorem exists_400 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 400 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) :=
  ⟨0, 0, 20, 0, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) := by
  interval_cases n
  · exact exists_301
  · exact exists_302
  · exact exists_303
  · exact exists_304
  · exact exists_305
  · exact exists_306
  · exact exists_307
  · exact exists_308
  · exact exists_309
  · exact exists_310
  · exact exists_311
  · exact exists_312
  · exact exists_313
  · exact exists_314
  · exact exists_315
  · exact exists_316
  · exact exists_317
  · exact exists_318
  · exact exists_319
  · exact exists_320
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) := by
  interval_cases n
  · exact exists_321
  · exact exists_322
  · exact exists_323
  · exact exists_324
  · exact exists_325
  · exact exists_326
  · exact exists_327
  · exact exists_328
  · exact exists_329
  · exact exists_330
  · exact exists_331
  · exact exists_332
  · exact exists_333
  · exact exists_334
  · exact exists_335
  · exact exists_336
  · exact exists_337
  · exact exists_338
  · exact exists_339
  · exact exists_340
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) := by
  interval_cases n
  · exact exists_341
  · exact exists_342
  · exact exists_343
  · exact exists_344
  · exact exists_345
  · exact exists_346
  · exact exists_347
  · exact exists_348
  · exact exists_349
  · exact exists_350
  · exact exists_351
  · exact exists_352
  · exact exists_353
  · exact exists_354
  · exact exists_355
  · exact exists_356
  · exact exists_357
  · exact exists_358
  · exact exists_359
  · exact exists_360
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) := by
  interval_cases n
  · exact exists_361
  · exact exists_362
  · exact exists_363
  · exact exists_364
  · exact exists_365
  · exact exists_366
  · exact exists_367
  · exact exists_368
  · exact exists_369
  · exact exists_370
  · exact exists_371
  · exact exists_372
  · exact exists_373
  · exact exists_374
  · exact exists_375
  · exact exists_376
  · exact exists_377
  · exact exists_378
  · exact exists_379
  · exact exists_380
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) := by
  interval_cases n
  · exact exists_381
  · exact exists_382
  · exact exists_383
  · exact exists_384
  · exact exists_385
  · exact exists_386
  · exact exists_387
  · exact exists_388
  · exact exists_389
  · exact exists_390
  · exact exists_391
  · exact exists_392
  · exact exists_393
  · exact exists_394
  · exact exists_395
  · exact exists_396
  · exact exists_397
  · exact exists_398
  · exact exists_399
  · exact exists_400

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 400) :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) := by
  have hlo : 301 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 400 := hN
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hlo (Nat.lt_succ_iff.mp hcut321)
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341)
  rcases Nat.lt_or_ge n 361 with hcut361 | hcut361
  · exact exists_block_341_360 n hcut341 (Nat.lt_succ_iff.mp hcut361)
  rcases Nat.lt_or_ge n 381 with hcut381 | hcut381
  · exact exists_block_361_380 n hcut361 (Nat.lt_succ_iff.mp hcut381)
  exact exists_block_381_400 n hcut381 hhi

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 400 →
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z)

def H2 : Prop :=
  ∀ n : ℕ, 400 < n →
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a300752_R1.H2 := by
  intro h1 h2 n hn _hn1
  rcases Nat.lt_or_ge 400 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a300752_R1_H2_R1
