import OMAReductions.R_oeis_a283929_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 is t + pq with t a twin prime and p < q primes.
  The leftover is every n > 450.
-/

namespace OMA.R_oeis_a283929_R1_H2_R1

open OMA.S_oeis_a283929

private theorem exists_301 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 301 :=
  ⟨3, 2, 149, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_302 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 302 :=
  ⟨3, 13, 23, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_303 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 303 :=
  ⟨5, 2, 149, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_304 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 304 :=
  ⟨3, 7, 43, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_305 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 305 :=
  ⟨3, 2, 151, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_306 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 306 :=
  ⟨3, 3, 101, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_307 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 307 :=
  ⟨5, 2, 151, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_308 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 308 :=
  ⟨3, 5, 61, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_309 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 309 :=
  ⟨7, 2, 151, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_310 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 310 :=
  ⟨5, 5, 61, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_311 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 311 :=
  ⟨13, 2, 149, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_312 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 312 :=
  ⟨3, 3, 103, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_313 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 313 :=
  ⟨11, 2, 151, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_314 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 314 :=
  ⟨5, 3, 103, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_315 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 315 :=
  ⟨13, 2, 151, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_316 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 316 :=
  ⟨7, 3, 103, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_317 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 317 :=
  ⟨3, 2, 157, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_318 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 318 :=
  ⟨13, 5, 61, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_319 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 319 :=
  ⟨5, 2, 157, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_320 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 320 :=
  ⟨11, 3, 103, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_321 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 321 :=
  ⟨7, 2, 157, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_322 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 322 :=
  ⟨3, 11, 29, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_323 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 323 :=
  ⟨61, 2, 131, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_324 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 324 :=
  ⟨3, 3, 107, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_325 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 325 :=
  ⟨11, 2, 157, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_326 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 326 :=
  ⟨3, 17, 19, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_327 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 327 :=
  ⟨13, 2, 157, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_328 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 328 :=
  ⟨5, 17, 19, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_329 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 329 :=
  ⟨3, 2, 163, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_330 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 330 :=
  ⟨3, 3, 109, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_331 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 331 :=
  ⟨5, 2, 163, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_332 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 332 :=
  ⟨3, 7, 47, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_333 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 333 :=
  ⟨7, 2, 163, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_334 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 334 :=
  ⟨5, 7, 47, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_335 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 335 :=
  ⟨61, 2, 137, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_336 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 336 :=
  ⟨7, 7, 47, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_337 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 337 :=
  ⟨3, 2, 167, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_338 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 338 :=
  ⟨3, 5, 67, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_339 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 339 :=
  ⟨5, 2, 167, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_340 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 340 :=
  ⟨5, 5, 67, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_341 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 341 :=
  ⟨7, 2, 167, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_342 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 342 :=
  ⟨3, 3, 113, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_343 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 343 :=
  ⟨17, 2, 163, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_344 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 344 :=
  ⟨3, 11, 31, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_345 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 345 :=
  ⟨11, 2, 167, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_346 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 346 :=
  ⟨5, 11, 31, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_347 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 347 :=
  ⟨13, 2, 167, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_348 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 348 :=
  ⟨7, 11, 31, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_349 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 349 :=
  ⟨3, 2, 173, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_350 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 350 :=
  ⟨11, 3, 113, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_351 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 351 :=
  ⟨5, 2, 173, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_352 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 352 :=
  ⟨11, 11, 31, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_353 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 353 :=
  ⟨7, 2, 173, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_354 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 354 :=
  ⟨13, 11, 31, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_355 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 355 :=
  ⟨29, 2, 163, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_356 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 356 :=
  ⟨17, 3, 113, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_357 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 357 :=
  ⟨11, 2, 173, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_358 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 358 :=
  ⟨3, 5, 71, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_359 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 359 :=
  ⟨13, 2, 173, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_360 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 360 :=
  ⟨5, 5, 71, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_361 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 361 :=
  ⟨3, 2, 179, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_362 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 362 :=
  ⟨7, 5, 71, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_363 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 363 :=
  ⟨5, 2, 179, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_364 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 364 :=
  ⟨29, 5, 67, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_365 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 365 :=
  ⟨3, 2, 181, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_366 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 366 :=
  ⟨11, 5, 71, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_367 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 367 :=
  ⟨5, 2, 181, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_368 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 368 :=
  ⟨3, 5, 73, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_369 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 369 :=
  ⟨7, 2, 181, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_370 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 370 :=
  ⟨5, 5, 73, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_371 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 371 :=
  ⟨13, 2, 179, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_372 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 372 :=
  ⟨7, 5, 73, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_373 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 373 :=
  ⟨11, 2, 181, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_374 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 374 :=
  ⟨3, 7, 53, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_375 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 375 :=
  ⟨13, 2, 181, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_376 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 376 :=
  ⟨5, 7, 53, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_377 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 377 :=
  ⟨19, 2, 179, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_378 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 378 :=
  ⟨7, 7, 53, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_379 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 379 :=
  ⟨17, 2, 181, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_380 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 380 :=
  ⟨3, 13, 29, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_381 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 381 :=
  ⟨19, 2, 181, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_382 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 382 :=
  ⟨5, 13, 29, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_383 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 383 :=
  ⟨109, 2, 137, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_384 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 384 :=
  ⟨3, 3, 127, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_385 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 385 :=
  ⟨3, 2, 191, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_386 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 386 :=
  ⟨5, 3, 127, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_387 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 387 :=
  ⟨5, 2, 191, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_388 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 388 :=
  ⟨7, 3, 127, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_389 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 389 :=
  ⟨3, 2, 193, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_390 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 390 :=
  ⟨13, 13, 29, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_391 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 391 :=
  ⟨5, 2, 193, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_392 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 392 :=
  ⟨11, 3, 127, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_393 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 393 :=
  ⟨7, 2, 193, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_394 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 394 :=
  ⟨3, 17, 23, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_395 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 395 :=
  ⟨13, 2, 191, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_396 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 396 :=
  ⟨3, 3, 131, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_397 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 397 :=
  ⟨3, 2, 197, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_398 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 398 :=
  ⟨3, 5, 79, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_399 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 399 :=
  ⟨5, 2, 197, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_400 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 400 :=
  ⟨5, 5, 79, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_401 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 401 :=
  ⟨3, 2, 199, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_402 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 402 :=
  ⟨7, 5, 79, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_403 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 403 :=
  ⟨5, 2, 199, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_404 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 404 :=
  ⟨11, 3, 131, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_405 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 405 :=
  ⟨7, 2, 199, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_406 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 406 :=
  ⟨3, 13, 31, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_407 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 407 :=
  ⟨13, 2, 197, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_408 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 408 :=
  ⟨5, 13, 31, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_409 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 409 :=
  ⟨11, 2, 199, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_410 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 410 :=
  ⟨3, 11, 37, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_411 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 411 :=
  ⟨13, 2, 199, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_412 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 412 :=
  ⟨5, 11, 37, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_413 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 413 :=
  ⟨19, 2, 197, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_414 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 414 :=
  ⟨3, 3, 137, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_415 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 415 :=
  ⟨17, 2, 199, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_416 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 416 :=
  ⟨3, 7, 59, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_417 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 417 :=
  ⟨19, 2, 199, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_418 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 418 :=
  ⟨3, 5, 83, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_419 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 419 :=
  ⟨61, 2, 179, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_420 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 420 :=
  ⟨3, 3, 139, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_421 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 421 :=
  ⟨59, 2, 181, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_422 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 422 :=
  ⟨5, 3, 139, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_423 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 423 :=
  ⟨29, 2, 197, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_424 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 424 :=
  ⟨7, 3, 139, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_425 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 425 :=
  ⟨3, 2, 211, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_426 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 426 :=
  ⟨11, 5, 83, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_427 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 427 :=
  ⟨5, 2, 211, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_428 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 428 :=
  ⟨11, 3, 139, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_429 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 429 :=
  ⟨7, 2, 211, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_430 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 430 :=
  ⟨3, 7, 61, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_431 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 431 :=
  ⟨73, 2, 179, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_432 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 432 :=
  ⟨5, 7, 61, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_433 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 433 :=
  ⟨11, 2, 211, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_434 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 434 :=
  ⟨7, 7, 61, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_435 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 435 :=
  ⟨13, 2, 211, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_436 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 436 :=
  ⟨19, 3, 139, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_437 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 437 :=
  ⟨43, 2, 197, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_438 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 438 :=
  ⟨11, 7, 61, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_439 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 439 :=
  ⟨17, 2, 211, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_440 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 440 :=
  ⟨3, 19, 23, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_441 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 441 :=
  ⟨19, 2, 211, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_442 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 442 :=
  ⟨5, 19, 23, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_443 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 443 :=
  ⟨61, 2, 191, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_444 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 444 :=
  ⟨7, 19, 23, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_445 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 445 :=
  ⟨59, 2, 193, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_446 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 446 :=
  ⟨19, 7, 61, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_447 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 447 :=
  ⟨61, 2, 193, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_448 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 448 :=
  ⟨3, 5, 89, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_449 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 449 :=
  ⟨3, 2, 223, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_450 :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      t + p * q = 450 :=
  ⟨3, 3, 149, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by decide, by decide⟩
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = n := by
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
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = n := by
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
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = n := by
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
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = n := by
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
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = n := by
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
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = n := by
  interval_cases n
  · exact exists_401
  · exact exists_402
  · exact exists_403
  · exact exists_404
  · exact exists_405
  · exact exists_406
  · exact exists_407
  · exact exists_408
  · exact exists_409
  · exact exists_410
  · exact exists_411
  · exact exists_412
  · exact exists_413
  · exact exists_414
  · exact exists_415
  · exact exists_416
  · exact exists_417
  · exact exists_418
  · exact exists_419
  · exact exists_420
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = n := by
  interval_cases n
  · exact exists_421
  · exact exists_422
  · exact exists_423
  · exact exists_424
  · exact exists_425
  · exact exists_426
  · exact exists_427
  · exact exists_428
  · exact exists_429
  · exact exists_430
  · exact exists_431
  · exact exists_432
  · exact exists_433
  · exact exists_434
  · exact exists_435
  · exact exists_436
  · exact exists_437
  · exact exists_438
  · exact exists_439
  · exact exists_440
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = n := by
  interval_cases n
  · exact exists_441
  · exact exists_442
  · exact exists_443
  · exact exists_444
  · exact exists_445
  · exact exists_446
  · exact exists_447
  · exact exists_448
  · exact exists_449
  · exact exists_450

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) :
    ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = n := by
  rcases Nat.lt_or_ge n 321 with h321 | h321
  · exact exists_block_301_320 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h321)
  rcases Nat.lt_or_ge n 341 with h341 | h341
  · exact exists_block_321_340 n h321 (Nat.lt_succ_iff.mp h341)
  rcases Nat.lt_or_ge n 361 with h361 | h361
  · exact exists_block_341_360 n h341 (Nat.lt_succ_iff.mp h361)
  rcases Nat.lt_or_ge n 381 with h381 | h381
  · exact exists_block_361_380 n h361 (Nat.lt_succ_iff.mp h381)
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact exists_block_381_400 n h381 (Nat.lt_succ_iff.mp h401)
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact exists_block_401_420 n h401 (Nat.lt_succ_iff.mp h421)
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n h421 (Nat.lt_succ_iff.mp h441)
  exact exists_block_441_450 n h441 hN

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → (30 < n → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = n)

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → (30 < n → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = n)

theorem H1_holds : H1 := by
  intro n hn hN _
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a283929_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a283929_R1_H2_R1
