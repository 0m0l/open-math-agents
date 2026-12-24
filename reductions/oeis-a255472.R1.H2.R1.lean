import OMAReductions.R_oeis_a255472_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 has 2n = p + q, primes p ≤ q, one of them in A023201.
-/

namespace OMA.R_oeis_a255472_R1_H2_R1

open OMA.S_oeis_a255472
private theorem exists_301 :
    3 < 301 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 301 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 571, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_302 :
    3 < 302 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 302 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 601, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_303 :
    3 < 303 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 303 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 601, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_304 :
    3 < 304 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 304 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 601, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_305 :
    3 < 305 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 305 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 607, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_306 :
    3 < 306 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 306 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 607, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_307 :
    3 < 307 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 307 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 607, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_308 :
    3 < 308 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 308 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 613, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_309 :
    3 < 309 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 309 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 613, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_310 :
    3 < 310 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 310 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 613, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_311 :
    3 < 311 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 311 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 617, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_312 :
    3 < 312 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 312 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 619, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_313 :
    3 < 313 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 313 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 619, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_314 :
    3 < 314 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 314 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 617, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_315 :
    3 < 315 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 315 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 619, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_316 :
    3 < 316 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 316 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 619, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_317 :
    3 < 317 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 317 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 617, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_318 :
    3 < 318 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 318 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 631, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_319 :
    3 < 319 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 319 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 631, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_320 :
    3 < 320 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 320 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 617, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_321 :
    3 < 321 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 321 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 631, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_322 :
    3 < 322 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 322 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 641, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_323 :
    3 < 323 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 323 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 641, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_324 :
    3 < 324 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 324 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 643, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_325 :
    3 < 325 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 325 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 647, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_326 :
    3 < 326 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 326 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 647, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_327 :
    3 < 327 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 327 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 647, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_328 :
    3 < 328 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 328 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 653, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_329 :
    3 < 329 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 329 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 653, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_330 :
    3 < 330 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 330 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 653, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_331 :
    3 < 331 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 331 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 631, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_332 :
    3 < 332 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 332 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 659, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_333 :
    3 < 333 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 333 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 661, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_334 :
    3 < 334 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 334 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 661, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_335 :
    3 < 335 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 335 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 659, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_336 :
    3 < 336 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 336 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 661, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_337 :
    3 < 337 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 337 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 661, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_338 :
    3 < 338 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 338 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 659, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_339 :
    3 < 339 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 339 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 673, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_340 :
    3 < 340 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 340 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 677, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_341 :
    3 < 341 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 341 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 677, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_342 :
    3 < 342 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 342 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 677, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_343 :
    3 < 343 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 343 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 673, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_344 :
    3 < 344 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 344 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 683, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_345 :
    3 < 345 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 345 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 683, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_346 :
    3 < 346 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 346 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 661, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_347 :
    3 < 347 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 347 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 683, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_348 :
    3 < 348 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 348 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 691, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_349 :
    3 < 349 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 349 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 691, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_350 :
    3 < 350 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 350 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 683, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_351 :
    3 < 351 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 351 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 691, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_352 :
    3 < 352 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 352 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 691, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_353 :
    3 < 353 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 353 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 701, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_354 :
    3 < 354 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 354 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 701, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_355 :
    3 < 355 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 355 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨37, 673, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_356 :
    3 < 356 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 356 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 701, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_357 :
    3 < 357 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 357 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 709, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_358 :
    3 < 358 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 358 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 709, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_359 :
    3 < 359 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 359 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 701, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_360 :
    3 < 360 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 360 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 709, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_361 :
    3 < 361 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 361 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 709, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_362 :
    3 < 362 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 362 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 719, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_363 :
    3 < 363 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 363 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 719, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_364 :
    3 < 364 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 364 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨37, 691, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_365 :
    3 < 365 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 365 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 727, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_366 :
    3 < 366 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 366 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 727, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_367 :
    3 < 367 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 367 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 727, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_368 :
    3 < 368 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 368 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 733, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_369 :
    3 < 369 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 369 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 733, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_370 :
    3 < 370 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 370 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 733, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_371 :
    3 < 371 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 371 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 719, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_372 :
    3 < 372 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 372 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 739, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_373 :
    3 < 373 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 373 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 739, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_374 :
    3 < 374 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 374 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 743, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_375 :
    3 < 375 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 375 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 743, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_376 :
    3 < 376 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 376 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 739, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_377 :
    3 < 377 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 377 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 751, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_378 :
    3 < 378 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 378 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 751, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_379 :
    3 < 379 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 379 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 751, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_380 :
    3 < 380 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 380 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 743, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_381 :
    3 < 381 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 381 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 757, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_382 :
    3 < 382 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 382 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 757, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_383 :
    3 < 383 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 383 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 761, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_384 :
    3 < 384 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 384 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 761, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_385 :
    3 < 385 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 385 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 757, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_386 :
    3 < 386 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 386 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 761, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_387 :
    3 < 387 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 387 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 769, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_388 :
    3 < 388 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 388 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 769, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_389 :
    3 < 389 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 389 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 773, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_390 :
    3 < 390 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 390 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 773, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_391 :
    3 < 391 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 391 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 769, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_392 :
    3 < 392 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 392 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 773, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_393 :
    3 < 393 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 393 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 773, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_394 :
    3 < 394 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 394 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 757, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_395 :
    3 < 395 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 395 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 773, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_396 :
    3 < 396 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 396 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 787, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_397 :
    3 < 397 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 397 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 787, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_398 :
    3 < 398 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 398 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 773, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_399 :
    3 < 399 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 399 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 787, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_400 :
    3 < 400 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 400 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 787, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_401 :
    3 < 401 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 401 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 797, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_402 :
    3 < 402 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 402 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 797, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_403 :
    3 < 403 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 403 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨37, 769, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_404 :
    3 < 404 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 404 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 797, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_405 :
    3 < 405 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 405 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 797, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_406 :
    3 < 406 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 406 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨61, 751, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_407 :
    3 < 407 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 407 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 809, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_408 :
    3 < 408 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 408 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 811, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_409 :
    3 < 409 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 409 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 811, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_410 :
    3 < 410 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 410 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 809, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_411 :
    3 < 411 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 411 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 811, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_412 :
    3 < 412 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 412 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 821, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_413 :
    3 < 413 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 413 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 823, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_414 :
    3 < 414 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 414 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 823, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_415 :
    3 < 415 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 415 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 823, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_416 :
    3 < 416 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 416 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 827, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_417 :
    3 < 417 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 417 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 829, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_418 :
    3 < 418 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 418 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 829, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_419 :
    3 < 419 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 419 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 827, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_420 :
    3 < 420 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 420 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 829, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_421 :
    3 < 421 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 421 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 829, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_422 :
    3 < 422 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 422 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 839, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_423 :
    3 < 423 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 423 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 839, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_424 :
    3 < 424 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 424 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨37, 811, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_425 :
    3 < 425 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 425 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 839, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_426 :
    3 < 426 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 426 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 839, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_427 :
    3 < 427 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 427 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 823, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_428 :
    3 < 428 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 428 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 853, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_429 :
    3 < 429 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 429 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 853, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_430 :
    3 < 430 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 430 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 857, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_431 :
    3 < 431 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 431 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 857, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_432 :
    3 < 432 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 432 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 859, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_433 :
    3 < 433 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 433 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 859, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_434 :
    3 < 434 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 434 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 863, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_435 :
    3 < 435 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 435 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 863, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_436 :
    3 < 436 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 436 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 859, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_437 :
    3 < 437 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 437 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 863, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_438 :
    3 < 438 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 438 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 863, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_439 :
    3 < 439 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 439 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨67, 811, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_440 :
    3 < 440 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 440 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 877, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_441 :
    3 < 441 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 441 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 877, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_442 :
    3 < 442 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 442 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 881, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_443 :
    3 < 443 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 443 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 881, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_444 :
    3 < 444 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 444 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 883, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_445 :
    3 < 445 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 445 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 883, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_446 :
    3 < 446 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 446 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 887, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_447 :
    3 < 447 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 447 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 887, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_448 :
    3 < 448 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 448 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 883, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_449 :
    3 < 449 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 449 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 887, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_450 :
    3 < 450 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 450 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 887, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
  ∀ n : ℕ, 300 < n → n ≤ 450 →
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q)

def H2 : Prop :=
  ∀ n : ℕ, 450 < n →
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a255472_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a255472_R1_H2_R1
