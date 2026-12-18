import OMAReductions.R_oeis_a179892_R1
import Mathlib

open OMA.S_oeis_a179892

/-
  Every odd n with 300 < n ≤ 450 is a sum of three distinct twin-prime members.
  The leftover is the same claim for every n > 450.
-/

namespace OMA.R_oeis_a179892_R1_H2_R1

private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_41 : Nat.Prime 41 := by norm_num
private theorem prime_43 : Nat.Prime 43 := by norm_num
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem prime_61 : Nat.Prime 61 := by norm_num
private theorem prime_71 : Nat.Prime 71 := by norm_num
private theorem prime_73 : Nat.Prime 73 := by norm_num
private theorem prime_101 : Nat.Prime 101 := by norm_num
private theorem prime_103 : Nat.Prime 103 := by norm_num
private theorem prime_107 : Nat.Prime 107 := by norm_num
private theorem prime_109 : Nat.Prime 109 := by norm_num
private theorem prime_197 : Nat.Prime 197 := by norm_num
private theorem prime_199 : Nat.Prime 199 := by norm_num
private theorem prime_227 : Nat.Prime 227 := by norm_num
private theorem prime_229 : Nat.Prime 229 := by norm_num
private theorem prime_239 : Nat.Prime 239 := by norm_num
private theorem prime_241 : Nat.Prime 241 := by norm_num
private theorem prime_281 : Nat.Prime 281 := by norm_num
private theorem prime_283 : Nat.Prime 283 := by norm_num
private theorem prime_311 : Nat.Prime 311 := by norm_num
private theorem prime_313 : Nat.Prime 313 := by norm_num
private theorem prime_347 : Nat.Prime 347 := by norm_num
private theorem prime_349 : Nat.Prime 349 := by norm_num
private theorem prime_419 : Nat.Prime 419 := by norm_num
private theorem prime_421 : Nat.Prime 421 := by norm_num
private theorem prime_431 : Nat.Prime 431 := by norm_num
private theorem prime_433 : Nat.Prime 433 := by norm_num

private theorem exists_301 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 301 := by
  refine ⟨3, 17, 281, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_17, Or.inl prime_19⟩, ⟨prime_281, Or.inl prime_283⟩,
    by decide, by decide, by decide⟩
private theorem exists_303 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 303 := by
  refine ⟨3, 17, 283, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_17, Or.inl prime_19⟩, ⟨prime_283, Or.inr ⟨by decide, prime_281⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_305 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 305 := by
  refine ⟨3, 19, 283, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_19, Or.inr ⟨by decide, prime_17⟩⟩, ⟨prime_283, Or.inr ⟨by decide, prime_281⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_307 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 307 := by
  refine ⟨3, 107, 197, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_107, Or.inl prime_109⟩, ⟨prime_197, Or.inl prime_199⟩,
    by decide, by decide, by decide⟩
private theorem exists_309 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 309 := by
  refine ⟨3, 107, 199, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_107, Or.inl prime_109⟩, ⟨prime_199, Or.inr ⟨by decide, prime_197⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_311 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 311 := by
  refine ⟨3, 109, 199, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_109, Or.inr ⟨by decide, prime_107⟩⟩, ⟨prime_199, Or.inr ⟨by decide, prime_197⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_313 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 313 := by
  refine ⟨3, 29, 281, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_29, Or.inl prime_31⟩, ⟨prime_281, Or.inl prime_283⟩,
    by decide, by decide, by decide⟩
private theorem exists_315 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 315 := by
  refine ⟨3, 29, 283, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_29, Or.inl prime_31⟩, ⟨prime_283, Or.inr ⟨by decide, prime_281⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_317 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 317 := by
  refine ⟨3, 31, 283, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_31, Or.inr ⟨by decide, prime_29⟩⟩, ⟨prime_283, Or.inr ⟨by decide, prime_281⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_319 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 319 := by
  refine ⟨3, 5, 311, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_5, Or.inl prime_7⟩, ⟨prime_311, Or.inl prime_313⟩,
    by decide, by decide, by decide⟩
private theorem exists_321 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 321 := by
  refine ⟨3, 5, 313, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_5, Or.inl prime_7⟩, ⟨prime_313, Or.inr ⟨by decide, prime_311⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_323 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 323 := by
  refine ⟨3, 7, 313, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_7, Or.inr ⟨by decide, prime_5⟩⟩, ⟨prime_313, Or.inr ⟨by decide, prime_311⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_325 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 325 := by
  refine ⟨3, 11, 311, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_11, Or.inl prime_13⟩, ⟨prime_311, Or.inl prime_313⟩,
    by decide, by decide, by decide⟩
private theorem exists_327 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 327 := by
  refine ⟨3, 11, 313, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_11, Or.inl prime_13⟩, ⟨prime_313, Or.inr ⟨by decide, prime_311⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_329 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 329 := by
  refine ⟨3, 13, 313, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_13, Or.inr ⟨by decide, prime_11⟩⟩, ⟨prime_313, Or.inr ⟨by decide, prime_311⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_331 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 331 := by
  refine ⟨3, 17, 311, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_17, Or.inl prime_19⟩, ⟨prime_311, Or.inl prime_313⟩,
    by decide, by decide, by decide⟩
private theorem exists_333 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 333 := by
  refine ⟨3, 17, 313, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_17, Or.inl prime_19⟩, ⟨prime_313, Or.inr ⟨by decide, prime_311⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_335 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 335 := by
  refine ⟨3, 19, 313, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_19, Or.inr ⟨by decide, prime_17⟩⟩, ⟨prime_313, Or.inr ⟨by decide, prime_311⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_337 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 337 := by
  refine ⟨3, 107, 227, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_107, Or.inl prime_109⟩, ⟨prime_227, Or.inl prime_229⟩,
    by decide, by decide, by decide⟩
private theorem exists_339 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 339 := by
  refine ⟨3, 107, 229, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_107, Or.inl prime_109⟩, ⟨prime_229, Or.inr ⟨by decide, prime_227⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_341 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 341 := by
  refine ⟨3, 109, 229, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_109, Or.inr ⟨by decide, prime_107⟩⟩, ⟨prime_229, Or.inr ⟨by decide, prime_227⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_343 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 343 := by
  refine ⟨3, 29, 311, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_29, Or.inl prime_31⟩, ⟨prime_311, Or.inl prime_313⟩,
    by decide, by decide, by decide⟩
private theorem exists_345 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 345 := by
  refine ⟨3, 29, 313, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_29, Or.inl prime_31⟩, ⟨prime_313, Or.inr ⟨by decide, prime_311⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_347 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 347 := by
  refine ⟨3, 31, 313, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_31, Or.inr ⟨by decide, prime_29⟩⟩, ⟨prime_313, Or.inr ⟨by decide, prime_311⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_349 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 349 := by
  refine ⟨3, 107, 239, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_107, Or.inl prime_109⟩, ⟨prime_239, Or.inl prime_241⟩,
    by decide, by decide, by decide⟩
private theorem exists_351 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 351 := by
  refine ⟨3, 107, 241, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_107, Or.inl prime_109⟩, ⟨prime_241, Or.inr ⟨by decide, prime_239⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_353 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 353 := by
  refine ⟨3, 109, 241, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_109, Or.inr ⟨by decide, prime_107⟩⟩, ⟨prime_241, Or.inr ⟨by decide, prime_239⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_355 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 355 := by
  refine ⟨3, 5, 347, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_5, Or.inl prime_7⟩, ⟨prime_347, Or.inl prime_349⟩,
    by decide, by decide, by decide⟩
private theorem exists_357 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 357 := by
  refine ⟨3, 5, 349, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_5, Or.inl prime_7⟩, ⟨prime_349, Or.inr ⟨by decide, prime_347⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_359 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 359 := by
  refine ⟨3, 7, 349, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_7, Or.inr ⟨by decide, prime_5⟩⟩, ⟨prime_349, Or.inr ⟨by decide, prime_347⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_361 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 361 := by
  refine ⟨3, 11, 347, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_11, Or.inl prime_13⟩, ⟨prime_347, Or.inl prime_349⟩,
    by decide, by decide, by decide⟩
private theorem exists_363 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 363 := by
  refine ⟨3, 11, 349, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_11, Or.inl prime_13⟩, ⟨prime_349, Or.inr ⟨by decide, prime_347⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_365 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 365 := by
  refine ⟨3, 13, 349, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_13, Or.inr ⟨by decide, prime_11⟩⟩, ⟨prime_349, Or.inr ⟨by decide, prime_347⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_367 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 367 := by
  refine ⟨3, 17, 347, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_17, Or.inl prime_19⟩, ⟨prime_347, Or.inl prime_349⟩,
    by decide, by decide, by decide⟩
private theorem exists_369 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 369 := by
  refine ⟨3, 17, 349, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_17, Or.inl prime_19⟩, ⟨prime_349, Or.inr ⟨by decide, prime_347⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_371 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 371 := by
  refine ⟨3, 19, 349, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_19, Or.inr ⟨by decide, prime_17⟩⟩, ⟨prime_349, Or.inr ⟨by decide, prime_347⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_373 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 373 := by
  refine ⟨3, 59, 311, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_59, Or.inl prime_61⟩, ⟨prime_311, Or.inl prime_313⟩,
    by decide, by decide, by decide⟩
private theorem exists_375 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 375 := by
  refine ⟨3, 59, 313, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_59, Or.inl prime_61⟩, ⟨prime_313, Or.inr ⟨by decide, prime_311⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_377 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 377 := by
  refine ⟨3, 61, 313, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_61, Or.inr ⟨by decide, prime_59⟩⟩, ⟨prime_313, Or.inr ⟨by decide, prime_311⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_379 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 379 := by
  refine ⟨3, 29, 347, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_29, Or.inl prime_31⟩, ⟨prime_347, Or.inl prime_349⟩,
    by decide, by decide, by decide⟩
private theorem exists_381 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 381 := by
  refine ⟨3, 29, 349, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_29, Or.inl prime_31⟩, ⟨prime_349, Or.inr ⟨by decide, prime_347⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_383 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 383 := by
  refine ⟨3, 31, 349, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_31, Or.inr ⟨by decide, prime_29⟩⟩, ⟨prime_349, Or.inr ⟨by decide, prime_347⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_385 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 385 := by
  refine ⟨3, 71, 311, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_71, Or.inl prime_73⟩, ⟨prime_311, Or.inl prime_313⟩,
    by decide, by decide, by decide⟩
private theorem exists_387 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 387 := by
  refine ⟨3, 71, 313, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_71, Or.inl prime_73⟩, ⟨prime_313, Or.inr ⟨by decide, prime_311⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_389 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 389 := by
  refine ⟨3, 73, 313, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_73, Or.inr ⟨by decide, prime_71⟩⟩, ⟨prime_313, Or.inr ⟨by decide, prime_311⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_391 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 391 := by
  refine ⟨3, 41, 347, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_41, Or.inl prime_43⟩, ⟨prime_347, Or.inl prime_349⟩,
    by decide, by decide, by decide⟩
private theorem exists_393 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 393 := by
  refine ⟨3, 41, 349, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_41, Or.inl prime_43⟩, ⟨prime_349, Or.inr ⟨by decide, prime_347⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_395 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 395 := by
  refine ⟨3, 43, 349, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_43, Or.inr ⟨by decide, prime_41⟩⟩, ⟨prime_349, Or.inr ⟨by decide, prime_347⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_397 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 397 := by
  refine ⟨5, 43, 349, ⟨prime_5, Or.inl prime_7⟩, ⟨prime_43, Or.inr ⟨by decide, prime_41⟩⟩, ⟨prime_349, Or.inr ⟨by decide, prime_347⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_399 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 399 := by
  refine ⟨3, 197, 199, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_197, Or.inl prime_199⟩, ⟨prime_199, Or.inr ⟨by decide, prime_197⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_401 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 401 := by
  refine ⟨5, 197, 199, ⟨prime_5, Or.inl prime_7⟩, ⟨prime_197, Or.inl prime_199⟩, ⟨prime_199, Or.inr ⟨by decide, prime_197⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_403 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 403 := by
  refine ⟨7, 197, 199, ⟨prime_7, Or.inr ⟨by decide, prime_5⟩⟩, ⟨prime_197, Or.inl prime_199⟩, ⟨prime_199, Or.inr ⟨by decide, prime_197⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_405 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 405 := by
  refine ⟨13, 43, 349, ⟨prime_13, Or.inr ⟨by decide, prime_11⟩⟩, ⟨prime_43, Or.inr ⟨by decide, prime_41⟩⟩, ⟨prime_349, Or.inr ⟨by decide, prime_347⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_407 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 407 := by
  refine ⟨11, 197, 199, ⟨prime_11, Or.inl prime_13⟩, ⟨prime_197, Or.inl prime_199⟩, ⟨prime_199, Or.inr ⟨by decide, prime_197⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_409 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 409 := by
  refine ⟨3, 59, 347, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_59, Or.inl prime_61⟩, ⟨prime_347, Or.inl prime_349⟩,
    by decide, by decide, by decide⟩
private theorem exists_411 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 411 := by
  refine ⟨3, 59, 349, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_59, Or.inl prime_61⟩, ⟨prime_349, Or.inr ⟨by decide, prime_347⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_413 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 413 := by
  refine ⟨3, 61, 349, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_61, Or.inr ⟨by decide, prime_59⟩⟩, ⟨prime_349, Or.inr ⟨by decide, prime_347⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_415 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 415 := by
  refine ⟨3, 101, 311, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_101, Or.inl prime_103⟩, ⟨prime_311, Or.inl prime_313⟩,
    by decide, by decide, by decide⟩
private theorem exists_417 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 417 := by
  refine ⟨3, 101, 313, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_101, Or.inl prime_103⟩, ⟨prime_313, Or.inr ⟨by decide, prime_311⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_419 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 419 := by
  refine ⟨3, 103, 313, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_103, Or.inr ⟨by decide, prime_101⟩⟩, ⟨prime_313, Or.inr ⟨by decide, prime_311⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_421 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 421 := by
  refine ⟨3, 71, 347, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_71, Or.inl prime_73⟩, ⟨prime_347, Or.inl prime_349⟩,
    by decide, by decide, by decide⟩
private theorem exists_423 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 423 := by
  refine ⟨3, 71, 349, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_71, Or.inl prime_73⟩, ⟨prime_349, Or.inr ⟨by decide, prime_347⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_425 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 425 := by
  refine ⟨3, 73, 349, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_73, Or.inr ⟨by decide, prime_71⟩⟩, ⟨prime_349, Or.inr ⟨by decide, prime_347⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_427 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 427 := by
  refine ⟨3, 5, 419, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_5, Or.inl prime_7⟩, ⟨prime_419, Or.inl prime_421⟩,
    by decide, by decide, by decide⟩
private theorem exists_429 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 429 := by
  refine ⟨3, 5, 421, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_5, Or.inl prime_7⟩, ⟨prime_421, Or.inr ⟨by decide, prime_419⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_431 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 431 := by
  refine ⟨3, 7, 421, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_7, Or.inr ⟨by decide, prime_5⟩⟩, ⟨prime_421, Or.inr ⟨by decide, prime_419⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_433 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 433 := by
  refine ⟨3, 11, 419, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_11, Or.inl prime_13⟩, ⟨prime_419, Or.inl prime_421⟩,
    by decide, by decide, by decide⟩
private theorem exists_435 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 435 := by
  refine ⟨3, 11, 421, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_11, Or.inl prime_13⟩, ⟨prime_421, Or.inr ⟨by decide, prime_419⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_437 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 437 := by
  refine ⟨3, 13, 421, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_13, Or.inr ⟨by decide, prime_11⟩⟩, ⟨prime_421, Or.inr ⟨by decide, prime_419⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_439 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 439 := by
  refine ⟨3, 5, 431, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_5, Or.inl prime_7⟩, ⟨prime_431, Or.inl prime_433⟩,
    by decide, by decide, by decide⟩
private theorem exists_441 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 441 := by
  refine ⟨3, 5, 433, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_5, Or.inl prime_7⟩, ⟨prime_433, Or.inr ⟨by decide, prime_431⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_443 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 443 := by
  refine ⟨3, 7, 433, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_7, Or.inr ⟨by decide, prime_5⟩⟩, ⟨prime_433, Or.inr ⟨by decide, prime_431⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_445 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 445 := by
  refine ⟨3, 11, 431, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_11, Or.inl prime_13⟩, ⟨prime_431, Or.inl prime_433⟩,
    by decide, by decide, by decide⟩
private theorem exists_447 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 447 := by
  refine ⟨3, 11, 433, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_11, Or.inl prime_13⟩, ⟨prime_433, Or.inr ⟨by decide, prime_431⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_449 :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = 449 := by
  refine ⟨3, 13, 433, ⟨prime_3, Or.inl prime_5⟩, ⟨prime_13, Or.inr ⟨by decide, prime_11⟩⟩, ⟨prime_433, Or.inr ⟨by decide, prime_431⟩⟩,
    by decide, by decide, by decide⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320)
    (h19 : 19 ≤ n) (hodd : Odd n) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_301
  · exact absurd hodd (by decide)
  · exact exists_303
  · exact absurd hodd (by decide)
  · exact exists_305
  · exact absurd hodd (by decide)
  · exact exists_307
  · exact absurd hodd (by decide)
  · exact exists_309
  · exact absurd hodd (by decide)
  · exact exists_311
  · exact absurd hodd (by decide)
  · exact exists_313
  · exact absurd hodd (by decide)
  · exact exists_315
  · exact absurd hodd (by decide)
  · exact exists_317
  · exact absurd hodd (by decide)
  · exact exists_319
  · exact absurd hodd (by decide)
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340)
    (h19 : 19 ≤ n) (hodd : Odd n) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_321
  · exact absurd hodd (by decide)
  · exact exists_323
  · exact absurd hodd (by decide)
  · exact exists_325
  · exact absurd hodd (by decide)
  · exact exists_327
  · exact absurd hodd (by decide)
  · exact exists_329
  · exact absurd hodd (by decide)
  · exact exists_331
  · exact absurd hodd (by decide)
  · exact exists_333
  · exact absurd hodd (by decide)
  · exact exists_335
  · exact absurd hodd (by decide)
  · exact exists_337
  · exact absurd hodd (by decide)
  · exact exists_339
  · exact absurd hodd (by decide)
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360)
    (h19 : 19 ≤ n) (hodd : Odd n) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_341
  · exact absurd hodd (by decide)
  · exact exists_343
  · exact absurd hodd (by decide)
  · exact exists_345
  · exact absurd hodd (by decide)
  · exact exists_347
  · exact absurd hodd (by decide)
  · exact exists_349
  · exact absurd hodd (by decide)
  · exact exists_351
  · exact absurd hodd (by decide)
  · exact exists_353
  · exact absurd hodd (by decide)
  · exact exists_355
  · exact absurd hodd (by decide)
  · exact exists_357
  · exact absurd hodd (by decide)
  · exact exists_359
  · exact absurd hodd (by decide)
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380)
    (h19 : 19 ≤ n) (hodd : Odd n) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_361
  · exact absurd hodd (by decide)
  · exact exists_363
  · exact absurd hodd (by decide)
  · exact exists_365
  · exact absurd hodd (by decide)
  · exact exists_367
  · exact absurd hodd (by decide)
  · exact exists_369
  · exact absurd hodd (by decide)
  · exact exists_371
  · exact absurd hodd (by decide)
  · exact exists_373
  · exact absurd hodd (by decide)
  · exact exists_375
  · exact absurd hodd (by decide)
  · exact exists_377
  · exact absurd hodd (by decide)
  · exact exists_379
  · exact absurd hodd (by decide)
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400)
    (h19 : 19 ≤ n) (hodd : Odd n) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_381
  · exact absurd hodd (by decide)
  · exact exists_383
  · exact absurd hodd (by decide)
  · exact exists_385
  · exact absurd hodd (by decide)
  · exact exists_387
  · exact absurd hodd (by decide)
  · exact exists_389
  · exact absurd hodd (by decide)
  · exact exists_391
  · exact absurd hodd (by decide)
  · exact exists_393
  · exact absurd hodd (by decide)
  · exact exists_395
  · exact absurd hodd (by decide)
  · exact exists_397
  · exact absurd hodd (by decide)
  · exact exists_399
  · exact absurd hodd (by decide)
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420)
    (h19 : 19 ≤ n) (hodd : Odd n) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_401
  · exact absurd hodd (by decide)
  · exact exists_403
  · exact absurd hodd (by decide)
  · exact exists_405
  · exact absurd hodd (by decide)
  · exact exists_407
  · exact absurd hodd (by decide)
  · exact exists_409
  · exact absurd hodd (by decide)
  · exact exists_411
  · exact absurd hodd (by decide)
  · exact exists_413
  · exact absurd hodd (by decide)
  · exact exists_415
  · exact absurd hodd (by decide)
  · exact exists_417
  · exact absurd hodd (by decide)
  · exact exists_419
  · exact absurd hodd (by decide)
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440)
    (h19 : 19 ≤ n) (hodd : Odd n) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_421
  · exact absurd hodd (by decide)
  · exact exists_423
  · exact absurd hodd (by decide)
  · exact exists_425
  · exact absurd hodd (by decide)
  · exact exists_427
  · exact absurd hodd (by decide)
  · exact exists_429
  · exact absurd hodd (by decide)
  · exact exists_431
  · exact absurd hodd (by decide)
  · exact exists_433
  · exact absurd hodd (by decide)
  · exact exists_435
  · exact absurd hodd (by decide)
  · exact exists_437
  · exact absurd hodd (by decide)
  · exact exists_439
  · exact absurd hodd (by decide)
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450)
    (h19 : 19 ≤ n) (hodd : Odd n) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_441
  · exact absurd hodd (by decide)
  · exact exists_443
  · exact absurd hodd (by decide)
  · exact exists_445
  · exact absurd hodd (by decide)
  · exact exists_447
  · exact absurd hodd (by decide)
  · exact exists_449
  · exact absurd hodd (by decide)

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450)
    (h19 : 19 ≤ n) (hodd : Odd n) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  have hlo : 301 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 450 := hN
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hlo (Nat.lt_succ_iff.mp hcut321) h19 hodd
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341) h19 hodd
  rcases Nat.lt_or_ge n 361 with hcut361 | hcut361
  · exact exists_block_341_360 n hcut341 (Nat.lt_succ_iff.mp hcut361) h19 hodd
  rcases Nat.lt_or_ge n 381 with hcut381 | hcut381
  · exact exists_block_361_380 n hcut361 (Nat.lt_succ_iff.mp hcut381) h19 hodd
  rcases Nat.lt_or_ge n 401 with hcut401 | hcut401
  · exact exists_block_381_400 n hcut381 (Nat.lt_succ_iff.mp hcut401) h19 hodd
  rcases Nat.lt_or_ge n 421 with hcut421 | hcut421
  · exact exists_block_401_420 n hcut401 (Nat.lt_succ_iff.mp hcut421) h19 hodd
  rcases Nat.lt_or_ge n 441 with hcut441 | hcut441
  · exact exists_block_421_440 n hcut421 (Nat.lt_succ_iff.mp hcut441) h19 hodd
  exact exists_block_441_450 n hcut441 hhi h19 hodd

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → 19 ≤ n → Odd n →
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = n

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → 19 ≤ n → Odd n →
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = n

theorem H1_holds : H1 := by
  intro n hn hN h19 hodd
  exact exists_of_range n hn hN h19 hodd

theorem main : H1 → H2 → OMA.R_oeis_a179892_R1.H2 := by
  intro h1 h2 n hn h19 hodd
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h h19 hodd
  · exact h1 n hn h h19 hodd

end OMA.R_oeis_a179892_R1_H2_R1

