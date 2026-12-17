import OMAReductions.R_oeis_a290935_R1
import Mathlib

/-
  Every n with 300 < n ≤ 400 has an explicit four-square representation of 2 n + 1
  whose companion form Q = x ^ 2 + 3 y ^ 2 + 5 z ^ 2 + 7 w ^ 2 is an odd prime
  with Q - 2 also prime. The leftover is the same claim for every n > 400.
-/

namespace OMA.R_oeis_a290935_R1_H2_R1

private theorem prime_2081 : Nat.Prime 2081 := by norm_num
private theorem prime_2083 : Nat.Prime 2083 := by norm_num
private theorem prime_2381 : Nat.Prime 2381 := by norm_num
private theorem prime_2383 : Nat.Prime 2383 := by norm_num
private theorem prime_2549 : Nat.Prime 2549 := by norm_num
private theorem prime_2551 : Nat.Prime 2551 := by norm_num
private theorem prime_2789 : Nat.Prime 2789 := by norm_num
private theorem prime_2791 : Nat.Prime 2791 := by norm_num
private theorem prime_2969 : Nat.Prime 2969 := by norm_num
private theorem prime_2971 : Nat.Prime 2971 := by norm_num
private theorem prime_2999 : Nat.Prime 2999 := by norm_num
private theorem prime_3001 : Nat.Prime 3001 := by norm_num
private theorem prime_3119 : Nat.Prime 3119 := by norm_num
private theorem prime_3121 : Nat.Prime 3121 := by norm_num
private theorem prime_3167 : Nat.Prime 3167 := by norm_num
private theorem prime_3169 : Nat.Prime 3169 := by norm_num
private theorem prime_3251 : Nat.Prime 3251 := by norm_num
private theorem prime_3253 : Nat.Prime 3253 := by norm_num
private theorem prime_3299 : Nat.Prime 3299 := by norm_num
private theorem prime_3301 : Nat.Prime 3301 := by norm_num
private theorem prime_3329 : Nat.Prime 3329 := by norm_num
private theorem prime_3331 : Nat.Prime 3331 := by norm_num
private theorem prime_3359 : Nat.Prime 3359 := by norm_num
private theorem prime_3361 : Nat.Prime 3361 := by norm_num
private theorem prime_3371 : Nat.Prime 3371 := by norm_num
private theorem prime_3373 : Nat.Prime 3373 := by norm_num
private theorem prime_3389 : Nat.Prime 3389 := by norm_num
private theorem prime_3391 : Nat.Prime 3391 := by norm_num
private theorem prime_3461 : Nat.Prime 3461 := by norm_num
private theorem prime_3463 : Nat.Prime 3463 := by norm_num
private theorem prime_3467 : Nat.Prime 3467 := by norm_num
private theorem prime_3469 : Nat.Prime 3469 := by norm_num
private theorem prime_3527 : Nat.Prime 3527 := by norm_num
private theorem prime_3529 : Nat.Prime 3529 := by norm_num
private theorem prime_3539 : Nat.Prime 3539 := by norm_num
private theorem prime_3541 : Nat.Prime 3541 := by norm_num
private theorem prime_3557 : Nat.Prime 3557 := by norm_num
private theorem prime_3559 : Nat.Prime 3559 := by norm_num
private theorem prime_3581 : Nat.Prime 3581 := by norm_num
private theorem prime_3583 : Nat.Prime 3583 := by norm_num
private theorem prime_3671 : Nat.Prime 3671 := by norm_num
private theorem prime_3673 : Nat.Prime 3673 := by norm_num
private theorem prime_3767 : Nat.Prime 3767 := by norm_num
private theorem prime_3769 : Nat.Prime 3769 := by norm_num
private theorem prime_3821 : Nat.Prime 3821 := by norm_num
private theorem prime_3823 : Nat.Prime 3823 := by norm_num
private theorem prime_3851 : Nat.Prime 3851 := by norm_num
private theorem prime_3853 : Nat.Prime 3853 := by norm_num
private theorem prime_3917 : Nat.Prime 3917 := by norm_num
private theorem prime_3919 : Nat.Prime 3919 := by norm_num
private theorem prime_4001 : Nat.Prime 4001 := by norm_num
private theorem prime_4003 : Nat.Prime 4003 := by norm_num
private theorem prime_4019 : Nat.Prime 4019 := by norm_num
private theorem prime_4021 : Nat.Prime 4021 := by norm_num
private theorem prime_4049 : Nat.Prime 4049 := by norm_num
private theorem prime_4051 : Nat.Prime 4051 := by norm_num
private theorem prime_4091 : Nat.Prime 4091 := by norm_num
private theorem prime_4093 : Nat.Prime 4093 := by norm_num
private theorem prime_4127 : Nat.Prime 4127 := by norm_num
private theorem prime_4129 : Nat.Prime 4129 := by norm_num
private theorem prime_4157 : Nat.Prime 4157 := by norm_num
private theorem prime_4159 : Nat.Prime 4159 := by norm_num
private theorem prime_4217 : Nat.Prime 4217 := by norm_num
private theorem prime_4219 : Nat.Prime 4219 := by norm_num
private theorem prime_4229 : Nat.Prime 4229 := by norm_num
private theorem prime_4231 : Nat.Prime 4231 := by norm_num
private theorem prime_4241 : Nat.Prime 4241 := by norm_num
private theorem prime_4243 : Nat.Prime 4243 := by norm_num
private theorem prime_4259 : Nat.Prime 4259 := by norm_num
private theorem prime_4261 : Nat.Prime 4261 := by norm_num
private theorem prime_4271 : Nat.Prime 4271 := by norm_num
private theorem prime_4273 : Nat.Prime 4273 := by norm_num
private theorem prime_4421 : Nat.Prime 4421 := by norm_num
private theorem prime_4423 : Nat.Prime 4423 := by norm_num
private theorem prime_4481 : Nat.Prime 4481 := by norm_num
private theorem prime_4483 : Nat.Prime 4483 := by norm_num
private theorem prime_4547 : Nat.Prime 4547 := by norm_num
private theorem prime_4549 : Nat.Prime 4549 := by norm_num
private theorem prime_4637 : Nat.Prime 4637 := by norm_num
private theorem prime_4639 : Nat.Prime 4639 := by norm_num
private theorem prime_4649 : Nat.Prime 4649 := by norm_num
private theorem prime_4651 : Nat.Prime 4651 := by norm_num
private theorem prime_4721 : Nat.Prime 4721 := by norm_num
private theorem prime_4723 : Nat.Prime 4723 := by norm_num
private theorem prime_4787 : Nat.Prime 4787 := by norm_num
private theorem prime_4789 : Nat.Prime 4789 := by norm_num
private theorem prime_4799 : Nat.Prime 4799 := by norm_num
private theorem prime_4801 : Nat.Prime 4801 := by norm_num
private theorem prime_5021 : Nat.Prime 5021 := by norm_num
private theorem prime_5023 : Nat.Prime 5023 := by norm_num
private theorem prime_5099 : Nat.Prime 5099 := by norm_num
private theorem prime_5101 : Nat.Prime 5101 := by norm_num
private theorem prime_5231 : Nat.Prime 5231 := by norm_num
private theorem prime_5233 : Nat.Prime 5233 := by norm_num
private theorem prime_5519 : Nat.Prime 5519 := by norm_num
private theorem prime_5521 : Nat.Prime 5521 := by norm_num

private theorem exists_301 :
    ∃ x y z w : ℕ, 2 * 301 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 3, 8, 23, by norm_num, by simpa using prime_4051, by simpa using prime_4049⟩
private theorem exists_302 :
    ∃ x y z w : ℕ, 2 * 302 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 4, 3, 24, by norm_num, by simpa using prime_4129, by simpa using prime_4127⟩
private theorem exists_303 :
    ∃ x y z w : ℕ, 2 * 303 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 11, 22, 1, by norm_num, by simpa using prime_2791, by simpa using prime_2789⟩
private theorem exists_304 :
    ∃ x y z w : ℕ, 2 * 304 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 12, 10, 19, by norm_num, by simpa using prime_3463, by simpa using prime_3461⟩
private theorem exists_305 :
    ∃ x y z w : ℕ, 2 * 305 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 1, 21, 13, by norm_num, by simpa using prime_3391, by simpa using prime_3389⟩
private theorem exists_306 :
    ∃ x y z w : ℕ, 2 * 306 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 10, 16, 16, by norm_num, by simpa using prime_3373, by simpa using prime_3371⟩
private theorem exists_307 :
    ∃ x y z w : ℕ, 2 * 307 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 3, 11, 22, by norm_num, by simpa using prime_4021, by simpa using prime_4019⟩
private theorem exists_308 :
    ∃ x y z w : ℕ, 2 * 308 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 1, 6, 24, by norm_num, by simpa using prime_4219, by simpa using prime_4217⟩
private theorem exists_309 :
    ∃ x y z w : ℕ, 2 * 309 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 21, 3, 13, by norm_num, by simpa using prime_2551, by simpa using prime_2549⟩
private theorem exists_310 :
    ∃ x y z w : ℕ, 2 * 310 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨4, 3, 14, 20, by norm_num, by simpa using prime_3823, by simpa using prime_3821⟩
private theorem exists_311 :
    ∃ x y z w : ℕ, 2 * 311 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 17, 18, 3, by norm_num, by simpa using prime_2551, by simpa using prime_2549⟩
private theorem exists_312 :
    ∃ x y z w : ℕ, 2 * 312 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 2, 16, 19, by norm_num, by simpa using prime_3823, by simpa using prime_3821⟩
private theorem exists_313 :
    ∃ x y z w : ℕ, 2 * 313 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 9, 23, 4, by norm_num, by simpa using prime_3001, by simpa using prime_2999⟩
private theorem exists_314 :
    ∃ x y z w : ℕ, 2 * 314 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 7, 18, 16, by norm_num, by simpa using prime_3559, by simpa using prime_3557⟩
private theorem exists_315 :
    ∃ x y z w : ℕ, 2 * 315 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 10, 13, 19, by norm_num, by simpa using prime_3673, by simpa using prime_3671⟩
private theorem exists_316 :
    ∃ x y z w : ℕ, 2 * 316 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 12, 17, 14, by norm_num, by simpa using prime_3253, by simpa using prime_3251⟩
private theorem exists_317 :
    ∃ x y z w : ℕ, 2 * 317 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 1, 3, 25, by norm_num, by simpa using prime_4423, by simpa using prime_4421⟩
private theorem exists_318 :
    ∃ x y z w : ℕ, 2 * 318 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 24, 6, 5, by norm_num, by simpa using prime_2083, by simpa using prime_2081⟩
private theorem exists_319 :
    ∃ x y z w : ℕ, 2 * 319 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 3, 2, 25, by norm_num, by simpa using prime_4423, by simpa using prime_4421⟩
private theorem exists_320 :
    ∃ x y z w : ℕ, 2 * 320 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 1, 24, 8, by norm_num, by simpa using prime_3331, by simpa using prime_3329⟩
private theorem exists_321 :
    ∃ x y z w : ℕ, 2 * 321 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 5, 19, 16, by norm_num, by simpa using prime_3673, by simpa using prime_3671⟩
private theorem exists_322 :
    ∃ x y z w : ℕ, 2 * 322 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 15, 4, 20, by norm_num, by simpa using prime_3559, by simpa using prime_3557⟩
private theorem exists_323 :
    ∃ x y z w : ℕ, 2 * 323 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨3, 14, 9, 19, by norm_num, by simpa using prime_3529, by simpa using prime_3527⟩
private theorem exists_324 :
    ∃ x y z w : ℕ, 2 * 324 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 10, 22, 8, by norm_num, by simpa using prime_3169, by simpa using prime_3167⟩
private theorem exists_325 :
    ∃ x y z w : ℕ, 2 * 325 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 0, 25, 5, by norm_num, by simpa using prime_3301, by simpa using prime_3299⟩
private theorem exists_326 :
    ∃ x y z w : ℕ, 2 * 326 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 8, 3, 24, by norm_num, by simpa using prime_4273, by simpa using prime_4271⟩
private theorem exists_327 :
    ∃ x y z w : ℕ, 2 * 327 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 10, 5, 23, by norm_num, by simpa using prime_4129, by simpa using prime_4127⟩
private theorem exists_328 :
    ∃ x y z w : ℕ, 2 * 328 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 6, 16, 19, by norm_num, by simpa using prime_3919, by simpa using prime_3917⟩
private theorem exists_329 :
    ∃ x y z w : ℕ, 2 * 329 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 17, 15, 12, by norm_num, by simpa using prime_3001, by simpa using prime_2999⟩
private theorem exists_330 :
    ∃ x y z w : ℕ, 2 * 330 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 6, 0, 25, by norm_num, by simpa using prime_4483, by simpa using prime_4481⟩
private theorem exists_331 :
    ∃ x y z w : ℕ, 2 * 331 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 3, 13, 22, by norm_num, by simpa using prime_4261, by simpa using prime_4259⟩
private theorem exists_332 :
    ∃ x y z w : ℕ, 2 * 332 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 10, 9, 22, by norm_num, by simpa using prime_4093, by simpa using prime_4091⟩
private theorem exists_333 :
    ∃ x y z w : ℕ, 2 * 333 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 4, 5, 25, by norm_num, by simpa using prime_4549, by simpa using prime_4547⟩
private theorem exists_334 :
    ∃ x y z w : ℕ, 2 * 334 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 3, 20, 16, by norm_num, by simpa using prime_3823, by simpa using prime_3821⟩
private theorem exists_335 :
    ∃ x y z w : ℕ, 2 * 335 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 11, 18, 15, by norm_num, by simpa using prime_3559, by simpa using prime_3557⟩
private theorem exists_336 :
    ∃ x y z w : ℕ, 2 * 336 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 0, 12, 23, by norm_num, by simpa using prime_4423, by simpa using prime_4421⟩
private theorem exists_337 :
    ∃ x y z w : ℕ, 2 * 337 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 0, 25, 7, by norm_num, by simpa using prime_3469, by simpa using prime_3467⟩
private theorem exists_338 :
    ∃ x y z w : ℕ, 2 * 338 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 1, 24, 10, by norm_num, by simpa using prime_3583, by simpa using prime_3581⟩
private theorem exists_339 :
    ∃ x y z w : ℕ, 2 * 339 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 1, 26, 1, by norm_num, by simpa using prime_3391, by simpa using prime_3389⟩
private theorem exists_340 :
    ∃ x y z w : ℕ, 2 * 340 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 0, 26, 1, by norm_num, by simpa using prime_3391, by simpa using prime_3389⟩
private theorem exists_341 :
    ∃ x y z w : ℕ, 2 * 341 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 4, 15, 21, by norm_num, by simpa using prime_4261, by simpa using prime_4259⟩
private theorem exists_342 :
    ∃ x y z w : ℕ, 2 * 342 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 5, 16, 20, by norm_num, by simpa using prime_4159, by simpa using prime_4157⟩
private theorem exists_343 :
    ∃ x y z w : ℕ, 2 * 343 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 3, 7, 25, by norm_num, by simpa using prime_4651, by simpa using prime_4649⟩
private theorem exists_344 :
    ∃ x y z w : ℕ, 2 * 344 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 2, 3, 26, by norm_num, by simpa using prime_4789, by simpa using prime_4787⟩
private theorem exists_345 :
    ∃ x y z w : ℕ, 2 * 345 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 17, 1, 20, by norm_num, by simpa using prime_3673, by simpa using prime_3671⟩
private theorem exists_346 :
    ∃ x y z w : ℕ, 2 * 346 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 12, 22, 8, by norm_num, by simpa using prime_3301, by simpa using prime_3299⟩
private theorem exists_347 :
    ∃ x y z w : ℕ, 2 * 347 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 17, 9, 18, by norm_num, by simpa using prime_3541, by simpa using prime_3539⟩
private theorem exists_348 :
    ∃ x y z w : ℕ, 2 * 348 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 4, 2, 26, by norm_num, by simpa using prime_4801, by simpa using prime_4799⟩
private theorem exists_349 :
    ∃ x y z w : ℕ, 2 * 349 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 0, 13, 23, by norm_num, by simpa using prime_4549, by simpa using prime_4547⟩
private theorem exists_350 :
    ∃ x y z w : ℕ, 2 * 350 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 8, 21, 14, by norm_num, by simpa using prime_3769, by simpa using prime_3767⟩
private theorem exists_351 :
    ∃ x y z w : ℕ, 2 * 351 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 1, 26, 5, by norm_num, by simpa using prime_3559, by simpa using prime_3557⟩
private theorem exists_352 :
    ∃ x y z w : ℕ, 2 * 352 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 0, 26, 5, by norm_num, by simpa using prime_3559, by simpa using prime_3557⟩
private theorem exists_353 :
    ∃ x y z w : ℕ, 2 * 353 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 16, 15, 15, by norm_num, by simpa using prime_3469, by simpa using prime_3467⟩
private theorem exists_354 :
    ∃ x y z w : ℕ, 2 * 354 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 4, 26, 4, by norm_num, by simpa using prime_3541, by simpa using prime_3539⟩
private theorem exists_355 :
    ∃ x y z w : ℕ, 2 * 355 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 3, 26, 5, by norm_num, by simpa using prime_3583, by simpa using prime_3581⟩
private theorem exists_356 :
    ∃ x y z w : ℕ, 2 * 356 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨3, 8, 24, 8, by norm_num, by simpa using prime_3529, by simpa using prime_3527⟩
private theorem exists_357 :
    ∃ x y z w : ℕ, 2 * 357 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 21, 15, 7, by norm_num, by simpa using prime_2791, by simpa using prime_2789⟩
private theorem exists_358 :
    ∃ x y z w : ℕ, 2 * 358 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 18, 17, 10, by norm_num, by simpa using prime_3121, by simpa using prime_3119⟩
private theorem exists_359 :
    ∃ x y z w : ℕ, 2 * 359 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 14, 21, 9, by norm_num, by simpa using prime_3361, by simpa using prime_3359⟩
private theorem exists_360 :
    ∃ x y z w : ℕ, 2 * 360 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 8, 16, 20, by norm_num, by simpa using prime_4273, by simpa using prime_4271⟩
private theorem exists_361 :
    ∃ x y z w : ℕ, 2 * 361 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨4, 9, 1, 25, by norm_num, by simpa using prime_4639, by simpa using prime_4637⟩
private theorem exists_362 :
    ∃ x y z w : ℕ, 2 * 362 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 1, 18, 20, by norm_num, by simpa using prime_4423, by simpa using prime_4421⟩
private theorem exists_363 :
    ∃ x y z w : ℕ, 2 * 363 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 1, 23, 14, by norm_num, by simpa using prime_4021, by simpa using prime_4019⟩
private theorem exists_364 :
    ∃ x y z w : ℕ, 2 * 364 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 18, 20, 2, by norm_num, by simpa using prime_3001, by simpa using prime_2999⟩
private theorem exists_365 :
    ∃ x y z w : ℕ, 2 * 365 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 1, 21, 17, by norm_num, by simpa using prime_4231, by simpa using prime_4229⟩
private theorem exists_366 :
    ∃ x y z w : ℕ, 2 * 366 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 0, 27, 2, by norm_num, by simpa using prime_3673, by simpa using prime_3671⟩
private theorem exists_367 :
    ∃ x y z w : ℕ, 2 * 367 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 3, 25, 10, by norm_num, by simpa using prime_3853, by simpa using prime_3851⟩
private theorem exists_368 :
    ∃ x y z w : ℕ, 2 * 368 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 26, 6, 5, by norm_num, by simpa using prime_2383, by simpa using prime_2381⟩
private theorem exists_369 :
    ∃ x y z w : ℕ, 2 * 369 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 15, 15, 17, by norm_num, by simpa using prime_3823, by simpa using prime_3821⟩
private theorem exists_370 :
    ∃ x y z w : ℕ, 2 * 370 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 18, 4, 20, by norm_num, by simpa using prime_3853, by simpa using prime_3851⟩
private theorem exists_371 :
    ∃ x y z w : ℕ, 2 * 371 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 17, 3, 21, by norm_num, by simpa using prime_4003, by simpa using prime_4001⟩
private theorem exists_372 :
    ∃ x y z w : ℕ, 2 * 372 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 15, 6, 22, by norm_num, by simpa using prime_4243, by simpa using prime_4241⟩
private theorem exists_373 :
    ∃ x y z w : ℕ, 2 * 373 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 21, 7, 16, by norm_num, by simpa using prime_3361, by simpa using prime_3359⟩
private theorem exists_374 :
    ∃ x y z w : ℕ, 2 * 374 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 2, 27, 4, by norm_num, by simpa using prime_3769, by simpa using prime_3767⟩
private theorem exists_375 :
    ∃ x y z w : ℕ, 2 * 375 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 5, 23, 14, by norm_num, by simpa using prime_4093, by simpa using prime_4091⟩
private theorem exists_376 :
    ∃ x y z w : ℕ, 2 * 376 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 3, 22, 16, by norm_num, by simpa using prime_4243, by simpa using prime_4241⟩
private theorem exists_377 :
    ∃ x y z w : ℕ, 2 * 377 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 1, 27, 5, by norm_num, by simpa using prime_3823, by simpa using prime_3821⟩
private theorem exists_378 :
    ∃ x y z w : ℕ, 2 * 378 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 9, 24, 10, by norm_num, by simpa using prime_3823, by simpa using prime_3821⟩
private theorem exists_379 :
    ∃ x y z w : ℕ, 2 * 379 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 21, 11, 14, by norm_num, by simpa using prime_3301, by simpa using prime_3299⟩
private theorem exists_380 :
    ∃ x y z w : ℕ, 2 * 380 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 8, 24, 11, by norm_num, by simpa using prime_3919, by simpa using prime_3917⟩
private theorem exists_381 :
    ∃ x y z w : ℕ, 2 * 381 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 15, 3, 23, by norm_num, by simpa using prime_4423, by simpa using prime_4421⟩
private theorem exists_382 :
    ∃ x y z w : ℕ, 2 * 382 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 6, 23, 14, by norm_num, by simpa using prime_4129, by simpa using prime_4127⟩
private theorem exists_383 :
    ∃ x y z w : ℕ, 2 * 383 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨7, 14, 9, 21, by norm_num, by simpa using prime_4129, by simpa using prime_4127⟩
private theorem exists_384 :
    ∃ x y z w : ℕ, 2 * 384 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 21, 18, 2, by norm_num, by simpa using prime_2971, by simpa using prime_2969⟩
private theorem exists_385 :
    ∃ x y z w : ℕ, 2 * 385 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨4, 3, 11, 25, by norm_num, by simpa using prime_5023, by simpa using prime_5021⟩
private theorem exists_386 :
    ∃ x y z w : ℕ, 2 * 386 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 10, 12, 23, by norm_num, by simpa using prime_4723, by simpa using prime_4721⟩
private theorem exists_387 :
    ∃ x y z w : ℕ, 2 * 387 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 7, 10, 25, by norm_num, by simpa using prime_5023, by simpa using prime_5021⟩
private theorem exists_388 :
    ∃ x y z w : ℕ, 2 * 388 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 0, 10, 26, by norm_num, by simpa using prime_5233, by simpa using prime_5231⟩
private theorem exists_389 :
    ∃ x y z w : ℕ, 2 * 389 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 11, 9, 24, by norm_num, by simpa using prime_4801, by simpa using prime_4799⟩
private theorem exists_390 :
    ∃ x y z w : ℕ, 2 * 390 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 2, 26, 10, by norm_num, by simpa using prime_4093, by simpa using prime_4091⟩
private theorem exists_391 :
    ∃ x y z w : ℕ, 2 * 391 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 9, 5, 26, by norm_num, by simpa using prime_5101, by simpa using prime_5099⟩
private theorem exists_392 :
    ∃ x y z w : ℕ, 2 * 392 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 13, 6, 24, by norm_num, by simpa using prime_4723, by simpa using prime_4721⟩
private theorem exists_393 :
    ∃ x y z w : ℕ, 2 * 393 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 9, 9, 25, by norm_num, by simpa using prime_5023, by simpa using prime_5021⟩
private theorem exists_394 :
    ∃ x y z w : ℕ, 2 * 394 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 18, 8, 20, by norm_num, by simpa using prime_4093, by simpa using prime_4091⟩
private theorem exists_395 :
    ∃ x y z w : ℕ, 2 * 395 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 5, 21, 18, by norm_num, by simpa using prime_4549, by simpa using prime_4547⟩
private theorem exists_396 :
    ∃ x y z w : ℕ, 2 * 396 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 0, 27, 8, by norm_num, by simpa using prime_4093, by simpa using prime_4091⟩
private theorem exists_397 :
    ∃ x y z w : ℕ, 2 * 397 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 3, 1, 28, by norm_num, by simpa using prime_5521, by simpa using prime_5519⟩
private theorem exists_398 :
    ∃ x y z w : ℕ, 2 * 398 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 16, 21, 10, by norm_num, by simpa using prime_3673, by simpa using prime_3671⟩
private theorem exists_399 :
    ∃ x y z w : ℕ, 2 * 399 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 1, 26, 11, by norm_num, by simpa using prime_4231, by simpa using prime_4229⟩
private theorem exists_400 :
    ∃ x y z w : ℕ, 2 * 400 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧
      (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 0, 20, 20, by norm_num, by simpa using prime_4801, by simpa using prime_4799⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime := by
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
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime := by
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
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime := by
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
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime := by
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
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime := by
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
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime := by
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
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 400 < n →
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a290935_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 400 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a290935_R1_H2_R1
