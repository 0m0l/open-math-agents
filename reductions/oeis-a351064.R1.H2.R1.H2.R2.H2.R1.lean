import OMAReductions.R_oeis_a351064_R1_H2_R1_H2_R2
import Mathlib

/-
  Every n with 48336 ≤ n ≤ 48485 is a^2 + b^3 + c^4 + d^5 with positive summands.
  The leftover is every n > 48485.
-/

namespace OMA.R_oeis_a351064_R1_H2_R1_H2_R2_H2_R1

private theorem exists_48336 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48336 = a^2 + b^3 + c^4 + d^5 :=
  ⟨212, 15, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48337 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48337 = a^2 + b^3 + c^4 + d^5 :=
  ⟨128, 28, 10, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48338 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48338 = a^2 + b^3 + c^4 + d^5 :=
  ⟨40, 36, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48339 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48339 = a^2 + b^3 + c^4 + d^5 :=
  ⟨41, 36, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48340 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48340 = a^2 + b^3 + c^4 + d^5 :=
  ⟨111, 33, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48341 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48341 = a^2 + b^3 + c^4 + d^5 :=
  ⟨37, 35, 8, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48342 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48342 = a^2 + b^3 + c^4 + d^5 :=
  ⟨72, 33, 8, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48343 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48343 = a^2 + b^3 + c^4 + d^5 :=
  ⟨219, 5, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48344 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48344 = a^2 + b^3 + c^4 + d^5 :=
  ⟨172, 23, 9, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48345 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48345 = a^2 + b^3 + c^4 + d^5 :=
  ⟨88, 34, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48346 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48346 = a^2 + b^3 + c^4 + d^5 :=
  ⟨95, 34, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48347 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48347 = a^2 + b^3 + c^4 + d^5 :=
  ⟨183, 6, 11, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48348 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48348 = a^2 + b^3 + c^4 + d^5 :=
  ⟨217, 10, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48349 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48349 = a^2 + b^3 + c^4 + d^5 :=
  ⟨190, 23, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48350 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48350 = a^2 + b^3 + c^4 + d^5 :=
  ⟨206, 18, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48351 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48351 = a^2 + b^3 + c^4 + d^5 :=
  ⟨166, 3, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48352 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48352 = a^2 + b^3 + c^4 + d^5 :=
  ⟨212, 15, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48353 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48353 = a^2 + b^3 + c^4 + d^5 :=
  ⟨74, 35, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48354 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48354 = a^2 + b^3 + c^4 + d^5 :=
  ⟨41, 36, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48355 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48355 = a^2 + b^3 + c^4 + d^5 :=
  ⟨95, 32, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48356 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48356 = a^2 + b^3 + c^4 + d^5 :=
  ⟨203, 19, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48357 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48357 = a^2 + b^3 + c^4 + d^5 :=
  ⟨38, 36, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48358 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48358 = a^2 + b^3 + c^4 + d^5 :=
  ⟨88, 13, 14, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48359 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48359 = a^2 + b^3 + c^4 + d^5 :=
  ⟨122, 17, 13, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48360 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48360 = a^2 + b^3 + c^4 + d^5 :=
  ⟨199, 13, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48361 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48361 = a^2 + b^3 + c^4 + d^5 :=
  ⟨208, 10, 8, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48362 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48362 = a^2 + b^3 + c^4 + d^5 :=
  ⟨154, 29, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48363 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48363 = a^2 + b^3 + c^4 + d^5 :=
  ⟨167, 18, 11, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48364 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48364 = a^2 + b^3 + c^4 + d^5 :=
  ⟨98, 7, 14, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48365 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48365 = a^2 + b^3 + c^4 + d^5 :=
  ⟨29, 36, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48366 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48366 = a^2 + b^3 + c^4 + d^5 :=
  ⟨194, 22, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48367 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48367 = a^2 + b^3 + c^4 + d^5 :=
  ⟨141, 29, 8, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48368 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48368 = a^2 + b^3 + c^4 + d^5 :=
  ⟨74, 35, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48369 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48369 = a^2 + b^3 + c^4 + d^5 :=
  ⟨136, 31, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48370 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48370 = a^2 + b^3 + c^4 + d^5 :=
  ⟨213, 14, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48371 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48371 = a^2 + b^3 + c^4 + d^5 :=
  ⟨33, 36, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48372 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48372 = a^2 + b^3 + c^4 + d^5 :=
  ⟨37, 35, 8, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48373 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48373 = a^2 + b^3 + c^4 + d^5 :=
  ⟨134, 31, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48374 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48374 = a^2 + b^3 + c^4 + d^5 :=
  ⟨219, 5, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48375 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48375 = a^2 + b^3 + c^4 + d^5 :=
  ⟨132, 29, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48376 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48376 = a^2 + b^3 + c^4 + d^5 :=
  ⟨88, 34, 6, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48377 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48377 = a^2 + b^3 + c^4 + d^5 :=
  ⟨95, 34, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48378 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48378 = a^2 + b^3 + c^4 + d^5 :=
  ⟨140, 6, 13, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48379 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48379 = a^2 + b^3 + c^4 + d^5 :=
  ⟨155, 28, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48380 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48380 = a^2 + b^3 + c^4 + d^5 :=
  ⟨190, 23, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48381 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48381 = a^2 + b^3 + c^4 + d^5 :=
  ⟨206, 18, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48382 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48382 = a^2 + b^3 + c^4 + d^5 :=
  ⟨99, 33, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48383 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48383 = a^2 + b^3 + c^4 + d^5 :=
  ⟨72, 35, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48384 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48384 = a^2 + b^3 + c^4 + d^5 :=
  ⟨74, 35, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48385 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48385 = a^2 + b^3 + c^4 + d^5 :=
  ⟨41, 36, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48386 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48386 = a^2 + b^3 + c^4 + d^5 :=
  ⟨216, 12, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48387 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48387 = a^2 + b^3 + c^4 + d^5 :=
  ⟨217, 1, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48388 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48388 = a^2 + b^3 + c^4 + d^5 :=
  ⟨181, 25, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48389 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48389 = a^2 + b^3 + c^4 + d^5 :=
  ⟨136, 11, 13, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48390 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48390 = a^2 + b^3 + c^4 + d^5 :=
  ⟨187, 19, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48391 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48391 = a^2 + b^3 + c^4 + d^5 :=
  ⟨199, 13, 9, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48392 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48392 = a^2 + b^3 + c^4 + d^5 :=
  ⟨208, 10, 8, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48393 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48393 = a^2 + b^3 + c^4 + d^5 :=
  ⟨154, 29, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48394 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48394 = a^2 + b^3 + c^4 + d^5 :=
  ⟨92, 34, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48395 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48395 = a^2 + b^3 + c^4 + d^5 :=
  ⟨125, 32, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48396 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48396 = a^2 + b^3 + c^4 + d^5 :=
  ⟨193, 22, 4, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48397 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48397 = a^2 + b^3 + c^4 + d^5 :=
  ⟨94, 34, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48398 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48398 = a^2 + b^3 + c^4 + d^5 :=
  ⟨146, 30, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48399 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48399 = a^2 + b^3 + c^4 + d^5 :=
  ⟨74, 35, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48400 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48400 = a^2 + b^3 + c^4 + d^5 :=
  ⟨147, 29, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48401 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48401 = a^2 + b^3 + c^4 + d^5 :=
  ⟨216, 12, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48402 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48402 = a^2 + b^3 + c^4 + d^5 :=
  ⟨63, 31, 11, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48403 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48403 = a^2 + b^3 + c^4 + d^5 :=
  ⟨220, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48404 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48404 = a^2 + b^3 + c^4 + d^5 :=
  ⟨134, 31, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48405 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48405 = a^2 + b^3 + c^4 + d^5 :=
  ⟨155, 26, 9, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48406 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48406 = a^2 + b^3 + c^4 + d^5 :=
  ⟨132, 29, 9, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48407 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48407 = a^2 + b^3 + c^4 + d^5 :=
  ⟨27, 21, 14, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48408 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48408 = a^2 + b^3 + c^4 + d^5 :=
  ⟨114, 32, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48409 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48409 = a^2 + b^3 + c^4 + d^5 :=
  ⟨140, 6, 13, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48410 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48410 = a^2 + b^3 + c^4 + d^5 :=
  ⟨220, 2, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48411 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48411 = a^2 + b^3 + c^4 + d^5 :=
  ⟨95, 34, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48412 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48412 = a^2 + b^3 + c^4 + d^5 :=
  ⟨162, 23, 10, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48413 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48413 = a^2 + b^3 + c^4 + d^5 :=
  ⟨217, 3, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48414 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48414 = a^2 + b^3 + c^4 + d^5 :=
  ⟨214, 6, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48415 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48415 = a^2 + b^3 + c^4 + d^5 :=
  ⟨71, 35, 4, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48416 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48416 = a^2 + b^3 + c^4 + d^5 :=
  ⟨155, 29, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48417 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48417 = a^2 + b^3 + c^4 + d^5 :=
  ⟨114, 19, 13, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48418 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48418 = a^2 + b^3 + c^4 + d^5 :=
  ⟨220, 1, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48419 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48419 = a^2 + b^3 + c^4 + d^5 :=
  ⟨41, 36, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48420 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48420 = a^2 + b^3 + c^4 + d^5 :=
  ⟨136, 11, 13, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48421 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48421 = a^2 + b^3 + c^4 + d^5 :=
  ⟨187, 19, 9, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48422 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48422 = a^2 + b^3 + c^4 + d^5 :=
  ⟨217, 11, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48423 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48423 = a^2 + b^3 + c^4 + d^5 :=
  ⟨42, 20, 14, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48424 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48424 = a^2 + b^3 + c^4 + d^5 :=
  ⟨215, 13, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48425 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48425 = a^2 + b^3 + c^4 + d^5 :=
  ⟨220, 2, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48426 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48426 = a^2 + b^3 + c^4 + d^5 :=
  ⟨191, 22, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48427 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48427 = a^2 + b^3 + c^4 + d^5 :=
  ⟨195, 20, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48428 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48428 = a^2 + b^3 + c^4 + d^5 :=
  ⟨77, 33, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48429 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48429 = a^2 + b^3 + c^4 + d^5 :=
  ⟨220, 3, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48430 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48430 = a^2 + b^3 + c^4 + d^5 :=
  ⟨82, 34, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48431 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48431 = a^2 + b^3 + c^4 + d^5 :=
  ⟨155, 29, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48432 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48432 = a^2 + b^3 + c^4 + d^5 :=
  ⟨103, 21, 13, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48433 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48433 = a^2 + b^3 + c^4 + d^5 :=
  ⟨74, 35, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48434 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48434 = a^2 + b^3 + c^4 + d^5 :=
  ⟨219, 6, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48435 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48435 = a^2 + b^3 + c^4 + d^5 :=
  ⟨54, 35, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48436 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48436 = a^2 + b^3 + c^4 + d^5 :=
  ⟨219, 6, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48437 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48437 = a^2 + b^3 + c^4 + d^5 :=
  ⟨217, 11, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48438 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48438 = a^2 + b^3 + c^4 + d^5 :=
  ⟨34, 36, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48439 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48439 = a^2 + b^3 + c^4 + d^5 :=
  ⟨215, 13, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48440 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48440 = a^2 + b^3 + c^4 + d^5 :=
  ⟨97, 29, 11, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48441 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48441 = a^2 + b^3 + c^4 + d^5 :=
  ⟨93, 31, 10, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48442 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48442 = a^2 + b^3 + c^4 + d^5 :=
  ⟨71, 34, 8, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48443 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48443 = a^2 + b^3 + c^4 + d^5 :=
  ⟨109, 20, 13, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48444 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48444 = a^2 + b^3 + c^4 + d^5 :=
  ⟨220, 3, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48445 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48445 = a^2 + b^3 + c^4 + d^5 :=
  ⟨158, 14, 12, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48446 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48446 = a^2 + b^3 + c^4 + d^5 :=
  ⟨138, 30, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48447 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48447 = a^2 + b^3 + c^4 + d^5 :=
  ⟨155, 29, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48448 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48448 = a^2 + b^3 + c^4 + d^5 :=
  ⟨156, 15, 12, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48449 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48449 = a^2 + b^3 + c^4 + d^5 :=
  ⟨220, 1, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48450 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48450 = a^2 + b^3 + c^4 + d^5 :=
  ⟨217, 4, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48451 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48451 = a^2 + b^3 + c^4 + d^5 :=
  ⟨151, 17, 12, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48452 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48452 = a^2 + b^3 + c^4 + d^5 :=
  ⟨215, 12, 4, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48453 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48453 = a^2 + b^3 + c^4 + d^5 :=
  ⟨210, 16, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48454 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48454 = a^2 + b^3 + c^4 + d^5 :=
  ⟨92, 11, 14, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48455 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48455 = a^2 + b^3 + c^4 + d^5 :=
  ⟨170, 17, 11, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48456 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48456 = a^2 + b^3 + c^4 + d^5 :=
  ⟨220, 2, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48457 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48457 = a^2 + b^3 + c^4 + d^5 :=
  ⟨172, 26, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48458 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48458 = a^2 + b^3 + c^4 + d^5 :=
  ⟨175, 26, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48459 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48459 = a^2 + b^3 + c^4 + d^5 :=
  ⟨77, 33, 9, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48460 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48460 = a^2 + b^3 + c^4 + d^5 :=
  ⟨220, 3, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48461 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48461 = a^2 + b^3 + c^4 + d^5 :=
  ⟨73, 35, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48462 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48462 = a^2 + b^3 + c^4 + d^5 :=
  ⟨110, 25, 12, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48463 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48463 = a^2 + b^3 + c^4 + d^5 :=
  ⟨103, 21, 13, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48464 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48464 = a^2 + b^3 + c^4 + d^5 :=
  ⟨74, 35, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48465 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48465 = a^2 + b^3 + c^4 + d^5 :=
  ⟨216, 8, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48466 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48466 = a^2 + b^3 + c^4 + d^5 :=
  ⟨220, 4, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48467 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48467 = a^2 + b^3 + c^4 + d^5 :=
  ⟨198, 21, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48468 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48468 = a^2 + b^3 + c^4 + d^5 :=
  ⟨181, 25, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48469 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48469 = a^2 + b^3 + c^4 + d^5 :=
  ⟨34, 36, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48470 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48470 = a^2 + b^3 + c^4 + d^5 :=
  ⟨106, 33, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48471 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48471 = a^2 + b^3 + c^4 + d^5 :=
  ⟨97, 29, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48472 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48472 = a^2 + b^3 + c^4 + d^5 :=
  ⟨93, 31, 10, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48473 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48473 = a^2 + b^3 + c^4 + d^5 :=
  ⟨148, 18, 12, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48474 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48474 = a^2 + b^3 + c^4 + d^5 :=
  ⟨156, 26, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48475 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48475 = a^2 + b^3 + c^4 + d^5 :=
  ⟨219, 8, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48476 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48476 = a^2 + b^3 + c^4 + d^5 :=
  ⟨158, 14, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48477 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48477 = a^2 + b^3 + c^4 + d^5 :=
  ⟨204, 19, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48478 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48478 = a^2 + b^3 + c^4 + d^5 :=
  ⟨174, 26, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48479 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48479 = a^2 + b^3 + c^4 + d^5 :=
  ⟨156, 15, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48480 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48480 = a^2 + b^3 + c^4 + d^5 :=
  ⟨28, 36, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48481 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48481 = a^2 + b^3 + c^4 + d^5 :=
  ⟨220, 4, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48482 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48482 = a^2 + b^3 + c^4 + d^5 :=
  ⟨198, 21, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48483 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48483 = a^2 + b^3 + c^4 + d^5 :=
  ⟨112, 33, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48484 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48484 = a^2 + b^3 + c^4 + d^5 :=
  ⟨210, 16, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48485 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 48485 = a^2 + b^3 + c^4 + d^5 :=
  ⟨118, 24, 12, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_48336_48355 (n : ℕ) (hlo : 48336 ≤ n) (hhi : n ≤ 48355) :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ n = a^2 + b^3 + c^4 + d^5 := by
  interval_cases n
  · exact exists_48336
  · exact exists_48337
  · exact exists_48338
  · exact exists_48339
  · exact exists_48340
  · exact exists_48341
  · exact exists_48342
  · exact exists_48343
  · exact exists_48344
  · exact exists_48345
  · exact exists_48346
  · exact exists_48347
  · exact exists_48348
  · exact exists_48349
  · exact exists_48350
  · exact exists_48351
  · exact exists_48352
  · exact exists_48353
  · exact exists_48354
  · exact exists_48355
private theorem exists_block_48356_48375 (n : ℕ) (hlo : 48356 ≤ n) (hhi : n ≤ 48375) :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ n = a^2 + b^3 + c^4 + d^5 := by
  interval_cases n
  · exact exists_48356
  · exact exists_48357
  · exact exists_48358
  · exact exists_48359
  · exact exists_48360
  · exact exists_48361
  · exact exists_48362
  · exact exists_48363
  · exact exists_48364
  · exact exists_48365
  · exact exists_48366
  · exact exists_48367
  · exact exists_48368
  · exact exists_48369
  · exact exists_48370
  · exact exists_48371
  · exact exists_48372
  · exact exists_48373
  · exact exists_48374
  · exact exists_48375
private theorem exists_block_48376_48395 (n : ℕ) (hlo : 48376 ≤ n) (hhi : n ≤ 48395) :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ n = a^2 + b^3 + c^4 + d^5 := by
  interval_cases n
  · exact exists_48376
  · exact exists_48377
  · exact exists_48378
  · exact exists_48379
  · exact exists_48380
  · exact exists_48381
  · exact exists_48382
  · exact exists_48383
  · exact exists_48384
  · exact exists_48385
  · exact exists_48386
  · exact exists_48387
  · exact exists_48388
  · exact exists_48389
  · exact exists_48390
  · exact exists_48391
  · exact exists_48392
  · exact exists_48393
  · exact exists_48394
  · exact exists_48395
private theorem exists_block_48396_48415 (n : ℕ) (hlo : 48396 ≤ n) (hhi : n ≤ 48415) :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ n = a^2 + b^3 + c^4 + d^5 := by
  interval_cases n
  · exact exists_48396
  · exact exists_48397
  · exact exists_48398
  · exact exists_48399
  · exact exists_48400
  · exact exists_48401
  · exact exists_48402
  · exact exists_48403
  · exact exists_48404
  · exact exists_48405
  · exact exists_48406
  · exact exists_48407
  · exact exists_48408
  · exact exists_48409
  · exact exists_48410
  · exact exists_48411
  · exact exists_48412
  · exact exists_48413
  · exact exists_48414
  · exact exists_48415
private theorem exists_block_48416_48435 (n : ℕ) (hlo : 48416 ≤ n) (hhi : n ≤ 48435) :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ n = a^2 + b^3 + c^4 + d^5 := by
  interval_cases n
  · exact exists_48416
  · exact exists_48417
  · exact exists_48418
  · exact exists_48419
  · exact exists_48420
  · exact exists_48421
  · exact exists_48422
  · exact exists_48423
  · exact exists_48424
  · exact exists_48425
  · exact exists_48426
  · exact exists_48427
  · exact exists_48428
  · exact exists_48429
  · exact exists_48430
  · exact exists_48431
  · exact exists_48432
  · exact exists_48433
  · exact exists_48434
  · exact exists_48435
private theorem exists_block_48436_48455 (n : ℕ) (hlo : 48436 ≤ n) (hhi : n ≤ 48455) :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ n = a^2 + b^3 + c^4 + d^5 := by
  interval_cases n
  · exact exists_48436
  · exact exists_48437
  · exact exists_48438
  · exact exists_48439
  · exact exists_48440
  · exact exists_48441
  · exact exists_48442
  · exact exists_48443
  · exact exists_48444
  · exact exists_48445
  · exact exists_48446
  · exact exists_48447
  · exact exists_48448
  · exact exists_48449
  · exact exists_48450
  · exact exists_48451
  · exact exists_48452
  · exact exists_48453
  · exact exists_48454
  · exact exists_48455
private theorem exists_block_48456_48475 (n : ℕ) (hlo : 48456 ≤ n) (hhi : n ≤ 48475) :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ n = a^2 + b^3 + c^4 + d^5 := by
  interval_cases n
  · exact exists_48456
  · exact exists_48457
  · exact exists_48458
  · exact exists_48459
  · exact exists_48460
  · exact exists_48461
  · exact exists_48462
  · exact exists_48463
  · exact exists_48464
  · exact exists_48465
  · exact exists_48466
  · exact exists_48467
  · exact exists_48468
  · exact exists_48469
  · exact exists_48470
  · exact exists_48471
  · exact exists_48472
  · exact exists_48473
  · exact exists_48474
  · exact exists_48475
private theorem exists_block_48476_48485 (n : ℕ) (hlo : 48476 ≤ n) (hhi : n ≤ 48485) :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ n = a^2 + b^3 + c^4 + d^5 := by
  interval_cases n
  · exact exists_48476
  · exact exists_48477
  · exact exists_48478
  · exact exists_48479
  · exact exists_48480
  · exact exists_48481
  · exact exists_48482
  · exact exists_48483
  · exact exists_48484
  · exact exists_48485

private theorem exists_of_range (n : ℕ) (hn : 48335 < n) (hN : n ≤ 48485) :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ n = a^2 + b^3 + c^4 + d^5 := by
  rcases Nat.lt_or_ge n 48356 with h48356 | h48356
  · exact exists_block_48336_48355 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h48356)
  rcases Nat.lt_or_ge n 48376 with h48376 | h48376
  · exact exists_block_48356_48375 n h48356 (Nat.lt_succ_iff.mp h48376)
  rcases Nat.lt_or_ge n 48396 with h48396 | h48396
  · exact exists_block_48376_48395 n h48376 (Nat.lt_succ_iff.mp h48396)
  rcases Nat.lt_or_ge n 48416 with h48416 | h48416
  · exact exists_block_48396_48415 n h48396 (Nat.lt_succ_iff.mp h48416)
  rcases Nat.lt_or_ge n 48436 with h48436 | h48436
  · exact exists_block_48416_48435 n h48416 (Nat.lt_succ_iff.mp h48436)
  rcases Nat.lt_or_ge n 48456 with h48456 | h48456
  · exact exists_block_48436_48455 n h48436 (Nat.lt_succ_iff.mp h48456)
  rcases Nat.lt_or_ge n 48476 with h48476 | h48476
  · exact exists_block_48456_48475 n h48456 (Nat.lt_succ_iff.mp h48476)
  exact exists_block_48476_48485 n h48476 hN

def H1 : Prop :=
  ∀ n : ℕ, 48335 < n → n ≤ 48485 → ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ n = a^2 + b^3 + c^4 + d^5

def H2 : Prop :=
  ∀ n : ℕ, 48485 < n → ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ n = a^2 + b^3 + c^4 + d^5

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a351064_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 n hgt
  by_cases hle : n ≤ 48485
  · exact h1 n hgt hle
  · exact h2 n (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a351064_R1_H2_R1_H2_R2_H2_R1
