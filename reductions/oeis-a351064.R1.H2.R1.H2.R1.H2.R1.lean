import OMAReductions.R_oeis_a351064_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 80336 ≤ n ≤ 80485 is a^2 + b^3 + c^4 + d^5 with positive summands.
  The leftover is every n > 80485.
-/

namespace OMA.R_oeis_a351064_R1_H2_R1_H2_R1_H2_R1

private theorem exists_80336 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80336 = a^2 + b^3 + c^4 + d^5 :=
  ⟨143, 21, 15, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80337 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80337 = a^2 + b^3 + c^4 + d^5 :=
  ⟨276, 4, 8, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80338 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80338 = a^2 + b^3 + c^4 + d^5 :=
  ⟨233, 28, 8, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80339 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80339 = a^2 + b^3 + c^4 + d^5 :=
  ⟨75, 42, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80340 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80340 = a^2 + b^3 + c^4 + d^5 :=
  ⟨24, 43, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80341 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80341 = a^2 + b^3 + c^4 + d^5 :=
  ⟨283, 2, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80342 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80342 = a^2 + b^3 + c^4 + d^5 :=
  ⟨236, 29, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80343 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80343 = a^2 + b^3 + c^4 + d^5 :=
  ⟨252, 13, 11, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80344 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80344 = a^2 + b^3 + c^4 + d^5 :=
  ⟨73, 29, 15, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80345 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80345 = a^2 + b^3 + c^4 + d^5 :=
  ⟨260, 14, 10, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80346 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80346 = a^2 + b^3 + c^4 + d^5 :=
  ⟨264, 22, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80347 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80347 = a^2 + b^3 + c^4 + d^5 :=
  ⟨283, 1, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80348 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80348 = a^2 + b^3 + c^4 + d^5 :=
  ⟨95, 41, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80349 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80349 = a^2 + b^3 + c^4 + d^5 :=
  ⟨254, 18, 10, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80350 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80350 = a^2 + b^3 + c^4 + d^5 :=
  ⟨29, 43, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80351 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80351 = a^2 + b^3 + c^4 + d^5 :=
  ⟨265, 5, 10, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80352 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80352 = a^2 + b^3 + c^4 + d^5 :=
  ⟨202, 34, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80353 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80353 = a^2 + b^3 + c^4 + d^5 :=
  ⟨180, 36, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80354 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80354 = a^2 + b^3 + c^4 + d^5 :=
  ⟨276, 16, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80355 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80355 = a^2 + b^3 + c^4 + d^5 :=
  ⟨203, 9, 14, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80356 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80356 = a^2 + b^3 + c^4 + d^5 :=
  ⟨194, 28, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80357 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80357 = a^2 + b^3 + c^4 + d^5 :=
  ⟨280, 11, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80358 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80358 = a^2 + b^3 + c^4 + d^5 :=
  ⟨15, 43, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80359 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80359 = a^2 + b^3 + c^4 + d^5 :=
  ⟨11, 37, 13, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80360 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80360 = a^2 + b^3 + c^4 + d^5 :=
  ⟨14, 43, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80361 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80361 = a^2 + b^3 + c^4 + d^5 :=
  ⟨264, 22, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80362 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80362 = a^2 + b^3 + c^4 + d^5 :=
  ⟨79, 42, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80363 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80363 = a^2 + b^3 + c^4 + d^5 :=
  ⟨273, 18, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80364 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80364 = a^2 + b^3 + c^4 + d^5 :=
  ⟨205, 33, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80365 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80365 = a^2 + b^3 + c^4 + d^5 :=
  ⟨29, 43, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80366 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80366 = a^2 + b^3 + c^4 + d^5 :=
  ⟨282, 6, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80367 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80367 = a^2 + b^3 + c^4 + d^5 :=
  ⟨226, 9, 13, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80368 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80368 = a^2 + b^3 + c^4 + d^5 :=
  ⟨279, 5, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80369 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80369 = a^2 + b^3 + c^4 + d^5 :=
  ⟨233, 28, 8, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80370 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80370 = a^2 + b^3 + c^4 + d^5 :=
  ⟨261, 23, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80371 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80371 = a^2 + b^3 + c^4 + d^5 :=
  ⟨34, 37, 13, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80372 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80372 = a^2 + b^3 + c^4 + d^5 :=
  ⟨107, 41, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80373 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80373 = a^2 + b^3 + c^4 + d^5 :=
  ⟨28, 43, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80374 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80374 = a^2 + b^3 + c^4 + d^5 :=
  ⟨281, 11, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80375 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80375 = a^2 + b^3 + c^4 + d^5 :=
  ⟨126, 33, 13, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80376 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80376 = a^2 + b^3 + c^4 + d^5 :=
  ⟨204, 7, 14, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80377 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80377 = a^2 + b^3 + c^4 + d^5 :=
  ⟨248, 26, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80378 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80378 = a^2 + b^3 + c^4 + d^5 :=
  ⟨273, 18, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80379 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80379 = a^2 + b^3 + c^4 + d^5 :=
  ⟨253, 12, 11, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80380 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80380 = a^2 + b^3 + c^4 + d^5 :=
  ⟨18, 39, 12, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80381 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80381 = a^2 + b^3 + c^4 + d^5 :=
  ⟨193, 35, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80382 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80382 = a^2 + b^3 + c^4 + d^5 :=
  ⟨271, 19, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80383 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80383 = a^2 + b^3 + c^4 + d^5 :=
  ⟨281, 5, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80384 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80384 = a^2 + b^3 + c^4 + d^5 :=
  ⟨180, 36, 6, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80385 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80385 = a^2 + b^3 + c^4 + d^5 :=
  ⟨280, 12, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80386 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80386 = a^2 + b^3 + c^4 + d^5 :=
  ⟨128, 40, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80387 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80387 = a^2 + b^3 + c^4 + d^5 :=
  ⟨107, 41, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80388 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80388 = a^2 + b^3 + c^4 + d^5 :=
  ⟨280, 11, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80389 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80389 = a^2 + b^3 + c^4 + d^5 :=
  ⟨25, 43, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80390 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80390 = a^2 + b^3 + c^4 + d^5 :=
  ⟨258, 24, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80391 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80391 = a^2 + b^3 + c^4 + d^5 :=
  ⟨25, 43, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80392 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80392 = a^2 + b^3 + c^4 + d^5 :=
  ⟨264, 22, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80393 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80393 = a^2 + b^3 + c^4 + d^5 :=
  ⟨260, 23, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80394 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80394 = a^2 + b^3 + c^4 + d^5 :=
  ⟨143, 39, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80395 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80395 = a^2 + b^3 + c^4 + d^5 :=
  ⟨205, 33, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80396 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80396 = a^2 + b^3 + c^4 + d^5 :=
  ⟨255, 9, 11, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80397 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80397 = a^2 + b^3 + c^4 + d^5 :=
  ⟨282, 6, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80398 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80398 = a^2 + b^3 + c^4 + d^5 :=
  ⟨254, 25, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80399 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80399 = a^2 + b^3 + c^4 + d^5 :=
  ⟨279, 5, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80400 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80400 = a^2 + b^3 + c^4 + d^5 :=
  ⟨254, 25, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80401 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80401 = a^2 + b^3 + c^4 + d^5 :=
  ⟨128, 40, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80402 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80402 = a^2 + b^3 + c^4 + d^5 :=
  ⟨183, 36, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80403 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80403 = a^2 + b^3 + c^4 + d^5 :=
  ⟨107, 41, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80404 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80404 = a^2 + b^3 + c^4 + d^5 :=
  ⟨28, 43, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80405 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80405 = a^2 + b^3 + c^4 + d^5 :=
  ⟨258, 24, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80406 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80406 = a^2 + b^3 + c^4 + d^5 :=
  ⟨182, 36, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80407 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80407 = a^2 + b^3 + c^4 + d^5 :=
  ⟨204, 7, 14, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80408 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80408 = a^2 + b^3 + c^4 + d^5 :=
  ⟨52, 23, 16, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80409 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80409 = a^2 + b^3 + c^4 + d^5 :=
  ⟨30, 43, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80410 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80410 = a^2 + b^3 + c^4 + d^5 :=
  ⟨283, 4, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80411 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80411 = a^2 + b^3 + c^4 + d^5 :=
  ⟨79, 42, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80412 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80412 = a^2 + b^3 + c^4 + d^5 :=
  ⟨119, 25, 15, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80413 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80413 = a^2 + b^3 + c^4 + d^5 :=
  ⟨176, 35, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80414 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80414 = a^2 + b^3 + c^4 + d^5 :=
  ⟨106, 41, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80415 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80415 = a^2 + b^3 + c^4 + d^5 :=
  ⟨278, 9, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80416 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80416 = a^2 + b^3 + c^4 + d^5 :=
  ⟨280, 12, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80417 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80417 = a^2 + b^3 + c^4 + d^5 :=
  ⟨19, 39, 12, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80418 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80418 = a^2 + b^3 + c^4 + d^5 :=
  ⟨225, 31, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80419 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80419 = a^2 + b^3 + c^4 + d^5 :=
  ⟨101, 41, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80420 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80420 = a^2 + b^3 + c^4 + d^5 :=
  ⟨200, 27, 12, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80421 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80421 = a^2 + b^3 + c^4 + d^5 :=
  ⟨250, 24, 8, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80422 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80422 = a^2 + b^3 + c^4 + d^5 :=
  ⟨17, 43, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80423 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80423 = a^2 + b^3 + c^4 + d^5 :=
  ⟨75, 21, 16, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80424 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80424 = a^2 + b^3 + c^4 + d^5 :=
  ⟨30, 43, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80425 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80425 = a^2 + b^3 + c^4 + d^5 :=
  ⟨52, 34, 14, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80426 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80426 = a^2 + b^3 + c^4 + d^5 :=
  ⟨264, 22, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80427 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80427 = a^2 + b^3 + c^4 + d^5 :=
  ⟨119, 9, 16, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80428 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80428 = a^2 + b^3 + c^4 + d^5 :=
  ⟨218, 23, 12, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80429 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80429 = a^2 + b^3 + c^4 + d^5 :=
  ⟨78, 42, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80430 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80430 = a^2 + b^3 + c^4 + d^5 :=
  ⟨29, 43, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80431 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80431 = a^2 + b^3 + c^4 + d^5 :=
  ⟨78, 42, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80432 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80432 = a^2 + b^3 + c^4 + d^5 :=
  ⟨166, 35, 10, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80433 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80433 = a^2 + b^3 + c^4 + d^5 :=
  ⟨225, 31, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80434 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80434 = a^2 + b^3 + c^4 + d^5 :=
  ⟨283, 7, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80435 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80435 = a^2 + b^3 + c^4 + d^5 :=
  ⟨201, 33, 8, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80436 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80436 = a^2 + b^3 + c^4 + d^5 :=
  ⟨258, 24, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80437 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80437 = a^2 + b^3 + c^4 + d^5 :=
  ⟨182, 36, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80438 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80438 = a^2 + b^3 + c^4 + d^5 :=
  ⟨78, 33, 14, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80439 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80439 = a^2 + b^3 + c^4 + d^5 :=
  ⟨259, 21, 8, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80440 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80440 = a^2 + b^3 + c^4 + d^5 :=
  ⟨26, 43, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80441 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80441 = a^2 + b^3 + c^4 + d^5 :=
  ⟨283, 4, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80442 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80442 = a^2 + b^3 + c^4 + d^5 :=
  ⟨272, 18, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80443 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80443 = a^2 + b^3 + c^4 + d^5 :=
  ⟨273, 18, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80444 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80444 = a^2 + b^3 + c^4 + d^5 :=
  ⟨176, 35, 9, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80445 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80445 = a^2 + b^3 + c^4 + d^5 :=
  ⟨106, 41, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80446 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80446 = a^2 + b^3 + c^4 + d^5 :=
  ⟨278, 9, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80447 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80447 = a^2 + b^3 + c^4 + d^5 :=
  ⟨21, 43, 4, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80448 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80448 = a^2 + b^3 + c^4 + d^5 :=
  ⟨122, 3, 16, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80449 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80449 = a^2 + b^3 + c^4 + d^5 :=
  ⟨283, 7, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80450 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80450 = a^2 + b^3 + c^4 + d^5 :=
  ⟨268, 20, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80451 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80451 = a^2 + b^3 + c^4 + d^5 :=
  ⟨275, 9, 8, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80452 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80452 = a^2 + b^3 + c^4 + d^5 :=
  ⟨107, 41, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80453 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80453 = a^2 + b^3 + c^4 + d^5 :=
  ⟨210, 31, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80454 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80454 = a^2 + b^3 + c^4 + d^5 :=
  ⟨75, 21, 16, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80455 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80455 = a^2 + b^3 + c^4 + d^5 :=
  ⟨30, 43, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80456 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80456 = a^2 + b^3 + c^4 + d^5 :=
  ⟨246, 27, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80457 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80457 = a^2 + b^3 + c^4 + d^5 :=
  ⟨18, 43, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80458 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80458 = a^2 + b^3 + c^4 + d^5 :=
  ⟨119, 9, 16, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80459 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80459 = a^2 + b^3 + c^4 + d^5 :=
  ⟨279, 6, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80460 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80460 = a^2 + b^3 + c^4 + d^5 :=
  ⟨211, 33, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80461 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80461 = a^2 + b^3 + c^4 + d^5 :=
  ⟨183, 35, 8, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80462 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80462 = a^2 + b^3 + c^4 + d^5 :=
  ⟨158, 38, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80463 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80463 = a^2 + b^3 + c^4 + d^5 :=
  ⟨166, 35, 10, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80464 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80464 = a^2 + b^3 + c^4 + d^5 :=
  ⟨225, 31, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80465 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80465 = a^2 + b^3 + c^4 + d^5 :=
  ⟨168, 24, 14, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80466 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80466 = a^2 + b^3 + c^4 + d^5 :=
  ⟨128, 40, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80467 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80467 = a^2 + b^3 + c^4 + d^5 :=
  ⟨13, 39, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80468 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80468 = a^2 + b^3 + c^4 + d^5 :=
  ⟨221, 22, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80469 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80469 = a^2 + b^3 + c^4 + d^5 :=
  ⟨279, 11, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80470 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80470 = a^2 + b^3 + c^4 + d^5 :=
  ⟨31, 43, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80471 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80471 = a^2 + b^3 + c^4 + d^5 :=
  ⟨283, 5, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80472 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80472 = a^2 + b^3 + c^4 + d^5 :=
  ⟨132, 29, 14, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80473 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80473 = a^2 + b^3 + c^4 + d^5 :=
  ⟨272, 18, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80474 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80474 = a^2 + b^3 + c^4 + d^5 :=
  ⟨160, 38, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80475 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80475 = a^2 + b^3 + c^4 + d^5 :=
  ⟨211, 33, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80476 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80476 = a^2 + b^3 + c^4 + d^5 :=
  ⟨275, 8, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80477 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80477 = a^2 + b^3 + c^4 + d^5 :=
  ⟨230, 26, 10, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80478 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80478 = a^2 + b^3 + c^4 + d^5 :=
  ⟨226, 30, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80479 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80479 = a^2 + b^3 + c^4 + d^5 :=
  ⟨122, 3, 16, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80480 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80480 = a^2 + b^3 + c^4 + d^5 :=
  ⟨283, 7, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80481 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80481 = a^2 + b^3 + c^4 + d^5 :=
  ⟨8, 31, 15, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80482 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80482 = a^2 + b^3 + c^4 + d^5 :=
  ⟨272, 16, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80483 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80483 = a^2 + b^3 + c^4 + d^5 :=
  ⟨217, 32, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80484 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80484 = a^2 + b^3 + c^4 + d^5 :=
  ⟨210, 31, 9, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80485 :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 80485 = a^2 + b^3 + c^4 + d^5 :=
  ⟨31, 43, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_80336_80355 (n : ℕ) (hlo : 80336 ≤ n) (hhi : n ≤ 80355) :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ n = a^2 + b^3 + c^4 + d^5 := by
  interval_cases n
  · exact exists_80336
  · exact exists_80337
  · exact exists_80338
  · exact exists_80339
  · exact exists_80340
  · exact exists_80341
  · exact exists_80342
  · exact exists_80343
  · exact exists_80344
  · exact exists_80345
  · exact exists_80346
  · exact exists_80347
  · exact exists_80348
  · exact exists_80349
  · exact exists_80350
  · exact exists_80351
  · exact exists_80352
  · exact exists_80353
  · exact exists_80354
  · exact exists_80355
private theorem exists_block_80356_80375 (n : ℕ) (hlo : 80356 ≤ n) (hhi : n ≤ 80375) :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ n = a^2 + b^3 + c^4 + d^5 := by
  interval_cases n
  · exact exists_80356
  · exact exists_80357
  · exact exists_80358
  · exact exists_80359
  · exact exists_80360
  · exact exists_80361
  · exact exists_80362
  · exact exists_80363
  · exact exists_80364
  · exact exists_80365
  · exact exists_80366
  · exact exists_80367
  · exact exists_80368
  · exact exists_80369
  · exact exists_80370
  · exact exists_80371
  · exact exists_80372
  · exact exists_80373
  · exact exists_80374
  · exact exists_80375
private theorem exists_block_80376_80395 (n : ℕ) (hlo : 80376 ≤ n) (hhi : n ≤ 80395) :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ n = a^2 + b^3 + c^4 + d^5 := by
  interval_cases n
  · exact exists_80376
  · exact exists_80377
  · exact exists_80378
  · exact exists_80379
  · exact exists_80380
  · exact exists_80381
  · exact exists_80382
  · exact exists_80383
  · exact exists_80384
  · exact exists_80385
  · exact exists_80386
  · exact exists_80387
  · exact exists_80388
  · exact exists_80389
  · exact exists_80390
  · exact exists_80391
  · exact exists_80392
  · exact exists_80393
  · exact exists_80394
  · exact exists_80395
private theorem exists_block_80396_80415 (n : ℕ) (hlo : 80396 ≤ n) (hhi : n ≤ 80415) :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ n = a^2 + b^3 + c^4 + d^5 := by
  interval_cases n
  · exact exists_80396
  · exact exists_80397
  · exact exists_80398
  · exact exists_80399
  · exact exists_80400
  · exact exists_80401
  · exact exists_80402
  · exact exists_80403
  · exact exists_80404
  · exact exists_80405
  · exact exists_80406
  · exact exists_80407
  · exact exists_80408
  · exact exists_80409
  · exact exists_80410
  · exact exists_80411
  · exact exists_80412
  · exact exists_80413
  · exact exists_80414
  · exact exists_80415
private theorem exists_block_80416_80435 (n : ℕ) (hlo : 80416 ≤ n) (hhi : n ≤ 80435) :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ n = a^2 + b^3 + c^4 + d^5 := by
  interval_cases n
  · exact exists_80416
  · exact exists_80417
  · exact exists_80418
  · exact exists_80419
  · exact exists_80420
  · exact exists_80421
  · exact exists_80422
  · exact exists_80423
  · exact exists_80424
  · exact exists_80425
  · exact exists_80426
  · exact exists_80427
  · exact exists_80428
  · exact exists_80429
  · exact exists_80430
  · exact exists_80431
  · exact exists_80432
  · exact exists_80433
  · exact exists_80434
  · exact exists_80435
private theorem exists_block_80436_80455 (n : ℕ) (hlo : 80436 ≤ n) (hhi : n ≤ 80455) :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ n = a^2 + b^3 + c^4 + d^5 := by
  interval_cases n
  · exact exists_80436
  · exact exists_80437
  · exact exists_80438
  · exact exists_80439
  · exact exists_80440
  · exact exists_80441
  · exact exists_80442
  · exact exists_80443
  · exact exists_80444
  · exact exists_80445
  · exact exists_80446
  · exact exists_80447
  · exact exists_80448
  · exact exists_80449
  · exact exists_80450
  · exact exists_80451
  · exact exists_80452
  · exact exists_80453
  · exact exists_80454
  · exact exists_80455
private theorem exists_block_80456_80475 (n : ℕ) (hlo : 80456 ≤ n) (hhi : n ≤ 80475) :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ n = a^2 + b^3 + c^4 + d^5 := by
  interval_cases n
  · exact exists_80456
  · exact exists_80457
  · exact exists_80458
  · exact exists_80459
  · exact exists_80460
  · exact exists_80461
  · exact exists_80462
  · exact exists_80463
  · exact exists_80464
  · exact exists_80465
  · exact exists_80466
  · exact exists_80467
  · exact exists_80468
  · exact exists_80469
  · exact exists_80470
  · exact exists_80471
  · exact exists_80472
  · exact exists_80473
  · exact exists_80474
  · exact exists_80475
private theorem exists_block_80476_80485 (n : ℕ) (hlo : 80476 ≤ n) (hhi : n ≤ 80485) :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ n = a^2 + b^3 + c^4 + d^5 := by
  interval_cases n
  · exact exists_80476
  · exact exists_80477
  · exact exists_80478
  · exact exists_80479
  · exact exists_80480
  · exact exists_80481
  · exact exists_80482
  · exact exists_80483
  · exact exists_80484
  · exact exists_80485

private theorem exists_of_range (n : ℕ) (hn : 80335 < n) (hN : n ≤ 80485) :
    ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ n = a^2 + b^3 + c^4 + d^5 := by
  rcases Nat.lt_or_ge n 80356 with h80356 | h80356
  · exact exists_block_80336_80355 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h80356)
  rcases Nat.lt_or_ge n 80376 with h80376 | h80376
  · exact exists_block_80356_80375 n h80356 (Nat.lt_succ_iff.mp h80376)
  rcases Nat.lt_or_ge n 80396 with h80396 | h80396
  · exact exists_block_80376_80395 n h80376 (Nat.lt_succ_iff.mp h80396)
  rcases Nat.lt_or_ge n 80416 with h80416 | h80416
  · exact exists_block_80396_80415 n h80396 (Nat.lt_succ_iff.mp h80416)
  rcases Nat.lt_or_ge n 80436 with h80436 | h80436
  · exact exists_block_80416_80435 n h80416 (Nat.lt_succ_iff.mp h80436)
  rcases Nat.lt_or_ge n 80456 with h80456 | h80456
  · exact exists_block_80436_80455 n h80436 (Nat.lt_succ_iff.mp h80456)
  rcases Nat.lt_or_ge n 80476 with h80476 | h80476
  · exact exists_block_80456_80475 n h80456 (Nat.lt_succ_iff.mp h80476)
  exact exists_block_80476_80485 n h80476 hN

def H1 : Prop :=
  ∀ n : ℕ, 80335 < n → n ≤ 80485 → ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ n = a^2 + b^3 + c^4 + d^5

def H2 : Prop :=
  ∀ n : ℕ, 80485 < n → ∃ a b c d : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ n = a^2 + b^3 + c^4 + d^5

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a351064_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hgt
  by_cases hle : n ≤ 80485
  · exact h1 n hgt hle
  · exact h2 n (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a351064_R1_H2_R1_H2_R1_H2_R1
