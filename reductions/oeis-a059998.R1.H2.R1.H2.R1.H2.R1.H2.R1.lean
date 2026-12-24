import OMAReductions.R_oeis_a059998_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 6300 < n ≤ 6450 satisfies the leftover claim of oeis-a059998.R1.H2.R1.H2.R1.H2.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (6150 < n ≤ 6300).
  The leftover is every n > 6450.
-/

namespace OMA.R_oeis_a059998_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_6301 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6301 :=
  ⟨3, 11, 6287, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6302 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6302 :=
  ⟨2, 13, 6287, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6303 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6303 :=
  ⟨3, 13, 6287, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6304 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6304 :=
  ⟨2, 3, 6299, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6305 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6305 :=
  ⟨3, 3, 6299, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6306 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6306 :=
  ⟨2, 3, 6301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6307 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6307 :=
  ⟨3, 3, 6301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6308 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6308 :=
  ⟨2, 5, 6301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6309 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6309 :=
  ⟨3, 5, 6301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6310 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6310 :=
  ⟨2, 7, 6301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6311 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6311 :=
  ⟨3, 7, 6301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6312 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6312 :=
  ⟨2, 11, 6299, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6313 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6313 :=
  ⟨3, 11, 6299, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6314 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6314 :=
  ⟨2, 11, 6301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6315 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6315 :=
  ⟨3, 11, 6301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6316 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6316 :=
  ⟨2, 3, 6311, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6317 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6317 :=
  ⟨3, 3, 6311, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6318 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6318 :=
  ⟨2, 5, 6311, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6319 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6319 :=
  ⟨3, 5, 6311, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6320 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6320 :=
  ⟨2, 7, 6311, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6321 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6321 :=
  ⟨3, 7, 6311, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6322 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6322 :=
  ⟨2, 3, 6317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6323 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6323 :=
  ⟨3, 3, 6317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6324 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6324 :=
  ⟨2, 5, 6317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6325 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6325 :=
  ⟨3, 5, 6317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6326 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6326 :=
  ⟨2, 7, 6317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6327 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6327 :=
  ⟨3, 7, 6317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6328 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6328 :=
  ⟨2, 3, 6323, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6329 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6329 :=
  ⟨3, 3, 6323, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6330 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6330 :=
  ⟨2, 5, 6323, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6331 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6331 :=
  ⟨3, 5, 6323, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6332 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6332 :=
  ⟨2, 7, 6323, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6333 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6333 :=
  ⟨3, 7, 6323, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6334 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6334 :=
  ⟨2, 3, 6329, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6335 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6335 :=
  ⟨3, 3, 6329, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6336 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6336 :=
  ⟨2, 5, 6329, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6337 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6337 :=
  ⟨3, 5, 6329, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6338 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6338 :=
  ⟨2, 7, 6329, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6339 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6339 :=
  ⟨3, 7, 6329, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6340 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6340 :=
  ⟨2, 37, 6301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6341 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6341 :=
  ⟨3, 37, 6301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6342 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6342 :=
  ⟨2, 3, 6337, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6343 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6343 :=
  ⟨3, 3, 6337, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6344 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6344 :=
  ⟨2, 5, 6337, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6345 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6345 :=
  ⟨3, 5, 6337, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6346 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6346 :=
  ⟨2, 7, 6337, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6347 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6347 :=
  ⟨3, 7, 6337, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6348 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6348 :=
  ⟨2, 3, 6343, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6349 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6349 :=
  ⟨3, 3, 6343, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6350 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6350 :=
  ⟨2, 5, 6343, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6351 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6351 :=
  ⟨3, 5, 6343, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6352 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6352 :=
  ⟨2, 7, 6343, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6353 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6353 :=
  ⟨3, 7, 6343, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6354 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6354 :=
  ⟨2, 23, 6329, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6355 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6355 :=
  ⟨3, 23, 6329, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6356 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6356 :=
  ⟨2, 11, 6343, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6357 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6357 :=
  ⟨3, 11, 6343, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6358 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6358 :=
  ⟨2, 3, 6353, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6359 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6359 :=
  ⟨3, 3, 6353, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6360 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6360 :=
  ⟨2, 5, 6353, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6361 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6361 :=
  ⟨3, 5, 6353, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6362 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6362 :=
  ⟨2, 7, 6353, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6363 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6363 :=
  ⟨3, 7, 6353, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6364 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6364 :=
  ⟨2, 3, 6359, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6365 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6365 :=
  ⟨3, 3, 6359, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6366 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6366 :=
  ⟨2, 3, 6361, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6367 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6367 :=
  ⟨3, 3, 6361, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6368 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6368 :=
  ⟨2, 5, 6361, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6369 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6369 :=
  ⟨3, 5, 6361, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6370 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6370 :=
  ⟨2, 7, 6361, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6371 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6371 :=
  ⟨3, 7, 6361, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6372 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6372 :=
  ⟨2, 3, 6367, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6373 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6373 :=
  ⟨3, 3, 6367, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6374 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6374 :=
  ⟨2, 5, 6367, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6375 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6375 :=
  ⟨3, 5, 6367, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6376 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6376 :=
  ⟨2, 7, 6367, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6377 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6377 :=
  ⟨3, 7, 6367, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6378 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6378 :=
  ⟨2, 3, 6373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6379 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6379 :=
  ⟨3, 3, 6373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6380 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6380 :=
  ⟨2, 5, 6373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6381 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6381 :=
  ⟨3, 5, 6373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6382 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6382 :=
  ⟨2, 7, 6373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6383 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6383 :=
  ⟨3, 7, 6373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6384 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6384 :=
  ⟨2, 3, 6379, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6385 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6385 :=
  ⟨3, 3, 6379, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6386 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6386 :=
  ⟨2, 5, 6379, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6387 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6387 :=
  ⟨3, 5, 6379, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6388 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6388 :=
  ⟨2, 7, 6379, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6389 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6389 :=
  ⟨3, 7, 6379, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6390 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6390 :=
  ⟨2, 29, 6359, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6391 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6391 :=
  ⟨3, 29, 6359, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6392 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6392 :=
  ⟨2, 11, 6379, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6393 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6393 :=
  ⟨3, 11, 6379, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6394 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6394 :=
  ⟨2, 3, 6389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6395 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6395 :=
  ⟨3, 3, 6389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6396 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6396 :=
  ⟨2, 5, 6389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6397 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6397 :=
  ⟨3, 5, 6389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6398 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6398 :=
  ⟨2, 7, 6389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6399 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6399 :=
  ⟨3, 7, 6389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6400 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6400 :=
  ⟨2, 19, 6379, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6401 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6401 :=
  ⟨3, 19, 6379, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6402 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6402 :=
  ⟨2, 3, 6397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6403 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6403 :=
  ⟨3, 3, 6397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6404 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6404 :=
  ⟨2, 5, 6397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6405 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6405 :=
  ⟨3, 5, 6397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6406 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6406 :=
  ⟨2, 7, 6397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6407 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6407 :=
  ⟨3, 7, 6397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6408 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6408 :=
  ⟨2, 17, 6389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6409 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6409 :=
  ⟨3, 17, 6389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6410 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6410 :=
  ⟨2, 11, 6397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6411 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6411 :=
  ⟨3, 11, 6397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6412 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6412 :=
  ⟨2, 13, 6397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6413 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6413 :=
  ⟨3, 13, 6397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6414 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6414 :=
  ⟨2, 23, 6389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6415 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6415 :=
  ⟨3, 23, 6389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6416 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6416 :=
  ⟨2, 17, 6397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6417 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6417 :=
  ⟨3, 17, 6397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6418 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6418 :=
  ⟨2, 19, 6397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6419 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6419 :=
  ⟨3, 19, 6397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6420 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6420 :=
  ⟨2, 29, 6389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6421 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6421 :=
  ⟨3, 29, 6389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6422 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6422 :=
  ⟨2, 23, 6397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6423 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6423 :=
  ⟨3, 23, 6397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6424 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6424 :=
  ⟨2, 43, 6379, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6425 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6425 :=
  ⟨3, 43, 6379, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6426 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6426 :=
  ⟨2, 3, 6421, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6427 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6427 :=
  ⟨3, 3, 6421, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6428 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6428 :=
  ⟨2, 5, 6421, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6429 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6429 :=
  ⟨3, 5, 6421, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6430 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6430 :=
  ⟨2, 7, 6421, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6431 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6431 :=
  ⟨3, 7, 6421, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6432 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6432 :=
  ⟨2, 3, 6427, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6433 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6433 :=
  ⟨3, 3, 6427, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6434 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6434 :=
  ⟨2, 5, 6427, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6435 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6435 :=
  ⟨3, 5, 6427, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6436 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6436 :=
  ⟨2, 7, 6427, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6437 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6437 :=
  ⟨3, 7, 6427, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6438 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6438 :=
  ⟨2, 47, 6389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6439 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6439 :=
  ⟨3, 47, 6389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6440 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6440 :=
  ⟨2, 11, 6427, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6441 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6441 :=
  ⟨3, 11, 6427, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6442 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6442 :=
  ⟨2, 13, 6427, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6443 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6443 :=
  ⟨3, 13, 6427, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6444 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6444 :=
  ⟨2, 53, 6389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6445 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6445 :=
  ⟨3, 53, 6389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6446 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6446 :=
  ⟨2, 17, 6427, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6447 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6447 :=
  ⟨3, 17, 6427, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6448 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6448 :=
  ⟨2, 19, 6427, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6449 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6449 :=
  ⟨3, 19, 6427, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6450 : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6450 :=
  ⟨2, 59, 6389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_6301_6320 (n : ℕ) (hlo : 6301 ≤ n) (hhi : n ≤ 6320) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_6301
  · exact exists_6302
  · exact exists_6303
  · exact exists_6304
  · exact exists_6305
  · exact exists_6306
  · exact exists_6307
  · exact exists_6308
  · exact exists_6309
  · exact exists_6310
  · exact exists_6311
  · exact exists_6312
  · exact exists_6313
  · exact exists_6314
  · exact exists_6315
  · exact exists_6316
  · exact exists_6317
  · exact exists_6318
  · exact exists_6319
  · exact exists_6320
private theorem exists_block_6321_6340 (n : ℕ) (hlo : 6321 ≤ n) (hhi : n ≤ 6340) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_6321
  · exact exists_6322
  · exact exists_6323
  · exact exists_6324
  · exact exists_6325
  · exact exists_6326
  · exact exists_6327
  · exact exists_6328
  · exact exists_6329
  · exact exists_6330
  · exact exists_6331
  · exact exists_6332
  · exact exists_6333
  · exact exists_6334
  · exact exists_6335
  · exact exists_6336
  · exact exists_6337
  · exact exists_6338
  · exact exists_6339
  · exact exists_6340
private theorem exists_block_6341_6360 (n : ℕ) (hlo : 6341 ≤ n) (hhi : n ≤ 6360) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_6341
  · exact exists_6342
  · exact exists_6343
  · exact exists_6344
  · exact exists_6345
  · exact exists_6346
  · exact exists_6347
  · exact exists_6348
  · exact exists_6349
  · exact exists_6350
  · exact exists_6351
  · exact exists_6352
  · exact exists_6353
  · exact exists_6354
  · exact exists_6355
  · exact exists_6356
  · exact exists_6357
  · exact exists_6358
  · exact exists_6359
  · exact exists_6360
private theorem exists_block_6361_6380 (n : ℕ) (hlo : 6361 ≤ n) (hhi : n ≤ 6380) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_6361
  · exact exists_6362
  · exact exists_6363
  · exact exists_6364
  · exact exists_6365
  · exact exists_6366
  · exact exists_6367
  · exact exists_6368
  · exact exists_6369
  · exact exists_6370
  · exact exists_6371
  · exact exists_6372
  · exact exists_6373
  · exact exists_6374
  · exact exists_6375
  · exact exists_6376
  · exact exists_6377
  · exact exists_6378
  · exact exists_6379
  · exact exists_6380
private theorem exists_block_6381_6400 (n : ℕ) (hlo : 6381 ≤ n) (hhi : n ≤ 6400) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_6381
  · exact exists_6382
  · exact exists_6383
  · exact exists_6384
  · exact exists_6385
  · exact exists_6386
  · exact exists_6387
  · exact exists_6388
  · exact exists_6389
  · exact exists_6390
  · exact exists_6391
  · exact exists_6392
  · exact exists_6393
  · exact exists_6394
  · exact exists_6395
  · exact exists_6396
  · exact exists_6397
  · exact exists_6398
  · exact exists_6399
  · exact exists_6400
private theorem exists_block_6401_6420 (n : ℕ) (hlo : 6401 ≤ n) (hhi : n ≤ 6420) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_6401
  · exact exists_6402
  · exact exists_6403
  · exact exists_6404
  · exact exists_6405
  · exact exists_6406
  · exact exists_6407
  · exact exists_6408
  · exact exists_6409
  · exact exists_6410
  · exact exists_6411
  · exact exists_6412
  · exact exists_6413
  · exact exists_6414
  · exact exists_6415
  · exact exists_6416
  · exact exists_6417
  · exact exists_6418
  · exact exists_6419
  · exact exists_6420
private theorem exists_block_6421_6440 (n : ℕ) (hlo : 6421 ≤ n) (hhi : n ≤ 6440) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_6421
  · exact exists_6422
  · exact exists_6423
  · exact exists_6424
  · exact exists_6425
  · exact exists_6426
  · exact exists_6427
  · exact exists_6428
  · exact exists_6429
  · exact exists_6430
  · exact exists_6431
  · exact exists_6432
  · exact exists_6433
  · exact exists_6434
  · exact exists_6435
  · exact exists_6436
  · exact exists_6437
  · exact exists_6438
  · exact exists_6439
  · exact exists_6440
private theorem exists_block_6441_6450 (n : ℕ) (hlo : 6441 ≤ n) (hhi : n ≤ 6450) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_6441
  · exact exists_6442
  · exact exists_6443
  · exact exists_6444
  · exact exists_6445
  · exact exists_6446
  · exact exists_6447
  · exact exists_6448
  · exact exists_6449
  · exact exists_6450

private theorem exists_of_range (n : ℕ) (hn : 6300 < n) (hN : n ≤ 6450) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  rcases Nat.lt_or_ge n 6321 with h6321 | h6321
  · exact exists_block_6301_6320 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h6321)
  rcases Nat.lt_or_ge n 6341 with h6341 | h6341
  · exact exists_block_6321_6340 n h6321 (Nat.lt_succ_iff.mp h6341)
  rcases Nat.lt_or_ge n 6361 with h6361 | h6361
  · exact exists_block_6341_6360 n h6341 (Nat.lt_succ_iff.mp h6361)
  rcases Nat.lt_or_ge n 6381 with h6381 | h6381
  · exact exists_block_6361_6380 n h6361 (Nat.lt_succ_iff.mp h6381)
  rcases Nat.lt_or_ge n 6401 with h6401 | h6401
  · exact exists_block_6381_6400 n h6381 (Nat.lt_succ_iff.mp h6401)
  rcases Nat.lt_or_ge n 6421 with h6421 | h6421
  · exact exists_block_6401_6420 n h6401 (Nat.lt_succ_iff.mp h6421)
  rcases Nat.lt_or_ge n 6441 with h6441 | h6441
  · exact exists_block_6421_6440 n h6421 (Nat.lt_succ_iff.mp h6441)
  exact exists_block_6441_6450 n h6441 hN

def H1 : Prop :=
  ∀ n : ℕ, 6300 < n → n ≤ 6450 → ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

def H2 : Prop :=
  ∀ n : ℕ, 6450 < n → 5 < n → ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a059998_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hl hx0
  rcases Nat.lt_or_ge 6450 n with h | h
  · exact h2 n h hx0
  · exact h1 n hl h

end OMA.R_oeis_a059998_R1_H2_R1_H2_R1_H2_R1_H2_R1
