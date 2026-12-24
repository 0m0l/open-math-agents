import OMAReductions.R_oeis_a304034_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 is a prime plus 2^k plus (1 or 2) times a positive
  power of three, with the power-sum squarefree. The leftover is the same claim
  for every n > 450.
-/

namespace OMA.R_oeis_a304034_R1_H2_R1

private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_83 : Nat.Prime 83 := by norm_num
private theorem prime_179 : Nat.Prime 179 := by norm_num
private theorem prime_239 : Nat.Prime 239 := by norm_num
private theorem prime_251 : Nat.Prime 251 := by norm_num
private theorem prime_269 : Nat.Prime 269 := by norm_num
private theorem prime_271 : Nat.Prime 271 := by norm_num
private theorem prime_277 : Nat.Prime 277 := by norm_num
private theorem prime_281 : Nat.Prime 281 := by norm_num
private theorem prime_283 : Nat.Prime 283 := by norm_num
private theorem prime_293 : Nat.Prime 293 := by norm_num
private theorem prime_307 : Nat.Prime 307 := by norm_num
private theorem prime_311 : Nat.Prime 311 := by norm_num
private theorem prime_313 : Nat.Prime 313 := by norm_num
private theorem prime_317 : Nat.Prime 317 := by norm_num
private theorem prime_331 : Nat.Prime 331 := by norm_num
private theorem prime_337 : Nat.Prime 337 := by norm_num
private theorem prime_347 : Nat.Prime 347 := by norm_num
private theorem prime_349 : Nat.Prime 349 := by norm_num
private theorem prime_353 : Nat.Prime 353 := by norm_num
private theorem prime_359 : Nat.Prime 359 := by norm_num
private theorem prime_367 : Nat.Prime 367 := by norm_num
private theorem prime_373 : Nat.Prime 373 := by norm_num
private theorem prime_379 : Nat.Prime 379 := by norm_num
private theorem prime_383 : Nat.Prime 383 := by norm_num
private theorem prime_389 : Nat.Prime 389 := by norm_num
private theorem prime_397 : Nat.Prime 397 := by norm_num
private theorem prime_401 : Nat.Prime 401 := by norm_num
private theorem prime_409 : Nat.Prime 409 := by norm_num
private theorem prime_419 : Nat.Prime 419 := by norm_num
private theorem prime_421 : Nat.Prime 421 := by norm_num
private theorem prime_431 : Nat.Prime 431 := by norm_num
private theorem prime_433 : Nat.Prime 433 := by norm_num
private theorem prime_439 : Nat.Prime 439 := by norm_num
private theorem prime_443 : Nat.Prime 443 := by norm_num

private theorem squarefree_5 : Squarefree 5 := by
  have h0 : 5 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [5] = 5) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_5
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_7 : Squarefree 7 := by
  have h0 : 7 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [7] = 7) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_7
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_10 : Squarefree 10 := by
  have h0 : 10 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [2, 5] = 10) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_2
    · exact prime_5
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_11 : Squarefree 11 := by
  have h0 : 11 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [11] = 11) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_11
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_13 : Squarefree 13 := by
  have h0 : 13 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [13] = 13) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_13
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_14 : Squarefree 14 := by
  have h0 : 14 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [2, 7] = 14) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_2
    · exact prime_7
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_19 : Squarefree 19 := by
  have h0 : 19 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [19] = 19) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_19
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_22 : Squarefree 22 := by
  have h0 : 22 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [2, 11] = 22) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_2
    · exact prime_11
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_26 : Squarefree 26 := by
  have h0 : 26 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [2, 13] = 26) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_2
    · exact prime_13
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_29 : Squarefree 29 := by
  have h0 : 29 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [29] = 29) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_29
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_31 : Squarefree 31 := by
  have h0 : 31 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [31] = 31) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_31
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_34 : Squarefree 34 := by
  have h0 : 34 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [2, 17] = 34) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_2
    · exact prime_17
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_38 : Squarefree 38 := by
  have h0 : 38 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [2, 19] = 38) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_2
    · exact prime_19
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_58 : Squarefree 58 := by
  have h0 : 58 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [2, 29] = 58) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_2
    · exact prime_29
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_62 : Squarefree 62 := by
  have h0 : 62 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [2, 31] = 62) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_2
    · exact prime_31
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_83 : Squarefree 83 := by
  have h0 : 83 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [83] = 83) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_83
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_166 : Squarefree 166 := by
  have h0 : 166 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [2, 83] = 166) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_2
    · exact prime_83
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_170 : Squarefree 170 := by
  have h0 : 170 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [2, 5, 17] = 170) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_17
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem exists_301 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 301 % 2) * 3 ^ m) ∧
      301 = p + 2 ^ k + (1 + 301 % 2) * 3 ^ m := by
  refine ⟨239, 3, 3, prime_239, by decide, by decide, squarefree_62, by decide⟩
private theorem exists_302 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 302 % 2) * 3 ^ m) ∧
      302 = p + 2 ^ k + (1 + 302 % 2) * 3 ^ m := by
  refine ⟨271, 2, 3, prime_271, by decide, by decide, squarefree_31, by decide⟩
private theorem exists_303 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 303 % 2) * 3 ^ m) ∧
      303 = p + 2 ^ k + (1 + 303 % 2) * 3 ^ m := by
  refine ⟨293, 2, 1, prime_293, by decide, by decide, squarefree_10, by decide⟩
private theorem exists_304 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 304 % 2) * 3 ^ m) ∧
      304 = p + 2 ^ k + (1 + 304 % 2) * 3 ^ m := by
  refine ⟨293, 1, 2, prime_293, by decide, by decide, squarefree_11, by decide⟩
private theorem exists_305 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 305 % 2) * 3 ^ m) ∧
      305 = p + 2 ^ k + (1 + 305 % 2) * 3 ^ m := by
  refine ⟨283, 2, 2, prime_283, by decide, by decide, squarefree_22, by decide⟩
private theorem exists_306 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 306 % 2) * 3 ^ m) ∧
      306 = p + 2 ^ k + (1 + 306 % 2) * 3 ^ m := by
  refine ⟨277, 1, 3, prime_277, by decide, by decide, squarefree_29, by decide⟩
private theorem exists_307 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 307 % 2) * 3 ^ m) ∧
      307 = p + 2 ^ k + (1 + 307 % 2) * 3 ^ m := by
  refine ⟨293, 3, 1, prime_293, by decide, by decide, squarefree_14, by decide⟩
private theorem exists_308 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 308 % 2) * 3 ^ m) ∧
      308 = p + 2 ^ k + (1 + 308 % 2) * 3 ^ m := by
  refine ⟨277, 2, 3, prime_277, by decide, by decide, squarefree_31, by decide⟩
private theorem exists_309 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 309 % 2) * 3 ^ m) ∧
      309 = p + 2 ^ k + (1 + 309 % 2) * 3 ^ m := by
  refine ⟨251, 2, 3, prime_251, by decide, by decide, squarefree_58, by decide⟩
private theorem exists_310 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 310 % 2) * 3 ^ m) ∧
      310 = p + 2 ^ k + (1 + 310 % 2) * 3 ^ m := by
  refine ⟨281, 1, 3, prime_281, by decide, by decide, squarefree_29, by decide⟩
private theorem exists_311 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 311 % 2) * 3 ^ m) ∧
      311 = p + 2 ^ k + (1 + 311 % 2) * 3 ^ m := by
  refine ⟨277, 4, 2, prime_277, by decide, by decide, squarefree_34, by decide⟩
private theorem exists_312 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 312 % 2) * 3 ^ m) ∧
      312 = p + 2 ^ k + (1 + 312 % 2) * 3 ^ m := by
  refine ⟨307, 1, 1, prime_307, by decide, by decide, squarefree_5, by decide⟩
private theorem exists_313 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 313 % 2) * 3 ^ m) ∧
      313 = p + 2 ^ k + (1 + 313 % 2) * 3 ^ m := by
  refine ⟨251, 3, 3, prime_251, by decide, by decide, squarefree_62, by decide⟩
private theorem exists_314 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 314 % 2) * 3 ^ m) ∧
      314 = p + 2 ^ k + (1 + 314 % 2) * 3 ^ m := by
  refine ⟨307, 2, 1, prime_307, by decide, by decide, squarefree_7, by decide⟩
private theorem exists_315 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 315 % 2) * 3 ^ m) ∧
      315 = p + 2 ^ k + (1 + 315 % 2) * 3 ^ m := by
  refine ⟨293, 2, 2, prime_293, by decide, by decide, squarefree_22, by decide⟩
private theorem exists_316 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 316 % 2) * 3 ^ m) ∧
      316 = p + 2 ^ k + (1 + 316 % 2) * 3 ^ m := by
  refine ⟨311, 1, 1, prime_311, by decide, by decide, squarefree_5, by decide⟩
private theorem exists_317 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 317 % 2) * 3 ^ m) ∧
      317 = p + 2 ^ k + (1 + 317 % 2) * 3 ^ m := by
  refine ⟨307, 2, 1, prime_307, by decide, by decide, squarefree_10, by decide⟩
private theorem exists_318 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 318 % 2) * 3 ^ m) ∧
      318 = p + 2 ^ k + (1 + 318 % 2) * 3 ^ m := by
  refine ⟨313, 1, 1, prime_313, by decide, by decide, squarefree_5, by decide⟩
private theorem exists_319 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 319 % 2) * 3 ^ m) ∧
      319 = p + 2 ^ k + (1 + 319 % 2) * 3 ^ m := by
  refine ⟨293, 3, 2, prime_293, by decide, by decide, squarefree_26, by decide⟩
private theorem exists_320 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 320 % 2) * 3 ^ m) ∧
      320 = p + 2 ^ k + (1 + 320 % 2) * 3 ^ m := by
  refine ⟨313, 2, 1, prime_313, by decide, by decide, squarefree_7, by decide⟩
private theorem exists_321 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 321 % 2) * 3 ^ m) ∧
      321 = p + 2 ^ k + (1 + 321 % 2) * 3 ^ m := by
  refine ⟨311, 2, 1, prime_311, by decide, by decide, squarefree_10, by decide⟩
private theorem exists_322 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 322 % 2) * 3 ^ m) ∧
      322 = p + 2 ^ k + (1 + 322 % 2) * 3 ^ m := by
  refine ⟨317, 1, 1, prime_317, by decide, by decide, squarefree_5, by decide⟩
private theorem exists_323 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 323 % 2) * 3 ^ m) ∧
      323 = p + 2 ^ k + (1 + 323 % 2) * 3 ^ m := by
  refine ⟨313, 2, 1, prime_313, by decide, by decide, squarefree_10, by decide⟩
private theorem exists_324 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 324 % 2) * 3 ^ m) ∧
      324 = p + 2 ^ k + (1 + 324 % 2) * 3 ^ m := by
  refine ⟨313, 1, 2, prime_313, by decide, by decide, squarefree_11, by decide⟩
private theorem exists_325 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 325 % 2) * 3 ^ m) ∧
      325 = p + 2 ^ k + (1 + 325 % 2) * 3 ^ m := by
  refine ⟨311, 3, 1, prime_311, by decide, by decide, squarefree_14, by decide⟩
private theorem exists_326 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 326 % 2) * 3 ^ m) ∧
      326 = p + 2 ^ k + (1 + 326 % 2) * 3 ^ m := by
  refine ⟨313, 2, 2, prime_313, by decide, by decide, squarefree_13, by decide⟩
private theorem exists_327 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 327 % 2) * 3 ^ m) ∧
      327 = p + 2 ^ k + (1 + 327 % 2) * 3 ^ m := by
  refine ⟨317, 2, 1, prime_317, by decide, by decide, squarefree_10, by decide⟩
private theorem exists_328 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 328 % 2) * 3 ^ m) ∧
      328 = p + 2 ^ k + (1 + 328 % 2) * 3 ^ m := by
  refine ⟨317, 1, 2, prime_317, by decide, by decide, squarefree_11, by decide⟩
private theorem exists_329 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 329 % 2) * 3 ^ m) ∧
      329 = p + 2 ^ k + (1 + 329 % 2) * 3 ^ m := by
  refine ⟨307, 2, 2, prime_307, by decide, by decide, squarefree_22, by decide⟩
private theorem exists_330 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 330 % 2) * 3 ^ m) ∧
      330 = p + 2 ^ k + (1 + 330 % 2) * 3 ^ m := by
  refine ⟨317, 2, 2, prime_317, by decide, by decide, squarefree_13, by decide⟩
private theorem exists_331 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 331 % 2) * 3 ^ m) ∧
      331 = p + 2 ^ k + (1 + 331 % 2) * 3 ^ m := by
  refine ⟨317, 3, 1, prime_317, by decide, by decide, squarefree_14, by decide⟩
private theorem exists_332 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 332 % 2) * 3 ^ m) ∧
      332 = p + 2 ^ k + (1 + 332 % 2) * 3 ^ m := by
  refine ⟨313, 4, 1, prime_313, by decide, by decide, squarefree_19, by decide⟩
private theorem exists_333 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 333 % 2) * 3 ^ m) ∧
      333 = p + 2 ^ k + (1 + 333 % 2) * 3 ^ m := by
  refine ⟨311, 2, 2, prime_311, by decide, by decide, squarefree_22, by decide⟩
private theorem exists_334 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 334 % 2) * 3 ^ m) ∧
      334 = p + 2 ^ k + (1 + 334 % 2) * 3 ^ m := by
  refine ⟨251, 1, 4, prime_251, by decide, by decide, squarefree_83, by decide⟩
private theorem exists_335 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 335 % 2) * 3 ^ m) ∧
      335 = p + 2 ^ k + (1 + 335 % 2) * 3 ^ m := by
  refine ⟨313, 2, 2, prime_313, by decide, by decide, squarefree_22, by decide⟩
private theorem exists_336 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 336 % 2) * 3 ^ m) ∧
      336 = p + 2 ^ k + (1 + 336 % 2) * 3 ^ m := by
  refine ⟨331, 1, 1, prime_331, by decide, by decide, squarefree_5, by decide⟩
private theorem exists_337 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 337 % 2) * 3 ^ m) ∧
      337 = p + 2 ^ k + (1 + 337 % 2) * 3 ^ m := by
  refine ⟨311, 3, 2, prime_311, by decide, by decide, squarefree_26, by decide⟩
private theorem exists_338 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 338 % 2) * 3 ^ m) ∧
      338 = p + 2 ^ k + (1 + 338 % 2) * 3 ^ m := by
  refine ⟨331, 2, 1, prime_331, by decide, by decide, squarefree_7, by decide⟩
private theorem exists_339 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 339 % 2) * 3 ^ m) ∧
      339 = p + 2 ^ k + (1 + 339 % 2) * 3 ^ m := by
  refine ⟨317, 2, 2, prime_317, by decide, by decide, squarefree_22, by decide⟩
private theorem exists_340 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 340 % 2) * 3 ^ m) ∧
      340 = p + 2 ^ k + (1 + 340 % 2) * 3 ^ m := by
  refine ⟨311, 1, 3, prime_311, by decide, by decide, squarefree_29, by decide⟩
private theorem exists_341 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 341 % 2) * 3 ^ m) ∧
      341 = p + 2 ^ k + (1 + 341 % 2) * 3 ^ m := by
  refine ⟨331, 2, 1, prime_331, by decide, by decide, squarefree_10, by decide⟩
private theorem exists_342 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 342 % 2) * 3 ^ m) ∧
      342 = p + 2 ^ k + (1 + 342 % 2) * 3 ^ m := by
  refine ⟨337, 1, 1, prime_337, by decide, by decide, squarefree_5, by decide⟩
private theorem exists_343 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 343 % 2) * 3 ^ m) ∧
      343 = p + 2 ^ k + (1 + 343 % 2) * 3 ^ m := by
  refine ⟨317, 3, 2, prime_317, by decide, by decide, squarefree_26, by decide⟩
private theorem exists_344 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 344 % 2) * 3 ^ m) ∧
      344 = p + 2 ^ k + (1 + 344 % 2) * 3 ^ m := by
  refine ⟨337, 2, 1, prime_337, by decide, by decide, squarefree_7, by decide⟩
private theorem exists_345 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 345 % 2) * 3 ^ m) ∧
      345 = p + 2 ^ k + (1 + 345 % 2) * 3 ^ m := by
  refine ⟨179, 2, 4, prime_179, by decide, by decide, squarefree_166, by decide⟩
private theorem exists_346 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 346 % 2) * 3 ^ m) ∧
      346 = p + 2 ^ k + (1 + 346 % 2) * 3 ^ m := by
  refine ⟨317, 1, 3, prime_317, by decide, by decide, squarefree_29, by decide⟩
private theorem exists_347 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 347 % 2) * 3 ^ m) ∧
      347 = p + 2 ^ k + (1 + 347 % 2) * 3 ^ m := by
  refine ⟨337, 2, 1, prime_337, by decide, by decide, squarefree_10, by decide⟩
private theorem exists_348 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 348 % 2) * 3 ^ m) ∧
      348 = p + 2 ^ k + (1 + 348 % 2) * 3 ^ m := by
  refine ⟨337, 1, 2, prime_337, by decide, by decide, squarefree_11, by decide⟩
private theorem exists_349 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 349 % 2) * 3 ^ m) ∧
      349 = p + 2 ^ k + (1 + 349 % 2) * 3 ^ m := by
  refine ⟨179, 3, 4, prime_179, by decide, by decide, squarefree_170, by decide⟩
private theorem exists_350 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 350 % 2) * 3 ^ m) ∧
      350 = p + 2 ^ k + (1 + 350 % 2) * 3 ^ m := by
  refine ⟨337, 2, 2, prime_337, by decide, by decide, squarefree_13, by decide⟩
private theorem exists_351 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 351 % 2) * 3 ^ m) ∧
      351 = p + 2 ^ k + (1 + 351 % 2) * 3 ^ m := by
  refine ⟨293, 2, 3, prime_293, by decide, by decide, squarefree_58, by decide⟩
private theorem exists_352 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 352 % 2) * 3 ^ m) ∧
      352 = p + 2 ^ k + (1 + 352 % 2) * 3 ^ m := by
  refine ⟨347, 1, 1, prime_347, by decide, by decide, squarefree_5, by decide⟩
private theorem exists_353 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 353 % 2) * 3 ^ m) ∧
      353 = p + 2 ^ k + (1 + 353 % 2) * 3 ^ m := by
  refine ⟨331, 2, 2, prime_331, by decide, by decide, squarefree_22, by decide⟩
private theorem exists_354 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 354 % 2) * 3 ^ m) ∧
      354 = p + 2 ^ k + (1 + 354 % 2) * 3 ^ m := by
  refine ⟨349, 1, 1, prime_349, by decide, by decide, squarefree_5, by decide⟩
private theorem exists_355 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 355 % 2) * 3 ^ m) ∧
      355 = p + 2 ^ k + (1 + 355 % 2) * 3 ^ m := by
  refine ⟨293, 3, 3, prime_293, by decide, by decide, squarefree_62, by decide⟩
private theorem exists_356 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 356 % 2) * 3 ^ m) ∧
      356 = p + 2 ^ k + (1 + 356 % 2) * 3 ^ m := by
  refine ⟨349, 2, 1, prime_349, by decide, by decide, squarefree_7, by decide⟩
private theorem exists_357 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 357 % 2) * 3 ^ m) ∧
      357 = p + 2 ^ k + (1 + 357 % 2) * 3 ^ m := by
  refine ⟨347, 2, 1, prime_347, by decide, by decide, squarefree_10, by decide⟩
private theorem exists_358 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 358 % 2) * 3 ^ m) ∧
      358 = p + 2 ^ k + (1 + 358 % 2) * 3 ^ m := by
  refine ⟨353, 1, 1, prime_353, by decide, by decide, squarefree_5, by decide⟩
private theorem exists_359 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 359 % 2) * 3 ^ m) ∧
      359 = p + 2 ^ k + (1 + 359 % 2) * 3 ^ m := by
  refine ⟨349, 2, 1, prime_349, by decide, by decide, squarefree_10, by decide⟩
private theorem exists_360 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 360 % 2) * 3 ^ m) ∧
      360 = p + 2 ^ k + (1 + 360 % 2) * 3 ^ m := by
  refine ⟨349, 1, 2, prime_349, by decide, by decide, squarefree_11, by decide⟩
private theorem exists_361 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 361 % 2) * 3 ^ m) ∧
      361 = p + 2 ^ k + (1 + 361 % 2) * 3 ^ m := by
  refine ⟨347, 3, 1, prime_347, by decide, by decide, squarefree_14, by decide⟩
private theorem exists_362 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 362 % 2) * 3 ^ m) ∧
      362 = p + 2 ^ k + (1 + 362 % 2) * 3 ^ m := by
  refine ⟨349, 2, 2, prime_349, by decide, by decide, squarefree_13, by decide⟩
private theorem exists_363 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 363 % 2) * 3 ^ m) ∧
      363 = p + 2 ^ k + (1 + 363 % 2) * 3 ^ m := by
  refine ⟨353, 2, 1, prime_353, by decide, by decide, squarefree_10, by decide⟩
private theorem exists_364 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 364 % 2) * 3 ^ m) ∧
      364 = p + 2 ^ k + (1 + 364 % 2) * 3 ^ m := by
  refine ⟨359, 1, 1, prime_359, by decide, by decide, squarefree_5, by decide⟩
private theorem exists_365 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 365 % 2) * 3 ^ m) ∧
      365 = p + 2 ^ k + (1 + 365 % 2) * 3 ^ m := by
  refine ⟨307, 2, 3, prime_307, by decide, by decide, squarefree_58, by decide⟩
private theorem exists_366 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 366 % 2) * 3 ^ m) ∧
      366 = p + 2 ^ k + (1 + 366 % 2) * 3 ^ m := by
  refine ⟨337, 1, 3, prime_337, by decide, by decide, squarefree_29, by decide⟩
private theorem exists_367 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 367 % 2) * 3 ^ m) ∧
      367 = p + 2 ^ k + (1 + 367 % 2) * 3 ^ m := by
  refine ⟨353, 3, 1, prime_353, by decide, by decide, squarefree_14, by decide⟩
private theorem exists_368 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 368 % 2) * 3 ^ m) ∧
      368 = p + 2 ^ k + (1 + 368 % 2) * 3 ^ m := by
  refine ⟨337, 2, 3, prime_337, by decide, by decide, squarefree_31, by decide⟩
private theorem exists_369 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 369 % 2) * 3 ^ m) ∧
      369 = p + 2 ^ k + (1 + 369 % 2) * 3 ^ m := by
  refine ⟨359, 2, 1, prime_359, by decide, by decide, squarefree_10, by decide⟩
private theorem exists_370 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 370 % 2) * 3 ^ m) ∧
      370 = p + 2 ^ k + (1 + 370 % 2) * 3 ^ m := by
  refine ⟨359, 1, 2, prime_359, by decide, by decide, squarefree_11, by decide⟩
private theorem exists_371 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 371 % 2) * 3 ^ m) ∧
      371 = p + 2 ^ k + (1 + 371 % 2) * 3 ^ m := by
  refine ⟨349, 2, 2, prime_349, by decide, by decide, squarefree_22, by decide⟩
private theorem exists_372 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 372 % 2) * 3 ^ m) ∧
      372 = p + 2 ^ k + (1 + 372 % 2) * 3 ^ m := by
  refine ⟨367, 1, 1, prime_367, by decide, by decide, squarefree_5, by decide⟩
private theorem exists_373 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 373 % 2) * 3 ^ m) ∧
      373 = p + 2 ^ k + (1 + 373 % 2) * 3 ^ m := by
  refine ⟨359, 3, 1, prime_359, by decide, by decide, squarefree_14, by decide⟩
private theorem exists_374 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 374 % 2) * 3 ^ m) ∧
      374 = p + 2 ^ k + (1 + 374 % 2) * 3 ^ m := by
  refine ⟨367, 2, 1, prime_367, by decide, by decide, squarefree_7, by decide⟩
private theorem exists_375 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 375 % 2) * 3 ^ m) ∧
      375 = p + 2 ^ k + (1 + 375 % 2) * 3 ^ m := by
  refine ⟨353, 2, 2, prime_353, by decide, by decide, squarefree_22, by decide⟩
private theorem exists_376 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 376 % 2) * 3 ^ m) ∧
      376 = p + 2 ^ k + (1 + 376 % 2) * 3 ^ m := by
  refine ⟨347, 1, 3, prime_347, by decide, by decide, squarefree_29, by decide⟩
private theorem exists_377 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 377 % 2) * 3 ^ m) ∧
      377 = p + 2 ^ k + (1 + 377 % 2) * 3 ^ m := by
  refine ⟨367, 2, 1, prime_367, by decide, by decide, squarefree_10, by decide⟩
private theorem exists_378 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 378 % 2) * 3 ^ m) ∧
      378 = p + 2 ^ k + (1 + 378 % 2) * 3 ^ m := by
  refine ⟨373, 1, 1, prime_373, by decide, by decide, squarefree_5, by decide⟩
private theorem exists_379 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 379 % 2) * 3 ^ m) ∧
      379 = p + 2 ^ k + (1 + 379 % 2) * 3 ^ m := by
  refine ⟨353, 3, 2, prime_353, by decide, by decide, squarefree_26, by decide⟩
private theorem exists_380 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 380 % 2) * 3 ^ m) ∧
      380 = p + 2 ^ k + (1 + 380 % 2) * 3 ^ m := by
  refine ⟨373, 2, 1, prime_373, by decide, by decide, squarefree_7, by decide⟩
private theorem exists_381 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 381 % 2) * 3 ^ m) ∧
      381 = p + 2 ^ k + (1 + 381 % 2) * 3 ^ m := by
  refine ⟨359, 2, 2, prime_359, by decide, by decide, squarefree_22, by decide⟩
private theorem exists_382 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 382 % 2) * 3 ^ m) ∧
      382 = p + 2 ^ k + (1 + 382 % 2) * 3 ^ m := by
  refine ⟨353, 1, 3, prime_353, by decide, by decide, squarefree_29, by decide⟩
private theorem exists_383 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 383 % 2) * 3 ^ m) ∧
      383 = p + 2 ^ k + (1 + 383 % 2) * 3 ^ m := by
  refine ⟨373, 2, 1, prime_373, by decide, by decide, squarefree_10, by decide⟩
private theorem exists_384 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 384 % 2) * 3 ^ m) ∧
      384 = p + 2 ^ k + (1 + 384 % 2) * 3 ^ m := by
  refine ⟨379, 1, 1, prime_379, by decide, by decide, squarefree_5, by decide⟩
private theorem exists_385 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 385 % 2) * 3 ^ m) ∧
      385 = p + 2 ^ k + (1 + 385 % 2) * 3 ^ m := by
  refine ⟨359, 3, 2, prime_359, by decide, by decide, squarefree_26, by decide⟩
private theorem exists_386 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 386 % 2) * 3 ^ m) ∧
      386 = p + 2 ^ k + (1 + 386 % 2) * 3 ^ m := by
  refine ⟨379, 2, 1, prime_379, by decide, by decide, squarefree_7, by decide⟩
private theorem exists_387 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 387 % 2) * 3 ^ m) ∧
      387 = p + 2 ^ k + (1 + 387 % 2) * 3 ^ m := by
  refine ⟨373, 3, 1, prime_373, by decide, by decide, squarefree_14, by decide⟩
private theorem exists_388 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 388 % 2) * 3 ^ m) ∧
      388 = p + 2 ^ k + (1 + 388 % 2) * 3 ^ m := by
  refine ⟨383, 1, 1, prime_383, by decide, by decide, squarefree_5, by decide⟩
private theorem exists_389 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 389 % 2) * 3 ^ m) ∧
      389 = p + 2 ^ k + (1 + 389 % 2) * 3 ^ m := by
  refine ⟨379, 2, 1, prime_379, by decide, by decide, squarefree_10, by decide⟩
private theorem exists_390 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 390 % 2) * 3 ^ m) ∧
      390 = p + 2 ^ k + (1 + 390 % 2) * 3 ^ m := by
  refine ⟨379, 1, 2, prime_379, by decide, by decide, squarefree_11, by decide⟩
private theorem exists_391 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 391 % 2) * 3 ^ m) ∧
      391 = p + 2 ^ k + (1 + 391 % 2) * 3 ^ m := by
  refine ⟨353, 5, 1, prime_353, by decide, by decide, squarefree_38, by decide⟩
private theorem exists_392 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 392 % 2) * 3 ^ m) ∧
      392 = p + 2 ^ k + (1 + 392 % 2) * 3 ^ m := by
  refine ⟨379, 2, 2, prime_379, by decide, by decide, squarefree_13, by decide⟩
private theorem exists_393 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 393 % 2) * 3 ^ m) ∧
      393 = p + 2 ^ k + (1 + 393 % 2) * 3 ^ m := by
  refine ⟨383, 2, 1, prime_383, by decide, by decide, squarefree_10, by decide⟩
private theorem exists_394 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 394 % 2) * 3 ^ m) ∧
      394 = p + 2 ^ k + (1 + 394 % 2) * 3 ^ m := by
  refine ⟨389, 1, 1, prime_389, by decide, by decide, squarefree_5, by decide⟩
private theorem exists_395 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 395 % 2) * 3 ^ m) ∧
      395 = p + 2 ^ k + (1 + 395 % 2) * 3 ^ m := by
  refine ⟨373, 2, 2, prime_373, by decide, by decide, squarefree_22, by decide⟩
private theorem exists_396 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 396 % 2) * 3 ^ m) ∧
      396 = p + 2 ^ k + (1 + 396 % 2) * 3 ^ m := by
  refine ⟨367, 1, 3, prime_367, by decide, by decide, squarefree_29, by decide⟩
private theorem exists_397 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 397 % 2) * 3 ^ m) ∧
      397 = p + 2 ^ k + (1 + 397 % 2) * 3 ^ m := by
  refine ⟨383, 3, 1, prime_383, by decide, by decide, squarefree_14, by decide⟩
private theorem exists_398 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 398 % 2) * 3 ^ m) ∧
      398 = p + 2 ^ k + (1 + 398 % 2) * 3 ^ m := by
  refine ⟨367, 2, 3, prime_367, by decide, by decide, squarefree_31, by decide⟩
private theorem exists_399 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 399 % 2) * 3 ^ m) ∧
      399 = p + 2 ^ k + (1 + 399 % 2) * 3 ^ m := by
  refine ⟨389, 2, 1, prime_389, by decide, by decide, squarefree_10, by decide⟩
private theorem exists_400 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 400 % 2) * 3 ^ m) ∧
      400 = p + 2 ^ k + (1 + 400 % 2) * 3 ^ m := by
  refine ⟨389, 1, 2, prime_389, by decide, by decide, squarefree_11, by decide⟩
private theorem exists_401 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 401 % 2) * 3 ^ m) ∧
      401 = p + 2 ^ k + (1 + 401 % 2) * 3 ^ m := by
  refine ⟨379, 2, 2, prime_379, by decide, by decide, squarefree_22, by decide⟩
private theorem exists_402 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 402 % 2) * 3 ^ m) ∧
      402 = p + 2 ^ k + (1 + 402 % 2) * 3 ^ m := by
  refine ⟨397, 1, 1, prime_397, by decide, by decide, squarefree_5, by decide⟩
private theorem exists_403 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 403 % 2) * 3 ^ m) ∧
      403 = p + 2 ^ k + (1 + 403 % 2) * 3 ^ m := by
  refine ⟨389, 3, 1, prime_389, by decide, by decide, squarefree_14, by decide⟩
private theorem exists_404 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 404 % 2) * 3 ^ m) ∧
      404 = p + 2 ^ k + (1 + 404 % 2) * 3 ^ m := by
  refine ⟨397, 2, 1, prime_397, by decide, by decide, squarefree_7, by decide⟩
private theorem exists_405 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 405 % 2) * 3 ^ m) ∧
      405 = p + 2 ^ k + (1 + 405 % 2) * 3 ^ m := by
  refine ⟨383, 2, 2, prime_383, by decide, by decide, squarefree_22, by decide⟩
private theorem exists_406 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 406 % 2) * 3 ^ m) ∧
      406 = p + 2 ^ k + (1 + 406 % 2) * 3 ^ m := by
  refine ⟨401, 1, 1, prime_401, by decide, by decide, squarefree_5, by decide⟩
private theorem exists_407 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 407 % 2) * 3 ^ m) ∧
      407 = p + 2 ^ k + (1 + 407 % 2) * 3 ^ m := by
  refine ⟨397, 2, 1, prime_397, by decide, by decide, squarefree_10, by decide⟩
private theorem exists_408 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 408 % 2) * 3 ^ m) ∧
      408 = p + 2 ^ k + (1 + 408 % 2) * 3 ^ m := by
  refine ⟨397, 1, 2, prime_397, by decide, by decide, squarefree_11, by decide⟩
private theorem exists_409 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 409 % 2) * 3 ^ m) ∧
      409 = p + 2 ^ k + (1 + 409 % 2) * 3 ^ m := by
  refine ⟨383, 3, 2, prime_383, by decide, by decide, squarefree_26, by decide⟩
private theorem exists_410 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 410 % 2) * 3 ^ m) ∧
      410 = p + 2 ^ k + (1 + 410 % 2) * 3 ^ m := by
  refine ⟨397, 2, 2, prime_397, by decide, by decide, squarefree_13, by decide⟩
private theorem exists_411 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 411 % 2) * 3 ^ m) ∧
      411 = p + 2 ^ k + (1 + 411 % 2) * 3 ^ m := by
  refine ⟨401, 2, 1, prime_401, by decide, by decide, squarefree_10, by decide⟩
private theorem exists_412 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 412 % 2) * 3 ^ m) ∧
      412 = p + 2 ^ k + (1 + 412 % 2) * 3 ^ m := by
  refine ⟨401, 1, 2, prime_401, by decide, by decide, squarefree_11, by decide⟩
private theorem exists_413 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 413 % 2) * 3 ^ m) ∧
      413 = p + 2 ^ k + (1 + 413 % 2) * 3 ^ m := by
  refine ⟨379, 4, 2, prime_379, by decide, by decide, squarefree_34, by decide⟩
private theorem exists_414 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 414 % 2) * 3 ^ m) ∧
      414 = p + 2 ^ k + (1 + 414 % 2) * 3 ^ m := by
  refine ⟨409, 1, 1, prime_409, by decide, by decide, squarefree_5, by decide⟩
private theorem exists_415 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 415 % 2) * 3 ^ m) ∧
      415 = p + 2 ^ k + (1 + 415 % 2) * 3 ^ m := by
  refine ⟨401, 3, 1, prime_401, by decide, by decide, squarefree_14, by decide⟩
private theorem exists_416 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 416 % 2) * 3 ^ m) ∧
      416 = p + 2 ^ k + (1 + 416 % 2) * 3 ^ m := by
  refine ⟨409, 2, 1, prime_409, by decide, by decide, squarefree_7, by decide⟩
private theorem exists_417 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 417 % 2) * 3 ^ m) ∧
      417 = p + 2 ^ k + (1 + 417 % 2) * 3 ^ m := by
  refine ⟨359, 2, 3, prime_359, by decide, by decide, squarefree_58, by decide⟩
private theorem exists_418 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 418 % 2) * 3 ^ m) ∧
      418 = p + 2 ^ k + (1 + 418 % 2) * 3 ^ m := by
  refine ⟨389, 1, 3, prime_389, by decide, by decide, squarefree_29, by decide⟩
private theorem exists_419 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 419 % 2) * 3 ^ m) ∧
      419 = p + 2 ^ k + (1 + 419 % 2) * 3 ^ m := by
  refine ⟨409, 2, 1, prime_409, by decide, by decide, squarefree_10, by decide⟩
private theorem exists_420 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 420 % 2) * 3 ^ m) ∧
      420 = p + 2 ^ k + (1 + 420 % 2) * 3 ^ m := by
  refine ⟨409, 1, 2, prime_409, by decide, by decide, squarefree_11, by decide⟩
private theorem exists_421 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 421 % 2) * 3 ^ m) ∧
      421 = p + 2 ^ k + (1 + 421 % 2) * 3 ^ m := by
  refine ⟨359, 3, 3, prime_359, by decide, by decide, squarefree_62, by decide⟩
private theorem exists_422 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 422 % 2) * 3 ^ m) ∧
      422 = p + 2 ^ k + (1 + 422 % 2) * 3 ^ m := by
  refine ⟨409, 2, 2, prime_409, by decide, by decide, squarefree_13, by decide⟩
private theorem exists_423 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 423 % 2) * 3 ^ m) ∧
      423 = p + 2 ^ k + (1 + 423 % 2) * 3 ^ m := by
  refine ⟨401, 2, 2, prime_401, by decide, by decide, squarefree_22, by decide⟩
private theorem exists_424 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 424 % 2) * 3 ^ m) ∧
      424 = p + 2 ^ k + (1 + 424 % 2) * 3 ^ m := by
  refine ⟨419, 1, 1, prime_419, by decide, by decide, squarefree_5, by decide⟩
private theorem exists_425 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 425 % 2) * 3 ^ m) ∧
      425 = p + 2 ^ k + (1 + 425 % 2) * 3 ^ m := by
  refine ⟨367, 2, 3, prime_367, by decide, by decide, squarefree_58, by decide⟩
private theorem exists_426 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 426 % 2) * 3 ^ m) ∧
      426 = p + 2 ^ k + (1 + 426 % 2) * 3 ^ m := by
  refine ⟨421, 1, 1, prime_421, by decide, by decide, squarefree_5, by decide⟩
private theorem exists_427 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 427 % 2) * 3 ^ m) ∧
      427 = p + 2 ^ k + (1 + 427 % 2) * 3 ^ m := by
  refine ⟨401, 3, 2, prime_401, by decide, by decide, squarefree_26, by decide⟩
private theorem exists_428 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 428 % 2) * 3 ^ m) ∧
      428 = p + 2 ^ k + (1 + 428 % 2) * 3 ^ m := by
  refine ⟨421, 2, 1, prime_421, by decide, by decide, squarefree_7, by decide⟩
private theorem exists_429 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 429 % 2) * 3 ^ m) ∧
      429 = p + 2 ^ k + (1 + 429 % 2) * 3 ^ m := by
  refine ⟨419, 2, 1, prime_419, by decide, by decide, squarefree_10, by decide⟩
private theorem exists_430 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 430 % 2) * 3 ^ m) ∧
      430 = p + 2 ^ k + (1 + 430 % 2) * 3 ^ m := by
  refine ⟨419, 1, 2, prime_419, by decide, by decide, squarefree_11, by decide⟩
private theorem exists_431 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 431 % 2) * 3 ^ m) ∧
      431 = p + 2 ^ k + (1 + 431 % 2) * 3 ^ m := by
  refine ⟨421, 2, 1, prime_421, by decide, by decide, squarefree_10, by decide⟩
private theorem exists_432 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 432 % 2) * 3 ^ m) ∧
      432 = p + 2 ^ k + (1 + 432 % 2) * 3 ^ m := by
  refine ⟨421, 1, 2, prime_421, by decide, by decide, squarefree_11, by decide⟩
private theorem exists_433 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 433 % 2) * 3 ^ m) ∧
      433 = p + 2 ^ k + (1 + 433 % 2) * 3 ^ m := by
  refine ⟨419, 3, 1, prime_419, by decide, by decide, squarefree_14, by decide⟩
private theorem exists_434 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 434 % 2) * 3 ^ m) ∧
      434 = p + 2 ^ k + (1 + 434 % 2) * 3 ^ m := by
  refine ⟨421, 2, 2, prime_421, by decide, by decide, squarefree_13, by decide⟩
private theorem exists_435 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 435 % 2) * 3 ^ m) ∧
      435 = p + 2 ^ k + (1 + 435 % 2) * 3 ^ m := by
  refine ⟨269, 2, 4, prime_269, by decide, by decide, squarefree_166, by decide⟩
private theorem exists_436 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 436 % 2) * 3 ^ m) ∧
      436 = p + 2 ^ k + (1 + 436 % 2) * 3 ^ m := by
  refine ⟨431, 1, 1, prime_431, by decide, by decide, squarefree_5, by decide⟩
private theorem exists_437 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 437 % 2) * 3 ^ m) ∧
      437 = p + 2 ^ k + (1 + 437 % 2) * 3 ^ m := by
  refine ⟨379, 2, 3, prime_379, by decide, by decide, squarefree_58, by decide⟩
private theorem exists_438 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 438 % 2) * 3 ^ m) ∧
      438 = p + 2 ^ k + (1 + 438 % 2) * 3 ^ m := by
  refine ⟨433, 1, 1, prime_433, by decide, by decide, squarefree_5, by decide⟩
private theorem exists_439 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 439 % 2) * 3 ^ m) ∧
      439 = p + 2 ^ k + (1 + 439 % 2) * 3 ^ m := by
  refine ⟨269, 3, 4, prime_269, by decide, by decide, squarefree_170, by decide⟩
private theorem exists_440 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 440 % 2) * 3 ^ m) ∧
      440 = p + 2 ^ k + (1 + 440 % 2) * 3 ^ m := by
  refine ⟨433, 2, 1, prime_433, by decide, by decide, squarefree_7, by decide⟩
private theorem exists_441 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 441 % 2) * 3 ^ m) ∧
      441 = p + 2 ^ k + (1 + 441 % 2) * 3 ^ m := by
  refine ⟨431, 2, 1, prime_431, by decide, by decide, squarefree_10, by decide⟩
private theorem exists_442 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 442 % 2) * 3 ^ m) ∧
      442 = p + 2 ^ k + (1 + 442 % 2) * 3 ^ m := by
  refine ⟨431, 1, 2, prime_431, by decide, by decide, squarefree_11, by decide⟩
private theorem exists_443 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 443 % 2) * 3 ^ m) ∧
      443 = p + 2 ^ k + (1 + 443 % 2) * 3 ^ m := by
  refine ⟨433, 2, 1, prime_433, by decide, by decide, squarefree_10, by decide⟩
private theorem exists_444 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 444 % 2) * 3 ^ m) ∧
      444 = p + 2 ^ k + (1 + 444 % 2) * 3 ^ m := by
  refine ⟨439, 1, 1, prime_439, by decide, by decide, squarefree_5, by decide⟩
private theorem exists_445 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 445 % 2) * 3 ^ m) ∧
      445 = p + 2 ^ k + (1 + 445 % 2) * 3 ^ m := by
  refine ⟨431, 3, 1, prime_431, by decide, by decide, squarefree_14, by decide⟩
private theorem exists_446 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 446 % 2) * 3 ^ m) ∧
      446 = p + 2 ^ k + (1 + 446 % 2) * 3 ^ m := by
  refine ⟨439, 2, 1, prime_439, by decide, by decide, squarefree_7, by decide⟩
private theorem exists_447 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 447 % 2) * 3 ^ m) ∧
      447 = p + 2 ^ k + (1 + 447 % 2) * 3 ^ m := by
  refine ⟨389, 2, 3, prime_389, by decide, by decide, squarefree_58, by decide⟩
private theorem exists_448 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 448 % 2) * 3 ^ m) ∧
      448 = p + 2 ^ k + (1 + 448 % 2) * 3 ^ m := by
  refine ⟨443, 1, 1, prime_443, by decide, by decide, squarefree_5, by decide⟩
private theorem exists_449 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 449 % 2) * 3 ^ m) ∧
      449 = p + 2 ^ k + (1 + 449 % 2) * 3 ^ m := by
  refine ⟨439, 2, 1, prime_439, by decide, by decide, squarefree_10, by decide⟩
private theorem exists_450 :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + 450 % 2) * 3 ^ m) ∧
      450 = p + 2 ^ k + (1 + 450 % 2) * 3 ^ m := by
  refine ⟨439, 1, 2, prime_439, by decide, by decide, squarefree_11, by decide⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (h11 : 11 < n) :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧ n = p + 2 ^ k + (1 + n % 2) * 3 ^ m := by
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
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (h11 : 11 < n) :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧ n = p + 2 ^ k + (1 + n % 2) * 3 ^ m := by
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
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (h11 : 11 < n) :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧ n = p + 2 ^ k + (1 + n % 2) * 3 ^ m := by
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
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (h11 : 11 < n) :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧ n = p + 2 ^ k + (1 + n % 2) * 3 ^ m := by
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
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (h11 : 11 < n) :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧ n = p + 2 ^ k + (1 + n % 2) * 3 ^ m := by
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
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (h11 : 11 < n) :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧ n = p + 2 ^ k + (1 + n % 2) * 3 ^ m := by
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
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (h11 : 11 < n) :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧ n = p + 2 ^ k + (1 + n % 2) * 3 ^ m := by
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
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) (h11 : 11 < n) :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧ n = p + 2 ^ k + (1 + n % 2) * 3 ^ m := by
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

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) (h11 : 11 < n) :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧ n = p + 2 ^ k + (1 + n % 2) * 3 ^ m := by
  have hlo : 301 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 450 := hN
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hlo (Nat.lt_succ_iff.mp hcut321) h11
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341) h11
  rcases Nat.lt_or_ge n 361 with hcut361 | hcut361
  · exact exists_block_341_360 n hcut341 (Nat.lt_succ_iff.mp hcut361) h11
  rcases Nat.lt_or_ge n 381 with hcut381 | hcut381
  · exact exists_block_361_380 n hcut361 (Nat.lt_succ_iff.mp hcut381) h11
  rcases Nat.lt_or_ge n 401 with hcut401 | hcut401
  · exact exists_block_381_400 n hcut381 (Nat.lt_succ_iff.mp hcut401) h11
  rcases Nat.lt_or_ge n 421 with hcut421 | hcut421
  · exact exists_block_401_420 n hcut401 (Nat.lt_succ_iff.mp hcut421) h11
  rcases Nat.lt_or_ge n 441 with hcut441 | hcut441
  · exact exists_block_421_440 n hcut421 (Nat.lt_succ_iff.mp hcut441) h11
  exact exists_block_441_450 n hcut441 hhi h11

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → 11 < n →
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧
      n = p + 2 ^ k + (1 + n % 2) * 3 ^ m

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → 11 < n →
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧
      n = p + 2 ^ k + (1 + n % 2) * 3 ^ m

theorem H1_holds : H1 := by
  intro n hn hN h11
  exact exists_of_range n hn hN h11

theorem main : H1 → H2 → OMA.R_oeis_a304034_R1.H2 := by
  intro h1 h2 n hn h11
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h h11
  · exact h1 n hn h h11

end OMA.R_oeis_a304034_R1_H2_R1

