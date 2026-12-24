import OMAReductions.R_oeis_a303934_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 satisfies the leftover claim H2 of oeis-a303934.R1, by explicit witnesses.
  The leftover is every n > 450.
-/

namespace OMA.R_oeis_a303934_R1_H2_R1

private theorem exists_301 (_h1 : 1 < 301) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 301 = p + 2 ^ k + 5 ^ m :=
  ⟨599, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_302 (_h1 : 1 < 302) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 302 = p + 2 ^ k + 5 ^ m :=
  ⟨601, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_303 (_h1 : 1 < 303) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 303 = p + 2 ^ k + 5 ^ m :=
  ⟨599, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_304 (_h1 : 1 < 304) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 304 = p + 2 ^ k + 5 ^ m :=
  ⟨601, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_305 (_h1 : 1 < 305) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 305 = p + 2 ^ k + 5 ^ m :=
  ⟨607, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_306 (_h1 : 1 < 306) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 306 = p + 2 ^ k + 5 ^ m :=
  ⟨607, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_307 (_h1 : 1 < 307) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 307 = p + 2 ^ k + 5 ^ m :=
  ⟨607, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_308 (_h1 : 1 < 308) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 308 = p + 2 ^ k + 5 ^ m :=
  ⟨613, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_309 (_h1 : 1 < 309) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 309 = p + 2 ^ k + 5 ^ m :=
  ⟨491, 1, 3, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 3 = 127 by norm_num]; exact (by norm_num : Nat.Prime 127).squarefree), by norm_num⟩
private theorem exists_310 (_h1 : 1 < 310) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 310 = p + 2 ^ k + 5 ^ m :=
  ⟨617, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_311 (_h1 : 1 < 311) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 311 = p + 2 ^ k + 5 ^ m :=
  ⟨619, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_312 (_h1 : 1 < 312) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 312 = p + 2 ^ k + 5 ^ m :=
  ⟨617, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_313 (_h1 : 1 < 313) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 313 = p + 2 ^ k + 5 ^ m :=
  ⟨619, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_314 (_h1 : 1 < 314) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 314 = p + 2 ^ k + 5 ^ m :=
  ⟨2, 0, 4, by norm_num, (by rw [show (2 : ℕ) ^ 0 + 5 ^ 4 = 626 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 313).squarefree⟩), by norm_num⟩
private theorem exists_315 (_h1 : 1 < 315) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 315 = p + 2 ^ k + 5 ^ m :=
  ⟨503, 1, 3, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 3 = 127 by norm_num]; exact (by norm_num : Nat.Prime 127).squarefree), by norm_num⟩
private theorem exists_316 (_h1 : 1 < 316) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 316 = p + 2 ^ k + 5 ^ m :=
  ⟨5, 1, 4, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 4 = 627 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩), by norm_num⟩
private theorem exists_317 (_h1 : 1 < 317) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 317 = p + 2 ^ k + 5 ^ m :=
  ⟨631, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_318 (_h1 : 1 < 318) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 318 = p + 2 ^ k + 5 ^ m :=
  ⟨509, 1, 3, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 3 = 127 by norm_num]; exact (by norm_num : Nat.Prime 127).squarefree), by norm_num⟩
private theorem exists_319 (_h1 : 1 < 319) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 319 = p + 2 ^ k + 5 ^ m :=
  ⟨631, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_320 (_h1 : 1 < 320) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 320 = p + 2 ^ k + 5 ^ m :=
  ⟨13, 1, 4, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 4 = 627 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩), by norm_num⟩
private theorem exists_321 (_h1 : 1 < 321) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 321 = p + 2 ^ k + 5 ^ m :=
  ⟨613, 2, 2, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 2 = 29 by norm_num]; exact (by norm_num : Nat.Prime 29).squarefree), by norm_num⟩
private theorem exists_322 (_h1 : 1 < 322) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 322 = p + 2 ^ k + 5 ^ m :=
  ⟨641, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_323 (_h1 : 1 < 323) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 323 = p + 2 ^ k + 5 ^ m :=
  ⟨643, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_324 (_h1 : 1 < 324) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 324 = p + 2 ^ k + 5 ^ m :=
  ⟨641, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_325 (_h1 : 1 < 325) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 325 = p + 2 ^ k + 5 ^ m :=
  ⟨647, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_326 (_h1 : 1 < 326) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 326 = p + 2 ^ k + 5 ^ m :=
  ⟨647, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_327 (_h1 : 1 < 327) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 327 = p + 2 ^ k + 5 ^ m :=
  ⟨647, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_328 (_h1 : 1 < 328) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 328 = p + 2 ^ k + 5 ^ m :=
  ⟨653, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_329 (_h1 : 1 < 329) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 329 = p + 2 ^ k + 5 ^ m :=
  ⟨31, 1, 4, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 4 = 627 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩), by norm_num⟩
private theorem exists_330 (_h1 : 1 < 330) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 330 = p + 2 ^ k + 5 ^ m :=
  ⟨653, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_331 (_h1 : 1 < 331) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 331 = p + 2 ^ k + 5 ^ m :=
  ⟨659, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_332 (_h1 : 1 < 332) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 332 = p + 2 ^ k + 5 ^ m :=
  ⟨661, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_333 (_h1 : 1 < 333) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 333 = p + 2 ^ k + 5 ^ m :=
  ⟨659, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_334 (_h1 : 1 < 334) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 334 = p + 2 ^ k + 5 ^ m :=
  ⟨661, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_335 (_h1 : 1 < 335) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 335 = p + 2 ^ k + 5 ^ m :=
  ⟨43, 1, 4, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 4 = 627 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩), by norm_num⟩
private theorem exists_336 (_h1 : 1 < 336) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 336 = p + 2 ^ k + 5 ^ m :=
  ⟨643, 2, 2, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 2 = 29 by norm_num]; exact (by norm_num : Nat.Prime 29).squarefree), by norm_num⟩
private theorem exists_337 (_h1 : 1 < 337) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 337 = p + 2 ^ k + 5 ^ m :=
  ⟨547, 1, 3, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 3 = 127 by norm_num]; exact (by norm_num : Nat.Prime 127).squarefree), by norm_num⟩
private theorem exists_338 (_h1 : 1 < 338) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 338 = p + 2 ^ k + 5 ^ m :=
  ⟨673, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_339 (_h1 : 1 < 339) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 339 = p + 2 ^ k + 5 ^ m :=
  ⟨673, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_340 (_h1 : 1 < 340) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 340 = p + 2 ^ k + 5 ^ m :=
  ⟨677, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_341 (_h1 : 1 < 341) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 341 = p + 2 ^ k + 5 ^ m :=
  ⟨677, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_342 (_h1 : 1 < 342) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 342 = p + 2 ^ k + 5 ^ m :=
  ⟨677, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_343 (_h1 : 1 < 343) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 343 = p + 2 ^ k + 5 ^ m :=
  ⟨683, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_344 (_h1 : 1 < 344) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 344 = p + 2 ^ k + 5 ^ m :=
  ⟨61, 1, 4, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 4 = 627 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩), by norm_num⟩
private theorem exists_345 (_h1 : 1 < 345) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 345 = p + 2 ^ k + 5 ^ m :=
  ⟨683, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_346 (_h1 : 1 < 346) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 346 = p + 2 ^ k + 5 ^ m :=
  ⟨563, 2, 3, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 3 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_347 (_h1 : 1 < 347) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 347 = p + 2 ^ k + 5 ^ m :=
  ⟨691, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_348 (_h1 : 1 < 348) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 348 = p + 2 ^ k + 5 ^ m :=
  ⟨569, 1, 3, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 3 = 127 by norm_num]; exact (by norm_num : Nat.Prime 127).squarefree), by norm_num⟩
private theorem exists_349 (_h1 : 1 < 349) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 349 = p + 2 ^ k + 5 ^ m :=
  ⟨691, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_350 (_h1 : 1 < 350) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 350 = p + 2 ^ k + 5 ^ m :=
  ⟨73, 1, 4, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 4 = 627 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩), by norm_num⟩
private theorem exists_351 (_h1 : 1 < 351) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 351 = p + 2 ^ k + 5 ^ m :=
  ⟨673, 2, 2, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 2 = 29 by norm_num]; exact (by norm_num : Nat.Prime 29).squarefree), by norm_num⟩
private theorem exists_352 (_h1 : 1 < 352) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 352 = p + 2 ^ k + 5 ^ m :=
  ⟨701, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_353 (_h1 : 1 < 353) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 353 = p + 2 ^ k + 5 ^ m :=
  ⟨79, 1, 4, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 4 = 627 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩), by norm_num⟩
private theorem exists_354 (_h1 : 1 < 354) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 354 = p + 2 ^ k + 5 ^ m :=
  ⟨701, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_355 (_h1 : 1 < 355) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 355 = p + 2 ^ k + 5 ^ m :=
  ⟨83, 1, 4, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 4 = 627 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩), by norm_num⟩
private theorem exists_356 (_h1 : 1 < 356) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 356 = p + 2 ^ k + 5 ^ m :=
  ⟨709, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_357 (_h1 : 1 < 357) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 357 = p + 2 ^ k + 5 ^ m :=
  ⟨587, 1, 3, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 3 = 127 by norm_num]; exact (by norm_num : Nat.Prime 127).squarefree), by norm_num⟩
private theorem exists_358 (_h1 : 1 < 358) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 358 = p + 2 ^ k + 5 ^ m :=
  ⟨709, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_359 (_h1 : 1 < 359) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 359 = p + 2 ^ k + 5 ^ m :=
  ⟨89, 2, 4, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 4 = 629 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩), by norm_num⟩
private theorem exists_360 (_h1 : 1 < 360) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 360 = p + 2 ^ k + 5 ^ m :=
  ⟨593, 1, 3, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 3 = 127 by norm_num]; exact (by norm_num : Nat.Prime 127).squarefree), by norm_num⟩
private theorem exists_361 (_h1 : 1 < 361) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 361 = p + 2 ^ k + 5 ^ m :=
  ⟨719, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_362 (_h1 : 1 < 362) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 362 = p + 2 ^ k + 5 ^ m :=
  ⟨97, 1, 4, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 4 = 627 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩), by norm_num⟩
private theorem exists_363 (_h1 : 1 < 363) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 363 = p + 2 ^ k + 5 ^ m :=
  ⟨719, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_364 (_h1 : 1 < 364) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 364 = p + 2 ^ k + 5 ^ m :=
  ⟨601, 1, 3, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 3 = 127 by norm_num]; exact (by norm_num : Nat.Prime 127).squarefree), by norm_num⟩
private theorem exists_365 (_h1 : 1 < 365) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 365 = p + 2 ^ k + 5 ^ m :=
  ⟨727, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_366 (_h1 : 1 < 366) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 366 = p + 2 ^ k + 5 ^ m :=
  ⟨727, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_367 (_h1 : 1 < 367) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 367 = p + 2 ^ k + 5 ^ m :=
  ⟨727, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_368 (_h1 : 1 < 368) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 368 = p + 2 ^ k + 5 ^ m :=
  ⟨733, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_369 (_h1 : 1 < 369) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 369 = p + 2 ^ k + 5 ^ m :=
  ⟨733, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_370 (_h1 : 1 < 370) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 370 = p + 2 ^ k + 5 ^ m :=
  ⟨733, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_371 (_h1 : 1 < 371) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 371 = p + 2 ^ k + 5 ^ m :=
  ⟨739, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_372 (_h1 : 1 < 372) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 372 = p + 2 ^ k + 5 ^ m :=
  ⟨617, 1, 3, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 3 = 127 by norm_num]; exact (by norm_num : Nat.Prime 127).squarefree), by norm_num⟩
private theorem exists_373 (_h1 : 1 < 373) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 373 = p + 2 ^ k + 5 ^ m :=
  ⟨743, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_374 (_h1 : 1 < 374) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 374 = p + 2 ^ k + 5 ^ m :=
  ⟨743, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_375 (_h1 : 1 < 375) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 375 = p + 2 ^ k + 5 ^ m :=
  ⟨743, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_376 (_h1 : 1 < 376) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 376 = p + 2 ^ k + 5 ^ m :=
  ⟨739, 3, 1, by norm_num, (by rw [show (2 : ℕ) ^ 3 + 5 ^ 1 = 13 by norm_num]; exact (by norm_num : Nat.Prime 13).squarefree), by norm_num⟩
private theorem exists_377 (_h1 : 1 < 377) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 377 = p + 2 ^ k + 5 ^ m :=
  ⟨751, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_378 (_h1 : 1 < 378) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 378 = p + 2 ^ k + 5 ^ m :=
  ⟨751, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_379 (_h1 : 1 < 379) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 379 = p + 2 ^ k + 5 ^ m :=
  ⟨751, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_380 (_h1 : 1 < 380) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 380 = p + 2 ^ k + 5 ^ m :=
  ⟨757, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_381 (_h1 : 1 < 381) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 381 = p + 2 ^ k + 5 ^ m :=
  ⟨757, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_382 (_h1 : 1 < 382) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 382 = p + 2 ^ k + 5 ^ m :=
  ⟨761, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_383 (_h1 : 1 < 383) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 383 = p + 2 ^ k + 5 ^ m :=
  ⟨139, 1, 4, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 4 = 627 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩), by norm_num⟩
private theorem exists_384 (_h1 : 1 < 384) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 384 = p + 2 ^ k + 5 ^ m :=
  ⟨761, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_385 (_h1 : 1 < 385) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 385 = p + 2 ^ k + 5 ^ m :=
  ⟨643, 1, 3, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 3 = 127 by norm_num]; exact (by norm_num : Nat.Prime 127).squarefree), by norm_num⟩
private theorem exists_386 (_h1 : 1 < 386) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 386 = p + 2 ^ k + 5 ^ m :=
  ⟨769, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_387 (_h1 : 1 < 387) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 387 = p + 2 ^ k + 5 ^ m :=
  ⟨647, 1, 3, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 3 = 127 by norm_num]; exact (by norm_num : Nat.Prime 127).squarefree), by norm_num⟩
private theorem exists_388 (_h1 : 1 < 388) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 388 = p + 2 ^ k + 5 ^ m :=
  ⟨773, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_389 (_h1 : 1 < 389) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 389 = p + 2 ^ k + 5 ^ m :=
  ⟨151, 1, 4, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 4 = 627 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩), by norm_num⟩
private theorem exists_390 (_h1 : 1 < 390) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 390 = p + 2 ^ k + 5 ^ m :=
  ⟨773, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_391 (_h1 : 1 < 391) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 391 = p + 2 ^ k + 5 ^ m :=
  ⟨653, 2, 3, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 3 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_392 (_h1 : 1 < 392) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 392 = p + 2 ^ k + 5 ^ m :=
  ⟨157, 1, 4, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 4 = 627 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩), by norm_num⟩
private theorem exists_393 (_h1 : 1 < 393) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 393 = p + 2 ^ k + 5 ^ m :=
  ⟨659, 1, 3, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 3 = 127 by norm_num]; exact (by norm_num : Nat.Prime 127).squarefree), by norm_num⟩
private theorem exists_394 (_h1 : 1 < 394) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 394 = p + 2 ^ k + 5 ^ m :=
  ⟨661, 1, 3, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 3 = 127 by norm_num]; exact (by norm_num : Nat.Prime 127).squarefree), by norm_num⟩
private theorem exists_395 (_h1 : 1 < 395) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 395 = p + 2 ^ k + 5 ^ m :=
  ⟨787, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_396 (_h1 : 1 < 396) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 396 = p + 2 ^ k + 5 ^ m :=
  ⟨787, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_397 (_h1 : 1 < 397) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 397 = p + 2 ^ k + 5 ^ m :=
  ⟨787, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_398 (_h1 : 1 < 398) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 398 = p + 2 ^ k + 5 ^ m :=
  ⟨167, 2, 4, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 4 = 629 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩), by norm_num⟩
private theorem exists_399 (_h1 : 1 < 399) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 399 = p + 2 ^ k + 5 ^ m :=
  ⟨769, 2, 2, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 2 = 29 by norm_num]; exact (by norm_num : Nat.Prime 29).squarefree), by norm_num⟩
private theorem exists_400 (_h1 : 1 < 400) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 400 = p + 2 ^ k + 5 ^ m :=
  ⟨797, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_401 (_h1 : 1 < 401) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 401 = p + 2 ^ k + 5 ^ m :=
  ⟨797, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_402 (_h1 : 1 < 402) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 402 = p + 2 ^ k + 5 ^ m :=
  ⟨797, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_403 (_h1 : 1 < 403) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 403 = p + 2 ^ k + 5 ^ m :=
  ⟨179, 1, 4, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 4 = 627 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩), by norm_num⟩
private theorem exists_404 (_h1 : 1 < 404) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 404 = p + 2 ^ k + 5 ^ m :=
  ⟨181, 1, 4, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 4 = 627 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩), by norm_num⟩
private theorem exists_405 (_h1 : 1 < 405) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 405 = p + 2 ^ k + 5 ^ m :=
  ⟨683, 1, 3, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 3 = 127 by norm_num]; exact (by norm_num : Nat.Prime 127).squarefree), by norm_num⟩
private theorem exists_406 (_h1 : 1 < 406) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 406 = p + 2 ^ k + 5 ^ m :=
  ⟨809, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_407 (_h1 : 1 < 407) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 407 = p + 2 ^ k + 5 ^ m :=
  ⟨811, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_408 (_h1 : 1 < 408) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 408 = p + 2 ^ k + 5 ^ m :=
  ⟨809, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_409 (_h1 : 1 < 409) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 409 = p + 2 ^ k + 5 ^ m :=
  ⟨811, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_410 (_h1 : 1 < 410) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 410 = p + 2 ^ k + 5 ^ m :=
  ⟨193, 1, 4, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 4 = 627 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩), by norm_num⟩
private theorem exists_411 (_h1 : 1 < 411) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 411 = p + 2 ^ k + 5 ^ m :=
  ⟨193, 2, 4, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 4 = 629 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩), by norm_num⟩
private theorem exists_412 (_h1 : 1 < 412) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 412 = p + 2 ^ k + 5 ^ m :=
  ⟨821, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_413 (_h1 : 1 < 413) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 413 = p + 2 ^ k + 5 ^ m :=
  ⟨823, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_414 (_h1 : 1 < 414) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 414 = p + 2 ^ k + 5 ^ m :=
  ⟨821, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_415 (_h1 : 1 < 415) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 415 = p + 2 ^ k + 5 ^ m :=
  ⟨827, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_416 (_h1 : 1 < 416) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 416 = p + 2 ^ k + 5 ^ m :=
  ⟨829, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_417 (_h1 : 1 < 417) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 417 = p + 2 ^ k + 5 ^ m :=
  ⟨827, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_418 (_h1 : 1 < 418) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 418 = p + 2 ^ k + 5 ^ m :=
  ⟨829, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_419 (_h1 : 1 < 419) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 419 = p + 2 ^ k + 5 ^ m :=
  ⟨211, 1, 4, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 4 = 627 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩), by norm_num⟩
private theorem exists_420 (_h1 : 1 < 420) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 420 = p + 2 ^ k + 5 ^ m :=
  ⟨811, 2, 2, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 2 = 29 by norm_num]; exact (by norm_num : Nat.Prime 29).squarefree), by norm_num⟩
private theorem exists_421 (_h1 : 1 < 421) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 421 = p + 2 ^ k + 5 ^ m :=
  ⟨839, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_422 (_h1 : 1 < 422) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 422 = p + 2 ^ k + 5 ^ m :=
  ⟨839, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_423 (_h1 : 1 < 423) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 423 = p + 2 ^ k + 5 ^ m :=
  ⟨839, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_424 (_h1 : 1 < 424) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 424 = p + 2 ^ k + 5 ^ m :=
  ⟨719, 2, 3, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 3 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_425 (_h1 : 1 < 425) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 425 = p + 2 ^ k + 5 ^ m :=
  ⟨223, 1, 4, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 4 = 627 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩), by norm_num⟩
private theorem exists_426 (_h1 : 1 < 426) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 426 = p + 2 ^ k + 5 ^ m :=
  ⟨823, 2, 2, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 2 = 29 by norm_num]; exact (by norm_num : Nat.Prime 29).squarefree), by norm_num⟩
private theorem exists_427 (_h1 : 1 < 427) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 427 = p + 2 ^ k + 5 ^ m :=
  ⟨727, 1, 3, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 3 = 127 by norm_num]; exact (by norm_num : Nat.Prime 127).squarefree), by norm_num⟩
private theorem exists_428 (_h1 : 1 < 428) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 428 = p + 2 ^ k + 5 ^ m :=
  ⟨853, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_429 (_h1 : 1 < 429) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 429 = p + 2 ^ k + 5 ^ m :=
  ⟨853, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_430 (_h1 : 1 < 430) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 430 = p + 2 ^ k + 5 ^ m :=
  ⟨857, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_431 (_h1 : 1 < 431) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 431 = p + 2 ^ k + 5 ^ m :=
  ⟨859, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_432 (_h1 : 1 < 432) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 432 = p + 2 ^ k + 5 ^ m :=
  ⟨857, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_433 (_h1 : 1 < 433) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 433 = p + 2 ^ k + 5 ^ m :=
  ⟨863, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_434 (_h1 : 1 < 434) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 434 = p + 2 ^ k + 5 ^ m :=
  ⟨241, 1, 4, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 4 = 627 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩), by norm_num⟩
private theorem exists_435 (_h1 : 1 < 435) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 435 = p + 2 ^ k + 5 ^ m :=
  ⟨863, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_436 (_h1 : 1 < 436) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 436 = p + 2 ^ k + 5 ^ m :=
  ⟨743, 2, 3, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 3 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_437 (_h1 : 1 < 437) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 437 = p + 2 ^ k + 5 ^ m :=
  ⟨241, 3, 4, by norm_num, (by rw [show (2 : ℕ) ^ 3 + 5 ^ 4 = 633 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 211).squarefree⟩), by norm_num⟩
private theorem exists_438 (_h1 : 1 < 438) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 438 = p + 2 ^ k + 5 ^ m :=
  ⟨863, 3, 1, by norm_num, (by rw [show (2 : ℕ) ^ 3 + 5 ^ 1 = 13 by norm_num]; exact (by norm_num : Nat.Prime 13).squarefree), by norm_num⟩
private theorem exists_439 (_h1 : 1 < 439) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 439 = p + 2 ^ k + 5 ^ m :=
  ⟨751, 1, 3, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 3 = 127 by norm_num]; exact (by norm_num : Nat.Prime 127).squarefree), by norm_num⟩
private theorem exists_440 (_h1 : 1 < 440) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 440 = p + 2 ^ k + 5 ^ m :=
  ⟨877, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_441 (_h1 : 1 < 441) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 441 = p + 2 ^ k + 5 ^ m :=
  ⟨877, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_442 (_h1 : 1 < 442) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 442 = p + 2 ^ k + 5 ^ m :=
  ⟨881, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_443 (_h1 : 1 < 443) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 443 = p + 2 ^ k + 5 ^ m :=
  ⟨883, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_444 (_h1 : 1 < 444) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 444 = p + 2 ^ k + 5 ^ m :=
  ⟨881, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_445 (_h1 : 1 < 445) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 445 = p + 2 ^ k + 5 ^ m :=
  ⟨887, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_446 (_h1 : 1 < 446) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 446 = p + 2 ^ k + 5 ^ m :=
  ⟨887, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_447 (_h1 : 1 < 447) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 447 = p + 2 ^ k + 5 ^ m :=
  ⟨887, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_448 (_h1 : 1 < 448) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 448 = p + 2 ^ k + 5 ^ m :=
  ⟨769, 1, 3, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 3 = 127 by norm_num]; exact (by norm_num : Nat.Prime 127).squarefree), by norm_num⟩
private theorem exists_449 (_h1 : 1 < 449) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 449 = p + 2 ^ k + 5 ^ m :=
  ⟨271, 1, 4, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 4 = 627 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩), by norm_num⟩
private theorem exists_450 (_h1 : 1 < 450) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 450 = p + 2 ^ k + 5 ^ m :=
  ⟨773, 1, 3, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 3 = 127 by norm_num]; exact (by norm_num : Nat.Prime 127).squarefree), by norm_num⟩
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (_h1 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
  interval_cases n
  · exact exists_301 _h1
  · exact exists_302 _h1
  · exact exists_303 _h1
  · exact exists_304 _h1
  · exact exists_305 _h1
  · exact exists_306 _h1
  · exact exists_307 _h1
  · exact exists_308 _h1
  · exact exists_309 _h1
  · exact exists_310 _h1
  · exact exists_311 _h1
  · exact exists_312 _h1
  · exact exists_313 _h1
  · exact exists_314 _h1
  · exact exists_315 _h1
  · exact exists_316 _h1
  · exact exists_317 _h1
  · exact exists_318 _h1
  · exact exists_319 _h1
  · exact exists_320 _h1
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (_h1 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
  interval_cases n
  · exact exists_321 _h1
  · exact exists_322 _h1
  · exact exists_323 _h1
  · exact exists_324 _h1
  · exact exists_325 _h1
  · exact exists_326 _h1
  · exact exists_327 _h1
  · exact exists_328 _h1
  · exact exists_329 _h1
  · exact exists_330 _h1
  · exact exists_331 _h1
  · exact exists_332 _h1
  · exact exists_333 _h1
  · exact exists_334 _h1
  · exact exists_335 _h1
  · exact exists_336 _h1
  · exact exists_337 _h1
  · exact exists_338 _h1
  · exact exists_339 _h1
  · exact exists_340 _h1
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (_h1 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
  interval_cases n
  · exact exists_341 _h1
  · exact exists_342 _h1
  · exact exists_343 _h1
  · exact exists_344 _h1
  · exact exists_345 _h1
  · exact exists_346 _h1
  · exact exists_347 _h1
  · exact exists_348 _h1
  · exact exists_349 _h1
  · exact exists_350 _h1
  · exact exists_351 _h1
  · exact exists_352 _h1
  · exact exists_353 _h1
  · exact exists_354 _h1
  · exact exists_355 _h1
  · exact exists_356 _h1
  · exact exists_357 _h1
  · exact exists_358 _h1
  · exact exists_359 _h1
  · exact exists_360 _h1
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (_h1 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
  interval_cases n
  · exact exists_361 _h1
  · exact exists_362 _h1
  · exact exists_363 _h1
  · exact exists_364 _h1
  · exact exists_365 _h1
  · exact exists_366 _h1
  · exact exists_367 _h1
  · exact exists_368 _h1
  · exact exists_369 _h1
  · exact exists_370 _h1
  · exact exists_371 _h1
  · exact exists_372 _h1
  · exact exists_373 _h1
  · exact exists_374 _h1
  · exact exists_375 _h1
  · exact exists_376 _h1
  · exact exists_377 _h1
  · exact exists_378 _h1
  · exact exists_379 _h1
  · exact exists_380 _h1
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (_h1 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
  interval_cases n
  · exact exists_381 _h1
  · exact exists_382 _h1
  · exact exists_383 _h1
  · exact exists_384 _h1
  · exact exists_385 _h1
  · exact exists_386 _h1
  · exact exists_387 _h1
  · exact exists_388 _h1
  · exact exists_389 _h1
  · exact exists_390 _h1
  · exact exists_391 _h1
  · exact exists_392 _h1
  · exact exists_393 _h1
  · exact exists_394 _h1
  · exact exists_395 _h1
  · exact exists_396 _h1
  · exact exists_397 _h1
  · exact exists_398 _h1
  · exact exists_399 _h1
  · exact exists_400 _h1
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (_h1 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
  interval_cases n
  · exact exists_401 _h1
  · exact exists_402 _h1
  · exact exists_403 _h1
  · exact exists_404 _h1
  · exact exists_405 _h1
  · exact exists_406 _h1
  · exact exists_407 _h1
  · exact exists_408 _h1
  · exact exists_409 _h1
  · exact exists_410 _h1
  · exact exists_411 _h1
  · exact exists_412 _h1
  · exact exists_413 _h1
  · exact exists_414 _h1
  · exact exists_415 _h1
  · exact exists_416 _h1
  · exact exists_417 _h1
  · exact exists_418 _h1
  · exact exists_419 _h1
  · exact exists_420 _h1
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (_h1 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
  interval_cases n
  · exact exists_421 _h1
  · exact exists_422 _h1
  · exact exists_423 _h1
  · exact exists_424 _h1
  · exact exists_425 _h1
  · exact exists_426 _h1
  · exact exists_427 _h1
  · exact exists_428 _h1
  · exact exists_429 _h1
  · exact exists_430 _h1
  · exact exists_431 _h1
  · exact exists_432 _h1
  · exact exists_433 _h1
  · exact exists_434 _h1
  · exact exists_435 _h1
  · exact exists_436 _h1
  · exact exists_437 _h1
  · exact exists_438 _h1
  · exact exists_439 _h1
  · exact exists_440 _h1
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) (_h1 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
  interval_cases n
  · exact exists_441 _h1
  · exact exists_442 _h1
  · exact exists_443 _h1
  · exact exists_444 _h1
  · exact exists_445 _h1
  · exact exists_446 _h1
  · exact exists_447 _h1
  · exact exists_448 _h1
  · exact exists_449 _h1
  · exact exists_450 _h1

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) (_h1 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
  rcases Nat.lt_or_ge n 321 with h321 | h321
  · exact exists_block_301_320 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h321) _h1
  rcases Nat.lt_or_ge n 341 with h341 | h341
  · exact exists_block_321_340 n h321 (Nat.lt_succ_iff.mp h341) _h1
  rcases Nat.lt_or_ge n 361 with h361 | h361
  · exact exists_block_341_360 n h341 (Nat.lt_succ_iff.mp h361) _h1
  rcases Nat.lt_or_ge n 381 with h381 | h381
  · exact exists_block_361_380 n h361 (Nat.lt_succ_iff.mp h381) _h1
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact exists_block_381_400 n h381 (Nat.lt_succ_iff.mp h401) _h1
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact exists_block_401_420 n h401 (Nat.lt_succ_iff.mp h421) _h1
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n h421 (Nat.lt_succ_iff.mp h441) _h1
  exact exists_block_441_450 n h441 hN _h1

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → 1 < n →
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → 1 < n →
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m

theorem H1_holds : H1 := by
  intro n hn hN _h1
  exact exists_of_range n hn hN _h1

theorem main : H1 → H2 → OMA.R_oeis_a303934_R1.H2 := by
  intro h1 h2 n hn _h1
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h _h1
  · exact h1 n hn h _h1

end OMA.R_oeis_a303934_R1_H2_R1
