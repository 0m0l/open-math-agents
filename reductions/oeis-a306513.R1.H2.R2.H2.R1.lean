import OMAReductions.R_oeis_a306513_R1_H2_R2
import Mathlib

/-
  Every even n with 301 ≤ n ≤ 500 satisfies A306513 H2.
  The leftover is every even n > 500.
-/

namespace OMA.R_oeis_a306513_R1_H2_R2_H2_R1

private theorem exists_301 (he : Even 301) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 301 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 301 + 2 ∧ (p ≠ q ∨ (301 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_302 (_ : Even 302) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 302 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 302 + 2 ∧ (p ≠ q ∨ (302 + 1).Prime)) :=
  Or.inl ⟨5, 601, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 (he : Even 303) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 303 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 303 + 2 ∧ (p ≠ q ∨ (303 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_304 (_ : Even 304) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 304 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 304 + 2 ∧ (p ≠ q ∨ (304 + 1).Prime)) :=
  Or.inl ⟨3, 607, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_305 (he : Even 305) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 305 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 305 + 2 ∧ (p ≠ q ∨ (305 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_306 (_ : Even 306) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 306 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 306 + 2 ∧ (p ≠ q ∨ (306 + 1).Prime)) :=
  Or.inl ⟨7, 607, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 (he : Even 307) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 307 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 307 + 2 ∧ (p ≠ q ∨ (307 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_308 (_ : Even 308) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 308 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 308 + 2 ∧ (p ≠ q ∨ (308 + 1).Prime)) :=
  Or.inl ⟨5, 613, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 (he : Even 309) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 309 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 309 + 2 ∧ (p ≠ q ∨ (309 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_310 (_ : Even 310) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 310 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 310 + 2 ∧ (p ≠ q ∨ (310 + 1).Prime)) :=
  Or.inl ⟨3, 619, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_311 (he : Even 311) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 311 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 311 + 2 ∧ (p ≠ q ∨ (311 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_312 (_ : Even 312) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 312 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 312 + 2 ∧ (p ≠ q ∨ (312 + 1).Prime)) :=
  Or.inl ⟨7, 619, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 (he : Even 313) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 313 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 313 + 2 ∧ (p ≠ q ∨ (313 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_314 (_ : Even 314) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 314 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 314 + 2 ∧ (p ≠ q ∨ (314 + 1).Prime)) :=
  Or.inl ⟨11, 619, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 (he : Even 315) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 315 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 315 + 2 ∧ (p ≠ q ∨ (315 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_316 (_ : Even 316) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 316 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 316 + 2 ∧ (p ≠ q ∨ (316 + 1).Prime)) :=
  Or.inl ⟨3, 631, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 (he : Even 317) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 317 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 317 + 2 ∧ (p ≠ q ∨ (317 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_318 (_ : Even 318) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 318 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 318 + 2 ∧ (p ≠ q ∨ (318 + 1).Prime)) :=
  Or.inl ⟨7, 631, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 (he : Even 319) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 319 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 319 + 2 ∧ (p ≠ q ∨ (319 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_320 (_ : Even 320) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 320 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 320 + 2 ∧ (p ≠ q ∨ (320 + 1).Prime)) :=
  Or.inl ⟨11, 631, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_321 (he : Even 321) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 321 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 321 + 2 ∧ (p ≠ q ∨ (321 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_322 (_ : Even 322) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 322 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 322 + 2 ∧ (p ≠ q ∨ (322 + 1).Prime)) :=
  Or.inl ⟨3, 643, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 (he : Even 323) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 323 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 323 + 2 ∧ (p ≠ q ∨ (323 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_324 (_ : Even 324) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 324 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 324 + 2 ∧ (p ≠ q ∨ (324 + 1).Prime)) :=
  Or.inl ⟨3, 647, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_325 (he : Even 325) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 325 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 325 + 2 ∧ (p ≠ q ∨ (325 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_326 (_ : Even 326) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 326 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 326 + 2 ∧ (p ≠ q ∨ (326 + 1).Prime)) :=
  Or.inl ⟨7, 647, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 (he : Even 327) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 327 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 327 + 2 ∧ (p ≠ q ∨ (327 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_328 (_ : Even 328) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 328 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 328 + 2 ∧ (p ≠ q ∨ (328 + 1).Prime)) :=
  Or.inl ⟨5, 653, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 (he : Even 329) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 329 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 329 + 2 ∧ (p ≠ q ∨ (329 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_330 (_ : Even 330) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 330 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 330 + 2 ∧ (p ≠ q ∨ (330 + 1).Prime)) :=
  Or.inl ⟨3, 659, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_331 (he : Even 331) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 331 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 331 + 2 ∧ (p ≠ q ∨ (331 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_332 (_ : Even 332) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 332 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 332 + 2 ∧ (p ≠ q ∨ (332 + 1).Prime)) :=
  Or.inl ⟨5, 661, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 (he : Even 333) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 333 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 333 + 2 ∧ (p ≠ q ∨ (333 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_334 (_ : Even 334) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 334 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 334 + 2 ∧ (p ≠ q ∨ (334 + 1).Prime)) :=
  Or.inl ⟨11, 659, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 (he : Even 335) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 335 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 335 + 2 ∧ (p ≠ q ∨ (335 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_336 (_ : Even 336) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 336 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 336 + 2 ∧ (p ≠ q ∨ (336 + 1).Prime)) :=
  Or.inl ⟨13, 661, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 (he : Even 337) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 337 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 337 + 2 ∧ (p ≠ q ∨ (337 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_338 (_ : Even 338) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 338 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 338 + 2 ∧ (p ≠ q ∨ (338 + 1).Prime)) :=
  Or.inl ⟨5, 673, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 (he : Even 339) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 339 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 339 + 2 ∧ (p ≠ q ∨ (339 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_340 (_ : Even 340) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 340 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 340 + 2 ∧ (p ≠ q ∨ (340 + 1).Prime)) :=
  Or.inl ⟨5, 677, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 (he : Even 341) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 341 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 341 + 2 ∧ (p ≠ q ∨ (341 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_342 (_ : Even 342) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 342 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 342 + 2 ∧ (p ≠ q ∨ (342 + 1).Prime)) :=
  Or.inl ⟨3, 683, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 (he : Even 343) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 343 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 343 + 2 ∧ (p ≠ q ∨ (343 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_344 (_ : Even 344) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 344 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 344 + 2 ∧ (p ≠ q ∨ (344 + 1).Prime)) :=
  Or.inl ⟨7, 683, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 (he : Even 345) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 345 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 345 + 2 ∧ (p ≠ q ∨ (345 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_346 (_ : Even 346) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 346 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 346 + 2 ∧ (p ≠ q ∨ (346 + 1).Prime)) :=
  Or.inl ⟨3, 691, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 (he : Even 347) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 347 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 347 + 2 ∧ (p ≠ q ∨ (347 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_348 (_ : Even 348) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 348 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 348 + 2 ∧ (p ≠ q ∨ (348 + 1).Prime)) :=
  Or.inl ⟨7, 691, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 (he : Even 349) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 349 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 349 + 2 ∧ (p ≠ q ∨ (349 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_350 (_ : Even 350) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 350 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 350 + 2 ∧ (p ≠ q ∨ (350 + 1).Prime)) :=
  Or.inl ⟨11, 691, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_351 (he : Even 351) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 351 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 351 + 2 ∧ (p ≠ q ∨ (351 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_352 (_ : Even 352) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 352 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 352 + 2 ∧ (p ≠ q ∨ (352 + 1).Prime)) :=
  Or.inl ⟨5, 701, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 (he : Even 353) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 353 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 353 + 2 ∧ (p ≠ q ∨ (353 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_354 (_ : Even 354) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 354 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 354 + 2 ∧ (p ≠ q ∨ (354 + 1).Prime)) :=
  Or.inl ⟨19, 691, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 (he : Even 355) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 355 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 355 + 2 ∧ (p ≠ q ∨ (355 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_356 (_ : Even 356) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 356 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 356 + 2 ∧ (p ≠ q ∨ (356 + 1).Prime)) :=
  Or.inl ⟨5, 709, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 (he : Even 357) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 357 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 357 + 2 ∧ (p ≠ q ∨ (357 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_358 (_ : Even 358) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 358 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 358 + 2 ∧ (p ≠ q ∨ (358 + 1).Prime)) :=
  Or.inl ⟨17, 701, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 (he : Even 359) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 359 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 359 + 2 ∧ (p ≠ q ∨ (359 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_360 (_ : Even 360) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 360 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 360 + 2 ∧ (p ≠ q ∨ (360 + 1).Prime)) :=
  Or.inl ⟨3, 719, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 (he : Even 361) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 361 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 361 + 2 ∧ (p ≠ q ∨ (361 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_362 (_ : Even 362) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 362 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 362 + 2 ∧ (p ≠ q ∨ (362 + 1).Prime)) :=
  Or.inl ⟨7, 719, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 (he : Even 363) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 363 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 363 + 2 ∧ (p ≠ q ∨ (363 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_364 (_ : Even 364) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 364 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 364 + 2 ∧ (p ≠ q ∨ (364 + 1).Prime)) :=
  Or.inl ⟨3, 727, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 (he : Even 365) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 365 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 365 + 2 ∧ (p ≠ q ∨ (365 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_366 (_ : Even 366) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 366 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 366 + 2 ∧ (p ≠ q ∨ (366 + 1).Prime)) :=
  Or.inl ⟨7, 727, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_367 (he : Even 367) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 367 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 367 + 2 ∧ (p ≠ q ∨ (367 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_368 (_ : Even 368) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 368 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 368 + 2 ∧ (p ≠ q ∨ (368 + 1).Prime)) :=
  Or.inl ⟨5, 733, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_369 (he : Even 369) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 369 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 369 + 2 ∧ (p ≠ q ∨ (369 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_370 (_ : Even 370) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 370 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 370 + 2 ∧ (p ≠ q ∨ (370 + 1).Prime)) :=
  Or.inl ⟨3, 739, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 (he : Even 371) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 371 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 371 + 2 ∧ (p ≠ q ∨ (371 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_372 (_ : Even 372) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 372 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 372 + 2 ∧ (p ≠ q ∨ (372 + 1).Prime)) :=
  Or.inl ⟨3, 743, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_373 (he : Even 373) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 373 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 373 + 2 ∧ (p ≠ q ∨ (373 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_374 (_ : Even 374) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 374 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 374 + 2 ∧ (p ≠ q ∨ (374 + 1).Prime)) :=
  Or.inl ⟨7, 743, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 (he : Even 375) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 375 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 375 + 2 ∧ (p ≠ q ∨ (375 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_376 (_ : Even 376) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 376 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 376 + 2 ∧ (p ≠ q ∨ (376 + 1).Prime)) :=
  Or.inl ⟨3, 751, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_377 (he : Even 377) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 377 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 377 + 2 ∧ (p ≠ q ∨ (377 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_378 (_ : Even 378) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 378 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 378 + 2 ∧ (p ≠ q ∨ (378 + 1).Prime)) :=
  Or.inl ⟨7, 751, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 (he : Even 379) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 379 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 379 + 2 ∧ (p ≠ q ∨ (379 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_380 (_ : Even 380) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 380 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 380 + 2 ∧ (p ≠ q ∨ (380 + 1).Prime)) :=
  Or.inl ⟨5, 757, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 (he : Even 381) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 381 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 381 + 2 ∧ (p ≠ q ∨ (381 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_382 (_ : Even 382) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 382 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 382 + 2 ∧ (p ≠ q ∨ (382 + 1).Prime)) :=
  Or.inl ⟨5, 761, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 (he : Even 383) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 383 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 383 + 2 ∧ (p ≠ q ∨ (383 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_384 (_ : Even 384) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 384 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 384 + 2 ∧ (p ≠ q ∨ (384 + 1).Prime)) :=
  Or.inl ⟨13, 757, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_385 (he : Even 385) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 385 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 385 + 2 ∧ (p ≠ q ∨ (385 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_386 (_ : Even 386) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 386 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 386 + 2 ∧ (p ≠ q ∨ (386 + 1).Prime)) :=
  Or.inl ⟨5, 769, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 (he : Even 387) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 387 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 387 + 2 ∧ (p ≠ q ∨ (387 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_388 (_ : Even 388) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 388 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 388 + 2 ∧ (p ≠ q ∨ (388 + 1).Prime)) :=
  Or.inl ⟨5, 773, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 (he : Even 389) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 389 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 389 + 2 ∧ (p ≠ q ∨ (389 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_390 (_ : Even 390) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 390 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 390 + 2 ∧ (p ≠ q ∨ (390 + 1).Prime)) :=
  Or.inl ⟨13, 769, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_391 (he : Even 391) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 391 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 391 + 2 ∧ (p ≠ q ∨ (391 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_392 (_ : Even 392) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 392 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 392 + 2 ∧ (p ≠ q ∨ (392 + 1).Prime)) :=
  Or.inl ⟨13, 773, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 (he : Even 393) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 393 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 393 + 2 ∧ (p ≠ q ∨ (393 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_394 (_ : Even 394) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 394 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 394 + 2 ∧ (p ≠ q ∨ (394 + 1).Prime)) :=
  Or.inl ⟨3, 787, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_395 (he : Even 395) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 395 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 395 + 2 ∧ (p ≠ q ∨ (395 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_396 (_ : Even 396) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 396 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 396 + 2 ∧ (p ≠ q ∨ (396 + 1).Prime)) :=
  Or.inl ⟨7, 787, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_397 (he : Even 397) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 397 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 397 + 2 ∧ (p ≠ q ∨ (397 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_398 (_ : Even 398) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 398 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 398 + 2 ∧ (p ≠ q ∨ (398 + 1).Prime)) :=
  Or.inl ⟨11, 787, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 (he : Even 399) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 399 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 399 + 2 ∧ (p ≠ q ∨ (399 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_400 (_ : Even 400) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 400 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 400 + 2 ∧ (p ≠ q ∨ (400 + 1).Prime)) :=
  Or.inl ⟨5, 797, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_401 (he : Even 401) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 401 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 401 + 2 ∧ (p ≠ q ∨ (401 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_402 (_ : Even 402) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 402 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 402 + 2 ∧ (p ≠ q ∨ (402 + 1).Prime)) :=
  Or.inl ⟨19, 787, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 (he : Even 403) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 403 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 403 + 2 ∧ (p ≠ q ∨ (403 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_404 (_ : Even 404) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 404 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 404 + 2 ∧ (p ≠ q ∨ (404 + 1).Prime)) :=
  Or.inl ⟨13, 797, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 (he : Even 405) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 405 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 405 + 2 ∧ (p ≠ q ∨ (405 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_406 (_ : Even 406) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 406 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 406 + 2 ∧ (p ≠ q ∨ (406 + 1).Prime)) :=
  Or.inl ⟨3, 811, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 (he : Even 407) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 407 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 407 + 2 ∧ (p ≠ q ∨ (407 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_408 (_ : Even 408) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 408 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 408 + 2 ∧ (p ≠ q ∨ (408 + 1).Prime)) :=
  Or.inl ⟨7, 811, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 (he : Even 409) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 409 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 409 + 2 ∧ (p ≠ q ∨ (409 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_410 (_ : Even 410) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 410 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 410 + 2 ∧ (p ≠ q ∨ (410 + 1).Prime)) :=
  Or.inl ⟨11, 811, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 (he : Even 411) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 411 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 411 + 2 ∧ (p ≠ q ∨ (411 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_412 (_ : Even 412) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 412 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 412 + 2 ∧ (p ≠ q ∨ (412 + 1).Prime)) :=
  Or.inl ⟨3, 823, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 (he : Even 413) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 413 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 413 + 2 ∧ (p ≠ q ∨ (413 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_414 (_ : Even 414) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 414 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 414 + 2 ∧ (p ≠ q ∨ (414 + 1).Prime)) :=
  Or.inl ⟨3, 827, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 (he : Even 415) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 415 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 415 + 2 ∧ (p ≠ q ∨ (415 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_416 (_ : Even 416) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 416 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 416 + 2 ∧ (p ≠ q ∨ (416 + 1).Prime)) :=
  Or.inl ⟨5, 829, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 (he : Even 417) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 417 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 417 + 2 ∧ (p ≠ q ∨ (417 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_418 (_ : Even 418) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 418 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 418 + 2 ∧ (p ≠ q ∨ (418 + 1).Prime)) :=
  Or.inl ⟨11, 827, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 (he : Even 419) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 419 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 419 + 2 ∧ (p ≠ q ∨ (419 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_420 (_ : Even 420) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 420 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 420 + 2 ∧ (p ≠ q ∨ (420 + 1).Prime)) :=
  Or.inl ⟨3, 839, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 (he : Even 421) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 421 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 421 + 2 ∧ (p ≠ q ∨ (421 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_422 (_ : Even 422) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 422 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 422 + 2 ∧ (p ≠ q ∨ (422 + 1).Prime)) :=
  Or.inl ⟨7, 839, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 (he : Even 423) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 423 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 423 + 2 ∧ (p ≠ q ∨ (423 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_424 (_ : Even 424) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 424 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 424 + 2 ∧ (p ≠ q ∨ (424 + 1).Prime)) :=
  Or.inl ⟨11, 839, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 (he : Even 425) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 425 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 425 + 2 ∧ (p ≠ q ∨ (425 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_426 (_ : Even 426) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 426 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 426 + 2 ∧ (p ≠ q ∨ (426 + 1).Prime)) :=
  Or.inl ⟨31, 823, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 (he : Even 427) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 427 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 427 + 2 ∧ (p ≠ q ∨ (427 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_428 (_ : Even 428) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 428 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 428 + 2 ∧ (p ≠ q ∨ (428 + 1).Prime)) :=
  Or.inl ⟨5, 853, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 (he : Even 429) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 429 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 429 + 2 ∧ (p ≠ q ∨ (429 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_430 (_ : Even 430) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 430 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 430 + 2 ∧ (p ≠ q ∨ (430 + 1).Prime)) :=
  Or.inl ⟨3, 859, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 (he : Even 431) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 431 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 431 + 2 ∧ (p ≠ q ∨ (431 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_432 (_ : Even 432) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 432 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 432 + 2 ∧ (p ≠ q ∨ (432 + 1).Prime)) :=
  Or.inl ⟨3, 863, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 (he : Even 433) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 433 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 433 + 2 ∧ (p ≠ q ∨ (433 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_434 (_ : Even 434) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 434 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 434 + 2 ∧ (p ≠ q ∨ (434 + 1).Prime)) :=
  Or.inl ⟨7, 863, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 (he : Even 435) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 435 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 435 + 2 ∧ (p ≠ q ∨ (435 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_436 (_ : Even 436) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 436 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 436 + 2 ∧ (p ≠ q ∨ (436 + 1).Prime)) :=
  Or.inl ⟨11, 863, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 (he : Even 437) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 437 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 437 + 2 ∧ (p ≠ q ∨ (437 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_438 (_ : Even 438) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 438 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 438 + 2 ∧ (p ≠ q ∨ (438 + 1).Prime)) :=
  Or.inl ⟨19, 859, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 (he : Even 439) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 439 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 439 + 2 ∧ (p ≠ q ∨ (439 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_440 (_ : Even 440) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 440 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 440 + 2 ∧ (p ≠ q ∨ (440 + 1).Prime)) :=
  Or.inl ⟨5, 877, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 (he : Even 441) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 441 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 441 + 2 ∧ (p ≠ q ∨ (441 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_442 (_ : Even 442) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 442 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 442 + 2 ∧ (p ≠ q ∨ (442 + 1).Prime)) :=
  Or.inl ⟨3, 883, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 (he : Even 443) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 443 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 443 + 2 ∧ (p ≠ q ∨ (443 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_444 (_ : Even 444) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 444 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 444 + 2 ∧ (p ≠ q ∨ (444 + 1).Prime)) :=
  Or.inl ⟨3, 887, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 (he : Even 445) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 445 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 445 + 2 ∧ (p ≠ q ∨ (445 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_446 (_ : Even 446) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 446 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 446 + 2 ∧ (p ≠ q ∨ (446 + 1).Prime)) :=
  Or.inl ⟨7, 887, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 (he : Even 447) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 447 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 447 + 2 ∧ (p ≠ q ∨ (447 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_448 (_ : Even 448) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 448 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 448 + 2 ∧ (p ≠ q ∨ (448 + 1).Prime)) :=
  Or.inl ⟨11, 887, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 (he : Even 449) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 449 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 449 + 2 ∧ (p ≠ q ∨ (449 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_450 (_ : Even 450) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 450 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 450 + 2 ∧ (p ≠ q ∨ (450 + 1).Prime)) :=
  Or.inl ⟨19, 883, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_451 (he : Even 451) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 451 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 451 + 2 ∧ (p ≠ q ∨ (451 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_452 (_ : Even 452) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 452 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 452 + 2 ∧ (p ≠ q ∨ (452 + 1).Prime)) :=
  Or.inl ⟨19, 887, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 (he : Even 453) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 453 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 453 + 2 ∧ (p ≠ q ∨ (453 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_454 (_ : Even 454) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 454 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 454 + 2 ∧ (p ≠ q ∨ (454 + 1).Prime)) :=
  Or.inl ⟨3, 907, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 (he : Even 455) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 455 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 455 + 2 ∧ (p ≠ q ∨ (455 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_456 (_ : Even 456) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 456 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 456 + 2 ∧ (p ≠ q ∨ (456 + 1).Prime)) :=
  Or.inl ⟨3, 911, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 (he : Even 457) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 457 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 457 + 2 ∧ (p ≠ q ∨ (457 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_458 (_ : Even 458) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 458 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 458 + 2 ∧ (p ≠ q ∨ (458 + 1).Prime)) :=
  Or.inl ⟨7, 911, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 (he : Even 459) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 459 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 459 + 2 ∧ (p ≠ q ∨ (459 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_460 (_ : Even 460) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 460 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 460 + 2 ∧ (p ≠ q ∨ (460 + 1).Prime)) :=
  Or.inl ⟨3, 919, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 (he : Even 461) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 461 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 461 + 2 ∧ (p ≠ q ∨ (461 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_462 (_ : Even 462) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 462 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 462 + 2 ∧ (p ≠ q ∨ (462 + 1).Prime)) :=
  Or.inl ⟨7, 919, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 (he : Even 463) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 463 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 463 + 2 ∧ (p ≠ q ∨ (463 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_464 (_ : Even 464) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 464 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 464 + 2 ∧ (p ≠ q ∨ (464 + 1).Prime)) :=
  Or.inl ⟨11, 919, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 (he : Even 465) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 465 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 465 + 2 ∧ (p ≠ q ∨ (465 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_466 (_ : Even 466) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 466 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 466 + 2 ∧ (p ≠ q ∨ (466 + 1).Prime)) :=
  Or.inl ⟨5, 929, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 (he : Even 467) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 467 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 467 + 2 ∧ (p ≠ q ∨ (467 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_468 (_ : Even 468) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 468 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 468 + 2 ∧ (p ≠ q ∨ (468 + 1).Prime)) :=
  Or.inl ⟨19, 919, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 (he : Even 469) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 469 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 469 + 2 ∧ (p ≠ q ∨ (469 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_470 (_ : Even 470) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 470 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 470 + 2 ∧ (p ≠ q ∨ (470 + 1).Prime)) :=
  Or.inl ⟨5, 937, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 (he : Even 471) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 471 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 471 + 2 ∧ (p ≠ q ∨ (471 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_472 (_ : Even 472) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 472 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 472 + 2 ∧ (p ≠ q ∨ (472 + 1).Prime)) :=
  Or.inl ⟨5, 941, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 (he : Even 473) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 473 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 473 + 2 ∧ (p ≠ q ∨ (473 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_474 (_ : Even 474) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 474 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 474 + 2 ∧ (p ≠ q ∨ (474 + 1).Prime)) :=
  Or.inl ⟨3, 947, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 (he : Even 475) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 475 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 475 + 2 ∧ (p ≠ q ∨ (475 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_476 (_ : Even 476) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 476 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 476 + 2 ∧ (p ≠ q ∨ (476 + 1).Prime)) :=
  Or.inl ⟨7, 947, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 (he : Even 477) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 477 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 477 + 2 ∧ (p ≠ q ∨ (477 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_478 (_ : Even 478) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 478 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 478 + 2 ∧ (p ≠ q ∨ (478 + 1).Prime)) :=
  Or.inl ⟨5, 953, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 (he : Even 479) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 479 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 479 + 2 ∧ (p ≠ q ∨ (479 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_480 (_ : Even 480) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 480 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 480 + 2 ∧ (p ≠ q ∨ (480 + 1).Prime)) :=
  Or.inl ⟨43, 919, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 (he : Even 481) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 481 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 481 + 2 ∧ (p ≠ q ∨ (481 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_482 (_ : Even 482) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 482 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 482 + 2 ∧ (p ≠ q ∨ (482 + 1).Prime)) :=
  Or.inl ⟨13, 953, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 (he : Even 483) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 483 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 483 + 2 ∧ (p ≠ q ∨ (483 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_484 (_ : Even 484) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 484 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 484 + 2 ∧ (p ≠ q ∨ (484 + 1).Prime)) :=
  Or.inl ⟨3, 967, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 (he : Even 485) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 485 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 485 + 2 ∧ (p ≠ q ∨ (485 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_486 (_ : Even 486) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 486 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 486 + 2 ∧ (p ≠ q ∨ (486 + 1).Prime)) :=
  Or.inl ⟨3, 971, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 (he : Even 487) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 487 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 487 + 2 ∧ (p ≠ q ∨ (487 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_488 (_ : Even 488) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 488 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 488 + 2 ∧ (p ≠ q ∨ (488 + 1).Prime)) :=
  Or.inl ⟨7, 971, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 (he : Even 489) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 489 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 489 + 2 ∧ (p ≠ q ∨ (489 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_490 (_ : Even 490) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 490 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 490 + 2 ∧ (p ≠ q ∨ (490 + 1).Prime)) :=
  Or.inl ⟨5, 977, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 (he : Even 491) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 491 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 491 + 2 ∧ (p ≠ q ∨ (491 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_492 (_ : Even 492) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 492 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 492 + 2 ∧ (p ≠ q ∨ (492 + 1).Prime)) :=
  Or.inl ⟨3, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 (he : Even 493) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 493 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 493 + 2 ∧ (p ≠ q ∨ (493 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_494 (_ : Even 494) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 494 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 494 + 2 ∧ (p ≠ q ∨ (494 + 1).Prime)) :=
  Or.inl ⟨7, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 (he : Even 495) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 495 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 495 + 2 ∧ (p ≠ q ∨ (495 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_496 (_ : Even 496) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 496 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 496 + 2 ∧ (p ≠ q ∨ (496 + 1).Prime)) :=
  Or.inl ⟨3, 991, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 (he : Even 497) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 497 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 497 + 2 ∧ (p ≠ q ∨ (497 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_498 (_ : Even 498) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 498 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 498 + 2 ∧ (p ≠ q ∨ (498 + 1).Prime)) :=
  Or.inl ⟨7, 991, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 (he : Even 499) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 499 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 499 + 2 ∧ (p ≠ q ∨ (499 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_500 (_ : Even 500) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 500 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 500 + 2 ∧ (p ≠ q ∨ (500 + 1).Prime)) :=
  Or.inl ⟨5, 997, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (he : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  interval_cases n
  · exact exists_301 he
  · exact exists_302 he
  · exact exists_303 he
  · exact exists_304 he
  · exact exists_305 he
  · exact exists_306 he
  · exact exists_307 he
  · exact exists_308 he
  · exact exists_309 he
  · exact exists_310 he
  · exact exists_311 he
  · exact exists_312 he
  · exact exists_313 he
  · exact exists_314 he
  · exact exists_315 he
  · exact exists_316 he
  · exact exists_317 he
  · exact exists_318 he
  · exact exists_319 he
  · exact exists_320 he
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (he : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  interval_cases n
  · exact exists_321 he
  · exact exists_322 he
  · exact exists_323 he
  · exact exists_324 he
  · exact exists_325 he
  · exact exists_326 he
  · exact exists_327 he
  · exact exists_328 he
  · exact exists_329 he
  · exact exists_330 he
  · exact exists_331 he
  · exact exists_332 he
  · exact exists_333 he
  · exact exists_334 he
  · exact exists_335 he
  · exact exists_336 he
  · exact exists_337 he
  · exact exists_338 he
  · exact exists_339 he
  · exact exists_340 he
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (he : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  interval_cases n
  · exact exists_341 he
  · exact exists_342 he
  · exact exists_343 he
  · exact exists_344 he
  · exact exists_345 he
  · exact exists_346 he
  · exact exists_347 he
  · exact exists_348 he
  · exact exists_349 he
  · exact exists_350 he
  · exact exists_351 he
  · exact exists_352 he
  · exact exists_353 he
  · exact exists_354 he
  · exact exists_355 he
  · exact exists_356 he
  · exact exists_357 he
  · exact exists_358 he
  · exact exists_359 he
  · exact exists_360 he
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (he : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  interval_cases n
  · exact exists_361 he
  · exact exists_362 he
  · exact exists_363 he
  · exact exists_364 he
  · exact exists_365 he
  · exact exists_366 he
  · exact exists_367 he
  · exact exists_368 he
  · exact exists_369 he
  · exact exists_370 he
  · exact exists_371 he
  · exact exists_372 he
  · exact exists_373 he
  · exact exists_374 he
  · exact exists_375 he
  · exact exists_376 he
  · exact exists_377 he
  · exact exists_378 he
  · exact exists_379 he
  · exact exists_380 he
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (he : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  interval_cases n
  · exact exists_381 he
  · exact exists_382 he
  · exact exists_383 he
  · exact exists_384 he
  · exact exists_385 he
  · exact exists_386 he
  · exact exists_387 he
  · exact exists_388 he
  · exact exists_389 he
  · exact exists_390 he
  · exact exists_391 he
  · exact exists_392 he
  · exact exists_393 he
  · exact exists_394 he
  · exact exists_395 he
  · exact exists_396 he
  · exact exists_397 he
  · exact exists_398 he
  · exact exists_399 he
  · exact exists_400 he
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (he : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  interval_cases n
  · exact exists_401 he
  · exact exists_402 he
  · exact exists_403 he
  · exact exists_404 he
  · exact exists_405 he
  · exact exists_406 he
  · exact exists_407 he
  · exact exists_408 he
  · exact exists_409 he
  · exact exists_410 he
  · exact exists_411 he
  · exact exists_412 he
  · exact exists_413 he
  · exact exists_414 he
  · exact exists_415 he
  · exact exists_416 he
  · exact exists_417 he
  · exact exists_418 he
  · exact exists_419 he
  · exact exists_420 he
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (he : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  interval_cases n
  · exact exists_421 he
  · exact exists_422 he
  · exact exists_423 he
  · exact exists_424 he
  · exact exists_425 he
  · exact exists_426 he
  · exact exists_427 he
  · exact exists_428 he
  · exact exists_429 he
  · exact exists_430 he
  · exact exists_431 he
  · exact exists_432 he
  · exact exists_433 he
  · exact exists_434 he
  · exact exists_435 he
  · exact exists_436 he
  · exact exists_437 he
  · exact exists_438 he
  · exact exists_439 he
  · exact exists_440 he
private theorem exists_block_441_460 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 460) (he : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  interval_cases n
  · exact exists_441 he
  · exact exists_442 he
  · exact exists_443 he
  · exact exists_444 he
  · exact exists_445 he
  · exact exists_446 he
  · exact exists_447 he
  · exact exists_448 he
  · exact exists_449 he
  · exact exists_450 he
  · exact exists_451 he
  · exact exists_452 he
  · exact exists_453 he
  · exact exists_454 he
  · exact exists_455 he
  · exact exists_456 he
  · exact exists_457 he
  · exact exists_458 he
  · exact exists_459 he
  · exact exists_460 he
private theorem exists_block_461_480 (n : ℕ) (hlo : 461 ≤ n) (hhi : n ≤ 480) (he : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  interval_cases n
  · exact exists_461 he
  · exact exists_462 he
  · exact exists_463 he
  · exact exists_464 he
  · exact exists_465 he
  · exact exists_466 he
  · exact exists_467 he
  · exact exists_468 he
  · exact exists_469 he
  · exact exists_470 he
  · exact exists_471 he
  · exact exists_472 he
  · exact exists_473 he
  · exact exists_474 he
  · exact exists_475 he
  · exact exists_476 he
  · exact exists_477 he
  · exact exists_478 he
  · exact exists_479 he
  · exact exists_480 he
private theorem exists_block_481_500 (n : ℕ) (hlo : 481 ≤ n) (hhi : n ≤ 500) (he : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  interval_cases n
  · exact exists_481 he
  · exact exists_482 he
  · exact exists_483 he
  · exact exists_484 he
  · exact exists_485 he
  · exact exists_486 he
  · exact exists_487 he
  · exact exists_488 he
  · exact exists_489 he
  · exact exists_490 he
  · exact exists_491 he
  · exact exists_492 he
  · exact exists_493 he
  · exact exists_494 he
  · exact exists_495 he
  · exact exists_496 he
  · exact exists_497 he
  · exact exists_498 he
  · exact exists_499 he
  · exact exists_500 he

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 500) (he : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  rcases Nat.lt_or_ge n 321 with h321 | h321
  · exact exists_block_301_320 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h321) he
  rcases Nat.lt_or_ge n 341 with h341 | h341
  · exact exists_block_321_340 n h321 (Nat.lt_succ_iff.mp h341) he
  rcases Nat.lt_or_ge n 361 with h361 | h361
  · exact exists_block_341_360 n h341 (Nat.lt_succ_iff.mp h361) he
  rcases Nat.lt_or_ge n 381 with h381 | h381
  · exact exists_block_361_380 n h361 (Nat.lt_succ_iff.mp h381) he
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact exists_block_381_400 n h381 (Nat.lt_succ_iff.mp h401) he
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact exists_block_401_420 n h401 (Nat.lt_succ_iff.mp h421) he
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n h421 (Nat.lt_succ_iff.mp h441) he
  rcases Nat.lt_or_ge n 461 with h461 | h461
  · exact exists_block_441_460 n h441 (Nat.lt_succ_iff.mp h461) he
  rcases Nat.lt_or_ge n 481 with h481 | h481
  · exact exists_block_461_480 n h461 (Nat.lt_succ_iff.mp h481) he
  exact exists_block_481_500 n h481 hN he

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 500 → Even n → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime))

def H2 : Prop :=
  ∀ n : ℕ, 500 < n → Even n → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime))

theorem H1_holds : H1 := by
  intro n hn hN he
  exact exists_of_range n hn hN he

theorem main : H1 → H2 → OMA.R_oeis_a306513_R1_H2_R2.H2 := by
  intro h1 h2 n hn he
  rcases Nat.lt_or_ge 500 n with h | h
  · exact h2 n h he
  · exact h1 n hn h he

end OMA.R_oeis_a306513_R1_H2_R2_H2_R1
