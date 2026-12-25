import OMAReductions.R_oeis_a217157_R3_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a217157.R3.H1.R1.H2.R1 at n = 452 (cases in [303, 452]). -/

namespace OMA.R_oeis_a217157_R3_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a217157

private theorem exists_303 (h5 : ¬ 5 ∣ 303) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (303^k) :=
  ⟨4, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_304 (h5 : ¬ 5 ∣ 304) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (304^k) :=
  ⟨3, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_305 (h5 : ¬ 5 ∣ 305) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (305^k) :=
  absurd (by decide) h5
private theorem exists_306 (h5 : ¬ 5 ∣ 306) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (306^k) :=
  ⟨4, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_307 (h5 : ¬ 5 ∣ 307) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (307^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_308 (h5 : ¬ 5 ∣ 308) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (308^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_309 (h5 : ¬ 5 ∣ 309) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (309^k) :=
  ⟨4, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_310 (h5 : ¬ 5 ∣ 310) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (310^k) :=
  absurd (by decide) h5
private theorem exists_311 (h5 : ¬ 5 ∣ 311) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (311^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_312 (h5 : ¬ 5 ∣ 312) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (312^k) :=
  ⟨2, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_313 (h5 : ¬ 5 ∣ 313) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (313^k) :=
  ⟨3, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_314 (h5 : ¬ 5 ∣ 314) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (314^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_315 (h5 : ¬ 5 ∣ 315) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (315^k) :=
  absurd (by decide) h5
private theorem exists_316 (h5 : ¬ 5 ∣ 316) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (316^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_317 (h5 : ¬ 5 ∣ 317) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (317^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_318 (h5 : ¬ 5 ∣ 318) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (318^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_319 (h5 : ¬ 5 ∣ 319) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (319^k) :=
  ⟨4, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_320 (h5 : ¬ 5 ∣ 320) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (320^k) :=
  absurd (by decide) h5
private theorem exists_321 (h5 : ¬ 5 ∣ 321) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (321^k) :=
  ⟨3, by norm_num, by norm_num, ⟨6, by decide, by decide⟩⟩
private theorem exists_322 (h5 : ¬ 5 ∣ 322) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (322^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_323 (h5 : ¬ 5 ∣ 323) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (323^k) :=
  ⟨3, by norm_num, by norm_num, ⟨6, by decide, by decide⟩⟩
private theorem exists_324 (h5 : ¬ 5 ∣ 324) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (324^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_325 (h5 : ¬ 5 ∣ 325) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (325^k) :=
  absurd (by decide) h5
private theorem exists_326 (h5 : ¬ 5 ∣ 326) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (326^k) :=
  ⟨4, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_327 (h5 : ¬ 5 ∣ 327) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (327^k) :=
  ⟨4, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_328 (h5 : ¬ 5 ∣ 328) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (328^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_329 (h5 : ¬ 5 ∣ 329) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (329^k) :=
  ⟨3, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_330 (h5 : ¬ 5 ∣ 330) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (330^k) :=
  absurd (by decide) h5
private theorem exists_331 (h5 : ¬ 5 ∣ 331) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (331^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_332 (h5 : ¬ 5 ∣ 332) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (332^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_333 (h5 : ¬ 5 ∣ 333) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (333^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_334 (h5 : ¬ 5 ∣ 334) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (334^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_335 (h5 : ¬ 5 ∣ 335) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (335^k) :=
  absurd (by decide) h5
private theorem exists_336 (h5 : ¬ 5 ∣ 336) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (336^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_337 (h5 : ¬ 5 ∣ 337) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (337^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_338 (h5 : ¬ 5 ∣ 338) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (338^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_339 (h5 : ¬ 5 ∣ 339) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (339^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_340 (h5 : ¬ 5 ∣ 340) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (340^k) :=
  absurd (by decide) h5
private theorem exists_341 (h5 : ¬ 5 ∣ 341) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (341^k) :=
  ⟨2, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_342 (h5 : ¬ 5 ∣ 342) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (342^k) :=
  ⟨2, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_343 (h5 : ¬ 5 ∣ 343) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (343^k) :=
  ⟨2, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_344 (h5 : ¬ 5 ∣ 344) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (344^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_345 (h5 : ¬ 5 ∣ 345) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (345^k) :=
  absurd (by decide) h5
private theorem exists_346 (h5 : ¬ 5 ∣ 346) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (346^k) :=
  ⟨2, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_347 (h5 : ¬ 5 ∣ 347) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (347^k) :=
  ⟨4, by norm_num, by norm_num, ⟨8, by decide, by decide⟩⟩
private theorem exists_348 (h5 : ¬ 5 ∣ 348) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (348^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_349 (h5 : ¬ 5 ∣ 349) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (349^k) :=
  ⟨5, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_350 (h5 : ¬ 5 ∣ 350) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (350^k) :=
  absurd (by decide) h5
private theorem exists_351 (h5 : ¬ 5 ∣ 351) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (351^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_352 (h5 : ¬ 5 ∣ 352) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (352^k) :=
  ⟨4, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_353 (h5 : ¬ 5 ∣ 353) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (353^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_354 (h5 : ¬ 5 ∣ 354) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (354^k) :=
  ⟨3, by norm_num, by norm_num, ⟨6, by decide, by decide⟩⟩
private theorem exists_355 (h5 : ¬ 5 ∣ 355) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (355^k) :=
  absurd (by decide) h5
private theorem exists_356 (h5 : ¬ 5 ∣ 356) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (356^k) :=
  ⟨3, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_357 (h5 : ¬ 5 ∣ 357) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (357^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_358 (h5 : ¬ 5 ∣ 358) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (358^k) :=
  ⟨3, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_359 (h5 : ¬ 5 ∣ 359) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (359^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_360 (h5 : ¬ 5 ∣ 360) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (360^k) :=
  absurd (by decide) h5
private theorem exists_361 (h5 : ¬ 5 ∣ 361) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (361^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_362 (h5 : ¬ 5 ∣ 362) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (362^k) :=
  ⟨2, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_363 (h5 : ¬ 5 ∣ 363) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (363^k) :=
  ⟨6, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_364 (h5 : ¬ 5 ∣ 364) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (364^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_365 (h5 : ¬ 5 ∣ 365) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (365^k) :=
  absurd (by decide) h5
private theorem exists_366 (h5 : ¬ 5 ∣ 366) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (366^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_367 (h5 : ¬ 5 ∣ 367) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (367^k) :=
  ⟨4, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_368 (h5 : ¬ 5 ∣ 368) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (368^k) :=
  ⟨4, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_369 (h5 : ¬ 5 ∣ 369) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (369^k) :=
  ⟨5, by norm_num, by norm_num, ⟨8, by decide, by decide⟩⟩
private theorem exists_370 (h5 : ¬ 5 ∣ 370) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (370^k) :=
  absurd (by decide) h5
private theorem exists_371 (h5 : ¬ 5 ∣ 371) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (371^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_372 (h5 : ¬ 5 ∣ 372) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (372^k) :=
  ⟨3, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_373 (h5 : ¬ 5 ∣ 373) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (373^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_374 (h5 : ¬ 5 ∣ 374) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (374^k) :=
  ⟨6, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_375 (h5 : ¬ 5 ∣ 375) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (375^k) :=
  absurd (by decide) h5
private theorem exists_376 (h5 : ¬ 5 ∣ 376) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (376^k) :=
  ⟨4, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_377 (h5 : ¬ 5 ∣ 377) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (377^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_378 (h5 : ¬ 5 ∣ 378) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (378^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_379 (h5 : ¬ 5 ∣ 379) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (379^k) :=
  ⟨3, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_380 (h5 : ¬ 5 ∣ 380) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (380^k) :=
  absurd (by decide) h5
private theorem exists_381 (h5 : ¬ 5 ∣ 381) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (381^k) :=
  ⟨3, by norm_num, by norm_num, ⟨6, by decide, by decide⟩⟩
private theorem exists_382 (h5 : ¬ 5 ∣ 382) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (382^k) :=
  ⟨3, by norm_num, by norm_num, ⟨6, by decide, by decide⟩⟩
private theorem exists_383 (h5 : ¬ 5 ∣ 383) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (383^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_384 (h5 : ¬ 5 ∣ 384) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (384^k) :=
  ⟨3, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_385 (h5 : ¬ 5 ∣ 385) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (385^k) :=
  absurd (by decide) h5
private theorem exists_386 (h5 : ¬ 5 ∣ 386) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (386^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_387 (h5 : ¬ 5 ∣ 387) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (387^k) :=
  ⟨4, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_388 (h5 : ¬ 5 ∣ 388) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (388^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_389 (h5 : ¬ 5 ∣ 389) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (389^k) :=
  ⟨3, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_390 (h5 : ¬ 5 ∣ 390) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (390^k) :=
  absurd (by decide) h5
private theorem exists_391 (h5 : ¬ 5 ∣ 391) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (391^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_392 (h5 : ¬ 5 ∣ 392) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (392^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_393 (h5 : ¬ 5 ∣ 393) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (393^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_394 (h5 : ¬ 5 ∣ 394) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (394^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_395 (h5 : ¬ 5 ∣ 395) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (395^k) :=
  absurd (by decide) h5
private theorem exists_396 (h5 : ¬ 5 ∣ 396) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (396^k) :=
  ⟨3, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_397 (h5 : ¬ 5 ∣ 397) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (397^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_398 (h5 : ¬ 5 ∣ 398) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (398^k) :=
  ⟨3, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_399 (h5 : ¬ 5 ∣ 399) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (399^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_400 (h5 : ¬ 5 ∣ 400) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (400^k) :=
  absurd (by decide) h5
private theorem exists_401 (h5 : ¬ 5 ∣ 401) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (401^k) :=
  ⟨3, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_402 (h5 : ¬ 5 ∣ 402) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (402^k) :=
  ⟨4, by norm_num, by norm_num, ⟨7, by decide, by decide⟩⟩
private theorem exists_403 (h5 : ¬ 5 ∣ 403) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (403^k) :=
  ⟨4, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_404 (h5 : ¬ 5 ∣ 404) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (404^k) :=
  ⟨4, by norm_num, by norm_num, ⟨8, by decide, by decide⟩⟩
private theorem exists_405 (h5 : ¬ 5 ∣ 405) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (405^k) :=
  absurd (by decide) h5
private theorem exists_406 (h5 : ¬ 5 ∣ 406) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (406^k) :=
  ⟨3, by norm_num, by norm_num, ⟨6, by decide, by decide⟩⟩
private theorem exists_407 (h5 : ¬ 5 ∣ 407) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (407^k) :=
  ⟨5, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_408 (h5 : ¬ 5 ∣ 408) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (408^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_409 (h5 : ¬ 5 ∣ 409) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (409^k) :=
  ⟨5, by norm_num, by norm_num, ⟨10, by decide, by decide⟩⟩
private theorem exists_410 (h5 : ¬ 5 ∣ 410) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (410^k) :=
  absurd (by decide) h5
private theorem exists_411 (h5 : ¬ 5 ∣ 411) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (411^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_412 (h5 : ¬ 5 ∣ 412) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (412^k) :=
  ⟨2, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_413 (h5 : ¬ 5 ∣ 413) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (413^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_414 (h5 : ¬ 5 ∣ 414) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (414^k) :=
  ⟨3, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_415 (h5 : ¬ 5 ∣ 415) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (415^k) :=
  absurd (by decide) h5
private theorem exists_416 (h5 : ¬ 5 ∣ 416) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (416^k) :=
  ⟨3, by norm_num, by norm_num, ⟨4, by decide, by decide⟩⟩
private theorem exists_417 (h5 : ¬ 5 ∣ 417) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (417^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_418 (h5 : ¬ 5 ∣ 418) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (418^k) :=
  ⟨6, by norm_num, by norm_num, ⟨13, by decide, by decide⟩⟩
private theorem exists_419 (h5 : ¬ 5 ∣ 419) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (419^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_420 (h5 : ¬ 5 ∣ 420) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (420^k) :=
  absurd (by decide) h5
private theorem exists_421 (h5 : ¬ 5 ∣ 421) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (421^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_422 (h5 : ¬ 5 ∣ 422) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (422^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_423 (h5 : ¬ 5 ∣ 423) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (423^k) :=
  ⟨4, by norm_num, by norm_num, ⟨5, by decide, by decide⟩⟩
private theorem exists_424 (h5 : ¬ 5 ∣ 424) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (424^k) :=
  ⟨2, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_425 (h5 : ¬ 5 ∣ 425) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (425^k) :=
  absurd (by decide) h5
private theorem exists_426 (h5 : ¬ 5 ∣ 426) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (426^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_427 (h5 : ¬ 5 ∣ 427) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (427^k) :=
  ⟨3, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_428 (h5 : ¬ 5 ∣ 428) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (428^k) :=
  ⟨4, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_429 (h5 : ¬ 5 ∣ 429) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (429^k) :=
  ⟨4, by norm_num, by norm_num, ⟨9, by decide, by decide⟩⟩
private theorem exists_430 (h5 : ¬ 5 ∣ 430) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (430^k) :=
  absurd (by decide) h5
private theorem exists_431 (h5 : ¬ 5 ∣ 431) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (431^k) :=
  ⟨3, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_432 (h5 : ¬ 5 ∣ 432) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (432^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_433 (h5 : ¬ 5 ∣ 433) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (433^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_434 (h5 : ¬ 5 ∣ 434) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (434^k) :=
  ⟨2, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_435 (h5 : ¬ 5 ∣ 435) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (435^k) :=
  absurd (by decide) h5
private theorem exists_436 (h5 : ¬ 5 ∣ 436) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (436^k) :=
  ⟨2, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩
private theorem exists_437 (h5 : ¬ 5 ∣ 437) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (437^k) :=
  ⟨5, by norm_num, by norm_num, ⟨6, by decide, by decide⟩⟩
private theorem exists_438 (h5 : ¬ 5 ∣ 438) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (438^k) :=
  ⟨2, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_439 (h5 : ¬ 5 ∣ 439) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (439^k) :=
  ⟨5, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_440 (h5 : ¬ 5 ∣ 440) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (440^k) :=
  absurd (by decide) h5
private theorem exists_441 (h5 : ¬ 5 ∣ 441) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (441^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_442 (h5 : ¬ 5 ∣ 442) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (442^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_443 (h5 : ¬ 5 ∣ 443) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (443^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_444 (h5 : ¬ 5 ∣ 444) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (444^k) :=
  ⟨1, by norm_num, by norm_num, ⟨0, by decide, by decide⟩⟩
private theorem exists_445 (h5 : ¬ 5 ∣ 445) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (445^k) :=
  absurd (by decide) h5
private theorem exists_446 (h5 : ¬ 5 ∣ 446) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (446^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_447 (h5 : ¬ 5 ∣ 447) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (447^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_448 (h5 : ¬ 5 ∣ 448) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (448^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_449 (h5 : ¬ 5 ∣ 449) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (449^k) :=
  ⟨1, by norm_num, by norm_num, ⟨1, by decide, by decide⟩⟩
private theorem exists_450 (h5 : ¬ 5 ∣ 450) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (450^k) :=
  absurd (by decide) h5
private theorem exists_451 (h5 : ¬ 5 ∣ 451) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (451^k) :=
  ⟨3, by norm_num, by norm_num, ⟨3, by decide, by decide⟩⟩
private theorem exists_452 (h5 : ¬ 5 ∣ 452) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (452^k) :=
  ⟨4, by norm_num, by norm_num, ⟨2, by decide, by decide⟩⟩

private theorem block_303_327 (n : ℕ) (hlo : 303 ≤ n) (hhi : n ≤ 327) (h0 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
  · exact exists_303 h0
  · exact exists_304 h0
  · exact exists_305 h0
  · exact exists_306 h0
  · exact exists_307 h0
  · exact exists_308 h0
  · exact exists_309 h0
  · exact exists_310 h0
  · exact exists_311 h0
  · exact exists_312 h0
  · exact exists_313 h0
  · exact exists_314 h0
  · exact exists_315 h0
  · exact exists_316 h0
  · exact exists_317 h0
  · exact exists_318 h0
  · exact exists_319 h0
  · exact exists_320 h0
  · exact exists_321 h0
  · exact exists_322 h0
  · exact exists_323 h0
  · exact exists_324 h0
  · exact exists_325 h0
  · exact exists_326 h0
  · exact exists_327 h0
private theorem block_328_352 (n : ℕ) (hlo : 328 ≤ n) (hhi : n ≤ 352) (h0 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
  · exact exists_328 h0
  · exact exists_329 h0
  · exact exists_330 h0
  · exact exists_331 h0
  · exact exists_332 h0
  · exact exists_333 h0
  · exact exists_334 h0
  · exact exists_335 h0
  · exact exists_336 h0
  · exact exists_337 h0
  · exact exists_338 h0
  · exact exists_339 h0
  · exact exists_340 h0
  · exact exists_341 h0
  · exact exists_342 h0
  · exact exists_343 h0
  · exact exists_344 h0
  · exact exists_345 h0
  · exact exists_346 h0
  · exact exists_347 h0
  · exact exists_348 h0
  · exact exists_349 h0
  · exact exists_350 h0
  · exact exists_351 h0
  · exact exists_352 h0
private theorem block_353_377 (n : ℕ) (hlo : 353 ≤ n) (hhi : n ≤ 377) (h0 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
  · exact exists_353 h0
  · exact exists_354 h0
  · exact exists_355 h0
  · exact exists_356 h0
  · exact exists_357 h0
  · exact exists_358 h0
  · exact exists_359 h0
  · exact exists_360 h0
  · exact exists_361 h0
  · exact exists_362 h0
  · exact exists_363 h0
  · exact exists_364 h0
  · exact exists_365 h0
  · exact exists_366 h0
  · exact exists_367 h0
  · exact exists_368 h0
  · exact exists_369 h0
  · exact exists_370 h0
  · exact exists_371 h0
  · exact exists_372 h0
  · exact exists_373 h0
  · exact exists_374 h0
  · exact exists_375 h0
  · exact exists_376 h0
  · exact exists_377 h0
private theorem block_378_402 (n : ℕ) (hlo : 378 ≤ n) (hhi : n ≤ 402) (h0 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
  · exact exists_378 h0
  · exact exists_379 h0
  · exact exists_380 h0
  · exact exists_381 h0
  · exact exists_382 h0
  · exact exists_383 h0
  · exact exists_384 h0
  · exact exists_385 h0
  · exact exists_386 h0
  · exact exists_387 h0
  · exact exists_388 h0
  · exact exists_389 h0
  · exact exists_390 h0
  · exact exists_391 h0
  · exact exists_392 h0
  · exact exists_393 h0
  · exact exists_394 h0
  · exact exists_395 h0
  · exact exists_396 h0
  · exact exists_397 h0
  · exact exists_398 h0
  · exact exists_399 h0
  · exact exists_400 h0
  · exact exists_401 h0
  · exact exists_402 h0
private theorem block_403_427 (n : ℕ) (hlo : 403 ≤ n) (hhi : n ≤ 427) (h0 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
  · exact exists_403 h0
  · exact exists_404 h0
  · exact exists_405 h0
  · exact exists_406 h0
  · exact exists_407 h0
  · exact exists_408 h0
  · exact exists_409 h0
  · exact exists_410 h0
  · exact exists_411 h0
  · exact exists_412 h0
  · exact exists_413 h0
  · exact exists_414 h0
  · exact exists_415 h0
  · exact exists_416 h0
  · exact exists_417 h0
  · exact exists_418 h0
  · exact exists_419 h0
  · exact exists_420 h0
  · exact exists_421 h0
  · exact exists_422 h0
  · exact exists_423 h0
  · exact exists_424 h0
  · exact exists_425 h0
  · exact exists_426 h0
  · exact exists_427 h0
private theorem block_428_452 (n : ℕ) (hlo : 428 ≤ n) (hhi : n ≤ 452) (h0 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  interval_cases n
  · exact exists_428 h0
  · exact exists_429 h0
  · exact exists_430 h0
  · exact exists_431 h0
  · exact exists_432 h0
  · exact exists_433 h0
  · exact exists_434 h0
  · exact exists_435 h0
  · exact exists_436 h0
  · exact exists_437 h0
  · exact exists_438 h0
  · exact exists_439 h0
  · exact exists_440 h0
  · exact exists_441 h0
  · exact exists_442 h0
  · exact exists_443 h0
  · exact exists_444 h0
  · exact exists_445 h0
  · exact exists_446 h0
  · exact exists_447 h0
  · exact exists_448 h0
  · exact exists_449 h0
  · exact exists_450 h0
  · exact exists_451 h0
  · exact exists_452 h0

private theorem of_range (n : ℕ) (hlo : 303 ≤ n) (hN : n ≤ 452) (h0 : ¬ 5 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  rcases Nat.lt_or_ge n 328 with h328 | h328
  · exact block_303_327 n hlo (Nat.lt_succ_iff.mp h328) h0
  rcases Nat.lt_or_ge n 353 with h353 | h353
  · exact block_328_352 n h328 (Nat.lt_succ_iff.mp h353) h0
  rcases Nat.lt_or_ge n 378 with h378 | h378
  · exact block_353_377 n h353 (Nat.lt_succ_iff.mp h378) h0
  rcases Nat.lt_or_ge n 403 with h403 | h403
  · exact block_378_402 n h378 (Nat.lt_succ_iff.mp h403) h0
  rcases Nat.lt_or_ge n 428 with h428 | h428
  · exact block_403_427 n h403 (Nat.lt_succ_iff.mp h428) h0
  exact block_428_452 n h428 hN h0

def H1 : Prop := ∀ n : ℕ, 302 < n → n ≤ 452 → ¬ 5 ∣ n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k)

def H2 : Prop := ∀ n : ℕ, 452 < n → ¬ 5 ∣ n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 303 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a217157_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 452
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a217157_R3_H1_R1_H2_R1_H2_R1
