import OMAReductions.R_oeis_a230223_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 satisfies the leftover claim H2 of oeis-a230223.R1, by explicit witnesses.
  The leftover is every n > 450.
-/

namespace OMA.R_oeis_a230223_R1_H2_R1

open OMA.S_oeis_a230223
private theorem exists_301 (h35 : 35 < 301) (he : Even 301) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 301 :=
  absurd he (by decide)
private theorem exists_302 (h35 : 35 < 302) (he : Even 302) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 302 :=
  by refine ⟨7, 7, 59, 229, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_303 (h35 : 35 < 303) (he : Even 303) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 303 :=
  absurd he (by decide)
private theorem exists_304 (h35 : 35 < 304) (he : Even 304) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 304 :=
  by refine ⟨7, 31, 37, 229, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_305 (h35 : 35 < 305) (he : Even 305) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 305 :=
  absurd he (by decide)
private theorem exists_306 (h35 : 35 < 306) (he : Even 306) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 306 :=
  by refine ⟨7, 11, 59, 229, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_307 (h35 : 35 < 307) (he : Even 307) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 307 :=
  absurd he (by decide)
private theorem exists_308 (h35 : 35 < 308) (he : Even 308) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 308 :=
  by refine ⟨7, 19, 131, 151, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_309 (h35 : 35 < 309) (he : Even 309) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 309 :=
  absurd he (by decide)
private theorem exists_310 (h35 : 35 < 310) (he : Even 310) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 310 :=
  by refine ⟨7, 37, 37, 229, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_311 (h35 : 35 < 311) (he : Even 311) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 311 :=
  absurd he (by decide)
private theorem exists_312 (h35 : 35 < 312) (he : Even 312) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 312 :=
  by refine ⟨7, 17, 59, 229, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_313 (h35 : 35 < 313) (he : Even 313) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 313 :=
  absurd he (by decide)
private theorem exists_314 (h35 : 35 < 314) (he : Even 314) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 314 :=
  by refine ⟨7, 19, 59, 229, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_315 (h35 : 35 < 315) (he : Even 315) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 315 :=
  absurd he (by decide)
private theorem exists_316 (h35 : 35 < 316) (he : Even 316) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 316 :=
  by refine ⟨7, 7, 151, 151, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_317 (h35 : 35 < 317) (he : Even 317) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 317 :=
  absurd he (by decide)
private theorem exists_318 (h35 : 35 < 318) (he : Even 318) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 318 :=
  by refine ⟨7, 47, 107, 157, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_319 (h35 : 35 < 319) (he : Even 319) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 319 :=
  absurd he (by decide)
private theorem exists_320 (h35 : 35 < 320) (he : Even 320) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 320 :=
  by refine ⟨7, 11, 151, 151, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_321 (h35 : 35 < 321) (he : Even 321) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 321 :=
  absurd he (by decide)
private theorem exists_322 (h35 : 35 < 322) (he : Even 322) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 322 :=
  by refine ⟨7, 7, 79, 229, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_323 (h35 : 35 < 323) (he : Even 323) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 323 :=
  absurd he (by decide)
private theorem exists_324 (h35 : 35 < 324) (he : Even 324) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 324 :=
  by refine ⟨7, 59, 107, 151, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_325 (h35 : 35 < 325) (he : Even 325) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 325 :=
  absurd he (by decide)
private theorem exists_326 (h35 : 35 < 326) (he : Even 326) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 326 :=
  by refine ⟨7, 11, 79, 229, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_327 (h35 : 35 < 327) (he : Even 327) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 327 :=
  absurd he (by decide)
private theorem exists_328 (h35 : 35 < 328) (he : Even 328) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 328 :=
  by refine ⟨7, 7, 157, 157, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_329 (h35 : 35 < 329) (he : Even 329) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 329 :=
  absurd he (by decide)
private theorem exists_330 (h35 : 35 < 330) (he : Even 330) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 330 :=
  by refine ⟨7, 47, 47, 229, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_331 (h35 : 35 < 331) (he : Even 331) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 331 :=
  absurd he (by decide)
private theorem exists_332 (h35 : 35 < 332) (he : Even 332) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 332 :=
  by refine ⟨7, 11, 157, 157, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_333 (h35 : 35 < 333) (he : Even 333) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 333 :=
  absurd he (by decide)
private theorem exists_334 (h35 : 35 < 334) (he : Even 334) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 334 :=
  by refine ⟨7, 19, 79, 229, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_335 (h35 : 35 < 335) (he : Even 335) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 335 :=
  absurd he (by decide)
private theorem exists_336 (h35 : 35 < 336) (he : Even 336) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 336 :=
  by refine ⟨7, 47, 131, 151, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_337 (h35 : 35 < 337) (he : Even 337) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 337 :=
  absurd he (by decide)
private theorem exists_338 (h35 : 35 < 338) (he : Even 338) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 338 :=
  by refine ⟨7, 7, 7, 317, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_339 (h35 : 35 < 339) (he : Even 339) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 339 :=
  absurd he (by decide)
private theorem exists_340 (h35 : 35 < 340) (he : Even 340) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 340 :=
  by refine ⟨7, 19, 157, 157, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_341 (h35 : 35 < 341) (he : Even 341) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 341 :=
  absurd he (by decide)
private theorem exists_342 (h35 : 35 < 342) (he : Even 342) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 342 :=
  by refine ⟨7, 7, 11, 317, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_343 (h35 : 35 < 343) (he : Even 343) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 343 :=
  absurd he (by decide)
private theorem exists_344 (h35 : 35 < 344) (he : Even 344) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 344 :=
  by refine ⟨7, 79, 107, 151, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_345 (h35 : 35 < 345) (he : Even 345) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 345 :=
  absurd he (by decide)
private theorem exists_346 (h35 : 35 < 346) (he : Even 346) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 346 :=
  by refine ⟨7, 11, 11, 317, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_347 (h35 : 35 < 347) (he : Even 347) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 347 :=
  absurd he (by decide)
private theorem exists_348 (h35 : 35 < 348) (he : Even 348) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 348 :=
  by refine ⟨7, 7, 17, 317, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_349 (h35 : 35 < 349) (he : Even 349) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 349 :=
  absurd he (by decide)
private theorem exists_350 (h35 : 35 < 350) (he : Even 350) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 350 :=
  by refine ⟨7, 7, 19, 317, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_351 (h35 : 35 < 351) (he : Even 351) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 351 :=
  absurd he (by decide)
private theorem exists_352 (h35 : 35 < 352) (he : Even 352) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 352 :=
  by refine ⟨7, 11, 17, 317, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_353 (h35 : 35 < 353) (he : Even 353) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 353 :=
  absurd he (by decide)
private theorem exists_354 (h35 : 35 < 354) (he : Even 354) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 354 :=
  by refine ⟨7, 11, 19, 317, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_355 (h35 : 35 < 355) (he : Even 355) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 355 :=
  absurd he (by decide)
private theorem exists_356 (h35 : 35 < 356) (he : Even 356) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 356 :=
  by refine ⟨7, 47, 151, 151, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_357 (h35 : 35 < 357) (he : Even 357) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 357 :=
  absurd he (by decide)
private theorem exists_358 (h35 : 35 < 358) (he : Even 358) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 358 :=
  by refine ⟨7, 17, 17, 317, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_359 (h35 : 35 < 359) (he : Even 359) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 359 :=
  absurd he (by decide)
private theorem exists_360 (h35 : 35 < 360) (he : Even 360) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 360 :=
  by refine ⟨7, 17, 19, 317, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_361 (h35 : 35 < 361) (he : Even 361) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 361 :=
  absurd he (by decide)
private theorem exists_362 (h35 : 35 < 362) (he : Even 362) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 362 :=
  by refine ⟨7, 7, 31, 317, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_363 (h35 : 35 < 363) (he : Even 363) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 363 :=
  absurd he (by decide)
private theorem exists_364 (h35 : 35 < 364) (he : Even 364) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 364 :=
  by refine ⟨11, 17, 19, 317, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_365 (h35 : 35 < 365) (he : Even 365) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 365 :=
  absurd he (by decide)
private theorem exists_366 (h35 : 35 < 366) (he : Even 366) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 366 :=
  by refine ⟨7, 11, 31, 317, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_367 (h35 : 35 < 367) (he : Even 367) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 367 :=
  absurd he (by decide)
private theorem exists_368 (h35 : 35 < 368) (he : Even 368) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 368 :=
  by refine ⟨7, 7, 37, 317, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_369 (h35 : 35 < 369) (he : Even 369) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 369 :=
  absurd he (by decide)
private theorem exists_370 (h35 : 35 < 370) (he : Even 370) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 370 :=
  by refine ⟨11, 11, 31, 317, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_371 (h35 : 35 < 371) (he : Even 371) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 371 :=
  absurd he (by decide)
private theorem exists_372 (h35 : 35 < 372) (he : Even 372) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 372 :=
  by refine ⟨7, 11, 37, 317, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_373 (h35 : 35 < 373) (he : Even 373) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 373 :=
  absurd he (by decide)
private theorem exists_374 (h35 : 35 < 374) (he : Even 374) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 374 :=
  by refine ⟨7, 7, 131, 229, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_375 (h35 : 35 < 375) (he : Even 375) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 375 :=
  absurd he (by decide)
private theorem exists_376 (h35 : 35 < 376) (he : Even 376) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 376 :=
  by refine ⟨7, 107, 131, 131, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_377 (h35 : 35 < 377) (he : Even 377) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 377 :=
  absurd he (by decide)
private theorem exists_378 (h35 : 35 < 378) (he : Even 378) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 378 :=
  by refine ⟨7, 7, 47, 317, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_379 (h35 : 35 < 379) (he : Even 379) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 379 :=
  absurd he (by decide)
private theorem exists_380 (h35 : 35 < 380) (he : Even 380) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 380 :=
  by refine ⟨7, 19, 37, 317, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_381 (h35 : 35 < 381) (he : Even 381) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 381 :=
  absurd he (by decide)
private theorem exists_382 (h35 : 35 < 382) (he : Even 382) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 382 :=
  by refine ⟨7, 11, 47, 317, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_383 (h35 : 35 < 383) (he : Even 383) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 383 :=
  absurd he (by decide)
private theorem exists_384 (h35 : 35 < 384) (he : Even 384) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 384 :=
  by refine ⟨7, 17, 131, 229, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_385 (h35 : 35 < 385) (he : Even 385) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 385 :=
  absurd he (by decide)
private theorem exists_386 (h35 : 35 < 386) (he : Even 386) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 386 :=
  by refine ⟨7, 19, 131, 229, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_387 (h35 : 35 < 387) (he : Even 387) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 387 :=
  absurd he (by decide)
private theorem exists_388 (h35 : 35 < 388) (he : Even 388) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 388 :=
  by refine ⟨7, 7, 7, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_389 (h35 : 35 < 389) (he : Even 389) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 389 :=
  absurd he (by decide)
private theorem exists_390 (h35 : 35 < 390) (he : Even 390) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 390 :=
  by refine ⟨7, 7, 59, 317, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_391 (h35 : 35 < 391) (he : Even 391) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 391 :=
  absurd he (by decide)
private theorem exists_392 (h35 : 35 < 392) (he : Even 392) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 392 :=
  by refine ⟨7, 7, 11, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_393 (h35 : 35 < 393) (he : Even 393) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 393 :=
  absurd he (by decide)
private theorem exists_394 (h35 : 35 < 394) (he : Even 394) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 394 :=
  by refine ⟨7, 7, 151, 229, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_395 (h35 : 35 < 395) (he : Even 395) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 395 :=
  absurd he (by decide)
private theorem exists_396 (h35 : 35 < 396) (he : Even 396) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 396 :=
  by refine ⟨7, 11, 11, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_397 (h35 : 35 < 397) (he : Even 397) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 397 :=
  absurd he (by decide)
private theorem exists_398 (h35 : 35 < 398) (he : Even 398) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 398 :=
  by refine ⟨7, 7, 17, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_399 (h35 : 35 < 399) (he : Even 399) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 399 :=
  absurd he (by decide)
private theorem exists_400 (h35 : 35 < 400) (he : Even 400) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 400 :=
  by refine ⟨7, 7, 19, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_401 (h35 : 35 < 401) (he : Even 401) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 401 :=
  absurd he (by decide)
private theorem exists_402 (h35 : 35 < 402) (he : Even 402) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 402 :=
  by refine ⟨7, 11, 17, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_403 (h35 : 35 < 403) (he : Even 403) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 403 :=
  absurd he (by decide)
private theorem exists_404 (h35 : 35 < 404) (he : Even 404) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 404 :=
  by refine ⟨7, 11, 19, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_405 (h35 : 35 < 405) (he : Even 405) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 405 :=
  absurd he (by decide)
private theorem exists_406 (h35 : 35 < 406) (he : Even 406) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 406 :=
  by refine ⟨7, 19, 151, 229, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_407 (h35 : 35 < 407) (he : Even 407) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 407 :=
  absurd he (by decide)
private theorem exists_408 (h35 : 35 < 408) (he : Even 408) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 408 :=
  by refine ⟨7, 17, 17, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_409 (h35 : 35 < 409) (he : Even 409) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 409 :=
  absurd he (by decide)
private theorem exists_410 (h35 : 35 < 410) (he : Even 410) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 410 :=
  by refine ⟨7, 7, 79, 317, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_411 (h35 : 35 < 411) (he : Even 411) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 411 :=
  absurd he (by decide)
private theorem exists_412 (h35 : 35 < 412) (he : Even 412) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 412 :=
  by refine ⟨7, 7, 31, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_413 (h35 : 35 < 413) (he : Even 413) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 413 :=
  absurd he (by decide)
private theorem exists_414 (h35 : 35 < 414) (he : Even 414) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 414 :=
  by refine ⟨7, 11, 79, 317, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_415 (h35 : 35 < 415) (he : Even 415) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 415 :=
  absurd he (by decide)
private theorem exists_416 (h35 : 35 < 416) (he : Even 416) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 416 :=
  by refine ⟨7, 11, 31, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_417 (h35 : 35 < 417) (he : Even 417) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 417 :=
  absurd he (by decide)
private theorem exists_418 (h35 : 35 < 418) (he : Even 418) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 418 :=
  by refine ⟨7, 7, 37, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_419 (h35 : 35 < 419) (he : Even 419) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 419 :=
  absurd he (by decide)
private theorem exists_420 (h35 : 35 < 420) (he : Even 420) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 420 :=
  by refine ⟨7, 17, 79, 317, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_421 (h35 : 35 < 421) (he : Even 421) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 421 :=
  absurd he (by decide)
private theorem exists_422 (h35 : 35 < 422) (he : Even 422) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 422 :=
  by refine ⟨7, 11, 37, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_423 (h35 : 35 < 423) (he : Even 423) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 423 :=
  absurd he (by decide)
private theorem exists_424 (h35 : 35 < 424) (he : Even 424) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 424 :=
  by refine ⟨7, 19, 31, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_425 (h35 : 35 < 425) (he : Even 425) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 425 :=
  absurd he (by decide)
private theorem exists_426 (h35 : 35 < 426) (he : Even 426) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 426 :=
  by refine ⟨7, 59, 131, 229, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_427 (h35 : 35 < 427) (he : Even 427) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 427 :=
  absurd he (by decide)
private theorem exists_428 (h35 : 35 < 428) (he : Even 428) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 428 :=
  by refine ⟨7, 7, 47, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_429 (h35 : 35 < 429) (he : Even 429) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 429 :=
  absurd he (by decide)
private theorem exists_430 (h35 : 35 < 430) (he : Even 430) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 430 :=
  by refine ⟨7, 7, 7, 409, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_431 (h35 : 35 < 431) (he : Even 431) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 431 :=
  absurd he (by decide)
private theorem exists_432 (h35 : 35 < 432) (he : Even 432) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 432 :=
  by refine ⟨7, 11, 47, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_433 (h35 : 35 < 433) (he : Even 433) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 433 :=
  absurd he (by decide)
private theorem exists_434 (h35 : 35 < 434) (he : Even 434) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 434 :=
  by refine ⟨7, 7, 11, 409, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_435 (h35 : 35 < 435) (he : Even 435) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 435 :=
  absurd he (by decide)
private theorem exists_436 (h35 : 35 < 436) (he : Even 436) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 436 :=
  by refine ⟨7, 31, 31, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_437 (h35 : 35 < 437) (he : Even 437) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 437 :=
  absurd he (by decide)
private theorem exists_438 (h35 : 35 < 438) (he : Even 438) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 438 :=
  by refine ⟨7, 7, 107, 317, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_439 (h35 : 35 < 439) (he : Even 439) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 439 :=
  absurd he (by decide)
private theorem exists_440 (h35 : 35 < 440) (he : Even 440) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 440 :=
  by refine ⟨7, 7, 17, 409, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_441 (h35 : 35 < 441) (he : Even 441) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 441 :=
  absurd he (by decide)
private theorem exists_442 (h35 : 35 < 442) (he : Even 442) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 442 :=
  by refine ⟨7, 7, 19, 409, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_443 (h35 : 35 < 443) (he : Even 443) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 443 :=
  absurd he (by decide)
private theorem exists_444 (h35 : 35 < 444) (he : Even 444) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 444 :=
  by refine ⟨7, 11, 17, 409, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_445 (h35 : 35 < 445) (he : Even 445) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 445 :=
  absurd he (by decide)
private theorem exists_446 (h35 : 35 < 446) (he : Even 446) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 446 :=
  by refine ⟨7, 11, 19, 409, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_447 (h35 : 35 < 447) (he : Even 447) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 447 :=
  absurd he (by decide)
private theorem exists_448 (h35 : 35 < 448) (he : Even 448) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 448 :=
  by refine ⟨7, 17, 107, 317, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_449 (h35 : 35 < 449) (he : Even 449) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 449 :=
  absurd he (by decide)
private theorem exists_450 (h35 : 35 < 450) (he : Even 450) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 450 :=
  by refine ⟨7, 17, 17, 409, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (h35 : 35 < n) (he : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_301 h35 he
  · exact exists_302 h35 he
  · exact exists_303 h35 he
  · exact exists_304 h35 he
  · exact exists_305 h35 he
  · exact exists_306 h35 he
  · exact exists_307 h35 he
  · exact exists_308 h35 he
  · exact exists_309 h35 he
  · exact exists_310 h35 he
  · exact exists_311 h35 he
  · exact exists_312 h35 he
  · exact exists_313 h35 he
  · exact exists_314 h35 he
  · exact exists_315 h35 he
  · exact exists_316 h35 he
  · exact exists_317 h35 he
  · exact exists_318 h35 he
  · exact exists_319 h35 he
  · exact exists_320 h35 he
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (h35 : 35 < n) (he : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_321 h35 he
  · exact exists_322 h35 he
  · exact exists_323 h35 he
  · exact exists_324 h35 he
  · exact exists_325 h35 he
  · exact exists_326 h35 he
  · exact exists_327 h35 he
  · exact exists_328 h35 he
  · exact exists_329 h35 he
  · exact exists_330 h35 he
  · exact exists_331 h35 he
  · exact exists_332 h35 he
  · exact exists_333 h35 he
  · exact exists_334 h35 he
  · exact exists_335 h35 he
  · exact exists_336 h35 he
  · exact exists_337 h35 he
  · exact exists_338 h35 he
  · exact exists_339 h35 he
  · exact exists_340 h35 he
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (h35 : 35 < n) (he : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_341 h35 he
  · exact exists_342 h35 he
  · exact exists_343 h35 he
  · exact exists_344 h35 he
  · exact exists_345 h35 he
  · exact exists_346 h35 he
  · exact exists_347 h35 he
  · exact exists_348 h35 he
  · exact exists_349 h35 he
  · exact exists_350 h35 he
  · exact exists_351 h35 he
  · exact exists_352 h35 he
  · exact exists_353 h35 he
  · exact exists_354 h35 he
  · exact exists_355 h35 he
  · exact exists_356 h35 he
  · exact exists_357 h35 he
  · exact exists_358 h35 he
  · exact exists_359 h35 he
  · exact exists_360 h35 he
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (h35 : 35 < n) (he : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_361 h35 he
  · exact exists_362 h35 he
  · exact exists_363 h35 he
  · exact exists_364 h35 he
  · exact exists_365 h35 he
  · exact exists_366 h35 he
  · exact exists_367 h35 he
  · exact exists_368 h35 he
  · exact exists_369 h35 he
  · exact exists_370 h35 he
  · exact exists_371 h35 he
  · exact exists_372 h35 he
  · exact exists_373 h35 he
  · exact exists_374 h35 he
  · exact exists_375 h35 he
  · exact exists_376 h35 he
  · exact exists_377 h35 he
  · exact exists_378 h35 he
  · exact exists_379 h35 he
  · exact exists_380 h35 he
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (h35 : 35 < n) (he : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_381 h35 he
  · exact exists_382 h35 he
  · exact exists_383 h35 he
  · exact exists_384 h35 he
  · exact exists_385 h35 he
  · exact exists_386 h35 he
  · exact exists_387 h35 he
  · exact exists_388 h35 he
  · exact exists_389 h35 he
  · exact exists_390 h35 he
  · exact exists_391 h35 he
  · exact exists_392 h35 he
  · exact exists_393 h35 he
  · exact exists_394 h35 he
  · exact exists_395 h35 he
  · exact exists_396 h35 he
  · exact exists_397 h35 he
  · exact exists_398 h35 he
  · exact exists_399 h35 he
  · exact exists_400 h35 he
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (h35 : 35 < n) (he : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_401 h35 he
  · exact exists_402 h35 he
  · exact exists_403 h35 he
  · exact exists_404 h35 he
  · exact exists_405 h35 he
  · exact exists_406 h35 he
  · exact exists_407 h35 he
  · exact exists_408 h35 he
  · exact exists_409 h35 he
  · exact exists_410 h35 he
  · exact exists_411 h35 he
  · exact exists_412 h35 he
  · exact exists_413 h35 he
  · exact exists_414 h35 he
  · exact exists_415 h35 he
  · exact exists_416 h35 he
  · exact exists_417 h35 he
  · exact exists_418 h35 he
  · exact exists_419 h35 he
  · exact exists_420 h35 he
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (h35 : 35 < n) (he : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_421 h35 he
  · exact exists_422 h35 he
  · exact exists_423 h35 he
  · exact exists_424 h35 he
  · exact exists_425 h35 he
  · exact exists_426 h35 he
  · exact exists_427 h35 he
  · exact exists_428 h35 he
  · exact exists_429 h35 he
  · exact exists_430 h35 he
  · exact exists_431 h35 he
  · exact exists_432 h35 he
  · exact exists_433 h35 he
  · exact exists_434 h35 he
  · exact exists_435 h35 he
  · exact exists_436 h35 he
  · exact exists_437 h35 he
  · exact exists_438 h35 he
  · exact exists_439 h35 he
  · exact exists_440 h35 he
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) (h35 : 35 < n) (he : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_441 h35 he
  · exact exists_442 h35 he
  · exact exists_443 h35 he
  · exact exists_444 h35 he
  · exact exists_445 h35 he
  · exact exists_446 h35 he
  · exact exists_447 h35 he
  · exact exists_448 h35 he
  · exact exists_449 h35 he
  · exact exists_450 h35 he

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) (h35 : 35 < n) (he : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  rcases Nat.lt_or_ge n 321 with h321 | h321
  · exact exists_block_301_320 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h321) h35 he
  rcases Nat.lt_or_ge n 341 with h341 | h341
  · exact exists_block_321_340 n h321 (Nat.lt_succ_iff.mp h341) h35 he
  rcases Nat.lt_or_ge n 361 with h361 | h361
  · exact exists_block_341_360 n h341 (Nat.lt_succ_iff.mp h361) h35 he
  rcases Nat.lt_or_ge n 381 with h381 | h381
  · exact exists_block_361_380 n h361 (Nat.lt_succ_iff.mp h381) h35 he
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact exists_block_381_400 n h381 (Nat.lt_succ_iff.mp h401) h35 he
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact exists_block_401_420 n h401 (Nat.lt_succ_iff.mp h421) h35 he
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n h421 (Nat.lt_succ_iff.mp h441) h35 he
  exact exists_block_441_450 n h441 hN h35 he

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → 35 < n → Even n →
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → 35 < n → Even n →
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n

theorem H1_holds : H1 := by
  intro n hn hN h35 he
  exact exists_of_range n hn hN h35 he

theorem main : H1 → H2 → OMA.R_oeis_a230223_R1.H2 := by
  intro h1 h2 n hn h35 he
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h h35 he
  · exact h1 n hn h h35 he

end OMA.R_oeis_a230223_R1_H2_R1
