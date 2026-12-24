import OMAReductions.R_oeis_a259940_R1
import Mathlib

/-
  Every a with 300 < a ≤ 450 satisfies the leftover claim H2 of oeis-a259940.R1, by explicit witnesses.
  The leftover is every a > 450.
-/

namespace OMA.R_oeis_a259940_R1_H2_R1

open OMA.S_oeis_a259940

private theorem exists_301 (ha : InA 301) (_h1a : 1 < 301) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 301 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=45301) (n:=90602) (by norm_num) (by norm_num) (by norm_num) : ¬InA 301)
private theorem exists_302 (ha : InA 302) (_h1a : 1 < 302) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 302 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=18241) (n:=91205) (by norm_num) (by norm_num) (by norm_num) : ¬InA 302)
private theorem exists_303 (ha : InA 303) (_h1a : 1 < 303) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 303 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=45905) (n:=91810) (by norm_num) (by norm_num) (by norm_num) : ¬InA 303)
private theorem exists_304 (ha : InA 304) (_h1a : 1 < 304) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 304 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=7109) (n:=92417) (by norm_num) (by norm_num) (by norm_num) : ¬InA 304)
private theorem exists_305 (ha : InA 305) (_h1a : 1 < 305) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 305 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=46513) (n:=93026) (by norm_num) (by norm_num) (by norm_num) : ¬InA 305)
private theorem exists_306 (ha : InA 306) (_h1a : 1 < 306) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 306 = b + c :=
  ⟨6, 300, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_307 (ha : InA 307) (_h1a : 1 < 307) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 307 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=47125) (n:=94250) (by norm_num) (by norm_num) (by norm_num) : ¬InA 307)
private theorem exists_308 (ha : InA 308) (_h1a : 1 < 308) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 308 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=18973) (n:=94865) (by norm_num) (by norm_num) (by norm_num) : ¬InA 308)
private theorem exists_309 (ha : InA 309) (_h1a : 1 < 309) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 309 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=47741) (n:=95482) (by norm_num) (by norm_num) (by norm_num) : ¬InA 309)
private theorem exists_310 (ha : InA 310) (_h1a : 1 < 310) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 310 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=17) (b:=5653) (n:=96101) (by norm_num) (by norm_num) (by norm_num) : ¬InA 310)
private theorem exists_311 (ha : InA 311) (_h1a : 1 < 311) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 311 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=48361) (n:=96722) (by norm_num) (by norm_num) (by norm_num) : ¬InA 311)
private theorem exists_312 (ha : InA 312) (_h1a : 1 < 312) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 312 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=19469) (n:=97345) (by norm_num) (by norm_num) (by norm_num) : ¬InA 312)
private theorem exists_313 (ha : InA 313) (_h1a : 1 < 313) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 313 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=48985) (n:=97970) (by norm_num) (by norm_num) (by norm_num) : ¬InA 313)
private theorem exists_314 (ha : InA 314) (_h1a : 1 < 314) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 314 = b + c :=
  ⟨14, 300, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_315 (ha : InA 315) (_h1a : 1 < 315) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 315 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=49613) (n:=99226) (by norm_num) (by norm_num) (by norm_num) : ¬InA 315)
private theorem exists_316 (ha : InA 316) (_h1a : 1 < 316) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 316 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=61) (b:=1637) (n:=99857) (by norm_num) (by norm_num) (by norm_num) : ¬InA 316)
private theorem exists_317 (ha : InA 317) (_h1a : 1 < 317) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 317 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=50245) (n:=100490) (by norm_num) (by norm_num) (by norm_num) : ¬InA 317)
private theorem exists_318 (ha : InA 318) (_h1a : 1 < 318) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 318 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=20225) (n:=101125) (by norm_num) (by norm_num) (by norm_num) : ¬InA 318)
private theorem exists_319 (ha : InA 319) (_h1a : 1 < 319) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 319 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=50881) (n:=101762) (by norm_num) (by norm_num) (by norm_num) : ¬InA 319)
private theorem exists_320 (ha : InA 320) (_h1a : 1 < 320) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 320 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=7877) (n:=102401) (by norm_num) (by norm_num) (by norm_num) : ¬InA 320)
private theorem exists_321 (ha : InA 321) (_h1a : 1 < 321) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 321 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=51521) (n:=103042) (by norm_num) (by norm_num) (by norm_num) : ¬InA 321)
private theorem exists_322 (ha : InA 322) (_h1a : 1 < 322) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 322 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=20737) (n:=103685) (by norm_num) (by norm_num) (by norm_num) : ¬InA 322)
private theorem exists_323 (ha : InA 323) (_h1a : 1 < 323) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 323 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=52165) (n:=104330) (by norm_num) (by norm_num) (by norm_num) : ¬InA 323)
private theorem exists_324 (ha : InA 324) (_h1a : 1 < 324) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 324 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=113) (b:=929) (n:=104977) (by norm_num) (by norm_num) (by norm_num) : ¬InA 324)
private theorem exists_325 (ha : InA 325) (_h1a : 1 < 325) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 325 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=52813) (n:=105626) (by norm_num) (by norm_num) (by norm_num) : ¬InA 325)
private theorem exists_326 (ha : InA 326) (_h1a : 1 < 326) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 326 = b + c :=
  ⟨20, 306, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_327 (ha : InA 327) (_h1a : 1 < 327) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 327 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=53465) (n:=106930) (by norm_num) (by norm_num) (by norm_num) : ¬InA 327)
private theorem exists_328 (ha : InA 328) (_h1a : 1 < 328) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 328 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=21517) (n:=107585) (by norm_num) (by norm_num) (by norm_num) : ¬InA 328)
private theorem exists_329 (ha : InA 329) (_h1a : 1 < 329) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 329 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=54121) (n:=108242) (by norm_num) (by norm_num) (by norm_num) : ¬InA 329)
private theorem exists_330 (ha : InA 330) (_h1a : 1 < 330) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 330 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=8377) (n:=108901) (by norm_num) (by norm_num) (by norm_num) : ¬InA 330)
private theorem exists_331 (ha : InA 331) (_h1a : 1 < 331) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 331 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=54781) (n:=109562) (by norm_num) (by norm_num) (by norm_num) : ¬InA 331)
private theorem exists_332 (ha : InA 332) (_h1a : 1 < 332) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 332 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=22045) (n:=110225) (by norm_num) (by norm_num) (by norm_num) : ¬InA 332)
private theorem exists_333 (ha : InA 333) (_h1a : 1 < 333) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 333 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=55445) (n:=110890) (by norm_num) (by norm_num) (by norm_num) : ¬InA 333)
private theorem exists_334 (ha : InA 334) (_h1a : 1 < 334) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 334 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=281) (b:=397) (n:=111557) (by norm_num) (by norm_num) (by norm_num) : ¬InA 334)
private theorem exists_335 (ha : InA 335) (_h1a : 1 < 335) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 335 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=56113) (n:=112226) (by norm_num) (by norm_num) (by norm_num) : ¬InA 335)
private theorem exists_336 (ha : InA 336) (_h1a : 1 < 336) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 336 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=17) (b:=6641) (n:=112897) (by norm_num) (by norm_num) (by norm_num) : ¬InA 336)
private theorem exists_337 (ha : InA 337) (_h1a : 1 < 337) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 337 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=56785) (n:=113570) (by norm_num) (by norm_num) (by norm_num) : ¬InA 337)
private theorem exists_338 (ha : InA 338) (_h1a : 1 < 338) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 338 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=22849) (n:=114245) (by norm_num) (by norm_num) (by norm_num) : ¬InA 338)
private theorem exists_339 (ha : InA 339) (_h1a : 1 < 339) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 339 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=57461) (n:=114922) (by norm_num) (by norm_num) (by norm_num) : ¬InA 339)
private theorem exists_340 (ha : InA 340) (_h1a : 1 < 340) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 340 = b + c :=
  ⟨14, 326, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_341 (ha : InA 341) (_h1a : 1 < 341) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 341 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=58141) (n:=116282) (by norm_num) (by norm_num) (by norm_num) : ¬InA 341)
private theorem exists_342 (ha : InA 342) (_h1a : 1 < 342) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 342 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=23393) (n:=116965) (by norm_num) (by norm_num) (by norm_num) : ¬InA 342)
private theorem exists_343 (ha : InA 343) (_h1a : 1 < 343) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 343 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=58825) (n:=117650) (by norm_num) (by norm_num) (by norm_num) : ¬InA 343)
private theorem exists_344 (ha : InA 344) (_h1a : 1 < 344) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 344 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=17) (b:=6961) (n:=118337) (by norm_num) (by norm_num) (by norm_num) : ¬InA 344)
private theorem exists_345 (ha : InA 345) (_h1a : 1 < 345) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 345 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=59513) (n:=119026) (by norm_num) (by norm_num) (by norm_num) : ¬InA 345)
private theorem exists_346 (ha : InA 346) (_h1a : 1 < 346) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 346 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=9209) (n:=119717) (by norm_num) (by norm_num) (by norm_num) : ¬InA 346)
private theorem exists_347 (ha : InA 347) (_h1a : 1 < 347) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 347 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=60205) (n:=120410) (by norm_num) (by norm_num) (by norm_num) : ¬InA 347)
private theorem exists_348 (ha : InA 348) (_h1a : 1 < 348) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 348 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=24221) (n:=121105) (by norm_num) (by norm_num) (by norm_num) : ¬InA 348)
private theorem exists_349 (ha : InA 349) (_h1a : 1 < 349) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 349 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=60901) (n:=121802) (by norm_num) (by norm_num) (by norm_num) : ¬InA 349)
private theorem exists_350 (ha : InA 350) (_h1a : 1 < 350) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 350 = b + c :=
  ⟨10, 340, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_351 (ha : InA 351) (_h1a : 1 < 351) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 351 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=61601) (n:=123202) (by norm_num) (by norm_num) (by norm_num) : ¬InA 351)
private theorem exists_352 (ha : InA 352) (_h1a : 1 < 352) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 352 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=24781) (n:=123905) (by norm_num) (by norm_num) (by norm_num) : ¬InA 352)
private theorem exists_353 (ha : InA 353) (_h1a : 1 < 353) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 353 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=62305) (n:=124610) (by norm_num) (by norm_num) (by norm_num) : ¬InA 353)
private theorem exists_354 (ha : InA 354) (_h1a : 1 < 354) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 354 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=113) (b:=1109) (n:=125317) (by norm_num) (by norm_num) (by norm_num) : ¬InA 354)
private theorem exists_355 (ha : InA 355) (_h1a : 1 < 355) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 355 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=63013) (n:=126026) (by norm_num) (by norm_num) (by norm_num) : ¬InA 355)
private theorem exists_356 (ha : InA 356) (_h1a : 1 < 356) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 356 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=9749) (n:=126737) (by norm_num) (by norm_num) (by norm_num) : ¬InA 356)
private theorem exists_357 (ha : InA 357) (_h1a : 1 < 357) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 357 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=63725) (n:=127450) (by norm_num) (by norm_num) (by norm_num) : ¬InA 357)
private theorem exists_358 (ha : InA 358) (_h1a : 1 < 358) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 358 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=25633) (n:=128165) (by norm_num) (by norm_num) (by norm_num) : ¬InA 358)
private theorem exists_359 (ha : InA 359) (_h1a : 1 < 359) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 359 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=64441) (n:=128882) (by norm_num) (by norm_num) (by norm_num) : ¬InA 359)
private theorem exists_360 (ha : InA 360) (_h1a : 1 < 360) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 360 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=29) (b:=4469) (n:=129601) (by norm_num) (by norm_num) (by norm_num) : ¬InA 360)
private theorem exists_361 (ha : InA 361) (_h1a : 1 < 361) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 361 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=65161) (n:=130322) (by norm_num) (by norm_num) (by norm_num) : ¬InA 361)
private theorem exists_362 (ha : InA 362) (_h1a : 1 < 362) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 362 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=26209) (n:=131045) (by norm_num) (by norm_num) (by norm_num) : ¬InA 362)
private theorem exists_363 (ha : InA 363) (_h1a : 1 < 363) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 363 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=65885) (n:=131770) (by norm_num) (by norm_num) (by norm_num) : ¬InA 363)
private theorem exists_364 (ha : InA 364) (_h1a : 1 < 364) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 364 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=37) (b:=3581) (n:=132497) (by norm_num) (by norm_num) (by norm_num) : ¬InA 364)
private theorem exists_365 (ha : InA 365) (_h1a : 1 < 365) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 365 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=66613) (n:=133226) (by norm_num) (by norm_num) (by norm_num) : ¬InA 365)
private theorem exists_366 (ha : InA 366) (_h1a : 1 < 366) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 366 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=97) (b:=1381) (n:=133957) (by norm_num) (by norm_num) (by norm_num) : ¬InA 366)
private theorem exists_367 (ha : InA 367) (_h1a : 1 < 367) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 367 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=67345) (n:=134690) (by norm_num) (by norm_num) (by norm_num) : ¬InA 367)
private theorem exists_368 (ha : InA 368) (_h1a : 1 < 368) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 368 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=27085) (n:=135425) (by norm_num) (by norm_num) (by norm_num) : ¬InA 368)
private theorem exists_369 (ha : InA 369) (_h1a : 1 < 369) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 369 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=68081) (n:=136162) (by norm_num) (by norm_num) (by norm_num) : ¬InA 369)
private theorem exists_370 (ha : InA 370) (_h1a : 1 < 370) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 370 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=17) (b:=8053) (n:=136901) (by norm_num) (by norm_num) (by norm_num) : ¬InA 370)
private theorem exists_371 (ha : InA 371) (_h1a : 1 < 371) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 371 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=68821) (n:=137642) (by norm_num) (by norm_num) (by norm_num) : ¬InA 371)
private theorem exists_372 (ha : InA 372) (_h1a : 1 < 372) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 372 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=27677) (n:=138385) (by norm_num) (by norm_num) (by norm_num) : ¬InA 372)
private theorem exists_373 (ha : InA 373) (_h1a : 1 < 373) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 373 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=69565) (n:=139130) (by norm_num) (by norm_num) (by norm_num) : ¬InA 373)
private theorem exists_374 (ha : InA 374) (_h1a : 1 < 374) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 374 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=137) (b:=1021) (n:=139877) (by norm_num) (by norm_num) (by norm_num) : ¬InA 374)
private theorem exists_375 (ha : InA 375) (_h1a : 1 < 375) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 375 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=70313) (n:=140626) (by norm_num) (by norm_num) (by norm_num) : ¬InA 375)
private theorem exists_376 (ha : InA 376) (_h1a : 1 < 376) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 376 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=37) (b:=3821) (n:=141377) (by norm_num) (by norm_num) (by norm_num) : ¬InA 376)
private theorem exists_377 (ha : InA 377) (_h1a : 1 < 377) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 377 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=71065) (n:=142130) (by norm_num) (by norm_num) (by norm_num) : ¬InA 377)
private theorem exists_378 (ha : InA 378) (_h1a : 1 < 378) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 378 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=28577) (n:=142885) (by norm_num) (by norm_num) (by norm_num) : ¬InA 378)
private theorem exists_379 (ha : InA 379) (_h1a : 1 < 379) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 379 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=71821) (n:=143642) (by norm_num) (by norm_num) (by norm_num) : ¬InA 379)
private theorem exists_380 (ha : InA 380) (_h1a : 1 < 380) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 380 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=197) (b:=733) (n:=144401) (by norm_num) (by norm_num) (by norm_num) : ¬InA 380)
private theorem exists_381 (ha : InA 381) (_h1a : 1 < 381) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 381 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=72581) (n:=145162) (by norm_num) (by norm_num) (by norm_num) : ¬InA 381)
private theorem exists_382 (ha : InA 382) (_h1a : 1 < 382) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 382 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=29185) (n:=145925) (by norm_num) (by norm_num) (by norm_num) : ¬InA 382)
private theorem exists_383 (ha : InA 383) (_h1a : 1 < 383) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 383 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=73345) (n:=146690) (by norm_num) (by norm_num) (by norm_num) : ¬InA 383)
private theorem exists_384 (ha : InA 384) (_h1a : 1 < 384) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 384 = b + c :=
  ⟨84, 300, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_385 (ha : InA 385) (_h1a : 1 < 385) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 385 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=74113) (n:=148226) (by norm_num) (by norm_num) (by norm_num) : ¬InA 385)
private theorem exists_386 (ha : InA 386) (_h1a : 1 < 386) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 386 = b + c :=
  ⟨2, 384, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_387 (ha : InA 387) (_h1a : 1 < 387) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 387 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=74885) (n:=149770) (by norm_num) (by norm_num) (by norm_num) : ¬InA 387)
private theorem exists_388 (ha : InA 388) (_h1a : 1 < 388) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 388 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=30109) (n:=150545) (by norm_num) (by norm_num) (by norm_num) : ¬InA 388)
private theorem exists_389 (ha : InA 389) (_h1a : 1 < 389) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 389 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=75661) (n:=151322) (by norm_num) (by norm_num) (by norm_num) : ¬InA 389)
private theorem exists_390 (ha : InA 390) (_h1a : 1 < 390) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 390 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=89) (b:=1709) (n:=152101) (by norm_num) (by norm_num) (by norm_num) : ¬InA 390)
private theorem exists_391 (ha : InA 391) (_h1a : 1 < 391) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 391 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=76441) (n:=152882) (by norm_num) (by norm_num) (by norm_num) : ¬InA 391)
private theorem exists_392 (ha : InA 392) (_h1a : 1 < 392) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 392 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=30733) (n:=153665) (by norm_num) (by norm_num) (by norm_num) : ¬InA 392)
private theorem exists_393 (ha : InA 393) (_h1a : 1 < 393) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 393 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=77225) (n:=154450) (by norm_num) (by norm_num) (by norm_num) : ¬InA 393)
private theorem exists_394 (ha : InA 394) (_h1a : 1 < 394) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 394 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=29) (b:=5353) (n:=155237) (by norm_num) (by norm_num) (by norm_num) : ¬InA 394)
private theorem exists_395 (ha : InA 395) (_h1a : 1 < 395) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 395 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=78013) (n:=156026) (by norm_num) (by norm_num) (by norm_num) : ¬InA 395)
private theorem exists_396 (ha : InA 396) (_h1a : 1 < 396) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 396 = b + c :=
  ⟨10, 386, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_397 (ha : InA 397) (_h1a : 1 < 397) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 397 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=78805) (n:=157610) (by norm_num) (by norm_num) (by norm_num) : ¬InA 397)
private theorem exists_398 (ha : InA 398) (_h1a : 1 < 398) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 398 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=31681) (n:=158405) (by norm_num) (by norm_num) (by norm_num) : ¬InA 398)
private theorem exists_399 (ha : InA 399) (_h1a : 1 < 399) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 399 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=79601) (n:=159202) (by norm_num) (by norm_num) (by norm_num) : ¬InA 399)
private theorem exists_400 (ha : InA 400) (_h1a : 1 < 400) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 400 = b + c :=
  ⟨4, 396, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_401 (ha : InA 401) (_h1a : 1 < 401) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 401 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=80401) (n:=160802) (by norm_num) (by norm_num) (by norm_num) : ¬InA 401)
private theorem exists_402 (ha : InA 402) (_h1a : 1 < 402) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 402 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=32321) (n:=161605) (by norm_num) (by norm_num) (by norm_num) : ¬InA 402)
private theorem exists_403 (ha : InA 403) (_h1a : 1 < 403) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 403 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=81205) (n:=162410) (by norm_num) (by norm_num) (by norm_num) : ¬InA 403)
private theorem exists_404 (ha : InA 404) (_h1a : 1 < 404) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 404 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=17) (b:=9601) (n:=163217) (by norm_num) (by norm_num) (by norm_num) : ¬InA 404)
private theorem exists_405 (ha : InA 405) (_h1a : 1 < 405) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 405 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=82013) (n:=164026) (by norm_num) (by norm_num) (by norm_num) : ¬InA 405)
private theorem exists_406 (ha : InA 406) (_h1a : 1 < 406) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 406 = b + c :=
  ⟨6, 400, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_407 (ha : InA 407) (_h1a : 1 < 407) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 407 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=82825) (n:=165650) (by norm_num) (by norm_num) (by norm_num) : ¬InA 407)
private theorem exists_408 (ha : InA 408) (_h1a : 1 < 408) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 408 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=33293) (n:=166465) (by norm_num) (by norm_num) (by norm_num) : ¬InA 408)
private theorem exists_409 (ha : InA 409) (_h1a : 1 < 409) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 409 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=83641) (n:=167282) (by norm_num) (by norm_num) (by norm_num) : ¬InA 409)
private theorem exists_410 (ha : InA 410) (_h1a : 1 < 410) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 410 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=97) (b:=1733) (n:=168101) (by norm_num) (by norm_num) (by norm_num) : ¬InA 410)
private theorem exists_411 (ha : InA 411) (_h1a : 1 < 411) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 411 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=84461) (n:=168922) (by norm_num) (by norm_num) (by norm_num) : ¬InA 411)
private theorem exists_412 (ha : InA 412) (_h1a : 1 < 412) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 412 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=33949) (n:=169745) (by norm_num) (by norm_num) (by norm_num) : ¬InA 412)
private theorem exists_413 (ha : InA 413) (_h1a : 1 < 413) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 413 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=85285) (n:=170570) (by norm_num) (by norm_num) (by norm_num) : ¬InA 413)
private theorem exists_414 (ha : InA 414) (_h1a : 1 < 414) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 414 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=101) (b:=1697) (n:=171397) (by norm_num) (by norm_num) (by norm_num) : ¬InA 414)
private theorem exists_415 (ha : InA 415) (_h1a : 1 < 415) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 415 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=86113) (n:=172226) (by norm_num) (by norm_num) (by norm_num) : ¬InA 415)
private theorem exists_416 (ha : InA 416) (_h1a : 1 < 416) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 416 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=61) (b:=2837) (n:=173057) (by norm_num) (by norm_num) (by norm_num) : ¬InA 416)
private theorem exists_417 (ha : InA 417) (_h1a : 1 < 417) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 417 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=86945) (n:=173890) (by norm_num) (by norm_num) (by norm_num) : ¬InA 417)
private theorem exists_418 (ha : InA 418) (_h1a : 1 < 418) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 418 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=34945) (n:=174725) (by norm_num) (by norm_num) (by norm_num) : ¬InA 418)
private theorem exists_419 (ha : InA 419) (_h1a : 1 < 419) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 419 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=87781) (n:=175562) (by norm_num) (by norm_num) (by norm_num) : ¬InA 419)
private theorem exists_420 (ha : InA 420) (_h1a : 1 < 420) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 420 = b + c :=
  ⟨14, 406, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_421 (ha : InA 421) (_h1a : 1 < 421) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 421 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=88621) (n:=177242) (by norm_num) (by norm_num) (by norm_num) : ¬InA 421)
private theorem exists_422 (ha : InA 422) (_h1a : 1 < 422) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 422 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=35617) (n:=178085) (by norm_num) (by norm_num) (by norm_num) : ¬InA 422)
private theorem exists_423 (ha : InA 423) (_h1a : 1 < 423) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 423 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=89465) (n:=178930) (by norm_num) (by norm_num) (by norm_num) : ¬InA 423)
private theorem exists_424 (ha : InA 424) (_h1a : 1 < 424) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 424 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=13829) (n:=179777) (by norm_num) (by norm_num) (by norm_num) : ¬InA 424)
private theorem exists_425 (ha : InA 425) (_h1a : 1 < 425) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 425 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=90313) (n:=180626) (by norm_num) (by norm_num) (by norm_num) : ¬InA 425)
private theorem exists_426 (ha : InA 426) (_h1a : 1 < 426) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 426 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=173) (b:=1049) (n:=181477) (by norm_num) (by norm_num) (by norm_num) : ¬InA 426)
private theorem exists_427 (ha : InA 427) (_h1a : 1 < 427) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 427 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=91165) (n:=182330) (by norm_num) (by norm_num) (by norm_num) : ¬InA 427)
private theorem exists_428 (ha : InA 428) (_h1a : 1 < 428) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 428 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=36637) (n:=183185) (by norm_num) (by norm_num) (by norm_num) : ¬InA 428)
private theorem exists_429 (ha : InA 429) (_h1a : 1 < 429) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 429 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=92021) (n:=184042) (by norm_num) (by norm_num) (by norm_num) : ¬InA 429)
private theorem exists_430 (ha : InA 430) (_h1a : 1 < 430) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 430 = b + c :=
  ⟨10, 420, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_431 (ha : InA 431) (_h1a : 1 < 431) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 431 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=92881) (n:=185762) (by norm_num) (by norm_num) (by norm_num) : ¬InA 431)
private theorem exists_432 (ha : InA 432) (_h1a : 1 < 432) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 432 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=37325) (n:=186625) (by norm_num) (by norm_num) (by norm_num) : ¬InA 432)
private theorem exists_433 (ha : InA 433) (_h1a : 1 < 433) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 433 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=93745) (n:=187490) (by norm_num) (by norm_num) (by norm_num) : ¬InA 433)
private theorem exists_434 (ha : InA 434) (_h1a : 1 < 434) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 434 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=14489) (n:=188357) (by norm_num) (by norm_num) (by norm_num) : ¬InA 434)
private theorem exists_435 (ha : InA 435) (_h1a : 1 < 435) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 435 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=94613) (n:=189226) (by norm_num) (by norm_num) (by norm_num) : ¬InA 435)
private theorem exists_436 (ha : InA 436) (_h1a : 1 < 436) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 436 = b + c :=
  ⟨6, 430, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_437 (ha : InA 437) (_h1a : 1 < 437) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 437 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=95485) (n:=190970) (by norm_num) (by norm_num) (by norm_num) : ¬InA 437)
private theorem exists_438 (ha : InA 438) (_h1a : 1 < 438) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 438 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=38369) (n:=191845) (by norm_num) (by norm_num) (by norm_num) : ¬InA 438)
private theorem exists_439 (ha : InA 439) (_h1a : 1 < 439) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 439 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=96361) (n:=192722) (by norm_num) (by norm_num) (by norm_num) : ¬InA 439)
private theorem exists_440 (ha : InA 440) (_h1a : 1 < 440) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 440 = b + c :=
  ⟨4, 436, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_441 (ha : InA 441) (_h1a : 1 < 441) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 441 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=97241) (n:=194482) (by norm_num) (by norm_num) (by norm_num) : ¬InA 441)
private theorem exists_442 (ha : InA 442) (_h1a : 1 < 442) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 442 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=39073) (n:=195365) (by norm_num) (by norm_num) (by norm_num) : ¬InA 442)
private theorem exists_443 (ha : InA 443) (_h1a : 1 < 443) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 443 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=98125) (n:=196250) (by norm_num) (by norm_num) (by norm_num) : ¬InA 443)
private theorem exists_444 (ha : InA 444) (_h1a : 1 < 444) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 444 = b + c :=
  ⟨4, 440, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_445 (ha : InA 445) (_h1a : 1 < 445) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 445 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=99013) (n:=198026) (by norm_num) (by norm_num) (by norm_num) : ¬InA 445)
private theorem exists_446 (ha : InA 446) (_h1a : 1 < 446) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 446 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=17) (b:=11701) (n:=198917) (by norm_num) (by norm_num) (by norm_num) : ¬InA 446)
private theorem exists_447 (ha : InA 447) (_h1a : 1 < 447) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 447 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=99905) (n:=199810) (by norm_num) (by norm_num) (by norm_num) : ¬InA 447)
private theorem exists_448 (ha : InA 448) (_h1a : 1 < 448) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 448 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=40141) (n:=200705) (by norm_num) (by norm_num) (by norm_num) : ¬InA 448)
private theorem exists_449 (ha : InA 449) (_h1a : 1 < 449) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 449 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=100801) (n:=201602) (by norm_num) (by norm_num) (by norm_num) : ¬InA 449)
private theorem exists_450 (ha : InA 450) (_h1a : 1 < 450) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 450 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=15577) (n:=202501) (by norm_num) (by norm_num) (by norm_num) : ¬InA 450)
private theorem exists_block_301_320 (a : ℕ) (hlo : 301 ≤ a) (hhi : a ≤ 320) (ha : InA a) (_h1a : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
  · exact exists_301 ha _h1a
  · exact exists_302 ha _h1a
  · exact exists_303 ha _h1a
  · exact exists_304 ha _h1a
  · exact exists_305 ha _h1a
  · exact exists_306 ha _h1a
  · exact exists_307 ha _h1a
  · exact exists_308 ha _h1a
  · exact exists_309 ha _h1a
  · exact exists_310 ha _h1a
  · exact exists_311 ha _h1a
  · exact exists_312 ha _h1a
  · exact exists_313 ha _h1a
  · exact exists_314 ha _h1a
  · exact exists_315 ha _h1a
  · exact exists_316 ha _h1a
  · exact exists_317 ha _h1a
  · exact exists_318 ha _h1a
  · exact exists_319 ha _h1a
  · exact exists_320 ha _h1a
private theorem exists_block_321_340 (a : ℕ) (hlo : 321 ≤ a) (hhi : a ≤ 340) (ha : InA a) (_h1a : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
  · exact exists_321 ha _h1a
  · exact exists_322 ha _h1a
  · exact exists_323 ha _h1a
  · exact exists_324 ha _h1a
  · exact exists_325 ha _h1a
  · exact exists_326 ha _h1a
  · exact exists_327 ha _h1a
  · exact exists_328 ha _h1a
  · exact exists_329 ha _h1a
  · exact exists_330 ha _h1a
  · exact exists_331 ha _h1a
  · exact exists_332 ha _h1a
  · exact exists_333 ha _h1a
  · exact exists_334 ha _h1a
  · exact exists_335 ha _h1a
  · exact exists_336 ha _h1a
  · exact exists_337 ha _h1a
  · exact exists_338 ha _h1a
  · exact exists_339 ha _h1a
  · exact exists_340 ha _h1a
private theorem exists_block_341_360 (a : ℕ) (hlo : 341 ≤ a) (hhi : a ≤ 360) (ha : InA a) (_h1a : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
  · exact exists_341 ha _h1a
  · exact exists_342 ha _h1a
  · exact exists_343 ha _h1a
  · exact exists_344 ha _h1a
  · exact exists_345 ha _h1a
  · exact exists_346 ha _h1a
  · exact exists_347 ha _h1a
  · exact exists_348 ha _h1a
  · exact exists_349 ha _h1a
  · exact exists_350 ha _h1a
  · exact exists_351 ha _h1a
  · exact exists_352 ha _h1a
  · exact exists_353 ha _h1a
  · exact exists_354 ha _h1a
  · exact exists_355 ha _h1a
  · exact exists_356 ha _h1a
  · exact exists_357 ha _h1a
  · exact exists_358 ha _h1a
  · exact exists_359 ha _h1a
  · exact exists_360 ha _h1a
private theorem exists_block_361_380 (a : ℕ) (hlo : 361 ≤ a) (hhi : a ≤ 380) (ha : InA a) (_h1a : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
  · exact exists_361 ha _h1a
  · exact exists_362 ha _h1a
  · exact exists_363 ha _h1a
  · exact exists_364 ha _h1a
  · exact exists_365 ha _h1a
  · exact exists_366 ha _h1a
  · exact exists_367 ha _h1a
  · exact exists_368 ha _h1a
  · exact exists_369 ha _h1a
  · exact exists_370 ha _h1a
  · exact exists_371 ha _h1a
  · exact exists_372 ha _h1a
  · exact exists_373 ha _h1a
  · exact exists_374 ha _h1a
  · exact exists_375 ha _h1a
  · exact exists_376 ha _h1a
  · exact exists_377 ha _h1a
  · exact exists_378 ha _h1a
  · exact exists_379 ha _h1a
  · exact exists_380 ha _h1a
private theorem exists_block_381_400 (a : ℕ) (hlo : 381 ≤ a) (hhi : a ≤ 400) (ha : InA a) (_h1a : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
  · exact exists_381 ha _h1a
  · exact exists_382 ha _h1a
  · exact exists_383 ha _h1a
  · exact exists_384 ha _h1a
  · exact exists_385 ha _h1a
  · exact exists_386 ha _h1a
  · exact exists_387 ha _h1a
  · exact exists_388 ha _h1a
  · exact exists_389 ha _h1a
  · exact exists_390 ha _h1a
  · exact exists_391 ha _h1a
  · exact exists_392 ha _h1a
  · exact exists_393 ha _h1a
  · exact exists_394 ha _h1a
  · exact exists_395 ha _h1a
  · exact exists_396 ha _h1a
  · exact exists_397 ha _h1a
  · exact exists_398 ha _h1a
  · exact exists_399 ha _h1a
  · exact exists_400 ha _h1a
private theorem exists_block_401_420 (a : ℕ) (hlo : 401 ≤ a) (hhi : a ≤ 420) (ha : InA a) (_h1a : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
  · exact exists_401 ha _h1a
  · exact exists_402 ha _h1a
  · exact exists_403 ha _h1a
  · exact exists_404 ha _h1a
  · exact exists_405 ha _h1a
  · exact exists_406 ha _h1a
  · exact exists_407 ha _h1a
  · exact exists_408 ha _h1a
  · exact exists_409 ha _h1a
  · exact exists_410 ha _h1a
  · exact exists_411 ha _h1a
  · exact exists_412 ha _h1a
  · exact exists_413 ha _h1a
  · exact exists_414 ha _h1a
  · exact exists_415 ha _h1a
  · exact exists_416 ha _h1a
  · exact exists_417 ha _h1a
  · exact exists_418 ha _h1a
  · exact exists_419 ha _h1a
  · exact exists_420 ha _h1a
private theorem exists_block_421_440 (a : ℕ) (hlo : 421 ≤ a) (hhi : a ≤ 440) (ha : InA a) (_h1a : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
  · exact exists_421 ha _h1a
  · exact exists_422 ha _h1a
  · exact exists_423 ha _h1a
  · exact exists_424 ha _h1a
  · exact exists_425 ha _h1a
  · exact exists_426 ha _h1a
  · exact exists_427 ha _h1a
  · exact exists_428 ha _h1a
  · exact exists_429 ha _h1a
  · exact exists_430 ha _h1a
  · exact exists_431 ha _h1a
  · exact exists_432 ha _h1a
  · exact exists_433 ha _h1a
  · exact exists_434 ha _h1a
  · exact exists_435 ha _h1a
  · exact exists_436 ha _h1a
  · exact exists_437 ha _h1a
  · exact exists_438 ha _h1a
  · exact exists_439 ha _h1a
  · exact exists_440 ha _h1a
private theorem exists_block_441_450 (a : ℕ) (hlo : 441 ≤ a) (hhi : a ≤ 450) (ha : InA a) (_h1a : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
  · exact exists_441 ha _h1a
  · exact exists_442 ha _h1a
  · exact exists_443 ha _h1a
  · exact exists_444 ha _h1a
  · exact exists_445 ha _h1a
  · exact exists_446 ha _h1a
  · exact exists_447 ha _h1a
  · exact exists_448 ha _h1a
  · exact exists_449 ha _h1a
  · exact exists_450 ha _h1a

private theorem exists_of_range (a : ℕ) (hn : 300 < a) (hN : a ≤ 450) (ha : InA a) (_h1a : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  rcases Nat.lt_or_ge a 321 with h321 | h321
  · exact exists_block_301_320 a (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h321) ha _h1a
  rcases Nat.lt_or_ge a 341 with h341 | h341
  · exact exists_block_321_340 a h321 (Nat.lt_succ_iff.mp h341) ha _h1a
  rcases Nat.lt_or_ge a 361 with h361 | h361
  · exact exists_block_341_360 a h341 (Nat.lt_succ_iff.mp h361) ha _h1a
  rcases Nat.lt_or_ge a 381 with h381 | h381
  · exact exists_block_361_380 a h361 (Nat.lt_succ_iff.mp h381) ha _h1a
  rcases Nat.lt_or_ge a 401 with h401 | h401
  · exact exists_block_381_400 a h381 (Nat.lt_succ_iff.mp h401) ha _h1a
  rcases Nat.lt_or_ge a 421 with h421 | h421
  · exact exists_block_401_420 a h401 (Nat.lt_succ_iff.mp h421) ha _h1a
  rcases Nat.lt_or_ge a 441 with h441 | h441
  · exact exists_block_421_440 a h421 (Nat.lt_succ_iff.mp h441) ha _h1a
  exact exists_block_441_450 a h441 hN ha _h1a

def H1 : Prop :=
  ∀ a : ℕ, 300 < a → a ≤ 450 → InA a → 1 < a →
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c

def H2 : Prop :=
  ∀ a : ℕ, 450 < a → InA a → 1 < a →
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c

theorem H1_holds : H1 := by
  intro a hn hN ha _h1a
  exact exists_of_range a hn hN ha _h1a

theorem main : H1 → H2 → OMA.R_oeis_a259940_R1.H2 := by
  intro h1 h2 a hn ha _h1a
  rcases Nat.lt_or_ge 450 a with h | h
  · exact h2 a h ha _h1a
  · exact h1 a hn h ha _h1a

end OMA.R_oeis_a259940_R1_H2_R1
