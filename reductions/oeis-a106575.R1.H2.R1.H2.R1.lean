import OMAReductions.R_oeis_a106575_R1_H2_R1
import Mathlib

/-
  Every m with 300 < m ≤ 450 satisfies the leftover claim of oeis-a106575.R1.H2.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (150 < m ≤ 300).
  The leftover is every m > 450.
-/

namespace OMA.R_oeis_a106575_R1_H2_R1_H2_R1

private theorem exists_301 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 301) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 301) ^ 2 = p) :=
  ⟨⟨11, 362393, by norm_num, by norm_num, by norm_num⟩, ⟨362407, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_302 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 302) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 302) ^ 2 = p) :=
  ⟨⟨173, 364643, by norm_num, by norm_num, by norm_num⟩, ⟨364829, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_303 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 303) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 303) ^ 2 = p) :=
  ⟨⟨5, 367231, by norm_num, by norm_num, by norm_num⟩, ⟨367243, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_304 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 304) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 304) ^ 2 = p) :=
  ⟨⟨3, 369661, by norm_num, by norm_num, by norm_num⟩, ⟨369731, 67, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_305 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 305) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 305) ^ 2 = p) :=
  ⟨⟨41, 372059, by norm_num, by norm_num, by norm_num⟩, ⟨372107, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_306 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 306) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 306) ^ 2 = p) :=
  ⟨⟨7, 374537, by norm_num, by norm_num, by norm_num⟩, ⟨374557, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_307 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 307) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 307) ^ 2 = p) :=
  ⟨⟨47, 376949, by norm_num, by norm_num, by norm_num⟩, ⟨377099, 103, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_308 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 308) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 308) ^ 2 = p) :=
  ⟨⟨5, 379451, by norm_num, by norm_num, by norm_num⟩, ⟨379459, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_309 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 309) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 309) ^ 2 = p) :=
  ⟨⟨7, 381917, by norm_num, by norm_num, by norm_num⟩, ⟨381937, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_310 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 310) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 310) ^ 2 = p) :=
  ⟨⟨17, 384383, by norm_num, by norm_num, by norm_num⟩, ⟨384403, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_311 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 311) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 311) ^ 2 = p) :=
  ⟨⟨107, 386777, by norm_num, by norm_num, by norm_num⟩, ⟨386887, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_312 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 312) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 312) ^ 2 = p) :=
  ⟨⟨7, 389369, by norm_num, by norm_num, by norm_num⟩, ⟨389381, 5, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_313 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 313) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 313) ^ 2 = p) :=
  ⟨⟨3, 391873, by norm_num, by norm_num, by norm_num⟩, ⟨391879, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_314 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 314) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 314) ^ 2 = p) :=
  ⟨⟨17, 394367, by norm_num, by norm_num, by norm_num⟩, ⟨394481, 97, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_315 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 315) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 315) ^ 2 = p) :=
  ⟨⟨13, 396887, by norm_num, by norm_num, by norm_num⟩, ⟨396919, 19, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_316 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 316) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 316) ^ 2 = p) :=
  ⟨⟨23, 399401, by norm_num, by norm_num, by norm_num⟩, ⟨399491, 67, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_317 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 317) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 317) ^ 2 = p) :=
  ⟨⟨3, 401953, by norm_num, by norm_num, by norm_num⟩, ⟨401959, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_318 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 318) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 318) ^ 2 = p) :=
  ⟨⟨7, 404489, by norm_num, by norm_num, by norm_num⟩, ⟨404507, 11, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_319 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 319) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 319) ^ 2 = p) :=
  ⟨⟨137, 406907, by norm_num, by norm_num, by norm_num⟩, ⟨407047, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_320 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 320) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 320) ^ 2 = p) :=
  ⟨⟨3, 409597, by norm_num, by norm_num, by norm_num⟩, ⟨409709, 109, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_321 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 321) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 321) ^ 2 = p) :=
  ⟨⟨7, 412157, by norm_num, by norm_num, by norm_num⟩, ⟨412171, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_322 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 322) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 322) ^ 2 = p) :=
  ⟨⟨5, 414731, by norm_num, by norm_num, by norm_num⟩, ⟨414767, 31, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_323 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 323) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 323) ^ 2 = p) :=
  ⟨⟨5, 417311, by norm_num, by norm_num, by norm_num⟩, ⟨417377, 61, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_324 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 324) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 324) ^ 2 = p) :=
  ⟨⟨11, 419893, by norm_num, by norm_num, by norm_num⟩, ⟨419921, 17, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_325 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 325) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 325) ^ 2 = p) :=
  ⟨⟨41, 422459, by norm_num, by norm_num, by norm_num⟩, ⟨422537, 37, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_326 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 326) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 326) ^ 2 = p) :=
  ⟨⟨3, 425101, by norm_num, by norm_num, by norm_num⟩, ⟨425107, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_327 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 327) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 327) ^ 2 = p) :=
  ⟨⟨5, 427711, by norm_num, by norm_num, by norm_num⟩, ⟨427723, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_328 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 328) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 328) ^ 2 = p) :=
  ⟨⟨3, 430333, by norm_num, by norm_num, by norm_num⟩, ⟨430343, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_329 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 329) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 329) ^ 2 = p) :=
  ⟨⟨3, 432961, by norm_num, by norm_num, by norm_num⟩, ⟨432983, 19, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_330 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 330) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 330) ^ 2 = p) :=
  ⟨⟨7, 435593, by norm_num, by norm_num, by norm_num⟩, ⟨435619, 19, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_331 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 331) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 331) ^ 2 = p) :=
  ⟨⟨3, 438241, by norm_num, by norm_num, by norm_num⟩, ⟨438281, 37, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_332 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 332) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 332) ^ 2 = p) :=
  ⟨⟨3, 440893, by norm_num, by norm_num, by norm_num⟩, ⟨440903, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_333 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 333) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 333) ^ 2 = p) :=
  ⟨⟨5, 443551, by norm_num, by norm_num, by norm_num⟩, ⟨443561, 5, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_334 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 334) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 334) ^ 2 = p) :=
  ⟨⟨3, 446221, by norm_num, by norm_num, by norm_num⟩, ⟨446227, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_335 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 335) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 335) ^ 2 = p) :=
  ⟨⟨17, 448883, by norm_num, by norm_num, by norm_num⟩, ⟨448907, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_336 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 336) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 336) ^ 2 = p) :=
  ⟨⟨5, 451579, by norm_num, by norm_num, by norm_num⟩, ⟨451601, 17, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_337 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 337) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 337) ^ 2 = p) :=
  ⟨⟨23, 454253, by norm_num, by norm_num, by norm_num⟩, ⟨454313, 37, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_338 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 338) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 338) ^ 2 = p) :=
  ⟨⟨17, 456959, by norm_num, by norm_num, by norm_num⟩, ⟨456979, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_339 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 339) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 339) ^ 2 = p) :=
  ⟨⟨7, 459677, by norm_num, by norm_num, by norm_num⟩, ⟨459691, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_340 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 340) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 340) ^ 2 = p) :=
  ⟨⟨23, 462377, by norm_num, by norm_num, by norm_num⟩, ⟨462419, 19, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_341 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 341) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 341) ^ 2 = p) :=
  ⟨⟨5, 465119, by norm_num, by norm_num, by norm_num⟩, ⟨465161, 37, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_342 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 342) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 342) ^ 2 = p) :=
  ⟨⟨23, 467833, by norm_num, by norm_num, by norm_num⟩, ⟨467867, 11, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_343 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 343) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 343) ^ 2 = p) :=
  ⟨⟨3, 470593, by norm_num, by norm_num, by norm_num⟩, ⟨470599, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_344 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 344) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 344) ^ 2 = p) :=
  ⟨⟨17, 473327, by norm_num, by norm_num, by norm_num⟩, ⟨473351, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_345 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 345) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 345) ^ 2 = p) :=
  ⟨⟨11, 476089, by norm_num, by norm_num, by norm_num⟩, ⟨476107, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_346 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 346) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 346) ^ 2 = p) :=
  ⟨⟨3, 478861, by norm_num, by norm_num, by norm_num⟩, ⟨478871, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_347 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 347) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 347) ^ 2 = p) :=
  ⟨⟨3, 481633, by norm_num, by norm_num, by norm_num⟩, ⟨481639, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_348 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 348) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 348) ^ 2 = p) :=
  ⟨⟨5, 484411, by norm_num, by norm_num, by norm_num⟩, ⟨484439, 23, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_349 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 349) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 349) ^ 2 = p) :=
  ⟨⟨17, 487187, by norm_num, by norm_num, by norm_num⟩, ⟨487211, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_350 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 350) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 350) ^ 2 = p) :=
  ⟨⟨11, 489989, by norm_num, by norm_num, by norm_num⟩, ⟨490003, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_351 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 351) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 351) ^ 2 = p) :=
  ⟨⟨5, 492799, by norm_num, by norm_num, by norm_num⟩, ⟨492871, 67, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_352 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 352) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 352) ^ 2 = p) :=
  ⟨⟨3, 495613, by norm_num, by norm_num, by norm_num⟩, ⟨495619, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_353 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 353) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 353) ^ 2 = p) :=
  ⟨⟨179, 498257, by norm_num, by norm_num, by norm_num⟩, ⟨498439, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_354 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 354) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 354) ^ 2 = p) :=
  ⟨⟨7, 501257, by norm_num, by norm_num, by norm_num⟩, ⟨501271, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_355 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 355) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 355) ^ 2 = p) :=
  ⟨⟨53, 504047, by norm_num, by norm_num, by norm_num⟩, ⟨504103, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_356 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 356) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 356) ^ 2 = p) :=
  ⟨⟨3, 506941, by norm_num, by norm_num, by norm_num⟩, ⟨506963, 19, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_357 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 357) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 357) ^ 2 = p) :=
  ⟨⟨13, 509783, by norm_num, by norm_num, by norm_num⟩, ⟨509801, 5, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_358 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 358) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 358) ^ 2 = p) :=
  ⟨⟨47, 512609, by norm_num, by norm_num, by norm_num⟩, ⟨512663, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_359 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 359) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 359) ^ 2 = p) :=
  ⟨⟨5, 515519, by norm_num, by norm_num, by norm_num⟩, ⟨515597, 73, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_360 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 360) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 360) ^ 2 = p) :=
  ⟨⟨11, 518389, by norm_num, by norm_num, by norm_num⟩, ⟨518411, 11, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_361 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 361) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 361) ^ 2 = p) :=
  ⟨⟨3, 521281, by norm_num, by norm_num, by norm_num⟩, ⟨521357, 73, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_362 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 362) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 362) ^ 2 = p) :=
  ⟨⟨5, 524171, by norm_num, by norm_num, by norm_num⟩, ⟨524189, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_363 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 363) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 363) ^ 2 = p) :=
  ⟨⟨5, 527071, by norm_num, by norm_num, by norm_num⟩, ⟨527081, 5, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_364 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 364) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 364) ^ 2 = p) :=
  ⟨⟨3, 529981, by norm_num, by norm_num, by norm_num⟩, ⟨529987, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_365 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 365) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 365) ^ 2 = p) :=
  ⟨⟨47, 532853, by norm_num, by norm_num, by norm_num⟩, ⟨532907, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_366 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 366) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 366) ^ 2 = p) :=
  ⟨⟨13, 535811, by norm_num, by norm_num, by norm_num⟩, ⟨535861, 37, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_367 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 367) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 367) ^ 2 = p) :=
  ⟨⟨5, 538751, by norm_num, by norm_num, by norm_num⟩, ⟨538763, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_368 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 368) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 368) ^ 2 = p) :=
  ⟨⟨3, 541693, by norm_num, by norm_num, by norm_num⟩, ⟨541699, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_369 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 369) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 369) ^ 2 = p) :=
  ⟨⟨13, 544631, by norm_num, by norm_num, by norm_num⟩, ⟨544651, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_370 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 370) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 370) ^ 2 = p) :=
  ⟨⟨17, 547583, by norm_num, by norm_num, by norm_num⟩, ⟨547619, 19, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_371 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 371) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 371) ^ 2 = p) :=
  ⟨⟨11, 550553, by norm_num, by norm_num, by norm_num⟩, ⟨550577, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_372 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 372) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 372) ^ 2 = p) :=
  ⟨⟨7, 553529, by norm_num, by norm_num, by norm_num⟩, ⟨553543, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_373 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 373) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 373) ^ 2 = p) :=
  ⟨⟨3, 556513, by norm_num, by norm_num, by norm_num⟩, ⟨556519, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_374 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 374) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 374) ^ 2 = p) :=
  ⟨⟨53, 559451, by norm_num, by norm_num, by norm_num⟩, ⟨559511, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_375 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 375) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 375) ^ 2 = p) :=
  ⟨⟨7, 562493, by norm_num, by norm_num, by norm_num⟩, ⟨562517, 17, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_376 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 376) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 376) ^ 2 = p) :=
  ⟨⟨41, 565463, by norm_num, by norm_num, by norm_num⟩, ⟨565507, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_377 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 377) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 377) ^ 2 = p) :=
  ⟨⟨23, 568493, by norm_num, by norm_num, by norm_num⟩, ⟨568523, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_378 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 378) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 378) ^ 2 = p) :=
  ⟨⟨5, 571531, by norm_num, by norm_num, by norm_num⟩, ⟨571541, 5, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_379 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 379) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 379) ^ 2 = p) :=
  ⟨⟨17, 574547, by norm_num, by norm_num, by norm_num⟩, ⟨574631, 67, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_380 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 380) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 380) ^ 2 = p) :=
  ⟨⟨11, 577589, by norm_num, by norm_num, by norm_num⟩, ⟨577613, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_381 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 381) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 381) ^ 2 = p) :=
  ⟨⟨5, 580639, by norm_num, by norm_num, by norm_num⟩, ⟨580663, 19, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_382 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 382) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 382) ^ 2 = p) :=
  ⟨⟨23, 583673, by norm_num, by norm_num, by norm_num⟩, ⟨583727, 31, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_383 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 383) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 383) ^ 2 = p) :=
  ⟨⟨89, 586667, by norm_num, by norm_num, by norm_num⟩, ⟨586769, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_384 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 384) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 384) ^ 2 = p) :=
  ⟨⟨13, 589811, by norm_num, by norm_num, by norm_num⟩, ⟨589829, 5, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_385 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 385) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 385) ^ 2 = p) :=
  ⟨⟨3, 592897, by norm_num, by norm_num, by norm_num⟩, ⟨592903, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_386 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 386) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 386) ^ 2 = p) :=
  ⟨⟨3, 595981, by norm_num, by norm_num, by norm_num⟩, ⟨596021, 37, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_387 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 387) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 387) ^ 2 = p) :=
  ⟨⟨7, 599069, by norm_num, by norm_num, by norm_num⟩, ⟨599087, 11, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_388 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 388) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 388) ^ 2 = p) :=
  ⟨⟨23, 602153, by norm_num, by norm_num, by norm_num⟩, ⟨602179, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_389 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 389) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 389) ^ 2 = p) :=
  ⟨⟨23, 605261, by norm_num, by norm_num, by norm_num⟩, ⟨605393, 109, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_390 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 390) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 390) ^ 2 = p) :=
  ⟨⟨7, 608393, by norm_num, by norm_num, by norm_num⟩, ⟨608411, 11, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_391 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 391) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 391) ^ 2 = p) :=
  ⟨⟨41, 611483, by norm_num, by norm_num, by norm_num⟩, ⟨611531, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_392 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 392) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 392) ^ 2 = p) :=
  ⟨⟨17, 614639, by norm_num, by norm_num, by norm_num⟩, ⟨614659, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_393 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 393) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 393) ^ 2 = p) :=
  ⟨⟨5, 617791, by norm_num, by norm_num, by norm_num⟩, ⟨617801, 5, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_394 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 394) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 394) ^ 2 = p) :=
  ⟨⟨11, 620933, by norm_num, by norm_num, by norm_num⟩, ⟨620947, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_395 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 395) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 395) ^ 2 = p) :=
  ⟨⟨3, 624097, by norm_num, by norm_num, by norm_num⟩, ⟨624119, 19, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_396 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 396) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 396) ^ 2 = p) :=
  ⟨⟨7, 627257, by norm_num, by norm_num, by norm_num⟩, ⟨627269, 5, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_397 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 397) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 397) ^ 2 = p) :=
  ⟨⟨3, 630433, by norm_num, by norm_num, by norm_num⟩, ⟨630467, 31, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_398 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 398) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 398) ^ 2 = p) :=
  ⟨⟨3, 633613, by norm_num, by norm_num, by norm_num⟩, ⟨633623, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_399 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 399) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 399) ^ 2 = p) :=
  ⟨⟨23, 636781, by norm_num, by norm_num, by norm_num⟩, ⟨636809, 5, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_400 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 400) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 400) ^ 2 = p) :=
  ⟨⟨3, 639997, by norm_num, by norm_num, by norm_num⟩, ⟨640007, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_401 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 401) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 401) ^ 2 = p) :=
  ⟨⟨5, 643199, by norm_num, by norm_num, by norm_num⟩, ⟨643217, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_402 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 402) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 402) ^ 2 = p) :=
  ⟨⟨5, 646411, by norm_num, by norm_num, by norm_num⟩, ⟨646421, 5, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_403 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 403) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 403) ^ 2 = p) :=
  ⟨⟨3, 649633, by norm_num, by norm_num, by norm_num⟩, ⟨649639, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_404 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 404) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 404) ^ 2 = p) :=
  ⟨⟨11, 652853, by norm_num, by norm_num, by norm_num⟩, ⟨652871, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_405 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 405) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 405) ^ 2 = p) :=
  ⟨⟨23, 656077, by norm_num, by norm_num, by norm_num⟩, ⟨656113, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_406 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 406) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 406) ^ 2 = p) :=
  ⟨⟨11, 659333, by norm_num, by norm_num, by norm_num⟩, ⟨659423, 79, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_407 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 407) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 407) ^ 2 = p) :=
  ⟨⟨5, 662591, by norm_num, by norm_num, by norm_num⟩, ⟨662639, 43, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_408 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 408) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 408) ^ 2 = p) :=
  ⟨⟨13, 665843, by norm_num, by norm_num, by norm_num⟩, ⟨665897, 41, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_409 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 409) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 409) ^ 2 = p) :=
  ⟨⟨3, 669121, by norm_num, by norm_num, by norm_num⟩, ⟨669127, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_410 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 410) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 410) ^ 2 = p) :=
  ⟨⟨23, 672377, by norm_num, by norm_num, by norm_num⟩, ⟨672443, 43, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_411 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 411) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 411) ^ 2 = p) :=
  ⟨⟨41, 675643, by norm_num, by norm_num, by norm_num⟩, ⟨675713, 29, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_412 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 412) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 412) ^ 2 = p) :=
  ⟨⟨5, 678971, by norm_num, by norm_num, by norm_num⟩, ⟨678989, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_413 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 413) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 413) ^ 2 = p) :=
  ⟨⟨17, 682259, by norm_num, by norm_num, by norm_num⟩, ⟨682289, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_414 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 414) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 414) ^ 2 = p) :=
  ⟨⟨37, 685547, by norm_num, by norm_num, by norm_num⟩, ⟨685591, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_415 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 415) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 415) ^ 2 = p) :=
  ⟨⟨11, 688889, by norm_num, by norm_num, by norm_num⟩, ⟨688907, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_416 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 416) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 416) ^ 2 = p) :=
  ⟨⟨3, 692221, by norm_num, by norm_num, by norm_num⟩, ⟨692297, 73, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_417 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 417) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 417) ^ 2 = p) :=
  ⟨⟨47, 695509, by norm_num, by norm_num, by norm_num⟩, ⟨695561, 5, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_418 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 418) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 418) ^ 2 = p) :=
  ⟨⟨5, 698891, by norm_num, by norm_num, by norm_num⟩, ⟨698899, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_419 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 419) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 419) ^ 2 = p) :=
  ⟨⟨5, 702239, by norm_num, by norm_num, by norm_num⟩, ⟨702257, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_420 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 420) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 420) ^ 2 = p) :=
  ⟨⟨41, 705559, by norm_num, by norm_num, by norm_num⟩, ⟨705613, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_421 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 421) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 421) ^ 2 = p) :=
  ⟨⟨5, 708959, by norm_num, by norm_num, by norm_num⟩, ⟨709043, 79, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_422 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 422) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 422) ^ 2 = p) :=
  ⟨⟨5, 712331, by norm_num, by norm_num, by norm_num⟩, ⟨712339, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_423 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 423) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 423) ^ 2 = p) :=
  ⟨⟨17, 715699, by norm_num, by norm_num, by norm_num⟩, ⟨715727, 11, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_424 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 424) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 424) ^ 2 = p) :=
  ⟨⟨3, 719101, by norm_num, by norm_num, by norm_num⟩, ⟨719177, 73, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_425 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 425) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 425) ^ 2 = p) :=
  ⟨⟨11, 722489, by norm_num, by norm_num, by norm_num⟩, ⟨722537, 37, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_426 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 426) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 426) ^ 2 = p) :=
  ⟨⟨7, 725897, by norm_num, by norm_num, by norm_num⟩, ⟨725909, 5, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_427 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 427) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 427) ^ 2 = p) :=
  ⟨⟨23, 729293, by norm_num, by norm_num, by norm_num⟩, ⟨729329, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_428 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 428) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 428) ^ 2 = p) :=
  ⟨⟨5, 732731, by norm_num, by norm_num, by norm_num⟩, ⟨732749, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_429 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 429) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 429) ^ 2 = p) :=
  ⟨⟨5, 736159, by norm_num, by norm_num, by norm_num⟩, ⟨736181, 17, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_430 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 430) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 430) ^ 2 = p) :=
  ⟨⟨47, 739553, by norm_num, by norm_num, by norm_num⟩, ⟨739603, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_431 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 431) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 431) ^ 2 = p) :=
  ⟨⟨17, 743027, by norm_num, by norm_num, by norm_num⟩, ⟨743047, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_432 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 432) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 432) ^ 2 = p) :=
  ⟨⟨13, 746483, by norm_num, by norm_num, by norm_num⟩, ⟨746503, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_433 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 433) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 433) ^ 2 = p) :=
  ⟨⟨17, 749939, by norm_num, by norm_num, by norm_num⟩, ⟨749993, 37, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_434 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 434) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 434) ^ 2 = p) :=
  ⟨⟨3, 753421, by norm_num, by norm_num, by norm_num⟩, ⟨753427, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_435 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 435) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 435) ^ 2 = p) :=
  ⟨⟨13, 756887, by norm_num, by norm_num, by norm_num⟩, ⟨756919, 19, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_436 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 436) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 436) ^ 2 = p) :=
  ⟨⟨11, 760373, by norm_num, by norm_num, by norm_num⟩, ⟨760457, 73, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_437 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 437) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 437) ^ 2 = p) :=
  ⟨⟨17, 763859, by norm_num, by norm_num, by norm_num⟩, ⟨763879, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_438 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 438) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 438) ^ 2 = p) :=
  ⟨⟨17, 767359, by norm_num, by norm_num, by norm_num⟩, ⟨767381, 5, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_439 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 439) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 439) ^ 2 = p) :=
  ⟨⟨3, 770881, by norm_num, by norm_num, by norm_num⟩, ⟨770897, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_440 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 440) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 440) ^ 2 = p) :=
  ⟨⟨23, 774377, by norm_num, by norm_num, by norm_num⟩, ⟨774467, 67, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_441 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 441) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 441) ^ 2 = p) :=
  ⟨⟨5, 777919, by norm_num, by norm_num, by norm_num⟩, ⟨777977, 53, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_442 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 442) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 442) ^ 2 = p) :=
  ⟨⟨3, 781453, by norm_num, by norm_num, by norm_num⟩, ⟨781493, 37, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_443 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 443) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 443) ^ 2 = p) :=
  ⟨⟨83, 784913, by norm_num, by norm_num, by norm_num⟩, ⟨785003, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_444 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 444) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 444) ^ 2 = p) :=
  ⟨⟨7, 788537, by norm_num, by norm_num, by norm_num⟩, ⟨788549, 5, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_445 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 445) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 445) ^ 2 = p) :=
  ⟨⟨59, 792041, by norm_num, by norm_num, by norm_num⟩, ⟨792107, 7, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_446 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 446) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 446) ^ 2 = p) :=
  ⟨⟨3, 795661, by norm_num, by norm_num, by norm_num⟩, ⟨795667, 3, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_447 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 447) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 447) ^ 2 = p) :=
  ⟨⟨13, 799223, by norm_num, by norm_num, by norm_num⟩, ⟨799259, 23, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_448 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 448) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 448) ^ 2 = p) :=
  ⟨⟨5, 802811, by norm_num, by norm_num, by norm_num⟩, ⟨802829, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_449 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 449) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 449) ^ 2 = p) :=
  ⟨⟨23, 806381, by norm_num, by norm_num, by norm_num⟩, ⟨806447, 43, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_450 : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * 450) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * 450) ^ 2 = p) :=
  ⟨⟨7, 809993, by norm_num, by norm_num, by norm_num⟩, ⟨810013, 13, by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_block_301_320 (m : ℕ) (hlo : 301 ≤ m) (hhi : m ≤ 320) :
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * m) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * m) ^ 2 = p) := by
  interval_cases m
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
private theorem exists_block_321_340 (m : ℕ) (hlo : 321 ≤ m) (hhi : m ≤ 340) :
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * m) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * m) ^ 2 = p) := by
  interval_cases m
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
private theorem exists_block_341_360 (m : ℕ) (hlo : 341 ≤ m) (hhi : m ≤ 360) :
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * m) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * m) ^ 2 = p) := by
  interval_cases m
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
private theorem exists_block_361_380 (m : ℕ) (hlo : 361 ≤ m) (hhi : m ≤ 380) :
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * m) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * m) ^ 2 = p) := by
  interval_cases m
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
private theorem exists_block_381_400 (m : ℕ) (hlo : 381 ≤ m) (hhi : m ≤ 400) :
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * m) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * m) ^ 2 = p) := by
  interval_cases m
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
private theorem exists_block_401_420 (m : ℕ) (hlo : 401 ≤ m) (hhi : m ≤ 420) :
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * m) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * m) ^ 2 = p) := by
  interval_cases m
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
private theorem exists_block_421_440 (m : ℕ) (hlo : 421 ≤ m) (hhi : m ≤ 440) :
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * m) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * m) ^ 2 = p) := by
  interval_cases m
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
private theorem exists_block_441_450 (m : ℕ) (hlo : 441 ≤ m) (hhi : m ≤ 450) :
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * m) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * m) ^ 2 = p) := by
  interval_cases m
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

private theorem exists_of_range (m : ℕ) (hn : 300 < m) (hN : m ≤ 450) :
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * m) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * m) ^ 2 = p) := by
  rcases Nat.lt_or_ge m 321 with h321 | h321
  · exact exists_block_301_320 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h321)
  rcases Nat.lt_or_ge m 341 with h341 | h341
  · exact exists_block_321_340 m h321 (Nat.lt_succ_iff.mp h341)
  rcases Nat.lt_or_ge m 361 with h361 | h361
  · exact exists_block_341_360 m h341 (Nat.lt_succ_iff.mp h361)
  rcases Nat.lt_or_ge m 381 with h381 | h381
  · exact exists_block_361_380 m h361 (Nat.lt_succ_iff.mp h381)
  rcases Nat.lt_or_ge m 401 with h401 | h401
  · exact exists_block_381_400 m h381 (Nat.lt_succ_iff.mp h401)
  rcases Nat.lt_or_ge m 421 with h421 | h421
  · exact exists_block_401_420 m h401 (Nat.lt_succ_iff.mp h421)
  rcases Nat.lt_or_ge m 441 with h441 | h441
  · exact exists_block_421_440 m h421 (Nat.lt_succ_iff.mp h441)
  exact exists_block_441_450 m h441 hN

def H1 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 450 → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * m) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * m) ^ 2 = p)

def H2 : Prop :=
  ∀ m : ℕ, 450 < m → 0 < m → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * m) ^ 2) ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * m) ^ 2 = p)

theorem H1_holds : H1 := by
  intro m hn hN
  exact exists_of_range m hn hN

theorem main : H1 → H2 → OMA.R_oeis_a106575_R1_H2_R1.H2 := by
  intro h1 h2 m hl hx0
  rcases Nat.lt_or_ge 450 m with h | h
  · exact h2 m h hx0
  · exact h1 m hl h

end OMA.R_oeis_a106575_R1_H2_R1_H2_R1
