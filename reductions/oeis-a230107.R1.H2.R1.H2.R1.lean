import OMAReductions.R_oeis_a230107_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230107.R1.H2.R1 at n = 450 (cases in [301, 450]). -/

namespace OMA.R_oeis_a230107_R1_H2_R1_H2_R1

open OMA.S_oeis_a230107

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_301 (hr : 301 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 301)) :
    ∃ m : ℕ, 0 < m ∧ m < 301 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 301 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_302 (hr : 302 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 302)) :
    ∃ m : ℕ, 0 < m ∧ m < 302 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 302 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_303 (hr : 303 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 303)) :
    ∃ m : ℕ, 0 < m ∧ m < 303 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 303 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_304 (hr : 304 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 304)) :
    ∃ m : ℕ, 0 < m ∧ m < 304 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 304 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_305 (hr : 305 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 305)) :
    ∃ m : ℕ, 0 < m ∧ m < 305 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 305 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_306 (hr : 306 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 306)) :
    ∃ m : ℕ, 0 < m ∧ m < 306 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 306 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_307 (hr : 307 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 307)) :
    ∃ m : ℕ, 0 < m ∧ m < 307 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 307 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_308 (hr : 308 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 308)) :
    ∃ m : ℕ, 0 < m ∧ m < 308 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 308 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_309 (hr : 309 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 309)) :
    ∃ m : ℕ, 0 < m ∧ m < 309 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 309 = step^[j] m :=
  absurd (show step 294 = 309 by decide) (hs 294)
private theorem exists_310 (hr : 310 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 310)) :
    ∃ m : ℕ, 0 < m ∧ m < 310 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 310 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_311 (hr : 311 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 311)) :
    ∃ m : ℕ, 0 < m ∧ m < 311 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 311 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_312 (hr : 312 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 312)) :
    ∃ m : ℕ, 0 < m ∧ m < 312 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 312 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_313 (hr : 313 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 313)) :
    ∃ m : ℕ, 0 < m ∧ m < 313 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 313 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_314 (hr : 314 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 314)) :
    ∃ m : ℕ, 0 < m ∧ m < 314 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 314 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_315 (hr : 315 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 315)) :
    ∃ m : ℕ, 0 < m ∧ m < 315 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 315 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_316 (hr : 316 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 316)) :
    ∃ m : ℕ, 0 < m ∧ m < 316 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 316 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_317 (hr : 317 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 317)) :
    ∃ m : ℕ, 0 < m ∧ m < 317 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 317 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_318 (hr : 318 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 318)) :
    ∃ m : ℕ, 0 < m ∧ m < 318 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 318 = step^[j] m :=
  absurd (show step 312 = 318 by decide) (hs 312)
private theorem exists_319 (hr : 319 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 319)) :
    ∃ m : ℕ, 0 < m ∧ m < 319 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 319 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_320 (hr : 320 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 320)) :
    ∃ m : ℕ, 0 < m ∧ m < 320 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 320 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_321 (hr : 321 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 321)) :
    ∃ m : ℕ, 0 < m ∧ m < 321 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 321 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_322 (hr : 322 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 322)) :
    ∃ m : ℕ, 0 < m ∧ m < 322 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 322 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_323 (hr : 323 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 323)) :
    ∃ m : ℕ, 0 < m ∧ m < 323 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 323 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_324 (hr : 324 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 324)) :
    ∃ m : ℕ, 0 < m ∧ m < 324 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 324 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_325 (hr : 325 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 325)) :
    ∃ m : ℕ, 0 < m ∧ m < 325 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 325 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_326 (hr : 326 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 326)) :
    ∃ m : ℕ, 0 < m ∧ m < 326 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 326 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_327 (hr : 327 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 327)) :
    ∃ m : ℕ, 0 < m ∧ m < 327 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 327 = step^[j] m :=
  absurd (show step 321 = 327 by decide) (hs 321)
private theorem exists_328 (hr : 328 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 328)) :
    ∃ m : ℕ, 0 < m ∧ m < 328 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 328 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_329 (hr : 329 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 329)) :
    ∃ m : ℕ, 0 < m ∧ m < 329 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 329 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_330 (hr : 330 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 330)) :
    ∃ m : ℕ, 0 < m ∧ m < 330 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 330 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_331 (hr : 331 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 331)) :
    ∃ m : ℕ, 0 < m ∧ m < 331 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 331 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_332 (hr : 332 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 332)) :
    ∃ m : ℕ, 0 < m ∧ m < 332 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 332 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_333 (hr : 333 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 333)) :
    ∃ m : ℕ, 0 < m ∧ m < 333 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 333 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_334 (hr : 334 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 334)) :
    ∃ m : ℕ, 0 < m ∧ m < 334 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 334 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_335 (hr : 335 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 335)) :
    ∃ m : ℕ, 0 < m ∧ m < 335 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 335 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_336 (hr : 336 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 336)) :
    ∃ m : ℕ, 0 < m ∧ m < 336 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 336 = step^[j] m :=
  absurd (show step 330 = 336 by decide) (hs 330)
private theorem exists_337 (hr : 337 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 337)) :
    ∃ m : ℕ, 0 < m ∧ m < 337 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 337 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_338 (hr : 338 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 338)) :
    ∃ m : ℕ, 0 < m ∧ m < 338 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 338 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_339 (hr : 339 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 339)) :
    ∃ m : ℕ, 0 < m ∧ m < 339 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 339 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_340 (hr : 340 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 340)) :
    ∃ m : ℕ, 0 < m ∧ m < 340 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 340 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_341 (hr : 341 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 341)) :
    ∃ m : ℕ, 0 < m ∧ m < 341 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 341 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_342 (hr : 342 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 342)) :
    ∃ m : ℕ, 0 < m ∧ m < 342 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 342 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_343 (hr : 343 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 343)) :
    ∃ m : ℕ, 0 < m ∧ m < 343 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 343 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_344 (hr : 344 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 344)) :
    ∃ m : ℕ, 0 < m ∧ m < 344 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 344 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_345 (hr : 345 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 345)) :
    ∃ m : ℕ, 0 < m ∧ m < 345 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 345 = step^[j] m :=
  by
  refine ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, 5, 45, ?_⟩
  exact ((by decide : step^[5] 345 = 420)).trans ((step_trans (step_trans (by decide : step^[15] 3 = 114) (by decide : step^[15] 114 = 237)) (by decide : step^[15] 237 = 420))).symm
private theorem exists_346 (hr : 346 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 346)) :
    ∃ m : ℕ, 0 < m ∧ m < 346 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 346 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_347 (hr : 347 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 347)) :
    ∃ m : ℕ, 0 < m ∧ m < 347 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 347 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_348 (hr : 348 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 348)) :
    ∃ m : ℕ, 0 < m ∧ m < 348 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 348 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_349 (hr : 349 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 349)) :
    ∃ m : ℕ, 0 < m ∧ m < 349 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 349 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_350 (hr : 350 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 350)) :
    ∃ m : ℕ, 0 < m ∧ m < 350 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 350 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_351 (hr : 351 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 351)) :
    ∃ m : ℕ, 0 < m ∧ m < 351 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 351 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_352 (hr : 352 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 352)) :
    ∃ m : ℕ, 0 < m ∧ m < 352 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 352 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_353 (hr : 353 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 353)) :
    ∃ m : ℕ, 0 < m ∧ m < 353 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 353 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_354 (hr : 354 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 354)) :
    ∃ m : ℕ, 0 < m ∧ m < 354 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 354 = step^[j] m :=
  absurd (show step 339 = 354 by decide) (hs 339)
private theorem exists_355 (hr : 355 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 355)) :
    ∃ m : ℕ, 0 < m ∧ m < 355 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 355 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_356 (hr : 356 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 356)) :
    ∃ m : ℕ, 0 < m ∧ m < 356 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 356 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_357 (hr : 357 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 357)) :
    ∃ m : ℕ, 0 < m ∧ m < 357 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 357 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_358 (hr : 358 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 358)) :
    ∃ m : ℕ, 0 < m ∧ m < 358 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 358 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_359 (hr : 359 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 359)) :
    ∃ m : ℕ, 0 < m ∧ m < 359 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 359 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_360 (hr : 360 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 360)) :
    ∃ m : ℕ, 0 < m ∧ m < 360 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 360 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_361 (hr : 361 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 361)) :
    ∃ m : ℕ, 0 < m ∧ m < 361 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 361 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_362 (hr : 362 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 362)) :
    ∃ m : ℕ, 0 < m ∧ m < 362 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 362 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_363 (hr : 363 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 363)) :
    ∃ m : ℕ, 0 < m ∧ m < 363 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 363 = step^[j] m :=
  absurd (show step 348 = 363 by decide) (hs 348)
private theorem exists_364 (hr : 364 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 364)) :
    ∃ m : ℕ, 0 < m ∧ m < 364 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 364 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_365 (hr : 365 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 365)) :
    ∃ m : ℕ, 0 < m ∧ m < 365 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 365 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_366 (hr : 366 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 366)) :
    ∃ m : ℕ, 0 < m ∧ m < 366 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 366 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_367 (hr : 367 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 367)) :
    ∃ m : ℕ, 0 < m ∧ m < 367 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 367 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_368 (hr : 368 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 368)) :
    ∃ m : ℕ, 0 < m ∧ m < 368 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 368 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_369 (hr : 369 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 369)) :
    ∃ m : ℕ, 0 < m ∧ m < 369 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 369 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_370 (hr : 370 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 370)) :
    ∃ m : ℕ, 0 < m ∧ m < 370 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 370 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_371 (hr : 371 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 371)) :
    ∃ m : ℕ, 0 < m ∧ m < 371 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 371 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_372 (hr : 372 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 372)) :
    ∃ m : ℕ, 0 < m ∧ m < 372 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 372 = step^[j] m :=
  absurd (show step 357 = 372 by decide) (hs 357)
private theorem exists_373 (hr : 373 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 373)) :
    ∃ m : ℕ, 0 < m ∧ m < 373 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 373 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_374 (hr : 374 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 374)) :
    ∃ m : ℕ, 0 < m ∧ m < 374 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 374 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_375 (hr : 375 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 375)) :
    ∃ m : ℕ, 0 < m ∧ m < 375 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 375 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_376 (hr : 376 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 376)) :
    ∃ m : ℕ, 0 < m ∧ m < 376 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 376 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_377 (hr : 377 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 377)) :
    ∃ m : ℕ, 0 < m ∧ m < 377 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 377 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_378 (hr : 378 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 378)) :
    ∃ m : ℕ, 0 < m ∧ m < 378 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 378 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_379 (hr : 379 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 379)) :
    ∃ m : ℕ, 0 < m ∧ m < 379 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 379 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_380 (hr : 380 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 380)) :
    ∃ m : ℕ, 0 < m ∧ m < 380 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 380 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_381 (hr : 381 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 381)) :
    ∃ m : ℕ, 0 < m ∧ m < 381 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 381 = step^[j] m :=
  absurd (show step 366 = 381 by decide) (hs 366)
private theorem exists_382 (hr : 382 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 382)) :
    ∃ m : ℕ, 0 < m ∧ m < 382 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 382 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_383 (hr : 383 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 383)) :
    ∃ m : ℕ, 0 < m ∧ m < 383 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 383 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_384 (hr : 384 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 384)) :
    ∃ m : ℕ, 0 < m ∧ m < 384 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 384 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_385 (hr : 385 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 385)) :
    ∃ m : ℕ, 0 < m ∧ m < 385 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 385 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_386 (hr : 386 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 386)) :
    ∃ m : ℕ, 0 < m ∧ m < 386 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 386 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_387 (hr : 387 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 387)) :
    ∃ m : ℕ, 0 < m ∧ m < 387 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 387 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_388 (hr : 388 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 388)) :
    ∃ m : ℕ, 0 < m ∧ m < 388 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 388 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_389 (hr : 389 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 389)) :
    ∃ m : ℕ, 0 < m ∧ m < 389 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 389 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_390 (hr : 390 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 390)) :
    ∃ m : ℕ, 0 < m ∧ m < 390 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 390 = step^[j] m :=
  absurd (show step 375 = 390 by decide) (hs 375)
private theorem exists_391 (hr : 391 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 391)) :
    ∃ m : ℕ, 0 < m ∧ m < 391 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 391 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_392 (hr : 392 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 392)) :
    ∃ m : ℕ, 0 < m ∧ m < 392 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 392 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_393 (hr : 393 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 393)) :
    ∃ m : ℕ, 0 < m ∧ m < 393 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 393 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_394 (hr : 394 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 394)) :
    ∃ m : ℕ, 0 < m ∧ m < 394 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 394 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_395 (hr : 395 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 395)) :
    ∃ m : ℕ, 0 < m ∧ m < 395 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 395 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_396 (hr : 396 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 396)) :
    ∃ m : ℕ, 0 < m ∧ m < 396 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 396 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_397 (hr : 397 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 397)) :
    ∃ m : ℕ, 0 < m ∧ m < 397 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 397 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_398 (hr : 398 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 398)) :
    ∃ m : ℕ, 0 < m ∧ m < 398 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 398 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_399 (hr : 399 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 399)) :
    ∃ m : ℕ, 0 < m ∧ m < 399 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 399 = step^[j] m :=
  absurd (show step 384 = 399 by decide) (hs 384)
private theorem exists_400 (hr : 400 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 400)) :
    ∃ m : ℕ, 0 < m ∧ m < 400 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 400 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_401 (hr : 401 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 401)) :
    ∃ m : ℕ, 0 < m ∧ m < 401 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 401 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_402 (hr : 402 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 402)) :
    ∃ m : ℕ, 0 < m ∧ m < 402 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 402 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_403 (hr : 403 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 403)) :
    ∃ m : ℕ, 0 < m ∧ m < 403 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 403 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_404 (hr : 404 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 404)) :
    ∃ m : ℕ, 0 < m ∧ m < 404 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 404 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_405 (hr : 405 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 405)) :
    ∃ m : ℕ, 0 < m ∧ m < 405 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 405 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_406 (hr : 406 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 406)) :
    ∃ m : ℕ, 0 < m ∧ m < 406 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 406 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_407 (hr : 407 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 407)) :
    ∃ m : ℕ, 0 < m ∧ m < 407 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 407 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_408 (hr : 408 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 408)) :
    ∃ m : ℕ, 0 < m ∧ m < 408 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 408 = step^[j] m :=
  absurd (show step 393 = 408 by decide) (hs 393)
private theorem exists_409 (hr : 409 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 409)) :
    ∃ m : ℕ, 0 < m ∧ m < 409 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 409 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_410 (hr : 410 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 410)) :
    ∃ m : ℕ, 0 < m ∧ m < 410 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 410 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_411 (hr : 411 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 411)) :
    ∃ m : ℕ, 0 < m ∧ m < 411 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 411 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_412 (hr : 412 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 412)) :
    ∃ m : ℕ, 0 < m ∧ m < 412 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 412 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_413 (hr : 413 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 413)) :
    ∃ m : ℕ, 0 < m ∧ m < 413 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 413 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_414 (hr : 414 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 414)) :
    ∃ m : ℕ, 0 < m ∧ m < 414 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 414 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_415 (hr : 415 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 415)) :
    ∃ m : ℕ, 0 < m ∧ m < 415 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 415 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_416 (hr : 416 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 416)) :
    ∃ m : ℕ, 0 < m ∧ m < 416 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 416 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_417 (hr : 417 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 417)) :
    ∃ m : ℕ, 0 < m ∧ m < 417 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 417 = step^[j] m :=
  absurd (show step 411 = 417 by decide) (hs 411)
private theorem exists_418 (hr : 418 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 418)) :
    ∃ m : ℕ, 0 < m ∧ m < 418 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 418 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_419 (hr : 419 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 419)) :
    ∃ m : ℕ, 0 < m ∧ m < 419 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 419 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_420 (hr : 420 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 420)) :
    ∃ m : ℕ, 0 < m ∧ m < 420 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 420 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_421 (hr : 421 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 421)) :
    ∃ m : ℕ, 0 < m ∧ m < 421 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 421 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_422 (hr : 422 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 422)) :
    ∃ m : ℕ, 0 < m ∧ m < 422 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 422 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_423 (hr : 423 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 423)) :
    ∃ m : ℕ, 0 < m ∧ m < 423 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 423 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_424 (hr : 424 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 424)) :
    ∃ m : ℕ, 0 < m ∧ m < 424 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 424 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_425 (hr : 425 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 425)) :
    ∃ m : ℕ, 0 < m ∧ m < 425 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 425 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_426 (hr : 426 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 426)) :
    ∃ m : ℕ, 0 < m ∧ m < 426 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 426 = step^[j] m :=
  absurd (show step 420 = 426 by decide) (hs 420)
private theorem exists_427 (hr : 427 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 427)) :
    ∃ m : ℕ, 0 < m ∧ m < 427 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 427 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_428 (hr : 428 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 428)) :
    ∃ m : ℕ, 0 < m ∧ m < 428 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 428 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_429 (hr : 429 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 429)) :
    ∃ m : ℕ, 0 < m ∧ m < 429 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 429 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_430 (hr : 430 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 430)) :
    ∃ m : ℕ, 0 < m ∧ m < 430 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 430 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_431 (hr : 431 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 431)) :
    ∃ m : ℕ, 0 < m ∧ m < 431 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 431 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_432 (hr : 432 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 432)) :
    ∃ m : ℕ, 0 < m ∧ m < 432 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 432 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_433 (hr : 433 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 433)) :
    ∃ m : ℕ, 0 < m ∧ m < 433 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 433 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_434 (hr : 434 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 434)) :
    ∃ m : ℕ, 0 < m ∧ m < 434 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 434 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_435 (hr : 435 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 435)) :
    ∃ m : ℕ, 0 < m ∧ m < 435 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 435 = step^[j] m :=
  by
  refine ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, 20, 66, ?_⟩
  exact ((step_trans (by decide : step^[15] 435 = 645) (by decide : step^[5] 645 = 723))).trans ((step_trans (step_trans (step_trans (by decide : step^[15] 3 = 114) (by decide : step^[15] 114 = 237)) (step_trans (by decide : step^[15] 237 = 420) (by decide : step^[15] 420 = 624))) (by decide : step^[6] 624 = 723))).symm
private theorem exists_436 (hr : 436 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 436)) :
    ∃ m : ℕ, 0 < m ∧ m < 436 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 436 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_437 (hr : 437 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 437)) :
    ∃ m : ℕ, 0 < m ∧ m < 437 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 437 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_438 (hr : 438 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 438)) :
    ∃ m : ℕ, 0 < m ∧ m < 438 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 438 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_439 (hr : 439 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 439)) :
    ∃ m : ℕ, 0 < m ∧ m < 439 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 439 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_440 (hr : 440 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 440)) :
    ∃ m : ℕ, 0 < m ∧ m < 440 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 440 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_441 (hr : 441 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 441)) :
    ∃ m : ℕ, 0 < m ∧ m < 441 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 441 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_442 (hr : 442 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 442)) :
    ∃ m : ℕ, 0 < m ∧ m < 442 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 442 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_443 (hr : 443 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 443)) :
    ∃ m : ℕ, 0 < m ∧ m < 443 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 443 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_444 (hr : 444 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 444)) :
    ∃ m : ℕ, 0 < m ∧ m < 444 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 444 = step^[j] m :=
  absurd (show step 429 = 444 by decide) (hs 429)
private theorem exists_445 (hr : 445 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 445)) :
    ∃ m : ℕ, 0 < m ∧ m < 445 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 445 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_446 (hr : 446 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 446)) :
    ∃ m : ℕ, 0 < m ∧ m < 446 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 446 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_447 (hr : 447 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 447)) :
    ∃ m : ℕ, 0 < m ∧ m < 447 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 447 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_448 (hr : 448 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 448)) :
    ∃ m : ℕ, 0 < m ∧ m < 448 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 448 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_449 (hr : 449 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 449)) :
    ∃ m : ℕ, 0 < m ∧ m < 449 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 449 = step^[j] m :=
  absurd hr (by decide)
private theorem exists_450 (hr : 450 % 9 = 3) (hs : (∀ y : ℕ, step y ≠ 450)) :
    ∃ m : ℕ, 0 < m ∧ m < 450 ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] 450 = step^[j] m :=
  absurd hr (by decide)

private theorem block_301_325 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 325) (h0 : n % 9 = 3) (h1 : (∀ y : ℕ, step y ≠ n)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_301 h0 h1
  · exact exists_302 h0 h1
  · exact exists_303 h0 h1
  · exact exists_304 h0 h1
  · exact exists_305 h0 h1
  · exact exists_306 h0 h1
  · exact exists_307 h0 h1
  · exact exists_308 h0 h1
  · exact exists_309 h0 h1
  · exact exists_310 h0 h1
  · exact exists_311 h0 h1
  · exact exists_312 h0 h1
  · exact exists_313 h0 h1
  · exact exists_314 h0 h1
  · exact exists_315 h0 h1
  · exact exists_316 h0 h1
  · exact exists_317 h0 h1
  · exact exists_318 h0 h1
  · exact exists_319 h0 h1
  · exact exists_320 h0 h1
  · exact exists_321 h0 h1
  · exact exists_322 h0 h1
  · exact exists_323 h0 h1
  · exact exists_324 h0 h1
  · exact exists_325 h0 h1
private theorem block_326_350 (n : ℕ) (hlo : 326 ≤ n) (hhi : n ≤ 350) (h0 : n % 9 = 3) (h1 : (∀ y : ℕ, step y ≠ n)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_326 h0 h1
  · exact exists_327 h0 h1
  · exact exists_328 h0 h1
  · exact exists_329 h0 h1
  · exact exists_330 h0 h1
  · exact exists_331 h0 h1
  · exact exists_332 h0 h1
  · exact exists_333 h0 h1
  · exact exists_334 h0 h1
  · exact exists_335 h0 h1
  · exact exists_336 h0 h1
  · exact exists_337 h0 h1
  · exact exists_338 h0 h1
  · exact exists_339 h0 h1
  · exact exists_340 h0 h1
  · exact exists_341 h0 h1
  · exact exists_342 h0 h1
  · exact exists_343 h0 h1
  · exact exists_344 h0 h1
  · exact exists_345 h0 h1
  · exact exists_346 h0 h1
  · exact exists_347 h0 h1
  · exact exists_348 h0 h1
  · exact exists_349 h0 h1
  · exact exists_350 h0 h1
private theorem block_351_375 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 375) (h0 : n % 9 = 3) (h1 : (∀ y : ℕ, step y ≠ n)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_351 h0 h1
  · exact exists_352 h0 h1
  · exact exists_353 h0 h1
  · exact exists_354 h0 h1
  · exact exists_355 h0 h1
  · exact exists_356 h0 h1
  · exact exists_357 h0 h1
  · exact exists_358 h0 h1
  · exact exists_359 h0 h1
  · exact exists_360 h0 h1
  · exact exists_361 h0 h1
  · exact exists_362 h0 h1
  · exact exists_363 h0 h1
  · exact exists_364 h0 h1
  · exact exists_365 h0 h1
  · exact exists_366 h0 h1
  · exact exists_367 h0 h1
  · exact exists_368 h0 h1
  · exact exists_369 h0 h1
  · exact exists_370 h0 h1
  · exact exists_371 h0 h1
  · exact exists_372 h0 h1
  · exact exists_373 h0 h1
  · exact exists_374 h0 h1
  · exact exists_375 h0 h1
private theorem block_376_400 (n : ℕ) (hlo : 376 ≤ n) (hhi : n ≤ 400) (h0 : n % 9 = 3) (h1 : (∀ y : ℕ, step y ≠ n)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_376 h0 h1
  · exact exists_377 h0 h1
  · exact exists_378 h0 h1
  · exact exists_379 h0 h1
  · exact exists_380 h0 h1
  · exact exists_381 h0 h1
  · exact exists_382 h0 h1
  · exact exists_383 h0 h1
  · exact exists_384 h0 h1
  · exact exists_385 h0 h1
  · exact exists_386 h0 h1
  · exact exists_387 h0 h1
  · exact exists_388 h0 h1
  · exact exists_389 h0 h1
  · exact exists_390 h0 h1
  · exact exists_391 h0 h1
  · exact exists_392 h0 h1
  · exact exists_393 h0 h1
  · exact exists_394 h0 h1
  · exact exists_395 h0 h1
  · exact exists_396 h0 h1
  · exact exists_397 h0 h1
  · exact exists_398 h0 h1
  · exact exists_399 h0 h1
  · exact exists_400 h0 h1
private theorem block_401_425 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 425) (h0 : n % 9 = 3) (h1 : (∀ y : ℕ, step y ≠ n)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_401 h0 h1
  · exact exists_402 h0 h1
  · exact exists_403 h0 h1
  · exact exists_404 h0 h1
  · exact exists_405 h0 h1
  · exact exists_406 h0 h1
  · exact exists_407 h0 h1
  · exact exists_408 h0 h1
  · exact exists_409 h0 h1
  · exact exists_410 h0 h1
  · exact exists_411 h0 h1
  · exact exists_412 h0 h1
  · exact exists_413 h0 h1
  · exact exists_414 h0 h1
  · exact exists_415 h0 h1
  · exact exists_416 h0 h1
  · exact exists_417 h0 h1
  · exact exists_418 h0 h1
  · exact exists_419 h0 h1
  · exact exists_420 h0 h1
  · exact exists_421 h0 h1
  · exact exists_422 h0 h1
  · exact exists_423 h0 h1
  · exact exists_424 h0 h1
  · exact exists_425 h0 h1
private theorem block_426_450 (n : ℕ) (hlo : 426 ≤ n) (hhi : n ≤ 450) (h0 : n % 9 = 3) (h1 : (∀ y : ℕ, step y ≠ n)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  interval_cases n
  · exact exists_426 h0 h1
  · exact exists_427 h0 h1
  · exact exists_428 h0 h1
  · exact exists_429 h0 h1
  · exact exists_430 h0 h1
  · exact exists_431 h0 h1
  · exact exists_432 h0 h1
  · exact exists_433 h0 h1
  · exact exists_434 h0 h1
  · exact exists_435 h0 h1
  · exact exists_436 h0 h1
  · exact exists_437 h0 h1
  · exact exists_438 h0 h1
  · exact exists_439 h0 h1
  · exact exists_440 h0 h1
  · exact exists_441 h0 h1
  · exact exists_442 h0 h1
  · exact exists_443 h0 h1
  · exact exists_444 h0 h1
  · exact exists_445 h0 h1
  · exact exists_446 h0 h1
  · exact exists_447 h0 h1
  · exact exists_448 h0 h1
  · exact exists_449 h0 h1
  · exact exists_450 h0 h1

private theorem of_range (n : ℕ) (hlo : 301 ≤ n) (hN : n ≤ 450) (h0 : n % 9 = 3) (h1 : (∀ y : ℕ, step y ≠ n)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  rcases Nat.lt_or_ge n 326 with h326 | h326
  · exact block_301_325 n hlo (Nat.lt_succ_iff.mp h326) h0 h1
  rcases Nat.lt_or_ge n 351 with h351 | h351
  · exact block_326_350 n h326 (Nat.lt_succ_iff.mp h351) h0 h1
  rcases Nat.lt_or_ge n 376 with h376 | h376
  · exact block_351_375 n h351 (Nat.lt_succ_iff.mp h376) h0 h1
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact block_376_400 n h376 (Nat.lt_succ_iff.mp h401) h0 h1
  rcases Nat.lt_or_ge n 426 with h426 | h426
  · exact block_401_425 n h401 (Nat.lt_succ_iff.mp h426) h0 h1
  exact block_426_450 n h426 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 450 → n % 9 = 3 → (∀ y : ℕ, step y ≠ n) → ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m

def H2 : Prop := ∀ n : ℕ, 450 < n → n % 9 = 3 → (∀ y : ℕ, step y ≠ n) → ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 301 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a230107_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 450
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a230107_R1_H2_R1_H2_R1
