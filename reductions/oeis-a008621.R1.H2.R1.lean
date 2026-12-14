import OMAReductions.R_oeis_a008621_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 has a prime in (n(n-1), n^2) and in (n^2, n(n+1)).
  The leftover is the same claim for every n > 450.
-/

namespace OMA.R_oeis_a008621_R1_H2_R1

private theorem exists_301 :
    (∃ p : ℕ, p.Prime ∧ 301 * (301 - 1) < p ∧ p < 301 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 301 ^ 2 < p ∧ p < 301 * (301 + 1)) := by
  refine ⟨⟨90313, by norm_num, by decide, by decide⟩, ⟨90617, by norm_num, by decide, by decide⟩⟩
private theorem exists_302 :
    (∃ p : ℕ, p.Prime ∧ 302 * (302 - 1) < p ∧ p < 302 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 302 ^ 2 < p ∧ p < 302 * (302 + 1)) := by
  refine ⟨⟨90907, by norm_num, by decide, by decide⟩, ⟨91229, by norm_num, by decide, by decide⟩⟩
private theorem exists_303 :
    (∃ p : ℕ, p.Prime ∧ 303 * (303 - 1) < p ∧ p < 303 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 303 ^ 2 < p ∧ p < 303 * (303 + 1)) := by
  refine ⟨⟨91513, by norm_num, by decide, by decide⟩, ⟨91811, by norm_num, by decide, by decide⟩⟩
private theorem exists_304 :
    (∃ p : ℕ, p.Prime ∧ 304 * (304 - 1) < p ∧ p < 304 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 304 ^ 2 < p ∧ p < 304 * (304 + 1)) := by
  refine ⟨⟨92119, by norm_num, by decide, by decide⟩, ⟨92419, by norm_num, by decide, by decide⟩⟩
private theorem exists_305 :
    (∃ p : ℕ, p.Prime ∧ 305 * (305 - 1) < p ∧ p < 305 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 305 ^ 2 < p ∧ p < 305 * (305 + 1)) := by
  refine ⟨⟨92723, by norm_num, by decide, by decide⟩, ⟨93047, by norm_num, by decide, by decide⟩⟩
private theorem exists_306 :
    (∃ p : ℕ, p.Prime ∧ 306 * (306 - 1) < p ∧ p < 306 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 306 ^ 2 < p ∧ p < 306 * (306 + 1)) := by
  refine ⟨⟨93337, by norm_num, by decide, by decide⟩, ⟨93637, by norm_num, by decide, by decide⟩⟩
private theorem exists_307 :
    (∃ p : ℕ, p.Prime ∧ 307 * (307 - 1) < p ∧ p < 307 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 307 ^ 2 < p ∧ p < 307 * (307 + 1)) := by
  refine ⟨⟨93949, by norm_num, by decide, by decide⟩, ⟨94253, by norm_num, by decide, by decide⟩⟩
private theorem exists_308 :
    (∃ p : ℕ, p.Prime ∧ 308 * (308 - 1) < p ∧ p < 308 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 308 ^ 2 < p ∧ p < 308 * (308 + 1)) := by
  refine ⟨⟨94559, by norm_num, by decide, by decide⟩, ⟨94873, by norm_num, by decide, by decide⟩⟩
private theorem exists_309 :
    (∃ p : ℕ, p.Prime ∧ 309 * (309 - 1) < p ∧ p < 309 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 309 ^ 2 < p ∧ p < 309 * (309 + 1)) := by
  refine ⟨⟨95177, by norm_num, by decide, by decide⟩, ⟨95483, by norm_num, by decide, by decide⟩⟩
private theorem exists_310 :
    (∃ p : ℕ, p.Prime ∧ 310 * (310 - 1) < p ∧ p < 310 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 310 ^ 2 < p ∧ p < 310 * (310 + 1)) := by
  refine ⟨⟨95791, by norm_num, by decide, by decide⟩, ⟨96137, by norm_num, by decide, by decide⟩⟩
private theorem exists_311 :
    (∃ p : ℕ, p.Prime ∧ 311 * (311 - 1) < p ∧ p < 311 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 311 ^ 2 < p ∧ p < 311 * (311 + 1)) := by
  refine ⟨⟨96419, by norm_num, by decide, by decide⟩, ⟨96731, by norm_num, by decide, by decide⟩⟩
private theorem exists_312 :
    (∃ p : ℕ, p.Prime ∧ 312 * (312 - 1) < p ∧ p < 312 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 312 ^ 2 < p ∧ p < 312 * (312 + 1)) := by
  refine ⟨⟨97039, by norm_num, by decide, by decide⟩, ⟨97367, by norm_num, by decide, by decide⟩⟩
private theorem exists_313 :
    (∃ p : ℕ, p.Prime ∧ 313 * (313 - 1) < p ∧ p < 313 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 313 ^ 2 < p ∧ p < 313 * (313 + 1)) := by
  refine ⟨⟨97673, by norm_num, by decide, by decide⟩, ⟨97973, by norm_num, by decide, by decide⟩⟩
private theorem exists_314 :
    (∃ p : ℕ, p.Prime ∧ 314 * (314 - 1) < p ∧ p < 314 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 314 ^ 2 < p ∧ p < 314 * (314 + 1)) := by
  refine ⟨⟨98297, by norm_num, by decide, by decide⟩, ⟨98597, by norm_num, by decide, by decide⟩⟩
private theorem exists_315 :
    (∃ p : ℕ, p.Prime ∧ 315 * (315 - 1) < p ∧ p < 315 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 315 ^ 2 < p ∧ p < 315 * (315 + 1)) := by
  refine ⟨⟨98911, by norm_num, by decide, by decide⟩, ⟨99233, by norm_num, by decide, by decide⟩⟩
private theorem exists_316 :
    (∃ p : ℕ, p.Prime ∧ 316 * (316 - 1) < p ∧ p < 316 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 316 ^ 2 < p ∧ p < 316 * (316 + 1)) := by
  refine ⟨⟨99551, by norm_num, by decide, by decide⟩, ⟨99859, by norm_num, by decide, by decide⟩⟩
private theorem exists_317 :
    (∃ p : ℕ, p.Prime ∧ 317 * (317 - 1) < p ∧ p < 317 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 317 ^ 2 < p ∧ p < 317 * (317 + 1)) := by
  refine ⟨⟨100183, by norm_num, by decide, by decide⟩, ⟨100493, by norm_num, by decide, by decide⟩⟩
private theorem exists_318 :
    (∃ p : ℕ, p.Prime ∧ 318 * (318 - 1) < p ∧ p < 318 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 318 ^ 2 < p ∧ p < 318 * (318 + 1)) := by
  refine ⟨⟨100811, by norm_num, by decide, by decide⟩, ⟨101141, by norm_num, by decide, by decide⟩⟩
private theorem exists_319 :
    (∃ p : ℕ, p.Prime ∧ 319 * (319 - 1) < p ∧ p < 319 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 319 ^ 2 < p ∧ p < 319 * (319 + 1)) := by
  refine ⟨⟨101449, by norm_num, by decide, by decide⟩, ⟨101771, by norm_num, by decide, by decide⟩⟩
private theorem exists_320 :
    (∃ p : ℕ, p.Prime ∧ 320 * (320 - 1) < p ∧ p < 320 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 320 ^ 2 < p ∧ p < 320 * (320 + 1)) := by
  refine ⟨⟨102101, by norm_num, by decide, by decide⟩, ⟨102407, by norm_num, by decide, by decide⟩⟩
private theorem exists_321 :
    (∃ p : ℕ, p.Prime ∧ 321 * (321 - 1) < p ∧ p < 321 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 321 ^ 2 < p ∧ p < 321 * (321 + 1)) := by
  refine ⟨⟨102761, by norm_num, by decide, by decide⟩, ⟨103043, by norm_num, by decide, by decide⟩⟩
private theorem exists_322 :
    (∃ p : ℕ, p.Prime ∧ 322 * (322 - 1) < p ∧ p < 322 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 322 ^ 2 < p ∧ p < 322 * (322 + 1)) := by
  refine ⟨⟨103387, by norm_num, by decide, by decide⟩, ⟨103687, by norm_num, by decide, by decide⟩⟩
private theorem exists_323 :
    (∃ p : ℕ, p.Prime ∧ 323 * (323 - 1) < p ∧ p < 323 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 323 ^ 2 < p ∧ p < 323 * (323 + 1)) := by
  refine ⟨⟨104009, by norm_num, by decide, by decide⟩, ⟨104347, by norm_num, by decide, by decide⟩⟩
private theorem exists_324 :
    (∃ p : ℕ, p.Prime ∧ 324 * (324 - 1) < p ∧ p < 324 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 324 ^ 2 < p ∧ p < 324 * (324 + 1)) := by
  refine ⟨⟨104659, by norm_num, by decide, by decide⟩, ⟨104987, by norm_num, by decide, by decide⟩⟩
private theorem exists_325 :
    (∃ p : ℕ, p.Prime ∧ 325 * (325 - 1) < p ∧ p < 325 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 325 ^ 2 < p ∧ p < 325 * (325 + 1)) := by
  refine ⟨⟨105319, by norm_num, by decide, by decide⟩, ⟨105649, by norm_num, by decide, by decide⟩⟩
private theorem exists_326 :
    (∃ p : ℕ, p.Prime ∧ 326 * (326 - 1) < p ∧ p < 326 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 326 ^ 2 < p ∧ p < 326 * (326 + 1)) := by
  refine ⟨⟨105953, by norm_num, by decide, by decide⟩, ⟨106277, by norm_num, by decide, by decide⟩⟩
private theorem exists_327 :
    (∃ p : ℕ, p.Prime ∧ 327 * (327 - 1) < p ∧ p < 327 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 327 ^ 2 < p ∧ p < 327 * (327 + 1)) := by
  refine ⟨⟨106619, by norm_num, by decide, by decide⟩, ⟨106937, by norm_num, by decide, by decide⟩⟩
private theorem exists_328 :
    (∃ p : ℕ, p.Prime ∧ 328 * (328 - 1) < p ∧ p < 328 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 328 ^ 2 < p ∧ p < 328 * (328 + 1)) := by
  refine ⟨⟨107269, by norm_num, by decide, by decide⟩, ⟨107599, by norm_num, by decide, by decide⟩⟩
private theorem exists_329 :
    (∃ p : ℕ, p.Prime ∧ 329 * (329 - 1) < p ∧ p < 329 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 329 ^ 2 < p ∧ p < 329 * (329 + 1)) := by
  refine ⟨⟨107923, by norm_num, by decide, by decide⟩, ⟨108247, by norm_num, by decide, by decide⟩⟩
private theorem exists_330 :
    (∃ p : ℕ, p.Prime ∧ 330 * (330 - 1) < p ∧ p < 330 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 330 ^ 2 < p ∧ p < 330 * (330 + 1)) := by
  refine ⟨⟨108571, by norm_num, by decide, by decide⟩, ⟨108907, by norm_num, by decide, by decide⟩⟩
private theorem exists_331 :
    (∃ p : ℕ, p.Prime ∧ 331 * (331 - 1) < p ∧ p < 331 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 331 ^ 2 < p ∧ p < 331 * (331 + 1)) := by
  refine ⟨⟨109253, by norm_num, by decide, by decide⟩, ⟨109567, by norm_num, by decide, by decide⟩⟩
private theorem exists_332 :
    (∃ p : ℕ, p.Prime ∧ 332 * (332 - 1) < p ∧ p < 332 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 332 ^ 2 < p ∧ p < 332 * (332 + 1)) := by
  refine ⟨⟨109897, by norm_num, by decide, by decide⟩, ⟨110233, by norm_num, by decide, by decide⟩⟩
private theorem exists_333 :
    (∃ p : ℕ, p.Prime ∧ 333 * (333 - 1) < p ∧ p < 333 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 333 ^ 2 < p ∧ p < 333 * (333 + 1)) := by
  refine ⟨⟨110557, by norm_num, by decide, by decide⟩, ⟨110899, by norm_num, by decide, by decide⟩⟩
private theorem exists_334 :
    (∃ p : ℕ, p.Prime ∧ 334 * (334 - 1) < p ∧ p < 334 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 334 ^ 2 < p ∧ p < 334 * (334 + 1)) := by
  refine ⟨⟨111227, by norm_num, by decide, by decide⟩, ⟨111577, by norm_num, by decide, by decide⟩⟩
private theorem exists_335 :
    (∃ p : ℕ, p.Prime ∧ 335 * (335 - 1) < p ∧ p < 335 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 335 ^ 2 < p ∧ p < 335 * (335 + 1)) := by
  refine ⟨⟨111893, by norm_num, by decide, by decide⟩, ⟨112237, by norm_num, by decide, by decide⟩⟩
private theorem exists_336 :
    (∃ p : ℕ, p.Prime ∧ 336 * (336 - 1) < p ∧ p < 336 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 336 ^ 2 < p ∧ p < 336 * (336 + 1)) := by
  refine ⟨⟨112571, by norm_num, by decide, by decide⟩, ⟨112901, by norm_num, by decide, by decide⟩⟩
private theorem exists_337 :
    (∃ p : ℕ, p.Prime ∧ 337 * (337 - 1) < p ∧ p < 337 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 337 ^ 2 < p ∧ p < 337 * (337 + 1)) := by
  refine ⟨⟨113233, by norm_num, by decide, by decide⟩, ⟨113591, by norm_num, by decide, by decide⟩⟩
private theorem exists_338 :
    (∃ p : ℕ, p.Prime ∧ 338 * (338 - 1) < p ∧ p < 338 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 338 ^ 2 < p ∧ p < 338 * (338 + 1)) := by
  refine ⟨⟨113909, by norm_num, by decide, by decide⟩, ⟨114259, by norm_num, by decide, by decide⟩⟩
private theorem exists_339 :
    (∃ p : ℕ, p.Prime ∧ 339 * (339 - 1) < p ∧ p < 339 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 339 ^ 2 < p ∧ p < 339 * (339 + 1)) := by
  refine ⟨⟨114593, by norm_num, by decide, by decide⟩, ⟨114941, by norm_num, by decide, by decide⟩⟩
private theorem exists_340 :
    (∃ p : ℕ, p.Prime ∧ 340 * (340 - 1) < p ∧ p < 340 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 340 ^ 2 < p ∧ p < 340 * (340 + 1)) := by
  refine ⟨⟨115279, by norm_num, by decide, by decide⟩, ⟨115601, by norm_num, by decide, by decide⟩⟩
private theorem exists_341 :
    (∃ p : ℕ, p.Prime ∧ 341 * (341 - 1) < p ∧ p < 341 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 341 ^ 2 < p ∧ p < 341 * (341 + 1)) := by
  refine ⟨⟨115963, by norm_num, by decide, by decide⟩, ⟨116293, by norm_num, by decide, by decide⟩⟩
private theorem exists_342 :
    (∃ p : ℕ, p.Prime ∧ 342 * (342 - 1) < p ∧ p < 342 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 342 ^ 2 < p ∧ p < 342 * (342 + 1)) := by
  refine ⟨⟨116639, by norm_num, by decide, by decide⟩, ⟨116969, by norm_num, by decide, by decide⟩⟩
private theorem exists_343 :
    (∃ p : ℕ, p.Prime ∧ 343 * (343 - 1) < p ∧ p < 343 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 343 ^ 2 < p ∧ p < 343 * (343 + 1)) := by
  refine ⟨⟨117307, by norm_num, by decide, by decide⟩, ⟨117659, by norm_num, by decide, by decide⟩⟩
private theorem exists_344 :
    (∃ p : ℕ, p.Prime ∧ 344 * (344 - 1) < p ∧ p < 344 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 344 ^ 2 < p ∧ p < 344 * (344 + 1)) := by
  refine ⟨⟨118033, by norm_num, by decide, by decide⟩, ⟨118343, by norm_num, by decide, by decide⟩⟩
private theorem exists_345 :
    (∃ p : ℕ, p.Prime ∧ 345 * (345 - 1) < p ∧ p < 345 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 345 ^ 2 < p ∧ p < 345 * (345 + 1)) := by
  refine ⟨⟨118681, by norm_num, by decide, by decide⟩, ⟨119027, by norm_num, by decide, by decide⟩⟩
private theorem exists_346 :
    (∃ p : ℕ, p.Prime ∧ 346 * (346 - 1) < p ∧ p < 346 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 346 ^ 2 < p ∧ p < 346 * (346 + 1)) := by
  refine ⟨⟨119389, by norm_num, by decide, by decide⟩, ⟨119723, by norm_num, by decide, by decide⟩⟩
private theorem exists_347 :
    (∃ p : ℕ, p.Prime ∧ 347 * (347 - 1) < p ∧ p < 347 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 347 ^ 2 < p ∧ p < 347 * (347 + 1)) := by
  refine ⟨⟨120067, by norm_num, by decide, by decide⟩, ⟨120413, by norm_num, by decide, by decide⟩⟩
private theorem exists_348 :
    (∃ p : ℕ, p.Prime ∧ 348 * (348 - 1) < p ∧ p < 348 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 348 ^ 2 < p ∧ p < 348 * (348 + 1)) := by
  refine ⟨⟨120763, by norm_num, by decide, by decide⟩, ⟨121123, by norm_num, by decide, by decide⟩⟩
private theorem exists_349 :
    (∃ p : ℕ, p.Prime ∧ 349 * (349 - 1) < p ∧ p < 349 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 349 ^ 2 < p ∧ p < 349 * (349 + 1)) := by
  refine ⟨⟨121453, by norm_num, by decide, by decide⟩, ⟨121843, by norm_num, by decide, by decide⟩⟩
private theorem exists_350 :
    (∃ p : ℕ, p.Prime ∧ 350 * (350 - 1) < p ∧ p < 350 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 350 ^ 2 < p ∧ p < 350 * (350 + 1)) := by
  refine ⟨⟨122167, by norm_num, by decide, by decide⟩, ⟨122501, by norm_num, by decide, by decide⟩⟩
private theorem exists_351 :
    (∃ p : ℕ, p.Prime ∧ 351 * (351 - 1) < p ∧ p < 351 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 351 ^ 2 < p ∧ p < 351 * (351 + 1)) := by
  refine ⟨⟨122861, by norm_num, by decide, by decide⟩, ⟨123203, by norm_num, by decide, by decide⟩⟩
private theorem exists_352 :
    (∃ p : ℕ, p.Prime ∧ 352 * (352 - 1) < p ∧ p < 352 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 352 ^ 2 < p ∧ p < 352 * (352 + 1)) := by
  refine ⟨⟨123553, by norm_num, by decide, by decide⟩, ⟨123911, by norm_num, by decide, by decide⟩⟩
private theorem exists_353 :
    (∃ p : ℕ, p.Prime ∧ 353 * (353 - 1) < p ∧ p < 353 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 353 ^ 2 < p ∧ p < 353 * (353 + 1)) := by
  refine ⟨⟨124277, by norm_num, by decide, by decide⟩, ⟨124633, by norm_num, by decide, by decide⟩⟩
private theorem exists_354 :
    (∃ p : ℕ, p.Prime ∧ 354 * (354 - 1) < p ∧ p < 354 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 354 ^ 2 < p ∧ p < 354 * (354 + 1)) := by
  refine ⟨⟨124979, by norm_num, by decide, by decide⟩, ⟨125329, by norm_num, by decide, by decide⟩⟩
private theorem exists_355 :
    (∃ p : ℕ, p.Prime ∧ 355 * (355 - 1) < p ∧ p < 355 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 355 ^ 2 < p ∧ p < 355 * (355 + 1)) := by
  refine ⟨⟨125683, by norm_num, by decide, by decide⟩, ⟨126031, by norm_num, by decide, by decide⟩⟩
private theorem exists_356 :
    (∃ p : ℕ, p.Prime ∧ 356 * (356 - 1) < p ∧ p < 356 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 356 ^ 2 < p ∧ p < 356 * (356 + 1)) := by
  refine ⟨⟨126397, by norm_num, by decide, by decide⟩, ⟨126739, by norm_num, by decide, by decide⟩⟩
private theorem exists_357 :
    (∃ p : ℕ, p.Prime ∧ 357 * (357 - 1) < p ∧ p < 357 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 357 ^ 2 < p ∧ p < 357 * (357 + 1)) := by
  refine ⟨⟨127103, by norm_num, by decide, by decide⟩, ⟨127453, by norm_num, by decide, by decide⟩⟩
private theorem exists_358 :
    (∃ p : ℕ, p.Prime ∧ 358 * (358 - 1) < p ∧ p < 358 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 358 ^ 2 < p ∧ p < 358 * (358 + 1)) := by
  refine ⟨⟨127807, by norm_num, by decide, by decide⟩, ⟨128173, by norm_num, by decide, by decide⟩⟩
private theorem exists_359 :
    (∃ p : ℕ, p.Prime ∧ 359 * (359 - 1) < p ∧ p < 359 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 359 ^ 2 < p ∧ p < 359 * (359 + 1)) := by
  refine ⟨⟨128549, by norm_num, by decide, by decide⟩, ⟨128903, by norm_num, by decide, by decide⟩⟩
private theorem exists_360 :
    (∃ p : ℕ, p.Prime ∧ 360 * (360 - 1) < p ∧ p < 360 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 360 ^ 2 < p ∧ p < 360 * (360 + 1)) := by
  refine ⟨⟨129263, by norm_num, by decide, by decide⟩, ⟨129607, by norm_num, by decide, by decide⟩⟩
private theorem exists_361 :
    (∃ p : ℕ, p.Prime ∧ 361 * (361 - 1) < p ∧ p < 361 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 361 ^ 2 < p ∧ p < 361 * (361 + 1)) := by
  refine ⟨⟨129967, by norm_num, by decide, by decide⟩, ⟨130337, by norm_num, by decide, by decide⟩⟩
private theorem exists_362 :
    (∃ p : ℕ, p.Prime ∧ 362 * (362 - 1) < p ∧ p < 362 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 362 ^ 2 < p ∧ p < 362 * (362 + 1)) := by
  refine ⟨⟨130687, by norm_num, by decide, by decide⟩, ⟨131059, by norm_num, by decide, by decide⟩⟩
private theorem exists_363 :
    (∃ p : ℕ, p.Prime ∧ 363 * (363 - 1) < p ∧ p < 363 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 363 ^ 2 < p ∧ p < 363 * (363 + 1)) := by
  refine ⟨⟨131413, by norm_num, by decide, by decide⟩, ⟨131771, by norm_num, by decide, by decide⟩⟩
private theorem exists_364 :
    (∃ p : ℕ, p.Prime ∧ 364 * (364 - 1) < p ∧ p < 364 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 364 ^ 2 < p ∧ p < 364 * (364 + 1)) := by
  refine ⟨⟨132137, by norm_num, by decide, by decide⟩, ⟨132499, by norm_num, by decide, by decide⟩⟩
private theorem exists_365 :
    (∃ p : ℕ, p.Prime ∧ 365 * (365 - 1) < p ∧ p < 365 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 365 ^ 2 < p ∧ p < 365 * (365 + 1)) := by
  refine ⟨⟨132863, by norm_num, by decide, by decide⟩, ⟨133241, by norm_num, by decide, by decide⟩⟩
private theorem exists_366 :
    (∃ p : ℕ, p.Prime ∧ 366 * (366 - 1) < p ∧ p < 366 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 366 ^ 2 < p ∧ p < 366 * (366 + 1)) := by
  refine ⟨⟨133597, by norm_num, by decide, by decide⟩, ⟨133963, by norm_num, by decide, by decide⟩⟩
private theorem exists_367 :
    (∃ p : ℕ, p.Prime ∧ 367 * (367 - 1) < p ∧ p < 367 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 367 ^ 2 < p ∧ p < 367 * (367 + 1)) := by
  refine ⟨⟨134327, by norm_num, by decide, by decide⟩, ⟨134699, by norm_num, by decide, by decide⟩⟩
private theorem exists_368 :
    (∃ p : ℕ, p.Prime ∧ 368 * (368 - 1) < p ∧ p < 368 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 368 ^ 2 < p ∧ p < 368 * (368 + 1)) := by
  refine ⟨⟨135059, by norm_num, by decide, by decide⟩, ⟨135427, by norm_num, by decide, by decide⟩⟩
private theorem exists_369 :
    (∃ p : ℕ, p.Prime ∧ 369 * (369 - 1) < p ∧ p < 369 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 369 ^ 2 < p ∧ p < 369 * (369 + 1)) := by
  refine ⟨⟨135799, by norm_num, by decide, by decide⟩, ⟨136163, by norm_num, by decide, by decide⟩⟩
private theorem exists_370 :
    (∃ p : ℕ, p.Prime ∧ 370 * (370 - 1) < p ∧ p < 370 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 370 ^ 2 < p ∧ p < 370 * (370 + 1)) := by
  refine ⟨⟨136531, by norm_num, by decide, by decide⟩, ⟨136943, by norm_num, by decide, by decide⟩⟩
private theorem exists_371 :
    (∃ p : ℕ, p.Prime ∧ 371 * (371 - 1) < p ∧ p < 371 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 371 ^ 2 < p ∧ p < 371 * (371 + 1)) := by
  refine ⟨⟨137273, by norm_num, by decide, by decide⟩, ⟨137653, by norm_num, by decide, by decide⟩⟩
private theorem exists_372 :
    (∃ p : ℕ, p.Prime ∧ 372 * (372 - 1) < p ∧ p < 372 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 372 ^ 2 < p ∧ p < 372 * (372 + 1)) := by
  refine ⟨⟨138041, by norm_num, by decide, by decide⟩, ⟨138389, by norm_num, by decide, by decide⟩⟩
private theorem exists_373 :
    (∃ p : ℕ, p.Prime ∧ 373 * (373 - 1) < p ∧ p < 373 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 373 ^ 2 < p ∧ p < 373 * (373 + 1)) := by
  refine ⟨⟨138763, by norm_num, by decide, by decide⟩, ⟨139133, by norm_num, by decide, by decide⟩⟩
private theorem exists_374 :
    (∃ p : ℕ, p.Prime ∧ 374 * (374 - 1) < p ∧ p < 374 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 374 ^ 2 < p ∧ p < 374 * (374 + 1)) := by
  refine ⟨⟨139511, by norm_num, by decide, by decide⟩, ⟨139883, by norm_num, by decide, by decide⟩⟩
private theorem exists_375 :
    (∃ p : ℕ, p.Prime ∧ 375 * (375 - 1) < p ∧ p < 375 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 375 ^ 2 < p ∧ p < 375 * (375 + 1)) := by
  refine ⟨⟨140263, by norm_num, by decide, by decide⟩, ⟨140627, by norm_num, by decide, by decide⟩⟩
private theorem exists_376 :
    (∃ p : ℕ, p.Prime ∧ 376 * (376 - 1) < p ∧ p < 376 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 376 ^ 2 < p ∧ p < 376 * (376 + 1)) := by
  refine ⟨⟨141023, by norm_num, by decide, by decide⟩, ⟨141397, by norm_num, by decide, by decide⟩⟩
private theorem exists_377 :
    (∃ p : ℕ, p.Prime ∧ 377 * (377 - 1) < p ∧ p < 377 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 377 ^ 2 < p ∧ p < 377 * (377 + 1)) := by
  refine ⟨⟨141761, by norm_num, by decide, by decide⟩, ⟨142151, by norm_num, by decide, by decide⟩⟩
private theorem exists_378 :
    (∃ p : ℕ, p.Prime ∧ 378 * (378 - 1) < p ∧ p < 378 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 378 ^ 2 < p ∧ p < 378 * (378 + 1)) := by
  refine ⟨⟨142529, by norm_num, by decide, by decide⟩, ⟨142897, by norm_num, by decide, by decide⟩⟩
private theorem exists_379 :
    (∃ p : ℕ, p.Prime ∧ 379 * (379 - 1) < p ∧ p < 379 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 379 ^ 2 < p ∧ p < 379 * (379 + 1)) := by
  refine ⟨⟨143263, by norm_num, by decide, by decide⟩, ⟨143651, by norm_num, by decide, by decide⟩⟩
private theorem exists_380 :
    (∃ p : ℕ, p.Prime ∧ 380 * (380 - 1) < p ∧ p < 380 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 380 ^ 2 < p ∧ p < 380 * (380 + 1)) := by
  refine ⟨⟨144031, by norm_num, by decide, by decide⟩, ⟨144407, by norm_num, by decide, by decide⟩⟩
private theorem exists_381 :
    (∃ p : ℕ, p.Prime ∧ 381 * (381 - 1) < p ∧ p < 381 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 381 ^ 2 < p ∧ p < 381 * (381 + 1)) := by
  refine ⟨⟨144791, by norm_num, by decide, by decide⟩, ⟨145177, by norm_num, by decide, by decide⟩⟩
private theorem exists_382 :
    (∃ p : ℕ, p.Prime ∧ 382 * (382 - 1) < p ∧ p < 382 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 382 ^ 2 < p ∧ p < 382 * (382 + 1)) := by
  refine ⟨⟨145543, by norm_num, by decide, by decide⟩, ⟨145931, by norm_num, by decide, by decide⟩⟩
private theorem exists_383 :
    (∃ p : ℕ, p.Prime ∧ 383 * (383 - 1) < p ∧ p < 383 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 383 ^ 2 < p ∧ p < 383 * (383 + 1)) := by
  refine ⟨⟨146309, by norm_num, by decide, by decide⟩, ⟨146701, by norm_num, by decide, by decide⟩⟩
private theorem exists_384 :
    (∃ p : ℕ, p.Prime ∧ 384 * (384 - 1) < p ∧ p < 384 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 384 ^ 2 < p ∧ p < 384 * (384 + 1)) := by
  refine ⟨⟨147073, by norm_num, by decide, by decide⟩, ⟨147457, by norm_num, by decide, by decide⟩⟩
private theorem exists_385 :
    (∃ p : ℕ, p.Prime ∧ 385 * (385 - 1) < p ∧ p < 385 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 385 ^ 2 < p ∧ p < 385 * (385 + 1)) := by
  refine ⟨⟨147853, by norm_num, by decide, by decide⟩, ⟨148229, by norm_num, by decide, by decide⟩⟩
private theorem exists_386 :
    (∃ p : ℕ, p.Prime ∧ 386 * (386 - 1) < p ∧ p < 386 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 386 ^ 2 < p ∧ p < 386 * (386 + 1)) := by
  refine ⟨⟨148627, by norm_num, by decide, by decide⟩, ⟨148997, by norm_num, by decide, by decide⟩⟩
private theorem exists_387 :
    (∃ p : ℕ, p.Prime ∧ 387 * (387 - 1) < p ∧ p < 387 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 387 ^ 2 < p ∧ p < 387 * (387 + 1)) := by
  refine ⟨⟨149393, by norm_num, by decide, by decide⟩, ⟨149771, by norm_num, by decide, by decide⟩⟩
private theorem exists_388 :
    (∃ p : ℕ, p.Prime ∧ 388 * (388 - 1) < p ∧ p < 388 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 388 ^ 2 < p ∧ p < 388 * (388 + 1)) := by
  refine ⟨⟨150169, by norm_num, by decide, by decide⟩, ⟨150551, by norm_num, by decide, by decide⟩⟩
private theorem exists_389 :
    (∃ p : ℕ, p.Prime ∧ 389 * (389 - 1) < p ∧ p < 389 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 389 ^ 2 < p ∧ p < 389 * (389 + 1)) := by
  refine ⟨⟨150959, by norm_num, by decide, by decide⟩, ⟨151337, by norm_num, by decide, by decide⟩⟩
private theorem exists_390 :
    (∃ p : ℕ, p.Prime ∧ 390 * (390 - 1) < p ∧ p < 390 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 390 ^ 2 < p ∧ p < 390 * (390 + 1)) := by
  refine ⟨⟨151717, by norm_num, by decide, by decide⟩, ⟨152111, by norm_num, by decide, by decide⟩⟩
private theorem exists_391 :
    (∃ p : ℕ, p.Prime ∧ 391 * (391 - 1) < p ∧ p < 391 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 391 ^ 2 < p ∧ p < 391 * (391 + 1)) := by
  refine ⟨⟨152501, by norm_num, by decide, by decide⟩, ⟨152897, by norm_num, by decide, by decide⟩⟩
private theorem exists_392 :
    (∃ p : ℕ, p.Prime ∧ 392 * (392 - 1) < p ∧ p < 392 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 392 ^ 2 < p ∧ p < 392 * (392 + 1)) := by
  refine ⟨⟨153277, by norm_num, by decide, by decide⟩, ⟨153689, by norm_num, by decide, by decide⟩⟩
private theorem exists_393 :
    (∃ p : ℕ, p.Prime ∧ 393 * (393 - 1) < p ∧ p < 393 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 393 ^ 2 < p ∧ p < 393 * (393 + 1)) := by
  refine ⟨⟨154057, by norm_num, by decide, by decide⟩, ⟨154459, by norm_num, by decide, by decide⟩⟩
private theorem exists_394 :
    (∃ p : ℕ, p.Prime ∧ 394 * (394 - 1) < p ∧ p < 394 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 394 ^ 2 < p ∧ p < 394 * (394 + 1)) := by
  refine ⟨⟨154849, by norm_num, by decide, by decide⟩, ⟨155251, by norm_num, by decide, by decide⟩⟩
private theorem exists_395 :
    (∃ p : ℕ, p.Prime ∧ 395 * (395 - 1) < p ∧ p < 395 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 395 ^ 2 < p ∧ p < 395 * (395 + 1)) := by
  refine ⟨⟨155653, by norm_num, by decide, by decide⟩, ⟨156041, by norm_num, by decide, by decide⟩⟩
private theorem exists_396 :
    (∃ p : ℕ, p.Prime ∧ 396 * (396 - 1) < p ∧ p < 396 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 396 ^ 2 < p ∧ p < 396 * (396 + 1)) := by
  refine ⟨⟨156421, by norm_num, by decide, by decide⟩, ⟨156817, by norm_num, by decide, by decide⟩⟩
private theorem exists_397 :
    (∃ p : ℕ, p.Prime ∧ 397 * (397 - 1) < p ∧ p < 397 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 397 ^ 2 < p ∧ p < 397 * (397 + 1)) := by
  refine ⟨⟨157217, by norm_num, by decide, by decide⟩, ⟨157627, by norm_num, by decide, by decide⟩⟩
private theorem exists_398 :
    (∃ p : ℕ, p.Prime ∧ 398 * (398 - 1) < p ∧ p < 398 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 398 ^ 2 < p ∧ p < 398 * (398 + 1)) := by
  refine ⟨⟨158009, by norm_num, by decide, by decide⟩, ⟨158407, by norm_num, by decide, by decide⟩⟩
private theorem exists_399 :
    (∃ p : ℕ, p.Prime ∧ 399 * (399 - 1) < p ∧ p < 399 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 399 ^ 2 < p ∧ p < 399 * (399 + 1)) := by
  refine ⟨⟨158803, by norm_num, by decide, by decide⟩, ⟨159209, by norm_num, by decide, by decide⟩⟩
private theorem exists_400 :
    (∃ p : ℕ, p.Prime ∧ 400 * (400 - 1) < p ∧ p < 400 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 400 ^ 2 < p ∧ p < 400 * (400 + 1)) := by
  refine ⟨⟨159617, by norm_num, by decide, by decide⟩, ⟨160001, by norm_num, by decide, by decide⟩⟩
private theorem exists_401 :
    (∃ p : ℕ, p.Prime ∧ 401 * (401 - 1) < p ∧ p < 401 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 401 ^ 2 < p ∧ p < 401 * (401 + 1)) := by
  refine ⟨⟨160403, by norm_num, by decide, by decide⟩, ⟨160807, by norm_num, by decide, by decide⟩⟩
private theorem exists_402 :
    (∃ p : ℕ, p.Prime ∧ 402 * (402 - 1) < p ∧ p < 402 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 402 ^ 2 < p ∧ p < 402 * (402 + 1)) := by
  refine ⟨⟨161221, by norm_num, by decide, by decide⟩, ⟨161611, by norm_num, by decide, by decide⟩⟩
private theorem exists_403 :
    (∃ p : ℕ, p.Prime ∧ 403 * (403 - 1) < p ∧ p < 403 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 403 ^ 2 < p ∧ p < 403 * (403 + 1)) := by
  refine ⟨⟨162007, by norm_num, by decide, by decide⟩, ⟨162413, by norm_num, by decide, by decide⟩⟩
private theorem exists_404 :
    (∃ p : ℕ, p.Prime ∧ 404 * (404 - 1) < p ∧ p < 404 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 404 ^ 2 < p ∧ p < 404 * (404 + 1)) := by
  refine ⟨⟨162821, by norm_num, by decide, by decide⟩, ⟨163223, by norm_num, by decide, by decide⟩⟩
private theorem exists_405 :
    (∃ p : ℕ, p.Prime ∧ 405 * (405 - 1) < p ∧ p < 405 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 405 ^ 2 < p ∧ p < 405 * (405 + 1)) := by
  refine ⟨⟨163621, by norm_num, by decide, by decide⟩, ⟨164039, by norm_num, by decide, by decide⟩⟩
private theorem exists_406 :
    (∃ p : ℕ, p.Prime ∧ 406 * (406 - 1) < p ∧ p < 406 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 406 ^ 2 < p ∧ p < 406 * (406 + 1)) := by
  refine ⟨⟨164431, by norm_num, by decide, by decide⟩, ⟨164837, by norm_num, by decide, by decide⟩⟩
private theorem exists_407 :
    (∃ p : ℕ, p.Prime ∧ 407 * (407 - 1) < p ∧ p < 407 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 407 ^ 2 < p ∧ p < 407 * (407 + 1)) := by
  refine ⟨⟨165247, by norm_num, by decide, by decide⟩, ⟨165653, by norm_num, by decide, by decide⟩⟩
private theorem exists_408 :
    (∃ p : ℕ, p.Prime ∧ 408 * (408 - 1) < p ∧ p < 408 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 408 ^ 2 < p ∧ p < 408 * (408 + 1)) := by
  refine ⟨⟨166063, by norm_num, by decide, by decide⟩, ⟨166471, by norm_num, by decide, by decide⟩⟩
private theorem exists_409 :
    (∃ p : ℕ, p.Prime ∧ 409 * (409 - 1) < p ∧ p < 409 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 409 ^ 2 < p ∧ p < 409 * (409 + 1)) := by
  refine ⟨⟨166909, by norm_num, by decide, by decide⟩, ⟨167309, by norm_num, by decide, by decide⟩⟩
private theorem exists_410 :
    (∃ p : ℕ, p.Prime ∧ 410 * (410 - 1) < p ∧ p < 410 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 410 ^ 2 < p ∧ p < 410 * (410 + 1)) := by
  refine ⟨⟨167711, by norm_num, by decide, by decide⟩, ⟨168109, by norm_num, by decide, by decide⟩⟩
private theorem exists_411 :
    (∃ p : ℕ, p.Prime ∧ 411 * (411 - 1) < p ∧ p < 411 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 411 ^ 2 < p ∧ p < 411 * (411 + 1)) := by
  refine ⟨⟨168523, by norm_num, by decide, by decide⟩, ⟨168937, by norm_num, by decide, by decide⟩⟩
private theorem exists_412 :
    (∃ p : ℕ, p.Prime ∧ 412 * (412 - 1) < p ∧ p < 412 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 412 ^ 2 < p ∧ p < 412 * (412 + 1)) := by
  refine ⟨⟨169339, by norm_num, by decide, by decide⟩, ⟨169751, by norm_num, by decide, by decide⟩⟩
private theorem exists_413 :
    (∃ p : ℕ, p.Prime ∧ 413 * (413 - 1) < p ∧ p < 413 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 413 ^ 2 < p ∧ p < 413 * (413 + 1)) := by
  refine ⟨⟨170167, by norm_num, by decide, by decide⟩, ⟨170579, by norm_num, by decide, by decide⟩⟩
private theorem exists_414 :
    (∃ p : ℕ, p.Prime ∧ 414 * (414 - 1) < p ∧ p < 414 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 414 ^ 2 < p ∧ p < 414 * (414 + 1)) := by
  refine ⟨⟨171007, by norm_num, by decide, by decide⟩, ⟨171401, by norm_num, by decide, by decide⟩⟩
private theorem exists_415 :
    (∃ p : ℕ, p.Prime ∧ 415 * (415 - 1) < p ∧ p < 415 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 415 ^ 2 < p ∧ p < 415 * (415 + 1)) := by
  refine ⟨⟨171811, by norm_num, by decide, by decide⟩, ⟨172243, by norm_num, by decide, by decide⟩⟩
private theorem exists_416 :
    (∃ p : ℕ, p.Prime ∧ 416 * (416 - 1) < p ∧ p < 416 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 416 ^ 2 < p ∧ p < 416 * (416 + 1)) := by
  refine ⟨⟨172643, by norm_num, by decide, by decide⟩, ⟨173059, by norm_num, by decide, by decide⟩⟩
private theorem exists_417 :
    (∃ p : ℕ, p.Prime ∧ 417 * (417 - 1) < p ∧ p < 417 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 417 ^ 2 < p ∧ p < 417 * (417 + 1)) := by
  refine ⟨⟨173473, by norm_num, by decide, by decide⟩, ⟨173891, by norm_num, by decide, by decide⟩⟩
private theorem exists_418 :
    (∃ p : ℕ, p.Prime ∧ 418 * (418 - 1) < p ∧ p < 418 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 418 ^ 2 < p ∧ p < 418 * (418 + 1)) := by
  refine ⟨⟨174311, by norm_num, by decide, by decide⟩, ⟨174737, by norm_num, by decide, by decide⟩⟩
private theorem exists_419 :
    (∃ p : ℕ, p.Prime ∧ 419 * (419 - 1) < p ∧ p < 419 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 419 ^ 2 < p ∧ p < 419 * (419 + 1)) := by
  refine ⟨⟨175211, by norm_num, by decide, by decide⟩, ⟨175573, by norm_num, by decide, by decide⟩⟩
private theorem exists_420 :
    (∃ p : ℕ, p.Prime ∧ 420 * (420 - 1) < p ∧ p < 420 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 420 ^ 2 < p ∧ p < 420 * (420 + 1)) := by
  refine ⟨⟨175991, by norm_num, by decide, by decide⟩, ⟨176401, by norm_num, by decide, by decide⟩⟩
private theorem exists_421 :
    (∃ p : ℕ, p.Prime ∧ 421 * (421 - 1) < p ∧ p < 421 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 421 ^ 2 < p ∧ p < 421 * (421 + 1)) := by
  refine ⟨⟨176849, by norm_num, by decide, by decide⟩, ⟨177257, by norm_num, by decide, by decide⟩⟩
private theorem exists_422 :
    (∃ p : ℕ, p.Prime ∧ 422 * (422 - 1) < p ∧ p < 422 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 422 ^ 2 < p ∧ p < 422 * (422 + 1)) := by
  refine ⟨⟨177677, by norm_num, by decide, by decide⟩, ⟨178091, by norm_num, by decide, by decide⟩⟩
private theorem exists_423 :
    (∃ p : ℕ, p.Prime ∧ 423 * (423 - 1) < p ∧ p < 423 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 423 ^ 2 < p ∧ p < 423 * (423 + 1)) := by
  refine ⟨⟨178513, by norm_num, by decide, by decide⟩, ⟨178931, by norm_num, by decide, by decide⟩⟩
private theorem exists_424 :
    (∃ p : ℕ, p.Prime ∧ 424 * (424 - 1) < p ∧ p < 424 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 424 ^ 2 < p ∧ p < 424 * (424 + 1)) := by
  refine ⟨⟨179357, by norm_num, by decide, by decide⟩, ⟨179779, by norm_num, by decide, by decide⟩⟩
private theorem exists_425 :
    (∃ p : ℕ, p.Prime ∧ 425 * (425 - 1) < p ∧ p < 425 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 425 ^ 2 < p ∧ p < 425 * (425 + 1)) := by
  refine ⟨⟨180211, by norm_num, by decide, by decide⟩, ⟨180629, by norm_num, by decide, by decide⟩⟩
private theorem exists_426 :
    (∃ p : ℕ, p.Prime ∧ 426 * (426 - 1) < p ∧ p < 426 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 426 ^ 2 < p ∧ p < 426 * (426 + 1)) := by
  refine ⟨⟨181061, by norm_num, by decide, by decide⟩, ⟨181499, by norm_num, by decide, by decide⟩⟩
private theorem exists_427 :
    (∃ p : ℕ, p.Prime ∧ 427 * (427 - 1) < p ∧ p < 427 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 427 ^ 2 < p ∧ p < 427 * (427 + 1)) := by
  refine ⟨⟨181903, by norm_num, by decide, by decide⟩, ⟨182333, by norm_num, by decide, by decide⟩⟩
private theorem exists_428 :
    (∃ p : ℕ, p.Prime ∧ 428 * (428 - 1) < p ∧ p < 428 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 428 ^ 2 < p ∧ p < 428 * (428 + 1)) := by
  refine ⟨⟨182773, by norm_num, by decide, by decide⟩, ⟨183191, by norm_num, by decide, by decide⟩⟩
private theorem exists_429 :
    (∃ p : ℕ, p.Prime ∧ 429 * (429 - 1) < p ∧ p < 429 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 429 ^ 2 < p ∧ p < 429 * (429 + 1)) := by
  refine ⟨⟨183637, by norm_num, by decide, by decide⟩, ⟨184043, by norm_num, by decide, by decide⟩⟩
private theorem exists_430 :
    (∃ p : ℕ, p.Prime ∧ 430 * (430 - 1) < p ∧ p < 430 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 430 ^ 2 < p ∧ p < 430 * (430 + 1)) := by
  refine ⟨⟨184477, by norm_num, by decide, by decide⟩, ⟨184901, by norm_num, by decide, by decide⟩⟩
private theorem exists_431 :
    (∃ p : ℕ, p.Prime ∧ 431 * (431 - 1) < p ∧ p < 431 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 431 ^ 2 < p ∧ p < 431 * (431 + 1)) := by
  refine ⟨⟨185359, by norm_num, by decide, by decide⟩, ⟨185767, by norm_num, by decide, by decide⟩⟩
private theorem exists_432 :
    (∃ p : ℕ, p.Prime ∧ 432 * (432 - 1) < p ∧ p < 432 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 432 ^ 2 < p ∧ p < 432 * (432 + 1)) := by
  refine ⟨⟨186211, by norm_num, by decide, by decide⟩, ⟨186629, by norm_num, by decide, by decide⟩⟩
private theorem exists_433 :
    (∃ p : ℕ, p.Prime ∧ 433 * (433 - 1) < p ∧ p < 433 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 433 ^ 2 < p ∧ p < 433 * (433 + 1)) := by
  refine ⟨⟨187067, by norm_num, by decide, by decide⟩, ⟨187507, by norm_num, by decide, by decide⟩⟩
private theorem exists_434 :
    (∃ p : ℕ, p.Prime ∧ 434 * (434 - 1) < p ∧ p < 434 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 434 ^ 2 < p ∧ p < 434 * (434 + 1)) := by
  refine ⟨⟨187927, by norm_num, by decide, by decide⟩, ⟨188359, by norm_num, by decide, by decide⟩⟩
private theorem exists_435 :
    (∃ p : ℕ, p.Prime ∧ 435 * (435 - 1) < p ∧ p < 435 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 435 ^ 2 < p ∧ p < 435 * (435 + 1)) := by
  refine ⟨⟨188791, by norm_num, by decide, by decide⟩, ⟨189229, by norm_num, by decide, by decide⟩⟩
private theorem exists_436 :
    (∃ p : ℕ, p.Prime ∧ 436 * (436 - 1) < p ∧ p < 436 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 436 ^ 2 < p ∧ p < 436 * (436 + 1)) := by
  refine ⟨⟨189661, by norm_num, by decide, by decide⟩, ⟨190097, by norm_num, by decide, by decide⟩⟩
private theorem exists_437 :
    (∃ p : ℕ, p.Prime ∧ 437 * (437 - 1) < p ∧ p < 437 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 437 ^ 2 < p ∧ p < 437 * (437 + 1)) := by
  refine ⟨⟨190537, by norm_num, by decide, by decide⟩, ⟨190979, by norm_num, by decide, by decide⟩⟩
private theorem exists_438 :
    (∃ p : ℕ, p.Prime ∧ 438 * (438 - 1) < p ∧ p < 438 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 438 ^ 2 < p ∧ p < 438 * (438 + 1)) := by
  refine ⟨⟨191413, by norm_num, by decide, by decide⟩, ⟨191861, by norm_num, by decide, by decide⟩⟩
private theorem exists_439 :
    (∃ p : ℕ, p.Prime ∧ 439 * (439 - 1) < p ∧ p < 439 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 439 ^ 2 < p ∧ p < 439 * (439 + 1)) := by
  refine ⟨⟨192307, by norm_num, by decide, by decide⟩, ⟨192737, by norm_num, by decide, by decide⟩⟩
private theorem exists_440 :
    (∃ p : ℕ, p.Prime ∧ 440 * (440 - 1) < p ∧ p < 440 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 440 ^ 2 < p ∧ p < 440 * (440 + 1)) := by
  refine ⟨⟨193163, by norm_num, by decide, by decide⟩, ⟨193601, by norm_num, by decide, by decide⟩⟩
private theorem exists_441 :
    (∃ p : ℕ, p.Prime ∧ 441 * (441 - 1) < p ∧ p < 441 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 441 ^ 2 < p ∧ p < 441 * (441 + 1)) := by
  refine ⟨⟨194057, by norm_num, by decide, by decide⟩, ⟨194483, by norm_num, by decide, by decide⟩⟩
private theorem exists_442 :
    (∃ p : ℕ, p.Prime ∧ 442 * (442 - 1) < p ∧ p < 442 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 442 ^ 2 < p ∧ p < 442 * (442 + 1)) := by
  refine ⟨⟨194933, by norm_num, by decide, by decide⟩, ⟨195389, by norm_num, by decide, by decide⟩⟩
private theorem exists_443 :
    (∃ p : ℕ, p.Prime ∧ 443 * (443 - 1) < p ∧ p < 443 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 443 ^ 2 < p ∧ p < 443 * (443 + 1)) := by
  refine ⟨⟨195809, by norm_num, by decide, by decide⟩, ⟨196271, by norm_num, by decide, by decide⟩⟩
private theorem exists_444 :
    (∃ p : ℕ, p.Prime ∧ 444 * (444 - 1) < p ∧ p < 444 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 444 ^ 2 < p ∧ p < 444 * (444 + 1)) := by
  refine ⟨⟨196699, by norm_num, by decide, by decide⟩, ⟨197137, by norm_num, by decide, by decide⟩⟩
private theorem exists_445 :
    (∃ p : ℕ, p.Prime ∧ 445 * (445 - 1) < p ∧ p < 445 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 445 ^ 2 < p ∧ p < 445 * (445 + 1)) := by
  refine ⟨⟨197597, by norm_num, by decide, by decide⟩, ⟨198031, by norm_num, by decide, by decide⟩⟩
private theorem exists_446 :
    (∃ p : ℕ, p.Prime ∧ 446 * (446 - 1) < p ∧ p < 446 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 446 ^ 2 < p ∧ p < 446 * (446 + 1)) := by
  refine ⟨⟨198479, by norm_num, by decide, by decide⟩, ⟨198929, by norm_num, by decide, by decide⟩⟩
private theorem exists_447 :
    (∃ p : ℕ, p.Prime ∧ 447 * (447 - 1) < p ∧ p < 447 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 447 ^ 2 < p ∧ p < 447 * (447 + 1)) := by
  refine ⟨⟨199373, by norm_num, by decide, by decide⟩, ⟨199811, by norm_num, by decide, by decide⟩⟩
private theorem exists_448 :
    (∃ p : ℕ, p.Prime ∧ 448 * (448 - 1) < p ∧ p < 448 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 448 ^ 2 < p ∧ p < 448 * (448 + 1)) := by
  refine ⟨⟨200257, by norm_num, by decide, by decide⟩, ⟨200713, by norm_num, by decide, by decide⟩⟩
private theorem exists_449 :
    (∃ p : ℕ, p.Prime ∧ 449 * (449 - 1) < p ∧ p < 449 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 449 ^ 2 < p ∧ p < 449 * (449 + 1)) := by
  refine ⟨⟨201163, by norm_num, by decide, by decide⟩, ⟨201611, by norm_num, by decide, by decide⟩⟩
private theorem exists_450 :
    (∃ p : ℕ, p.Prime ∧ 450 * (450 - 1) < p ∧ p < 450 ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ 450 ^ 2 < p ∧ p < 450 * (450 + 1)) := by
  refine ⟨⟨202061, by norm_num, by decide, by decide⟩, ⟨202519, by norm_num, by decide, by decide⟩⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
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
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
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
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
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
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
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
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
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
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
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
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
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
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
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

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  have hlo : 301 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 450 := hN
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hlo (Nat.lt_succ_iff.mp hcut321)
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341)
  rcases Nat.lt_or_ge n 361 with hcut361 | hcut361
  · exact exists_block_341_360 n hcut341 (Nat.lt_succ_iff.mp hcut361)
  rcases Nat.lt_or_ge n 381 with hcut381 | hcut381
  · exact exists_block_361_380 n hcut361 (Nat.lt_succ_iff.mp hcut381)
  rcases Nat.lt_or_ge n 401 with hcut401 | hcut401
  · exact exists_block_381_400 n hcut381 (Nat.lt_succ_iff.mp hcut401)
  rcases Nat.lt_or_ge n 421 with hcut421 | hcut421
  · exact exists_block_401_420 n hcut401 (Nat.lt_succ_iff.mp hcut421)
  rcases Nat.lt_or_ge n 441 with hcut441 | hcut441
  · exact exists_block_421_440 n hcut421 (Nat.lt_succ_iff.mp hcut441)
  exact exists_block_441_450 n hcut441 hhi

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → 1 < n → (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1))

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → 1 < n → (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧ (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1))

theorem H1_holds : H1 := by
  intro n hn hN _
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a008621_R1.H2 := by
  intro h1 h2 n hn h1n
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h h1n
  · exact h1 n hn h h1n

end OMA.R_oeis_a008621_R1_H2_R1
