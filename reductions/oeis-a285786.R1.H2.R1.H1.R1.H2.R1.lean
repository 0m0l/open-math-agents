import OMAReductions.R_oeis_a285786_R1_H2_R1_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a285786.R1.H2.R1.H1.R1 at k = 450 (cases in [301, 450]). -/

namespace OMA.R_oeis_a285786_R1_H2_R1_H1_R1_H2_R1

private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1 : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma lucas_prime (p a : ℕ) (factors : List ℕ) (h1 : 1 < p) (hf : factors.prod = p - 1)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
      v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
  change v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p) ^ n := pow_bits p a n
  have hlt (n : ℕ) : v n < p := by
    cases hb : n.bits with
    | nil => dsimp only [v]; rw [hb]; exact h1
    | cons b bs =>
      dsimp only [v]; rw [hb, List.foldr_cons]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hv : v ((p - 1) / q) ≠ 1 := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rw [← hpow]
    intro heq
    haveI : Fact (1 < p) := ⟨h1⟩
    have := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this


private theorem exists_301 : ∃ p : ℕ, Nat.Prime p ∧ 301 * (301 + 1) < p ∧ p < (301 + 1) ^ 2 :=
  ⟨90907, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_302 : ∃ p : ℕ, Nat.Prime p ∧ 302 * (302 + 1) < p ∧ p < (302 + 1) ^ 2 :=
  ⟨91513, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_303 : ∃ p : ℕ, Nat.Prime p ∧ 303 * (303 + 1) < p ∧ p < (303 + 1) ^ 2 :=
  ⟨92119, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_304 : ∃ p : ℕ, Nat.Prime p ∧ 304 * (304 + 1) < p ∧ p < (304 + 1) ^ 2 :=
  ⟨92723, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_305 : ∃ p : ℕ, Nat.Prime p ∧ 305 * (305 + 1) < p ∧ p < (305 + 1) ^ 2 :=
  ⟨93337, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_306 : ∃ p : ℕ, Nat.Prime p ∧ 306 * (306 + 1) < p ∧ p < (306 + 1) ^ 2 :=
  ⟨93949, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_307 : ∃ p : ℕ, Nat.Prime p ∧ 307 * (307 + 1) < p ∧ p < (307 + 1) ^ 2 :=
  ⟨94559, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_308 : ∃ p : ℕ, Nat.Prime p ∧ 308 * (308 + 1) < p ∧ p < (308 + 1) ^ 2 :=
  ⟨95177, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_309 : ∃ p : ℕ, Nat.Prime p ∧ 309 * (309 + 1) < p ∧ p < (309 + 1) ^ 2 :=
  ⟨95791, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_310 : ∃ p : ℕ, Nat.Prime p ∧ 310 * (310 + 1) < p ∧ p < (310 + 1) ^ 2 :=
  ⟨96419, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_311 : ∃ p : ℕ, Nat.Prime p ∧ 311 * (311 + 1) < p ∧ p < (311 + 1) ^ 2 :=
  ⟨97039, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_312 : ∃ p : ℕ, Nat.Prime p ∧ 312 * (312 + 1) < p ∧ p < (312 + 1) ^ 2 :=
  ⟨97673, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_313 : ∃ p : ℕ, Nat.Prime p ∧ 313 * (313 + 1) < p ∧ p < (313 + 1) ^ 2 :=
  ⟨98297, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_314 : ∃ p : ℕ, Nat.Prime p ∧ 314 * (314 + 1) < p ∧ p < (314 + 1) ^ 2 :=
  ⟨98911, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_315 : ∃ p : ℕ, Nat.Prime p ∧ 315 * (315 + 1) < p ∧ p < (315 + 1) ^ 2 :=
  ⟨99551, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_316 : ∃ p : ℕ, Nat.Prime p ∧ 316 * (316 + 1) < p ∧ p < (316 + 1) ^ 2 :=
  ⟨100183, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_317 : ∃ p : ℕ, Nat.Prime p ∧ 317 * (317 + 1) < p ∧ p < (317 + 1) ^ 2 :=
  ⟨100811, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_318 : ∃ p : ℕ, Nat.Prime p ∧ 318 * (318 + 1) < p ∧ p < (318 + 1) ^ 2 :=
  ⟨101449, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_319 : ∃ p : ℕ, Nat.Prime p ∧ 319 * (319 + 1) < p ∧ p < (319 + 1) ^ 2 :=
  ⟨102101, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_320 : ∃ p : ℕ, Nat.Prime p ∧ 320 * (320 + 1) < p ∧ p < (320 + 1) ^ 2 :=
  ⟨102761, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_321 : ∃ p : ℕ, Nat.Prime p ∧ 321 * (321 + 1) < p ∧ p < (321 + 1) ^ 2 :=
  ⟨103387, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_322 : ∃ p : ℕ, Nat.Prime p ∧ 322 * (322 + 1) < p ∧ p < (322 + 1) ^ 2 :=
  ⟨104009, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_323 : ∃ p : ℕ, Nat.Prime p ∧ 323 * (323 + 1) < p ∧ p < (323 + 1) ^ 2 :=
  ⟨104659, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_324 : ∃ p : ℕ, Nat.Prime p ∧ 324 * (324 + 1) < p ∧ p < (324 + 1) ^ 2 :=
  ⟨105319, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_325 : ∃ p : ℕ, Nat.Prime p ∧ 325 * (325 + 1) < p ∧ p < (325 + 1) ^ 2 :=
  ⟨105953, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_326 : ∃ p : ℕ, Nat.Prime p ∧ 326 * (326 + 1) < p ∧ p < (326 + 1) ^ 2 :=
  ⟨106619, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_327 : ∃ p : ℕ, Nat.Prime p ∧ 327 * (327 + 1) < p ∧ p < (327 + 1) ^ 2 :=
  ⟨107269, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_328 : ∃ p : ℕ, Nat.Prime p ∧ 328 * (328 + 1) < p ∧ p < (328 + 1) ^ 2 :=
  ⟨107923, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_329 : ∃ p : ℕ, Nat.Prime p ∧ 329 * (329 + 1) < p ∧ p < (329 + 1) ^ 2 :=
  ⟨108571, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_330 : ∃ p : ℕ, Nat.Prime p ∧ 330 * (330 + 1) < p ∧ p < (330 + 1) ^ 2 :=
  ⟨109253, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_331 : ∃ p : ℕ, Nat.Prime p ∧ 331 * (331 + 1) < p ∧ p < (331 + 1) ^ 2 :=
  ⟨109897, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_332 : ∃ p : ℕ, Nat.Prime p ∧ 332 * (332 + 1) < p ∧ p < (332 + 1) ^ 2 :=
  ⟨110557, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_333 : ∃ p : ℕ, Nat.Prime p ∧ 333 * (333 + 1) < p ∧ p < (333 + 1) ^ 2 :=
  ⟨111227, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_334 : ∃ p : ℕ, Nat.Prime p ∧ 334 * (334 + 1) < p ∧ p < (334 + 1) ^ 2 :=
  ⟨111893, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_335 : ∃ p : ℕ, Nat.Prime p ∧ 335 * (335 + 1) < p ∧ p < (335 + 1) ^ 2 :=
  ⟨112571, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_336 : ∃ p : ℕ, Nat.Prime p ∧ 336 * (336 + 1) < p ∧ p < (336 + 1) ^ 2 :=
  ⟨113233, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_337 : ∃ p : ℕ, Nat.Prime p ∧ 337 * (337 + 1) < p ∧ p < (337 + 1) ^ 2 :=
  ⟨113909, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_338 : ∃ p : ℕ, Nat.Prime p ∧ 338 * (338 + 1) < p ∧ p < (338 + 1) ^ 2 :=
  ⟨114593, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_339 : ∃ p : ℕ, Nat.Prime p ∧ 339 * (339 + 1) < p ∧ p < (339 + 1) ^ 2 :=
  ⟨115279, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_340 : ∃ p : ℕ, Nat.Prime p ∧ 340 * (340 + 1) < p ∧ p < (340 + 1) ^ 2 :=
  ⟨115963, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_341 : ∃ p : ℕ, Nat.Prime p ∧ 341 * (341 + 1) < p ∧ p < (341 + 1) ^ 2 :=
  ⟨116639, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_342 : ∃ p : ℕ, Nat.Prime p ∧ 342 * (342 + 1) < p ∧ p < (342 + 1) ^ 2 :=
  ⟨117307, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_343 : ∃ p : ℕ, Nat.Prime p ∧ 343 * (343 + 1) < p ∧ p < (343 + 1) ^ 2 :=
  ⟨118033, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_344 : ∃ p : ℕ, Nat.Prime p ∧ 344 * (344 + 1) < p ∧ p < (344 + 1) ^ 2 :=
  ⟨118681, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_345 : ∃ p : ℕ, Nat.Prime p ∧ 345 * (345 + 1) < p ∧ p < (345 + 1) ^ 2 :=
  ⟨119389, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_346 : ∃ p : ℕ, Nat.Prime p ∧ 346 * (346 + 1) < p ∧ p < (346 + 1) ^ 2 :=
  ⟨120067, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_347 : ∃ p : ℕ, Nat.Prime p ∧ 347 * (347 + 1) < p ∧ p < (347 + 1) ^ 2 :=
  ⟨120763, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_348 : ∃ p : ℕ, Nat.Prime p ∧ 348 * (348 + 1) < p ∧ p < (348 + 1) ^ 2 :=
  ⟨121453, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_349 : ∃ p : ℕ, Nat.Prime p ∧ 349 * (349 + 1) < p ∧ p < (349 + 1) ^ 2 :=
  ⟨122167, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_350 : ∃ p : ℕ, Nat.Prime p ∧ 350 * (350 + 1) < p ∧ p < (350 + 1) ^ 2 :=
  ⟨122861, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_351 : ∃ p : ℕ, Nat.Prime p ∧ 351 * (351 + 1) < p ∧ p < (351 + 1) ^ 2 :=
  ⟨123553, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_352 : ∃ p : ℕ, Nat.Prime p ∧ 352 * (352 + 1) < p ∧ p < (352 + 1) ^ 2 :=
  ⟨124277, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_353 : ∃ p : ℕ, Nat.Prime p ∧ 353 * (353 + 1) < p ∧ p < (353 + 1) ^ 2 :=
  ⟨124979, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_354 : ∃ p : ℕ, Nat.Prime p ∧ 354 * (354 + 1) < p ∧ p < (354 + 1) ^ 2 :=
  ⟨125683, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_355 : ∃ p : ℕ, Nat.Prime p ∧ 355 * (355 + 1) < p ∧ p < (355 + 1) ^ 2 :=
  ⟨126397, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_356 : ∃ p : ℕ, Nat.Prime p ∧ 356 * (356 + 1) < p ∧ p < (356 + 1) ^ 2 :=
  ⟨127103, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_357 : ∃ p : ℕ, Nat.Prime p ∧ 357 * (357 + 1) < p ∧ p < (357 + 1) ^ 2 :=
  ⟨127807, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_358 : ∃ p : ℕ, Nat.Prime p ∧ 358 * (358 + 1) < p ∧ p < (358 + 1) ^ 2 :=
  ⟨128549, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_359 : ∃ p : ℕ, Nat.Prime p ∧ 359 * (359 + 1) < p ∧ p < (359 + 1) ^ 2 :=
  ⟨129263, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_360 : ∃ p : ℕ, Nat.Prime p ∧ 360 * (360 + 1) < p ∧ p < (360 + 1) ^ 2 :=
  ⟨129967, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_361 : ∃ p : ℕ, Nat.Prime p ∧ 361 * (361 + 1) < p ∧ p < (361 + 1) ^ 2 :=
  ⟨130687, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_362 : ∃ p : ℕ, Nat.Prime p ∧ 362 * (362 + 1) < p ∧ p < (362 + 1) ^ 2 :=
  ⟨131413, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_363 : ∃ p : ℕ, Nat.Prime p ∧ 363 * (363 + 1) < p ∧ p < (363 + 1) ^ 2 :=
  ⟨132137, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_364 : ∃ p : ℕ, Nat.Prime p ∧ 364 * (364 + 1) < p ∧ p < (364 + 1) ^ 2 :=
  ⟨132863, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_365 : ∃ p : ℕ, Nat.Prime p ∧ 365 * (365 + 1) < p ∧ p < (365 + 1) ^ 2 :=
  ⟨133597, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_366 : ∃ p : ℕ, Nat.Prime p ∧ 366 * (366 + 1) < p ∧ p < (366 + 1) ^ 2 :=
  ⟨134327, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_367 : ∃ p : ℕ, Nat.Prime p ∧ 367 * (367 + 1) < p ∧ p < (367 + 1) ^ 2 :=
  ⟨135059, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_368 : ∃ p : ℕ, Nat.Prime p ∧ 368 * (368 + 1) < p ∧ p < (368 + 1) ^ 2 :=
  ⟨135799, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_369 : ∃ p : ℕ, Nat.Prime p ∧ 369 * (369 + 1) < p ∧ p < (369 + 1) ^ 2 :=
  ⟨136531, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_370 : ∃ p : ℕ, Nat.Prime p ∧ 370 * (370 + 1) < p ∧ p < (370 + 1) ^ 2 :=
  ⟨137273, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_371 : ∃ p : ℕ, Nat.Prime p ∧ 371 * (371 + 1) < p ∧ p < (371 + 1) ^ 2 :=
  ⟨138041, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_372 : ∃ p : ℕ, Nat.Prime p ∧ 372 * (372 + 1) < p ∧ p < (372 + 1) ^ 2 :=
  ⟨138763, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_373 : ∃ p : ℕ, Nat.Prime p ∧ 373 * (373 + 1) < p ∧ p < (373 + 1) ^ 2 :=
  ⟨139511, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_374 : ∃ p : ℕ, Nat.Prime p ∧ 374 * (374 + 1) < p ∧ p < (374 + 1) ^ 2 :=
  ⟨140263, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_375 : ∃ p : ℕ, Nat.Prime p ∧ 375 * (375 + 1) < p ∧ p < (375 + 1) ^ 2 :=
  ⟨141023, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_376 : ∃ p : ℕ, Nat.Prime p ∧ 376 * (376 + 1) < p ∧ p < (376 + 1) ^ 2 :=
  ⟨141761, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_377 : ∃ p : ℕ, Nat.Prime p ∧ 377 * (377 + 1) < p ∧ p < (377 + 1) ^ 2 :=
  ⟨142529, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_378 : ∃ p : ℕ, Nat.Prime p ∧ 378 * (378 + 1) < p ∧ p < (378 + 1) ^ 2 :=
  ⟨143263, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_379 : ∃ p : ℕ, Nat.Prime p ∧ 379 * (379 + 1) < p ∧ p < (379 + 1) ^ 2 :=
  ⟨144031, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_380 : ∃ p : ℕ, Nat.Prime p ∧ 380 * (380 + 1) < p ∧ p < (380 + 1) ^ 2 :=
  ⟨144791, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_381 : ∃ p : ℕ, Nat.Prime p ∧ 381 * (381 + 1) < p ∧ p < (381 + 1) ^ 2 :=
  ⟨145543, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_382 : ∃ p : ℕ, Nat.Prime p ∧ 382 * (382 + 1) < p ∧ p < (382 + 1) ^ 2 :=
  ⟨146309, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_383 : ∃ p : ℕ, Nat.Prime p ∧ 383 * (383 + 1) < p ∧ p < (383 + 1) ^ 2 :=
  ⟨147073, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_384 : ∃ p : ℕ, Nat.Prime p ∧ 384 * (384 + 1) < p ∧ p < (384 + 1) ^ 2 :=
  ⟨147853, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_385 : ∃ p : ℕ, Nat.Prime p ∧ 385 * (385 + 1) < p ∧ p < (385 + 1) ^ 2 :=
  ⟨148627, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_386 : ∃ p : ℕ, Nat.Prime p ∧ 386 * (386 + 1) < p ∧ p < (386 + 1) ^ 2 :=
  ⟨149393, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_387 : ∃ p : ℕ, Nat.Prime p ∧ 387 * (387 + 1) < p ∧ p < (387 + 1) ^ 2 :=
  ⟨150169, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_388 : ∃ p : ℕ, Nat.Prime p ∧ 388 * (388 + 1) < p ∧ p < (388 + 1) ^ 2 :=
  ⟨150959, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_389 : ∃ p : ℕ, Nat.Prime p ∧ 389 * (389 + 1) < p ∧ p < (389 + 1) ^ 2 :=
  ⟨151717, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_390 : ∃ p : ℕ, Nat.Prime p ∧ 390 * (390 + 1) < p ∧ p < (390 + 1) ^ 2 :=
  ⟨152501, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_391 : ∃ p : ℕ, Nat.Prime p ∧ 391 * (391 + 1) < p ∧ p < (391 + 1) ^ 2 :=
  ⟨153277, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_392 : ∃ p : ℕ, Nat.Prime p ∧ 392 * (392 + 1) < p ∧ p < (392 + 1) ^ 2 :=
  ⟨154057, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_393 : ∃ p : ℕ, Nat.Prime p ∧ 393 * (393 + 1) < p ∧ p < (393 + 1) ^ 2 :=
  ⟨154849, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_394 : ∃ p : ℕ, Nat.Prime p ∧ 394 * (394 + 1) < p ∧ p < (394 + 1) ^ 2 :=
  ⟨155653, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_395 : ∃ p : ℕ, Nat.Prime p ∧ 395 * (395 + 1) < p ∧ p < (395 + 1) ^ 2 :=
  ⟨156421, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_396 : ∃ p : ℕ, Nat.Prime p ∧ 396 * (396 + 1) < p ∧ p < (396 + 1) ^ 2 :=
  ⟨157217, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_397 : ∃ p : ℕ, Nat.Prime p ∧ 397 * (397 + 1) < p ∧ p < (397 + 1) ^ 2 :=
  ⟨158009, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_398 : ∃ p : ℕ, Nat.Prime p ∧ 398 * (398 + 1) < p ∧ p < (398 + 1) ^ 2 :=
  ⟨158803, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_399 : ∃ p : ℕ, Nat.Prime p ∧ 399 * (399 + 1) < p ∧ p < (399 + 1) ^ 2 :=
  ⟨159617, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_400 : ∃ p : ℕ, Nat.Prime p ∧ 400 * (400 + 1) < p ∧ p < (400 + 1) ^ 2 :=
  ⟨160403, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_401 : ∃ p : ℕ, Nat.Prime p ∧ 401 * (401 + 1) < p ∧ p < (401 + 1) ^ 2 :=
  ⟨161221, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_402 : ∃ p : ℕ, Nat.Prime p ∧ 402 * (402 + 1) < p ∧ p < (402 + 1) ^ 2 :=
  ⟨162007, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_403 : ∃ p : ℕ, Nat.Prime p ∧ 403 * (403 + 1) < p ∧ p < (403 + 1) ^ 2 :=
  ⟨162821, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_404 : ∃ p : ℕ, Nat.Prime p ∧ 404 * (404 + 1) < p ∧ p < (404 + 1) ^ 2 :=
  ⟨163621, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_405 : ∃ p : ℕ, Nat.Prime p ∧ 405 * (405 + 1) < p ∧ p < (405 + 1) ^ 2 :=
  ⟨164431, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_406 : ∃ p : ℕ, Nat.Prime p ∧ 406 * (406 + 1) < p ∧ p < (406 + 1) ^ 2 :=
  ⟨165247, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_407 : ∃ p : ℕ, Nat.Prime p ∧ 407 * (407 + 1) < p ∧ p < (407 + 1) ^ 2 :=
  ⟨166063, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_408 : ∃ p : ℕ, Nat.Prime p ∧ 408 * (408 + 1) < p ∧ p < (408 + 1) ^ 2 :=
  ⟨166909, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_409 : ∃ p : ℕ, Nat.Prime p ∧ 409 * (409 + 1) < p ∧ p < (409 + 1) ^ 2 :=
  ⟨167711, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_410 : ∃ p : ℕ, Nat.Prime p ∧ 410 * (410 + 1) < p ∧ p < (410 + 1) ^ 2 :=
  ⟨168523, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_411 : ∃ p : ℕ, Nat.Prime p ∧ 411 * (411 + 1) < p ∧ p < (411 + 1) ^ 2 :=
  ⟨169339, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_412 : ∃ p : ℕ, Nat.Prime p ∧ 412 * (412 + 1) < p ∧ p < (412 + 1) ^ 2 :=
  ⟨170167, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_413 : ∃ p : ℕ, Nat.Prime p ∧ 413 * (413 + 1) < p ∧ p < (413 + 1) ^ 2 :=
  ⟨171007, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_414 : ∃ p : ℕ, Nat.Prime p ∧ 414 * (414 + 1) < p ∧ p < (414 + 1) ^ 2 :=
  ⟨171811, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_415 : ∃ p : ℕ, Nat.Prime p ∧ 415 * (415 + 1) < p ∧ p < (415 + 1) ^ 2 :=
  ⟨172643, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_416 : ∃ p : ℕ, Nat.Prime p ∧ 416 * (416 + 1) < p ∧ p < (416 + 1) ^ 2 :=
  ⟨173473, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_417 : ∃ p : ℕ, Nat.Prime p ∧ 417 * (417 + 1) < p ∧ p < (417 + 1) ^ 2 :=
  ⟨174311, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_418 : ∃ p : ℕ, Nat.Prime p ∧ 418 * (418 + 1) < p ∧ p < (418 + 1) ^ 2 :=
  ⟨175211, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_419 : ∃ p : ℕ, Nat.Prime p ∧ 419 * (419 + 1) < p ∧ p < (419 + 1) ^ 2 :=
  ⟨175991, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_420 : ∃ p : ℕ, Nat.Prime p ∧ 420 * (420 + 1) < p ∧ p < (420 + 1) ^ 2 :=
  ⟨176849, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_421 : ∃ p : ℕ, Nat.Prime p ∧ 421 * (421 + 1) < p ∧ p < (421 + 1) ^ 2 :=
  ⟨177677, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_422 : ∃ p : ℕ, Nat.Prime p ∧ 422 * (422 + 1) < p ∧ p < (422 + 1) ^ 2 :=
  ⟨178513, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_423 : ∃ p : ℕ, Nat.Prime p ∧ 423 * (423 + 1) < p ∧ p < (423 + 1) ^ 2 :=
  ⟨179357, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_424 : ∃ p : ℕ, Nat.Prime p ∧ 424 * (424 + 1) < p ∧ p < (424 + 1) ^ 2 :=
  ⟨180211, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_425 : ∃ p : ℕ, Nat.Prime p ∧ 425 * (425 + 1) < p ∧ p < (425 + 1) ^ 2 :=
  ⟨181061, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_426 : ∃ p : ℕ, Nat.Prime p ∧ 426 * (426 + 1) < p ∧ p < (426 + 1) ^ 2 :=
  ⟨181903, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_427 : ∃ p : ℕ, Nat.Prime p ∧ 427 * (427 + 1) < p ∧ p < (427 + 1) ^ 2 :=
  ⟨182773, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_428 : ∃ p : ℕ, Nat.Prime p ∧ 428 * (428 + 1) < p ∧ p < (428 + 1) ^ 2 :=
  ⟨183637, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_429 : ∃ p : ℕ, Nat.Prime p ∧ 429 * (429 + 1) < p ∧ p < (429 + 1) ^ 2 :=
  ⟨184477, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_430 : ∃ p : ℕ, Nat.Prime p ∧ 430 * (430 + 1) < p ∧ p < (430 + 1) ^ 2 :=
  ⟨185359, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_431 : ∃ p : ℕ, Nat.Prime p ∧ 431 * (431 + 1) < p ∧ p < (431 + 1) ^ 2 :=
  ⟨186211, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_432 : ∃ p : ℕ, Nat.Prime p ∧ 432 * (432 + 1) < p ∧ p < (432 + 1) ^ 2 :=
  ⟨187067, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_433 : ∃ p : ℕ, Nat.Prime p ∧ 433 * (433 + 1) < p ∧ p < (433 + 1) ^ 2 :=
  ⟨187927, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_434 : ∃ p : ℕ, Nat.Prime p ∧ 434 * (434 + 1) < p ∧ p < (434 + 1) ^ 2 :=
  ⟨188791, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_435 : ∃ p : ℕ, Nat.Prime p ∧ 435 * (435 + 1) < p ∧ p < (435 + 1) ^ 2 :=
  ⟨189661, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_436 : ∃ p : ℕ, Nat.Prime p ∧ 436 * (436 + 1) < p ∧ p < (436 + 1) ^ 2 :=
  ⟨190537, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_437 : ∃ p : ℕ, Nat.Prime p ∧ 437 * (437 + 1) < p ∧ p < (437 + 1) ^ 2 :=
  ⟨191413, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_438 : ∃ p : ℕ, Nat.Prime p ∧ 438 * (438 + 1) < p ∧ p < (438 + 1) ^ 2 :=
  ⟨192307, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_439 : ∃ p : ℕ, Nat.Prime p ∧ 439 * (439 + 1) < p ∧ p < (439 + 1) ^ 2 :=
  ⟨193163, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_440 : ∃ p : ℕ, Nat.Prime p ∧ 440 * (440 + 1) < p ∧ p < (440 + 1) ^ 2 :=
  ⟨194057, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_441 : ∃ p : ℕ, Nat.Prime p ∧ 441 * (441 + 1) < p ∧ p < (441 + 1) ^ 2 :=
  ⟨194933, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_442 : ∃ p : ℕ, Nat.Prime p ∧ 442 * (442 + 1) < p ∧ p < (442 + 1) ^ 2 :=
  ⟨195809, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_443 : ∃ p : ℕ, Nat.Prime p ∧ 443 * (443 + 1) < p ∧ p < (443 + 1) ^ 2 :=
  ⟨196699, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_444 : ∃ p : ℕ, Nat.Prime p ∧ 444 * (444 + 1) < p ∧ p < (444 + 1) ^ 2 :=
  ⟨197597, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_445 : ∃ p : ℕ, Nat.Prime p ∧ 445 * (445 + 1) < p ∧ p < (445 + 1) ^ 2 :=
  ⟨198479, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_446 : ∃ p : ℕ, Nat.Prime p ∧ 446 * (446 + 1) < p ∧ p < (446 + 1) ^ 2 :=
  ⟨199373, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_447 : ∃ p : ℕ, Nat.Prime p ∧ 447 * (447 + 1) < p ∧ p < (447 + 1) ^ 2 :=
  ⟨200257, (lucas_prime 200257 10 [2, 2, 2, 2, 2, 2, 3, 7, 149] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_448 : ∃ p : ℕ, Nat.Prime p ∧ 448 * (448 + 1) < p ∧ p < (448 + 1) ^ 2 :=
  ⟨201163, (lucas_prime 201163 2 [2, 3, 13, 2579] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_449 : ∃ p : ℕ, Nat.Prime p ∧ 449 * (449 + 1) < p ∧ p < (449 + 1) ^ 2 :=
  ⟨202061, (lucas_prime 202061 2 [2, 2, 5, 10103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_450 : ∃ p : ℕ, Nat.Prime p ∧ 450 * (450 + 1) < p ∧ p < (450 + 1) ^ 2 :=
  ⟨202967, (lucas_prime 202967 5 [2, 101483] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩

private theorem block_301_325 (k : ℕ) (hlo : 301 ≤ k) (hhi : k ≤ 325) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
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
  · exact exists_321
  · exact exists_322
  · exact exists_323
  · exact exists_324
  · exact exists_325
private theorem block_326_350 (k : ℕ) (hlo : 326 ≤ k) (hhi : k ≤ 350) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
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
private theorem block_351_375 (k : ℕ) (hlo : 351 ≤ k) (hhi : k ≤ 375) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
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
private theorem block_376_400 (k : ℕ) (hlo : 376 ≤ k) (hhi : k ≤ 400) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_376
  · exact exists_377
  · exact exists_378
  · exact exists_379
  · exact exists_380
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
private theorem block_401_425 (k : ℕ) (hlo : 401 ≤ k) (hhi : k ≤ 425) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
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
  · exact exists_421
  · exact exists_422
  · exact exists_423
  · exact exists_424
  · exact exists_425
private theorem block_426_450 (k : ℕ) (hlo : 426 ≤ k) (hhi : k ≤ 450) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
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

private theorem of_range (k : ℕ) (hlo : 301 ≤ k) (hN : k ≤ 450) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
  rcases Nat.lt_or_ge k 326 with h326 | h326
  · exact block_301_325 k hlo (Nat.lt_succ_iff.mp h326) h0
  rcases Nat.lt_or_ge k 351 with h351 | h351
  · exact block_326_350 k h326 (Nat.lt_succ_iff.mp h351) h0
  rcases Nat.lt_or_ge k 376 with h376 | h376
  · exact block_351_375 k h351 (Nat.lt_succ_iff.mp h376) h0
  rcases Nat.lt_or_ge k 401 with h401 | h401
  · exact block_376_400 k h376 (Nat.lt_succ_iff.mp h401) h0
  rcases Nat.lt_or_ge k 426 with h426 | h426
  · exact block_401_425 k h401 (Nat.lt_succ_iff.mp h426) h0
  exact block_426_450 k h426 hN h0

def H1 : Prop := ∀ k : ℕ, 300 < k → k ≤ 450 → (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1)) → ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2

def H2 : Prop := ∀ k : ℕ, 450 < k → (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1)) → ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2

theorem H1_holds : H1 := by
  intro k hlo hhi h0
  have hl : 301 ≤ k := by omega
  exact of_range k hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a285786_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hlo a0
  by_cases hle : k ≤ 450
  · exact h1 k hlo hle a0
  · exact h2 k (by omega) a0

end OMA.R_oeis_a285786_R1_H2_R1_H1_R1_H2_R1
