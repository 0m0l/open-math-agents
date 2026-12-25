import OMAReductions.R_oeis_a292084_R1_H1_R1_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a292084.R1.H1.R1.H1.R1 at n = 450 (cases in [301, 450]). -/

namespace OMA.R_oeis_a292084_R1_H1_R1_H1_R1_H2_R1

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

private theorem exists_301 (hm : 301 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 301 - 1) * q :=
  by omega
private theorem exists_302 (hm : 302 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 302 - 1) * q :=
  ⟨3919, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 (hm : 303 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 303 - 1) * q :=
  by omega
private theorem exists_304 (hm : 304 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 304 - 1) * q :=
  ⟨27011, 89, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_305 (hm : 305 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 305 - 1) * q :=
  by omega
private theorem exists_306 (hm : 306 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 306 - 1) * q :=
  ⟨29633, 97, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 (hm : 307 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 307 - 1) * q :=
  by omega
private theorem exists_308 (hm : 308 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 308 - 1) * q :=
  ⟨5227, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 (hm : 309 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 309 - 1) * q :=
  by omega
private theorem exists_310 (hm : 310 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 310 - 1) * q :=
  ⟨5261, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_311 (hm : 311 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 311 - 1) * q :=
  by omega
private theorem exists_312 (hm : 312 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 312 - 1) * q :=
  ⟨4049, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 (hm : 313 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 313 - 1) * q :=
  by omega
private theorem exists_314 (hm : 314 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 314 - 1) * q :=
  ⟨1567, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 (hm : 315 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 315 - 1) * q :=
  by omega
private theorem exists_316 (hm : 316 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 316 - 1) * q :=
  ⟨43223, 137, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 (hm : 317 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 317 - 1) * q :=
  by omega
private theorem exists_318 (hm : 318 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 318 - 1) * q :=
  ⟨4127, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 (hm : 319 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 319 - 1) * q :=
  by omega
private theorem exists_320 (hm : 320 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 320 - 1) * q :=
  ⟨1597, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_321 (hm : 321 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 321 - 1) * q :=
  by omega
private theorem exists_322 (hm : 322 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 322 - 1) * q :=
  ⟨1607, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 (hm : 323 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 323 - 1) * q :=
  by omega
private theorem exists_324 (hm : 324 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 324 - 1) * q :=
  ⟨11969, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_325 (hm : 325 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 325 - 1) * q :=
  by omega
private theorem exists_326 (hm : 326 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 326 - 1) * q :=
  ⟨1627, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 (hm : 327 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 327 - 1) * q :=
  by omega
private theorem exists_328 (hm : 328 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 328 - 1) * q :=
  ⟨1637, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 (hm : 329 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 329 - 1) * q :=
  by omega
private theorem exists_330 (hm : 330 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 330 - 1) * q :=
  ⟨4283, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_331 (hm : 331 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 331 - 1) * q :=
  by omega
private theorem exists_332 (hm : 332 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 332 - 1) * q :=
  ⟨1657, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 (hm : 333 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 333 - 1) * q :=
  by omega
private theorem exists_334 (hm : 334 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 334 - 1) * q :=
  ⟨1667, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 (hm : 335 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 335 - 1) * q :=
  by omega
private theorem exists_336 (hm : 336 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 336 - 1) * q :=
  ⟨12413, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 (hm : 337 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 337 - 1) * q :=
  by omega
private theorem exists_338 (hm : 338 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 338 - 1) * q :=
  ⟨5737, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 (hm : 339 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 339 - 1) * q :=
  by omega
private theorem exists_340 (hm : 340 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 340 - 1) * q :=
  ⟨1697, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 (hm : 341 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 341 - 1) * q :=
  by omega
private theorem exists_342 (hm : 342 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 342 - 1) * q :=
  ⟨37223, 109, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 (hm : 343 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 343 - 1) * q :=
  by omega
private theorem exists_344 (hm : 344 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 344 - 1) * q :=
  ⟨5839, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 (hm : 345 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 345 - 1) * q :=
  by omega
private theorem exists_346 (hm : 346 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 346 - 1) * q :=
  ⟨18311, 53, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 (hm : 347 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 347 - 1) * q :=
  by omega
private theorem exists_348 (hm : 348 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 348 - 1) * q :=
  ⟨4517, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 (hm : 349 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 349 - 1) * q :=
  by omega
private theorem exists_350 (hm : 350 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 350 - 1) * q :=
  ⟨1747, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_351 (hm : 351 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 351 - 1) * q :=
  by omega
private theorem exists_352 (hm : 352 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 352 - 1) * q :=
  ⟨10193, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 (hm : 353 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 353 - 1) * q :=
  by omega
private theorem exists_354 (hm : 354 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 354 - 1) * q :=
  ⟨21563, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 (hm : 355 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 355 - 1) * q :=
  by omega
private theorem exists_356 (hm : 356 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 356 - 1) * q :=
  ⟨1777, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 (hm : 357 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 357 - 1) * q :=
  by omega
private theorem exists_358 (hm : 358 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 358 - 1) * q :=
  ⟨1787, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 (hm : 359 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 359 - 1) * q :=
  by omega
private theorem exists_360 (hm : 360 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 360 - 1) * q :=
  ⟨4673, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 (hm : 361 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 361 - 1) * q :=
  by omega
private theorem exists_362 (hm : 362 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 362 - 1) * q :=
  ⟨14821, 41, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 (hm : 363 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 363 - 1) * q :=
  by omega
private theorem exists_364 (hm : 364 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 364 - 1) * q :=
  ⟨36713, 101, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 (hm : 365 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 365 - 1) * q :=
  by omega
private theorem exists_366 (hm : 366 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 366 - 1) * q :=
  ⟨4751, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_367 (hm : 367 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 367 - 1) * q :=
  by omega
private theorem exists_368 (hm : 368 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 368 - 1) * q :=
  ⟨6247, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_369 (hm : 369 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 369 - 1) * q :=
  by omega
private theorem exists_370 (hm : 370 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 370 - 1) * q :=
  ⟨1847, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 (hm : 371 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 371 - 1) * q :=
  by omega
private theorem exists_372 (hm : 372 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 372 - 1) * q :=
  ⟨40493, 109, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_373 (hm : 373 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 373 - 1) * q :=
  by omega
private theorem exists_374 (hm : 374 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 374 - 1) * q :=
  ⟨1867, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 (hm : 375 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 375 - 1) * q :=
  by omega
private theorem exists_376 (hm : 376 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 376 - 1) * q :=
  ⟨1877, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_377 (hm : 377 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 377 - 1) * q :=
  by omega
private theorem exists_378 (hm : 378 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 378 - 1) * q :=
  ⟨13967, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 (hm : 379 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 379 - 1) * q :=
  by omega
private theorem exists_380 (hm : 380 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 380 - 1) * q :=
  ⟨4933, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 (hm : 381 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 381 - 1) * q :=
  by omega
private theorem exists_382 (hm : 382 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 382 - 1) * q :=
  ⟨1907, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 (hm : 383 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 383 - 1) * q :=
  by omega
private theorem exists_384 (hm : 384 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 384 - 1) * q :=
  ⟨37199, 97, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_385 (hm : 385 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 385 - 1) * q :=
  by omega
private theorem exists_386 (hm : 386 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 386 - 1) * q :=
  ⟨5011, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 (hm : 387 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 387 - 1) * q :=
  by omega
private theorem exists_388 (hm : 388 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 388 - 1) * q :=
  ⟨15887, 41, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 (hm : 389 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 389 - 1) * q :=
  by omega
private theorem exists_390 (hm : 390 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 390 - 1) * q :=
  ⟨14411, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_391 (hm : 391 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 391 - 1) * q :=
  by omega
private theorem exists_392 (hm : 392 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 392 - 1) * q :=
  ⟨11353, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 (hm : 393 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 393 - 1) * q :=
  by omega
private theorem exists_394 (hm : 394 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 394 - 1) * q :=
  ⟨6689, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_395 (hm : 395 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 395 - 1) * q :=
  by omega
private theorem exists_396 (hm : 396 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 396 - 1) * q :=
  ⟨14633, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_397 (hm : 397 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 397 - 1) * q :=
  by omega
private theorem exists_398 (hm : 398 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 398 - 1) * q :=
  ⟨1987, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 (hm : 399 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 399 - 1) * q :=
  by omega
private theorem exists_400 (hm : 400 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 400 - 1) * q :=
  ⟨1997, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_401 (hm : 401 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 401 - 1) * q :=
  by omega
private theorem exists_402 (hm : 402 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 402 - 1) * q :=
  ⟨72671, 181, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 (hm : 403 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 403 - 1) * q :=
  by omega
private theorem exists_404 (hm : 404 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 404 - 1) * q :=
  ⟨2017, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 (hm : 405 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 405 - 1) * q :=
  by omega
private theorem exists_406 (hm : 406 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 406 - 1) * q :=
  ⟨2027, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 (hm : 407 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 407 - 1) * q :=
  by omega
private theorem exists_408 (hm : 408 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 408 - 1) * q :=
  ⟨5297, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 (hm : 409 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 409 - 1) * q :=
  by omega
private theorem exists_410 (hm : 410 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 410 - 1) * q :=
  ⟨5323, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 (hm : 411 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 411 - 1) * q :=
  by omega
private theorem exists_412 (hm : 412 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 412 - 1) * q :=
  ⟨11933, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 (hm : 413 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 413 - 1) * q :=
  by omega
private theorem exists_414 (hm : 414 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 414 - 1) * q :=
  ⟨15299, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 (hm : 415 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 415 - 1) * q :=
  by omega
private theorem exists_416 (hm : 416 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 416 - 1) * q :=
  ⟨12049, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 (hm : 417 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 417 - 1) * q :=
  by omega
private theorem exists_418 (hm : 418 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 418 - 1) * q :=
  ⟨2087, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 (hm : 419 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 419 - 1) * q :=
  by omega
private theorem exists_420 (hm : 420 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 420 - 1) * q :=
  ⟨25589, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 (hm : 421 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 421 - 1) * q :=
  by omega
private theorem exists_422 (hm : 422 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 422 - 1) * q :=
  ⟨5479, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 (hm : 423 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 423 - 1) * q :=
  by omega
private theorem exists_424 (hm : 424 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 424 - 1) * q :=
  ⟨12281, 29, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 (hm : 425 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 425 - 1) * q :=
  by omega
private theorem exists_426 (hm : 426 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 426 - 1) * q :=
  ⟨5531, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 (hm : 427 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 427 - 1) * q :=
  by omega
private theorem exists_428 (hm : 428 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 428 - 1) * q :=
  ⟨2137, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 (hm : 429 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 429 - 1) * q :=
  by omega
private theorem exists_430 (hm : 430 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 430 - 1) * q :=
  ⟨17609, 41, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 (hm : 431 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 431 - 1) * q :=
  by omega
private theorem exists_432 (hm : 432 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 432 - 1) * q :=
  ⟨26321, 61, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 (hm : 433 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 433 - 1) * q :=
  by omega
private theorem exists_434 (hm : 434 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 434 - 1) * q :=
  ⟨7369, 17, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 (hm : 435 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 435 - 1) * q :=
  by omega
private theorem exists_436 (hm : 436 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 436 - 1) * q :=
  ⟨23081, 53, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 (hm : 437 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 437 - 1) * q :=
  by omega
private theorem exists_438 (hm : 438 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 438 - 1) * q :=
  ⟨16187, 37, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 (hm : 439 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 439 - 1) * q :=
  by omega
private theorem exists_440 (hm : 440 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 440 - 1) * q :=
  ⟨23293, 53, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 (hm : 441 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 441 - 1) * q :=
  by omega
private theorem exists_442 (hm : 442 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 442 - 1) * q :=
  ⟨2207, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 (hm : 443 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 443 - 1) * q :=
  by omega
private theorem exists_444 (hm : 444 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 444 - 1) * q :=
  ⟨43019, 97, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 (hm : 445 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 445 - 1) * q :=
  by omega
private theorem exists_446 (hm : 446 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 446 - 1) * q :=
  ⟨5791, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 (hm : 447 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 447 - 1) * q :=
  by omega
private theorem exists_448 (hm : 448 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 448 - 1) * q :=
  ⟨2237, 5, (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 (hm : 449 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 449 - 1) * q :=
  by omega
private theorem exists_450 (hm : 450 % 2 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * 450 - 1) * q :=
  ⟨5843, 13, (by norm_num), by norm_num, by norm_num, by norm_num⟩

private theorem block_301_325 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 325) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_301 h0
  · exact exists_302 h0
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
private theorem block_326_350 (n : ℕ) (hlo : 326 ≤ n) (hhi : n ≤ 350) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_326 h0
  · exact exists_327 h0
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
private theorem block_351_375 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 375) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_351 h0
  · exact exists_352 h0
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
private theorem block_376_400 (n : ℕ) (hlo : 376 ≤ n) (hhi : n ≤ 400) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_376 h0
  · exact exists_377 h0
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
private theorem block_401_425 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 425) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_401 h0
  · exact exists_402 h0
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
private theorem block_426_450 (n : ℕ) (hlo : 426 ≤ n) (hhi : n ≤ 450) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  interval_cases n
  · exact exists_426 h0
  · exact exists_427 h0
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

private theorem of_range (n : ℕ) (hlo : 301 ≤ n) (hN : n ≤ 450) (h0 : n % 2 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q := by
  rcases Nat.lt_or_ge n 326 with h326 | h326
  · exact block_301_325 n hlo (Nat.lt_succ_iff.mp h326) h0
  rcases Nat.lt_or_ge n 351 with h351 | h351
  · exact block_326_350 n h326 (Nat.lt_succ_iff.mp h351) h0
  rcases Nat.lt_or_ge n 376 with h376 | h376
  · exact block_351_375 n h351 (Nat.lt_succ_iff.mp h376) h0
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact block_376_400 n h376 (Nat.lt_succ_iff.mp h401) h0
  rcases Nat.lt_or_ge n 426 with h426 | h426
  · exact block_401_425 n h401 (Nat.lt_succ_iff.mp h426) h0
  exact block_426_450 n h426 hN h0

def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 450 → n % 2 = 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q

def H2 : Prop := ∀ n : ℕ, 450 < n → n % 2 = 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ 2 * p + 1 = (2 * n - 1) * q

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 301 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a292084_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 450
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a292084_R1_H1_R1_H1_R1_H2_R1
