import OMAReductions.R_oeis_a083382_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a083382.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1 at m = 530 (cases in [381, 530]). -/

namespace OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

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


private theorem exists_381 : ∃ p : ℕ, p.Prime ∧ (381 - 1) * 381 < p ∧ p < 381 * 381 :=
  ⟨144791, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_382 : ∃ p : ℕ, p.Prime ∧ (382 - 1) * 382 < p ∧ p < 382 * 382 :=
  ⟨145543, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_383 : ∃ p : ℕ, p.Prime ∧ (383 - 1) * 383 < p ∧ p < 383 * 383 :=
  ⟨146309, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_384 : ∃ p : ℕ, p.Prime ∧ (384 - 1) * 384 < p ∧ p < 384 * 384 :=
  ⟨147073, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_385 : ∃ p : ℕ, p.Prime ∧ (385 - 1) * 385 < p ∧ p < 385 * 385 :=
  ⟨147853, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_386 : ∃ p : ℕ, p.Prime ∧ (386 - 1) * 386 < p ∧ p < 386 * 386 :=
  ⟨148627, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_387 : ∃ p : ℕ, p.Prime ∧ (387 - 1) * 387 < p ∧ p < 387 * 387 :=
  ⟨149393, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_388 : ∃ p : ℕ, p.Prime ∧ (388 - 1) * 388 < p ∧ p < 388 * 388 :=
  ⟨150169, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_389 : ∃ p : ℕ, p.Prime ∧ (389 - 1) * 389 < p ∧ p < 389 * 389 :=
  ⟨150959, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_390 : ∃ p : ℕ, p.Prime ∧ (390 - 1) * 390 < p ∧ p < 390 * 390 :=
  ⟨151717, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_391 : ∃ p : ℕ, p.Prime ∧ (391 - 1) * 391 < p ∧ p < 391 * 391 :=
  ⟨152501, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_392 : ∃ p : ℕ, p.Prime ∧ (392 - 1) * 392 < p ∧ p < 392 * 392 :=
  ⟨153277, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_393 : ∃ p : ℕ, p.Prime ∧ (393 - 1) * 393 < p ∧ p < 393 * 393 :=
  ⟨154057, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_394 : ∃ p : ℕ, p.Prime ∧ (394 - 1) * 394 < p ∧ p < 394 * 394 :=
  ⟨154849, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_395 : ∃ p : ℕ, p.Prime ∧ (395 - 1) * 395 < p ∧ p < 395 * 395 :=
  ⟨155653, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_396 : ∃ p : ℕ, p.Prime ∧ (396 - 1) * 396 < p ∧ p < 396 * 396 :=
  ⟨156421, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_397 : ∃ p : ℕ, p.Prime ∧ (397 - 1) * 397 < p ∧ p < 397 * 397 :=
  ⟨157217, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_398 : ∃ p : ℕ, p.Prime ∧ (398 - 1) * 398 < p ∧ p < 398 * 398 :=
  ⟨158009, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_399 : ∃ p : ℕ, p.Prime ∧ (399 - 1) * 399 < p ∧ p < 399 * 399 :=
  ⟨158803, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_400 : ∃ p : ℕ, p.Prime ∧ (400 - 1) * 400 < p ∧ p < 400 * 400 :=
  ⟨159617, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_401 : ∃ p : ℕ, p.Prime ∧ (401 - 1) * 401 < p ∧ p < 401 * 401 :=
  ⟨160403, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_402 : ∃ p : ℕ, p.Prime ∧ (402 - 1) * 402 < p ∧ p < 402 * 402 :=
  ⟨161221, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_403 : ∃ p : ℕ, p.Prime ∧ (403 - 1) * 403 < p ∧ p < 403 * 403 :=
  ⟨162007, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_404 : ∃ p : ℕ, p.Prime ∧ (404 - 1) * 404 < p ∧ p < 404 * 404 :=
  ⟨162821, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_405 : ∃ p : ℕ, p.Prime ∧ (405 - 1) * 405 < p ∧ p < 405 * 405 :=
  ⟨163621, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_406 : ∃ p : ℕ, p.Prime ∧ (406 - 1) * 406 < p ∧ p < 406 * 406 :=
  ⟨164431, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_407 : ∃ p : ℕ, p.Prime ∧ (407 - 1) * 407 < p ∧ p < 407 * 407 :=
  ⟨165247, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_408 : ∃ p : ℕ, p.Prime ∧ (408 - 1) * 408 < p ∧ p < 408 * 408 :=
  ⟨166063, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_409 : ∃ p : ℕ, p.Prime ∧ (409 - 1) * 409 < p ∧ p < 409 * 409 :=
  ⟨166909, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_410 : ∃ p : ℕ, p.Prime ∧ (410 - 1) * 410 < p ∧ p < 410 * 410 :=
  ⟨167711, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_411 : ∃ p : ℕ, p.Prime ∧ (411 - 1) * 411 < p ∧ p < 411 * 411 :=
  ⟨168523, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_412 : ∃ p : ℕ, p.Prime ∧ (412 - 1) * 412 < p ∧ p < 412 * 412 :=
  ⟨169339, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_413 : ∃ p : ℕ, p.Prime ∧ (413 - 1) * 413 < p ∧ p < 413 * 413 :=
  ⟨170167, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_414 : ∃ p : ℕ, p.Prime ∧ (414 - 1) * 414 < p ∧ p < 414 * 414 :=
  ⟨171007, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_415 : ∃ p : ℕ, p.Prime ∧ (415 - 1) * 415 < p ∧ p < 415 * 415 :=
  ⟨171811, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_416 : ∃ p : ℕ, p.Prime ∧ (416 - 1) * 416 < p ∧ p < 416 * 416 :=
  ⟨172643, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_417 : ∃ p : ℕ, p.Prime ∧ (417 - 1) * 417 < p ∧ p < 417 * 417 :=
  ⟨173473, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_418 : ∃ p : ℕ, p.Prime ∧ (418 - 1) * 418 < p ∧ p < 418 * 418 :=
  ⟨174311, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_419 : ∃ p : ℕ, p.Prime ∧ (419 - 1) * 419 < p ∧ p < 419 * 419 :=
  ⟨175211, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_420 : ∃ p : ℕ, p.Prime ∧ (420 - 1) * 420 < p ∧ p < 420 * 420 :=
  ⟨175991, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_421 : ∃ p : ℕ, p.Prime ∧ (421 - 1) * 421 < p ∧ p < 421 * 421 :=
  ⟨176849, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_422 : ∃ p : ℕ, p.Prime ∧ (422 - 1) * 422 < p ∧ p < 422 * 422 :=
  ⟨177677, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_423 : ∃ p : ℕ, p.Prime ∧ (423 - 1) * 423 < p ∧ p < 423 * 423 :=
  ⟨178513, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_424 : ∃ p : ℕ, p.Prime ∧ (424 - 1) * 424 < p ∧ p < 424 * 424 :=
  ⟨179357, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_425 : ∃ p : ℕ, p.Prime ∧ (425 - 1) * 425 < p ∧ p < 425 * 425 :=
  ⟨180211, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_426 : ∃ p : ℕ, p.Prime ∧ (426 - 1) * 426 < p ∧ p < 426 * 426 :=
  ⟨181061, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_427 : ∃ p : ℕ, p.Prime ∧ (427 - 1) * 427 < p ∧ p < 427 * 427 :=
  ⟨181903, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_428 : ∃ p : ℕ, p.Prime ∧ (428 - 1) * 428 < p ∧ p < 428 * 428 :=
  ⟨182773, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_429 : ∃ p : ℕ, p.Prime ∧ (429 - 1) * 429 < p ∧ p < 429 * 429 :=
  ⟨183637, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_430 : ∃ p : ℕ, p.Prime ∧ (430 - 1) * 430 < p ∧ p < 430 * 430 :=
  ⟨184477, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_431 : ∃ p : ℕ, p.Prime ∧ (431 - 1) * 431 < p ∧ p < 431 * 431 :=
  ⟨185359, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_432 : ∃ p : ℕ, p.Prime ∧ (432 - 1) * 432 < p ∧ p < 432 * 432 :=
  ⟨186211, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_433 : ∃ p : ℕ, p.Prime ∧ (433 - 1) * 433 < p ∧ p < 433 * 433 :=
  ⟨187067, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_434 : ∃ p : ℕ, p.Prime ∧ (434 - 1) * 434 < p ∧ p < 434 * 434 :=
  ⟨187927, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_435 : ∃ p : ℕ, p.Prime ∧ (435 - 1) * 435 < p ∧ p < 435 * 435 :=
  ⟨188791, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_436 : ∃ p : ℕ, p.Prime ∧ (436 - 1) * 436 < p ∧ p < 436 * 436 :=
  ⟨189661, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_437 : ∃ p : ℕ, p.Prime ∧ (437 - 1) * 437 < p ∧ p < 437 * 437 :=
  ⟨190537, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_438 : ∃ p : ℕ, p.Prime ∧ (438 - 1) * 438 < p ∧ p < 438 * 438 :=
  ⟨191413, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_439 : ∃ p : ℕ, p.Prime ∧ (439 - 1) * 439 < p ∧ p < 439 * 439 :=
  ⟨192307, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_440 : ∃ p : ℕ, p.Prime ∧ (440 - 1) * 440 < p ∧ p < 440 * 440 :=
  ⟨193163, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_441 : ∃ p : ℕ, p.Prime ∧ (441 - 1) * 441 < p ∧ p < 441 * 441 :=
  ⟨194057, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_442 : ∃ p : ℕ, p.Prime ∧ (442 - 1) * 442 < p ∧ p < 442 * 442 :=
  ⟨194933, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_443 : ∃ p : ℕ, p.Prime ∧ (443 - 1) * 443 < p ∧ p < 443 * 443 :=
  ⟨195809, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_444 : ∃ p : ℕ, p.Prime ∧ (444 - 1) * 444 < p ∧ p < 444 * 444 :=
  ⟨196699, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_445 : ∃ p : ℕ, p.Prime ∧ (445 - 1) * 445 < p ∧ p < 445 * 445 :=
  ⟨197597, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_446 : ∃ p : ℕ, p.Prime ∧ (446 - 1) * 446 < p ∧ p < 446 * 446 :=
  ⟨198479, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_447 : ∃ p : ℕ, p.Prime ∧ (447 - 1) * 447 < p ∧ p < 447 * 447 :=
  ⟨199373, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_448 : ∃ p : ℕ, p.Prime ∧ (448 - 1) * 448 < p ∧ p < 448 * 448 :=
  ⟨200257, (lucas_prime 200257 10 [2, 2, 2, 2, 2, 2, 3, 7, 149] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_449 : ∃ p : ℕ, p.Prime ∧ (449 - 1) * 449 < p ∧ p < 449 * 449 :=
  ⟨201163, (lucas_prime 201163 2 [2, 3, 13, 2579] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_450 : ∃ p : ℕ, p.Prime ∧ (450 - 1) * 450 < p ∧ p < 450 * 450 :=
  ⟨202061, (lucas_prime 202061 2 [2, 2, 5, 10103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_451 : ∃ p : ℕ, p.Prime ∧ (451 - 1) * 451 < p ∧ p < 451 * 451 :=
  ⟨202967, (lucas_prime 202967 5 [2, 101483] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_452 : ∃ p : ℕ, p.Prime ∧ (452 - 1) * 452 < p ∧ p < 452 * 452 :=
  ⟨203857, (lucas_prime 203857 5 [2, 2, 2, 2, 3, 31, 137] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_453 : ∃ p : ℕ, p.Prime ∧ (453 - 1) * 453 < p ∧ p < 453 * 453 :=
  ⟨204781, (lucas_prime 204781 2 [2, 2, 3, 5, 3413] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_454 : ∃ p : ℕ, p.Prime ∧ (454 - 1) * 454 < p ∧ p < 454 * 454 :=
  ⟨205663, (lucas_prime 205663 3 [2, 3, 151, 227] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_455 : ∃ p : ℕ, p.Prime ∧ (455 - 1) * 455 < p ∧ p < 455 * 455 :=
  ⟨206593, (lucas_prime 206593 10 [2, 2, 2, 2, 2, 2, 2, 2, 3, 269] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_456 : ∃ p : ℕ, p.Prime ∧ (456 - 1) * 456 < p ∧ p < 456 * 456 :=
  ⟨207481, (lucas_prime 207481 31 [2, 2, 2, 3, 5, 7, 13, 19] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_457 : ∃ p : ℕ, p.Prime ∧ (457 - 1) * 457 < p ∧ p < 457 * 457 :=
  ⟨208393, (lucas_prime 208393 5 [2, 2, 2, 3, 19, 457] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_458 : ∃ p : ℕ, p.Prime ∧ (458 - 1) * 458 < p ∧ p < 458 * 458 :=
  ⟨209311, (lucas_prime 209311 11 [2, 3, 5, 6977] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_459 : ∃ p : ℕ, p.Prime ∧ (459 - 1) * 459 < p ∧ p < 459 * 459 :=
  ⟨210229, (lucas_prime 210229 2 [2, 2, 3, 17519] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_460 : ∃ p : ℕ, p.Prime ∧ (460 - 1) * 460 < p ∧ p < 460 * 460 :=
  ⟨211151, (lucas_prime 211151 13 [2, 5, 5, 41, 103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_461 : ∃ p : ℕ, p.Prime ∧ (461 - 1) * 461 < p ∧ p < 461 * 461 :=
  ⟨212081, (lucas_prime 212081 3 [2, 2, 2, 2, 5, 11, 241] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_462 : ∃ p : ℕ, p.Prime ∧ (462 - 1) * 462 < p ∧ p < 462 * 462 :=
  ⟨212987, (lucas_prime 212987 2 [2, 109, 977] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_463 : ∃ p : ℕ, p.Prime ∧ (463 - 1) * 463 < p ∧ p < 463 * 463 :=
  ⟨213919, (lucas_prime 213919 3 [2, 3, 101, 353] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_464 : ∃ p : ℕ, p.Prime ∧ (464 - 1) * 464 < p ∧ p < 464 * 464 :=
  ⟨214849, (lucas_prime 214849 17 [2, 2, 2, 2, 2, 2, 3, 3, 373] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_465 : ∃ p : ℕ, p.Prime ∧ (465 - 1) * 465 < p ∧ p < 465 * 465 :=
  ⟨215767, (lucas_prime 215767 3 [2, 3, 3, 11987] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_466 : ∃ p : ℕ, p.Prime ∧ (466 - 1) * 466 < p ∧ p < 466 * 466 :=
  ⟨216703, (lucas_prime 216703 5 [2, 3, 3, 3, 4013] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_467 : ∃ p : ℕ, p.Prime ∧ (467 - 1) * 467 < p ∧ p < 467 * 467 :=
  ⟨217643, (lucas_prime 217643 2 [2, 108821] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_468 : ∃ p : ℕ, p.Prime ∧ (468 - 1) * 468 < p ∧ p < 468 * 468 :=
  ⟨218579, (lucas_prime 218579 2 [2, 293, 373] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_469 : ∃ p : ℕ, p.Prime ∧ (469 - 1) * 469 < p ∧ p < 469 * 469 :=
  ⟨219503, (lucas_prime 219503 5 [2, 109751] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_470 : ∃ p : ℕ, p.Prime ∧ (470 - 1) * 470 < p ∧ p < 470 * 470 :=
  ⟨220447, (lucas_prime 220447 3 [2, 3, 3, 37, 331] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_471 : ∃ p : ℕ, p.Prime ∧ (471 - 1) * 471 < p ∧ p < 471 * 471 :=
  ⟨221393, (lucas_prime 221393 3 [2, 2, 2, 2, 101, 137] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_472 : ∃ p : ℕ, p.Prime ∧ (472 - 1) * 472 < p ∧ p < 472 * 472 :=
  ⟨222317, (lucas_prime 222317 2 [2, 2, 55579] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_473 : ∃ p : ℕ, p.Prime ∧ (473 - 1) * 473 < p ∧ p < 473 * 473 :=
  ⟨223259, (lucas_prime 223259 2 [2, 7, 37, 431] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_474 : ∃ p : ℕ, p.Prime ∧ (474 - 1) * 474 < p ∧ p < 474 * 474 :=
  ⟨224209, (lucas_prime 224209 7 [2, 2, 2, 2, 3, 3, 3, 3, 173] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_475 : ∃ p : ℕ, p.Prime ∧ (475 - 1) * 475 < p ∧ p < 475 * 475 :=
  ⟨225157, (lucas_prime 225157 2 [2, 2, 3, 29, 647] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_476 : ∃ p : ℕ, p.Prime ∧ (476 - 1) * 476 < p ∧ p < 476 * 476 :=
  ⟨226103, (lucas_prime 226103 5 [2, 113051] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_477 : ∃ p : ℕ, p.Prime ∧ (477 - 1) * 477 < p ∧ p < 477 * 477 :=
  ⟨227053, (lucas_prime 227053 2 [2, 2, 3, 3, 7, 17, 53] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_478 : ∃ p : ℕ, p.Prime ∧ (478 - 1) * 478 < p ∧ p < 478 * 478 :=
  ⟨228013, (lucas_prime 228013 2 [2, 2, 3, 19001] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_479 : ∃ p : ℕ, p.Prime ∧ (479 - 1) * 479 < p ∧ p < 479 * 479 :=
  ⟨228983, (lucas_prime 228983 5 [2, 13, 8807] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_480 : ∃ p : ℕ, p.Prime ∧ (480 - 1) * 480 < p ∧ p < 480 * 480 :=
  ⟨229937, (lucas_prime 229937 3 [2, 2, 2, 2, 7, 2053] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_481 : ∃ p : ℕ, p.Prime ∧ (481 - 1) * 481 < p ∧ p < 481 * 481 :=
  ⟨230891, (lucas_prime 230891 10 [2, 5, 11, 2099] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_482 : ∃ p : ℕ, p.Prime ∧ (482 - 1) * 482 < p ∧ p < 482 * 482 :=
  ⟨231859, (lucas_prime 231859 2 [2, 3, 3, 11, 1171] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_483 : ∃ p : ℕ, p.Prime ∧ (483 - 1) * 483 < p ∧ p < 483 * 483 :=
  ⟨232811, (lucas_prime 232811 2 [2, 5, 31, 751] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_484 : ∃ p : ℕ, p.Prime ∧ (484 - 1) * 484 < p ∧ p < 484 * 484 :=
  ⟨233777, (lucas_prime 233777 3 [2, 2, 2, 2, 19, 769] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_485 : ∃ p : ℕ, p.Prime ∧ (485 - 1) * 485 < p ∧ p < 485 * 485 :=
  ⟨234743, (lucas_prime 234743 5 [2, 117371] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_486 : ∃ p : ℕ, p.Prime ∧ (486 - 1) * 486 < p ∧ p < 486 * 486 :=
  ⟨235723, (lucas_prime 235723 2 [2, 3, 17, 2311] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_487 : ∃ p : ℕ, p.Prime ∧ (487 - 1) * 487 < p ∧ p < 487 * 487 :=
  ⟨236699, (lucas_prime 236699 2 [2, 7, 11, 29, 53] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_488 : ∃ p : ℕ, p.Prime ∧ (488 - 1) * 488 < p ∧ p < 488 * 488 :=
  ⟨237673, (lucas_prime 237673 10 [2, 2, 2, 3, 3, 3301] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_489 : ∃ p : ℕ, p.Prime ∧ (489 - 1) * 489 < p ∧ p < 489 * 489 :=
  ⟨238639, (lucas_prime 238639 3 [2, 3, 31, 1283] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_490 : ∃ p : ℕ, p.Prime ∧ (490 - 1) * 490 < p ∧ p < 490 * 490 :=
  ⟨239611, (lucas_prime 239611 2 [2, 3, 5, 7, 7, 163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_491 : ∃ p : ℕ, p.Prime ∧ (491 - 1) * 491 < p ∧ p < 491 * 491 :=
  ⟨240599, (lucas_prime 240599 7 [2, 120299] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_492 : ∃ p : ℕ, p.Prime ∧ (492 - 1) * 492 < p ∧ p < 492 * 492 :=
  ⟨241589, (lucas_prime 241589 2 [2, 2, 60397] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_493 : ∃ p : ℕ, p.Prime ∧ (493 - 1) * 493 < p ∧ p < 493 * 493 :=
  ⟨242591, (lucas_prime 242591 13 [2, 5, 17, 1427] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_494 : ∃ p : ℕ, p.Prime ∧ (494 - 1) * 494 < p ∧ p < 494 * 494 :=
  ⟨243553, (lucas_prime 243553 5 [2, 2, 2, 2, 2, 3, 43, 59] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_495 : ∃ p : ℕ, p.Prime ∧ (495 - 1) * 495 < p ∧ p < 495 * 495 :=
  ⟨244547, (lucas_prime 244547 2 [2, 122273] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_496 : ∃ p : ℕ, p.Prime ∧ (496 - 1) * 496 < p ∧ p < 496 * 496 :=
  ⟨245521, (lucas_prime 245521 14 [2, 2, 2, 2, 3, 3, 5, 11, 31] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_497 : ∃ p : ℕ, p.Prime ∧ (497 - 1) * 497 < p ∧ p < 497 * 497 :=
  ⟨246523, (lucas_prime 246523 2 [2, 3, 181, 227] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_498 : ∃ p : ℕ, p.Prime ∧ (498 - 1) * 498 < p ∧ p < 498 * 498 :=
  ⟨247519, (lucas_prime 247519 3 [2, 3, 3, 13751] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_499 : ∃ p : ℕ, p.Prime ∧ (499 - 1) * 499 < p ∧ p < 499 * 499 :=
  ⟨248509, (lucas_prime 248509 2 [2, 2, 3, 3, 3, 3, 13, 59] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_500 : ∃ p : ℕ, p.Prime ∧ (500 - 1) * 500 < p ∧ p < 500 * 500 :=
  ⟨249503, (lucas_prime 249503 5 [2, 11, 11, 1031] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_501 : ∃ p : ℕ, p.Prime ∧ (501 - 1) * 501 < p ∧ p < 501 * 501 :=
  ⟨250501, (lucas_prime 250501 2 [2, 2, 3, 5, 5, 5, 167] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_502 : ∃ p : ℕ, p.Prime ∧ (502 - 1) * 502 < p ∧ p < 502 * 502 :=
  ⟨251513, (lucas_prime 251513 3 [2, 2, 2, 149, 211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_503 : ∃ p : ℕ, p.Prime ∧ (503 - 1) * 503 < p ∧ p < 503 * 503 :=
  ⟨252509, (lucas_prime 252509 2 [2, 2, 63127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_504 : ∃ p : ℕ, p.Prime ∧ (504 - 1) * 504 < p ∧ p < 504 * 504 :=
  ⟨253531, (lucas_prime 253531 2 [2, 3, 3, 3, 3, 5, 313] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_505 : ∃ p : ℕ, p.Prime ∧ (505 - 1) * 505 < p ∧ p < 505 * 505 :=
  ⟨254537, (lucas_prime 254537 3 [2, 2, 2, 31817] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_506 : ∃ p : ℕ, p.Prime ∧ (506 - 1) * 506 < p ∧ p < 506 * 506 :=
  ⟨255551, (lucas_prime 255551 7 [2, 5, 5, 19, 269] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_507 : ∃ p : ℕ, p.Prime ∧ (507 - 1) * 507 < p ∧ p < 507 * 507 :=
  ⟨256561, (lucas_prime 256561 13 [2, 2, 2, 2, 3, 5, 1069] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_508 : ∃ p : ℕ, p.Prime ∧ (508 - 1) * 508 < p ∧ p < 508 * 508 :=
  ⟨257561, (lucas_prime 257561 3 [2, 2, 2, 5, 47, 137] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_509 : ∃ p : ℕ, p.Prime ∧ (509 - 1) * 509 < p ∧ p < 509 * 509 :=
  ⟨258581, (lucas_prime 258581 10 [2, 2, 5, 7, 1847] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_510 : ∃ p : ℕ, p.Prime ∧ (510 - 1) * 510 < p ∧ p < 510 * 510 :=
  ⟨259603, (lucas_prime 259603 2 [2, 3, 7, 7, 883] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_511 : ∃ p : ℕ, p.Prime ∧ (511 - 1) * 511 < p ∧ p < 511 * 511 :=
  ⟨260629, (lucas_prime 260629 2 [2, 2, 3, 37, 587] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_512 : ∃ p : ℕ, p.Prime ∧ (512 - 1) * 512 < p ∧ p < 512 * 512 :=
  ⟨261637, (lucas_prime 261637 5 [2, 2, 3, 21803] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_513 : ∃ p : ℕ, p.Prime ∧ (513 - 1) * 513 < p ∧ p < 513 * 513 :=
  ⟨262657, (lucas_prime 262657 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 19] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_514 : ∃ p : ℕ, p.Prime ∧ (514 - 1) * 514 < p ∧ p < 514 * 514 :=
  ⟨263723, (lucas_prime 263723 2 [2, 131861] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_515 : ∃ p : ℕ, p.Prime ∧ (515 - 1) * 515 < p ∧ p < 515 * 515 :=
  ⟨264731, (lucas_prime 264731 6 [2, 5, 23, 1151] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_516 : ∃ p : ℕ, p.Prime ∧ (516 - 1) * 516 < p ∧ p < 516 * 516 :=
  ⟨265747, (lucas_prime 265747 2 [2, 3, 13, 3407] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_517 : ∃ p : ℕ, p.Prime ∧ (517 - 1) * 517 < p ∧ p < 517 * 517 :=
  ⟨266797, (lucas_prime 266797 2 [2, 2, 3, 3, 7411] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_518 : ∃ p : ℕ, p.Prime ∧ (518 - 1) * 518 < p ∧ p < 518 * 518 :=
  ⟨267811, (lucas_prime 267811 10 [2, 3, 5, 79, 113] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_519 : ∃ p : ℕ, p.Prime ∧ (519 - 1) * 519 < p ∧ p < 519 * 519 :=
  ⟨268843, (lucas_prime 268843 2 [2, 3, 7, 37, 173] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_520 : ∃ p : ℕ, p.Prime ∧ (520 - 1) * 520 < p ∧ p < 520 * 520 :=
  ⟨269887, (lucas_prime 269887 3 [2, 3, 31, 1451] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_521 : ∃ p : ℕ, p.Prime ∧ (521 - 1) * 521 < p ∧ p < 521 * 521 :=
  ⟨270923, (lucas_prime 270923 2 [2, 135461] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_522 : ∃ p : ℕ, p.Prime ∧ (522 - 1) * 522 < p ∧ p < 522 * 522 :=
  ⟨271967, (lucas_prime 271967 5 [2, 17, 19, 421] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_523 : ∃ p : ℕ, p.Prime ∧ (523 - 1) * 523 < p ∧ p < 523 * 523 :=
  ⟨273029, (lucas_prime 273029 2 [2, 2, 7, 7, 7, 199] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_524 : ∃ p : ℕ, p.Prime ∧ (524 - 1) * 524 < p ∧ p < 524 * 524 :=
  ⟨274061, (lucas_prime 274061 2 [2, 2, 5, 71, 193] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_525 : ∃ p : ℕ, p.Prime ∧ (525 - 1) * 525 < p ∧ p < 525 * 525 :=
  ⟨275129, (lucas_prime 275129 6 [2, 2, 2, 7, 17, 17, 17] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_526 : ∃ p : ℕ, p.Prime ∧ (526 - 1) * 526 < p ∧ p < 526 * 526 :=
  ⟨276151, (lucas_prime 276151 6 [2, 3, 5, 5, 7, 263] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_527 : ∃ p : ℕ, p.Prime ∧ (527 - 1) * 527 < p ∧ p < 527 * 527 :=
  ⟨277213, (lucas_prime 277213 2 [2, 2, 3, 13, 1777] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_528 : ∃ p : ℕ, p.Prime ∧ (528 - 1) * 528 < p ∧ p < 528 * 528 :=
  ⟨278261, (lucas_prime 278261 2 [2, 2, 5, 13913] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_529 : ∃ p : ℕ, p.Prime ∧ (529 - 1) * 529 < p ∧ p < 529 * 529 :=
  ⟨279317, (lucas_prime 279317 2 [2, 2, 69829] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_530 : ∃ p : ℕ, p.Prime ∧ (530 - 1) * 530 < p ∧ p < 530 * 530 :=
  ⟨280373, (lucas_prime 280373 2 [2, 2, 29, 2417] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩

private theorem block_381_405 (m : ℕ) (hlo : 381 ≤ m) (hhi : m ≤ 405) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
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
  · exact exists_401
  · exact exists_402
  · exact exists_403
  · exact exists_404
  · exact exists_405
private theorem block_406_430 (m : ℕ) (hlo : 406 ≤ m) (hhi : m ≤ 430) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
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
  · exact exists_426
  · exact exists_427
  · exact exists_428
  · exact exists_429
  · exact exists_430
private theorem block_431_455 (m : ℕ) (hlo : 431 ≤ m) (hhi : m ≤ 455) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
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
  · exact exists_451
  · exact exists_452
  · exact exists_453
  · exact exists_454
  · exact exists_455
private theorem block_456_480 (m : ℕ) (hlo : 456 ≤ m) (hhi : m ≤ 480) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
  · exact exists_456
  · exact exists_457
  · exact exists_458
  · exact exists_459
  · exact exists_460
  · exact exists_461
  · exact exists_462
  · exact exists_463
  · exact exists_464
  · exact exists_465
  · exact exists_466
  · exact exists_467
  · exact exists_468
  · exact exists_469
  · exact exists_470
  · exact exists_471
  · exact exists_472
  · exact exists_473
  · exact exists_474
  · exact exists_475
  · exact exists_476
  · exact exists_477
  · exact exists_478
  · exact exists_479
  · exact exists_480
private theorem block_481_505 (m : ℕ) (hlo : 481 ≤ m) (hhi : m ≤ 505) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
  · exact exists_481
  · exact exists_482
  · exact exists_483
  · exact exists_484
  · exact exists_485
  · exact exists_486
  · exact exists_487
  · exact exists_488
  · exact exists_489
  · exact exists_490
  · exact exists_491
  · exact exists_492
  · exact exists_493
  · exact exists_494
  · exact exists_495
  · exact exists_496
  · exact exists_497
  · exact exists_498
  · exact exists_499
  · exact exists_500
  · exact exists_501
  · exact exists_502
  · exact exists_503
  · exact exists_504
  · exact exists_505
private theorem block_506_530 (m : ℕ) (hlo : 506 ≤ m) (hhi : m ≤ 530) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
  · exact exists_506
  · exact exists_507
  · exact exists_508
  · exact exists_509
  · exact exists_510
  · exact exists_511
  · exact exists_512
  · exact exists_513
  · exact exists_514
  · exact exists_515
  · exact exists_516
  · exact exists_517
  · exact exists_518
  · exact exists_519
  · exact exists_520
  · exact exists_521
  · exact exists_522
  · exact exists_523
  · exact exists_524
  · exact exists_525
  · exact exists_526
  · exact exists_527
  · exact exists_528
  · exact exists_529
  · exact exists_530

private theorem of_range (m : ℕ) (hlo : 381 ≤ m) (hN : m ≤ 530) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  rcases Nat.lt_or_ge m 406 with h406 | h406
  · exact block_381_405 m hlo (Nat.lt_succ_iff.mp h406)
  rcases Nat.lt_or_ge m 431 with h431 | h431
  · exact block_406_430 m h406 (Nat.lt_succ_iff.mp h431)
  rcases Nat.lt_or_ge m 456 with h456 | h456
  · exact block_431_455 m h431 (Nat.lt_succ_iff.mp h456)
  rcases Nat.lt_or_ge m 481 with h481 | h481
  · exact block_456_480 m h456 (Nat.lt_succ_iff.mp h481)
  rcases Nat.lt_or_ge m 506 with h506 | h506
  · exact block_481_505 m h481 (Nat.lt_succ_iff.mp h506)
  exact block_506_530 m h506 hN

def H1 : Prop := ∀ m : ℕ, 380 < m → m ≤ 530 → ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m

def H2 : Prop := ∀ m : ℕ, 530 < m → ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m

theorem H1_holds : H1 := by
  intro m hlo hhi
  have hl : 381 ≤ m := by omega
  exact of_range m hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 530
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
