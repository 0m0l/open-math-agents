import OMAReductions.R_oeis_a397155_R1_H2_R1
import Mathlib

/-
  Explicit prime witnesses for even n with 275 ≤ n ≤ 574 of H2 of oeis-a397155.R1.H2.R1.
  The leftover is the same statement for n ≥ 575.
-/

namespace OMA.R_oeis_a397155_R1_H2_R1_H2_R1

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

private theorem exists_275 (he : 275 % 2 = 0) (hnp : ¬(275 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 275 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_276 (he : 276 % 2 = 0) (hnp : ¬(276 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 276 ^ 3 = p * q + r :=
  ⟨5, 5, 21024551, by norm_num, by norm_num, (lucas_prime 21024551 7 [2, 5, 5, 569, 739] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_277 (he : 277 % 2 = 0) (hnp : ¬(277 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 277 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_278 (he : 278 % 2 = 0) (hnp : ¬(278 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 278 ^ 3 = p * q + r :=
  ⟨3, 5, 21484937, by norm_num, by norm_num, (lucas_prime 21484937 3 [2, 2, 2, 11, 244147] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 244147 7 [2, 3, 7, 5813] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_279 (he : 279 % 2 = 0) (hnp : ¬(279 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 279 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_280 (he : 280 % 2 = 0) (hnp : ¬(280 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 280 ^ 3 = p * q + r :=
  ⟨3, 3, 21951991, by norm_num, by norm_num, (lucas_prime 21951991 12 [2, 3, 3, 5, 243911] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 243911 13 [2, 5, 24391] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_281 (he : 281 % 2 = 0) (hnp : ¬(281 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 281 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_282 (he : 282 % 2 = 0) (hnp : ¬(282 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 282 ^ 3 = p * q + r :=
  ⟨5, 5, 22425743, by norm_num, by norm_num, (lucas_prime 22425743 5 [2, 3083, 3637] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_283 (he : 283 % 2 = 0) (hnp : ¬(283 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 283 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_284 (he : 284 % 2 = 0) (hnp : ¬(284 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 284 ^ 3 = p * q + r :=
  ⟨3, 7, 22906283, by norm_num, by norm_num, (lucas_prime 22906283 5 [2, 7, 53, 30871] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_285 (he : 285 % 2 = 0) (hnp : ¬(285 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 285 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_286 (he : 286 % 2 = 0) (hnp : ¬(286 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 286 ^ 3 = p * q + r :=
  ⟨3, 3, 23393647, by norm_num, by norm_num, (lucas_prime 23393647 5 [2, 3, 3, 1299647] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 1299647 5 [2, 157, 4139] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_287 (he : 287 % 2 = 0) (hnp : ¬(287 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 287 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_288 (he : 288 % 2 = 0) (hnp : ¬(288 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 288 ^ 3 = p * q + r :=
  ⟨5, 11, 23887817, by norm_num, by norm_num, (lucas_prime 23887817 3 [2, 2, 2, 821, 3637] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_289 (he : 289 % 2 = 0) (hnp : ¬(289 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 289 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_290 (he : 290 % 2 = 0) (hnp : ¬(290 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 290 ^ 3 = p * q + r :=
  ⟨3, 7, 24388979, by norm_num, by norm_num, (lucas_prime 24388979 2 [2, 373, 32693] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_291 (he : 291 % 2 = 0) (hnp : ¬(291 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 291 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_292 (he : 292 % 2 = 0) (hnp : ¬(292 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 292 ^ 3 = p * q + r :=
  ⟨3, 29, 24897001, by norm_num, by norm_num, (lucas_prime 24897001 11 [2, 2, 2, 3, 5, 5, 5, 43, 193] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_293 (he : 293 % 2 = 0) (hnp : ¬(293 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 293 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_294 (he : 294 % 2 = 0) (hnp : ¬(294 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 294 ^ 3 = p * q + r :=
  ⟨5, 19, 25412089, by norm_num, by norm_num, (lucas_prime 25412089 7 [2, 2, 2, 3, 13, 79, 1031] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_295 (he : 295 % 2 = 0) (hnp : ¬(295 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 295 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_296 (he : 296 % 2 = 0) (hnp : ¬(296 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 296 ^ 3 = p * q + r :=
  ⟨3, 11, 25934303, by norm_num, by norm_num, (lucas_prime 25934303 5 [2, 12967151] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 12967151 7 [2, 5, 5, 7, 37049] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_297 (he : 297 % 2 = 0) (hnp : ¬(297 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 297 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_298 (he : 298 % 2 = 0) (hnp : ¬(298 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 298 ^ 3 = p * q + r :=
  ⟨3, 7, 26463571, by norm_num, by norm_num, (lucas_prime 26463571 2 [2, 3, 5, 7, 23, 5479] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_299 (he : 299 % 2 = 0) (hnp : ¬(299 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 299 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_300 (he : 300 % 2 = 0) (hnp : ¬(300 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 300 ^ 3 = p * q + r :=
  absurd (by rw [show 300 ^ 3 / 2 - 1 = 13499999 by norm_num]; exact (lucas_prime 13499999 7 [2, 47, 143617] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 143617 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 11, 17] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))) hnp
private theorem exists_301 (he : 301 % 2 = 0) (hnp : ¬(301 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 301 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_302 (he : 302 % 2 = 0) (hnp : ¬(302 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 302 ^ 3 = p * q + r :=
  ⟨3, 3, 27543599, by norm_num, by norm_num, (lucas_prime 27543599 13 [2, 47, 71, 4127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 (he : 303 % 2 = 0) (hnp : ¬(303 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 303 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_304 (he : 304 % 2 = 0) (hnp : ¬(304 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 304 ^ 3 = p * q + r :=
  ⟨3, 17, 28094413, by norm_num, by norm_num, (lucas_prime 28094413 5 [2, 2, 3, 2341201] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 2341201 13 [2, 2, 2, 2, 3, 5, 5, 1951] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_305 (he : 305 % 2 = 0) (hnp : ¬(305 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 305 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_306 (he : 306 % 2 = 0) (hnp : ¬(306 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 306 ^ 3 = p * q + r :=
  absurd (by rw [show 306 ^ 3 / 2 - 1 = 14326307 by norm_num]; exact (lucas_prime 14326307 2 [2, 109, 65717] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 65717 2 [2, 2, 7, 2347] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))) hnp
private theorem exists_307 (he : 307 % 2 = 0) (hnp : ¬(307 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 307 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_308 (he : 308 % 2 = 0) (hnp : ¬(308 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 308 ^ 3 = p * q + r :=
  ⟨3, 3, 29218103, by norm_num, by norm_num, (lucas_prime 29218103 5 [2, 14609051] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 14609051 2 [2, 5, 5, 292181] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 292181 2 [2, 2, 5, 7, 2087] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 (he : 309 % 2 = 0) (hnp : ¬(309 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 309 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_310 (he : 310 % 2 = 0) (hnp : ¬(310 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 310 ^ 3 = p * q + r :=
  absurd (by rw [show 310 ^ 3 / 2 - 1 = 14895499 by norm_num]; exact (lucas_prime 14895499 3 [2, 3, 2482583] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 2482583 5 [2, 1241291] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 1241291 6 [2, 5, 101, 1229] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))) hnp
private theorem exists_311 (he : 311 % 2 = 0) (hnp : ¬(311 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 311 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_312 (he : 312 % 2 = 0) (hnp : ¬(312 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 312 ^ 3 = p * q + r :=
  absurd (by rw [show 312 ^ 3 / 2 - 1 = 15185663 by norm_num]; exact (lucas_prime 15185663 5 [2, 41, 109, 1699] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))) hnp
private theorem exists_313 (he : 313 % 2 = 0) (hnp : ¬(313 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 313 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_314 (he : 314 % 2 = 0) (hnp : ¬(314 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 314 ^ 3 = p * q + r :=
  ⟨3, 19, 30959087, by norm_num, by norm_num, (lucas_prime 30959087 5 [2, 61, 253763] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 253763 2 [2, 181, 701] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 (he : 315 % 2 = 0) (hnp : ¬(315 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 315 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_316 (he : 316 % 2 = 0) (hnp : ¬(316 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 316 ^ 3 = p * q + r :=
  ⟨3, 11, 31554463, by norm_num, by norm_num, (lucas_prime 31554463 3 [2, 3, 103, 51059] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 51059 2 [2, 7, 7, 521] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 (he : 317 % 2 = 0) (hnp : ¬(317 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 317 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_318 (he : 318 % 2 = 0) (hnp : ¬(318 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 318 ^ 3 = p * q + r :=
  ⟨5, 17, 32157347, by norm_num, by norm_num, (lucas_prime 32157347 2 [2, 13, 29, 42649] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 (he : 319 % 2 = 0) (hnp : ¬(319 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 319 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_320 (he : 320 % 2 = 0) (hnp : ¬(320 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 320 ^ 3 = p * q + r :=
  ⟨3, 17, 32767949, by norm_num, by norm_num, (lucas_prime 32767949 2 [2, 2, 73, 293, 383] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_321 (he : 321 % 2 = 0) (hnp : ¬(321 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 321 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_322 (he : 322 % 2 = 0) (hnp : ¬(322 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 322 ^ 3 = p * q + r :=
  absurd (by rw [show 322 ^ 3 / 2 - 1 = 16693123 by norm_num]; exact (lucas_prime 16693123 3 [2, 3, 2782187] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 2782187 6 [2, 11, 17, 43, 173] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))) hnp
private theorem exists_323 (he : 323 % 2 = 0) (hnp : ¬(323 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 323 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_324 (he : 324 % 2 = 0) (hnp : ¬(324 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 324 ^ 3 = p * q + r :=
  ⟨5, 13, 34012159, by norm_num, by norm_num, (lucas_prime 34012159 3 [2, 3, 653, 8681] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_325 (he : 325 % 2 = 0) (hnp : ¬(325 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 325 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_326 (he : 326 % 2 = 0) (hnp : ¬(326 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 326 ^ 3 = p * q + r :=
  ⟨3, 13, 34645937, by norm_num, by norm_num, (lucas_prime 34645937 3 [2, 2, 2, 2, 13, 166567] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 166567 6 [2, 3, 17, 23, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 (he : 327 % 2 = 0) (hnp : ¬(327 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 327 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_328 (he : 328 % 2 = 0) (hnp : ¬(328 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 328 ^ 3 = p * q + r :=
  ⟨3, 5, 35287537, by norm_num, by norm_num, (lucas_prime 35287537 5 [2, 2, 2, 2, 3, 735157] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 735157 5 [2, 2, 3, 3, 3, 3, 2269] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 (he : 329 % 2 = 0) (hnp : ¬(329 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 329 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_330 (he : 330 % 2 = 0) (hnp : ¬(330 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 330 ^ 3 = p * q + r :=
  ⟨7, 13, 35936909, by norm_num, by norm_num, (lucas_prime 35936909 2 [2, 2, 7, 769, 1669] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_331 (he : 331 % 2 = 0) (hnp : ¬(331 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 331 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_332 (he : 332 % 2 = 0) (hnp : ¬(332 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 332 ^ 3 = p * q + r :=
  ⟨3, 3, 36594359, by norm_num, by norm_num, (lucas_prime 36594359 7 [2, 18297179] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 18297179 2 [2, 9148589] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 9148589 2 [2, 2, 109, 20983] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 (he : 333 % 2 = 0) (hnp : ¬(333 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 333 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_334 (he : 334 % 2 = 0) (hnp : ¬(334 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 334 ^ 3 = p * q + r :=
  ⟨3, 7, 37259683, by norm_num, by norm_num, (lucas_prime 37259683 2 [2, 3, 17, 365291] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 365291 2 [2, 5, 36529] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 (he : 335 % 2 = 0) (hnp : ¬(335 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 335 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_336 (he : 336 % 2 = 0) (hnp : ¬(336 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 336 ^ 3 = p * q + r :=
  ⟨5, 5, 37933031, by norm_num, by norm_num, (lucas_prime 37933031 11 [2, 5, 1663, 2281] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 (he : 337 % 2 = 0) (hnp : ¬(337 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 337 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_338 (he : 338 % 2 = 0) (hnp : ¬(338 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 338 ^ 3 = p * q + r :=
  ⟨3, 41, 38614349, by norm_num, by norm_num, (lucas_prime 38614349 2 [2, 2, 9653587] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 9653587 11 [2, 3, 17, 31, 43, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 (he : 339 % 2 = 0) (hnp : ¬(339 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 339 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_340 (he : 340 % 2 = 0) (hnp : ¬(340 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 340 ^ 3 = p * q + r :=
  absurd (by rw [show 340 ^ 3 / 2 - 1 = 19651999 by norm_num]; exact (lucas_prime 19651999 3 [2, 3, 347, 9439] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))) hnp
private theorem exists_341 (he : 341 % 2 = 0) (hnp : ¬(341 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 341 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_342 (he : 342 % 2 = 0) (hnp : ¬(342 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 342 ^ 3 = p * q + r :=
  absurd (by rw [show 342 ^ 3 / 2 - 1 = 20000843 by norm_num]; exact (lucas_prime 20000843 2 [2, 71, 83, 1697] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))) hnp
private theorem exists_343 (he : 343 % 2 = 0) (hnp : ¬(343 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 343 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_344 (he : 344 % 2 = 0) (hnp : ¬(344 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 344 ^ 3 = p * q + r :=
  ⟨3, 29, 40707497, by norm_num, by norm_num, (lucas_prime 40707497 3 [2, 2, 2, 61, 83417] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 83417 3 [2, 2, 2, 10427] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 (he : 345 % 2 = 0) (hnp : ¬(345 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 345 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_346 (he : 346 % 2 = 0) (hnp : ¬(346 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 346 ^ 3 = p * q + r :=
  absurd (by rw [show 346 ^ 3 / 2 - 1 = 20710867 by norm_num]; exact (lucas_prime 20710867 3 [2, 3, 11, 113, 2777] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))) hnp
private theorem exists_347 (he : 347 % 2 = 0) (hnp : ¬(347 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 347 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_348 (he : 348 % 2 = 0) (hnp : ¬(348 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 348 ^ 3 = p * q + r :=
  ⟨5, 41, 42143987, by norm_num, by norm_num, (lucas_prime 42143987 2 [2, 17, 1239529] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 1239529 13 [2, 2, 2, 3, 51647] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 51647 7 [2, 7, 7, 17, 31] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 (he : 349 % 2 = 0) (hnp : ¬(349 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 349 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_350 (he : 350 % 2 = 0) (hnp : ¬(350 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 350 ^ 3 = p * q + r :=
  ⟨3, 3, 42874991, by norm_num, by norm_num, (lucas_prime 42874991 11 [2, 5, 23, 131, 1423] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_351 (he : 351 % 2 = 0) (hnp : ¬(351 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 351 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_352 (he : 352 % 2 = 0) (hnp : ¬(352 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 352 ^ 3 = p * q + r :=
  ⟨3, 3, 43614199, by norm_num, by norm_num, (lucas_prime 43614199 6 [2, 3, 3, 271, 8941] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 (he : 353 % 2 = 0) (hnp : ¬(353 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 353 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_354 (he : 354 % 2 = 0) (hnp : ¬(354 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 354 ^ 3 = p * q + r :=
  ⟨5, 7, 44361829, by norm_num, by norm_num, (lucas_prime 44361829 2 [2, 2, 3, 3, 7, 401, 439] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 (he : 355 % 2 = 0) (hnp : ¬(355 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 355 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_356 (he : 356 % 2 = 0) (hnp : ¬(356 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 356 ^ 3 = p * q + r :=
  ⟨3, 19, 45117959, by norm_num, by norm_num, (lucas_prime 45117959 17 [2, 31, 41, 17749] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 (he : 357 % 2 = 0) (hnp : ¬(357 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 357 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_358 (he : 358 % 2 = 0) (hnp : ¬(358 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 358 ^ 3 = p * q + r :=
  ⟨3, 3, 45882703, by norm_num, by norm_num, (lucas_prime 45882703 5 [2, 3, 3, 2549039] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 2549039 11 [2, 101, 12619] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 (he : 359 % 2 = 0) (hnp : ¬(359 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 359 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_360 (he : 360 % 2 = 0) (hnp : ¬(360 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 360 ^ 3 = p * q + r :=
  ⟨7, 17, 46655881, by norm_num, by norm_num, (lucas_prime 46655881 11 [2, 2, 2, 3, 5, 251, 1549] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 (he : 361 % 2 = 0) (hnp : ¬(361 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 361 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_362 (he : 362 % 2 = 0) (hnp : ¬(362 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 362 ^ 3 = p * q + r :=
  ⟨3, 3, 47437919, by norm_num, by norm_num, (lucas_prime 47437919 7 [2, 11, 2156269] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 2156269 6 [2, 2, 3, 179689] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 179689 7 [2, 2, 2, 3, 7487] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 (he : 363 % 2 = 0) (hnp : ¬(363 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 363 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_364 (he : 364 % 2 = 0) (hnp : ¬(364 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 364 ^ 3 = p * q + r :=
  ⟨3, 29, 48228457, by norm_num, by norm_num, (lucas_prime 48228457 5 [2, 2, 2, 3, 17, 43, 2749] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 (he : 365 % 2 = 0) (hnp : ¬(365 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 365 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_366 (he : 366 % 2 = 0) (hnp : ¬(366 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 366 ^ 3 = p * q + r :=
  absurd (by rw [show 366 ^ 3 / 2 - 1 = 24513947 by norm_num]; exact (lucas_prime 24513947 2 [2, 277, 44249] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))) hnp
private theorem exists_367 (he : 367 % 2 = 0) (hnp : ¬(367 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 367 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_368 (he : 368 % 2 = 0) (hnp : ¬(368 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 368 ^ 3 = p * q + r :=
  ⟨3, 3, 49836023, by norm_num, by norm_num, (lucas_prime 49836023 5 [2, 83, 331, 907] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_369 (he : 369 % 2 = 0) (hnp : ¬(369 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 369 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_370 (he : 370 % 2 = 0) (hnp : ¬(370 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 370 ^ 3 = p * q + r :=
  ⟨3, 29, 50652913, by norm_num, by norm_num, (lucas_prime 50652913 5 [2, 2, 2, 2, 3, 1055269] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 1055269 2 [2, 2, 3, 3, 3, 3, 3257] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 (he : 371 % 2 = 0) (hnp : ¬(371 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 371 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_372 (he : 372 % 2 = 0) (hnp : ¬(372 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 372 ^ 3 = p * q + r :=
  ⟨5, 41, 51478643, by norm_num, by norm_num, (lucas_prime 51478643 2 [2, 257, 100153] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 100153 5 [2, 2, 2, 3, 3, 13, 107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_373 (he : 373 % 2 = 0) (hnp : ¬(373 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 373 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_374 (he : 374 % 2 = 0) (hnp : ¬(374 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 374 ^ 3 = p * q + r :=
  ⟨3, 7, 52313603, by norm_num, by norm_num, (lucas_prime 52313603 2 [2, 11, 149, 15959] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 (he : 375 % 2 = 0) (hnp : ¬(375 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 375 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_376 (he : 376 % 2 = 0) (hnp : ¬(376 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 376 ^ 3 = p * q + r :=
  ⟨3, 3, 53157367, by norm_num, by norm_num, (lucas_prime 53157367 6 [2, 3, 3, 257, 11491] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_377 (he : 377 % 2 = 0) (hnp : ¬(377 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 377 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_378 (he : 378 % 2 = 0) (hnp : ¬(378 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 378 ^ 3 = p * q + r :=
  ⟨5, 67, 54009817, by norm_num, by norm_num, (lucas_prime 54009817 5 [2, 2, 2, 3, 7, 17, 18911] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 (he : 379 % 2 = 0) (hnp : ¬(379 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 379 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_380 (he : 380 % 2 = 0) (hnp : ¬(380 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 380 ^ 3 = p * q + r :=
  ⟨3, 23, 54871931, by norm_num, by norm_num, (lucas_prime 54871931 2 [2, 5, 97, 56569] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 56569 11 [2, 2, 2, 3, 2357] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 (he : 381 % 2 = 0) (hnp : ¬(381 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 381 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_382 (he : 382 % 2 = 0) (hnp : ¬(382 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 382 ^ 3 = p * q + r :=
  ⟨3, 17, 55742917, by norm_num, by norm_num, (lucas_prime 55742917 5 [2, 2, 3, 4645243] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 4645243 3 [2, 3, 3, 3, 7, 12289] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 (he : 383 % 2 = 0) (hnp : ¬(383 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 383 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_384 (he : 384 % 2 = 0) (hnp : ¬(384 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 384 ^ 3 = p * q + r :=
  ⟨5, 41, 56622899, by norm_num, by norm_num, (lucas_prime 56622899 2 [2, 28311449] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 28311449 3 [2, 2, 2, 11, 321721] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 321721 19 [2, 2, 2, 3, 5, 7, 383] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_385 (he : 385 % 2 = 0) (hnp : ¬(385 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 385 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_386 (he : 386 % 2 = 0) (hnp : ¬(386 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 386 ^ 3 = p * q + r :=
  ⟨3, 23, 57512387, by norm_num, by norm_num, (lucas_prime 57512387 2 [2, 61, 599, 787] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 (he : 387 % 2 = 0) (hnp : ¬(387 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 387 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_388 (he : 388 % 2 = 0) (hnp : ¬(388 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 388 ^ 3 = p * q + r :=
  ⟨3, 3, 58411063, by norm_num, by norm_num, (lucas_prime 58411063 7 [2, 3, 3, 59, 55001] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 55001 3 [2, 2, 2, 5, 5, 5, 5, 11] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 (he : 389 % 2 = 0) (hnp : ¬(389 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 389 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_390 (he : 390 % 2 = 0) (hnp : ¬(390 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 390 ^ 3 = p * q + r :=
  absurd (by rw [show 390 ^ 3 / 2 - 1 = 29659499 by norm_num]; exact (lucas_prime 29659499 2 [2, 11, 31, 157, 277] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))) hnp
private theorem exists_391 (he : 391 % 2 = 0) (hnp : ¬(391 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 391 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_392 (he : 392 % 2 = 0) (hnp : ¬(392 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 392 ^ 3 = p * q + r :=
  ⟨3, 17, 60236237, by norm_num, by norm_num, (lucas_prime 60236237 3 [2, 2, 17, 79, 11213] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 (he : 393 % 2 = 0) (hnp : ¬(393 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 393 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_394 (he : 394 % 2 = 0) (hnp : ¬(394 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 394 ^ 3 = p * q + r :=
  ⟨3, 7, 61162963, by norm_num, by norm_num, (lucas_prime 61162963 5 [2, 3, 7, 97, 15013] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_395 (he : 395 % 2 = 0) (hnp : ¬(395 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 395 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_396 (he : 396 % 2 = 0) (hnp : ¬(396 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 396 ^ 3 = p * q + r :=
  absurd (by rw [show 396 ^ 3 / 2 - 1 = 31049567 by norm_num]; exact (lucas_prime 31049567 5 [2, 15524783] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 15524783 5 [2, 7, 13, 197, 433] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩) (by decide))) hnp
private theorem exists_397 (he : 397 % 2 = 0) (hnp : ¬(397 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 397 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_398 (he : 398 % 2 = 0) (hnp : ¬(398 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 398 ^ 3 = p * q + r :=
  ⟨3, 3, 63044783, by norm_num, by norm_num, (lucas_prime 63044783 5 [2, 29, 263, 4133] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 (he : 399 % 2 = 0) (hnp : ¬(399 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 399 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_400 (he : 400 % 2 = 0) (hnp : ¬(400 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 400 ^ 3 = p * q + r :=
  ⟨3, 7, 63999979, by norm_num, by norm_num, (lucas_prime 63999979 2 [2, 3, 7, 7, 217687] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 217687 3 [2, 3, 7, 71, 73] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_401 (he : 401 % 2 = 0) (hnp : ¬(401 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 401 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_402 (he : 402 % 2 = 0) (hnp : ¬(402 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 402 ^ 3 = p * q + r :=
  ⟨5, 7, 64964773, by norm_num, by norm_num, (lucas_prime 64964773 2 [2, 2, 3, 3, 1804577] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 1804577 3 [2, 2, 2, 2, 2, 56393] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 56393 3 [2, 2, 2, 7, 19, 53] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 (he : 403 % 2 = 0) (hnp : ¬(403 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 403 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_404 (he : 404 % 2 = 0) (hnp : ¬(404 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 404 ^ 3 = p * q + r :=
  ⟨3, 19, 65939207, by norm_num, by norm_num, (lucas_prime 65939207 5 [2, 23, 251, 5711] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 (he : 405 % 2 = 0) (hnp : ¬(405 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 405 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_406 (he : 406 % 2 = 0) (hnp : ¬(406 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 406 ^ 3 = p * q + r :=
  absurd (by rw [show 406 ^ 3 / 2 - 1 = 33461707 by norm_num]; exact (lucas_prime 33461707 11 [2, 3, 127, 43913] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))) hnp
private theorem exists_407 (he : 407 % 2 = 0) (hnp : ¬(407 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 407 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_408 (he : 408 % 2 = 0) (hnp : ¬(408 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 408 ^ 3 = p * q + r :=
  ⟨5, 11, 67917257, by norm_num, by norm_num, (lucas_prime 67917257 5 [2, 2, 2, 11, 47, 16421] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 (he : 409 % 2 = 0) (hnp : ¬(409 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 409 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_410 (he : 410 % 2 = 0) (hnp : ¬(410 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 410 ^ 3 = p * q + r :=
  ⟨3, 29, 68920913, by norm_num, by norm_num, (lucas_prime 68920913 3 [2, 2, 2, 2, 4307557] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 4307557 6 [2, 2, 3, 11, 32633] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 (he : 411 % 2 = 0) (hnp : ¬(411 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 411 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_412 (he : 412 % 2 = 0) (hnp : ¬(412 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 412 ^ 3 = p * q + r :=
  ⟨3, 67, 69934327, by norm_num, by norm_num, (lucas_prime 69934327 3 [2, 3, 7, 11, 19, 31, 257] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 (he : 413 % 2 = 0) (hnp : ¬(413 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 413 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_414 (he : 414 % 2 = 0) (hnp : ¬(414 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 414 ^ 3 = p * q + r :=
  ⟨5, 5, 70957919, by norm_num, by norm_num, (lucas_prime 70957919 7 [2, 35478959] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 35478959 17 [2, 1171, 15149] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 (he : 415 % 2 = 0) (hnp : ¬(415 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 415 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_416 (he : 416 % 2 = 0) (hnp : ¬(416 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 416 ^ 3 = p * q + r :=
  ⟨3, 5, 71991281, by norm_num, by norm_num, (lucas_prime 71991281 3 [2, 2, 2, 2, 5, 899891] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 899891 2 [2, 5, 89989] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 89989 2 [2, 2, 3, 7499] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 (he : 417 % 2 = 0) (hnp : ¬(417 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 417 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_418 (he : 418 % 2 = 0) (hnp : ¬(418 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 418 ^ 3 = p * q + r :=
  ⟨3, 5, 73034617, by norm_num, by norm_num, (lucas_prime 73034617 7 [2, 2, 2, 3, 47, 64747] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 64747 5 [2, 3, 3, 3, 11, 109] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 (he : 419 % 2 = 0) (hnp : ¬(419 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 419 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_420 (he : 420 % 2 = 0) (hnp : ¬(420 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 420 ^ 3 = p * q + r :=
  ⟨11, 11, 74087879, by norm_num, by norm_num, (lucas_prime 74087879 13 [2, 19, 673, 2897] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 (he : 421 % 2 = 0) (hnp : ¬(421 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 421 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_422 (he : 422 % 2 = 0) (hnp : ¬(422 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 422 ^ 3 = p * q + r :=
  ⟨3, 17, 75151397, by norm_num, by norm_num, (lucas_prime 75151397 2 [2, 2, 23, 499, 1637] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 (he : 423 % 2 = 0) (hnp : ¬(423 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 423 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_424 (he : 424 % 2 = 0) (hnp : ¬(424 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 424 ^ 3 = p * q + r :=
  ⟨3, 29, 76224937, by norm_num, by norm_num, (lucas_prime 76224937 5 [2, 2, 2, 3, 431, 7369] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 (he : 425 % 2 = 0) (hnp : ¬(425 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 425 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_426 (he : 426 % 2 = 0) (hnp : ¬(426 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 426 ^ 3 = p * q + r :=
  absurd (by rw [show 426 ^ 3 / 2 - 1 = 38654387 by norm_num]; exact (lucas_prime 38654387 2 [2, 19327193] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 19327193 3 [2, 2, 2, 53, 79, 577] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩) (by decide))) hnp
private theorem exists_427 (he : 427 % 2 = 0) (hnp : ¬(427 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 427 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_428 (he : 428 % 2 = 0) (hnp : ¬(428 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 428 ^ 3 = p * q + r :=
  ⟨3, 3, 78402743, by norm_num, by norm_num, (lucas_prime 78402743 5 [2, 11, 17, 41, 5113] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 (he : 429 % 2 = 0) (hnp : ¬(429 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 429 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_430 (he : 430 % 2 = 0) (hnp : ¬(430 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 430 ^ 3 = p * q + r :=
  ⟨3, 7, 79506979, by norm_num, by norm_num, (lucas_prime 79506979 2 [2, 3, 2767, 4789] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 (he : 431 % 2 = 0) (hnp : ¬(431 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 431 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_432 (he : 432 % 2 = 0) (hnp : ¬(432 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 432 ^ 3 = p * q + r :=
  ⟨5, 5, 80621543, by norm_num, by norm_num, (lucas_prime 80621543 5 [2, 449, 89779] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 89779 2 [2, 3, 13, 1151] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 (he : 433 % 2 = 0) (hnp : ¬(433 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 433 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_434 (he : 434 % 2 = 0) (hnp : ¬(434 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 434 ^ 3 = p * q + r :=
  ⟨3, 17, 81746453, by norm_num, by norm_num, (lucas_prime 81746453 2 [2, 2, 20436613] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 20436613 5 [2, 2, 3, 7, 223, 1091] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 (he : 435 % 2 = 0) (hnp : ¬(435 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 435 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_436 (he : 436 % 2 = 0) (hnp : ¬(436 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 436 ^ 3 = p * q + r :=
  ⟨3, 3, 82881847, by norm_num, by norm_num, (lucas_prime 82881847 5 [2, 3, 3, 3, 149, 10301] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 (he : 437 % 2 = 0) (hnp : ¬(437 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 437 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_438 (he : 438 % 2 = 0) (hnp : ¬(438 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 438 ^ 3 = p * q + r :=
  ⟨5, 7, 84027637, by norm_num, by norm_num, (lucas_prime 84027637 6 [2, 2, 3, 3, 7, 11, 30313] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 (he : 439 % 2 = 0) (hnp : ¬(439 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 439 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_440 (he : 440 % 2 = 0) (hnp : ¬(440 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 440 ^ 3 = p * q + r :=
  ⟨3, 31, 85183907, by norm_num, by norm_num, (lucas_prime 85183907 2 [2, 17, 17, 147377] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 147377 3 [2, 2, 2, 2, 61, 151] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 (he : 441 % 2 = 0) (hnp : ¬(441 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 441 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_442 (he : 442 % 2 = 0) (hnp : ¬(442 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 442 ^ 3 = p * q + r :=
  ⟨3, 73, 86350669, by norm_num, by norm_num, (lucas_prime 86350669 10 [2, 2, 3, 19, 103, 3677] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 (he : 443 % 2 = 0) (hnp : ¬(443 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 443 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_444 (he : 444 % 2 = 0) (hnp : ¬(444 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 444 ^ 3 = p * q + r :=
  ⟨5, 13, 87528319, by norm_num, by norm_num, (lucas_prime 87528319 3 [2, 3, 14588053] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 14588053 2 [2, 2, 3, 173, 7027] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 (he : 445 % 2 = 0) (hnp : ¬(445 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 445 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_446 (he : 446 % 2 = 0) (hnp : ¬(446 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 446 ^ 3 = p * q + r :=
  ⟨3, 3, 88716527, by norm_num, by norm_num, (lucas_prime 88716527 5 [2, 79, 113, 4969] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 (he : 447 % 2 = 0) (hnp : ¬(447 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 447 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_448 (he : 448 % 2 = 0) (hnp : ¬(448 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 448 ^ 3 = p * q + r :=
  ⟨3, 3, 89915383, by norm_num, by norm_num, (lucas_prime 89915383 5 [2, 3, 3, 4995299] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 4995299 2 [2, 7, 11, 163, 199] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 (he : 449 % 2 = 0) (hnp : ¬(449 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 449 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_450 (he : 450 % 2 = 0) (hnp : ¬(450 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 450 ^ 3 = p * q + r :=
  ⟨7, 11, 91124923, by norm_num, by norm_num, (lucas_prime 91124923 2 [2, 3, 7, 2169641] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 2169641 3 [2, 2, 2, 5, 11, 4931] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_451 (he : 451 % 2 = 0) (hnp : ¬(451 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 451 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_452 (he : 452 % 2 = 0) (hnp : ¬(452 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 452 ^ 3 = p * q + r :=
  ⟨3, 97, 92345117, by norm_num, by norm_num, (lucas_prime 92345117 2 [2, 2, 4177, 5527] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 (he : 453 % 2 = 0) (hnp : ¬(453 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 453 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_454 (he : 454 % 2 = 0) (hnp : ¬(454 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 454 ^ 3 = p * q + r :=
  ⟨3, 41, 93576541, by norm_num, by norm_num, (lucas_prime 93576541 10 [2, 2, 3, 5, 1559609] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 1559609 3 [2, 2, 2, 137, 1423] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 (he : 455 % 2 = 0) (hnp : ¬(455 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 455 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_456 (he : 456 % 2 = 0) (hnp : ¬(456 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 456 ^ 3 = p * q + r :=
  ⟨5, 23, 94818701, by norm_num, by norm_num, (lucas_prime 94818701 2 [2, 2, 5, 5, 948187] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 948187 2 [2, 3, 3, 3, 3, 3, 1951] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 (he : 457 % 2 = 0) (hnp : ¬(457 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 457 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_458 (he : 458 % 2 = 0) (hnp : ¬(458 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 458 ^ 3 = p * q + r :=
  ⟨3, 17, 96071861, by norm_num, by norm_num, (lucas_prime 96071861 10 [2, 2, 5, 4803593] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 4803593 3 [2, 2, 2, 600449] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 600449 3 [2, 2, 2, 2, 2, 2, 2, 4691] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 (he : 459 % 2 = 0) (hnp : ¬(459 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 459 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_460 (he : 460 % 2 = 0) (hnp : ¬(460 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 460 ^ 3 = p * q + r :=
  ⟨3, 17, 97335949, by norm_num, by norm_num, (lucas_prime 97335949 19 [2, 2, 3, 17, 29, 16453] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 (he : 461 % 2 = 0) (hnp : ¬(461 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 461 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_462 (he : 462 % 2 = 0) (hnp : ¬(462 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 462 ^ 3 = p * q + r :=
  ⟨5, 5, 98611103, by norm_num, by norm_num, (lucas_prime 98611103 5 [2, 19, 2595029] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 2595029 2 [2, 2, 229, 2833] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 (he : 463 % 2 = 0) (hnp : ¬(463 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 463 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_464 (he : 464 % 2 = 0) (hnp : ¬(464 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 464 ^ 3 = p * q + r :=
  ⟨3, 7, 99897323, by norm_num, by norm_num, (lucas_prime 99897323 2 [2, 7, 883, 8081] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 (he : 465 % 2 = 0) (hnp : ¬(465 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 465 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_466 (he : 466 % 2 = 0) (hnp : ¬(466 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 466 ^ 3 = p * q + r :=
  absurd (by rw [show 466 ^ 3 / 2 - 1 = 50597347 by norm_num]; exact (lucas_prime 50597347 3 [2, 3, 1511, 5581] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))) hnp
private theorem exists_467 (he : 467 % 2 = 0) (hnp : ¬(467 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 467 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_468 (he : 468 % 2 = 0) (hnp : ¬(468 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 468 ^ 3 = p * q + r :=
  ⟨5, 23, 102503117, by norm_num, by norm_num, (lucas_prime 102503117 2 [2, 2, 41, 359, 1741] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 (he : 469 % 2 = 0) (hnp : ¬(469 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 469 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_470 (he : 470 % 2 = 0) (hnp : ¬(470 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 470 ^ 3 = p * q + r :=
  ⟨3, 3, 103822991, by norm_num, by norm_num, (lucas_prime 103822991 23 [2, 5, 227, 45737] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 (he : 471 % 2 = 0) (hnp : ¬(471 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 471 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_472 (he : 472 % 2 = 0) (hnp : ¬(472 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 472 ^ 3 = p * q + r :=
  ⟨3, 13, 105154009, by norm_num, by norm_num, (lucas_prime 105154009 19 [2, 2, 2, 3, 1423, 3079] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 (he : 473 % 2 = 0) (hnp : ¬(473 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 473 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_474 (he : 474 % 2 = 0) (hnp : ¬(474 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 474 ^ 3 = p * q + r :=
  absurd (by rw [show 474 ^ 3 / 2 - 1 = 53248211 by norm_num]; exact (lucas_prime 53248211 2 [2, 5, 101, 52721] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 52721 3 [2, 2, 2, 2, 5, 659] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))) hnp
private theorem exists_475 (he : 475 % 2 = 0) (hnp : ¬(475 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 475 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_476 (he : 476 % 2 = 0) (hnp : ¬(476 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 476 ^ 3 = p * q + r :=
  ⟨3, 5, 107850161, by norm_num, by norm_num, (lucas_prime 107850161 3 [2, 2, 2, 2, 5, 11, 122557] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 122557 5 [2, 2, 3, 7, 1459] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 (he : 477 % 2 = 0) (hnp : ¬(477 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 477 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_478 (he : 478 % 2 = 0) (hnp : ¬(478 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 478 ^ 3 = p * q + r :=
  ⟨3, 7, 109215331, by norm_num, by norm_num, (lucas_prime 109215331 2 [2, 3, 5, 7, 520073] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 520073 3 [2, 2, 2, 7, 37, 251] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 (he : 479 % 2 = 0) (hnp : ¬(479 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 479 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_480 (he : 480 % 2 = 0) (hnp : ¬(480 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 480 ^ 3 = p * q + r :=
  ⟨7, 17, 110591881, by norm_num, by norm_num, (lucas_prime 110591881 92 [2, 2, 2, 3, 5, 7, 31, 31, 137] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 (he : 481 % 2 = 0) (hnp : ¬(481 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 481 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_482 (he : 482 % 2 = 0) (hnp : ¬(482 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 482 ^ 3 = p * q + r :=
  ⟨3, 7, 111980147, by norm_num, by norm_num, (lucas_prime 111980147 2 [2, 23, 2434351] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 2434351 3 [2, 3, 5, 5, 16229] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 (he : 483 % 2 = 0) (hnp : ¬(483 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 483 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_484 (he : 484 % 2 = 0) (hnp : ¬(484 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 484 ^ 3 = p * q + r :=
  ⟨3, 41, 113379781, by norm_num, by norm_num, (lucas_prime 113379781 6 [2, 2, 3, 5, 193, 9791] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 (he : 485 % 2 = 0) (hnp : ¬(485 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 485 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_486 (he : 486 % 2 = 0) (hnp : ¬(486 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 486 ^ 3 = p * q + r :=
  absurd (by rw [show 486 ^ 3 / 2 - 1 = 57395627 by norm_num]; exact (lucas_prime 57395627 2 [2, 23, 43, 29017] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))) hnp
private theorem exists_487 (he : 487 % 2 = 0) (hnp : ¬(487 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 487 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_488 (he : 488 % 2 = 0) (hnp : ¬(488 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 488 ^ 3 = p * q + r :=
  ⟨3, 43, 116214143, by norm_num, by norm_num, (lucas_prime 116214143 10 [2, 11, 17, 310733] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 310733 2 [2, 2, 131, 593] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 (he : 489 % 2 = 0) (hnp : ¬(489 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 489 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_490 (he : 490 % 2 = 0) (hnp : ¬(490 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 490 ^ 3 = p * q + r :=
  ⟨3, 29, 117648913, by norm_num, by norm_num, (lucas_prime 117648913 5 [2, 2, 2, 2, 3, 19, 129001] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 129001 7 [2, 2, 2, 3, 5, 5, 5, 43] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 (he : 491 % 2 = 0) (hnp : ¬(491 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 491 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_492 (he : 492 % 2 = 0) (hnp : ¬(492 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 492 ^ 3 = p * q + r :=
  absurd (by rw [show 492 ^ 3 / 2 - 1 = 59547743 by norm_num]; exact (lucas_prime 59547743 5 [2, 251, 118621] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 118621 10 [2, 2, 3, 3, 5, 659] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))) hnp
private theorem exists_493 (he : 493 % 2 = 0) (hnp : ¬(493 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 493 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_494 (he : 494 % 2 = 0) (hnp : ¬(494 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 494 ^ 3 = p * q + r :=
  ⟨3, 31, 120553691, by norm_num, by norm_num, (lucas_prime 120553691 2 [2, 5, 61, 107, 1847] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 (he : 495 % 2 = 0) (hnp : ¬(495 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 495 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_496 (he : 496 % 2 = 0) (hnp : ¬(496 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 496 ^ 3 = p * q + r :=
  ⟨3, 5, 122023921, by norm_num, by norm_num, (lucas_prime 122023921 7 [2, 2, 2, 2, 3, 5, 508433] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 508433 3 [2, 2, 2, 2, 43, 739] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 (he : 497 % 2 = 0) (hnp : ¬(497 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 497 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_498 (he : 498 % 2 = 0) (hnp : ¬(498 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 498 ^ 3 = p * q + r :=
  ⟨5, 11, 123505937, by norm_num, by norm_num, (lucas_prime 123505937 3 [2, 2, 2, 2, 7719121] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 7719121 43 [2, 2, 2, 2, 3, 3, 5, 71, 151] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 (he : 499 % 2 = 0) (hnp : ¬(499 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 499 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_500 (he : 500 % 2 = 0) (hnp : ¬(500 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 500 ^ 3 = p * q + r :=
  ⟨3, 3, 124999991, by norm_num, by norm_num, (lucas_prime 124999991 14 [2, 5, 12499999] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 12499999 3 [2, 3, 7, 7, 17, 41, 61] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 (he : 501 % 2 = 0) (hnp : ¬(501 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 501 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_502 (he : 502 % 2 = 0) (hnp : ¬(502 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 502 ^ 3 = p * q + r :=
  ⟨3, 29, 126505921, by norm_num, by norm_num, (lucas_prime 126505921 7 [2, 2, 2, 2, 2, 2, 3, 5, 131777] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 131777 3 [2, 2, 2, 2, 2, 2, 29, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 (he : 503 % 2 = 0) (hnp : ¬(503 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 503 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_504 (he : 504 % 2 = 0) (hnp : ¬(504 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 504 ^ 3 = p * q + r :=
  ⟨5, 41, 128023859, by norm_num, by norm_num, (lucas_prime 128023859 2 [2, 64011929] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 64011929 3 [2, 2, 2, 8001491] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 8001491 2 [2, 5, 7, 151, 757] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 (he : 505 % 2 = 0) (hnp : ¬(505 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 505 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_506 (he : 506 % 2 = 0) (hnp : ¬(506 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 506 ^ 3 = p * q + r :=
  ⟨3, 31, 129554123, by norm_num, by norm_num, (lucas_prime 129554123 2 [2, 19, 73, 46703] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 (he : 507 % 2 = 0) (hnp : ¬(507 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 507 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_508 (he : 508 % 2 = 0) (hnp : ¬(508 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 508 ^ 3 = p * q + r :=
  ⟨3, 7, 131096491, by norm_num, by norm_num, (lucas_prime 131096491 3 [2, 3, 5, 7, 181, 3449] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 (he : 509 % 2 = 0) (hnp : ¬(509 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 509 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_510 (he : 510 % 2 = 0) (hnp : ¬(510 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 510 ^ 3 = p * q + r :=
  ⟨7, 11, 132650923, by norm_num, by norm_num, (lucas_prime 132650923 5 [2, 3, 31, 713177] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 713177 3 [2, 2, 2, 239, 373] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 (he : 511 % 2 = 0) (hnp : ¬(511 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 511 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_512 (he : 512 % 2 = 0) (hnp : ¬(512 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 512 ^ 3 = p * q + r :=
  ⟨3, 13, 134217689, by norm_num, by norm_num, (lucas_prime 134217689 3 [2, 2, 2, 11, 101, 15101] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 (he : 513 % 2 = 0) (hnp : ¬(513 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 513 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_514 (he : 514 % 2 = 0) (hnp : ¬(514 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 514 ^ 3 = p * q + r :=
  ⟨3, 7, 135796723, by norm_num, by norm_num, (lucas_prime 135796723 2 [2, 3, 101, 331, 677] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 (he : 515 % 2 = 0) (hnp : ¬(515 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 515 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_516 (he : 516 % 2 = 0) (hnp : ¬(516 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 516 ^ 3 = p * q + r :=
  ⟨5, 5, 137388071, by norm_num, by norm_num, (lucas_prime 137388071 7 [2, 5, 223, 61609] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 61609 13 [2, 2, 2, 3, 17, 151] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 (he : 517 % 2 = 0) (hnp : ¬(517 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 517 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_518 (he : 518 % 2 = 0) (hnp : ¬(518 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 518 ^ 3 = p * q + r :=
  ⟨3, 53, 138991673, by norm_num, by norm_num, (lucas_prime 138991673 3 [2, 2, 2, 61, 284819] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 284819 2 [2, 17, 8377] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 (he : 519 % 2 = 0) (hnp : ¬(519 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 519 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_520 (he : 520 % 2 = 0) (hnp : ¬(520 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 520 ^ 3 = p * q + r :=
  absurd (by rw [show 520 ^ 3 / 2 - 1 = 70303999 by norm_num]; exact (lucas_prime 70303999 3 [2, 3, 11717333] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 11717333 2 [2, 2, 11, 283, 941] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))) hnp
private theorem exists_521 (he : 521 % 2 = 0) (hnp : ¬(521 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 521 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_522 (he : 522 % 2 = 0) (hnp : ¬(522 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 522 ^ 3 = p * q + r :=
  ⟨5, 7, 142236613, by norm_num, by norm_num, (lucas_prime 142236613 2 [2, 2, 3, 3, 7, 7, 7, 11519] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 (he : 523 % 2 = 0) (hnp : ¬(523 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 523 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_524 (he : 524 % 2 = 0) (hnp : ¬(524 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 524 ^ 3 = p * q + r :=
  ⟨3, 7, 143877803, by norm_num, by norm_num, (lucas_prime 143877803 2 [2, 79, 910619] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 910619 2 [2, 455309] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 455309 3 [2, 2, 7, 7, 23, 101] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 (he : 525 % 2 = 0) (hnp : ¬(525 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 525 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_526 (he : 526 % 2 = 0) (hnp : ¬(526 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 526 ^ 3 = p * q + r :=
  ⟨3, 13, 145531537, by norm_num, by norm_num, (lucas_prime 145531537 5 [2, 2, 2, 2, 3, 83, 36529] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 (he : 527 % 2 = 0) (hnp : ¬(527 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 527 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_528 (he : 528 % 2 = 0) (hnp : ¬(528 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 528 ^ 3 = p * q + r :=
  ⟨5, 23, 147197837, by norm_num, by norm_num, (lucas_prime 147197837 2 [2, 2, 36799459] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 36799459 3 [2, 3, 17, 360779] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 360779 2 [2, 11, 23, 23, 31] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 (he : 529 % 2 = 0) (hnp : ¬(529 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 529 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_530 (he : 530 % 2 = 0) (hnp : ¬(530 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 530 ^ 3 = p * q + r :=
  ⟨3, 3, 148876991, by norm_num, by norm_num, (lucas_prime 148876991 14 [2, 5, 17, 547, 1601] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 (he : 531 % 2 = 0) (hnp : ¬(531 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 531 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_532 (he : 532 % 2 = 0) (hnp : ¬(532 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 532 ^ 3 = p * q + r :=
  absurd (by rw [show 532 ^ 3 / 2 - 1 = 75284383 by norm_num]; exact (lucas_prime 75284383 3 [2, 3, 23, 307, 1777] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))) hnp
private theorem exists_533 (he : 533 % 2 = 0) (hnp : ¬(533 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 533 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_534 (he : 534 % 2 = 0) (hnp : ¬(534 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 534 ^ 3 = p * q + r :=
  ⟨5, 37, 152273119, by norm_num, by norm_num, (lucas_prime 152273119 6 [2, 3, 25378853] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 25378853 2 [2, 2, 1759, 3607] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 (he : 535 % 2 = 0) (hnp : ¬(535 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 535 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_536 (he : 536 % 2 = 0) (hnp : ¬(536 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 536 ^ 3 = p * q + r :=
  ⟨3, 43, 153990527, by norm_num, by norm_num, (lucas_prime 153990527 5 [2, 661, 116483] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 116483 2 [2, 139, 419] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 (he : 537 % 2 = 0) (hnp : ¬(537 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 537 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_538 (he : 538 % 2 = 0) (hnp : ¬(538 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 538 ^ 3 = p * q + r :=
  ⟨3, 5, 155720857, by norm_num, by norm_num, (lucas_prime 155720857 5 [2, 2, 2, 3, 23, 282103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 282103 3 [2, 3, 47017] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 (he : 539 % 2 = 0) (hnp : ¬(539 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 539 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_540 (he : 540 % 2 = 0) (hnp : ¬(540 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 540 ^ 3 = p * q + r :=
  ⟨7, 7, 157463951, by norm_num, by norm_num, (lucas_prime 157463951 7 [2, 5, 5, 7, 7, 64271] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 64271 7 [2, 5, 6427] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 (he : 541 % 2 = 0) (hnp : ¬(541 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 541 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_542 (he : 542 % 2 = 0) (hnp : ¬(542 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 542 ^ 3 = p * q + r :=
  ⟨3, 17, 159220037, by norm_num, by norm_num, (lucas_prime 159220037 2 [2, 2, 101, 229, 1721] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 (he : 543 % 2 = 0) (hnp : ¬(543 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 543 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_544 (he : 544 % 2 = 0) (hnp : ¬(544 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 544 ^ 3 = p * q + r :=
  ⟨3, 11, 160989151, by norm_num, by norm_num, (lucas_prime 160989151 13 [2, 3, 5, 5, 7, 17, 29, 311] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 (he : 545 % 2 = 0) (hnp : ¬(545 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 545 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_546 (he : 546 % 2 = 0) (hnp : ¬(546 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 546 ^ 3 = p * q + r :=
  ⟨5, 11, 162771281, by norm_num, by norm_num, (lucas_prime 162771281 3 [2, 2, 2, 2, 5, 7, 290663] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 290663 5 [2, 19, 7649] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 (he : 547 % 2 = 0) (hnp : ¬(547 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 547 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_548 (he : 548 % 2 = 0) (hnp : ¬(548 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 548 ^ 3 = p * q + r :=
  ⟨3, 41, 164566469, by norm_num, by norm_num, (lucas_prime 164566469 2 [2, 2, 11, 193, 19379] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 (he : 549 % 2 = 0) (hnp : ¬(549 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 549 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_550 (he : 550 % 2 = 0) (hnp : ¬(550 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 550 ^ 3 = p * q + r :=
  ⟨3, 7, 166374979, by norm_num, by norm_num, (lucas_prime 166374979 3 [2, 3, 7, 11, 131, 2749] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 (he : 551 % 2 = 0) (hnp : ¬(551 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 551 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_552 (he : 552 % 2 = 0) (hnp : ¬(552 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 552 ^ 3 = p * q + r :=
  ⟨5, 19, 168196513, by norm_num, by norm_num, (lucas_prime 168196513 5 [2, 2, 2, 2, 2, 3, 11, 19, 83, 101] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 (he : 553 % 2 = 0) (hnp : ¬(553 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 553 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_554 (he : 554 % 2 = 0) (hnp : ¬(554 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 554 ^ 3 = p * q + r :=
  ⟨3, 7, 170031443, by norm_num, by norm_num, (lucas_prime 170031443 2 [2, 7, 12145103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 12145103 5 [2, 37, 41, 4003] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 (he : 555 % 2 = 0) (hnp : ¬(555 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 555 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_556 (he : 556 % 2 = 0) (hnp : ¬(556 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 556 ^ 3 = p * q + r :=
  ⟨3, 5, 171879601, by norm_num, by norm_num, (lucas_prime 171879601 19 [2, 2, 2, 2, 3, 5, 5, 43, 3331] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 (he : 557 % 2 = 0) (hnp : ¬(557 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 557 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_558 (he : 558 % 2 = 0) (hnp : ¬(558 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 558 ^ 3 = p * q + r :=
  ⟨5, 29, 173740967, by norm_num, by norm_num, (lucas_prime 173740967 5 [2, 7, 7, 1772867] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 1772867 2 [2, 886433] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 886433 3 [2, 2, 2, 2, 2, 27701] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 (he : 559 % 2 = 0) (hnp : ¬(559 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 559 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_560 (he : 560 % 2 = 0) (hnp : ¬(560 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 560 ^ 3 = p * q + r :=
  ⟨3, 19, 175615943, by norm_num, by norm_num, (lucas_prime 175615943 5 [2, 2551, 34421] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 (he : 561 % 2 = 0) (hnp : ¬(561 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 561 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_562 (he : 562 % 2 = 0) (hnp : ¬(562 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 562 ^ 3 = p * q + r :=
  ⟨3, 43, 177504199, by norm_num, by norm_num, (lucas_prime 177504199 3 [2, 3, 1613, 18341] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 (he : 563 % 2 = 0) (hnp : ¬(563 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 563 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_564 (he : 564 % 2 = 0) (hnp : ¬(564 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 564 ^ 3 = p * q + r :=
  absurd (by rw [show 564 ^ 3 / 2 - 1 = 89703071 by norm_num]; exact (lucas_prime 89703071 19 [2, 5, 443, 20249] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))) hnp
private theorem exists_565 (he : 565 % 2 = 0) (hnp : ¬(565 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 565 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_566 (he : 566 % 2 = 0) (hnp : ¬(566 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 566 ^ 3 = p * q + r :=
  ⟨3, 29, 181321409, by norm_num, by norm_num, (lucas_prime 181321409 3 [2, 2, 2, 2, 2, 2, 19, 149113] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 149113 5 [2, 2, 2, 3, 3, 19, 109] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 (he : 567 % 2 = 0) (hnp : ¬(567 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 567 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_568 (he : 568 % 2 = 0) (hnp : ¬(568 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 568 ^ 3 = p * q + r :=
  ⟨3, 7, 183250411, by norm_num, by norm_num, (lucas_prime 183250411 2 [2, 3, 5, 7, 872621] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 872621 2 [2, 2, 5, 7, 23, 271] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 (he : 569 % 2 = 0) (hnp : ¬(569 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 569 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_570 (he : 570 % 2 = 0) (hnp : ¬(570 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 570 ^ 3 = p * q + r :=
  ⟨7, 11, 185192923, by norm_num, by norm_num, (lucas_prime 185192923 3 [2, 3, 30865487] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 30865487 5 [2, 43, 358901] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 358901 2 [2, 2, 5, 5, 37, 97] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 (he : 571 % 2 = 0) (hnp : ¬(571 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 571 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_572 (he : 572 % 2 = 0) (hnp : ¬(572 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 572 ^ 3 = p * q + r :=
  ⟨3, 7, 187149227, by norm_num, by norm_num, (lucas_prime 187149227 2 [2, 11, 17, 311, 1609] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 (he : 573 % 2 = 0) (hnp : ¬(573 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 573 ^ 3 = p * q + r :=
  absurd he (by norm_num)
private theorem exists_574 (he : 574 % 2 = 0) (hnp : ¬(574 ^ 3 / 2 - 1).Prime) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 574 ^ 3 = p * q + r :=
  ⟨3, 5, 189119209, by norm_num, by norm_num, (lucas_prime 189119209 7 [2, 2, 2, 3, 29, 271723] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 271723 3 [2, 3, 11, 23, 179] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_275_294 (n : ℕ) (hlo : 275 ≤ n) (hhi : n ≤ 294) (he : n % 2 = 0) (hnp : ¬(n ^ 3 / 2 - 1).Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ n ^ 3 = p * q + r := by
  interval_cases n
  · exact exists_275 he hnp
  · exact exists_276 he hnp
  · exact exists_277 he hnp
  · exact exists_278 he hnp
  · exact exists_279 he hnp
  · exact exists_280 he hnp
  · exact exists_281 he hnp
  · exact exists_282 he hnp
  · exact exists_283 he hnp
  · exact exists_284 he hnp
  · exact exists_285 he hnp
  · exact exists_286 he hnp
  · exact exists_287 he hnp
  · exact exists_288 he hnp
  · exact exists_289 he hnp
  · exact exists_290 he hnp
  · exact exists_291 he hnp
  · exact exists_292 he hnp
  · exact exists_293 he hnp
  · exact exists_294 he hnp
private theorem exists_block_295_314 (n : ℕ) (hlo : 295 ≤ n) (hhi : n ≤ 314) (he : n % 2 = 0) (hnp : ¬(n ^ 3 / 2 - 1).Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ n ^ 3 = p * q + r := by
  interval_cases n
  · exact exists_295 he hnp
  · exact exists_296 he hnp
  · exact exists_297 he hnp
  · exact exists_298 he hnp
  · exact exists_299 he hnp
  · exact exists_300 he hnp
  · exact exists_301 he hnp
  · exact exists_302 he hnp
  · exact exists_303 he hnp
  · exact exists_304 he hnp
  · exact exists_305 he hnp
  · exact exists_306 he hnp
  · exact exists_307 he hnp
  · exact exists_308 he hnp
  · exact exists_309 he hnp
  · exact exists_310 he hnp
  · exact exists_311 he hnp
  · exact exists_312 he hnp
  · exact exists_313 he hnp
  · exact exists_314 he hnp
private theorem exists_block_315_334 (n : ℕ) (hlo : 315 ≤ n) (hhi : n ≤ 334) (he : n % 2 = 0) (hnp : ¬(n ^ 3 / 2 - 1).Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ n ^ 3 = p * q + r := by
  interval_cases n
  · exact exists_315 he hnp
  · exact exists_316 he hnp
  · exact exists_317 he hnp
  · exact exists_318 he hnp
  · exact exists_319 he hnp
  · exact exists_320 he hnp
  · exact exists_321 he hnp
  · exact exists_322 he hnp
  · exact exists_323 he hnp
  · exact exists_324 he hnp
  · exact exists_325 he hnp
  · exact exists_326 he hnp
  · exact exists_327 he hnp
  · exact exists_328 he hnp
  · exact exists_329 he hnp
  · exact exists_330 he hnp
  · exact exists_331 he hnp
  · exact exists_332 he hnp
  · exact exists_333 he hnp
  · exact exists_334 he hnp
private theorem exists_block_335_354 (n : ℕ) (hlo : 335 ≤ n) (hhi : n ≤ 354) (he : n % 2 = 0) (hnp : ¬(n ^ 3 / 2 - 1).Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ n ^ 3 = p * q + r := by
  interval_cases n
  · exact exists_335 he hnp
  · exact exists_336 he hnp
  · exact exists_337 he hnp
  · exact exists_338 he hnp
  · exact exists_339 he hnp
  · exact exists_340 he hnp
  · exact exists_341 he hnp
  · exact exists_342 he hnp
  · exact exists_343 he hnp
  · exact exists_344 he hnp
  · exact exists_345 he hnp
  · exact exists_346 he hnp
  · exact exists_347 he hnp
  · exact exists_348 he hnp
  · exact exists_349 he hnp
  · exact exists_350 he hnp
  · exact exists_351 he hnp
  · exact exists_352 he hnp
  · exact exists_353 he hnp
  · exact exists_354 he hnp
private theorem exists_block_355_374 (n : ℕ) (hlo : 355 ≤ n) (hhi : n ≤ 374) (he : n % 2 = 0) (hnp : ¬(n ^ 3 / 2 - 1).Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ n ^ 3 = p * q + r := by
  interval_cases n
  · exact exists_355 he hnp
  · exact exists_356 he hnp
  · exact exists_357 he hnp
  · exact exists_358 he hnp
  · exact exists_359 he hnp
  · exact exists_360 he hnp
  · exact exists_361 he hnp
  · exact exists_362 he hnp
  · exact exists_363 he hnp
  · exact exists_364 he hnp
  · exact exists_365 he hnp
  · exact exists_366 he hnp
  · exact exists_367 he hnp
  · exact exists_368 he hnp
  · exact exists_369 he hnp
  · exact exists_370 he hnp
  · exact exists_371 he hnp
  · exact exists_372 he hnp
  · exact exists_373 he hnp
  · exact exists_374 he hnp
private theorem exists_block_375_394 (n : ℕ) (hlo : 375 ≤ n) (hhi : n ≤ 394) (he : n % 2 = 0) (hnp : ¬(n ^ 3 / 2 - 1).Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ n ^ 3 = p * q + r := by
  interval_cases n
  · exact exists_375 he hnp
  · exact exists_376 he hnp
  · exact exists_377 he hnp
  · exact exists_378 he hnp
  · exact exists_379 he hnp
  · exact exists_380 he hnp
  · exact exists_381 he hnp
  · exact exists_382 he hnp
  · exact exists_383 he hnp
  · exact exists_384 he hnp
  · exact exists_385 he hnp
  · exact exists_386 he hnp
  · exact exists_387 he hnp
  · exact exists_388 he hnp
  · exact exists_389 he hnp
  · exact exists_390 he hnp
  · exact exists_391 he hnp
  · exact exists_392 he hnp
  · exact exists_393 he hnp
  · exact exists_394 he hnp
private theorem exists_block_395_414 (n : ℕ) (hlo : 395 ≤ n) (hhi : n ≤ 414) (he : n % 2 = 0) (hnp : ¬(n ^ 3 / 2 - 1).Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ n ^ 3 = p * q + r := by
  interval_cases n
  · exact exists_395 he hnp
  · exact exists_396 he hnp
  · exact exists_397 he hnp
  · exact exists_398 he hnp
  · exact exists_399 he hnp
  · exact exists_400 he hnp
  · exact exists_401 he hnp
  · exact exists_402 he hnp
  · exact exists_403 he hnp
  · exact exists_404 he hnp
  · exact exists_405 he hnp
  · exact exists_406 he hnp
  · exact exists_407 he hnp
  · exact exists_408 he hnp
  · exact exists_409 he hnp
  · exact exists_410 he hnp
  · exact exists_411 he hnp
  · exact exists_412 he hnp
  · exact exists_413 he hnp
  · exact exists_414 he hnp
private theorem exists_block_415_434 (n : ℕ) (hlo : 415 ≤ n) (hhi : n ≤ 434) (he : n % 2 = 0) (hnp : ¬(n ^ 3 / 2 - 1).Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ n ^ 3 = p * q + r := by
  interval_cases n
  · exact exists_415 he hnp
  · exact exists_416 he hnp
  · exact exists_417 he hnp
  · exact exists_418 he hnp
  · exact exists_419 he hnp
  · exact exists_420 he hnp
  · exact exists_421 he hnp
  · exact exists_422 he hnp
  · exact exists_423 he hnp
  · exact exists_424 he hnp
  · exact exists_425 he hnp
  · exact exists_426 he hnp
  · exact exists_427 he hnp
  · exact exists_428 he hnp
  · exact exists_429 he hnp
  · exact exists_430 he hnp
  · exact exists_431 he hnp
  · exact exists_432 he hnp
  · exact exists_433 he hnp
  · exact exists_434 he hnp
private theorem exists_block_435_454 (n : ℕ) (hlo : 435 ≤ n) (hhi : n ≤ 454) (he : n % 2 = 0) (hnp : ¬(n ^ 3 / 2 - 1).Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ n ^ 3 = p * q + r := by
  interval_cases n
  · exact exists_435 he hnp
  · exact exists_436 he hnp
  · exact exists_437 he hnp
  · exact exists_438 he hnp
  · exact exists_439 he hnp
  · exact exists_440 he hnp
  · exact exists_441 he hnp
  · exact exists_442 he hnp
  · exact exists_443 he hnp
  · exact exists_444 he hnp
  · exact exists_445 he hnp
  · exact exists_446 he hnp
  · exact exists_447 he hnp
  · exact exists_448 he hnp
  · exact exists_449 he hnp
  · exact exists_450 he hnp
  · exact exists_451 he hnp
  · exact exists_452 he hnp
  · exact exists_453 he hnp
  · exact exists_454 he hnp
private theorem exists_block_455_474 (n : ℕ) (hlo : 455 ≤ n) (hhi : n ≤ 474) (he : n % 2 = 0) (hnp : ¬(n ^ 3 / 2 - 1).Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ n ^ 3 = p * q + r := by
  interval_cases n
  · exact exists_455 he hnp
  · exact exists_456 he hnp
  · exact exists_457 he hnp
  · exact exists_458 he hnp
  · exact exists_459 he hnp
  · exact exists_460 he hnp
  · exact exists_461 he hnp
  · exact exists_462 he hnp
  · exact exists_463 he hnp
  · exact exists_464 he hnp
  · exact exists_465 he hnp
  · exact exists_466 he hnp
  · exact exists_467 he hnp
  · exact exists_468 he hnp
  · exact exists_469 he hnp
  · exact exists_470 he hnp
  · exact exists_471 he hnp
  · exact exists_472 he hnp
  · exact exists_473 he hnp
  · exact exists_474 he hnp
private theorem exists_block_475_494 (n : ℕ) (hlo : 475 ≤ n) (hhi : n ≤ 494) (he : n % 2 = 0) (hnp : ¬(n ^ 3 / 2 - 1).Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ n ^ 3 = p * q + r := by
  interval_cases n
  · exact exists_475 he hnp
  · exact exists_476 he hnp
  · exact exists_477 he hnp
  · exact exists_478 he hnp
  · exact exists_479 he hnp
  · exact exists_480 he hnp
  · exact exists_481 he hnp
  · exact exists_482 he hnp
  · exact exists_483 he hnp
  · exact exists_484 he hnp
  · exact exists_485 he hnp
  · exact exists_486 he hnp
  · exact exists_487 he hnp
  · exact exists_488 he hnp
  · exact exists_489 he hnp
  · exact exists_490 he hnp
  · exact exists_491 he hnp
  · exact exists_492 he hnp
  · exact exists_493 he hnp
  · exact exists_494 he hnp
private theorem exists_block_495_514 (n : ℕ) (hlo : 495 ≤ n) (hhi : n ≤ 514) (he : n % 2 = 0) (hnp : ¬(n ^ 3 / 2 - 1).Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ n ^ 3 = p * q + r := by
  interval_cases n
  · exact exists_495 he hnp
  · exact exists_496 he hnp
  · exact exists_497 he hnp
  · exact exists_498 he hnp
  · exact exists_499 he hnp
  · exact exists_500 he hnp
  · exact exists_501 he hnp
  · exact exists_502 he hnp
  · exact exists_503 he hnp
  · exact exists_504 he hnp
  · exact exists_505 he hnp
  · exact exists_506 he hnp
  · exact exists_507 he hnp
  · exact exists_508 he hnp
  · exact exists_509 he hnp
  · exact exists_510 he hnp
  · exact exists_511 he hnp
  · exact exists_512 he hnp
  · exact exists_513 he hnp
  · exact exists_514 he hnp
private theorem exists_block_515_534 (n : ℕ) (hlo : 515 ≤ n) (hhi : n ≤ 534) (he : n % 2 = 0) (hnp : ¬(n ^ 3 / 2 - 1).Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ n ^ 3 = p * q + r := by
  interval_cases n
  · exact exists_515 he hnp
  · exact exists_516 he hnp
  · exact exists_517 he hnp
  · exact exists_518 he hnp
  · exact exists_519 he hnp
  · exact exists_520 he hnp
  · exact exists_521 he hnp
  · exact exists_522 he hnp
  · exact exists_523 he hnp
  · exact exists_524 he hnp
  · exact exists_525 he hnp
  · exact exists_526 he hnp
  · exact exists_527 he hnp
  · exact exists_528 he hnp
  · exact exists_529 he hnp
  · exact exists_530 he hnp
  · exact exists_531 he hnp
  · exact exists_532 he hnp
  · exact exists_533 he hnp
  · exact exists_534 he hnp
private theorem exists_block_535_554 (n : ℕ) (hlo : 535 ≤ n) (hhi : n ≤ 554) (he : n % 2 = 0) (hnp : ¬(n ^ 3 / 2 - 1).Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ n ^ 3 = p * q + r := by
  interval_cases n
  · exact exists_535 he hnp
  · exact exists_536 he hnp
  · exact exists_537 he hnp
  · exact exists_538 he hnp
  · exact exists_539 he hnp
  · exact exists_540 he hnp
  · exact exists_541 he hnp
  · exact exists_542 he hnp
  · exact exists_543 he hnp
  · exact exists_544 he hnp
  · exact exists_545 he hnp
  · exact exists_546 he hnp
  · exact exists_547 he hnp
  · exact exists_548 he hnp
  · exact exists_549 he hnp
  · exact exists_550 he hnp
  · exact exists_551 he hnp
  · exact exists_552 he hnp
  · exact exists_553 he hnp
  · exact exists_554 he hnp
private theorem exists_block_555_574 (n : ℕ) (hlo : 555 ≤ n) (hhi : n ≤ 574) (he : n % 2 = 0) (hnp : ¬(n ^ 3 / 2 - 1).Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ n ^ 3 = p * q + r := by
  interval_cases n
  · exact exists_555 he hnp
  · exact exists_556 he hnp
  · exact exists_557 he hnp
  · exact exists_558 he hnp
  · exact exists_559 he hnp
  · exact exists_560 he hnp
  · exact exists_561 he hnp
  · exact exists_562 he hnp
  · exact exists_563 he hnp
  · exact exists_564 he hnp
  · exact exists_565 he hnp
  · exact exists_566 he hnp
  · exact exists_567 he hnp
  · exact exists_568 he hnp
  · exact exists_569 he hnp
  · exact exists_570 he hnp
  · exact exists_571 he hnp
  · exact exists_572 he hnp
  · exact exists_573 he hnp
  · exact exists_574 he hnp

private theorem exists_of_range (n : ℕ) (hlo : 275 ≤ n) (hN : n ≤ 574) (he : n % 2 = 0) (hnp : ¬(n ^ 3 / 2 - 1).Prime) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ n ^ 3 = p * q + r := by
  rcases Nat.lt_or_ge n 295 with h295 | h295
  · exact exists_block_275_294 n hlo (Nat.lt_succ_iff.mp h295) he hnp
  rcases Nat.lt_or_ge n 315 with h315 | h315
  · exact exists_block_295_314 n h295 (Nat.lt_succ_iff.mp h315) he hnp
  rcases Nat.lt_or_ge n 335 with h335 | h335
  · exact exists_block_315_334 n h315 (Nat.lt_succ_iff.mp h335) he hnp
  rcases Nat.lt_or_ge n 355 with h355 | h355
  · exact exists_block_335_354 n h335 (Nat.lt_succ_iff.mp h355) he hnp
  rcases Nat.lt_or_ge n 375 with h375 | h375
  · exact exists_block_355_374 n h355 (Nat.lt_succ_iff.mp h375) he hnp
  rcases Nat.lt_or_ge n 395 with h395 | h395
  · exact exists_block_375_394 n h375 (Nat.lt_succ_iff.mp h395) he hnp
  rcases Nat.lt_or_ge n 415 with h415 | h415
  · exact exists_block_395_414 n h395 (Nat.lt_succ_iff.mp h415) he hnp
  rcases Nat.lt_or_ge n 435 with h435 | h435
  · exact exists_block_415_434 n h415 (Nat.lt_succ_iff.mp h435) he hnp
  rcases Nat.lt_or_ge n 455 with h455 | h455
  · exact exists_block_435_454 n h435 (Nat.lt_succ_iff.mp h455) he hnp
  rcases Nat.lt_or_ge n 475 with h475 | h475
  · exact exists_block_455_474 n h455 (Nat.lt_succ_iff.mp h475) he hnp
  rcases Nat.lt_or_ge n 495 with h495 | h495
  · exact exists_block_475_494 n h475 (Nat.lt_succ_iff.mp h495) he hnp
  rcases Nat.lt_or_ge n 515 with h515 | h515
  · exact exists_block_495_514 n h495 (Nat.lt_succ_iff.mp h515) he hnp
  rcases Nat.lt_or_ge n 535 with h535 | h535
  · exact exists_block_515_534 n h515 (Nat.lt_succ_iff.mp h535) he hnp
  rcases Nat.lt_or_ge n 555 with h555 | h555
  · exact exists_block_535_554 n h535 (Nat.lt_succ_iff.mp h555) he hnp
  exact exists_block_555_574 n h555 hN he hnp

def H1 : Prop :=
  ∀ n : ℕ, 275 ≤ n → n ≤ 574 → n % 2 = 0 → ¬(n ^ 3 / 2 - 1).Prime → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ n ^ 3 = p * q + r

def H2 : Prop :=
  ∀ n : ℕ, 575 ≤ n → n % 2 = 0 → ¬(n ^ 3 / 2 - 1).Prime → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ n ^ 3 = p * q + r

theorem H1_holds : H1 := by
  intro n hlo hhi he hnp
  exact exists_of_range n hlo hhi he hnp

theorem main : H1 → H2 → OMA.R_oeis_a397155_R1_H2_R1.H2 := by
  intro h1 h2 n hlo he hnp
  rcases Nat.lt_or_ge 574 n with h | h
  · exact h2 n h he hnp
  · exact h1 n hlo h he hnp

end OMA.R_oeis_a397155_R1_H2_R1_H2_R1
