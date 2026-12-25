import OMAReductions.R_oeis_a285786_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a285786.R1.H2.R1.H2.R1.H2.R1 at k = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a285786_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_451 : ∃ p : ℕ, Nat.Prime p ∧ (451 + 1) ^ 2 < p ∧ p < (451 + 1) * (451 + 2) :=
  ⟨204311, (lucas_prime 204311 14 [2, 5, 20431] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_452 : ∃ p : ℕ, Nat.Prime p ∧ (452 + 1) ^ 2 < p ∧ p < (452 + 1) * (452 + 2) :=
  ⟨205211, (lucas_prime 205211 2 [2, 5, 20521] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_453 : ∃ p : ℕ, Nat.Prime p ∧ (453 + 1) ^ 2 < p ∧ p < (453 + 1) * (453 + 2) :=
  ⟨206123, (lucas_prime 206123 2 [2, 7, 14723] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_454 : ∃ p : ℕ, Nat.Prime p ∧ (454 + 1) ^ 2 < p ∧ p < (454 + 1) * (454 + 2) :=
  ⟨207029, (lucas_prime 207029 2 [2, 2, 73, 709] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_455 : ∃ p : ℕ, Nat.Prime p ∧ (455 + 1) ^ 2 < p ∧ p < (455 + 1) * (455 + 2) :=
  ⟨207941, (lucas_prime 207941 2 [2, 2, 5, 37, 281] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_456 : ∃ p : ℕ, Nat.Prime p ∧ (456 + 1) ^ 2 < p ∧ p < (456 + 1) * (456 + 2) :=
  ⟨208877, (lucas_prime 208877 2 [2, 2, 79, 661] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_457 : ∃ p : ℕ, Nat.Prime p ∧ (457 + 1) ^ 2 < p ∧ p < (457 + 1) * (457 + 2) :=
  ⟨209767, (lucas_prime 209767 6 [2, 3, 34961] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_458 : ∃ p : ℕ, Nat.Prime p ∧ (458 + 1) ^ 2 < p ∧ p < (458 + 1) * (458 + 2) :=
  ⟨210709, (lucas_prime 210709 2 [2, 2, 3, 3, 3, 1951] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_459 : ∃ p : ℕ, Nat.Prime p ∧ (459 + 1) ^ 2 < p ∧ p < (459 + 1) * (459 + 2) :=
  ⟨211619, (lucas_prime 211619 2 [2, 11, 9619] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_460 : ∃ p : ℕ, Nat.Prime p ∧ (460 + 1) ^ 2 < p ∧ p < (460 + 1) * (460 + 2) :=
  ⟨212557, (lucas_prime 212557 2 [2, 2, 3, 17713] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_461 : ∃ p : ℕ, Nat.Prime p ∧ (461 + 1) ^ 2 < p ∧ p < (461 + 1) * (461 + 2) :=
  ⟨213449, (lucas_prime 213449 3 [2, 2, 2, 26681] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_462 : ∃ p : ℕ, Nat.Prime p ∧ (462 + 1) ^ 2 < p ∧ p < (462 + 1) * (462 + 2) :=
  ⟨214373, (lucas_prime 214373 2 [2, 2, 53593] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_463 : ∃ p : ℕ, Nat.Prime p ∧ (463 + 1) ^ 2 < p ∧ p < (463 + 1) * (463 + 2) :=
  ⟨215297, (lucas_prime 215297 3 [2, 2, 2, 2, 2, 2, 2, 2, 29, 29] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_464 : ∃ p : ℕ, Nat.Prime p ∧ (464 + 1) ^ 2 < p ∧ p < (464 + 1) * (464 + 2) :=
  ⟨216233, (lucas_prime 216233 3 [2, 2, 2, 151, 179] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_465 : ∃ p : ℕ, Nat.Prime p ∧ (465 + 1) ^ 2 < p ∧ p < (465 + 1) * (465 + 2) :=
  ⟨217157, (lucas_prime 217157 2 [2, 2, 233, 233] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_466 : ∃ p : ℕ, Nat.Prime p ∧ (466 + 1) ^ 2 < p ∧ p < (466 + 1) * (466 + 2) :=
  ⟨218107, (lucas_prime 218107 2 [2, 3, 3, 3, 7, 577] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_467 : ∃ p : ℕ, Nat.Prime p ∧ (467 + 1) ^ 2 < p ∧ p < (467 + 1) * (467 + 2) :=
  ⟨219031, (lucas_prime 219031 6 [2, 3, 5, 7, 7, 149] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_468 : ∃ p : ℕ, Nat.Prime p ∧ (468 + 1) ^ 2 < p ∧ p < (468 + 1) * (468 + 2) :=
  ⟨219971, (lucas_prime 219971 6 [2, 5, 21997] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_469 : ∃ p : ℕ, Nat.Prime p ∧ (469 + 1) ^ 2 < p ∧ p < (469 + 1) * (469 + 2) :=
  ⟨220901, (lucas_prime 220901 2 [2, 2, 5, 5, 47, 47] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_470 : ∃ p : ℕ, Nat.Prime p ∧ (470 + 1) ^ 2 < p ∧ p < (470 + 1) * (470 + 2) :=
  ⟨221849, (lucas_prime 221849 3 [2, 2, 2, 11, 2521] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_471 : ∃ p : ℕ, Nat.Prime p ∧ (471 + 1) ^ 2 < p ∧ p < (471 + 1) * (471 + 2) :=
  ⟨222787, (lucas_prime 222787 2 [2, 3, 3, 12377] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_472 : ∃ p : ℕ, Nat.Prime p ∧ (472 + 1) ^ 2 < p ∧ p < (472 + 1) * (472 + 2) :=
  ⟨223747, (lucas_prime 223747 2 [2, 3, 89, 419] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_473 : ∃ p : ℕ, Nat.Prime p ∧ (473 + 1) ^ 2 < p ∧ p < (473 + 1) * (473 + 2) :=
  ⟨224677, (lucas_prime 224677 2 [2, 2, 3, 3, 79, 79] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_474 : ∃ p : ℕ, Nat.Prime p ∧ (474 + 1) ^ 2 < p ∧ p < (474 + 1) * (474 + 2) :=
  ⟨225629, (lucas_prime 225629 2 [2, 2, 13, 4339] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_475 : ∃ p : ℕ, Nat.Prime p ∧ (475 + 1) ^ 2 < p ∧ p < (475 + 1) * (475 + 2) :=
  ⟨226601, (lucas_prime 226601 3 [2, 2, 2, 5, 5, 11, 103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_476 : ∃ p : ℕ, Nat.Prime p ∧ (476 + 1) ^ 2 < p ∧ p < (476 + 1) * (476 + 2) :=
  ⟨227531, (lucas_prime 227531 2 [2, 5, 61, 373] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_477 : ∃ p : ℕ, Nat.Prime p ∧ (477 + 1) ^ 2 < p ∧ p < (477 + 1) * (477 + 2) :=
  ⟨228509, (lucas_prime 228509 2 [2, 2, 7, 8161] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_478 : ∃ p : ℕ, Nat.Prime p ∧ (478 + 1) ^ 2 < p ∧ p < (478 + 1) * (478 + 2) :=
  ⟨229459, (lucas_prime 229459 2 [2, 3, 167, 229] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_479 : ∃ p : ℕ, Nat.Prime p ∧ (479 + 1) ^ 2 < p ∧ p < (479 + 1) * (479 + 2) :=
  ⟨230431, (lucas_prime 230431 3 [2, 3, 5, 7681] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_480 : ∃ p : ℕ, Nat.Prime p ∧ (480 + 1) ^ 2 < p ∧ p < (480 + 1) * (480 + 2) :=
  ⟨231367, (lucas_prime 231367 3 [2, 3, 38561] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_481 : ∃ p : ℕ, Nat.Prime p ∧ (481 + 1) ^ 2 < p ∧ p < (481 + 1) * (481 + 2) :=
  ⟨232333, (lucas_prime 232333 5 [2, 2, 3, 19, 1019] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_482 : ∃ p : ℕ, Nat.Prime p ∧ (482 + 1) ^ 2 < p ∧ p < (482 + 1) * (482 + 2) :=
  ⟨233293, (lucas_prime 233293 2 [2, 2, 3, 19441] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_483 : ∃ p : ℕ, Nat.Prime p ∧ (483 + 1) ^ 2 < p ∧ p < (483 + 1) * (483 + 2) :=
  ⟨234259, (lucas_prime 234259 2 [2, 3, 39043] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_484 : ∃ p : ℕ, Nat.Prime p ∧ (484 + 1) ^ 2 < p ∧ p < (484 + 1) * (484 + 2) :=
  ⟨235231, (lucas_prime 235231 3 [2, 3, 5, 7841] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_485 : ∃ p : ℕ, Nat.Prime p ∧ (485 + 1) ^ 2 < p ∧ p < (485 + 1) * (485 + 2) :=
  ⟨236207, (lucas_prime 236207 5 [2, 89, 1327] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_486 : ∃ p : ℕ, Nat.Prime p ∧ (486 + 1) ^ 2 < p ∧ p < (486 + 1) * (486 + 2) :=
  ⟨237173, (lucas_prime 237173 2 [2, 2, 13, 4561] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_487 : ∃ p : ℕ, Nat.Prime p ∧ (487 + 1) ^ 2 < p ∧ p < (487 + 1) * (487 + 2) :=
  ⟨238151, (lucas_prime 238151 7 [2, 5, 5, 11, 433] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_488 : ∃ p : ℕ, Nat.Prime p ∧ (488 + 1) ^ 2 < p ∧ p < (488 + 1) * (488 + 2) :=
  ⟨239137, (lucas_prime 239137 5 [2, 2, 2, 2, 2, 3, 47, 53] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_489 : ∃ p : ℕ, Nat.Prime p ∧ (489 + 1) ^ 2 < p ∧ p < (489 + 1) * (489 + 2) :=
  ⟨240101, (lucas_prime 240101 3 [2, 2, 5, 5, 7, 7, 7, 7] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_490 : ∃ p : ℕ, Nat.Prime p ∧ (490 + 1) ^ 2 < p ∧ p < (490 + 1) * (490 + 2) :=
  ⟨241093, (lucas_prime 241093 2 [2, 2, 3, 3, 37, 181] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_491 : ∃ p : ℕ, Nat.Prime p ∧ (491 + 1) ^ 2 < p ∧ p < (491 + 1) * (491 + 2) :=
  ⟨242069, (lucas_prime 242069 2 [2, 2, 73, 829] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_492 : ∃ p : ℕ, Nat.Prime p ∧ (492 + 1) ^ 2 < p ∧ p < (492 + 1) * (492 + 2) :=
  ⟨243073, (lucas_prime 243073 7 [2, 2, 2, 2, 2, 2, 2, 3, 3, 211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_493 : ∃ p : ℕ, Nat.Prime p ∧ (493 + 1) ^ 2 < p ∧ p < (493 + 1) * (493 + 2) :=
  ⟨244043, (lucas_prime 244043 2 [2, 122021] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_494 : ∃ p : ℕ, Nat.Prime p ∧ (494 + 1) ^ 2 < p ∧ p < (494 + 1) * (494 + 2) :=
  ⟨245029, (lucas_prime 245029 2 [2, 2, 3, 7, 2917] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_495 : ∃ p : ℕ, Nat.Prime p ∧ (495 + 1) ^ 2 < p ∧ p < (495 + 1) * (495 + 2) :=
  ⟨246017, (lucas_prime 246017 3 [2, 2, 2, 2, 2, 2, 2, 2, 31, 31] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_496 : ∃ p : ℕ, Nat.Prime p ∧ (496 + 1) ^ 2 < p ∧ p < (496 + 1) * (496 + 2) :=
  ⟨247031, (lucas_prime 247031 7 [2, 5, 7, 3529] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_497 : ∃ p : ℕ, Nat.Prime p ∧ (497 + 1) ^ 2 < p ∧ p < (497 + 1) * (497 + 2) :=
  ⟨248021, (lucas_prime 248021 2 [2, 2, 5, 12401] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_498 : ∃ p : ℕ, Nat.Prime p ∧ (498 + 1) ^ 2 < p ∧ p < (498 + 1) * (498 + 2) :=
  ⟨249017, (lucas_prime 249017 3 [2, 2, 2, 17, 1831] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_499 : ∃ p : ℕ, Nat.Prime p ∧ (499 + 1) ^ 2 < p ∧ p < (499 + 1) * (499 + 2) :=
  ⟨250007, (lucas_prime 250007 5 [2, 125003] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_500 : ∃ p : ℕ, Nat.Prime p ∧ (500 + 1) ^ 2 < p ∧ p < (500 + 1) * (500 + 2) :=
  ⟨251003, (lucas_prime 251003 2 [2, 41, 3061] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_501 : ∃ p : ℕ, Nat.Prime p ∧ (501 + 1) ^ 2 < p ∧ p < (501 + 1) * (501 + 2) :=
  ⟨252013, (lucas_prime 252013 6 [2, 2, 3, 21001] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_502 : ∃ p : ℕ, Nat.Prime p ∧ (502 + 1) ^ 2 < p ∧ p < (502 + 1) * (502 + 2) :=
  ⟨253013, (lucas_prime 253013 2 [2, 2, 43, 1471] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_503 : ∃ p : ℕ, Nat.Prime p ∧ (503 + 1) ^ 2 < p ∧ p < (503 + 1) * (503 + 2) :=
  ⟨254021, (lucas_prime 254021 2 [2, 2, 5, 13, 977] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_504 : ∃ p : ℕ, Nat.Prime p ∧ (504 + 1) ^ 2 < p ∧ p < (504 + 1) * (504 + 2) :=
  ⟨255043, (lucas_prime 255043 2 [2, 3, 3, 3, 4723] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_505 : ∃ p : ℕ, Nat.Prime p ∧ (505 + 1) ^ 2 < p ∧ p < (505 + 1) * (505 + 2) :=
  ⟨256049, (lucas_prime 256049 3 [2, 2, 2, 2, 13, 1231] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_506 : ∃ p : ℕ, Nat.Prime p ∧ (506 + 1) ^ 2 < p ∧ p < (506 + 1) * (506 + 2) :=
  ⟨257053, (lucas_prime 257053 2 [2, 2, 3, 31, 691] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_507 : ∃ p : ℕ, Nat.Prime p ∧ (507 + 1) ^ 2 < p ∧ p < (507 + 1) * (507 + 2) :=
  ⟨258067, (lucas_prime 258067 2 [2, 3, 3, 3, 3, 3, 3, 3, 59] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_508 : ∃ p : ℕ, Nat.Prime p ∧ (508 + 1) ^ 2 < p ∧ p < (508 + 1) * (508 + 2) :=
  ⟨259099, (lucas_prime 259099 2 [2, 3, 7, 31, 199] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_509 : ∃ p : ℕ, Nat.Prime p ∧ (509 + 1) ^ 2 < p ∧ p < (509 + 1) * (509 + 2) :=
  ⟨260111, (lucas_prime 260111 13 [2, 5, 19, 37, 37] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_510 : ∃ p : ℕ, Nat.Prime p ∧ (510 + 1) ^ 2 < p ∧ p < (510 + 1) * (510 + 2) :=
  ⟨261127, (lucas_prime 261127 3 [2, 3, 3, 89, 163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_511 : ∃ p : ℕ, Nat.Prime p ∧ (511 + 1) ^ 2 < p ∧ p < (511 + 1) * (511 + 2) :=
  ⟨262147, (lucas_prime 262147 2 [2, 3, 43691] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_512 : ∃ p : ℕ, Nat.Prime p ∧ (512 + 1) ^ 2 < p ∧ p < (512 + 1) * (512 + 2) :=
  ⟨263171, (lucas_prime 263171 2 [2, 5, 26317] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_513 : ∃ p : ℕ, Nat.Prime p ∧ (513 + 1) ^ 2 < p ∧ p < (513 + 1) * (513 + 2) :=
  ⟨264211, (lucas_prime 264211 2 [2, 3, 5, 8807] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_514 : ∃ p : ℕ, Nat.Prime p ∧ (514 + 1) ^ 2 < p ∧ p < (514 + 1) * (514 + 2) :=
  ⟨265231, (lucas_prime 265231 6 [2, 3, 3, 5, 7, 421] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_515 : ∃ p : ℕ, Nat.Prime p ∧ (515 + 1) ^ 2 < p ∧ p < (515 + 1) * (515 + 2) :=
  ⟨266261, (lucas_prime 266261 3 [2, 2, 5, 13313] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_516 : ∃ p : ℕ, Nat.Prime p ∧ (516 + 1) ^ 2 < p ∧ p < (516 + 1) * (516 + 2) :=
  ⟨267299, (lucas_prime 267299 2 [2, 133649] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_517 : ∃ p : ℕ, Nat.Prime p ∧ (517 + 1) ^ 2 < p ∧ p < (517 + 1) * (517 + 2) :=
  ⟨268343, (lucas_prime 268343 5 [2, 134171] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_518 : ∃ p : ℕ, Nat.Prime p ∧ (518 + 1) ^ 2 < p ∧ p < (518 + 1) * (518 + 2) :=
  ⟨269377, (lucas_prime 269377 5 [2, 2, 2, 2, 2, 2, 3, 23, 61] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_519 : ∃ p : ℕ, Nat.Prime p ∧ (519 + 1) ^ 2 < p ∧ p < (519 + 1) * (519 + 2) :=
  ⟨270407, (lucas_prime 270407 5 [2, 53, 2551] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_520 : ∃ p : ℕ, Nat.Prime p ∧ (520 + 1) ^ 2 < p ∧ p < (520 + 1) * (520 + 2) :=
  ⟨271451, (lucas_prime 271451 2 [2, 5, 5, 61, 89] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_521 : ∃ p : ℕ, Nat.Prime p ∧ (521 + 1) ^ 2 < p ∧ p < (521 + 1) * (521 + 2) :=
  ⟨272507, (lucas_prime 272507 2 [2, 13, 47, 223] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_522 : ∃ p : ℕ, Nat.Prime p ∧ (522 + 1) ^ 2 < p ∧ p < (522 + 1) * (522 + 2) :=
  ⟨273551, (lucas_prime 273551 11 [2, 5, 5, 5471] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_523 : ∃ p : ℕ, Nat.Prime p ∧ (523 + 1) ^ 2 < p ∧ p < (523 + 1) * (523 + 2) :=
  ⟨274579, (lucas_prime 274579 2 [2, 3, 45763] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_524 : ∃ p : ℕ, Nat.Prime p ∧ (524 + 1) ^ 2 < p ∧ p < (524 + 1) * (524 + 2) :=
  ⟨275641, (lucas_prime 275641 47 [2, 2, 2, 3, 5, 2297] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_525 : ∃ p : ℕ, Nat.Prime p ∧ (525 + 1) ^ 2 < p ∧ p < (525 + 1) * (525 + 2) :=
  ⟨276707, (lucas_prime 276707 2 [2, 31, 4463] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_526 : ∃ p : ℕ, Nat.Prime p ∧ (526 + 1) ^ 2 < p ∧ p < (526 + 1) * (526 + 2) :=
  ⟨277741, (lucas_prime 277741 2 [2, 2, 3, 3, 5, 1543] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_527 : ∃ p : ℕ, Nat.Prime p ∧ (527 + 1) ^ 2 < p ∧ p < (527 + 1) * (527 + 2) :=
  ⟨278801, (lucas_prime 278801 3 [2, 2, 2, 2, 5, 5, 17, 41] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_528 : ∃ p : ℕ, Nat.Prime p ∧ (528 + 1) ^ 2 < p ∧ p < (528 + 1) * (528 + 2) :=
  ⟨279847, (lucas_prime 279847 6 [2, 3, 3, 7, 2221] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_529 : ∃ p : ℕ, Nat.Prime p ∧ (529 + 1) ^ 2 < p ∧ p < (529 + 1) * (529 + 2) :=
  ⟨280909, (lucas_prime 280909 7 [2, 2, 3, 3, 3, 3, 3, 17, 17] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_530 : ∃ p : ℕ, Nat.Prime p ∧ (530 + 1) ^ 2 < p ∧ p < (530 + 1) * (530 + 2) :=
  ⟨281971, (lucas_prime 281971 2 [2, 3, 3, 5, 13, 241] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_531 : ∃ p : ℕ, Nat.Prime p ∧ (531 + 1) ^ 2 < p ∧ p < (531 + 1) * (531 + 2) :=
  ⟨283027, (lucas_prime 283027 2 [2, 3, 43, 1097] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_532 : ∃ p : ℕ, Nat.Prime p ∧ (532 + 1) ^ 2 < p ∧ p < (532 + 1) * (532 + 2) :=
  ⟨284093, (lucas_prime 284093 2 [2, 2, 71023] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_533 : ∃ p : ℕ, Nat.Prime p ∧ (533 + 1) ^ 2 < p ∧ p < (533 + 1) * (533 + 2) :=
  ⟨285161, (lucas_prime 285161 3 [2, 2, 2, 5, 7129] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_534 : ∃ p : ℕ, Nat.Prime p ∧ (534 + 1) ^ 2 < p ∧ p < (534 + 1) * (534 + 2) :=
  ⟨286243, (lucas_prime 286243 3 [2, 3, 11, 4337] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_535 : ∃ p : ℕ, Nat.Prime p ∧ (535 + 1) ^ 2 < p ∧ p < (535 + 1) * (535 + 2) :=
  ⟨287297, (lucas_prime 287297 3 [2, 2, 2, 2, 2, 2, 67, 67] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_536 : ∃ p : ℕ, Nat.Prime p ∧ (536 + 1) ^ 2 < p ∧ p < (536 + 1) * (536 + 2) :=
  ⟨288383, (lucas_prime 288383 5 [2, 19, 7589] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_537 : ∃ p : ℕ, Nat.Prime p ∧ (537 + 1) ^ 2 < p ∧ p < (537 + 1) * (537 + 2) :=
  ⟨289453, (lucas_prime 289453 2 [2, 2, 3, 24121] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_538 : ∃ p : ℕ, Nat.Prime p ∧ (538 + 1) ^ 2 < p ∧ p < (538 + 1) * (538 + 2) :=
  ⟨290527, (lucas_prime 290527 3 [2, 3, 41, 1181] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_539 : ∃ p : ℕ, Nat.Prime p ∧ (539 + 1) ^ 2 < p ∧ p < (539 + 1) * (539 + 2) :=
  ⟨291619, (lucas_prime 291619 2 [2, 3, 3, 17, 953] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_540 : ∃ p : ℕ, Nat.Prime p ∧ (540 + 1) ^ 2 < p ∧ p < (540 + 1) * (540 + 2) :=
  ⟨292693, (lucas_prime 292693 2 [2, 2, 3, 24391] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_541 : ∃ p : ℕ, Nat.Prime p ∧ (541 + 1) ^ 2 < p ∧ p < (541 + 1) * (541 + 2) :=
  ⟨293767, (lucas_prime 293767 3 [2, 3, 11, 4451] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_542 : ∃ p : ℕ, Nat.Prime p ∧ (542 + 1) ^ 2 < p ∧ p < (542 + 1) * (542 + 2) :=
  ⟨294859, (lucas_prime 294859 2 [2, 3, 3, 16381] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_543 : ∃ p : ℕ, Nat.Prime p ∧ (543 + 1) ^ 2 < p ∧ p < (543 + 1) * (543 + 2) :=
  ⟨295937, (lucas_prime 295937 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 17, 17] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_544 : ∃ p : ℕ, Nat.Prime p ∧ (544 + 1) ^ 2 < p ∧ p < (544 + 1) * (544 + 2) :=
  ⟨297049, (lucas_prime 297049 19 [2, 2, 2, 3, 12377] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_545 : ∃ p : ℕ, Nat.Prime p ∧ (545 + 1) ^ 2 < p ∧ p < (545 + 1) * (545 + 2) :=
  ⟨298153, (lucas_prime 298153 10 [2, 2, 2, 3, 3, 41, 101] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_546 : ∃ p : ℕ, Nat.Prime p ∧ (546 + 1) ^ 2 < p ∧ p < (546 + 1) * (546 + 2) :=
  ⟨299213, (lucas_prime 299213 2 [2, 2, 19, 31, 127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_547 : ∃ p : ℕ, Nat.Prime p ∧ (547 + 1) ^ 2 < p ∧ p < (547 + 1) * (547 + 2) :=
  ⟨300317, (lucas_prime 300317 2 [2, 2, 75079] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_548 : ∃ p : ℕ, Nat.Prime p ∧ (548 + 1) ^ 2 < p ∧ p < (548 + 1) * (548 + 2) :=
  ⟨301403, (lucas_prime 301403 2 [2, 37, 4073] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_549 : ∃ p : ℕ, Nat.Prime p ∧ (549 + 1) ^ 2 < p ∧ p < (549 + 1) * (549 + 2) :=
  ⟨302507, (lucas_prime 302507 2 [2, 151253] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_550 : ∃ p : ℕ, Nat.Prime p ∧ (550 + 1) ^ 2 < p ∧ p < (550 + 1) * (550 + 2) :=
  ⟨303613, (lucas_prime 303613 2 [2, 2, 3, 25301] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_551 : ∃ p : ℕ, Nat.Prime p ∧ (551 + 1) ^ 2 < p ∧ p < (551 + 1) * (551 + 2) :=
  ⟨304709, (lucas_prime 304709 2 [2, 2, 17, 4481] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_552 : ∃ p : ℕ, Nat.Prime p ∧ (552 + 1) ^ 2 < p ∧ p < (552 + 1) * (552 + 2) :=
  ⟨305821, (lucas_prime 305821 7 [2, 2, 3, 3, 5, 1699] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_553 : ∃ p : ℕ, Nat.Prime p ∧ (553 + 1) ^ 2 < p ∧ p < (553 + 1) * (553 + 2) :=
  ⟨306919, (lucas_prime 306919 3 [2, 3, 3, 17, 17, 59] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_554 : ∃ p : ℕ, Nat.Prime p ∧ (554 + 1) ^ 2 < p ∧ p < (554 + 1) * (554 + 2) :=
  ⟨308027, (lucas_prime 308027 2 [2, 233, 661] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_555 : ∃ p : ℕ, Nat.Prime p ∧ (555 + 1) ^ 2 < p ∧ p < (555 + 1) * (555 + 2) :=
  ⟨309137, (lucas_prime 309137 3 [2, 2, 2, 2, 139, 139] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_556 : ∃ p : ℕ, Nat.Prime p ∧ (556 + 1) ^ 2 < p ∧ p < (556 + 1) * (556 + 2) :=
  ⟨310273, (lucas_prime 310273 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 101] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_557 : ∃ p : ℕ, Nat.Prime p ∧ (557 + 1) ^ 2 < p ∧ p < (557 + 1) * (557 + 2) :=
  ⟨311371, (lucas_prime 311371 2 [2, 3, 5, 97, 107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_558 : ∃ p : ℕ, Nat.Prime p ∧ (558 + 1) ^ 2 < p ∧ p < (558 + 1) * (558 + 2) :=
  ⟨312509, (lucas_prime 312509 2 [2, 2, 7, 11161] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_559 : ∃ p : ℕ, Nat.Prime p ∧ (559 + 1) ^ 2 < p ∧ p < (559 + 1) * (559 + 2) :=
  ⟨313603, (lucas_prime 313603 2 [2, 3, 52267] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_560 : ∃ p : ℕ, Nat.Prime p ∧ (560 + 1) ^ 2 < p ∧ p < (560 + 1) * (560 + 2) :=
  ⟨314723, (lucas_prime 314723 2 [2, 37, 4253] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_561 : ∃ p : ℕ, Nat.Prime p ∧ (561 + 1) ^ 2 < p ∧ p < (561 + 1) * (561 + 2) :=
  ⟨315851, (lucas_prime 315851 2 [2, 5, 5, 6317] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_562 : ∃ p : ℕ, Nat.Prime p ∧ (562 + 1) ^ 2 < p ∧ p < (562 + 1) * (562 + 2) :=
  ⟨316991, (lucas_prime 316991 11 [2, 5, 31699] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_563 : ∃ p : ℕ, Nat.Prime p ∧ (563 + 1) ^ 2 < p ∧ p < (563 + 1) * (563 + 2) :=
  ⟨318103, (lucas_prime 318103 3 [2, 3, 53017] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_564 : ∃ p : ℕ, Nat.Prime p ∧ (564 + 1) ^ 2 < p ∧ p < (564 + 1) * (564 + 2) :=
  ⟨319237, (lucas_prime 319237 2 [2, 2, 3, 37, 719] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_565 : ∃ p : ℕ, Nat.Prime p ∧ (565 + 1) ^ 2 < p ∧ p < (565 + 1) * (565 + 2) :=
  ⟨320377, (lucas_prime 320377 5 [2, 2, 2, 3, 7, 1907] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_566 : ∃ p : ℕ, Nat.Prime p ∧ (566 + 1) ^ 2 < p ∧ p < (566 + 1) * (566 + 2) :=
  ⟨321509, (lucas_prime 321509 2 [2, 2, 11, 7307] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_567 : ∃ p : ℕ, Nat.Prime p ∧ (567 + 1) ^ 2 < p ∧ p < (567 + 1) * (567 + 2) :=
  ⟨322627, (lucas_prime 322627 2 [2, 3, 17, 3163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_568 : ∃ p : ℕ, Nat.Prime p ∧ (568 + 1) ^ 2 < p ∧ p < (568 + 1) * (568 + 2) :=
  ⟨323767, (lucas_prime 323767 5 [2, 3, 3, 17987] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_569 : ∃ p : ℕ, Nat.Prime p ∧ (569 + 1) ^ 2 < p ∧ p < (569 + 1) * (569 + 2) :=
  ⟨324901, (lucas_prime 324901 7 [2, 2, 3, 3, 5, 5, 19, 19] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_570 : ∃ p : ℕ, Nat.Prime p ∧ (570 + 1) ^ 2 < p ∧ p < (570 + 1) * (570 + 2) :=
  ⟨326057, (lucas_prime 326057 3 [2, 2, 2, 53, 769] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_571 : ∃ p : ℕ, Nat.Prime p ∧ (571 + 1) ^ 2 < p ∧ p < (571 + 1) * (571 + 2) :=
  ⟨327193, (lucas_prime 327193 5 [2, 2, 2, 3, 13633] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_572 : ∃ p : ℕ, Nat.Prime p ∧ (572 + 1) ^ 2 < p ∧ p < (572 + 1) * (572 + 2) :=
  ⟨328331, (lucas_prime 328331 2 [2, 5, 32833] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_573 : ∃ p : ℕ, Nat.Prime p ∧ (573 + 1) ^ 2 < p ∧ p < (573 + 1) * (573 + 2) :=
  ⟨329489, (lucas_prime 329489 3 [2, 2, 2, 2, 20593] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_574 : ∃ p : ℕ, Nat.Prime p ∧ (574 + 1) ^ 2 < p ∧ p < (574 + 1) * (574 + 2) :=
  ⟨330641, (lucas_prime 330641 7 [2, 2, 2, 2, 5, 4133] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_575 : ∃ p : ℕ, Nat.Prime p ∧ (575 + 1) ^ 2 < p ∧ p < (575 + 1) * (575 + 2) :=
  ⟨331777, (lucas_prime 331777 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_576 : ∃ p : ℕ, Nat.Prime p ∧ (576 + 1) ^ 2 < p ∧ p < (576 + 1) * (576 + 2) :=
  ⟨332933, (lucas_prime 332933 2 [2, 2, 83233] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_577 : ∃ p : ℕ, Nat.Prime p ∧ (577 + 1) ^ 2 < p ∧ p < (577 + 1) * (577 + 2) :=
  ⟨334093, (lucas_prime 334093 2 [2, 2, 3, 11, 2531] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_578 : ∃ p : ℕ, Nat.Prime p ∧ (578 + 1) ^ 2 < p ∧ p < (578 + 1) * (578 + 2) :=
  ⟨335249, (lucas_prime 335249 3 [2, 2, 2, 2, 23, 911] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_579 : ∃ p : ℕ, Nat.Prime p ∧ (579 + 1) ^ 2 < p ∧ p < (579 + 1) * (579 + 2) :=
  ⟨336403, (lucas_prime 336403 2 [2, 3, 3, 11, 1699] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_580 : ∃ p : ℕ, Nat.Prime p ∧ (580 + 1) ^ 2 < p ∧ p < (580 + 1) * (580 + 2) :=
  ⟨337583, (lucas_prime 337583 5 [2, 7, 24113] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_581 : ∃ p : ℕ, Nat.Prime p ∧ (581 + 1) ^ 2 < p ∧ p < (581 + 1) * (581 + 2) :=
  ⟨338731, (lucas_prime 338731 2 [2, 3, 5, 7, 1613] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_582 : ∃ p : ℕ, Nat.Prime p ∧ (582 + 1) ^ 2 < p ∧ p < (582 + 1) * (582 + 2) :=
  ⟨339907, (lucas_prime 339907 12 [2, 3, 7, 8093] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_583 : ∃ p : ℕ, Nat.Prime p ∧ (583 + 1) ^ 2 < p ∧ p < (583 + 1) * (583 + 2) :=
  ⟨341057, (lucas_prime 341057 3 [2, 2, 2, 2, 2, 2, 73, 73] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_584 : ∃ p : ℕ, Nat.Prime p ∧ (584 + 1) ^ 2 < p ∧ p < (584 + 1) * (584 + 2) :=
  ⟨342233, (lucas_prime 342233 3 [2, 2, 2, 11, 3889] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_585 : ∃ p : ℕ, Nat.Prime p ∧ (585 + 1) ^ 2 < p ∧ p < (585 + 1) * (585 + 2) :=
  ⟨343411, (lucas_prime 343411 2 [2, 3, 5, 11447] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_586 : ∃ p : ℕ, Nat.Prime p ∧ (586 + 1) ^ 2 < p ∧ p < (586 + 1) * (586 + 2) :=
  ⟨344587, (lucas_prime 344587 3 [2, 3, 11, 23, 227] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_587 : ∃ p : ℕ, Nat.Prime p ∧ (587 + 1) ^ 2 < p ∧ p < (587 + 1) * (587 + 2) :=
  ⟨345749, (lucas_prime 345749 2 [2, 2, 13, 61, 109] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_588 : ∃ p : ℕ, Nat.Prime p ∧ (588 + 1) ^ 2 < p ∧ p < (588 + 1) * (588 + 2) :=
  ⟨346933, (lucas_prime 346933 2 [2, 2, 3, 3, 23, 419] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_589 : ∃ p : ℕ, Nat.Prime p ∧ (589 + 1) ^ 2 < p ∧ p < (589 + 1) * (589 + 2) :=
  ⟨348149, (lucas_prime 348149 2 [2, 2, 87037] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_590 : ∃ p : ℕ, Nat.Prime p ∧ (590 + 1) ^ 2 < p ∧ p < (590 + 1) * (590 + 2) :=
  ⟨349291, (lucas_prime 349291 3 [2, 3, 3, 5, 3881] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_591 : ∃ p : ℕ, Nat.Prime p ∧ (591 + 1) ^ 2 < p ∧ p < (591 + 1) * (591 + 2) :=
  ⟨350503, (lucas_prime 350503 3 [2, 3, 58417] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_592 : ∃ p : ℕ, Nat.Prime p ∧ (592 + 1) ^ 2 < p ∧ p < (592 + 1) * (592 + 2) :=
  ⟨351653, (lucas_prime 351653 2 [2, 2, 7, 19, 661] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_593 : ∃ p : ℕ, Nat.Prime p ∧ (593 + 1) ^ 2 < p ∧ p < (593 + 1) * (593 + 2) :=
  ⟨352837, (lucas_prime 352837 14 [2, 2, 3, 3, 3, 3, 3, 3, 11, 11] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_594 : ∃ p : ℕ, Nat.Prime p ∧ (594 + 1) ^ 2 < p ∧ p < (594 + 1) * (594 + 2) :=
  ⟨354031, (lucas_prime 354031 3 [2, 3, 5, 11801] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_595 : ∃ p : ℕ, Nat.Prime p ∧ (595 + 1) ^ 2 < p ∧ p < (595 + 1) * (595 + 2) :=
  ⟨355261, (lucas_prime 355261 6 [2, 2, 3, 5, 31, 191] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_596 : ∃ p : ℕ, Nat.Prime p ∧ (596 + 1) ^ 2 < p ∧ p < (596 + 1) * (596 + 2) :=
  ⟨356441, (lucas_prime 356441 6 [2, 2, 2, 5, 7, 19, 67] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_597 : ∃ p : ℕ, Nat.Prime p ∧ (597 + 1) ^ 2 < p ∧ p < (597 + 1) * (597 + 2) :=
  ⟨357611, (lucas_prime 357611 2 [2, 5, 11, 3251] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_598 : ∃ p : ℕ, Nat.Prime p ∧ (598 + 1) ^ 2 < p ∧ p < (598 + 1) * (598 + 2) :=
  ⟨358811, (lucas_prime 358811 2 [2, 5, 53, 677] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_599 : ∃ p : ℕ, Nat.Prime p ∧ (599 + 1) ^ 2 < p ∧ p < (599 + 1) * (599 + 2) :=
  ⟨360007, (lucas_prime 360007 31 [2, 3, 29, 2069] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_600 : ∃ p : ℕ, Nat.Prime p ∧ (600 + 1) ^ 2 < p ∧ p < (600 + 1) * (600 + 2) :=
  ⟨361211, (lucas_prime 361211 2 [2, 5, 41, 881] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩

private theorem block_451_475 (k : ℕ) (hlo : 451 ≤ k) (hhi : k ≤ 475) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
  interval_cases k
  · exact exists_451
  · exact exists_452
  · exact exists_453
  · exact exists_454
  · exact exists_455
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
private theorem block_476_500 (k : ℕ) (hlo : 476 ≤ k) (hhi : k ≤ 500) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
  interval_cases k
  · exact exists_476
  · exact exists_477
  · exact exists_478
  · exact exists_479
  · exact exists_480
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
private theorem block_501_525 (k : ℕ) (hlo : 501 ≤ k) (hhi : k ≤ 525) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
  interval_cases k
  · exact exists_501
  · exact exists_502
  · exact exists_503
  · exact exists_504
  · exact exists_505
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
private theorem block_526_550 (k : ℕ) (hlo : 526 ≤ k) (hhi : k ≤ 550) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
  interval_cases k
  · exact exists_526
  · exact exists_527
  · exact exists_528
  · exact exists_529
  · exact exists_530
  · exact exists_531
  · exact exists_532
  · exact exists_533
  · exact exists_534
  · exact exists_535
  · exact exists_536
  · exact exists_537
  · exact exists_538
  · exact exists_539
  · exact exists_540
  · exact exists_541
  · exact exists_542
  · exact exists_543
  · exact exists_544
  · exact exists_545
  · exact exists_546
  · exact exists_547
  · exact exists_548
  · exact exists_549
  · exact exists_550
private theorem block_551_575 (k : ℕ) (hlo : 551 ≤ k) (hhi : k ≤ 575) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
  interval_cases k
  · exact exists_551
  · exact exists_552
  · exact exists_553
  · exact exists_554
  · exact exists_555
  · exact exists_556
  · exact exists_557
  · exact exists_558
  · exact exists_559
  · exact exists_560
  · exact exists_561
  · exact exists_562
  · exact exists_563
  · exact exists_564
  · exact exists_565
  · exact exists_566
  · exact exists_567
  · exact exists_568
  · exact exists_569
  · exact exists_570
  · exact exists_571
  · exact exists_572
  · exact exists_573
  · exact exists_574
  · exact exists_575
private theorem block_576_600 (k : ℕ) (hlo : 576 ≤ k) (hhi : k ≤ 600) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
  interval_cases k
  · exact exists_576
  · exact exists_577
  · exact exists_578
  · exact exists_579
  · exact exists_580
  · exact exists_581
  · exact exists_582
  · exact exists_583
  · exact exists_584
  · exact exists_585
  · exact exists_586
  · exact exists_587
  · exact exists_588
  · exact exists_589
  · exact exists_590
  · exact exists_591
  · exact exists_592
  · exact exists_593
  · exact exists_594
  · exact exists_595
  · exact exists_596
  · exact exists_597
  · exact exists_598
  · exact exists_599
  · exact exists_600

private theorem of_range (k : ℕ) (hlo : 451 ≤ k) (hN : k ≤ 600) (h0 : (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2)) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
  rcases Nat.lt_or_ge k 476 with h476 | h476
  · exact block_451_475 k hlo (Nat.lt_succ_iff.mp h476) h0
  rcases Nat.lt_or_ge k 501 with h501 | h501
  · exact block_476_500 k h476 (Nat.lt_succ_iff.mp h501) h0
  rcases Nat.lt_or_ge k 526 with h526 | h526
  · exact block_501_525 k h501 (Nat.lt_succ_iff.mp h526) h0
  rcases Nat.lt_or_ge k 551 with h551 | h551
  · exact block_526_550 k h526 (Nat.lt_succ_iff.mp h551) h0
  rcases Nat.lt_or_ge k 576 with h576 | h576
  · exact block_551_575 k h551 (Nat.lt_succ_iff.mp h576) h0
  exact block_576_600 k h576 hN h0

def H1 : Prop := ∀ k : ℕ, 450 < k → k ≤ 600 → (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2) → ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2)

def H2 : Prop := ∀ k : ℕ, 600 < k → (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2) → ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2)

theorem H1_holds : H1 := by
  intro k hlo hhi h0
  have hl : 451 ≤ k := by omega
  exact of_range k hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a285786_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0
  by_cases hle : k ≤ 600
  · exact h1 k hlo hle a0
  · exact h2 k (by omega) a0

end OMA.R_oeis_a285786_R1_H2_R1_H2_R1_H2_R1_H2_R1
