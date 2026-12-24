import OMAReductions.R_oeis_a306861_R1_H1_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a306861.R1.H1.R1 at B = 3.
  For every B ≤ 3, N = 4 > B has d = 5 ∈ Ioc 4 16 with candidate 5 = 12499999 prime,
  so minFac 12499999 = 12499999 and 12499999 < 12499999^4.
  The leftover is every B > 3.
-/

namespace OMA.R_oeis_a306861_R1_H1_R1_H1_R1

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
    have : Fact (1 < p) := ⟨h1⟩
    have := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this

private lemma p12499999_prime : (12499999 : ℕ).Prime := by
  refine lucas_prime 12499999 3 [2, 3, 7, 7, 17, 41, 61] (by norm_num) (by norm_num) ?_ (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 3 → ∃ N > B,
    ((Finset.Ioc N (N ^ 2)).filter fun d =>
      125 * 10 ^ d - 1 < (125 * 10 ^ d - 1).minFac ^ 4).Nonempty

def H2 : Prop :=
  ∀ B : ℕ, 3 < B → ∃ N > B,
    ((Finset.Ioc N (N ^ 2)).filter fun d =>
      125 * 10 ^ d - 1 < (125 * 10 ^ d - 1).minFac ^ 4).Nonempty

theorem H1_holds : H1 := by
  intro B hB
  refine ⟨4, by omega, 5, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩⟩
  have hval : 125 * 10 ^ 5 - 1 = 12499999 := by norm_num
  rw [hval, p12499999_prime.minFac_eq]
  norm_num

theorem main : H1 → H2 → OMA.R_oeis_a306861_R1_H1_R1.H1 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 3 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_oeis_a306861_R1_H1_R1_H1_R1
