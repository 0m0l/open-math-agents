import OMAReductions.R_mse_1838931_R1
import Mathlib

/-!
mse-1838931.R1.H2: all offsets up to 32, in both directions

Credit: @bigdegenenergy

By Wilson, k! (p-1-k)! = (-1)^(k+1) mod p. So an offset k gives two candidate residues:
k! itself (index m = k) and the inverse (-1)^(k+1)/k! (index m = p-1-k).
This file proves the cases p <= 256 by a kernel check, and every prime p that has a prime
witness with offset 2 <= k <= 32 in either direction (k = 2 reflected is the safe-prime case).
* H1: the primes p = 1 mod 4 above 256 with no witness of offset at most 32.
* H2: the primes p = 3 mod 4 above 256 with no witness of offset at most 32.
Both ask for a witness with offset 32 < k < (p-1)/2.
-/

namespace OMA.R_mse_1838931_R1_H2_R3

def H1 : Prop := ∀ p : ℕ, p.Prime → 256 < p → p % 4 = 1 →
  (∀ q : ℕ, q.Prime → 2 < q → ¬ p ∣ q.factorial + 1) →
  (¬ ∃ q k : ℕ, q.Prime ∧ q < p ∧ 2 ≤ k ∧ k ≤ 32 ∧ ((2 < k ∧ q ≡ k.factorial [MOD p]) ∨ (q : ZMod p) * k.factorial = (-1 : ZMod p) ^ (k + 1))) →
  ∃ q k : ℕ, q.Prime ∧ q < p ∧ 32 < k ∧ k < (p - 1) / 2 ∧ ((2 < k ∧ q ≡ k.factorial [MOD p]) ∨ (q : ZMod p) * k.factorial = (-1 : ZMod p) ^ (k + 1))

def H2 : Prop := ∀ p : ℕ, p.Prime → 256 < p → p % 4 = 3 →
  (∀ q : ℕ, q.Prime → 2 < q → ¬ p ∣ q.factorial + 1) →
  (¬ ∃ q k : ℕ, q.Prime ∧ q < p ∧ 2 ≤ k ∧ k ≤ 32 ∧ ((2 < k ∧ q ≡ k.factorial [MOD p]) ∨ (q : ZMod p) * k.factorial = (-1 : ZMod p) ^ (k + 1))) →
  ∃ q k : ℕ, q.Prime ∧ q < p ∧ 32 < k ∧ k < (p - 1) / 2 ∧ ((2 < k ∧ q ≡ k.factorial [MOD p]) ∨ (q : ZMod p) * k.factorial = (-1 : ZMod p) ^ (k + 1))

lemma reflection {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : k < p) :
    (k.factorial : ZMod p) * (p - 1 - k).factorial = (-1 : ZMod p) ^ (k + 1) := by
  letI : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero => simpa using ZMod.wilsons_lemma p
  | succ k ih =>
    have prior := ih (by omega)
    let j := p - 1 - (k + 1)
    have form : p - 1 - k = j + 1 := by dsimp [j]; omega
    have sum : (k + 1 : ℕ) + (j + 1) = p := by dsimp [j]; omega
    have vanishes : ((k + 1 : ℕ) : ZMod p) + ((j + 1 : ℕ) : ZMod p) = 0 := by
      rw [← Nat.cast_add, sum, ZMod.natCast_self]
    have negative : ((j + 1 : ℕ) : ZMod p) = -((k + 1 : ℕ) : ZMod p) := by
      linear_combination vanishes
    rw [form, Nat.factorial_succ, Nat.cast_mul, negative] at prior
    change (((k + 1).factorial : ℕ) : ZMod p) * (j.factorial : ZMod p) =
      (-1 : ZMod p) ^ ((k + 1) + 1)
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    linear_combination -prior

lemma residueFromProduct {p q k : ℕ} (hp : p.Prime) (hk : k < p)
    (h : (q : ZMod p) * k.factorial = (-1 : ZMod p) ^ (k + 1)) :
    q ≡ (p - 1 - k).factorial [MOD p] := by
  letI : Fact p.Prime := ⟨hp⟩
  have unit : (k.factorial : ZMod p) ≠ 0 := by
    intro zero
    have divides := (ZMod.natCast_eq_zero_iff _ _).mp zero
    exact (not_le.mpr hk) (hp.dvd_factorial.mp divides)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  apply mul_right_cancel₀ unit
  calc
    _ = (-1 : ZMod p) ^ (k + 1) := h
    _ = (k.factorial : ZMod p) * (p - 1 - k).factorial := (reflection hp k hk).symm
    _ = _ := mul_comm _ _

lemma finiteWitness : ∀ p : Fin 257, p.val.Prime → 5 < p.val →
    ∃ m : Fin 25, 2 < m.val ∧ m.val < p.val ∧ (m.val.factorial % p.val).Prime := by
  decide +kernel

lemma dispatch {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (hk : 2 ≤ k)
    (hkp : k + 3 < p) (h : ((2 < k ∧ q ≡ k.factorial [MOD p]) ∨ (q : ZMod p) * k.factorial = (-1 : ZMod p) ^ (k + 1))) :
    ∃ q m : ℕ, q.Prime ∧ q < p ∧ 2 < m ∧ m < p ∧ q ≡ m.factorial [MOD p] := by
  rcases h with ⟨hk2, direct⟩ | flipped
  · exact ⟨q, k, hq, hqp, hk2, by omega, direct⟩
  · exact ⟨q, p - 1 - k, hq, hqp, by omega, by omega, residueFromProduct hp (by omega) flipped⟩

theorem main : H1 → H2 → OMA.R_mse_1838931_R1.H2 := by
  intro h1 h2 p hp h5 hn
  by_cases small : p ≤ 256
  · obtain ⟨m, low, high, good⟩ := finiteWitness ⟨p, by omega⟩ hp h5
    exact ⟨m.val.factorial % p, m.val, good, Nat.mod_lt _ hp.pos, low, high, by simp [Nat.ModEq]⟩
  have big : 256 < p := by omega
  by_cases short : ∃ q k : ℕ, q.Prime ∧ q < p ∧ 2 ≤ k ∧ k ≤ 32 ∧ ((2 < k ∧ q ≡ k.factorial [MOD p]) ∨ (q : ZMod p) * k.factorial = (-1 : ZMod p) ^ (k + 1))
  · obtain ⟨q, k, hq, hqp, hk, hk32, h⟩ := short
    exact dispatch hp hq hqp hk (by omega) h
  have odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with e | e <;> omega
  have far : (∃ q k : ℕ, q.Prime ∧ q < p ∧ 32 < k ∧ k < (p - 1) / 2 ∧ ((2 < k ∧ q ≡ k.factorial [MOD p]) ∨ (q : ZMod p) * k.factorial = (-1 : ZMod p) ^ (k + 1))) →
      ∃ q m : ℕ, q.Prime ∧ q < p ∧ 2 < m ∧ m < p ∧ q ≡ m.factorial [MOD p] := by
    rintro ⟨q, k, hq, hqp, hk, hkh, h⟩
    exact dispatch hp hq hqp (by omega) (by omega) h
  by_cases first : p % 4 = 1
  · exact far (h1 p hp big first hn short)
  · exact far (h2 p hp big (by omega) hn short)

end OMA.R_mse_1838931_R1_H2_R3
