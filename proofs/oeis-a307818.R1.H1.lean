import OMAReductions.R_oeis_a307818_R1
import Mathlib

/-!
For `k = 31638 + i`, a candidate `p = 2 * a + 1` pairs with the odd number at
position `i + 187 - a` in a prime bitset beginning at 62901. A right shift aligns
these positions with `i`, and two more shifts clear positions where
`2 * k - 2 ≤ p ^ 2`. The union of the masks for odd primes up to 345 covers
the required range.
-/

namespace A307818

/-- Pack `2 ^ d` successive Boolean values, with the first value in the low bit. -/
private def pack (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, start => (f start).toNat
  | d + 1, start => pack f d start ||| (pack f d (start + 2 ^ d) <<< 2 ^ d)

private theorem testBit_pack (f : ℕ → Bool) (d start i : ℕ) :
    (pack f d start).testBit i = (decide (i < 2 ^ d) && f (start + i)) := by
  induction d generalizing start i with
  | zero =>
    rw [pack, Nat.testBit_bool_toNat, pow_zero]
    by_cases h : i = 0
    · simp [h]
    · have h' : ¬ i < 1 := by omega
      simp [h, h']
  | succ d ih =>
    rw [pack, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.pow_succ, ih, ih]
    by_cases hi : i < 2 ^ d
    · have hlt : i < 2 ^ d * 2 := by omega
      have hge : ¬ 2 ^ d ≤ i := by omega
      simp [hi, hlt, hge]
    · have hge : 2 ^ d ≤ i := by omega
      have hlt : i - 2 ^ d < 2 ^ d ↔ i < 2 ^ d * 2 := by omega
      have hsum : start + 2 ^ d + (i - 2 ^ d) = start + i := by omega
      simp [hi, hge, hlt, hsum]

/-- Sieve the odd numbers using `360!`, which is divisible by every positive integer
up to the square root of the largest entry. -/
private def primeBits : ℕ :=
  pack (fun j => (62901 + 2 * j).gcd (Nat.factorial 360) == 1) 15 0

private theorem prime_of_bit {j : ℕ} (hj : primeBits.testBit j = true) :
    Nat.Prime (62901 + 2 * j) := by
  simp only [primeBits, testBit_pack, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hj
  obtain ⟨hj, hgcd⟩ := hj
  have hroot : Nat.sqrt (62901 + 2 * j) < 361 := Nat.sqrt_lt.mpr (by omega)
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun m hm hle hdvd => ?_⟩
  have hfac : m ∣ Nat.factorial 360 := Nat.dvd_factorial (by omega) (by omega)
  have hg := Nat.dvd_gcd hdvd hfac
  rw [hgcd, Nat.dvd_one] at hg
  omega

/-- The first position `i` at which `p ^ 2 < 2 * (31638 + i) - 2`. -/
private def cutoff (p : ℕ) : ℕ :=
  (p ^ 2 + 2) / 2 + 1 - 31638

private def offer (bits a : ℕ) : ℕ :=
  let p := 2 * a + 1
  if Nat.Prime p then
    ((bits >>> (187 - a)) >>> cutoff p) <<< cutoff p
  else 0

private def covered (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => covered bits n ||| offer bits n

private theorem offer_of_covered {bits n i : ℕ} (h : (covered bits n).testBit i = true) :
    ∃ a < n, (offer bits a).testBit i = true := by
  induction n with
  | zero => simp [covered] at h
  | succ n ih =>
    rw [covered, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨a, ha, hbit⟩ := ih h
      exact ⟨a, by omega, hbit⟩
    · exact ⟨n, by omega, h⟩

private theorem witnesses_of_offer {a i : ℕ} (ha : a < 173)
    (h : (offer primeBits a).testBit i = true) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
      p + q = 2 * (31638 + i) ∧ p ^ 2 < 2 * (31638 + i) - 2 := by
  unfold offer at h
  dsimp only at h
  split at h
  next hp =>
    simp only [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.and_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨hi, hq⟩ := h
    have hindex : 187 - a + (cutoff (2 * a + 1) + (i - cutoff (2 * a + 1))) =
        187 - a + i := by omega
    rw [hindex] at hq
    refine ⟨2 * a + 1, 62901 + 2 * (187 - a + i), hp, prime_of_bit hq, by omega, ?_⟩
    unfold cutoff at hi
    omega
  next => simp at h

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem coverage : covered primeBits 173 % 2 ^ 28363 = 2 ^ 28363 - 1 := by
  decide +kernel

end A307818

open A307818 in
theorem OMA.solution : OMA.R_oeis_a307818_R1.H1 := by
  intro k hk hk'
  let i := k - 31638
  have hi : i < 28363 := by omega
  have hk_eq : k = 31638 + i := by omega
  have hbit := congrArg (fun bits => Nat.testBit bits i) coverage
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hi, decide_true,
    Bool.true_and] at hbit
  obtain ⟨a, ha, h⟩ := offer_of_covered hbit
  rw [hk_eq]
  exact witnesses_of_offer ha h
