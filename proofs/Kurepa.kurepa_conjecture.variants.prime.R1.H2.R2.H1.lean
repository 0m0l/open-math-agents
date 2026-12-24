import OMAReductions.R_Kurepa_kurepa_conjecture_variants_prime_R1_H2_R2

-- Step Kurepa.kurepa_conjecture.variants.prime.R1.H2.R2.H1: hypothesis H1 of reduction Kurepa.kurepa_conjecture.variants.prime.R1.H2.R2
-- Credit: @lennyRug

/-
A single gcd for Kurepa's congruence through 2^23

Write L(n) = 0! + ... + (n-1)!. For n ≤ N, any common divisor of n! and
L(n) also divides N! and L(N): each new summand is a multiple of n!.
Thus gcd(n!, L(n)) forms a divisibility chain. It is 2 at n = 2. We check
that it is still 2 at N = 8388608, without testing primality or storing
intermediate certificates.

To evaluate N! and L(N), join segments in a balanced tree. Every leaf
is a block of 64 consecutive factors. The two entries of a block are
polynomials in its offset a. Evaluate them once at R = 2^1536. Since
R ≡ a mod (R - a) and both entries at a are smaller than R - a, two
remainders give the exact block. All calculations use kernel reduction.
-/

namespace OMA.KurepaBlocks
open Kurepa

/-- Product of a+1 through a+n and sum of the n proper prefix products,
including the empty product when n > 0. -/
private def segment (a : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 => let r := segment a n; (r.1 * (a + n + 1), r.2 + r.1)

/-- Every prefix reaching the right block contains the entire left block. -/
private def join (u v : ℕ × ℕ) := (u.1 * v.1, u.2 + u.1 * v.2)

private theorem segment_zero (n : ℕ) : segment 0 n = (n.factorial, left_factorial n) := by
  induction n with
  | zero => simp [segment, left_factorial]
  | succ n ih => simp [segment, ih, Nat.factorial_succ, left_factorial, Finset.sum_range_succ,
      Nat.mul_comm]

private theorem segment_add (a m n : ℕ) :
    segment a (m + n) = join (segment a m) (segment (a + m) n) := by
  induction n with
  | zero => simp [segment, join]
  | succ n ih =>
    rw [Nat.add_succ, segment, ih, segment.eq_2 (a + m) n]
    simp only [join, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

private theorem segment_congr {a b M : ℕ} (h : a ≡ b [MOD M]) (n : ℕ) :
    (segment a n).1 ≡ (segment b n).1 [MOD M] ∧
    (segment a n).2 ≡ (segment b n).2 [MOD M] := by
  induction n with
  | zero => exact ⟨Nat.ModEq.refl 1, Nat.ModEq.refl 0⟩
  | succ n ih => exact ⟨ih.1.mul ((h.add_right n).add_right 1), ih.2.add ih.1⟩

private theorem segment_bound {a n N : ℕ} (h : a + n ≤ N) :
    (segment a n).1 ≤ N ^ n ∧ (segment a n).2 ≤ (segment a n).1 := by
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    obtain ⟨hp, hs⟩ := ih (by omega)
    rw [segment, pow_succ]
    refine ⟨Nat.mul_le_mul hp h, ?_⟩
    change (segment a n).2 + (segment a n).1 ≤ (segment a n).1 * (a + n + 1)
    by_cases e : n = 0
    · simp [e, segment]
    · have hm := Nat.mul_le_mul_left (segment a n).1 (show 2 ≤ a + n + 1 by omega)
      omega

private def radix : ℕ := 2 ^ 1536
private def packed := segment radix 64

private def tree : ℕ → ℕ → ℕ × ℕ
  | 0, a => (packed.1 % (radix - a), packed.2 % (radix - a))
  | d + 1, a => join (tree d a) (tree d (a + 64 * 2 ^ d))

private theorem tree_eq (d a : ℕ) (h : a + 64 * 2 ^ d ≤ 8388608) :
    tree d a = segment a (64 * 2 ^ d) := by
  induction d generalizing a with
  | zero =>
    simp only [pow_zero, mul_one] at h ⊢
    have hr : 8388608 ^ 64 + 8388608 < radix := by decide +kernel
    obtain ⟨hu, hv⟩ := segment_bound h
    obtain ⟨hc, hd⟩ := segment_congr
      (((Nat.modEq_iff_dvd' (show a ≤ radix by omega)).mpr (dvd_refl _)).symm) 64
    have hb : (segment a 64).1 < radix - a := by omega
    change (packed.1 % (radix - a), packed.2 % (radix - a)) = _
    unfold packed
    rw [show (segment radix 64).1 % (radix - a) = (segment a 64).1 % (radix - a) from hc,
      show (segment radix 64).2 % (radix - a) = (segment a 64).2 % (radix - a) from hd,
      Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (hv.trans_lt hb)]
  | succ d ih =>
    rw [show 64 * 2 ^ (d + 1) = 64 * 2 ^ d + 64 * 2 ^ d by ring] at h ⊢
    rw [tree, ih a (by omega), ih _ (by omega), segment_add]

set_option maxHeartbeats 30000000 in
private theorem endpoint : (tree 17 0).1.gcd (tree 17 0).2 = 2 := by decide +kernel

/-- Any common divisor at the start of a block divides both entries at its end. -/
theorem gcd_dvd {n N : ℕ} (h : n ≤ N) :
    Nat.gcd n.factorial (left_factorial n) ∣ Nat.gcd N.factorial (left_factorial N) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have eq := congrArg Prod.snd (segment_add 0 n k)
  rw [segment_zero, segment_zero] at eq
  apply Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.factorial_dvd_factorial h))
  change left_factorial (n + k) = left_factorial n + n.factorial * _ at eq
  rw [eq]
  exact dvd_add (Nat.gcd_dvd_right _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)

private theorem decode {d N : ℕ} (hs : 64 * 2 ^ d = N) (hu : N ≤ 8388608)
    (hc : (tree d 0).1.gcd (tree d 0).2 = 2) :
    Nat.gcd N.factorial (left_factorial N) = 2 := by
  rw [tree_eq d 0 (by omega), hs, segment_zero] at hc
  exact hc

/-- Kurepa's gcd identity on the entire initial interval, including composites. -/
theorem gcd_eq_two {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 8388608) :
    Nat.gcd n.factorial (left_factorial n) = 2 := by
  have h2 : Nat.gcd (Nat.factorial 2) (left_factorial 2) = 2 := by
    simp [left_factorial, Finset.sum_range_succ, Nat.factorial_succ]
  have h := decode (d := 17) (N := 8388608) (by decide) le_rfl endpoint
  have hi := gcd_dvd hu
  have lo := gcd_dvd hn
  rw [h] at hi
  rw [h2] at lo
  exact Nat.dvd_antisymm hi lo

/-- The prime requirement is unnecessary in this interval. -/
theorem nonzero {n : ℕ} (hn : 2 < n) (hu : n ≤ 8388608) : left_factorial n % n ≠ 0 := by
  intro hz
  have hd := Nat.dvd_gcd (Nat.dvd_factorial (by omega : 0 < n) le_rfl)
    (Nat.dvd_of_mod_eq_zero hz)
  rw [gcd_eq_two hn.le hu] at hd
  exact hn.not_ge (Nat.le_of_dvd (by decide) hd)

end OMA.KurepaBlocks

theorem OMA.solution : OMA.R_Kurepa_kurepa_conjecture_variants_prime_R1_H2_R2.H1 := by
  intro p hp hu _
  exact OMA.KurepaBlocks.nonzero (n := p) (by omega) (by omega)
