import OMAReductions.R_oeis_a306459_R1_H2_R1

/-!
Finite coverage check via big-number bitmasks.

Bit `m` of `orShift a B k` is set iff `m = a i + j` for some `i < k` with bit `j` of `B`
set. Starting from `1` and shifting by tetrahedral numbers three times, then by cubes,
gives a bitmask whose set bits are exactly the representable numbers. The kernel checks
(with GMP-accelerated `Nat` operations) that bits `201 .. 1000000` are all set.
-/

namespace OMA.R_oeis_a306459_R1_H2_R1.H1Proof

/-- Tetrahedral number via the closed formula (cheap for the kernel). -/
def tet (t : ℕ) : ℕ := (t + 2) * (t + 1) * t / 6

/-- Cube. -/
def cube (w : ℕ) : ℕ := w ^ 3

/-- Union of shifted copies of `B` by `a 0, ..., a (k-1)`. -/
def orShift (a : ℕ → ℕ) (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => orShift a B k ||| (B <<< a k)

theorem testBit_orShift (a : ℕ → ℕ) (B : ℕ) (k m : ℕ) :
    (orShift a B k).testBit m = true →
      ∃ i < k, a i ≤ m ∧ B.testBit (m - a i) = true := by
  induction k with
  | zero => intro h; simp [orShift] at h
  | succ k ih =>
    intro h
    simp only [orShift, Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · obtain ⟨i, hi, h⟩ := ih h
      exact ⟨i, by omega, h⟩
    · exact ⟨k, by omega, h1, h2⟩

theorem tet_eq (t : ℕ) : tet t = (t + 2).choose 3 := by
  have h := Nat.ascFactorial_eq_factorial_mul_choose' t 3
  simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero, Nat.add_zero, Nat.mul_one]
    at h
  change (t + 2) * ((t + 1) * t) = 6 * (t + 3 - 1).choose 3 at h
  rw [show t + 3 - 1 = t + 2 by omega] at h
  unfold tet
  rw [← Nat.mul_assoc] at h
  rw [h]
  omega

/-- Bits set at sums of one tetrahedral number. -/
def B1 : ℕ := orShift tet 1 181
/-- Two tetrahedral numbers. -/
def B2 : ℕ := orShift tet B1 181
/-- Three tetrahedral numbers. -/
def B3 : ℕ := orShift tet B2 181
/-- Cube plus three tetrahedral numbers. -/
def B4 : ℕ := orShift cube B3 101

theorem check : (B4 >>> 201) % 2 ^ 999800 = 2 ^ 999800 - 1 := by
  decide +kernel

theorem bit_ok (n : ℕ) (h1 : 200 < n) (h2 : n ≤ 1000000) : B4.testBit n = true := by
  have h := congrArg (fun x => x.testBit (n - 201)) check
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
    at h
  have hlt : n - 201 < 999800 := by omega
  have he : 201 + (n - 201) = n := by omega
  simp only [hlt, decide_true, Bool.true_and, he] at h
  exact h

end OMA.R_oeis_a306459_R1_H2_R1.H1Proof

open OMA.R_oeis_a306459_R1_H2_R1.H1Proof in
theorem OMA.solution : OMA.R_oeis_a306459_R1_H2_R1.H1 := by
  intro n hn
  rw [Finset.mem_Ioc] at hn
  have h4 := bit_ok n hn.1 hn.2
  obtain ⟨w, hw, hw1, h3⟩ := testBit_orShift _ _ _ _ h4
  obtain ⟨x, hx, hx1, h2⟩ := testBit_orShift _ _ _ _ h3
  obtain ⟨y, hy, hy1, h1⟩ := testBit_orShift _ _ _ _ h2
  obtain ⟨z, hz, hz1, h0⟩ := testBit_orShift _ _ _ _ h1
  have hz0 : n - cube w - tet x - tet y - tet z = 0 := by
    by_contra hne
    rw [Nat.testBit_eq_false_of_lt (Nat.one_lt_two_pow hne)] at h0
    exact Bool.false_ne_true h0
  refine ⟨w, Finset.mem_range.mpr hw, x, Finset.mem_range.mpr hx,
    y, Finset.mem_range.mpr hy, z, Finset.mem_range.mpr hz, ?_⟩
  rw [← tet_eq, ← tet_eq, ← tet_eq]
  simp only [cube] at hw1 hx1 hy1 hz1 hz0
  omega
