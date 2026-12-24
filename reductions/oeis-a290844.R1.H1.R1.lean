import OMAReductions.R_oeis_a290844_R1

-- Reduction oeis-a290844.R1.H1.R1 of step oeis-a290844.R1.H1
-- Credit: @KGH1113

/-!
For the equation with m = n+1, the classical constraints m = 3 mod 8
and 3 ∤ m are recorded in Pieter Moree, "Moser's mathemagical work on
the equation", Theorem 2 (https://arxiv.org/abs/1011.2940). Here the
second constraint follows by grouping the power sum into three blocks
and descending through the powers of 3 dividing m.
-/

namespace OMA.R_oeis_a290844_R1_H1_R1

open Finset

private theorem shifts {R : Type*} [CommRing R] (a b : R) (hb : b ^ 2 = 0) (k : ℕ) :
    ∃ c : R, (a + b) ^ k = a ^ k + b * c ∧
      (a + 2 * b) ^ k = a ^ k + 2 * b * c := by
  induction k with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨c, h, h'⟩ := ih
    refine ⟨a ^ k + a * c, ?_, ?_⟩
    · rw [pow_succ, h, pow_succ]
      linear_combination c * hb
    · rw [pow_succ, h', pow_succ]
      linear_combination 4 * c * hb

private theorem descend (x k : ℕ) (hx : 3 ∣ x)
    (hd : 3 * x ∣ ∑ i ∈ range (3 * x), i ^ k) : x ∣ ∑ i ∈ range x, i ^ k := by
  let R := ZMod (3 * x)
  have hthree : 3 * (x : R) = 0 := by
    have h := ZMod.natCast_self (3 * x)
    rw [Nat.cast_mul, Nat.cast_ofNat] at h
    exact h
  have hsq : (x : R) ^ 2 = 0 := by
    rw [← Nat.cast_pow]
    apply (ZMod.natCast_eq_zero_iff _ _).2
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, by rw [hy]; ring⟩
  have point (i : ℕ) : (i : R) ^ k + ((x + i : ℕ) : R) ^ k +
      ((x + x + i : ℕ) : R) ^ k = 3 * (i : R) ^ k := by
    obtain ⟨c, h, h'⟩ := shifts (i : R) x hsq k
    push_cast
    rw [add_comm (x : R) i, h, ← two_mul, add_comm (2 * (x : R)) i, h']
    linear_combination c * hthree
  have triple : (∑ i ∈ range (3 * x), (i : R) ^ k) =
      3 * ∑ i ∈ range x, (i : R) ^ k := by
    calc
      _ = ∑ i ∈ range ((x + x) + x), (i : R) ^ k :=
        congrArg (fun t : ℕ => ∑ i ∈ range t, (i : R) ^ k) (by omega)
      _ = _ := ?_
    rw [sum_range_add, sum_range_add, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun i _ => point i
  have cast := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at cast
  rw [triple] at cast
  have hd' : 3 * x ∣ 3 * ∑ i ∈ range x, i ^ k := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast
    exact cast
  exact (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hd')

private theorem triple_residue (x k : ℕ) (hk : 0 < k) (he : Even k) :
    (∑ i ∈ range (3 * x), (i : ZMod 3) ^ k) = 2 * x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih]
    have h : (-1 : ZMod 3) ^ k = 1 := he.neg_one_pow
    have t : (2 : ZMod 3) = -1 := by decide
    push_cast
    have z : (3 : ZMod 3) = 0 := by decide
    simp only [z, zero_mul, zero_add, zero_pow hk.ne', one_pow, add_zero]
    rw [show (2 : ZMod 3) ^ k = 1 by rw [t, h]]
    ring

private theorem no_three (k : ℕ) (hk : 0 < k) (he : Even k) (x : ℕ) (hx : 0 < x) :
    ¬ 3 * x ∣ ∑ i ∈ range (3 * x), i ^ k := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hd
    by_cases h3 : 3 ∣ x
    · obtain ⟨y, hy⟩ := h3
      have smaller := descend x k ⟨y, hy⟩ hd
      rw [hy] at smaller
      exact ih y (by omega) (by omega) smaller
    · have h := (ZMod.natCast_eq_zero_iff _ 3).2 ((dvd_mul_right 3 x).trans hd)
      push_cast at h
      rw [triple_residue x k hk he] at h
      have hz : (x : ZMod 3) = 0 :=
        (mul_eq_zero.mp h).resolve_left (by decide)
      exact h3 ((ZMod.natCast_eq_zero_iff _ _).1 hz)

private theorem square_pair (x k : ℕ) (hk : 0 < k) (he : Even k) :
    ((2 * x : ℕ) : ZMod 4) ^ k = 0 ∧ ((2 * x + 1 : ℕ) : ZMod 4) ^ k = 1 := by
  obtain ⟨y, hy⟩ := he
  have hypos : y ≠ 0 := by omega
  rw [show k = 2 * y by omega, pow_mul, pow_mul]
  push_cast
  have sq (z : ZMod 4) : (2 * z) ^ 2 = 0 ∧ (2 * z + 1) ^ 2 = 1 := by
    fin_cases z <;> decide
  simp [(sq x).1, (sq x).2, zero_pow hypos]

private theorem pair_residue (x k : ℕ) (hk : 0 < k) (he : Even k) :
    (∑ i ∈ range (2 * x), (i : ZMod 4) ^ k) = x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih,
      (square_pair x k hk he).1, (square_pair x k hk he).2]
    simp

private theorem sum_range_form (n k : ℕ) (hk : 0 < k) :
    ∑ i ∈ range (n + 1), i ^ k = ∑ i ∈ Icc 1 n, i ^ k := by
  have sets : (range (n + 1)).erase 0 = Icc 1 n := by
    ext i
    simp only [mem_erase, mem_range, mem_Icc]
    omega
  rw [← sets]
  have h := sum_erase_add (range (n + 1)) (fun i : ℕ => i ^ k) (a := 0) (by simp)
  simpa [zero_pow hk.ne'] using h.symm

/-- Any even upper limit for a positive even exponent is 10 or 18 modulo 24. -/
theorem solution_residues (n k : ℕ) (hk : 2 ≤ k) (he : Even k) (hn : Even n)
    (eqn : ∑ i ∈ Icc 1 n, i ^ k = (n + 1) ^ k) :
    n % 24 = 10 ∨ n % 24 = 18 := by
  obtain ⟨r, hr⟩ := hn
  have hpos : 0 < k := by omega
  have eqr := (sum_range_form n k hpos).trans eqn
  have h3 : ¬ 3 ∣ n + 1 := by
    rintro ⟨x, hx⟩
    have hxpos : 0 < x := by omega
    rw [hx] at eqr
    apply no_three k hpos he x hxpos
    rw [eqr]
    exact dvd_pow_self _ hpos.ne'
  have eq4 := congrArg (fun m : ℕ => (m : ZMod 4)) eqr
  have hnr : n = 2 * r := by omega
  rw [hnr] at eq4
  change ((∑ i ∈ range (2 * r + 1), i ^ k : ℕ) : ZMod 4) = _ at eq4
  rw [Nat.cast_sum, sum_range_succ, Nat.cast_pow, (square_pair r k hpos he).1, add_zero,
    Nat.cast_pow, (square_pair r k hpos he).2] at eq4
  simp only [Nat.cast_pow, pair_residue r k hpos he] at eq4
  have hmod := (ZMod.natCast_eq_natCast_iff' r 1 4).mp (by exact_mod_cast eq4)
  omega

/-- The remaining residue class 10 modulo 24. -/
def H1 : Prop := ∀ n k : ℕ, n % 24 = 10 → 2 ≤ k → Even k →
  ∑ i ∈ Icc 1 n, i ^ k ≠ (n + 1) ^ k

/-- The remaining residue class 18 modulo 24. -/
def H2 : Prop := ∀ n k : ℕ, n % 24 = 18 → 2 ≤ k → Even k →
  ∑ i ∈ Icc 1 n, i ^ k ≠ (n + 1) ^ k

theorem main : H1 → H2 → OMA.R_oeis_a290844_R1.H1 := by
  intro h10 h18 n k _ hk he hn eqn
  rcases solution_residues n k hk he hn eqn with h | h
  · exact h10 n k h hk he eqn
  · exact h18 n k h hk he eqn

end OMA.R_oeis_a290844_R1_H1_R1
