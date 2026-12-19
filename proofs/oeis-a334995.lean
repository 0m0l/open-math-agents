import OMAStatements.S_oeis_a334995
import Mathlib

namespace OMA.S_oeis_a334995

def Lz (n : ℕ) : ℤ := 2 * Nat.fib (n + 1) - Nat.fib n

lemma cass (n : ℕ) : (Nat.fib (n+1) : ℤ) ^ 2 - Nat.fib (n+1) * Nat.fib n - (Nat.fib n : ℤ) ^ 2 = (-1) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.fib_add_two, pow_succ]; push_cast; linear_combination -ih

lemma recjn (m n : ℕ) : (Nat.fib (m + 2 * n) : ℤ) = Lz n * Nat.fib (m + n) - (-1) ^ n * Nat.fib m := by
  have : ((-1 : ℝ)) ^ n = Real.goldenRatio ^ n * Real.goldenConj ^ n := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj]
  rw [← Int.cast_inj (α := ℝ)]
  push_cast [Lz, Real.coe_fib_eq, pow_add, pow_mul', this]
  rw [Real.goldenRatio, Real.goldenConj]
  field_simp
  ring

lemma G_eq (n : ℕ) :
    (a (n+1) : ℤ) = (Nat.fib (n+1) : ℤ) ^ 2 * Lz (n+1) * (5 * (Nat.fib (n+1) : ℤ) ^ 2 + 2 * (-1) ^ (n+1) - 2) := by
  have f2 := recjn 0 (n+1)
  have f3 := recjn (n+1) (n+1)
  have f4 := recjn (2*(n+1)) (n+1)
  have f5 := recjn (3*(n+1)) (n+1)
  have f6 := recjn (4*(n+1)) (n+1)
  have := cass (n+1)
  have hu : (1 : ℤ) ≤ Nat.fib (n+1) := by exact_mod_cast Nat.fib_pos.mpr n.succ_pos
  have hw : (Nat.fib (n+1) : ℤ) ≤ Nat.fib (n + 1 + 1) := by exact_mod_cast Nat.fib_le_fib_succ
  unfold a twiceArea F
  generalize n + 1 = k at *
  have hT := mul_nonneg (mul_nonneg (sq_nonneg (Nat.fib k : ℤ)) (by unfold Lz; linarith : 0 ≤ Lz k)) (show 0 ≤ 5*(Nat.fib k : ℤ)^2 + 2*(-1)^k - 2 by rcases neg_one_pow_eq_or ℤ k with h | h <;> rw [h] <;> nlinarith)
  unfold Lz at *
  ring_nf at *
  rw [Int.natCast_natAbs, f6, f5, f4, f3, f2, abs_eq hT]
  rcases neg_one_pow_eq_or ℤ k with h | h <;> rw [h] at this ⊢
  · left; linear_combination 4 * (2 * Nat.fib (1+k) - Nat.fib k : ℤ) * Nat.fib k ^ 2 * this
  · right; linear_combination -4 * (2 * Nat.fib (1+k) - Nat.fib k : ℤ) * Nat.fib k ^ 2 * this

end OMA.S_oeis_a334995

theorem OMA.solution : type_of% @OMA.S_oeis_a334995.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
  have cs := OMA.S_oeis_a334995.cass m
  simp only [Nat.reduceSubDiff, OMA.S_oeis_a334995.G_eq, OMA.S_oeis_a334995.Lz, Nat.fib_add_two, pow_succ]
  push_cast
  generalize (Nat.fib m : ℤ) = u at *
  generalize (Nat.fib (m + 1) : ℤ) = w at *
  generalize ((-1 : ℤ) ^ m) = e at *
  linear_combination -(-480 * w ^ 3 - 1320 * w ^ 2 * (u+w) - 360 * w * (u+w) ^ 2 + 840 * (u+w) ^ 3) * cs
