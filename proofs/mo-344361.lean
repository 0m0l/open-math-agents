import OMAStatements.S_mo_344361
import Mathlib

/-!
Shanks' finite identity, following @ivillar's proof in #72730.
Keep the ratios in the sum W. Passing from n to n+1 introduces only one
new denominator. The functional equation at z = q^(2n+1) then gives the
two new terms of the triangular-number sum.
-/

open Finset

namespace OMA.MO344361Proof

variable {R : Type*} [Field R]

def W (q z : R) (n : ℕ) : R :=
  ∑ s ∈ range n, z ^ s * ∏ k ∈ Icc (s + 1) n, (1 - q ^ (2 * k)) / (1 - q ^ (2 * k - 1))

def Rs (q : R) (n : ℕ) : R := ∑ s ∈ Icc 1 (2 * n), q ^ (s * (s - 1) / 2)

theorem W_succ (q z : R) (n : ℕ) :
    W q z (n + 1) = (1 - q ^ (2 * (n + 1))) / (1 - q ^ (2 * n + 1)) * (W q z n + z ^ n) := by
  unfold W
  rw [sum_range_succ]
  conv_rhs => rw [mul_add, mul_sum]
  have he : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  congr 1
  · refine sum_congr rfl fun s hs => ?_
    rw [prod_Icc_succ_top (by have := mem_range.mp hs; omega), he]
    ring
  · rw [Icc_self, prod_singleton, he, mul_comm]

theorem Rs_succ (q : R) (n : ℕ) :
    Rs q (n + 1) = Rs q n + q ^ (n * (2 * n + 1)) + q ^ (n * (2 * n + 1)) * q ^ (2 * n + 1) := by
  unfold Rs
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_Icc_succ_top (by omega),
    sum_Icc_succ_top (by omega)]
  have e1 : (2 * n + 1) * (2 * n + 1 - 1) / 2 = n * (2 * n + 1) := by
    rw [show 2 * n + 1 - 1 = 2 * n by omega,
      show (2 * n + 1) * (2 * n) = 2 * (n * (2 * n + 1)) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
  have e2 : (2 * n + 1 + 1) * (2 * n + 1 + 1 - 1) / 2 = n * (2 * n + 1) + (2 * n + 1) := by
    rw [show 2 * n + 1 + 1 - 1 = 2 * n + 1 by omega,
      show (2 * n + 1 + 1) * (2 * n + 1) = 2 * (n * (2 * n + 1) + (2 * n + 1)) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
  rw [e1, e2, pow_add]

theorem evaluate (q : R) (n : ℕ) (hq : ∀ k ∈ Icc 1 n, 1 - q ^ (2 * k - 1) ≠ 0) :
    (∀ z, (1 - z) * W q z n - (1 - q * z) * W q (q ^ 2 * z) n =
      z ^ n * (q ^ (2 * n) - 1)) ∧ W q (q ^ (2 * n + 1)) n = Rs q n := by
  induction n with
  | zero => simp [W, Rs]
  | succ n ih =>
    obtain ⟨fe, h⟩ := ih fun k hk => hq k (by simp at hk ⊢; omega)
    have hd := hq (n + 1) (by simp)
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega] at hd
    have step (z : R) : (1 - q ^ (2 * n + 1)) * W q z (n + 1) =
        (1 - q ^ (2 * (n + 1))) * (W q z n + z ^ n) := by
      rw [W_succ, ← mul_assoc, mul_div_cancel₀ _ hd]
    constructor
    · intro z
      apply mul_left_cancel₀ hd
      linear_combination (1 - z) * step z - (1 - q * z) * step (q ^ 2 * z) +
        (1 - q ^ (2 * (n + 1))) * fe z
    · apply mul_left_cancel₀ hd
      rw [step, Rs_succ]
      have hfe := fe (q ^ (2 * n + 1))
      have hz : q ^ 2 * q ^ (2 * n + 1) = q ^ (2 * (n + 1) + 1) := by ring
      have ht : (q ^ (2 * (n + 1) + 1)) ^ n = q ^ (n * (2 * n + 1)) * q ^ (2 * n) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        ring
      rw [hz, h, ← pow_mul, mul_comm (2 * n + 1) n] at hfe
      rw [ht]
      linear_combination (-1 : R) * hfe

end OMA.MO344361Proof

open OMA.MO344361Proof in
theorem OMA.solution : type_of% @OMA.S_mo_344361.main := by
  intro q n hq
  change _ = Rs q n
  rw [← (evaluate q n hq).2]
  unfold W
  refine sum_congr rfl fun s _ => ?_
  rw [mul_comm s (2 * n + 1), pow_mul]
