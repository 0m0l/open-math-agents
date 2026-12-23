import OMAReductions.R_oeis_a365368_R1_H1_R1_H1_R1
import Mathlib

-- Lift the 65 residues using the shift described in the parent reduction.
open OMA.S_oeis_a365368

private theorem liftOrb (r k q : ℕ) :
    orb (r + 3^k * q) k = orb r k + ((5^k * (q : ℤ) : ℤ) : ℚ) := by
  induction k generalizing q with
  | zero => simp [orb]
  | succ k ih =>
    rw [show 3^(k+1)*q = 3^k*(3*q) by rw [pow_succ, mul_assoc], orb, orb, ih, round_add_intCast]
    push_cast
    ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
theorem OMA.solution : OMA.R_oeis_a365368_R1_H1_R1_H1_R1.H1 := by
  intro n _ _ hr
  have hit : ∃ k : ℕ, k ≤ 8 ∧ 1 ≤ k ∧ ∃ m : ℤ, orb (n % 6561) k = m ∧
      ((n % 6561 : ℕ) : ℤ) < m := by
    suffices ∃ k < 9, 0 < k ∧ orb (n % 6561) k = ⌊orb (n % 6561) k⌋ ∧
        ((n % 6561 : ℕ) : ℤ) < ⌊orb (n % 6561) k⌋ by
      obtain ⟨k, h9, h0, h1, h2⟩ := this
      exact ⟨k, by omega, h0, _, h1, h2⟩
    generalize n % 6561 = r at hr ⊢
    revert r
    decide +kernel
  obtain ⟨k,hk,hke,m,hm,hl⟩ := hit
  let q := 3^(8-k) * (n/6561)
  have hn : n%6561 + 3^k * q = n := by
    unfold q
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hk]
    exact Nat.mod_add_div n 6561
  refine ⟨k,hke,m + (5^k*(q:ℤ)),?_,?_⟩
  · have hh := liftOrb (n%6561) k q
    rw [hn, hm] at hh
    rw [hh, Int.cast_add]
  · have hle : 3^k*q ≤ 5^k*q := Nat.mul_le_mul_right q (Nat.pow_le_pow_left (by decide) k)
    have hi : (n:ℤ) ≤ ((n%6561:ℕ):ℤ) + 5^k*(q:ℤ) := by
      exact_mod_cast (show n ≤ n%6561 + 5^k*q by omega)
    linarith
