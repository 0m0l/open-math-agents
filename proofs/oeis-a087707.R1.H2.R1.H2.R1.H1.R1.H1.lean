import OMAReductions.R_oeis_a087707_R1_H2_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a087707

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/oeis-a087707.R1.H2.R1.H2.R1.H2.R1.H1.lean#L6-L11 (via LTS Wiki)
private theorem shift_step (x : ℚ) (q : ℕ) :
    f (x + ((3 * q : ℕ) : ℚ)) = f x + ((5 * q : ℕ) : ℚ) := by
  unfold f
  rw [Int.ceil_add_natCast]
  push_cast
  ring

-- Every application of f replaces one factor of 3 in the shift by 5.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/oeis-a087707.R1.H2.R1.H2.R1.H2.R1.H1.lean#L14-L27 (via LTS Wiki)
private theorem shift_iterate (x : ℚ) (q j c : ℕ) :
    f^[j] (x + ((3 ^ (c + j) * q : ℕ) : ℚ)) =
      f^[j] x + ((5 ^ j * 3 ^ c * q : ℕ) : ℚ) := by
  induction j generalizing c with
  | zero => simp
  | succ j ih =>
    have h_exp : c + (j + 1) = (c + 1) + j := by omega
    have h_coef : 5 ^ j * 3 ^ (c + 1) * q = 3 * (5 ^ j * 3 ^ c * q) := by
      rw [pow_succ]
      ring
    simp only [Function.iterate_succ_apply']
    rw [h_exp, ih (c + 1), h_coef, shift_step, pow_succ]
    push_cast
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/oeis-a087707.R1.H2.R1.H2.R1.H2.R1.H1.lean#L29-L40 (via LTS Wiki)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem checked_residue (r : ℕ)
    (hr : r ∈ ({107, 1565, 5120, 6578, 6668, 8126, 11681, 13139, 16055, 17513, 22058, 22616, 23516, 24074, 26423, 27881, 28619, 30077, 32984, 32993, 34442, 34451, 37358, 38816, 39554, 41012, 43919, 45377, 48221, 49679, 54782, 56240} : Finset ℕ)) :
    (f^[10] (r : ℚ)).den = 1 ∧ (r : ℚ) < f^[10] (r : ℚ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/oeis-a087707.R1.H2.R1.H2.R1.H2.R1.H1.lean#L42-L59 (via LTS Wiki)
theorem OMA.solution : OMA.R_oeis_a087707_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n _ _ _ _ hr
  let r := n % (3 ^ 10)
  let q := n / (3 ^ 10)
  obtain ⟨hden, hlt⟩ := checked_residue r hr
  have hn : n = r + 3 ^ 10 * q := (Nat.mod_add_div n (3 ^ 10)).symm
  have hinput : (n : ℚ) = (r : ℚ) + ((3 ^ 10 * q : ℕ) : ℚ) := by exact_mod_cast hn
  have houtput : f^[10] (n : ℚ) = f^[10] (r : ℚ) + ((5 ^ 10 * q : ℕ) : ℚ) := by
    rw [hinput]
    simpa only [zero_add, pow_zero, mul_one] using shift_iterate (r : ℚ) q 10 0
  refine ⟨10, ?_, ?_⟩
  · have hz := (Rat.den_eq_one_iff _).mp hden
    let t : ℤ := (5 ^ 10 * q : ℕ)
    have ht : (t : ℚ) = ((5 ^ 10 * q : ℕ) : ℚ) := Int.cast_natCast _
    rw [houtput, ← hz, ← ht, ← Int.cast_add, Rat.den_intCast]
  · rw [houtput, hinput]
    refine add_lt_add_of_lt_of_le hlt ?_
    exact_mod_cast Nat.mul_le_mul_right q (show (3 : ℕ) ^ 10 ≤ 5 ^ 10 by decide)
