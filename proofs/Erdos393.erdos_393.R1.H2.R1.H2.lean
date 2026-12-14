import OMAReductions.R_Erdos393_erdos_393_R1_H2_R1
import Mathlib.Order.Filter.AtTopBot.Finite

/-! The factorial eventually dominates every fixed power of the primorial. -/

-- Step Erdos393.erdos_393.R1.H2.R1.H2: hypothesis H2 of reduction Erdos393.erdos_393.R1.H2.R1
-- Credit: @DTitovAI

theorem OMA.solution : OMA.R_Erdos393_erdos_393_R1_H2_R1.H2 := by
  intro k
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Nat.eventually_pow_lt_factorial_sub (4 ^ k) 0)
  refine ⟨N, fun n hn => ?_⟩
  calc
    primorial n ^ k ≤ (4 ^ n) ^ k := Nat.pow_le_pow_left (primorial_le_four_pow n) k
    _ = (4 ^ k) ^ n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm n k]
    _ < n.factorial := by simpa only [Nat.sub_zero] using hN n hn
