import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-! For a signed equality of powers in a prime field, splitting each exponent
into its even part and its remainder gives an explicit square root. -/

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2.H1 := by
  intro p x y hp A B s hB he
  refine ⟨A ^ (x / 2 + x % 2) / B ^ (y / 2), ?_⟩
  have hne : B ^ (y / 2) ≠ 0 := pow_ne_zero _ hB
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hne hne)]
  have hfactor : B ^ (y % 2) * (B ^ (y / 2) * B ^ (y / 2)) = B ^ y := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  calc
    s * A ^ (x % 2) * B ^ (y % 2) * (B ^ (y / 2) * B ^ (y / 2)) =
        (s * (B ^ (y % 2) * (B ^ (y / 2) * B ^ (y / 2)))) * A ^ (x % 2) := by ring
    _ = A ^ x * A ^ (x % 2) := by rw [hfactor, ← he]
    _ = A ^ (x / 2 + x % 2) * A ^ (x / 2 + x % 2) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
