import OMAReductions.R_mo_509986_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_509986_R1_H2_R1_H2

lemma cube_le_two_pow : ∀ m : ℕ, 11 ≤ m → (m + 1) ^ 3 ≤ 2 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 10
    · subst hk; norm_num
    · have hk11 : 11 ≤ k := by omega
      have hih := ih hk11
      rw [pow_succ 2 k]
      nlinarith [sq_nonneg (k + 1), sq_nonneg k]

end OMA.P_mo_509986_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_509986_R1_H2_R1.H2 := by
  intro C
  refine ⟨2 ^ (11 + 2 * C), ?_⟩
  intro k hk
  have hk0 : k ≠ 0 := by
    have : 0 < 2 ^ (11 + 2 * C) := by positivity
    omega
  have hL : 11 + 2 * C ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by norm_num) hk
  have hpow : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 hk0
  have hcube := OMA.P_mo_509986_R1_H2_R1_H2.cube_le_two_pow (Nat.log 2 k) (by omega)
  have h2C : 2 * C ≤ Nat.log 2 k + 1 := by omega
  calc
    2 * C * (Nat.log 2 k + 1) ^ 2 ≤ (Nat.log 2 k + 1) * (Nat.log 2 k + 1) ^ 2 :=
      Nat.mul_le_mul_right _ h2C
    _ = (Nat.log 2 k + 1) ^ 3 := by ring
    _ ≤ 2 ^ Nat.log 2 k := hcube
    _ ≤ k := hpow
