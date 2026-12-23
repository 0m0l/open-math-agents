import OMAStatements.S_oeis_a331432
import Mathlib
open OMA.S_oeis_a331432

theorem OMA.solution : type_of% @OMA.S_oeis_a331432.main := by
  have S n k : ((n + 2) * binomProduct (n + 1) k + (n + 1) * binomProduct n k : ℚ) =
      (2 * n + 3) * (n + 1).choose k * (n + 1 + k).choose k := by
    rcases le_or_gt k (n + 1) with hk | hk
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
      have h := Nat.choose_mul_succ_eq (n + 1 + k) k
      have g := Nat.choose_mul_succ_eq n k
      rw [show n + 1 + k + 1 - k = n + 2 by omega] at h
      rw [show n + 1 - k = m by omega] at g
      simp only [binomProduct, show n + k + 1 = n + 1 + k by omega]
      push_cast
      qify at h g hm
      linear_combination (-((n + 1).choose k : ℚ)) * h + ((n + 1 + k).choose k : ℚ) * g -
        ((n + 1).choose k : ℚ) * ((n + 1 + k).choose k : ℚ) * hm
    · simp [binomProduct, Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (by omega : n < k)]
  have R n k : rCoeff n k = (-1 : ℚ) ^ (n + k) * (n + 1) * binomProduct n k := by
    induction n with
    | zero => cases k <;> simp [rCoeff, wCoeff, binomProduct]
    | succ n ih =>
      rw [show rCoeff (n + 1) k = rCoeff n k - (-1 : ℚ) ^ (n + 1) * (2 * (n + 1 : ℚ) + 1) * wCoeff (n + 1) k by
        simp only [rCoeff, Finset.sum_range_succ _ (n + 1)]; push_cast; ring, ih]
      simp only [wCoeff, pow_add, pow_one, Nat.cast_succ]
      linear_combination ((-1 : ℚ) ^ n * (-1) ^ k) * S n k
  rintro h k -
  suffices T : tableIV h k = (-1 : ℚ) ^ (h + k) * triangle h k by simp [T, abs_mul]
  induction h with
  | zero => cases k <;> simp [tableIV, R, binomProduct, triangle]
  | succ n ih =>
    have hm : triangle n k ≤ binomProduct (n + 1) k := by
      refine le_trans ?_ (Nat.mul_le_mul (Nat.choose_mono k n.le_succ) (Nat.choose_mono k (show n + k + 1 ≤ n + 1 + k + 1 by omega)))
      cases n <;> cases k <;> simp [triangle, binomProduct]
    rw [tableIV, Finset.sum_range_succ, ← tableIV, ih, R, triangle, Nat.cast_sub hm]
    push_cast
    field_simp
    ring
