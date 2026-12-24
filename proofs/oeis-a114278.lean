import OMAStatements.S_oeis_a114278

open Matrix Finset

namespace BC4I

open OMA.S_oeis_a114278

def ev (n : ℕ) : Fin (n + 1) → ℚ := fun j => if j.val = 0 then 1 else 0

theorem entry_zero (i : ℕ) : entry i 0 = 1 := by
  simp [entry]

theorem entry_lt (i k : ℕ) (h : i < k) : entry i k = 0 := by
  unfold entry
  apply sum_eq_zero
  intro j _
  rw [Nat.choose_eq_zero_of_lt (by omega : i - j < k), mul_zero]

theorem entry_self (i : ℕ) : entry i i = 1 := by
  unfold entry
  rw [sum_eq_single 0]
  · simp
  · intro b hb hb0
    rw [mem_range] at hb
    rw [Nat.choose_eq_zero_of_lt (by omega : i - b < i), mul_zero]
  · intro h
    exact absurd (mem_range.mpr (by omega)) h

theorem corner_apply {n : ℕ} (i j : Fin (n + 1)) : corner n i j = (entry i.val j.val : ℚ) := rfl

theorem ev_eq (n : ℕ) (j : Fin (n + 1)) : ev n j = if j.val = 0 then (1 : ℚ) else 0 :=
  rfl

theorem mulVec_ev (n : ℕ) : corner n *ᵥ ev n = fun _ => 1 := by
  funext i
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_eq_single ⟨0, by omega⟩]
  · rw [corner_apply, ev_eq, if_pos rfl, mul_one, entry_zero, Nat.cast_one]
  · intro j _ hj
    have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h)
    rw [ev_eq, if_neg hj', mul_zero]
  · intro h
    exact absurd (mem_univ _) h

theorem corner_det (n : ℕ) : (corner n).det = 1 := by
  rw [det_of_lowerTriangular (corner n)]
  · apply prod_eq_one
    intro i _
    rw [corner_apply, entry_self, Nat.cast_one]
  · intro i j hij
    have hlt := OrderDual.toDual_lt_toDual.mp hij
    rw [corner_apply, entry_lt i.val j.val hlt, Nat.cast_zero]

end BC4I

open OMA.S_oeis_a114278 in
theorem OMA.solution : type_of% @OMA.S_oeis_a114278.main := by
  intro n
  have hdet : IsUnit (corner n).det := by
    rw [BC4I.corner_det]
    exact isUnit_one
  have hinv : (corner n)⁻¹ * corner n = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  have key : (corner n)⁻¹ *ᵥ (fun _ => (1 : ℚ)) = BC4I.ev n := by
    rw [← BC4I.mulVec_ev n, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have h := congrFun key (Fin.last n)
  simp only [Matrix.mulVec, dotProduct, mul_one] at h
  rw [h]
  rcases n with _ | m
  · show (if (0 : ℕ) = 0 then (1 : ℚ) else 0) = 0 ^ 0
    rw [if_pos rfl, pow_zero]
  · rw [BC4I.ev_eq, if_neg (by rw [Fin.val_last]; omega), pow_succ, mul_zero]
