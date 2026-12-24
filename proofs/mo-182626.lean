import OMAStatements.S_mo_182626

namespace OMA.P182626

open OMA.S_mo_182626

-- @JeremyDevs's argument from the merged proof: expand each sum over the three nonzero entries of
-- the tridiagonal `T` and compare. `T` is symmetric, so the row sum is a column sum.
theorem col_sum (q : ℂ) (f : ℕ → ℂ) (N j : ℕ) (hj : 1 ≤ j) (hN : j + 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, f k * T q k j =
      f (j - 1) * (-(((j - 1 : ℕ) : ℂ) * (q + ((j - 1 : ℕ) : ℂ)))) +
        f j * (2 * j * (q + j - 1)) + f (j + 1) * (-((j : ℂ) * (q + j))) := by
  have hT : ∀ k, f k * T q k j =
      (if k = j then f j * (2 * j * (q + j - 1)) else 0) +
      (if k = j - 1 then f (j - 1) * (-(((j - 1 : ℕ) : ℂ) * (q + ((j - 1 : ℕ) : ℂ)))) else 0) +
      (if k = j + 1 then f (j + 1) * (-((j : ℂ) * (q + j))) else 0) := by
    intro k
    unfold T
    split_ifs <;> first | omega | (subst_vars; simp)
  rw [Finset.sum_congr rfl (fun k _ => hT k), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
  rcases Nat.lt_or_ge j 2 with h | h
  · obtain rfl : j = 1 := by omega
    simp [show 1 ≤ N by omega, hN]
  · simp [hj, show j ≤ N by omega, hN, show 1 ≤ j - 1 by omega, show j - 1 ≤ N by omega]
    ring

theorem T_symm (q : ℂ) (i j : ℕ) : T q i j = T q j i := by
  unfold T
  split_ifs <;> first | omega | (subst_vars; rfl)

theorem sol : type_of% @OMA.S_mo_182626.main := by
  intro q hq i j hi hj
  simp only [T_symm q i, mul_comm (T q _ _)]
  rw [col_sum _ _ _ _ hj (by omega), col_sum _ _ _ _ hi (by omega)]
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, j = b + 1 := ⟨j - 1, by omega⟩
  have e0 := hq (a + b + 1) (by omega)
  have e1 := hq (a + b + 2) (by omega)
  simp only [H, Nat.add_sub_cancel]
  push_cast at e0 e1 ⊢
  rcases Nat.eq_zero_or_pos (a + b) with h | h
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    ring_nf
  · have e2 := hq _ h
    push_cast at e2
    ring_nf at e0 e1 e2 ⊢
    field_simp
    ring

end OMA.P182626

theorem OMA.solution : type_of% @OMA.S_mo_182626.main := OMA.P182626.sol
