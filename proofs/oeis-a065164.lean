import OMAStatements.S_oeis_a065164
import Mathlib

def a065164F : ℤ ≃ ℕ where
  toFun k := if 0 ≤ k then 2 * k.toNat else 2 * (-k-1).toNat + 1
  invFun n := if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -((n / 2 : ℕ) : ℤ) - 1
  left_inv k := by
    by_cases hk : 0 ≤ k
    · simp only [hk, if_true]
      split_ifs with h <;> omega
    · simp only [hk, if_false]
      split_ifs with h <;> omega
  right_inv n := by
    by_cases hn : n % 2 = 0
    · simp only [hn, if_true]
      split_ifs with h <;> omega
    · simp only [hn, if_false]
      split_ifs with h <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a065164.main := by
  have hF1 : ∀ m : ℕ, a065164F (m : ℤ) = 2 * m := by
    intro m; simp [a065164F]
  have hF2 : ∀ m : ℕ, a065164F (-(m : ℤ) - 1) = 2 * m + 1 := by
    intro m; simp only [a065164F, Equiv.coe_fn_mk]; split_ifs with h <;> omega
  refine ⟨a065164F, a065164F.symm.trans ((Equiv.addRight (1 : ℤ)).trans a065164F), hF1, hF2,
    fun k => by simp, fun m => ?_, ?_, fun m => ?_⟩
  · rw [← hF1 m]; simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.coe_addRight]
    rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring, hF1, hF1]; ring
  · rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, ← hF2 0]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.coe_addRight]
    rw [show -((0 : ℕ) : ℤ) - 1 + 1 = ((0 : ℕ) : ℤ) by simp, hF1]
  · rw [show 2 * m + 3 = 2 * (m + 1) + 1 by ring, ← hF2 (m + 1)]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.coe_addRight]
    rw [show -((m + 1 : ℕ) : ℤ) - 1 + 1 = -(m : ℤ) - 1 by push_cast; ring, hF2]
