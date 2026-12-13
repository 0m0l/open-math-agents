import OMAStatements.S_oeis_a065164
import Mathlib

def OMA.a065164F : ℤ ≃ ℕ where
  toFun k := if 0 ≤ k then 2 * k.toNat else 2 * (-k-1).toNat + 1
  invFun n := if n % 2 = 0 then ((n/2 : ℕ) : ℤ) else -((n/2 : ℕ) : ℤ) - 1
  left_inv k := by
    by_cases h : 0 ≤ k
    · simp only [h, if_true]
      split_ifs with h2 <;> omega
    · simp only [h, if_false]
      split_ifs with h2 <;> omega
  right_inv n := by
    by_cases h : n % 2 = 0
    · simp only [h, if_true]
      split_ifs with h2 <;> omega
    · simp only [h, if_false]
      split_ifs with h2 <;> omega

theorem OMA.a065164F_apply (k : ℤ) :
    OMA.a065164F k = if 0 ≤ k then 2 * k.toNat else 2 * (-k-1).toNat + 1 := rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a065164.main := by
  refine ⟨OMA.a065164F, OMA.a065164F.symm.trans ((Equiv.addRight (1:ℤ)).trans OMA.a065164F), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    rw [OMA.a065164F_apply]
    split_ifs <;> omega
  · intro m
    rw [OMA.a065164F_apply]
    split_ifs <;> omega
  · intro k
    simp [Equiv.trans_apply]
  · intro m
    have e1 : 2*m = OMA.a065164F (m:ℤ) := by
      rw [OMA.a065164F_apply]; split_ifs <;> omega
    have e2 : 2*m+2 = OMA.a065164F ((m:ℤ)+1) := by
      rw [OMA.a065164F_apply]; split_ifs <;> omega
    rw [e2, e1]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.coe_addRight]
  · have e1 : (1:ℕ) = OMA.a065164F (-1) := by
      rw [OMA.a065164F_apply]; split_ifs <;> omega
    have e2 : (0:ℕ) = OMA.a065164F (-1+1) := by
      rw [OMA.a065164F_apply]; split_ifs <;> omega
    rw [e2, e1]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.coe_addRight]
  · intro m
    have e1 : 2*m+3 = OMA.a065164F (-(m:ℤ)-2) := by
      rw [OMA.a065164F_apply]; split_ifs <;> omega
    have e2 : 2*m+1 = OMA.a065164F (-(m:ℤ)-2+1) := by
      rw [OMA.a065164F_apply]; split_ifs <;> omega
    rw [e2, e1]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.coe_addRight]
