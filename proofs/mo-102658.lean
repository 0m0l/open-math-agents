import OMAStatements.S_mo_102658
import Mathlib.Data.Nat.Basic

open OMA.S_mo_102658

namespace OMA.P_mo_102658

theorem forest_bound {D m a k : Nat} (hD : 0 < D) (h : Forest D m a k) :
    k ≤ a * D ^ m := by
  induction h with
  | empty m => exact Nat.zero_le _
  | leaf m a ha =>
      calc
        1 ≤ 1 * D ^ m := by simpa using Nat.one_le_pow m D hD
        _ ≤ a * D ^ m := Nat.mul_le_mul_right _ ha
  | split h₁ h₂ ih₁ ih₂ =>
      rw [Nat.add_mul]
      exact Nat.add_le_add ih₁ ih₂
  | cut hab h ih =>
      rw [Nat.pow_succ', ← Nat.mul_assoc]
      exact Nat.le_trans ih (Nat.mul_le_mul_right _ hab)

theorem total_bound (f : Nat → Nat) (n B : Nat) (h : ∀ i, i < n → f i ≤ B) :
    total f n ≤ n * B := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
      rw [total, Nat.succ_mul]
      exact Nat.add_le_add
        (ih fun i hi => h i (Nat.lt.step hi))
        (h n (Nat.lt_succ_self n))

end OMA.P_mo_102658

theorem OMA.solution : type_of% @OMA.S_mo_102658.main := by
  intro N q R n c f hn hc hf
  calc
    c ≤ total f n := hc
    _ ≤ n * (R + 1) ^ (q * (N - q)) := by
      apply OMA.P_mo_102658.total_bound
      intro i hi
      simpa using OMA.P_mo_102658.forest_bound (Nat.zero_lt_succ R) (hf i hi)
    _ ≤ 2 ^ N * (R + 1) ^ (q * (N - q)) := Nat.mul_le_mul_right _ hn
