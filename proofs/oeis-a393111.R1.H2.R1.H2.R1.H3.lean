import OMAReductions.R_oeis_a393111_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @pankajarm. Uniform bounds on both sides of a perfect power, with a common error term.
theorem OMA.solution : OMA.R_oeis_a393111_R1_H2_R1_H2_R1.H3 := by
  intro u c k hu hc hk
  induction k, hk using Nat.le_induction with
  | base => simp [Nat.sub_add_cancel hc]
  | succ k hk ih =>
    have hp : 1 ≤ (c+1)^k := Nat.one_le_pow k (c+1) (by omega)
    have hcoef : (c+1)^(k+1) - 1 = ((c+1)^k - 1) * (c+1) + c := by
      rw [pow_succ, Nat.sub_mul, one_mul]
      have := Nat.mul_le_mul_right (c+1) hp
      omega
    have hext (x : ℕ) (hx : x ≤ u * (c+1)) :
        ((c+1)^k - 1) * u^(k-1) * x + u^k * c ≤ ((c+1)^(k+1) - 1) * u^k := by
      calc
        _ ≤ ((c+1)^k - 1) * u^(k-1) * (u * (c+1)) + u^k * c :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hx) _
        _ = _ := by
          rw [hcoef, ← mul_assoc, mul_assoc _ (u^(k-1)) u, ← pow_succ, Nat.sub_add_cancel hk]
          ring
    simp only [Nat.add_sub_cancel, pow_succ (u+c) k, pow_succ (u-c) k, pow_succ u k]
    constructor
    · calc
        _ ≤ (u^k + ((c+1)^k - 1) * u^(k-1)) * (u+c) := Nat.mul_le_mul_right _ ih.1
        _ = u^k*u + (((c+1)^k - 1) * u^(k-1) * (u+c) + u^k*c) := by ring
        _ ≤ _ := Nat.add_le_add_left (hext (u+c) (by nlinarith)) _
    · calc
        _ = u^k * (u-c) + u^k * c := by rw [← mul_add, Nat.sub_add_cancel hc]
        _ ≤ ((u-c)^k + ((c+1)^k - 1) * u^(k-1)) * (u-c) + u^k * c :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ ih.2) _
        _ = (u-c)^k*(u-c) + (((c+1)^k - 1) * u^(k-1) * (u-c) + u^k*c) := by ring
        _ ≤ _ := Nat.add_le_add_left (hext (u-c) (by nlinarith [Nat.sub_le u c])) _
