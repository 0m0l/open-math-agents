import OMAStatements.S_mo_185214
import Mathlib
private theorem movePow {A : Type*} [Ring A] (x y : A)
    (hs : y*(y*x-x*y)=(y*x-x*y)*y) (m : ℕ) :
    y^(m+1)*x = x*y^(m+1) + ((m+1 : ℕ) : A)*(y*x-x*y)*y^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' y (m+1), mul_assoc, ih, mul_add]
    have hc : y * (((m+1 : ℕ) : A)*(y*x-x*y)*y^m) = (((m+1 : ℕ) : A)*(y*x-x*y))*y^(m+1) := by
      rw [pow_succ' y m]
      simp only [← mul_assoc]
      rw [(Nat.cast_commute (m+1) y).eq.symm]
      simp only [mul_assoc, hs]
    rw [hc, Nat.cast_succ (m+1)]
    noncomm_ring

theorem OMA.solution : type_of% @OMA.S_mo_185214.main := by
  intro A _ _ x y hs I b hb k
  induction k with
  | zero => simpa using hb
  | succ k ih =>
    rw [pow_succ' x k, ← mul_assoc, show b+(k+1)+1 = (b+k+1)+1 by omega, movePow x y hs, add_mul]
    apply I.add_mem
    · rw [pow_succ' y (b+k+1), ← mul_assoc x, mul_assoc]
      exact I.mul_mem_left _ ih
    · rw [mul_assoc]
      exact I.mul_mem_left _ ih
