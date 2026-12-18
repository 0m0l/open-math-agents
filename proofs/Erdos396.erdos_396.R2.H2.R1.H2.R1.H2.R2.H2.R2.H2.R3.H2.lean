import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R3
import Mathlib

theorem aux (p : ℕ) (hp : 0 < p) : ∀ j c : ℕ, (∀ r, 2 * ((c / p ^ r) % p) < p) → 2 * (c % p ^ j) < p ^ j := by
  intro j
  induction j with
  | zero => intro c _; rw [pow_zero, Nat.mod_one]; omega
  | succ j ih =>
    intro c h
    have h1 : ∀ r, 2 * ((c / p / p ^ r) % p) < p := by
      intro r
      have e : c / p / p ^ r = c / p ^ (r + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
      rw [e]
      exact h (r + 1)
    have h2 := ih (c / p) h1
    have h3 := h 0
    simp only [pow_zero, Nat.div_one] at h3
    rw [pow_succ, mul_comm (p ^ j) p, Nat.mod_mul]
    have h4 : p * (2 * (c / p % p ^ j) + 1) ≤ p * p ^ j := Nat.mul_le_mul_left _ (by omega)
    nlinarith

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R3.H2 := by
  intro p c hp ⟨j, hj, hle⟩
  by_contra hcon
  have := aux p hp.pos j c (fun r => by have := not_exists.mp hcon r; omega)
  omega
