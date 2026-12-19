import OMAReductions.R_Erdos389_erdos_389_R1_H1_R2_H3_R1
import Mathlib
-- Step Erdos389.erdos_389.R1.H1.R2.H3.R1.H2
-- Credit: @lennyRug

theorem prodfac (c : ℕ) : ∀ b : ℕ, c.factorial * ∏ i ∈ Finset.range b, (c + 1 + i) = (c + b).factorial
  | 0 => by simp
  | b + 1 => by
    rw [Finset.prod_range_succ, ← mul_assoc, prodfac c b, ← add_assoc, Nat.factorial_succ]
    ring

theorem key (x y z w cb D A B k : ℕ) (hw : 0 < w) (hx : 0 < x) (hy : 0 < y)
    (F1 : z * D = w) (F2 : cb * y * y = w) (F3 : x * A = y) (F4 : y * B = z)
    (hk : x * cb = D * k) : B = A * k := by
  have hM : 0 < w * x * y := by positivity
  apply Nat.eq_of_mul_eq_mul_left hM
  calc w * x * y * B = w * x * (y * B) := by ring
    _ = w * x * z := by rw [F4]
    _ = (cb * y * y) * x * z := by rw [F2]
    _ = (x * cb) * y * y * z := by ring
    _ = (D * k) * y * y * z := by rw [hk]
    _ = (z * D) * y * y * k := by ring
    _ = w * y * y * k := by rw [F1]
    _ = w * (x * A) * y * k := by rw [F3]
    _ = w * x * y * (A * k) := by ring

theorem OMA.solution : OMA.R_Erdos389_erdos_389_R1_H1_R2_H3_R1.H2 := by
  show ∀ a b : ℕ, 10 ≤ a → 1 ≤ b →
    Nat.descFactorial (2 * (a + b - 1)) (a - 1) ∣
      Nat.factorial (a - 1) * Nat.centralBinom (a + b - 1) →
    ∏ i ∈ Finset.range b, (a + i) ∣ ∏ i ∈ Finset.range b, (a + b + i)
  intro a b ha hb hdvd
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  obtain ⟨k, hk⟩ := hdvd
  have e1 : c + 1 + b - 1 = c + b := by omega
  have e2 : c + 1 - 1 = c := by omega
  rw [e1, e2] at hk
  refine ⟨k, ?_⟩
  have F1 : (c + b + b).factorial * Nat.descFactorial (2 * (c + b)) c = (2 * (c + b)).factorial := by
    have := Nat.factorial_mul_descFactorial (show c ≤ 2 * (c + b) by omega)
    rwa [show 2 * (c + b) - c = c + b + b by omega] at this
  have F2 : Nat.centralBinom (c + b) * (c + b).factorial * (c + b).factorial = (2 * (c + b)).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show c + b ≤ 2 * (c + b) by omega)
    rwa [show 2 * (c + b) - (c + b) = c + b by omega, ← Nat.centralBinom_eq_two_mul_choose] at this
  have F3 := prodfac c b
  have F4 : (c + b).factorial * ∏ i ∈ Finset.range b, (c + 1 + b + i) = (c + b + b).factorial := by
    have := prodfac (c + b) b
    rw [← this]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by ring
  exact key _ _ _ _ _ _ _ _ k (Nat.factorial_pos _) (Nat.factorial_pos _) (Nat.factorial_pos _)
    F1 F2 F3 F4 hk
