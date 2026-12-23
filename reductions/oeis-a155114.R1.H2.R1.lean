import OMAReductions.R_oeis_a155114_R1

-- Reduction oeis-a155114.R1.H2.R1 of step oeis-a155114.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a155114_R1_H2_R1

/-- Half-scale prime remainders for odd targets `2 * m + 1`. -/
def H1 : Prop :=
  ∀ m : ℕ, 150 ≤ m →
    ∃ k j : ℕ, 0 < k ∧ 0 < j ∧
      (2 * (m - (Nat.fib (3 * k) / 2 + Nat.fib j)) + 1).Prime

/-- Half-scale prime remainders for even targets `2 * m + 2`. -/
def H2 : Prop :=
  ∀ m : ℕ, 150 ≤ m →
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧
      (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime

private theorem fib_mod_two_period (k r : ℕ) :
    Nat.fib (3 * k + r) % 2 = Nat.fib r % 2 := by
  have step (t : ℕ) : Nat.fib (t + 3) % 2 = Nat.fib t % 2 := by
    have h₁ : Nat.fib (t + 3) = Nat.fib (t + 1) + Nat.fib (t + 2) :=
      Nat.fib_add_two (n := t + 1)
    have h₂ : Nat.fib (t + 2) = Nat.fib t + Nat.fib (t + 1) := Nat.fib_add_two
    omega
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 3 * (k + 1) + r = (3 * k + r) + 3 by omega, step, ih]

private theorem lift_prime_remainder {n m i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hn : n = 2 * m + 1 + Nat.fib i % 2)
    (hp : (2 * (m - (Nat.fib i / 2 + Nat.fib j)) + 1).Prime) :
    ∃ p i j : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ i ∧ 1 ≤ j ∧
      n = p + Nat.fib i + 2 * Nat.fib j := by
  let d := m - (Nat.fib i / 2 + Nat.fib j)
  change (2 * d + 1).Prime at hp
  have hd : d ≠ 0 := by
    intro h
    exact hp.ne_one (by simp [h])
  refine ⟨2 * d + 1, i, j, hp, ⟨d, rfl⟩, hi, hj, ?_⟩
  dsimp [d] at hd ⊢
  omega

theorem main : H1 → H2 → OMA.R_oeis_a155114_R1.H2 := by
  intro h₁ h₂ n hn _
  by_cases he : n % 2 = 0
  · obtain ⟨k, j, r, hj, hp⟩ := h₂ (n / 2 - 1) (by omega)
    have hr : Nat.fib ((r : ℕ) + 1) % 2 = 1 := by
      have hrlt := r.isLt
      rcases (show (r : ℕ) = 0 ∨ (r : ℕ) = 1 by omega) with h | h <;>
        simp [h]
    have hpar : Nat.fib (3 * k + (r : ℕ) + 1) % 2 = 1 := by
      rw [Nat.add_assoc, fib_mod_two_period, hr]
    exact lift_prime_remainder (by omega) hj (by omega) hp
  · obtain ⟨k, j, hk, hj, hp⟩ := h₁ (n / 2) (by omega)
    have hpar : Nat.fib (3 * k) % 2 = 0 := by
      simpa using fib_mod_two_period k 0
    exact lift_prime_remainder (by omega) hj (by omega) hp

end OMA.R_oeis_a155114_R1_H2_R1
