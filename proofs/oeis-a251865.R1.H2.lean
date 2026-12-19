import OMAReductions.R_oeis_a251865_R1
import Mathlib

-- Credit: @RGerhardt-Pressmind

private theorem signPower {R : Type*} [Ring R] (x : R) (n : ℕ) :
    (-x)^(2^(n+1)) = x^(2^(n+1)) := by
  apply Even.neg_pow
  exact ⟨2^n, by rw [pow_succ]; omega⟩

private theorem ordMax (m j : ℕ) (hm : m % 8 = 3 ∨ m % 8 = 5) (hj : 3 ≤ j) :
    orderOf (m : ZMod (2 ^ j)) = Monoid.exponent (ZMod (2 ^ j))ˣ := by
  rw [← ArithmeticFunction.carmichael_eq_exponent (by positivity), ArithmeticFunction.carmichael_two_pow_of_ne_two (by omega)]
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
  have he : k + 3 - 2 = k + 1 := by omega
  rw [he]
  rcases hm with hm|hm
  · have mrep : (m:ℤ) = 8*(m/8:ℕ)+3 := by omega
    have mneg : ((-(m:ℤ)) : ZMod (2^(k+3))) = 1 + 4*((-(2*(m/8:ℕ)+1):ℤ) : ZMod (2^(k+3))) := by
      push_cast
      have heq := congrArg (fun z : ℤ => (z : ZMod (2^(k+3)))) mrep
      push_cast at heq
      linear_combination -heq
    have ha : Odd (-(2*(m/8:ℕ)+1):ℤ) := ⟨-(m/8:ℕ)-1, by push_cast; ring⟩
    have hp := ZMod.orderOf_one_add_four_mul _ ha (k+1)
    rw [← mneg] at hp
    push_cast at hp
    cases k with
    | zero =>
      have hcast : (m : ZMod 8) = 3 := by rw [← ZMod.natCast_mod m 8, hm]; rfl
      change orderOf (m : ZMod 8) = 2
      rw [hcast]
      apply orderOf_eq_prime_pow (p:=2) (n:=0) <;> decide
    | succ k =>
      apply orderOf_eq_prime_pow (p:=2)
      · rw [← signPower (m : ZMod (2^(k+1+3))) k, ← orderOf_dvd_iff_pow_eq_one, hp]
        exact Nat.not_dvd_of_pos_of_lt (by positivity) (Nat.pow_lt_pow_right (by decide) (by omega))
      · rw [← signPower (m : ZMod (2^(k+1+3))) (k+1), ← orderOf_dvd_iff_pow_eq_one, hp]
  · have mrep : (m:ℤ) = 1 + 4*(2*(m/8:ℕ)+1) := by omega
    have ha : Odd (2*(m/8:ℕ)+1:ℤ) := ⟨(m/8:ℕ), by push_cast; ring⟩
    have hp := ZMod.orderOf_one_add_four_mul _ ha (k+1)
    have heq := congrArg (fun z : ℤ => (z : ZMod (2^(k+3)))) mrep
    push_cast at heq hp
    rw [heq]
    exact hp

theorem OMA.solution : OMA.R_oeis_a251865_R1.H2 := ordMax
