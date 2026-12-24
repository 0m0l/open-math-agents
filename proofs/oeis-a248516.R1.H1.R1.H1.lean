import OMAReductions.R_oeis_a248516_R1_H1_R1

private lemma cassini_shift (k : ℕ) :
    (Nat.fib (2 * k + 2)) ^ 2 + 1 = Nat.fib (2 * k + 1) * Nat.fib (2 * k + 3) := by
  induction k with
  | zero =>
    have h1 : Nat.fib 1 = 1 := Nat.fib_one
    have h2 : Nat.fib 2 = 1 := by
      rw [show (2 : ℕ) = 0 + 2 from rfl, Nat.fib_add_two, Nat.fib_zero, Nat.fib_one]
    have h3 : Nat.fib 3 = 2 := by
      rw [show (3 : ℕ) = 1 + 2 from rfl, Nat.fib_add_two, h1, h2]
    norm_num [h1, h2, h3]
  | succ m ih =>
    have h3 : Nat.fib (2 * m + 3) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := by
      rw [show 2 * m + 3 = (2 * m + 1) + 2 by omega, Nat.fib_add_two]
    have h4 : Nat.fib (2 * m + 4) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) := by
      rw [show 2 * m + 4 = (2 * m + 2) + 2 by omega, Nat.fib_add_two]
    have h5 : Nat.fib (2 * m + 5) = Nat.fib (2 * m + 3) + Nat.fib (2 * m + 4) := by
      rw [show 2 * m + 5 = (2 * m + 3) + 2 by omega, Nat.fib_add_two]
    have e1 : 2 * (m + 1) + 2 = 2 * m + 4 := by omega
    have e2 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
    have e3 : 2 * (m + 1) + 3 = 2 * m + 5 := by omega
    rw [e1, e2, e3, h5, h4, h3]
    calc
      (Nat.fib (2 * m + 2) + (Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2))) ^ 2 + 1
          = Nat.fib (2 * m + 1) ^ 2 + 4 * Nat.fib (2 * m + 1) * Nat.fib (2 * m + 2)
              + 3 * Nat.fib (2 * m + 2) ^ 2 + (Nat.fib (2 * m + 2) ^ 2 + 1) := by ring
      _ = Nat.fib (2 * m + 1) ^ 2 + 4 * Nat.fib (2 * m + 1) * Nat.fib (2 * m + 2)
              + 3 * Nat.fib (2 * m + 2) ^ 2
              + Nat.fib (2 * m + 1) * (Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2)) := by
            rw [ih, h3]
      _ = (Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2)) *
              ((Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2)) +
                (Nat.fib (2 * m + 2) + (Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2)))) := by ring

private lemma cassini_even_sq_add_one (k : ℕ) (hk : 1 ≤ k) :
    (Nat.fib (2 * k)) ^ 2 + 1 = Nat.fib (2 * k - 1) * Nat.fib (2 * k + 1) := by
  cases k with
  | zero => omega
  | succ m =>
    have h1 : 2 * (m + 1) = 2 * m + 2 := by omega
    have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have h3 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
    rw [h2, h3, h1]
    exact cassini_shift m

private lemma fib_even_lt_fib_odd (k : ℕ) (hk : 1 ≤ k) :
    Nat.fib (2 * k) < Nat.fib (2 * k + 1) := by
  cases k with
  | zero => omega
  | succ m =>
    have hpos : 0 < Nat.fib (2 * m + 1) := Nat.fib_pos.mpr (by omega)
    have hrec : Nat.fib (2 * (m + 1) + 1) = Nat.fib (2 * m + 1) + Nat.fib (2 * (m + 1)) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
          show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.fib_add_two]
    omega

theorem OMA.solution : OMA.R_oeis_a248516_R1_H1_R1.H1 := by
  intro k hk _
  refine ⟨Nat.fib (2 * k), fib_even_lt_fib_odd k (by omega), ?_⟩
  refine ⟨Nat.fib (2 * k - 1), ?_⟩
  rw [cassini_even_sq_add_one k (by omega), mul_comm]
