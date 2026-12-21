import OMAReductions.R_Erdos686_erdos_686_variants_twenty_five_R1_H2_R1

-- Step Erdos686.erdos_686.variants.twenty_five.R1.H2.R1.H2: choose n (k+1) * (k+1) = choose n k * (n-k); multiply the two strict bounds, and use Pascal for monotonicity.

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_twenty_five_R1_H2_R1.H2 := by
  intro k a b M hka hab h1 h2
  have e1 := Nat.choose_succ_right_eq a k
  have e2 := Nat.choose_succ_right_eq b k
  constructor
  · have hmono : a.choose (k + 1) ≤ (b - 1).choose (k + 1) := Nat.choose_le_choose _ (by omega)
    have hpos : 0 < (b - 1).choose k := Nat.choose_pos (by omega)
    have hp : b.choose (k + 1) = (b - 1).choose k + (b - 1).choose (k + 1) := by
      have := Nat.choose_succ_succ (b - 1) k
      rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show b - 1 + 1 = b by omega] at this
      exact this
    omega
  · have hlt : b.choose k * (b - k) < (M * a.choose k) * (M * (a - k)) := Nat.mul_lt_mul'' h2 h1
    have : b.choose (k + 1) * (k + 1) < M ^ 2 * a.choose (k + 1) * (k + 1) := by
      calc b.choose (k + 1) * (k + 1) = b.choose k * (b - k) := e2
        _ < (M * a.choose k) * (M * (a - k)) := hlt
        _ = M ^ 2 * (a.choose k * (a - k)) := by ring
        _ = M ^ 2 * (a.choose (k + 1) * (k + 1)) := by rw [e1]
        _ = M ^ 2 * a.choose (k + 1) * (k + 1) := by ring
    exact Nat.lt_of_mul_lt_mul_right this
