import OMAStatements.S_oeis_a226890

open OMA.S_oeis_a226890 Nat

theorem P (c : ℕ) : ∀ j, (c + 1) ^ j * j ! ∣ (j * (c + 1))!
  | 0 => by simp
  | j + 1 => by
    rw [show (j + 1) * (c + 1) = j * (c + 1) + c + 1 by ring, factorial_succ, factorial_succ, pow_succ,
      show (c + 1) ^ j * (c + 1) * ((j + 1) * j !) = (j * (c + 1) + c + 1) * ((c + 1) ^ j * j !) by ring]
    exact mul_dvd_mul_left _ ((P c j).trans (factorial_dvd_factorial (by omega)))

theorem T {n m : ℕ} (h : (m + 1 + 1) ^ 2 ≤ n + 1) :
    30 ∣ sigmaSelf (m + 1 + 1) * (n ! / ((n + 1 - (m + 1 + 1) ^ 2)! * (m + 1 + 1) ^ m)) := by
  have D : ∀ M, (m + 1 + 1) ^ m * M ∣ ((m + 1 + 1) ^ 2 - 1)! →
      M ∣ n ! / ((n + 1 - (m + 1 + 1) ^ 2)! * (m + 1 + 1) ^ m) := by
    intro M hM
    have : 0 < (m + 1 + 1) ^ 2 := by positivity
    have hf := factorial_mul_descFactorial (show (m + 1 + 1) ^ 2 - 1 ≤ n by omega)
    rw [show n - ((m + 1 + 1) ^ 2 - 1) = n + 1 - (m + 1 + 1) ^ 2 by omega] at hf
    apply dvd_div_of_mul_dvd
    rw [← hf, mul_assoc]
    exact mul_dvd_mul_left _ (hM.trans (factorial_dvd_descFactorial _ _))
  have Q : (m + 1 + 1) ^ m * (m + 1 + 1)! ∣ ((m + 1 + 1) ^ 2 - 1)! :=
    (dvd_of_eq (by rw [factorial_succ (m + 1), pow_succ]; ring)).trans
      ((P (m + 1) (m + 1)).trans (factorial_dvd_factorial (by
        have : (m + 1) * (m + 1 + 1) + m + 1 + 1 = (m + 1 + 1) ^ 2 := by ring
        omega)))
  rcases m with _ | _ | _ | m
  · rw [show 30 = 5 * 6 from rfl]
    exact mul_dvd_mul (by decide) (D 6 (by decide))
  · exact dvd_mul_of_dvd_right (D 30 (by decide)) _
  · exact dvd_mul_of_dvd_right (D 30 (by decide)) _
  · exact dvd_mul_of_dvd_right (D 30 ((mul_dvd_mul_left _
      ((show 30 ∣ (5)! by decide).trans (factorial_dvd_factorial (by omega)))).trans Q)) _

theorem OMA.solution : type_of% @OMA.S_oeis_a226890.main := by
  intro n
  induction n with
  | zero => rw [a]
  | succ n ih =>
    refine Nat.ModEq.trans ?_ ih
    rw [a, Fin.sum_univ_succ]
    refine (Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.2 (Finset.dvd_sum fun i _ => ?_))).trans ?_
    · split_ifs with h
      · exact dvd_mul_of_dvd_left (T (by simpa using h) |>.trans (by simp)) _
      · exact dvd_zero 30
    · simp [sigmaSelf, Nat.div_self (factorial_pos n), Nat.ModEq]
