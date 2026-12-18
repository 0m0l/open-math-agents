import OMAStatements.S_oeis_a226838
open OMA.S_oeis_a226838 Nat

-- For k = m+2: k^m * 3! divides (m*k)! * 3! (via Nat.uniformBell_mul_eq), and (n+1-k^2)! * (m*k)! * 3! divides n!.
theorem key (m n : ℕ) (h : (m+1+1)^2 ≤ n+1) : 6 ∣ n ! / ((n+1-(m+1+1)^2)! * (m+1+1)^(m+1+1-2)) := by
  apply Nat.dvd_div_of_mul_dvd
  have : (m+1+1)^2 = m*(m+1+1)+2*m+4 := by ring
  calc _ ∣ (n+1-(m+1+1)^2)! * ((m*(m+1+1))! * 3 !) := by
          rw [mul_assoc]
          exact mul_dvd_mul_left _ (mul_dvd_mul ((pow_dvd_pow_of_dvd (dvd_factorial (by omega) le_rfl) m).trans ⟨m ! * uniformBell m (m+1+1), by rw [← uniformBell_mul_eq m (by omega : m+1+1 ≠ 0)]; ring⟩) (dvd_refl _))
    _ ∣ _ := mul_dvd_mul_left _ (factorial_mul_factorial_dvd_factorial_add _ _)
    _ ∣ _ := factorial_mul_factorial_dvd_factorial_add _ _
    _ ∣ _ := factorial_dvd_factorial (by omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a226838.main := by
  intro n
  induction n with
  | zero => rw [a]
  | succ n ih =>
    rw [a, Fin.sum_univ_succ]
    refine ((Nat.modEq_zero_iff_dvd.2 (Finset.dvd_sum fun i _ => ?_)).add_left _).trans ?_
    · split_ifs with h
      exacts [(key _ _ h).mul_right _, dvd_zero _]
    simpa [Nat.div_self (factorial_pos n)] using ih
