import OMAReductions.R_WallSunSun_infinite_isWallSunSunPrime_R1_H1_R1

theorem OMA.solution :
    OMA.R_WallSunSun_infinite_isWallSunSunPrime_R1_H1_R1.H1 := by
  intro hcore B
  obtain ⟨n, hnB, hn2, p, hnp, hp, hdiv⟩ := hcore B
  refine ⟨n, hnB, p, hnp, hp, ?_⟩
  have heven : 2 ∣ n.factorial := Nat.dvd_factorial (by norm_num) hn2
  set m : ℕ := n.factorial / 2
  have hm_pos : 1 ≤ m := by
    have h2le : 2 ≤ n.factorial := Nat.le_of_dvd (Nat.factorial_pos n) heven
    omega
  have h2m : n.factorial = 2 * m := (Nat.mul_div_cancel' heven).symm
  have hfib_double : Nat.fib (2 * m) = Nat.fib m * (Nat.fib (m - 1) + Nat.fib (m + 1)) := by
    have h1 : 2 * m = (m - 1) + m + 1 := by omega
    rw [h1, Nat.fib_add (m - 1) m]
    have h2 : m - 1 + 1 = m := by omega
    rw [h2]
    ring
  rw [h2m, hfib_double]
  rcases hdiv with h1 | h2
  · exact dvd_mul_of_dvd_left h1 _
  · exact dvd_mul_of_dvd_right h2 _
