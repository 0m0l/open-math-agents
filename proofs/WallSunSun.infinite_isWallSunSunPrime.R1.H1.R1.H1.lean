import OMAReductions.R_WallSunSun_infinite_isWallSunSunPrime_R1_H1_R1

theorem OMA.solution : OMA.R_WallSunSun_infinite_isWallSunSunPrime_R1_H1_R1.H1 := by
  intro h B
  obtain ⟨n, hBn, h2n, p, hnp, hp, hd⟩ := h B
  refine ⟨n, hBn, p, hnp, hp, ?_⟩
  obtain ⟨m, hm⟩ : 2 ∣ n.factorial := Nat.dvd_factorial (by norm_num) h2n
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by
    have := Nat.factorial_pos n
    omega⟩
  have hhalf : n.factorial / 2 = k + 1 := by omega
  have hfib : Nat.fib n.factorial = Nat.fib (k + 1) * (Nat.fib k + Nat.fib (k + 1 + 1)) := by
    rw [hm, show 2 * (k + 1) = k + 1 + k + 1 by ring, Nat.fib_add (k + 1) k]
    ring
  rw [hhalf, Nat.add_sub_cancel] at hd
  rw [hfib]
  rcases hd with hd | hd
  · exact Dvd.dvd.mul_right hd _
  · exact Dvd.dvd.mul_left hd _
