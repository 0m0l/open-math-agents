import OMAReductions.R_oeis_a303393_R1_H2_R1

/- Zhi-Wei Sun's A303393. The reduction and original proof of this step
landed in #176428. Write the larger coordinate as u + 2r + 1. The two
triangular indices are then r and u + r. -/

theorem OMA.solution : OMA.R_oeis_a303393_R1_H2_R1.H1 := by
  rintro m ⟨u, v, h⟩
  wlog huv : u ≤ v generalizing u v
  · exact this v u (h.trans (Nat.add_comm _ _)) (by omega)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
  rcases Nat.even_or_odd d with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have : 4*m+1 = 2*(u^2+2*u*r+2*r^2) := by rw [h]; ring
    omega
  · refine ⟨r, u+r, ?_⟩
    have h₁ := Nat.div_mul_cancel (Nat.two_dvd_mul_add_one r)
    have h₂ := Nat.div_mul_cancel (Nat.two_dvd_mul_add_one (u+r))
    nlinarith
