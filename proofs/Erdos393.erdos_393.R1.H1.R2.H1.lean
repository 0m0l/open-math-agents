import OMAReductions.R_Erdos393_erdos_393_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos393_erdos_393_R1_H1_R2.H1 := by
  intro m a hm h
  obtain ⟨g, u, v, hg, huv, rfl, rfl⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left a hm)
  rw [mul_pow, ← add_mul, mul_mul_mul_comm v g (v + u) g, ← sq] at h
  have hd : u ^ 2 ∣ v * (v + u) := by
    exact (mul_dvd_mul_iff_right (by positivity : g ^ 2 ≠ 0)).mp h
  have hu : u = 1 :=
    (huv.mul_right (Nat.coprime_add_self_right.mpr huv)).eq_one_of_dvd
      ((dvd_pow_self u (by decide : 2 ≠ 0)).trans hd)
  simp [hu]
