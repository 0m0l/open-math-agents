import OMAReductions.R_OeisA51903_conjecture1_R1

theorem OMA.solution : OMA.R_OeisA51903_conjecture1_R1.H1 := fun n hn h => by
  obtain ⟨p, _ | k, hp, he, hd⟩ := OMA.R_OeisA51903_conjecture1_R1.attains hn
  · exact he
  have := Nat.totient_dvd_of_dvd hd
  rw [Nat.totient_prime_pow_succ hp] at this
  have := Nat.dvd_sub ((dvd_pow_self p (by omega)).trans hd) (((dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _).trans this).trans h)
  rw [show n - (n - 1) = 1 by omega] at this
  exact absurd (Nat.le_of_dvd one_pos this) (by have := hp.two_le; omega)
