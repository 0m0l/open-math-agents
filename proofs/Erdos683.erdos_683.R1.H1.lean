import OMAReductions.R_Erdos683_erdos_683_R1

-- Credit: @Oceanswave
/-! Shorter proof: bridge from the pure-natural prime-factor core, via the minimal prime factor when k = 1. -/

open scoped Classical

theorem OMA.solution : OMA.R_Erdos683_erdos_683_R1.H1 := by
  rintro ⟨m, hm, h2⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨1 / m, by positivity, ?_⟩
  rintro n k ⟨hk, hkn⟩
  have hP {p : ℕ} (hp : p.Prime) (hd : p ∣ n.choose k) : (p : ℝ) ≤ Erdos683.P n k :=
    mod_cast Finset.le_sup (f := id)
      (Nat.mem_primeFactors.2 ⟨hp, hd, (Nat.choose_pos (by omega)).ne'⟩)
  by_cases hk1 : k = 1
  · subst hk1
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have := (show (1 : ℝ) ≤ n.minFac by exact_mod_cast hp.one_lt.le).trans (hP hp (by simpa using n.minFac_dvd))
    exact (min_le_right _ _).trans (by simpa using this)
  obtain ⟨p, hp, hd, hl | hpow⟩ := h2 n k (by omega) (by omega)
  · exact (min_le_left _ _).trans ((Nat.cast_le.2 hl).trans (hP hp hd))
  · refine (min_le_right _ _).trans ((le_of_pow_le_pow_left₀ (n := m) (by omega) (by positivity) ?_).trans (hP hp hd))
    rw [← Real.rpow_natCast, ← Real.rpow_mul k.cast_nonneg, show (1 + 1 / (m : ℝ)) * m = (m + 1 : ℕ) by
      push_cast; field_simp, Real.rpow_natCast]
    exact_mod_cast hpow
