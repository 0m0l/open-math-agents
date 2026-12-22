import OMAReductions.R_mo_76372_R1

/- Credit: @bigdegenenergy for the reduction to the two-prime case. -/

theorem OMA.solution : OMA.R_mo_76372_R1.H1 := by
  intro p q hp hq hpq r hratio
  rw [Rat.cast_def] at hratio
  have hd : 0 < (r.den : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero r.den_nz
  have hpos : 0 < (r.num : ℝ) / (r.den : ℝ) :=
    hratio ▸ div_pos hp.log_pos hq.log_pos
  have hn : 0 ≤ r.num := by
    exact_mod_cast ((div_pos_iff_of_pos_right hd).mp hpos).le
  have hncast : (r.num.toNat : ℝ) = (r.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hn
  have hlogs : (r.den : ℝ) * Real.log p = (r.num.toNat : ℝ) * Real.log q := by
    rw [hncast, mul_comm (r.den : ℝ)]
    exact (div_eq_div_iff hq.log_ne_zero hd.ne').mp hratio
  have hpowers : (p : ℝ) ^ r.den = (q : ℝ) ^ r.num.toNat := by
    apply Real.log_injOn_pos
    · change 0 < (p : ℝ) ^ r.den
      exact pow_pos (by exact_mod_cast hp.pos) _
    · change 0 < (q : ℝ) ^ r.num.toNat
      exact pow_pos (by exact_mod_cast hq.pos) _
    · simpa only [Real.log_pow] using hlogs
  have hpowers_nat : p ^ r.den = q ^ r.num.toNat := by
    exact_mod_cast hpowers
  have hdiv : p ∣ p ^ r.den := by
    obtain ⟨d, hd'⟩ := Nat.exists_eq_succ_of_ne_zero r.den_nz
    rw [hd', pow_succ]
    exact dvd_mul_left _ _
  rw [hpowers_nat] at hdiv
  exact hpq (Nat.prime_eq_prime_of_dvd_pow hp hq hdiv)
