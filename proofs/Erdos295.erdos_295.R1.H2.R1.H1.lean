import OMAReductions.R_Erdos295_erdos_295_R1_H2_R1
-- Step Erdos295.erdos_295.R1.H2.R1.H1: hypothesis H1 of reduction Erdos295.erdos_295.R1.H2.R1
-- Credit: @lennyRug

theorem OMA.solution : OMA.R_Erdos295_erdos_295_R1_H2_R1.H1 := by
  intro r
  dsimp only
  intro hr d hd hdv hdvd hu
  have hcop : Nat.Coprime r.num.natAbs r.den := r.reduced
  have hnum : 0 < r.num := Rat.num_pos.mpr hr
  obtain ⟨q, hq⟩ := hu
  have hcd : Nat.Coprime r.num.natAbs d :=
    Nat.Coprime.coprime_dvd_right hdvd (hcop.pow_right 2)
  have hdq : d ∣ q * r.den := by
    apply hcd.symm.dvd_of_dvd_mul_left
    have e : r.num.natAbs * (q * r.den) = r.den ^ 2 + d * r.den := by
      calc r.num.natAbs * (q * r.den) = (r.num.natAbs * q) * r.den := by ring
        _ = (r.den + d) * r.den := by rw [← hq]
        _ = r.den ^ 2 + d * r.den := by ring
    rw [e]
    exact dvd_add hdvd (dvd_mul_right d _)
  obtain ⟨z, hz⟩ := hdq
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h
      rw [Nat.mul_zero] at hq
      omega
    · exact h
  have hqz : q < z := by
    by_contra hle
    have h1 : z ≤ q := by omega
    have h2 : d * z ≤ d * q := Nat.mul_le_mul_left d h1
    have h3 : q * d < q * r.den := Nat.mul_lt_mul_of_pos_left hdv hq0
    nlinarith
  refine ⟨q, z, hq0, hqz, hq.symm, ?_⟩
  have hu' : ((r.num.natAbs : ℕ) : ℚ) = (r.num : ℚ) := by
    have h0 : ((r.num.natAbs : ℕ) : ℤ) = r.num := Int.natAbs_of_nonneg hnum.le
    rw [← Int.cast_natCast, h0]
  have key : r = ((r.num.natAbs : ℕ) : ℚ) / (r.den : ℚ) := by
    rw [hu', Rat.num_div_den]
  have hv0 : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have hq0' : (q : ℚ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hz0' : (z : ℚ) ≠ 0 := by
    have : 0 < z := by omega
    exact_mod_cast this.ne'
  have hq' : (r.den : ℚ) + d = (r.num.natAbs : ℚ) * q := by exact_mod_cast hq
  have hz' : (q : ℚ) * r.den = d * z := by exact_mod_cast hz
  have fin : ((r.num.natAbs : ℕ) : ℚ) / (r.den : ℚ) = 1 / (q : ℚ) + 1 / (z : ℚ) := by
    rw [div_add_div _ _ hq0' hz0', div_eq_div_iff hv0 (mul_ne_zero hq0' hz0')]
    linear_combination (-(z : ℚ)) * hq' - hz'
  exact key.trans fin
