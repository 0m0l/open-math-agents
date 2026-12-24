import OMAReductions.R_Exponentials_four_exponentials_conjecture_R1_H2_R1

-- Step Exponentials.four_exponentials_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction Exponentials.four_exponentials_conjecture.R1.H2.R1
-- Credit: @csjune

theorem OMA.solution : OMA.R_Exponentials_four_exponentials_conjecture_R1_H2_R1.H1 := by
  intro w α hw hα ⟨n, hn, hwn⟩ m hm hmw
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hwn hmw
  rcases hwn with ⟨k₁, hk₁⟩
  rcases hmw with ⟨k₂, hk₂⟩
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hk₁0 : (k₁ : ℂ) ≠ 0 := by
    intro hk0
    rw [hk0, zero_mul] at hk₁
    exact mul_ne_zero hn0 hw hk₁
  have hmk0 : (m : ℂ) * (k₁ : ℂ) ≠ 0 := mul_ne_zero hm0 hk₁0
  have h_eq : (α * ((m : ℂ) * (k₁ : ℂ))) * (2 * ↑Real.pi * Complex.I) =
      ((n : ℂ) * (k₂ : ℂ)) * (2 * ↑Real.pi * Complex.I) := by
    calc (α * ((m : ℂ) * (k₁ : ℂ))) * (2 * ↑Real.pi * Complex.I)
        = α * (m : ℂ) * ((k₁ : ℂ) * (2 * ↑Real.pi * Complex.I)) := by ring
      _ = α * (m : ℂ) * ((n : ℂ) * w) := by rw [← hk₁]
      _ = (n : ℂ) * ((m : ℂ) * (α * w)) := by ring
      _ = (n : ℂ) * ((k₂ : ℂ) * (2 * ↑Real.pi * Complex.I)) := by rw [hk₂]
      _ = ((n : ℂ) * (k₂ : ℂ)) * (2 * ↑Real.pi * Complex.I) := by ring
  have h_eq2 : α * ((m : ℂ) * (k₁ : ℂ)) = (n : ℂ) * (k₂ : ℂ) :=
    mul_right_cancel₀ h2piI h_eq
  apply hα (((n : ℚ) * (k₂ : ℚ)) / ((m : ℚ) * (k₁ : ℚ)))
  push_cast
  exact (eq_div_iff hmk0).mpr h_eq2
