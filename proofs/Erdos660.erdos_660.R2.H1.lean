import OMAReductions.R_Erdos660_erdos_660_R2

open Filter
open scoped EuclideanGeometry

theorem OMA.solution :
    OMA.R_Erdos660_erdos_660_R2.H1 := by
  intro hcore ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1_lt : 1 / ((k : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hk1_pos]
    have h1 := (div_lt_iff₀ hε).mp hk
    linarith
  filter_upwards [hcore k] with n hn P hP hpoly
  have hnat : (k : ℝ) * (n : ℝ) ≤ 2 * ((k : ℝ) + 1) * (distinctDistances P : ℝ) := by
    exact_mod_cast hn P hP hpoly
  have hle : (1 - ε) * ((n : ℝ) / 2) ≤ (k : ℝ) / ((k : ℝ) + 1) * ((n : ℝ) / 2) := by
    have hcoef : 1 - ε ≤ (k : ℝ) / ((k : ℝ) + 1) := by
      have hEq : (k : ℝ) / ((k : ℝ) + 1) = 1 - 1 / ((k : ℝ) + 1) := by
        field_simp [hk1_pos.ne']
        ring
      linarith
    exact mul_le_mul_of_nonneg_right hcoef (by positivity)
  have hdiv : (k : ℝ) / ((k : ℝ) + 1) * ((n : ℝ) / 2) ≤ (distinctDistances P : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hnat (by positivity : (0 : ℝ) ≤ 2 * ((k : ℝ) + 1))
    have hL : (k : ℝ) * (n : ℝ) / (2 * ((k : ℝ) + 1)) = (k : ℝ) / ((k : ℝ) + 1) * ((n : ℝ) / 2) := by
      field_simp [hk1_pos.ne']
    have hR : 2 * ((k : ℝ) + 1) * (distinctDistances P : ℝ) / (2 * ((k : ℝ) + 1)) =
        (distinctDistances P : ℝ) := by
      field_simp [hk1_pos.ne']
    linarith
  exact le_trans hle hdiv
