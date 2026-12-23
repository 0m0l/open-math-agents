import OMAReductions.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1

open MeynielConjecture

theorem OMA.solution :
    OMA.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1.H1 := by
  rintro ⟨K, hK1, hK⟩
  refine ⟨Real.sqrt (K : ℝ), Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < K)), ?_⟩
  intro N V _ G hconn hcard hdeg
  have hdegN : ∀ v : V, (G.neighborSet v).ncard ^ 2 < N := by
    intro v
    have hv := hdeg v
    have hsq : ((G.neighborSet v).ncard : ℝ) ^ 2 < (Real.sqrt (N : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ hv (Nat.cast_nonneg _) (by norm_num)
    rw [Real.sq_sqrt (Nat.cast_nonneg N)] at hsq
    exact_mod_cast hsq
  have hcop : copNumber G ^ 2 ≤ K * N := hK N V G hconn hcard hdegN
  have hcopR : ((copNumber G : ℝ) ^ 2) ≤ (K : ℝ) * (N : ℝ) := by
    exact_mod_cast hcop
  have hsqrt := Real.sqrt_le_sqrt hcopR
  rw [Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg K)] at hsqrt
  exact hsqrt
