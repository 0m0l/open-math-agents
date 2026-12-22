import OMAStatements.S_arxiv_2108_03188
import Mathlib

namespace OMA.P_arxiv_2108_03188

open PowerSeries Finset.HasAntidiagonal

theorem ode_zero {R : Type} [CommRing R] [Algebra ℚ R] (H M : PowerSeries R)
    (hD : derivative R H = H * M) (h0 : constantCoeff H = 0) : H = 0 := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simpa using h0
    · have h1 := congrArg (coeff n) hD
      rw [coeff_derivative, coeff_mul] at h1
      have hs : ∑ ij ∈ antidiagonal n, coeff ij.1 H * coeff ij.2 M = 0 := by
        apply Finset.sum_eq_zero
        intro ij hij
        have hle : ij.1 < n + 1 := by
          have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
          omega
        rw [ih ij.1 hle]
        simp
      rw [hs] at h1
      have hc : ((n : R) + 1) * algebraMap ℚ R (1 / ((n : ℚ) + 1)) = 1 := by
        have : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
        rw [this, ← map_mul, mul_one_div_cancel (by positivity), map_one]
      calc coeff (n + 1) H = coeff (n + 1) H * (((n : R) + 1) * algebraMap ℚ R (1 / ((n : ℚ) + 1))) := by
            rw [hc, mul_one]
        _ = (coeff (n + 1) H * ((n : R) + 1)) * algebraMap ℚ R (1 / ((n : ℚ) + 1)) := by ring
        _ = 0 := by rw [h1, zero_mul]
        _ = coeff (n + 1) (0 : PowerSeries R) := by simp

theorem constantCoeff_exp_subst {R : Type} [CommRing R] [Algebra ℚ R] (a : PowerSeries R)
    (ha : constantCoeff a = 0) :
    constantCoeff ((exp R).subst a : PowerSeries R) = 1 := by
  have h := constantCoeff_subst (R := R) (S := R) (HasSubst.of_constantCoeff_zero' ha) (exp R)
  have h2 : (finsum fun d => coeff d (exp R) • MvPowerSeries.constantCoeff (a ^ d)) = 1 := by
    rw [finsum_eq_single _ 0]
    · simp
    · intro d hd
      have : MvPowerSeries.constantCoeff (a ^ d) = 0 := by
        rw [map_pow]
        have : MvPowerSeries.constantCoeff a = 0 := ha
        rw [this, zero_pow hd]
      rw [this, smul_zero]
  exact h.trans h2

theorem derivative_exp_subst {R : Type} [CommRing R] [Algebra ℚ R] (a : PowerSeries R)
    (ha : constantCoeff a = 0) :
    derivative R ((exp R).subst a : PowerSeries R) =
      ((exp R).subst a : PowerSeries R) * derivative R a := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' ha), derivative_exp]

theorem exp_subst_add {R : Type} [CommRing R] [Algebra ℚ R] (a b : PowerSeries R)
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    ((exp R).subst (a + b) : PowerSeries R) =
      ((exp R).subst a : PowerSeries R) * ((exp R).subst b : PowerSeries R) := by
  have hab : constantCoeff (a + b) = 0 := by simp [ha, hb]
  rw [← sub_eq_zero]
  apply ode_zero _ (derivative R a + derivative R b)
  · rw [map_sub, Derivation.leibniz, derivative_exp_subst _ hab, derivative_exp_subst _ ha,
      derivative_exp_subst _ hb, map_add, smul_eq_mul, smul_eq_mul]
    ring
  · rw [map_sub, map_mul, constantCoeff_exp_subst _ hab, constantCoeff_exp_subst _ ha,
      constantCoeff_exp_subst _ hb]
    simp

theorem powerSumLog_add {R : Type} [CommRing R] [Algebra ℚ R] (p q : ℕ → R) (e : Bool) :
    OMA.S_arxiv_2108_03188.powerSumLog (p + q) e =
      OMA.S_arxiv_2108_03188.powerSumLog p e + OMA.S_arxiv_2108_03188.powerSumLog q e := by
  ext n
  rcases n with _ | n
  · simp [OMA.S_arxiv_2108_03188.powerSumLog]
  · simp only [OMA.S_arxiv_2108_03188.powerSumLog, coeff_mk, map_add, Pi.add_apply]
    ring

theorem constantCoeff_powerSumLog {R : Type} [CommRing R] [Algebra ℚ R] (p : ℕ → R) (e : Bool) :
    constantCoeff (OMA.S_arxiv_2108_03188.powerSumLog p e) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [OMA.S_arxiv_2108_03188.powerSumLog]

theorem series_add {R : Type} [CommRing R] [Algebra ℚ R] (p q : ℕ → R) (e : Bool) :
    OMA.S_arxiv_2108_03188.symmetricSeries (p + q) e =
      OMA.S_arxiv_2108_03188.symmetricSeries p e * OMA.S_arxiv_2108_03188.symmetricSeries q e := by
  unfold OMA.S_arxiv_2108_03188.symmetricSeries
  rw [powerSumLog_add]
  exact exp_subst_add _ _ (constantCoeff_powerSumLog p e) (constantCoeff_powerSumLog q e)

theorem solution_main : type_of% @OMA.S_arxiv_2108_03188.main := by
  intro R _ _ p q n
  refine ⟨?_, ?_⟩
  · rw [series_add, coeff_mul]
  · rw [series_add, coeff_mul]

end OMA.P_arxiv_2108_03188

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_03188.main :=
  OMA.P_arxiv_2108_03188.solution_main
