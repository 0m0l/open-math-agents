import OMAStatements.S_mo_322449

open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal

namespace MixtureTransport

theorem normal_square_exponential (q : ℝ) (hq : q < 1/2) :
    (∫ z, exp (q*z^2)*gaussianPDFReal 0 1 z) = (√(1-2*q))⁻¹ := by
  have he (z : ℝ) : exp (q*z^2)*gaussianPDFReal 0 1 z =
      (√(2*π))⁻¹*exp (-(1/2-q)*z^2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_left_comm, ← exp_add]
    have E : q*z^2 + -(z^2)/2 = -(1/2-q)*z^2 := by ring
    rw [E]
  simp_rw [he]
  rw [integral_const_mul, integral_gaussian]
  have hp := pi_pos
  have hq' : 0 < 1/2-q := by linarith
  have h := sqrt_div (show 0 ≤ π/(1/2-q) from (div_pos hp hq').le) (2*π)
  rw [inv_mul_eq_div, ← h]
  rw [show (π/(1/2-q))/(2*π) = (1-2*q)⁻¹ by
    field_simp [hp.ne', hq'.ne']]
  rw [sqrt_inv]

theorem moment_from_exp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (G : Ω → ℝ) (q M : ℝ) (hq : 0 < q) (hM : 0 < M)
    (hSq : Integrable (fun ω => (G ω)^2) μ)
    (hExp : Integrable (fun ω => exp (q*(G ω)^2)) μ)
    (hBound : (∫ ω, exp (q*(G ω)^2) ∂μ) ≤ M) :
    (∫ ω, (G ω)^2 ∂μ) ≤ log M/q := by
  have hPoint (ω : Ω) : q*(G ω)^2 - log M + 1 ≤ M⁻¹*exp (q*(G ω)^2) := by
    have h := add_one_le_exp (q*(G ω)^2-log M)
    rwa [exp_sub, exp_log hM, div_eq_inv_mul] at h
  have hLeft : Integrable (fun ω => q*(G ω)^2 - log M + 1) μ :=
    ((hSq.const_mul q).sub (integrable_const (log M))).add (integrable_const 1)
  have h := integral_mono hLeft (hExp.const_mul M⁻¹) hPoint
  have h₁ : Integrable (fun ω => q*(G ω)^2 - log M) μ :=
    (hSq.const_mul q).sub (integrable_const (log M))
  change (∫ ω, q*(G ω)^2 - log M + (fun _ : Ω => (1:ℝ)) ω ∂μ) ≤ _ at h
  rw [integral_add h₁ (integrable_const 1)] at h
  change (∫ ω, q*(G ω)^2 - (fun _ : Ω => log M) ω ∂μ) + _ ≤ _ at h
  rw [integral_sub (hSq.const_mul q) (integrable_const (log M))] at h
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul] at h
  have hUp : M⁻¹*(∫ ω, exp (q*(G ω)^2) ∂μ) ≤ 1 := by
    calc
      _ ≤ M⁻¹*M := mul_le_mul_of_nonneg_left hBound (inv_nonneg.mpr hM.le)
      _ = 1 := inv_mul_cancel₀ hM.ne'
  apply (le_div_iff₀ hq).2
  rw [mul_comm]
  linarith

private theorem square_cauchy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : Ω → ℝ) (s : ℝ) (hs : 0 < s)
    (hA : Integrable (fun ω => (A ω)^2) μ)
    (hB : Integrable (fun ω => (B ω)^2) μ)
    (hAB : Integrable (fun ω => A ω*B ω) μ)
    (hV : (∫ ω, (A ω)^2 ∂μ) = s^2) :
    |∫ ω, A ω*B ω ∂μ| ≤ s*√(∫ ω, (B ω)^2 ∂μ) := by
  let C := ∫ ω, A ω*B ω ∂μ
  let a := C/s^2
  have hPoint (ω : Ω) :
      (B ω-a*A ω)^2 = (B ω)^2 - (2*a)*(A ω*B ω) + a^2*(A ω)^2 := by ring
  have h0 : 0 ≤ ∫ ω, (B ω-a*A ω)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  simp_rw [hPoint] at h0
  have hD : Integrable (fun ω => (B ω)^2 - (2*a)*(A ω*B ω)) μ :=
    hB.sub (hAB.const_mul _)
  rw [integral_add hD (hA.const_mul (a^2)),
    integral_sub hB (hAB.const_mul (2*a)), integral_const_mul, integral_const_mul, hV] at h0
  change 0 ≤ (∫ ω, (B ω)^2 ∂μ) - (2*a)*C + a^2*s^2 at h0
  have he : (∫ ω, (B ω)^2 ∂μ) - (2*a)*C + a^2*s^2 =
      (∫ ω, (B ω)^2 ∂μ) - C^2/s^2 := by
    dsimp [a]
    field_simp
    ring
  rw [he] at h0
  have hSq : C^2 ≤ s^2*(∫ ω, (B ω)^2 ∂μ) := by
    have h := (div_le_iff₀ (sq_pos_of_pos hs)).1 (sub_nonneg.mp h0)
    simpa [mul_comm] using h
  have hNonNeg : 0 ≤ ∫ ω, (B ω)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hR : C^2 ≤ (s*√(∫ ω, (B ω)^2 ∂μ))^2 := by
    rwa [mul_pow, sq_sqrt hNonNeg]
  have hAbs := sq_le_sq.1 hR
  rw [abs_of_nonneg (mul_nonneg hs.le (sqrt_nonneg _))] at hAbs
  exact hAbs

theorem stein_covariance_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A C G : Ω → ℝ) (s D L : ℝ)
    (hs : 0 < s) (hD : 0 ≤ D)
    (hA : Integrable (fun ω => (A ω)^2) μ)
    (hC : Integrable (fun ω => (C ω)^2) μ)
    (hG : Integrable (fun ω => (G ω)^2) μ)
    (hAC : Integrable (fun ω => A ω*C ω) μ)
    (hAG : Integrable (fun ω => A ω*G ω) μ)
    (hVar : (∫ ω, (A ω)^2 ∂μ) = s^2)
    (hRange : ∀ᵐ ω ∂μ, |C ω| ≤ D/2)
    (hNoise : (∫ ω, (G ω)^2 ∂μ) ≤ L) :
    |∫ ω, A ω*(C ω+s*G ω) ∂μ|/s^2 ≤ D/(2*s)+√L := by
  have hC2 : (∫ ω, (C ω)^2 ∂μ) ≤ (D/2)^2 := by
    calc
      _ ≤ ∫ _ : Ω, (D/2)^2 ∂μ := integral_mono_ae hC (integrable_const _) (by
        filter_upwards [hRange] with ω hω
        exact sq_le_sq.2 (by simpa [abs_of_nonneg (show 0 ≤ D/2 by linarith)] using hω))
      _ = _ := by simp
  have hCX := (square_cauchy μ A C s hs hA hC hAC hVar).trans
    (mul_le_mul_of_nonneg_left
      ((sqrt_le_sqrt hC2).trans_eq (sqrt_sq (show 0 ≤ D/2 by linarith))) hs.le)
  have hGX := (square_cauchy μ A G s hs hA hG hAG hVar).trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hNoise) hs.le)
  have he (ω : Ω) : A ω*(C ω+s*G ω) = A ω*C ω+s*(A ω*G ω) := by ring
  simp_rw [he]
  rw [integral_add hAC (hAG.const_mul s), integral_const_mul]
  apply (div_le_iff₀ (sq_pos_of_pos hs)).2
  calc
    _ ≤ |∫ ω, A ω*C ω ∂μ| + |s*(∫ ω, A ω*G ω ∂μ)| := abs_add_le _ _
    _ ≤ s*(D/2)+s*(s*√L) := by
      rw [abs_mul, abs_of_pos hs]
      exact add_le_add hCX (mul_le_mul_of_nonneg_left hGX hs.le)
    _ = _ := by field_simp [hs.ne']

end MixtureTransport

theorem OMA.solution : type_of% @OMA.S_mo_322449.main := by
  refine ⟨MixtureTransport.normal_square_exponential, ?_, ?_⟩
  · intro Ω _ μ _ G q M hq hM hSq hExp hBound
    exact MixtureTransport.moment_from_exp μ G q M hq hM hSq hExp hBound
  · intro Ω _ μ _ A C G s D L hs hD hA hC hG hAC hAG hVar hRange hNoise
    exact MixtureTransport.stein_covariance_bound μ A C G s D L hs hD hA hC hG
      hAC hAG hVar hRange hNoise
