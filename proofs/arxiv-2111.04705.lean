import OMAStatements.S_arxiv_2111_04705
import Mathlib
open OMA.S_arxiv_2111_04705 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_04705.main := by
  intro n₁ n₂ d Ω _ μ _ score assignment hn1 hn2 hdet ω
  set D := groupDifference score assignment with hD
  set c : ℝ := (n₂ : ℝ) / ((n₁ : ℝ) + n₂) with hc
  have hn1' : (0 : ℝ) < n₁ := by exact_mod_cast hn1
  have hn2' : (0 : ℝ) < n₂ := by exact_mod_cast hn2
  have hc0 : c ≠ 0 := by positivity
  have hcc : c * c ≠ 0 := mul_ne_zero hc0 hc0
  have hP : pooledContrast score assignment = fun ω k => c * D ω k := by
    funext ω k
    have htot : ∑ i, score i k = ∑ i : Fin n₁, score (assignment ω (Sum.inl i)) k +
        ∑ i : Fin n₂, score (assignment ω (Sum.inr i)) k := by
      rw [← Equiv.sum_comp (assignment ω) (fun i => score i k), Fintype.sum_sum_type]
    unfold pooledContrast
    rw [hD]
    unfold groupDifference
    rw [htot, hc]
    field_simp
    ring
  have hS : scoreCovariance μ (fun ω k => c * D ω k) = (c * c) • scoreCovariance μ D := by
    ext i j
    simp only [scoreCovariance, Matrix.smul_apply, smul_eq_mul]
    rw [ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right]
    ring
  unfold statistic
  have hinv : ((c * c) • scoreCovariance μ D)⁻¹ = (c * c)⁻¹ • (scoreCovariance μ D)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hdet, smul_smul,
      inv_mul_cancel₀ hcc, one_smul]
  rw [hP, hS, hinv]
  have hv : (fun k => c * D ω k) = c • D ω := rfl
  beta_reduce
  rw [hv]
  simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  field_simp
