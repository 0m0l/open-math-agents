import OMAStatements.S_arxiv_1809_03380
import Mathlib
open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_03380.main := by
  intro Ω _ P _ n m r s A B D K x₀ W μ₀ V hx hw hμ hW Y U X
  have hM : ∀ {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) (f : Ω → Fin l → ℝ),
      MeasureTheory.Integrable f P →
      MeasureTheory.Integrable (fun ω => M *ᵥ f ω) P ∧
        ∫ ω, M *ᵥ f ω ∂P = M *ᵥ ∫ ω, f ω ∂P := by
    intro k l M f hf
    exact ⟨(LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).integrable_comp hf,
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).integral_comp_comm hf⟩
  have hX : X = fun ω => (A + B * (K * A)) *ᵥ x₀ ω + (D + B * (K * D)) *ᵥ W ω +
      (B *ᵥ V - (B * (K * A)) *ᵥ μ₀) := by
    funext ω
    simp only [X, U, Y, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.add_mulVec,
      Matrix.mulVec_mulVec]
    abel
  have hmean : (∫ ω, X ω ∂P) = A *ᵥ μ₀ + B *ᵥ V := by
    rw [hX]
    obtain ⟨i1, e1⟩ := hM (A + B * (K * A)) x₀ hx
    obtain ⟨i2, e2⟩ := hM (D + B * (K * D)) W hw
    have i12 : MeasureTheory.Integrable
        (fun ω => (A + B * (K * A)) *ᵥ x₀ ω + (D + B * (K * D)) *ᵥ W ω) P := i1.add i2
    beta_reduce
    rw [MeasureTheory.integral_add i12 (MeasureTheory.integrable_const _),
      MeasureTheory.integral_add i1 i2, e1, e2, hμ, hW, Matrix.mulVec_zero,
      MeasureTheory.integral_const]
    simp only [MeasureTheory.probReal_univ, one_smul, add_zero, Matrix.add_mulVec]
    abel
  refine ⟨hmean, ?_⟩
  intro ω
  rw [hmean]
  simp only [X, U, Y, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
  abel
