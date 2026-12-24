import OMAStatements.S_mo_473747
import Mathlib

namespace OMA.W3016

theorem dot_eq {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Q : QuadraticForm ℝ V)
    (u w : V) :
    OMA.S_mo_473747.dot Q (CliffordAlgebra.ι Q u) (CliffordAlgebra.ι Q w) =
      algebraMap ℝ (CliffordAlgebra Q) (QuadraticMap.associated Q u w) := by
  unfold OMA.S_mo_473747.dot
  rw [CliffordAlgebra.ι_mul_ι_add_swap, Algebra.smul_def, ← map_mul]
  congr 1

theorem lineDeriv_lin {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (f : V →ₗ[ℝ] V) (a v : V) : lineDeriv ℝ (⇑f) a v = f v := by
  have h : HasFDerivAt (⇑(LinearMap.toContinuousLinearMap f)) (LinearMap.toContinuousLinearMap f) a :=
    (LinearMap.toContinuousLinearMap f).hasFDerivAt
  have := h.hasLineDerivAt v
  simpa using this.lineDeriv

theorem aux (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V) (hQ : LinearMap.BilinForm.Nondegenerate (QuadraticMap.associated Q))
    (I : Type) [Fintype I] [DecidableEq I] (e : Module.Basis I ℝ V)
    (f : V →ₗ[ℝ] V) (a : V) :
    OMA.S_mo_473747.doranTrace Q hQ e f a =
      algebraMap ℝ (CliffordAlgebra Q) (Matrix.trace (LinearMap.toMatrix e e f)) := by
  unfold OMA.S_mo_473747.doranTrace OMA.S_mo_473747.divergence
  simp only [lineDeriv_lin, dot_eq, ← map_sum]
  congr 1
  unfold Matrix.trace OMA.S_mo_473747.reciprocalFrame
  refine Finset.sum_congr rfl fun i _ => ?_
  have hf : f (e i) = ∑ j, (LinearMap.toMatrix e e f) j i • e j := by
    simp only [LinearMap.toMatrix_apply]
    exact (e.sum_repr (f (e i))).symm
  rw [hf, map_sum]
  simp only [map_smul, LinearMap.BilinForm.apply_dualBasis_left, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.diag]

end OMA.W3016

theorem OMA.solution : type_of% @OMA.S_mo_473747.main := by
  intro V _ _ _ Q hQ I _ _ e f a
  refine ⟨?_, OMA.W3016.aux V Q hQ I e f a⟩
  rw [OMA.W3016.aux V Q hQ I e f a, LinearMap.trace_eq_matrix_trace ℝ e]
