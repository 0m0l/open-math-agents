import OMAStatements.S_mo_473747

open OMA.S_mo_473747

/-- The directional derivative of a linear map on a finite-dimensional space, at any point `a`
and along any vector `v`, is `f v`. -/
theorem OMA.mo473747_lineDeriv_linearMap {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (f : V →ₗ[ℝ] V) (a v : V) : lineDeriv ℝ (⇑f) a v = f v := by
  have hd : DifferentiableAt ℝ (⇑(LinearMap.toContinuousLinearMap f)) a :=
    (LinearMap.toContinuousLinearMap f).differentiableAt
  have := hd.lineDeriv_eq_fderiv (v := v)
  rw [ContinuousLinearMap.fderiv, LinearMap.coe_toContinuousLinearMap'] at this
  simpa using this

/-- `eⁱ · x` is the `i`-th coordinate of `x` in the frame `e`. -/
theorem OMA.mo473747_associated_reciprocalFrame {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V)
    (hQ : LinearMap.BilinForm.Nondegenerate (QuadraticMap.associated Q))
    {I : Type} [Fintype I] [DecidableEq I] (e : Module.Basis I ℝ V) (i : I) (x : V) :
    QuadraticMap.associated Q (reciprocalFrame Q hQ e i) x = e.repr x i := by
  conv_lhs => rw [← e.sum_repr x]
  simp only [reciprocalFrame, map_sum, map_smul, LinearMap.BilinForm.apply_dualBasis_left,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem OMA.solution : type_of% @OMA.S_mo_473747.main := by
  intro V _ _ _ Q hQ I _ _ e f a
  have key : doranTrace Q hQ e f a =
      algebraMap ℝ (CliffordAlgebra Q) (Matrix.trace (LinearMap.toMatrix e e f)) := by
    unfold doranTrace divergence dot
    -- the directional derivative of `f` along `eᵢ` is `f(eᵢ)`, and `eⁱ f(eᵢ) + f(eᵢ) eⁱ` is a scalar
    simp only [OMA.mo473747_lineDeriv_linearMap, CliffordAlgebra.ι_mul_ι_add_swap, Algebra.smul_def,
      ← map_mul, ← map_sum]
    congr 1
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    -- `(eⁱ f(eᵢ) + f(eᵢ) eⁱ)/2 = eⁱ · f(eᵢ)` is the `i`-th diagonal entry of the matrix of `f`
    rw [← OMA.mo473747_associated_reciprocalFrame Q hQ e, QuadraticMap.associated_apply]
    simp only [QuadraticMap.polar]
    norm_num
  refine ⟨?_, key⟩
  rw [key, LinearMap.trace_eq_matrix_trace ℝ e]
