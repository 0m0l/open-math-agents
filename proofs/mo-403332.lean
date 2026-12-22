import OMAStatements.S_mo_403332

-- Problem: The Fourier transform of a compactly supported smooth function on Lie groups over Q_S
-- Upstream: statements/mo-403332.lean (declaration OMA.S_mo_403332.main)
-- Credit: @TeranUpchurch

open MeasureTheory OMA.S_mo_403332

theorem OMA.solution : type_of% @OMA.S_mo_403332.main := by
  intro S _ _ G _ μ _ d ρ R _ f hint
  have hop :
      globalFourierOp μ (finiteTensorSumFun f) ρ =
        ∑ r : R, kroneckerProd (fun v => localFourierOp (μ v) (f r v) (ρ v)) := by
    ext i j
    simp only [globalFourierOp, finiteTensorSumFun, tensorRep, kroneckerProd, localFourierOp,
      Matrix.of_apply, Matrix.sum_apply]
    have hfun :
        (fun g : ∀ v : S, G v =>
          (∑ r : R, ∏ v : S, f r v (g v)) * ∏ v : S, ρ v (g v) (i v) (j v)) =
        fun g : ∀ v : S, G v =>
          ∑ r : R, ∏ v : S, (f r v (g v) * ρ v (g v) (i v) (j v)) := by
      ext g
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.prod_mul_distrib]
    rw [hfun, integral_finsetSum]
    · refine Finset.sum_congr rfl fun r _ => ?_
      exact integral_fintype_prod_eq_prod (fun v g => f r v g * ρ v g (i v) (j v))
    · intro r _
      exact Integrable.fintype_prod_dep (fun v => hint r v (i v) (j v))
  refine ⟨hop, ?_⟩
  rw [hop]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply, kroneckerProd, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact (Fintype.prod_sum fun v k => localFourierOp (μ v) (f r v) (ρ v) k k).symm
