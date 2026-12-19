import OMAStatements.S_mo_258539

/-!
Homogeneity makes the norm of K (c i r) constant, so by HasDerivAt.norm_sq the inner product of
K (c i r) and V i r vanishes for every r. Differentiating this identically zero function at 0
gives the inner product of V i 0 with itself plus that of K x with A i equal to 0. Writing the
L2 inner products as integrals (one helper e) and summing over i gives the formula.
-/

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_258539.main := by
  intro M _ μ K hhom x n c hc V A hKd hVd
  have hn b : ‖K b‖ = ‖K x‖ := by
    obtain ⟨s, hs, h⟩ := hhom x b
    rw [h, Lp.norm_compMeasurePreserving]
  have horth i r : inner ℝ (K (c i r)) (V i r) = 0 := by
    linarith [(hKd i r).norm_sq.unique ((hasDerivAt_const r (‖K x‖ ^ 2)).congr_of_eventuallyEq (.of_forall fun t => congrArg (· ^ 2) (hn _)))]
  have e (f g : Lp ℝ 2 μ) : ∫ y, f y * g y ∂μ = inner ℝ f g := by simp [L2.inner_def, mul_comm]
  have hi (f g : Lp ℝ 2 μ) : Integrable (fun y => f y * g y) μ := by simpa [mul_comm] using L2.integrable_inner (𝕜 := ℝ) f g
  simp only [sq, mul_neg, Finset.mul_sum, integral_neg]
  rw [integral_finsetSum _ fun i _ => hi _ _, integral_finsetSum _ fun i _ => hi _ _, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := ((hKd i 0).inner ℝ (hVd i)).unique ((hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq (.of_forall (horth i)))
  rw [hc i] at this
  rw [e, e]
  linarith
