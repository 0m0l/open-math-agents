import OMAReductions.R_arxiv_2606_14687_R1

namespace OMA.R_arxiv_2606_14687_R1_H1_R1
open OMA.S_arxiv_2606_14687 Filter MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators Topology BoundedContinuousFunction
noncomputable section

/-- Asymptotic Gaussian law of transverse projections, via bounded continuous test functions. -/
def H1 : Prop :=
    ∀ (θ : ℝ), 1 < θ →
    ∀ (k : ℕ → ℕ) (A : (n : ℕ) → Fin (k n) → Mat (n + 1))
      (v : (n : ℕ) → Vec (n + 1))
      (w : (n : ℕ) → Vec (k n) → Vec (n + 1)),
    (∀ n j, (A n j).IsSymm) →
    (∀ n, ∑ j, A n j * A n j = 1) →
    (∃ b : ℕ → ℝ, (∀ n, boundsCovariance (A n) (b n)) ∧
      Tendsto (fun n : ℕ => b n * (Real.log (n + 1 : ℝ)) ^ (3 / 2 : ℝ)) atTop (𝓝 0)) →
    (∀ n, realDot (v n) (v n) = 1) →
    (∀ n, AEMeasurable (w n) (standardInputs (k n))) →
    (∀ n, ∀ᵐ g ∂standardInputs (k n),
      isTopUnitVector (θ • projector (v n) + ∑ j, (g j) • A n j) (w n g) ∧
      0 < realDot (w n g) (v n)) →
    (∀ n, ∃! S : CMat (n + 1), dualOptimizer (θ • projector (v n)) (A n) S) →
    ∀ (q : (n : ℕ) → Vec (n + 1)),
    (∀ n, realDot (q n) (v n) = 0) →
    (∃ K : ℝ, ∀ n x, realDot (q n) x ^ 2 ≤ K * realDot x x) →
    ∀ γ : ℝ,
    Tendsto (fun n : ℕ => ∫ g,
      (Real.sqrt (n + 1 : ℝ) * realDot (q n) (w n g)) ^ 2 ∂standardInputs (k n))
      atTop (𝓝 γ) →
    ∀ (f : ℝ →ᵇ ℂ),
      Tendsto (fun n : ℕ => ∫ g,
        f (Real.sqrt (n + 1 : ℝ) * realDot (q n) (w n g)) ∂standardInputs (k n))
        atTop (𝓝 (∫ x, f x ∂gaussianReal 0 (Real.toNNReal γ)))

/-- The characteristic integral of a real Gaussian law. -/
def H2 : Prop :=
  ∀ v : NNReal,
    ∫ x, Complex.exp (Complex.I * (x : ℂ)) ∂gaussianReal 0 v =
      Complex.exp ((- (v : ℝ) / 2 : ℝ) : ℂ)

theorem main : H1 → H2 → OMA.R_arxiv_2606_14687_R1.H1 := by
  intro hlaw hchar θ hθ k A v w symm iso small unit meas leading unique q orthogonal bound γ varLim
  have γnn : 0 ≤ γ := by
    refine isClosed_Ici.mem_of_tendsto varLim (Filter.Eventually.of_forall fun n => ?_)
    exact integral_nonneg
      (f := fun g : Vec (k n) =>
        ((Real.sqrt (n + 1 : ℝ) * realDot (q n) (w n g)) : ℝ) ^ 2)
      fun g => sq_nonneg _
  have f_con : Continuous fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)) := by
    fun_prop
  have f_bdd : ∀ x y : ℝ,
      dist (Complex.exp (Complex.I * (x : ℂ))) (Complex.exp (Complex.I * (y : ℂ))) ≤ 2 := by
    intro x y
    refine (dist_le_norm_add_norm _ _).trans ?_
    simp only [Complex.norm_exp_I_mul_ofReal]
    norm_num
  have h :=
    hlaw θ hθ k A v w symm iso small unit meas leading unique q orthogonal bound γ varLim
      (BoundedContinuousFunction.mkOfBound
        (⟨fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)), f_con⟩ : ContinuousMap ℝ ℂ)
        2 f_bdd)
  simp_rw [BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk,
    Complex.ofReal_mul] at h
  rw [hchar (Real.toNNReal γ)] at h
  simpa only [Real.coe_toNNReal γ γnn] using h

end
end OMA.R_arxiv_2606_14687_R1_H1_R1
