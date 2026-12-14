import OMAStatements.S_mo_278936

/-!
The running minimum is bounded above by the terminal position and in absolute value
by the sum of the absolute jump sizes. The mean of the Poisson count then gives a
linear upper bound for the expected minimum.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace OMA.S_mo_278936

private theorem norm_pathMinimum_le (n : ℕ) (x : Fin n → ℝ) :
    ‖pathMinimum n x‖ ≤ ∑ i, ‖x i‖ := by
  obtain ⟨j, _, hj⟩ :=
    Finset.exists_mem_eq_inf' (Finset.nonempty_range_add_one (n := n)) (position n x)
  rw [pathMinimum, hj, position]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  split_ifs
  · exact le_rfl
  · simpa only [norm_zero] using norm_nonneg (x i)

private theorem continuous_pathMinimum (n : ℕ) : Continuous (pathMinimum n) := by
  unfold pathMinimum
  apply Continuous.finset_inf'_apply
  intro j _
  unfold position
  apply continuous_finsetSum
  intro i _
  split_ifs
  · exact continuous_apply i
  · exact continuous_const

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

private theorem integrable_jumpSum {n : ℕ} (hμ : Integrable (fun x : ℝ => x) μ) :
    Integrable (fun x : Fin n → ℝ => ∑ i, ‖x i‖) (Measure.pi fun _ => μ) :=
  integrable_finsetSum _ fun i _ => (integrable_eval hμ (i := i)).norm

private theorem integral_jumpSum {n : ℕ} (hμ : Integrable (fun x : ℝ => x) μ) :
    (∫ x : Fin n → ℝ, (∑ i, ‖x i‖) ∂(Measure.pi fun _ => μ)) =
      (n : ℝ) * (∫ x : ℝ, ‖x‖ ∂μ) := by
  rw [integral_finsetSum _ (fun i _ => (integrable_eval hμ (i := i)).norm)]
  simp_rw [integral_comp_eval (μ := fun _ : Fin n => μ) hμ.norm.aestronglyMeasurable]
  simp

private theorem conditionalMean_le {n : ℕ} (hμ : Integrable (fun x : ℝ => x) μ) :
    (∫ x : Fin n → ℝ, pathMinimum n x ∂(Measure.pi fun _ => μ)) ≤
      (n : ℝ) * (∫ x : ℝ, x ∂μ) := by
  have hmin : Integrable (pathMinimum n) (Measure.pi fun _ => μ) :=
    (integrable_jumpSum hμ).mono' (continuous_pathMinimum n).aestronglyMeasurable
      (Eventually.of_forall (norm_pathMinimum_le n))
  calc
    _ ≤ ∫ x : Fin n → ℝ, (∑ i, x i) ∂(Measure.pi fun _ => μ) := by
      apply integral_mono hmin (integrable_finsetSum _ fun i _ => integrable_eval hμ)
      intro x
      have h := Finset.inf'_le (f := position n x) (Finset.mem_range.mpr (Nat.lt_succ_self n))
      simpa only [pathMinimum, position, Fin.is_lt, if_true] using h
    _ = _ := by
      rw [integral_finsetSum _ (f := fun i (x : Fin n → ℝ) => x i)
        (fun i _ => integrable_eval hμ)]
      simp_rw [integral_eval]
      simp

private theorem poisson_firstMoment (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure r) ∧
      (∫ n : ℕ, (n : ℝ) ∂(poissonMeasure r)) = (r : ℝ) := by
  let a (n : ℕ) : ℝ := Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)
  have hshift (n : ℕ) : a (n + 1) * ((n + 1 : ℕ) : ℝ) = (r : ℝ) * a n := by
    simp only [a, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    have hn : (↑n + 1 : ℝ) ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have hsum : HasSum (fun n : ℕ => a n * (n : ℝ)) (r : ℝ) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero, hshift]
    simpa only [mul_one] using (hasSum_one_poissonMeasure r).mul_left (r : ℝ)
  constructor
  · rw [integrable_poissonMeasure_iff]
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), a]
      using hsum.summable
  · rw [integral_poissonMeasure]
    exact hsum.tsum_eq

private theorem expectedMinimum_le (hμ : Integrable (fun x : ℝ => x) μ) (r : ℝ≥0) :
    expectedMinimum μ r ≤ (r : ℝ) * (∫ x : ℝ, x ∂μ) := by
  obtain ⟨hcount, hmean⟩ := poisson_firstMoment r
  have hmin : Integrable
      (fun n : ℕ => ∫ x : Fin n → ℝ, pathMinimum n x ∂(Measure.pi fun _ => μ))
      (poissonMeasure r) := by
    refine (hcount.mul_const (∫ x : ℝ, ‖x‖ ∂μ)).mono' ?_ (Eventually.of_forall fun n => ?_)
    · exact Measurable.of_discrete.aestronglyMeasurable
    · simpa only [integral_jumpSum hμ] using
        (norm_integral_le_of_norm_le (integrable_jumpSum hμ)
          (Eventually.of_forall (norm_pathMinimum_le n)))
  calc
    expectedMinimum μ r ≤ ∫ n : ℕ, (n : ℝ) * (∫ x : ℝ, x ∂μ) ∂(poissonMeasure r) :=
      integral_mono hmin (hcount.mul_const _) fun _ => conditionalMean_le hμ
    _ = _ := by rw [integral_mul_const, hmean]

end OMA.S_mo_278936

open OMA.S_mo_278936 in
theorem OMA.solution : type_of% @OMA.S_mo_278936.main := by
  intro μ _ _ hμ hneg k hk
  have ht : Tendsto (fun t : ℝ≥0 => ((k * t : ℝ≥0) : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr ((tendsto_const_mul_atTop_of_pos hk).mpr tendsto_id)
  exact tendsto_atBot_mono (fun t => expectedMinimum_le hμ (k * t))
    ((tendsto_mul_const_atBot_of_neg hneg).mpr ht)
