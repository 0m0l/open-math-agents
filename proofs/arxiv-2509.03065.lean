import OMAStatements.S_arxiv_2509_03065
import Mathlib

theorem ffHas (j : ℕ) : HasSum (fun n : ℕ => (∏ i ∈ Finset.range j, ((n:ℝ) - i)) / (n.factorial : ℝ)) (Real.exp 1) := by
  induction j with
  | zero =>
    have := NormedSpace.expSeries_div_hasSum_exp (1:ℝ)
    rw [← Real.exp_eq_exp_ℝ] at this
    simpa using this
  | succ j ih =>
    rw [← hasSum_nat_add_iff' 1]
    have h0 : (∑ i ∈ Finset.range 1, (∏ k ∈ Finset.range (j + 1), (((i:ℕ):ℝ) - k)) / ((i.factorial : ℕ) : ℝ)) = 0 := by
      simp [Finset.prod_range_succ']
    rw [h0, sub_zero]
    have e : (fun n : ℕ => (∏ i ∈ Finset.range (j + 1), (((n + 1 : ℕ) : ℝ) - i)) / ((n + 1).factorial : ℝ))
        = fun n : ℕ => (∏ i ∈ Finset.range j, ((n:ℝ) - i)) / (n.factorial : ℝ) := by
      funext n
      rw [Finset.prod_range_succ', Nat.factorial_succ]
      push_cast
      have hf : (n.factorial : ℝ) ≠ 0 := by positivity
      have hp : ∏ i ∈ Finset.range j, ((n:ℝ) + 1 - ((i:ℝ) + 1)) = ∏ i ∈ Finset.range j, ((n:ℝ) - i) := by
        apply Finset.prod_congr rfl; intro i _; ring
      rw [hp]
      field_simp
      ring
    exact e ▸ ih

theorem ffNonneg (j n : ℕ) : 0 ≤ ∏ i ∈ Finset.range j, ((n:ℝ) - i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ]
    by_cases h : j ≤ n
    · exact mul_nonneg ih (by have : (j:ℝ) ≤ n := by exact_mod_cast h
                              linarith)
    · rw [Finset.prod_eq_zero (i := n) (Finset.mem_range.mpr (by omega)) (by simp), zero_mul]

theorem ffInt (j : ℕ) : MeasureTheory.Integrable (fun n : ℕ => ∏ i ∈ Finset.range j, ((n:ℝ) - i))
    (ProbabilityTheory.poissonMeasure 1) := by
  rw [ProbabilityTheory.integrable_poissonMeasure_iff]
  have := ((ffHas j).summable).mul_left (Real.exp (-1))
  refine this.congr (fun n => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (ffNonneg j n)]
  simp; ring

theorem ffIntegral (j : ℕ) : ∫ n, (∏ i ∈ Finset.range j, ((n:ℝ) - i)) ∂(ProbabilityTheory.poissonMeasure 1) = 1 := by
  have h := ProbabilityTheory.hasSum_integral_poissonMeasure (ffInt j)
  have h2 := (ffHas j).mul_left (Real.exp (-1))
  have : (fun n : ℕ => (Real.exp (-((1:NNReal):ℝ)) * ((1:NNReal):ℝ) ^ n / (n.factorial : ℝ)) • ∏ i ∈ Finset.range j, ((n:ℝ) - i))
      = fun n : ℕ => Real.exp (-1) * ((∏ i ∈ Finset.range j, ((n:ℝ) - i)) / (n.factorial : ℝ)) := by
    funext n; simp; ring
  rw [this] at h
  rw [h.unique h2, ← Real.exp_add]; simp

theorem polyInt (m : ℕ) (c : ℕ → ℝ) :
    ∫ n, (∑ j ∈ Finset.range m, c j * ∏ i ∈ Finset.range j, ((n:ℝ) - i)) ∂(ProbabilityTheory.poissonMeasure 1)
      = ∑ j ∈ Finset.range m, c j := by
  rw [MeasureTheory.integral_finset_sum _ (fun j _ => (ffInt j).const_mul (c j))]
  apply Finset.sum_congr rfl; intro j _
  rw [MeasureTheory.integral_const_mul, ffIntegral, mul_one]

theorem mom (α : ℝ) (k m : ℕ) (c : ℕ → ℝ)
    (hc : ∀ n : ℕ, (((n:ℝ) - 1) + α * (((n:ℝ) - 1) ^ 2 - n)) ^ k = ∑ j ∈ Finset.range m, c j * ∏ i ∈ Finset.range j, ((n:ℝ) - i)) :
    ∫ n, OMA.S_arxiv_2509_03065.S α n ^ k ∂(ProbabilityTheory.poissonMeasure 1)
      = ((Real.sqrt (1 + 2 * α ^ 2))⁻¹) ^ k * ∑ j ∈ Finset.range m, c j := by
  have e : (fun n : ℕ => OMA.S_arxiv_2509_03065.S α n ^ k) = fun n : ℕ =>
      ((Real.sqrt (1 + 2 * α ^ 2))⁻¹) ^ k * ∑ j ∈ Finset.range m, c j * ∏ i ∈ Finset.range j, ((n:ℝ) - i) := by
    funext n; rw [OMA.S_arxiv_2509_03065.S, mul_pow, hc]
  rw [e, MeasureTheory.integral_const_mul, polyInt]

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_03065.main := by
  set f : ℝ → ℝ := fun a => 1 + 24 * a + 96 * a ^ 2 + 224 * a ^ 3 + 200 * a ^ 4 with hf
  have hcont : ContinuousOn f (Set.Icc (-1/10 : ℝ) (-1/20)) := by fun_prop
  have hz : (0:ℝ) ∈ Set.Icc (f (-1/10)) (f (-1/20)) := by
    simp only [hf, Set.mem_Icc]; norm_num
  obtain ⟨α, ⟨ha1, ha2⟩, hfa⟩ := intermediate_value_Icc (by norm_num) hcont hz
  simp only [hf] at hfa
  refine ⟨α, ?_, ?_, ?_⟩
  · rw [mom α 2 5 (fun j => [(1 - α) ^ 2, -1 + 2 * α, 1 - 2 * α, 2 * α, α ^ 2].getD j 0)
      (fun n => by simp [Finset.sum_range_succ, Finset.prod_range_succ]; ring)]
    simp [Finset.sum_range_succ]
    have hpos : (0:ℝ) < 1 + 2 * α ^ 2 := by positivity
    rw [Real.sq_sqrt hpos.le]
    field_simp
    ring
  · rw [mom α 4 9 (fun j => [1 - 4 * α + 6 * α ^ 2 - 4 * α ^ 3 + α ^ 4, -1 + 4 * α - 6 * α ^ 2 + 4 * α ^ 3,
        1 - 4 * α + 6 * α ^ 2 - 4 * α ^ 3, 2 + 8 * α + 4 * α ^ 3,
        1 + 16 * α + 54 * α ^ 2 + 60 * α ^ 3 + 26 * α ^ 4, 4 * α + 42 * α ^ 2 + 116 * α ^ 3 + 96 * α ^ 4,
        6 * α ^ 2 + 44 * α ^ 3 + 72 * α ^ 4, 4 * α ^ 3 + 16 * α ^ 4, α ^ 4].getD j 0)
      (fun n => by simp [Finset.sum_range_succ, Finset.prod_range_succ]; ring)]
    simp [Finset.sum_range_succ]
    have hpos : (0:ℝ) < 1 + 2 * α ^ 2 := by positivity
    rw [show Real.sqrt (1 + 2 * α ^ 2) ^ 4 = (Real.sqrt (1 + 2 * α ^ 2) ^ 2) ^ 2 by ring, Real.sq_sqrt hpos.le]
    field_simp
    linear_combination hfa
  · rw [mom α 3 7 (fun j => [-1 + 3 * α - 3 * α ^ 2 + α ^ 3, 1 - 3 * α + 3 * α ^ 2 - 2 * α ^ 3, α ^ 3,
        1 + 3 * α, 3 * α + 9 * α ^ 2 + 5 * α ^ 3, 3 * α ^ 2 + 6 * α ^ 3, α ^ 3].getD j 0)
      (fun n => by simp [Finset.sum_range_succ, Finset.prod_range_succ]; ring)]
    have hpos : (0:ℝ) < Real.sqrt (1 + 2 * α ^ 2) := Real.sqrt_pos.mpr (by positivity)
    refine mul_ne_zero (pow_ne_zero _ (inv_ne_zero hpos.ne')) ?_
    simp [Finset.sum_range_succ]
    nlinarith [sq_nonneg α, mul_pos (by linarith : (0:ℝ) < -α) (by linarith : (0:ℝ) < -α)]
