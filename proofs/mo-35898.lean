import OMAStatements.S_mo_35898

-- Problem: Random, Linear, Homogeneous Difference Equations and Time Integration Methods for ODEs
-- Upstream: formal-conjectures statements/mo-35898.lean:0 (declaration OMA.S_mo_35898.main)
-- Credit: @tylerdegroff (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory OMA.S_mo_35898
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_35898.main := by
  intro Ω m μ prob k hk c y hc hy hsum

  let f : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (coefficientExcess (c ω n))
  have hf : ∀ n, Measurable (f n) := by
    intro n
    unfold f coefficientExcess
    exact (measurable_const.max ((Finset.measurable_sum _ (fun j _ => (hc n j).norm)).sub
      measurable_const)).ennreal_ofReal
  have hi : (∫⁻ ω, ∑' n, f n ω ∂μ) < ∞ := by
    rw [lintegral_tsum (fun n => (hf n).aemeasurable)]
    exact hsum
  filter_upwards [ae_lt_top (Measurable.tsum hf) hi.ne, hy] with ω hw hrec
  let e := fun n => coefficientExcess (c ω n)
  have he : ∀ n, 0 ≤ e n := fun n => le_max_left _ _
  have hs : Summable e := by
    have h := ENNReal.summable_toReal hw.ne
    exact h.congr (fun n => ENNReal.toReal_ofReal (he n))
  let A := ∑ i ∈ Finset.range k, ‖y ω i‖
  have ha : 0 ≤ A := by unfold A; positivity
  let B := fun n => A * Real.exp (∑ i ∈ Finset.range n, e i)
  have step (n : ℕ) : B (n+1) = B n * Real.exp (e n) := by
    simp only [B, Finset.sum_range_succ, Real.exp_add, mul_assoc]
  have hb (n : ℕ) : 0 ≤ B n := mul_nonneg ha (Real.exp_pos _).le
  have bound (n : ℕ) : ∀ i < n + k, ‖y ω i‖ ≤ B n := by
    induction n with
    | zero =>
      intro i hi
      simp only [B, Finset.range_zero, Finset.sum_empty, Real.exp_zero, mul_one]
      exact Finset.single_le_sum (f := fun j => ‖y ω j‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.mpr (by omega))
    | succ n ih =>
      intro i hi
      rw [step]
      by_cases h : i < n + k
      · exact (ih i h).trans (le_mul_of_one_le_right (hb n) (Real.one_le_exp (he n)))
      have eq : i = n + k := by omega
      rw [eq, eq_neg_of_add_eq_zero_left (hrec n), norm_neg]
      calc
        _ ≤ ∑ j : Fin k, ‖c ω n j * y ω (n + j)‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin k, ‖c ω n j‖ * B n := by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (ih _ (Nat.add_lt_add_left j.isLt n)) (norm_nonneg _)
        _ ≤ B n * Real.exp (e n) := by
          rw [← Finset.sum_mul, mul_comm (B n)]
          apply mul_le_mul_of_nonneg_right _ (hb n)
          have hle : (∑ j, ‖c ω n j‖) - 1 ≤ e n := le_max_right _ _
          linarith [Real.add_one_le_exp (e n)]
  refine ⟨A * Real.exp (∑' n, e n), fun n => (bound n n (by omega)).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (hs.sum_le_tsum (Finset.range n) (fun i _ => he i))) ha
