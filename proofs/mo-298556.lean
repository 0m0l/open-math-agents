import OMAStatements.S_mo_298556
import Mathlib
-- Credit: @pankajarm

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_298556.main := by
  intro Ω m μ _ ℱ X hX hint hbd A
  have hcm : ∀ i, StronglyMeasurable[ℱ i] (μ[(fun ω => |X (i + 1) ω|) | ℱ i] - |μ[X (i + 1) | ℱ i]|) :=
    fun i => stronglyMeasurable_condExp.sub
      (continuous_abs.comp_stronglyMeasurable stronglyMeasurable_condExp)
  have hci : ∀ i, Integrable (μ[(fun ω => |X (i + 1) ω|) | ℱ i] - |μ[X (i + 1) | ℱ i]|) μ :=
    fun i => integrable_condExp.sub integrable_condExp.abs
  have hAm : ∀ n k, n ≤ k + 1 → StronglyMeasurable[ℱ k] (A n) := by
    intro n k hnk
    have : A n = ∑ i ∈ Finset.range n,
        (μ[(fun ω => |X (i + 1) ω|) | ℱ i] - |μ[X (i + 1) | ℱ i]|) := rfl
    rw [this]
    refine Finset.stronglyMeasurable_sum _ fun i hi => (hcm i).mono (ℱ.mono ?_)
    have := Finset.mem_range.mp hi
    omega
  have hAi : ∀ n, Integrable (A n) μ := fun n => integrable_finsetSum' _ fun i _ => hci i
  have hAs : ∀ n, A (n + 1) = A n +
      (μ[(fun ω => |X (n + 1) ω|) | ℱ n] - |μ[X (n + 1) | ℱ n]|) := by
    intro n; exact Finset.sum_range_succ _ _
  have habsm : ∀ n, StronglyMeasurable[ℱ n] (fun ω => |X n ω|) :=
    fun n => continuous_abs.comp_stronglyMeasurable (hX n)
  have habsi : ∀ n, Integrable (fun ω => |X n ω|) μ := fun n => (hint n).abs
  refine ⟨?_, ?_, martingale_martingalePart hX hint⟩
  · refine supermartingale_nat (fun n => (habsm n).sub (hAm n n (Nat.le_succ n)))
      (fun n => (habsi n).sub (hAi n)) fun n => ?_
    have h1 := condExp_sub (m := ℱ n) (habsi (n + 1)) (hAi (n + 1))
    rw [condExp_of_stronglyMeasurable (ℱ.le n) (hAm (n + 1) n le_rfl) (hAi (n + 1))] at h1
    filter_upwards [h1, hbd n] with ω h1 h2
    simp only [Pi.sub_apply] at h1 ⊢
    rw [h1, hAs n]
    simp only [Pi.add_apply, Pi.sub_apply]
    simp only [Pi.abs_apply] at h2 ⊢
    linarith
  · have : ∀ᵐ ω ∂μ, ∀ n, A n ω ≤ A (n + 1) ω := by
      rw [ae_all_iff]
      intro n
      filter_upwards [abs_condExp_ae_le_condExp_abs (μ := μ) (m := ℱ n) (X (n + 1))] with ω h
      rw [hAs n]
      simp only [Pi.add_apply, Pi.sub_apply]
      have : (|X (n + 1)| : Ω → ℝ) = fun ω => |X (n + 1) ω| := rfl
      rw [this] at h
      linarith
    filter_upwards [this] with ω h
    exact monotone_nat_of_le_succ h
