import OMAStatements.S_mo_243567
import Mathlib
namespace OMA.S_mo_243567
open MeasureTheory ProbabilityTheory Filter

theorem summable_iff (y : ℕ → ℝ) :
    Summable (fun i => (y i) ^ 2) ↔ ∃ R : ℕ, ∀ n, ∑ i ∈ Finset.range n, (y i) ^ 2 ≤ (R : ℝ) := by
  constructor
  · intro h
    obtain ⟨R, hR⟩ := exists_nat_ge (∑' i, (y i) ^ 2)
    exact ⟨R, fun n => (h.sum_le_tsum _ (fun i _ => sq_nonneg _)).trans hR⟩
  · rintro ⟨R, hR⟩
    exact summable_of_sum_range_le (fun i => sq_nonneg _) hR

end OMA.S_mo_243567

open MeasureTheory ProbabilityTheory Filter OMA.S_mo_243567 in
theorem OMA.solution : type_of% @OMA.S_mo_243567.main := by
  intro _ _ μ _ _ _ Q
  let A : ℕ → ℕ → Set H := fun R n => {x | ∑ i ∈ Finset.range n, (Q x i) ^ 2 ≤ (R : ℝ)}
  have hcont : ∀ n, Continuous fun x : H => ∑ i ∈ Finset.range n, (Q x i) ^ 2 := by
    intro n
    apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i).comp Q.continuous).pow 2
  have hAm : ∀ R n, MeasurableSet (A R n) := fun R n =>
    (isClosed_le (hcont n) continuous_const).measurableSet
  let Sy : Set (ℕ → ℝ) := {y | Summable (fun i : ℕ => (y i) ^ 2)}
  have hSy : Sy = ⋃ R : ℕ, ⋂ n : ℕ, {y : ℕ → ℝ | ∑ i ∈ Finset.range n, (y i) ^ 2 ≤ (R : ℝ)} := by
    ext y
    simp only [Sy, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter]
    exact summable_iff y
  have hSym : MeasurableSet Sy := by
    rw [hSy]
    refine MeasurableSet.iUnion fun R => MeasurableSet.iInter fun n => ?_
    apply IsClosed.measurableSet
    apply isClosed_le _ continuous_const
    apply continuous_finsetSum
    intro i _
    exact (continuous_apply i).pow 2
  have hmap : (μ.map Q) Sy = μ (⋃ R : ℕ, ⋂ n : ℕ, A R n) := by
    rw [Measure.map_apply Q.continuous.measurable hSym]
    congr 1
    ext x
    simp only [Set.mem_preimage, Sy, Set.mem_setOf_eq, A, Set.mem_iUnion, Set.mem_iInter]
    exact summable_iff (Q x)
  have hinter : ∀ R, μ (⋂ n, A R n) = ⨅ n, μ (A R n) := by
    intro R
    apply Antitone.measure_iInter
    · intro m n hmn x hx
      simp only [A, Set.mem_setOf_eq] at hx ⊢
      refine le_trans ?_ hx
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) (fun i _ _ => sq_nonneg _)
    · exact fun n => (hAm R n).nullMeasurableSet
    · exact ⟨0, measure_ne_top _ _⟩
  have hunion : μ (⋃ R : ℕ, ⋂ n, A R n) = ⨆ R : ℕ, μ (⋂ n, A R n) := by
    apply Monotone.measure_iUnion
    intro R R' hRR' x hx
    simp only [A, Set.mem_iInter, Set.mem_setOf_eq] at hx ⊢
    intro n
    exact (hx n).trans (by exact_mod_cast hRR')
  show (μ.map Q) Sy = 1 ↔ _
  rw [hmap, hunion]
  simp only [hinter]
  exact Iff.rfl
