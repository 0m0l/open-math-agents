import OMAStatements.S_mo_194878
import Mathlib
open MeasureTheory ProbabilityTheory Filter
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194878.main) := by
  intro h
  have := h _ (fun n => n + 1) (fun n => by omega) (fun _ _ _ => rfl) (fun _ _ _ => by split_ifs <;> simp) (fun l x => tendsto_const_nhds.congr' ((eventually_gt_atTop l.natAbs).mono fun n hn => by simp; omega)) (.mkOfBound ⟨fun z => if z = 0 then 1 else 0, continuous_of_discreteTopology⟩ 1 fun x y => by simp only [ContinuousMap.coe_mk]; split_ifs <;> simp)
  simp [integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable, show ∀ n : ℕ, (n : ℤ) + 1 ≠ 0 by omega] at this
  rw [show (fun x : ℕ => if x = 0 then (1:ℝ) else 0) = ({0} : Set ℕ).indicator 1 by ext; simp [Set.indicator], integral_indicator_one (measurableSet_singleton 0)] at this
  simp [measureReal_def, poissonMeasure_singleton, (Real.exp_pos _).le] at this
