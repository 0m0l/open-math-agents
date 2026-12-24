import OMAStatements.S_mo_439179
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439179.main := by
  intro X _ _ f hf
  have hr : ∀ x : X, ∃ r : ℝ, 0 < r ∧ Metric.ball x r = {x} := by
    intro x
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp (isOpen_discrete ({x} : Set X)) x rfl
    exact ⟨ε, hε, Set.Subset.antisymm hsub (by simp [hε])⟩
  choose r hr using hr
  refine ⟨r, fun x => hr x, Finset.sum_eq_zero fun x _ => ?_⟩
  rw [(hr x).2, Metric.diam_singleton, Real.zero_rpow (hf x).ne']
