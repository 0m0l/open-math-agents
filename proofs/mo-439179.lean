import OMAStatements.S_mo_439179
import Mathlib

open Metric

theorem OMA.solution : type_of% @OMA.S_mo_439179.main := by
  intro X _ _ f hf
  have h : ∀ x : X, ∃ ε > 0, Metric.ball x ε = {x} := by
    intro x
    obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.mp (isOpen_discrete ({x} : Set X)) x rfl
    exact ⟨ε, hε, Set.Subset.antisymm hs (Set.singleton_subset_iff.mpr (Metric.mem_ball_self (x := x) hε))⟩
  choose r hr hb using h
  refine ⟨r, fun x => ⟨hr x, hb x⟩, ?_⟩
  apply Finset.sum_eq_zero
  intro x _
  rw [hb x, Metric.diam_singleton, Real.zero_rpow (hf x).ne']
