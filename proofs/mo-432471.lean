import OMAStatements.S_mo_432471
import Mathlib
open OMA.S_mo_432471
theorem OMA.solution : type_of% @OMA.S_mo_432471.main := by
  intro n p h hp hs
  have pos : 0 < p 0 := by
    by_contra! hh
    linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => (h (Fin.zero_le i)).trans hh]
  refine ⟨fun k hk => pos.trans_le (Finset.single_le_sum (fun i _ => hp i) (by simpa using hk)), ?_, by simp [entropy, mass, hs, Fin.is_le], fun k q he => ?_⟩
  · simp [entropy, mass, Finset.filter_eq', neg_div, pos.ne']
  simp only [entropy, mass]
  congr 1 <;> exact Finset.sum_congr rfl fun i hi => by rw [he i (Finset.mem_filter.1 hi).2]
