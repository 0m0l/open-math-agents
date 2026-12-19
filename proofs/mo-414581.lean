import OMAStatements.S_mo_414581
import Mathlib

-- Problem: mo-414581
-- Upstream: https://mathoverflow.net/questions/414581
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_414581.main := by
  intro D _ _ _
  apply ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
  intro x y hxy
  have sep (a b : D) (hab : a ≠ b) : ∃ f : C(D, ℝ), f a ≠ f b := by
    obtain ⟨f, ha, hb, _⟩ := exists_continuous_zero_one_of_isClosed
      isClosed_singleton isClosed_singleton (Set.disjoint_singleton.mpr hab)
    exact ⟨f, by rw [ha (Set.mem_singleton a), hb (Set.mem_singleton b)]; exact zero_ne_one⟩
  suffices ∃ f g : C(D, ℝ), f x.1 * g x.2 ≠ f y.1 * g y.2 by
    obtain ⟨f, g, h⟩ := this
    exact ⟨_, ⟨_, Algebra.subset_adjoin ⟨f, g, rfl⟩, rfl⟩, h⟩
  by_cases h : x.1 = y.1
  · obtain ⟨g, hg⟩ := sep x.2 y.2 (fun e => hxy (Prod.ext h e))
    exact ⟨1, g, by simpa using hg⟩
  · obtain ⟨f, hf⟩ := sep x.1 y.1 h
    exact ⟨f, 1, by simpa using hf⟩
