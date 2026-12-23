import OMAStatements.S_mo_318806

-- Problem: Are there any continuous-time stochastic processes in which transition probabilities are discontinuous functions over time?
-- Upstream: formal-conjectures statements/mo-318806.lean:0 (declaration OMA.S_mo_318806.main)
-- Credit: @joehalloweenflorida (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_318806 in
theorem OMA.solution : type_of% @OMA.S_mo_318806.main := by
  refine ⟨fun s t i j => if (if s < 1 ∧ 1 ≤ t then true else i) = j then 1 else 0,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro s t _ i j
    dsimp only
    split_ifs <;> norm_num
  · intro s t _ i
    simp only [Fintype.sum_bool]
    split_ifs <;> simp_all
  · intro t i j
    have : ¬ (t < 1 ∧ 1 ≤ t) := fun h => by linarith [h.1, h.2]
    simp only [this, if_false]
  · intro s u t hsu hut i j
    simp only [Fintype.sum_bool]
    by_cases hs : s < 1 <;> by_cases hu : u < 1 <;> by_cases ht : 1 ≤ t <;>
      cases i <;> cases j <;> simp [hs, hu, ht] <;> first | linarith | (push_neg at *; linarith) | skip
  · intro hc
    rw [Metric.continuousAt_iff] at hc
    obtain ⟨δ, hδ, h⟩ := hc (1 / 2) (by norm_num)
    have h1 := h (x := 1 - δ / 2) (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
    have hlt : (1 : ℝ) - δ / 2 < 1 := by linarith
    have hnot : ¬ (1 ≤ (1 : ℝ) - δ / 2) := by linarith
    simp [hnot] at h1
    norm_num at h1
