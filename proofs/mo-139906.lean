import OMAStatements.S_mo_139906
import Mathlib

theorem OMA.pm (x y : ℂ) (r : ℝ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : y = r * x) :
    x = y ∨ x = -y := by
  have hr : |r| = 1 := by
    have := congrArg norm h
    simp [hx, hy] at this
    linarith [this]
  rcases (abs_eq zero_le_one).mp hr with h1 | h1 <;> subst h1 <;> simp_all

theorem OMA.solution : type_of% @OMA.S_mo_139906.main := by
  refine ⟨3, SimpleGraph.pathGraph 3, SimpleGraph.pathGraph_connected 2, ?_, ?_⟩
  · intro h
    have : (SimpleGraph.pathGraph 3).Adj 0 2 := by rw [h]; simp
    simp [SimpleGraph.pathGraph_adj] at this
  · intro z a hz _ he
    have e0 : z 0 + z 1 = (a 0 : ℂ) * z 0 := by
      have h0 := he 0
      rw [Finset.sum_eq_single (1 : Fin 3)] at h0
      · exact h0
      · intro b _ hb
        exfalso
        fin_cases b <;> simp_all [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
      · intro h1
        exfalso; apply h1
        simp [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
    have e2 : z 2 + z 1 = (a 2 : ℂ) * z 2 := by
      have h0 := he 2
      rw [Finset.sum_eq_single (1 : Fin 3)] at h0
      · exact h0
      · intro b _ hb
        exfalso
        fin_cases b <;> simp_all [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
      · intro h1
        exfalso; apply h1
        simp [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
    refine ⟨z 1, fun i => ?_⟩
    fin_cases i
    · exact OMA.pm _ _ (a 0 - 1) (hz 0) (hz 1) (by push_cast; linear_combination e0)
    · left; rfl
    · exact OMA.pm _ _ (a 2 - 1) (hz 2) (hz 1) (by push_cast; linear_combination e2)
