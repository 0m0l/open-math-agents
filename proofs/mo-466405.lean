import OMAStatements.S_mo_466405

open OMA.S_mo_466405

namespace OMA.P_mo_466405

theorem part1 {n : ℕ} (L : Fin n → ℝ) (h : 0 < ∑ i, L i) : ky L = (n : ℝ) := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨⟨by positivity, le_rfl⟩, ?_⟩, fun d hd => hd.1.2⟩
  have hw : ∀ i : Fin n, min 1 (max 0 ((n : ℝ) - (i.val : ℝ))) = 1 := by
    intro i
    have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  simp only [hw, one_mul]
  exact h.le

end OMA.P_mo_466405

theorem OMA.solution : type_of% @OMA.S_mo_466405.main := by
  refine ⟨fun {n} L h => OMA.P_mo_466405.part1 L h, fun L h => ?_⟩
  have h1 : 0 < ∑ i, L i := by simpa using h
  have := OMA.P_mo_466405.part1 L h1
  simpa using this
