import OMAStatements.S_mo_334521

open OMA.S_mo_334521

theorem OMA.solution : type_of% @OMA.S_mo_334521.main := by
  intro f l
  have hshift : ∀ x : ℝ, osc f l x = osc f 0 (x + l) := by
    intro x
    dsimp only [osc]
    congr 1
    ext y
    congr 3
    ring
  simp_rw [hshift]
  exact MeasureTheory.integral_add_right_eq_self (fun x => ‖osc f 0 x‖) l
