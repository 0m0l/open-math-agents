import OMAStatements.S_mo_161219

open OMA.S_mo_161219

theorem OMA.solution : type_of% @OMA.S_mo_161219.main := by
  suffices h : ∀ n : ℕ, Odd n → ∃! x : ZMod n, -x = x by
    exact fun A B v => h _
  intro n hn
  obtain ⟨k, hk⟩ := hn
  have hc := congrArg (fun m : ℕ => (m : ZMod n)) hk
  push_cast at hc
  rw [ZMod.natCast_self] at hc
  refine ⟨0, neg_zero, ?_⟩
  intro x hx
  linear_combination -(x : ZMod n) * hc + (k : ZMod n) * hx
