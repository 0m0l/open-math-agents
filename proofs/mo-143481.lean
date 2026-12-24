import OMAStatements.S_mo_143481

open OMA.S_mo_143481

theorem OMA.solution : type_of% @OMA.S_mo_143481.main := by
  have h : IsHereditary InductiveReals :=
    ⟨fun _ hS => hS.1, fun x hx S hS => hS.2 x (hx S hS)⟩
  refine ⟨h, fun S hS _ hr => hr S hS, ?_⟩
  intro r
  constructor
  · intro hr
    apply hr {x : ℝ | ∃ n : ℕ, (n : ℝ) = x}
    refine ⟨⟨0, Nat.cast_zero⟩, ?_⟩
    rintro x ⟨n, rfl⟩
    exact ⟨n.succ, Nat.cast_succ n⟩
  · rintro ⟨n, rfl⟩
    induction n with
    | zero => rw [Nat.cast_zero]; exact h.1
    | succ n ih => rw [Nat.cast_succ]; exact h.2 _ ih
