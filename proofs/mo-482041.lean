import OMAStatements.S_mo_482041

open OMA.S_mo_482041

/-- Fixed-point count is invariant under cyclic swaps by the argument in Emily's
MathOverflow posts 482041 and 469617. It separates the identity classes, making the
countable trace infinite. -/
theorem OMA.solution : type_of% @OMA.S_mo_482041.main := by
  let fixedCount (e : Endos) : ℕ := Nat.card (Function.fixedPoints e.2.val)
  let traceCount : Trace → ℕ := Quot.lift fixedCount (by
    intro x y h
    cases h with
    | swap f g =>
      exact Nat.card_congr ((Function.bijOn_fixedPoints_comp g.val f.val).equiv f.val))
  let identity (n : ℕ) : Hom n n := ⟨id, fun _ _ h => h⟩
  let identityClass (n : ℕ) : Trace := Quot.mk Cyclic ⟨n, identity n⟩
  have count_identity (n : ℕ) : traceCount (identityClass n) = n + 1 := by
    change Nat.card (Function.fixedPoints (@id (D n))) = n + 1
    rw [Function.fixedPoints_id]
    exact (Nat.card_congr (Equiv.Set.univ (D n))).trans (Nat.card_fin (n + 1))
  have : Infinite Trace := Infinite.of_injective identityClass (by
    intro m n h
    have hc := congrArg traceCount h
    simp only [count_identity] at hc
    exact Nat.add_right_cancel hc)
  have (n : ℕ) : Countable (Hom n n) := by
    unfold Hom
    infer_instance
  exact nonempty_equiv_of_countable
