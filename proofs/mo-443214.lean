import OMAStatements.S_mo_443214

theorem OMA.solution : type_of% @OMA.S_mo_443214.main := by
  intro A _ ν _ _ hmul hadd
  have hneg : ∀ a : A, ν (-a) = ν a := by
    intro a
    apply (sq_eq_sq₀ zero_le zero_le).mp
    rw [sq, sq, ← hmul, ← hmul, neg_mul_neg]
  refine ⟨fun a b => (hadd a b).trans (max_le le_self_add le_add_self), hneg, ?_⟩
  have dominant (a b : A) (h : ν b < ν a) : ν (a + b) = ν a := by
    have hab := hadd (a + b) (-b)
    rw [add_neg_cancel_right, hneg] at hab
    exact le_antisymm ((hadd a b).trans_eq (max_eq_left h.le))
      ((le_max_iff.mp hab).resolve_right h.not_ge)
  intro a b h
  rcases lt_or_gt_of_ne h with hab | hba
  · rw [add_comm, dominant b a hab, max_eq_right hab.le]
  · rw [dominant a b hba, max_eq_left hba.le]
