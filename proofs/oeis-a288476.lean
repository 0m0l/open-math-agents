import OMAStatements.S_oeis_a288476

open OMA.S_oeis_a288476

/-- The error in the proposed length recurrence on four consecutive words. -/
private def defect (w : List Bool) : Int :=
  ((rewrite (rewrite (rewrite w))).length : Int) - (rewrite (rewrite w)).length -
    4 * (rewrite w).length + 2 * w.length

private theorem defect_rewrite (w : List Bool) : defect (rewrite w) = defect w := by
  induction w using rewrite.induct <;> simp [defect, rewrite] at * <;> omega

private theorem zero_defect (n : Nat) : defect (word n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (defect_rewrite (word n)).trans ih

private theorem lengths (n : Nat) : ((word n).length : Int) = reference n := by
  match n with
  | 0 | 1 | 2 => rfl
  | n + 3 =>
    have h := zero_defect n
    change ((word (n+3)).length : Int) - (word (n+2)).length -
      4 * (word (n+1)).length + 2 * (word n).length = 0 at h
    rw [lengths (n+2), lengths (n+1), lengths n] at h
    rw [reference]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a288476.main := by
  exact lengths
