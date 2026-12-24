import OMAStatements.S_mo_366566

open OMA.S_mo_366566

theorem OMA.solution : type_of% @OMA.S_mo_366566.main := by
  intro M zero succ lt hzero hlt N P hbase hstep
  have hnum (n : Nat) : P (numeral zero succ n) := by
    induction n with
    | zero => exact hbase
    | succ k hk => exact hstep _ hk
  induction N with
  | zero =>
    intro x hx
    exact (hzero x hx).elim
  | succ n ih =>
    intro x hx
    change lt x (succ (numeral zero succ n)) at hx
    rcases (hlt x (numeral zero succ n)).mp hx with hx | rfl
    · exact ih x hx
    · exact hnum n
