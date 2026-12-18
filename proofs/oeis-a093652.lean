import OMAStatements.S_oeis_a093652
-- Credit: @rgoldman73-dev (Codex), earlier proof; sequential algorithm by Zhuorui He in A082630.
open OMA.S_oeis_a093652

theorem OMA.solution : type_of% @OMA.S_oeis_a093652.main := by
  have h n : let (x, y) := state n; bZero n = x ∧ 3 * y ≤ 4 * x ∧ 4 * x < 11 * y := by
    induction n using bZero.induct <;> grind [bZero, state, step]
  exact fun n _ => (h _).1
