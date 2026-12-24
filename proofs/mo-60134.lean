import OMAStatements.S_mo_60134

/-!
Source: https://mathoverflow.net/questions/60134
Credit: @Kay0k1

Integral evaluation lattice criterion: if every element of the comparison lattice has a p-power multiple in the evaluation image, equality is equivalent to one-step p-saturation. Does not construct crystalline comparison or identify specific representations.
-/

theorem OMA.solution : type_of% @OMA.S_mo_60134.main := by
  intro L i M p h
  constructor
  · intro e x _
    rw [e]
    trivial
  · intro sat
    apply top_unique
    intro x _
    obtain ⟨n, hn⟩ := h x
    induction n with
    | zero => simpa using hn
    | succ n ih =>
      apply ih
      apply sat
      rw [pow_succ', mul_smul] at hn
      exact hn
