import OMAStatements.S_mo_40169

/-!
Source: https://mathoverflow.net/questions/40169
Credit: @Kay0k1

Exact decision criterion for every unary length and real parameter c.
All iterates stay real, so the strict imaginary threshold forces a negative
product r*k, which is also sufficient via the empty subset. No general BSS classification.
-/

open OMA.S_mo_40169

theorem OMA.solution : type_of% @OMA.S_mo_40169.main := by
  intro c r k
  have hi : ∀ n, (orbit c n).im = 0 := by
    intro n
    induction n with
    | zero => simp [orbit]
    | succ n ih => simp [orbit, pow_two, Complex.mul_im, ih]
  constructor
  · rintro ⟨s, -, h⟩
    simpa [hi] using h
  · intro h
    exact ⟨∅, by simpa using h, by simpa using h⟩
