import OMAStatements.S_mo_366566

open OMA.S_mo_366566

namespace OMA.P_mo_366566

private lemma P_numeral {M : Type} {zero : M} {succ : M → M} {P : M → Prop}
    (h0 : P zero) (hs : ∀ x : M, P x → P (succ x)) (n : Nat) :
    P (numeral zero succ n) := by
  induction n with
  | zero => exact h0
  | succ n ih => exact hs _ ih

end OMA.P_mo_366566

open OMA.S_mo_366566 OMA.P_mo_366566 in
theorem OMA.solution : type_of% @OMA.S_mo_366566.main := by
  intro M zero succ lt hzero hsucc N P hP0 hPs
  induction N with
  | zero =>
    intro x hx
    exact (hzero x hx).elim
  | succ N ih =>
    intro x hx
    rcases (hsucc x (numeral zero succ N)).1 hx with hlt | rfl
    · exact ih x hlt
    · exact P_numeral hP0 hPs N
