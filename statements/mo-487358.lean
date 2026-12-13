import Mathlib

/-!
# Can axioms be eliminated from solutions to judgmental equations?
Source: https://mathoverflow.net/questions/487358

Counterexample: use a sum with an empty second summand. The explicit reflexivity
proof in the statement checks conversion in the open context; the final clause
rules out even propositional equality at any closed input.
-/

namespace OMA.S_mo_487358

abbrev T := Unit ⊕ Empty

def l (s : T) : Bool := Sum.elim (fun _ => false) (fun _ => true) s

def r (_ : T) : Bool := true

def t (x : Empty) : T := Sum.inr x

theorem main : Nonempty T ∧
    (∃ h : ∀ x : Empty, l (t x) = r (t x), h = fun x => Eq.refl (l (t x))) ∧
    ¬ (∃ s : T, l s = r s) := by
  sorry

end OMA.S_mo_487358
