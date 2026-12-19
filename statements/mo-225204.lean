import Mathlib

/-!
Source: https://mathoverflow.net/questions/225204

Can an algorithm decide from a finite Hilbert presentation whether its
derivability problem is decidable? We use a fixed finite propositional
signature with four constants and three binary connectives. Formulas
are represented by Mathlib's partial-recursive program trees solely as
syntax: the unary constructor denotes a propositional variable indexed
by its argument. All other constructors are literal connectives or constants.
A rule has finitely many premises and one conclusion, and any simultaneous
substitution for its variables may be used. An empty premise list gives
an axiom schema. ComputablePred uses Mathlib's effective numberings for
formulas, pairs and finite lists. A general algorithm must work for this
fixed signature. The posted answer also suggests encoding program evaluation.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_225204

abbrev F := Nat.Partrec.Code
abbrev Rule := List F × F
abbrev System := List Rule

def inst (σ : F → F) : F → F
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .pair a b => .pair (inst σ a) (inst σ b)
  | .comp a b => .comp (inst σ a) (inst σ b)
  | .prec a b => .prec (inst σ a) (inst σ b)
  | .rfind' v => σ v

inductive Proves (h : System) : F → Prop
  | infer {r : Rule} (hr : r ∈ h) (σ : F → F)
      (prem : ∀ p ∈ r.1, Proves h (inst σ p)) : Proves h (inst σ r.2)

theorem main : ComputablePred (fun h : System => ComputablePred (Proves h)) := by
  sorry

end OMA.S_mo_225204
