import Mathlib

/-!
# Single axiom for classical implication-falsum logic (F17)

Problem: `single-axiom-implication-falsum-19`
Source: https://lefttosolve.com/cs/p/single-axiom-implication-falsum-19
Reference: B. Fitelson and M. Walsh, New Short(est) Single Axioms for Classical Logic (2026),
https://fitelson.org/new_shortest_single_axioms.pdf (Theorem 2 and Section 1.3).

Write `C x y` for implication and `k` (read as `false` in `F.val false`) for falsum `f`.
The 17-symbol formula
  F17 = CCCCCpqfrsCCspCtp
is the sole remaining 17-symbol candidate for a single axiom of classical sentential logic
in the signature `{C, f}` under substitution and modus ponens (equivalently, condensed
detachment). By Theorem 2 of Fitelson and Walsh (2026), Meredith's 19-symbol `{C, f}`
single axioms and A7-A12 are shortest if and only if F17 is not complete.

Note on formalization: we match the canonical signature `F` with variables `v n`, constant `k`,
negation `N`, and implication `C`, restricting the completeness claim to `N`-free tautologies
(`F.noN`) evaluated with `k` interpreted as `false`.
-/

namespace OMA.S_single_axiom_implication_falsum_19

/-- Formulas built from propositional variables, a constant `k`, negation, and implication. -/
inductive F
  | v (n : Nat)
  | k
  | N (a : F)
  | C (a b : F)
  deriving DecidableEq

/-- Simultaneous substitution of formulas for propositional variables. -/
def F.sub (s : Nat → F) : F → F
  | .v n => s n
  | .k => .k
  | .N a => .N (a.sub s)
  | .C a b => .C (a.sub s) (b.sub s)

/-- Theorems of the single-axiom calculus for `A` with substitution and modus ponens. -/
inductive Thm (A : F) : F → Prop
  | ax (s : Nat → F) : Thm A (A.sub s)
  | mp {a b : F} : Thm A (F.C a b) → Thm A a → Thm A b

/-- Classical Boolean evaluation when the constant `k` is interpreted as `c`. -/
def F.val (c : Bool) (e : Nat → Bool) : F → Bool
  | .v n => e n
  | .k => c
  | .N a => !(a.val c e)
  | .C a b => !(a.val c e) || b.val c e

/-- The 17-symbol candidate `F17 = CCCCCpqfrsCCspCtp`. -/
def F17 : F :=
  F.C (F.C (F.C (F.C (F.C (.v 0) (.v 1)) .k) (.v 2)) (.v 3))
      (F.C (F.C (.v 3) (.v 0)) (F.C (.v 4) (.v 0)))

/-- Predicate selecting negation-free formulas (built from variables, `k`, and `C`). -/
def F.noN : F → Prop
  | .v _ => True
  | .k => True
  | .N _ => False
  | .C a b => a.noN ∧ b.noN

/-- Completeness of `F17` for classical `{C, f}` propositional logic. -/
theorem main : ∀ a : F, a.noN → (∀ e, a.val false e = true) → Thm F17 a := by
  sorry

end OMA.S_single_axiom_implication_falsum_19
