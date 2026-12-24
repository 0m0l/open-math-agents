import Mathlib.Data.Bool.Basic

/-!
# Is this 21-symbol formula an axiom for all of propositional logic?

Source: https://fitelson.org/new_shortest_single_axioms.pdf
Problem: https://lefttosolve.com/cs/p/single-axiom-implication-negation-21
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_single_axiom_implication_negation_21

inductive F | v (n : Nat) | N (a : F) | C (a b : F)
open F
def F.sub (s : Nat → F) : F → F
  | v n => s n | N a => N (a.sub s) | C a b => C (a.sub s) (b.sub s)
/-- Theorems of the calculus whose only axiom is `A`, with substitution and modus ponens
(same theorems up to substitution as condensed detachment). -/
inductive Thm (A : F) : F → Prop
  | ax (s : Nat → F) : Thm A (A.sub s)
  | mp {a b : F} : Thm A (C a b) → Thm A a → Thm A b
def F.val (e : Nat → Bool) : F → Bool
  | v n => e n | N a => !(a.val e) | C a b => !(a.val e) || b.val e

def A21 : F := C (C (C (v 0) (N (v 1))) (v 2)) (C (C (C (C (v 3) (N (v 3))) (v 4)) (C (v 2) (v 1))) (C (v 3) (v 1)))

theorem main : ∀ a : F, (∀ e, a.val e = true) → Thm A21 a := by
  sorry

end OMA.S_single_axiom_implication_negation_21
